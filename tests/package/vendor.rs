//! Pinned packages that build offline.
//!
//! `prism pkg vendor` turns a package and the local packages it needs into
//! bundles in the project's `vendor` directory and pins the project to them.
//! From then on the project builds with no sibling checkout, an empty package
//! store and no network, and it refuses a bundle it cannot trust.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use indoc::{formatdoc, indoc};
use prism::core::{Digest, HASH_SCHEME};
use prism::pkg::lock::{Lock, LockEntry};
use prism::pkg::std_source::{encode_package_bundle, encode_source_bundle, BundleManifest};
use prism::pkg::stdlib_root;
use prism::pkg::vendor::{bundle_path, bundle_tree};
use prism::project::{hash_pin, load_project, DepSource};
use prism::store::disk::Store;

use crate::support::{assert_success, copy_dir, prism, stderr_of, stdout_of, TempDir};

// `app` of the mixed fixture as TOML, with `dependencies` as its last table.
fn app_toml(dependencies: &str) -> String {
    format!(
        indoc! {r#"
            [package]
            name = "app"
            version = "0.1.0"
            authors = ["A <a@example.com>"]
            maintainers = ["a@example.com"]
            license = "MIT"

            [bin]
            entry = "src/main.pr"

            [lints.prism]
            L0202 = "allow"

            [dependencies]
            {}
        "#},
        dependencies
    )
}

// What the fixture prints: the area, then the value of `main`.
const RAN: &str = "24\n=> ()\n";

const GEO_PATH: &str = "geo = { path = \"../geo\" }";

// The mixed fixture in a scratch directory: `app` needs `geo` and `geo` needs
// `util`, each by path. `app` is described in TOML so the command can edit it.
fn mixed(tag: &str) -> (TempDir, PathBuf) {
    let tmp = TempDir::new("vendor", tag);
    copy_dir(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/projects/mixed"),
        tmp.path(),
    );
    let app = tmp.join("app");
    fs::remove_file(app.join("prism.pr")).unwrap();
    fs::write(app.join("prism.toml"), app_toml(GEO_PATH)).unwrap();
    (tmp, app)
}

fn vendor(tmp: &TempDir, project: &Path, args: &[&str]) -> Output {
    prism()
        .current_dir(project)
        .args(["pkg", "vendor"])
        .args(args)
        .env("PRISM_STORE_PATH", tmp.store_root())
        .output()
        .unwrap()
}

// Take away everything a pin could be resolved from but the `vendor` directory.
fn strand(tmp: &TempDir) {
    fs::remove_dir_all(tmp.join("geo")).unwrap();
    fs::remove_dir_all(tmp.join("util")).unwrap();
}

// Run `project` against a package store that holds nothing.
fn run_offline(tmp: &TempDir, project: &Path) -> Output {
    prism()
        .arg("run")
        .arg(project)
        .env("PRISM_STORE_PATH", tmp.join("empty-store"))
        .output()
        .unwrap()
}

fn refusal(tmp: &TempDir, project: &Path) -> String {
    let out = run_offline(tmp, project);
    assert!(!out.status.success(), "{}", stdout_of(&out));
    stderr_of(&out)
}

// The digest `project` pins `name` to.
fn pin_of(project: &Path, name: &str) -> String {
    let loaded = load_project(project).unwrap();
    let dependency = loaded.dependencies.iter().find(|dep| dep.name == name);
    match dependency.map(|dep| &dep.source) {
        Some(DepSource::Hash(pin)) => pin.clone(),
        other => panic!("`{name}` is not pinned: {other:?}"),
    }
}

// The digests of the bundles in `project`'s `vendor` directory, ascending.
fn vendored(project: &Path) -> Vec<String> {
    let mut pins: Vec<String> = fs::read_dir(project.join("vendor"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .map(|path| path.file_stem().unwrap().to_str().unwrap().to_string())
        .collect();
    pins.sort();
    pins
}

// Pin `project` to `pins` by hand: its manifest and its lock.
fn pin_by_hand(project: &Path, pins: &[(&str, &str)]) {
    let mut lock = Lock::default();
    let mut lines = Vec::new();
    for (name, pin) in pins {
        lines.push(format!("{name} = {:?}", hash_pin(pin)));
        lock.set(LockEntry {
            name: (*name).to_string(),
            scheme: HASH_SCHEME.to_string(),
            hash: Digest::parse(*pin).unwrap(),
            source: DepSource::Hash((*pin).to_string()),
        });
    }
    fs::write(project.join("prism.toml"), app_toml(&lines.join("\n"))).unwrap();
    fs::write(project.join("prism.lock"), lock.render().unwrap()).unwrap();
}

// Write a bundle into `project`'s `vendor` directory and return its digest.
fn shelve(project: &Path, bytes: &[u8]) -> String {
    let pin = blake3::hash(bytes).to_hex().to_string();
    fs::create_dir_all(project.join("vendor")).unwrap();
    fs::write(bundle_path(&project.join("vendor"), &pin), bytes).unwrap();
    pin
}

fn bundle(name: &str, pins: &[(&str, &str)], module: (&str, &str)) -> Vec<u8> {
    let manifest = BundleManifest {
        name: name.to_string(),
        version: "0.1.0".to_string(),
        license: "MIT".to_string(),
        std_root: stdlib_root().unwrap().into_string(),
        pins: pins
            .iter()
            .map(|(name, pin)| ((*name).to_string(), (*pin).to_string()))
            .collect(),
    };
    let modules = BTreeMap::from([(module.0.to_string(), module.1.to_string())]);
    encode_package_bundle(&manifest, modules).unwrap()
}

#[test]
fn project_tests_resolve_vendored_packages_offline() {
    let (tmp, app) = mixed("offline-tests");
    assert_success(&vendor(&tmp, &app, &["geo"]));
    strand(&tmp);
    fs::create_dir_all(app.join("tests")).unwrap();
    fs::write(
        app.join("tests/area.pr"),
        indoc! {"
            import Geo (area)
            import Test (expect_equal)

            test fn vendored_area() = expect_equal(24, area(3, 4))
        "},
    )
    .unwrap();
    let out = prism()
        .current_dir(&app)
        .args(["test", "--fail-if-no-tests"])
        .env("PRISM_STORE_PATH", tmp.join("empty-store"))
        .output()
        .unwrap();
    assert_success(&out);
    let docs = || {
        prism()
            .current_dir(&app)
            .args(["docs", ".", "--test"])
            .env("PRISM_STORE_PATH", tmp.join("empty-store"))
            .output()
            .unwrap()
    };
    assert_success(&docs());
    fs::remove_dir_all(app.join("vendor")).unwrap();
    let missing = docs();
    assert!(!missing.status.success());
    assert!(
        stderr_of(&missing).contains("geo"),
        "{}",
        stderr_of(&missing)
    );
}

#[test]
fn a_vendored_package_builds_with_no_sibling_and_an_empty_store() {
    let (tmp, app) = mixed("offline");
    let out = vendor(&tmp, &app, &["geo"]);
    assert_success(&out);
    let pin = pin_of(&app, "geo");
    assert_eq!(
        stdout_of(&out),
        format!(
            "vendored `geo` 0.1.0 as {pin}\n  2 bundles written to vendor/\n  pinned in \
             prism.toml and prism.lock\n"
        )
    );
    // `geo` and the `util` it needs by path, one bundle each.
    let pins = vendored(&app);
    assert_eq!(pins.len(), 2);
    assert!(pins.contains(&pin));

    // The same tree bundles to the same bytes, so vendoring again moves no pin.
    assert_success(&vendor(&tmp, &app, &["geo", "../geo"]));
    assert_eq!(pin_of(&app, "geo"), pin);
    assert_eq!(vendored(&app), pins);

    strand(&tmp);
    let run = run_offline(&tmp, &app);
    assert_success(&run);
    assert_eq!(stdout_of(&run), RAN);

    // The bundles carry what the license audit reads from a manifest.
    let audit = prism()
        .current_dir(&app)
        .args(["check", "--licenses"])
        .output()
        .unwrap();
    assert_success(&audit);
    assert_eq!(
        stdout_of(&audit),
        "Dependency licenses:\n  geo 0.1.0 - MIT\n  util 0.1.0 - ISC\n"
    );

    // Another project that is handed the bundles adds the pin under the name
    // the bundle gives its package.
    let other = tmp.join("other");
    copy_dir(&app.join("src"), &other.join("src"));
    copy_dir(&app.join("vendor"), &other.join("vendor"));
    fs::write(other.join("prism.toml"), app_toml("")).unwrap();
    let added = prism()
        .current_dir(&other)
        .args(["pkg", "add", &hash_pin(&pin)])
        .env("PRISM_STORE_PATH", tmp.join("empty-store"))
        .output()
        .unwrap();
    assert_success(&added);
    assert!(stdout_of(&added).contains("added dependency `geo`"));
    assert_eq!(stdout_of(&run_offline(&tmp, &other)), RAN);
}

// The typed manifest of the `mixed` app, in place of its `prism.toml`.
fn typed(app: &Path) -> String {
    fs::remove_file(app.join("prism.toml")).unwrap();
    let typed = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/projects/mixed/app/prism.pr");
    let manifest = fs::read_to_string(typed).unwrap();
    fs::write(app.join("prism.pr"), &manifest).unwrap();
    manifest
}

const GEO_CALL: &str = "path_dependency(\"geo\", \"../geo\")";

#[test]
fn a_typed_manifest_is_pinned_where_it_stands() {
    let (tmp, app) = mixed("typed");
    let manifest = typed(&app);

    let out = vendor(&tmp, &app, &["geo"]);
    assert_success(&out);
    assert!(stdout_of(&out).contains("pinned in prism.pr and prism.lock"));
    // One expression changed and every byte around it stood still. The pin is
    // too long for the line the path sat on, so the formatter broke the list.
    let edited = fs::read_to_string(app.join("prism.pr")).unwrap();
    let (head, tail) = manifest.split_once(&format!("[{GEO_CALL}]")).unwrap();
    assert!(
        edited.starts_with(head) && edited.ends_with(tail),
        "{edited}"
    );
    let list = &edited[head.len()..edited.len() - tail.len()];
    assert!(list.contains(&hash_pin(&pin_of(&app, "geo"))), "{edited}");
    assert!(!list.contains("../geo"), "{edited}");
    let format = prism()
        .args(["fmt", "--check", "prism.pr"])
        .current_dir(&app)
        .output()
        .unwrap();
    assert_success(&format);
    strand(&tmp);
    assert_eq!(stdout_of(&run_offline(&tmp, &app)), RAN);

    // A typed manifest with no dependencies yet gains the list.
    let other = tmp.join("other");
    copy_dir(&app.join("src"), &other.join("src"));
    copy_dir(&app.join("vendor"), &other.join("vendor"));
    fs::write(
        other.join("prism.pr"),
        manifest.replace(&format!("  , dependencies = [{GEO_CALL}]\n"), ""),
    )
    .unwrap();
    let added = prism()
        .current_dir(&other)
        .args(["pkg", "add", &hash_pin(&pin_of(&app, "geo"))])
        .env("PRISM_STORE_PATH", tmp.join("empty-store"))
        .output()
        .unwrap();
    assert_success(&added);
    assert!(stdout_of(&added).contains("added dependency `geo` to prism.pr"));
    assert_eq!(stdout_of(&run_offline(&tmp, &other)), RAN);
}

#[test]
fn a_manifest_that_computes_its_dependencies_is_told_the_pin_to_write() {
    let (tmp, app) = mixed("computed");
    let manifest = typed(&app).replace(&format!("[{GEO_CALL}]"), "local()")
        + &formatdoc! {"

            fn local() : List(Dependency) = [{GEO_CALL}]
        "};
    fs::write(app.join("prism.pr"), &manifest).unwrap();

    let out = vendor(&tmp, &app, &["geo"]);
    assert_success(&out);
    let report = stdout_of(&out);
    assert!(report.contains("prism.pr was not edited"), "{report}");
    let line = report
        .lines()
        .map(str::trim)
        .find(|line| line.starts_with("pinned_dependency(\"geo\", "))
        .unwrap_or_else(|| panic!("{report}"));
    // The list is the author's to edit, and still names the path.
    assert_eq!(fs::read_to_string(app.join("prism.pr")).unwrap(), manifest);

    fs::write(app.join("prism.pr"), manifest.replace(GEO_CALL, line)).unwrap();
    strand(&tmp);
    let run = run_offline(&tmp, &app);
    assert_success(&run);
    assert_eq!(stdout_of(&run), RAN);
}

#[test]
fn a_vendored_build_refuses_a_bundle_it_cannot_trust() {
    let (tmp, app) = mixed("refuse");
    assert_success(&vendor(&tmp, &app, &["geo"]));
    strand(&tmp);
    let geo = pin_of(&app, "geo");
    let util = vendored(&app)
        .into_iter()
        .find(|pin| *pin != geo)
        .expect("the bundle of `util`");
    let (geo_file, util_file) = (
        bundle_path(&app.join("vendor"), &geo),
        bundle_path(&app.join("vendor"), &util),
    );

    // A changed byte no longer hashes to the pin that names the file.
    let sound = fs::read(&geo_file).unwrap();
    let mut damaged = sound.clone();
    *damaged.last_mut().unwrap() ^= 1;
    fs::write(&geo_file, damaged).unwrap();
    let why = refusal(&tmp, &app);
    assert!(
        why.contains(&format!(
            "dependency `geo` source bundle hash mismatch: pinned to {geo}"
        )),
        "{why}"
    );
    fs::write(&geo_file, &sound).unwrap();

    // A pin beneath the dependency with no bundle behind it.
    let kept = fs::read(&util_file).unwrap();
    fs::remove_file(&util_file).unwrap();
    let why = refusal(&tmp, &app);
    assert!(
        why.contains(&format!(
            "dependency `util` of `geo` wants {util}, which is not available offline: no bundle \
             for it in a `vendor` directory or the package store"
        )),
        "{why}"
    );
    fs::write(&util_file, kept).unwrap();

    // A pin that leads to a package of another name.
    pin_by_hand(&app, &[("shape", &geo)]);
    let why = refusal(&tmp, &app);
    assert!(
        why.contains(&format!(
            "dependency `shape` of `app` wants {geo}, which holds package `geo`"
        )),
        "{why}"
    );

    // With every bundle back and the pin under its own name the build runs.
    pin_by_hand(&app, &[("geo", &geo)]);
    assert_eq!(stdout_of(&run_offline(&tmp, &app)), RAN);
}

#[test]
fn a_bundle_made_against_another_standard_library_is_refused() {
    let (tmp, app) = mixed("stale");
    let other = "0".repeat(64);
    let bundles = bundle_tree(&load_project(&tmp.join("geo")).unwrap(), &other).unwrap();
    for made in &bundles {
        assert_eq!(shelve(&app, &made.bytes), made.pin);
    }
    let geo = &bundles.last().unwrap().pin;
    pin_by_hand(&app, &[("geo", geo)]);
    strand(&tmp);

    let why = refusal(&tmp, &app);
    let current = stdlib_root().unwrap();
    assert!(
        why.contains(&format!(
            "package `geo` was bundled against standard library {other}, but this build uses \
             {current}; bundle it again with `prism pkg vendor geo <DIR>`"
        )),
        "{why}"
    );
}

#[test]
fn packages_that_cannot_be_built_together_are_refused() {
    // A bundle that needs the package that needs it. A digest cannot name
    // itself, so the cycle closes through a name: `geo` pins some `app`.
    let (tmp, app) = mixed("cycle");
    strand(&tmp);
    let inner = shelve(&app, &bundle("app", &[], ("Inner", "pub fn inner() = 1\n")));
    let geo = shelve(
        &app,
        &bundle("geo", &[("app", &inner)], ("Geo", "pub fn area() = 1\n")),
    );
    pin_by_hand(&app, &[("geo", &geo)]);
    let why = refusal(&tmp, &app);
    assert!(
        why.contains("dependency cycle through `app`, `geo`"),
        "{why}"
    );

    // One package wanted as a path and as a pin: `app` edits `util` in place
    // while the `geo` it pins was bundled with its own.
    let (tmp, app) = mixed("conflict");
    assert_success(&vendor(&tmp, &app, &["geo"]));
    let geo = pin_of(&app, "geo");
    let util = vendored(&app).into_iter().find(|pin| *pin != geo).unwrap();
    let manifest = fs::read_to_string(app.join("prism.toml")).unwrap();
    fs::write(
        app.join("prism.toml"),
        format!("{manifest}util = {{ path = \"../util\" }}\n"),
    )
    .unwrap();
    let why = refusal(&tmp, &app);
    assert!(
        why.contains(&format!(
            "package `util` is wanted at more than one pin: a local path, {util}"
        )),
        "{why}"
    );
}

#[test]
fn a_path_dependency_keeps_the_pins_it_declares() {
    // `geo` pins `util` and stays a path dependency of `app`, which pins
    // nothing itself and so has no lock.
    let (tmp, app) = mixed("nested");
    let geo = tmp.join("geo");
    assert_success(&vendor(&tmp, &geo, &["util"]));
    fs::remove_dir_all(tmp.join("util")).unwrap();
    assert!(!app.join("prism.lock").exists());

    let run = run_offline(&tmp, &app);
    assert_success(&run);
    assert_eq!(stdout_of(&run), RAN);
}

#[test]
fn a_pinned_dependency_is_copied_out_of_the_store() {
    // A bundle from before bundles named their package: a bare module table.
    const STORE_PKG_NAME: &str = "StorePkg";
    let tmp = TempDir::new("vendor", "carry");
    let project = tmp.join("app");
    let bytes = encode_source_bundle([(STORE_PKG_NAME, "pub fn answer() : Int = 41\n")]);
    let pin = blake3::hash(&bytes).to_hex().to_string();
    let store = Store::open_or_create(tmp.store_root()).unwrap();
    store.put(&pin, &bytes).unwrap();
    fs::create_dir_all(project.join("src")).unwrap();
    fs::write(
        project.join("prism.toml"),
        app_toml(&format!("{STORE_PKG_NAME} = {:?}", hash_pin(&pin))),
    )
    .unwrap();
    fs::write(
        project.join("src/main.pr"),
        indoc! {"
            import StorePkg (answer)

            fn main() : Unit ! {IO} = println(show_int(answer() + 1))
        "},
    )
    .unwrap();
    let mut lock = Lock::default();
    lock.set(LockEntry {
        name: STORE_PKG_NAME.to_string(),
        scheme: HASH_SCHEME.to_string(),
        hash: Digest::parse(pin.clone()).unwrap(),
        source: DepSource::Hash(pin.clone()),
    });
    fs::write(project.join("prism.lock"), lock.render().unwrap()).unwrap();

    // With the store out of reach the pin has nothing behind it.
    let why = refusal(&tmp, &project);
    assert!(why.contains("which is not available offline"), "{why}");

    let out = vendor(&tmp, &project, &[STORE_PKG_NAME]);
    assert_success(&out);
    assert_eq!(
        stdout_of(&out),
        format!("`{STORE_PKG_NAME}` is pinned to {pin}\n  1 bundle written to vendor/\n")
    );
    assert_eq!(vendored(&project), [pin]);
    let run = run_offline(&tmp, &project);
    assert_success(&run);
    assert!(stdout_of(&run).contains("42"));
}

#[test]
fn a_vendored_package_keeps_its_nested_modules() {
    let tmp = TempDir::new("vendor", "nested");
    let shapes = tmp.join("shapes");
    fs::create_dir_all(shapes.join("src/Shapes")).unwrap();
    let manifest = app_toml("")
        .replace("name = \"app\"", "name = \"shapes\"")
        .replace("src/main.pr", "src/Shapes.pr");
    fs::write(shapes.join("prism.toml"), manifest).unwrap();
    fs::write(
        shapes.join("src/Shapes.pr"),
        indoc! {"
            import Shapes.Area (square)

            pub fn tile() : Int = square(3)
        "},
    )
    .unwrap();
    fs::write(
        shapes.join("src/Shapes/Area.pr"),
        "pub fn square(side : Int) : Int = side * side\n",
    )
    .unwrap();
    let app = tmp.join("app");
    fs::create_dir_all(app.join("src")).unwrap();
    fs::write(
        app.join("prism.toml"),
        app_toml("shapes = { path = \"../shapes\" }"),
    )
    .unwrap();
    fs::write(
        app.join("src/main.pr"),
        indoc! {"
            import Shapes (tile)
            import Shapes.Area (square)

            fn main() : Unit ! {IO} = println(show_int(tile() + square(2)))
        "},
    )
    .unwrap();

    assert_success(&vendor(&tmp, &app, &["shapes"]));
    fs::remove_dir_all(&shapes).unwrap();
    let run = run_offline(&tmp, &app);
    assert_success(&run);
    assert_eq!(stdout_of(&run), "13\n=> ()\n");
}
