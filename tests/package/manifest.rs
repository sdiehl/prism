//! Package manifests: the typed `prism.pr`, the `prism.toml` beside it, and the
//! one project value both decode into.
//!
//! The standard library carries its own TOML decoder and its own validation,
//! which the compiler written in Prism reads a manifest with. Both are held to
//! the driver's here: the same text has to become the same project, and a
//! refused one has to be refused in the same words.

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use indoc::{formatdoc, indoc};
use prism::core::HASH_SCHEME;
use prism::project::{load_project, Format, Manifest, Schema};
use prism::{interpret, with_prelude};

use crate::support::{assert_success, copy_dir, prism, stdout_of, TempDir};

fn workspace() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn fixture(name: &str) -> String {
    fs::read_to_string(workspace().join("tests/fixtures/manifest").join(name)).unwrap()
}

fn mixed() -> PathBuf {
    workspace().join("tests/projects/mixed")
}

// The same package in the other format: `app` of the mixed fixture as TOML.
const APP_TOML: &str = indoc! {r#"
    [package]
    name = "app"
    version = "0.1.0"
    authors = ["A <a@example.com>"]
    maintainers = ["a@example.com"]
    license = "MIT"

    [bin]
    entry = "src/main.pr"

    [dependencies]
    geo = { path = "../geo" }

    [lints.prism]
    L0202 = "allow"
"#};

fn typed(body: &str) -> String {
    formatdoc! {"
        import Project (..)

        {body}
    "}
}

// `geo` of the mixed fixture as a typed manifest at `version`.
fn geo_typed(version: &str) -> String {
    typed(&format!(
        indoc! {r#"
            fn config() : Project =
              {{ project("geo", "{}")
              | authors = ["A <a@example.com>"]
              , maintainers = ["a@example.com"]
              , license = "MIT"
              , entry = "src/Geo.pr"
              , dependencies = [path_dependency("util", "../util")]
              }}"#},
        version
    ))
}

#[test]
fn equivalent_manifests_are_one_project() {
    // `compiler` is the manifest of the compiler written in Prism: a path
    // dependency on its LLVM printer and one lint override.
    for name in ["full", "compiler"] {
        let typed = Manifest::read(Format::Typed, &fixture(&format!("{name}.pr"))).unwrap();
        let toml = Manifest::read(Format::Toml, &fixture(&format!("{name}.toml"))).unwrap();
        assert_eq!(typed, toml, "{name}");
    }
}

#[test]
fn equivalent_manifests_locate_one_build() {
    let tmp = TempDir::new("manifest", "plan");
    copy_dir(&mixed(), tmp.path());
    let app = tmp.join("app");
    let typed = format!("{:?}", load_project(&app).unwrap());
    fs::remove_file(app.join("prism.pr")).unwrap();
    fs::write(app.join("prism.toml"), APP_TOML).unwrap();
    assert_eq!(format!("{:?}", load_project(&app).unwrap()), typed);
}

#[test]
fn local_dependencies_cross_formats() {
    // A typed package depends on a TOML one, which depends on a typed one.
    let app = mixed().join("app");
    let project = load_project(&app).unwrap();
    let sources: Vec<_> = (project.dep_src_dirs.iter())
        .map(|dir| dir.canonicalize().unwrap())
        .collect();
    for package in ["geo", "util"] {
        let src = mixed().join(package).join("src").canonicalize().unwrap();
        assert!(sources.contains(&src), "{package}: {sources:?}");
    }
    let run = prism().arg("run").arg(&app).output().unwrap();
    assert_success(&run);
    assert_eq!(stdout_of(&run), "24\n=> ()\n");
}

#[test]
fn a_typed_manifest_is_never_second_guessed() {
    let tmp = TempDir::new("manifest", "prefer");
    copy_dir(&mixed(), tmp.path());
    let (app, geo) = (tmp.join("app"), tmp.join("geo"));
    assert_eq!(load_project(&geo).unwrap().version, "0.1.0");

    // Beside a `prism.toml`, the `prism.pr` is the manifest.
    fs::write(geo.join("prism.pr"), geo_typed("0.2.0")).unwrap();
    assert_eq!(load_project(&geo).unwrap().version, "0.2.0");

    // A broken one fails the package and its dependents: the valid `prism.toml`
    // next to it is not consulted.
    fs::write(geo.join("prism.pr"), geo_typed("")).unwrap();
    let broken = "prism.pr: version must be a non-empty string";
    let own = load_project(&geo).unwrap_err().to_string();
    assert!(own.contains(broken), "{own}");
    let dependent = load_project(&app).unwrap_err().to_string();
    assert!(
        dependent.contains("dependency `geo`") && dependent.contains(broken),
        "{dependent}"
    );
    let check = prism().arg("check").arg(&app).output().unwrap();
    assert!(!check.status.success());
}

#[test]
fn a_typed_manifest_is_held_to_the_configuration_contract() {
    let project = r#"project("a", "1")"#;
    let cases = [
        (
            formatdoc! {"
                import Util (twice)

                fn config() : Project = {project}"},
            "cannot resolve module `Util`",
        ),
        (
            formatdoc! {r#"
                fn config() : Project ! {{IO}} =
                  let _said = println("hi")
                  {project}"#},
            "requires a closed empty effect row",
        ),
        (
            "fn config() : Int = 1".to_string(),
            "must return data deriving (Serialize, Stable)",
        ),
        (
            format!("fn setup() : Project = {project}"),
            "`config` was not found as a function",
        ),
        (
            formatdoc! {"
                fn spin(n : Int) : Int = if n == 0 then 0 else spin(n - 1)

                fn config() : Project =
                  let _spun = spin(10000000)
                  {project}"},
            "step budget exhausted after 1000000 transitions in config -> spin",
        ),
        (
            r#"fn config() : Project = project("a", 1)"#.to_string(),
            "expected String, got Int",
        ),
        (
            format!("fn config() : Project = {project}"),
            "prism.pr: authors must be a non-empty array of strings",
        ),
    ];
    for (body, why) in cases {
        let refusal = Manifest::read(Format::Typed, &typed(&body))
            .expect_err(&body)
            .to_string();
        assert!(refusal.contains(why), "{body}\n{refusal}");
        assert!(!refusal.contains('\u{1b}'), "{refusal}");
    }
}

// Well-formed TOML the two decoders must agree on, accepted or refused.
fn manifests() -> Vec<String> {
    let package = |fields: &str, tail: &str| {
        let mut text = String::from("[package]\n");
        for line in [
            "name = \"demo\"",
            "version = \"0.1.0\"",
            "authors = [\"A <a@example.com>\"]",
            "maintainers = [\"a@example.com\"]",
            "license = \"MIT\"",
        ] {
            let key = line.split(' ').next().unwrap();
            if !fields.lines().any(|field| field.starts_with(key)) {
                let _ = writeln!(text, "{line}");
            }
        }
        format!("{text}{fields}\n{tail}")
    };
    let bin = "[bin]\nentry = \"src/main.pr\"\n";
    let with = |fields: &str| package(fields, bin);
    let after = |tail: &str| package("", &format!("{bin}{tail}"));
    vec![
        fixture("full.toml"),
        fixture("compiler.toml"),
        with(""),
        bin.to_string(),
        "package = 3\n".to_string(),
        with("name = \"\""),
        with("name = 3"),
        with("version = \" \""),
        with("name = \"\"\nversion = \"\""),
        with("authors = \"A\""),
        with("authors = []"),
        with("authors = [\"A\", 3]"),
        with("maintainers = [\"a\", \" \"]"),
        with("license = \"\""),
        with("license = \"Nope\""),
        with("license = \"ISC\""),
        with("description = \"\""),
        with("description = \"caf\\u00e9 \\\"quoted\\\" {braced} back\\\\slash\""),
        with("homepage = 3"),
        with("issues = \" \""),
        with("online-doc = false"),
        with("repo = \"git+https://example.com/demo.git\""),
        with("changes-files = \"CHANGES.md\""),
        with("license-files = [\"LICENSE\", \"\"]"),
        with("readme-files = [3]"),
        with("readme-files = []"),
        with("src = \"lib\"\nprelude = \"lib/Prelude.pr\""),
        with("src = 3\nprelude = false"),
        with("unknown = \"ignored\""),
        package("", ""),
        package("", "[bin]\nentry = 3\n"),
        package("", "bin = \"src/main.pr\"\n"),
        package("", "bin.entry = \"src/main.pr\"\n"),
        after("[dependencies]\ngeo = \"../geo\"\n"),
        after("[dependencies]\nzeta = \"../zeta\"\nalpha = { path = \"../alpha\" }\n"),
        after("[dependencies.geo]\npath = \"../geo\"\n"),
        after(&format!("[dependencies]\ncore = \"{HASH_SCHEME}:00ff\"\n")),
        after(&format!(
            "[dependencies]\ncore = \"{HASH_SCHEME}:nothex\"\n"
        )),
        after(
            "[dependencies]\ngeo = { git = \"https://example.com/geo.git\", version = \"v1\" }\n",
        ),
        after("[dependencies]\ngeo = { git = \"https://example.com/geo.git\" }\n"),
        after("[dependencies]\ngeo = { git = \"u\", path = \"p\", version = \"v1\" }\n"),
        after("[dependencies]\ngeo = { version = \"v1\" }\n"),
        after("[dependencies]\ngeo = 3\n"),
        after("[dependencies]\ngeo = \"\"\n"),
        after("dependencies = 3\n"),
        after("[lints.prism]\nL0203 = \"allow\"\nL0101 = \"warn\"\nL0108 = \"deny\"\n"),
        after("[lints.prism]\nL0203 = \"loud\"\n"),
        after("[lints.prism]\nL0203 = true\n"),
        after("[lints]\nprism = 3\n"),
        after("[lints.other]\nrule = \"allow\"\n"),
        after("[flags]\nverify-opt = true\nquery-threads = 0x10\nopt-level = \"1\"\n"),
        after("[flags]\nratio = 1.5\n"),
        after("[flags]\nwhen = 1979-05-27\n"),
        after("[flags]\nmany = [1, 2]\n"),
        after("flags = \"fast\"\n"),
    ]
}

// Projects the two validations must agree on, as Prism expressions over a
// `base()` that passes.
fn projects() -> Vec<String> {
    let field = |update: &str| format!("{{ base() | {update} }}");
    let deps = |deps: &str| field(&format!("dependencies = [{deps}]"));
    let pinned = |pin: &str| deps(&format!("pinned_dependency(\"d\", \"{pin}\")"));
    vec![
        "base()".to_string(),
        "project(\"a\", \"1\")".to_string(),
        field("schema = 2"),
        field("name = \" \""),
        field("version = \"\""),
        field("version = \"\", license = \"Nope\""),
        field("authors = [\"A\", \" \"]"),
        field("authors = []"),
        field("maintainers = []"),
        field("license = \"\""),
        field("license = \"Nope\""),
        field("description = Some(\"\")"),
        field("homepage = Some(\" \")"),
        field("issues = Some(\"\")"),
        field("online_doc = Some(\"\")"),
        field("repo = Some(\"\")"),
        field("changes_files = [\"\"]"),
        field("license_files = [\"LICENSE\", \" \"]"),
        field("readme_files = [\"\"]"),
        field("entry = \"\""),
        field("source_dir = \" \""),
        field("prelude = Some(\"\")"),
        deps("path_dependency(\"\", \"x\")"),
        deps("path_dependency(\"d\", \"\")"),
        deps("git_dependency(\"d\", \"\", \"v1\")"),
        deps("git_dependency(\"d\", \"u\", \"\")"),
        deps("git_dependency(\"d\", \"\", \"\")"),
        pinned("sha256:00ff"),
        pinned(&format!("{HASH_SCHEME}:00ff")),
        pinned(&format!("{HASH_SCHEME}:")),
        pinned(&format!("{HASH_SCHEME}:nothex")),
        deps("path_dependency(\"d\", \"x\"), path_dependency(\"d\", \"y\")"),
        field("lints = [lint_allow(\"L0203\"), lint_deny(\"L0203\")]"),
        field("flags = [flag_switch(\"fuse\", true), flag_count(\"fuse\", 1)]"),
        field("flags = [flag_choice(\"opt-level\", \"1\")], lints = [lint_warn(\"L0101\")]"),
    ]
}

// A Prism string literal holding `text`.
fn literal(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '"' | '\\' | '{' | '}' => {
                out.push('\\');
                out.push(c);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[test]
fn the_library_reads_and_judges_a_manifest_as_the_driver_does() {
    let (manifests, projects) = (manifests(), projects());
    let texts: Vec<_> = manifests.iter().map(|text| literal(text)).collect();
    let program = format!(
        include_str!("../fixtures/manifest/differential.pr.in"),
        texts = texts.join(",\n      "),
        projects = projects.join(",\n      "),
    );
    let run = interpret(&with_prelude(&program)).unwrap_or_else(|e| panic!("{e}\n{program}"));
    let mut lines = run.term.lines();

    for text in &manifests {
        let library = lines.next().expect("one line per manifest");
        match (Schema::from_toml(text), library.split_at(3)) {
            (Ok(driver), ("ok ", json)) => {
                let read: Schema = serde_json::from_str(json).expect(json);
                assert_eq!(read, driver, "{text}");
            }
            (Err(driver), ("no ", why)) => assert_eq!(why, driver, "{text}"),
            (driver, _) => panic!("{text}\ndriver: {driver:?}\nlibrary: {library}"),
        }
    }
    for project in &projects {
        let json = lines.next().expect("the project");
        let library = lines.next().expect("its verdict");
        let read: Schema = serde_json::from_str(json).expect(json);
        let driver = read.checked().err().unwrap_or_else(|| "ok".to_string());
        assert_eq!(library, driver, "{project}");
    }
    assert_eq!(lines.next(), None);

    // Malformed TOML is refused by both, each in its own reader's words.
    assert!(Schema::from_toml("[package\n").is_err());
}
