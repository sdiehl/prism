//! Pinned packages that build without a network.
//!
//! A pinned package is a source bundle named by its digest. A project keeps the
//! bundles it builds from in its `vendor` directory, one file per digest, so a
//! checkout carries everything its pins name. A bundle found nowhere in a
//! `vendor` directory is looked for in the package store.
//!
//! [`resolve_roots`] follows a project's pins through those places, checks every
//! bundle's bytes against the digest that named it, and hands the packages it
//! found to [`super::pins::judge`]. [`vendor`] is the command that fills the
//! directory: it bundles a package from its source tree, together with every
//! local package it needs, and pins the result.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use crate::core::{Digest, HASH_SCHEME};
use crate::driver::Config;
use crate::error::Error;
use crate::flags::DynFlags;
use crate::project::{self, DepSource, Dependency, Format, License, Manifest, Project, LOCKFILE};
use crate::resolve::{Root, SourceBundleIdentity, SourceBundleOrigin};
use crate::store::disk::{atomic_write, resolve_store_path, Store};

use super::cmd::{load_lock, project_root, with_dependency};
use super::lock::{Lock, LockEntry};
use super::pins::{judge, Need, Package, Refusal, World};
use super::std_source::{
    decode_bundle, encode_package_bundle, is_digest, BundleManifest, SourceBundle,
};
use super::{signed_index_pointer, stdlib_root};

/// The project directory that holds pinned bundles.
pub const VENDOR_DIR: &str = "vendor";

/// The file a bundle pinned to `pin` occupies in `dir`.
#[must_use]
pub fn bundle_path(dir: &Path, pin: &str) -> PathBuf {
    dir.join(format!("{pin}.bundle"))
}

fn digest_of(bytes: &[u8]) -> Digest {
    Digest::of_bytes(blake3::hash(bytes).as_bytes())
}

// The places a bundle is looked for, nearest first: every `vendor` directory
// in reach, then the package store.
struct Shelf<'a> {
    dirs: Vec<PathBuf>,
    store: &'a Store,
}

impl Shelf<'_> {
    // The bytes pinned to `pin`, or `None` when they are nowhere on the shelf.
    // Bytes that do not hash to the pin are an error wherever they sit: a
    // damaged file must never be passed over in favour of another copy.
    fn bytes(&self, name: &str, pin: &str) -> Result<Option<Vec<u8>>, Error> {
        if !is_digest(pin) {
            return Ok(None);
        }
        let mut found = None;
        for dir in &self.dirs {
            match fs::read(bundle_path(dir, pin)) {
                Ok(bytes) => {
                    found = Some((bytes, dir.display().to_string()));
                    break;
                }
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => return Err(Error::Io(e)),
            }
        }
        let (bytes, place) = match found {
            Some(found) => found,
            None => match self.store.get(pin) {
                Ok(bytes) => (bytes, "the package store".to_string()),
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
                Err(e) => return Err(Error::Io(e)),
            },
        };
        let got = digest_of(&bytes);
        if got.as_str() != pin {
            return Err(Error::ResolvePackage(format!(
                "dependency `{name}` source bundle hash mismatch: pinned to {pin}, {place} \
                 contains {got}"
            )));
        }
        Ok(Some(bytes))
    }

    fn fetch(&self, name: &str, pin: &str) -> Result<Option<(Digest, SourceBundle)>, Error> {
        let Some(bytes) = self.bytes(name, pin)? else {
            return Ok(None);
        };
        Ok(Some((digest_of(&bytes), decode_bundle(&bytes)?)))
    }
}

/// One local package as the resolver sees it: the root project, or a package
/// reached through a path dependency.
#[derive(Debug, Clone, Copy)]
pub struct Site<'a> {
    /// The name the package gives itself.
    pub name: &'a str,
    /// Its directory, whose `vendor` directory is searched.
    pub root: Option<&'a Path>,
    /// The package names of its path dependencies.
    pub local_needs: &'a [String],
    /// Its manifest dependencies.
    pub dependencies: &'a [Dependency],
}

/// The local packages of `project`, the project itself first.
#[must_use]
pub fn sites(project: &Project) -> Vec<Site<'_>> {
    let root = Site {
        name: &project.name,
        root: Some(&project.root),
        local_needs: &project.local_needs,
        dependencies: &project.dependencies,
    };
    let locals = project.locals.iter().map(|local| Site {
        name: &local.name,
        root: Some(&local.root),
        local_needs: &local.local_needs,
        dependencies: &local.dependencies,
    });
    std::iter::once(root).chain(locals).collect()
}

struct Want {
    name: String,
    pin: String,
    origin: SourceBundleOrigin,
}

struct Held {
    name: String,
    named: bool,
    origin: SourceBundleOrigin,
    digest: Digest,
    modules: BTreeMap<String, String>,
}

/// Resolve the pinned packages of a build into module roots, every package
/// after the ones it needs.
///
/// The first site is the root project. Its hash and git dependencies must
/// stand in `lock`; a git dependency is also checked against the signed index.
/// The pins of every other package are followed by digest alone, since the
/// digest of the bundle that names them already covers them.
///
/// # Errors
/// Fails when a root dependency is not locked or the lock disagrees with the
/// manifest, a bundle's bytes do not hash to its pin, a bundle is malformed, or
/// the packages found cannot be built together.
pub fn resolve_roots(
    lock: &Lock,
    sites: &[Site<'_>],
    store_root: &Path,
    flags: &DynFlags,
) -> Result<Vec<Root>, Error> {
    lock.validate_current_scheme()?;
    let store = Store::open_or_create(store_root)?;
    let shelf = Shelf {
        dirs: sites
            .iter()
            .filter_map(|site| site.root)
            .map(|root| root.join(VENDOR_DIR))
            .collect(),
        store: &store,
    };

    let mut drafts: Vec<(Package, bool)> = Vec::new();
    let mut queue = VecDeque::new();
    for (index, site) in sites.iter().enumerate() {
        let mut needs: Vec<Need> = site
            .local_needs
            .iter()
            .map(|name| Need {
                name: name.clone(),
                pin: String::new(),
            })
            .collect();
        for dep in site.dependencies {
            let Some((pin, origin)) = locked_pin(lock, dep, index == 0, store_root, flags)? else {
                continue;
            };
            needs.push(Need {
                name: dep.name.clone(),
                pin: pin.clone(),
            });
            queue.push_back(Want {
                name: dep.name.clone(),
                pin,
                origin,
            });
        }
        drafts.push((local_package(site.name, needs), false));
    }
    if queue.is_empty() {
        return Ok(Vec::new());
    }

    let mut held: BTreeMap<String, Held> = BTreeMap::new();
    let mut aliases = BTreeSet::new();
    while let Some(want) = queue.pop_front() {
        if !held.contains_key(&want.pin) {
            let Some((digest, bundle)) = shelf.fetch(&want.name, &want.pin)? else {
                continue;
            };
            let named = bundle.manifest.is_some();
            if let Some(manifest) = bundle.manifest {
                let needs: Vec<Need> = manifest
                    .pins
                    .into_iter()
                    .map(|(name, pin)| Need { name, pin })
                    .collect();
                for need in &needs {
                    queue.push_back(Want {
                        name: need.name.clone(),
                        pin: need.pin.clone(),
                        origin: SourceBundleOrigin::HashPin,
                    });
                }
                let package = Package {
                    name: manifest.name.clone(),
                    id: want.pin.clone(),
                    runtime: manifest.std_root,
                    needs,
                };
                drafts.push((package, true));
            }
            held.insert(
                want.pin.clone(),
                Held {
                    name: want.name.clone(),
                    named,
                    origin: want.origin,
                    digest,
                    modules: bundle.modules,
                },
            );
        }
        // A bare module table names no package, so it answers to whatever name a
        // dependency gives it.
        if !held[&want.pin].named && aliases.insert((want.name.clone(), want.pin.clone())) {
            let mut package = local_package(&want.name, Vec::new());
            package.id = want.pin;
            drafts.push((package, false));
        }
    }

    let runtime = if drafts.iter().any(|(_, dated)| *dated) {
        effective_std(lock)?
    } else {
        String::new()
    };
    let packages: Vec<Package> = drafts
        .into_iter()
        .map(|(mut package, dated)| {
            if !dated {
                package.runtime.clone_from(&runtime);
            }
            package
        })
        .collect();
    let world = World { runtime, packages };
    let order = judge(&world).map_err(|refusal| Error::ResolvePackage(explain(&refusal)))?;

    let mut roots = Vec::new();
    for name in order {
        let pins = world
            .packages
            .iter()
            .filter(|package| package.name == name && !package.id.is_empty());
        for package in pins {
            if let Some(bundle) = held.remove(&package.id) {
                let name = if bundle.named { &name } else { &bundle.name };
                roots.push(Root::identified_source_bundle(
                    super::package_source_label(name, &package.id),
                    SourceBundleIdentity::package_with_origin(
                        name,
                        bundle.origin,
                        HASH_SCHEME,
                        bundle.digest,
                    ),
                    bundle.modules,
                ));
            }
        }
    }
    Ok(roots)
}

fn local_package(name: &str, needs: Vec<Need>) -> Package {
    Package {
        name: name.to_string(),
        id: String::new(),
        runtime: String::new(),
        needs,
    }
}

// The standard library root a project builds against: the one its lock pins, or
// the one this compiler embeds.
fn effective_std(lock: &Lock) -> Result<String, Error> {
    match lock.std_root() {
        Some(pinned) => Ok(pinned.to_string()),
        None => Ok(stdlib_root()?.into_string()),
    }
}

// What a refusal means for someone at a terminal: the judgment, then the way out.
fn explain(refusal: &Refusal) -> String {
    match refusal {
        Refusal::Missing { pin, .. } if !pin.is_empty() => format!(
            "{refusal}: no bundle for it in a `{VENDOR_DIR}` directory or the package store"
        ),
        Refusal::Stale { name, .. } => {
            format!("{refusal}; bundle it again with `prism pkg vendor {name} <DIR>`")
        }
        _ => refusal.to_string(),
    }
}

// The digest a store-served dependency is pinned to. The root project's entries
// must agree with the lock; a git entry is authenticated by the signed index.
fn locked_pin(
    lock: &Lock,
    dep: &Dependency,
    is_root: bool,
    store_root: &Path,
    flags: &DynFlags,
) -> Result<Option<(String, SourceBundleOrigin)>, Error> {
    match &dep.source {
        DepSource::Path(_) => Ok(None),
        DepSource::Hash(hex) => {
            if is_root {
                let entry = locked_dependency(lock, dep)?;
                if entry.hash.as_str() != hex {
                    return Err(Error::ResolvePackage(format!(
                        "dependency `{}` is pinned to {} in prism.lock but {} in the manifest",
                        dep.name, entry.hash, hex
                    )));
                }
            }
            Ok(Some((hex.clone(), SourceBundleOrigin::HashPin)))
        }
        DepSource::Git { url, version } => {
            let entry = locked_dependency(lock, dep)?;
            let signed = signed_index_pointer(url, &dep.name, version, store_root, flags)?;
            if signed.scheme != entry.scheme {
                return Err(Error::ResolvePackage(format!(
                    "signed index points {}@{} under scheme {}, but prism.lock pins {}",
                    dep.name, version, signed.scheme, entry.scheme
                )));
            }
            if signed.root != entry.hash {
                return Err(Error::ResolvePackage(format!(
                    "signed index points {}@{} at {}, but prism.lock pins {}",
                    dep.name, version, signed.root, entry.hash
                )));
            }
            Ok(Some((
                entry.hash.to_string(),
                SourceBundleOrigin::Git(url.clone()),
            )))
        }
    }
}

fn locked_dependency<'a>(lock: &'a Lock, dep: &Dependency) -> Result<&'a LockEntry, Error> {
    let entry = lock.get(&dep.name).ok_or_else(|| {
        Error::ResolvePackage(format!(
            "dependency `{}` is not pinned in prism.lock; run `prism add` or update the lockfile",
            dep.name
        ))
    })?;
    if entry.source != dep.source {
        return Err(Error::ResolvePackage(format!(
            "dependency `{}` source changed since prism.lock was written",
            dep.name
        )));
    }
    Ok(entry)
}

/// The name a bundle pinned to `pin` gives itself, when it is at hand in
/// `project_root`'s `vendor` directory or the store and says so.
#[must_use]
pub fn bundle_name(project_root: &Path, store: &Store, pin: &str) -> Option<String> {
    let shelf = Shelf {
        dirs: vec![project_root.join(VENDOR_DIR)],
        store,
    };
    let (_, bundle) = shelf.fetch(pin, pin).ok()??;
    bundle.manifest.map(|manifest| manifest.name)
}

/// One row of a license audit: a package's name, version and license.
pub type Audited = (String, String, License);

/// The name, version and license of every package pinned beneath `pin`, read
/// from the bundles in `vendor_dir`. `None` when a bundle is not there or does
/// not describe itself, so the audit can fail closed.
///
/// # Errors
/// Fails when a bundle is damaged or its license is not a known identifier.
pub fn vendored_licenses(
    vendor_dir: &Path,
    name: &str,
    pin: &str,
) -> Result<Option<Vec<Audited>>, Error> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::from([(name.to_string(), pin.to_string())]);
    while let Some((name, pin)) = queue.pop_front() {
        if !is_digest(&pin) || !seen.insert(pin.clone()) {
            continue;
        }
        let bytes = match fs::read(bundle_path(vendor_dir, &pin)) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(Error::Io(e)),
        };
        let got = digest_of(&bytes);
        if got.as_str() != pin {
            return Err(Error::ResolvePackage(format!(
                "dependency `{name}` source bundle hash mismatch: pinned to {pin}, {} contains \
                 {got}",
                vendor_dir.display()
            )));
        }
        let Some(manifest) = decode_bundle(&bytes)?.manifest else {
            return Ok(None);
        };
        let license = manifest
            .license
            .parse::<License>()
            .map_err(|msg| Error::ResolvePackage(format!("dependency `{name}` license: {msg}")))?;
        out.push((manifest.name, manifest.version, license));
        queue.extend(manifest.pins);
    }
    Ok(Some(out))
}

/// One package turned into a bundle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bundled {
    /// The package name.
    pub name: String,
    /// The package version.
    pub version: String,
    /// The digest of `bytes`, which is the pin.
    pub pin: String,
    /// The encoded bundle.
    pub bytes: Vec<u8>,
}

/// Bundle `package` and every local package it needs, each one after the ones it
/// needs, so `package` itself comes last.
///
/// A local package becomes a pin on its own bundle. A hash pin is carried over
/// as it stands. A git dependency has no digest of its own to carry and is
/// refused.
///
/// # Errors
/// Fails when a source file cannot be read, a package depends on a git
/// reference, or a package field cannot be written in a bundle header.
pub fn bundle_tree(package: &Project, std_root: &str) -> Result<Vec<Bundled>, Error> {
    struct Unit<'a> {
        name: &'a str,
        version: &'a str,
        license: &'a License,
        src_dir: &'a Path,
        local_needs: &'a [String],
        dependencies: &'a [Dependency],
    }
    let mut todo: Vec<Unit<'_>> = package
        .locals
        .iter()
        .map(|local| Unit {
            name: &local.name,
            version: &local.version,
            license: &local.license,
            src_dir: &local.src_dir,
            local_needs: &local.local_needs,
            dependencies: &local.dependencies,
        })
        .collect();
    todo.push(Unit {
        name: &package.name,
        version: &package.version,
        license: &package.license,
        src_dir: &package.src_dir,
        local_needs: &package.local_needs,
        dependencies: &package.dependencies,
    });

    let mut done: BTreeMap<&str, String> = BTreeMap::new();
    let mut out = Vec::new();
    while !todo.is_empty() {
        let Some(at) = todo.iter().position(|unit| {
            unit.local_needs
                .iter()
                .all(|need| done.contains_key(need.as_str()))
        }) else {
            return Err(Error::ResolvePackage(format!(
                "dependency cycle through `{}`",
                todo[0].name
            )));
        };
        let unit = todo.remove(at);
        let mut pins: BTreeMap<String, String> = unit
            .local_needs
            .iter()
            .map(|need| (need.clone(), done[need.as_str()].clone()))
            .collect();
        for dep in unit.dependencies {
            match &dep.source {
                DepSource::Path(_) => {}
                DepSource::Hash(hex) => {
                    pins.insert(dep.name.clone(), hex.clone());
                }
                DepSource::Git { .. } => {
                    return Err(Error::ResolvePackage(format!(
                        "package `{}` depends on `{}` through a git reference, which a bundle \
                         cannot carry; pin it by hash",
                        unit.name, dep.name
                    )));
                }
            }
        }
        let manifest = BundleManifest {
            name: unit.name.to_string(),
            version: unit.version.to_string(),
            license: unit.license.to_string(),
            std_root: std_root.to_string(),
            pins,
        };
        let bytes = encode_package_bundle(&manifest, read_modules(unit.src_dir)?)?;
        let pin = digest_of(&bytes).into_string();
        done.insert(unit.name, pin.clone());
        out.push(Bundled {
            name: manifest.name,
            version: manifest.version,
            pin,
            bytes,
        });
    }
    Ok(out)
}

// Every `.pr` file beneath `src_dir` under its dotted module name.
fn read_modules(src_dir: &Path) -> Result<BTreeMap<String, String>, Error> {
    let mut modules = BTreeMap::new();
    let mut work = vec![(src_dir.to_path_buf(), String::new())];
    while let Some((dir, prefix)) = work.pop() {
        for entry in fs::read_dir(&dir)? {
            let path = entry?.path();
            let Some(stem) = path.file_stem().and_then(|stem| stem.to_str()) else {
                continue;
            };
            let dotted = format!("{prefix}{stem}");
            if path.is_dir() {
                work.push((path, format!("{dotted}.")));
            } else if path.extension().is_some_and(|ext| ext == "pr") {
                modules.insert(dotted, fs::read_to_string(&path)?);
            }
        }
    }
    Ok(modules)
}

/// `prism pkg vendor <NAME> [DIR]`: make a dependency available offline.
///
/// With a directory, or when the manifest names the dependency by path, the
/// package there is bundled together with every local package it needs. The
/// bundles are written to the project's `vendor` directory and the dependency
/// is pinned to the digest of its bundle. A dependency already pinned by hash
/// has its bundles copied into `vendor` from the package store.
///
/// # Errors
/// Fails outside a project, when the dependency is unknown or a git reference,
/// when the directory holds another package, or when a pin beneath the package
/// has no bundle at hand.
pub fn vendor(name: &str, from: Option<&Path>, cfg: &Config) -> Result<String, Error> {
    let root = project_root(Path::new("."))?;
    let manifest_path = project::manifest_in(&root);
    let manifest = Manifest::load(&manifest_path)?;
    let entry = manifest.dependencies.iter().find(|dep| dep.name == name);
    let store = Store::open_or_create(resolve_store_path(cfg.flags().store_path.as_deref()))?;
    let vendor_dir = root.join(VENDOR_DIR);

    let source_dir = match (from, entry.map(|dep| &dep.source)) {
        (Some(dir), _) => dir.to_path_buf(),
        (None, Some(DepSource::Path(rel))) => root.join(rel),
        (None, Some(DepSource::Hash(pin))) => {
            let shelf = Shelf {
                dirs: vec![vendor_dir.clone()],
                store: &store,
            };
            let count = carry(
                &shelf,
                &vendor_dir,
                name,
                &[(name.to_string(), pin.clone())],
            )?;
            return Ok(format!(
                "`{name}` is pinned to {pin}\n  {} written to {VENDOR_DIR}/",
                counted(count)
            ));
        }
        (None, Some(DepSource::Git { .. })) => {
            return Err(Error::ResolvePackage(format!(
                "`{name}` is a git dependency, which the signed index resolves; name the \
                 directory that holds the package to vendor it"
            )));
        }
        (None, None) => {
            return Err(Error::ResolvePackage(format!(
                "no dependency named `{name}`; name the directory that holds the package to \
                 vendor it"
            )));
        }
    };

    let package = project::load_project(&source_dir)?;
    if package.name != name {
        return Err(Error::ResolvePackage(format!(
            "`{}` holds package `{}`, not `{name}`",
            source_dir.display(),
            package.name
        )));
    }
    let mut lock = load_lock(&root)?;
    let bundles = bundle_tree(&package, &effective_std(&lock)?)?;
    let Some(top) = bundles.last() else {
        return Err(Error::ResolvePackage(format!(
            "package `{name}` produced no bundle"
        )));
    };
    let pin = top.pin.clone();

    // Pins the package tree carries from elsewhere must come along, or the
    // vendored package would not build offline.
    let made: BTreeSet<&str> = bundles.iter().map(|bundle| bundle.pin.as_str()).collect();
    let mut carried = Vec::new();
    for bundle in &bundles {
        if let Some(described) = decode_bundle(&bundle.bytes)?.manifest {
            carried.extend(
                described
                    .pins
                    .into_iter()
                    .filter(|(_, pin)| !made.contains(pin.as_str())),
            );
        }
    }
    let shelf = Shelf {
        dirs: std::iter::once(&package.root)
            .chain(package.locals.iter().map(|local| &local.root))
            .chain([&root])
            .map(|dir| dir.join(VENDOR_DIR))
            .collect(),
        store: &store,
    };
    fs::create_dir_all(&vendor_dir)?;
    let extra = carry(&shelf, &vendor_dir, name, &carried)?;
    for bundle in &bundles {
        atomic_write(&bundle_path(&vendor_dir, &bundle.pin), &bundle.bytes)?;
    }

    let source = DepSource::Hash(pin.clone());
    lock.set(LockEntry {
        name: name.to_string(),
        scheme: HASH_SCHEME.to_string(),
        hash: Digest::parse(pin.as_str())
            .map_err(|e| Error::ResolvePackage(format!("dependency `{name}`: {e}")))?,
        source: source.clone(),
    });
    let next_lock = lock.render()?;
    let mut report = format!(
        "vendored `{name}` {} as {pin}\n  {} written to {VENDOR_DIR}/",
        top.version,
        counted(bundles.len() + extra)
    );
    let text = fs::read_to_string(&manifest_path)?;
    let format = Format::of(&manifest_path);
    match with_dependency(format, &text, name, &source) {
        Ok(edited) => {
            atomic_write(&manifest_path, edited.as_bytes())?;
            if let Err(error) = atomic_write(&root.join(LOCKFILE), next_lock.as_bytes()) {
                atomic_write(&manifest_path, text.as_bytes())?;
                return Err(Error::Io(error));
            }
            let _ = write!(report, "\n  pinned in {} and {LOCKFILE}", format.file());
        }
        // The bundles are on the shelf and the lock holds the pin, so the one
        // step left is the author's.
        Err(unedited) => {
            atomic_write(&root.join(LOCKFILE), next_lock.as_bytes())?;
            let _ = write!(report, "\n  pinned in {LOCKFILE}; {}", unedited.advice());
        }
    }
    Ok(report)
}

fn counted(bundles: usize) -> String {
    if bundles == 1 {
        "1 bundle".to_string()
    } else {
        format!("{bundles} bundles")
    }
}

// Copy the bundles behind `pins`, and behind every pin they name in turn, into
// `vendor_dir`. Returns how many were written.
fn carry(
    shelf: &Shelf<'_>,
    vendor_dir: &Path,
    wanted_by: &str,
    pins: &[(String, String)],
) -> Result<usize, Error> {
    let mut seen = BTreeSet::new();
    let mut queue: VecDeque<(String, String)> = pins.iter().cloned().collect();
    let mut written = 0;
    while let Some((name, pin)) = queue.pop_front() {
        if !seen.insert(pin.clone()) {
            continue;
        }
        let Some(bytes) = shelf.bytes(&name, &pin)? else {
            return Err(Error::ResolvePackage(format!(
                "cannot vendor `{wanted_by}`: `{name}` is pinned to {pin}, and no bundle for it \
                 is in a `{VENDOR_DIR}` directory or the package store"
            )));
        };
        let target = bundle_path(vendor_dir, &pin);
        if !target.exists() {
            fs::create_dir_all(vendor_dir)?;
            atomic_write(&target, &bytes)?;
        }
        written += 1;
        if let Some(manifest) = decode_bundle(&bytes)?.manifest {
            queue.extend(manifest.pins);
        }
    }
    Ok(written)
}
