//! Project manifest (`prism.pr` or `prism.toml`) discovery and parsing.
//!
//! A project is a directory holding a manifest and a source tree under `src/`.
//! Module dotted paths resolve from the source root, not from the entry file's
//! own directory, so an entry nested anywhere under `src/` still sees the same
//! module namespace.
//!
//! A directory holding both manifests is described by `prism.pr` alone:
//! `prism.toml` is read only when `prism.pr` is absent, and a `prism.pr` that
//! does not check is an error, never a reason to try the other file.

pub mod schema;

use std::collections::BTreeSet;
use std::fmt;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use crate::core::HASH_SCHEME;
use crate::error::Error;
use crate::flags::DynFlags;

pub use schema::{Flag, Format, Level, Lint, Schema, Setting, Source};

/// The TOML manifest filename, read when a package has no `prism.pr`.
pub(crate) const MANIFEST: &str = "prism.toml";

/// The typed manifest filename a package is described by when it has one.
pub(crate) const TYPED_MANIFEST: &str = "prism.pr";

/// The lockfile filename beside that manifest, pinning every dependency.
pub(crate) const LOCKFILE: &str = "prism.lock";

/// Separator between the hash scheme and the hex digest in a bare hash-pin
/// dependency (`<scheme>:<hex>`). The scheme itself is never re-spelled here; it
/// is [`HASH_SCHEME`], so a pin string and every store key agree on one tag.
const HASH_PIN_SEP: char = ':';

/// One supported SPDX license identifier.
///
/// Prism deliberately accepts a single identifier rather than a free-form SPDX
/// expression. That keeps dependency-license audits finite and typo-proof.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum License {
    /// `MIT`.
    Mit,
    /// `MIT-0`.
    Mit0,
    /// `Apache-2.0`.
    Apache2,
    /// `Apache-2.0 WITH LLVM-exception`.
    Apache2WithLlvmException,
    /// `BSD-2-Clause`.
    Bsd2Clause,
    /// `BSD-3-Clause`.
    Bsd3Clause,
    /// `GPL-2.0-only`.
    Gpl2Only,
    /// `GPL-2.0-or-later`.
    Gpl2OrLater,
    /// `GPL-3.0-only`.
    Gpl3Only,
    /// `GPL-3.0-or-later`.
    Gpl3OrLater,
    /// `LGPL-2.1-only`.
    Lgpl21Only,
    /// `LGPL-2.1-or-later`.
    Lgpl21OrLater,
    /// `LGPL-3.0-only`.
    Lgpl3Only,
    /// `LGPL-3.0-or-later`.
    Lgpl3OrLater,
    /// `AGPL-3.0-only`.
    Agpl3Only,
    /// `AGPL-3.0-or-later`.
    Agpl3OrLater,
    /// `MPL-2.0`.
    Mpl2,
    /// `EPL-2.0`.
    Epl2,
    /// `CDDL-1.0`.
    Cddl1,
    /// `ISC`.
    Isc,
    /// `Zlib`.
    Zlib,
    /// `BSL-1.0`.
    Bsl1,
    /// `CC0-1.0`.
    Cc0,
    /// `Unlicense`.
    Unlicense,
}

impl License {
    /// The canonical SPDX spelling written to manifests and audit reports.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Mit => "MIT",
            Self::Mit0 => "MIT-0",
            Self::Apache2 => "Apache-2.0",
            Self::Apache2WithLlvmException => "Apache-2.0 WITH LLVM-exception",
            Self::Bsd2Clause => "BSD-2-Clause",
            Self::Bsd3Clause => "BSD-3-Clause",
            Self::Gpl2Only => "GPL-2.0-only",
            Self::Gpl2OrLater => "GPL-2.0-or-later",
            Self::Gpl3Only => "GPL-3.0-only",
            Self::Gpl3OrLater => "GPL-3.0-or-later",
            Self::Lgpl21Only => "LGPL-2.1-only",
            Self::Lgpl21OrLater => "LGPL-2.1-or-later",
            Self::Lgpl3Only => "LGPL-3.0-only",
            Self::Lgpl3OrLater => "LGPL-3.0-or-later",
            Self::Agpl3Only => "AGPL-3.0-only",
            Self::Agpl3OrLater => "AGPL-3.0-or-later",
            Self::Mpl2 => "MPL-2.0",
            Self::Epl2 => "EPL-2.0",
            Self::Cddl1 => "CDDL-1.0",
            Self::Isc => "ISC",
            Self::Zlib => "Zlib",
            Self::Bsl1 => "BSL-1.0",
            Self::Cc0 => "CC0-1.0",
            Self::Unlicense => "Unlicense",
        }
    }
}

impl fmt::Display for License {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for License {
    type Err = String;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        match value {
            "MIT" => Ok(Self::Mit),
            "MIT-0" => Ok(Self::Mit0),
            "Apache-2.0" => Ok(Self::Apache2),
            "Apache-2.0 WITH LLVM-exception" => Ok(Self::Apache2WithLlvmException),
            "BSD-2-Clause" => Ok(Self::Bsd2Clause),
            "BSD-3-Clause" => Ok(Self::Bsd3Clause),
            "GPL-2.0-only" => Ok(Self::Gpl2Only),
            "GPL-2.0-or-later" => Ok(Self::Gpl2OrLater),
            "GPL-3.0-only" => Ok(Self::Gpl3Only),
            "GPL-3.0-or-later" => Ok(Self::Gpl3OrLater),
            "LGPL-2.1-only" => Ok(Self::Lgpl21Only),
            "LGPL-2.1-or-later" => Ok(Self::Lgpl21OrLater),
            "LGPL-3.0-only" => Ok(Self::Lgpl3Only),
            "LGPL-3.0-or-later" => Ok(Self::Lgpl3OrLater),
            "AGPL-3.0-only" => Ok(Self::Agpl3Only),
            "AGPL-3.0-or-later" => Ok(Self::Agpl3OrLater),
            "MPL-2.0" => Ok(Self::Mpl2),
            "EPL-2.0" => Ok(Self::Epl2),
            "CDDL-1.0" => Ok(Self::Cddl1),
            "ISC" => Ok(Self::Isc),
            "Zlib" => Ok(Self::Zlib),
            "BSL-1.0" => Ok(Self::Bsl1),
            "CC0-1.0" => Ok(Self::Cc0),
            "Unlicense" => Ok(Self::Unlicense),
            _ => Err(format!("unsupported SPDX license identifier `{value}`")),
        }
    }
}

/// Render a content hash as a bare hash-pin dependency string,
/// `<HASH_SCHEME>:<hex>`. The one place the pin surface syntax is spelled.
#[must_use]
pub fn hash_pin(hex: &str) -> String {
    format!("{HASH_SCHEME}{HASH_PIN_SEP}{hex}")
}

/// The hex digest of a bare hash-pin string `<HASH_SCHEME>:<hex>`.
///
/// `None` when the string is not a pin under the canonical scheme (a plain path
/// string, or a pin under some other scheme this build does not speak). The
/// inverse of [`hash_pin`].
#[must_use]
pub fn parse_hash_pin(s: &str) -> Option<&str> {
    let (scheme, hex) = s.split_once(HASH_PIN_SEP)?;
    let hex_ok = !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit());
    (scheme == HASH_SCHEME && hex_ok).then_some(hex)
}

/// A parsed manifest, the same value from either format. As `prism.toml`:
///
/// ```toml
/// [package]
/// name = "myproj"
/// version = "0.1.0"
/// authors = ["A. Developer <dev@example.com>"]
/// maintainers = ["dev@example.com"]
/// license = "MIT"
/// description = "What the package provides."
///
/// [bin]
/// entry = "src/main.pr"
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Manifest {
    pub name: String,
    /// Required package release label. It is metadata, not dependency identity:
    /// builds and locks still resolve packages by content hash.
    pub version: String,
    /// Required package authors, in display form (`Name <email>` by convention).
    pub authors: Vec<String>,
    /// Required current maintainer contacts.
    pub maintainers: Vec<String>,
    /// Required license from Prism's supported SPDX identifier set.
    pub license: License,
    /// Optional package summary rendered at the top of generated API docs.
    pub description: Option<String>,
    /// Optional project and support URLs.
    pub homepage: Option<String>,
    /// Optional issue-tracker URL.
    pub issues: Option<String>,
    /// Optional published API-documentation URL.
    pub online_doc: Option<String>,
    /// Optional source repository, conventionally a `git+https` URL.
    pub repo: Option<String>,
    /// Optional package-relative documentation and legal files.
    pub changes_files: Vec<PathBuf>,
    /// Optional package-relative license files.
    pub license_files: Vec<PathBuf>,
    /// Optional package-relative readme files.
    pub readme_files: Vec<PathBuf>,
    /// `[bin] entry`, relative to the project root.
    pub entry: PathBuf,
    /// Module root, relative to the project root (`[package] src`, default `src`).
    pub src_dir: PathBuf,
    /// Optional `[package] prelude`, a path (relative to the root) whose contents
    /// replace the built-in prelude for this project. Absent uses the built-in.
    pub prelude: Option<PathBuf>,
    /// `[dependencies]` entries: each maps a dependency name to where its code
    /// comes from (a local path, a git release named by an opaque tag, or a bare
    /// content-hash pin).
    pub dependencies: Vec<Dependency>,
    /// The package's lint levels by rule code (`[lints.prism]`), in rule order.
    pub lints: Vec<Lint>,
    /// The package's compiler flags (`[flags]`), in flag order.
    pub flags: Vec<Flag>,
}

/// One `[dependencies]` entry: a name and the source its code resolves from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dependency {
    pub name: String,
    pub source: DepSource,
}

/// Where a dependency's code comes from.
///
/// Every form resolves to a single content hash before a build; the three differ
/// only in how that hash is named. A version is always an opaque label, never a
/// range: coexistence is by hash, so there is nothing to solve.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DepSource {
    /// A local path dependency: another Prism project whose modules resolve under
    /// its own source root. `path` is relative to the depending project's root.
    Path(PathBuf),
    /// A git-hosted release at `url`, pinned to the opaque tag `version`. The URL
    /// and tag are the package identity the signed index maps to a root hash; the
    /// tag carries no range or ordering semantics.
    Git { url: String, version: String },
    /// A fully explicit content-hash pin (the hex digest under [`HASH_SCHEME`]).
    /// Terminal: the hash is the identity, so nothing about it is re-resolved.
    Hash(String),
}

impl Manifest {
    /// Parse the text of a `prism.toml`.
    ///
    /// # Errors
    /// Fails on malformed TOML, missing or ill-typed required package metadata,
    /// an ill-typed optional metadata field, or a missing `[bin] entry`.
    pub fn parse(text: &str) -> Result<Self, Error> {
        Self::read(Format::Toml, text)
    }

    /// Read manifest text written in `format`.
    ///
    /// # Errors
    /// Fails when the text is not a valid manifest of that format. The message
    /// names the manifest file.
    pub fn read(format: Format, text: &str) -> Result<Self, Error> {
        let schema = match format {
            Format::Toml => Schema::from_toml(text),
            Format::Typed => Schema::from_typed(text),
        };
        schema
            .and_then(Self::from_schema)
            .map_err(|why| Error::ResolveProject(format!("{}: {why}", format.file())))
    }

    /// Read the manifest file at `path`, in the format its name selects.
    ///
    /// # Errors
    /// Fails when the file cannot be read or is not a valid manifest.
    pub fn load(path: &Path) -> Result<Self, Error> {
        let text = std::fs::read_to_string(path)?;
        Self::read(Format::of(path), &text)
    }

    /// The manifest a schema value describes. Dependencies, lints and flags are
    /// put in name order, so the order a `prism.pr` lists them in carries no
    /// meaning a `prism.toml` could not express.
    ///
    /// # Errors
    /// Fails on an unsupported license or a pin that is not `<scheme>:<hex>`.
    pub fn from_schema(schema: Schema) -> Result<Self, String> {
        let license = License::from_str(&schema.license)?;
        let paths = |files: Vec<String>| files.into_iter().map(PathBuf::from).collect();
        let mut dependencies = (schema.dependencies.into_iter())
            .map(|dep| {
                let source = match dep.source {
                    Source::Local { path } => DepSource::Path(PathBuf::from(path)),
                    Source::Git { url, tag } => DepSource::Git { url, version: tag },
                    Source::Pinned { pin } => parse_hash_pin(&pin)
                        .map(|hex| DepSource::Hash(hex.to_string()))
                        .ok_or_else(|| {
                            format!(
                                "dependency `{}` pin must be written `{HASH_SCHEME}:<hex>`",
                                dep.name
                            )
                        })?,
                };
                Ok(Dependency {
                    name: dep.name,
                    source,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        dependencies.sort_by(|a, b| a.name.cmp(&b.name));
        let (mut lints, mut flags) = (schema.lints, schema.flags);
        lints.sort_by(|a, b| a.rule.cmp(&b.rule));
        flags.sort_by(|a, b| a.flag.cmp(&b.flag));
        Ok(Self {
            name: schema.name,
            version: schema.version,
            authors: schema.authors,
            maintainers: schema.maintainers,
            license,
            description: schema.description,
            homepage: schema.homepage,
            issues: schema.issues,
            online_doc: schema.online_doc,
            repo: schema.repo,
            changes_files: paths(schema.changes_files),
            license_files: paths(schema.license_files),
            readme_files: paths(schema.readme_files),
            entry: PathBuf::from(schema.entry),
            src_dir: PathBuf::from(schema.source_dir),
            prelude: schema.prelude.map(PathBuf::from),
            dependencies,
            lints,
            flags,
        })
    }

    /// The `[flags]` table this manifest's flags spell, as the flag reader takes it.
    #[must_use]
    pub fn flag_table(&self) -> toml::Table {
        (self.flags.iter())
            .map(|flag| (flag.flag.clone(), flag.setting.to_toml()))
            .collect()
    }
}

/// The manifest that describes the package in `dir`: its `prism.pr` when it has
/// one, otherwise `prism.toml`, whether or not that file exists.
#[must_use]
pub fn manifest_in(dir: &Path) -> PathBuf {
    if has_typed_manifest(dir) {
        dir.join(TYPED_MANIFEST)
    } else {
        dir.join(MANIFEST)
    }
}

// A file named exactly `prism.pr`. The directory listing settles the spelling,
// since a case-insensitive filesystem would let a root module `Prism.pr` pass
// for the manifest.
fn has_typed_manifest(dir: &Path) -> bool {
    let listed = if dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        dir
    };
    dir.join(TYPED_MANIFEST).is_file()
        && std::fs::read_dir(listed).is_ok_and(|entries| {
            entries
                .flatten()
                .any(|entry| entry.file_name() == TYPED_MANIFEST)
        })
}

/// The manifest file of the package in `dir`, if it has one.
#[must_use]
pub fn existing_manifest(dir: &Path) -> Option<PathBuf> {
    Some(manifest_in(dir)).filter(|path| path.is_file())
}

/// Whether `name` is one of the two manifest filenames.
#[must_use]
pub fn is_manifest_name(name: &std::ffi::OsStr) -> bool {
    name == MANIFEST || name == TYPED_MANIFEST
}

/// A located project: the manifest resolved against its root directory.
#[derive(Debug, Clone)]
pub struct Project {
    pub root: PathBuf,
    pub name: String,
    /// Package release and ownership metadata from `[package]`.
    pub version: String,
    /// Package authors from `[package]`.
    pub authors: Vec<String>,
    /// Current maintainer contacts from `[package]`.
    pub maintainers: Vec<String>,
    /// Validated SPDX license identifier from `[package]`.
    pub license: License,
    /// The optional `[package] description`, used by package-facing tools.
    pub description: Option<String>,
    /// Optional project homepage.
    pub homepage: Option<String>,
    /// Optional issue tracker.
    pub issues: Option<String>,
    /// Optional published documentation.
    pub online_doc: Option<String>,
    /// Optional source repository.
    pub repo: Option<String>,
    /// Located changelog files, resolved against the project root.
    pub changes_files: Vec<PathBuf>,
    /// Located license files, resolved against the project root.
    pub license_files: Vec<PathBuf>,
    /// Located readme files, resolved against the project root.
    pub readme_files: Vec<PathBuf>,
    /// The base for module resolution (`root/src`).
    pub src_dir: PathBuf,
    /// The program to compile (`root/<entry>`).
    pub entry: PathBuf,
    /// A project-supplied prelude file (`root/<prelude>`) that replaces the
    /// built-in one, or `None` to use the built-in prelude.
    pub prelude: Option<PathBuf>,
    /// The source root of each path dependency, resolved against this project's
    /// root and that dependency's own manifest (its `src_dir`). These extend the
    /// module search path, so a dependency's modules resolve under its own root.
    pub dep_src_dirs: Vec<PathBuf>,
    /// The manifest dependencies in source order. Path dependencies are already
    /// expanded into `dep_src_dirs`; hash and git dependencies are resolved from
    /// the package store by the CLI build path.
    pub dependencies: Vec<Dependency>,
    /// The package names of this project's own path dependencies.
    pub local_needs: Vec<String>,
    /// Every package reached through path dependencies, this one excluded.
    pub locals: Vec<LocalPackage>,
}

/// A package reached through a path dependency: what the offline resolver and
/// the bundler need to know about it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalPackage {
    /// The name the package gives itself.
    pub name: String,
    /// Its version.
    pub version: String,
    /// Its license.
    pub license: License,
    /// Its directory, canonical where the filesystem allows.
    pub root: PathBuf,
    /// The base of its modules.
    pub src_dir: PathBuf,
    /// The package names of its own path dependencies.
    pub local_needs: Vec<String>,
    /// Its manifest dependencies in source order.
    pub dependencies: Vec<Dependency>,
}

/// Walk up from `start` looking for the nearest enclosing manifest.
#[must_use]
pub fn find_manifest(start: &Path) -> Option<PathBuf> {
    let dir: &Path = if start.is_file() {
        start.parent()?
    } else {
        start
    };
    dir.ancestors().find_map(existing_manifest)
}

/// Overlay the enclosing project's `[flags]` table onto `base`.
///
/// Walks up from `start` for a manifest and applies only its flags (the manifest
/// precedence layer, below the environment and CLI). For a `prism.toml`, reading
/// the flags is deliberately decoupled from full manifest validity: a bare `prism
/// check file.pr` in a directory whose `prism.toml` carries only `[flags]` (no
/// `[package]`/`[bin]`) still honors those flags. A manifest that cannot be found
/// or read, or whose TOML does not parse, or whose `[flags]` is not a table, leaves
/// `base` untouched (any real structural error is reported by the command's own
/// project load); only a bad value *inside* `[flags]` is surfaced here, so a flag
/// typo is never silently dropped. A `prism.pr` has no partial reading: its flags
/// are those of the project it evaluates to, and one that does not evaluate
/// leaves `base` untouched for the same reason.
#[must_use]
pub fn flag_overrides(start: &Path, base: DynFlags) -> DynFlags {
    let Some(manifest_path) = find_manifest(start) else {
        return base;
    };
    let Ok(text) = std::fs::read_to_string(&manifest_path) else {
        return base;
    };
    let table = match Format::of(&manifest_path) {
        Format::Typed => Manifest::read(Format::Typed, &text)
            .ok()
            .map(|manifest| manifest.flag_table()),
        Format::Toml => text.parse::<toml::Table>().ok().and_then(|table| {
            let flags = table.get("flags").and_then(toml::Value::as_table);
            flags.cloned()
        }),
    };
    let Some(flags_table) = table.as_ref().filter(|table| !table.is_empty()) else {
        return base;
    };
    let mut flags = base;
    if let Err(msg) = flags.apply_toml(flags_table) {
        eprintln!("{msg}");
    }
    flags
}

/// Load the project rooted at `arg`, which may be a project directory or a
/// manifest path.
///
/// # Errors
/// Fails when the manifest cannot be read or is malformed.
pub fn load_project(arg: &Path) -> Result<Project, Error> {
    load_project_rec(arg, &mut Vec::new())
}

/// A file's module search path and prelude, resolved the way `prism check`
/// resolves them.
///
/// A file inside a project (the nearest ancestor directory holding a
/// manifest) sees the project's source tree, its path, hash, and git
/// dependencies, the Std root `prism.lock` pins, and the project's replacement
/// prelude if `[package] prelude` names one. A file outside any project sees
/// its own directory and the built-in prelude.
#[derive(Debug)]
pub struct SearchPath {
    /// The enclosing project, or `None` for a standalone file.
    pub project: Option<Project>,
    /// Module roots, searched in order.
    pub roots: Vec<crate::resolve::Root>,
    /// The text of the project's replacement prelude, when it has one.
    pub prelude: Option<String>,
}

impl SearchPath {
    /// `src` with the effective prelude prepended, ready for the driver.
    #[must_use]
    pub fn with_prelude(&self, src: &str) -> String {
        self.prelude.as_ref().map_or_else(
            || crate::driver::with_prelude(src),
            |p| crate::driver::with_custom_prelude(p, src),
        )
    }
}

/// Resolve the search path for the source file `file`.
///
/// # Errors
/// Fails when the enclosing project's manifest, lockfile, prelude, or a locked
/// dependency cannot be read or does not validate.
pub fn search_path(file: &Path, flags: &DynFlags) -> Result<SearchPath, Error> {
    let dir = file.parent().unwrap_or_else(|| Path::new("."));
    let Some(root) = dir.ancestors().find(|d| existing_manifest(d).is_some()) else {
        return Ok(SearchPath {
            project: None,
            roots: crate::resolve::default_roots(dir),
            prelude: None,
        });
    };
    let project = load_project(root)?;
    let roots = project_search_roots(&project, flags)?;
    let prelude = match &project.prelude {
        Some(p) => Some(std::fs::read_to_string(p).map_err(Error::Io)?),
        None => None,
    };
    Ok(SearchPath {
        project: Some(project),
        roots,
        prelude,
    })
}

/// The directory imports of `file` resolve against.
#[must_use]
pub fn base_of(file: &Path) -> PathBuf {
    file.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
}

/// The search path of a file named on the command line.
///
/// The file's own directory comes first, so a module beside it wins as it
/// always has. A file inside a project then sees what [`search_path`] gives the
/// project's own modules: its source tree, its dependencies, its Std root, and
/// its replacement prelude. That makes any file of a package buildable as an
/// entry, not only the one the manifest names.
///
/// The file is in a project only when the nearest manifest above it loads as
/// one. A manifest that carries nothing but flags, or one that does not load,
/// leaves the file a standalone program; `prism build` is the command that
/// reports what is wrong with a manifest.
#[must_use]
pub fn file_search_path(file: &Path, flags: &DynFlags) -> SearchPath {
    let base = base_of(file);
    let enclosing = std::path::absolute(file)
        .ok()
        .and_then(|path| search_path(&path, flags).ok())
        .filter(|search| search.project.is_some());
    let Some(search) = enclosing else {
        return SearchPath {
            project: None,
            roots: crate::resolve::default_roots(&base),
            prelude: None,
        };
    };
    let own = base.canonicalize().ok();
    let beside = |root: &crate::resolve::Root| matches!(root, crate::resolve::Root::Dir(dir) if own.is_some() && dir.canonicalize().ok() == own);
    let mut roots = vec![crate::resolve::Root::Dir(base)];
    roots.extend(search.roots.into_iter().filter(|root| !beside(root)));
    SearchPath { roots, ..search }
}

/// The module roots of `project`: its source tree, path dependencies,
/// store-served dependencies, and the pinned Std root.
///
/// # Errors
/// Fails when `prism.lock` is malformed or a locked dependency cannot be served.
pub fn project_search_roots(
    project: &Project,
    flags: &DynFlags,
) -> Result<Vec<crate::resolve::Root>, Error> {
    let lock = read_lock(&project.root)?;
    let store_root = crate::store::disk::resolve_store_path(flags.store_path.as_deref());
    let sites = crate::pkg::vendor::sites(project);
    let package_roots = crate::pkg::vendor::resolve_roots(&lock, &sites, &store_root, flags)?;
    let std_root = crate::pkg::stdlib_source_root(&lock, &store_root)?;
    Ok(crate::resolve::project_roots_with_packages_and_std(
        &project.src_dir,
        &project.dep_src_dirs,
        package_roots,
        std_root,
    ))
}

fn read_lock(project_root: &Path) -> Result<crate::pkg::lock::Lock, Error> {
    match std::fs::read_to_string(project_root.join(LOCKFILE)) {
        Ok(text) => {
            let lock = crate::pkg::lock::Lock::parse(&text)?;
            lock.validate_current_scheme()?;
            Ok(lock)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(crate::pkg::lock::Lock::default()),
        Err(e) => Err(Error::Io(e)),
    }
}

/// One package in the transitive dependency-license audit.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DependencyLicense {
    /// Dependency package name.
    pub name: String,
    /// Dependency package version.
    pub version: String,
    /// Validated SPDX license identifier.
    pub license: License,
}

/// Read every transitive path dependency's package license.
///
/// The root package is deliberately omitted: this is the dependency audit used
/// by `prism check --licenses`. A hash dependency is audited from the bundle in
/// the `vendor` directory when that bundle describes its package. Any other
/// stored dependency carries no license, so the command fails closed rather
/// than hiding one.
///
/// # Errors
/// Fails on an invalid manifest, a dependency cycle, or a stored dependency
/// whose license metadata is unavailable.
pub fn dependency_licenses(arg: &Path) -> Result<Vec<DependencyLicense>, Error> {
    let manifest_path = project_manifest(arg);
    let (manifest, root, key) = read_manifest(&manifest_path)?;
    let mut seen = BTreeSet::from([key.clone()]);
    let mut visiting = vec![key];
    let mut licenses = Vec::new();
    visit_dependency_licenses(&manifest, &root, &mut seen, &mut visiting, &mut licenses)?;
    licenses.sort();
    licenses.dedup();
    Ok(licenses)
}

fn visit_dependency_licenses(
    manifest: &Manifest,
    root: &Path,
    seen: &mut BTreeSet<PathBuf>,
    visiting: &mut Vec<PathBuf>,
    licenses: &mut Vec<DependencyLicense>,
) -> Result<(), Error> {
    for dependency in &manifest.dependencies {
        let relative = match &dependency.source {
            DepSource::Path(relative) => relative,
            DepSource::Hash(pin) => {
                let vendor = root.join(crate::pkg::vendor::VENDOR_DIR);
                let Some(found) =
                    crate::pkg::vendor::vendored_licenses(&vendor, &dependency.name, pin)?
                else {
                    return Err(unaudited(dependency));
                };
                licenses.extend(found.into_iter().map(|(name, version, license)| {
                    DependencyLicense {
                        name,
                        version,
                        license,
                    }
                }));
                continue;
            }
            DepSource::Git { .. } => return Err(unaudited(dependency)),
        };
        let manifest_path = project_manifest(&root.join(relative));
        let (dependency_manifest, dependency_root, key) = read_manifest(&manifest_path)
            .map_err(|e| Error::ResolveProject(format!("dependency `{}`: {e}", dependency.name)))?;
        if visiting.contains(&key) {
            return Err(Error::ResolveProject(format!(
                "dependency cycle through `{}`",
                manifest_path.display()
            )));
        }
        if !seen.insert(key.clone()) {
            continue;
        }
        licenses.push(DependencyLicense {
            name: dependency_manifest.name.clone(),
            version: dependency_manifest.version.clone(),
            license: dependency_manifest.license,
        });
        visiting.push(key);
        visit_dependency_licenses(
            &dependency_manifest,
            &dependency_root,
            seen,
            visiting,
            licenses,
        )?;
        visiting.pop();
    }
    Ok(())
}

fn unaudited(dependency: &Dependency) -> Error {
    Error::ResolveProject(format!(
        "dependency `{}` has no local manifest for license auditing",
        dependency.name
    ))
}

/// The manifest `arg` selects.
///
/// That is the manifest of the package directory it names, or of the directory
/// holding the manifest file it names. Naming a `prism.toml` beside a
/// `prism.pr` still selects the `prism.pr`. Any other file is read as the
/// manifest it claims to be.
#[must_use]
pub fn project_manifest(arg: &Path) -> PathBuf {
    if arg.is_dir() {
        return manifest_in(arg);
    }
    match (arg.file_name(), arg.parent()) {
        (Some(name), Some(dir)) if is_manifest_name(name) => manifest_in(dir),
        _ => arg.to_path_buf(),
    }
}

fn read_manifest(path: &Path) -> Result<(Manifest, PathBuf, PathBuf), Error> {
    let manifest = Manifest::load(path)?;
    let root = path
        .parent()
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
    let key = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    Ok((manifest, root, key))
}

// `visiting` is the stack of manifests currently being resolved (by canonical
// path), so a dependency edge back into one already on the stack is reported as
// a cycle instead of recursing until the native stack overflows.
fn load_project_rec(arg: &Path, visiting: &mut Vec<PathBuf>) -> Result<Project, Error> {
    let manifest_path = project_manifest(arg);
    // Canonicalize so `../geo` and `geo` name the same node; fall back to the raw
    // path if the file cannot be canonicalized (the read below reports it).
    let key = manifest_path
        .canonicalize()
        .unwrap_or_else(|_| manifest_path.clone());
    if visiting.contains(&key) {
        return Err(Error::ResolveProject(format!(
            "dependency cycle through `{}`",
            manifest_path.display()
        )));
    }
    let manifest = Manifest::load(&manifest_path)?;
    let root = manifest_path
        .parent()
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
    // Resolve each path dependency to its own project and collect its source
    // root, plus (transitively) the source roots of its own dependencies, so a
    // diamond of path deps still resolves. Each dep's `src_dir` honours that
    // dependency's own manifest.
    visiting.push(key);
    let mut dep_src_dirs = Vec::new();
    let mut local_needs = Vec::new();
    let mut locals: Vec<LocalPackage> = Vec::new();
    for dep in &manifest.dependencies {
        // Only path dependencies extend the module search path; git and hash
        // dependencies resolve through the store from their locked root hash (the
        // resolver seam), not from a source directory on disk.
        let DepSource::Path(rel) = &dep.source else {
            continue;
        };
        let dep_proj = load_project_rec(&root.join(rel), visiting)
            .map_err(|e| Error::ResolveProject(format!("dependency `{}`: {e}", dep.name)))?;
        local_needs.push(dep_proj.name.clone());
        dep_src_dirs.push(dep_proj.src_dir.clone());
        for d in dep_proj.dep_src_dirs {
            if !dep_src_dirs.contains(&d) {
                dep_src_dirs.push(d);
            }
        }
        let direct = LocalPackage {
            name: dep_proj.name,
            version: dep_proj.version,
            license: dep_proj.license,
            root: dep_proj.root.canonicalize().unwrap_or(dep_proj.root),
            src_dir: dep_proj.src_dir,
            local_needs: dep_proj.local_needs,
            dependencies: dep_proj.dependencies,
        };
        for local in dep_proj.locals.into_iter().chain([direct]) {
            if !locals.iter().any(|known| known.root == local.root) {
                locals.push(local);
            }
        }
    }
    visiting.pop();
    Ok(Project {
        src_dir: root.join(&manifest.src_dir),
        entry: root.join(&manifest.entry),
        prelude: manifest.prelude.map(|p| root.join(p)),
        name: manifest.name,
        version: manifest.version,
        authors: manifest.authors,
        maintainers: manifest.maintainers,
        license: manifest.license,
        description: manifest.description,
        homepage: manifest.homepage,
        issues: manifest.issues,
        online_doc: manifest.online_doc,
        repo: manifest.repo,
        changes_files: manifest
            .changes_files
            .into_iter()
            .map(|path| root.join(path))
            .collect(),
        license_files: manifest
            .license_files
            .into_iter()
            .map(|path| root.join(path))
            .collect(),
        readme_files: manifest
            .readme_files
            .into_iter()
            .map(|path| root.join(path))
            .collect(),
        dep_src_dirs,
        dependencies: manifest.dependencies,
        local_needs,
        locals,
        root,
    })
}

#[cfg(test)]
mod tests {
    use super::{hash_pin, parse_hash_pin, DepSource, License, Manifest};
    use indoc::indoc;
    use std::path::PathBuf;

    const VERSION: &str = "0.1.0";
    const AUTHOR: &str = "A. Developer <dev@example.com>";
    const MAINTAINER: &str = "dev@example.com";

    fn manifest(name: &str, package_extra: &str, tail: &str) -> String {
        format!(
            r#"[package]
name = {name:?}
version = {VERSION:?}
authors = [{AUTHOR:?}]
maintainers = [{MAINTAINER:?}]
license = "MIT"
{package_extra}
{tail}"#
        )
    }

    fn minimal(name: &str) -> String {
        manifest(name, "", "[bin]\nentry = \"src/main.pr\"\n")
    }

    #[test]
    fn parses_required_metadata_entry_and_default_src() {
        let m = Manifest::parse(&minimal("demo")).unwrap();
        assert_eq!(m.name, "demo");
        assert_eq!(m.version, VERSION);
        assert_eq!(m.authors, [AUTHOR]);
        assert_eq!(m.maintainers, [MAINTAINER]);
        assert_eq!(m.license, License::Mit);
        assert_eq!(m.description, None);
        assert_eq!(m.entry.to_str(), Some("src/main.pr"));
        assert_eq!(m.src_dir.to_str(), Some("src"));
        assert_eq!(m.prelude, None);
    }

    #[test]
    fn parses_optional_package_metadata() {
        let m = Manifest::parse(&manifest(
            "demo",
            indoc! {r#"
                description = "A small demo."
                homepage = "https://example.com/demo"
                issues = "https://example.com/demo/issues"
                online-doc = "https://docs.example.com/demo"
                repo = "git+https://example.com/demo.git"
                changes-files = ["CHANGES.md"]
                license-files = ["LICENSE"]
                readme-files = ["README.md", "GUIDE.md"]"#},
            "[bin]\nentry = \"src/main.pr\"\n",
        ))
        .unwrap();
        assert_eq!(m.description.as_deref(), Some("A small demo."));
        assert_eq!(m.homepage.as_deref(), Some("https://example.com/demo"));
        assert_eq!(m.issues.as_deref(), Some("https://example.com/demo/issues"));
        assert_eq!(
            m.online_doc.as_deref(),
            Some("https://docs.example.com/demo")
        );
        assert_eq!(m.repo.as_deref(), Some("git+https://example.com/demo.git"));
        assert_eq!(m.changes_files, [PathBuf::from("CHANGES.md")]);
        assert_eq!(m.license_files, [PathBuf::from("LICENSE")]);
        assert_eq!(
            m.readme_files,
            [PathBuf::from("README.md"), PathBuf::from("GUIDE.md")]
        );
    }

    #[test]
    fn required_metadata_is_non_empty_and_well_typed() {
        let missing_version = r#"[package]
name = "demo"
authors = ["a"]
maintainers = ["m"]
license = "MIT"

[bin]
entry = "src/main.pr"
"#;
        assert!(Manifest::parse(missing_version).is_err());
        let base = minimal("demo");
        assert!(
            Manifest::parse(&base.replace(&format!("authors = [{AUTHOR:?}]"), "authors = []"))
                .is_err()
        );
        assert!(Manifest::parse(&base.replace(
            &format!("maintainers = [{MAINTAINER:?}]"),
            "maintainers = [42]"
        ))
        .is_err());
        assert!(Manifest::parse(&base.replace("license = \"MIT\"", "license = \"\"")).is_err());
        assert!(
            Manifest::parse(&base.replace("license = \"MIT\"", "license = \"Beerware\"")).is_err()
        );
    }

    #[test]
    fn optional_metadata_rejects_wrong_types() {
        assert!(Manifest::parse(&manifest(
            "demo",
            "description = 42",
            "[bin]\nentry = \"src/main.pr\"\n"
        ))
        .is_err());
        assert!(Manifest::parse(&manifest(
            "demo",
            "readme-files = \"README.md\"",
            "[bin]\nentry = \"src/main.pr\"\n"
        ))
        .is_err());
    }

    #[test]
    fn parses_prelude_override() {
        let m = Manifest::parse(&manifest(
            "demo",
            "prelude = \"src/Prelude.pr\"",
            "[bin]\nentry = \"src/main.pr\"\n",
        ))
        .unwrap();
        assert_eq!(
            m.prelude.as_deref().and_then(|p| p.to_str()),
            Some("src/Prelude.pr")
        );
    }

    #[test]
    fn parses_path_dependencies_both_forms() {
        let m = Manifest::parse(&manifest(
            "app",
            "",
            indoc! {r#"
                [bin]
                entry = "src/main.pr"

                [dependencies]
                geo = { path = "../geo" }
                util = "../util"
            "#},
        ))
        .unwrap();
        let mut deps: Vec<_> = m
            .dependencies
            .iter()
            .map(|d| (d.name.as_str(), d.source.clone()))
            .collect();
        deps.sort_by(|a, b| a.0.cmp(b.0));
        assert_eq!(
            deps,
            [
                ("geo", DepSource::Path(PathBuf::from("../geo"))),
                ("util", DepSource::Path(PathBuf::from("../util"))),
            ]
        );
    }

    #[test]
    fn parses_git_and_hash_dependency_forms() {
        let pin = hash_pin("9f86d081");
        let text = manifest(
            "app",
            "",
            &format!(
                "[bin]\nentry = \"src/main.pr\"\n\n\
                 [dependencies]\n\
                 http = {{ git = \"github.com/prism-lang/http\", version = \"2.0\" }}\n\
                 crypto = \"{pin}\"\n"
            ),
        );
        let m = Manifest::parse(&text).unwrap();
        let mut deps: Vec<_> = m
            .dependencies
            .iter()
            .map(|d| (d.name.as_str(), d.source.clone()))
            .collect();
        deps.sort_by(|a, b| a.0.cmp(b.0));
        assert_eq!(
            deps,
            [
                ("crypto", DepSource::Hash("9f86d081".to_string())),
                (
                    "http",
                    DepSource::Git {
                        url: "github.com/prism-lang/http".to_string(),
                        version: "2.0".to_string(),
                    }
                ),
            ]
        );
    }

    #[test]
    fn hash_pin_round_trips_and_rejects_foreign_schemes() {
        assert_eq!(parse_hash_pin(&hash_pin("abc123")), Some("abc123"));
        // A path string is not a pin; a pin under another scheme is not ours.
        assert_eq!(parse_hash_pin("../util"), None);
        assert_eq!(parse_hash_pin("sha256:9f86"), None);
        // A pin with a non-hex digest is rejected rather than misread as a pin.
        assert_eq!(parse_hash_pin(&hash_pin("nothex!")), None);
    }

    #[test]
    fn git_dependency_without_version_is_an_error() {
        assert!(Manifest::parse(&manifest(
            "a",
            "",
            "[bin]\nentry = \"s.pr\"\n\n[dependencies]\nx = { git = \"g/h\" }\n",
        ))
        .is_err());
    }

    #[test]
    fn dependency_with_no_recognised_key_is_an_error() {
        assert!(Manifest::parse(&manifest(
            "a",
            "",
            "[bin]\nentry = \"s.pr\"\n\n[dependencies]\nx = { version = \"1\" }\n",
        ))
        .is_err());
    }

    #[test]
    fn missing_entry_is_an_error() {
        assert!(Manifest::parse(&manifest("demo", "", "")).is_err());
    }
}
