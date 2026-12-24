//! The typed project schema both manifest formats decode into.
//!
//! A package describes itself in `prism.pr`, a pure `config()` returning the
//! standard library's `Project` record, or in `prism.toml`. Either file becomes
//! one [`Schema`] value, so everything downstream of a manifest reads a single
//! shape and two manifests that mean the same project compare equal.

use std::collections::BTreeMap;
use std::path::Path;
use std::str::FromStr;
use std::sync::{Mutex, PoisonError};

use serde::Deserialize;

use super::{parse_hash_pin, License, MANIFEST, TYPED_MANIFEST};
use crate::core::HASH_SCHEME;

/// The record layout version the standard library's `project` writes.
const VERSION: i64 = 1;

/// Which of the two manifest files a package is described by.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Format {
    /// `prism.pr`, evaluated to a `Project` value.
    Typed,
    /// `prism.toml`, decoded table by table.
    Toml,
}

impl Format {
    /// The filename this format is stored under.
    #[must_use]
    pub const fn file(self) -> &'static str {
        match self {
            Self::Typed => TYPED_MANIFEST,
            Self::Toml => MANIFEST,
        }
    }

    /// The format `path` names. Any filename but `prism.pr` reads as TOML, so an
    /// explicitly named manifest keeps working under another name.
    #[must_use]
    pub fn of(path: &Path) -> Self {
        if path.file_name().is_some_and(|name| name == TYPED_MANIFEST) {
            Self::Typed
        } else {
            Self::Toml
        }
    }
}

/// Where a dependency's code comes from, as the manifest spells it.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(tag = "$", deny_unknown_fields)]
pub enum Source {
    /// A path relative to the depending package.
    Local { path: String },
    /// A Git release named by an opaque tag.
    Git { url: String, tag: String },
    /// A content pin written `<scheme>:<hex>`.
    Pinned { pin: String },
}

/// One dependency: its import name and its source.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Dependency {
    pub name: String,
    pub source: Source,
}

/// How a lint rule is treated in a package.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(tag = "$", deny_unknown_fields)]
pub enum Level {
    Allow,
    Warn,
    Deny,
}

/// A lint rule code and the level it is held to.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Lint {
    pub rule: String,
    pub level: Level,
}

/// The value of a compiler flag.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(tag = "$", deny_unknown_fields)]
pub enum Setting {
    Switch {
        #[serde(rename = "_0")]
        on: bool,
    },
    Count {
        #[serde(rename = "_0")]
        n: i64,
    },
    Choice {
        #[serde(rename = "_0")]
        name: String,
    },
}

impl Setting {
    /// The value as the flag reader takes it.
    #[must_use]
    pub fn to_toml(&self) -> toml::Value {
        match self {
            Self::Switch { on } => toml::Value::Boolean(*on),
            Self::Count { n } => toml::Value::Integer(*n),
            Self::Choice { name } => toml::Value::String(name.clone()),
        }
    }
}

/// A compiler flag by its command line spelling.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Flag {
    pub flag: String,
    pub setting: Setting,
}

/// A project manifest as data: the image of the standard library's `Project`.
/// Paths stay relative to the package directory and nothing is resolved yet.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Schema {
    pub schema: i64,
    pub name: String,
    pub version: String,
    pub authors: Vec<String>,
    pub maintainers: Vec<String>,
    pub license: String,
    pub description: Option<String>,
    pub homepage: Option<String>,
    pub issues: Option<String>,
    pub online_doc: Option<String>,
    pub repo: Option<String>,
    pub changes_files: Vec<String>,
    pub license_files: Vec<String>,
    pub readme_files: Vec<String>,
    pub entry: String,
    pub source_dir: String,
    pub prelude: Option<String>,
    pub dependencies: Vec<Dependency>,
    pub lints: Vec<Lint>,
    pub flags: Vec<Flag>,
}

impl Schema {
    /// Decode the text of a `prism.toml`. Dependencies, lints and flags come back
    /// in name order, since a TOML table has no order worth keeping.
    ///
    /// # Errors
    /// Fails on malformed TOML, missing or ill-typed package metadata, a missing
    /// `[bin] entry`, or an ill-formed dependency, lint or flag.
    pub fn from_toml(text: &str) -> Result<Self, String> {
        let table: toml::Table = toml::from_str(text).map_err(|e| e.to_string())?;
        let pkg = table
            .get("package")
            .and_then(toml::Value::as_table)
            .ok_or("missing [package] table")?;
        let name = required(pkg, "name")?;
        let version = required(pkg, "version")?;
        let authors = people(pkg, "authors")?;
        let maintainers = people(pkg, "maintainers")?;
        let license = required(pkg, "license")?;
        License::from_str(&license).map_err(|msg| format!("[package] license: {msg}"))?;
        let description = optional(pkg, "description")?;
        let homepage = optional(pkg, "homepage")?;
        let issues = optional(pkg, "issues")?;
        let online_doc = optional(pkg, "online-doc")?;
        let repo = optional(pkg, "repo")?;
        let changes_files = files(pkg, "changes-files")?;
        let license_files = files(pkg, "license-files")?;
        let readme_files = files(pkg, "readme-files")?;
        let entry = table
            .get("bin")
            .and_then(toml::Value::as_table)
            .and_then(|bin| bin.get("entry"))
            .and_then(toml::Value::as_str)
            .ok_or("[bin] entry must be a string")?;
        let text_of = |key: &str| pkg.get(key).and_then(toml::Value::as_str);
        let lints = table
            .get("lints")
            .and_then(toml::Value::as_table)
            .and_then(|lints| lints.get("prism"));
        Ok(Self {
            schema: VERSION,
            name,
            version,
            authors,
            maintainers,
            license,
            description,
            homepage,
            issues,
            online_doc,
            repo,
            changes_files,
            license_files,
            readme_files,
            entry: entry.to_string(),
            source_dir: text_of("src").unwrap_or("src").to_string(),
            prelude: text_of("prelude").map(str::to_string),
            dependencies: entries(table.get("dependencies"), "[dependencies]", dependency)?,
            lints: entries(lints, "[lints.prism]", lint)?,
            flags: entries(table.get("flags"), "[flags]", flag)?,
        })
    }

    /// Evaluate the text of a `prism.pr` and decode the project its `config()`
    /// returns. The file sees the built-in prelude and the embedded standard
    /// library and nothing else, so a project or dependency import is an
    /// unresolved module. One process evaluates a given text once.
    ///
    /// # Errors
    /// Fails when the file does not check, `config()` is not a pure nullary
    /// function returning a `Project`, evaluation exceeds its step budget, or
    /// the project it returns is not a usable manifest.
    pub fn from_typed(text: &str) -> Result<Self, String> {
        static SEEN: Mutex<BTreeMap<[u8; 32], Result<Schema, String>>> =
            Mutex::new(BTreeMap::new());
        let key = *blake3::hash(text.as_bytes()).as_bytes();
        let seen = |memo: &Mutex<BTreeMap<_, _>>| {
            memo.lock()
                .unwrap_or_else(PoisonError::into_inner)
                .get(&key)
                .cloned()
        };
        if let Some(found) = seen(&SEEN) {
            return found;
        }
        let found = evaluate(text).and_then(Self::checked);
        SEEN.lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(key, found.clone());
        found
    }

    /// Hold the project to the rules of the standard library's `project_problems`,
    /// in its order and its words, so the first problem either side reports is
    /// the same one.
    ///
    /// # Errors
    /// Fails with the first rule the project breaks.
    pub fn checked(self) -> Result<Self, String> {
        if self.schema != VERSION {
            return Err(format!(
                "unsupported project schema version {}, expected {VERSION}",
                self.schema
            ));
        }
        filled("name", &self.name)?;
        filled("version", &self.version)?;
        listed("authors", &self.authors)?;
        listed("maintainers", &self.maintainers)?;
        filled("license", &self.license)?;
        License::from_str(&self.license).map_err(|msg| format!("license: {msg}"))?;
        for (field, value) in [
            ("description", &self.description),
            ("homepage", &self.homepage),
            ("issues", &self.issues),
            ("online_doc", &self.online_doc),
            ("repo", &self.repo),
        ] {
            value.as_ref().map_or(Ok(()), |text| filled(field, text))?;
        }
        for (field, paths) in [
            ("changes_files", &self.changes_files),
            ("license_files", &self.license_files),
            ("readme_files", &self.readme_files),
        ] {
            if paths.iter().any(|path| blank(path)) {
                return Err(format!("{field} must be an array of non-empty strings"));
            }
        }
        filled("entry", &self.entry)?;
        filled("source_dir", &self.source_dir)?;
        if let Some(prelude) = &self.prelude {
            filled("prelude", prelude)?;
        }
        self.dependencies.iter().try_for_each(Dependency::checked)?;
        let names = |kind: &str, names: Vec<&str>| {
            let repeat = (names.iter().enumerate())
                .find(|(at, name)| names[at + 1..].contains(name))
                .map(|(_, name)| format!("duplicate {kind} `{name}`"));
            repeat.map_or(Ok(()), Err)
        };
        names(
            "dependency",
            self.dependencies.iter().map(|d| d.name.as_str()).collect(),
        )?;
        names(
            "lint rule",
            self.lints.iter().map(|l| l.rule.as_str()).collect(),
        )?;
        names("flag", self.flags.iter().map(|f| f.flag.as_str()).collect())?;
        Ok(self)
    }
}

impl Dependency {
    fn checked(&self) -> Result<(), String> {
        let name = &self.name;
        if blank(name) {
            return Err("a dependency needs a non-empty name".into());
        }
        match &self.source {
            Source::Local { path } if blank(path) => {
                Err(format!("dependency `{name}` needs a non-empty `path`"))
            }
            Source::Git { url, .. } if blank(url) => {
                Err(format!("git dependency `{name}` needs a non-empty `url`"))
            }
            Source::Git { tag, .. } if blank(tag) => {
                Err(format!("git dependency `{name}` needs a `version` tag"))
            }
            Source::Pinned { pin } if parse_hash_pin(pin).is_none() => Err(format!(
                "dependency `{name}` pin must be written `{HASH_SCHEME}:<hex>`"
            )),
            _ => Ok(()),
        }
    }
}

fn blank(text: &str) -> bool {
    text.trim().is_empty()
}

fn filled(field: &str, value: &str) -> Result<(), String> {
    if blank(value) {
        Err(format!("{field} must be a non-empty string"))
    } else {
        Ok(())
    }
}

fn listed(field: &str, values: &[String]) -> Result<(), String> {
    if values.is_empty() || values.iter().any(|value| blank(value)) {
        Err(format!("{field} must be a non-empty array of strings"))
    } else {
        Ok(())
    }
}

// Run `config()` under the configuration contract: a pure nullary entry whose
// result has a stable wire shape, evaluated within the interpreter's step
// budget. The roots hold the embedded standard library alone, so the value
// depends on the file's bytes and this compiler, and the driver serves a
// repeated evaluation from its durable store.
#[cfg(feature = "native")]
fn evaluate(text: &str) -> Result<Schema, String> {
    use crate::driver::configuration::{self, Failure, DEFAULT_STEPS};
    use crate::resolve::Root;

    // The definition a `prism.pr` is evaluated at.
    const ENTRY: &str = "config";

    let src = crate::driver::with_prelude(text);
    let roots = [Root::Embedded(crate::stdlib::STDLIB)];
    let cfg = crate::Config::from_flags(crate::flags::DynFlags::from_env());
    let reason = |failure: Failure| match failure {
        Failure::Front(error) => error.render_plain(&src, TYPED_MANIFEST),
        Failure::Profile(why) | Failure::Codec(why) | Failure::Runtime(why) => why,
        Failure::Budget { steps, stack } => format!(
            "step budget exhausted after {steps} transitions in {}",
            stack.join(" -> ")
        ),
    };
    let projection =
        configuration::projection(&src, &roots, &cfg, ENTRY, DEFAULT_STEPS).map_err(reason)?;
    serde_json::from_str(&projection)
        .map_err(|e| format!("`{ENTRY}()` must return a `Project` ({e})"))
}

// Evaluating a manifest takes the interpreter, which a build without the native
// driver does not carry.
#[cfg(not(feature = "native"))]
fn evaluate(_: &str) -> Result<Schema, String> {
    Err(format!(
        "this build cannot evaluate a typed manifest; describe the package in {MANIFEST}"
    ))
}

// One required scalar in `[package]`. Empty metadata is as absent as a missing
// key: it cannot identify a release, license, or person to a package consumer.
fn required(pkg: &toml::Table, key: &str) -> Result<String, String> {
    match pkg.get(key).and_then(toml::Value::as_str) {
        Some(value) if !blank(value) => Ok(value.to_string()),
        _ => Err(format!("[package] {key} must be a non-empty string")),
    }
}

// One optional scalar in `[package]`; present values still have to be useful.
fn optional(pkg: &toml::Table, key: &str) -> Result<Option<String>, String> {
    pkg.get(key)
        .map(|value| match value.as_str() {
            Some(value) if !blank(value) => Ok(value.to_string()),
            _ => Err(format!("[package] {key} must be a non-empty string")),
        })
        .transpose()
}

// Required people fields are non-empty arrays of non-empty strings. An array
// keeps multiple authors and maintainers structured instead of inventing a
// delimiter inside one scalar.
fn people(pkg: &toml::Table, key: &str) -> Result<Vec<String>, String> {
    let parsed: Option<Vec<String>> =
        pkg.get(key)
            .and_then(toml::Value::as_array)
            .and_then(|values| {
                (values.iter())
                    .map(|value| value.as_str().filter(|s| !blank(s)).map(str::to_string))
                    .collect()
            });
    parsed
        .filter(|people| !people.is_empty())
        .ok_or_else(|| format!("[package] {key} must be a non-empty array of strings"))
}

// Optional file lists use the same array discipline and remain relative paths;
// the package tool that consumes one decides when the file must exist.
fn files(pkg: &toml::Table, key: &str) -> Result<Vec<String>, String> {
    let reason = || format!("[package] {key} must be an array of non-empty strings");
    let Some(value) = pkg.get(key) else {
        return Ok(Vec::new());
    };
    (value.as_array().ok_or_else(reason)?.iter())
        .map(|value| match value.as_str() {
            Some(path) if !blank(path) => Ok(path.to_string()),
            _ => Err(reason()),
        })
        .collect()
}

// Decode each `name = value` of an optional table, in name order. A missing
// table is empty and any other value in its place is refused under `label`.
fn entries<T>(
    table: Option<&toml::Value>,
    label: &str,
    decode: impl Fn(&str, &toml::Value) -> Result<T, String>,
) -> Result<Vec<T>, String> {
    let Some(value) = table else {
        return Ok(Vec::new());
    };
    let table = value
        .as_table()
        .ok_or_else(|| format!("{label} must be a table"))?;
    let mut sorted: Vec<_> = table.iter().collect();
    sorted.sort_by(|a, b| a.0.cmp(b.0));
    sorted.into_iter().map(|(k, v)| decode(k, v)).collect()
}

// The source of one `[dependencies]` entry. A bare string is a hash pin when it
// carries the canonical scheme prefix, otherwise the path shorthand; a table
// selects on its key (`git` before `path`, since a git dep also names a version).
// Anything else is refused so a typo cannot silently drop a dependency.
fn dependency(name: &str, value: &toml::Value) -> Result<Dependency, String> {
    let text_of = |table: &toml::Table, key: &str| {
        table
            .get(key)
            .and_then(toml::Value::as_str)
            .map(str::to_string)
    };
    let source = match value {
        toml::Value::String(s) if parse_hash_pin(s).is_some() => Source::Pinned { pin: s.clone() },
        toml::Value::String(s) => Source::Local { path: s.clone() },
        toml::Value::Table(t) => {
            if let Some(url) = text_of(t, "git") {
                let tag = text_of(t, "version")
                    .ok_or_else(|| format!("git dependency `{name}` needs a `version` tag"))?;
                Source::Git { url, tag }
            } else if let Some(path) = text_of(t, "path") {
                Source::Local { path }
            } else {
                return Err(format!(
                    "dependency `{name}` must set `path`, `git` (with `version`), \
                     or be a `{HASH_SCHEME}:<hex>` pin string"
                ));
            }
        }
        _ => {
            return Err(format!(
                "dependency `{name}` must be a path/pin string or an inline table"
            ))
        }
    };
    Ok(Dependency {
        name: name.to_string(),
        source,
    })
}

fn lint(rule: &str, value: &toml::Value) -> Result<Lint, String> {
    let level = match value.as_str() {
        Some("allow") => Level::Allow,
        Some("warn") => Level::Warn,
        Some("deny") => Level::Deny,
        _ => {
            return Err(format!(
                "[lints.prism] {rule} must be `allow`, `warn` or `deny`"
            ))
        }
    };
    Ok(Lint {
        rule: rule.to_string(),
        level,
    })
}

fn flag(name: &str, value: &toml::Value) -> Result<Flag, String> {
    let setting = match value {
        toml::Value::Boolean(on) => Setting::Switch { on: *on },
        toml::Value::Integer(n) => Setting::Count { n: *n },
        toml::Value::String(name) => Setting::Choice { name: name.clone() },
        _ => {
            return Err(format!(
                "[flags] {name} must be a boolean, an integer or a string"
            ))
        }
    };
    Ok(Flag {
        flag: name.to_string(),
        setting,
    })
}
