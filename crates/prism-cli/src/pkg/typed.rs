//! Dependency edits to a typed manifest.
//!
//! A `prism.pr` is a program, so the edit is the standard library's
//! `Project.Edit` run in the interpreter over the manifest's text. This module
//! spells that call and reads its answer. The library promises text that parses
//! and nothing more, so the edited manifest is evaluated before it is handed
//! back: it must describe the project it described before with the one
//! dependency set. A manifest that computes its dependencies fails that check
//! and is left for its author.

use crate::driver::{interpret_on, with_prelude};
use crate::error::Error;
use crate::eval::Rv;
use crate::project::schema::{Dependency, Schema, Source};
use crate::project::{hash_pin, DepSource, TYPED_MANIFEST};
use crate::resolve::Root;

/// A typed manifest that was not edited: what stood in the way, and the
/// expression its author has to write.
#[derive(Debug)]
pub struct Unedited {
    pub why: String,
    pub entry: String,
}

impl Unedited {
    /// The sentence that tells the author what to write and where.
    #[must_use]
    pub fn advice(&self) -> String {
        format!(
            "{TYPED_MANIFEST} was not edited ({}); in the `dependencies` of its `config()` \
             write\n    {}",
            self.why, self.entry
        )
    }
}

impl From<Unedited> for Error {
    fn from(unedited: Unedited) -> Self {
        Self::ResolvePackage(unedited.advice())
    }
}

/// `text` as a Prism string literal. Braces are escaped along with the quote
/// and the backslash, since an unescaped one would open an interpolation.
#[must_use]
pub fn literal(text: &str) -> String {
    let mut out = String::from('"');
    for c in text.chars() {
        match c {
            '"' | '\\' | '{' | '}' => out.extend(['\\', c]),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

/// The text of the typed manifest `text` with `name` set to `source` among the
/// dependencies of its `config()`.
///
/// # Errors
/// Fails when the manifest does not evaluate, when the library finds no list
/// of dependencies written in place, or when the edited manifest is not the
/// same project with the one dependency set.
pub fn set_dependency(text: &str, name: &str, source: &DepSource) -> Result<String, Unedited> {
    let wanted = Dependency {
        name: name.to_string(),
        source: match source {
            DepSource::Path(path) => Source::Local {
                path: path.display().to_string(),
            },
            DepSource::Git { url, version } => Source::Git {
                url: url.clone(),
                tag: version.clone(),
            },
            DepSource::Hash(hex) => Source::Pinned { pin: hash_pin(hex) },
        },
    };
    let entry = spelled(&wanted);
    let unedited = |why: String| Unedited {
        why,
        entry: entry.clone(),
    };

    let mut expected = Schema::from_typed(text).map_err(&unedited)?;
    match expected
        .dependencies
        .iter_mut()
        .find(|dep| dep.name == wanted.name)
    {
        Some(dep) => *dep = wanted,
        None => expected.dependencies.push(wanted),
    }
    let edited = edit(text, &entry).map_err(&unedited)?;
    // A manifest the formatter had nothing to say about stays that way, which
    // can take breaking the list the new entry made too long for its line.
    let edited = match (crate::format(text), crate::format(&edited)) {
        (Ok(canonical), Ok(formatted)) if canonical == text => formatted,
        _ => edited,
    };
    match Schema::from_typed(&edited) {
        Ok(found) if found == expected => Ok(edited),
        Ok(_) => Err(unedited(
            "`config()` computes its dependencies, so no edit of the text sets one".to_string(),
        )),
        Err(why) => Err(unedited(format!("the edit would not evaluate: {why}"))),
    }
}

// The constructor call for `dep`, as a manifest importing `Project (..)` and
// this module's program both write it.
fn spelled(dep: &Dependency) -> String {
    let name = literal(&dep.name);
    match &dep.source {
        Source::Local { path } => format!("path_dependency({name}, {})", literal(path)),
        Source::Git { url, tag } => {
            format!("git_dependency({name}, {}, {})", literal(url), literal(tag))
        }
        Source::Pinned { pin } => format!("pinned_dependency({name}, {})", literal(pin)),
    }
}

// Run the library over `text`. The program's value is a flag and a string: the
// edited manifest, or the library's reason for leaving it alone.
fn edit(text: &str, entry: &str) -> Result<String, String> {
    let program = format!(
        r"import Project (..)
import Project.Edit (set_dependency, unedited_message)

fn main() =
  match set_dependency({}, {entry}) of
    Ok(edited) => (true, edited)
    Err(why) => (false, unedited_message(why))
",
        literal(text)
    );
    let src = with_prelude(&program);
    let run = interpret_on(&src, &[Root::Embedded(crate::stdlib::STDLIB)])
        .map_err(|error| error.render_plain(&src, TYPED_MANIFEST))?;
    match &run.value {
        Rv::Tuple(fields) => match &fields[..] {
            [Rv::Bool(true), Rv::Str(edited)] => Ok(edited.clone()),
            [Rv::Bool(false), Rv::Str(why)] => Err(why.clone()),
            _ => Err("the manifest editor returned no answer".to_string()),
        },
        _ => Err("the manifest editor returned no answer".to_string()),
    }
}
