//! The query runs against embedded modules only. User code is compiled as
//! data, never evaluated or used to resolve the diagnostic program's imports.
use std::io;
use std::path::Path;

use crate::driver::allocation_subject;
use crate::error::source::line_col;
use crate::error::{Error, SourceMap};
use crate::resolve::Root;
use crate::stdlib::STDLIB;
use crate::syntax::reflect::parse_unit;
use crate::{interpret_io_on_with_args, with_prelude, Config};

use super::{check_input, read, resolve_input, CmdResult};

const QUERY: &[(&str, &str)] = &[
    (
        "Compiler.Explain",
        include_str!("../../../../packages/compiler-explain/src/Compiler/Explain.pr"),
    ),
    (
        "Compiler.Compare",
        include_str!("../../../../packages/compiler-explain/src/Compiler/Compare.pr"),
    ),
];
const COMPARE: &str = r#"
import Compiler.Compare (compare_runs, comparison_json, comparison_text)

fn main() =
  match args() of
    [name, mode, baseline, current] =>
      match compare_runs(name, baseline, current) of
        Err(msg) =>
          println(msg)
          error(1)
        Ok(c) =>
          if mode == "json" then println(comparison_json(c)) else println(comparison_text(c))
    _ => error(1)
"#;
const MAIN: &str = r#"
import Compiler.Explain (Reference, explain, with_profile, report_json, report_text)
import Json (decode, json_error_message)

fn invalid(msg : String) =
  println(msg)
  error(1)

fn main() =
  match args() of
    name :: origin :: mode :: text :: digest :: profiles =>
      match decode(text) of
        Err(e) => invalid(json_error_message(e))
        Ok(body) =>
          let base = explain(Reference, name, origin, body, digest)
          let result = match profiles of
            [] => Ok(base)
            profile :: _ => with_profile(base, profile)
          match result of
            Err(msg) => invalid(msg)
            Ok(report) =>
              if mode == "json" then println(report_json(report)) else println(report_text(report))
    _ => error(1)
"#;

pub fn run(
    function: &str,
    file: Option<&Path>,
    profile: Option<&Path>,
    json: bool,
    cfg: &Config,
) -> CmdResult {
    let path = check_input(file)?;
    let (full, roots, name, _) = resolve_input(&path, cfg)?;
    let source = SourceMap::new(&full).user();
    let origin = parse_unit(source)
        .ok()
        .and_then(|p| {
            let decl = p.fns.iter().find(|f| f.name == function)?;
            let (line, col) = line_col(source, decl.span.start);
            Some(format!("{name}:{line}:{col}"))
        })
        .unwrap_or_else(|| "no source declaration".to_owned());
    let (body, digest) =
        allocation_subject(&full, &roots, cfg, function).map_err(|e| (e, full, name.clone()))?;
    let mode = if json { "json" } else { "text" };
    let mut args = vec![function.to_owned(), origin, mode.to_owned(), body, digest];
    if let Some(profile) = profile {
        args.push(read(profile).map_err(|e| (e, String::new(), profile.display().to_string()))?);
    }
    execute(MAIN, args)
}

pub fn compare(function: &str, profile: &Path, against: &Path, json: bool) -> CmdResult {
    let load = |path: &Path| read(path).map_err(|e| (e, String::new(), path.display().to_string()));
    let mode = if json { "json" } else { "text" };
    execute(
        COMPARE,
        vec![
            function.to_owned(),
            mode.to_owned(),
            load(against)?,
            load(profile)?,
        ],
    )
}

fn execute(main: &str, args: Vec<String>) -> CmdResult {
    let tool = with_prelude(main);
    let mut output = Vec::new();
    interpret_io_on_with_args(
        &tool,
        &[Root::Embedded(QUERY), Root::Embedded(STDLIB)],
        &mut output,
        &mut io::empty(),
        &Config::default(),
        args,
    )
    .map_err(|e| {
        let err = if output.is_empty() {
            e
        } else {
            Error::CodegenDump(String::from_utf8_lossy(&output).trim().to_owned())
        };
        (err, tool, "allocation query".to_string())
    })?;
    print!("{}", String::from_utf8_lossy(&output));
    Ok(())
}
