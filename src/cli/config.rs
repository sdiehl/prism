//! Configuration command boundary. Only a completed projection reaches stdout.

use std::fmt::Write as _;
use std::io::{self, Write};
use std::path::Path;

use clap::{Subcommand, ValueEnum};
use serde_json::{json, Value};

use super::{read, render_cli_error, user_entry_path};
use crate::driver::configuration::{self, Failure, DEFAULT_STEPS};
use crate::project::search_path;
use crate::Config;

const DEFAULT_ENTRY: &str = "config";
const STATUS_SCHEMA: &str = "prism-config-status-v1";

#[derive(Debug, Clone, Copy, ValueEnum)]
pub enum Format {
    Wire,
    Json,
}

#[derive(Debug, Subcommand)]
pub enum Command {
    /// Validate the entry and its stable result without running it
    Check {
        #[arg(value_name = "FILE[:DEF]")]
        selector: String,
        /// Print a versioned JSON status record
        #[arg(long)]
        json: bool,
    },
    /// Evaluate a pure configuration and write its encoded value to stdout
    Eval {
        #[arg(value_name = "FILE[:DEF]")]
        selector: String,
        /// Maximum interpreter transitions for the selected entry
        #[arg(long,default_value_t=DEFAULT_STEPS)]
        max_steps: usize,
        #[arg(long,value_enum,default_value_t=Format::Wire)]
        format: Format,
        /// Write machine-readable status and lineage to stderr
        #[arg(long)]
        json: bool,
    },
}

fn run(
    selector: &str,
    eval: Option<(usize, Format)>,
    cfg: &Config,
    status: &mut Value,
) -> Result<Vec<u8>, Failure> {
    let (file, entry) = selector
        .rsplit_once(':')
        .unwrap_or((selector, DEFAULT_ENTRY));
    let path = user_entry_path(Path::new(file)).map_err(|(e, _, _)| e)?;
    let path = path.canonicalize().map_err(crate::error::Error::Io)?;
    let search = search_path(&path, cfg.flags())?;
    let src = search.with_prelude(&read(&path)?);
    let profile = configuration::check(
        &src,
        &search.roots,
        cfg,
        entry,
        matches!(eval, Some((_, Format::Json))),
    )
    .map_err(|e| match e {
        Failure::Front(error) => Failure::Profile(render_cli_error(&error, &src, file)),
        other => other,
    })?;
    status["recipe"] = json!(profile.recipe);
    status["output_shape"] = json!(profile.shape);
    status["entry"] = json!(profile.entry);
    status["inputs"] = json!([]);
    status["totality_badge"] = json!(profile.totality);
    let Some((limit, format)) = eval else {
        status["status"] = json!("checked");
        return Ok(Vec::new());
    };
    status["step_budget"] = json!(limit);
    let output = profile.evaluate(limit)?;
    status["status"] = json!("evaluated");
    status["kind"] = json!("ConfigEval");
    status["value"] = json!(blake3::hash(&output.frame).to_hex().as_str());
    status["steps_consumed"] = json!(output.steps);
    status["codec_steps"] = json!(output.codec_steps);
    status["projection"] = json!(match format {
        Format::Wire => "wire",
        Format::Json => "json",
    });
    Ok(match format {
        Format::Wire => output.frame,
        Format::Json => output.projection.into_bytes(),
    })
}

pub fn execute(command: Command, cfg: &Config) -> bool {
    let (selector, eval, machine) = match command {
        Command::Check { selector, json } => (selector, None, json),
        Command::Eval {
            selector,
            max_steps,
            format,
            json,
        } => (selector, Some((max_steps, format)), json),
    };
    let mut status = json!({"schema":STATUS_SCHEMA});
    match run(&selector, eval, cfg, &mut status) {
        Ok(bytes) => {
            if eval.is_some() {
                if let Err(error) = io::stdout().lock().write_all(&bytes) {
                    eprintln!("{error}");
                    return false;
                }
            }
            let report = if machine {
                status.to_string()
            } else {
                let mut text = format!(
                    "recipe  {}\nshape   {}\ntotal   {}",
                    status["recipe"].as_str().unwrap_or_default(),
                    status["output_shape"].as_str().unwrap_or_default(),
                    status["totality_badge"].as_str().unwrap_or_default()
                );
                if let Some((limit, _)) = eval {
                    let _ = write!(
                        text,
                        "\nvalue   {}\nsteps   {} / {limit}",
                        status["value"].as_str().unwrap_or_default(),
                        status["steps_consumed"]
                    );
                }
                text
            };
            if eval.is_some() {
                eprintln!("{report}");
            } else {
                println!("{report}");
            }
            true
        }
        Err(error) => {
            status["status"] = json!("error");
            status["selector"] = json!(selector);
            let (code, message) = match error {
                Failure::Budget { steps, stack } => {
                    status["steps_consumed"] = json!(steps);
                    status["stack"] = json!(stack);
                    (
                        "ConfigBudgetExceeded",
                        format!(
                            "step budget exhausted after {steps} transitions in {}",
                            stack.join(" -> ")
                        ),
                    )
                }
                Failure::Profile(s) => ("ConfigProfileError", s),
                Failure::Codec(s) => ("ConfigEncodingError", s),
                Failure::Runtime(s) => ("ConfigEvaluationError", s),
                Failure::Front(e) => ("ConfigInputError", e.to_string()),
            };
            if machine {
                status["code"] = json!(code);
                status["message"] = json!(message);
                eprintln!("{status}");
            } else {
                eprintln!("{code}: {message}");
            }
            false
        }
    }
}
