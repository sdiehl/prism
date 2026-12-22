//! Link a checked Core module from standard input, without a source frontend.
use std::env;
use std::io::{self, Read};
use std::path::Path;
use std::process::ExitCode;

use prism::core::typed::interchange::MAX_BYTES;
use prism::driver::build_typed_core;

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let (Some(out), None) = (args.next(), args.next()) else {
        eprintln!("usage: core-native OUTPUT < module.json");
        return ExitCode::FAILURE;
    };
    let mut bytes = Vec::new();
    // One extra byte lets the decoder distinguish overflow from EOF.
    let mut input = io::stdin().take(MAX_BYTES as u64 + 1);
    if let Err(err) = input.read_to_end(&mut bytes) {
        eprintln!("{err}");
        return ExitCode::FAILURE;
    }
    match build_typed_core(&bytes, Path::new(&out)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("{err}");
            ExitCode::FAILURE
        }
    }
}
