//! One cold Rust check, matching the authority used in bootstrap reports.
//! Keep the checker out of the lexer driver so its launch cost stays stable.

use std::env;
use std::fs;
use std::path::PathBuf;

use prism::{check_on_in, default_roots, with_prelude, Config};

fn main() {
    let path = PathBuf::from(env::args_os().nth(1).expect("source file"));
    let roots = default_roots(path.parent().expect("source directory"));
    let src = fs::read_to_string(path).expect("read benchmark source");
    let checked = check_on_in(&with_prelude(&src), &roots, &Config::default())
        .expect("Rust checker rejected benchmark input");
    println!("{}", checked.defs.decls.len());
}
