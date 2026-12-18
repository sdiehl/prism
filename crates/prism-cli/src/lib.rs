//! Command and project adapters over the compiler library.
#![allow(clippy::many_single_char_names, clippy::redundant_pub_crate)]
pub use prism_compiler::*;
pub mod pkg;
pub mod project;
pub use project::{search_path, SearchPath};
#[cfg(feature = "native")]
mod args;
#[cfg(feature = "native")]
pub use args::main;
#[cfg(feature = "native")]
pub mod cli;
#[cfg(feature = "native")]
pub mod repl;
#[cfg(feature = "native")]
pub mod testing;
#[cfg(feature = "native")]
pub use cli::store::attest_on;
