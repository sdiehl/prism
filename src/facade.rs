//! Compatibility surface for the compiler and optional project tools.
#[cfg(feature = "native")]
pub use prism_cli::{attest_on, cli, repl, testing};
#[cfg(feature = "project")]
pub use prism_cli::{pkg, project, search_path, SearchPath};
pub use prism_compiler::*;
#[cfg(feature = "native")]
pub mod driver {
    pub use prism_cli::attest_on;
    pub use prism_compiler::driver::*;
}
#[cfg(feature = "wasm")]
pub mod wasm;
