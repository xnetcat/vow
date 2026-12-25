//! The commands around packages and source files: `vow new`, `add`, `fetch`, `test`, `fmt`,
//! `expand`, `effects`, `query`, `guide`, `lsp` and `mcp`. Exit status as for the other commands: 0 success, 1 diagnostics, 2 usage or IO
//! error.

#[cfg(not(target_arch = "wasm32"))]
mod effects;
pub mod expand;
#[cfg(not(target_arch = "wasm32"))]
mod fmt;
pub mod guide;
pub mod help;
pub mod library;
pub mod lsp;
#[cfg(not(target_arch = "wasm32"))]
mod mcp;
#[cfg(not(target_arch = "wasm32"))]
mod orders;
#[cfg(not(target_arch = "wasm32"))]
mod project;
#[cfg(not(target_arch = "wasm32"))]
mod property;
#[cfg(not(target_arch = "wasm32"))]
mod test;

#[cfg(not(target_arch = "wasm32"))]
use std::process::ExitCode;

#[cfg(not(target_arch = "wasm32"))]
use crate::complain;

/// The commands handled here.
pub const NAMES: &[&str] = &["new", "add", "fetch", "test", "fmt", "expand", "effects", "query", "guide", "lsp", "mcp"];

/// Why a command did not succeed.
pub enum Failure {
    /// Bad arguments: exit status 2.
    Usage(String),
    /// A file cannot be read or written: exit status 2.
    Io(String),
    /// Diagnostics, already rendered: exit status 1.
    Rejected(String),
}

/// Runs the command `argv[0]`, one of [`NAMES`].
#[cfg(not(target_arch = "wasm32"))]
pub fn run(argv: &[String]) -> ExitCode {
    let rest = &argv[1..];
    let done = match argv.first().map(String::as_str) {
        Some("new") => project::new(rest),
        Some("add") => project::add(rest),
        Some("fetch") => project::fetch(rest),
        Some("test") => test::test(rest),
        Some("fmt") => fmt::fmt(rest),
        Some("expand") => expand::expand(rest),
        Some("query") => lsp::query(rest),
        Some("guide") => guide::guide(rest),
        Some("lsp") => lsp::lsp(rest),
        Some("effects") => effects::effects(rest),
        Some("mcp") => mcp::mcp(rest),
        _ => Err(Failure::Usage("unknown command".into())),
    };
    match done {
        Ok(status) => ExitCode::from(status),
        Err(Failure::Usage(e)) => {
            complain!("vow: {e}\n{}", help::usage(argv.first().map_or("", String::as_str)));
            ExitCode::from(2)
        }
        Err(Failure::Io(e)) => {
            complain!("vow: {e}");
            ExitCode::from(2)
        }
        Err(Failure::Rejected(text)) => {
            complain!("{}", text.trim_end_matches('\n'));
            ExitCode::from(1)
        }
    }
}
