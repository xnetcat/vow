//! The commands around packages and source files: `vow new`, `add`, `fetch`, `test`, `bench`, `lint`, `profile`, `doc`, `fmt`,
//! `expand`, `effects`, `core`, `query`, `guide`, `lsp` and `mcp`. Exit status as for the other commands: 0 success, 1 diagnostics, 2 usage or IO
//! error.

#[cfg(not(target_arch = "wasm32"))]
mod bench;
#[cfg(not(target_arch = "wasm32"))]
mod completions;
#[cfg(not(target_arch = "wasm32"))]
mod core;
#[cfg(not(target_arch = "wasm32"))]
mod doc;
#[cfg(not(target_arch = "wasm32"))]
mod effects;
pub mod expand;
#[cfg(not(target_arch = "wasm32"))]
mod fmt;
pub mod guide;
pub mod help;
pub mod library;
#[cfg(not(target_arch = "wasm32"))]
mod lint;
pub mod lsp;
#[cfg(not(target_arch = "wasm32"))]
mod mcp;
#[cfg(not(target_arch = "wasm32"))]
mod orders;
#[cfg(not(target_arch = "wasm32"))]
mod profile;
#[cfg(not(target_arch = "wasm32"))]
mod project;
#[cfg(not(target_arch = "wasm32"))]
mod property;
#[cfg(not(target_arch = "wasm32"))]
pub mod remote;
#[cfg(not(target_arch = "wasm32"))]
mod test;
#[cfg(not(target_arch = "wasm32"))]
pub use test::alone;
#[cfg(not(target_arch = "wasm32"))]
mod update;
#[cfg(not(target_arch = "wasm32"))]
pub mod watch;

#[cfg(not(target_arch = "wasm32"))]
use std::process::ExitCode;

#[cfg(not(target_arch = "wasm32"))]
use crate::complain;

/// The commands handled here.
pub const NAMES: &[&str] = &[
    "new",
    "add",
    "fetch",
    "test",
    "fmt",
    "expand",
    "effects",
    "core",
    "query",
    "guide",
    "lsp",
    "bench",
    "lint",
    "profile",
    "doc",
    "update",
    "completions",
    "mcp",
];

/// Why a command did not succeed.
pub enum Failure {
    /// Bad arguments: exit status 2.
    Usage(String),
    /// A file cannot be read or written: exit status 2.
    Io(String),
    /// Diagnostics, already rendered: exit status 1.
    Rejected(String),
}

/// Runs the command `argv[0]`, one of [`NAMES`], or any with `--watch`.
#[cfg(not(target_arch = "wasm32"))]
pub fn run(argv: &[String]) -> ExitCode {
    if watch::asked(argv) {
        return ended(argv, watch::watch(argv));
    }
    let rest = &argv[1..];
    let done = match argv.first().map(String::as_str) {
        Some("new") => project::new(rest),
        Some("add") => project::add(rest),
        Some("fetch") => project::fetch(rest),
        Some("test") => test::test(rest),
        Some("bench") => bench::bench(rest),
        Some("lint") => lint::lint(rest),
        Some("doc") => doc::doc_command(rest),
        Some("profile") => profile::profile(rest),
        Some("fmt") => fmt::fmt(rest),
        Some("expand") => expand::expand(rest),
        Some("query") => lsp::query(rest),
        Some("guide") => guide::guide(rest),
        Some("lsp") => lsp::lsp(rest),
        Some("update") => update::update(rest),
        Some("completions") => completions::completions(rest),
        Some("effects") => effects::effects(rest),
        Some("core") => core::core(rest),
        Some("mcp") => mcp::mcp(rest),
        _ => Err(Failure::Usage("unknown command".into())),
    };
    ended(argv, done)
}

/// Says why the command `argv` did not succeed, and gives its exit status.
#[cfg(not(target_arch = "wasm32"))]
pub fn ended(argv: &[String], done: Result<u8, Failure>) -> ExitCode {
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
