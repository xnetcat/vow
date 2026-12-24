//! The commands around packages and source files: `vow new`, `add`, `fetch`, `test`, `fmt`,
//! `expand`, `effects`, `query` and `lsp`. Exit status as for the other commands: 0 success, 1 diagnostics, 2 usage or IO
//! error.

mod effects;
mod expand;
mod fmt;
pub mod lsp;
mod project;
mod property;
mod test;

use std::process::ExitCode;

use crate::complain;

/// The commands handled here.
pub const NAMES: &[&str] = &["new", "add", "fetch", "test", "fmt", "expand", "query", "lsp", "effects"];

/// The help text of these commands.
pub const USAGE: &str = "  vow new NAME
  vow add NAME --path DIR | --git URL --rev COMMIT
  vow fetch
  vow test [FILE...] [--filter TEXT] [--json] [--timeout SECONDS] [--memory MIB] [--jobs N]
           [--cases N] [--seed N] [--shrink SECONDS] [--replay CHOICES]
           [--rerun] [--no-cache] [--no-recheck] [--no-opt]
  vow fmt FILE... [--check]
  vow expand FILE
  vow effects FILE [--json]
  vow query FILE --at LINE:COL | --symbols [--json]
  vow lsp";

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
pub fn run(argv: &[String], usage: &str) -> ExitCode {
    let rest = &argv[1..];
    let done = match argv.first().map(String::as_str) {
        Some("new") => project::new(rest),
        Some("add") => project::add(rest),
        Some("fetch") => project::fetch(rest),
        Some("test") => test::test(rest),
        Some("fmt") => fmt::fmt(rest),
        Some("expand") => expand::expand(rest),
        Some("query") => lsp::query(rest),
        Some("lsp") => lsp::lsp(rest),
        Some("effects") => effects::effects(rest),
        _ => Err(Failure::Usage("unknown command".into())),
    };
    match done {
        Ok(status) => ExitCode::from(status),
        Err(Failure::Usage(e)) => {
            complain!("vow: {e}\n{usage}");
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
