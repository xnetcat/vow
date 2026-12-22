//! The commands around packages and source files: `vow new`, `add`, `fetch`, `test` and
//! `fmt`. Exit status as for the other commands: 0 success, 1 diagnostics, 2 usage or IO
//! error.

mod project;

use std::process::ExitCode;

/// The commands handled here.
pub const NAMES: &[&str] = &["new", "add", "fetch"];

/// The help text of these commands.
pub const USAGE: &str = "\
  vow new NAME
  vow add NAME --path DIR | --git URL --rev COMMIT
  vow fetch";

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
        _ => Err(Failure::Usage("unknown command".into())),
    };
    match done {
        Ok(status) => ExitCode::from(status),
        Err(Failure::Usage(e)) => {
            eprintln!("vow: {e}\n{usage}");
            ExitCode::from(2)
        }
        Err(Failure::Io(e)) => {
            eprintln!("vow: {e}");
            ExitCode::from(2)
        }
        Err(Failure::Rejected(text)) => {
            eprint!("{text}");
            ExitCode::from(1)
        }
    }
}
