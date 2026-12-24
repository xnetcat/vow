//! Printing. `println!` panics when nobody reads the output any more, as in
//! `vow check f.vow | head -0`.

use std::fmt::Arguments;
use std::io::{ErrorKind, Write};

/// Prints a line on standard output. When it cannot be written the command ends here, with
/// the status of an output error: silently when the reader has gone.
pub fn say(line: Arguments<'_>) {
    let mut out = std::io::stdout().lock();
    if let Err(e) = writeln!(out, "{line}").and_then(|()| out.flush()) {
        if e.kind() != ErrorKind::BrokenPipe {
            complain(format_args!("vow: cannot write to standard output: {e}"));
        }
        std::process::exit(2);
    }
}

/// Prints a line on standard error. When that cannot be written there is nobody to tell; the exit
/// status still says what happened.
pub fn complain(line: Arguments<'_>) {
    let _ = writeln!(std::io::stderr().lock(), "{line}");
}

/// [`say`] with a format string.
#[macro_export]
macro_rules! say {
    ($($t:tt)*) => { $crate::say::say(format_args!($($t)*)) };
}

/// [`complain`] with a format string.
#[macro_export]
macro_rules! complain {
    ($($t:tt)*) => { $crate::say::complain(format_args!($($t)*)) };
}
