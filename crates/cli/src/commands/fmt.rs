//! `vow fmt FILE... [--light] [--check]`.

use std::os::unix::fs::PermissionsExt;
use std::path::Path;

use super::Failure;
use crate::files::write_file;
use crate::fmt::{format_file, format_light, FormatError};
use crate::{complain, render, say, Source};

/// Formats each file, or with `--check` only says which would change. Status 1 when a
/// file does not parse, or with `--check` is not in the canonical layout. `--light` also puts
/// short forms for long ones, and then the file has to check.
pub fn fmt(argv: &[String]) -> Result<u8, Failure> {
    let (mut check, mut light) = (false, false);
    let mut files = Vec::new();
    for a in argv {
        match a.as_str() {
            "--check" => check = true,
            "--light" => light = true,
            s if s.starts_with('-') => return Err(Failure::Usage(format!("unknown option `{s}`"))),
            _ => files.push(a),
        }
    }
    if files.is_empty() {
        return Err(Failure::Usage("missing FILE".into()));
    }
    let mut status = 0;
    for file in files {
        let path = Path::new(file);
        let io = |e: std::io::Error| Failure::Io(format!("cannot read {file}: {e}"));
        let bytes = crate::disk::read_named(path).map_err(io)?;
        let text = String::from_utf8(bytes).map_err(|_| Failure::Io(format!("{file} is not valid UTF-8")))?;
        let out = match if light { format_light(file, &text) } else { format_file(file, &text) } {
            Ok(out) => out,
            Err(FormatError::Syntax(diags)) => {
                let sources = [Source { path: file.clone(), text }];
                for d in &diags {
                    complain!("{}", render::human(d, &sources, file).trim_end_matches('\n'));
                }
                complain!("{}", format!("{file}: {} error(s), not formatted\n{}", diags.len(), super::guide::more(&diags)).trim_end());
                status = 1;
                continue;
            }
            Err(FormatError::Unfaithful(why)) => {
                complain!("vow: {file} is left as it is: {why} (a bug in `vow fmt`)");
                status = 1;
                continue;
            }
        };
        if out == text {
            continue;
        }
        if check {
            say!("{file}");
            status = 1;
            continue;
        }
        // A symbolic link stays one: the file it leads to is rewritten.
        let target = std::fs::canonicalize(path).map_err(io)?;
        let mode = std::fs::metadata(&target).map_err(io)?.permissions().mode() & 0o7777;
        write_file(&target, out.as_bytes(), mode).map_err(|e| Failure::Io(format!("cannot write {file}: {e}")))?;
        say!("formatted {file}");
    }
    Ok(status)
}
