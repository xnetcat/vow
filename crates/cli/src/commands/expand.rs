//! `vow expand FILE`.

use std::path::Path;

use vow_core::Diag;

use super::Failure;
use crate::fmt::{format, FormatError};
use crate::{load, parse_loaded, render, say, Source, FIRST_USER_FILE};

/// Prints what each `derive` of the file stands for: the declarations, in the layout of `vow
/// fmt`, after a comment that names the type and the word.
pub fn expand(argv: &[String]) -> Result<u8, Failure> {
    let [file] = argv else { return Err(Failure::Usage("`vow expand` takes one FILE".into())) };
    if file.starts_with('-') {
        return Err(Failure::Usage(format!("unknown option `{file}`")));
    }
    let bytes = std::fs::read(Path::new(file)).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
    let text = String::from_utf8(bytes).map_err(|_| Failure::Io(format!("{file} is not valid UTF-8")))?;
    let loaded = load::load(file, Some(text), FIRST_USER_FILE).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
    match written(&loaded) {
        Ok(text) if text.is_empty() => Ok(0),
        Ok(text) => {
            say!("{}", text.trim_end());
            Ok(0)
        }
        Err(Refused::Diags(sources, diags)) => {
            let mut out: String = diags.iter().map(|d| render::human(d, &sources, file)).collect();
            out += &format!("{} error(s)\n{}", diags.len(), super::guide::more(&diags));
            Err(Failure::Rejected(out))
        }
        Err(Refused::Layout(why)) => Err(Failure::Io(why)),
    }
}

/// Why nothing was expanded.
pub enum Refused {
    /// The program has errors.
    Diags(Vec<Source>, Vec<Diag>),
    /// What was written has none of the forms that `vow fmt` knows.
    Layout(String),
}

/// What `vow expand` prints for the root of `loaded`.
pub fn written(loaded: &load::Loaded) -> Result<String, Refused> {
    let parsed = parse_loaded(loaded);
    if !parsed.diags.is_empty() {
        return Err(Refused::Diags(parsed.sources, parsed.diags));
    }
    let mut out = String::new();
    for d in parsed.derived.iter().filter(|d| d.span.file == loaded.first_file) {
        let text = format(&format!("// `{}` of `{}`\n{}", d.word, d.data, d.text)).map_err(|e| {
            let why = match e {
                FormatError::Syntax(diags) => diags.first().map(|d| d.message.clone()).unwrap_or_default(),
                FormatError::Unfaithful(why) => why,
            };
            Refused::Layout(format!("what `derive` wrote cannot be laid out: {why} (a bug in vow)"))
        })?;
        if !out.is_empty() {
            out.push('\n');
        }
        out.push_str(text.trim_end());
        out.push('\n');
    }
    Ok(out)
}
