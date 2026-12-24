//! `vow expand FILE`.

use std::path::Path;

use super::Failure;
use crate::fmt::{format, FormatError};
use crate::{load, parse_loaded, render, say, FIRST_USER_FILE};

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
    let parsed = parse_loaded(&loaded);
    if !parsed.diags.is_empty() {
        let mut out: String = parsed.diags.iter().map(|d| render::human(d, &parsed.sources, file)).collect();
        out += &format!("{} error(s)\n{}", parsed.diags.len(), super::guide::more(&parsed.diags));
        return Err(Failure::Rejected(out));
    }
    for (n, d) in parsed.derived.iter().filter(|d| d.span.file == loaded.first_file).enumerate() {
        let text = format(&format!("// `{}` of `{}`\n{}", d.word, d.data, d.text)).map_err(|e| {
            let why = match e {
                FormatError::Syntax(diags) => diags.first().map(|d| d.message.clone()).unwrap_or_default(),
                FormatError::Unfaithful(why) => why,
            };
            Failure::Io(format!("what `derive` wrote cannot be laid out: {why} (a bug in vow)"))
        })?;
        if n > 0 {
            say!("");
        }
        say!("{}", text.trim_end());
    }
    Ok(0)
}
