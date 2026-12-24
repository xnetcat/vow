//! `vow expand FILE`.

use std::path::Path;

use super::Failure;
use crate::fmt::{format, light, FormatError};
use crate::{load, parse_loaded, render, say, FIRST_USER_FILE};

/// Prints what each `derive` of the file stands for, and then each declaration that uses short
/// forms (LANGUAGE.md 3.7) without them and without its comments, in the layout of `vow fmt` and
/// after a comment that says what it is.
pub fn expand(argv: &[String]) -> Result<u8, Failure> {
    let [file] = argv else { return Err(Failure::Usage("`vow expand` takes one FILE".into())) };
    if file.starts_with('-') {
        return Err(Failure::Usage(format!("unknown option `{file}`")));
    }
    let bytes = std::fs::read(Path::new(file)).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
    let text = String::from_utf8(bytes).map_err(|_| Failure::Io(format!("{file} is not valid UTF-8")))?;
    let loaded = load::load(file, Some(text.clone()), FIRST_USER_FILE).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
    let parsed = parse_loaded(&loaded);
    if !parsed.diags.is_empty() {
        let mut out: String = parsed.diags.iter().map(|d| render::human(d, &parsed.sources, file)).collect();
        out += &format!("{} error(s)", parsed.diags.len());
        return Err(Failure::Rejected(out));
    }
    let derived = parsed.derived.iter().filter(|d| d.span.file == loaded.first_file);
    let mut texts: Vec<String> = derived.map(|d| format!("// `{}` of `{}`\n{}", d.word, d.data, d.text)).collect();
    // An import that does not check hides nothing of what the `derive`s stand for.
    for l in light::Before::new(file, &text, &|_| None).and_then(|before| light::in_full(before, &text)).unwrap_or_default() {
        texts.push(match l {
            Ok(l) if l.exact => format!("// `{}` in full\n{}", l.name, l.text),
            Ok(l) => format!("// `{}` in full, where a variable that another one hides has a number after its name\n{}", l.name, l.text),
            Err(name) => format!("// `{name}` uses short forms and does not check, so it is not shown in full\n"),
        });
    }
    for (n, t) in texts.iter().enumerate() {
        let text = format(t).map_err(|e| {
            let why = match e {
                FormatError::Syntax(diags) => diags.first().map(|d| d.message.clone()).unwrap_or_default(),
                FormatError::Unfaithful(why) => why,
            };
            Failure::Io(format!("what a short form stands for cannot be laid out: {why} (a bug in vow)"))
        })?;
        if n > 0 {
            say!("");
        }
        say!("{}", text.trim_end());
    }
    Ok(0)
}
