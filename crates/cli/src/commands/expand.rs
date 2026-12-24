//! `vow expand FILE`.

use std::path::Path;

use vow_core::{Decl, Diag, Name};

use super::Failure;
use crate::fmt::{format, FormatError};
use crate::{load, new_checker, parse_loaded, render, say, DeclChecker, Parsed, Source, FIRST_USER_FILE};

/// Prints what the file does not say itself, in its order: for each `derive` the declarations, in the
/// layout of `vow fmt`, after a comment that names the type and the word; for each `needs` and each `?`
/// a comment.
pub fn expand(argv: &[String]) -> Result<u8, Failure> {
    let [file] = argv else { return Err(Failure::Usage("`vow expand` takes one FILE".into())) };
    if file.starts_with('-') {
        return Err(Failure::Usage(format!("unknown option `{file}`")));
    }
    let bytes = std::fs::read(Path::new(file)).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
    let text = String::from_utf8(bytes).map_err(|_| Failure::Io(format!("{file} is not valid UTF-8")))?;
    let loaded = load::load(file, Some(text), FIRST_USER_FILE).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
    match written(&loaded, file, || new_checker(false, true)) {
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

/// What `vow expand` prints for the root of `loaded`, which is called `shown`. `checker` makes the one that
/// says what each `?` stands for; it is asked for only when there is one.
pub fn written(loaded: &load::Loaded, shown: &str, checker: impl FnOnce() -> Box<dyn DeclChecker>) -> Result<String, Refused> {
    let parsed = parse_loaded(loaded);
    if !parsed.diags.is_empty() {
        return Err(Refused::Diags(parsed.sources, parsed.diags));
    }
    // Each with where it is in the file.
    let mut found: Vec<(u32, String)> = needs(&parsed, loaded.first_file);
    match passed(&parsed, loaded.first_file, shown, checker) {
        Ok(more) => found.extend(more),
        Err(diags) => return Err(Refused::Diags(parsed.sources, diags)),
    }
    for d in parsed.derived.iter().filter(|d| d.span.file == loaded.first_file) {
        let text = format(&format!("// `{}` of `{}`\n{}", d.word, d.data, d.text)).map_err(|e| {
            let why = match e {
                FormatError::Syntax(diags) => diags.first().map(|d| d.message.clone()).unwrap_or_default(),
                FormatError::Unfaithful(why) => why,
            };
            Refused::Layout(format!("what `derive` wrote cannot be laid out: {why} (a bug in vow)"))
        })?;
        found.push((d.span.start, text));
    }
    // What is written for one type keeps its order.
    found.sort_by_key(|f| f.0);
    let mut out = String::new();
    for (_, text) in found {
        if !out.is_empty() {
            out.push('\n');
        }
        out.push_str(text.trim_end());
        out.push('\n');
    }
    Ok(out)
}

/// The parameters that `needs` adds to each proc of `file`, as comments.
fn needs(parsed: &Parsed, file: u32) -> Vec<(u32, String)> {
    let mut out = Vec::new();
    for (_, d) in &parsed.decls {
        for f in d.fns().filter(|f| f.span.file == file) {
            let names: Vec<Name> = f.params.iter().map(|p| p.name.clone()).collect();
            // `SERVICE.operation`: nothing else that a parameter is called has a dot. A service is itself a
            // proc with its operations as parameters.
            let of = |n: &str| n.rsplit_once('.').is_some_and(|(service, _)| *service != *f.name);
            let added = f.params.iter().enumerate().filter(|(_, p)| of(&p.name));
            let lines: Vec<String> = added.map(|(i, p)| format!("//   {}: {}\n", p.name, vow_kernel::pretty(&p.ty, &names[..i]))).collect();
            if !lines.is_empty() {
                out.push((f.span.start, format!("// `{}` takes what it `needs` after its other arguments\n{}", f.name, lines.concat())));
            }
        }
    }
    out
}

/// What each `?` of `file` does with a failure, as comments. That depends on types and on what is
/// alive, so the program is checked, as far as the last of them.
fn passed(parsed: &Parsed, file: u32, shown: &str, checker: impl FnOnce() -> Box<dyn DeclChecker>) -> Result<Vec<(u32, String)>, Vec<Diag>> {
    let wanted = |d: &Decl| d.span().file == file && vow_kernel::passes_on(d);
    let Some(last) = parsed.decls.iter().rposition(|(_, d)| wanted(d)) else { return Ok(Vec::new()) };
    let mut checker = checker();
    let mut out: Vec<(u32, String)> = Vec::new();
    for (_, d) in &parsed.decls[..=last] {
        if wanted(d) {
            for p in checker.env().passed(d) {
                let at = parsed.sources.get(file as usize).map(|s| render::position(&s.text, p.span.start as usize));
                let at = at.map_or(String::new(), |p| format!(":{}:{}", p.line, p.col));
                let arms: String = p.arms.iter().map(|a| format!("//   {a}\n")).collect();
                out.push((p.span.start, format!("// `?` at {shown}{at}\n{arms}")));
            }
        }
        checker.check_decl(d)?;
    }
    Ok(out)
}
