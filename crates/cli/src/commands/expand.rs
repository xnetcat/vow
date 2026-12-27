//! `vow expand FILE`.

use std::path::Path;

use vow_core::{shown, Decl, Diag, FnDecl, Mult, Name, Span};

use super::Failure;
use crate::fmt::{format, light, FormatError};
use crate::{load, new_checker, parse_loaded, render, say, DeclChecker, Parsed, Source, FIRST_USER_FILE};

/// Prints what the file does not say itself, in its order. In the layout of `vow fmt`, after a comment
/// that says what it is: for each `derive` the declarations, and each declaration that uses short
/// forms (LANGUAGE.md 3.7) without them and without its comments. For each `needs`, each `where T: Name`,
/// each instance, each call that gets functions of one and each `?` a comment.
pub fn expand(argv: &[String]) -> Result<u8, Failure> {
    let [file] = argv else { return Err(Failure::Usage("`vow expand` takes one FILE".into())) };
    if file.starts_with('-') {
        return Err(Failure::Usage(format!("unknown option `{file}`")));
    }
    let bytes = crate::disk::read_named(Path::new(file)).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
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
    let mut texts: Vec<(u32, String)> = Vec::new();
    // An import that does not check hides nothing of what the `derive`s stand for.
    if let Some(root) = loaded.file(loaded.first_file) {
        for l in light::Before::of(loaded).and_then(|before| light::in_full(before, &root.text)).unwrap_or_default() {
            let (name, at) = (shown::written(&l.name), l.span.start);
            texts.push((
                at,
                match &l.text {
                    Some((text, true)) => format!("// `{name}` in full\n{text}"),
                    Some((text, false)) => {
                        format!("// `{name}` in full, where a variable that another one hides has a number after its name\n{text}")
                    }
                    None => format!("// `{name}` uses short forms and does not check, so it is not shown in full\n"),
                },
            ));
        }
    }
    let derived = parsed.derived.iter().filter(|d| d.span.file == loaded.first_file).flat_map(vow_syntax::Derived::all);
    texts.extend(derived.map(|d| (d.span.start, format!("// `{}` of `{}`\n{}", d.word, shown::written(&d.data), d.text))));
    for (at, text) in texts {
        found.push((at, laid_out(text)));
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

/// `text` in the one layout. Where that is not possible it is shown as it is, and what else there is to show stays.
fn laid_out(text: String) -> String {
    let why = match format(&text) {
        Ok(text) => return text,
        Err(FormatError::Syntax(diags)) => diags.first().map(|d| d.message.clone()).unwrap_or_default(),
        Err(FormatError::Unfaithful(why)) => why,
    };
    format!("// This is not laid out: {why} (a bug in vow)\n{text}")
}

/// The parameters that `needs` adds to each proc of `file`, as comments.
fn needs(parsed: &Parsed, file: u32) -> Vec<(u32, String)> {
    let mut out = Vec::new();
    for (_, d) in &parsed.decls {
        for f in d.fns().filter(|f| f.span.file == file) {
            let names: Vec<Name> = f.params.iter().map(|p| p.name.clone()).collect();
            // `SERVICE.operation`: but for the members of interfaces, nothing else that a parameter is called
            // has a dot. A service is itself a proc with its operations as parameters.
            let of = |n: &str| n.rsplit_once('.').is_some_and(|(service, _)| *service != *f.name) && !is_member(f, n);
            let added = f.params.iter().enumerate().filter(|(_, p)| of(&p.name));
            let lines: Vec<String> = added
                .map(|(i, p)| format!("//   {}: {}\n", shown::written(&p.name), shown::written(&vow_kernel::pretty(&p.ty, &names[..i]))))
                .collect();
            if !lines.is_empty() {
                out.push((
                    f.span.start,
                    format!("// `{}` takes what it `needs` after its other arguments\n{}", shown::written(&f.name), lines.concat()),
                ));
            }
        }
    }
    out
}

/// Whether the parameter `name` of `f` is the member of an interface for one of its type parameters: `T.Ord.le`.
fn is_member(f: &FnDecl, name: &str) -> bool {
    name.split_once('.').is_some_and(|(of, _)| f.params.iter().take_while(|p| *p.name != *name).any(|p| *p.name == *of))
}

/// What `d`, a declaration of `file` that is elaborated, gets from instances, as comments: its own parameters, that it is one of
/// their functions, and what its calls take.
fn from_instances(parsed: &Parsed, d: &Decl, shown: &str) -> Vec<(u32, String)> {
    let mut out = Vec::new();
    for f in d.fns() {
        let names: Vec<Name> = f.params.iter().map(|p| p.name.clone()).collect();
        let ty = |i: usize| {
            let p = &f.params[i];
            let ghost = if p.mult == Mult::Ghost { "ghost " } else { "" };
            format!("{ghost}{}: {}", vow_core::shown::name(&p.name), vow_kernel::pretty(&p.ty, &names[..i]))
        };
        let given: Vec<usize> = (0..names.len()).filter(|i| is_member(f, &names[*i])).collect();
        let source = parsed.sources.get(f.span.file as usize).map_or("", |s| s.text.as_str());
        // The functions that check an interface have the names of its members, and say nothing new.
        let own =
            given.last().is_some_and(|i| names[*i].split_once('.').is_some_and(|(_, m)| *m == *f.name)) || f.name.ends_with(".default");
        if parsed.members.contains_key(&*f.name) {
            let of: Vec<String> = (0..names.len()).map(ty).collect();
            out.push((
                f.span.start,
                format!("// the instance has `{}({}) -> {}`\n", f.name, of.join(", "), vow_kernel::pretty(&f.ret, &names)),
            ));
        } else if !given.is_empty() && !own {
            let lines: String = given.iter().map(|i| format!("//   {}\n", ty(*i))).collect();
            out.push((f.span.start, format!("// `{}` takes for its `where`, behind the type\n{lines}", f.name)));
        }
        let mut calls: Vec<(Span, Vec<Name>)> = Vec::new();
        for (at, name) in vow_kernel::members_in(f, &|n| parsed.members.contains_key(n)) {
            match calls.iter_mut().find(|c| c.0 == at) {
                Some(c) => c.1.push(name),
                None => calls.push((at, vec![name])),
            }
        }
        for (at, members) in calls.into_iter().filter(|_| !own) {
            let (place, text) = (render::position(source, at.start as usize), source.get(at.start as usize..at.end as usize).unwrap_or(""));
            // A default of the interface that the instance took over calls from the head of the instance.
            if text.is_empty() || (at.start == f.span.start && parsed.members.contains_key(&*f.name)) {
                continue;
            }
            let members: Vec<String> = members.iter().map(|m| format!("`{m}`")).collect();
            out.push((at.start, format!("// `{text}` at {shown}:{}:{} takes {}\n", place.line, place.col, members.join(", "))));
        }
    }
    out
}

/// What each `?` of `file` does with a failure, and what follows from instances, as comments. That depends on types and on what is
/// alive, so the program is checked, as far as the last of them.
fn passed(
    parsed: &Parsed,
    file: u32,
    shown: &str,
    checker: impl FnOnce() -> Box<dyn DeclChecker>,
) -> Result<Vec<(u32, String)>, Vec<Diag>> {
    let wanted =
        |d: &Decl| d.span().file == file && (vow_kernel::passes_on(d) || vow_kernel::asks(d) || parsed.members.contains_key(&**d.name()));
    let Some(last) = parsed.decls.iter().rposition(|(_, d)| wanted(d)) else { return Ok(Vec::new()) };
    let mut checker = checker();
    let mut out: Vec<(u32, String)> = Vec::new();
    for (_, d) in &parsed.decls[..=last] {
        if wanted(d) {
            for p in checker.env().passed(d) {
                let at = parsed.sources.get(file as usize).map(|s| render::position(&s.text, p.span.start as usize));
                let at = at.map_or(String::new(), |p| format!(":{}:{}", p.line, p.col));
                let arms: String = p.arms.iter().map(|a| format!("//   {}\n", shown::written(a))).collect();
                out.push((p.span.start, format!("// `?` at {shown}{at}\n{arms}")));
            }
        }
        let elaborated = checker.check_decl(d)?;
        if d.span().file == file && !parsed.members.is_empty() {
            out.extend(from_instances(parsed, &elaborated, shown).into_iter().map(|(at, text)| (at, shown::written(&text).into())));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::laid_out;

    /// One text that cannot be laid out took all the others with it.
    #[test]
    fn a_text_that_cannot_be_laid_out_is_shown() {
        assert_eq!(laid_out("fn f( ) -> i64 {1}\n".into()), "fn f() -> i64 { 1 }\n");
        let shown = laid_out("fn f( -> i64 {1}\n".into());
        assert!(shown.starts_with("// This is not laid out: ") && shown.ends_with(" (a bug in vow)\nfn f( -> i64 {1}\n"), "{shown}");
    }
}
