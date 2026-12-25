//! What `vow guide vec` and `vow guide vec.push` print: the signatures of the library, from its own text, without the laws and
//! helpers that `vow query std/vec.vow --symbols` has as well.

use std::fmt::Write as _;
use std::rc::Rc;

use vow_lsp::names::{Names, SiteKind};
use vow_lsp::session::{Session, Symbol};

use crate::{load, module_name, STD_FILES, STD_MODULES};

/// `MODULE: NAME..`, the names that programs use.
const USED: &str = include_str!("library.txt");

/// The modules of [`USED`] with their names.
pub fn used() -> impl Iterator<Item = (&'static str, Vec<&'static str>)> {
    let lines = USED.lines().filter(|l| !l.starts_with('#'));
    lines.filter_map(|l| l.split_once(": ")).map(|(module, names)| (module, names.split(' ').collect()))
}

/// The module that `name` means, `vec`, `std/vec` or `std/vec.vow`: how it is imported, and its text.
fn module(name: &str) -> Option<(String, &'static str)> {
    let name = name.strip_prefix(load::LIBRARY).unwrap_or(name);
    let name = name.strip_suffix(".vow").unwrap_or(name);
    let always = STD_FILES.iter().map(|(path, text)| (path.strip_prefix("<std>/").unwrap_or(path), *text));
    let mut all = always.chain(STD_MODULES.iter().copied());
    all.find(|(file, _)| file.strip_suffix(".vow") == Some(name) || module_name(file) == name)
        .map(|(file, text)| (format!("{}{file}", load::LIBRARY), text))
}

fn symbols(text: &str) -> Vec<Symbol> {
    Session::symbols(&Names::of(Rc::from(text)))
}

/// The declaration as a caller needs it.
fn signature(s: &Symbol) -> String {
    let text = s.signature.trim_start_matches("builtin ").replace(" )", ")");
    text.trim_end_matches([' ', '{']).into()
}

/// Whether what it gives is a fact and not a value.
fn is_law(s: &Symbol) -> bool {
    let result = s.signature.rsplit_once("->").map_or("", |(_, r)| r.split(" where ").next().unwrap_or(r));
    s.kind == SiteKind::Axiom || ["Eq(", " <= ", " < ", " == ", "&&", "||"].iter().any(|sign| result.contains(sign))
}

/// The first sentence of a comment, on one line.
fn first_sentence(comment: &str) -> String {
    let line = comment.split_whitespace().collect::<Vec<_>>().join(" ");
    // Not the dots of `f(.. x ..)`.
    match line.match_indices(". ").find(|(at, _)| !line[..*at].ends_with(['.', '('])) {
        Some((at, _)) => line[..=at].into(),
        None => line,
    }
}

/// The type that a call gives, without its arguments: `table.Inserted` for `.. -> table.Inserted(Str, V)`.
fn result_type(s: &Symbol) -> Option<&str> {
    let (_, result) = s.signature.rsplit_once("-> ").filter(|_| matches!(s.kind, SiteKind::Fn | SiteKind::Proc))?;
    result.split(['(', ' ']).next().filter(|name| name.contains('.'))
}

/// A line about `s`, with the first sentence of its comment.
fn line(s: &Symbol) -> String {
    let comment = if s.comment.is_empty() { String::new() } else { format!("  // {}", first_sentence(&s.comment)) };
    format!("{}{comment}\n", signature(s))
}

/// `vow guide MODULE`: a declaration on a line, with the first sentence about it. A type that has to be taken apart to use what a
/// function gives stands behind the first such function.
pub fn of_module(name: &str) -> Option<String> {
    let (import, text) = module(name)?;
    let module_name = module_name(&import);
    let names = used().find(|(m, _)| *m == module_name).map(|(_, names)| names);
    let all = symbols(text);
    let shown: Vec<&Symbol> = all
        .iter()
        .filter(|s| match &names {
            Some(names) => names.contains(&s.name.strip_prefix(module_name).and_then(|n| n.strip_prefix('.')).unwrap_or(&s.name)),
            None => !is_law(s),
        })
        .collect();
    let mut there: Vec<String> = shown.iter().filter(|s| s.kind == SiteKind::Type).map(|s| s.name.clone()).collect();
    let mut others: Vec<(String, Vec<Symbol>)> = Vec::new();
    let always = STD_FILES.iter().any(|(path, _)| path.ends_with(&import[load::LIBRARY.len()..]));
    let mut out = if always { "Always there, without an import.\n\n".into() } else { format!("import \"{import}\";\n\n") };
    for s in &shown {
        out += &line(s);
        let Some(ty) = result_type(s).filter(|ty| !there.iter().any(|t| t == ty)) else { continue };
        there.push(ty.into());
        let owner = ty.split('.').next().unwrap_or(ty);
        if owner == module_name {
            out += &all.iter().find(|s| s.name == ty && s.kind == SiteKind::Type).map(line).unwrap_or_default();
            continue;
        }
        if !others.iter().any(|(m, _)| m == owner) {
            others.push((owner.into(), module(owner).map(|(_, text)| symbols(text)).unwrap_or_default()));
        }
        let of_owner = others.iter().find(|(m, _)| m == owner).map_or(&[][..], |(_, s)| s);
        out += &of_owner.iter().find(|s| s.name == ty && s.kind == SiteKind::Type).map(line).unwrap_or_default();
    }
    let _ = write!(out, "\n{} of {} declarations; all of them: vow query {import} --symbols", shown.len(), all.len());
    Some(out)
}

/// `vow guide vec.push`: one declaration with all that its comment says.
pub fn of_name(name: &str) -> Option<String> {
    let first = name.split('.').next()?;
    let always = STD_FILES.iter().map(|(_, text)| (String::new(), *text));
    let there = module(first).into_iter().map(|(import, text)| (format!("import \"{import}\";\n"), text));
    for (import, text) in there.chain(always) {
        for s in symbols(text) {
            if s.name == name || s.children.iter().any(|c| c.name == name && c.kind.is_member()) {
                let comment: String = s.comment.lines().map(|l| format!("// {l}\n")).collect();
                return Some(format!("{import}{comment}{}", signature(&s)));
            }
        }
    }
    None
}
