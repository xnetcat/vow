//! What `vow guide vec` and `vow guide vec.push` print: the signatures of the library, from its own text, without the laws and
//! helpers that `vow query std/vec.vow --symbols` has as well.

use std::fmt::Write as _;
use std::rc::Rc;

use vow_lsp::names::{Names, SiteKind};
use vow_lsp::session::{Session, Symbol};

use crate::{load, module_name, STD_FILES, STD_MODULES};

/// `MODULE: NAME..`, the names that programs use.
const USED: &str = include_str!("library.txt");

/// The functions of numbers that are in the checkers and that no file declares, those that have an operator left out.
const I64: &str = "\
fn i64.div(a: i64, b: i64) -> i64 where b != 0  // The quotient, cut toward zero: -3 for -19 and 5.
fn i64.rem(a: i64, b: i64) -> i64 where b != 0  // The rest, with the sign of `a`: -4 for -19 and 5.
fn i64.and(a: i64, b: i64) -> i64  // The bits that are set in both.
fn i64.or(a: i64, b: i64) -> i64  // The bits that are set in one of them.
fn i64.xor(a: i64, b: i64) -> i64  // The bits that are set in exactly one.
fn i64.shl(a: i64, n: i64) -> i64  // Shifted left by `n` modulo 64.
fn i64.shr_u(a: i64, n: i64) -> i64  // Shifted right, filled with zeros.
fn i64.shr_s(a: i64, n: i64) -> i64  // Shifted right, filled with the sign.
fn i64.ctz(a: i64) -> i64  // How many zeros are below the lowest bit that is set; 64 for 0.
fn i64.add_fits(a: i64, b: i64) -> Bool  // Whether the exact sum is an `i64`; `i64.sub_fits` and `i64.mul_fits` for `-` and `*`.
fn i64.add_or_stop(a: i64, b: i64) -> i64  // `a + b`, and the program ends if it does not fit; also `i64.sub_or_stop`, `i64.mul_or_stop`.
proc i64.add_must_fit(a: i64, b: i64) -> Eq(Bool, i64.add_fits(a, b), true)  // The proof that the sum fits, or the end of the program; also `i64.sub_must_fit`, `i64.mul_must_fit`.
";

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
    let all: Vec<_> = always.chain(STD_MODULES.iter().copied()).collect();
    // `map` is `std/map.vow` and not `std/laws/map.vow`, which has the same names.
    let path = all.iter().find(|(file, _)| file.strip_suffix(".vow") == Some(name));
    path.or_else(|| all.iter().find(|(file, _)| module_name(file) == name)).map(|(file, text)| (format!("{}{file}", load::LIBRARY), *text))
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

/// `vow guide Str`: what is always there and has the name of this type in front.
pub fn of_type(name: &str) -> Option<String> {
    let mut lines = if name == "i64" { I64.to_string() } else { String::new() };
    for s in STD_FILES.iter().flat_map(|(_, text)| symbols(text)) {
        let own = s.name.strip_prefix(name).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'));
        if own && !is_law(&s) && matches!(s.kind, SiteKind::Type | SiteKind::Fn | SiteKind::Proc) {
            lines += &line(&s);
        }
    }
    let functions = lines.lines().filter(|l| l.contains(&format!(" {name}."))).count();
    (functions > 0).then(|| format!("Always there, without an import.\n\n{}", lines.trim_end()))
}

/// `vow guide vec.push`: one declaration with all that its comment says.
pub fn of_name(name: &str) -> Option<String> {
    if let Some(l) = I64.lines().find(|l| l.split(['(', ' ']).nth(1) == Some(name)) {
        return Some(l.into());
    }
    let first = name.split('.').next()?;
    let always = STD_FILES.iter().map(|(_, text)| (String::new(), *text));
    // A file that names one of the interfaces of the operators imports nothing for it.
    let std = first == crate::STD_PREFIX;
    let operators = module("operators").filter(|_| std).map(|(_, text)| (String::new(), text));
    let there = module(first).filter(|_| !std).into_iter().map(|(import, text)| (format!("import \"{import}\";\n"), text));
    for (import, text) in there.chain(always).chain(operators) {
        for s in symbols(text) {
            if s.name == name || s.children.iter().any(|c| c.name == name && c.kind.is_member()) {
                let comment: String = s.comment.lines().map(|l| format!("// {l}\n")).collect();
                return Some(format!("{import}{comment}{}", signature(&s)));
            }
        }
    }
    None
}
