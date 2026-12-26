//! Names and types as they are shown to people.

use std::borrow::Cow;

use crate::Diag;

/// The name `name` of a variable in a term, without the `%` of one that the program does not write:
/// the front end puts it before the names of its own (a value moved to its sequence point, a part of a
/// pattern without a name), so that nothing takes them for the program's. One that has a number as well, such as `%%round%7`
/// for the count of a `for`, is shown as the word.
pub fn name(name: &str) -> &str {
    let name = name.strip_prefix('%').unwrap_or(name);
    name.strip_prefix('%').and_then(|n| n.split_once('%')).map_or(name, |(word, _)| word)
}

/// What stands behind a name that a program and a module of the library both declare, where it is the program's (docs/LANGUAGE.md
/// 4.1). No text has it in a name.
pub const OWN: &str = "%own";

/// `name` with `mark` behind its first part.
pub fn marked(name: &str, mark: &str) -> String {
    let (first, rest) = name.split_at(name.find('.').unwrap_or(name.len()));
    format!("{first}{mark}{rest}")
}

/// What the checkers say of a program that has names of its own beside those of the library. `module` gives the file of the library
/// that declares a name, if the program does, too: then `path.join` is the program's in what is shown, and that of the library is
/// `std/path.vow:path.join`.
pub fn apart(mut d: Diag, module: &dyn Fn(&str) -> Option<String>) -> Diag {
    let values = d.values.iter_mut().flat_map(|(a, b)| [a, b]);
    for text in std::iter::once(&mut d.message).chain(&mut d.notes).chain(values) {
        *text = with_modules(text, module);
    }
    d
}

/// The same for one text.
pub fn with_modules(text: &str, module: &dyn Fn(&str) -> Option<String>) -> String {
    let in_path = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '.');
    let (mut out, mut rest) = (String::new(), text);
    while let Some(at) = rest.find(in_path) {
        let (before, from) = rest.split_at(at);
        let (path, after) = from.split_at(from.find(|c| !in_path(c)).unwrap_or(from.len()));
        out += before;
        // A constructor has the file of its type. What stands before a `%` is no whole name, and behind a `/` is a file.
        let name = path.trim_end_matches('.');
        if !after.starts_with('%') && !out.ends_with(['/', '%']) {
            if let Some(file) = name.match_indices('.').map(|(i, _)| i).chain([name.len()]).find_map(|i| module(&name[..i])) {
                out += &format!("{file}:");
            }
        }
        out += path;
        rest = after;
    }
    written(&(out + rest)).into_owned()
}

/// `text`, a name or a message about names, with the names as the program writes them.
pub fn written(text: &str) -> Cow<'_, str> {
    let in_name = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut done = 0;
    for (at, _) in text.match_indices(OWN) {
        let (before, after) = (&text[..at], &text[at + OWN.len()..]);
        let first = before[before.trim_end_matches(in_name).len()..].chars().next();
        if first.is_some_and(|c| !c.is_ascii_digit()) && !after.starts_with(in_name) {
            out += &text[done..at];
            done = at + OWN.len();
        }
    }
    match done {
        0 => text.into(),
        _ => (out + &text[done..]).into(),
    }
}

/// `text`, in which each `Eq(Bool, e, true)` is written as the condition `e` that it is
/// (docs/LANGUAGE.md 3.7), and `Eq(Bool, e, false)` as `not e`. Everything else stays as it is, so also
/// what is not whole. Names are as the program writes them ([`written`]).
pub fn conditions(text: &str) -> String {
    let text = &*written(text);
    /// A bracket that is open: where its text starts in the output, where each of its parts does, and
    /// whether it is that of an `Eq(..)`.
    struct Open {
        at: usize,
        parts: Vec<usize>,
        eq: bool,
    }
    let mut out = String::with_capacity(text.len());
    let mut open: Vec<Open> = Vec::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '"' => {
                // A string literal, whose brackets are none.
                out.push(c);
                while let Some(c) = chars.next() {
                    out.push(c);
                    match c {
                        '\\' => out.extend(chars.next()),
                        '"' => break,
                        _ => {}
                    }
                }
                continue;
            }
            '(' | '[' | '{' => {
                let eq =
                    c == '(' && out.strip_suffix("Eq").is_some_and(|b| !b.ends_with(|c: char| c.is_alphanumeric() || c == '_' || c == '.'));
                out.push(c);
                open.push(Open { at: out.len(), parts: vec![out.len()], eq });
                continue;
            }
            ',' => {
                if let Some(o) = open.last_mut() {
                    o.parts.push(out.len() + 1);
                }
            }
            ')' | ']' | '}' => {
                let shown = open.pop().filter(|o| o.eq && c == ')').and_then(|o| {
                    let &[ty, cond, value] = o.parts.as_slice() else { return None };
                    let part = |from: usize, to: usize| out.get(from..to).map(str::trim);
                    let e = part(cond, value - 1).filter(|_| part(ty, cond - 1) == Some("Bool"))?;
                    match part(value, out.len())? {
                        "true" => Some((o.at, e.to_string())),
                        "false" if is_operand(e) => Some((o.at, format!("not {e}"))),
                        "false" => Some((o.at, format!("not ({e})"))),
                        _ => None,
                    }
                });
                if let Some((at, shown)) = shown {
                    out.truncate(at - "Eq(".len());
                    out.push_str(&shown);
                    continue;
                }
            }
            _ => {}
        }
        out.push(c);
    }
    out
}

/// Whether `e` has no space outside of brackets: it is a name or a call.
fn is_operand(e: &str) -> bool {
    let mut depth = 0usize;
    e.chars().all(|c| {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            _ => {}
        }
        depth > 0 || !c.is_whitespace()
    })
}

#[cfg(test)]
mod tests {
    use super::{apart, conditions, written};
    use crate::Diag;

    #[test]
    fn a_name_of_the_program_and_one_of_the_library() {
        let raw = "`path%own.join(a, x.path.join)` is no `path.join(b)`, but path.join.unfold of std/path.vow: \"9%owner, path%owned\".";
        let module = |n: &str| (n == "path.join").then(|| "std/path.vow".to_string());
        let d = apart(Diag::new("E0000", crate::Span::NONE, raw).note("path.join"), &module);
        assert_eq!(
            d.message,
            "`path.join(a, x.path.join)` is no `std/path.vow:path.join(b)`, but std/path.vow:path.join.unfold of std/path.vow: \"9%owner, \
             path%owned\"."
        );
        assert_eq!(d.notes, ["std/path.vow:path.join"]);
        assert_eq!(written("T%own"), "T");
        assert_eq!(written("50%own `a%own.b%own`"), "50%own `a.b`");
    }

    #[test]
    fn equations_with_true_and_false_are_conditions() {
        for (text, shown) in [
            ("expected: Eq(Bool, 0 <= i, true)", "expected: 0 <= i"),
            ("Eq(Bool, i < n, false)", "not (i < n)"),
            ("Eq(Bool, f(a, b), false)", "not f(a, b)"),
            ("ghost h: Eq(Bool, map.has(m, \"a)\"), true), i: i64", "ghost h: map.has(m, \"a)\"), i: i64"),
            ("(ghost h: Eq(Bool, a, true)) -> Eq(Bool, b, true)", "(ghost h: a) -> b"),
            // One inside another.
            ("Eq(Bool, f(Eq(Bool, a, true)), true)", "f(a)"),
            ("Eq(Bool, match x { a => b, c => d }, true)", "match x { a => b, c => d }"),
            // Another equation, another name, and one that is cut off.
            ("Eq(i64, a, b)", "Eq(i64, a, b)"),
            ("Eq(Bool, a, b)", "Eq(Bool, a, b)"),
            ("x.Eq(Bool, a, true)", "x.Eq(Bool, a, true)"),
            ("Eq(Bool, a < b... (9000 characters in all)", "Eq(Bool, a < b... (9000 characters in all)"),
            (") ] , \"", ") ] , \""),
        ] {
            assert_eq!(conditions(text), shown);
        }
    }
}
