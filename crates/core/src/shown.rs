//! Names and types as they are shown to people.

/// The name `name` of a variable in a term, without the `%` of one that the program does not write:
/// the front end puts it before the names of its own (a value moved to its sequence point, a part of a
/// pattern without a name), so that nothing takes them for the program's. One that has a number as well, such as `%%round%7`
/// for the count of a `for`, is shown as the word.
pub fn name(name: &str) -> &str {
    let name = name.strip_prefix('%').unwrap_or(name);
    name.strip_prefix('%').and_then(|n| n.split_once('%')).map_or(name, |(word, _)| word)
}

/// `text`, in which each `Eq(Bool, e, true)` is written as the condition `e` that it is
/// (docs/LANGUAGE.md 3.7), and `Eq(Bool, e, false)` as `not e`. Everything else stays as it is, so also
/// what is not whole.
pub fn conditions(text: &str) -> String {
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
    use super::conditions;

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
