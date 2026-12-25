//! What an editor shows between the words of a program: the types that nobody wrote, and the arguments that a call leaves
//! out (LANGUAGE.md 3.6 and 3.7).

use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::path::Path;

use vow_core::rewrite::{Found, Slot};
use vow_core::shown::conditions;
use vow_core::Span;
use vow_syntax::{Tok, Token};

use crate::names::{Names, Role};
use crate::outline::range;
use crate::session::{Session, Stop, Stopped};

/// The characters of a type that are shown. All of it is one move of the mouse away.
const MAX_SHOWN: usize = 40;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hint {
    /// The byte before which it stands.
    pub at: usize,
    pub text: String,
    /// All of it, when `text` is only its beginning.
    pub whole: Option<String>,
    /// Whether it is an argument. Otherwise it is the type of the name before it.
    pub argument: bool,
}

fn bytes(s: Span) -> Range<usize> {
    s.start as usize..s.end as usize
}

fn hint(at: usize, (before, text, after): (&str, &str, &str), argument: bool) -> Hint {
    let text = conditions(text).split_whitespace().collect::<Vec<_>>().join(" ");
    let short = text.char_indices().nth(MAX_SHOWN).map(|(i, _)| format!("{before}{}..{after}", &text[..i]));
    let whole = short.is_some().then_some(text.clone());
    Hint { at, text: short.unwrap_or_else(|| format!("{before}{text}{after}")), whole, argument }
}

/// Whether the value says its type itself.
fn is_plain(value: &[Token]) -> bool {
    matches!(value, [t] if matches!(&t.tok, Tok::Int(_) | Tok::Float(_) | Tok::Str(_)))
        || matches!(value, [t] if matches!(&t.tok, Tok::Ident(w) if w == "true" || w == "false"))
}

/// Where the arguments that are written start, and where the closing bracket is, of the call whose bracket is `tokens[open]`.
fn arguments(tokens: &[Token], open: usize) -> Option<(Vec<usize>, usize)> {
    let (mut starts, mut depth, mut new) = (Vec::new(), 0, true);
    for t in &tokens[open..] {
        let at = range(t).start;
        match t.tok {
            Tok::RParen | Tok::RBrace | Tok::RBracket => {
                depth -= 1;
                if depth == 0 {
                    return Some((starts, at));
                }
            }
            Tok::Comma if depth == 1 => {
                new = true;
                continue;
            }
            Tok::Eof => return None,
            _ => {}
        }
        if depth > 0 && std::mem::take(&mut new) {
            starts.push(at);
        }
        depth += i32::from(matches!(t.tok, Tok::LParen | Tok::LBrace | Tok::LBracket));
    }
    None
}

/// The hints for what was found in `names`. `calls` says whether arguments are wanted, too.
fn hints(names: &Names, found: &[Found], calls: bool) -> Vec<Hint> {
    let tokens = &names.tokens;
    let first = |at: usize| tokens.partition_point(|t| range(t).start < at);
    let mut out = Vec::new();
    // An arm can be checked several times.
    let mut seen: HashSet<(Span, Slot)> = HashSet::new();
    let mut left: HashMap<usize, Vec<(usize, &Found)>> = HashMap::new();
    for f in found.iter().filter(|f| seen.insert((f.at, f.slot))) {
        let at = bytes(f.at);
        // A name that means something else there would mislead. An argument counts all the same.
        if f.hidden && !matches!(f.slot, Slot::Argument(_)) {
            continue;
        }
        match f.slot {
            // The element that `for x in v` calls `x`.
            Slot::Variable if names.loops.iter().filter_map(|l| l.each).any(|i| names.binders[i].at == at) => {
                out.push(hint(at.end, (": ", &f.text, ""), false));
            }
            Slot::Variable => {
                let Some(l) = names.lets.iter().find(|l| l.value == at && l.binder.is_some()) else { continue };
                let value = &tokens[first(at.start)..first(at.end)];
                if !is_plain(value) {
                    out.push(hint(l.name.end, (": ", &f.text, ""), false));
                }
            }
            Slot::Pattern(n) => {
                // The variables of the pattern stand between the brackets behind the constructor.
                let start = first(at.start);
                // The place of `let of(x, y) = a;` is all of it.
                let start = start + usize::from(tokens.get(start).is_some_and(|t| t.tok == Tok::Let));
                let Some(open) = tokens[start..].iter().position(|t| t.tok != Tok::Dot && !matches!(t.tok, Tok::Ident(_))) else {
                    continue;
                };
                let open = start + open;
                if tokens[open].tok != Tok::LParen || range(&tokens[open]).start >= at.end {
                    continue;
                }
                let Some((starts, _)) = arguments(tokens, open) else { continue };
                let binder = |at: usize| names.binders.iter().find(|b| b.role == Role::Pattern && b.at.start == at && b.name != "_");
                if let Some(b) = starts.get(n).and_then(|at| binder(*at)) {
                    out.push(hint(b.at.end, (": ", &f.text, ""), false));
                }
            }
            Slot::Parameter => {
                if names.binders.iter().any(|b| b.at == at && b.name != "_") {
                    out.push(hint(at.end, (": ", &f.text, ""), false));
                }
            }
            Slot::Argument(n) if calls => left.entry(at.end).or_default().push((n, f)),
            _ => {}
        }
    }
    for (end, mut all) in left {
        let open = first(end);
        // An operator and other short forms have no place for an argument.
        if tokens.get(open).is_none_or(|t| t.tok != Tok::LParen || range(t).start != end) {
            continue;
        }
        let Some((starts, close)) = arguments(tokens, open) else { continue };
        all.sort_by_key(|a| a.0);
        all.dedup_by_key(|a| a.0);
        let written = starts.len();
        for (i, (n, f)) in all.into_iter().enumerate() {
            // So many of those that are written come before it.
            let before = n - i;
            let text = if f.hidden { "_" } else { &f.text };
            out.push(match starts.get(before) {
                Some(at) => hint(*at, ("", text, ", "), true),
                None => {
                    let comma = if written > 0 || i > 0 { ", " } else { "" };
                    hint(close, (comma, text, ""), true)
                }
            });
        }
    }
    // Of several at one place the order is that of the arguments.
    out.sort_by_key(|h| h.at);
    out
}

impl Session {
    /// The hints in the bytes `within` of the open file `path`.
    pub fn hints(&mut self, path: &Path, within: Range<usize>, calls: bool, stop: Stop) -> Result<Vec<Hint>, Stopped> {
        let Some(text) = self.engine.text(path).cloned() else { return Ok(Vec::new()) };
        let found = self.engine.found(path, within.clone(), stop).ok_or(Stopped)?;
        let names = self.names(&text);
        let mut all = hints(&names, &found, calls);
        all.retain(|h| within.start <= h.at && h.at <= within.end);
        Ok(all)
    }
}
