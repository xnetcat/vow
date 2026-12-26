//! What a condition says itself when it does not hold (docs/LANGUAGE.md 8.1): the function `f.says` beside `f`, whose value is a
//! `said.Text` of `std/said.vow`. It only makes a message. Nothing that it gives is part of a proof.

use vow_core::builtins::BOOL_TRUE;
use vow_core::{Decl, Diag, Inside};

use crate::check::Checker;
use crate::pretty::pretty;
use crate::value::{Head, Val, V};

/// The most pieces of a message.
const MOST_PIECES: usize = 2000;

impl Checker<'_> {
    /// The message for `goal`, when it says that a call of a function with a `says` is true, and where it points: a call that the kernel
    /// does not compute, or one whose value depends on what is not known.
    pub(crate) fn said(&self, goal: &V) -> Option<(String, Option<Box<Inside>>)> {
        let Val::Eq(_, call, truth) = &**goal else { return None };
        let (f, args) = match &**call {
            Val::Neu(Head::Global(f), args) => (f, args),
            // A call that came to a match on something that is not known here.
            Val::Neu(Head::Match(m), none) if none.is_empty() => m.call.as_ref().map(|(f, args)| (f, args))?,
            _ => return None,
        };
        if !matches!(&**truth, Val::Neu(Head::Global(t), none) if &**t == BOOL_TRUE && none.is_empty()) {
            return None;
        }
        let says = format!("{f}.says");
        if !self.same_parameters(f, &says) {
            return None;
        }
        let says = self.ev.eval(&[], &crate::term_util::global(&says));
        let mut left = args.iter().fold(says, |g, a| self.ev.apply(&g, a.clone()));
        let text = |which: &V| {
            let Val::Int(n) = **which else { return None };
            match &**args.get(usize::try_from(n).ok()?.checked_sub(1)?)? {
                Val::Str(s) => Some(s.clone()),
                _ => None,
            }
        };
        let place = |from: &V, to: &V| match (&**from, &**to) {
            (Val::Int(a), Val::Int(b)) => Some((usize::try_from(*a).ok()?, usize::try_from(*b).ok()?)),
            _ => None,
        };
        // Blanks at the end are no part of what is meant.
        let trimmed = |s: &[u8], from: usize, to: usize| {
            let part = s.get(from..to)?;
            Some(from + part.iter().rposition(|b| !b.is_ascii_whitespace()).map_or(0, |i| i + 1))
        };
        let (mut out, mut inside) = (Vec::new(), None);
        for _ in 0..MOST_PIECES {
            let now = left.clone();
            let Val::Neu(Head::Global(piece), fields) = &*now else { return None };
            let rest = match (&**piece, &fields[..]) {
                ("said.Text.end", []) => return Some((String::from_utf8_lossy(&out).into_owned(), inside)),
                ("said.Text.text", [s, rest]) => {
                    let Val::Str(s) = &**s else { return None };
                    out.extend_from_slice(s);
                    rest
                }
                ("said.Text.number", [n, rest]) => {
                    let Val::Int(n) = &**n else { return None };
                    out.extend(n.to_string().bytes());
                    rest
                }
                ("said.Text.letters", [n, rest]) => {
                    let Val::Int(n) = &**n else { return None };
                    out.extend(n.to_be_bytes().into_iter().skip_while(|b| *b == 0));
                    rest
                }
                ("said.Text.quote", [which, from, to, rest]) => {
                    let (from, to) = place(from, to)?;
                    let text = text(which)?;
                    out.extend_from_slice(text.get(from..trimmed(&text, from, to)?)?);
                    rest
                }
                ("said.Text.at", [which, from, to, rest]) => {
                    let (from, to) = place(from, to)?;
                    let text = text(which)?;
                    let to = trimmed(&text, from, to)?;
                    inside = Some(Box::new(Inside { text: text.to_vec(), from, to }));
                    rest
                }
                _ => return None,
            };
            left = rest.clone();
        }
        None
    }

    /// Whether both are functions, `says` with a value that the kernel can compute, and take the same.
    fn same_parameters(&self, f: &str, says: &str) -> bool {
        let of = |name: &str| self.ev.g.get(name).and_then(|g| g.decl.as_deref());
        let (Some(Decl::Fn(f)), Some(Decl::Fn(s))) = (of(f), of(says)) else { return false };
        let names: Vec<_> = f.params.iter().map(|p| p.name.clone()).collect();
        f.params.len() == s.params.len()
            && f.params.iter().zip(&s.params).enumerate().all(|(i, (a, b))| pretty(&a.ty, &names[..i]) == pretty(&b.ty, &names[..i]))
    }

    /// Whether `goal` is reported by what its function says.
    pub(crate) fn unproved_says(&self, goal: &V, span: vow_core::Span) -> Option<Diag> {
        let (message, inside) = self.said(goal)?;
        let mut d = Diag::new(crate::codes::E_AUTO_UNPROVED, span, message.replace(['\n', '\r'], " "));
        d.inside = inside;
        Some(d)
    }
}
