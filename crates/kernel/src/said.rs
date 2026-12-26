//! What a condition says itself when it does not hold (docs/LANGUAGE.md 8.1): the function `f.says` beside `f`, whose value is a
//! `said.Text` of `std/said.vow`. It only makes a message. Nothing that it gives is part of a proof.

use vow_core::builtins::BOOL_TRUE;
use vow_core::{Decl, Diag, Inside, Span};

use crate::check::Checker;
use crate::laws::Param;
use crate::pretty::pretty;
use crate::value::{Budget, Head, Val, STEP_LIMIT, V};

/// The steps for a message, which the declaration does not pay.
const SAYS_LIMIT: u64 = STEP_LIMIT;

/// The most pieces of a message.
const MOST_PIECES: usize = 2000;

impl Checker<'_> {
    /// The message for `goal`, when it says that a call of a function with a `says` is true, and where it points: a call that the kernel
    /// does not compute, or one whose value depends on what is not known. `proof` is the parameter that the goal is of.
    fn said(&self, goal: &V, proof: Option<&Param>) -> Option<(String, Option<Box<Inside>>)> {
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
        let argument = |which: &V| {
            let Val::Int(n) = **which else { return None };
            args.get(usize::try_from(n).ok()?.checked_sub(1)?)
        };
        let text = |which: &V| match &**argument(which)? {
            Val::Str(s) => Some(s.clone()),
            _ => None,
        };
        // The argument of the call that has the same text. When there are two, the one that is the same value.
        let given = |which: &V| {
            let (text, own) = (text(which)?, argument(which)?);
            let of = |v: &V| matches!(&**v, Val::Str(s) if *s == text);
            let before = &proof?.before;
            let found = before.iter().find(|(v, _)| std::rc::Rc::ptr_eq(v, own)).or_else(|| before.iter().find(|(v, _)| of(v)))?;
            Some(found.1).filter(|at| *at != Span::NONE)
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
                    inside = Some(Box::new(Inside { text: text.to_vec(), from, to, argument: given(which) }));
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
    pub(crate) fn unproved_says(&self, goal: &V, proof: Option<&Param>, span: Span) -> Option<Diag> {
        let own = Checker::with_budget(self.ev.g, self.in_proc, Budget::new(SAYS_LIMIT));
        let (message, inside) = own.said(goal, proof)?;
        let mut d = Diag::new(crate::codes::E_AUTO_UNPROVED, span, message.replace(|c: char| c.is_control(), " "));
        d.inside = inside;
        Some(d)
    }
}
