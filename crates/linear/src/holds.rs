//! Function values that borrow (LANGUAGE.md 7.2, rule 9).
//!
//! A function value *holds* the variables from outside that its body borrows. It can be called
//! any number of times for as long as it is there, so this is allowed only where the checker
//! sees how long that is:
//!
//! - a lambda that is an argument of a call (of a function with a body, or of a function
//!   variable, with all its arguments) is there until the call returns, and holds its variables
//!   like a `ref` argument does;
//! - a lambda that is the value of a `let` is there wherever its name is used, and each use is a
//!   borrow of what it holds: as what is called, as an argument like above, as the value of
//!   another `let`, or inside another function value, which then holds the same.
//!
//! Everywhere else a lambda holds nothing. What the function that is called does with its
//! parameter is not seen here: one that would keep it (in a `fun.Proc`, or for a thread that it
//! starts) is refused where its instance for this lambda is made (`vow-lower`, `kept`).

use vow_core::{Mult, Span, Term};

use crate::codes::*;
use crate::{show, Checker, Status};

/// A lambda whose body is being walked.
pub(crate) struct Lambda {
    /// Binders below this level are outside of it.
    pub(crate) frame: usize,
    /// Whether it stands where it may borrow them.
    pub(crate) may: bool,
    /// What it borrows so far, `None` for nothing. A variable that is itself borrowed from the
    /// caller, and not a part of an owned one, is there for ever: it adds no level.
    pub(crate) held: Held,
}

/// The owned variables that a function value borrows, with a place where it does, or `None`
/// when it borrows nothing at all.
pub(crate) type Held = Option<Vec<(usize, Span)>>;

/// Adds `more` to `held`, each variable once: a function that calls another twice, and is itself called
/// twice, would else hold four of each.
fn add(held: &mut Held, more: impl IntoIterator<Item = (usize, Span)>) {
    let held = held.get_or_insert_default();
    for (level, span) in more {
        if !held.iter().any(|(l, _)| *l == level) {
            held.push((level, span));
        }
    }
}

/// What a function value is evaluated for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum For {
    /// An argument of the innermost call that is being walked.
    Call,
    /// The value of the `let` that follows.
    Let,
}

impl<'a> Checker<'a> {
    /// Whether `t` may be a function value that borrows, as the value of a `let` or an argument.
    pub(crate) fn is_function(&self, t: &Term) -> bool {
        match t {
            Term::Lam { .. } => true,
            Term::Var { idx, .. } => self.level(*idx).is_some_and(|l| self.binders[l].held.is_some()),
            _ => false,
        }
    }

    /// Whether function values that borrow may take part in the call of `head`, as what is
    /// called or as arguments, and one that could is there: when the call can run on its own.
    pub(crate) fn with_functions(&self, head: &Term, params: &[Mult], args: &[&Term]) -> bool {
        let runs = match head {
            Term::Global { name, .. } => self.sigs.runs(name).is_some(),
            t => matches!(t, Term::Var { .. }),
        };
        let mut among = args.iter().zip(params).filter(|(_, m)| **m == Mult::Many).map(|(a, _)| *a);
        runs && args.len() == params.len() && (self.is_function(head) || among.any(|a| self.is_function(a)))
    }

    /// Adds to what the function value for `of` holds.
    pub(crate) fn hold(&mut self, of: For, held: Held) {
        let to = match of {
            For::Call => self.calls.last_mut(),
            For::Let => Some(&mut self.named),
        };
        if let (Some(to), Some(held)) = (to, held) {
            add(to, held);
        }
    }

    /// Notes that the lambdas being walked borrow the variable at `level`, which is outside the
    /// innermost. False when one of them may not.
    pub(crate) fn borrow_from_outside(&mut self, level: usize, span: Span) -> bool {
        if self.lambdas.iter().any(|l| level < l.frame && !l.may) {
            return false;
        }
        let owners: Vec<usize> = match &self.binders[level].held {
            Some(held) => held.iter().map(|(l, _)| *l).collect(),
            None => self.owner(level).into_iter().collect(),
        };
        for l in &mut self.lambdas {
            if level < l.frame {
                add(&mut l.held, owners.iter().filter(|o| **o < l.frame).map(|o| (*o, span)));
            }
        }
        true
    }

    /// Uses the function variable at `level`, which holds something, where that is allowed.
    pub(crate) fn use_function(&mut self, level: usize, span: Span) -> Held {
        if !self.reachable || self.binders[level].quiet {
            return None;
        }
        if level < self.frame && !self.borrow_from_outside(level, span) {
            self.function_escapes(level, span);
            return None;
        }
        let held = self.binders[level].held.clone()?;
        let gone = held.iter().find_map(|(l, _)| match self.status[*l] {
            Status::Consumed { span, .. } if !self.binders[*l].quiet => Some((*l, span)),
            _ => None,
        });
        if let Some((l, first)) = gone {
            let (name, whole) = (self.binders[level].name.clone(), self.binders[l].name.clone());
            let msg = format!("the function `{name}` is used after `{whole}`, which it borrows, was consumed");
            let notes = vec![
                format!("variable: {name}"),
                format!("`{whole}` was consumed here: {}", show(first)),
                format!("hint: use `{name}` before `{whole}` is consumed"),
            ];
            self.report(level, E_HOLDS_CONSUMED, span, msg, notes);
            return None;
        }
        Some(held.into_iter().map(|(l, _)| (l, span)).collect())
    }

    /// Reports the use of a function variable that holds something as an ordinary value.
    pub(crate) fn function_escapes(&mut self, level: usize, span: Span) {
        let b = &self.binders[level];
        let what = b.held.iter().flatten().next().map_or("a borrowed value".to_string(), |(l, _)| format!("`{}`", self.binders[*l].name));
        let msg = format!("the function `{}` borrows {what}, so it cannot be used as a value here", b.name);
        let notes = vec![
            format!("variable: {}", b.name),
            format!("declared here: {}", show(b.span)),
            "hint: such a function can be called and be an argument of a call of a `fn` or `proc`, and nothing else".into(),
        ];
        self.report(level, E_CAPTURED, span, msg, notes);
    }
}
