//! `auto(f, !g)` (docs/LANGUAGE.md 8.3): a proof is looked for with the lemma `f`, whatever its name is and wherever it is declared, and
//! without `g`.
//!
//! The parser writes it as `%use(f, %without(g, auto))`. The kernel reads the names here and looks for the proof; the elaborated term is
//! that proof, as for `auto` alone, so the second checker never meets these forms. The hash of a declaration has them in it, and what a
//! cache keeps depends on them.

use std::rc::Rc;

use vow_core::builtins::{USE, WITHOUT};
use vow_core::{Name, Span, Term, TermRef};

use crate::check::{Checker, R};
use crate::codes::E_AUTO_GOAL;
use crate::globals::Kind;
use crate::value::Val;

/// What an `auto` is told.
#[derive(Default)]
pub(crate) struct Told {
    pub uses: Vec<Name>,
    pub without: Vec<Name>,
}

/// The two arguments of `%use` or `%without`, if `t` is that, and whether it is the first.
#[inline]
fn form(t: &Term) -> Option<(bool, [&TermRef; 2])> {
    let Term::App { fun, arg: rest, .. } = t else { return None };
    let Term::App { fun, arg: lemma, .. } = &**fun else { return None };
    let Term::Global { name, .. } = &**fun else { return None };
    // Every call of two arguments comes here.
    if name.as_bytes().first() != Some(&b'%') {
        return None;
    }
    match &**name {
        USE => Some((true, [lemma, rest])),
        WITHOUT => Some((false, [lemma, rest])),
        _ => None,
    }
}

/// The place of `t` if it is an `auto`, told something or not.
pub(crate) fn auto_at(t: &Term) -> Option<Span> {
    match t {
        Term::Auto { span } => Some(*span),
        _ => auto_at(form(t)?.1[1]),
    }
}

impl Checker<'_> {
    /// What `t` tells its `auto`, or `None` if it is no such form.
    #[inline]
    pub(crate) fn told_in(&mut self, t: &Term) -> Option<R<(Rc<Told>, Span)>> {
        form(t)?;
        self.told_by(t)
    }

    #[inline(never)]
    fn told_by(&mut self, t: &Term) -> Option<R<(Rc<Told>, Span)>> {
        let mut told = Told::default();
        let mut rest = t;
        while let Some((uses, [lemma, next])) = form(rest) {
            let name = match &**lemma {
                Term::Global { name, .. } if self.says_equal(name) => name.clone(),
                _ => {
                    let what = match &**lemma {
                        Term::Global { name, .. } => format!("`{name}`"),
                        _ => "a variable".to_string(),
                    };
                    let message =
                        format!("expected the name of a lemma, a function whose result is an equation or a condition, found {what}");
                    let hint = "hint: `auto(f, !g)` uses the lemma `f` as well and leaves out `g`; the facts and functions in scope are always used";
                    self.diags.push(vow_core::Diag::new(E_AUTO_GOAL, lemma.span(), message).note(hint));
                    return Some(Err(()));
                }
            };
            if uses { &mut told.uses } else { &mut told.without }.push(name);
            rest = next;
        }
        let Term::Auto { span } = rest else { return None };
        Some(Ok((Rc::new(told), *span)))
    }

    /// Whether `name` is a function whose result is an equation. It may be the declaration that is being checked, which may prove itself
    /// for something smaller.
    fn says_equal(&self, name: &str) -> bool {
        let Some(g) = self.ev.g.get(name).filter(|g| matches!(g.kind, Kind::Axiom | Kind::Fn { .. })) else { return false };
        let mut ty = g.ty.clone();
        let mut n = 0;
        while let Val::Pi(_, _, _, rest) = &*ty {
            let next = self.ev.inst(rest, crate::value::vvar(n));
            ty = next;
            n += 1;
        }
        n > 0 && matches!(&*ty, Val::Eq(..))
    }

    /// Says of the proof at `span` that was not found when a lemma that it was told to use is used.
    pub(crate) fn not_with(&mut self, told: &Told, span: Span) {
        let (Some(name), Some(d)) = (told.uses.first(), self.diags.last_mut().filter(|d| d.span == span)) else { return };
        d.notes.push(format!(
            "hint: `auto` uses a lemma where a call in it is like one that is here; `ghost let _ = {name}(..);` in front says for which values"
        ));
    }

    /// The lemmas that `auto` was told to use as well. Not the one that is being checked: that is a proof only for something smaller, and
    /// the induction uses it so. Nor one that it was told to leave out, too.
    pub(crate) fn told_lemmas(&self) -> Vec<Name> {
        let uses = self.told.iter().flat_map(|t| &t.uses);
        uses.filter(|name| self.checking.as_ref() != Some(*name) && !self.left_out(name)).cloned().collect()
    }

    /// Whether `auto` was told to leave `name` out.
    pub(crate) fn left_out(&self, name: &str) -> bool {
        self.told.as_ref().is_some_and(|t| t.without.iter().any(|n| **n == *name))
    }
}
