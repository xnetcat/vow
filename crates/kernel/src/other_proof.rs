//! A term whose type is the expected equation but for which proof stands in a call: `f.unfold(1, 0)` says `f(1, 0) == f(0, 1)` with the
//! proof of `0 <= 0` that is in the body of `f`, and who writes the equation has another one there (docs/LANGUAGE.md 6.5).
//!
//! Conversion does not take two proofs of one fact for the same, and this file does not change that. The elaborated term is
//! `{ ghost let u = t; auto }`, whose `auto` is the proof of the one equation from the other, as if the program said so.

use std::rc::Rc;

use vow_core::{Mult, Name, Run, Span, Term, TermRef};

use crate::auto::Atoms;
use crate::check::{Checker, Ctx};
use crate::hash::{term_bytes, term_bytes_without};
use crate::laws::LAWS;
use crate::term_util::{mk, spine, unshift, walk};
use crate::value::{Head, Val, V};

impl Checker<'_> {
    /// A proof of `goal` from `e`, a term of the type `ty`, when both are equations that differ in proofs only.
    pub(crate) fn with_other_proofs(&mut self, ctx: &Ctx, (e, ty): (&TermRef, &V), goal: &V, span: Span) -> Option<TermRef> {
        if !matches!((&**ty, &**goal), (Val::Eq(..), Val::Eq(..))) {
            return None;
        }
        let (is, wanted) = (self.ev.quote(ctx.depth(), ty)?, self.ev.quote(ctx.depth(), goal)?);
        let atoms = Atoms::new(self.ev.g);
        let bytes = |t: &Term| term_bytes_without(t, &|name| atoms.proofs(name));
        if bytes(&is) != bytes(&wanted) {
            return None;
        }
        let mut known = ctx.clone();
        known.push_var("_".into(), Mult::Ghost, ty.clone());
        let before = self.diags.len();
        let proof = self.auto(&known, goal, None, span);
        self.diags.truncate(before);
        let is = self.proofs_again(ctx, is, ty, |me, ctx, t| me.check_type(ctx, t).map(|(e, _)| e));
        let (mult, name, run) = (Mult::Ghost, Name::from("_"), Run::Here);
        Some(mk(Term::Let { mult, name, ty: Some(is), val: e.clone(), body: proof.ok()?, span, run }))
    }

    /// The nearest variable whose type is `goal`, an equation. The search compares calls one by one and does not look into a function, as
    /// in `value(fn(i) => ..)`, so it may miss that a fact is the goal.
    pub(crate) fn as_in_scope(&self, ctx: &Ctx, goal: &V) -> Option<TermRef> {
        let Val::Eq(sort, ..) = &**goal else { return None };
        let of = |ty: &V| match (&**ty, &**sort) {
            (Val::Eq(s, ..), sort) => match (&**s, sort) {
                (Val::Neu(Head::Global(a), _), Val::Neu(Head::Global(b), _)) => a == b,
                _ => true,
            },
            _ => false,
        };
        let near = ctx.tys.iter().rev().enumerate().find(|(_, ty)| of(ty) && self.conv(ctx, ty, goal))?.0;
        Some(mk(Term::Var { idx: u32::try_from(near).ok()?, span: Span::NONE }))
    }

    /// The calls in `goal` about which there may be laws, a few of them.
    pub(crate) fn numbers_with_laws(&self, ctx: &Ctx, goal: &V, span: Span) -> Vec<V> {
        const MOST: usize = 8;
        let Some(goal) = self.ev.quote(ctx.depth(), goal) else { return Vec::new() };
        let mut out: Vec<TermRef> = Vec::new();
        walk(&goal, 0, &mut |t, under| {
            let t = Rc::new(t.clone());
            let (Term::Global { name, .. }, args) = spine(&t) else { return };
            let known = |law: &&str| self.is_law(&format!("{name}_{law}"), name, span);
            if out.len() < MOST && !args.is_empty() && LAWS.iter().any(known) {
                if let Ok(t) = unshift(&t, under) {
                    if out.iter().all(|o| term_bytes(o) != term_bytes(&t)) {
                        out.push(t);
                    }
                }
            }
        });
        out.iter().map(|t| self.ev.eval(&ctx.env, t)).collect()
    }
}
