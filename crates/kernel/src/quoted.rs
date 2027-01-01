//! The types of the variables in scope that can be facts, as terms. The checks of one goal ask for them several times, and so do the
//! goals of one call. They are kept for two contexts, as long as the values and types in them are the very same: that of the last
//! question, and one that adds laws to it (laws.rs).
//!
//! The normal form of a fact can be large, and most goals ask for it once. Many of those do not fit into the caches of the processor, and
//! to keep them takes longer than to write them again. So only so many nodes are kept ([`ROOM`]), and each of the others goes before the
//! next one is written.

use std::rc::Rc;

use vow_core::builtins::{BOOL, I64};
use vow_core::{Term, TermRef};

use crate::check::Ctx;
use crate::term_util::walk;
use crate::value::{Ev, Head, Val, V};

/// The most nodes of the terms that are kept for a context.
const ROOM: usize = 1 << 13;

#[derive(Default)]
pub(crate) struct Quoted {
    /// The one that was used last comes first.
    contexts: [Written; 2],
}

/// The values are held here, so their addresses stay theirs.
#[derive(Default)]
struct Written {
    env: Vec<V>,
    tys: Vec<V>,
    /// The type of each variable in each form ([`Ev::form`]), and whether writing it told `Ev::opened`.
    forms: [Vec<Option<(TermRef, bool)>>; 4],
    /// The nodes in them.
    nodes: usize,
    /// When the parts got their numbers (`Numbers::round`).
    round: u32,
}

impl Written {
    fn is_of(&self, ctx: &Ctx, round: u32) -> bool {
        let same = |a: &[V], b: &[V]| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| Rc::ptr_eq(a, b));
        self.round == round && same(&self.tys, &ctx.tys) && same(&self.env, &ctx.env)
    }
}

impl Quoted {
    /// Gives `take` those types with the levels of their variables, in scope of all variables, as `ev` writes them now: within
    /// [`Ev::folding`] of this context or outside of it. One with a hole is left out. With `nearest` the last variable comes first.
    pub fn each(&mut self, ev: &Ev, ctx: &Ctx, nearest: bool, mut take: impl FnMut(usize, &TermRef)) {
        let round = ev.numbers.borrow().round();
        if !self.contexts[0].is_of(ctx, round) {
            self.contexts.swap(0, 1);
            if !self.contexts[0].is_of(ctx, round) {
                self.contexts[0] = Written { round, env: ctx.env.clone(), tys: ctx.tys.clone(), ..Written::default() };
            }
        }
        let Written { forms, nodes, .. } = &mut self.contexts[0];
        let form = &mut forms[ev.form()];
        form.resize(ctx.tys.len(), None);
        for i in 0..form.len() {
            let level = if nearest { form.len() - 1 - i } else { i };
            if let Some((t, opened)) = &form[level] {
                ev.opened.set(ev.opened.get() || *opened);
                take(level, t);
                continue;
            }
            let before = ev.opened.replace(false);
            let t = written(ev, ctx.depth(), &ctx.tys[level]);
            let opened = ev.opened.get();
            ev.opened.set(before || opened);
            let Some((size, t)) = t.and_then(|t| Some((whole(&t)?, t))) else { continue };
            take(level, &t);
            if *nodes + size <= ROOM {
                *nodes += size;
                form[level] = Some((t, opened));
            }
        }
    }
}

/// The number of nodes of `t`, if it has no hole.
fn whole(t: &Term) -> Option<usize> {
    let (mut nodes, mut hole) = (0, false);
    walk(t, 0, &mut |n, _| {
        nodes += 1;
        hole |= matches!(n, Term::Hole { .. });
    });
    (!hole).then_some(nodes)
}

/// Only an equation of numbers or truth values can be a fact. Everything else is not written.
fn written(ev: &Ev, depth: usize, ty: &V) -> Option<TermRef> {
    let arith = |a: &V| matches!(&**a, Val::Neu(Head::Global(n), args) if args.is_empty() && matches!(&**n, I64 | BOOL));
    if !matches!(&**ty, Val::Eq(a, ..) if arith(a)) {
        return None;
    }
    ev.quote_fact(depth, ty)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::globals::Globals;
    use crate::hash::term_bytes;
    use crate::value::{vglobal, vvar, NUMBERED};
    use vow_core::Mult;

    /// `each` of contexts that come in turns, with each of the two in all forms: what is kept is what is written anew. Two contexts may
    /// have the very same types while another variable has the value that stands in them.
    #[test]
    fn what_is_kept_is_what_is_written() {
        let g = Globals::default();
        let ev = Ev::new(&g);
        let call = |f: &str, x: &V| -> V { Rc::new(Val::Neu(Head::Global(f.into()), vec![x.clone()])) };
        let (number, named, value) = (vglobal(I64), vglobal("T"), call("f", &vvar(0)));
        let fact: V = Rc::new(Val::Eq(number.clone(), call("g", &value), vvar(0)));
        // Written out it has more nodes than are kept, and as a value a few.
        let twice = |x: V| -> V { Rc::new(Val::Neu(Head::Global("h".into()), vec![x.clone(), x])) };
        let large: V = Rc::new(Val::Eq(number.clone(), (0..13).fold(vvar(0), |x, _| twice(x)), vvar(0)));
        let of = |tys: &[&V], vals: &[V]| {
            let mut ctx = Ctx::default();
            tys.iter().zip(vals).for_each(|(ty, v)| ctx.push("x".into(), Mult::Many, (*ty).clone(), v.clone(), true));
            ctx
        };
        let contexts = [
            of(&[&number, &named, &fact], &[vvar(0), value.clone(), vvar(2)]),
            of(&[&number, &named, &fact], &[vvar(0), vvar(1), vvar(2)]),
            of(&[&number, &fact, &fact], &[vvar(0), vvar(1), vvar(2)]),
            of(&[&number, &named, &fact, &number], &[vvar(0), value.clone(), vvar(2), vvar(3)]),
            of(&[&number, &named], &[vvar(0), value]),
            of(&[&number, &fact, &large, &fact], &[vvar(0), vvar(1), vvar(2), vvar(3)]),
        ];
        let said = |q: &mut Quoted, ctx: &Ctx| {
            let read = |q: &mut Quoted| {
                let mut all = Vec::new();
                q.each(&ev, ctx, false, |l, t| all.push((l, term_bytes(t))));
                let mut turned = Vec::new();
                q.each(&ev, ctx, true, |l, t| turned.insert(0, (l, term_bytes(t))));
                assert_eq!(all, turned);
                all
            };
            let short = ev.folding(&ctx.env, &ctx.tys, true, || read(q));
            let opened = ev.folding(&ctx.env, &ctx.tys, true, || ev.opening(|| read(q)));
            [read(q), short, opened, ev.in_full(|| read(q))]
        };
        let mut kept = Quoted::default();
        for step in [0, 0, 1, 0, 2, 5, 5, 1, 3, 2, 4, 5, 3, 0, 4, 0, 1, 1, 2] {
            assert_eq!(said(&mut kept, &contexts[step]), said(&mut Quoted::default(), &contexts[step]), "{step}");
        }
        let short = |i: usize| said(&mut Quoted::default(), &contexts[i])[1].clone();
        assert_ne!(short(0), short(1));
        // The same question again takes no steps.
        let ctx = &contexts[0];
        said(&mut kept, ctx);
        let before = ev.budget.used();
        said(&mut kept, ctx);
        assert_eq!(ev.budget.used(), before);
        // Of the last context the large one alone is not kept.
        said(&mut kept, &contexts[5]);
        let written = &kept.contexts[0];
        let kept = |form: usize| written.forms[form].iter().map(Option::is_some).collect::<Vec<_>>();
        assert!(written.nodes <= ROOM && (0..3).all(|form| kept(form) == [false, true, false, true]));
        // With numbers in it, it is as small as the others.
        assert_eq!(kept(NUMBERED), [false, true, true, true]);
    }
}
