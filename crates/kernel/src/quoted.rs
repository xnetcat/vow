//! The types of the variables in scope that can be facts, as terms. The checks of one goal ask for them several times, and so do the
//! goals of one call. They are kept for two contexts, as long as the values and types in them are the very same: that of the last
//! question, and one that adds laws to it (laws.rs).

use std::rc::Rc;

use vow_core::builtins::{BOOL, I64};
use vow_core::TermRef;

use crate::check::Ctx;
use crate::value::{Ev, Head, Val, V};

/// The types of one context, each with the level of its variable.
type Types = Rc<[(usize, TermRef)]>;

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
    /// In each form ([`Ev::form`]), and what writing them told `Ev::opened`.
    forms: [Option<(Types, bool)>; 3],
}

impl Written {
    fn is_of(&self, ctx: &Ctx) -> bool {
        let same = |a: &[V], b: &[V]| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| Rc::ptr_eq(a, b));
        same(&self.tys, &ctx.tys) && same(&self.env, &ctx.env)
    }
}

impl Quoted {
    /// Those types, in scope of all variables, as `ev` writes them now: within [`Ev::folding`] of this context or outside of it.
    pub fn types(&mut self, ev: &Ev, ctx: &Ctx) -> Types {
        if !self.contexts[0].is_of(ctx) {
            self.contexts.swap(0, 1);
            if !self.contexts[0].is_of(ctx) {
                self.contexts[0] = Written { env: ctx.env.clone(), tys: ctx.tys.clone(), forms: Default::default() };
            }
        }
        let form = &mut self.contexts[0].forms[ev.form()];
        if let Some((types, opened)) = form {
            ev.opened.set(ev.opened.get() || *opened);
            return types.clone();
        }
        let before = ev.opened.replace(false);
        let types: Types = ctx.tys.iter().enumerate().filter_map(|(l, ty)| Some((l, written(ev, ctx.depth(), ty)?))).collect();
        let opened = ev.opened.get();
        ev.opened.set(before || opened);
        // Without steps some may be missing.
        if !ev.budget.spent() {
            *form = Some((types.clone(), opened));
        }
        types
    }
}

/// Only an equation of numbers or truth values can be a fact. Everything else is not written.
fn written(ev: &Ev, depth: usize, ty: &V) -> Option<TermRef> {
    let arith = |a: &V| matches!(&**a, Val::Neu(Head::Global(n), args) if args.is_empty() && matches!(&**n, I64 | BOOL));
    if !matches!(&**ty, Val::Eq(a, ..) if arith(a)) {
        return None;
    }
    ev.quote(depth, ty)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::globals::Globals;
    use crate::hash::term_bytes;
    use crate::value::{vglobal, vvar};
    use vow_core::Mult;

    /// `types` of contexts that come in turns, with each of the two in both forms: what is kept is what is written anew. Two contexts may
    /// have the very same types while another variable has the value that stands in them.
    #[test]
    fn what_is_kept_is_what_is_written() {
        let g = Globals::default();
        let ev = Ev::new(&g);
        let call = |f: &str, x: &V| -> V { Rc::new(Val::Neu(Head::Global(f.into()), vec![x.clone()])) };
        let (number, named, value) = (vglobal(I64), vglobal("T"), call("f", &vvar(0)));
        let fact: V = Rc::new(Val::Eq(number.clone(), call("g", &value), vvar(0)));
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
        ];
        let said = |q: &mut Quoted, ctx: &Ctx| {
            let read = |q: &mut Quoted| q.types(&ev, ctx).iter().map(|(l, t)| (*l, term_bytes(t))).collect::<Vec<_>>();
            [read(q), ev.folding(&ctx.env, &ctx.tys, true, || read(q)), ev.folding(&ctx.env, &ctx.tys, true, || ev.opening(|| read(q)))]
        };
        let mut kept = Quoted::default();
        for step in [0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 0, 4, 0, 1, 1, 2] {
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
    }
}
