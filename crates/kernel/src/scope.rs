//! The type of what is called, in a body that was elaborated, for those that walk through it and have no types: `vow-linear`, and what looks
//! for functions that are kept (kept.rs). Most of what they ask is written down in the type of a name. This is for the rest, such as a result
//! of the type `T` where a function was given for `T`.

use std::cell::RefCell;

use vow_core::{Decl, Mult, Name, Term};

use crate::check::{Checker, Ctx};
use crate::term_util::spine;
use crate::value::{vbad, Head, Val, V};

/// Where the type of a variable is written.
#[derive(Clone, Copy)]
pub(crate) enum Ty<'a> {
    Written(&'a Term),
    /// Of a field: the type that was matched on, the constructor, and the number of the field.
    Field(Option<&'a Term>, &'a str, usize),
    Nothing,
}

/// Binds one more variable in `ctx`. `val`: the value of a `let` that may be unfolded.
pub(crate) fn bind(ck: &Checker, ctx: &mut Ctx, name: &Name, mult: Mult, ty: Ty, val: Option<&Term>) {
    let (ev, l) = (&ck.ev, ctx.depth());
    let ty = match ty {
        Ty::Written(t) => ev.eval(&ctx.env, t),
        Ty::Field(of, ctor, i) => of.and_then(|of| field(ck, &ctx.env, of, ctor, i)).unwrap_or_else(vbad),
        Ty::Nothing => vbad(),
    };
    match val {
        Some(v) => {
            let v = ev.eval(&ctx.env, v);
            ctx.push(name.clone(), mult, ty, v, true);
        }
        None => ctx.push(name.clone(), mult, ty, crate::value::vvar(l), false),
    }
}

/// The type of field `i` of `ctor` of something of the type `of`. The fields before it are the last of `env`, and `of` stands before them.
fn field(ck: &Checker, env: &[V], of: &Term, ctor: &str, i: usize) -> Option<V> {
    let (before, fields) = env.split_at(env.len().checked_sub(i)?);
    let Val::Neu(Head::Global(data), args) = &*ck.ev.eval(before, of) else { return None };
    let Some(Decl::Data(d)) = ck.ev.g.get(data)?.decl.as_deref() else { return None };
    let f = d.ctors.iter().find(|c| *c.name == *ctor)?.fields.get(i)?;
    Some(ck.ev.eval(&[&args[..], fields].concat(), &f.ty))
}

/// The type of `head`, which is called, and may be a call itself. `None` if that is not written down. `ctx` is as before afterwards.
pub(crate) fn type_of(ck: &Checker, ctx: &mut Ctx, head: &Term) -> Option<V> {
    let (ev, before) = (&ck.ev, ctx.depth());
    // What `t` is applied to, the last one first. Each is in the scope of so many variables.
    let (mut t, mut args): (&Term, Vec<(&Term, usize)>) = (head, Vec::new());
    let ty = loop {
        match t {
            Term::App { .. } => {
                let (f, of) = spine(t);
                let d = ctx.depth();
                args.extend(of.iter().rev().map(|(a, _)| (&***a, d)));
                t = f;
            }
            Term::Let { mult, name, ty, val, body, .. } => {
                let opaque = ck.mentions_proc(val) || crate::term_util::has_loop(val);
                let ty = ty.as_deref().map_or(Ty::Nothing, Ty::Written);
                bind(ck, ctx, name, *mult, ty, (!opaque).then_some(&**val));
                t = body;
            }
            // What it is applied to is its parameter.
            Term::Lam { mult, name, dom, body, .. } => {
                let Some((a, d)) = args.pop() else { break None };
                let (v, ty) = (ev.eval(&ctx.env[..d], a), ev.eval(&ctx.env, dom));
                ctx.push(name.clone(), *mult, ty, v, true);
                t = body;
            }
            Term::Global { name, .. } => break ev.g.get(name).map(|g| g.ty.clone()),
            Term::Var { idx, .. } => break ctx.depth().checked_sub(*idx as usize + 1).map(|l| ctx.tys[l].clone()),
            Term::Match { scrut, motive: Some(m), .. } => {
                let env = [&ctx.env[..], &[ev.eval(&ctx.env, scrut)]].concat();
                break Some(ev.eval(&env, &m.body));
            }
            Term::Loop { ret, .. } => break Some(ev.eval(&ctx.env, ret)),
            Term::EqElim { rhs, motive, proof, .. } => {
                let [motive, rhs, proof] = [motive, rhs, proof].map(|t| ev.eval(&ctx.env, t));
                break Some(ev.apply(&ev.apply(&motive, rhs), proof));
            }
            _ => break None,
        }
    };
    let ty = args.iter().rev().try_fold(ty, |ty, (a, d)| match ty.as_deref() {
        Some(Val::Pi(_, _, _, c)) => Some(Some(unmarked(ev.inst(c, ev.eval(&ctx.env[..*d], a))))),
        _ => None,
    });
    ctx.pop(ctx.depth() - before);
    ty.flatten().map(unmarked)
}

/// `B` for `proc(B)`: what a call gives.
pub(crate) fn unmarked(ty: V) -> V {
    match &*ty {
        Val::Neu(Head::Global(name), args) if **name == *vow_core::builtins::PROC && args.len() == 1 => args[0].clone(),
        _ => ty,
    }
}

/// The variables that `vow-linear` has in scope, as far as it asked for the type of something.
#[derive(Default)]
pub(crate) struct Seen(RefCell<(Vec<u64>, Ctx)>);

impl Seen {
    /// How the arguments of `head`, of which there are `n`, are passed, if its type says so.
    pub(crate) fn passed(&self, ck: &Checker, scope: &dyn vow_linear::Scope, head: &Term, args: &[&Term]) -> Option<Vec<Mult>> {
        let (seen, ctx) = &mut *self.0.borrow_mut();
        let depth = scope.depth();
        // A variable that is still there has all those before it that it had.
        let mut same = seen.len().min(depth);
        while same > 0 && scope.variable(same - 1).id != seen[same - 1] {
            same -= 1;
        }
        seen.truncate(same);
        ctx.pop(ctx.depth() - same);
        for l in same..depth {
            let v = scope.variable(l);
            let ty = match (v.ty, v.field) {
                (Some(ty), _) => Ty::Written(ty),
                (None, Some((of, ctor, i))) => Ty::Field(of, ctor, i),
                _ => Ty::Nothing,
            };
            let val = v.val.filter(|val| v.mult == Mult::Ghost || !ck.mentions_proc(val) && !crate::term_util::has_loop(val));
            bind(ck, ctx, v.name, v.mult, ty, val);
            seen.push(v.id);
        }
        let mut ty = type_of(ck, ctx, head)?;
        let mut mults = Vec::with_capacity(args.len());
        for a in args {
            let Val::Pi(mult, _, _, c) = &*ty.clone() else { break };
            mults.push(*mult);
            // No argument comes after the last one.
            if mults.len() == args.len() {
                break;
            }
            ty = unmarked(ck.ev.inst(c, ck.ev.eval(&ctx.env, a)));
        }
        Some(mults)
    }
}
