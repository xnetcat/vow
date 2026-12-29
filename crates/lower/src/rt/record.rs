//! What a new thread is given. A value of a type with one constructor has the number of that constructor in its first word, which is always 0. Within a function nobody
//! needs the word and it is not there, but whoever starts a thread writes each word of the arguments to memory. So a `spawn` passes the fields of such a
//! value, and the function that the thread runs makes it again: an end with levels (`std/order.vow`) costs no more than the end of the channel in it.
//!
//! A value without fields stays an argument. A turn is one, and must not be given to another thread: `order::turn_leaves` finds it by the types of the parameters.

use super::*;

/// A value of a type in a type in a type has the words of the innermost once in each of them, and all are locals. So a value is only passed as its fields as long
/// as those of one `spawn` have no more words than this together. A deeper one is passed whole.
const MOST: u64 = 256;

/// The words of all values in a value of type `ty` that become locals.
fn words(types: &Types, ty: Ty) -> u64 {
    fields(types, ty)
        .map_or(0, |all| all.iter().map(|f| types.value_slots(*f).saturating_add(words(types, *f))).fold(0, u64::saturating_add))
}

/// The types of the fields if a value of type `ty` is passed as those.
fn fields(types: &Types, ty: Ty) -> Option<&[Ty]> {
    let Ty::Data(t) = ty else { return None };
    match &types[t.0 as usize].ctors[..] {
        [one] if !one.fields.is_empty() => Some(&one.fields),
        _ => None,
    }
}

fn parts(types: &Types, ty: Ty, out: &mut Vec<Ty>) {
    match fields(types, ty) {
        Some(all) => all.iter().for_each(|f| parts(types, *f, out)),
        None => out.push(ty),
    }
}

/// The value of type `ty` whose parts come one after the other from `next`.
fn whole(types: &Types, ty: Ty, next: &mut impl FnMut() -> Expr) -> Expr {
    match (ty, fields(types, ty)) {
        (Ty::Data(t), Some(all)) => Expr::Ctor { ty: t, ctor: 0, args: all.iter().map(|f| whole(types, *f, next)).collect() },
        _ => next(),
    }
}

impl FnTable {
    /// `spawn func(args)`, whose parameters are `params`. `fresh` makes a local of the function that this is in. In a program with threads the new one gives back
    /// what it holds of the heap at the end.
    pub(crate) fn spawn(
        &mut self,
        types: &Types,
        (func, params): (FuncId, &[Ty]),
        args: Vec<Expr>,
        fresh: &mut impl FnMut(Ty) -> LocalId,
    ) -> Expr {
        if !self.threaded {
            return Expr::Spawn { func, args };
        }
        let leave = self.leave();
        let mut left = MOST;
        let taken_apart = params.iter().map(|ty| {
            let n = words(types, *ty);
            let fits = fields(types, *ty).is_some() && n <= left;
            left -= if fits { n } else { 0 };
            fits
        });
        let taken_apart: Vec<bool> = taken_apart.collect();
        let params = || params.iter().copied().zip(taken_apart.iter().copied());
        let run = self.memo(&format!("rt.spawned.{}", func.0), |_, _| {
            let mut given = Vec::new();
            params().for_each(|(ty, fits)| if fits { parts(types, ty, &mut given) } else { given.push(ty) });
            let mut fb = Fb::new(&given);
            let mut locals = (0..given.len() as u32).map(|i| fb.p(i)).collect::<Vec<_>>().into_iter();
            let mut next = || locals.next().expect("a parameter for each part");
            let args = params().map(|(ty, fits)| if fits { whole(types, ty, &mut next) } else { next() }).collect();
            let body = fb.seq(call(func, args), call(leave, vec![]));
            fb.finish("rt.spawned", Ty::Unit, body)
        });
        if !taken_apart.contains(&true) {
            return Expr::Spawn { func: run, args };
        }
        // The arguments are evaluated in order, each before the next one is taken apart.
        let mut steps = Vec::new();
        let mut passed = Vec::new();
        for (arg, (ty, fits)) in args.into_iter().zip(params()) {
            let local = match arg {
                Expr::Local(local) => local,
                arg => {
                    let local = fresh(ty);
                    steps.push(Step::Let(local, arg));
                    local
                }
            };
            if fits {
                apart(types, ty, local, fresh, &mut steps, &mut passed);
            } else {
                passed.push(Expr::Local(local));
            }
        }
        steps.into_iter().rev().fold(Expr::Spawn { func: run, args: passed }, |then, step| match step {
            Step::Let(local, val) => Expr::Let { local, val: Box::new(val), body: Box::new(then) },
            Step::Match(ty, local, binders) => {
                Expr::Match { scrut: Box::new(Expr::Local(local)), ty, arms: vec![MatchArm { binders, body: then }], result: Ty::Unit }
            }
        })
    }
}

enum Step {
    Let(LocalId, Expr),
    Match(TypeId, LocalId, Vec<LocalId>),
}

fn apart(types: &Types, ty: Ty, value: LocalId, fresh: &mut impl FnMut(Ty) -> LocalId, steps: &mut Vec<Step>, passed: &mut Vec<Expr>) {
    let (Ty::Data(t), Some(all)) = (ty, fields(types, ty)) else {
        passed.push(Expr::Local(value));
        return;
    };
    let binders: Vec<LocalId> = all.iter().map(|f| fresh(*f)).collect();
    steps.push(Step::Match(t, value, binders.clone()));
    for (f, local) in all.iter().zip(binders) {
        apart(types, *f, local, fresh, steps, passed);
    }
}
