//! The usual generalisations of a goal that takes an induction about more than it says.
//!
//! `len(rev_onto(a, L.nil)) == len(a)` is not proved by induction: the call for the rest of `a` has another second argument than `L.nil`.
//! The statement that is proved is about every second argument `b`, and its other side has to say what `b` adds:
//! `len(rev_onto(a, b)) == len(a) + len(b)`. So
//! - an argument of a call of a recursive function that is no variable, or one that stands elsewhere too, becomes a new variable `b`;
//! - `len(b)`, what is around the call with `b` in the place of the call, takes the place of a part of the other side that has the value of
//!   `len(L.nil)`, or is added to it: by `+` where that is 0, by `*` where it is 1, and by a function `(D, D) -> D` that the goal reaches
//!   where it is of another type `D`.
//!
//! These are guesses. One is written down only if no small values make it false, the goal follows with it, and `auto` proves it.

use std::cell::RefCell;

use vow_core::builtins::{I64_ADD, I64_EQ, I64_MUL};

use super::*;
use crate::check::{Mode, Pos};
use crate::term_util::{app, for_children, global, map_terms, shift, var};

/// Guesses that are tried for one goal, and functions `(D, D) -> D` in them.
const MAX_GUESSES: usize = 12;
const MAX_JOINED: usize = 3;

/// A call in a side of a goal, not below a binder, and which argument becomes a variable.
struct Place {
    call: TermRef,
    argument: usize,
}

impl Checker<'_> {
    /// A lemma that says more than `s`, which `auto` proves, and from which `goal` follows.
    pub(super) fn generalised(&self, ctx: &Ctx, goal: &V, s: &Statement, span: Span) -> Option<String> {
        if s.params != s.tys.len() {
            return None;
        }
        self.ev.budget.searches.generalises.set(true);
        let found = self.guesses(s).into_iter().find_map(|g| {
            if self.refuted(&g).is_some() {
                return None;
            }
            let f = self.as_lemma(&g, span)?;
            (self.follows_with(&f, ctx, goal, span) && self.proves(&f, span, false)).then(|| written(&f, g.params))
        });
        self.ev.budget.searches.generalises.set(false);
        found
    }

    pub(super) fn guesses(&self, s: &Statement) -> Vec<Statement> {
        let mut out = Vec::new();
        // A call that stands there twice is one term, and a guess changes one of the two.
        let goal = each_apart(&s.goal);
        let Term::Eq { ty, lhs, rhs, span } = &*goal else { return out };
        // `a == b` of numbers is `Eq(Bool, i64.eq(a, b), true)`.
        let ((head, args), span) = (spine(lhs), *span);
        let numbers = matches!(head, Term::Global { name, .. } if &**name == I64_EQ) && args.len() == 2 && is_global(rhs, BOOL_TRUE);
        let sides = if numbers { [args[0].0, args[1].0] } else { [lhs, rhs] };
        let says = |[a, b]: [TermRef; 2]| {
            let (ty, lhs, rhs) = if numbers { (ty.clone(), app(app(global(I64_EQ), a), b), rhs.clone()) } else { (shift(ty, 1), a, b) };
            mk(Term::Eq { ty, lhs, rhs, span })
        };
        let mut ctx = Ctx::default();
        for (n, ty) in s.names.iter().zip(&s.tys) {
            let ty = self.eval(&ctx, ty);
            ctx.push_var(n.clone(), Mult::Ghost, ty);
        }
        for (i, side) in sides.into_iter().enumerate() {
            let other = sides[1 - i];
            for place in self.places(side) {
                let Some((name, b)) = self.new_variable(&ctx, &place) else { continue };
                let of_new = with_new(side, &place, true);
                for new in self.other_sides(&ctx, (side, other), &place) {
                    let both = if i == 0 { [of_new.clone(), new] } else { [new, of_new.clone()] };
                    let names: Vec<Name> = s.names.iter().cloned().chain([name.clone()]).collect();
                    let names = unique_names(&names).into_iter().map(Name::from).collect();
                    let tys: Vec<TermRef> = s.tys.iter().cloned().chain([b.clone()]).collect();
                    out.push(Statement { names, params: tys.len(), tys, goal: says(both) });
                    if out.len() >= MAX_GUESSES {
                        return out;
                    }
                }
            }
        }
        out
    }

    /// The arguments in `side` that may become a variable: of recursive functions, no functions or types, and with something to
    /// generalise.
    fn places(&self, side: &TermRef) -> Vec<Place> {
        let found: RefCell<Vec<Place>> = RefCell::default();
        map_terms(side, 0, &|t, k| {
            let Term::App { .. } = &**t else { return None };
            let (Term::Global { name, .. }, args) = spine(t) else { return None };
            if k == 0 && self.recursive(name) {
                for (argument, (a, _)) in args.iter().enumerate() {
                    let twice = |idx: u32| {
                        let mut n = 0;
                        walk(side, 0, &mut |t, k| n += usize::from(matches!(t, Term::Var { idx: i, .. } if i.checked_sub(k) == Some(idx))));
                        n > 1
                    };
                    let general = match &***a {
                        Term::Var { idx, .. } => twice(*idx),
                        Term::Int { .. } | Term::App { .. } | Term::Global { .. } => true,
                        _ => false,
                    };
                    if general {
                        found.borrow_mut().push(Place { call: t.clone(), argument });
                    }
                }
            }
            None
        });
        found.into_inner()
    }

    /// The name and the type of the variable for the argument at `place`, when its type is one that values have.
    fn new_variable(&self, ctx: &Ctx, place: &Place) -> Option<(Name, TermRef)> {
        let (Term::Global { name, .. }, args) = spine(&place.call) else { return None };
        let Some(Decl::Fn(f)) = self.ev.g.get(name)?.decl.as_deref() else { return None };
        let param = f.params.get(place.argument)?;
        let ty = self.type_of(ctx, args.get(place.argument)?.0)?;
        matches!(&*ty, Val::Neu(Head::Global(_), _)).then_some(())?;
        Some((param.name.clone(), self.stated(ctx.depth(), &ty)?))
    }

    fn type_of(&self, ctx: &Ctx, t: &TermRef) -> Option<V> {
        Some(self.for_search().infer(&mut ctx.clone(), t, Mode::Ghost, Pos::Other).ok()?.1)
    }

    /// What the other side may be for the new variable, in scope of it.
    fn other_sides(&self, ctx: &Ctx, (side, other): (&TermRef, &TermRef), place: &Place) -> Vec<TermRef> {
        let mut out = Vec::new();
        let (_, args) = spine(&place.call);
        let Some(old) = args.get(place.argument).map(|a| a.0) else { return out };
        let same = |a: &V, b: &V| self.ev.conv(ctx.depth(), a, b);
        // What stands around the call, about the argument alone, if it has the type of the call.
        let types = (self.type_of(ctx, &place.call), self.type_of(ctx, old));
        let alone = matches!(&types, (Some(a), Some(b)) if same(a, b));
        let before = alone.then(|| self.eval(ctx, &replaced(side, &place.call, old)));
        let after = alone.then(|| with_new(side, place, false));
        // In the place of each part of the other side that has the old value.
        for (value, new) in [(before.as_ref(), after.as_ref()), (Some(&self.eval(ctx, old)), Some(&var(0)))] {
            let (Some(value), Some(new)) = (value, new) else { continue };
            for part in parts(other) {
                if same(&self.eval(ctx, &part), value) {
                    out.push(map_terms(other, 0, &|t, k| up(t, k, &part, new)));
                }
            }
        }
        let (Some(value), Some(new)) = (before, after) else { return out };
        let joined = |f: &str, a: TermRef, b: TermRef| app(app(global(f), a), b);
        let other = shift(other, 1);
        match &*value {
            Val::Int(0) => out.push(joined(I64_ADD, other, new)),
            Val::Int(1) => out.push(joined(I64_MUL, other, new)),
            _ => {
                let Some(ty) = self.type_of(ctx, side) else { return out };
                for f in self.joining(ctx, &ty, &[side, &other]).into_iter().take(MAX_JOINED) {
                    out.push(joined(&f, other.clone(), new.clone()));
                    out.push(joined(&f, new.clone(), other.clone()));
                }
            }
        }
        out
    }

    /// The functions `(D, D) -> D` that `ts` reach.
    fn joining(&self, ctx: &Ctx, ty: &V, ts: &[&TermRef]) -> Vec<Name> {
        if is_number(ty) {
            return Vec::new();
        }
        let mut seen: Vec<Name> = ts.iter().flat_map(|t| self.functions_in(t)).collect();
        let mut out = Vec::new();
        let mut at = 0;
        while let Some(name) = seen.get(at).cloned() {
            at += 1;
            let Some(Decl::Fn(f)) = self.ev.g.get(&name).and_then(|g| g.decl.clone()).as_deref().cloned() else { continue };
            if f.kind == FnKind::Total && seen.len() < MAX_REACHED {
                for g in self.functions_in(&f.body) {
                    if !seen.contains(&g) {
                        seen.push(g);
                    }
                }
            }
            let is = |t: &TermRef| self.ev.conv(ctx.depth(), &self.ev.eval(&Vec::new(), t), ty);
            // Types without parameters: the types of the others would have to be found first.
            if f.params.len() == 2
                && f.params.iter().all(|p| free(&p.ty, 0).is_empty() && closed(&p.ty) && is(&p.ty))
                && closed(&f.ret)
                && is(&f.ret)
            {
                out.push(name);
            }
        }
        out
    }

    fn recursive(&self, name: &str) -> bool {
        match self.ev.g.get(name).map(|g| (&g.kind, g.decl.as_deref())) {
            Some((Kind::Fn { rec_arg: Some(_), .. }, _)) => true,
            Some((_, Some(Decl::Fn(f)))) => f.has_unfold(),
            _ => false,
        }
    }
}

fn is_number(ty: &V) -> bool {
    matches!(&**ty, Val::Neu(Head::Global(n), _) if &**n == I64)
}

fn closed(t: &Term) -> bool {
    let mut closed = true;
    walk(t, 0, &mut |t, k| closed &= !matches!(t, Term::Var { idx, .. } if *idx >= k));
    closed
}

/// `t`, in which no term stands in two places.
fn each_apart(t: &TermRef) -> TermRef {
    map_terms(t, 0, &|t, _| {
        let mut parts = false;
        for_children(t, &mut |_| parts = true);
        // The others are made anew anyway.
        (!parts).then(|| mk((**t).clone()))
    })
}

/// `t` with `new` for what is `old`, both not below a binder.
fn replaced(t: &TermRef, old: &TermRef, new: &TermRef) -> TermRef {
    map_terms(t, 0, &|x, k| (k == 0 && Rc::ptr_eq(x, old)).then(|| new.clone()))
}

/// The part `t` of a term below `k` binders in scope of one variable more, with `new`, which is in that scope, for `old`.
fn up(t: &TermRef, k: u32, old: &TermRef, new: &TermRef) -> Option<TermRef> {
    if k == 0 && Rc::ptr_eq(t, old) {
        return Some(new.clone());
    }
    match &**t {
        Term::Var { idx, .. } if *idx >= k => Some(var(idx + 1)),
        _ => None,
    }
}

/// `side` in scope of the new variable: with it as the argument at `place`, or in the place of the whole call.
fn with_new(side: &TermRef, place: &Place, argument: bool) -> TermRef {
    let new = if argument {
        let (f, args) = spine(&place.call);
        let arg = |(i, (a, _)): (usize, &(&TermRef, _))| if i == place.argument { var(0) } else { shift(a, 1) };
        args.iter().enumerate().map(arg).fold(mk(f.clone()), app)
    } else {
        var(0)
    };
    map_terms(side, 0, &|t, k| up(t, k, &place.call, &new))
}

/// The parts of `t` that are not below a binder, the whole first.
fn parts(t: &TermRef) -> Vec<TermRef> {
    let found: RefCell<Vec<TermRef>> = RefCell::default();
    map_terms(t, 0, &|t, k| {
        if k == 0 && matches!(&**t, Term::App { .. } | Term::Int { .. } | Term::Var { .. } | Term::Global { .. }) {
            found.borrow_mut().push(t.clone());
        }
        None
    });
    found.into_inner()
}
