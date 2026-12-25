//! Core terms that prove equations, for `search`: symmetry, transitivity, congruence, and what a `match` is
//! once its scrutinee is known. All are made of `Eq.elim`.
//!
//! Nothing here is trusted. A term that is built wrongly does not check, and then `auto` has found no proof.
//!
//! Every function takes and returns terms in one scope. `under(t, n)` moves a term below `n` more binders.

use vow_core::builtins::{BOOL, BOOL_FALSE, BOOL_TRUE, UNIT};
use vow_core::{Arm, DataDecl, Motive, Mult, Name, Span, Term, TermRef};

use crate::term_util::{app, global, map_vars, mk, shift, var};

pub(crate) fn eq(ty: &TermRef, lhs: &TermRef, rhs: &TermRef) -> TermRef {
    mk(Term::Eq { ty: ty.clone(), lhs: lhs.clone(), rhs: rhs.clone(), span: Span::NONE })
}

pub(crate) fn refl(ty: &TermRef, val: &TermRef) -> TermRef {
    mk(Term::Refl { ty: ty.clone(), val: val.clone(), span: Span::NONE })
}

pub(crate) fn auto(span: Span) -> TermRef {
    mk(Term::Auto { span })
}

pub(crate) fn lam(name: &str, dom: TermRef, body: TermRef) -> TermRef {
    mk(Term::Lam { mult: Mult::Ghost, name: name.into(), dom, body, span: Span::NONE })
}

fn pi(name: &str, dom: TermRef, cod: TermRef) -> TermRef {
    mk(Term::Pi { mult: Mult::Ghost, name: name.into(), dom, cod, span: Span::NONE })
}

fn under(t: &TermRef, n: u32) -> TermRef {
    shift(t, n)
}

/// `Eq.elim(ty, a, b, fn(y, _) => motive, proof, base)`, where `motive` is in scope of two more variables, of which `y` is
/// the outer one.
pub(crate) fn elim(ty: &TermRef, a: &TermRef, b: &TermRef, motive: TermRef, proof: TermRef, base: TermRef) -> TermRef {
    let same = eq(&under(ty, 1), &under(a, 1), &var(0));
    let motive = lam("y", ty.clone(), lam("_", same, motive));
    mk(Term::EqElim { ty: ty.clone(), lhs: a.clone(), rhs: b.clone(), motive, proof, base, span: Span::NONE })
}

/// From `h: a = b` a proof of `b = a`.
pub(crate) fn sym(ty: &TermRef, a: &TermRef, b: &TermRef, h: TermRef) -> TermRef {
    elim(ty, a, b, eq(&under(ty, 2), &var(1), &under(a, 2)), h, refl(ty, a))
}

/// From `h: a = b` and `k: b = c` a proof of `a = c`.
pub(crate) fn trans(ty: &TermRef, [a, b, c]: [&TermRef; 3], h: TermRef, k: TermRef) -> TermRef {
    elim(ty, b, c, eq(&under(ty, 2), &under(a, 2), &var(1)), k, h)
}

/// From a proof `h` of `true = false`, or `false = true` when `from` is false, a proof of `a = b`.
pub(crate) fn absurd(ty: &TermRef, a: &TermRef, b: &TermRef, from: bool, h: TermRef) -> TermRef {
    // `a = (if y { .. } else { .. })`, which is `a` for `from` and `b` for its opposite.
    let (yes, no) = if from { (a, b) } else { (b, a) };
    let chosen = choose(var(1), &under(ty, 2), false, under(yes, 2), under(no, 2));
    elim(&global(BOOL), &truth(from), &truth(!from), eq(&under(ty, 2), &under(a, 2), &chosen), h, refl(ty, a))
}

pub(crate) fn truth(b: bool) -> TermRef {
    global(if b { BOOL_TRUE } else { BOOL_FALSE })
}

/// `match c { true => yes, false => no }` of the type `ty`. With `proof`, the arms are in scope of the equation.
fn choose(c: TermRef, ty: &TermRef, proof: bool, yes: TermRef, no: TermRef) -> TermRef {
    let arm = |ctor: &str, body: TermRef| Arm { ctor: ctor.into(), binders: vec![], mults: vec![], body, span: Span::NONE };
    mk(Term::Match {
        scrut: c,
        scrut_ty: Some(global(BOOL)),
        eq_name: proof.then(|| Name::from("z")),
        motive: Some(Motive { name: "_".into(), body: under(ty, 1) }),
        arms: vec![arm("true", yes), arm("false", no)],
        borrow: false,
        span: Span::NONE,
    })
}

/// For `g: (ghost h: b = b) -> R` and `p: b = b`, with `b` one of `true` and `false`: `g(p) = g(refl)`.
///
/// `Eq.elim` shows it for every `y` and `e: b = y` in the form "when `y` is `b`, `g` gives for `e`, moved back to `b = b`,
/// what it gives for `refl`", which holds at `refl` by computing.
fn any_proof(r: &TermRef, b: bool, g: &TermRef, p: TermRef) -> TermRef {
    let bool_ = global(BOOL);
    let at_refl = |g: &TermRef| app(g.clone(), refl(&bool_, &truth(b)));
    // In scope of `y`, `e` and `k: y = b`.
    let back = elim(&bool_, &var(2), &truth(b), eq(&bool_, &truth(b), &var(1)), var(0), var(1));
    let g3 = under(g, 3);
    let says = eq(&under(r, 3), &app(g3.clone(), back), &at_refl(&g3));
    let (yes, no) = if b { (says, global(UNIT)) } else { (global(UNIT), says) };
    let motive = choose(var(1), &mk(Term::Type { level: 0, span: Span::NONE }), true, yes, no);
    elim(&bool_, &truth(b), &truth(b), motive, p, refl(r, &at_refl(g)))
}

/// The type `(ghost h: c = b) -> r`.
fn given(c: &TermRef, b: bool, r: &TermRef) -> TermRef {
    pi("h", eq(&global(BOOL), c, &truth(b)), under(r, 1))
}

/// For `g: (ghost h: c = b) -> r`, a `Bool` `c`, and two proofs `p` and `q` of `c = b`: `g(p) = g(q)`.
pub(crate) fn same_proof(r: &TermRef, c: &TermRef, b: bool, g: TermRef, p: &TermRef, q: &TermRef) -> TermRef {
    let bool_ = global(BOOL);
    // Below `y` and `_`: (g) -> (p) -> (q) -> g(p) = g(q).
    let is = |c: TermRef| eq(&global(BOOL), &c, &truth(b));
    let result = eq(&under(r, 5), &app(var(2), var(1)), &app(var(2), var(0)));
    let motive = pi("g", given(&var(1), b, &under(r, 2)), pi("p", is(var(2)), pi("q", is(var(3)), result)));
    // The same for `y` that is `b`.
    let r3 = under(r, 3);
    let (gp, gq, gr) = (app(var(2), var(1)), app(var(2), var(0)), app(var(2), refl(&bool_, &truth(b))));
    let back = sym(&r3, &gq, &gr, any_proof(&r3, b, &var(2), var(0)));
    let both = trans(&r3, [&gp, &gr, &gq], any_proof(&r3, b, &var(2), var(1)), back);
    let base = lam("g", given(&truth(b), b, r), lam("p", is(truth(b)), lam("q", is(truth(b)), both)));
    let moved = elim(&bool_, &truth(b), c, motive, sym(&bool_, c, &truth(b), p.clone()), base);
    [g, p.clone(), q.clone()].into_iter().fold(moved, app)
}

/// For a `match` on the `Bool` `c` with the result type `r`, whose arms are `[yes, no]` in scope of the equation, and a
/// proof `p` of `c = b`: that the `match` is its arm for `b`, with `p` for the equation.
pub(crate) fn decided(r: &TermRef, c: &TermRef, b: bool, [yes, no]: [&TermRef; 2], p: &TermRef) -> TermRef {
    let bool_ = global(BOOL);
    let is = |c: TermRef, b: bool| eq(&global(BOOL), &c, &truth(b));
    // Below `y`, `_`, `f`, `d` and `h: y = b`.
    let r5 = under(r, 5);
    let whole = choose(var(4), &r5, true, app(var(3), var(0)), app(var(2), var(0)));
    let picked = app(var(if b { 2 } else { 1 }), var(0));
    let result = eq(&r5, &whole, &picked);
    let motive = pi("f", given(&var(1), true, &under(r, 2)), pi("d", given(&var(2), false, &under(r, 3)), pi("h", is(var(3), b), result)));
    // Below `f`, `d` and `h: b = b`.
    let r3 = under(r, 3);
    let f = var(if b { 2 } else { 1 });
    let any = any_proof(&r3, b, &f, var(0));
    let same = sym(&r3, &app(f.clone(), var(0)), &app(f, refl(&bool_, &truth(b))), any);
    let base = lam("f", given(&truth(b), true, r), lam("d", given(&truth(b), false, &under(r, 1)), lam("h", is(truth(b), b), same)));
    let moved = elim(&bool_, &truth(b), c, motive, sym(&bool_, c, &truth(b), p.clone()), base);
    let arm = |b: bool, body: &TermRef| lam("h", eq(&bool_, c, &truth(b)), body.clone());
    [arm(true, yes), arm(false, no), p.clone()].into_iter().fold(moved, app)
}

/// `match y { .. }` of the type `r` with an arm for each constructor of `d`: what `arm` gives for its number and how many
/// fields it has, in scope of the fields.
fn by_ctor(d: &DataDecl, ty: &TermRef, y: TermRef, r: &TermRef, arm: &dyn Fn(usize, usize) -> TermRef) -> TermRef {
    let arms = d.ctors.iter().enumerate().map(|(i, c)| Arm {
        ctor: c.name.clone(),
        binders: c.fields.iter().map(|f| f.name.clone()).collect(),
        mults: vec![],
        body: arm(i, c.fields.len()),
        span: Span::NONE,
    });
    mk(Term::Match {
        scrut: y,
        scrut_ty: Some(ty.clone()),
        eq_name: None,
        motive: Some(Motive { name: "_".into(), body: under(r, 1) }),
        arms: arms.collect(),
        borrow: false,
        span: Span::NONE,
    })
}

fn count(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// From `h: a = b`, two values of the type `ty` that the constructor number `ctor` of `d` makes, a proof that their field
/// number `field`, of the type `r` and in `a` the value `x`, is the same.
pub(crate) fn field_of(
    d: &DataDecl,
    ty: &TermRef,
    [a, b]: [&TermRef; 2],
    (ctor, field): (usize, usize),
    r: &TermRef,
    x: &TermRef,
    h: TermRef,
) -> TermRef {
    let r2 = under(r, 2);
    let got = by_ctor(d, &under(ty, 2), var(1), &r2, &|i, n| {
        if i == ctor {
            var(count(n - 1 - field))
        } else {
            under(x, 2 + count(n))
        }
    });
    elim(ty, a, b, eq(&r2, &under(x, 2), &got), h, refl(r, x))
}

/// From `h: a = b` of the type `ty`, of which the constructor number `ctor` of `d` makes `a` and another one `b`, a proof of
/// `true = false`.
pub(crate) fn different(d: &DataDecl, ty: &TermRef, [a, b]: [&TermRef; 2], ctor: usize, h: TermRef) -> TermRef {
    let bool_ = global(BOOL);
    let test = by_ctor(d, &under(ty, 2), var(1), &bool_, &|i, _| truth(i == ctor));
    elim(ty, a, b, eq(&bool_, &truth(true), &test), h, refl(&bool_, &truth(true)))
}

/// `t`, in scope of as many variables as there are `args`, for these; they are in a scope `up` variables larger than that
/// around these variables.
pub(crate) fn instantiate(t: &TermRef, args: &[TermRef], up: u32) -> TermRef {
    let n = count(args.len());
    map_vars(t, 0, &|j, k, span| match args.len().checked_sub(1 + j as usize) {
        Some(i) => shift(&args[i], k),
        None => mk(Term::Var { idx: (j - n).saturating_add(up).saturating_add(k), span }),
    })
}

/// A function that is applied: what it is, and the types of its parameters, each in scope of the ones before it.
pub(crate) struct Applied<'a> {
    pub head: &'a TermRef,
    pub params: &'a [TermRef],
    /// Which parameters are proofs of an equation of two `Bool`s.
    pub proofs: &'a [bool],
    pub result: &'a TermRef,
    /// Whether the solver knows by itself that `result` does not depend on proofs.
    pub number: bool,
}

/// An argument that is not the same in the two calls: its number, its type, both values and a proof that they are equal.
pub(crate) struct Changed {
    pub at: usize,
    pub ty: TermRef,
    pub from: TermRef,
    pub to: TermRef,
    pub proof: TermRef,
}

impl Applied<'_> {
    fn call(&self, args: &[TermRef], deeper: u32) -> TermRef {
        args.iter().fold(under(self.head, deeper), |f, a| app(f, a.clone()))
    }

    /// `args`, in a scope `deeper` than that of the call, with new variables for all proofs, bound outside of `body`
    /// by `bind`. `body` gets the arguments, and how much deeper it is.
    fn for_all_proofs(
        &self,
        mut args: Vec<TermRef>,
        deeper: u32,
        bind: fn(&str, TermRef, TermRef) -> TermRef,
        body: &dyn Fn(&[TermRef], u32) -> Option<TermRef>,
    ) -> Option<TermRef> {
        let mut doms = Vec::new();
        for i in 0..args.len() {
            if self.proofs[i] {
                let inside = deeper + count(doms.len());
                doms.push(instantiate(&self.params[i], &args[..i], inside));
                args.iter_mut().for_each(|a| *a = under(a, 1));
                args[i] = var(0);
            }
        }
        let t = body(&args, deeper + count(doms.len()))?;
        Some(doms.into_iter().rev().fold(t, |t, dom| bind("p", dom, t)))
    }

    /// For the arguments `args`, and `other`, the same but for its proofs, all `deeper` than the call: that the results
    /// are equal.
    fn whatever_proofs(&self, args: &[TermRef], other: &[TermRef], deeper: u32, span: Span) -> Option<TermRef> {
        let r = under(self.result, deeper);
        if self.number {
            return Some(auto(span));
        }
        let mut now = args.to_vec();
        let mut found: Option<TermRef> = None;
        for i in (0..args.len()).filter(|i| self.proofs[*i]) {
            let dom = instantiate(&self.params[i], &now[..i], deeper);
            let Term::Eq { lhs: c, rhs: b, .. } = &*dom else { return None };
            let b = match &**b {
                Term::Global { name, .. } if &**name == BOOL_TRUE => true,
                Term::Global { name, .. } if &**name == BOOL_FALSE => false,
                _ => return None,
            };
            let mut inner: Vec<TermRef> = now.iter().map(|a| under(a, 1)).collect();
            inner[i] = var(0);
            let g = lam("h", dom.clone(), self.call(&inner, deeper + 1));
            let step = same_proof(&r, c, b, g, &now[i], &other[i]);
            let before = self.call(&now, deeper);
            now[i] = other[i].clone();
            found = Some(match found {
                None => step,
                Some(h) => trans(&r, [&self.call(args, deeper), &before, &self.call(&now, deeper)], h, step),
            });
        }
        Some(found.unwrap_or_else(|| refl(&r, &self.call(args, deeper))))
    }

    /// That the call with `from` is equal to the call with `to`, which differ in `changed` and in proofs. No type of another
    /// argument that is no proof, and not the result type, may depend on what changes.
    pub fn congruence(&self, from: &[TermRef], to: &[TermRef], changed: Vec<Changed>, span: Span) -> Option<TermRef> {
        if changed.is_empty() {
            return self.whatever_proofs(from, to, 0, span);
        }
        let r2 = under(self.result, 2);
        let whole = self.call(from, 0);
        let mut now = from.to_vec();
        let mut proof = self.for_all_proofs(now.clone(), 0, lam, &|args, deeper| {
            let first: Vec<TermRef> = from.iter().map(|a| under(a, deeper)).collect();
            self.whatever_proofs(&first, args, deeper, span)
        })?;
        for c in changed {
            let mut args: Vec<TermRef> = now.iter().map(|a| under(a, 2)).collect();
            args[c.at] = var(1);
            let motive = self.for_all_proofs(args, 2, pi, &|args, deeper| {
                Some(eq(&under(&r2, deeper - 2), &under(&whole, deeper), &self.call(args, deeper)))
            })?;
            now[c.at] = c.to.clone();
            proof = elim(&c.ty, &c.from, &c.to, motive, c.proof, proof);
        }
        Some(to.iter().zip(self.proofs).filter(|(_, p)| **p).fold(proof, |f, (a, _)| app(f, a.clone())))
    }
}
