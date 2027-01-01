//! Translation of normal forms into facts about numbers (LANGUAGE.md 8.1),
//! written independently of the kernel's: a soundness bug would live here.
//!
//! A fact is `Eq(i64, a, b)`, or `Eq(Bool, c, true|false)` / `Eq(Bool, true|false, c)`
//! with `c` one of `i64.eq`, `i64.lt`, `i64.le` applied to exactly two terms, or any other
//! `Eq(Bool, a, b)`, read as an equation between numbers: `true` is 1, `false` is 0, a
//! comparison is `if` the comparison holds 1, else 0, and a truth value that is not one of
//! these, nor a `match` on a `Bool`, is some number that is 0 or 1. Terms are
//! literals, exactly-two-argument applications of `i64.add`, `i64.sub`, `i64.mul`,
//! `i64.and`, `i64.or`, `i64.xor`, `i64.shl`, `i64.shr_u`, `i64.shr_s`, and
//! exactly-three-argument applications of `i64.div`, `i64.rem` (dividend, divisor, and a
//! proof that the divisor is non-zero, which is not part of the term: the operation's
//! value is determined by the two numbers), and a `match` on a `Bool`, which has the value
//! of the arm for what the scrutinee is; every other term is an atom, and two atoms are one
//! when their normal forms are syntactically identical (up to binder names), except for the
//! arguments for parameters of type `Eq(Bool, a, b)`. Such a type has at most one value, so
//! what a function gives does not depend on which proof it is given.
//!
//! The arms of a `match .. with h` are read as terms outside of the match, which they are
//! when `h` occurs in none of their atoms. When it does, the match itself is the atom.
//!
//! Normal forms can be large, so a first attempt is made with facts in which only the
//! arithmetic is in the open (`light`), and a second one with facts that are computed but for
//! the calls that come to a stop at a `match` (`Machine::nf_short`): the kernel has such a form
//! too, and what it proves with it may be out of reach when the calls are written out. A third
//! opens a call that took an arm on its way to the stop (`Machine::nf_open`): `eq` of two pairs is
//! `eq` of the parts, and the normal form of that doubles with each level of pairs in pairs. All
//! forms are equal to the normal form by definition, so a proof from them is a proof; but two
//! atoms that are equal may be written differently in one that is not normal, so when all
//! fail the normal forms decide. No two forms are mixed in one attempt.

use std::collections::HashMap;
use std::hash::Hasher;

use vow_core::builtins::*;
use vow_core::{Term, TermRef};

use crate::env::{apps, mk, spine, Fast, FastHasher};
use crate::machine::{Ctx, Machine, R};
use crate::normal::Forms;
use crate::numbers::{Fact, Number, Op, Rel};

/// How a fact is written before it is translated.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Written {
    /// As it stands, with only the arithmetic in the open.
    Light,
    /// Computed, but for calls that nothing decides (`Machine::nf_short`).
    Short,
    /// Computed, and a call is opened when it took an arm of a `match` on its way (`Machine::nf_open`).
    Open,
    /// In normal form.
    Normal,
}

/// The atoms seen so far, by normal form: numbers, and truth values. Each with the number of variables that were in scope of it: the
/// same variable is another index where more are in scope, and what is one atom does not depend on that.
#[derive(Default)]
pub(crate) struct Atoms {
    terms: Vec<(usize, TermRef)>,
    truths: Vec<(usize, TermRef)>,
    /// The places of those that may be the same, by [`look`].
    alike: HashMap<(Sort, u64), Vec<u32>, Fast>,
    /// How many variables are in scope now.
    scope: usize,
}

/// What a term is a value of.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Sort {
    Number,
    Truth,
}

/// A `match` on a `Bool`.
pub(crate) struct Choice {
    pub scrut: TermRef,
    /// Whether the arms are in scope of a proof of what the scrutinee is.
    pub proof: bool,
    pub yes: TermRef,
    pub no: TermRef,
}

pub(crate) fn choice(t: &Term) -> Option<Choice> {
    let Term::Match { scrut, scrut_ty: Some(ty), eq_name, arms, .. } = t else { return None };
    let [a, b] = arms.as_slice() else { return None };
    if global_name(ty) != Some(BOOL) || !a.binders.is_empty() || !b.binders.is_empty() {
        return None;
    }
    let (yes, no) = match (&*a.ctor, &*b.ctor) {
        ("true", "false") => (a, b),
        ("false", "true") => (b, a),
        _ => return None,
    };
    Some(Choice { scrut: scrut.clone(), proof: eq_name.is_some(), yes: yes.body.clone(), no: no.body.clone() })
}

pub(crate) fn global_name(t: &Term) -> Option<&str> {
    match t {
        Term::Global { name, .. } => Some(name),
        _ => None,
    }
}

/// `name(a, b)` with exactly two arguments.
fn binary(t: &Term) -> Option<(&str, &TermRef, &TermRef)> {
    let Term::App { fun, arg: b, .. } = t else { return None };
    let Term::App { fun, arg: a, .. } = &**fun else { return None };
    Some((global_name(fun)?, a, b))
}

/// `i64.div(a, b, proof)` or `i64.rem(a, b, proof)`: the operation, dividend and divisor.
fn division(t: &Term) -> Option<(Op, &TermRef, &TermRef)> {
    let Term::App { fun, .. } = t else { return None };
    let (op, a, b) = binary(fun)?;
    Some((
        if op == I64_DIV {
            Op::Div
        } else if op == I64_REM {
            Op::Rem
        } else {
            return None;
        },
        a,
        b,
    ))
}

fn relation(name: &str) -> Option<Rel> {
    match name {
        I64_EQ => Some(Rel::Eq),
        I64_LT => Some(Rel::Lt),
        I64_LE => Some(Rel::Le),
        // That the sum, difference or product over the integers is an `i64`.
        I64_ADD_FITS => Some(Rel::Fits(Op::Add)),
        I64_SUB_FITS => Some(Rel::Fits(Op::Sub)),
        I64_MUL_FITS => Some(Rel::Fits(Op::Mul)),
        _ => None,
    }
}

impl Atoms {
    /// The unknown that `t` is. `t` is under `proofs` binders of proofs; `None` when it
    /// mentions one of them.
    fn atom(&mut self, m: &Machine, t: &TermRef, sort: Sort, proofs: u32) -> R<Option<Number>> {
        for i in 0..proofs {
            if m.has_free(t, i)? {
                return Ok(None);
            }
        }
        let holes = vec![mk(Term::Hole { span: vow_core::Span::NONE }); proofs as usize];
        let t = m.rebind(t, &holes, 0)?;
        let mut h = FastHasher::default();
        look(m, &t, self.scope, 0, &mut LOOKED_AT.clone(), &mut h)?;
        let (seen, unknown): (_, fn(u32) -> Number) = match sort {
            Sort::Number => (&mut self.terms, Number::Unknown),
            Sort::Truth => (&mut self.truths, Number::Flag),
        };
        let alike = self.alike.entry((sort, h.finish())).or_default();
        for i in alike.iter() {
            let (scope, s) = &seen[*i as usize];
            if same(m, (*scope, s), (self.scope, &t))? {
                return Ok(Some(unknown(*i)));
            }
        }
        let i = u32::try_from(seen.len()).unwrap_or(u32::MAX);
        seen.push((self.scope, t));
        alike.push(i);
        Ok(Some(unknown(i)))
    }

    /// The solver term of `t` under `proofs` binders of proofs, or `None` when an atom in it
    /// mentions one of them.
    fn value(&mut self, m: &Machine, t: &TermRef, sort: Sort, proofs: u32) -> R<Option<Number>> {
        let _g = m.enter()?;
        m.tick(1)?;
        if let Some(c) = choice(t) {
            let under = proofs.saturating_add(u32::from(c.proof));
            if let Some(yes) = self.value(m, &c.yes, sort, under)? {
                if let Some(no) = self.value(m, &c.no, sort, under)? {
                    let Some(test) = self.test(m, &c.scrut, true, proofs)? else { return Ok(None) };
                    return Ok(Some(Number::If(Box::new(test), Box::new(yes), Box::new(no))));
                }
            }
            return self.atom(m, t, sort, proofs);
        }
        if sort == Sort::Truth {
            if let Some(b) = truth(t) {
                return Ok(Some(Number::Const(i64::from(b))));
            }
            if binary(t).is_some_and(|(op, _, _)| relation(op).is_some()) {
                let Some(test) = self.test(m, t, true, proofs)? else { return Ok(None) };
                return Ok(Some(Number::If(Box::new(test), Box::new(Number::Const(1)), Box::new(Number::Const(0)))));
            }
            return self.atom(m, t, sort, proofs);
        }
        if let Term::Int { value, .. } = &**t {
            return Ok(Some(Number::Const(*value)));
        }
        let operation = binary(t).and_then(|(op, a, b)| {
            let op = match op {
                I64_ADD => Op::Add,
                I64_SUB => Op::Sub,
                I64_MUL => Op::Mul,
                I64_AND => Op::And,
                I64_OR => Op::Or,
                I64_XOR => Op::Xor,
                I64_SHL => Op::Shl,
                I64_SHR_U => Op::ShrU,
                I64_SHR_S => Op::ShrS,
                _ => return None,
            };
            Some((op, a, b))
        });
        let Some((op, a, b)) = operation.or_else(|| division(t)) else {
            return self.atom(m, t, sort, proofs);
        };
        let Some(x) = self.value(m, a, sort, proofs)? else { return Ok(None) };
        let Some(y) = self.value(m, b, sort, proofs)? else { return Ok(None) };
        Ok(Some(Number::Op(op, Box::new(x), Box::new(y))))
    }

    /// The fact that the truth value `t` is `holds`; `proofs` as for `value`.
    fn test(&mut self, m: &Machine, t: &TermRef, holds: bool, proofs: u32) -> R<Option<Fact>> {
        if let Some((op, a, b)) = binary(t) {
            if let Some(rel) = relation(op) {
                let Some(lhs) = self.value(m, a, Sort::Number, proofs)? else { return Ok(None) };
                let Some(rhs) = self.value(m, b, Sort::Number, proofs)? else { return Ok(None) };
                return Ok(Some(Fact { rel, lhs, rhs, holds }));
            }
        }
        let lhs = self.value(m, t, Sort::Truth, proofs)?;
        Ok(lhs.map(|lhs| Fact { rel: Rel::Eq, lhs, rhs: Number::Const(i64::from(holds)), holds: true }))
    }

    /// The fact a type in normal form states, if it is one.
    fn fact(&mut self, m: &Machine, t: &TermRef) -> R<Option<Fact>> {
        let Term::Eq { ty, lhs, rhs, .. } = &**t else { return Ok(None) };
        let sort = match global_name(ty) {
            Some(I64) => Sort::Number,
            Some(BOOL) => Sort::Truth,
            _ => return Ok(None),
        };
        if sort == Sort::Truth {
            if let Some(h) = truth(rhs) {
                return self.test(m, lhs, h, 0);
            }
            if let Some(h) = truth(lhs) {
                return self.test(m, rhs, h, 0);
            }
        }
        let Some(l) = self.value(m, lhs, sort, 0)? else { return Ok(None) };
        let Some(r) = self.value(m, rhs, sort, 0)? else { return Ok(None) };
        Ok(Some(Fact { rel: Rel::Eq, lhs: l, rhs: r, holds: true }))
    }
}

/// How many parts of a term go into the number that it is looked up by.
const LOOKED_AT: u32 = 48;

/// Puts what `t` looks like into `h`: two atoms that are one give the same. `t` stands below `under` binders in a scope of `scope` variables, and
/// a variable of that scope is counted from the outside. Left out is all that [`Machine::equal_but_proofs`] does not compare.
fn look(m: &Machine, t: &TermRef, scope: usize, under: u32, left: &mut u32, h: &mut FastHasher) -> R<()> {
    let Some(rest) = left.checked_sub(1) else { return Ok(()) };
    *left = rest;
    let mut part = |t: &TermRef, more: u32, h: &mut FastHasher| look(m, t, scope, under.saturating_add(more), left, h);
    match &**t {
        Term::Var { idx, .. } => match idx.checked_sub(under) {
            Some(free) => {
                h.write_u8(1);
                h.write_usize(scope.wrapping_sub(free as usize));
            }
            None => {
                h.write_u8(2);
                h.write_usize(*idx as usize);
            }
        },
        Term::Global { name, .. } => {
            h.write_u8(3);
            h.write(name.as_bytes());
        }
        Term::Int { value, .. } => {
            h.write_u8(4);
            h.write_u64(*value as u64);
        }
        Term::App { .. } => {
            let (f, args) = spine(t);
            h.write_u8(5);
            h.write_usize(args.len());
            part(&f, 0, h)?;
            let proofs = match &*f {
                Term::Global { name, .. } => Some(m.proof_params(name)?),
                _ => None,
            };
            for (i, a) in args.iter().enumerate() {
                if proofs.as_ref().and_then(|p| p.get(i)) != Some(&true) {
                    part(a, 0, h)?;
                }
            }
        }
        Term::Match { scrut, .. } => {
            h.write_u8(6);
            part(scrut, 0, h)?;
        }
        Term::Field { scrut, field, .. } => {
            h.write_u8(7);
            h.write(field.as_bytes());
            part(scrut, 0, h)?;
        }
        Term::Str { bytes, .. } => {
            h.write_u8(9);
            h.write(bytes);
        }
        _ => h.write_u8(8),
    }
    Ok(())
}

/// Whether two atoms are one, each in a scope of so many variables, where the larger scope begins with the smaller.
fn same(m: &Machine, (n, a): (usize, &TermRef), (k, b): (usize, &TermRef)) -> R<bool> {
    let up = |t: &TermRef, by: usize| m.shift(t, u32::try_from(by).unwrap_or(u32::MAX));
    match (&**a, &**b) {
        (Term::Var { idx: i, .. }, Term::Var { idx: j, .. }) => {
            // One that is not in scope is no other, and there is none in what is checked.
            Ok(n.checked_sub(*i as usize).is_some_and(|level| k.checked_sub(*j as usize) == Some(level)))
        }
        _ if n < k => m.equal_but_proofs(&up(a, k - n)?, b),
        _ => m.equal_but_proofs(a, &up(b, n - k)?),
    }
}

/// The value of a constructor of `Bool`.
pub(crate) fn truth(t: &Term) -> Option<bool> {
    match global_name(t) {
        Some(BOOL_TRUE) => Some(true),
        Some(BOOL_FALSE) => Some(false),
        _ => None,
    }
}

/// The operation that `name` is another name for, and how many arguments that takes.
fn same_as(name: &str) -> Option<(&'static str, usize)> {
    Some(match name {
        I64_ADD_EXACT => (I64_ADD, 3),
        I64_SUB_EXACT => (I64_SUB, 3),
        I64_MUL_EXACT => (I64_MUL, 3),
        I64_ADD_OR_STOP => (I64_ADD, 2),
        I64_SUB_OR_STOP => (I64_SUB, 2),
        I64_MUL_OR_STOP => (I64_MUL, 2),
        _ => return None,
    })
}

/// Whether `t` is one of the operations and comparisons above, with its arguments.
pub(crate) fn is_arithmetic(t: &TermRef) -> bool {
    const BINARY: [&str; 15] = [
        I64_ADD_FITS,
        I64_SUB_FITS,
        I64_MUL_FITS,
        I64_ADD,
        I64_SUB,
        I64_MUL,
        I64_AND,
        I64_OR,
        I64_XOR,
        I64_SHL,
        I64_SHR_U,
        I64_SHR_S,
        I64_EQ,
        I64_LT,
        I64_LE,
    ];
    binary(t).is_some_and(|(op, _, _)| BINARY.contains(&op)) || division(t).is_some()
}

/// `t`, a number or a truth value, with a variable that a `let` defined replaced by its
/// definition where it is an operand or an arm of an `if`, and every other part left as it
/// is. `t` is under `inner` binders that are not in `ctx`.
fn light(m: &Machine, ctx: &Ctx, t: &TermRef, inner: u32) -> R<TermRef> {
    let _g = m.enter()?;
    m.tick(1)?;
    if let Term::Var { idx, .. } = &**t {
        let def = idx.checked_sub(inner).and_then(|i| ctx.get(i)).and_then(|e| e.def.clone());
        return match def {
            Some(def) => light(m, ctx, &m.shift(&def, idx.saturating_add(1))?, inner),
            None => Ok(t.clone()),
        };
    }
    if let (Some(c), Term::Match { scrut_ty, eq_name, motive, borrow, span, arms, .. }) = (choice(t), &**t) {
        let under = inner.saturating_add(u32::from(c.proof));
        let arms = arms.iter().map(|a| Ok(vow_core::Arm { body: light(m, ctx, &a.body, under)?, ..a.clone() }));
        return Ok(mk(Term::Match {
            scrut: light(m, ctx, &c.scrut, inner)?,
            scrut_ty: scrut_ty.clone(),
            eq_name: eq_name.clone(),
            motive: motive.clone(),
            arms: arms.collect::<R<_>>()?,
            borrow: *borrow,
            span: *span,
        }));
    }
    let (mut h, mut args) = spine(t);
    // The operation itself, with a proof or a test.
    if let Some((of, given)) = global_name(&h).and_then(same_as) {
        if args.len() == given {
            args.truncate(2);
            h = crate::env::global(of);
        }
    }
    if !is_arithmetic(&apps(h.clone(), &args)) {
        return Ok(t.clone());
    }
    for a in args.iter_mut().take(2) {
        *a = light(m, ctx, a, inner)?;
    }
    Ok(apps(h, &args))
}

impl Atoms {
    /// How many there are.
    pub fn len(&self) -> usize {
        self.terms.len() + self.truths.len()
    }

    /// The fact that the type `t` states, if it is one, written in this form.
    pub fn fact_in(&mut self, m: &Machine, ctx: &mut Ctx, t: &TermRef, form: Written) -> R<Option<Fact>> {
        self.scope = ctx.len();
        match form.equation(m, ctx, t)? {
            Some(t) => self.fact(m, &t),
            None => Ok(None),
        }
    }

    /// The same in the form of `forms`, with names for what is no arithmetic (`normal.rs`). All facts of a question are read in this way, or none.
    pub fn named_fact(&mut self, m: &Machine, ctx: &mut Ctx, t: &TermRef, forms: &mut Forms) -> R<Option<Fact>> {
        self.scope = ctx.len();
        let base = ctx.len();
        match sides(m, ctx, t, &mut |ctx, side| forms.write(m, ctx, base, side))? {
            Some(t) => self.fact(m, &t),
            None => Ok(None),
        }
    }
}

impl Written {
    fn write(self, m: &Machine, ctx: &mut Ctx, t: &TermRef) -> R<TermRef> {
        match self {
            Written::Light => light(m, ctx, t, 0),
            Written::Short => m.nf_short(ctx, t),
            Written::Open => m.nf_open(ctx, t),
            Written::Normal => m.nf(ctx, t),
        }
    }

    /// The type `t` with its two sides written in this form, if it is an equation of numbers or of truth values.
    pub fn equation(self, m: &Machine, ctx: &mut Ctx, t: &TermRef) -> R<Option<TermRef>> {
        sides(m, ctx, t, &mut |ctx, side| self.write(m, ctx, side))
    }
}

/// The type `t` with its two sides as `write` writes them, if it is an equation of numbers or of truth values.
fn sides(m: &Machine, ctx: &mut Ctx, t: &TermRef, write: &mut dyn FnMut(&mut Ctx, &TermRef) -> R<TermRef>) -> R<Option<TermRef>> {
    let w = if matches!(&**t, Term::Eq { .. }) { t.clone() } else { m.whnf(ctx, t)? };
    let Term::Eq { ty, lhs, rhs, span } = &*w else { return Ok(None) };
    let ty = m.whnf(ctx, ty)?;
    if !matches!(global_name(&ty), Some(I64 | BOOL)) {
        return Ok(None);
    }
    Ok(Some(mk(Term::Eq { ty, lhs: write(ctx, lhs)?, rhs: write(ctx, rhs)?, span: *span })))
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_core::Span;

    /// A variable is the same one in a larger scope by its place from the outside, and one that is in no scope is none.
    #[test]
    fn a_variable_is_known_by_its_place_from_the_outside() {
        let globals = Default::default();
        let m = Machine::new(&globals, 1_000, Span::NONE);
        let one = |(n, i): (usize, u32), (k, j): (usize, u32)| {
            let var = |idx| mk(Term::Var { idx, span: Span::NONE });
            same(&m, (n, &var(i)), (k, &var(j))).expect("enough fuel")
        };
        assert!(one((3, 0), (3, 0)) && one((3, 0), (5, 2)) && one((5, 4), (1, 0)));
        assert!(!one((3, 0), (3, 1)) && !one((3, 0), (5, 0)) && !one((3, 2), (5, 2)));
        assert!(!one((1, 2), (1, 2)) && !one((1, 2), (1, 5)) && !one((1, 5), (3, 0)));
    }

    /// Whatever stands apart in a call is looked up apart: else a proof about thousands of texts compares each with all before it.
    #[test]
    fn calls_with_other_arguments_are_looked_up_apart() {
        let globals = Default::default();
        let m = Machine::new(&globals, 1_000, Span::NONE);
        let seen = |arg: TermRef| {
            let mut h = FastHasher::default();
            look(&m, &apps(mk(Term::Var { idx: 0, span: Span::NONE }), &[arg]), 1, 0, &mut LOOKED_AT.clone(), &mut h).expect("enough fuel");
            h.finish()
        };
        let text = |s: &str| seen(mk(Term::Str { bytes: s.as_bytes().into(), span: Span::NONE }));
        let number = |value| seen(mk(Term::Int { value, span: Span::NONE }));
        assert_eq!((text("s0"), number(7)), (text("s0"), number(7)));
        let all = [text(""), text("s0"), text("s1"), text("s00"), number(0), number(1)];
        assert_eq!(all.iter().collect::<std::collections::HashSet<_>>().len(), all.len(), "{all:?}");
    }
}
