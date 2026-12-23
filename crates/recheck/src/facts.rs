//! Translation of normal forms into the facts of the arithmetic solver (LANGUAGE.md 9.9),
//! written independently of the kernel's: a soundness bug would live here.
//!
//! A fact is `Eq(i64, a, b)`, or `Eq(Bool, c, true|false)` / `Eq(Bool, true|false, c)`
//! with `c` one of `i64.eq`, `i64.lt`, `i64.le` applied to exactly two terms. Terms are
//! literals, exactly-two-argument applications of `i64.add`, `i64.sub`, `i64.mul`,
//! `i64.and`, `i64.or`, `i64.xor`, `i64.shl`, `i64.shr_u`, `i64.shr_s`, and
//! exactly-three-argument applications of `i64.div`, `i64.rem` (dividend, divisor, and a
//! proof that the divisor is non-zero, which is not part of the term: the operation's
//! value is determined by the two numbers); every other term is an atom, and two atoms are one when their normal forms are
//! syntactically identical (up to binder names).
//!
//! Normal forms can be large, so a first attempt is made with facts in which only the
//! arithmetic is in the open (`light`). They are equal to the normal forms by definition,
//! so a proof from them is a proof; but two atoms that are equal may be written differently
//! there, so when it fails the normal forms decide.

use vow_arith::{Expr, Fact, Rel};
use vow_core::builtins::*;
use vow_core::{Term, TermRef};

use crate::env::{apps, mk, spine};
use crate::machine::{Ctx, Machine, R};

type BinOp = fn(Box<Expr>, Box<Expr>) -> Expr;

/// The atoms seen so far, by normal form.
#[derive(Default)]
pub(crate) struct Atoms {
    terms: Vec<TermRef>,
}

fn global_name(t: &Term) -> Option<&str> {
    match t {
        Term::Global { name, .. } => Some(name),
        _ => None,
    }
}

/// `name(a, b)` with exactly two arguments.
fn binary(t: &TermRef) -> Option<(String, TermRef, TermRef)> {
    let (h, args) = spine(t);
    let n = global_name(&h)?;
    match args.as_slice() {
        [a, b] => Some((n.to_string(), a.clone(), b.clone())),
        _ => None,
    }
}

/// `i64.div(a, b, proof)` or `i64.rem(a, b, proof)`: the operation, dividend and divisor.
fn division(t: &TermRef) -> Option<(BinOp, TermRef, TermRef)> {
    let (h, args) = spine(t);
    let op: BinOp = match global_name(&h)? {
        I64_DIV => Expr::Div,
        I64_REM => Expr::Rem,
        _ => return None,
    };
    match args.as_slice() {
        [a, b, _proof] => Some((op, a.clone(), b.clone())),
        _ => None,
    }
}

impl Atoms {
    fn atom(&mut self, m: &Machine, t: &TermRef) -> R<Expr> {
        for (i, s) in self.terms.iter().enumerate() {
            if m.syn_eq(s, t)? {
                return Ok(Expr::Atom(u32::try_from(i).unwrap_or(u32::MAX)));
            }
        }
        self.terms.push(t.clone());
        Ok(Expr::Atom(u32::try_from(self.terms.len() - 1).unwrap_or(u32::MAX)))
    }

    /// The solver term of an `i64` term in normal form.
    pub fn expr(&mut self, m: &Machine, t: &TermRef) -> R<Expr> {
        let _g = m.enter()?;
        if let Term::Int { value, .. } = &**t {
            return Ok(Expr::Const(*value));
        }
        if let Some((op, a, b)) = binary(t) {
            let mk: Option<BinOp> = match op.as_str() {
                I64_ADD => Some(Expr::Add),
                I64_SUB => Some(Expr::Sub),
                I64_MUL => Some(Expr::Mul),
                I64_AND => Some(Expr::And),
                I64_OR => Some(Expr::Or),
                I64_XOR => Some(Expr::Xor),
                I64_SHL => Some(Expr::Shl),
                I64_SHR_U => Some(Expr::ShrU),
                I64_SHR_S => Some(Expr::ShrS),
                _ => None,
            };
            if let Some(mk) = mk {
                let x = self.expr(m, &a)?;
                let y = self.expr(m, &b)?;
                return Ok(mk(Box::new(x), Box::new(y)));
            }
        }
        if let Some((mk, a, b)) = division(t) {
            let x = self.expr(m, &a)?;
            let y = self.expr(m, &b)?;
            return Ok(mk(Box::new(x), Box::new(y)));
        }
        self.atom(m, t)
    }

    /// The fact a type in normal form states, if it is one.
    pub fn fact(&mut self, m: &Machine, t: &TermRef) -> R<Option<Fact>> {
        let Term::Eq { ty, lhs, rhs, .. } = &**t else { return Ok(None) };
        match global_name(ty) {
            Some(I64) => {
                let l = self.expr(m, lhs)?;
                let r = self.expr(m, rhs)?;
                Ok(Some(Fact { rel: Rel::Eq, lhs: l, rhs: r, holds: true }))
            }
            Some(BOOL) => {
                let truth = |t: &Term| match global_name(t) {
                    Some(BOOL_TRUE) => Some(true),
                    Some(BOOL_FALSE) => Some(false),
                    _ => None,
                };
                let (cmp, holds) = match (truth(lhs), truth(rhs)) {
                    (None, Some(h)) => (lhs, h),
                    (Some(h), None) => (rhs, h),
                    _ => return Ok(None),
                };
                let Some((op, a, b)) = binary(cmp) else { return Ok(None) };
                let rel = match op.as_str() {
                    I64_EQ => Rel::Eq,
                    I64_LT => Rel::Lt,
                    I64_LE => Rel::Le,
                    _ => return Ok(None),
                };
                let l = self.expr(m, &a)?;
                let r = self.expr(m, &b)?;
                Ok(Some(Fact { rel, lhs: l, rhs: r, holds }))
            }
            _ => Ok(None),
        }
    }
}

/// Whether `t` is one of the operations and comparisons above, with its arguments.
fn is_arithmetic(t: &TermRef) -> bool {
    const BINARY: [&str; 12] =
        [I64_ADD, I64_SUB, I64_MUL, I64_AND, I64_OR, I64_XOR, I64_SHL, I64_SHR_U, I64_SHR_S, I64_EQ, I64_LT, I64_LE];
    binary(t).is_some_and(|(op, _, _)| BINARY.contains(&op.as_str())) || division(t).is_some()
}

/// `t`, a number or a truth value, with a variable that a `let` defined replaced by its
/// definition where it is an operand, and every other part left as it is.
fn light(m: &Machine, ctx: &Ctx, t: &TermRef) -> R<TermRef> {
    let _g = m.enter()?;
    m.tick(1)?;
    if let Term::Var { idx, .. } = &**t {
        return match ctx.get(*idx).and_then(|e| e.def.clone()) {
            Some(def) => light(m, ctx, &m.shift(&def, idx.saturating_add(1))?),
            None => Ok(t.clone()),
        };
    }
    if !is_arithmetic(t) {
        return Ok(t.clone());
    }
    let (h, mut args) = spine(t);
    for a in args.iter_mut().take(2) {
        *a = light(m, ctx, a)?;
    }
    Ok(apps(h, &args))
}

impl Atoms {
    /// The fact that the type `t` states, if it is one, with only the arithmetic in the open.
    pub fn light_fact(&mut self, m: &Machine, ctx: &Ctx, t: &TermRef) -> R<Option<Fact>> {
        let w = if matches!(&**t, Term::Eq { .. }) { t.clone() } else { m.whnf(ctx, t)? };
        let Term::Eq { ty, lhs, rhs, span } = &*w else { return Ok(None) };
        let ty = m.whnf(ctx, ty)?;
        if !matches!(global_name(&ty), Some(I64 | BOOL)) {
            return Ok(None);
        }
        self.fact(m, &mk(Term::Eq { ty, lhs: light(m, ctx, lhs)?, rhs: light(m, ctx, rhs)?, span: *span }))
    }
}
