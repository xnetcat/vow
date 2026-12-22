//! Translating terms in normal form into the arithmetic facts of `vow-arith`
//! (LANGUAGE.md 9.9), for `auto` and `decreases`.
//!
//! A **fact** is `Eq(Bool, c, true)`, `Eq(Bool, c, false)`, `Eq(Bool, true, c)` or
//! `Eq(Bool, false, c)` where `c` is `i64.eq`, `i64.lt` or `i64.le` applied to exactly two
//! terms, or `Eq(i64, a, b)`. Its terms are built from literals, `i64.add`, `i64.sub`,
//! `i64.mul` and the bit operations (`i64.and`, `i64.or`, `i64.xor`, `i64.shl`,
//! `i64.shr_u`, `i64.shr_s`) applied to exactly two terms, and `i64.div` and `i64.rem` applied to exactly
//! three (the third, the proof that the divisor is not zero, is dropped); every other term
//! (of type `i64`, by typing) is an atom, and two atoms are the same exactly when their normal forms are identical (the
//! same canonical serialisation, which ignores spans and binder names). A term that
//! contains a hole is never translated.
//!
//! Soundness: in the intended model `Eq(A, a, b)` is inhabited exactly when `a` and `b`
//! denote the same value, `i64.eq/lt/le` are the signed comparisons, `i64.add/sub/mul`
//! the wrapping operations and `i64.div/rem` division truncating toward zero and its
//! remainder (`MIN / -1 = MIN`), and the bit operations act on the 64 bits of their
//! operands with shift counts modulo 64, which is what `vow_arith` decides. The value of
//! `i64.div(a, b, p)` depends on `a` and `b` alone (its proof `p` is computationally
//! irrelevant: the kernel computes it from the two literals), so dropping `p` is sound;
//! with `b = 0` no `p` exists, so whatever the solver's `Div(a, 0)` denotes is moot. Atoms are unconstrained
//! values, and identical normal forms in one context denote the same value, so every
//! actual valuation of the context is among the assignments the solver considers.

use std::collections::{HashMap, HashSet};

use vow_arith::{Expr, Fact, Rel};
use vow_core::builtins::{
    BOOL, BOOL_FALSE, BOOL_TRUE, I64, I64_ADD, I64_AND, I64_DIV, I64_EQ, I64_LE, I64_LT, I64_MUL, I64_OR, I64_REM,
    I64_SHL, I64_SHR_S, I64_SHR_U, I64_SUB, I64_XOR,
};
use vow_core::{Term, TermRef};

use crate::hash::term_bytes;
use crate::term_util::{has_hole, spine};

/// Numbers atoms by the structural identity of their normal forms.
#[derive(Default)]
pub struct Atoms {
    ids: HashMap<Vec<u8>, u32>,
}

impl Atoms {
    fn atom(&mut self, t: &Term) -> Option<Expr> {
        let next = u32::try_from(self.ids.len()).ok()?;
        Some(Expr::Atom(*self.ids.entry(term_bytes(t)).or_insert(next)))
    }
}

pub(crate) fn is_global(t: &Term, name: &str) -> bool {
    matches!(t, Term::Global { name: n, .. } if &**n == name)
}

/// `f(a, b)` for the global `f`, exactly two arguments.
pub(crate) fn binop(t: &Term) -> Option<(&str, &Term, &Term)> {
    let (head, args) = spine(t);
    match (head, args.as_slice()) {
        (Term::Global { name, .. }, [(a, _), (b, _)]) => Some((&**name, &***a, &***b)),
        _ => None,
    }
}

/// `f(a, b, p)` for the global `f`, exactly three arguments: `i64.div` and `i64.rem`
/// with the dividend, the divisor and the proof that it is not zero.
fn divop(t: &Term) -> Option<(&str, &Term, &Term)> {
    let (head, args) = spine(t);
    match (head, args.as_slice()) {
        (Term::Global { name, .. }, [(a, _), (b, _), _]) => Some((&**name, &***a, &***b)),
        _ => None,
    }
}

/// The arithmetic term for `t`, a term of type `i64` in normal form.
pub(crate) fn expr(t: &Term, atoms: &mut Atoms) -> Option<Expr> {
    if has_hole(t) {
        return None;
    }
    expr_here(t, atoms)
}

/// Builds a binary arithmetic term.
type BinCtor = fn(Box<Expr>, Box<Expr>) -> Expr;

fn expr_here(t: &Term, atoms: &mut Atoms) -> Option<Expr> {
    if let Term::Int { value, .. } = t {
        return Some(Expr::Const(*value));
    }
    if let Some((op, a, b)) = binop(t) {
        let mk: Option<BinCtor> = match op {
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
            let a = expr_here(a, atoms)?;
            let b = expr_here(b, atoms)?;
            return Some(mk(Box::new(a), Box::new(b)));
        }
    }
    if let Some((op, a, b)) = divop(t) {
        let mk: Option<BinCtor> = match op {
            I64_DIV => Some(Expr::Div),
            I64_REM => Some(Expr::Rem),
            _ => None,
        };
        if let Some(mk) = mk {
            let a = expr_here(a, atoms)?;
            let b = expr_here(b, atoms)?;
            return Some(mk(Box::new(a), Box::new(b)));
        }
    }
    atoms.atom(t)
}

/// The fact that `t`, a type in normal form, states, if it is one.
pub(crate) fn fact(t: &Term, atoms: &mut Atoms) -> Option<Fact> {
    let Term::Eq { ty, lhs, rhs, .. } = t else { return None };
    if has_hole(t) {
        return None;
    }
    if is_global(ty, I64) {
        return Some(Fact { rel: Rel::Eq, lhs: expr_here(lhs, atoms)?, rhs: expr_here(rhs, atoms)?, holds: true });
    }
    if !is_global(ty, BOOL) {
        return None;
    }
    let (cmp, holds) = if is_global(rhs, BOOL_TRUE) {
        (lhs, true)
    } else if is_global(rhs, BOOL_FALSE) {
        (lhs, false)
    } else if is_global(lhs, BOOL_TRUE) {
        (rhs, true)
    } else if is_global(lhs, BOOL_FALSE) {
        (rhs, false)
    } else {
        return None;
    };
    let (op, a, b) = binop(cmp)?;
    let rel = match op {
        I64_EQ => Rel::Eq,
        I64_LT => Rel::Lt,
        I64_LE => Rel::Le,
        _ => return None,
    };
    Some(Fact { rel, lhs: expr_here(a, atoms)?, rhs: expr_here(b, atoms)?, holds })
}

/// Asks the solver. A panic in the solver is a failure to prove, never a proof.
pub(crate) fn prove(hyps: &[Fact], goal: &Fact) -> bool {
    std::panic::catch_unwind(|| prove_in_stages(hyps, goal, &mut vow_arith::prove)).unwrap_or(false)
}

/// The number of hypotheses the first stage of [`prove_in_stages`] aims at, and how many
/// times more each further stage does.
const FIRST_STAGE: usize = 8;
const STAGE_GROWTH: usize = 4;

/// Asks `solve` for a proof of `goal` from the hypotheses nearest to it, then from more of
/// them, and last from all of them. The nearest share an atom with the goal, the next
/// nearest share one with those, and so on; a hypothesis without atoms is always included.
///
/// The solver's time grows quickly with the number of hypotheses, while a proof mostly
/// needs a few that are near the goal. A stage has about `STAGE_GROWTH` times the
/// hypotheses of the one before, so those before the last cost little next to it.
///
/// Soundness: `solve` answers `true` only when `goal` follows from the hypotheses it is
/// given. These are always some of `hyps`, so then `goal` follows from `hyps` too.
/// Completeness: the last stage is `solve(hyps, goal)` itself, so nothing that call
/// proves is lost.
fn prove_in_stages(hyps: &[Fact], goal: &Fact, solve: &mut dyn FnMut(&[Fact], &Fact) -> bool) -> bool {
    if hyps.len() <= FIRST_STAGE {
        return solve(hyps, goal);
    }
    let atoms: Vec<Vec<u32>> = hyps.iter().map(atoms_of).collect();
    let mut known: HashSet<u32> = atoms_of(goal).into_iter().collect();
    let mut taken: Vec<bool> = atoms.iter().map(Vec::is_empty).collect();
    let mut count = taken.iter().filter(|t| **t).count();
    let mut target = FIRST_STAGE;
    loop {
        let mut more = true;
        let before = count;
        while more && count < target {
            let ring: Vec<usize> = (0..hyps.len()).filter(|&i| !taken[i] && atoms[i].iter().any(|a| known.contains(a))).collect();
            more = !ring.is_empty();
            count += ring.len();
            for i in ring {
                taken[i] = true;
                known.extend(&atoms[i]);
            }
        }
        if count == hyps.len() {
            return solve(hyps, goal);
        }
        if count > before || target == FIRST_STAGE {
            let near: Vec<Fact> = hyps.iter().zip(&taken).filter(|(_, t)| **t).map(|(h, _)| h.clone()).collect();
            if solve(&near, goal) {
                return true;
            }
        }
        if !more {
            // The rest shares nothing with the goal; it matters only if it is contradictory.
            return solve(hyps, goal);
        }
        target = count.saturating_mul(STAGE_GROWTH);
    }
}

/// The atoms of a fact, with repetitions.
fn atoms_of(f: &Fact) -> Vec<u32> {
    let mut out = Vec::new();
    let mut todo = vec![&f.lhs, &f.rhs];
    while let Some(e) = todo.pop() {
        match e {
            Expr::Const(_) => {}
            Expr::Atom(a) => out.push(*a),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Rem(a, b)
            | Expr::And(a, b)
            | Expr::Or(a, b)
            | Expr::Xor(a, b)
            | Expr::Shl(a, b)
            | Expr::ShrU(a, b)
            | Expr::ShrS(a, b) => {
                todo.push(a);
                todo.push(b);
            }
        }
    }
    out
}

/// Translates each of `types`, terms in normal form in one common context, into the fact
/// it states (`None` when it is not a fact), numbering atoms consistently across all of
/// them. This is the translation `auto` applies to its goal and hypotheses.
pub fn facts(types: &[TermRef]) -> Vec<Option<Fact>> {
    crate::stack::on_big_stack(|| {
        let mut atoms = Atoms::default();
        types.iter().map(|t| fact(t, &mut atoms)).collect()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn atom(i: u32) -> Expr {
        Expr::Atom(i)
    }

    fn lt(a: Expr, b: Expr) -> Fact {
        Fact { rel: Rel::Lt, lhs: a, rhs: b, holds: true }
    }

    /// Proves `goal`; returns the verdict and the hypotheses given to each solver call.
    fn counted(hyps: &[Fact], goal: &Fact) -> (bool, Vec<usize>) {
        let mut calls = Vec::new();
        let r = prove_in_stages(hyps, goal, &mut |h, g| {
            assert!(h.iter().all(|f| hyps.contains(f)), "a stage uses only the hypotheses given");
            calls.push(h.len());
            vow_arith::prove(h, g)
        });
        (r, calls)
    }

    #[test]
    fn a_local_goal_in_a_long_context_uses_few_hypotheses() {
        // x0 < x1 < .. < x119: every fact is connected to every other.
        let chain: Vec<Fact> = (0..119).map(|i| lt(atom(i), atom(i + 1))).collect();
        for i in 0..115 {
            let (proved, calls) = counted(&chain, &lt(atom(i), atom(i + 4)));
            assert!(proved);
            assert!(calls.iter().sum::<usize>() <= 48, "goal {i}: {calls:?}");
        }
        // More unrelated values than the solver has variables for: it gives up on all of
        // them together, and the facts about one value prove its goal.
        let apart: Vec<Fact> = (0..500).map(|i| lt(atom(i), Expr::Const(100))).collect();
        assert!(!vow_arith::prove(&apart, &lt(atom(499), Expr::Const(200))));
        for i in [0, 250, 499] {
            assert_eq!(counted(&apart, &lt(atom(i), Expr::Const(200))), (true, vec![1]));
        }
    }

    #[test]
    fn the_last_stage_is_every_hypothesis() {
        // The goal needs the whole chain; it is proved after a few growing stages.
        let mut hyps: Vec<Fact> = (0..60).map(|i| lt(atom(i), atom(i + 1))).collect();
        let goal = lt(atom(0), atom(60));
        let (proved, calls) = counted(&hyps, &goal);
        assert!(proved && calls.last() == Some(&60) && calls.len() <= 4, "{calls:?}");
        // A contradiction among facts that share nothing with the goal proves anything.
        hyps.push(lt(atom(80), atom(81)));
        hyps.push(lt(atom(81), atom(80)));
        let (proved, calls) = counted(&hyps, &lt(atom(90), atom(91)));
        assert_eq!((proved, calls), (true, vec![0, 62]));
        // A false goal stays unproved, and no hypotheses are needed to see it asked.
        hyps.truncate(60);
        let (proved, calls) = counted(&hyps, &lt(atom(7), atom(3)));
        assert!(!proved && calls.last() == Some(&60), "{calls:?}");
        assert_eq!(counted(&[], &goal), (false, vec![0]));
    }

    /// Against the solver on all the hypotheses, over pseudo-random small systems: a goal
    /// it proves is still proved, and one with a counterexample is never proved.
    #[test]
    fn stages_agree_with_the_solver_on_random_systems() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = |n: u32| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % u64::from(n)) as u32
        };
        let value = |e: &Expr, s: &[i64]| match e {
            Expr::Atom(a) => s[*a as usize],
            Expr::Const(c) => *c,
            _ => unreachable!(),
        };
        let holds = |f: &Fact, s: &[i64]| {
            let (a, b) = (value(&f.lhs, s), value(&f.rhs, s));
            (match f.rel {
                Rel::Eq => a == b,
                Rel::Lt => a < b,
                Rel::Le => a <= b,
            }) == f.holds
        };
        let (mut proved, mut refuted) = (0, 0);
        for _ in 0..600 {
            let mut fact = || {
                let mut term = || if next(4) == 0 { Expr::Const(i64::from(next(9)) - 4) } else { Expr::Atom(next(14)) };
                let (lhs, rhs) = (term(), term());
                Fact { rel: [Rel::Le, Rel::Lt, Rel::Eq][next(3) as usize], lhs, rhs, holds: next(5) > 0 }
            };
            let (all, goal): (Vec<Fact>, Fact) = ((0..24).map(|_| fact()).collect(), fact());
            // Keep the hypotheses true of one assignment, so that they are consistent.
            let s: Vec<i64> = (0..14).map(|_| i64::from(next(9)) - 4).collect();
            let hyps: Vec<Fact> = all.into_iter().filter(|f| holds(f, &s)).collect();
            let r = prove(&hyps, &goal);
            assert!(r || !vow_arith::prove(&hyps, &goal), "lost {goal:?} from {hyps:?}");
            if holds(&goal, &s) {
                proved += u32::from(r);
            } else {
                assert!(!r, "proved the false {goal:?} from {hyps:?} (values {s:?})");
                refuted += 1;
            }
        }
        assert!(proved > 20 && refuted > 100, "{proved} {refuted}");
    }
}
