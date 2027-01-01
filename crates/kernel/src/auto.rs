//! Translating terms in normal form into the arithmetic facts of `vow-arith`
//! (LANGUAGE.md 8.1), for `auto` and `decreases`.
//!
//! A **fact** is `Eq(i64, a, b)` or `Eq(Bool, a, b)`. When one side of the latter is `true`
//! or `false` and the other is `i64.eq`, `i64.lt` or `i64.le` applied to exactly two terms,
//! it is that comparison or its negation; so for `i64.add_fits`, `i64.sub_fits` and `i64.mul_fits`. Any other truth value is written as a number, 1
//! for `true` and 0 for `false`, and the fact is the equality of the two numbers.
//!
//! The terms of type `i64` are built from literals, `i64.add`, `i64.sub`, `i64.mul` and the
//! bit operations (`i64.and`, `i64.or`, `i64.xor`, `i64.shl`, `i64.shr_u`, `i64.shr_s`)
//! applied to exactly two terms, `i64.div` and `i64.rem` applied to exactly three (the
//! third, the proof that the divisor is not zero, is dropped), and `match`es on a `Bool`,
//! which are what `if` is. The number of a truth value is 1, 0, `if a < b { 1 } else { 0 }`
//! and the like for the comparisons, and a `match` on a `Bool` too: `&&`, `||` and `!` are
//! that. Every other term is an atom, and every other truth value a flag, an atom known to
//! be 0 or 1. Two atoms are the same exactly when their normal forms are identical (the
//! same canonical serialisation, which ignores spans and binder names), but for the
//! arguments for parameters whose type is `Eq(Bool, a, b)`: `Array.get(T, n, a, i, p, q)` is
//! one atom whichever proofs `p` and `q` are given. So for flags. A term that contains a hole
//! is never translated.
//!
//! An arm of a `match` with an equation (`if c with h`) has the proof in scope. Its value
//! can depend on it only through an atom that mentions it; then the whole `match` is one
//! atom or flag. Otherwise the terms of the arm mean the same outside of it, and are
//! numbered as they are written there.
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
//! actual valuation of the context is among the assignments the solver considers. Two proofs
//! of `Eq(Bool, a, b)` are the same value (it is a theorem of the language, because equality
//! of truth values is decidable: `sort.same_proof` in std/sort.vow proves it for `b = true`),
//! so a function has the same value for both. `Bool`
//! has the two values `true` and `false`, so equality of truth values is equality of their
//! numbers, a flag is 0 or 1, and a `match` on a `Bool` is one of its two arms, chosen by
//! whether the number of the scrutinee is 1.

use std::cell::Cell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use vow_arith::{Exact, Expr, Fact, Rel, Unknown};
use vow_core::builtins::{
    BOOL, BOOL_FALSE, BOOL_TRUE, I64, I64_ADD, I64_ADD_FITS, I64_AND, I64_DIV, I64_EQ, I64_LE, I64_LT, I64_MUL, I64_MUL_FITS, I64_OR,
    I64_REM, I64_SHL, I64_SHR_S, I64_SHR_U, I64_SUB, I64_SUB_FITS, I64_XOR,
};
use vow_core::{Term, TermRef};

use crate::globals::{Fast, Globals};
use crate::hash::term_bytes_without;
use crate::term_util::{has_hole, map_free, spine, walk};
use crate::value::{vvar, Ev, Head, Val, V};

/// Numbers atoms, and flags apart from them, by the structural identity of their normal
/// forms without the proofs in them.
#[derive(Default)]
pub struct Atoms<'g> {
    /// The globals that the terms mention.
    globals: Option<&'g Globals>,
    ids: HashMap<Vec<u8>, u32, Fast>,
    flags: HashMap<Vec<u8>, u32, Fast>,
    /// What each stands for, by number, for diagnostics and laws.
    atom_terms: Vec<TermRef>,
    flag_terms: Vec<TermRef>,
}

/// The two types whose terms are translated.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Int,
    Bool,
}

/// Which parameters of a function of type `ty` are proofs that two truth values are equal.
fn proof_params(ev: &Ev, ty: &V) -> Rc<[bool]> {
    let mut out = Vec::new();
    let mut t = ty.clone();
    while let Val::Pi(_, _, dom, c) = &*t {
        out.push(matches!(&**dom, Val::Eq(a, _, _) if matches!(&**a, Val::Neu(Head::Global(n), args) if &**n == BOOL && args.is_empty())));
        let next = ev.inst(c, vvar(out.len()));
        t = next;
    }
    out.into()
}

/// Which parameters of the global `name` are proofs.
pub(crate) fn proofs_of(g: &Globals, name: &str) -> Rc<[bool]> {
    g.proofs(name, |of| proof_params(&Ev::new(g), &of.ty))
}

/// Whether `name` applied to `args` arguments is arithmetic: an operation or a comparison whose operands the translation reads.
pub(crate) fn opens(name: &str, args: usize) -> bool {
    match args {
        2 => matches!(
            name,
            I64_ADD
                | I64_SUB
                | I64_MUL
                | I64_AND
                | I64_OR
                | I64_XOR
                | I64_SHL
                | I64_SHR_U
                | I64_SHR_S
                | I64_EQ
                | I64_LT
                | I64_LE
                | I64_ADD_FITS
                | I64_SUB_FITS
                | I64_MUL_FITS
        ),
        3 => matches!(name, I64_DIV | I64_REM),
        _ => false,
    }
}

impl<'g> Atoms<'g> {
    pub(crate) fn new(globals: &'g Globals) -> Self {
        Atoms { globals: Some(globals), ..Atoms::default() }
    }

    /// Which parameters of the global `name` are proofs.
    pub(crate) fn proofs(&self, name: &str) -> Rc<[bool]> {
        self.globals.map_or_else(|| Rc::from([]), |g| proofs_of(g, name))
    }

    /// The unknown for `t`, a term in scope of `under` more variables than the fact, all of
    /// them proofs. `None` when it mentions one of those.
    fn atom(&mut self, t: &TermRef, kind: Kind, under: u32) -> Option<Expr> {
        let outside = if under == 0 {
            t.clone()
        } else {
            let mut proofs = false;
            walk(t, 0, &mut |n, k| {
                if let Term::Var { idx, .. } = n {
                    proofs |= idx.checked_sub(k).is_some_and(|free| free < under);
                }
            });
            if proofs {
                return None;
            }
            map_free(t, 0, &|j| j.saturating_sub(under))
        };
        let bytes = term_bytes_without(&outside, &|name| self.proofs(name));
        let (ids, terms, unknown): (_, _, fn(u32) -> Expr) = match kind {
            Kind::Int => (&mut self.ids, &mut self.atom_terms, Expr::Atom),
            Kind::Bool => (&mut self.flags, &mut self.flag_terms, Expr::Flag),
        };
        let next = u32::try_from(ids.len()).ok()?;
        let id = *ids.entry(bytes).or_insert(next);
        if id == next {
            terms.push(outside);
        }
        Some(unknown(id))
    }

    /// The term that an unknown stands for.
    pub(crate) fn term(&self, u: Unknown) -> Option<&TermRef> {
        match u {
            Unknown::Atom(a) => self.atom_terms.get(a as usize),
            Unknown::Flag(a) => self.flag_terms.get(a as usize),
        }
    }

    /// The terms of all unknowns, numbers first.
    pub(crate) fn terms(&self) -> impl Iterator<Item = &TermRef> {
        self.atom_terms.iter().chain(&self.flag_terms)
    }

    /// The same, each with its type.
    pub(crate) fn typed_terms(&self) -> impl Iterator<Item = (&'static str, &TermRef)> {
        self.atom_terms.iter().map(|t| (I64, t)).chain(self.flag_terms.iter().map(|t| (BOOL, t)))
    }
}

pub(crate) fn is_global(t: &Term, name: &str) -> bool {
    matches!(t, Term::Global { name: n, .. } if &**n == name)
}

/// `f(a, b)` for the global `f`, exactly two arguments.
pub(crate) fn binop(t: &Term) -> Option<(&str, &TermRef, &TermRef)> {
    let (head, args) = spine(t);
    match (head, args.as_slice()) {
        (Term::Global { name, .. }, [(a, _), (b, _)]) => Some((&**name, *a, *b)),
        _ => None,
    }
}

/// `f(a, b, p)` for the global `f`, exactly three arguments: `i64.div` and `i64.rem`
/// with the dividend, the divisor and the proof that it is not zero.
fn divop(t: &Term) -> Option<(&str, &TermRef, &TermRef)> {
    let (head, args) = spine(t);
    match (head, args.as_slice()) {
        (Term::Global { name, .. }, [(a, _), (b, _), _]) => Some((&**name, *a, *b)),
        _ => None,
    }
}

/// The scrutinee of a `match` on a `Bool`, whether its arms bind the equation, and its arms
/// for `true` and `false`.
pub(crate) fn on_bool(t: &Term) -> Option<(&TermRef, bool, &TermRef, &TermRef)> {
    let Term::Match { scrut, scrut_ty: Some(ty), eq_name, arms, .. } = t else { return None };
    if !is_global(ty, BOOL) || arms.len() != 2 {
        return None;
    }
    let arm = |name: &str| arms.iter().find(|a| &*a.ctor == name && a.binders.is_empty()).map(|a| &a.body);
    Some((scrut, eq_name.is_some(), arm("true")?, arm("false")?))
}

/// The arithmetic term for `t`, a term of type `i64` in normal form.
pub(crate) fn expr(t: &TermRef, atoms: &mut Atoms<'_>) -> Option<Expr> {
    if has_hole(t) {
        return None;
    }
    expr_here(t, Kind::Int, 0, atoms)
}

/// Builds a binary arithmetic term.
type BinCtor = fn(Box<Expr>, Box<Expr>) -> Expr;

/// The number for `t`, a term of the type `kind` in scope of `under` more variables than
/// the fact, all of them proofs. `None` when it depends on one of those.
fn expr_here(t: &TermRef, kind: Kind, under: u32, atoms: &mut Atoms<'_>) -> Option<Expr> {
    if let Some((scrut, has_eq, yes, no)) = on_bool(t) {
        let inner = under + u32::from(has_eq);
        let arms = (expr_here(yes, kind, inner, atoms), expr_here(no, kind, inner, atoms));
        if let (Some(yes), Some(no)) = arms {
            let c = condition(scrut, true, under, atoms)?;
            return Some(Expr::If(Box::new(c), Box::new(yes), Box::new(no)));
        }
        return atoms.atom(t, kind, under);
    }
    if kind == Kind::Bool {
        if is_global(t, BOOL_TRUE) {
            return Some(Expr::Const(1));
        }
        if is_global(t, BOOL_FALSE) {
            return Some(Expr::Const(0));
        }
        if comparison(t).is_some() {
            let c = condition(t, true, under, atoms)?;
            return Some(Expr::If(Box::new(c), Box::new(Expr::Const(1)), Box::new(Expr::Const(0))));
        }
        return atoms.atom(t, kind, under);
    }
    if let Term::Int { value, .. } = &**t {
        return Some(Expr::Const(*value));
    }
    let two = binop(t).and_then(|(op, a, b)| {
        let mk: BinCtor = match op {
            I64_ADD => Expr::Add,
            I64_SUB => Expr::Sub,
            I64_MUL => Expr::Mul,
            I64_AND => Expr::And,
            I64_OR => Expr::Or,
            I64_XOR => Expr::Xor,
            I64_SHL => Expr::Shl,
            I64_SHR_U => Expr::ShrU,
            I64_SHR_S => Expr::ShrS,
            _ => return None,
        };
        Some((mk, a, b))
    });
    let three = divop(t).and_then(|(op, a, b)| {
        let mk: BinCtor = match op {
            I64_DIV => Expr::Div,
            I64_REM => Expr::Rem,
            _ => return None,
        };
        Some((mk, a, b))
    });
    if let Some((mk, a, b)) = two.or(three) {
        let a = expr_here(a, kind, under, atoms)?;
        let b = expr_here(b, kind, under, atoms)?;
        return Some(mk(Box::new(a), Box::new(b)));
    }
    atoms.atom(t, kind, under)
}

/// `i64.eq`, `i64.lt`, `i64.le` or `i64.add_fits` and its like applied to exactly two terms.
fn comparison(t: &Term) -> Option<(Rel, &TermRef, &TermRef)> {
    let (op, a, b) = binop(t)?;
    let rel = match op {
        I64_EQ => Rel::Eq,
        I64_LT => Rel::Lt,
        I64_LE => Rel::Le,
        I64_ADD_FITS => Rel::Fits(Exact::Add),
        I64_SUB_FITS => Rel::Fits(Exact::Sub),
        I64_MUL_FITS => Rel::Fits(Exact::Mul),
        _ => return None,
    };
    Some((rel, a, b))
}

/// The fact that the truth value `t` is `holds`; `under` as for `expr_here`.
fn condition(t: &TermRef, holds: bool, under: u32, atoms: &mut Atoms<'_>) -> Option<Fact> {
    if let Some((rel, a, b)) = comparison(t) {
        let lhs = expr_here(a, Kind::Int, under, atoms)?;
        let rhs = expr_here(b, Kind::Int, under, atoms)?;
        return Some(Fact { rel, lhs, rhs, holds });
    }
    let lhs = expr_here(t, Kind::Bool, under, atoms)?;
    Some(Fact { rel: Rel::Eq, lhs, rhs: Expr::Const(i64::from(holds)), holds: true })
}

/// The fact that `t`, a type in normal form, states, if it is one.
pub(crate) fn fact(t: &Term, atoms: &mut Atoms<'_>) -> Option<Fact> {
    if !matches!(t, Term::Eq { .. }) || has_hole(t) {
        return None;
    }
    whole_fact(t, atoms)
}

/// The same for a type without a hole.
pub(crate) fn whole_fact(t: &Term, atoms: &mut Atoms<'_>) -> Option<Fact> {
    let Term::Eq { ty, lhs, rhs, .. } = t else { return None };
    let kind = if is_global(ty, I64) {
        Kind::Int
    } else if is_global(ty, BOOL) {
        for (c, value) in [(lhs, rhs), (rhs, lhs)] {
            for (name, holds) in [(BOOL_TRUE, true), (BOOL_FALSE, false)] {
                if is_global(value, name) {
                    return condition(c, holds, 0, atoms);
                }
            }
        }
        Kind::Bool
    } else {
        return None;
    };
    let lhs = expr_here(lhs, kind, 0, atoms)?;
    let rhs = expr_here(rhs, kind, 0, atoms)?;
    Some(Fact { rel: Rel::Eq, lhs, rhs, holds: true })
}

/// Asks the solver. A panic in the solver is a failure to prove, never a proof.
pub(crate) fn prove(hyps: &[Fact], goal: &Fact) -> bool {
    let mut solve = |hyps: &[&Fact], goal: &Fact| vow_arith::prove_from(hyps, goal, u64::MAX).0;
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prove_in_stages(hyps, goal, Rest::Alone, &mut solve))).unwrap_or(false)
}

/// [`prove`] with at most `work` steps for each question to the solver, and how many it took in all. For searches, which ask many questions that
/// have no proof and stop when a few of them took all of this work: the last question has all hypotheses, or a search would go on for longer.
pub(crate) fn prove_counted(hyps: &[Fact], goal: &Fact, work: u64) -> (bool, u64) {
    let steps = Cell::new(0);
    let mut solve = |hyps: &[&Fact], goal: &Fact| {
        let (proved, n) = vow_arith::prove_from(hyps, goal, work);
        steps.set(steps.get() + n);
        proved
    };
    let proved = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prove_in_stages(hyps, goal, Rest::WithGoal, &mut solve)));
    (proved.unwrap_or(false), steps.get())
}

/// The number of hypotheses the first stage of [`prove_in_stages`] aims at, and how many
/// times more each further stage does.
const FIRST_STAGE: usize = 8;
const STAGE_GROWTH: usize = 4;

/// What follows only from hypotheses that contradict each other.
const NEVER: Fact = Fact { rel: Rel::Eq, lhs: Expr::Const(0), rhs: Expr::Const(1), holds: true };

/// How the hypotheses are asked for that are not connected with the goal.
#[derive(Clone, Copy, PartialEq)]
enum Rest {
    /// Whether they contradict each other.
    Alone,
    /// All hypotheses together, for the goal.
    WithGoal,
}

/// Asks `solve` for a proof of `goal` from the hypotheses nearest to it, then from more of
/// them. The nearest share an atom with the goal, the next nearest share one with those, and
/// so on; a hypothesis without atoms is always included, and one that is there twice counts
/// once. When all that are connected with the goal in this way do not prove it, the others are
/// asked as `last` says.
///
/// The solver's time grows quickly with the number of hypotheses, while a proof mostly
/// needs a few that are near the goal. A stage has about `STAGE_GROWTH` times the
/// hypotheses of the one before, so those before the last cost little next to it.
///
/// Soundness: `solve` answers `true` only when `goal` follows from the hypotheses it is
/// given. These are always some of `hyps`, so then `goal` follows from `hyps` too, and so it
/// does when some of `hyps` contradict each other.
/// Completeness: the connected hypotheses with the goal, and the others, have no atom in
/// common. If each of the two had values that the goal is false for, these together would be
/// values for all. So what follows from `hyps` follows from one of the two questions.
fn prove_in_stages(hyps: &[Fact], goal: &Fact, last: Rest, solve: &mut dyn FnMut(&[&Fact], &Fact) -> bool) -> bool {
    let hyps = &distinct(hyps)[..];
    // Those of all hypotheses one after the other, and where those of each end.
    let (mut all, mut ends, mut todo) = (Vec::with_capacity(64), Vec::with_capacity(hyps.len() + 1), Vec::with_capacity(16));
    ends.push(0);
    for h in hyps {
        add_atoms(h, &mut todo, &mut all);
        ends.push(all.len());
    }
    let atoms = |i: usize| &all[ends[i]..ends[i + 1]];
    let mut known: HashSet<u32, Fast> = atoms_of(goal).into_iter().collect();
    let mut taken: Vec<bool> = (0..hyps.len()).map(|i| atoms(i).is_empty()).collect();
    let mut count = taken.iter().filter(|t| **t).count();
    let mut target = if hyps.len() <= FIRST_STAGE { usize::MAX } else { FIRST_STAGE };
    let some =
        |taken: &[bool], which: bool| -> Vec<&Fact> { hyps.iter().zip(taken).filter(|(_, t)| **t == which).map(|(h, _)| *h).collect() };
    let mut asked = None;
    loop {
        let mut more = true;
        while more && count < target {
            let ring: Vec<usize> = (0..hyps.len()).filter(|&i| !taken[i] && atoms(i).iter().any(|a| known.contains(a))).collect();
            more = !ring.is_empty();
            count += ring.len();
            for i in ring {
                taken[i] = true;
                known.extend(atoms(i));
            }
        }
        // With few hypotheses there is one question.
        let only = last == Rest::WithGoal && hyps.len() <= FIRST_STAGE;
        if !only && asked.replace(count) != Some(count) && solve(&some(&taken, true), goal) {
            return true;
        }
        if !more || count == hyps.len() {
            break;
        }
        target = count.saturating_mul(STAGE_GROWTH);
    }
    let rest = some(&taken, false);
    match last {
        Rest::Alone => !rest.is_empty() && solve(&rest, &NEVER),
        Rest::WithGoal => asked != Some(hyps.len()) && solve(hyps, goal),
    }
}

/// Each fact once. They are few, mostly.
fn distinct(hyps: &[Fact]) -> Vec<&Fact> {
    if hyps.len() <= 32 {
        return hyps.iter().enumerate().filter(|(i, h)| !hyps[..*i].contains(h)).map(|(_, h)| h).collect();
    }
    let mut seen: HashSet<&Fact, Fast> = HashSet::default();
    hyps.iter().filter(|h| seen.insert(h)).collect()
}

/// The unknowns of a fact, in the order of their numbers: a message is about the first that fits.
pub(crate) fn unknowns(f: &Fact) -> BTreeSet<Unknown> {
    let split = |a: u32| if a > u32::MAX / 2 { Unknown::Flag(u32::MAX - a) } else { Unknown::Atom(a) };
    atoms_of(f).into_iter().map(split).collect()
}

/// The atoms and flags of a fact, with repetitions; flags are numbered from the top.
pub(crate) fn atoms_of(f: &Fact) -> Vec<u32> {
    let mut out = Vec::new();
    add_atoms(f, &mut Vec::new(), &mut out);
    out
}

/// Puts them behind `out`. `todo` is empty before and after it.
fn add_atoms<'f>(f: &'f Fact, todo: &mut Vec<&'f Expr>, out: &mut Vec<u32>) {
    todo.extend([&f.lhs, &f.rhs]);
    while let Some(e) = todo.pop() {
        match e {
            Expr::Const(_) => {}
            Expr::Atom(a) => out.push(*a),
            Expr::Flag(a) => out.push(u32::MAX - a),
            Expr::If(c, a, b) => todo.extend([&c.lhs, &c.rhs, &**a, &**b]),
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
        counted_as(hyps, goal, Rest::Alone)
    }

    fn counted_as(hyps: &[Fact], goal: &Fact, last: Rest) -> (bool, Vec<usize>) {
        let mut calls = Vec::new();
        let r = prove_in_stages(hyps, goal, last, &mut |h, g| {
            assert!(h.iter().all(|f| hyps.contains(f)), "a stage uses only the hypotheses given");
            calls.push(h.len());
            vow_arith::prove_from(h, g, u64::MAX).0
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

    /// A fact that is there twice is asked once.
    #[test]
    fn a_question_has_each_fact_once() {
        let (one, two) = (lt(atom(70), atom(30)), lt(atom(30), Expr::Flag(70)));
        let goal = lt(atom(70), Expr::Flag(70));
        for times in [1, 5, 40] {
            let hyps: Vec<Fact> = (0..times).flat_map(|_| [one.clone(), two.clone()]).collect();
            assert_eq!(counted(&hyps, &goal), (true, vec![2]));
            assert_eq!(counted(&hyps, &lt(atom(30), atom(70))), (false, vec![2]));
        }
        // A contradiction elsewhere is asked for on its own.
        let far = [lt(atom(1), atom(2)), lt(atom(2), atom(1)), one];
        assert_eq!(counted(&far, &lt(atom(70), atom(29))), (true, vec![1, 2]));
        // A search asks for all at once in the end.
        assert_eq!(counted_as(&far, &lt(atom(70), atom(29)), Rest::WithGoal), (true, vec![3]));
        let many: Vec<Fact> = (0..12).map(|i| lt(atom(100 + i), atom(200 + i))).chain(far).collect();
        assert_eq!(counted_as(&many, &lt(atom(70), atom(29)), Rest::WithGoal), (true, vec![1, 15]));
        assert_eq!(counted_as(&many[..13], &lt(atom(1), atom(2)), Rest::WithGoal), (true, vec![1]));
        assert_eq!(counted_as(&[], &lt(atom(70), atom(29)), Rest::WithGoal), (false, vec![0]));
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
                Rel::Fits(op) => op.fits(a, b, 64),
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
