//! HISTORY, NOT PRODUCT: the solver as it was before products and conditions (its last
//! version, unchanged but for this note). Tests compare the solver in `src/` with it: what
//! this one proved, that one has to prove. Nothing outside of the tests uses it.
//!
//! The arithmetic solver behind `auto` and `decreases` (LANGUAGE.md 9.9). It is part of
//! the trusted base: when [`prove`] answers `true` the kernel accepts a proof.
//!
//! Terms denote signed integers of a fixed bit width with wrapping arithmetic, exactly as
//! the builtins `i64.add`, `i64.sub`, `i64.mul`, `i64.div` and `i64.rem` compute, and the bit
//! operations `i64.and`, `i64.or`, `i64.xor`, `i64.shl`, `i64.shr_u` and `i64.shr_s` on
//! their two's complement representation (LANGUAGE.md 5.3). Atoms are unknown values.
//!
//! # Procedure and why it is sound
//!
//! The solver refutes `hyps and not goal`. Fix any assignment `s` of in-range values to
//! the atoms that satisfies the hypotheses and falsifies the goal; the procedure answers
//! `true` only after deriving a contradiction from facts that `s` satisfies.
//!
//! 1. Terms become linear forms over *variables*. An atom is a variable. A subterm whose
//!    exact integer value `l` may leave the range of the width becomes a variable `u`,
//!    keyed by `l` (or, for a product of two non-constant terms, by the pair of factors).
//!    Under `s`, give `u` the wrapped value of its key: equal keys denote the same wrapped
//!    value, so sharing a variable is sound, and every linear form then evaluates to the
//!    wrapped value of its term. For a linear `l`, the constraint `u = l - 2^bits q` is
//!    added with a variable `q`; under `s`, `q = (l - wrap(l)) / 2^bits` is an integer.
//!    (Without that constraint, `u` is merely an unknown in range: a weakening, used as a
//!    retry when the constraint makes the solver's own numbers overflow.)
//! 2. Every variable carries bounds: those of the width for atoms and `u`, and for `q` the
//!    integers that can bring the range of `l` into the width. A subterm is kept exact
//!    when interval arithmetic over the current bounds shows its exact value is in range;
//!    under `s` the bounds hold, so wrapping does not change it. Failing that, it is kept
//!    exact when elimination (step 5) refutes each of `l >= max + 1` and `l <= min - 1`
//!    together with the constraints of the previous round and the current bounds: `s`
//!    satisfies all of those, so it satisfies neither, and `l` is in range under `s`;
//!    `min <= l <= max` is then added as a constraint. (Only for forms in two or more
//!    variables; the bounds of a single one already say what is known of it.)
//! 3. Division and remainder (truncating toward zero) by a literal `d` of a term with
//!    linear form `a` (the wrapped value of the dividend):
//!    - both literals: the value, computed exactly and wrapped (`MIN / -1` is `MIN`);
//!    - `d = 1`: `a` and 0; `d = -1`: the wrapped value of `-a` (as for a sum; it wraps
//!      exactly when `a = MIN`, as `i64.div(MIN, -1) = MIN` does) and 0;
//!    - `|d| >= 2`: variables `q` and `r`, keyed by `(a, d)`, with the constraint
//!      `a = d q + r` and the bounds `|r| <= |d| - 1`, `r` between 0 and the bounds of `a`,
//!      and `q` between the truncated quotients of the bounds of `a`. Under `s`, give `q`
//!      and `r` the true quotient and remainder of the value of `a`: truncated division
//!      satisfies the equation over the integers, never wraps (`|q| <= |a| / 2` and
//!      `|d q| <= |a|`, both in range), is monotone in the dividend and leaves a
//!      remainder with the sign of the dividend smaller than `|d|` in magnitude. The sign
//!      is the disjunction `(a >= 0 and r >= 0) or (a <= -1 and r <= 0)`, split as in
//!      step 6 unless the bounds of `a`, or elimination as in step 2, decide it. With it the constraints determine `q`
//!      and `r` exactly;
//!    - a divisor that is not a literal, or the literal 0: a variable keyed by the
//!      operation and both linear forms, which the value is a function of (division by
//!      zero has some value fixed by the dividend; nothing is assumed about it).
//!
//!    Bit operations. A value is `sum bit_i 2^i` with the sign bit weighted `-2^(bits-1)`;
//!    below, `a` and `b` are the operands' values under `s`. A shift by a literal `k` is by
//!    `c = k mod bits` (0 to `bits - 1`; at 64 bits, the low six bits of `k`):
//!    - two literals: the value, computed exactly;
//!    - `c = 0`: `a`; `shl(a, k)`: the wrapped value of `2^c a`, as for a product;
//!    - `shr_s(a, k)` with `c >= 1` is `q = floor(a / 2^c)` and `and(a, 2^c - 1)` is
//!      `r = a - 2^c q`: dropping the low `c` bits subtracts their value and divides the
//!      rest exactly. So `q` and `r` are variables keyed by `(a, c)` with the constraint
//!      `a = 2^c q + r` and the bounds `0 <= r <= 2^c - 1` and `q` between the floors of
//!      the bounds of `a` (floor division is monotone), which determine both;
//!    - `shr_u(a, k)` with `c >= 1`: the same `q` when `a >= 0`, as then the bits shifted
//!      in are copies of a zero sign bit. When the sign is not known, a variable with the
//!      bounds 0 and `2^(bits - c) - 1`: only the low `bits - c` bits can be set;
//!    - `and(a, b)` otherwise: a variable `r` keyed by the pair. When `a >= 0`,
//!      `0 <= r <= a`: the sign bit is clear and the bits of `r` are among those of `a`;
//!      the same for `b`. For a literal `b = m < 0`, `r = a - and(a, -m - 1)` (the bits of
//!      `a` that `m` keeps and those it clears add up to `a`), and the first case bounds
//!      what is subtracted by 0 and `-m - 1`, so `a + m + 1 <= r <= a`;
//!    - `or(a, b)` and `xor(a, b)`: a variable keyed by the operation and the pair. When
//!      both operands lie in `0 .. 2^j - 1`, no bit from `j` up is set in either, so none
//!      is in the result, which lies there too;
//!    - a shift by anything else: a variable keyed by the operation and both forms. A right
//!      shift of `a >= 0` lies between 0 and `a`.
//!
//!    `and`, `or` and `xor` are commutative, so their pairs are sorted; `a and a` and
//!    `a or a` are `a`, and `a xor a` is 0. "`a >= 0`" means that the bounds of `a` or
//!    elimination as in step 2 show it.
//! 4. The bounds are tightened by propagating the linear constraints. Each new bound is a
//!    consequence of constraints `s` satisfies, so it still holds under `s`. Translation
//!    and propagation alternate for a bounded number of rounds.
//! 5. Each case is refuted by Fourier-Motzkin elimination. A constraint `sum a_i x_i + k
//!    <= 0` with gcd `g` of the `a_i` is replaced by `sum (a_i / g) x_i + ceil(k / g) <=
//!    0`, which every integer solution satisfies. A combination of two constraints with
//!    positive multipliers is a consequence. Reaching `k <= 0` with `k > 0` means no
//!    integer solution exists, so no such `s` exists. Combining only some of the pairs is
//!    a weakening; it is used to substitute a variable away through an equality.
//! 6. A negated equality `d != 0` is split into `d <= -1` or `d >= 1`, and a division's
//!    sign into its two cases; `s` satisfies one alternative of each, so refuting every
//!    combination of alternatives refutes `s`. At most `MAX_SPLITS` disjunctions are
//!    split (the goal's first, then divisions, then hypotheses); dropping one is a
//!    weakening.
//!
//! All arithmetic of the solver itself is checked `i128`; an overflow, or exceeding any of
//! the limits below, makes the solver give up and answer `false`. Its work is counted in
//! deterministic steps ([`MAX_STEPS`]), so its running time is bounded independently of
//! the machine.

#![deny(clippy::arithmetic_side_effects)]

use std::collections::{BTreeMap, HashMap};

/// A term over fixed-width signed integers.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    /// A literal. It must lie in the range of the width in use.
    Const(i64),
    /// An unknown value. Equal numbers denote the same value.
    Atom(u32),
    /// Wrapping addition.
    Add(Box<Expr>, Box<Expr>),
    /// Wrapping subtraction.
    Sub(Box<Expr>, Box<Expr>),
    /// Wrapping multiplication.
    Mul(Box<Expr>, Box<Expr>),
    /// Division truncating toward zero, as `i64.div` computes it: `Div(MIN, -1)` is `MIN`.
    /// Division by zero denotes some value fixed by the dividend (the language never
    /// computes it: `i64.div` demands a proof that the divisor is not zero); the solver
    /// assumes nothing about it.
    Div(Box<Expr>, Box<Expr>),
    /// The remainder of [`Expr::Div`], `a - b * Div(a, b)`, as `i64.rem` computes it: it
    /// has the sign of `a`, and `Rem(MIN, -1)` is 0. By zero, as for `Div`.
    Rem(Box<Expr>, Box<Expr>),
    /// Bitwise and, or and exclusive or of the two's complement representations.
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Xor(Box<Expr>, Box<Expr>),
    /// The first value shifted left. The count, the second value, is taken modulo the
    /// width (the remainder in `0..bits`), as in the other shifts; at 64 bits these are
    /// its low six bits.
    Shl(Box<Expr>, Box<Expr>),
    /// Shifted right, filling with zeros.
    ShrU(Box<Expr>, Box<Expr>),
    /// Shifted right, filling with copies of the sign bit.
    ShrS(Box<Expr>, Box<Expr>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rel {
    /// The two values are equal.
    Eq,
    /// Signed less than.
    Lt,
    /// Signed less than or equal.
    Le,
}

/// `lhs rel rhs` when `holds`, and its negation otherwise.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Fact {
    pub rel: Rel,
    pub lhs: Expr,
    pub rhs: Expr,
    pub holds: bool,
}

/// Whether `goal` holds for every assignment of 64-bit signed values to the atoms that
/// satisfies every fact in `hyps`.
///
/// Sound and incomplete: `true` is a proof, `false` only means no proof was found.
pub fn prove(hyps: &[Fact], goal: &Fact) -> bool {
    prove_width(64, hyps, goal)
}

/// [`prove`] for integers of `bits` bits (`2..=64`), so that the procedure can be tested
/// exhaustively at small widths.
pub fn prove_width(bits: u32, hyps: &[Fact], goal: &Fact) -> bool {
    prove_width_counted(bits, hyps, goal).0
}

/// [`prove_width`], also giving the steps of work it took (at most [`MAX_STEPS`]), so
/// that tests check the bound on the work deterministically.
#[doc(hidden)]
pub fn prove_width_counted(bits: u32, hyps: &[Fact], goal: &Fact) -> (bool, u64) {
    if !(2..=64).contains(&bits) {
        return (false, 0);
    }
    let mut left = MAX_STEPS;
    // The exact encoding of wrapping can make the solver's own numbers too large; then
    // retry with wrapped subterms as plain unknowns.
    let mut attempt = |exact_wrap| {
        let mut s = Solver::new(bits, exact_wrap, left)?;
        let r = s.refute(hyps, goal);
        left = s.left;
        r
    };
    let proved = attempt(true).or_else(|| attempt(false)).unwrap_or(false);
    (proved, MAX_STEPS.saturating_sub(left))
}

/// [`prove_width`] with every possibly wrapping subterm a plain unknown: the weaker retry
/// it falls back to, exposed so that tests check its soundness on its own.
#[doc(hidden)]
pub fn prove_width_opaque(bits: u32, hyps: &[Fact], goal: &Fact) -> bool {
    (2..=64).contains(&bits)
        && Solver::new(bits, false, MAX_STEPS)
            .and_then(|mut s| s.refute(hyps, goal))
            .unwrap_or(false)
}

/// Steps of work one call of [`prove`] may take, over all its attempts: a step is a term
/// node translated, or a coefficient read while propagating bounds, tightening a
/// constraint or combining two. Beyond it the solver gives up (answers `false`).
pub const MAX_STEPS: u64 = 20_000_000;

/// Deepest term the translation descends into.
const MAX_DEPTH: usize = 128;
/// Term nodes translated per round.
const MAX_NODES: usize = 4096;
/// Distinct variables (atoms and opaque subterms).
const MAX_VARS: usize = 128;
/// Rounds of translation and bound propagation.
const ROUNDS: usize = 4;
/// Passes over the constraints in one propagation.
const PASSES: usize = 16;
/// Disjunctions (negated equalities and signs of dividends) that are split into cases;
/// further ones are dropped (a weakening).
const MAX_SPLITS: usize = 4;
/// Range checks by elimination (see `Solver::fit`) per attempt.
const MAX_FIT_QUERIES: usize = 32;
/// Pairs one range check by elimination may combine.
const FIT_WORK: usize = 4_000;
/// Steps all range checks by elimination may take, per attempt, out of `MAX_STEPS`:
/// when they are spent, sums whose range intervals do not settle are wrapped.
const FIT_STEPS: u64 = 1_000_000;
/// Constraints alive at once during elimination.
const MAX_CONSTRAINTS: usize = 512;
/// Pairs combined by elimination over all cases.
const MAX_WORK: usize = 200_000;

/// `sum coef * var + k`, with `terms` sorted by variable and free of zero coefficients.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Lin {
    terms: Vec<(usize, i128)>,
    k: i128,
}

impl Lin {
    fn constant(k: i128) -> Lin {
        Lin {
            terms: Vec::new(),
            k,
        }
    }

    fn var(v: usize) -> Lin {
        Lin {
            terms: vec![(v, 1)],
            k: 0,
        }
    }

    fn as_const(&self) -> Option<i128> {
        self.terms.is_empty().then_some(self.k)
    }

    /// `self + m * other`.
    fn add_scaled(&self, other: &Lin, m: i128) -> Option<Lin> {
        let (mut a, mut b) = (self.terms.iter().peekable(), other.terms.iter().peekable());
        let mut terms = Vec::new();
        loop {
            let (v, c) = match (a.peek().copied(), b.peek().copied()) {
                (Some(&(va, ca)), Some(&(vb, cb))) if va == vb => {
                    a.next();
                    b.next();
                    (va, ca.checked_add(cb.checked_mul(m)?)?)
                }
                (Some(&(va, ca)), Some(&(vb, _))) if va < vb => {
                    a.next();
                    (va, ca)
                }
                (Some(&(va, ca)), None) => {
                    a.next();
                    (va, ca)
                }
                (_, Some(&(vb, cb))) => {
                    b.next();
                    (vb, cb.checked_mul(m)?)
                }
                (None, None) => break,
            };
            if c != 0 {
                terms.push((v, c));
            }
        }
        Some(Lin {
            terms,
            k: self.k.checked_add(other.k.checked_mul(m)?)?,
        })
    }

    fn scale(&self, m: i128) -> Option<Lin> {
        Lin::constant(0).add_scaled(self, m)
    }

    fn plus(&self, k: i128) -> Option<Lin> {
        Some(Lin {
            terms: self.terms.clone(),
            k: self.k.checked_add(k)?,
        })
    }
}

/// What an opaque or atomic variable stands for.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Key {
    Atom(u32),
    /// The wrapped value of a linear form.
    Wrap(Lin),
    /// The wrapped product of two linear forms, the smaller first.
    Prod(Lin, Lin),
    /// The integer `q` with `Wrap(l) = l - 2^bits q`.
    Quot(Lin),
    /// The quotient of the value of a linear form by a literal `d`, `|d| >= 2`.
    Div(Lin, i128),
    /// The remainder of the value of a linear form by a literal `d`, `|d| >= 2`.
    Rem(Lin, i128),
    /// Division (`false`) or remainder (`true`) of two linear forms, the divisor not a
    /// non-zero literal: an unknown function of the two values.
    DivOpaque(bool, Lin, Lin),
    /// `floor(l / 2^c)`, for `1 <= c < bits`.
    High(Lin, u32),
    /// `l - 2^c floor(l / 2^c)`, the low `c` bits of the value of `l`.
    Low(Lin, u32),
    /// A bit operation on two linear forms (sorted when it is commutative). The count of a
    /// shift by a literal is reduced modulo the width.
    Bits(Bit, Lin, Lin),
}

/// The bit operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Bit {
    And,
    Or,
    Xor,
    Shl,
    ShrU,
    ShrS,
}

/// Two sets of `lin <= 0` constraints, one of which holds.
type Alt = [Vec<Lin>; 2];

/// Every fact as `lin <= 0` constraints and `lin != 0` disequalities, and the
/// disjunctions to split, in order of priority.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct System {
    le: Vec<Lin>,
    ne: Vec<Lin>,
    alts: Vec<Alt>,
}

struct Solver {
    bits: u32,
    /// `2^bits`, the modulus of wrapping.
    modulus: i128,
    min: i128,
    max: i128,
    vars: HashMap<Key, usize>,
    /// Bounds of each variable, valid for every assignment being refuted.
    bounds: Vec<(i128, i128)>,
    nodes: usize,
    /// Whether a wrapped linear form is tied to its exact value by a quotient.
    exact_wrap: bool,
    /// Definitions of wrapped variables and of quotients, as constraints, for the
    /// current round.
    defs: Vec<Lin>,
    /// The signs of dividends, as disjunctions, for the current round.
    splits: Vec<Alt>,
    /// The constraints of the previous round, all satisfied by any assignment refuted.
    prev: Option<Vec<Lin>>,
    fit_queries: usize,
    /// Steps of work left (see `MAX_STEPS`).
    left: u64,
    /// Steps left to range checks by elimination (see `FIT_STEPS`).
    fit_left: u64,
}

impl Solver {
    fn new(bits: u32, exact_wrap: bool, left: u64) -> Option<Solver> {
        let modulus = 1i128.checked_shl(bits)?;
        let min = modulus.checked_div(2)?.checked_neg()?;
        let max = min.checked_neg()?.checked_sub(1)?;
        let (vars, bounds, defs) = (HashMap::new(), Vec::new(), Vec::new());
        Some(Solver {
            bits,
            modulus,
            min,
            max,
            vars,
            bounds,
            nodes: 0,
            exact_wrap,
            defs,
            splits: Vec::new(),
            prev: None,
            fit_queries: 0,
            left,
            fit_left: FIT_STEPS,
        })
    }

    /// Spends `n` steps (at least one); `None` when the budget is exhausted.
    fn charge(&mut self, n: usize) -> Option<()> {
        charge(&mut self.left, n)
    }

    fn refute(&mut self, hyps: &[Fact], goal: &Fact) -> Option<bool> {
        let mut last: Option<System> = None;
        for _ in 0..ROUNDS {
            self.nodes = 0;
            let mut sys = System::default();
            // The goal comes first so that its disequality is always split.
            self.fact(goal, false, &mut sys)?;
            let goal_ne = sys.ne.len();
            for h in hyps {
                self.fact(h, true, &mut sys)?;
            }
            sys.le.append(&mut self.defs);
            // d != 0: either d + 1 <= 0 or -d + 1 <= 0.
            let ne = |d: &Lin| Some([vec![d.plus(1)?], vec![d.scale(-1)?.plus(1)?]]);
            for d in &sys.ne[..goal_ne] {
                sys.alts.push(ne(d)?);
            }
            sys.alts.append(&mut self.splits);
            for d in &sys.ne[goal_ne..] {
                sys.alts.push(ne(d)?);
            }
            if !self.propagate(&sys.le)? {
                return Some(true);
            }
            let stable = last.as_ref() == Some(&sys);
            self.prev = Some(sys.le.clone());
            last = Some(sys);
            if stable {
                break;
            }
        }
        let sys = last?;
        let mut base = sys.le.clone();
        let splits = &sys.alts[..sys.alts.len().min(MAX_SPLITS)];
        let alt_terms = splits.iter().flatten().flatten();
        base.extend(self.bound_constraints(sys.le.iter().chain(alt_terms))?);
        let mut work = 0;
        let size = base.iter().map(|c| c.terms.len()).fold(0usize, usize::saturating_add);
        for case in 0..1usize << splits.len() {
            self.charge(size)?;
            let mut cs = base.clone();
            for (i, alt) in splits.iter().enumerate() {
                cs.extend(alt[case >> i & 1].iter().cloned());
            }
            if !eliminate(cs, &mut work, MAX_WORK, &mut self.left)? {
                return Some(false);
            }
        }
        Some(true)
    }

    /// The bounds of every variable of `cs`, as constraints.
    fn bound_constraints<'a>(&self, cs: impl Iterator<Item = &'a Lin>) -> Option<Vec<Lin>> {
        let mut used: Vec<usize> = cs.flat_map(|c| c.terms.iter().map(|t| t.0)).collect();
        used.sort_unstable();
        used.dedup();
        let mut out = Vec::new();
        for v in used {
            let (lo, hi) = self.bounds[v];
            out.push(Lin {
                terms: vec![(v, -1)],
                k: lo,
            });
            out.push(Lin {
                terms: vec![(v, 1)],
                k: hi.checked_neg()?,
            });
        }
        Some(out)
    }

    /// Adds the constraints saying that `f` is true (`assumed`) or false (`!assumed`).
    fn fact(&mut self, f: &Fact, assumed: bool, out: &mut System) -> Option<()> {
        let lhs = self.term(&f.lhs, 0)?;
        let rhs = self.term(&f.rhs, 0)?;
        let d = lhs.add_scaled(&rhs, -1)?; // lhs - rhs
        let neg = d.scale(-1)?;
        match (f.rel, f.holds == assumed) {
            (Rel::Le, true) => out.le.push(d),             // d <= 0
            (Rel::Lt, true) => out.le.push(d.plus(1)?),    // d <= -1
            (Rel::Le, false) => out.le.push(neg.plus(1)?), // d >= 1
            (Rel::Lt, false) => out.le.push(neg),          // d >= 0
            (Rel::Eq, true) => out.le.extend([d, neg]),
            (Rel::Eq, false) => out.ne.push(d),
        }
        Some(())
    }

    /// A linear form equal to the wrapped value of `e`.
    fn term(&mut self, e: &Expr, depth: usize) -> Option<Lin> {
        self.nodes = self.nodes.saturating_add(1);
        if depth >= MAX_DEPTH || self.nodes > MAX_NODES {
            return None;
        }
        self.charge(1)?;
        let depth = depth.saturating_add(1);
        match e {
            Expr::Const(c) => Some(Lin::constant(self.wrap(i128::from(*c))?)),
            Expr::Atom(a) => Some(Lin::var(self.var(Key::Atom(*a), (self.min, self.max))?)),
            Expr::Add(a, b) => {
                let (a, b) = (self.term(a, depth)?, self.term(b, depth)?);
                self.fit(a.add_scaled(&b, 1)?)
            }
            Expr::Sub(a, b) => {
                let (a, b) = (self.term(a, depth)?, self.term(b, depth)?);
                self.fit(a.add_scaled(&b, -1)?)
            }
            Expr::Mul(a, b) => {
                let (a, b) = (self.term(a, depth)?, self.term(b, depth)?);
                match (a.as_const(), b.as_const()) {
                    (Some(c), _) => self.fit(b.scale(c)?),
                    (_, Some(c)) => self.fit(a.scale(c)?),
                    _ => {
                        let key = if a <= b {
                            Key::Prod(a, b)
                        } else {
                            Key::Prod(b, a)
                        };
                        Some(Lin::var(self.var(key, (self.min, self.max))?))
                    }
                }
            }
            Expr::Div(a, b) | Expr::Rem(a, b) => {
                let rem = matches!(e, Expr::Rem(..));
                let (a, b) = (self.term(a, depth)?, self.term(b, depth)?);
                match b.as_const() {
                    Some(d) if d != 0 => self.divide(a, d, rem),
                    _ => {
                        let key = Key::DivOpaque(rem, a, b);
                        Some(Lin::var(self.var(key, (self.min, self.max))?))
                    }
                }
            }
            Expr::And(a, b) => self.bit_term(Bit::And, a, b, depth),
            Expr::Or(a, b) => self.bit_term(Bit::Or, a, b, depth),
            Expr::Xor(a, b) => self.bit_term(Bit::Xor, a, b, depth),
            Expr::Shl(a, b) => self.bit_term(Bit::Shl, a, b, depth),
            Expr::ShrU(a, b) => self.bit_term(Bit::ShrU, a, b, depth),
            Expr::ShrS(a, b) => self.bit_term(Bit::ShrS, a, b, depth),
        }
    }

    /// A linear form equal to the value of a bit operation. See step 3 of the module
    /// documentation.
    fn bit_term(&mut self, op: Bit, a: &Expr, b: &Expr, depth: usize) -> Option<Lin> {
        let (a, b) = (self.term(a, depth)?, self.term(b, depth)?);
        match op {
            Bit::And | Bit::Or | Bit::Xor => {
                // A literal comes first, as it has no terms.
                let (a, b) = if a <= b { (a, b) } else { (b, a) };
                self.bitwise(op, a, b)
            }
            Bit::Shl | Bit::ShrU | Bit::ShrS => self.shift(op, a, b),
        }
    }

    /// `and`, `or` or `xor` of the values of two forms, `a <= b`.
    fn bitwise(&mut self, op: Bit, a: Lin, b: Lin) -> Option<Lin> {
        if let (Some(x), Some(y)) = (a.as_const(), b.as_const()) {
            // Sign extension to 128 bits commutes with these operations.
            return Some(Lin::constant(match op {
                Bit::And => x & y,
                Bit::Or => x | y,
                _ => x ^ y,
            }));
        }
        if a == b {
            return Some(if op == Bit::Xor { Lin::constant(0) } else { a });
        }
        match (op, a.as_const()) {
            (Bit::And, Some(0)) | (Bit::Or, Some(-1)) => return Some(a),
            (Bit::And, Some(-1)) | (Bit::Or | Bit::Xor, Some(0)) => return Some(b),
            (Bit::And, Some(m)) if m > 0 && m & m.checked_add(1)? == 0 => {
                // m = 2^c - 1
                return Some(self.split_bits(b, m.count_ones())?.1);
            }
            _ => {}
        }
        let key = Key::Bits(op, a.clone(), b.clone());
        let r = self.var(key.clone(), (self.min, self.max))?;
        if op == Bit::And {
            for x in [&a, &b] {
                if self.nonnegative(x)? {
                    let hi = self.range(x)?.1;
                    self.var(key.clone(), (0, hi))?;
                    self.defs.push(Lin::var(r).add_scaled(x, -1)?); // r <= x
                }
            }
            if let Some(m) = a.as_const().filter(|m| *m < 0) {
                // b + m + 1 <= r <= b
                let below = Lin::var(r).add_scaled(&b, -1)?;
                self.defs.push(below.scale(-1)?.plus(m.checked_add(1)?)?);
                self.defs.push(below);
            }
        } else {
            let ((a_lo, a_hi), (b_lo, b_hi)) = (self.range(&a)?, self.range(&b)?);
            if a_lo >= 0 && b_lo >= 0 {
                // The least 2^j - 1 not below either operand.
                let ones = u128::try_from(a_hi.max(b_hi)).ok()?.checked_add(1)?;
                let top = i128::try_from(ones.checked_next_power_of_two()?).ok()?;
                self.var(key, (0, top.checked_sub(1)?))?;
            }
        }
        Some(Lin::var(r))
    }

    /// `shl`, `shr_u` or `shr_s` of the value of `a` by that of `k`.
    fn shift(&mut self, op: Bit, a: Lin, k: Lin) -> Option<Lin> {
        let Some(k) = k.as_const() else {
            let key = Key::Bits(op, a.clone(), k);
            let r = self.var(key.clone(), (self.min, self.max))?;
            if op != Bit::Shl && self.nonnegative(&a)? {
                let hi = self.range(&a)?.1;
                self.var(key, (0, hi))?;
                self.defs.push(Lin::var(r).add_scaled(&a, -1)?); // r <= a
            }
            return Some(Lin::var(r));
        };
        let c = u32::try_from(k.checked_rem_euclid(i128::from(self.bits))?).ok()?;
        if c == 0 {
            return Some(a);
        }
        match op {
            // By the literal that denotes 2^c, as in a product: `min` when c = bits - 1.
            Bit::Shl => self.fit(a.scale(self.wrap(1i128.checked_shl(c)?)?)?),
            Bit::ShrU if !self.nonnegative(&a)? => {
                let top = 1i128.checked_shl(self.bits.checked_sub(c)?)?;
                if let Some(x) = a.as_const() {
                    // The representation read as an unsigned number, shifted.
                    let v = x.checked_rem_euclid(self.modulus)?.checked_shr(c)?;
                    return Some(Lin::constant(v));
                }
                let key = Key::Bits(op, a, Lin::constant(i128::from(c)));
                Some(Lin::var(self.var(key, (0, top.checked_sub(1)?))?))
            }
            _ => Some(self.split_bits(a, c)?.0),
        }
    }

    /// `floor(a / 2^c)` and `a - 2^c floor(a / 2^c)`: the value of `a` without its low `c`
    /// bits, and those bits, for `1 <= c < bits`.
    fn split_bits(&mut self, a: Lin, c: u32) -> Option<(Lin, Lin)> {
        let d = 1i128.checked_shl(c)?;
        if let Some(x) = a.as_const() {
            let (q, r) = (x.checked_div_euclid(d)?, x.checked_rem_euclid(d)?);
            return Some((Lin::constant(q), Lin::constant(r)));
        }
        let (lo, hi) = self.range(&a)?;
        let q = self.var(Key::High(a.clone(), c), (div_floor(lo, d)?, div_floor(hi, d)?))?;
        let mut r_hi = d.checked_sub(1)?;
        if lo >= 0 {
            r_hi = r_hi.min(hi);
        }
        let r = self.var(Key::Low(a.clone(), c), (0, r_hi))?;
        // a - 2^c q - r = 0, as two inequalities.
        let def = a.add_scaled(&Lin::var(q), d.checked_neg()?)?.add_scaled(&Lin::var(r), -1)?;
        self.defs.push(def.scale(-1)?);
        self.defs.push(def);
        Some((Lin::var(q), Lin::var(r)))
    }

    /// Whether the value of `a` is shown to be at least 0: by its bounds, or, for a form in
    /// two or more variables, by elimination refuting `a <= -1` (see `implied`).
    fn nonnegative(&mut self, a: &Lin) -> Option<bool> {
        let (lo, hi) = self.range(a)?;
        if lo >= 0 || hi < 0 || a.terms.len() < 2 {
            return Some(lo >= 0);
        }
        self.implied(&[a.plus(1)?])
    }

    /// The quotient (or, if `rem`, the remainder) of the value of `a` by the literal `d`,
    /// truncating toward zero (`MIN / -1` wraps to `MIN`). See step 3 of the module
    /// documentation.
    fn divide(&mut self, a: Lin, d: i128, rem: bool) -> Option<Lin> {
        if let Some(c) = a.as_const() {
            // In i128 neither operation overflows; the quotient wraps as `i64.div` does.
            let v = if rem {
                c.checked_rem(d)?
            } else {
                c.checked_div(d)?
            };
            return Some(Lin::constant(self.wrap(v)?));
        }
        match (d, rem) {
            (1 | -1, true) => return Some(Lin::constant(0)),
            (1, false) => return Some(a),
            (-1, false) => return self.fit(a.scale(-1)?),
            _ => {}
        }
        let (lo, hi) = self.range(&a)?;
        let m = d.checked_abs()?.checked_sub(1)?; // |r| <= m
        // Truncated division is monotone: increasing in the dividend for d > 0,
        // decreasing for d < 0.
        let (x, y) = (lo.checked_div(d)?, hi.checked_div(d)?);
        let q = self.var(Key::Div(a.clone(), d), (x.min(y), x.max(y)))?;
        // The remainder has the sign of the dividend and is no larger in magnitude.
        let r_lo = m.checked_neg()?.max(lo.min(0));
        let r_hi = m.min(hi.max(0));
        let r = self.var(Key::Rem(a.clone(), d), (r_lo, r_hi))?;
        // a - d q - r = 0, as two inequalities.
        let def = a
            .add_scaled(&Lin::var(q), d.checked_neg()?)?
            .add_scaled(&Lin::var(r), -1)?;
        self.defs.push(def.scale(-1)?);
        self.defs.push(def);
        if lo < 0 && hi > 0 {
            // (a >= 0 and r >= 0) or (a <= -1 and r <= 0). When elimination shows one
            // sign of `a` (it refutes `a <= -1`, or `a >= 1`), its case holds outright:
            // a constraint every later round can use, not a split.
            let (ra, rv) = (a.scale(-1)?, Lin::var(r));
            if self.implied(std::slice::from_ref(&a.plus(1)?))? {
                self.defs.push(rv.scale(-1)?);
            } else if self.implied(std::slice::from_ref(&ra.plus(1)?))? {
                self.defs.push(rv);
            } else {
                self.splits.push([vec![ra, rv.scale(-1)?], vec![a.plus(1)?, rv]]);
            }
        }
        Some(Lin::var(if rem { r } else { q }))
    }

    /// The wrapped value of `exact`: itself when it provably stays in range, otherwise an
    /// opaque variable.
    fn fit(&mut self, exact: Lin) -> Option<Lin> {
        if let Some(c) = exact.as_const() {
            return Some(Lin::constant(self.wrap(c)?));
        }
        let (lo, hi) = self.range(&exact)?;
        if self.min <= lo && hi <= self.max {
            return Some(exact);
        }
        // A form in one variable gains little: propagation already bounds that variable.
        if exact.terms.len() > 1 && self.in_range_by_elimination(&exact, lo, hi)? {
            // The range itself is now a fact the intervals do not know: record it.
            self.defs.push(exact.plus(self.max.checked_neg()?)?); // exact <= max
            self.defs.push(exact.scale(-1)?.plus(self.min)?); // exact >= min
            return Some(exact);
        }
        let u = self.var(Key::Wrap(exact.clone()), (self.min, self.max))?;
        if self.exact_wrap {
            // u = exact - m q for the integer q that brings `exact` into range.
            let m = self.modulus;
            let q_lo = div_ceil(lo.checked_sub(self.max)?, m)?;
            let q_hi = div_floor(hi.checked_sub(self.min)?, m)?;
            let q = self.var(Key::Quot(exact.clone()), (q_lo, q_hi))?;
            let def = Lin::var(u)
                .add_scaled(&exact, -1)?
                .add_scaled(&Lin::var(q), m)?;
            self.defs.push(def.scale(-1)?);
            self.defs.push(def);
        }
        Some(Lin::var(u))
    }

    /// Whether elimination shows that `l`, whose range by intervals is `lo..=hi`, stays
    /// within the width: it refutes `l >= max + 1` (if `hi > max`) and `l <= min - 1`
    /// (if `lo < min`). See `implied`.
    fn in_range_by_elimination(&mut self, l: &Lin, lo: i128, hi: i128) -> Option<bool> {
        let mut queries = Vec::new();
        if hi > self.max {
            // max + 1 - l <= 0
            queries.push(l.scale(-1)?.plus(self.max.checked_add(1)?)?);
        }
        if lo < self.min {
            // l - (min - 1) <= 0
            queries.push(l.plus(1i128.checked_sub(self.min)?)?);
        }
        self.implied(&queries)
    }

    /// Whether elimination refutes each of the constraints `qs` (`q <= 0`) together with
    /// the previous round's constraints and the current bounds, all of which hold under
    /// any assignment being refuted: then that assignment satisfies `q >= 1` for each.
    /// `Some(false)` when it does not, or gives up within its own work limits (`None`
    /// only when the whole budget is spent).
    fn implied(&mut self, qs: &[Lin]) -> Option<bool> {
        if self.fit_queries >= MAX_FIT_QUERIES || self.fit_left == 0 {
            return Some(false);
        }
        let Some(prev) = self.prev.clone() else {
            return Some(false);
        };
        self.fit_queries = self.fit_queries.saturating_add(1);
        let mut base = prev;
        base.extend(self.bound_constraints(base.iter().chain(qs))?);
        let size = base.iter().map(|c| c.terms.len()).fold(0usize, usize::saturating_add);
        for q in qs {
            // Draw on the smaller of the two budgets, then charge both.
            let start = self.left.min(self.fit_left);
            let mut left = start;
            let refuted = charge(&mut left, size).and_then(|()| {
                let mut cs = base.clone();
                cs.push(q.clone());
                eliminate(cs, &mut 0, FIT_WORK, &mut left)
            });
            let spent = start.saturating_sub(left);
            self.left = self.left.saturating_sub(spent);
            self.fit_left = self.fit_left.saturating_sub(spent);
            if self.left == 0 {
                return None;
            }
            if refuted != Some(true) {
                // Giving up on the query is not giving up on the proof.
                return Some(false);
            }
        }
        Some(true)
    }

    fn wrap(&self, x: i128) -> Option<i128> {
        x.checked_sub(self.min)?
            .checked_rem_euclid(self.modulus)?
            .checked_add(self.min)
    }

    /// The variable for `key`, whose value lies within `(lo, hi)`.
    fn var(&mut self, key: Key, (lo, hi): (i128, i128)) -> Option<usize> {
        if let Some(&v) = self.vars.get(&key) {
            let b = &mut self.bounds[v];
            *b = (b.0.max(lo), b.1.min(hi));
            return Some(v);
        }
        if self.bounds.len() >= MAX_VARS {
            return None;
        }
        let v = self.bounds.len();
        self.bounds.push((lo, hi));
        self.vars.insert(key, v);
        Some(v)
    }

    /// The smallest and largest value of `l` within the bounds.
    fn range(&self, l: &Lin) -> Option<(i128, i128)> {
        let (mut lo, mut hi) = (l.k, l.k);
        for &(v, a) in &l.terms {
            let (vlo, vhi) = self.bounds[v];
            let (x, y) = (a.checked_mul(vlo)?, a.checked_mul(vhi)?);
            lo = lo.checked_add(x.min(y))?;
            hi = hi.checked_add(x.max(y))?;
        }
        Some((lo, hi))
    }

    /// Tightens the bounds with consequences of `le`; `false` when that is contradictory.
    fn propagate(&mut self, le: &[Lin]) -> Option<bool> {
        for _ in 0..PASSES {
            let mut changed = false;
            for c in le {
                self.charge(c.terms.len())?;
                // With `low` the least value of `c`, `a x <= a x - low` for each term `a x`.
                let low = self.range(c)?.0;
                if low > 0 {
                    return Some(false);
                }
                for &(v, a) in &c.terms {
                    let (vlo, vhi) = self.bounds[v];
                    let least = a.checked_mul(if a > 0 { vlo } else { vhi })?;
                    let rhs = least.checked_sub(low)?;
                    let b = &mut self.bounds[v];
                    if a > 0 {
                        let hi = div_floor(rhs, a)?;
                        if hi < b.1 {
                            (b.1, changed) = (hi, true);
                        }
                    } else {
                        let lo = div_ceil(rhs, a)?;
                        if lo > b.0 {
                            (b.0, changed) = (lo, true);
                        }
                    }
                    if b.0 > b.1 {
                        return Some(false);
                    }
                }
            }
            if !changed {
                break;
            }
        }
        Some(true)
    }
}

/// Spends `n` steps (at least one) of `left`; `None` when they are exhausted.
fn charge(left: &mut u64, n: usize) -> Option<()> {
    let n = u64::try_from(n).ok()?.max(1);
    match left.checked_sub(n) {
        Some(l) => {
            *left = l;
            Some(())
        }
        None => {
            *left = 0;
            None
        }
    }
}

/// Fourier-Motzkin elimination with integer tightening on constraints `lin <= 0`.
/// `Some(true)` means there is no integer solution. Gives up (`None`) when `work`, the
/// pairs combined, exceeds `limit`, or the steps `left` run out.
fn eliminate(mut cs: Vec<Lin>, work: &mut usize, limit: usize, left: &mut u64) -> Option<bool> {
    loop {
        // Tighten each constraint and keep the strongest per left-hand side.
        let mut tight: BTreeMap<Vec<(usize, i128)>, i128> = BTreeMap::new();
        for c in cs {
            charge(left, c.terms.len())?;
            if c.terms.is_empty() {
                if c.k > 0 {
                    return Some(true);
                }
                continue;
            }
            let g = c
                .terms
                .iter()
                .fold(0u128, |g, t| gcd(g, t.1.unsigned_abs()));
            let g = i128::try_from(g).ok()?;
            let terms = c
                .terms
                .iter()
                .map(|&(v, a)| Some((v, a.checked_div(g)?)))
                .collect::<Option<_>>()?;
            let k = div_ceil(c.k, g)?;
            let e = tight.entry(terms).or_insert(k);
            *e = (*e).max(k);
        }
        if tight.len() > MAX_CONSTRAINTS {
            return None;
        }
        // Choosing the variable and looking for a pivot read every coefficient twice.
        let size = tight.keys().map(Vec::len).fold(0usize, usize::saturating_add);
        charge(left, size.saturating_mul(2))?;
        // Eliminate the variable that produces the fewest combinations.
        let mut signs: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
        for t in tight.keys().flatten() {
            let e = signs.entry(t.0).or_default();
            if t.1 > 0 {
                e.0 = e.0.saturating_add(1);
            } else {
                e.1 = e.1.saturating_add(1);
            }
        }
        let Some((&x, _)) = signs.iter().min_by_key(|(_, &(p, n))| p.saturating_mul(n)) else {
            return Some(false);
        };
        // Better: a variable with coefficient 1 in an equality `t + k = 0`. Combining only
        // with the equality's two halves substitutes it away, exactly and without blow-up.
        let pivot = tight.iter().find_map(|(t, &k)| {
            let flipped: Vec<_> = t
                .iter()
                .map(|&(v, a)| Some((v, a.checked_neg()?)))
                .collect::<Option<_>>()?;
            let unit = t.iter().find(|u| u.1 == 1)?.0;
            (tight.get(&flipped) == Some(&k.checked_neg()?)).then(|| (unit, t.clone(), flipped))
        });
        let x = pivot.as_ref().map_or(x, |e| e.0);
        let (mut pos, mut neg, mut rest) = (Vec::new(), Vec::new(), Vec::new());
        for (terms, k) in tight {
            let a = terms.iter().find(|t| t.0 == x).map_or(0, |t| t.1);
            let c = Lin { terms, k };
            match a.signum() {
                1 => pos.push((a, c)),
                -1 => neg.push((a, c)),
                _ => rest.push(c),
            }
        }
        let pairs: Vec<_> = match &pivot {
            Some((_, t, f)) => {
                let pos_half = pos.iter().find(|c| c.1.terms == *t)?;
                let neg_half = neg.iter().find(|c| c.1.terms == *f)?;
                let with_neg = pos.iter().map(|p| (p, neg_half));
                with_neg.chain(neg.iter().map(|q| (pos_half, q))).collect()
            }
            None => pos
                .iter()
                .flat_map(|p| neg.iter().map(move |q| (p, q)))
                .collect(),
        };
        *work = work.saturating_add(pairs.len());
        if *work > limit {
            return None;
        }
        for ((a, p), (b, q)) in pairs {
            charge(left, p.terms.len().saturating_add(q.terms.len()))?;
            // (-b) p + a q, divided by gcd(a, b), has no x and positive multipliers.
            let g = i128::try_from(gcd(a.unsigned_abs(), b.unsigned_abs())).ok()?;
            rest.push(
                p.scale(b.checked_neg()?.checked_div(g)?)?
                    .add_scaled(q, a.checked_div(g)?)?,
            );
        }
        cs = rest;
    }
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while let Some(r) = a.checked_rem(b) {
        (a, b) = (b, r);
    }
    a
}

fn div_floor(a: i128, b: i128) -> Option<i128> {
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r != 0 && (r < 0) != (b < 0) {
        q.checked_sub(1)
    } else {
        Some(q)
    }
}

fn div_ceil(a: i128, b: i128) -> Option<i128> {
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r != 0 && (r < 0) == (b < 0) {
        q.checked_add(1)
    } else {
        Some(q)
    }
}
