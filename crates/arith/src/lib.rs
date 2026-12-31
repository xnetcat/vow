//! The arithmetic solver behind `auto` and `decreases` (LANGUAGE.md 8.1). When [`prove`] answers `true` the kernel accepts a proof. The second
//! checker takes a [`certificate`], and believes only what it follows there itself. The solver notes where each fact comes from while it works
//! (`trace.rs`), and `write.rs` makes the certificate from these notes.
//!
//! Terms denote signed integers of a fixed bit width with wrapping arithmetic, exactly as
//! the builtins `i64.add`, `i64.sub`, `i64.mul`, `i64.div` and `i64.rem` compute, and the bit
//! operations `i64.and`, `i64.or`, `i64.xor`, `i64.shl`, `i64.shr_u` and `i64.shr_s` on
//! their two's complement representation (LANGUAGE.md 5.2). Atoms are unknown values, flags
//! unknown values that are 0 or 1.
//!
//! # Procedure and why it is sound
//!
//! The solver refutes `hyps and not goal`. Fix any assignment `s` of in-range values to
//! the atoms that satisfies the hypotheses and falsifies the goal; the procedure answers
//! `true` only after deriving a contradiction from facts that `s` satisfies. Leaving a fact
//! out only makes that harder, so whatever is too large or not understood is left out.
//!
//! Before that it tries a few numbers (`example.rs`). If the hypotheses hold for them and the goal does not, the answer is no.
//!
//! 0. **Equations with products** (`ring.rs`). A goal `a == b` in which terms are multiplied holds when the polynomial `a - b` is a
//!    sum of multiples of the polynomials `x - y` of the hypotheses `x == y`, modulo `2^bits`. This is looked at first, on its own.
//! 1. **Conditions** (`form.rs`). A fact about `if c { x } else { y }` is
//!    `c and x.. or not c and y..`. It is written out when one side becomes true or false by
//!    that, as in `(if a { b } else { 0 }) == 1`, which is `a && b`, or when only truth
//!    values are compared. Any other `if` stays a term: a variable `u` between the bounds of
//!    its two values, with the disjunction `(c and u = x) or (not c and u = y)`, which is
//!    split as in step 10. When that is not enough, the solver refutes the problem once with
//!    `c` assumed, where the `if` is `x`, and once with `not c`, where it is `y`: what is
//!    computed from `u` is then read again. `s` satisfies one of the two problems. At most
//!    `MAX_CONDITIONS` conditions are split like this one inside the other.
//! 2. **Variables.** Terms become linear forms `sum a_i v_i + k` over the integers, whose
//!    variables are atoms, products, quotients and the like. Under `s` each variable has a
//!    value that its key determines (`Key`: the operation and the forms or residues of the
//!    operands), so that using one variable for equal keys is sound, and every form for a
//!    term evaluates to the term's (wrapped) value. A variable carries bounds that hold
//!    under `s`: those of the width for an atom, and what the steps below say.
//! 3. **Residues.** Each variable also has a polynomial over variables that it is congruent
//!    to modulo `2^bits`: itself, or for a product, a wrapped sum or a remainder what it was
//!    made of. Sums and products of congruent numbers are congruent, so each form has such a
//!    polynomial, in a normal form (sorted monomials, coefficients modulo `2^bits`). Two
//!    values of the width are equal exactly when they are congruent, therefore:
//!    - an equality whose sides have the same residue holds, and one whose sides differ by a
//!      constant that is not a multiple of a power of two dividing all else is false. This
//!      proves `g * (a + b) == g * a + g * b` and every rearrangement of sums and products,
//!      whether or not they wrap;
//!    - a wrapped value is named by its residue, and a form that is known to be in range is
//!      the value of every other term with its residue;
//!    - an equation `c v + rest = 0` with `c` odd says `v = -c^-1 rest` modulo `2^bits`
//!      (an odd number has an inverse), and is used to replace `v` in all residues.
//! 4. **Wrapping.** The exact value `l` of a sum or product is kept as the form of the term
//!    when it is in range: by the bounds of its variables, or because step 9 refutes each of
//!    `l >= max + 1` and `l <= min - 1` together with the constraints of the previous round
//!    and the bounds. `s` satisfies all of those, so it satisfies neither, and wrapping does
//!    not change `l`; `min <= l <= max` is then a constraint. Otherwise the term
//!    is a variable `u` in the bounds of the width, tied to `l` by `u = l - 2^bits q` for a
//!    variable `q` between the numbers that can bring `l` into range; under `s`,
//!    `q = (l - wrap(l)) / 2^bits` is one. (Without that constraint `u` is merely unknown: a
//!    weakening, used as a retry when it makes the solver's own numbers too large.)
//!    A fact that the result of `a + b`, `a - b` or `a b` **fits** is `min <= l <= max` for the exact
//!    `l` of the forms of `a` and `b`, which have the values of these terms under `s`; that it does
//!    not is `l >= max + 1 or l <= min - 1`, a disjunction as in step 10. A product that is too large
//!    to be multiplied out says nothing.
//! 5. **Products.** `x y` for two variables is a variable for the exact product over the
//!    integers, with the least and greatest product of their bounds as its bounds (a square is
//!    not negative). What is known of the factors is multiplied:
//!    - from `f >= 0` and `g >= 0` follows `f g >= 0`, for bounds and constraints `f` on `x`
//!      and `g` on `y`. With `h - 1 - r >= 0` and `w >= 0` that is `r w <= h w - w`, and so
//!      `r w + c < h w` when `c < w`;
//!    - from `e = 0` follows `e x = 0`.
//!
//!    Such a constraint is used only when all its products are variables already. When `x y`
//!    may leave the range and a constraint compares `x` with `z`, a variable for `z y` is
//!    made, since it may be known to be in range. Nothing here assumes that a product does
//!    not wrap: step 4 has to show it.
//! 6. **Division and remainder**, truncating toward zero, of a dividend `a`:
//!    - of two literals: the value, computed exactly;
//!    - by 1: `a` and 0; by -1: the wrapped value of `-a` (`MIN / -1` is `MIN`) and 0;
//!    - by a literal `d` with `|d| >= 2`, or a divisor `d` that is shown to be at least 1:
//!      variables `q` and `r` with `a = d q + r`. Under `s` these are the true quotient and
//!      remainder: the equation holds over the integers and nothing in it wraps
//!      (`|q| <= |a|` and `|d q| <= |a|`). `q` is monotone in `a`, and closer to zero the
//!      larger `d > 0` is, so its extremes are at the corners of the bounds. `r` has the
//!      sign of `a` and `|r| <= |d| - 1`. The sign is the disjunction
//!      `(a >= 0 and r >= 0) or (a <= -1 and r <= 0)`, split as in step 10 unless it is
//!      known; for a divisor that is not a literal its sides also say `|r| <= |a|`,
//!      `|q| <= |a|` and the sign of `q`, which do not follow linearly;
//!    - `a` with `0 <= a < d` has the quotient 0 and the remainder `a`, and `a = d x + y`
//!      with `x >= 0` and `0 <= y < d` has `x` and `y`: quotient and remainder are unique;
//!    - by anything else, also 0: a variable for the operation and both forms, of which the
//!      value is a function (division by zero has some value fixed by the dividend).
//! 7. **Bits.** A value is `sum bit_i 2^i` with the sign bit weighted `-2^(bits-1)`. A shift
//!    by a literal `k` is by `c = k mod bits` (at 64 bits, the low six bits of `k`):
//!    - literals are computed exactly; `c = 0` changes nothing; `shl(a, k)` is the wrapped
//!      product by `2^c`;
//!    - `high = floor(a / 2^c)` and `low = a - 2^c high` for `1 <= c < bits`: variables with
//!      `a = 2^c high + low`, `0 <= low <= 2^c - 1` and `high` between the floors of the
//!      bounds of `a`. `low` is determined by the residue of `a` modulo `2^c`: any form
//!      congruent to `a` modulo `2^c` that is known to be in `0 .. 2^c` is `low`;
//!    - `shr_s(a, k)` is `high`. `shr_u(a, k)` is `high` for `a >= 0`, and otherwise
//!      `high + 2^(bits - c) t` where `t` is 1 for a negative `a` and 0 else: the bits shifted
//!      in are zeros instead of ones;
//!    - `and(a, m)` for a literal `m > 0` whose bits are a few runs is the sum of the runs,
//!      each a `low` of a `high` times a power of two; for `m < 0` it is
//!      `a - and(a, -m - 1)`, since the bits kept and those cleared add up to `a`;
//!    - `and(m, and(k, x))` for literals `m` and `k` equals `and(m & k, x)`: a bit is in both when
//!      `m`, `k` and `x` have it;
//!    - `and(a, b)` otherwise is 0 when `a` is a multiple of `2^k` and `0 <= b < 2^k`, and else
//!      a variable `r` with `0 <= r <= a` when `a >= 0` (its bits are among those of `a`), and
//!      the same for `b`;
//!    - `or(a, b) = a + b - and(a, b)` and `xor(a, b) = a + b - 2 and(a, b)`, bit by bit
//!      and with the same weights, so over the integers. When `a` and `b` are in
//!      `0 .. 2^j`, so is the result. Equal operands of a nested `xor` cancel;
//!    - a shift by anything else is a variable for the operation and both forms; a right
//!      shift of `a >= 0` lies between 0 and `a`.
//! 8. **Rounds.** Bounds are tightened by propagating the constraints, each new bound being a
//!    consequence of constraints and bounds that `s` satisfies. Better bounds show more terms
//!    to be in range, so translation and propagation alternate for a few rounds, the first
//!    with the plain comparisons only. What the rounds say is **collected**: a later one may
//!    read a term in a simpler form, because an earlier constraint allows it, and then it no
//!    longer says that constraint. `s` satisfies what each round says, so it satisfies all of
//!    it. The same holds for what the queries of step 4 found, and for this: the variables of
//!    two applications of one operation, whose operands are equal by the equations of a
//!    round, are equal.
//! 9. **Linear constraints** (`linear.rs`, `simplex.rs`). An equality `v + rest = 0` replaces
//!    `v`. A constraint `sum a_i x_i + k <= 0` with the greatest common divisor `g` of the
//!    `a_i` becomes `sum (a_i / g) x_i + ceil(k / g) <= 0`, which every integer solution
//!    satisfies; an equality whose `k` is not a multiple of `g` has none. A sum of constraints
//!    `l_i <= 0` with multipliers `m_i > 0` is a consequence of them. When it is `k <= 0` with
//!    a number `k > 0`, they have no solution. The simplex method finds the multipliers, or a
//!    solution over the rational numbers, which is a hint for step 10 and nothing more. How it
//!    does so need not be trusted: `simplex::adds_up` computes the sum again from the
//!    constraints as they were added, and only its answer counts.
//! 10. **Cases** (`solver/search.rs`). A negated equality `d != 0` is `d <= -1` or `d >= 1`; a
//!     division's sign, an "or" and an `if` of step 1 are disjunctions too; and `l <= n` or
//!     `l >= n + 1` holds for every form `l` and integer `n`, as the forms are integers under
//!     `s`. `s` satisfies one alternative of each, so refuting all of them refutes `s`. What to
//!     split is read off the solution of step 9: a disjunction that it does not satisfy, or a
//!     form that is not an integer in it. So facts that do not matter are not split.
//!
//!     Splits are made one inside the other, at most `MAX_SPLITS`; the choice of an
//!     alternative is a **decision**, with a number. Constraints, bounds and disjunctions carry
//!     the set of the decisions that they were derived from, and what is derived from several
//!     carries the union. The invariant is that whatever carries the set `D` holds for `s` if
//!     `s` satisfies the alternatives decided in `D`; so a contradiction that carries `D` says
//!     that `s` does not satisfy all of these. Let the contradictions of the alternatives of a
//!     split `A or B`, itself carrying `E`, have the sets `D1` and `D2`. If `D1` does not have
//!     the decision for `A`, it is a contradiction without it, and `B` need not be looked at.
//!     Otherwise, if `s` satisfied everything in `E`, in `D1` without `A` and in `D2` without
//!     `B`, it would satisfy `A` or `B`, and so all of `D1` or all of `D2`: that union is
//!     the set of the whole split. A contradiction with the empty set is one for `s`.
//!     Bounds and constraints that were added after a decision are taken back with it.
//!
//! All arithmetic of the solver itself is checked `i128`, except residues, which are meant to
//! wrap; an overflow leaves out what overflowed, and exceeding a limit on size makes the
//! solver answer `false`. Its work is counted in deterministic steps ([`MAX_STEPS`]), so its
//! running time is bounded independently of the machine. A question that was asked before is answered from memory (`asked.rs`).

#![deny(clippy::arithmetic_side_effects)]

mod asked;
mod example;
mod explain;
mod form;
mod linear;
mod num;
mod ring;
mod simplex;
mod solver;
mod trace;
mod write;

pub use asked::{certificates, questions};
pub use explain::{explain, Explanation, Unknown};
use form::Problem;
use solver::Solver;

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
    /// An unknown truth value as a number: 1 for true and 0 for false. Its number has nothing
    /// to do with those of [`Expr::Atom`].
    Flag(u32),
    /// The first value when the fact holds and the second otherwise.
    If(Box<Fact>, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rel {
    /// The two values are equal.
    Eq,
    /// Signed less than.
    Lt,
    /// Signed less than or equal.
    Le,
    /// The exact result of this operation on the two values is in the range of the width, so that
    /// wrapping does not change it (`i64.add_fits` and its like).
    Fits(Exact),
}

/// The operations whose exact result may leave the width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Exact {
    Add,
    Sub,
    Mul,
}

impl Exact {
    /// The result over the integers. That of two numbers of 64 bits always fits.
    pub fn of(self, a: i64, b: i64) -> i128 {
        let (a, b) = (i128::from(a), i128::from(b));
        match self {
            Exact::Add => a.saturating_add(b),
            Exact::Sub => a.saturating_sub(b),
            Exact::Mul => a.saturating_mul(b),
        }
    }

    /// Whether it is a number of `bits` bits.
    pub fn fits(self, a: i64, b: i64, bits: u32) -> bool {
        let half = 1i128.checked_shl(bits.saturating_sub(1)).unwrap_or(0);
        let r = self.of(a, b);
        half.checked_neg().is_some_and(|min| min <= r) && r < half
    }

    /// The operation as a term, which wraps.
    pub fn wrapping(self, a: Expr, b: Expr) -> Expr {
        let (a, b) = (Box::new(a), Box::new(b));
        match self {
            Exact::Add => Expr::Add(a, b),
            Exact::Sub => Expr::Sub(a, b),
            Exact::Mul => Expr::Mul(a, b),
        }
    }
}

/// `lhs rel rhs` when `holds`, and its negation otherwise. For [`Rel::Fits`] the two sides are the operands.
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
    prove_within(hyps, goal, MAX_STEPS).0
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
    counted(bits, hyps, goal, MAX_STEPS)
}

/// [`prove`] in at most `steps` steps of work, and the steps it took. When it took all of
/// them, it gave up. A question that was asked before has its answer from then (`asked.rs`), with the same steps.
pub fn prove_within(hyps: &[Fact], goal: &Fact, steps: u64) -> (bool, u64) {
    asked::answer(hyps, goal, steps.min(MAX_STEPS))
}

/// [`prove_within`] from some hypotheses, for the same question with the unknowns numbered from 0 in the order in which they stand in the goal
/// and the hypotheses, and the truth values too. It has the same answer, and questions that differ only in what else there was are one, which
/// is remembered.
pub fn prove_from(hyps: &[&Fact], goal: &Fact, steps: u64) -> (bool, u64) {
    asked::answer_from(hyps, goal, steps.min(MAX_STEPS))
}

/// A certificate for what [`prove`] proves: every step of the proof, for a reader that does not search. `None` when there is no proof, or
/// one with a step that cannot be told. What the bytes say is described in `crates/recheck/src/certificate.rs`, whose reader follows them.
pub fn certificate(hyps: &[Fact], goal: &Fact) -> Option<Vec<u8>> {
    asked::certificate(hyps, goal)
}

/// [`certificate`] for integers of `bits` bits.
pub fn certificate_width(bits: u32, hyps: &[Fact], goal: &Fact) -> Option<Vec<u8>> {
    let mut told = Told::new(true, usize::MAX);
    if worked_out(bits, hyps, goal, MAX_STEPS, Some(&mut told)).0 {
        told.written()
    } else {
        None
    }
}

fn counted(bits: u32, hyps: &[Fact], goal: &Fact, steps: u64) -> (bool, u64) {
    worked_out(bits, hyps, goal, steps, None)
}

/// With what [`certificate`] says: only the goal, one case and the other, or steps.
const GOAL: u8 = 1;
const CASE: u8 = 2;
const STEPS: u8 = 3;

/// The certificate of a proof while it is found. Many are never asked for, so the steps are kept as the solver found them until then.
#[derive(Default)]
struct Told {
    bytes: Vec<u8>,
    later: Vec<Steps>,
    /// Whether a proof that cannot be told does not count. Else the answer is what it is without a certificate.
    only: bool,
    /// The nodes that the trace of a part of the proof may have, and whether one had more. Then nothing here says anything.
    most: usize,
    lost: bool,
}

/// Steps that are not written yet.
struct Steps {
    /// Where in the bytes they belong.
    at: usize,
    bits: u32,
    trace: trace::Trace,
    given: Vec<(usize, form::Form)>,
    end: trace::Id,
}

impl Told {
    fn new(only: bool, most: usize) -> Told {
        Told { only, most, ..Told::default() }
    }

    /// Adds the steps to the contradiction `end`, and gives whether the proof counts.
    fn steps(&mut self, bits: u32, trace: &mut trace::Trace, given: Vec<(usize, form::Form)>, end: trace::Id) -> bool {
        if self.lost || trace.lost {
            *self = Told { lost: true, ..Told::default() };
            return true;
        }
        let before = self.bytes.len();
        self.bytes.push(STEPS);
        if self.only {
            let told = write::steps(bits, trace, &given, end, &mut self.bytes).is_some();
            if !told {
                self.bytes.truncate(before);
            }
            return told;
        }
        self.later.push(Steps { at: self.bytes.len(), bits, trace: trace.taken(end), given, end });
        true
    }

    /// The bytes, unless there is a step that cannot be told.
    fn written(self) -> Option<Vec<u8>> {
        if self.later.is_empty() {
            return Some(self.bytes);
        }
        let (mut out, mut from) = (Vec::with_capacity(256), 0);
        for s in &self.later {
            out.extend_from_slice(self.bytes.get(from..s.at)?);
            write::steps(s.bits, &s.trace, &s.given, s.end, &mut out)?;
            from = s.at;
        }
        out.extend_from_slice(self.bytes.get(from..)?);
        Some(out)
    }

    /// About how many bytes of memory it takes.
    fn size(&self) -> usize {
        self.later.iter().fold(self.bytes.capacity(), |n, s| n.saturating_add(s.trace.size()))
    }
}

/// Where the certificate goes, if one is asked for.
type Out<'a> = Option<&'a mut Told>;

/// Whether `goal` is proved, and the steps that took.
fn worked_out(bits: u32, hyps: &[Fact], goal: &Fact, steps: u64, mut out: Out) -> (bool, u64) {
    if !(2..=64).contains(&bits) {
        return (false, 0);
    }
    // What satisfies every hypothesis satisfies one that is the goal itself, however large it is.
    if let Some(i) = hyps.iter().position(|h| h == goal) {
        if let Some(out) = out {
            out.bytes.push(GOAL);
            write::number(&mut out.bytes, i.saturating_add(1));
        }
        return (true, 0);
    }
    // With numbers for which it is false there is no proof. Not for a question with fewer steps: a search for a proof asks those, and it stops
    // when a few of them were too much work.
    if bits == 64 && steps >= MAX_STEPS && example::found(hyps, goal).is_some() {
        return (false, steps.min(1));
    }
    let mut budget = Budget { left: steps };
    let mut part = budget.part(4);
    let given = part.left;
    let in_ring = ring::follows(bits, hyps, goal, &mut part, out.as_deref_mut()).unwrap_or(false);
    budget.left = budget.left.saturating_sub(given.saturating_sub(part.left));
    let proved =
        in_ring || Problem::new(bits, hyps, goal, MAX_NODES).and_then(|p| refuted(bits, &p, 0, true, &mut budget, out)).unwrap_or(false);
    (proved, steps.saturating_sub(budget.left))
}

/// The numbers for which [`prove`] says no without looking for a proof: of the unknowns, of the truth values, and of all others.
/// Exposed so that tests compute the facts with them.
#[doc(hidden)]
pub fn example(hyps: &[Fact], goal: &Fact) -> Option<(Vec<i64>, Vec<i64>, i64)> {
    example::found(hyps, goal)
}

/// [`prove_width`] with every possibly wrapping subterm a plain unknown: the weaker retry
/// it falls back to, exposed so that tests check its soundness on its own.
#[doc(hidden)]
pub fn prove_width_opaque(bits: u32, hyps: &[Fact], goal: &Fact) -> bool {
    let mut budget = Budget { left: MAX_STEPS };
    (2..=64).contains(&bits)
        && Problem::new(bits, hyps, goal, MAX_NODES).and_then(|p| refuted(bits, &p, 0, false, &mut budget, None)).unwrap_or(false)
}

/// Whether nothing satisfies all of `problem`: the solver shows it, or it does so for both
/// cases of a condition that a term depends on. `None` when it gives up.
fn refuted(bits: u32, problem: &Problem, depth: usize, link: bool, budget: &mut Budget, mut out: Out) -> Option<bool> {
    let Some((n, condition)) = problem.condition().filter(|_| depth < MAX_CONDITIONS) else {
        return unsplit(bits, problem, link, budget, out);
    };
    // Without splitting, a term that depends on a condition is an unknown between the
    // bounds of its two values. That is enough when a fact is about the same term.
    let mut part = budget.part(4);
    let given = part.left;
    let found = unsplit(bits, problem, link, &mut part, out.as_deref_mut());
    budget.left = budget.left.saturating_sub(given.saturating_sub(part.left));
    if found == Some(true) {
        return found;
    }
    let deeper = depth.checked_add(1)?;
    if let Some(out) = &mut out {
        out.bytes.push(CASE);
        write::number(&mut out.bytes, n);
    }
    for value in [true, false] {
        let case = problem.case(&condition, value)?;
        if !refuted(bits, &case, deeper, link, budget, out.as_deref_mut())? {
            return Some(false);
        }
    }
    Some(true)
}

/// Runs the solver on `problem` as it is.
fn unsplit(bits: u32, problem: &Problem, link: bool, budget: &mut Budget, mut out: Out) -> Option<bool> {
    let run = |link: bool, budget: &mut Budget, out: Out| {
        let mut solver = Solver::new(bits, link, out.as_deref().map_or(0, |out| out.most), budget)?;
        let found = solver.contradiction(&problem.facts)?;
        let (Some(end), Some(out)) = (found, out) else { return Some(found.is_some()) };
        Some(out.steps(bits, &mut solver.trace, problem.facts.clone(), end))
    };
    if link {
        // Tying wrapped values to exact ones takes much work with many of them; when it
        // takes too much, retry with wrapped values as plain unknowns.
        let mut half = budget.part(2);
        let given = half.left;
        let found = run(true, &mut half, out.as_deref_mut());
        budget.left = budget.left.saturating_sub(given.saturating_sub(half.left));
        if found.is_some() {
            return found;
        }
    }
    run(false, budget, out)
}

/// Steps of work one call of [`prove`] may take, over all its attempts: a step is a term
/// node translated, a coefficient read while propagating bounds or adding a constraint, or
/// a few coefficients of the simplex method. Beyond it the solver gives up (answers `false`).
pub const MAX_STEPS: u64 = 400_000;

/// Term nodes of one problem.
const MAX_NODES: usize = 4096;
/// Conditions inside arithmetic that are split into cases, one inside the other.
const MAX_CONDITIONS: usize = 4;

/// The steps of work left.
struct Budget {
    left: u64,
}

impl Budget {
    /// Spends `n` steps (at least one); `None` when they are exhausted.
    fn charge(&mut self, n: usize) -> Option<()> {
        let n = u64::try_from(n).ok()?.max(1);
        match self.left.checked_sub(n) {
            Some(l) => {
                self.left = l;
                Some(())
            }
            None => {
                self.left = 0;
                None
            }
        }
    }

    fn left(&self) -> u64 {
        self.left
    }

    fn spent(&self) -> bool {
        self.left == 0
    }

    /// A budget of one `n`-th of what is left.
    fn part(&self, n: u64) -> Budget {
        Budget { left: self.left.checked_div(n).unwrap_or(0) }
    }
}

#[cfg(test)]
mod told_tests {
    use super::*;

    /// The solver may find another proof when one cannot be told, and its steps come after nothing of the first.
    #[test]
    fn a_proof_that_cannot_be_told_leaves_nothing_behind() {
        let mut told = Told { bytes: vec![7], ..Told::new(true, usize::MAX) };
        let mut trace = trace::Trace::new(usize::MAX);
        let end = trace.add(|| trace::Node::Missing);
        assert!(!told.steps(64, &mut trace, Vec::new(), end));
        assert_eq!(told.written(), Some(vec![7]));
    }

    /// A question is answered in the same steps while they are written down, also when they become too many. Then nothing is left of them, and
    /// the certificate is made when somebody asks.
    #[test]
    fn a_proof_with_many_steps_is_written_when_somebody_asks() {
        let b = |e: Expr| Box::new(e);
        let fact = |rel, lhs, rhs| Fact { rel, lhs, rhs, holds: true };
        let (mut kept, mut lost) = (0, 0);
        for n in 1..9u32 {
            // How many of n pairs are in order.
            let one = |i: u32| {
                let c = fact(Rel::Lt, Expr::Atom(2 * i), Expr::Atom(2 * i + 1));
                Expr::If(Box::new(c), b(Expr::Const(1)), b(Expr::Const(0)))
            };
            let sum = (0..n).fold(Expr::Const(0), |e, i| Expr::Add(b(e), b(one(i))));
            let none: Vec<Fact> = (0..n).map(|i| fact(Rel::Lt, one(i), Expr::Const(1))).collect();
            for (hyps, most) in [(&[][..], n), (&[][..], n - 1), (&none[..], 0)] {
                let goal = fact(Rel::Le, sum.clone(), Expr::Const(i64::from(most)));
                let plain = worked_out(64, hyps, &goal, MAX_STEPS, None);
                let whole = certificate_width(64, hyps, &goal);
                for nodes in [1, 2, 7, 40, 150, trace::FEW_NODES] {
                    let mut told = Told::new(false, nodes);
                    assert_eq!(worked_out(64, hyps, &goal, MAX_STEPS, Some(&mut told)), plain);
                    if plain.0 {
                        (kept, lost) = (kept + u32::from(!told.lost), lost + u32::from(told.lost));
                        assert!(told.lost && told.size() == 0 || told.written() == whole);
                    }
                }
            }
        }
        assert!(kept > 20 && lost > 20, "{kept} {lost}");
    }
}
