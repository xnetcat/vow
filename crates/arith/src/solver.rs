//! The translation of a problem into linear constraints, and the search for a contradiction.
//! The steps and why each is sound: the crate documentation.

use crate::form::{when, Form};
use crate::linear::{Answer, Deps, Linear, Row, ALWAYS};
use crate::num::{clip, div_ceil, div_floor, inverse, is_infinite, scale_bound, Lin, Map, Poly, Set, INF};
use crate::trace::{Beside, Factor, Id, Node, Op, Out, Parts, TermNode, Tid, Tight, Trace, What, Why, PLAIN};
use crate::{Budget, Exact, Expr, Fact, Rel};
use std::collections::hash_map::Entry;
use std::collections::BTreeMap;
use std::rc::Rc;

mod bits;
mod search;

/// Distinct variables (atoms, products and opaque subterms).
const MAX_VARS: usize = 192;
/// Rounds of translation and bound propagation.
const ROUNDS: usize = 4;
/// Range checks by refutation (see `Solver::fit`) per attempt.
const MAX_FIT_QUERIES: usize = 32;
/// Products of two sums that are multiplied out into products of their variables.
const MAX_EXPANDED: usize = 16;
/// Variables in one product, counted with repetition.
const MAX_DEGREE: usize = 4;
/// Constraints that are multiplied with others per variable, and products of two
/// constraints per product of variables.
const MAX_FACTORS: usize = 8;
/// Greater bounds are not multiplied with other constraints: it takes a product of two sides
/// of a square of that size to leave 64 bits, and the numbers would soon be too large.
const MAX_FACTOR: i128 = 1 << 40;
/// Products that do not occur and are made to relate those that do.
const MAX_RELATED: usize = 6;
const MAX_PRODUCTS: usize = 24;

/// What a variable stands for.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Key {
    Atom(u32),
    /// An unknown truth value, 0 or 1.
    Flag(u32),
    /// The wrapped value of anything with this residue.
    Wrap(Poly),
    /// The wrapped value of a linear form whose residue is not known.
    WrapLin(Lin),
    /// The wrapped product of two forms, the smaller first, too large to be multiplied out.
    WrapProduct(Lin, Lin),
    /// The exact (not wrapped) product of these variables, sorted; at least two.
    Product(Vec<usize>),
    /// The integer `q` with `wrapped value = l - 2^bits q`.
    Quot(Lin),
    /// Quotient and remainder of the values of two forms; the divisor is a literal other
    /// than -1, 0 and 1, or known to be at least 1.
    Div(Lin, Lin),
    Rem(Lin, Lin),
    /// Division (`false`) or remainder (`true`) by anything else: an unknown function.
    DivOpaque(bool, Lin, Lin),
    /// `floor(l / 2^c)`, for `1 <= c < bits`.
    High(Lin, u32),
    /// The low `c` bits of a value with this residue modulo `2^c`.
    Low(Poly, u32),
    /// The low `c` bits of the value of a form whose residue is not known.
    LowLin(Lin, u32),
    /// 1 when the value of the form is negative and 0 otherwise.
    Sign(Lin),
    /// `l` shifted right by `c` bits, zeros shifted in.
    Logical(Lin, u32),
    /// The bitwise operations of two forms, sorted. `Or` and `Xor` name `a + b - And` and
    /// `a + b - 2 And`.
    And(Lin, Lin),
    Or(Lin, Lin),
    Xor(Lin, Lin),
    /// The exclusive or of three or more forms, sorted.
    XorMany(Vec<Lin>),
    /// A shift by a count that is not a literal: `Shl`, `ShrU` or `ShrS`.
    Shift(Shift, Lin, Lin),
    /// `if c { a } else { b }` that was not split.
    If(Fact, Lin, Lin),
}

impl Key {
    /// Whether it is an operation of forms, which may be equal to others.
    fn is_operation(&self) -> bool {
        !matches!(self, Key::Atom(_) | Key::Flag(_) | Key::Wrap(_) | Key::Low(..) | Key::Product(_))
    }

    /// The key for the same operation of the forms `f` of its operands; `None` for what is not
    /// an operation of forms, or when `f` gives none.
    fn with(&self, f: &mut dyn FnMut(&Lin) -> Option<Lin>) -> Option<Key> {
        let mut sorted = |a: &Lin, b: &Lin| {
            let (a, b) = (f(a)?, f(b)?);
            Some(if a <= b { (a, b) } else { (b, a) })
        };
        Some(match self {
            Key::And(a, b) => sorted(a, b).map(|(a, b)| Key::And(a, b))?,
            Key::Or(a, b) => sorted(a, b).map(|(a, b)| Key::Or(a, b))?,
            Key::Xor(a, b) => sorted(a, b).map(|(a, b)| Key::Xor(a, b))?,
            Key::WrapProduct(a, b) => sorted(a, b).map(|(a, b)| Key::WrapProduct(a, b))?,
            Key::XorMany(ls) => {
                let mut ls = ls.iter().map(f).collect::<Option<Vec<_>>>()?;
                ls.sort();
                Key::XorMany(ls)
            }
            Key::WrapLin(l) => Key::WrapLin(f(l)?),
            Key::Quot(l) => Key::Quot(f(l)?),
            // One function of dividend and divisor, whatever is known of the divisor.
            Key::Div(a, b) | Key::DivOpaque(false, a, b) => Key::Div(f(a)?, f(b)?),
            Key::Rem(a, b) | Key::DivOpaque(true, a, b) => Key::Rem(f(a)?, f(b)?),
            Key::High(l, c) => Key::High(f(l)?, *c),
            Key::LowLin(l, c) => Key::LowLin(f(l)?, *c),
            Key::Sign(l) => Key::Sign(f(l)?),
            Key::Logical(l, c) => Key::Logical(f(l)?, *c),
            Key::Shift(op, a, b) => Key::Shift(*op, f(a)?, f(b)?),
            Key::If(c, a, b) => Key::If(c.clone(), f(a)?, f(b)?),
            Key::Atom(_) | Key::Flag(_) | Key::Wrap(_) | Key::Low(..) | Key::Product(_) => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Shift {
    Left,
    Logical,
    Arithmetic,
}

/// A formula over linear constraints. `Any` of nothing is false.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Con {
    /// `<= 0`
    Le(Lin, How),
    /// `= 0`
    Eq(Lin, How),
    All(Vec<Con>),
    Any(Vec<Con>, How),
}

/// Where a constraint comes from: the fact for the trace, once it is known which block of facts the formula was read from.
#[derive(Clone, Debug)]
enum How {
    /// That piece of the block, plus these facts.
    Piece(u32, Parts),
    /// This one, whatever the block is.
    Always(Id),
    /// The block, which says that `a <= 0` or `a >= 0` for a dividend `a`, says this about the quotient and the remainder ([`Node::Sign`]).
    Sign(Rc<(Lin, Lin)>, Id, bool, u32),
    /// A contradiction: that piece says that something is not 0, which is 0 by a fact. The others lead to it from the piece.
    Zero(u32, Parts, Id),
    /// A contradiction: that piece, plus these facts, says that something is 0 that is a number other than 0 modulo `2^k`.
    Odd(u32, Parts, u32),
}

/// What two constraints are does not depend on it.
impl PartialEq for How {
    fn eq(&self, _: &How) -> bool {
        true
    }
}

impl Eq for How {}

impl How {
    /// The first piece of the block.
    fn first() -> How {
        How::Piece(0, Vec::new())
    }

    /// The fact.
    fn why(&self, block: Id, tr: &mut Trace) -> Id {
        if !tr.on {
            return PLAIN;
        }
        match self {
            How::Piece(n, more) => {
                let piece = tr.piece(block, *n);
                tr.sum(|| [(piece, 1)].into_iter().chain(more.iter().copied()))
            }
            How::Always(id) => *id,
            How::Sign(..) => {
                let piece = tr.piece(block, 0);
                self.with_sign(piece, tr)
            }
            How::Zero(n, more, zero) => {
                let of = tr.piece(block, *n);
                tr.not_zero(of, more, *zero)
            }
            How::Odd(n, more, k) => {
                let piece = tr.piece(block, *n);
                tr.divides(*k, || [(piece, 1)].into_iter().chain(more.iter().copied()))
            }
        }
    }
}

impl How {
    /// The same when the sign of the dividend is this fact.
    fn with_sign(&self, sign: Id, tr: &mut Trace) -> Id {
        match self {
            How::Sign(of, by, positive, n) => {
                let block = tr.add(|| Node::Sign(of.0.clone(), of.1.clone(), *by, *positive, sign));
                tr.piece(block, *n)
            }
            How::Always(id) => *id,
            _ => sign,
        }
    }
}

/// One of `alts` holds, in every case that has made the decisions `deps`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Split {
    alts: Vec<Con>,
    deps: Deps,
    /// The fact that says so, which of its alternatives `alts` are, and how the others were refuted.
    of: Why,
    at: Beside<Vec<usize>>,
    out: Beside<Vec<Out>>,
}

impl Split {
    fn new(alts: Vec<Con>, deps: Deps, of: Id) -> Split {
        let at = (0..alts.len()).collect();
        Split { alts, deps, of: Beside(of), at: Beside(at), out: Beside(Vec::new()) }
    }
}

/// Constraints that all hold: `= 0`, `<= 0`, and disjunctions in order of priority.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct System {
    eqs: Vec<Row>,
    les: Vec<Row>,
    splits: Vec<Split>,
    /// A contradiction was assumed.
    absurd: Option<(Deps, Why)>,
}

impl System {
    /// Adds `c`, which holds in every case that has made the decisions `deps`. It was read from the block `from`.
    fn assume(&mut self, c: Con, deps: Deps, from: Id, tr: &mut Trace) {
        match c {
            Con::Le(l, how) => {
                let false_ = l.as_const().map(|k| k > 0);
                if false_ != Some(false) {
                    let why = Beside(how.why(from, tr));
                    match false_ {
                        Some(_) => self.absurd = self.absurd.or(Some((deps, why))),
                        None => self.les.push(Row { lin: l, deps, why }),
                    }
                }
            }
            Con::Eq(l, how) => {
                let false_ = l.as_const().map(|k| k != 0);
                if false_ != Some(false) {
                    let why = Beside(how.why(from, tr));
                    match false_ {
                        Some(_) => self.absurd = self.absurd.or(Some((deps, why))),
                        None => self.eqs.push(Row { lin: l, deps, why }),
                    }
                }
            }
            Con::All(cs) => cs.into_iter().for_each(|c| self.assume(c, deps, from, tr)),
            Con::Any(alts, how) => {
                let of = how.why(from, tr);
                self.split(Split::new(alts, deps, of), tr);
            }
        }
    }

    /// Adds what `other` says and `seen` does not have yet, all of it without decisions.
    /// Whether there was something.
    fn absorb(&mut self, other: System, seen: &mut Set<(bool, Lin)>) -> bool {
        let before = (self.eqs.len(), self.les.len(), self.splits.len());
        self.eqs.extend(other.eqs.into_iter().filter(|r| seen.insert((true, r.lin.clone()))));
        self.les.extend(other.les.into_iter().filter(|r| seen.insert((false, r.lin.clone()))));
        for s in other.splits {
            if !self.splits.contains(&s) {
                self.splits.push(s);
            }
        }
        self.absurd = self.absurd.or(other.absurd);
        before != (self.eqs.len(), self.les.len(), self.splits.len())
    }

    fn split(&mut self, mut s: Split, tr: &mut Trace) {
        match s.alts.len() {
            0 => {
                let why = if s.out.0.is_empty() { s.of.0 } else { tr.add(|| Node::Cases(s.of.0, s.out.0)) };
                self.absurd = self.absurd.or(Some((s.deps, Beside(why))));
            }
            1 => {
                let left = tr.add(|| Node::Left(s.of.0, s.out.0));
                self.assume(s.alts.swap_remove(0), s.deps, left, tr);
            }
            _ => self.splits.push(s),
        }
    }

    /// `l = 0`, a definition that holds in every case. Left out when its numbers are too large.
    fn is_zero(&mut self, l: Option<Lin>, why: Id) {
        self.eqs.extend(l.map(|l| Row::always(l, why)));
    }

    /// The same for `l <= 0`.
    fn is_at_most_zero(&mut self, l: Option<Lin>, why: Id) {
        self.les.extend(l.map(|l| Row::always(l, why)));
    }
}

/// The value of a term: a form that it is equal to, the number of the term, and the fact that says that the term less the form is 0.
#[derive(Clone, Debug)]
struct Term {
    lin: Lin,
    of: Tid,
    why: Id,
}

/// A form for a number, and why: that the number less the form is 0, or is divided by `2^bits`, and that the form is at least the least
/// and at most the greatest number of the width.
#[derive(Clone, Debug)]
struct Found {
    lin: Lin,
    why: Id,
    low: Id,
    high: Id,
}

/// A form with the wrapped value of everything that has the residue it is under: that the form less the residue is divided by `2^bits`,
/// and that it is of the width.
#[derive(Clone, Debug)]
struct Known {
    lin: Lin,
    why: Id,
    low: Id,
    high: Id,
}

struct Info {
    /// Bounds, valid for every assignment being refuted that agrees with these decisions.
    lo: i128,
    hi: i128,
    lo_deps: Deps,
    hi_deps: Deps,
    /// The facts that say the bounds.
    lo_why: Id,
    hi_why: Id,
    /// The value modulo `2^bits`, as a polynomial over variables.
    res: Poly,
    /// That `2^bits` divides the variable less `res`.
    res_why: Id,
    /// The same for what the key of the variable says about its residue.
    made: Id,
}

pub(crate) struct Solver<'b> {
    bits: u32,
    /// `2^bits`, the modulus of wrapping, and that less one.
    modulus: i128,
    mask: u64,
    min: i128,
    max: i128,
    vars: Map<Key, usize>,
    info: Vec<Info>,
    /// The variables of each product.
    products: BTreeMap<usize, Vec<usize>>,
    /// Those that `relate_products` made.
    related: Set<usize>,
    /// The operands of the exclusive ors that are variables.
    xors: Map<usize, bits::Parts>,
    /// A form with the wrapped value of everything that has this residue.
    known: Map<Poly, Known>,
    /// What `fit` answered in this round.
    fits: Map<Lin, Found>,
    /// Whether a wrapped linear form is tied to its exact value by a quotient.
    link: bool,
    /// Definitions of variables, as constraints, for the current round.
    defs: System,
    /// The constraints of the previous rounds, all satisfied by any assignment refuted.
    prev: Option<Linear>,
    /// Whether this round left something open that better bounds could settle.
    open: bool,
    fit_queries: usize,
    /// Steps left to range checks by refutation.
    fit: Budget,
    budget: &'b mut Budget,
    pub trace: Trace,
    /// The facts that say that a form is of the width, for the operands of operations on bits.
    wide: Map<Lin, (Id, Id)>,
    /// The block for each fact of the problem.
    given: BTreeMap<usize, Id>,
}

impl<'b> Solver<'b> {
    pub fn new(bits: u32, link: bool, most_nodes: usize, budget: &'b mut Budget) -> Option<Solver<'b>> {
        let modulus = 1i128.checked_shl(bits)?;
        let min = modulus.checked_div(2)?.checked_neg()?;
        let max = min.checked_neg()?.checked_sub(1)?;
        Some(Solver {
            bits,
            modulus,
            mask: u64::MAX.checked_shr(64u32.checked_sub(bits)?)?,
            min,
            max,
            vars: Map::default(),
            info: Vec::new(),
            products: BTreeMap::new(),
            related: Set::default(),
            xors: Map::default(),
            known: Map::default(),
            fits: Map::default(),
            link,
            defs: System::default(),
            prev: None,
            open: false,
            fit_queries: 0,
            fit: budget.part(4),
            budget,
            trace: Trace::new(most_nodes),
            wide: Map::default(),
            given: BTreeMap::new(),
        })
    }

    /// A contradiction from `facts`, which no assignment satisfies then. `None` when the solver gives up.
    ///
    /// Each round writes the terms down with what the rounds before found out about them, and
    /// adds what it says to what they said: a term that a round reads in a simpler way, because
    /// a constraint of an earlier one allows it, no longer says that constraint.
    ///
    /// The contradiction comes back as a fact of the trace, if there is one.
    pub fn contradiction(&mut self, facts: &[(usize, Form)]) -> Option<Option<Id>> {
        let mut all = System::default();
        let mut seen: Set<(bool, Lin)> = Set::default();
        // Whether the last round found bounds that it did not have yet when it multiplied
        // constraints and asked for their products.
        let mut better = false;
        // Whether `self.prev` has every constraint of `all`.
        let mut current = false;
        let all_plain = facts.iter().all(|f| is_plain(&f.1));
        // The plain comparisons first, so that the bounds they give are known when the
        // products and quotients are translated.
        for round in 0..=ROUNDS {
            self.fits.clear();
            self.open = false;
            let mut sys = System::default();
            for (n, f) in facts.iter().filter(|f| round > 0 || is_plain(&f.1)) {
                if let Some(c) = self.form(f, &mut 0)? {
                    let from = match self.given.get(n) {
                        Some(id) => *id,
                        None => self.trace.given(*n),
                    };
                    self.given.insert(*n, from);
                    sys.assume(c, ALWAYS, from, &mut self.trace);
                }
            }
            sys.absorb(std::mem::take(&mut self.defs), &mut Set::default());
            let new = all.absorb(sys, &mut seen);
            current &= !new;
            if let Answer::Absurd(_, why) = self.contradictory(&all)? {
                return Some(Some(why.0));
            }
            // Whether an equation was read as a rule that residues did not have yet.
            let fresh = round > 0 && self.orient(&all.eqs)?;
            if round > 0 && !new && !better && !fresh {
                break;
            }
            let settled = (round > 0 || all_plain) && !self.open && !fresh;
            if settled && !self.vars.keys().any(Key::is_operation) {
                break;
            }
            let (mut eqs, mut les) = (all.eqs.clone(), all.les.clone());
            let known = (eqs.len(), les.len());
            if round > 0 {
                self.relate_products(&les)?;
                self.multiply(&mut eqs, &mut les)?;
            }
            let before = self.bounds();
            let products = self.propagate(eqs.get(known.0..)?, les.get(known.1..)?)?;
            self.add_bounds(&mut eqs, &mut les);
            let prev = Linear::new(eqs, les, self.budget, &mut self.trace)?;
            if let Answer::Absurd(_, why) = products {
                return Some(Some(why.0));
            }
            if let Answer::Absurd(_, why) = self.propagate(&[], &prev.bounds())? {
                return Some(Some(why.0));
            }
            better = before != self.bounds();
            let same = self.congruences(&prev)?;
            self.prev = Some(prev);
            current = true;
            if settled && !same {
                break;
            }
        }
        current &= !all.absorb(std::mem::take(&mut self.defs), &mut seen);
        let linear = self.prev.take().filter(|_| current);
        Some(match self.search(all, linear)? {
            Answer::Absurd(_, why) => Some(why.0),
            Answer::Open => None,
        })
    }

    /// Equal operands give equal values: for two variables whose keys are the same operation of
    /// forms that `known` shows to be equal, adds that they are equal to the definitions.
    /// Whether there were any that `known` does not say.
    fn congruences(&mut self, known: &Linear) -> Option<bool> {
        let mut keys: Vec<(usize, &Key)> = self.vars.iter().filter(|(k, _)| k.is_operation()).map(|(k, v)| (*v, k)).collect();
        keys.sort_unstable_by_key(|k| k.0);
        type First = (usize, Vec<(Lin, Lin, Id)>);
        let mut first: Map<Key, First> = Map::default();
        let mut found = Vec::new();
        for (v, key) in keys {
            let mut whys = Vec::new();
            let (trace, budget) = (&mut self.trace, &mut self.budget);
            let mut same = |l: &Lin| {
                // Out of steps: the next charge says so.
                let _ = budget.charge(l.terms.len());
                // reduced - l = 0
                let row = known.reduced(Row::always(l.clone(), PLAIN), trace)?;
                if trace.on {
                    whys.push((l.clone(), row.lin.clone(), row.why.0));
                }
                Some(row.lin)
            };
            let Some(new) = key.with(&mut same) else { continue };
            match first.entry(new) {
                Entry::Occupied(e) => {
                    let (u, from) = e.get();
                    found.push((*u, v, self.trace.on.then(|| (from.clone(), whys))));
                }
                Entry::Vacant(e) => {
                    e.insert((v, whys));
                }
            }
        }
        found.retain(|(u, v, _)| {
            let l = Lin::var(*u).add_scaled(&Lin::var(*v), -1);
            let same = l.and_then(|l| known.reduced(Row::always(l, PLAIN), &mut Trace::default()));
            same.is_none_or(|r| r.lin.as_const() != Some(0))
        });
        let any = !found.is_empty();
        for (u, v, whys) in found {
            let why = whys.map_or(PLAIN, |(from, to)| {
                let key = |n: usize| self.vars.iter().find(|k| *k.1 == n).map(|k| k.0.clone());
                match key(u).zip(key(v)) {
                    Some((x, y)) => self.congruent((u, &x), &from, (v, &y), &to),
                    None => PLAIN,
                }
            });
            self.defs.eqs.extend(Lin::var(u).add_scaled(&Lin::var(v), -1).map(|l| Row::always(l, why)));
        }
        Some(any)
    }

    fn bounds(&self) -> Vec<(i128, i128)> {
        self.info.iter().map(|i| (i.lo, i.hi)).collect()
    }

    /// Whether the bounds already show that nothing satisfies `sys`, after tightening them.
    fn contradictory(&mut self, sys: &System) -> Option<Answer> {
        match sys.absurd {
            Some((deps, why)) => Some(Answer::Absurd(deps, why)),
            None => self.propagate(&sys.eqs, &sys.les),
        }
    }

    /// Adds to a system the products of its constraints that say something about products
    /// that occur: for `f >= 0` and `g >= 0` the constraint `f g >= 0`, and for `e = 0` the
    /// equality `e x = 0`, when every product of variables in them is a variable already.
    fn multiply(&mut self, eqs: &mut Vec<Row>, les: &mut Vec<Row>) -> Option<()> {
        if self.products.is_empty() {
            return Some(());
        }
        // Each product `x rest` with `rest` a variable, once per way to write it.
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        for vs in self.products.values() {
            for (i, x) in vs.iter().enumerate() {
                let mut rest = vs.clone();
                rest.remove(i);
                let rest = match rest.as_slice() {
                    [y] => Some(*y),
                    _ => self.vars.get(&Key::Product(rest)).copied(),
                };
                pairs.extend(rest.map(|r| (*x.min(&r), *x.max(&r))));
            }
        }
        pairs.sort_unstable();
        pairs.dedup();
        let (n_eqs, n_les) = (eqs.len(), les.len());
        let mut seen: Set<(Row, Row)> = Set::default();
        let mut scaled: Set<(usize, usize)> = Set::default();
        for (x, y) in pairs {
            for (v, w) in [(x, y), (y, x)] {
                for i in 0..n_eqs {
                    self.budget.charge(1)?;
                    let e = &eqs[i];
                    if e.lin.coef(v) != 0 && e.lin.terms.len() <= 6 && scaled.insert((i, w)) {
                        let product = self.product_of(&e.lin, &Lin::var(w)).map(|lin| {
                            let why = self.trace.add(|| Node::Times(e.why.0, Factor::Lin(Lin::var(w))));
                            Row { lin, deps: e.deps, why: Beside(why) }
                        });
                        eqs.extend(product);
                    }
                }
            }
            let (fs, gs) = (self.factors(x, &les[..n_les])?, self.factors(y, &les[..n_les])?);
            // The shortest first: a product of two bounds before one of two long sums.
            let mut order: Vec<(usize, usize)> = (0..fs.len()).flat_map(|i| (0..gs.len()).map(move |j| (i, j))).collect();
            order.sort_by_key(|(i, j)| i.saturating_add(*j));
            let mut made = 0usize;
            for (i, j) in order {
                let (f, g) = (&fs[i], &gs[j]);
                self.budget.charge(f.lin.terms.len().saturating_mul(g.lin.terms.len()).saturating_add(1))?;
                let pair = if f <= g { (f.clone(), g.clone()) } else { (g.clone(), f.clone()) };
                if made < MAX_PRODUCTS && seen.insert(pair) {
                    let product = self.product_of(&f.lin, &g.lin).and_then(|p| p.scale(-1));
                    made = made.saturating_add(usize::from(product.is_some()));
                    les.extend(product.map(|lin| {
                        let why = self.trace.add(|| Node::Product(f.why.0, g.why.0));
                        Row { lin, deps: f.deps | g.deps, why: Beside(why) }
                    }));
                }
            }
        }
        Some(())
    }

    /// For a product `x y` that occurs and is not known to stay within the width, with
    /// `y >= 0`, makes variables of the products `z y` for constraints that say that `x` is at
    /// most `z` (or at least, when `x y` may be too small): `r w` is below `h w` when `r < h`,
    /// and `h w` may be known to be in range.
    fn relate_products(&mut self, les: &[Row]) -> Option<()> {
        let mut wanted: Vec<(usize, usize)> = Vec::new();
        for (p, vs) in self.products.iter().filter(|(_, vs)| vs.len() == 2) {
            let i = &self.info[*p];
            if self.related.contains(p) || self.min <= i.lo && i.hi <= self.max {
                continue;
            }
            for (x, y) in [(vs[0], vs[1]), (vs[1], vs[0])] {
                self.budget.charge(les.len())?;
                if self.info[y].lo < 0 {
                    continue;
                }
                let (above, below) = (self.info[*p].hi > self.max, self.info[*p].lo < self.min);
                for c in les.iter().map(|r| &r.lin).filter(|c| c.terms.len() == 2) {
                    let (a, z) = match &*c.terms {
                        [(v, a), (z, b)] if *v == x && (*a > 0) != (*b > 0) => (*a, *z),
                        [(z, b), (v, a)] if *v == x && (*a > 0) != (*b > 0) => (*a, *z),
                        _ => continue,
                    };
                    if (if a > 0 { above } else { below }) && !self.products.contains_key(&z) {
                        wanted.push((z, y));
                    }
                }
            }
        }
        wanted.sort_unstable();
        for (z, y) in wanted {
            let new = self.info.len();
            if self.related.len() >= MAX_RELATED {
                break;
            }
            if self.product_var(z, y) == Some(new) {
                self.related.insert(new);
            }
        }
        Some(())
    }

    /// Forms in `v` that are known to be at least 0, the shortest first: its bounds, when
    /// they say more than that it is a number of the width, and constraints of `les`. The facts are that the negated forms are at most 0.
    fn factors(&mut self, v: usize, les: &[Row]) -> Option<Vec<Row>> {
        let i = &self.info[v];
        let mut out = Vec::new();
        if i.lo > self.min && i.lo.checked_abs()? <= MAX_FACTOR {
            out.extend(Lin::var(v).plus(i.lo.checked_neg()?).map(|lin| Row { lin, deps: i.lo_deps, why: Beside(i.lo_why) }));
        }
        if i.hi < self.max && i.hi.checked_abs()? <= MAX_FACTOR {
            out.push(Row { lin: Lin { terms: [(v, -1)].into(), k: i.hi }, deps: i.hi_deps, why: Beside(i.hi_why) });
        }
        self.budget.charge(les.len())?;
        let mut near: Vec<&Row> = les.iter().filter(|c| c.lin.coef(v) != 0 && (2..=4).contains(&c.lin.terms.len())).collect();
        near.sort_by_key(|c| c.lin.terms.len());
        out.extend(near.into_iter().filter_map(|c| Some(Row { lin: c.lin.scale(-1)?, deps: c.deps, why: c.why })));
        out.truncate(MAX_FACTORS);
        Some(out)
    }

    /// `f g` as a form, when every product of their variables is a variable already.
    fn product_of(&self, f: &Lin, g: &Lin) -> Option<Lin> {
        let mut sum = f.scale(g.k)?.add_scaled(&Lin { terms: g.terms.clone(), k: 0 }, f.k)?;
        for &(v, a) in &f.terms {
            for &(w, b) in &g.terms {
                let p = *self.vars.get(&Key::Product(self.factorised(v, w)))?;
                sum = sum.add_scaled(&Lin::var(p), a.checked_mul(b)?)?;
            }
        }
        Some(sum)
    }

    /// The variables whose product is `v w`, sorted.
    fn factorised(&self, v: usize, w: usize) -> Vec<usize> {
        let mut out = Vec::new();
        for x in [v, w] {
            match self.products.get(&x) {
                Some(vs) => out.extend(vs),
                None => out.push(x),
            }
        }
        out.sort_unstable();
        out
    }

    /// Reads equations as rules for residues: in `e = 0` a variable with an odd coefficient
    /// that occurs nowhere else in the residue of `e` is replaced by the rest, everywhere.
    /// Whether there was one.
    fn orient(&mut self, eqs: &[Row]) -> Option<bool> {
        let mut any = false;
        for e in eqs {
            let Some(p) = self.residue(&e.lin) else { continue };
            self.budget.charge(p.terms.len())?;
            let rule = p.terms.iter().rev().find_map(|(m, c)| match m.as_slice() {
                [v] if c & 1 == 1 && p.terms.iter().filter(|(n, _)| n.contains(v)).count() == 1 => Some((*v, *c)),
                _ => None,
            });
            let Some((v, c)) = rule else { continue };
            // c v + rest = 0, so v = -(1 / c) rest.
            let minus = inverse(c).wrapping_neg();
            let rest = Poly { terms: p.terms.iter().filter(|(m, _)| *m != [v]).cloned().collect() };
            let Some(by) = Poly::constant(0, self.mask).add_scaled(&rest, minus, self.mask) else { continue };
            any = true;
            // 2^bits divides v - by.
            let rule = {
                let own = self.residue_why(&e.lin);
                let half = self.trace.divides(self.bits, || [(e.why.0, 1), (own, -1)]);
                self.trace.divides(self.bits, || [(half, i128::from(inverse(c)))])
            };
            for i in 0..self.info.len() {
                if self.info[i].res.mentions(v) {
                    self.budget.charge(self.info[i].res.terms.len())?;
                    // A residue that becomes too large stays as it was, which is also right.
                    if let Some(r) = self.info[i].res.replace(v, &by, self.mask) {
                        let value = r.as_const().map(i128::from);
                        let old = std::mem::replace(&mut self.info[i].res, r);
                        if self.trace.on {
                            // old - r is a multiple of v - by.
                            let why = self.info[i].res_why;
                            let step = self.trace.add(|| Node::Times(rule, Factor::Replaced(old, v, by.clone())));
                            self.info[i].res_why = self.trace.divides(self.bits, || [(why, 1), (step, 1)]);
                        }
                        let info = &self.info[i];
                        // A number of the width with a known residue is known.
                        if let (Some(c), true) = (value, self.min <= info.lo && info.hi <= self.max) {
                            let c = wrap(c, self.min, self.modulus)?;
                            let (by, high, low) = (info.res_why, info.hi_why, info.lo_why);
                            let is = self.close(self.bits, [(by, 1)], [(high, 1)], [(low, 1)], || {
                                What::Lin(Lin { terms: [(i, 1)].into(), k: c.saturating_neg() })
                            });
                            let above = self.trace.sum(|| [(is, -1)]);
                            self.at_least_and_most(i, (c, c), (above, is));
                        }
                    }
                }
            }
        }
        if any {
            let known = std::mem::take(&mut self.known);
            let mut forms: Vec<Known> = known.into_values().collect();
            forms.sort_unstable_by(|a, b| a.lin.cmp(&b.lin));
            for l in forms {
                if let Some(p) = self.residue(&l.lin) {
                    let why = self.residue_why(&l.lin);
                    self.learn(p, Known { why, ..l });
                }
            }
        }
        Some(any)
    }

    // ---- facts ----

    /// What `f` says about the values of its terms. `None` inside when it says nothing that
    /// the solver can use. `at` counts the facts of the block that `f` is.
    fn form(&mut self, f: &Form, at: &mut u32) -> Option<Option<Con>> {
        Some(match f {
            Form::Lit(f) => {
                let own = *at;
                *at = at.checked_add(if f.holds && matches!(f.rel, Rel::Fits(_)) { 2 } else { 1 })?;
                self.fact(f, own)?
            }
            Form::All(ps) => {
                let mut out = Vec::new();
                for p in ps {
                    out.extend(self.form(p, at)?);
                }
                Some(Con::All(out))
            }
            Form::Any(ps) => {
                let own = *at;
                *at = at.checked_add(1)?;
                let mut out = Vec::new();
                for p in ps {
                    match self.form(p, &mut 0)? {
                        Some(c) => out.push(c),
                        // An alternative without content may always hold.
                        None => return Some(None),
                    }
                }
                Some(Con::Any(out, How::Piece(own, Vec::new())))
            }
        })
    }

    /// `at`: which piece of its block `f` is.
    fn fact(&mut self, f: &Fact, at: u32) -> Option<Option<Con>> {
        let (lhs, rhs) = (self.term(&f.lhs)?, self.term(&f.rhs)?);
        if let Rel::Fits(op) = f.rel {
            return self.fits(op, lhs, rhs, f.holds, at);
        }
        // Every number here is a value of the width with small coefficients, or the form is
        // left out.
        let Some(d) = lhs.lin.add_scaled(&rhs.lin, -1) else { return Some(None) };
        // The two values less each other, plus this, is d; and the same turned.
        let more = |sign: i128| said([(lhs.why, sign.saturating_neg()), (rhs.why, sign)]);
        let how = |sign: i128| How::Piece(at, more(sign));
        let first = |sign: i128| How::Piece(0, more(sign));
        let c = match (f.rel, f.holds) {
            (Rel::Eq, holds) => {
                // Two values of the width are equal exactly when they are modulo 2^bits.
                if let Some(p) = self.residue(&d) {
                    let mut power = 0;
                    let differ = match p.terms.split_first() {
                        None => Some(false),
                        // Every term but the constant is a multiple of a power of two that
                        // the constant is not a multiple of.
                        Some(((m, k), rest)) if m.is_empty() => {
                            let rest = Poly { terms: rest.to_vec() };
                            power = rest.trailing_zeros().min(self.bits);
                            (rest.trailing_zeros() > k.trailing_zeros()).then_some(true)
                        }
                        _ => None,
                    };
                    match differ {
                        Some(differ) if differ == holds => {
                            let own = self.residue_why(&d);
                            let how = if holds {
                                let mut more = more(1);
                                more.push((own, -1));
                                How::Odd(at, more, power)
                            } else {
                                How::Zero(at, more(1), self.no_multiple(own, &lhs, &rhs, d))
                            };
                            return Some(Some(Con::Any(vec![], how)));
                        }
                        // True, and the forms may still say how the variables are related.
                        Some(false) => return Some(Some(Con::Eq(d, how(1)))),
                        Some(true) => return Some(Some(Con::All(vec![]))),
                        None => {}
                    }
                }
                if holds {
                    Some(Con::Eq(d, how(1)))
                } else {
                    // d + 1 <= 0 or -d + 1 <= 0
                    let above = d.scale(-1).and_then(|n| n.plus(1));
                    let both = d.plus(1).zip(above);
                    both.map(|(a, b)| Con::Any(vec![Con::Le(a, first(1)), Con::Le(b, first(-1))], How::Piece(at, Vec::new())))
                }
            }
            (Rel::Le, true) => Some(Con::Le(d, how(1))),              // d <= 0
            (Rel::Lt, true) => d.plus(1).map(|l| Con::Le(l, how(1))), // d <= -1
            (Rel::Le, false) => d.scale(-1).and_then(|n| n.plus(1)).map(|l| Con::Le(l, how(-1))), // d >= 1
            (Rel::Lt, false) => d.scale(-1).map(|l| Con::Le(l, how(-1))), // d >= 0
            (Rel::Fits(_), _) => None,
        };
        Some(c)
    }

    /// `d = 0` for the difference `d` of the values of two terms, which `2^bits` divides as `own` says.
    fn no_multiple(&mut self, own: Id, a: &Term, b: &Term, d: Lin) -> Id {
        let [(a_low, a_high), (b_low, b_high)] = [a, b].map(|t| self.width_of(t));
        self.close(self.bits, [(own, 1)], [(a_high, 1), (b_low, 1)], [(b_high, 1), (a_low, 1)], || What::Lin(d))
    }

    /// That the exact result of `op` on the values of `a` and `b` is in the range of the width, or
    /// (not `holds`) that it is not.
    fn fits(&mut self, op: Exact, a: Term, b: Term, holds: bool, at: u32) -> Option<Option<Con>> {
        let exact = match op {
            Exact::Add => a.lin.add_scaled(&b.lin, 1),
            Exact::Sub => a.lin.add_scaled(&b.lin, -1),
            Exact::Mul => self.exact_product(&a.lin, &b.lin),
        };
        let Some(l) = exact else { return Some(None) };
        // The result for the terms less that for the forms is the sum of these.
        let more: Parts = match op {
            Exact::Add => said([(a.why, 1), (b.why, 1)]),
            Exact::Sub => said([(a.why, 1), (b.why, -1)]),
            Exact::Mul => self.product_whys(&a, &b),
        };
        let turned = |sign: i128| more.iter().map(|&(id, m)| (id, m.saturating_mul(sign))).collect::<Parts>();
        let sides = if holds {
            // l <= max and min <= l
            (l.plus(self.max.checked_neg()?), l.scale(-1).and_then(|n| n.plus(self.min)))
        } else {
            // max + 1 <= l or l <= min - 1
            (l.scale(-1).and_then(|n| n.plus(self.max.checked_add(1)?)), l.plus(1i128.checked_sub(self.min)?))
        };
        Some(match sides {
            (Some(x), Some(y)) if holds => {
                Some(Con::All(vec![Con::Le(x, How::Piece(at, turned(-1))), Con::Le(y, How::Piece(at.checked_add(1)?, turned(1)))]))
            }
            (Some(x), Some(y)) => Some(Con::Any(
                vec![Con::Le(x, How::Piece(0, turned(1))), Con::Le(y, How::Piece(0, turned(-1)))],
                How::Piece(at, Vec::new()),
            )),
            _ => None,
        })
    }

    // ---- what is written down ----

    /// `x = 0`: `2^k` divides it, and it is less than that away from 0, as the two sums say.
    fn close(
        &mut self,
        k: u32,
        by: impl IntoIterator<Item = (Id, i128)>,
        high: impl IntoIterator<Item = (Id, i128)>,
        low: impl IntoIterator<Item = (Id, i128)>,
        x: impl FnOnce() -> What,
    ) -> Id {
        self.trace.close(k, by, high, low, x)
    }

    /// That `2^bits` divides `l` less its residue.
    fn residue_why(&mut self, l: &Lin) -> Id {
        if !self.trace.on {
            return PLAIN;
        }
        let info = &self.info;
        self.trace.divides(self.bits, || l.terms.iter().map(|&(v, a)| (info[v].res_why, a)))
    }

    /// The bounds of a variable, where they are better than those that it has, with a fact for each: the least less the variable, and the
    /// variable less the greatest, are at most 0.
    fn at_least_and_most(&mut self, v: usize, (lo, hi): (i128, i128), (low, high): (Id, Id)) {
        let i = &mut self.info[v];
        if lo > i.lo {
            i.lo = lo;
            i.lo_why = self.trace.most(|| [(low, 1)]);
        }
        if hi < i.hi {
            i.hi = hi;
            i.hi_why = self.trace.most(|| [(high, 1)]);
        }
    }

    /// That the form of `t` is at least the least and at most the greatest number of the width, as the value of each term is.
    fn width_of(&mut self, t: &Term) -> (Id, Id) {
        let (of, why) = (t.of, t.why);
        let (low, high) = (self.trace.range(of, false), self.trace.range(of, true));
        (self.trace.sum(|| [(low, 1), (why, 1)]), self.trace.sum(|| [(high, 1), (why, -1)]))
    }

    /// Facts whose sum says that the product of the terms less that of their forms is 0.
    fn product_whys(&mut self, a: &Term, b: &Term) -> Parts {
        let one = if a.why == PLAIN { PLAIN } else { self.trace.add(|| Node::Times(a.why, Factor::Value(b.of))) };
        let other = if b.why == PLAIN { PLAIN } else { self.trace.add(|| Node::Times(b.why, Factor::Lin(a.lin.clone()))) };
        said([(one, 1), (other, 1)])
    }

    /// What the key of a variable says that it is, or is congruent to. `None` for what is not an operation of forms.
    fn meaning(&self, key: &Key) -> Option<What> {
        let half = self.bits.checked_sub(1)?;
        Some(match key {
            Key::And(a, b) => What::and(a, b),
            Key::Or(a, b) => What::Or(a.clone(), b.clone()),
            Key::Xor(a, b) => What::Xor(Box::new(What::Lin(a.clone())), Box::new(What::Lin(b.clone()))),
            Key::WrapLin(l) => What::Lin(l.clone()),
            Key::Quot(l) => What::floor(&l.plus(self.min.checked_neg()?)?, self.bits),
            Key::Div(a, b) | Key::DivOpaque(false, a, b) => What::Quotient(a.clone(), b.clone()),
            Key::Rem(a, b) | Key::DivOpaque(true, a, b) => What::Remainder(a.clone(), b.clone()),
            Key::High(l, c) => What::floor(l, *c),
            Key::Sign(l) => What::Sum(vec![(What::floor(l, half), -1)]),
            Key::Logical(l, c) => {
                let top = 1i128.checked_shl(self.bits.checked_sub(*c)?)?;
                What::Sum(vec![(What::floor(l, *c), 1), (What::floor(l, half), top.checked_neg()?)])
            }
            Key::Shift(op, a, b) => {
                let op = match op {
                    Shift::Left => Op::Shl,
                    Shift::Logical => Op::ShrU,
                    Shift::Arithmetic => Op::ShrS,
                };
                What::Shift(op, a.clone(), b.clone())
            }
            Key::If(c, a, b) => What::If(Rc::new(c.clone()), a.clone(), b.clone()),
            _ => return None,
        })
    }

    /// That two variables are equal, whose keys are the same operation on operands for which an equation says what they are equal to: the
    /// operand, what that is, and the equation for the second less the first.
    fn congruent(&mut self, u: (usize, &Key), from: &[(Lin, Lin, Id)], v: (usize, &Key), to: &[(Lin, Lin, Id)]) -> Id {
        let Some((x, y)) = self.meaning(u.1).zip(self.meaning(v.1)) else {
            return self.trace.add(|| Node::Missing);
        };
        let turned = from.iter().zip(to).any(|(a, b)| a.1 != b.1);
        let mut eqs = Vec::new();
        for (i, a) in from.iter().enumerate() {
            let b = if turned { to.iter().rev().nth(i) } else { to.get(i) };
            let Some(b) = b.filter(|b| a.1 == b.1) else { return self.trace.add(|| Node::Missing) };
            eqs.push(self.trace.sum(|| [(b.2, 1), (a.2, -1)]));
        }
        let same = self.trace.add(|| Node::Same(x.clone(), eqs));
        // The operands of the second in the order of the first, and the other way round.
        let turn = match (&y, to, turned) {
            (What::And(..) | What::Or(..) | What::Xor(..), [a, b], true) => {
                self.trace.add(|| Node::Turn(What::Lin(b.0.clone()), What::Lin(a.0.clone())))
            }
            _ => PLAIN,
        };
        let factor = match &y {
            What::Or(..) => -1,
            What::Xor(..) => -2,
            _ => 1,
        };
        let (first, second) = (self.info[u.0].made, self.info[v.0].made);
        let parts = vec![(first, 1), (second, -1), (same, 1), (turn, factor)];
        if !matches!(self.trace.vars.get(u.0), Some(What::Value(_))) && !matches!(self.trace.vars.get(v.0), Some(What::Value(_))) {
            return self.trace.sum(|| parts);
        }
        // Congruent, and both of the width.
        let ((a_low, a_high), (b_low, b_high)) = (self.width_of_var(u.0), self.width_of_var(v.0));
        let x = || What::Lin(Lin::var(u.0).add_scaled(&Lin::var(v.0), -1).unwrap_or(Lin::constant(1)));
        self.close(self.bits, parts, [(a_high, 1), (b_low, 1)], [(b_high, 1), (a_low, 1)], x)
    }

    // ---- terms ----

    /// A linear form equal to the wrapped value of `e`.
    fn term(&mut self, e: &Expr) -> Option<Term> {
        self.budget.charge(1)?;
        let plain = |s: &mut Self, of: Tid, (lin, why): (Lin, Id)| {
            let _ = s;
            Some(Term { lin, of, why })
        };
        match e {
            Expr::Const(c) => {
                let of = self.trace.term(|| TermNode::Const(*c));
                let lin = Lin::constant(self.wrap(i128::from(*c))?);
                plain(self, of, (lin, PLAIN))
            }
            Expr::Atom(_) | Expr::Flag(_) => {
                let (key, node, bounds) = match e {
                    Expr::Atom(a) => (Key::Atom(*a), TermNode::Atom(*a), (self.min, self.max)),
                    Expr::Flag(a) => (Key::Flag(*a), TermNode::Flag(*a), (0, 1)),
                    _ => return None,
                };
                let of = self.trace.term(|| node);
                let whys = self.range_of(of);
                let form = self.unknown(key, bounds, whys, || What::Value(of))?;
                plain(self, of, form)
            }
            Expr::If(c, a, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                let of = self.trace.term(|| TermNode::If(Rc::new((**c).clone()), a.of, b.of));
                if a.lin == b.lin {
                    // Both arms less the form are 0.
                    let (whys, lin) = ([(a.why, 1i128), (b.why, 1)], a.lin);
                    let [high, low] = [(true, 1i128), (false, -1)].map(|(greatest, sign)| {
                        let [x, y] = whys.map(|(id, _)| vec![(id, sign)]);
                        self.trace.add(|| Node::Either(of, greatest, x, y))
                    });
                    let why =
                        self.trace.between([(high, 1)], [(low, 1)], || What::Sum(vec![(What::Value(of), 1), (What::Lin(lin.clone()), -1)]));
                    return Some(Term { lin, of, why });
                }
                self.choice(c, of, a, b)
            }
            _ => {
                let (op, x, y) = Op::of(e)?;
                let (a, b) = (self.term(x)?, self.term(y)?);
                let of = self.trace.term(|| TermNode::Op(op, a.of, b.of));
                match op {
                    Op::Add => self.sum(of, a, b, 1),
                    Op::Sub => self.sum(of, a, b, -1),
                    Op::Mul => self.product(of, a, b),
                    Op::Div => self.divide(of, a, b, false),
                    Op::Rem => self.divide(of, a, b, true),
                    _ => self.on_bits(op, of, a, b),
                }
            }
        }
    }

    /// The facts for the bounds of a term that is an unknown or has an operation.
    fn range_of(&mut self, of: Tid) -> (Id, Id) {
        (self.trace.range(of, false), self.trace.range(of, true))
    }

    /// That `2^bits` divides the value of the term `of` less what its operation gives, plus `more`.
    fn wrapping(&mut self, of: Tid, more: impl IntoIterator<Item = (Id, i128)>) -> Id {
        let own = self.trace.wrap(of);
        self.trace.divides(self.bits, || [(own, 1)].into_iter().chain(more))
    }

    /// The value of the term `of`, for which `2^bits` divides the difference to a number, as `by` says, that `found` is about.
    fn valued(&mut self, of: Tid, by: Id, found: Found) -> Term {
        let Found { lin, why, low, high } = found;
        if !self.trace.on {
            return Term { lin, of, why: PLAIN };
        }
        let (least, most) = self.range_of(of);
        let x = What::Sum(vec![(What::Value(of), 1), (What::Lin(lin.clone()), -1)]);
        let why = self.close(self.bits, [(by, 1), (why, 1)], [(most, 1), (low, 1)], [(least, 1), (high, 1)], || x);
        Term { lin, of, why }
    }

    /// The value of `if c { a } else { b }`, which is that of `a` when `c` holds and that of `b` otherwise.
    fn choice(&mut self, c: &Fact, of: Tid, a: Term, b: Term) -> Option<Term> {
        let ((alo, ahi), (blo, bhi)) = (self.range(&a.lin), self.range(&b.lin));
        let mut bound = |greatest: bool| {
            if !self.trace.on {
                return PLAIN;
            }
            let sign: i128 = if greatest { 1 } else { -1 };
            let [x, y] = [&a, &b].map(|t| {
                let mut parts = self.range_parts(&t.lin, greatest);
                parts.push((t.why, sign));
                parts
            });
            self.trace.add(|| Node::Either(of, greatest, x, y))
        };
        // The `if` with the forms for its arms is the same.
        let whys = (bound(false), bound(true));
        let same =
            if a.why == PLAIN && b.why == PLAIN { PLAIN } else { self.trace.add(|| Node::Same(What::Inner(of), vec![a.why, b.why])) };
        let whys = (self.trace.sum(|| [(whys.0, 1), (same, 1)]), self.trace.sum(|| [(whys.1, 1), (same, -1)]));
        let what = || What::If(Rc::new(c.clone()), a.lin.clone(), b.lin.clone());
        let key = Key::If(c.clone(), a.lin.clone(), b.lin.clone());
        let (x, fixed) = self.unknown(key, (alo.min(blo), ahi.max(bhi)), whys, what)?;
        let why = self.trace.sum(|| [(same, 1), (fixed, 1)]);
        let mut alts = Vec::new();
        for (value, y) in [(true, &a), (false, &b)] {
            let mut at = 0;
            let known = match when(self.bits, c, value) {
                Some(f) => self.form(&f, &mut at)?,
                None => None,
            };
            // The value less the arm is 0.
            let how = How::Piece(at, said([(why, -1), (y.why, 1)]));
            let same = x.add_scaled(&y.lin, -1).map(|l| Con::Eq(l, how));
            alts.push(Con::All(known.into_iter().chain(same).collect()));
        }
        let either = self.trace.add(|| Node::Choice(of));
        self.defs.split(Split::new(alts, ALWAYS, either), &mut self.trace);
        Some(Term { lin: x, of, why })
    }

    /// The variable for `key`, whose value lies within the bounds, or its value when they leave
    /// only one. With it comes the fact that the variable less that is 0.
    fn unknown(&mut self, key: Key, bounds: (i128, i128), whys: (Id, Id), what: impl FnOnce() -> What) -> Option<(Lin, Id)> {
        let v = self.var(key, bounds, whys, what)?;
        Some(self.fixed(v))
    }

    /// The variable, or its value when the bounds leave only one, and that it is that.
    fn fixed(&mut self, v: usize) -> (Lin, Id) {
        let i = &self.info[v];
        if i.lo != i.hi {
            return (Lin::var(v), PLAIN);
        }
        let (k, low, high) = (i.lo, i.lo_why, i.hi_why);
        let is = || What::Lin(Lin { terms: [(v, 1)].into(), k: k.saturating_neg() });
        (Lin::constant(k), self.trace.between([(high, 1)], [(low, 1)], is))
    }

    /// `whys` are the facts for the bounds: `lo` less the variable is at most 0, and the variable less `hi`.
    fn var(&mut self, key: Key, (lo, hi): (i128, i128), whys: (Id, Id), what: impl FnOnce() -> What) -> Option<usize> {
        if let Some(&v) = self.vars.get(&key) {
            let i = &mut self.info[v];
            if clip(lo) > i.lo {
                (i.lo, i.lo_why) = (clip(lo), whys.0);
            }
            if clip(hi) < i.hi {
                (i.hi, i.hi_why) = (clip(hi), whys.1);
            }
            return Some(v);
        }
        if self.info.len() >= MAX_VARS {
            return None;
        }
        let v = self.info.len();
        self.info.push(Info {
            lo: clip(lo),
            hi: clip(hi),
            lo_deps: ALWAYS,
            hi_deps: ALWAYS,
            lo_why: whys.0,
            hi_why: whys.1,
            res: Poly::var(v),
            res_why: PLAIN,
            made: PLAIN,
        });
        self.trace.var(what);
        self.vars.insert(key, v);
        if self.min <= lo && hi <= self.max {
            self.known.insert(Poly::var(v), Known { lin: Lin::var(v), why: PLAIN, low: whys.0, high: whys.1 });
        }
        Some(v)
    }

    /// The variable for `key`, whose value is that of `l`, which lies within the bounds, as `whys` say, and that it less `l` is 0. What the
    /// key means less `l` is 0, as `why` says.
    fn named(&mut self, key: Key, l: &Lin, bounds: (i128, i128), whys: (Id, Id), why: Id) -> Option<(Lin, Id)> {
        let what = What::Name(Box::new(What::Lin(l.clone())));
        let made = match self.vars.get(&key) {
            Some(v) => self.info[*v].made,
            None => {
                let named = self.trace.add(|| Node::Named(what.clone()));
                self.trace.sum(|| [(named, 1), (why, -1)])
            }
        };
        let is = self.trace.sum(|| [(made, 1), (why, 1)]);
        let whys = (self.trace.sum(|| [(whys.0, 1), (is, -1)]), self.trace.sum(|| [(whys.1, 1), (is, 1)]));
        let v = self.var(key, bounds, whys, || what)?;
        self.info[v].made = made;
        if self.info[v].res == Poly::var(v) {
            if let Some(p) = self.residue(l).filter(|p| !p.mentions(v)) {
                let own = self.residue_why(l);
                self.info[v].res = p;
                self.info[v].res_why = self.trace.divides(self.bits, || [(is, 1), (own, 1)]);
            }
        }
        self.defs.is_zero(Lin::var(v).add_scaled(l, -1), is);
        Some((Lin::var(v), is))
    }

    fn wrap(&self, x: i128) -> Option<i128> {
        wrap(x, self.min, self.modulus)
    }

    /// The value of `l` modulo `2^bits`.
    fn residue(&self, l: &Lin) -> Option<Poly> {
        // Truncating to 64 bits is the residue modulo 2^64 for negative numbers too.
        let mut p = Poly::constant(l.k as u64, self.mask);
        for &(v, a) in &l.terms {
            p = p.and_scaled(&self.info[v].res, a as u64, self.mask)?;
        }
        Some(p)
    }

    /// Remembers that everything with the residue `p` has the wrapped value of `l`, and
    /// makes forms that share a residue equal.
    fn learn(&mut self, p: Poly, l: Known) {
        if let Some(old) = self.known.get(&p) {
            if old.lin != l.lin {
                let old = old.clone();
                let lin = old.lin.add_scaled(&l.lin, -1);
                let why = match &lin {
                    Some(x) => {
                        self.close(self.bits, [(old.why, 1), (l.why, -1)], [(old.high, 1), (l.low, 1)], [(l.high, 1), (old.low, 1)], || {
                            What::Lin(x.clone())
                        })
                    }
                    None => PLAIN,
                };
                self.defs.is_zero(lin, why);
            }
            return;
        }
        self.known.insert(p, l);
    }

    /// The smallest and the largest value of `l` within the bounds.
    fn range(&self, l: &Lin) -> (i128, i128) {
        let (mut lo, mut hi) = (clip(l.k), clip(l.k));
        for &(v, a) in &l.terms {
            let i = &self.info[v];
            let (x, y) = if a > 0 { (i.lo, i.hi) } else { (i.hi, i.lo) };
            let (x, y) = (scale_bound(a, x), scale_bound(a, y));
            lo = if is_infinite(lo) || is_infinite(x) { INF.saturating_neg() } else { clip(lo.saturating_add(x)) };
            hi = if is_infinite(hi) || is_infinite(y) { INF } else { clip(hi.saturating_add(y)) };
        }
        (lo, hi)
    }

    /// The facts for the bounds of `l` as [`Solver::range`] finds them, each at most 0.
    fn range_whys(&mut self, l: &Lin) -> (Id, Id) {
        let (low, high) = (self.range_parts(l, false), self.range_parts(l, true));
        (self.trace.most(|| low), self.trace.most(|| high))
    }

    fn sum(&mut self, of: Tid, a: Term, b: Term, sign: i128) -> Option<Term> {
        let by = self.wrapping(of, [(a.why, 1), (b.why, sign)]);
        let found = match a.lin.add_scaled(&b.lin, sign) {
            Some(exact) => self.fit(exact, of, by)?,
            None => {
                let p = self.residue(&a.lin).zip(self.residue(&b.lin));
                let p = p.and_then(|(p, q)| p.add_scaled(&q, sign as u64, self.mask));
                let (x, y) = (self.residue_why(&a.lin), self.residue_why(&b.lin));
                let own = self.trace.divides(self.bits, || [(x, 1), (y, sign)]);
                // None: numbers this large come only from extreme literals.
                self.wrapped(p?, own, of, by)?
            }
        };
        Some(self.valued(of, by, found))
    }

    /// The wrapped value with the residue `p` of a number `x`: `2^bits` divides `x - p`, as `own` says, and the value of the term `of` less
    /// `x`, as `by` does. What is found is about `x`.
    fn wrapped(&mut self, p: Poly, own: Id, of: Tid, by: Id) -> Option<Found> {
        if let Some(c) = p.as_const() {
            return Some(Found { lin: Lin::constant(self.wrap(i128::from(c))?), why: own, low: PLAIN, high: PLAIN });
        }
        if let Some(l) = self.known.get(&p).cloned() {
            let why = self.trace.divides(self.bits, || [(own, 1), (l.why, -1)]);
            return Some(Found { lin: l.lin, why, low: l.low, high: l.high });
        }
        let (whys, before) = (self.range_of(of), self.info.len());
        let v = self.var(Key::Wrap(p.clone()), (self.min, self.max), whys, || What::Value(of))?;
        if v == before {
            self.info[v].made = self.trace.divides(self.bits, || [(by, 1), (own, 1)]);
        }
        let made = self.info[v].made;
        if self.info[v].res == Poly::var(v) && !p.mentions(v) {
            self.info[v].res = p.clone();
            self.info[v].res_why = made;
        }
        let whys = self.width_of_var(v);
        self.learn(p, Known { lin: Lin::var(v), why: made, low: whys.0, high: whys.1 });
        let why = self.trace.divides(self.bits, || [(own, 1), (made, -1)]);
        Some(Found { lin: Lin::var(v), why, low: whys.0, high: whys.1 })
    }

    /// The width of a variable that is the value of a term.
    fn width_of_var(&mut self, v: usize) -> (Id, Id) {
        match self.trace.vars.get(v) {
            Some(What::Value(of)) => {
                let of = *of;
                self.range_of(of)
            }
            _ => (self.info[v].lo_why, self.info[v].hi_why),
        }
    }

    /// The value of the term `of`, which is a variable of its own for its operation on some forms: `key`. `2^bits` divides the value less a
    /// number that these forms determine, as `by` says. What is found is about that number.
    fn alone(&mut self, key: Key, of: Tid, by: Id) -> Option<Found> {
        let (whys, before) = (self.range_of(of), self.info.len());
        let v = self.var(key, (self.min, self.max), whys, || What::Value(of))?;
        if v == before {
            self.info[v].made = by;
        }
        let made = self.info[v].made;
        let (low, high) = self.width_of_var(v);
        let (lin, fixed) = self.fixed(v);
        let why = self.trace.divides(self.bits, || [(made, -1), (fixed, 1)]);
        let (low, high) = (self.trace.sum(|| [(low, 1), (fixed, 1)]), self.trace.sum(|| [(high, 1), (fixed, -1)]));
        Some(Found { lin, why, low, high })
    }

    /// The wrapped value of `exact`: itself when it provably stays in range, otherwise a
    /// variable. `2^bits` divides the value of the term `of` less `exact`, as `by` says.
    fn fit(&mut self, exact: Lin, of: Tid, by: Id) -> Option<Found> {
        if let Some(c) = exact.as_const() {
            return Some(Found { lin: Lin::constant(self.wrap(c)?), why: PLAIN, low: PLAIN, high: PLAIN });
        }
        if let Some(l) = self.fits.get(&exact) {
            return Some(l.clone());
        }
        let l = self.fit_new(&exact, of, by)?;
        self.fits.insert(exact, l.clone());
        Some(l)
    }

    fn fit_new(&mut self, exact: &Lin, of: Tid, by: Id) -> Option<Found> {
        let p = self.residue(exact);
        let own = self.residue_why(exact);
        let constant = p.as_ref().and_then(Poly::as_const).and_then(|c| self.wrap(i128::from(c)));
        let (lo, hi) = self.range(exact);
        let mut fits = self.min <= lo && hi <= self.max;
        let mut whys = self.range_whys(exact);
        // A form in one variable gains little: propagation already bounds that variable.
        if !fits && (exact.terms.len() > 1 || self.products.contains_key(&exact.terms[0].0)) {
            if let Some(better) = self.in_range_by_refutation(exact, lo, hi)? {
                fits = true;
                whys = (better.0.unwrap_or(whys.0), better.1.unwrap_or(whys.1));
            }
        }
        let (low, high) = whys;
        if fits {
            if let Some(p) = p {
                self.learn(p, Known { lin: exact.clone(), why: own, low, high });
            }
            // The number of wraps that an earlier round, which did not know this, gave it.
            if let Some(q) = self.vars.get(&Key::Quot(exact.clone())).copied() {
                let (below, above) = self.around(exact);
                let bounds = (
                    self.trace.tight(Tight::By(self.modulus), || [(above, 1), (low, 1)]),
                    self.trace.tight(Tight::By(self.modulus), || [(below, 1), (high, 1)]),
                );
                let i = &mut self.info[q];
                if i.lo < 0 {
                    (i.lo, i.lo_why) = (0, bounds.0);
                }
                if i.hi > 0 {
                    (i.hi, i.hi_why) = (0, bounds.1);
                }
            }
            if let Some(c) = constant {
                let less = exact.plus(c.checked_neg()?);
                let x = less.clone().map_or(What::Value(of), What::Lin);
                let why = self.close(self.bits, [(own, 1)], [(high, 1)], [(low, 1)], || x);
                self.defs.is_zero(less, why);
                return Some(Found { lin: Lin::constant(c), why: own, low: PLAIN, high: PLAIN });
            }
            return Some(Found { lin: exact.clone(), why: PLAIN, low, high });
        }
        self.open = true;
        let value = match p {
            Some(p) => self.wrapped(p, own, of, by)?,
            None => self.alone(Key::WrapLin(exact.clone()), of, by)?,
        };
        if self.link && !is_infinite(lo) && !is_infinite(hi) {
            // value = exact - m q for the integer q that brings `exact` into range.
            let m = self.modulus;
            let q_lo = div_ceil(lo.checked_sub(self.max)?, m)?;
            let q_hi = div_floor(hi.checked_sub(self.min)?, m)?;
            // m q - (exact - min) <= 0, and exact - min - m q - (m - 1) <= 0
            let (below, above) = self.around(exact);
            let bounds =
                (self.trace.tight(Tight::By(m), || [(above, 1), (low, 1)]), self.trace.tight(Tight::By(m), || [(below, 1), (high, 1)]));
            let min = self.min;
            let what = What::Floor(Box::new(What::Lin(exact.plus(min.checked_neg()?)?)), self.bits);
            let q = self.var(Key::Quot(exact.clone()), (q_lo, q_hi), bounds, || what)?;
            let def = value.lin.add_scaled(exact, -1).and_then(|d| d.add_scaled(&Lin::var(q), m));
            let why = match &def {
                // exact - value is a multiple, and both value and exact - m q are of the width.
                Some(x) => self.close(self.bits, [(value.why, -1)], [(value.high, 1), (below, 1)], [(value.low, 1), (above, 1)], || {
                    What::Lin(x.clone())
                }),
                None => PLAIN,
            };
            self.defs.is_zero(def, why);
        }
        Some(value)
    }

    /// For `q = floor((exact - min) / m)`, the number of times that `exact` wraps: `m q - (exact - min) <= 0` and
    /// `exact - min - m q - (m - 1) <= 0`.
    fn around(&mut self, exact: &Lin) -> (Id, Id) {
        let from = exact.plus(self.min.saturating_neg());
        let block = self.trace.add(|| match from {
            Some(from) => Node::Floor(What::Lin(from), self.bits),
            None => Node::Missing,
        });
        (self.trace.piece(block, 0), self.trace.piece(block, 1))
    }

    /// Whether the constraints show that `l`, whose range by intervals is `lo..=hi`, stays
    /// within the width: they refute `l >= max + 1` (if `hi > max`) and `l <= min - 1`
    /// (if `lo < min`). See `implied`. The facts are that `l` is at least the least number and at most the greatest, where these were asked.
    #[allow(clippy::type_complexity)]
    fn in_range_by_refutation(&mut self, l: &Lin, lo: i128, hi: i128) -> Option<Option<(Option<Id>, Option<Id>)>> {
        let mut queries = Vec::new();
        if hi > self.max {
            // max + 1 - l <= 0
            queries.push(l.scale(-1).and_then(|n| n.plus(self.max.checked_add(1)?)));
        }
        if lo < self.min {
            // l - (min - 1) <= 0
            queries.push(l.plus(1i128.checked_sub(self.min)?));
        }
        let Some(qs) = queries.into_iter().collect::<Option<Vec<_>>>() else { return Some(None) };
        let Some(whys) = self.implied(&qs)? else { return Some(None) };
        let mut whys = whys.into_iter();
        let high = if hi > self.max { whys.next() } else { None };
        let low = if lo < self.min { whys.next() } else { None };
        Some(Some((low, high)))
    }

    /// Whether each of the constraints `qs` (`q <= 0`) is refuted together with
    /// the previous round's constraints and the current bounds, all of which hold under
    /// any assignment being refuted: then that assignment satisfies `q >= 1` for each, which are the facts that come back.
    /// `Some(None)` when it does not, or gives up within its own work limits (`None`
    /// only when the whole budget is spent).
    fn implied(&mut self, qs: &[Lin]) -> Option<Option<Vec<Id>>> {
        let before = self.fit.left();
        let implied = self.implied_within(qs);
        self.open |= implied.is_none();
        self.budget.charge(usize::try_from(before.saturating_sub(self.fit.left())).ok()?)?;
        Some(implied)
    }

    fn implied_within(&mut self, qs: &[Lin]) -> Option<Vec<Id>> {
        if self.fit_queries >= MAX_FIT_QUERIES || self.fit.spent() {
            return None;
        }
        let mut prev = self.prev.take()?;
        self.fit_queries = self.fit_queries.saturating_add(1);
        // Giving up on a query is not giving up on the proof.
        let mut whys = Vec::new();
        let implied = qs.iter().all(|q| {
            let mark = prev.mark();
            let assumed = self.trace.add(|| Node::Assume);
            let own = self.trace.piece(assumed, 0);
            let _ = prev.add(Row::always(q.clone(), own), &mut self.fit, &mut self.trace);
            let answer = prev.solve(&mut self.fit, &mut self.trace);
            prev.undo(&mark);
            let Some(Answer::Absurd(_, why)) = answer else { return false };
            // The bounds do not know it, and the terms may not say it again: q >= 1.
            let cut = self.trace.add(|| Node::Cut(q.clone()));
            let left = self.trace.add(|| Node::Left(cut, vec![(0, assumed, why.0)]));
            let is = self.trace.piece(left, 0);
            whys.push(is);
            self.defs.is_at_most_zero(q.scale(-1).and_then(|n| n.plus(1)), is);
            true
        });
        self.prev = Some(prev);
        implied.then_some(whys)
    }

    /// Whether the value of `a` is shown to be at least `k`: by its bounds, or, for a form
    /// in two or more variables, by refuting `a <= k - 1`. The fact is that a number that is at least `k`, less `a`, is at most 0.
    fn at_least(&mut self, a: &Lin, k: i128) -> Option<Option<Id>> {
        let (lo, hi) = self.range(a);
        if lo >= k || hi < k || a.terms.len() < 2 {
            self.open |= lo < k;
            if lo < k {
                return Some(None);
            }
            let parts = self.range_parts(a, false);
            return Some(Some(self.trace.most(|| parts)));
        }
        match a.plus(1i128.checked_sub(k)?) {
            Some(q) => Some(self.implied(&[q])?.and_then(|w| w.first().copied())),
            None => Some(None),
        }
    }

    // ---- products ----

    fn product(&mut self, of: Tid, a: Term, b: Term) -> Option<Term> {
        let more = self.product_whys(&a, &b);
        let by = self.wrapping(of, more);
        let found = self.multiplied(of, by, &a.lin, &b.lin)?;
        Some(self.valued(of, by, found))
    }

    /// The value of the term `of`, which is congruent to the product of the forms, as `by` says.
    fn multiplied(&mut self, of: Tid, by: Id, a: &Lin, b: &Lin) -> Option<Found> {
        if let Some(exact) = self.exact_product(a, b) {
            return self.fit(exact, of, by);
        }
        self.open = true;
        let residues = self.residue(a).zip(self.residue(b));
        match residues.and_then(|(p, q)| Some((p.mul(&q, self.mask)?, p))) {
            Some((p, first)) => {
                let (x, y) = (self.residue_why(a), self.residue_why(b));
                let own = self.product_residue(x, Factor::Lin(b.clone()), y, first);
                self.wrapped(p, own, of, by)
            }
            None => {
                let (a, b) = (a.clone(), b.clone());
                let key = if a <= b { Key::WrapProduct(a, b) } else { Key::WrapProduct(b, a) };
                self.alone(key, of, by)
            }
        }
    }

    /// `2^bits` divides `a b - p q`, when it divides `a - p`, as `x` says, and `b - q`, as `y` does.
    fn product_residue(&mut self, x: Id, b: Factor, y: Id, p: Poly) -> Id {
        let one = if x == PLAIN { PLAIN } else { self.trace.add(|| Node::Times(x, b)) };
        let other = if y == PLAIN { PLAIN } else { self.trace.add(|| Node::Times(y, Factor::Poly(p))) };
        self.trace.divides(self.bits, || [(one, 1), (other, 1)])
    }

    /// The product of the values of two forms over the integers, if it is not too large.
    fn exact_product(&mut self, a: &Lin, b: &Lin) -> Option<Lin> {
        match (a.as_const(), b.as_const()) {
            (Some(c), _) => b.scale(c),
            (_, Some(c)) => a.scale(c),
            _ => self.expand(a, b),
        }
    }

    /// The exact product of two forms, with a variable for each product of variables.
    fn expand(&mut self, a: &Lin, b: &Lin) -> Option<Lin> {
        if a.terms.len().saturating_mul(b.terms.len()) > MAX_EXPANDED {
            return None;
        }
        let mut sum = a.scale(b.k)?.add_scaled(&Lin { terms: b.terms.clone(), k: 0 }, a.k)?;
        for &(v, x) in &a.terms {
            for &(w, y) in &b.terms {
                let p = self.product_var(v, w)?;
                sum = sum.add_scaled(&Lin::var(p), x.checked_mul(y)?)?;
            }
        }
        Some(sum)
    }

    /// The variable for the exact product of two variables.
    fn product_var(&mut self, v: usize, w: usize) -> Option<usize> {
        let vs = self.factorised(v, w);
        if vs.len() > MAX_DEGREE {
            return None;
        }
        let bounds = product_bounds(&self.info, &vs);
        if is_infinite(bounds.0) && is_infinite(bounds.1) {
            return None;
        }
        let whys = corners(&mut self.trace, &self.info, &vs);
        let p = self.var(Key::Product(vs.clone()), bounds, whys, || What::Product(vs.clone()))?;
        if self.products.insert(p, vs).is_none() {
            let res = self.info[v].res.mul(&self.info[w].res, self.mask);
            if let Some(r) = res.filter(|r| !r.mentions(p)) {
                let (x, y, first) = (self.info[v].res_why, self.info[w].res_why, self.info[v].res.clone());
                self.info[p].res_why = self.product_residue(x, Factor::Lin(Lin::var(w)), y, first);
                self.info[p].res = r;
            }
        }
        Some(p)
    }

    // ---- division ----

    /// The quotient (or, if `rem`, the remainder) of the values of `a` and `b`, truncating
    /// toward zero (`MIN / -1` wraps to `MIN`).
    fn divide(&mut self, of: Tid, a: Term, b: Term, rem: bool) -> Option<Term> {
        // The quotient or remainder of the two forms, and that the value of the term is congruent to it.
        let whole = || if rem { What::Remainder(a.lin.clone(), b.lin.clone()) } else { What::Quotient(a.lin.clone(), b.lin.clone()) };
        let same =
            if a.why == PLAIN && b.why == PLAIN { PLAIN } else { self.trace.add(|| Node::Same(What::Inner(of), vec![a.why, b.why])) };
        let by = self.wrapping(of, vec![(same, 1)]);
        let found = self.divided(of, by, &a, &b.lin, rem, &whole)?;
        Some(self.valued(of, by, found))
    }

    /// The quotient or the remainder of the form of `a` by `b`: `whole`.
    fn divided(&mut self, of: Tid, by: Id, a: &Term, b: &Lin, rem: bool, whole: &dyn Fn() -> What) -> Option<Found> {
        let whole_a = self.width_of(a);
        let a = &a.lin;
        let less = |lin: &Lin| What::Sum(vec![(whole(), 1), (What::Lin(lin.clone()), -1)]);
        let pair = |a: &Lin, b: &Lin| (a.clone(), b.clone());
        match (a.as_const(), b.as_const(), rem) {
            (_, Some(1 | -1), true) => {
                // |r| <= |b| - 1
                let lin = Lin::constant(0);
                let block = self.divide_block(a, b, PLAIN);
                let (high, low) = (self.trace.piece(block, 1), self.trace.piece(block, 2));
                let why = self.trace.between([(high, 1)], [(low, 1)], || less(&lin));
                return Some(Found { lin, why, low: PLAIN, high: PLAIN });
            }
            (_, Some(d @ (1 | -1)), false) => {
                // a - b q - r = 0 and r = 0
                let block = self.divide_block(a, b, PLAIN);
                let [is, high, low] = [0, 1, 2].map(|n| self.trace.piece(block, n));
                let rest = What::Remainder(a.clone(), b.clone());
                let none = self.trace.between([(high, 1)], [(low, 1)], || rest);
                let why = self.trace.sum(|| [(is, d.saturating_neg()), (none, d.saturating_neg())]);
                if d == 1 {
                    return Some(Found { lin: a.clone(), why, low: whole_a.0, high: whole_a.1 });
                }
                let by = self.trace.divides(self.bits, || [(by, 1), (why, 1)]);
                let found = self.fit(a.scale(-1)?, of, by)?;
                let why = self.trace.divides(self.bits, || [(why, 1), (found.why, 1)]);
                return Some(Found { why, ..found });
            }
            (Some(x), Some(y), _) if y != 0 => {
                let (q, r) = (x.checked_div(y)?, x.checked_rem(y)?);
                let quotient = self.trace.add(|| Node::Divided(a.clone(), b.clone()));
                let why = if rem {
                    // r = a - b q
                    let block = self.divide_block(a, b, PLAIN);
                    let is = self.trace.piece(block, 0);
                    self.trace.sum(|| [(is, -1), (quotient, y.saturating_neg())])
                } else {
                    quotient
                };
                return Some(Found { lin: Lin::constant(if rem { r } else { q }), why, low: PLAIN, high: PLAIN });
            }
            _ => {}
        }
        let literal = b.as_const().filter(|d| *d != 0);
        let positive = match literal {
            Some(_) => PLAIN,
            None => match self.at_least(b, 1)? {
                Some(why) => why,
                // Also division by zero, of which nothing is known.
                None => return self.alone(Key::DivOpaque(rem, a.clone(), b.clone()), of, by),
            },
        };
        // The width of the result: no farther from 0 than the dividend.
        let width = |s: &mut Self, lin: &Lin, why: Id| {
            let turned = !rem && literal.is_some_and(|d| d < 0);
            let mut side = |greatest: bool| {
                let at = if greatest != turned { whole_a.1 } else { whole_a.0 };
                let own = s.trace.add(|| {
                    let (a, b) = pair(a, b);
                    if rem {
                        Node::Limit(a, b, positive, greatest, at)
                    } else {
                        Node::Bound(a, b, positive, greatest != turned, at, positive, PLAIN)
                    }
                });
                s.trace.sum(|| [(own, 1), (why, if greatest { -1 } else { 1 })])
            };
            let (low, high) = (side(false), side(true));
            Found { lin: lin.clone(), why, low, high }
        };
        // A dividend in 0 .. b is the remainder.
        if let Some(from) = self.at_least(a, 0)? {
            if let Some(room) = b.add_scaled(a, -1) {
                if let Some(less) = self.at_least(&room, 1)? {
                    let zero = Lin::constant(0);
                    let block = self.trace.add(|| Node::Unique([a, b, &zero, a].map(Lin::clone).into(), [PLAIN, from, less]));
                    let why = self.trace.piece(block, u32::from(rem));
                    return Some(width(self, if rem { a } else { &zero }, why));
                }
            }
        }
        // A dividend `b x + y` with `x >= 0` and `y` in 0 .. b has the quotient `x`.
        if let Some((x, y)) = self.cofactor(a, b) {
            let room = b.add_scaled(&y, -1);
            if let Some(room) = room {
                let mut facts = [PLAIN; 3];
                let mut all = true;
                for (fact, (l, k)) in facts.iter_mut().zip([(&x, 0), (&y, 0), (&room, 1)]) {
                    match self.at_least(l, k)? {
                        Some(why) => *fact = why,
                        None => {
                            all = false;
                            break;
                        }
                    }
                }
                if all {
                    let block = self.trace.add(|| Node::Unique([a, b, &x, &y].map(Lin::clone).into(), facts));
                    let why = self.trace.piece(block, u32::from(rem));
                    return Some(width(self, if rem { &y } else { &x }, why));
                }
            }
        }
        let (lo, hi) = self.range(a);
        let (a_low, a_high) = self.range_whys(a);
        let (b_low, b_high) = self.range_whys(b);
        let (least, most) = match literal {
            Some(d) => (d, d),
            None => {
                let (l, h) = self.range(b);
                (l.max(1), h)
            }
        };
        let b_low = if literal.is_none() && self.range(b).0 < 1 { positive } else { b_low };
        let block = self.divide_block(a, b, positive);
        let [is, below, above] = [0, 1, 2].map(|n| self.trace.piece(block, n));
        // Truncated division is monotone in the dividend for one divisor, and a positive
        // divisor only ever brings the quotient closer to zero as it grows.
        let ends = [lo.checked_div(least)?, lo.checked_div(most)?, hi.checked_div(least)?, hi.checked_div(most)?];
        let q_bounds = (ends.into_iter().min()?, ends.into_iter().max()?);
        let mut bound = |greatest: bool| {
            let up = greatest == (least > 0);
            let (a, b) = pair(a, b);
            self.trace.add(|| Node::Bound(a, b, positive, up, if up { a_high } else { a_low }, b_low, b_high))
        };
        let whys = (bound(false), bound(true));
        let q = self.var(Key::Div(a.clone(), b.clone()), q_bounds, whys, || What::Quotient(a.clone(), b.clone()))?;
        // The remainder has the sign of the dividend and is smaller than the divisor.
        let m = least.checked_abs()?.max(most.checked_abs()?).checked_sub(1)?;
        let r_bounds = (m.checked_neg()?.max(lo.min(0)), m.min(hi.max(0)));
        let mut limit = |greatest: bool| {
            // By the divisor or by the dividend, whichever says more.
            if if greatest { m <= hi.max(0) } else { m.saturating_neg() >= lo.min(0) } {
                self.trace.most(|| [(if greatest { below } else { above }, 1), (b_high, 1)])
            } else {
                let (a, b) = pair(a, b);
                self.trace.add(|| Node::Limit(a, b, positive, greatest, if greatest { a_high } else { a_low }))
            }
        };
        let whys = (limit(false), limit(true));
        let r = self.var(Key::Rem(a.clone(), b.clone()), r_bounds, whys, || What::Remainder(a.clone(), b.clone()))?;
        let (rv, qv) = (Lin::var(r), Lin::var(q));
        let product = match literal {
            Some(d) => qv.scale(d),
            None => self.expand(b, &qv),
        };
        // a - b q - r = 0
        let def = product.and_then(|w| a.add_scaled(&w, -1)).and_then(|d| d.add_scaled(&rv, -1));
        self.defs.is_zero(def, is);
        if self.info[r].res == Poly::var(r) {
            // a - b q, modulo 2^bits.
            let of_b = self.residue(b);
            let p = of_b.as_ref().and_then(|p| p.mul(&self.info[q].res, self.mask));
            let p = self.residue(a).zip(p).and_then(|(a, p)| a.add_scaled(&p, u64::MAX, self.mask));
            if let Some(p) = p.filter(|p| !p.mentions(r)) {
                let (x, y) = (self.residue_why(a), self.residue_why(b));
                let y = self.product_residue(y, Factor::Lin(qv.clone()), self.info[q].res_why, of_b.unwrap_or(Poly::var(r)));
                self.info[r].res = p;
                self.info[r].res_why = self.trace.divides(self.bits, || [(is, -1), (x, 1), (y, -1)]);
            }
        }
        let sign = if let Some(why) = self.at_least(a, 0)? {
            Some((true, why))
        } else {
            let minus = a.scale(-1);
            match minus {
                Some(m) => self.at_least(&m, 0)?.map(|why| (false, why)),
                None => None,
            }
        };
        // What holds for a dividend that is not negative, and for one that is not positive.
        let of = Rc::new(pair(a, b));
        let case = |positive_a: bool| {
            let flip = |l: Lin| if positive_a { l.scale(-1) } else { Some(l) };
            let how = |n: u32| How::Sign(of.clone(), positive, positive_a, n);
            let mut out = Vec::new();
            out.extend(flip(rv.clone()).map(|l| (l, how(0)))); // 0 <= r
            if literal.is_none() {
                out.extend(flip(qv.clone()).map(|l| (l, how(2)))); // 0 <= q
                let toward = if positive_a { 1i128 } else { -1i128 };
                // |r| <= b - 1, |r| <= |a| and |q| <= |a|
                let less = rv.scale(toward).and_then(|r| r.add_scaled(b, -1)).and_then(|l| l.plus(1));
                out.extend(less.map(|l| (l, How::Always(if positive_a { below } else { above }))));
                out.extend(rv.add_scaled(a, -1).and_then(|l| l.scale(toward)).map(|l| (l, how(1))));
                out.extend(qv.add_scaled(a, -1).and_then(|l| l.scale(toward)).map(|l| (l, how(3))));
            }
            out
        };
        match sign {
            Some((positive_a, why)) => {
                // As if it was assumed: `a >= 0`, or `a <= 0`.
                for (l, how) in case(positive_a) {
                    let why = how.with_sign(why, &mut self.trace);
                    self.defs.is_at_most_zero(Some(l), why);
                }
            }
            None => {
                let (mut above, mut below) = (case(true), case(false));
                above.extend(a.scale(-1).map(|l| (l, How::first()))); // a >= 0
                below.extend(a.plus(1).map(|l| (l, How::first()))); // a <= -1
                let all = |cs: Vec<(Lin, How)>| Con::All(cs.into_iter().map(|(l, how)| Con::Le(l, how)).collect());
                let cut = match a.scale(-1) {
                    Some(minus) => self.trace.add(|| Node::Cut(minus)),
                    None => PLAIN,
                };
                self.defs.split(Split::new(vec![all(above), all(below)], ALWAYS, cut), &mut self.trace);
            }
        }
        let v = if rem { r } else { q };
        Some(width(self, &Lin::var(v), PLAIN))
    }

    fn divide_block(&mut self, a: &Lin, b: &Lin, positive: Id) -> Id {
        self.trace.add(|| Node::Divide(a.clone(), b.clone(), positive))
    }

    /// `x` and `y` with `a = b x + y`, where `x` takes every term of `a` that is a multiple of
    /// `b`, for a positive literal or a single variable `b`; `None` when there is no such term.
    fn cofactor(&self, a: &Lin, b: &Lin) -> Option<(Lin, Lin)> {
        let mut x = Lin::constant(0);
        match (b.as_const(), b.as_var()) {
            (Some(d), _) if d > 0 => {
                for &(v, c) in &a.terms {
                    if c.checked_rem(d)? == 0 {
                        x.terms.push((v, c.checked_div(d)?));
                    }
                }
                x.k = a.k.checked_div_euclid(d)?;
            }
            (_, Some(w)) => {
                for &(v, c) in &a.terms {
                    if v == w {
                        x = x.plus(c)?;
                    } else if let Some(vs) = self.products.get(&v).filter(|vs| vs.contains(&w)) {
                        let mut rest = vs.clone();
                        rest.remove(rest.iter().position(|u| *u == w)?);
                        let rest = match rest.as_slice() {
                            [u] => *u,
                            _ => *self.vars.get(&Key::Product(rest))?,
                        };
                        x = x.add_scaled(&Lin::var(rest), c)?;
                    }
                }
            }
            _ => return None,
        }
        if x.terms.is_empty() {
            return None;
        }
        let y = a.add_scaled(&self.product_of(b, &x)?, -1)?;
        Some((x, y))
    }
}

/// Whether `f` compares sums of unknowns and literals and nothing else.
fn is_plain(f: &Form) -> bool {
    fn plain(e: &Expr) -> bool {
        match e {
            Expr::Const(_) | Expr::Atom(_) | Expr::Flag(_) => true,
            Expr::Add(a, b) | Expr::Sub(a, b) => plain(a) && plain(b),
            _ => false,
        }
    }
    match f {
        Form::Lit(f) => plain(&f.lhs) && plain(&f.rhs),
        Form::All(fs) => fs.iter().all(is_plain),
        Form::Any(_) => false,
    }
}

/// The facts that say something, with their factors.
fn said<const N: usize>(all: [(Id, i128); N]) -> Parts {
    all.into_iter().filter(|p| p.0 != PLAIN).collect()
}

/// The number of the width that begins at `min` which is congruent to `x`.
fn wrap(x: i128, min: i128, modulus: i128) -> Option<i128> {
    x.checked_sub(min)?.checked_rem_euclid(modulus)?.checked_add(min)
}

/// The product of two bounds, infinite when it is too large.
fn scale(a: i128, b: i128) -> i128 {
    if is_infinite(a) && !is_infinite(b) {
        scale_bound(b, a)
    } else {
        scale_bound(a, b)
    }
}

/// The least and the greatest product of variables, from their bounds.
fn product_bounds(info: &[Info], vs: &[usize]) -> (i128, i128) {
    let (mut lo, mut hi) = (1i128, 1i128);
    let mut i = 0usize;
    while let Some(&v) = vs.get(i) {
        let (a, b) = (info[v].lo, info[v].hi);
        // The square of a variable is not negative, whatever the sign of the variable.
        let square = vs.get(i.saturating_add(1)) == Some(&v);
        let (a, b) = if square {
            let (x, y) = (scale(a, a), scale(b, b));
            (if a <= 0 && b >= 0 { 0 } else { x.min(y) }, x.max(y))
        } else {
            (a, b)
        };
        let ends = [scale(lo, a), scale(lo, b), scale(hi, a), scale(hi, b)];
        lo = ends.into_iter().fold(INF, i128::min);
        hi = ends.into_iter().fold(INF.saturating_neg(), i128::max);
        i = i.saturating_add(if square { 2 } else { 1 });
    }
    (lo, hi)
}

/// The facts for that.
fn corners(trace: &mut Trace, info: &[Info], vs: &[usize]) -> (Id, Id) {
    if !trace.on {
        return (PLAIN, PLAIN);
    }
    let of: Vec<(usize, Id, Id)> = vs.iter().map(|v| (*v, info[*v].lo_why, info[*v].hi_why)).collect();
    (trace.add(|| Node::Corners(of.clone(), false)), trace.add(|| Node::Corners(of, true)))
}
