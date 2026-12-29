//! The translation of a problem into linear constraints, and the search for a contradiction.
//! The steps and why each is sound: the crate documentation.

use crate::form::{when, Form};
use crate::linear::{Answer, Deps, Linear, Row, ALWAYS};
use crate::num::{clip, div_ceil, div_floor, inverse, is_infinite, scale_bound, Lin, Map, Poly, Set, INF};
use crate::{Budget, Exact, Expr, Fact, Rel};
use std::collections::BTreeMap;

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
    Le(Lin),
    /// `= 0`
    Eq(Lin),
    All(Vec<Con>),
    Any(Vec<Con>),
}

/// One of `alts` holds, in every case that has made the decisions `deps`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Split {
    alts: Vec<Con>,
    deps: Deps,
}

/// Constraints that all hold: `= 0`, `<= 0`, and disjunctions in order of priority.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct System {
    eqs: Vec<Row>,
    les: Vec<Row>,
    splits: Vec<Split>,
    /// A contradiction was assumed.
    absurd: Option<Deps>,
}

impl System {
    /// Adds `c`, which holds in every case that has made the decisions `deps`.
    fn assume(&mut self, c: Con, deps: Deps) {
        match c {
            Con::Le(l) => match l.as_const() {
                Some(k) if k > 0 => self.absurd = self.absurd.or(Some(deps)),
                Some(_) => {}
                None => self.les.push(Row { lin: l, deps }),
            },
            Con::Eq(l) => match l.as_const() {
                Some(k) if k != 0 => self.absurd = self.absurd.or(Some(deps)),
                Some(_) => {}
                None => self.eqs.push(Row { lin: l, deps }),
            },
            Con::All(cs) => cs.into_iter().for_each(|c| self.assume(c, deps)),
            Con::Any(alts) => self.split(Split { alts, deps }),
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

    fn split(&mut self, mut s: Split) {
        match s.alts.len() {
            0 => self.absurd = self.absurd.or(Some(s.deps)),
            1 => self.assume(s.alts.swap_remove(0), s.deps),
            _ => self.splits.push(s),
        }
    }

    /// `l = 0`, a definition that holds in every case. Left out when its numbers are too large.
    fn is_zero(&mut self, l: Option<Lin>) {
        self.eqs.extend(l.map(Row::always));
    }

    /// The same for `l <= 0`.
    fn is_at_most_zero(&mut self, l: Option<Lin>) {
        self.les.extend(l.map(Row::always));
    }
}

struct Info {
    /// Bounds, valid for every assignment being refuted that agrees with these decisions.
    lo: i128,
    hi: i128,
    lo_deps: Deps,
    hi_deps: Deps,
    /// The value modulo `2^bits`, as a polynomial over variables.
    res: Poly,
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
    xors: Map<usize, Vec<Lin>>,
    /// A form with the wrapped value of everything that has this residue.
    known: Map<Poly, Lin>,
    /// What `fit` answered in this round.
    fits: Map<Lin, Lin>,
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
}

impl<'b> Solver<'b> {
    pub fn new(bits: u32, link: bool, budget: &'b mut Budget) -> Option<Solver<'b>> {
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
        })
    }

    /// Whether no assignment satisfies all of `facts`. `None` when the solver gives up.
    ///
    /// Each round writes the terms down with what the rounds before found out about them, and
    /// adds what it says to what they said: a term that a round reads in a simpler way, because
    /// a constraint of an earlier one allows it, no longer says that constraint.
    pub fn refute(&mut self, facts: &[Form]) -> Option<bool> {
        let mut all = System::default();
        let mut seen: Set<(bool, Lin)> = Set::default();
        // Whether the last round found bounds that it did not have yet when it multiplied
        // constraints and asked for their products.
        let mut better = false;
        // Whether `self.prev` has every constraint of `all`.
        let mut current = false;
        let all_plain = facts.iter().all(is_plain);
        // The plain comparisons first, so that the bounds they give are known when the
        // products and quotients are translated.
        for round in 0..=ROUNDS {
            self.fits.clear();
            self.open = false;
            let mut sys = System::default();
            for f in facts.iter().filter(|f| round > 0 || is_plain(f)) {
                if let Some(c) = self.form(f)? {
                    sys.assume(c, ALWAYS);
                }
            }
            sys.absorb(std::mem::take(&mut self.defs), &mut Set::default());
            let new = all.absorb(sys, &mut seen);
            current &= !new;
            if self.contradictory(&all)? {
                return Some(true);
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
            let prev = Linear::new(eqs, les, self.budget)?;
            if products != Answer::Open || self.propagate(&[], &prev.bounds())? != Answer::Open {
                return Some(true);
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
        Some(matches!(self.search(all, linear)?, Answer::Absurd(_)))
    }

    /// Equal operands give equal values: for two variables whose keys are the same operation of
    /// forms that `known` shows to be equal, adds that they are equal to the definitions.
    /// Whether there were any that `known` does not say.
    fn congruences(&mut self, known: &Linear) -> Option<bool> {
        let mut keys: Vec<(usize, &Key)> = self.vars.iter().map(|(k, v)| (*v, k)).collect();
        keys.sort_unstable_by_key(|k| k.0);
        let mut first: Map<Key, usize> = Map::default();
        let mut found = Vec::new();
        for (v, key) in keys {
            let mut same = |l: &Lin| {
                // Out of steps: the next charge says so.
                let _ = self.budget.charge(l.terms.len());
                known.reduced(&Row::always(l.clone())).map(|r| r.lin)
            };
            let Some(key) = key.with(&mut same) else { continue };
            match first.get(&key) {
                Some(u) => found.extend(Lin::var(*u).add_scaled(&Lin::var(v), -1)),
                None => {
                    first.insert(key, v);
                }
            }
        }
        found.retain(|l| known.reduced(&Row::always(l.clone())).is_none_or(|r| r.lin.as_const() != Some(0)));
        let any = !found.is_empty();
        self.defs.eqs.extend(found.into_iter().map(Row::always));
        Some(any)
    }

    fn bounds(&self) -> Vec<(i128, i128)> {
        self.info.iter().map(|i| (i.lo, i.hi)).collect()
    }

    /// Whether the bounds already show that nothing satisfies `sys`, after tightening them.
    fn contradictory(&mut self, sys: &System) -> Option<bool> {
        Some(sys.absurd.is_some() || self.propagate(&sys.eqs, &sys.les)? != Answer::Open)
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
                        let product = self.product_of(&e.lin, &Lin::var(w)).map(|lin| Row { lin, deps: e.deps });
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
                    les.extend(product.map(|lin| Row { lin, deps: f.deps | g.deps }));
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
                    let (a, z) = match c.terms.as_slice() {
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
    /// they say more than that it is a number of the width, and constraints of `les`.
    fn factors(&mut self, v: usize, les: &[Row]) -> Option<Vec<Row>> {
        let i = &self.info[v];
        let mut out = Vec::new();
        if i.lo > self.min && i.lo.checked_abs()? <= MAX_FACTOR {
            out.extend(Lin::var(v).plus(i.lo.checked_neg()?).map(|lin| Row { lin, deps: i.lo_deps }));
        }
        if i.hi < self.max && i.hi.checked_abs()? <= MAX_FACTOR {
            out.push(Row { lin: Lin { terms: vec![(v, -1)], k: i.hi }, deps: i.hi_deps });
        }
        self.budget.charge(les.len())?;
        let mut near: Vec<&Row> = les.iter().filter(|c| c.lin.coef(v) != 0 && (2..=4).contains(&c.lin.terms.len())).collect();
        near.sort_by_key(|c| c.lin.terms.len());
        out.extend(near.into_iter().filter_map(|c| Some(Row { lin: c.lin.scale(-1)?, deps: c.deps })));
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
            for i in 0..self.info.len() {
                if self.info[i].res.mentions(v) {
                    self.budget.charge(self.info[i].res.terms.len())?;
                    // A residue that becomes too large stays as it was, which is also right.
                    if let Some(r) = self.info[i].res.replace(v, &by, self.mask) {
                        let value = r.as_const().map(i128::from);
                        let i = &mut self.info[i];
                        i.res = r;
                        // A number of the width with a known residue is known.
                        if let (Some(c), true) = (value, self.min <= i.lo && i.hi <= self.max) {
                            let c = wrap(c, self.min, self.modulus)?;
                            (i.lo, i.hi) = (i.lo.max(c), i.hi.min(c));
                        }
                    }
                }
            }
        }
        if any {
            let known = std::mem::take(&mut self.known);
            let mut forms: Vec<Lin> = known.into_values().collect();
            forms.sort_unstable();
            for l in forms {
                if let Some(p) = self.residue(&l) {
                    self.learn(p, &l);
                }
            }
        }
        Some(any)
    }

    // ---- facts ----

    /// What `f` says about the values of its terms. `None` inside when it says nothing that
    /// the solver can use.
    fn form(&mut self, f: &Form) -> Option<Option<Con>> {
        Some(match f {
            Form::Lit(f) => self.fact(f)?,
            Form::All(ps) => {
                let mut out = Vec::new();
                for p in ps {
                    out.extend(self.form(p)?);
                }
                Some(Con::All(out))
            }
            Form::Any(ps) => {
                let mut out = Vec::new();
                for p in ps {
                    match self.form(p)? {
                        Some(c) => out.push(c),
                        // An alternative without content may always hold.
                        None => return Some(None),
                    }
                }
                Some(Con::Any(out))
            }
        })
    }

    fn fact(&mut self, f: &Fact) -> Option<Option<Con>> {
        let (lhs, rhs) = (self.term(&f.lhs)?, self.term(&f.rhs)?);
        if let Rel::Fits(op) = f.rel {
            return self.fits(op, lhs, rhs, f.holds);
        }
        // Every number here is a value of the width with small coefficients, or the form is
        // left out.
        let Some(d) = lhs.add_scaled(&rhs, -1) else { return Some(None) };
        let c = match (f.rel, f.holds) {
            (Rel::Eq, holds) => {
                // Two values of the width are equal exactly when they are modulo 2^bits.
                if let Some(p) = self.residue(&d) {
                    let differ = match p.terms.split_first() {
                        None => Some(false),
                        // Every term but the constant is a multiple of a power of two that
                        // the constant is not a multiple of.
                        Some(((m, k), rest)) if m.is_empty() => {
                            let rest = Poly { terms: rest.to_vec() };
                            (rest.trailing_zeros() > k.trailing_zeros()).then_some(true)
                        }
                        _ => None,
                    };
                    match differ {
                        Some(differ) if differ == holds => return Some(Some(Con::Any(vec![]))),
                        // True, and the forms may still say how the variables are related.
                        Some(false) => return Some(Some(Con::Eq(d))),
                        Some(true) => return Some(Some(Con::All(vec![]))),
                        None => {}
                    }
                }
                if holds {
                    Some(Con::Eq(d))
                } else {
                    // d + 1 <= 0 or -d + 1 <= 0
                    let above = d.scale(-1).and_then(|n| n.plus(1));
                    d.plus(1).zip(above).map(|(a, b)| Con::Any(vec![Con::Le(a), Con::Le(b)]))
                }
            }
            (Rel::Le, true) => Some(Con::Le(d)),                                  // d <= 0
            (Rel::Lt, true) => d.plus(1).map(Con::Le),                            // d <= -1
            (Rel::Le, false) => d.scale(-1).and_then(|n| n.plus(1)).map(Con::Le), // d >= 1
            (Rel::Lt, false) => d.scale(-1).map(Con::Le),                         // d >= 0
            (Rel::Fits(_), _) => None,
        };
        Some(c)
    }

    /// That the exact result of `op` on the values of `a` and `b` is in the range of the width, or
    /// (not `holds`) that it is not.
    fn fits(&mut self, op: Exact, a: Lin, b: Lin, holds: bool) -> Option<Option<Con>> {
        let exact = match op {
            Exact::Add => a.add_scaled(&b, 1),
            Exact::Sub => a.add_scaled(&b, -1),
            Exact::Mul => self.exact_product(&a, &b),
        };
        let Some(l) = exact else { return Some(None) };
        let sides = if holds {
            // l <= max and min <= l
            (l.plus(self.max.checked_neg()?), l.scale(-1).and_then(|n| n.plus(self.min)))
        } else {
            // max + 1 <= l or l <= min - 1
            (l.scale(-1).and_then(|n| n.plus(self.max.checked_add(1)?)), l.plus(1i128.checked_sub(self.min)?))
        };
        Some(match sides {
            (Some(x), Some(y)) if holds => Some(Con::All(vec![Con::Le(x), Con::Le(y)])),
            (Some(x), Some(y)) => Some(Con::Any(vec![Con::Le(x), Con::Le(y)])),
            _ => None,
        })
    }

    // ---- terms ----

    /// A linear form equal to the wrapped value of `e`.
    fn term(&mut self, e: &Expr) -> Option<Lin> {
        self.budget.charge(1)?;
        match e {
            Expr::Const(c) => Some(Lin::constant(self.wrap(i128::from(*c))?)),
            Expr::Atom(a) => self.unknown(Key::Atom(*a), (self.min, self.max)),
            Expr::Flag(a) => self.unknown(Key::Flag(*a), (0, 1)),
            Expr::Add(a, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                self.sum(&a, &b, 1)
            }
            Expr::Sub(a, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                self.sum(&a, &b, -1)
            }
            Expr::Mul(a, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                self.product(a, b)
            }
            Expr::Div(a, b) | Expr::Rem(a, b) => {
                let rem = matches!(e, Expr::Rem(..));
                let (a, b) = (self.term(a)?, self.term(b)?);
                self.divide(a, b, rem)
            }
            Expr::And(a, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                self.and(a, b)
            }
            Expr::Or(a, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                self.or(a, b)
            }
            Expr::Xor(a, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                self.xor(a, b)
            }
            Expr::Shl(a, k) => {
                let (a, k) = (self.term(a)?, self.term(k)?);
                self.shift(Shift::Left, a, k)
            }
            Expr::ShrU(a, k) => {
                let (a, k) = (self.term(a)?, self.term(k)?);
                self.shift(Shift::Logical, a, k)
            }
            Expr::ShrS(a, k) => {
                let (a, k) = (self.term(a)?, self.term(k)?);
                self.shift(Shift::Arithmetic, a, k)
            }
            Expr::If(c, a, b) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                if a == b {
                    return Some(a);
                }
                self.choice(c, a, b)
            }
        }
    }

    /// The value of `e`, which is that of `a` when `c` holds and that of `b` otherwise.
    fn choice(&mut self, c: &Fact, a: Lin, b: Lin) -> Option<Lin> {
        let ((alo, ahi), (blo, bhi)) = (self.range(&a), self.range(&b));
        let x = self.unknown(Key::If(c.clone(), a.clone(), b.clone()), (alo.min(blo), ahi.max(bhi)))?;
        let mut alts = Vec::new();
        for (value, y) in [(true, &a), (false, &b)] {
            let known = match when(self.bits, c, value) {
                Some(f) => self.form(&f)?,
                None => None,
            };
            let same = x.add_scaled(y, -1).map(Con::Eq);
            alts.push(Con::All(known.into_iter().chain(same).collect()));
        }
        self.defs.split(Split { alts, deps: ALWAYS });
        Some(x)
    }

    /// The variable for `key`, whose value lies within the bounds, or its value when they leave
    /// only one.
    fn unknown(&mut self, key: Key, bounds: (i128, i128)) -> Option<Lin> {
        let v = self.var(key, bounds)?;
        let i = &self.info[v];
        Some(if i.lo == i.hi { Lin::constant(i.lo) } else { Lin::var(v) })
    }

    fn var(&mut self, key: Key, (lo, hi): (i128, i128)) -> Option<usize> {
        if let Some(&v) = self.vars.get(&key) {
            let i = &mut self.info[v];
            (i.lo, i.hi) = (i.lo.max(clip(lo)), i.hi.min(clip(hi)));
            return Some(v);
        }
        if self.info.len() >= MAX_VARS {
            return None;
        }
        let v = self.info.len();
        self.info.push(Info { lo: clip(lo), hi: clip(hi), lo_deps: ALWAYS, hi_deps: ALWAYS, res: Poly::var(v) });
        self.vars.insert(key, v);
        if self.min <= lo && hi <= self.max {
            self.known.insert(Poly::var(v), Lin::var(v));
        }
        Some(v)
    }

    /// The variable for `key`, whose value is that of `l`, and lies within the bounds.
    fn named(&mut self, key: Key, l: &Lin, bounds: (i128, i128)) -> Option<Lin> {
        let v = self.var(key, bounds)?;
        if self.info[v].res == Poly::var(v) {
            if let Some(p) = self.residue(l).filter(|p| !p.mentions(v)) {
                self.info[v].res = p;
            }
        }
        self.defs.is_zero(Lin::var(v).add_scaled(l, -1));
        Some(Lin::var(v))
    }

    fn wrap(&self, x: i128) -> Option<i128> {
        wrap(x, self.min, self.modulus)
    }

    /// The value of `l` modulo `2^bits`.
    fn residue(&self, l: &Lin) -> Option<Poly> {
        // Truncating to 64 bits is the residue modulo 2^64 for negative numbers too.
        let mut p = Poly::constant(l.k as u64, self.mask);
        for &(v, a) in &l.terms {
            p = p.add_scaled(&self.info[v].res, a as u64, self.mask)?;
        }
        Some(p)
    }

    /// Remembers that everything with the residue `p` has the wrapped value of `l`, and
    /// makes forms that share a residue equal.
    fn learn(&mut self, p: Poly, l: &Lin) {
        if let Some(old) = self.known.get(&p) {
            if old != l {
                self.defs.is_zero(old.add_scaled(l, -1));
            }
            return;
        }
        self.known.insert(p, l.clone());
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

    fn sum(&mut self, a: &Lin, b: &Lin, sign: i128) -> Option<Lin> {
        match a.add_scaled(b, sign) {
            Some(exact) => self.fit(exact),
            None => {
                let p = self.residue(a).zip(self.residue(b));
                let p = p.and_then(|(p, q)| p.add_scaled(&q, sign as u64, self.mask));
                match p {
                    Some(p) => self.wrapped(p),
                    // Numbers this large come only from extreme literals.
                    None => None,
                }
            }
        }
    }

    /// The wrapped value with the residue `p`.
    fn wrapped(&mut self, p: Poly) -> Option<Lin> {
        if let Some(c) = p.as_const() {
            return Some(Lin::constant(self.wrap(i128::from(c))?));
        }
        if let Some(l) = self.known.get(&p) {
            return Some(l.clone());
        }
        let v = self.var(Key::Wrap(p.clone()), (self.min, self.max))?;
        if self.info[v].res == Poly::var(v) && !p.mentions(v) {
            self.info[v].res = p.clone();
        }
        self.learn(p, &Lin::var(v));
        Some(Lin::var(v))
    }

    /// The wrapped value of `exact`: itself when it provably stays in range, otherwise a
    /// variable.
    fn fit(&mut self, exact: Lin) -> Option<Lin> {
        if let Some(c) = exact.as_const() {
            return Some(Lin::constant(self.wrap(c)?));
        }
        if let Some(l) = self.fits.get(&exact) {
            return Some(l.clone());
        }
        let l = self.fit_new(&exact)?;
        self.fits.insert(exact, l.clone());
        Some(l)
    }

    fn fit_new(&mut self, exact: &Lin) -> Option<Lin> {
        let p = self.residue(exact);
        let constant = p.as_ref().and_then(Poly::as_const).and_then(|c| self.wrap(i128::from(c)));
        let (lo, hi) = self.range(exact);
        let mut fits = self.min <= lo && hi <= self.max;
        // A form in one variable gains little: propagation already bounds that variable.
        if !fits && (exact.terms.len() > 1 || self.products.contains_key(&exact.terms[0].0)) {
            fits = self.in_range_by_refutation(exact, lo, hi)?;
        }
        if fits {
            if let Some(p) = p {
                self.learn(p, exact);
            }
            // The number of wraps that an earlier round, which did not know this, gave it.
            if let Some(q) = self.vars.get(&Key::Quot(exact.clone())) {
                let i = &mut self.info[*q];
                (i.lo, i.hi) = (i.lo.max(0), i.hi.min(0));
            }
            if let Some(c) = constant {
                self.defs.is_zero(exact.plus(c.checked_neg()?));
                return Some(Lin::constant(c));
            }
            return Some(exact.clone());
        }
        self.open = true;
        let value = match p {
            Some(p) => self.wrapped(p)?,
            None => self.unknown(Key::WrapLin(exact.clone()), (self.min, self.max))?,
        };
        if self.link && !is_infinite(lo) && !is_infinite(hi) {
            // value = exact - m q for the integer q that brings `exact` into range.
            let m = self.modulus;
            let q_lo = div_ceil(lo.checked_sub(self.max)?, m)?;
            let q_hi = div_floor(hi.checked_sub(self.min)?, m)?;
            let q = self.var(Key::Quot(exact.clone()), (q_lo, q_hi))?;
            let def = value.add_scaled(exact, -1).and_then(|d| d.add_scaled(&Lin::var(q), m));
            self.defs.is_zero(def);
        }
        Some(value)
    }

    /// Whether the constraints show that `l`, whose range by intervals is `lo..=hi`, stays
    /// within the width: they refute `l >= max + 1` (if `hi > max`) and `l <= min - 1`
    /// (if `lo < min`). See `implied`.
    fn in_range_by_refutation(&mut self, l: &Lin, lo: i128, hi: i128) -> Option<bool> {
        let mut queries = Vec::new();
        if hi > self.max {
            // max + 1 - l <= 0
            queries.push(l.scale(-1).and_then(|n| n.plus(self.max.checked_add(1)?)));
        }
        if lo < self.min {
            // l - (min - 1) <= 0
            queries.push(l.plus(1i128.checked_sub(self.min)?));
        }
        match queries.into_iter().collect::<Option<Vec<_>>>() {
            Some(qs) => self.implied(&qs),
            None => Some(false),
        }
    }

    /// Whether each of the constraints `qs` (`q <= 0`) is refuted together with
    /// the previous round's constraints and the current bounds, all of which hold under
    /// any assignment being refuted: then that assignment satisfies `q >= 1` for each.
    /// `Some(false)` when it does not, or gives up within its own work limits (`None`
    /// only when the whole budget is spent).
    fn implied(&mut self, qs: &[Lin]) -> Option<bool> {
        let before = self.fit.left();
        let implied = self.implied_within(qs);
        self.open |= !implied;
        self.budget.charge(usize::try_from(before.saturating_sub(self.fit.left())).ok()?)?;
        Some(implied)
    }

    fn implied_within(&mut self, qs: &[Lin]) -> bool {
        if self.fit_queries >= MAX_FIT_QUERIES || self.fit.spent() {
            return false;
        }
        let Some(mut prev) = self.prev.take() else {
            return false;
        };
        self.fit_queries = self.fit_queries.saturating_add(1);
        // Giving up on a query is not giving up on the proof.
        let implied = qs.iter().all(|q| {
            let mark = prev.mark();
            let _ = prev.add(Row::always(q.clone()), &mut self.fit);
            let answer = prev.solve(&mut self.fit);
            prev.undo(&mark);
            let refuted = matches!(answer, Some(Answer::Absurd(_)));
            if refuted {
                // The bounds do not know it, and the terms may not say it again: q >= 1.
                self.defs.is_at_most_zero(q.scale(-1).and_then(|n| n.plus(1)));
            }
            refuted
        });
        self.prev = Some(prev);
        implied
    }

    /// Whether the value of `a` is shown to be at least `k`: by its bounds, or, for a form
    /// in two or more variables, by refuting `a <= k - 1`.
    fn at_least(&mut self, a: &Lin, k: i128) -> Option<bool> {
        let (lo, hi) = self.range(a);
        if lo >= k || hi < k || a.terms.len() < 2 {
            self.open |= lo < k;
            return Some(lo >= k);
        }
        match a.plus(1i128.checked_sub(k)?) {
            Some(q) => self.implied(&[q]),
            None => Some(false),
        }
    }

    // ---- products ----

    fn product(&mut self, a: Lin, b: Lin) -> Option<Lin> {
        if let Some(exact) = self.exact_product(&a, &b) {
            return self.fit(exact);
        }
        self.open = true;
        match self.residue(&a).zip(self.residue(&b)).and_then(|(p, q)| p.mul(&q, self.mask)) {
            Some(p) => self.wrapped(p),
            None => {
                let key = if a <= b { Key::WrapProduct(a, b) } else { Key::WrapProduct(b, a) };
                self.unknown(key, (self.min, self.max))
            }
        }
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
        let bounds = self.product_bounds(&vs);
        if is_infinite(bounds.0) && is_infinite(bounds.1) {
            return None;
        }
        let p = self.var(Key::Product(vs.clone()), bounds)?;
        if self.products.insert(p, vs).is_none() {
            let res = self.info[v].res.mul(&self.info[w].res, self.mask);
            if let Some(r) = res.filter(|r| !r.mentions(p)) {
                self.info[p].res = r;
            }
        }
        Some(p)
    }

    fn product_bounds(&self, vs: &[usize]) -> (i128, i128) {
        let (mut lo, mut hi) = (1i128, 1i128);
        let mut i = 0usize;
        while let Some(&v) = vs.get(i) {
            let (a, b) = (self.info[v].lo, self.info[v].hi);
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

    // ---- division ----

    /// The quotient (or, if `rem`, the remainder) of the values of `a` and `b`, truncating
    /// toward zero (`MIN / -1` wraps to `MIN`).
    fn divide(&mut self, a: Lin, b: Lin, rem: bool) -> Option<Lin> {
        match (a.as_const(), b.as_const(), rem) {
            (_, Some(1 | -1), true) => return Some(Lin::constant(0)),
            (_, Some(1), false) => return Some(a),
            (_, Some(-1), false) => return self.fit(a.scale(-1)?),
            (Some(x), Some(y), _) if y != 0 => {
                let v = if rem { x.checked_rem(y)? } else { x.checked_div(y)? };
                return Some(Lin::constant(v));
            }
            _ => {}
        }
        let literal = b.as_const().filter(|d| *d != 0);
        if literal.is_none() && !self.at_least(&b, 1)? {
            // Also division by zero, of which nothing is known.
            return self.unknown(Key::DivOpaque(rem, a, b), (self.min, self.max));
        }
        // A dividend in 0 .. b is the remainder.
        if self.at_least(&a, 0)? {
            if let Some(room) = b.add_scaled(&a, -1) {
                if self.at_least(&room, 1)? {
                    return Some(if rem { a } else { Lin::constant(0) });
                }
            }
        }
        // A dividend `b x + y` with `x >= 0` and `y` in 0 .. b has the quotient `x`.
        if let Some((x, y)) = self.cofactor(&a, &b) {
            let room = b.add_scaled(&y, -1);
            if let Some(room) = room {
                if self.at_least(&x, 0)? && self.at_least(&y, 0)? && self.at_least(&room, 1)? {
                    return Some(if rem { y } else { x });
                }
            }
        }
        let (lo, hi) = self.range(&a);
        let (least, most) = match literal {
            Some(d) => (d, d),
            None => {
                let (l, h) = self.range(&b);
                (l.max(1), h)
            }
        };
        // Truncated division is monotone in the dividend for one divisor, and a positive
        // divisor only ever brings the quotient closer to zero as it grows.
        let ends = [lo.checked_div(least)?, lo.checked_div(most)?, hi.checked_div(least)?, hi.checked_div(most)?];
        let q_bounds = (ends.into_iter().min()?, ends.into_iter().max()?);
        let q = self.var(Key::Div(a.clone(), b.clone()), q_bounds)?;
        // The remainder has the sign of the dividend and is smaller than the divisor.
        let m = least.checked_abs()?.max(most.checked_abs()?).checked_sub(1)?;
        let r_bounds = (m.checked_neg()?.max(lo.min(0)), m.min(hi.max(0)));
        let r = self.var(Key::Rem(a.clone(), b.clone()), r_bounds)?;
        let (rv, qv) = (Lin::var(r), Lin::var(q));
        let whole = match literal {
            Some(d) => qv.scale(d),
            None => self.expand(&b, &qv),
        };
        // a - b q - r = 0
        let def = whole.and_then(|w| a.add_scaled(&w, -1)).and_then(|d| d.add_scaled(&rv, -1));
        self.defs.is_zero(def);
        if self.info[r].res == Poly::var(r) {
            // a - b q, modulo 2^bits.
            let p = self.residue(&b).and_then(|p| p.mul(&self.info[q].res, self.mask));
            let p = self.residue(&a).zip(p).and_then(|(a, p)| a.add_scaled(&p, u64::MAX, self.mask));
            if let Some(p) = p.filter(|p| !p.mentions(r)) {
                self.info[r].res = p;
            }
        }
        let sign = if self.at_least(&a, 0)? {
            Some(true)
        } else {
            let minus = a.scale(-1);
            match minus {
                Some(m) if self.at_least(&m, 0)? => Some(false),
                _ => None,
            }
        };
        // What holds for a dividend that is not negative, and for one that is not positive.
        let case = |positive: bool| {
            let flip = |l: Lin| if positive { l.scale(-1) } else { Some(l) };
            let mut out = Vec::new();
            out.extend(flip(rv.clone())); // 0 <= r
            if literal.is_none() {
                out.extend(flip(qv.clone())); // 0 <= q
                let toward = if positive { 1i128 } else { -1i128 };
                // |r| <= b - 1, |r| <= |a| and |q| <= |a|
                out.extend(rv.scale(toward).and_then(|r| r.add_scaled(&b, -1)).and_then(|l| l.plus(1)));
                out.extend(rv.add_scaled(&a, -1).and_then(|l| l.scale(toward)));
                out.extend(qv.add_scaled(&a, -1).and_then(|l| l.scale(toward)));
            }
            out
        };
        match sign {
            Some(positive) => case(positive).into_iter().for_each(|l| self.defs.is_at_most_zero(Some(l))),
            None => {
                let (mut above, mut below) = (case(true), case(false));
                above.extend(a.scale(-1)); // a >= 0
                below.extend(a.plus(1)); // a <= -1
                let all = |cs: Vec<Lin>| Con::All(cs.into_iter().map(Con::Le).collect());
                self.defs.split(Split { alts: vec![all(above), all(below)], deps: ALWAYS });
            }
        }
        Some(if rem { rv } else { qv })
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

    // ---- bits ----

    fn shift(&mut self, op: Shift, a: Lin, k: Lin) -> Option<Lin> {
        let Some(k) = k.as_const() else {
            let keep = op != Shift::Left && self.at_least(&a, 0)?;
            let bounds = if keep { (0, self.range(&a).1) } else { (self.min, self.max) };
            let r = self.unknown(Key::Shift(op, a.clone(), k), bounds)?;
            if keep {
                self.defs.is_at_most_zero(r.add_scaled(&a, -1)); // r <= a
            }
            return Some(r);
        };
        let c = u32::try_from(k.checked_rem_euclid(i128::from(self.bits))?).ok()?;
        if c == 0 {
            return Some(a);
        }
        match op {
            // By the literal that denotes 2^c, as in a product: `min` when c = bits - 1.
            Shift::Left => self.product(a, Lin::constant(self.wrap(1i128.checked_shl(c)?)?)),
            Shift::Arithmetic => self.high(&a, c),
            Shift::Logical => {
                let top = 1i128.checked_shl(self.bits.checked_sub(c)?)?;
                if let Some(x) = a.as_const() {
                    // The representation read as an unsigned number, shifted.
                    let v = x.checked_rem_euclid(self.modulus)?.checked_shr(c)?;
                    return Some(Lin::constant(v));
                }
                let high = self.high(&a, c)?;
                if self.at_least(&a, 0)? {
                    return Some(high);
                }
                // For a negative value, the bits shifted in are zeros and not ones: the
                // result is 2^(bits - c) more. The sign t of a: a + 2^(bits-1) t is in
                // 0 ..= max for exactly one t of 0 and 1.
                let t = self.var(Key::Sign(a.clone()), (0, 1))?;
                if let Some(shifted) = a.add_scaled(&Lin::var(t), self.min.checked_neg()?) {
                    self.defs.is_at_most_zero(shifted.scale(-1));
                    self.defs.is_at_most_zero(shifted.plus(self.max.checked_neg()?));
                }
                let value = high.add_scaled(&Lin::var(t), top)?;
                self.named(Key::Logical(a, c), &value, (0, top.checked_sub(1)?))
            }
        }
    }

    /// `floor(a / 2^c)`: the value of `a` without its low `c` bits, for `1 <= c < bits`.
    fn high(&mut self, a: &Lin, c: u32) -> Option<Lin> {
        let d = 1i128.checked_shl(c)?;
        if let Some(x) = a.as_const() {
            return Some(Lin::constant(x.checked_div_euclid(d)?));
        }
        let low = self.low(a, c)?;
        let whole = a.add_scaled(&low, -1);
        if let Some(q) = whole.as_ref().and_then(|w| w.divided(d)) {
            return Some(q);
        }
        // Shifting twice is shifting by the sum.
        if let Some(v) = a.as_var() {
            let from = self.vars.iter().find_map(|(k, x)| match k {
                Key::High(l, e) if *x == v => Some((l.clone(), *e)),
                _ => None,
            });
            if let Some((l, e)) = from {
                let sum = e.checked_add(c)?;
                if sum < self.bits {
                    return self.high(&l, sum);
                }
            }
        }
        self.split(a, c, &low)
    }

    /// The variable for `floor(a / 2^c)`, tied to `a` and its low `c` bits.
    fn split(&mut self, a: &Lin, c: u32, low: &Lin) -> Option<Lin> {
        let d = 1i128.checked_shl(c)?;
        let (lo, hi) = self.range(a);
        let q = self.unknown(Key::High(a.clone(), c), (div_floor(lo, d)?, div_floor(hi, d)?))?;
        // a - 2^c q - low = 0
        self.defs.is_zero(a.add_scaled(low, -1).and_then(|w| w.add_scaled(&q, d.checked_neg()?)));
        Some(q)
    }

    /// The low `c` bits of the value of `a`, `a - 2^c floor(a / 2^c)`, for `1 <= c < bits`.
    fn low(&mut self, a: &Lin, c: u32) -> Option<Lin> {
        let d = 1i128.checked_shl(c)?;
        let top = d.checked_sub(1)?;
        let small = |s: &Self, l: &Lin| {
            let (lo, hi) = s.range(l);
            lo >= 0 && hi <= top
        };
        // Any form congruent to `a` modulo 2^c whose value lies in 0 .. 2^c.
        if small(self, a) {
            return Some(a.clone());
        }
        let p = self.residue(a);
        let low_mask = u64::MAX.checked_shr(64u32.checked_sub(c)?)?;
        let p = p.map(|p| Poly { terms: p.terms.into_iter().map(|(m, k)| (m, k & low_mask)).filter(|t| t.1 != 0).collect() });
        let linear = p.as_ref().and_then(|p| {
            let mut l = Lin::constant(0);
            for (m, k) in &p.terms {
                match m.as_slice() {
                    [] => l.k = i128::from(*k),
                    [v] => l = l.add_scaled(&Lin::var(*v), i128::from(*k))?,
                    _ => return None,
                }
            }
            Some(l)
        });
        let reduced = Lin {
            terms: a.terms.iter().map(|&(v, x)| Some((v, x.checked_rem_euclid(d)?))).collect::<Option<Vec<_>>>()?,
            k: a.k.checked_rem_euclid(d)?,
        };
        let reduced = Lin { terms: reduced.terms.into_iter().filter(|t| t.1 != 0).collect(), ..reduced };
        for l in [Some(reduced), linear].into_iter().flatten() {
            if small(self, &l) {
                return Some(l);
            }
        }
        self.open = true;
        let key = match p {
            Some(p) => Key::Low(p, c),
            None => Key::LowLin(a.clone(), c),
        };
        let (lo, hi) = self.range(a);
        let low = self.unknown(key, (0, if lo >= 0 { top.min(hi) } else { top }))?;
        self.split(a, c, &low)?;
        Some(low)
    }

    fn and(&mut self, a: Lin, b: Lin) -> Option<Lin> {
        // A literal comes first, as it has no terms.
        let (a, b) = if a <= b { (a, b) } else { (b, a) };
        let inner = a.as_const().zip(b.as_var()).and_then(|(m, v)| self.masked(m, v));
        let r = self.and_of(a, b)?;
        // and(m, and(k, x)) is and(m & k, x), the same number bit by bit.
        if let Some((both, x)) = inner {
            let at_once = self.and(both, x)?;
            self.defs.is_zero(r.add_scaled(&at_once, -1));
        }
        Some(r)
    }

    /// `m & k` and `x`, if the variable `v` stands for `and(k, x)` with a literal `k`.
    fn masked(&self, m: i128, v: usize) -> Option<(Lin, Lin)> {
        self.vars.iter().find_map(|(key, var)| match key {
            Key::And(k, x) if *var == v => Some((Lin::constant(m & k.as_const()?), x.clone())),
            _ => None,
        })
    }

    /// `and(a, b)` for operands in order.
    fn and_of(&mut self, a: Lin, b: Lin) -> Option<Lin> {
        match (a.as_const(), b.as_const()) {
            // Sign extension to 128 bits commutes with these operations.
            (Some(x), Some(y)) => return Some(Lin::constant(x & y)),
            (Some(0), _) => return Some(a),
            (Some(-1), _) => return Some(b),
            (Some(m), _) => {
                // The bits that a mask keeps and those it clears add up to the value.
                let (kept, mask) = if m > 0 { (true, m) } else { (false, m.checked_neg()?.checked_sub(1)?) };
                if let Some(part) = self.runs(&b, mask)? {
                    return if kept { Some(part) } else { b.add_scaled(&part, -1) };
                }
                if !kept {
                    let part = self.and(Lin::constant(mask), b.clone())?;
                    return b.add_scaled(&part, -1);
                }
            }
            _ if a == b => return Some(a),
            _ => {}
        }
        for (x, y) in [(&a, &b), (&b, &a)] {
            // `x` is a multiple of 2^k and `y` lies in 0 .. 2^k: no bit is set in both.
            let zeros = self.residue(x).map_or(0, |p| p.trailing_zeros()).min(self.bits.saturating_sub(1));
            let (lo, hi) = self.range(y);
            if lo >= 0 && hi < 1i128.checked_shl(zeros)? {
                return Some(Lin::constant(0));
            }
        }
        let (pos_a, pos_b) = (self.at_least(&a, 0)?, self.at_least(&b, 0)?);
        let mut bounds = (self.min, self.max);
        for (x, positive) in [(&a, pos_a), (&b, pos_b)] {
            if positive {
                bounds = (0, bounds.1.min(self.range(x).1));
            }
        }
        let r = self.unknown(Key::And(a.clone(), b.clone()), bounds)?;
        for (x, positive) in [(&a, pos_a), (&b, pos_b)] {
            if positive {
                self.defs.is_at_most_zero(r.add_scaled(x, -1)); // r <= x
            }
        }
        Some(r)
    }

    /// `and(m, b)` for a literal `m > 0` whose set bits form at most three runs: the run from
    /// bit `i` up to bit `j` is `2^i` times the low `j - i` bits of `floor(b / 2^i)`.
    fn runs(&mut self, b: &Lin, m: i128) -> Option<Option<Lin>> {
        let mut rest = u128::try_from(m).ok()?;
        let (mut at, mut runs) = (0u32, Vec::new());
        while rest != 0 {
            let zeros = rest.trailing_zeros();
            rest = rest.checked_shr(zeros)?;
            let ones = rest.trailing_ones();
            rest = rest.checked_shr(ones)?;
            at = at.checked_add(zeros)?;
            runs.push((at, ones));
            at = at.checked_add(ones)?;
        }
        if runs.len() > 3 {
            return Some(None);
        }
        let several = runs.len() > 1;
        let mut sum = Lin::constant(0);
        for (from, len) in runs {
            let x = if from == 0 { b.clone() } else { self.high(b, from)? };
            let part = self.low(&x, len)?;
            match sum.add_scaled(&part, 1i128.checked_shl(from)?) {
                Some(s) => sum = s,
                None => return Some(None),
            }
        }
        if !several {
            return Some(Some(sum));
        }
        // The sum of the runs is one value, at most `m` and, if `b >= 0`, at most `b`.
        let positive = self.at_least(b, 0)?;
        let r = self.named(Key::And(Lin::constant(m), b.clone()), &sum, (0, m))?;
        if positive {
            self.defs.is_at_most_zero(r.add_scaled(b, -1));
        }
        Some(Some(r))
    }

    /// The least `2^j - 1` that neither value exceeds, when both are known not to be negative.
    fn cover(&mut self, a: &Lin, b: &Lin) -> Option<Option<i128>> {
        if !self.at_least(a, 0)? || !self.at_least(b, 0)? {
            return Some(None);
        }
        let hi = self.range(a).1.max(self.range(b).1).min(self.max);
        let ones = u128::try_from(hi).ok()?.checked_add(1)?;
        Some(i128::try_from(ones.checked_next_power_of_two()?).ok()?.checked_sub(1))
    }

    fn or(&mut self, a: Lin, b: Lin) -> Option<Lin> {
        let (a, b) = if a <= b { (a, b) } else { (b, a) };
        if let (Some(x), Some(y)) = (a.as_const(), b.as_const()) {
            return Some(Lin::constant(x | y));
        }
        // a | b = a + b - (a & b), over the integers.
        let both = self.and(a.clone(), b.clone())?;
        let value = a.add_scaled(&b, 1)?.add_scaled(&both, -1)?;
        self.combined(Key::Or(a.clone(), b.clone()), &a, &b, value)
    }

    /// The value of a bitwise operation, which is that of `value`: in range by what it is,
    /// and with no bit that neither operand has when neither is negative.
    fn combined(&mut self, key: Key, a: &Lin, b: &Lin, value: Lin) -> Option<Lin> {
        if value.terms.len() < 2 {
            return Some(value);
        }
        let bounds = match self.cover(a, b)? {
            Some(top) => (0, top),
            None => (self.min, self.max),
        };
        let (lo, hi) = self.range(&value);
        if bounds.0 <= lo && hi <= bounds.1 {
            return Some(value);
        }
        self.named(key, &value, bounds)
    }

    fn xor(&mut self, a: Lin, b: Lin) -> Option<Lin> {
        // The operands of an exclusive or that is one of several: equal ones cancel.
        let mut parts: Vec<Lin> = Vec::new();
        let mut k = 0i128;
        for x in [a, b] {
            let own = x.as_var().and_then(|v| self.xors.get(&v)).cloned().unwrap_or_else(|| vec![x]);
            for p in own {
                match (p.as_const(), parts.iter().position(|q| *q == p)) {
                    (Some(c), _) => k ^= c,
                    (None, Some(i)) => {
                        parts.swap_remove(i);
                    }
                    (None, None) => parts.push(p),
                }
            }
        }
        if k != 0 || parts.is_empty() {
            parts.push(Lin::constant(k));
        }
        parts.sort_unstable();
        let r = match parts.as_slice() {
            [x] => return Some(x.clone()),
            [x, y] => {
                // a ^ b = a + b - 2 (a & b), over the integers.
                let both = self.and(x.clone(), y.clone())?;
                let value = x.add_scaled(y, 1)?.add_scaled(&both, -2)?;
                self.combined(Key::Xor(x.clone(), y.clone()), x, y, value)?
            }
            many => {
                let mut top = Some(0i128);
                for x in many {
                    let cover = self.cover(x, x)?;
                    top = top.zip(cover).map(|(a, b)| a.max(b));
                }
                let bounds = top.map_or((self.min, self.max), |t| (0, t));
                self.unknown(Key::XorMany(many.to_vec()), bounds)?
            }
        };
        if let Some(v) = r.as_var() {
            self.xors.insert(v, parts);
        }
        Some(r)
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
