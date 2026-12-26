//! Shared helpers: term builders, a brute-force reference and a random problem generator.
#![allow(dead_code)]

pub mod shapes;
pub mod text;

pub use vow_arith::{Exact, Expr, Fact, Rel};

pub fn a(k: u32) -> Expr {
    Expr::Atom(k)
}
pub fn c(v: i64) -> Expr {
    Expr::Const(v)
}
pub fn add(x: Expr, y: Expr) -> Expr {
    Expr::Add(Box::new(x), Box::new(y))
}
pub fn sub(x: Expr, y: Expr) -> Expr {
    Expr::Sub(Box::new(x), Box::new(y))
}
pub fn mul(x: Expr, y: Expr) -> Expr {
    Expr::Mul(Box::new(x), Box::new(y))
}
pub fn div(x: Expr, y: Expr) -> Expr {
    Expr::Div(Box::new(x), Box::new(y))
}
pub fn rem(x: Expr, y: Expr) -> Expr {
    Expr::Rem(Box::new(x), Box::new(y))
}
pub fn and(x: Expr, y: Expr) -> Expr {
    Expr::And(Box::new(x), Box::new(y))
}
pub fn or(x: Expr, y: Expr) -> Expr {
    Expr::Or(Box::new(x), Box::new(y))
}
pub fn xor(x: Expr, y: Expr) -> Expr {
    Expr::Xor(Box::new(x), Box::new(y))
}
pub fn shl(x: Expr, y: Expr) -> Expr {
    Expr::Shl(Box::new(x), Box::new(y))
}
pub fn shr_u(x: Expr, y: Expr) -> Expr {
    Expr::ShrU(Box::new(x), Box::new(y))
}
pub fn shr_s(x: Expr, y: Expr) -> Expr {
    Expr::ShrS(Box::new(x), Box::new(y))
}
pub fn ite(f: Fact, x: Expr, y: Expr) -> Expr {
    Expr::If(Box::new(f), Box::new(x), Box::new(y))
}
pub fn flag(k: u32) -> Expr {
    Expr::Flag(k)
}
/// The truth value of `f` as a number.
pub fn truth(f: Fact) -> Expr {
    ite(f, c(1), c(0))
}
/// Whether `e` contains a term that satisfies `p`.
pub fn mentions(e: &Expr, p: &dyn Fn(&Expr) -> bool) -> bool {
    p(e) || operands(e).into_iter().any(|x| mentions(x, p))
}
/// The operands of an operation, those of its condition included.
pub fn operands(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::Const(_) | Expr::Atom(_) | Expr::Flag(_) => vec![],
        Expr::Add(x, y) | Expr::Sub(x, y) | Expr::Mul(x, y) | Expr::Div(x, y) | Expr::Rem(x, y) => vec![x, y],
        Expr::And(x, y) | Expr::Or(x, y) | Expr::Xor(x, y) => vec![x, y],
        Expr::Shl(x, y) | Expr::ShrU(x, y) | Expr::ShrS(x, y) => vec![x, y],
        Expr::If(f, x, y) => vec![&f.lhs, &f.rhs, x, y],
    }
}
pub fn fact(rel: Rel, lhs: Expr, rhs: Expr) -> Fact {
    Fact { rel, lhs, rhs, holds: true }
}
pub fn lt(l: Expr, r: Expr) -> Fact {
    fact(Rel::Lt, l, r)
}
pub fn le(l: Expr, r: Expr) -> Fact {
    fact(Rel::Le, l, r)
}
pub fn eq(l: Expr, r: Expr) -> Fact {
    fact(Rel::Eq, l, r)
}
pub fn not(f: Fact) -> Fact {
    Fact { holds: !f.holds, ..f }
}

pub fn min_of(w: u32) -> i64 {
    (-(1i128 << (w - 1))) as i64
}
pub fn max_of(w: u32) -> i64 {
    ((1i128 << (w - 1)) - 1) as i64
}

/// `x` wrapped to `w` bits.
pub fn wrap(x: i64, w: u32) -> i64 {
    let s = 64 - w;
    (x << s) >> s
}

/// The value whose `w`-bit two's complement representation has the bits `f(i)`.
fn from_bits(w: u32, f: impl Fn(u32) -> bool) -> i64 {
    let weight = |i: u32| if i == w - 1 { -(1i128 << i) } else { 1i128 << i };
    (0..w).filter(|&i| f(i)).map(weight).sum::<i128>() as i64
}

/// Bit `i` of the representation of `x`.
fn bit(x: i64, i: u32) -> bool {
    x >> i & 1 == 1
}

/// The number of places a shift by `k` moves at width `w`: `k` modulo `w`, in `0..w`. At
/// 64 bits that is the low six bits of `k` (LANGUAGE.md 5.2).
fn places(k: i64, w: u32) -> u32 {
    k.rem_euclid(i64::from(w)) as u32
}

/// Reference semantics: wrapping arithmetic at width `w`, atoms looked up in `env`.
pub fn eval(e: &Expr, w: u32, env: &[i64]) -> i64 {
    match e {
        Expr::Const(v) => wrap(*v, w),
        Expr::Atom(k) => env[*k as usize],
        Expr::Add(x, y) => wrap(eval(x, w, env).wrapping_add(eval(y, w, env)), w),
        Expr::Sub(x, y) => wrap(eval(x, w, env).wrapping_sub(eval(y, w, env)), w),
        Expr::Mul(x, y) => wrap(eval(x, w, env).wrapping_mul(eval(y, w, env)), w),
        // LANGUAGE.md 5.2: truncating toward zero, `MIN / -1 = MIN` and `MIN % -1 = 0` at
        // every width (the exact quotient `2^(w-1)` wraps to `MIN`). Division by zero is
        // never computed by the language; here it is an arbitrary function of the
        // dividend, which the solver must not assume anything about.
        Expr::Div(x, y) => match (eval(x, w, env), eval(y, w, env)) {
            (a, 0) => wrap(a.wrapping_mul(5).wrapping_add(3), w),
            (a, b) => wrap(a.wrapping_div(b), w),
        },
        Expr::Rem(x, y) => match (eval(x, w, env), eval(y, w, env)) {
            (a, 0) => wrap(!a, w),
            (a, b) => wrap(a.wrapping_rem(b), w),
        },
        // Bit by bit, as the definitions read, and not as the solver computes them.
        Expr::And(x, y) => {
            let (a, b) = (eval(x, w, env), eval(y, w, env));
            from_bits(w, |i| bit(a, i) && bit(b, i))
        }
        Expr::Or(x, y) => {
            let (a, b) = (eval(x, w, env), eval(y, w, env));
            from_bits(w, |i| bit(a, i) || bit(b, i))
        }
        Expr::Xor(x, y) => {
            let (a, b) = (eval(x, w, env), eval(y, w, env));
            from_bits(w, |i| bit(a, i) != bit(b, i))
        }
        Expr::Shl(x, y) => {
            let (a, c) = (eval(x, w, env), places(eval(y, w, env), w));
            from_bits(w, |i| i >= c && bit(a, i - c))
        }
        Expr::ShrU(x, y) => {
            let (a, c) = (eval(x, w, env), places(eval(y, w, env), w));
            from_bits(w, |i| i + c < w && bit(a, i + c))
        }
        Expr::ShrS(x, y) => {
            let (a, c) = (eval(x, w, env), places(eval(y, w, env), w));
            from_bits(w, |i| bit(a, (i + c).min(w - 1)))
        }
        // The flags sit in the two places after the atoms.
        Expr::Flag(k) => env[FLAGS + *k as usize],
        Expr::If(f, x, y) => eval(if holds(f, w, env) { x } else { y }, w, env),
    }
}

/// Where the values of the flags begin in an assignment, and how many there are.
pub const FLAGS: usize = 8;
pub const MAX_FLAGS: usize = 2;

pub fn holds(f: &Fact, w: u32, env: &[i64]) -> bool {
    let (l, r) = (eval(&f.lhs, w, env), eval(&f.rhs, w, env));
    let v = match f.rel {
        Rel::Eq => l == r,
        Rel::Lt => l < r,
        Rel::Le => l <= r,
        Rel::Fits(op) => {
            let (l, r) = (i128::from(l), i128::from(r));
            let exact = match op {
                Exact::Add => l + r,
                Exact::Sub => l - r,
                Exact::Mul => l * r,
            };
            i128::from(min_of(w)) <= exact && exact <= i128::from(max_of(w))
        }
    };
    v == f.holds
}

fn atoms_of(e: &Expr, out: &mut Vec<usize>) {
    match e {
        Expr::Atom(k) => out.push(*k as usize),
        Expr::Flag(k) => out.push(FLAGS + *k as usize),
        _ => operands(e).into_iter().for_each(|x| atoms_of(x, out)),
    }
}

/// A counterexample to `hyps => goal` at width `w`, found by trying every assignment.
/// Atom numbers must be below 8 and flag numbers below 2.
pub fn counterexample(w: u32, hyps: &[Fact], goal: &Fact) -> Option<Vec<i64>> {
    let mut ids = Vec::new();
    for f in hyps.iter().chain([goal]) {
        atoms_of(&f.lhs, &mut ids);
        atoms_of(&f.rhs, &mut ids);
    }
    ids.sort_unstable();
    ids.dedup();
    assert!(ids.iter().all(|&k| k < FLAGS + MAX_FLAGS), "brute force supports atoms 0..8 and flags 0..2");
    let range = |k: usize| if k < FLAGS { (min_of(w), max_of(w)) } else { (0, 1) };
    let mut env: Vec<i64> = (0..FLAGS + MAX_FLAGS).map(|k| range(k).0).collect();
    loop {
        if hyps.iter().all(|h| holds(h, w, &env)) && !holds(goal, w, &env) {
            return Some(env);
        }
        // Next assignment, odometer style.
        let mut i = 0;
        loop {
            if i == ids.len() {
                return None;
            }
            let k = ids[i];
            if env[k] < range(k).1 {
                env[k] += 1;
                break;
            }
            env[k] = range(k).0;
            i += 1;
        }
    }
}

pub fn valid(w: u32, hyps: &[Fact], goal: &Fact) -> bool {
    counterexample(w, hyps, goal).is_none()
}

/// SplitMix64: small, deterministic, good enough for test generation.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    pub fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
    pub fn pick<T: Clone>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len() as u64) as usize].clone()
    }
}

/// Random problems at one width, biased toward goals that nearly follow.
pub struct Gen {
    pub rng: Rng,
    pub w: u32,
    pub atoms: Vec<u32>,
}

const ATOM_IDS: [u32; 4] = [0, 1, 5, 2];
const RELS: [Rel; 3] = [Rel::Eq, Rel::Lt, Rel::Le];

impl Gen {
    pub fn new(w: u32, seed: u64) -> Gen {
        Gen { rng: Rng::new(seed), w, atoms: Vec::new() }
    }

    pub fn constant(&mut self) -> i64 {
        let (lo, hi) = (min_of(self.w), max_of(self.w));
        match self.rng.below(10) {
            0..=5 => self.rng.below(7) as i64 - 3,
            6 | 7 => self.rng.pick(&[lo, lo + 1, hi, hi - 1]),
            8 => self.rng.pick(&[lo + 2, hi - 2, hi / 2, lo / 2]),
            // Outside the range: denotes its wrapped value.
            _ if self.w < 62 => self.rng.pick(&[hi + 1, lo - 1, 1 << self.w, -(1 << self.w) + 3]),
            _ => self.rng.pick(&[i64::MIN, i64::MAX]),
        }
    }

    pub fn expr(&mut self, depth: u32) -> Expr {
        if depth == 0 || self.rng.chance(45) {
            return if self.rng.chance(60) { a(self.rng.pick(&self.atoms)) } else { c(self.constant()) };
        }
        let (x, y) = (self.expr(depth - 1), self.expr(depth - 1));
        match self.rng.below(17) {
            15 => ite(self.near_fact(), x, y),
            16 => self.boolean(depth),
            0..=2 => add(x, y),
            3..=4 => sub(x, y),
            5..=6 => mul(x, y),
            7 => div(x, self.divisor(y)),
            8 => rem(x, self.divisor(y)),
            _ => self.bit_op(x, y),
        }
    }

    /// A bit operation on `x`, and mostly a mask or a shift count instead of `y`.
    fn bit_op(&mut self, x: Expr, y: Expr) -> Expr {
        let k = self.rng.below(9);
        let y = match self.rng.below(10) {
            0..=6 if k < 6 => self.mask(),
            0..=6 => c(self.count()),
            _ => y,
        };
        let (x, y) = if k < 6 && self.rng.chance(30) { (y, x) } else { (x, y) };
        match k {
            0..=3 => and(x, y),
            4 => or(x, y),
            5 => xor(x, y),
            6 => shl(x, y),
            7 => shr_u(x, y),
            _ => shr_s(x, y),
        }
    }

    /// A literal mask: `2^k - 1`, the complement of one, or any constant.
    fn mask(&mut self) -> Expr {
        // 2^63 - 1 is the greatest literal: from there down, no difference overflows.
        let low = i64::MAX >> (63 - self.rng.below(u64::from(self.w)));
        c(match self.rng.below(8) {
            0..=3 => low,
            4 => !low,
            _ => self.constant(),
        })
    }

    /// A literal shift count: mostly in `0..w`, sometimes outside (it then wraps to the
    /// width and is reduced modulo it).
    fn count(&mut self) -> i64 {
        let w = i64::from(self.w);
        match self.rng.below(8) {
            0..=5 => self.rng.below(self.w.into()) as i64,
            6 => self.rng.pick(&[w, w + 1, -1, -w, 1 - w]),
            _ => self.constant(),
        }
    }

    /// A problem about a mask or a shift, by a literal or not, of a term that is an atom or
    /// a difference of atoms: its bounds, its order next to its operand, and the equations
    /// between masks, shifts and products.
    fn bits_problem(&mut self, hyps: &mut Vec<Fact>) -> Fact {
        let (i, n) = (a(self.rng.pick(&self.atoms)), a(self.rng.pick(&self.atoms)));
        hyps.truncate(1);
        if self.rng.chance(60) {
            hyps.push(le(c(self.rng.below(2) as i64), i.clone()));
        }
        if self.rng.chance(50) {
            let rel = self.rng.pick(&[Rel::Lt, Rel::Le]);
            hyps.push(fact(rel, i.clone(), n.clone()));
        }
        let x = match self.rng.below(4) {
            0 => sub(n.clone(), i.clone()),
            1 => add(i.clone(), c(self.rng.below(3) as i64)),
            _ => i.clone(),
        };
        let k = self.count();
        let places = k.rem_euclid(i64::from(self.w)) as u32;
        let (d, low) = (c(1i64 << places), c(i64::MAX >> (63 - places)));
        let k = if self.rng.chance(85) { c(k) } else { n.clone() };
        let m = if self.rng.chance(70) { self.mask() } else { sub(n.clone(), c(1)) };
        let shr = if self.rng.chance(50) { shr_u } else { shr_s };
        let g = match self.rng.below(14) {
            0 => le(c(0), and(x, m)),
            1 => le(and(x, m.clone()), m),
            2 => le(and(m, x.clone()), x),
            3 => lt(and(n.clone(), sub(i.clone(), c(1))), i),
            4 => le(c(0), shr(x, k)),
            5 => le(shr(x.clone(), k), x),
            6 => lt(shr_u(x, k), c(1i64 << (self.w - 1 - places.min(self.w - 1)))),
            7 => eq(shr(x.clone(), k), div(x, d)),
            8 => eq(shl(x.clone(), k), mul(d, x)),
            9 => eq(add(shl(shr_s(x.clone(), k.clone()), k), and(low, x.clone())), x),
            10 => eq(and(x.clone(), low), rem(x, d)),
            11 => lt(self.bit_op(x.clone(), i.clone()), d),
            12 => le(add(sub(x.clone(), low.clone()), c(0)), and(x, sub(c(-1), low))),
            _ => {
                let y = shr(x.clone(), k.clone());
                le(shl(y, k), x)
            }
        };
        self.perturb(&g)
    }

    /// A divisor: mostly a literal (small ones, both signs, 0, and the extremes),
    /// otherwise `y`, a term that is not a literal.
    pub fn divisor(&mut self, y: Expr) -> Expr {
        let (lo, hi) = (min_of(self.w), max_of(self.w));
        match self.rng.below(20) {
            0..=5 => c(self.rng.pick(&[2, 2, 3, 4, 5, 7])),
            6..=8 => c(self.rng.pick(&[-2, -3, -4, -5])),
            9 => c(self.rng.pick(&[1, -1])),
            10 => c(0),
            11 => c(self.rng.pick(&[lo, hi, lo + 1, hi - 1])),
            12 => c(self.constant()),
            13..=15 => a(self.rng.pick(&self.atoms)),
            _ => y,
        }
    }

    /// A problem about division by a literal or not: midpoints `lo + div(hi - lo, d)`
    /// between `lo` and `hi`, and the remainder's sign and bounds and its equation.
    fn division_problem(&mut self, hyps: &mut Vec<Fact>) -> Fact {
        let (lo, hi) = (a(self.rng.pick(&self.atoms)), a(self.rng.pick(&self.atoms)));
        hyps.truncate(1);
        if self.rng.chance(70) {
            hyps.push(le(c(self.rng.below(2) as i64), lo.clone()));
        }
        hyps.push(fact(self.rng.pick(&[Rel::Lt, Rel::Le]), lo.clone(), hi.clone()));
        let d = self.divisor(hi.clone());
        let g = match self.rng.below(6) {
            0 => le(lo.clone(), add(lo.clone(), div(sub(hi.clone(), lo), d))),
            1 => lt(add(lo.clone(), div(sub(hi.clone(), lo), d)), hi),
            2 => le(c(0), rem(hi, d)),
            3 => lt(rem(hi, d.clone()), d),
            4 => eq(hi.clone(), add(mul(d.clone(), div(hi.clone(), d.clone())), rem(hi, d))),
            _ => le(div(hi.clone(), d), hi),
        };
        self.perturb(&g)
    }

    /// An atom, or an atom plus or minus a small constant.
    fn near_atom(&mut self) -> Expr {
        let x = a(self.rng.pick(&self.atoms));
        match self.rng.below(5) {
            0 => add(x, c(self.rng.below(3) as i64)),
            1 => sub(x, c(self.rng.below(3) as i64)),
            _ => x,
        }
    }

    /// A comparison of atoms and small constants.
    fn near_fact(&mut self) -> Fact {
        let (x, y) = (self.near_atom(), self.near_atom());
        let y = if self.rng.chance(40) { c(self.rng.below(4) as i64 - 1) } else { y };
        Fact { rel: self.rng.pick(&RELS), lhs: x, rhs: y, holds: self.rng.chance(80) }
    }

    /// A truth value as a number: `a`, `!a`, `a && b` or `a || b` of comparisons and flags.
    fn boolean(&mut self, depth: u32) -> Expr {
        if depth == 0 || self.rng.chance(30) {
            return if self.rng.chance(20) { flag(self.rng.below(2) as u32) } else { truth(self.near_fact()) };
        }
        let (x, y) = (eq(self.boolean(depth - 1), c(1)), self.boolean(depth - 1));
        match self.rng.below(3) {
            0 => ite(x, c(0), c(1)),
            1 => ite(x, y, c(0)),
            _ => ite(x, c(1), y),
        }
    }

    /// A problem about products: an index into a table, a product compared with another, a
    /// polynomial written in two ways, or a remainder by an unknown.
    fn product_problem(&mut self, hyps: &mut Vec<Fact>) -> Fact {
        hyps.truncate(1);
        // Mostly small, so that not every product wraps.
        let small = |g: &mut Gen| g.rng.below(1 + (max_of(g.w) as u64).min(6)) as i64;
        let pick = |g: &mut Gen| if g.rng.chance(65) { a(g.rng.pick(&g.atoms)) } else { c(small(g)) };
        let (r, h, k, w) = (pick(self), pick(self), pick(self), pick(self));
        for (x, y) in [(&r, &h), (&k, &w)] {
            if self.rng.chance(80) {
                hyps.push(le(c(self.rng.below(2) as i64), x.clone()));
            }
            if self.rng.chance(80) {
                hyps.push(fact(self.rng.pick(&[Rel::Lt, Rel::Lt, Rel::Le]), x.clone(), y.clone()));
            }
        }
        match self.rng.below(4) {
            0 => hyps.push(le(h.clone(), div(c(max_of(self.w)), w.clone()))),
            1 => {
                let top = small(self);
                hyps.push(le(h.clone(), c(top)));
                hyps.push(le(w.clone(), c(max_of(self.w) / top.max(1))));
            }
            2 => hyps.push(eq(div(mul(h.clone(), w.clone()), w.clone()), h.clone())),
            _ => {}
        }
        let g = match self.rng.below(9) {
            0 | 1 => lt(add(mul(r, w.clone()), k), mul(h, w)),
            2 => le(c(0), add(mul(r, w), k)),
            3 => fact(self.rng.pick(&[Rel::Lt, Rel::Le]), mul(r, w.clone()), mul(h, w)),
            4 => eq(mul(r.clone(), add(h.clone(), k.clone())), add(mul(k, r.clone()), mul(h, r))),
            5 => eq(mul(sub(r.clone(), k.clone()), add(r.clone(), k.clone())), sub(mul(r.clone(), r), mul(k.clone(), k))),
            6 => lt(rem(r, w.clone()), w),
            7 => le(mul(div(h.clone(), w.clone()), w), h),
            _ => eq(rem(add(mul(r, w.clone()), k.clone()), w), k),
        };
        self.perturb(&g)
    }

    pub fn random_fact(&mut self) -> Fact {
        if self.rng.chance(10) {
            let (x, v) = (self.boolean(2), self.rng.below(2) as i64);
            return if self.rng.chance(50) { eq(x, c(v)) } else { eq(c(v), x) };
        }
        let rel = self.rng.pick(&RELS);
        let (l, r) = if self.rng.chance(50) {
            (self.near_atom(), self.near_atom())
        } else {
            let d = 1 + self.rng.below(2) as u32;
            (self.expr(d), self.expr(d))
        };
        Fact { rel, lhs: l, rhs: r, holds: self.rng.chance(70) }
    }

    /// A small change to `f` that often keeps it true.
    fn perturb(&mut self, f: &Fact) -> Fact {
        let mut g = f.clone();
        match self.rng.below(9) {
            0 => {}
            1 => g.rel = self.rng.pick(&RELS),
            2 => g.lhs = add(g.lhs, c(self.rng.below(3) as i64 - 1)),
            3 => g.rhs = add(g.rhs, c(self.rng.below(3) as i64 - 1)),
            4 => {
                // l < r  <=>  not (r <= l), and l <= r <=> not (r < l).
                std::mem::swap(&mut g.lhs, &mut g.rhs);
                g.holds = !g.holds;
                g.rel = match g.rel {
                    Rel::Lt => Rel::Le,
                    Rel::Le => Rel::Lt,
                    r => r,
                };
            }
            5 => {
                g.lhs = sub(g.lhs, g.rhs);
                g.rhs = c(0);
            }
            6 => g.holds = !g.holds,
            7 => g.rhs = add(g.rhs, c(self.constant())),
            _ => g.lhs = sub(g.lhs, c(1)),
        }
        g
    }

    pub fn problem(&mut self) -> (Vec<Fact>, Fact) {
        let kind = self.rng.below(20);
        // Four atoms at width 5 would be a million assignments.
        let most = if kind >= 16 && self.w <= 4 { 4 } else { 3 };
        let n = 1 + self.rng.below(most) as usize;
        self.atoms = ATOM_IDS[..n].to_vec();
        let mut hyps: Vec<Fact> = (0..self.rng.below(5)).map(|_| self.random_fact()).collect();
        let goal = match kind {
            16.. => self.product_problem(&mut hyps),
            0 | 1 => self.random_fact(),
            10 | 11 => self.division_problem(&mut hyps),
            12..=15 => self.bits_problem(&mut hyps),
            2..=4 if !hyps.is_empty() => {
                let h = self.rng.pick(&hyps);
                self.perturb(&h)
            }
            5 | 6 => {
                // A chain x R y, y R z with the goal about x and z.
                let (x, y, z) = (self.near_atom(), self.near_atom(), self.near_atom());
                let r1 = self.rng.pick(&[Rel::Lt, Rel::Le, Rel::Eq]);
                let r2 = self.rng.pick(&[Rel::Lt, Rel::Le, Rel::Eq]);
                hyps.truncate(2);
                hyps.push(fact(r1, x.clone(), y.clone()));
                hyps.push(fact(r2, y, z.clone()));
                let g = fact(self.rng.pick(&RELS), x, z);
                self.perturb(&g)
            }
            _ => {
                // Index-style: lo <= i, i < n, then a goal about i and n.
                let (i, m) = (a(self.rng.pick(&self.atoms)), a(self.rng.pick(&self.atoms)));
                hyps.truncate(1);
                if self.rng.chance(70) {
                    hyps.push(le(c(self.rng.below(2) as i64), i.clone()));
                }
                hyps.push(lt(i.clone(), m.clone()));
                let k = self.rng.below(3) as i64;
                let lhs = match self.rng.below(4) {
                    0 => add(i, c(k)),
                    1 => sub(m.clone(), add(i, c(k))),
                    2 => mul(c(2), i),
                    _ => i,
                };
                let rhs = if self.rng.chance(50) { m } else { c(self.rng.below(2) as i64) };
                let g = fact(self.rng.pick(&RELS), lhs, rhs);
                self.perturb(&g)
            }
        };
        (hyps, goal)
    }
}

pub fn show_expr(e: &Expr) -> String {
    match e {
        Expr::Const(v) => v.to_string(),
        Expr::Atom(k) => ["i", "n", "j", "x", "y", "z", "u", "v"].get(*k as usize).map_or(format!("a{k}"), |s| s.to_string()),
        Expr::Add(x, y) => format!("({} + {})", show_expr(x), show_expr(y)),
        Expr::Sub(x, y) => format!("({} - {})", show_expr(x), show_expr(y)),
        Expr::Mul(x, y) => format!("({} * {})", show_expr(x), show_expr(y)),
        Expr::Div(x, y) => format!("div({}, {})", show_expr(x), show_expr(y)),
        Expr::Rem(x, y) => format!("rem({}, {})", show_expr(x), show_expr(y)),
        Expr::And(x, y) => format!("and({}, {})", show_expr(x), show_expr(y)),
        Expr::Or(x, y) => format!("or({}, {})", show_expr(x), show_expr(y)),
        Expr::Xor(x, y) => format!("xor({}, {})", show_expr(x), show_expr(y)),
        Expr::Shl(x, y) => format!("shl({}, {})", show_expr(x), show_expr(y)),
        Expr::ShrU(x, y) => format!("shr_u({}, {})", show_expr(x), show_expr(y)),
        Expr::ShrS(x, y) => format!("shr_s({}, {})", show_expr(x), show_expr(y)),
        Expr::Flag(k) => format!("flag{k}"),
        Expr::If(f, x, y) => format!("(if {} {{ {} }} else {{ {} }})", show(f), show_expr(x), show_expr(y)),
    }
}

pub fn show(f: &Fact) -> String {
    let r = match f.rel {
        Rel::Eq => "==",
        Rel::Lt => "<",
        Rel::Le => "<=",
        Rel::Fits(Exact::Add) => "+ fits",
        Rel::Fits(Exact::Sub) => "- fits",
        Rel::Fits(Exact::Mul) => "* fits",
    };
    let s = format!("{} {r} {}", show_expr(&f.lhs), show_expr(&f.rhs));
    if f.holds {
        s
    } else {
        format!("not ({s})")
    }
}
