//! Random problems of the shape that programs give `auto`: a few unknowns, a loop invariant
//! or two, lengths and offsets that add up, a counter that moves on, and a goal that follows
//! from some of it. All facts of a problem hold for one assignment (`Problem::model`), so
//! that a goal that is false there must be refused.

use super::*;

/// Facts, a goal, and values for which all the facts hold.
#[derive(Clone, Debug)]
pub struct Problem {
    pub hyps: Vec<Fact>,
    pub goal: Fact,
    pub model: Vec<i64>,
}

pub struct Shapes {
    pub rng: Rng,
    w: u32,
    model: Vec<i64>,
}

/// Unknowns of one problem at most.
pub const MOST: usize = 8;

impl Shapes {
    pub fn new(w: u32, seed: u64) -> Shapes {
        Shapes { rng: Rng::new(seed), w, model: Vec::new() }
    }

    fn small(&mut self) -> i64 {
        self.rng.below(4) as i64
    }

    fn atom(&mut self) -> Expr {
        a(self.rng.below(self.model.len() as u64) as u32)
    }

    /// A value: mostly a small length or index, sometimes at the edge of the width.
    fn value(&mut self) -> i64 {
        let (lo, hi) = (min_of(self.w), max_of(self.w));
        match self.rng.below(16) {
            0 => hi - self.small().min(hi),
            1 => lo + self.small().min(hi),
            2 | 3 => wrap(-self.small(), self.w),
            _ => (self.rng.below(12) as i64).min(hi),
        }
    }

    fn eval(&self, e: &Expr) -> i64 {
        eval(e, self.w, &self.model)
    }

    /// An unknown with a few others or a small literal added or taken away.
    fn sum(&mut self, parts: u64) -> Expr {
        let mut e = self.atom();
        for _ in 0..self.rng.below(parts + 1) {
            let y = if self.rng.chance(35) { c(self.small()) } else { self.atom() };
            e = if self.rng.chance(55) { add(e, y) } else { sub(e, y) };
        }
        if self.rng.chance(6) {
            let k = c(2 + self.small());
            let k = if self.w < 4 { c(1) } else { k };
            e = match self.rng.below(3) {
                0 => div(e, k),
                1 => rem(e, k),
                _ => mul(k, e),
            };
        }
        e
    }

    /// A comparison of two terms that holds in the model.
    fn truth_about(&mut self, x: Expr, y: Expr) -> Fact {
        let (l, r) = (self.eval(&x), self.eval(&y));
        let (x, y, l, r) = if l <= r { (x, y, l, r) } else { (y, x, r, l) };
        let strict = l < r;
        // Not when the difference wraps around.
        let apart = r.checked_sub(l).is_some_and(|d| d <= max_of(self.w));
        match self.rng.below(12) {
            0 if strict => not(eq(x, y)),
            1 if strict => not(le(y, x)),
            2 => not(lt(y, x)),
            3 | 4 if !strict => eq(x, y),
            // `l + d <= r` for the exact distance, when it is small.
            5 | 6 if strict && r.checked_sub(l).is_some_and(|d| d < 6) => {
                let d = c(wrap(r - l, self.w));
                if self.rng.chance(50) {
                    eq(y, add(x, d))
                } else {
                    le(add(x, d), y)
                }
            }
            7 if strict => le(add(x, c(1)), y),
            8 if strict && apart => lt(sub(x, y), c(0)),
            _ if strict && self.rng.chance(60) => lt(x, y),
            _ => le(x, y),
        }
    }

    fn some_fact(&mut self) -> Fact {
        match self.rng.below(10) {
            0..=2 => {
                let x = self.atom();
                self.truth_about(c(0), x)
            }
            3 | 4 => {
                let (x, y) = (self.atom(), self.atom());
                self.truth_about(x, y)
            }
            5 => {
                let (x, y) = (self.sum(1), self.sum(1));
                self.truth_about(x, y)
            }
            6 => {
                let (k, x) = (c(self.small()), self.sum(1));
                self.truth_about(k, x)
            }
            _ => {
                let (x, y) = (self.atom(), self.sum(2));
                self.truth_about(x, y)
            }
        }
    }

    /// An unknown that is defined as a sum of the others, as a `let` or a length is.
    fn definition(&mut self) -> Fact {
        let e = self.sum(2);
        let v = self.eval(&e);
        let x = self.model.len();
        self.model.push(v);
        if self.rng.chance(50) {
            eq(a(x as u32), e)
        } else {
            eq(e, a(x as u32))
        }
    }

    /// `f` as `l <= r`, with a negation and a strict comparison written out.
    fn as_le(f: &Fact) -> Option<(Expr, Expr)> {
        let (l, r) = (f.lhs.clone(), f.rhs.clone());
        Some(match (f.rel, f.holds) {
            (Rel::Le, true) | (Rel::Eq, true) => (l, r),
            (Rel::Lt, true) => (add(l, c(1)), r),
            (Rel::Le, false) => (add(r, c(1)), l),
            (Rel::Lt, false) => (r, l),
            (Rel::Eq, false) | (Rel::Fits(_), _) => return None,
        })
    }

    /// `e` with some occurrences of an unknown replaced by the other side of an equation.
    fn rewrite(&mut self, e: &Expr, hyps: &[Fact]) -> Expr {
        let mut rules = Vec::new();
        for h in hyps.iter().filter(|h| h.rel == Rel::Eq && h.holds) {
            for (x, y) in [(&h.lhs, &h.rhs), (&h.rhs, &h.lhs)] {
                if let Expr::Atom(v) = x {
                    rules.push((*v, y.clone()));
                }
            }
        }
        if rules.is_empty() {
            return e.clone();
        }
        let (v, by) = self.rng.pick(&rules);
        replace(e, v, &by)
    }

    /// A goal that follows from the facts if nothing wraps, or one that is only likely.
    fn goal(&mut self, hyps: &[Fact]) -> Fact {
        let kind = self.rng.below(10);
        let mut f = if kind < 7 && !hyps.is_empty() {
            // The sum of one, two or three of the facts.
            let mut sum: Option<(Expr, Expr)> = None;
            for _ in 0..=self.rng.below(3) {
                let Some((l, r)) = Self::as_le(&self.rng.pick(hyps)) else { continue };
                sum = Some(match sum {
                    None => (l, r),
                    // l + l' <= r + r', or l - r' <= r - l'
                    Some((x, y)) if self.rng.chance(50) => (add(x, l), add(y, r)),
                    Some((x, y)) => (sub(x, r), sub(y, l)),
                });
            }
            match sum {
                Some((l, r)) => match self.rng.below(5) {
                    0 => not(lt(r, l)),
                    1 => le(l, add(r, c(self.small()))),
                    2 => lt(l, add(r, c(1))),
                    _ => le(l, r),
                },
                None => self.some_fact(),
            }
        } else if kind < 9 {
            self.some_fact()
        } else {
            let (x, y) = (self.sum(2), self.sum(2));
            fact(self.rng.pick(&[Rel::Le, Rel::Lt, Rel::Eq]), x, y)
        };
        for _ in 0..self.rng.below(3) {
            f.lhs = self.rewrite(&f.lhs, hyps);
            f.rhs = self.rewrite(&f.rhs, hyps);
        }
        // Collected like terms, as a person writes it.
        if self.rng.chance(70) {
            f.lhs = tidy(&f.lhs);
            f.rhs = tidy(&f.rhs);
        }
        f
    }

    pub fn problem(&mut self) -> Problem {
        let n = 2 + self.rng.below(5) as usize;
        self.model = (0..n).map(|_| 0).collect();
        for i in 0..n {
            self.model[i] = self.value();
        }
        let mut hyps = Vec::new();
        for _ in 0..self.rng.below(3) {
            if self.model.len() < MOST {
                hyps.push(self.definition());
            }
        }
        for _ in 0..3 + self.rng.below(10) {
            hyps.push(self.some_fact());
        }
        shuffle(&mut self.rng, &mut hyps);
        let goal = self.goal(&hyps);
        let mut model = self.model.clone();
        model.resize(FLAGS + MAX_FLAGS, 0);
        Problem { hyps, goal, model }
    }
}

pub fn shuffle<T>(rng: &mut Rng, xs: &mut [T]) {
    for i in (1..xs.len()).rev() {
        xs.swap(i, rng.below(i as u64 + 1) as usize);
    }
}

/// `e` with the unknown `v` replaced by `by`.
pub fn replace(e: &Expr, v: u32, by: &Expr) -> Expr {
    match e {
        Expr::Atom(x) if *x == v => by.clone(),
        _ => map(e, &mut |x| replace(x, v, by)),
    }
}

/// `e` with `f` applied to each operand, those of conditions included.
pub fn map(e: &Expr, f: &mut dyn FnMut(&Expr) -> Expr) -> Expr {
    let mut go = |x: &Expr| Box::new(f(x));
    match e {
        Expr::Const(_) | Expr::Atom(_) | Expr::Flag(_) => e.clone(),
        Expr::Add(x, y) => Expr::Add(go(x), go(y)),
        Expr::Sub(x, y) => Expr::Sub(go(x), go(y)),
        Expr::Mul(x, y) => Expr::Mul(go(x), go(y)),
        Expr::Div(x, y) => Expr::Div(go(x), go(y)),
        Expr::Rem(x, y) => Expr::Rem(go(x), go(y)),
        Expr::And(x, y) => Expr::And(go(x), go(y)),
        Expr::Or(x, y) => Expr::Or(go(x), go(y)),
        Expr::Xor(x, y) => Expr::Xor(go(x), go(y)),
        Expr::Shl(x, y) => Expr::Shl(go(x), go(y)),
        Expr::ShrU(x, y) => Expr::ShrU(go(x), go(y)),
        Expr::ShrS(x, y) => Expr::ShrS(go(x), go(y)),
        Expr::If(c, x, y) => {
            let c = Fact { lhs: *go(&c.lhs), rhs: *go(&c.rhs), ..(**c).clone() };
            Expr::If(Box::new(c), go(x), go(y))
        }
    }
}

pub fn map_fact(f: &Fact, g: &mut dyn FnMut(&Expr) -> Expr) -> Fact {
    Fact { lhs: g(&f.lhs), rhs: g(&f.rhs), ..f.clone() }
}

/// `e`, when it is a sum, with equal terms that cancel left out and the literals added up.
pub fn tidy(e: &Expr) -> Expr {
    fn collect(e: &Expr, sign: i64, out: &mut Vec<(Expr, i64)>, k: &mut i64) {
        match e {
            Expr::Add(x, y) => {
                collect(x, sign, out, k);
                collect(y, sign, out, k);
            }
            Expr::Sub(x, y) => {
                collect(x, sign, out, k);
                collect(y, -sign, out, k);
            }
            Expr::Const(v) => *k = k.wrapping_add(v.wrapping_mul(sign)),
            _ => match out.iter_mut().find(|t| t.0 == *e) {
                Some(t) => t.1 += sign,
                None => out.push((e.clone(), sign)),
            },
        }
    }
    let (mut terms, mut k) = (Vec::new(), 0i64);
    collect(e, 1, &mut terms, &mut k);
    let mut sum: Option<Expr> = None;
    terms.sort_by_key(|t| t.1 < 0);
    for (t, n) in terms {
        for _ in 0..n.unsigned_abs() {
            sum = Some(match sum {
                None if n > 0 => t.clone(),
                None => sub(c(0), t.clone()),
                Some(s) if n > 0 => add(s, t.clone()),
                Some(s) => sub(s, t.clone()),
            });
        }
    }
    match sum {
        None => c(k),
        Some(s) if k > 0 => add(s, c(k)),
        Some(s) if k < 0 && k != i64::MIN => sub(s, c(-k)),
        Some(s) => s,
    }
}

impl Shapes {
    /// `p`, for whose goal it was the last problem made here, with changes that do not
    /// matter: the facts shuffled, the unknowns numbered in another way, 20 facts about other
    /// unknowns, 20 more facts that are about the same unknowns too, and all of that.
    pub fn variants(&mut self, p: &Problem) -> Vec<Problem> {
        let mut shuffled = p.clone();
        shuffle(&mut self.rng, &mut shuffled.hyps);
        let own = self.model.len();
        let renamed = self.renamed(p, own);
        let mut out = vec![shuffled, renamed];
        for shared in [false, true] {
            let mut more = p.clone();
            let before = self.model.clone();
            for _ in 0..8 {
                let v = self.value();
                self.model.push(v);
            }
            while more.hyps.len() < p.hyps.len() + 20 {
                let f = self.some_fact();
                let mut own_only = true;
                let mut other_only = true;
                map_fact(&f, &mut |e| {
                    each_atom(e, &mut |v| {
                        own_only &= (v as usize) < own;
                        other_only &= (v as usize) >= own;
                    });
                    e.clone()
                });
                if !own_only && (shared || other_only) {
                    more.hyps.push(f);
                }
            }
            shuffle(&mut self.rng, &mut more.hyps);
            more.model = self.model.clone();
            self.model = before;
            out.push(more);
        }
        let last = out[3].clone();
        let all = self.renamed(&last, last.model.len());
        out.push(all);
        out
    }

    fn renamed(&mut self, p: &Problem, atoms: usize) -> Problem {
        let mut to: Vec<u32> = (0..atoms as u32).collect();
        shuffle(&mut self.rng, &mut to);
        fn rename(e: &Expr, to: &[u32]) -> Expr {
            match e {
                Expr::Atom(v) => a(to[*v as usize]),
                _ => map(e, &mut |x| rename(x, to)),
            }
        }
        let mut model = p.model.clone();
        for (i, t) in to.iter().enumerate() {
            model[*t as usize] = p.model[i];
        }
        let go = |f: &Fact| map_fact(f, &mut |e| rename(e, &to));
        Problem { hyps: p.hyps.iter().map(go).collect(), goal: go(&p.goal), model }
    }
}

pub fn each_atom(e: &Expr, f: &mut dyn FnMut(u32)) {
    match e {
        Expr::Atom(v) => f(*v),
        _ => operands(e).into_iter().for_each(|x| each_atom(x, f)),
    }
}
