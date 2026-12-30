//! Each step says only what follows. Random steps, with what they need looked for first, on numbers of three and four bits: what
//! the reader holds afterwards is compared with the values of all variables, for every choice of the unknowns that satisfies the facts.

use super::*;
use crate::numbers::{Fact, Number, Op, Rel};

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % n
    }

    fn of<T: Clone>(&mut self, all: &[T]) -> T {
        all[self.below(all.len())].clone()
    }
}

/// The unknowns and the flags of a problem, as numbers.
#[derive(Clone, Copy, Debug)]
struct World {
    bits: u32,
    unknowns: [i128; 2],
    flags: [i128; 2],
}

fn worlds(bits: u32) -> Vec<World> {
    let half = 1i128 << (bits - 1);
    let mut all = Vec::new();
    for x in -half..half {
        for y in -half..half {
            all.extend((0..4).map(|f| World { bits, unknowns: [x, y], flags: [f & 1, f >> 1] }));
        }
    }
    all
}

/// Some number for what is not known: an operation by 0, or on a number that is not of the width.
fn anything(a: i128, b: i128) -> i128 {
    (a * 7 + b * 3).rem_euclid(5) - 2
}

impl World {
    fn wrap(&self, x: i128) -> i128 {
        let all = 1i128 << self.bits;
        (x + all / 2).rem_euclid(all) - all / 2
    }

    /// Each operation of the language, bit by bit where it is about bits.
    fn whole(&self, op: Op, a: i128, b: i128) -> i128 {
        let count = u32::try_from(b.rem_euclid(i128::from(self.bits))).expect("small");
        let bits = |f: &dyn Fn(bool, bool) -> bool| {
            // Numbers here have fewer than 60 bits, and the last one is the sign.
            let bit = |x: i128, i: u32| x >> i & 1 == 1;
            let sum: i128 = (0..60).filter(|i| f(bit(a, *i), bit(b, *i))).map(|i| 1i128 << i).sum();
            sum - if f(a < 0, b < 0) { 1i128 << 60 } else { 0 }
        };
        match op {
            Op::Add => a + b,
            Op::Sub => a - b,
            Op::Mul => a * b,
            Op::Div | Op::Rem if b == 0 => anything(a, i128::from(op == Op::Rem)),
            Op::Div => a / b,
            Op::Rem => a % b,
            Op::And => bits(&|x, y| x && y),
            Op::Or => bits(&|x, y| x || y),
            Op::Xor => bits(&|x, y| x != y),
            Op::Shl => a << count,
            Op::ShrS => a.div_euclid(1 << count),
            Op::ShrU if self.wrap(a) != a => anything(a, b.rem_euclid(i128::from(self.bits))),
            Op::ShrU if count == 0 => a,
            Op::ShrU => a.rem_euclid(1 << self.bits) >> count,
        }
    }

    fn number(&self, n: &Number) -> i128 {
        match n {
            Number::Const(c) => self.wrap(i128::from(*c)),
            Number::Unknown(a) => self.unknowns[*a as usize],
            Number::Flag(a) => self.flags[*a as usize],
            Number::Op(op, a, b) => self.wrap(self.whole(*op, self.number(a), self.number(b))),
            Number::If(c, a, b) => self.number(if self.fact(c) { a } else { b }),
        }
    }

    fn fact(&self, f: &Fact) -> bool {
        let (a, b) = (self.number(&f.lhs), self.number(&f.rhs));
        let is = match f.rel {
            Rel::Eq => a == b,
            Rel::Lt => a < b,
            Rel::Le => a <= b,
            Rel::Fits(op) => {
                let whole = self.whole(op, a, b);
                self.wrap(whole) == whole
            }
        };
        is == f.holds
    }

    /// The values of the variables, each of which is made from earlier ones.
    fn values(&self, vars: &[Var]) -> Vec<i128> {
        let mut of: Vec<i128> = Vec::new();
        for v in vars {
            let p = |p: &Poly| p.value(&of);
            let x = match v {
                Var::Unknown(a) => self.unknowns.get(*a as usize).copied().unwrap_or(0),
                Var::Flag(a) => self.flags.get(*a as usize).copied().unwrap_or(0),
                Var::Wrap(a) => self.wrap(p(a)),
                Var::Floor(a, c) => p(a).div_euclid(1 << c),
                Var::Name(a) => p(a),
                Var::Quotient(a, b) => self.whole(Op::Div, p(a), p(b)),
                Var::Remainder(a, b) => self.whole(Op::Rem, p(a), p(b)),
                Var::And(a, b) => self.whole(Op::And, p(a), p(b)),
                Var::Shift(op, a, k) => self.whole(*op, p(a), p(k)),
                Var::If(c, a, b) => p(if self.fact(c) { a } else { b }),
            };
            of.push(x);
        }
        of
    }
}

fn holds(f: &Form, of: &[i128]) -> bool {
    match f {
        Form::AtMost(p) => p.value(of) <= 0,
        Form::Equal(p) => p.value(of) == 0,
        Form::Divides(k, p) => p.value(of).rem_euclid(1 << k) == 0,
        Form::All(all) => all.iter().all(|f| holds(f, of)),
        Form::Any(any) => any.iter().any(|f| holds(f, of)),
    }
}

fn said(s: &Said, w: &World) -> bool {
    match s {
        Said::Fact(f) => w.fact(f),
        Said::All(all) => all.iter().all(|s| said(s, w)),
        Said::Any(any) => any.iter().any(|s| said(s, w)),
    }
}

const OPS: [Op; 11] = [Op::Add, Op::Sub, Op::Mul, Op::Div, Op::Rem, Op::And, Op::Or, Op::Xor, Op::Shl, Op::ShrU, Op::ShrS];

fn random_number(r: &mut Random, depth: u32) -> Number {
    match r.below(if depth == 0 { 4 } else { 10 }) {
        0 => Number::Const(r.below(20) as i64 - 9),
        1 | 2 => Number::Unknown(r.below(2) as u32),
        3 => Number::Flag(r.below(2) as u32),
        4 | 5 => {
            Number::If(Box::new(random_fact(r, depth - 1)), Box::new(random_number(r, depth - 1)), Box::new(random_number(r, depth - 1)))
        }
        _ => Number::Op(r.of(&OPS), Box::new(random_number(r, depth - 1)), Box::new(random_number(r, depth - 1))),
    }
}

fn random_fact(r: &mut Random, depth: u32) -> Fact {
    let rel = r.of(&[Rel::Eq, Rel::Lt, Rel::Le, Rel::Lt, Rel::Eq, Rel::Fits(Op::Add), Rel::Fits(Op::Sub), Rel::Fits(Op::Mul)]);
    let truth = |r: &mut Random| Number::If(Box::new(random_fact(r, 0)), Box::new(Number::Const(1)), Box::new(Number::Const(0)));
    let lhs = if depth > 0 && r.below(4) == 0 { truth(r) } else { random_number(r, depth) };
    let rhs = if r.below(2) == 0 { Number::Const(r.below(4) as i64 - 1) } else { random_number(r, depth) };
    Fact { rel, lhs, rhs, holds: r.below(3) > 0 }
}

/// What a fact says is what it is, also when a condition was decided.
#[test]
fn a_fact_with_choices_says_what_it_is() {
    let mut r = Random(77);
    let mut decided = 0;
    for _ in 0..6000 {
        let bits = 2 + r.below(2) as u32;
        let f = random_fact(&mut r, 3);
        for want in [true, false] {
            let Some(s) = says(bits, &f, want) else { continue };
            for w in worlds(bits) {
                assert_eq!(said(&s, &w), w.fact(&f) == want, "{f:?} for {w:?}");
            }
            let Some(c) = first_condition(&s).cloned() else { continue };
            for value in [true, false] {
                let Some(part) = s.when(bits, &c, value) else { continue };
                decided += 1;
                for w in worlds(bits).iter().filter(|w| w.fact(&c) == value) {
                    assert_eq!(said(&part, w), said(&s, w), "{f:?} when {c:?} is {value} for {w:?}");
                }
            }
        }
    }
    assert!(decided > 3000, "{decided}");
}

// ----- random steps -----

fn write(out: &mut Vec<u8>, mut n: u128) {
    while n > 127 {
        out.push((n & 127) as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

fn write_signed(out: &mut Vec<u8>, n: i128) {
    write(out, if n < 0 { (!n).cast_unsigned() << 1 | 1 } else { n.cast_unsigned() << 1 });
}

fn write_poly(out: &mut Vec<u8>, p: &Poly) {
    write(out, p.terms().count() as u128);
    for (vars, c) in p.terms() {
        write_signed(out, c);
        write(out, vars.len() as u128);
        vars.iter().for_each(|v| write(out, *v as u128));
    }
}

struct Steps<'a> {
    r: Reader<'a>,
    random: Random,
    worlds: Vec<World>,
    /// How often each step was followed.
    count: [u32; 64],
}

impl Steps<'_> {
    /// Tries a step. What it says has to hold for all values that the facts leave.
    fn step(&mut self, bytes: &[u8]) -> bool {
        let bytes: &'static [u8] = bytes.to_vec().leak();
        let (vars, facts) = (self.r.vars.len(), self.r.facts.len());
        self.r.bytes = bytes;
        let done = self.r.step(0);
        let what = format!("{bytes:?} from {:?}", self.r.given);
        if done.is_none() || !self.r.bytes.is_empty() {
            self.r.vars.truncate(vars);
            self.r.facts.truncate(facts);
            return false;
        }
        self.count[bytes[0] as usize] += 1;
        for w in &self.worlds {
            assert_ne!(done, Some(true), "refuted {w:?} by {what}");
            let of = w.values(&self.r.vars);
            for f in &self.r.facts[facts..] {
                assert!(holds(f, &of), "a step says what is not so for {w:?}: {what}");
            }
        }
        if done == Some(true) {
            self.r.facts.truncate(facts);
        }
        true
    }

    fn back(&self, place: usize) -> u128 {
        (self.r.facts.len() - place) as u128
    }

    fn poly(&mut self) -> Poly {
        let mut p = Poly::number(self.random.below(9) as i128 - 4);
        for _ in 0..self.random.below(3) {
            if self.r.vars.is_empty() {
                break;
            }
            let v = Poly::var(self.random.below(self.r.vars.len())).expect("few");
            let m = self.random.of(&[1, 1, 1, -1, -1, 2, 3, 4, -8]);
            p = p.plus(&v, m).expect("small");
        }
        if self.random.below(3) == 0 && !self.r.vars.is_empty() {
            return Poly::var(self.random.below(self.r.vars.len())).expect("few");
        }
        p
    }

    /// A small number that is not below 0.
    fn tame(&mut self) -> Poly {
        let mut p = Poly::number(self.random.below(4) as i128);
        for m in [1, 2] {
            if let (Some(v), true) = (self.some_var(|v| matches!(v, Var::Flag(_))), self.random.below(3) > 0) {
                p = Poly::var(v).and_then(|v| p.plus(&v, m)).expect("small");
            }
        }
        p
    }

    /// The place of a fact `p + k <= 0` for some `k`, which is made if the reader has none: from one for each variable.
    fn above(&mut self, p: &Poly) -> Option<(usize, i128)> {
        let number = |f: &Form, p: &Poly| if let Form::AtMost(q) = f { q.plus(p, -1)?.as_number() } else { None };
        let found = self.r.facts.iter().enumerate().filter_map(|(at, f)| Some((at, number(f, p)?))).max_by_key(|f| f.1);
        if found.is_some() && self.random.below(4) > 0 {
            return found;
        }
        let mut parts = Vec::new();
        for (vars, c) in p.terms().filter(|t| !t.0.is_empty()) {
            let mut one = Poly::number(c.signum());
            for v in vars {
                one = one.times(&Poly::var(v)?)?;
            }
            let own = self.r.facts.iter().enumerate().filter_map(|(at, f)| Some((at, number(f, &one)?))).max_by_key(|f| f.1);
            parts.push((own?.0, c.abs()));
        }
        let mut out = vec![1];
        write(&mut out, parts.len() as u128);
        for (at, m) in parts {
            write(&mut out, self.back(at));
            write_signed(&mut out, m);
        }
        out.extend([0, 1]);
        self.step(&out).then_some(())?;
        let at = self.r.facts.len() - 1;
        Some((at, number(&self.r.facts[at], p)?))
    }

    /// Bytes for the least (`sign` -1) or the greatest value of `p`.
    fn end(&mut self, p: &Poly, sign: i128) -> Option<Option<usize>> {
        if p.as_number().is_some() {
            return Some(None);
        }
        self.above(&p.scaled(sign)?).map(|f| Some(f.0))
    }

    /// Facts for the ends of these, and then a step that has their places at the end.
    fn with_ends(&mut self, mut start: Vec<u8>, of: &[(&Poly, i128)]) -> bool {
        let places: Option<Vec<_>> = of.iter().map(|(p, sign)| self.end(p, *sign)).collect();
        let Some(places) = places else { return false };
        for p in places {
            match p {
                Some(p) => write(&mut start, self.back(p)),
                None => start.push(0),
            }
        }
        self.step(&start)
    }

    fn some_fact(&mut self, which: impl Fn(&Form) -> bool) -> Option<usize> {
        let all: Vec<usize> = (0..self.r.facts.len()).filter(|i| which(&self.r.facts[*i])).collect();
        if all.is_empty() {
            None
        } else {
            Some(self.random.of(&all))
        }
    }

    fn some_var(&mut self, which: impl Fn(&Var) -> bool) -> Option<usize> {
        let all: Vec<usize> = (0..self.r.vars.len()).filter(|i| which(&self.r.vars[*i])).collect();
        if all.is_empty() {
            None
        } else {
            Some(self.random.of(&all))
        }
    }

    fn try_something(&mut self) -> Option<bool> {
        let bits = self.r.bits;
        // What `REFUTE` and `CLOSE` need is seldom there.
        let code = match self.random.below(20) {
            0 => 10,
            1 => 9,
            _ => self.random.below(35) as u8,
        };
        let mut out = vec![code];
        let mut both = [self.poly(), self.poly()];
        // Some steps are for small numbers.
        for p in &mut both {
            if matches!(code, 18 | 21 | 25..=28) && self.random.below(4) > 0 {
                *p = self.tame();
            }
        }
        let [p, q] = both;
        // A sign, and whether it is written as 1.
        let (sign, turned): (i128, u8) = self.random.of(&[(1, 0), (-1, 1)]);
        Some(match code {
            0 => {
                write(&mut out, self.random.below(self.r.given.len()) as u128);
                self.step(&out)
            }
            // Sums: a random one, whatever comes out.
            1..=3 => {
                if code == 3 {
                    write(&mut out, self.random.below(bits as usize + 1) as u128);
                }
                let n = self.random.below(4);
                write(&mut out, n as u128);
                for _ in 0..n {
                    write(&mut out, 1 + self.random.below(self.r.facts.len() + 1) as u128);
                    let m = self.random.of(&[1, 1, 2, 3, -1]);
                    write_signed(&mut out, m);
                }
                if code == 1 {
                    write(&mut out, self.random.below(3) as u128);
                }
                if code < 3 {
                    write(&mut out, self.random.of(&[1, 1, 2, 3, 4]));
                }
                self.step(&out)
            }
            4 => {
                let at = self.some_fact(|f| matches!(f, Form::Equal(_) | Form::Divides(..)))?;
                write(&mut out, self.back(at));
                write_poly(&mut out, &p);
                self.step(&out)
            }
            5 => {
                for _ in 0..2 {
                    let at = self.some_fact(|f| matches!(f, Form::AtMost(_)))?;
                    write(&mut out, self.back(at));
                }
                self.step(&out)
            }
            6 | 8 | 14 => {
                write_poly(&mut out, &p);
                self.step(&out)
            }
            7 => {
                write_poly(&mut out, &p);
                write_poly(&mut out, &q);
                self.with_ends(out, &[(&p, -1), (&p, 1), (&q, -1), (&q, 1)])
            }
            9 => {
                // An alternative is refuted by a fact that it contradicts.
                let at = self.some_fact(|f| matches!(f, Form::Any(_)))?;
                let Form::Any(any) = self.r.facts[at].clone() else { return None };
                let i = self.random.below(any.len());
                let Form::AtMost(p) = &any[i] else { return None };
                let (other, _) = self.above(&p.scaled(-1)?)?;
                write(&mut out, self.back(at));
                write(&mut out, i as u128);
                if p.as_number().is_none_or(|k| k <= 0) {
                    out.extend([1, 2, 1, 2]);
                    write(&mut out, self.back(other) + 1);
                    out.extend([2, 0, 1]);
                }
                self.step(&out)
            }
            10 => {
                // A wrapped number and what it was, or two numbers that differ by a multiple.
                let v = self.some_var(|v| matches!(v, Var::Wrap(_)))?;
                let mut wrap = vec![12];
                write(&mut wrap, v as u128);
                self.step(&wrap);
                let by = self.r.facts.len() - 1;
                let Form::Divides(k, x) = self.r.facts[by].clone() else { return None };
                let all = 1i128 << k;
                // Coefficients around 0 are those of a small number.
                let mut small = Poly::number(0);
                for (vars, c) in x.terms() {
                    let c = if c > all / 2 { c - all } else { c };
                    let c = if vars.is_empty() && self.random.below(2) == 0 { c - all } else { c };
                    let one = vars.iter().try_fold(Poly::number(c), |p, v| p.times(&Poly::var(*v)?))?;
                    small = small.plus(&one, 1)?;
                }
                let mut ends = Vec::new();
                for sign in [1i128, -1] {
                    let (at, k) = self.above(&small.scaled(sign)?)?;
                    // It says that this is at most -k.
                    if -k > all - 1 + self.random.below(20) as i128 / 19 {
                        return None;
                    }
                    let mut weaker = vec![1, 1];
                    write(&mut weaker, self.back(at));
                    weaker.push(2);
                    write(&mut weaker, (k + all - 1).max(0).cast_unsigned());
                    weaker.push(1);
                    self.step(&weaker).then_some(())?;
                    ends.push(self.r.facts.len() - 1);
                }
                write(&mut out, self.back(by));
                ends.iter().for_each(|e| write(&mut out, self.back(*e)));
                self.step(&out)
            }
            11 => {
                let v = self.some_var(|v| matches!(v, Var::Unknown(_) | Var::Flag(_) | Var::Wrap(_)))?;
                write(&mut out, v as u128);
                self.step(&out)
            }
            12 => {
                let v = self.some_var(|v| matches!(v, Var::Wrap(_)))?;
                write(&mut out, v as u128);
                self.step(&out)
            }
            13 => {
                write_poly(&mut out, &p);
                write(&mut out, 1 + self.random.below(bits as usize) as u128);
                self.step(&out)
            }
            15 | 16 => {
                let v = self.some_var(|v| matches!(v, Var::If(..)))?;
                write(&mut out, v as u128);
                if code == 16 {
                    let Var::If(_, a, b) = self.r.vars[v].clone() else { return None };
                    out.push(turned);
                    let mut ends = Vec::new();
                    for p in [&a, &b] {
                        ends.push(match p.as_number() {
                            None => self.above(&p.scaled(sign)?)?,
                            Some(_) => {
                                // 0 <= 0
                                self.step(&[1, 0, 0, 1]);
                                (self.r.facts.len() - 1, -sign * p.as_number()?)
                            }
                        });
                    }
                    let least = ends[0].1.min(ends[1].1) - self.random.below(2) as i128;
                    let mut places = Vec::new();
                    for (at, k) in ends {
                        let mut weaker = vec![1, 1];
                        write(&mut weaker, self.back(at));
                        weaker.push(2);
                        write(&mut weaker, (k - least).cast_unsigned());
                        weaker.push(1);
                        self.step(&weaker).then_some(())?;
                        places.push(self.r.facts.len() - 1);
                    }
                    places.iter().for_each(|e| write(&mut out, self.back(*e)));
                }
                self.step(&out)
            }
            17..=20 => {
                write_poly(&mut out, &p);
                let q = if self.random.below(2) == 0 { Poly::number(self.random.below(9) as i128 - 4) } else { q };
                write_poly(&mut out, &q);
                let mut places = Vec::new();
                if q.as_number().is_none() {
                    places.push(self.end(&q, -1)?);
                }
                let first = places.len();
                let a = p.scaled(sign)?;
                match code {
                    17 => {}
                    18 => places.push(self.end(&a, -1)?),
                    _ => {
                        places.push(self.end(&a, 1)?);
                        if code == 19 {
                            // The least or the greatest divisor, whichever is right.
                            let size = q.as_number().map_or(q.clone(), |k| Poly::number(k.abs()));
                            let end = self.random.of(&[1, -1]);
                            places.push(self.end(&size, end)?);
                        }
                    }
                }
                for (i, p) in places.iter().enumerate() {
                    if i == first && code != 17 {
                        out.push(turned);
                    }
                    match p {
                        Some(p) => write(&mut out, self.back(*p)),
                        None => out.push(0),
                    }
                }
                self.step(&out)
            }
            21 => {
                let b = if self.random.below(2) == 0 { Poly::number(1 + self.random.below(8) as i128) } else { self.poly() };
                let a = b.times(&p)?.plus(&q, 1)?;
                for p in [&a, &b, &p, &q] {
                    write_poly(&mut out, p);
                }
                let room = b.plus(&q, -1)?;
                self.with_ends(out, &[(&p, -1), (&q, -1), (&room, -1)])
            }
            22 => {
                write_poly(&mut out, &Poly::number(self.random.below(40) as i128 - 20));
                write_poly(&mut out, &p);
                self.step(&out)
            }
            23 => {
                let v = self.some_var(|v| matches!(v, Var::And(..)))?;
                write_signed(&mut out, self.random.below(40) as i128 - 20);
                write(&mut out, v as u128);
                self.step(&out)
            }
            24 => {
                let mut of = [p.clone(), p];
                let mut at = None;
                if let (Some(e), true) = (self.some_fact(|f| matches!(f, Form::Equal(_))), self.random.below(2) == 0) {
                    let Form::Equal(x) = self.r.facts[e].clone() else { return None };
                    of[1] = of[0].plus(&x, -1)?;
                    at = Some(e);
                }
                of.iter().for_each(|p| write_poly(&mut out, p));
                if let Some(at) = at.filter(|_| of[0] != of[1]) {
                    write(&mut out, self.back(at));
                }
                self.step(&out)
            }
            25 => {
                let k = self.random.below(4) as u32;
                let a = p.scaled(1 << self.random.below(4))?;
                let mut none = vec![3];
                write(&mut none, u128::from(k));
                none.push(0);
                self.step(&none);
                let at = self.r.facts.len() - 1;
                let ends = [self.end(&q, -1)?, self.end(&q, 1)?];
                write_poly(&mut out, &a);
                write_poly(&mut out, &q);
                write(&mut out, self.back(at));
                for e in ends {
                    match e {
                        Some(e) => write(&mut out, self.back(e)),
                        None => out.push(0),
                    }
                }
                self.step(&out)
            }
            26 => {
                write_poly(&mut out, &p);
                write_poly(&mut out, &q);
                self.with_ends(out, &[(&p, -1)])
            }
            27 | 28 => {
                write_poly(&mut out, &p);
                write_poly(&mut out, &q);
                write(&mut out, self.random.below(6) as u128);
                self.with_ends(out, &[(&p, -1), (&p, 1), (&q, -1), (&q, 1)])
            }
            29 => {
                write_poly(&mut out, &p);
                write_poly(&mut out, &q);
                self.step(&out)
            }
            30 | 31 => {
                // One of a small number, by a number that `SHIFTED` needs to be one.
                let mut define = vec![34, 8 + self.random.below(3) as u8];
                write_poly(&mut define, &if self.random.below(2) == 0 { self.tame() } else { p });
                write_poly(&mut define, &if code == 30 { Poly::number(self.random.below(9) as i128 - 4) } else { q });
                self.step(&define);
                let v = self.some_var(|v| matches!(v, Var::Shift(..)))?;
                let Var::Shift(op, a, _) = self.r.vars[v].clone() else { return None };
                write(&mut out, v as u128);
                let ends = [(&a, -1), (&a, 1)];
                self.with_ends(out, if code == 31 || op == Op::ShrU { &ends } else { &[] })
            }
            32 => {
                let v = self.some_var(|v| !matches!(v, Var::Unknown(_) | Var::Flag(_)))?;
                write(&mut out, v as u128);
                let two = !matches!(self.r.vars[v], Var::Wrap(_) | Var::Floor(..) | Var::Name(_));
                for _ in 0..1 + usize::from(two) {
                    match self.some_fact(|f| matches!(f, Form::Equal(_))) {
                        Some(e) if self.random.below(3) > 0 => write(&mut out, self.back(e)),
                        _ => out.push(0),
                    }
                }
                self.step(&out)
            }
            33 => {
                // The same parts in another order and shape, with one of them three times.
                let (x, y) = (self.poly(), Poly::number(self.random.below(9) as i128));
                for (shape, parts) in [([1, 0, 1, 0, 0], [&p, &q, &x]), ([1, 1, 0, 0, 0], [&x, &p, &q])] {
                    let mut parts = parts.into_iter();
                    let whole = self.random.below(4) == 0;
                    if whole {
                        // y ^ y in front.
                        out.push(1);
                        out.push(1);
                        for _ in 0..2 {
                            out.push(0);
                            write_poly(&mut out, &y);
                        }
                    }
                    for s in shape {
                        out.push(s);
                        if s == 0 {
                            write_poly(&mut out, parts.next()?);
                        }
                    }
                }
                self.step(&out)
            }
            _ => {
                let kind = self.random.below(12) as u8;
                out.push(kind);
                match kind {
                    0 | 1 => write(&mut out, self.random.below(2) as u128),
                    11 => {
                        let v = self.some_var(|v| matches!(v, Var::If(..)))?;
                        write(&mut out, v as u128);
                        write_poly(&mut out, &p);
                    }
                    _ => write_poly(&mut out, &p),
                }
                if kind == 3 {
                    write(&mut out, 1 + self.random.below(bits as usize) as u128);
                }
                if kind >= 5 {
                    let q = if self.random.below(2) == 0 { Poly::number(self.random.below(9) as i128 - 4) } else { q };
                    write_poly(&mut out, &q);
                }
                self.step(&out)
            }
        })
    }
}

#[test]
fn every_step_says_only_what_follows() {
    let mut count = [0u32; 64];
    let less = |a: Number, b: Number| Fact { rel: Rel::Lt, lhs: a, rhs: b, holds: true };
    for round in 0..900u64 {
        let mut random = Random(round * 1_000_003 + 17);
        let bits = 3 + random.below(2) as u32;
        // A goal that does not always hold, a divisor above 0, and facts that leave something.
        let mut given = vec![random_fact(&mut random, 2), less(Number::Const(0), Number::Unknown(1))];
        given.extend((0..2).map(|_| random_fact(&mut random, 2)));
        let left: Vec<World> = worlds(bits).into_iter().filter(|w| !w.fact(&given[0]) && given[1..].iter().all(|f| w.fact(f))).collect();
        if left.is_empty() {
            continue;
        }
        // Some of them are enough to find what is wrong.
        let some = left.iter().step_by(1 + left.len() / 24).copied().collect();
        let r = Reader { bits, bytes: &[], given: given.iter().collect(), decided: vec![], vars: vec![], facts: vec![], used: vec![] };
        let mut steps = Steps { r, random, worlds: some, count: [0; 64] };
        for i in 0..given.len() {
            steps.step(&[0, i as u8]);
        }
        for v in 0..steps.r.vars.len().min(12) {
            steps.step(&[11, v as u8]);
        }
        for _ in 0..250 {
            if steps.r.facts.len() > 90 || steps.r.vars.len() > 60 {
                break;
            }
            steps.try_something();
        }
        count.iter_mut().zip(steps.count).for_each(|(a, b)| *a += b);
    }
    let seldom: Vec<_> = count.iter().enumerate().take(35).filter(|c| *c.1 < 60).collect();
    assert!(seldom.is_empty(), "steps that were followed less than 60 times: {seldom:?} of {count:?}");
}

/// Steps that are seldom wrong by chance: once with what they need, and once with a little less.
#[test]
fn a_step_needs_all_that_it_names() {
    let goal = Fact { rel: Rel::Lt, lhs: Number::Unknown(0), rhs: Number::Const(0), holds: true };
    let step = |vars: Vec<Var>, facts: Vec<Form>, bytes: &'static [u8]| {
        let mut r = Reader { bits: 8, bytes, given: vec![&goal], decided: vec![], vars, facts, used: vec![] };
        r.step(0) == Some(false) && r.bytes.is_empty()
    };
    let x = Poly::var(0).expect("few");
    // 2^2 divides x: it does not say that 2^3 does.
    let divides = |k| vec![Form::Divides(k, x.clone())];
    assert!(step(vec![Var::Unknown(0)], divides(3), &[3, 3, 1, 1, 2]));
    assert!(!step(vec![Var::Unknown(0)], divides(2), &[3, 3, 1, 1, 2]));
    // A choice is at most what both of its arms are at most.
    let choice = |b| vec![Var::Unknown(0), Var::If(goal.clone(), Poly::number(0), Poly::number(b))];
    let small = || vec![Form::AtMost(x.plus(&Poly::number(3), -1).expect("small")); 2];
    assert!(step(choice(0), small(), &[16, 1, 0, 1, 1]));
    assert!(!step(choice(1), small(), &[16, 1, 0, 1, 1]));
    // The numbers of an equation are divided without a rest: 2x + 1 = 0 does not say that x + 1 is 0.
    let twice = |k| vec![Form::Equal(x.plus(&x, 1).and_then(|p| p.plus(&Poly::number(k), 1)).expect("small"))];
    assert!(step(vec![Var::Unknown(0)], twice(2), &[2, 1, 1, 2, 2]));
    assert!(!step(vec![Var::Unknown(0)], twice(1), &[2, 1, 1, 2, 2]));
    // Chains of exclusive ors are equal if they have the same parts and the same number: x and x, not x and y, nor x ^ 1 and x.
    let two = || vec![Var::Unknown(0), Var::Unknown(1)];
    assert!(step(two(), vec![], &[33, 0, 1, 2, 1, 0, 0, 1, 2, 1, 0]));
    assert!(!step(two(), vec![], &[33, 0, 1, 2, 1, 0, 0, 1, 2, 1, 1]));
    assert!(!step(two(), vec![], &[33, 1, 0, 1, 2, 1, 0, 0, 1, 2, 0, 0, 1, 2, 1, 0]));
    // Numbers of the width are between its ends, and nothing else is for its name alone: -128 / -1 is 128, and a sum has no ends.
    let (one, least) = (|| Poly::number(-1), || Poly::number(-128));
    for (v, has_ends) in [
        (Var::Unknown(0), true),
        (Var::Wrap(least()), true),
        (Var::Flag(0), true),
        (Var::Quotient(least(), one()), false),
        (Var::Remainder(least(), one()), false),
        (Var::Floor(least(), 1), false),
        (Var::Name(Poly::number(1000)), false),
        (Var::And(least(), one()), false),
        (Var::Shift(Op::Shl, least(), one()), false),
        (Var::If(goal.clone(), Poly::number(1000), Poly::number(1000)), false),
    ] {
        assert_eq!(step(vec![v.clone()], vec![], &[11, 0]), has_ends, "{v:?}");
    }
}
