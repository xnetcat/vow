//! The errors of `std/math.vow`, measured against a reference with more than 250 bits that
//! this file computes itself from series and exact arithmetic: no function of the standard
//! library of Rust decides a result (some give a first guess, which is then corrected).
//!
//! `VOW_FLOATS=N` measures N arguments of each function instead of the default, and
//! `-- --nocapture` prints the largest error of each. The bounds here are those that
//! `std/math.vow` states.

mod common;
use common::*;

use std::cmp::Ordering;
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::Duration;

// ----- Fixed point numbers -----

/// A number at least 0 with 128 bits before the point and `64 * (N - 2)` after it, lowest
/// word first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Fix<const N: usize>([u64; N]);

type Num = Fix<7>;
/// Enough digits of pi for the largest `f64`.
type Wide = Fix<24>;

impl<const N: usize> Fix<N> {
    const ZERO: Self = Fix([0; N]);

    fn int(v: u64) -> Self {
        let mut r = Self::ZERO;
        r.0[N - 2] = v;
        r
    }

    /// `m * 2^e`, without the bits below the last.
    fn new(m: u64, e: i32) -> Self {
        Self::int(m).shift(e)
    }

    fn add(self, o: Self) -> Self {
        let (mut r, mut c) = (Self::ZERO, false);
        for i in 0..N {
            let (a, c1) = self.0[i].overflowing_add(o.0[i]);
            let (b, c2) = a.overflowing_add(c.into());
            (r.0[i], c) = (b, c1 | c2);
        }
        assert!(!c, "overflow");
        r
    }

    fn sub(self, o: Self) -> Self {
        let (mut r, mut c) = (Self::ZERO, false);
        for i in 0..N {
            let (a, c1) = self.0[i].overflowing_sub(o.0[i]);
            let (b, c2) = a.overflowing_sub(c.into());
            (r.0[i], c) = (b, c1 | c2);
        }
        assert!(!c, "below 0");
        r
    }

    fn cmp(&self, o: &Self) -> Ordering {
        self.0.iter().rev().cmp(o.0.iter().rev())
    }

    fn less(&self, o: &Self) -> bool {
        self.cmp(o) == Ordering::Less
    }

    fn is_zero(&self) -> bool {
        self.0.iter().all(|w| *w == 0)
    }

    fn mul(self, o: Self) -> Self {
        let mut r = [0u64; 48];
        for i in 0..N {
            let mut c = 0u128;
            for j in 0..N {
                let t = u128::from(self.0[i]) * u128::from(o.0[j]) + u128::from(r[i + j]) + c;
                r[i + j] = t as u64;
                c = t >> 64;
            }
            r[i + N] = c as u64;
        }
        assert!(r[2 * N - 2..].iter().all(|w| *w == 0), "overflow");
        Fix(std::array::from_fn(|i| r[i + N - 2]))
    }

    fn times(self, k: u64) -> Self {
        let (mut r, mut c) = (Self::ZERO, 0u128);
        for i in 0..N {
            let t = u128::from(self.0[i]) * u128::from(k) + c;
            r.0[i] = t as u64;
            c = t >> 64;
        }
        assert!(c == 0, "overflow");
        r
    }

    /// Divided by `k`, below 2^32.
    fn over(self, k: u64) -> Self {
        let (mut r, mut c) = (Self::ZERO, 0u64);
        for i in (0..N).rev() {
            let high = (c << 32) | (self.0[i] >> 32);
            let low = ((high % k) << 32) | (self.0[i] & 0xffff_ffff);
            r.0[i] = ((high / k) << 32) | (low / k);
            c = low % k;
        }
        r
    }

    fn shift(self, e: i32) -> Self {
        let (words, bits) = (e.div_euclid(64), e.rem_euclid(64));
        let at = |i: i32| if (0..N as i32).contains(&i) { self.0[i as usize] } else { 0 };
        if e > 0 {
            assert!(self.top() + e < 64 * N as i32, "overflow");
        }
        Fix(std::array::from_fn(|i| {
            let i = i as i32 - words;
            (at(i) << bits) | if bits == 0 { 0 } else { at(i - 1) >> (64 - bits) }
        }))
    }

    /// The position of the highest bit in the words, -1 for 0.
    fn top(&self) -> i32 {
        (0..N).rev().find(|i| self.0[*i] != 0).map_or(-1, |i| 64 * i as i32 + 63 - self.0[i].leading_zeros() as i32)
    }

    /// The exponent of the value.
    fn exp(&self) -> i32 {
        self.top() - 64 * (N as i32 - 2)
    }

    fn div(self, d: Self) -> Self {
        let up = (d.top() - self.top()).max(0);
        // The quotient of the numbers with their highest bits at one place, bit by bit.
        let mut q = Self::ZERO;
        let mut rest = self.shift(up);
        let mut part = d;
        let first = rest.top() - part.top();
        part = part.shift(first);
        let units = 64 * (N as i32 - 2);
        let mut bit = units + first - up;
        // At most as many steps as there are bits, with the rest doubled instead of the
        // divisor halved.
        while bit >= 0 && !rest.is_zero() {
            if !rest.less(&part) {
                rest = rest.sub(part);
                q.0[(bit / 64) as usize] |= 1 << (bit % 64);
            }
            rest = rest.shift(1);
            bit -= 1;
        }
        q
    }

    /// The closest `f64`, for messages and small results.
    fn value(&self) -> f64 {
        self.0.iter().enumerate().map(|(i, w)| *w as f64 * 2f64.powi(64 * (i as i32 - N as i32 + 2))).sum()
    }
}

/// A number with a sign.
#[derive(Clone, Copy, Debug)]
struct Signed {
    minus: bool,
    size: Num,
}

impl Signed {
    fn sub(a: Num, b: Num) -> Signed {
        if a.less(&b) {
            Signed { minus: true, size: b.sub(a) }
        } else {
            Signed { minus: false, size: a.sub(b) }
        }
    }

    fn add(self, o: Signed) -> Signed {
        if self.minus == o.minus {
            Signed { minus: self.minus, size: self.size.add(o.size) }
        } else {
            let r = Signed::sub(self.size, o.size);
            Signed { minus: r.minus != self.minus, size: r.size }
        }
    }

    fn neg(self) -> Signed {
        Signed { minus: !self.minus, size: self.size }
    }

    fn of(x: f64) -> Signed {
        Signed { minus: x < 0.0, size: number(x) }
    }
}

/// `(m, e)` with `|x| = m * 2^e`.
fn parts(x: f64) -> (u64, i32) {
    let b = x.to_bits();
    let (e, m) = ((b >> 52) as i32 & 2047, b & ((1 << 52) - 1));
    if e == 0 {
        (m, -1074)
    } else {
        (m | 1 << 52, e - 1075)
    }
}

/// `|x|`, exact when it has no bits below the last.
fn number<const N: usize>(x: f64) -> Fix<N> {
    let (m, e) = parts(x);
    Fix::new(m, e)
}

// ----- Constants -----

/// atan(1/k), or atanh(1/k).
fn inverse<const N: usize>(k: u64, hyperbolic: bool) -> Fix<N> {
    let mut p = Fix::int(1).over(k);
    let (mut plus, mut minus, mut n) = (Fix::ZERO, Fix::ZERO, 0u64);
    while !p.is_zero() {
        let t = p.over(2 * n + 1);
        if n % 2 == 1 && !hyperbolic {
            minus = minus.add(t)
        } else {
            plus = plus.add(t)
        }
        p = p.over(k * k);
        n += 1;
    }
    plus.sub(minus)
}

struct Constants {
    half_pi: Num,
    half_pi_wide: Wide,
    ln2: Num,
    over_ln2: Num,
    over_ln10: Num,
}

fn constants() -> &'static Constants {
    static C: OnceLock<Constants> = OnceLock::new();
    C.get_or_init(|| {
        // Machin's formula, for half of pi.
        fn half_pi<const N: usize>() -> Fix<N> {
            inverse::<N>(5, false).times(8).sub(inverse::<N>(239, false).times(2))
        }
        let ln2 = inverse(3, true).times(2);
        // ln(10) = 3 ln(2) + 2 atanh(1/9).
        let ln10 = Num::add(ln2.times(3), inverse(9, true).times(2));
        Constants { half_pi: half_pi(), half_pi_wide: half_pi(), ln2, over_ln2: Num::int(1).div(ln2), over_ln10: Num::int(1).div(ln10) }
    })
}

// ----- The functions -----

/// `e^x = r * 2^n`.
fn exp(x: Signed) -> (Num, i32) {
    let c = constants();
    let n = (x.size.value() * std::f64::consts::LOG2_E).round() as i32 * if x.minus { -1 } else { 1 };
    let r = x.add(Signed { minus: n > 0, size: c.ln2.times(n.unsigned_abs().into()) });
    let small = r.size.shift(-8);
    let (mut even, mut odd, mut p, mut k) = (Num::ZERO, Num::ZERO, Num::int(1), 1u64);
    while !p.is_zero() {
        if k % 2 == 1 {
            even = even.add(p)
        } else {
            odd = odd.add(p)
        }
        p = p.mul(small).over(k);
        k += 1;
    }
    let mut y = if r.minus { even.sub(odd) } else { even.add(odd) };
    (0..8).for_each(|_| y = y.mul(y));
    (y, n)
}

/// The natural logarithm of `x > 0`.
fn ln(x: f64) -> Signed {
    let (m, e) = parts(x);
    let shift = 63 - m.leading_zeros() as i32;
    let guess = x.ln();
    // x e^-guess = 1 + d.
    let (r, n) = exp(Signed::of(guess).neg());
    let t = r.mul(Num::new(m, -shift)).shift(e + shift + n);
    let d = Signed::sub(t, Num::int(1));
    assert!(d.size.exp() < -40, "a bad guess for ln({x:e})");
    // d - d^2/2 + d^3/3 - ...
    let (mut sum, mut p) = (Signed::of(guess), d.size);
    for k in 1..9u64 {
        sum = sum.add(Signed { minus: k % 2 == 0 || d.minus, size: p.over(k) });
        p = p.mul(d.size);
    }
    sum
}

/// The sine and the cosine of `x` in 0..2.
fn sin_cos(x: Num) -> (Num, Num) {
    let mut sums = [Num::ZERO; 4];
    let (mut p, mut k) = (Num::int(1), 0u64);
    while !p.is_zero() {
        sums[k as usize % 4] = sums[k as usize % 4].add(p);
        k += 1;
        p = p.mul(x).over(k);
    }
    (sums[1].sub(sums[3]), sums[0].sub(sums[2]))
}

/// The sine and the cosine of `x`, each with its sign.
fn turn(x: f64) -> [Signed; 2] {
    let c = constants();
    let (m, e) = parts(x);
    let half_pi = c.half_pi_wide;
    // Bit by bit from the highest, modulo pi/2.
    let (mut r, mut quarter) = (Wide::ZERO, 0u32);
    let mut step = |r: &mut Wide, bit: u64| {
        *r = r.shift(1).add(Wide::int(bit));
        quarter *= 2;
        while !r.less(&half_pi) {
            *r = r.sub(half_pi);
            quarter += 1;
        }
        quarter %= 4;
    };
    let whole = if e >= 0 {
        m
    } else if e > -64 {
        m >> -e
    } else {
        0
    };
    (0..64).rev().for_each(|i| step(&mut r, whole >> i & 1));
    (0..e.max(0)).for_each(|_| step(&mut r, 0));
    if e < 0 {
        r = r.add(Wide::new(if e > -64 { m & ((1 << -e) - 1) } else { m }, e));
        while !r.less(&half_pi) {
            r = r.sub(half_pi);
            quarter = (quarter + 1) % 4;
        }
    }
    // The smaller of the two angles to the axes.
    let other = half_pi.sub(r);
    let narrow = |w: Wide| Fix::<7>(std::array::from_fn(|i| w.0[i + 17]));
    let (s, co) = if r.less(&other) {
        sin_cos(narrow(r))
    } else {
        let (a, b) = sin_cos(narrow(other));
        (b, a)
    };
    let (s, co) = if quarter % 2 == 0 { (s, co) } else { (co, s) };
    [Signed { minus: (quarter >= 2) != (x < 0.0), size: s }, Signed { minus: quarter == 1 || quarter == 2, size: co }]
}

/// `guess + asin(s)` for a tiny `s`.
fn corrected(guess: f64, s: Signed) -> Signed {
    assert!(s.size.exp() < -45, "a bad guess");
    let z = s.size.mul(s.size);
    // s + s^3/6 + 3 s^5/40 + 5 s^7/112
    let t =
        s.size.add(s.size.mul(z).over(6)).add(s.size.mul(z).mul(z).times(3).over(40)).add(s.size.mul(z).mul(z).mul(z).times(5).over(112));
    Signed::of(guess).add(Signed { minus: s.minus, size: t })
}

/// The angle of `(x, y)`, both at least 0 and one at least 1/2 and both below 2^60.
fn angle(y: Num, x: Num) -> Signed {
    let guess = y.value().atan2(x.value());
    let (s, c) = sin_cos(number(guess));
    // The sine of what is missing, times the length of (x, y).
    let d = Signed::sub(y.mul(c), x.mul(s));
    // The length to 40 digits is enough: `d` is 2^-50 of the angle. Two steps of Newton.
    let square = x.mul(x).add(y.mul(y));
    let mut length = number(square.value().sqrt());
    (0..3).for_each(|_| length = length.add(square.div(length)).shift(-1));
    corrected(guess, Signed { minus: d.minus, size: d.size.div(length) })
}

// ----- Errors -----

/// The distance of `got` from `exact * 2^e`, in units in the last place of the exact value.
fn error(got: f64, exact: Signed, e: i32) -> f64 {
    if exact.size.is_zero() {
        return if got == 0.0 { 0.0 } else { f64::INFINITY };
    }
    let top = exact.size.exp();
    // Both with the first bit of the exact value at 2^0.
    let exact_at_one = exact.size.shift(-top);
    let place = top + e;
    let unit = (place - 52).max(-1074) - place;
    if got.is_infinite() || got.is_nan() {
        // Infinite is right from half a unit below 2^1024.
        let limit = Num::int(1).shift(1024 - 970).sub(Num::int(1)).shift(970 - 1024).shift(1023 - place + 1);
        return if got.is_infinite() && (got < 0.0) == exact.minus && place >= 1023 && !exact_at_one.less(&limit) {
            0.5
        } else {
            f64::INFINITY
        };
    }
    let (m, q) = parts(got);
    let size = if m == 0 {
        Num::ZERO
    } else if q - place > 60 {
        return f64::INFINITY;
    } else {
        Num::new(m, q - place)
    };
    let d = Signed { minus: got < 0.0, size }.add(Signed { minus: !exact.minus, size: exact_at_one });
    d.size.value() / 2f64.powi(unit)
}

/// The error of `got = name(x, y)`.
fn check(name: &str, x: f64, y: f64, got: f64) -> f64 {
    let c = constants();
    let one = Num::int(1);
    let ax = x.abs();
    match name {
        "exp" => {
            let (r, n) = exp(Signed::of(x));
            error(got, Signed { minus: false, size: r }, n)
        }
        "exp2" => {
            let v = Signed::of(x);
            let (r, n) = exp(Signed { minus: v.minus, size: v.size.mul(c.ln2) });
            error(got, Signed { minus: false, size: r }, n)
        }
        "log" => error(got, ln(x), 0),
        "log2" | "log10" => {
            let l = ln(x);
            error(got, Signed { minus: l.minus, size: l.size.mul(if name == "log2" { c.over_ln2 } else { c.over_ln10 }) }, 0)
        }
        "pow" => {
            let l = ln(ax);
            let (m, e) = parts(y);
            // The logarithm times 2^s has its first bit next to the point.
            let s = -l.size.exp();
            let p =
                l.size.shift(s).times(m >> 1).shift(-53).add(if m & 1 == 1 { l.size.shift(s - 54) } else { Num::ZERO }).shift(e + 54 - s);
            let (r, n) = exp(Signed { minus: l.minus != (y < 0.0), size: p });
            error(got, Signed { minus: x < 0.0 && y % 2.0 != 0.0, size: r }, n)
        }
        "sin" => error(got, turn(x)[0], 0),
        "cos" => error(got, turn(x)[1], 0),
        "tan" => {
            let [s, co] = turn(x);
            // Divided with the first bits at one place, since the quotient can be large.
            let (a, b) = (s.size.exp(), co.size.exp());
            error(got, Signed { minus: s.minus != co.minus, size: s.size.shift(-a).div(co.size.shift(-b)) }, a - b)
        }
        "asin" | "acos" => {
            // The angle of (sqrt(1 - x^2), x); the root by Newton's steps.
            let square = one.sub(number::<7>(x).mul(number(x)));
            let guess = ax.asin();
            let (s, co) = sin_cos(number(guess));
            let mut root = number::<7>(((1.0 - ax) * (1.0 + ax)).sqrt());
            if !root.is_zero() {
                (0..4).for_each(|_| root = root.add(square.div(root)).shift(-1));
            }
            let a = corrected(guess, Signed::sub(number::<7>(x).mul(co), root.mul(s)));
            let a = Signed { minus: x < 0.0, size: a.size };
            error(got, if name == "asin" { a } else { Signed { minus: false, size: c.half_pi }.add(a.neg()) }, 0)
        }
        "atan" => {
            let a = if ax < 1.0 { angle(number(x), one) } else { angle(one.div(number(x)), one) };
            let size = if ax < 1.0 { a.size } else { c.half_pi.sub(a.size) };
            error(got, Signed { minus: x < 0.0, size }, 0)
        }
        "atan2" => {
            let ((my, ey), (mx, ex)) = (parts(x), parts(y));
            let (ly, lx) = (63 - my.leading_zeros() as i32, 63 - mx.leading_zeros() as i32);
            // The first bits of both next to the point, and the difference of the exponents.
            let (a, b, d) = (Num::new(my, -ly), Num::new(mx, -lx), ey + ly - ex - lx);
            let (size, e) = if d < -60 {
                // atan(q) = q - q^3/3, which is q to 120 bits.
                (a.div(b), d)
            } else if d > 60 {
                (c.half_pi.sub(b.div(a).shift(-d)), 0)
            } else {
                (angle(a.shift(d.min(0)), b.shift((-d).min(0))).size, 0)
            };
            let size = if y < 0.0 { c.half_pi.shift(1).sub(size.shift(e)) } else { size };
            error(got, Signed { minus: x < 0.0, size }, if y < 0.0 { 0 } else { e })
        }
        "sinh" | "cosh" | "tanh" => {
            let ((a, n), (b, m)) = (exp(Signed::of(ax)), exp(Signed::of(-ax)));
            let b = b.shift(m - n);
            let (minus, plus) = (a.sub(b), a.add(b));
            let odd = x < 0.0;
            match name {
                "sinh" => error(got, Signed { minus: odd, size: minus }, n - 1),
                "cosh" => error(got, Signed { minus: false, size: plus }, n - 1),
                _ => error(got, Signed { minus: odd, size: minus.div(plus) }, 0),
            }
        }
        "hypot" => {
            let ((mx, ex), (my, ey)) = (parts(x), parts(y));
            let ((mg, eg), top) = (parts(got), ex.max(ey));
            let square = |m: u64, e: i32| Num::new(m, -53).mul(Num::new(m, -53)).shift((2 * (e - top)).max(-400));
            let d = Signed::sub(square(mg, eg), square(mx, ex).add(square(my, ey)));
            // (g^2 - s) / (2 g), over the unit of g.
            d.size.value() * 2f64.powi(53) * 2f64.powi(53) / (2.0 * mg as f64) * 2f64.powi(top - eg) * 2f64.powi(top - eg)
        }
        "cbrt" => {
            let ((mx, ex), (mg, eg)) = (parts(x), parts(got));
            assert_eq!(x < 0.0, got < 0.0, "cbrt({x:?}) = {got:?}");
            let g = Num::new(mg, -53);
            let d = Signed::sub(g.mul(g).mul(g), Num::new(mx, ex - 3 * eg - 159));
            let g = g.value();
            d.size.value() / (3.0 * g * g) * 2f64.powi(53)
        }
        _ => unreachable!("{name}"),
    }
}

// ----- The programs -----

const COMMON: &str = r#"
import "std/math.vow";

fn mix(x: i64) -> i64 {
  let a = (i64.xor(x, i64.shr_u(x, 30))) *% -4658895280553007687;
  let b = (i64.xor(a, i64.shr_u(a, 27))) *% -7723592293110705685;
  i64.xor(b, i64.shr_u(b, 31))
}

// A number in 0..1, all its bits random.
fn unit(r: i64) -> f64 { f64.from_i64(i64.shr_u(r, 11)) *. 1.1102230246251565e-16 }

// Uniform between `a` and `b`.
fn between(a: f64, b: f64, r: i64) -> f64 { a +. ((b -. a) *. unit(r)) }

fn modulo(a: i64, b: i64) -> i64 { if b == 0 with z { 0 } else { i64.rem(a, b, z) } }

// Random bits with an exponent in `low..high`, and a random sign when `sign`.
fn any(low: i64, high: i64, sign: Bool, r: i64) -> f64 {
  let e = low + 1023 + modulo(i64.shr_u(mix(r), 2), high - low);
  let x = f64.from_bits(i64.or(i64.shl(e, 52), i64.shr_u(r, 12)));
  if std.and(sign, i64.and(r, 1) == 1) { f64.neg(x) } else { x }
}

fn push_word(s: Str, w: i64, n: i64) -> Str decreases n {
  if 0 < n with more { push_word(Str.push(s, i64.and(w, 255), auto, auto), i64.shr_u(w, 8), n - 1) } else { s }
}
"#;

/// Where the arguments of a function come from: `kind` is 0..7 and `r`, `q` are random.
fn arguments(name: &str) -> &'static str {
    match name {
        "exp" => "if kind < 5 { between(-745.2, 709.8, r) } else { if kind < 7 { between(-1.0, 1.0, r) } else { any(-60, 9, true, r) } }",
        "exp2" => "if kind < 5 { between(-1075.0, 1024.0, r) } else { if kind < 7 { between(-1.0, 1.0, r) } else { any(-60, 9, true, r) } }",
        "log" | "log2" | "log10" => {
            "if kind < 2 { any(-1022, 1023, false, r) } else { if kind < 5 { between(0.5, 2.0, r) } else { if kind == 5 { f64.from_bits(i64.shr_u(r, 13)) } else { 1.0 +. any(-52, -2, true, r) } } }"
        }
        "sin" | "cos" | "tan" => {
            "if kind == 0 { between(-0.8, 0.8, r) } else { if kind == 1 { between(0.6, 0.97, r) } else { if kind < 4 { between(-20.0, 20.0, r) } else { if kind == 4 { between(-1.0e7, 1.0e7, r) } else { if kind == 5 { any(-30, 1023, true, r) } else { if kind == 6 { f64.from_i64(i64.shr_s(r, 40)) *. 1.5707963267948966 } else { f64.from_i64(i64.shr_s(r, 48)) *. 0.7853981633974483 } } } } } }"
        }
        "asin" | "acos" => {
            "if kind < 3 { between(-0.5, 0.5, r) } else { if kind < 6 { between(-1.0, 1.0, r) } else { if kind == 6 { math.with_sign(1.0 -. any(-53, -1, false, r), unit(q) -. 0.5) } else { any(-60, -1, true, r) } } }"
        }
        "atan" => "if kind < 5 { between(-3.0, 3.0, r) } else { any(-30, 62, true, r) }",
        "sinh" | "cosh" => "if kind < 4 { between(-1.0, 1.0, r) } else { if kind == 4 { between(-710.4, 710.4, r) } else { if kind < 7 { between(-20.0, 20.0, r) } else { any(-40, 0, true, r) } } }",
        "tanh" => "if kind < 5 { between(-0.8, 0.8, r) } else { if kind < 7 { between(-20.0, 20.0, r) } else { any(-40, 5, true, r) } }",
        "cbrt" => "if kind < 5 { between(-8.0, 8.0, r) } else { if kind < 7 { any(-1022, 1023, true, r) } else { f64.from_bits(i64.shr_u(r, 12)) } }",
        "pow" => "if kind < 3 { any(-1022, 1023, false, r) } else { if kind < 5 { between(0.5, 2.0, r) } else { if kind == 5 { 1.0 +. any(-52, -2, true, r) } else { f64.from_i64(2 + i64.shr_u(r, 56)) } } }",
        "atan2" | "hypot" | "fmod" => "if kind < 4 { any(-3, 3, true, r) } else { if kind == 4 { any(-1022, 1023, true, r) } else { any(-40, 40, true, r) } }",
        _ => unreachable!("{name}"),
    }
}

fn second(name: &str) -> &'static str {
    match name {
        "pow" => "if kind < 6 { between(-745.0, 709.7, q) /. math.log(x) } else { f64.from_i64(i64.shr_s(q, 55)) *. (if kind == 6 { 1.0 } else { 0.25 }) }",
        "atan2" | "fmod" => "if kind < 4 { any(-3, 3, true, q) } else { if kind == 4 { any(-1022, 1023, true, q) } else { any(-40, 40, true, q) } }",
        "hypot" => "if kind < 4 { any(-3, 3, true, q) } else { x *. any(-28, 0, true, q) }",
        _ => "",
    }
}

/// The values whose bits a program printed.
fn words(out: &[u8]) -> Vec<f64> {
    out.as_chunks().0.iter().map(|b| f64::from_bits(u64::from_le_bytes(*b))).collect()
}

/// Runs `name` on `n` arguments; returns each `(x, y, result)`.
fn measure(name: &str, n: usize, seed: u64) -> Vec<(f64, f64, f64)> {
    let two = second(name);
    let (y, call) = if two.is_empty() { ("0.0", format!("math.{name}(x)")) } else { (two, format!("math.{name}(x, y)")) };
    let src = format!(
        r#"{COMMON}
fn first(kind: i64, r: i64, q: i64) -> f64 {{ {} }}
fn second(kind: i64, x: f64, q: i64) -> f64 {{ {y} }}
proc main() -> i64 {{
  loop (i: i64 = 0, s: Str = "") -> i64 {{
    if i < {n} {{
      let r = mix((i + {seed}) *% -7046029254386353131);
      let q = mix(r);
      let kind = i64.and(i, 7);
      let x = first(kind, r, q);
      let y = second(kind, x, q);
      let t = push_word(push_word(push_word(s, f64.to_bits(x), 8), f64.to_bits(y), 8), f64.to_bits({call}), 8);
      if i64.and(i, 1023) == 1023 {{ io.print_str(t); Str.drop(t); continue(i + 1, "") }} else {{ continue(i + 1, t) }}
    }} else {{ io.print_str(s); Str.drop(s); break(0) }}
  }}
}}
"#,
        arguments(name)
    );
    let dir = TempDir::new(name);
    let (file, exe) = (dir.path("p.vow"), dir.path("p"));
    std::fs::write(&file, src).expect("write");
    let built = vow(&["build", s(&file), "--target", native(), "-o", s(&exe)]);
    assert_eq!(built.status, Some(0), "{}{}", built.stdout, built.stderr);
    let out = Command::new(&exe).stdin(Stdio::null()).output().expect("run");
    assert!(out.status.success() && out.stdout.len() == 24 * n, "{name}: {:?}", out.status);
    words(&out.stdout).as_chunks::<3>().0.iter().map(|[x, y, r]| (*x, *y, *r)).collect()
}

/// The largest error of each function that `std/math.vow` states, in units in the last place.
const BOUNDS: [(&str, f64); 18] = [
    ("exp", 0.63),
    ("exp2", 0.62),
    ("log", 0.65),
    ("log2", 0.51),
    ("log10", 0.51),
    ("pow", 0.62),
    ("sin", 0.65),
    ("cos", 0.65),
    ("tan", 0.76),
    ("asin", 0.65),
    ("acos", 0.65),
    ("atan", 0.72),
    ("atan2", 0.75),
    ("sinh", 0.70),
    ("cosh", 0.61),
    ("tanh", 0.60),
    ("hypot", 0.51),
    ("cbrt", 0.51),
];

#[test]
fn the_module_states_these_bounds() {
    let source = std::fs::read_to_string(root().join("std/math.vow")).expect("module");
    let header: Vec<&str> = source.lines().take_while(|l| l.starts_with("//")).flat_map(str::split_whitespace).collect();
    for (name, bound) in BOUNDS {
        let stated = header.windows(2).any(|w| w[0] == name && w[1] == format!("{bound:.2}"));
        assert!(stated, "std/math.vow does not state {bound:.2} for {name}");
    }
}

#[test]
fn errors_are_within_the_stated_bounds() {
    let n: usize = std::env::var("VOW_FLOATS").ok().and_then(|s| s.parse().ok()).unwrap_or(20_000);
    let only = std::env::var("VOW_MATH").unwrap_or_default();
    let mut failures = Vec::new();
    for (name, bound) in BOUNDS.iter().filter(|(name, _)| only.is_empty() || only.split(',').any(|o| o == *name)) {
        let mut worst = (0.0, 0.0, 0.0, 0.0);
        for (k, done) in (0..n).step_by(1_000_000).enumerate() {
            for (x, y, got) in measure(name, (n - done).min(1_000_000), k as u64 * 1_000_000) {
                let e = check(name, x, y, got);
                if e > worst.0 || e.is_nan() {
                    worst = (e, x, y, got);
                }
            }
        }
        let (e, x, y, got) = worst;
        println!("{name:6} {e:.4} at {x:?} {y:?}: {got:?}");
        if e.is_nan() || e > *bound {
            failures.push(format!("{name}({x:?}, {y:?}) = {got:?}: {e} units, not {bound}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn fmod_is_exact() {
    for (x, y, got) in measure("fmod", 100_000, 1) {
        assert_eq!(got.to_bits(), (x % y).to_bits(), "fmod({x:?}, {y:?}) = {got:?}, not {:?}", x % y);
    }
}

/// Runs a program that prints the bits of each of `calls`, one after the other.
fn results(calls: &[String]) -> Vec<f64> {
    let mut src = String::from(COMMON);
    // In several procedures, so that none of them is huge.
    for (k, part) in calls.chunks(200).enumerate() {
        src += &format!("proc part{k}(s: Str) -> Str {{\n");
        for call in part {
            src += &format!("  let s = push_word(s, f64.to_bits({call}), 8);\n");
        }
        src += "  s\n}\n";
    }
    src += "proc main() -> i64 {\n  let s = \"\";\n";
    for k in 0..calls.len().div_ceil(200) {
        src += &format!("  let s = part{k}(s);\n");
    }
    src += "  io.print_str(s);\n  Str.drop(s);\n  0\n}\n";
    let dir = TempDir::new("results");
    let (file, exe) = (dir.path("p.vow"), dir.path("p"));
    std::fs::write(&file, src).expect("write");
    let built = vow(&["build", s(&file), "--target", native(), "-o", s(&exe)]);
    assert_eq!(built.status, Some(0), "{}{}", built.stdout, built.stderr);
    let out = Command::new(&exe).stdin(Stdio::null()).output().expect("run");
    assert!(out.status.success() && out.stdout.len() == 8 * calls.len(), "{:?}", out.status);
    words(&out.stdout)
}

fn literal(x: f64) -> String {
    format!("f64.from_bits({})", x.to_bits() as i64)
}

/// Zeros, infinities, NaN, whole and odd numbers, the ends of the ranges, and values next
/// to those where a function changes its method. The C library, which Rust calls, does what
/// Annex F of C99 says on all of them; ordinary results may differ from it by two units.
#[test]
fn special_arguments_give_what_c99_says() {
    const VALUES: [f64; 34] = [
        0.0,
        0.5,
        1.0,
        2.0,
        3.0,
        4.0,
        2.5,
        1.0 / 3.0,
        1.0e-10,
        1.0e-30,
        1.0e300,
        f64::MIN_POSITIVE,
        5e-324,
        1.5e-310,
        f64::MAX,
        f64::INFINITY,
        1.0 + f64::EPSILON,
        1.0 - f64::EPSILON / 2.0,
        4503599627370497.0,
        9007199254740991.0,
        9007199254740992.0,
        9007199254740994.0,
        1.0e22,
        709.782712893384,
        709.7827128933841,
        710.4758600739439,
        710.475860073944,
        744.4400719213812,
        745.1332191019411,
        745.1332191019412,
        1023.9999999999999,
        1024.0,
        1075.0,
        1074.0,
    ];
    type Of1 = (&'static str, fn(f64) -> f64);
    type Of2 = (&'static str, fn(f64, f64) -> f64);
    const ONE: [Of1; 15] = [
        ("exp", f64::exp),
        ("exp2", f64::exp2),
        ("log", f64::ln),
        ("log2", f64::log2),
        ("log10", f64::log10),
        ("sin", f64::sin),
        ("cos", f64::cos),
        ("tan", f64::tan),
        ("asin", f64::asin),
        ("acos", f64::acos),
        ("atan", f64::atan),
        ("sinh", f64::sinh),
        ("cosh", f64::cosh),
        ("tanh", f64::tanh),
        ("cbrt", f64::cbrt),
    ];
    const TWO: [Of2; 4] = [("pow", f64::powf), ("atan2", f64::atan2), ("hypot", f64::hypot), ("fmod", |x, y| x % y)];
    let values: Vec<f64> = VALUES.iter().flat_map(|v| [*v, -*v]).chain([f64::NAN]).collect();
    let (mut calls, mut expected) = (Vec::new(), Vec::new());
    for x in &values {
        for (name, f) in ONE {
            calls.push(format!("math.{name}({})", literal(*x)));
            expected.push((f(*x), format!("{name}({x:?})")));
        }
        for y in &values {
            for (name, f) in TWO {
                calls.push(format!("math.{name}({}, {})", literal(*x), literal(*y)));
                expected.push((f(*x, *y), format!("{name}({x:?}, {y:?})")));
            }
        }
    }
    let mut wrong = Vec::new();
    for (got, (want, call)) in results(&calls).into_iter().zip(expected) {
        let right = if want.is_nan() {
            got.to_bits() == 0x7ff8_0000_0000_0000
        } else if want == 0.0 || want.is_infinite() {
            got.to_bits() == want.to_bits()
        } else {
            got.to_bits().abs_diff(want.to_bits()) <= 2
        };
        if !right {
            wrong.push(format!("{call} = {got:?}, not {want:?}"));
        }
    }
    assert!(wrong.is_empty(), "{} wrong\n{}", wrong.len(), wrong.join("\n"));
}

/// Where the exact result is an `f64`, that is the result.
#[test]
fn exact_results_are_exact() {
    let mut cases: Vec<(String, f64)> = Vec::new();
    for i in -1074..1024i32 {
        // 2^i, below the normal numbers too.
        let p = f64::from_bits(if i < -1022 { 1 << (i + 1074) } else { ((i + 1023) as u64) << 52 });
        cases.push((format!("math.exp2({:?})", f64::from(i)), p));
        cases.push((format!("math.log2({})", literal(p)), i.into()));
        cases.push((format!("math.pow(2.0, {:?})", f64::from(i)), p));
    }
    for i in 0..23 {
        let p = 10f64.powi(i);
        cases.push((format!("math.log10({})", literal(p)), i.into()));
        cases.push((format!("math.pow(10.0, {i}.0)"), p));
    }
    for base in 2..40u64 {
        let (mut p, mut n) = (base * base, 2);
        while p < 1 << 53 {
            for (sign, base) in [("", base as f64), ("-", -(base as f64))] {
                let p = if n % 2 == 1 && sign == "-" { -(p as f64) } else { p as f64 };
                cases.push((format!("math.pow({base:?}, {n}.0)"), p));
            }
            if n % 2 == 0 {
                cases.push((format!("math.pow({p}.0, 0.5)"), base.pow(n / 2) as f64));
            }
            (p, n) = (p * base, n + 1);
        }
        cases.push((format!("math.cbrt({}.0)", base * base * base), base as f64));
        cases.push((format!("math.cbrt(-{}.0)", base * base * base), -(base as f64)));
        let (a, b) = (base * base - 1, 2 * base);
        cases.push((format!("math.hypot({a}.0, -{b}.0)"), (base * base + 1) as f64));
    }
    let calls: Vec<String> = cases.iter().map(|(call, _)| call.clone()).collect();
    for (got, (call, want)) in results(&calls).into_iter().zip(cases) {
        assert_eq!(got.to_bits(), want.to_bits(), "{call} = {got:?}, not {want:?}");
    }
}

/// Every function, and text written and read, on the arguments of the measurements: the
/// same bits from the native code and the Wasm module, both with and without the optimiser.
#[test]
fn every_target_gives_the_same_bits() {
    let mut src = String::from(COMMON);
    let mut main = String::new();
    for (name, _) in BOUNDS.iter().chain([&("fmod", 0.0)]) {
        let two = second(name);
        let (y, call) = if two.is_empty() { ("0.0", format!("math.{name}(x)")) } else { (two, format!("math.{name}(x, y)")) };
        src += &format!(
            r#"
fn {name}_first(kind: i64, r: i64, q: i64) -> f64 {{ {} }}
fn {name}_second(kind: i64, x: f64, q: i64) -> f64 {{ {y} }}
proc {name}_hash() -> i64 {{
  loop (i: i64 = 0, h: i64 = 7) -> i64 {{
    if i < 4000 {{
      let r = mix((i + 1) *% -7046029254386353131);
      let q = mix(r);
      let x = {name}_first(i64.and(i, 7), r, q);
      let y = {name}_second(i64.and(i, 7), x, q);
      let z = {call};
      let text = float.push(float.push_fixed(float.push("", z), x, i64.and(q, 15)), y);
      let back = match float.parse_part(text, 0, std.min(Str.len(text), i64.and(r, 31)), refl(Bool, true), std.min_le_left(Str.len(text), i64.and(r, 31))) {{ none => 1.5, some(v) => v }};
      let n = (Str.len(text) * 1000) + (if 0 < Str.len(text) with some {{ Str.byte(text, Str.len(text) - 1, auto, auto) }} else {{ 0 }});
      Str.drop(text);
      continue(i + 1, mix(i64.xor(h, f64.to_bits(z)) +% i64.xor(n, f64.to_bits(back))))
    }} else {{ break(h) }}
  }}
}}
"#,
            arguments(name)
        );
        main += &format!("  io.print_i64({name}_hash());\n");
    }
    src += &format!("proc main() -> i64 {{\n{main}  0\n}}\n");
    let dir = TempDir::new("targets");
    let file = dir.path("p.vow");
    std::fs::write(&file, src).expect("write");
    let mut outputs = Vec::new();
    for opt in [&[][..], &["--no-opt"][..]] {
        for target in [native(), "wasm"] {
            let out = dir.path("p.out");
            let built = vow(&[&["build", s(&file), "--target", target, "-o", s(&out)][..], opt].concat());
            assert_eq!(built.status, Some(0), "{}{}", built.stdout, built.stderr);
            let run = if target == "wasm" {
                run_cmd(Command::new("node").arg(root().join("crates/cli/tests/run_wasm.mjs")).arg(&out), Duration::from_secs(120))
            } else {
                run_cmd(&mut Command::new(&out), Duration::from_secs(120))
            };
            assert_eq!(run.status, Some(0), "{target} {opt:?}: {}", run.stderr);
            // The runner of Wasm adds the result of `main`.
            outputs.push((target, opt, run.stdout.trim_end_matches("main: 0\n").to_string()));
        }
    }
    assert_eq!(outputs[0].2.lines().count(), BOUNDS.len() + 1);
    for (target, opt, out) in &outputs {
        assert_eq!(*out, outputs[0].2, "{target} {opt:?} differs");
    }
}
