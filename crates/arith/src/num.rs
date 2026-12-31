//! The numbers of the solver: checked integers with an infinity for bounds, linear forms
//! over the solver's variables, and polynomials modulo a power of two.

/// Bounds and values at least this large in magnitude count as infinite: a bound only ever
/// moves outwards when it is rounded to an infinity, so it stays valid. The product of two
/// 64-bit numbers is below it.
pub(crate) const INF: i128 = 3 << 125;

/// Coefficients above this are not worth keeping: sums of them would soon overflow.
const MAX_COEF: i128 = 1 << 100;

pub(crate) fn clip(x: i128) -> i128 {
    x.clamp(INF.saturating_neg(), INF)
}

pub(crate) fn is_infinite(x: i128) -> bool {
    x <= INF.saturating_neg() || x >= INF
}

/// `a * bound` for a coefficient `a`, infinite when `bound` is or when it is too large.
pub(crate) fn scale_bound(a: i128, bound: i128) -> i128 {
    // Nearly every coefficient is one of these, and multiplying takes long.
    if a == 1 {
        return clip(bound);
    }
    if a == -1 {
        return clip(bound.saturating_neg());
    }
    if a == 0 || bound == 0 {
        return 0;
    }
    match a.checked_mul(bound) {
        Some(x) if !is_infinite(bound) => clip(x),
        _ if (a > 0) == (bound > 0) => INF,
        _ => INF.saturating_neg(),
    }
}

/// `sum coef * var + k`, with `terms` sorted by variable and free of zero coefficients.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Lin {
    pub terms: Vec<(usize, i128)>,
    pub k: i128,
}

impl Lin {
    pub fn constant(k: i128) -> Lin {
        Lin { terms: Vec::new(), k }
    }

    pub fn var(v: usize) -> Lin {
        Lin { terms: [(v, 1)].into(), k: 0 }
    }

    pub fn as_const(&self) -> Option<i128> {
        self.terms.is_empty().then_some(self.k)
    }

    /// The variable this form is, when it is one.
    pub fn as_var(&self) -> Option<usize> {
        match &*self.terms {
            [(v, 1)] if self.k == 0 => Some(*v),
            _ => None,
        }
    }

    pub fn coef(&self, v: usize) -> i128 {
        self.terms.binary_search_by_key(&v, |t| t.0).map_or(0, |i| self.terms[i].1)
    }

    /// `self + m * other`; `None` when a number becomes too large.
    pub fn add_scaled(&self, other: &Lin, m: i128) -> Option<Lin> {
        let times = |c: i128| match m {
            1 => Some(c),
            -1 => c.checked_neg(),
            _ => c.checked_mul(m),
        };
        let (mut a, mut b) = (self.terms.iter().peekable(), other.terms.iter().peekable());
        let mut terms = Vec::with_capacity(self.terms.len().saturating_add(other.terms.len()));
        loop {
            let (v, c) = match (a.peek().copied(), b.peek().copied()) {
                (Some(&(va, ca)), Some(&(vb, cb))) if va == vb => {
                    a.next();
                    b.next();
                    (va, ca.checked_add(times(cb)?)?)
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
                    (vb, times(cb)?)
                }
                (None, None) => break,
            };
            if c > MAX_COEF || c < MAX_COEF.saturating_neg() {
                return None;
            }
            if c != 0 {
                terms.push((v, c));
            }
        }
        Some(Lin { terms, k: self.k.checked_add(times(other.k)?)? })
    }

    pub fn scale(&self, m: i128) -> Option<Lin> {
        if m == -1 {
            let minus = |a: i128| a.checked_neg().filter(|a| (MAX_COEF.saturating_neg()..=MAX_COEF).contains(a));
            let terms = self.terms.iter().map(|&(v, a)| Some((v, minus(a)?))).collect::<Option<_>>()?;
            return Some(Lin { terms, k: self.k.checked_neg()? });
        }
        Lin::constant(0).add_scaled(self, m)
    }

    pub fn plus(&self, k: i128) -> Option<Lin> {
        Some(Lin { terms: self.terms.clone(), k: self.k.checked_add(k)? })
    }

    /// The form divided by `d`, when `d` divides every number of it.
    pub fn divided(&self, d: i128) -> Option<Lin> {
        let part = |x: i128| (x.checked_rem(d)? == 0).then(|| x.checked_div(d)).flatten();
        let terms = self.terms.iter().map(|&(v, a)| Some((v, part(a)?))).collect::<Option<_>>()?;
        Some(Lin { terms, k: part(self.k)? })
    }

    /// The greatest common divisor of the coefficients; 0 for a constant.
    pub fn gcd(&self) -> u128 {
        let mut g = 0;
        for t in &self.terms {
            g = gcd(g, t.1.unsigned_abs());
            if g == 1 {
                break;
            }
        }
        g
    }
}

pub(crate) fn gcd(mut a: u128, mut b: u128) -> u128 {
    // Nearly all numbers are small, and dividing larger ones takes long.
    if a == 1 || b == 1 {
        return 1;
    }
    if let (Ok(mut a), Ok(mut b)) = (u64::try_from(a), u64::try_from(b)) {
        while let Some(r) = a.checked_rem(b) {
            (a, b) = (b, r);
        }
        return a.into();
    }
    while let Some(r) = a.checked_rem(b) {
        (a, b) = (b, r);
    }
    a
}

pub(crate) fn div_floor(a: i128, b: i128) -> Option<i128> {
    if b == 1 {
        return Some(a);
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r != 0 && (r < 0) != (b < 0) {
        q.checked_sub(1)
    } else {
        Some(q)
    }
}

pub(crate) fn div_ceil(a: i128, b: i128) -> Option<i128> {
    if b == 1 {
        return Some(a);
    }
    if b == -1 {
        return a.checked_neg();
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r != 0 && (r < 0) == (b < 0) {
        q.checked_add(1)
    } else {
        Some(q)
    }
}

/// A polynomial whose coefficients count modulo `2^bits`: `mask` is `2^bits - 1`. Its terms
/// are sorted by monomial (a sorted list of variables; the empty one is the constant term)
/// and have no zero coefficient, so two polynomials are equal exactly when they are the
/// same after collecting terms.
#[derive(Default, Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Poly {
    pub terms: Vec<(Vec<usize>, u64)>,
}

/// Terms and degree beyond which a product is not multiplied out.
const MAX_POLY: usize = 48;
const MAX_DEGREE: usize = 8;

impl Poly {
    pub fn constant(k: u64, mask: u64) -> Poly {
        let k = k & mask;
        Poly { terms: if k == 0 { Vec::new() } else { vec![(Vec::new(), k)] } }
    }

    pub fn var(v: usize) -> Poly {
        Poly { terms: vec![(vec![v], 1)] }
    }

    pub fn as_const(&self) -> Option<u64> {
        match self.terms.as_slice() {
            [] => Some(0),
            [(m, k)] if m.is_empty() => Some(*k),
            _ => None,
        }
    }

    /// `self + m * other`.
    pub fn add_scaled(&self, other: &Poly, m: u64, mask: u64) -> Option<Poly> {
        self.clone().and_scaled(other, m, mask)
    }

    /// The same, and `self` is not needed any more.
    pub fn and_scaled(self, other: &Poly, m: u64, mask: u64) -> Option<Poly> {
        let mut terms = Vec::with_capacity(self.terms.len().saturating_add(other.terms.len()));
        let (mut a, mut b) = (self.terms.into_iter().peekable(), other.terms.iter().peekable());
        loop {
            let order = match (a.peek(), b.peek()) {
                (Some(x), Some(y)) => x.0.cmp(&y.0),
                (Some(_), None) => std::cmp::Ordering::Less,
                (None, Some(_)) => std::cmp::Ordering::Greater,
                (None, None) => break,
            };
            let left = if order.is_le() { a.next() } else { None };
            let right = if order.is_ge() { b.next() } else { None };
            let c = left.as_ref().map_or(0, |t| t.1).wrapping_add(right.map_or(0, |t| t.1).wrapping_mul(m)) & mask;
            if c != 0 {
                terms.extend(left.map(|t| t.0).or_else(|| right.map(|t| t.0.clone())).map(|of| (of, c)));
            }
        }
        (terms.len() <= MAX_POLY).then_some(Poly { terms })
    }

    pub fn mul(&self, other: &Poly, mask: u64) -> Option<Poly> {
        if self.terms.len().saturating_mul(other.terms.len()) > MAX_POLY.saturating_mul(4) {
            return None;
        }
        let mut sum = Poly { terms: Vec::new() };
        for (m, c) in &self.terms {
            let mut row = Vec::with_capacity(other.terms.len());
            for (n, d) in &other.terms {
                let mut product: Vec<usize> = m.iter().chain(n).copied().collect();
                if product.len() > MAX_DEGREE {
                    return None;
                }
                product.sort_unstable();
                row.push((product, c.wrapping_mul(*d) & mask));
            }
            row.retain(|t| t.1 != 0);
            row.sort_unstable();
            sum = sum.and_scaled(&Poly { terms: row }, 1, mask)?;
        }
        Some(sum)
    }

    /// The polynomial with `v` replaced by `by`.
    pub fn replace(&self, v: usize, by: &Poly, mask: u64) -> Option<Poly> {
        let mut out = Poly { terms: Vec::new() };
        for (m, c) in &self.terms {
            let mut rest = Poly { terms: vec![(m.iter().copied().filter(|x| *x != v).collect(), *c)] };
            for _ in m.iter().filter(|x| **x == v) {
                rest = rest.mul(by, mask)?;
            }
            out = out.and_scaled(&rest, 1, mask)?;
        }
        Some(out)
    }

    pub fn mentions(&self, v: usize) -> bool {
        self.terms.iter().any(|(m, _)| m.contains(&v))
    }

    /// The largest `k <= 64` such that `2^k` divides every coefficient.
    pub fn trailing_zeros(&self) -> u32 {
        self.terms.iter().map(|t| t.1.trailing_zeros()).min().unwrap_or(64)
    }
}

/// The inverse of an odd number modulo `2^64`.
pub(crate) fn inverse(a: u64) -> u64 {
    // Each step doubles the number of correct low bits; `a` is its own inverse modulo 8.
    let mut x = a;
    for _ in 0..5 {
        x = x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x)));
    }
    x
}

/// Hashing for the tables of the solver, which hold few and small keys: quick, and the same in
/// every run.
#[derive(Clone, Copy, Default)]
pub(crate) struct Fast;

pub(crate) type Map<K, V> = std::collections::HashMap<K, V, Fast>;
pub(crate) type Set<K> = std::collections::HashSet<K, Fast>;

pub(crate) struct FastHasher(u64);

impl std::hash::BuildHasher for Fast {
    type Hasher = FastHasher;
    fn build_hasher(&self) -> FastHasher {
        FastHasher(0)
    }
}

impl std::hash::Hasher for FastHasher {
    fn finish(&self) -> u64 {
        // The high bits are the well-mixed ones; the table indexes by the low bits.
        self.0.rotate_left(26)
    }
    fn write(&mut self, bytes: &[u8]) {
        let (parts, rest) = bytes.as_chunks();
        for part in parts {
            self.write_u64(u64::from_le_bytes(*part));
        }
        for b in rest {
            self.write_u64(u64::from(*b));
        }
    }
    fn write_u8(&mut self, n: u8) {
        self.write_u64(u64::from(n));
    }
    fn write_u32(&mut self, n: u32) {
        self.write_u64(u64::from(n));
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    fn write_u128(&mut self, n: u128) {
        self.write_u64(n as u64);
        self.write_u64((n >> 64) as u64);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Numbers of all sizes, the same ones each time.
    fn numbers() -> impl Iterator<Item = u128> {
        let mut n = 1_u64;
        std::iter::repeat_with(move || {
            n = n.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            let wide = u128::from(n) << 64 | u128::from(n.rotate_left(29));
            wide >> (n >> 57)
        })
    }

    /// The short ways to a divisor and to `-l` give what the long ones do, and nothing where those give nothing.
    #[test]
    fn short_ways_lead_to_the_same_numbers() {
        fn slow(mut a: u128, mut b: u128) -> u128 {
            while let Some(r) = a.checked_rem(b) {
                (a, b) = (b, r);
            }
            a
        }
        let few: Vec<u128> = [0, 1, 2, 3, 6, u64::MAX.into(), 1 << 64, u128::MAX].into_iter().chain(numbers().take(200)).collect();
        for a in &few {
            for b in &few {
                assert_eq!(gcd(*a, *b), slow(*a, *b), "{a} and {b}");
            }
        }
        let signed = |a: u128| if a & 1 == 0 { a as i128 } else { (a as i128).wrapping_neg() };
        for l in few.chunks(3) {
            let terms: Vec<(usize, i128)> = l.iter().map(|a| signed(*a)).filter(|a| *a != 0).enumerate().collect();
            let l = Lin { terms, k: signed(l[0]) };
            assert_eq!(l.scale(-1), Lin::constant(0).add_scaled(&l, -1), "{l:?}");
            assert_eq!(l.gcd(), l.terms.iter().fold(0, |g, t| slow(g, t.1.unsigned_abs())), "{l:?}");
        }
        for k in [i128::MIN, i128::MAX] {
            assert_eq!(Lin::constant(k).scale(-1), k.checked_neg().map(Lin::constant));
        }
        for a in [MAX_COEF, -MAX_COEF, MAX_COEF + 1, -MAX_COEF - 1] {
            assert_eq!(Lin { terms: vec![(0, a)], k: 0 }.scale(-1).is_some(), a.abs() <= MAX_COEF, "{a}");
        }
    }
}
