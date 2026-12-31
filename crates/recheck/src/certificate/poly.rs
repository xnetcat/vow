//! Polynomials with whole coefficients.

/// The terms are sorted by their variables and have no coefficient 0, so equal polynomials are written the same.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Poly {
    terms: Vec<(Product, i128)>,
}

/// The variables of a product, at most eight, sorted: 16 bits for each, which are its number and 1. A number has none.
type Product = u128;

/// Terms of one polynomial.
const MOST_TERMS: usize = 1 << 10;

impl Poly {
    pub fn number(k: i128) -> Poly {
        Poly { terms: if k == 0 { Vec::new() } else { vec![(0, k)] } }
    }

    pub fn var(v: usize) -> Option<Poly> {
        let v = u16::try_from(v).ok()?.checked_add(1)?;
        Some(Poly { terms: vec![(Product::from(v), 1)] })
    }

    /// The number that it is, if it has no variables.
    pub fn as_number(&self) -> Option<i128> {
        match self.terms.as_slice() {
            [] => Some(0),
            [(0, k)] => Some(*k),
            _ => None,
        }
    }

    /// `self + m q`.
    pub fn plus(&self, q: &Poly, m: i128) -> Option<Poly> {
        // Nearly every factor is one of these, and multiplying takes long.
        match m {
            1 => self.added(q, i128::checked_add),
            -1 => self.added(q, i128::checked_sub),
            _ => self.added(q, |a, b| a.checked_add(b.checked_mul(m)?)),
        }
    }

    /// The same where only what is left modulo a power of two up to `2^128` counts.
    pub fn plus_around(&self, q: &Poly, m: i128) -> Option<Poly> {
        self.added(q, |a, b| Some(a.wrapping_add(b.wrapping_mul(m))))
    }

    fn added(&self, q: &Poly, sum: impl Fn(i128, i128) -> Option<i128>) -> Option<Poly> {
        let (mut a, mut b) = (self.terms.iter().peekable(), q.terms.iter().peekable());
        let mut terms = Vec::with_capacity(self.terms.len() + q.terms.len());
        loop {
            let at = match (a.peek(), b.peek()) {
                (Some(x), Some(y)) => x.0.min(y.0),
                (Some(x), None) | (None, Some(x)) => x.0,
                (None, None) => break,
            };
            let next = |of: &mut std::iter::Peekable<std::slice::Iter<(Product, i128)>>| of.next_if(|t| t.0 == at).map_or(0, |t| t.1);
            let (x, y) = (next(&mut a), next(&mut b));
            let c = sum(x, y)?;
            if c != 0 {
                terms.push((at, c));
            }
        }
        (terms.len() <= MOST_TERMS).then_some(Poly { terms })
    }

    pub fn scaled(&self, m: i128) -> Option<Poly> {
        Poly::number(0).plus(self, m)
    }

    pub fn times(&self, q: &Poly) -> Option<Poly> {
        self.multiplied(q, i128::checked_mul, i128::checked_add)
    }

    pub fn times_around(&self, q: &Poly) -> Option<Poly> {
        self.multiplied(q, |a, b| Some(a.wrapping_mul(b)), |a, b| Some(a.wrapping_add(b)))
    }

    fn multiplied(&self, q: &Poly, mul: fn(i128, i128) -> Option<i128>, add: fn(i128, i128) -> Option<i128>) -> Option<Poly> {
        if self.terms.len() * q.terms.len() > MOST_TERMS {
            return None;
        }
        let mut all = Vec::with_capacity(self.terms.len() * q.terms.len());
        for (x, a) in &self.terms {
            for (y, b) in &q.terms {
                all.push((product(*x, *y)?, mul(*a, *b)?));
            }
        }
        all.sort_unstable_by_key(|t| t.0);
        let mut terms: Vec<(Product, i128)> = Vec::with_capacity(all.len());
        for (x, a) in all {
            match terms.last_mut() {
                Some(last) if last.0 == x => last.1 = add(last.1, a)?,
                _ => terms.push((x, a)),
            }
        }
        terms.retain(|t| t.1 != 0);
        Some(Poly { terms })
    }

    /// The coefficients modulo `2^k`.
    pub fn modulo(&self, k: u32) -> Poly {
        let low = |c: i128| if k < 127 { c & ((1 << k) - 1) } else { c };
        Poly { terms: self.terms.iter().map(|&(x, c)| (x, low(c))).filter(|t| t.1 != 0).collect() }
    }

    /// Divided by `d`, which has to divide all but the number at the end. That is rounded up.
    pub fn divided_up(&self, d: i128) -> Option<Poly> {
        let part = |&(x, c): &(Product, i128)| {
            let (q, r) = (c.checked_div_euclid(d)?, c.checked_rem_euclid(d)?);
            match (r, x) {
                (0, _) => Some((x, q)),
                (_, 0) => Some((x, q.checked_add(1)?)),
                _ => None,
            }
        };
        let terms: Option<Vec<_>> = self.terms.iter().map(part).collect();
        Some(Poly { terms: terms?.into_iter().filter(|t| t.1 != 0).collect() })
    }
}

/// The variables of both, sorted.
fn product(x: Product, y: Product) -> Option<Product> {
    if x == 0 || y == 0 {
        return Some(x | y);
    }
    let (mut x, mut y, mut all, mut at) = (x, y, 0, 0);
    while x != 0 || y != 0 {
        let of = if x == 0 || y != 0 && y & 0xFFFF < x & 0xFFFF { &mut y } else { &mut x };
        if at >= 128 {
            return None;
        }
        all |= (*of & 0xFFFF) << at;
        *of >>= 16;
        at += 16;
    }
    Some(all)
}

impl Poly {
    /// Each term's variables and coefficient.
    pub fn terms(&self) -> impl Iterator<Item = (Vec<usize>, i128)> + '_ {
        let vars = |mut x: Product| {
            let mut out = Vec::new();
            while x != 0 {
                out.push((x & 0xFFFF) as usize - 1);
                x >>= 16;
            }
            out
        };
        self.terms.iter().map(move |t| (vars(t.0), t.1))
    }
}

#[cfg(test)]
impl Poly {
    /// The value for these values of the variables.
    pub fn value(&self, of: &[i128]) -> i128 {
        self.terms().map(|(vars, c)| c * vars.iter().map(|v| of[*v]).product::<i128>()).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(n: usize) -> Poly {
        Poly::var(n).expect("a small number")
    }

    #[test]
    fn sums_and_products_are_written_in_one_way() {
        let (x, y) = (v(0), v(700));
        let sum = x.plus(&y, 1).expect("small");
        let minus = x.plus(&y, -1).expect("small");
        // (x + y) (x - y) = x x - y y
        let squares = x.times(&x).and_then(|a| a.plus(&y.times(&y)?, -1)).expect("small");
        assert_eq!(sum.times(&minus), Some(squares));
        assert_eq!(x.times(&y), y.times(&x));
        assert_eq!(x.times(&y).and_then(|p| p.times(&x)), x.times(&x).and_then(|p| p.times(&y)));
        assert_eq!(sum.plus(&sum, -1), Some(Poly::number(0)));
        assert_eq!(Poly::number(0).as_number(), Some(0));
        assert_ne!(x, y);
    }

    #[test]
    fn what_is_too_large_is_none() {
        let big = Poly::number(i128::MAX);
        assert_eq!(big.plus(&big, 1), None);
        assert_eq!(big.times(&Poly::number(2)), None);
        assert_eq!(Poly::number(i128::MIN).scaled(-1), None);
        assert!(Poly::var(65_534).is_some() && Poly::var(65_535).is_none());
        let eight = (0..8).try_fold(Poly::number(1), |p, n| p.times(&v(n))).expect("eight variables");
        assert_eq!(eight.times(&v(8)), None);
    }

    #[test]
    fn dividing_rounds_the_number_up() {
        let p = |a: i128, k: i128| v(3).scaled(a).and_then(|p| p.plus(&Poly::number(k), 1)).expect("small");
        assert_eq!(p(3, 7).divided_up(3), Some(p(1, 3)));
        assert_eq!(p(3, -7).divided_up(3), Some(p(1, -2)));
        assert_eq!(p(3, 6).divided_up(3), Some(p(1, 2)));
        assert_eq!(p(3, 1).divided_up(2), None);
        assert_eq!(p(3, 1).divided_up(0), None);
        assert_eq!(p(-1, 9).modulo(3), p(7, 1));
    }
}
