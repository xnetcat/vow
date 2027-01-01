//! Terms that are the same bit by bit, however they are written.
//!
//! `(e & f) ^ (~e & g)` is `g ^ (e & (f ^ g))`, and `rotr(x, 6) ^ rotr(x, 11)` is `rotr(x ^ rotr(x, 5), 6)`. As a sum of products over the field of two
//! numbers, bit by bit, a value has one form only: it is the exclusive or of products, each of which is the conjunction of rotated values, of
//! which only the bits of a mask count. What is no such operation is a value of its own here, whose operands are written in the same way first.

use super::facts::Facts;
use super::terms::{low, Map, Node, Op, Terms, HALF, NONE, T, ZERO};
use std::collections::BTreeMap;

/// Of each product the bits that count. The values in it have been rotated to the left, and are in the order of their numbers.
type Form = Vec<(Vec<(T, u32)>, u64)>;

/// More products than that are not multiplied out.
const MOST: usize = 64;
/// Terms that are deeper stay as they are.
const DEEP: u32 = 400;
/// What the forms of one term take, in terms that are looked at.
const SLOW: usize = 8;

#[derive(Default)]
pub(crate) struct Bits<'a> {
    /// What is known of the values here. Then all of this is for this place only.
    facts: Option<&'a Facts>,
    /// The one term for all those that are the same.
    one: Map<T, T>,
    forms: Map<T, Form>,
    /// The name of a form that is no term.
    names: BTreeMap<Form, T>,
    /// The bits that such a name may have.
    ones: Map<T, u64>,
}

impl<'a> Bits<'a> {
    pub(crate) fn with(facts: &'a Facts) -> Bits<'a> {
        Bits { facts: Some(facts), ..Bits::default() }
    }

    pub(crate) fn same(&mut self, t: &mut Terms, a: T, b: T) -> bool {
        self.one(t, a, DEEP) == self.one(t, b, DEEP)
    }

    fn ones(&self, t: &Terms, x: T) -> u64 {
        if let Some(ones) = self.ones.get(&x) {
            return *ones;
        }
        let most = self.facts.map_or(u64::MAX, |facts| facts.span(t, x).unsigned().1);
        t.ones(x) & low(64 - most.leading_zeros())
    }

    fn one(&mut self, t: &mut Terms, x: T, deep: u32) -> T {
        if x == NONE || deep == 0 || t.is_tired() || matches!(t.node(x), Node::Const(_) | Node::Leaf(_) | Node::Store(..)) {
            return x;
        }
        if let Some(y) = self.one.get(&x) {
            return *y;
        }
        let form = self.form(t, x, deep);
        let y = self.name(t, form);
        self.one.insert(x, y);
        y
    }

    fn name(&mut self, t: &mut Terms, form: Form) -> T {
        match &form[..] {
            [] => return rule!(ZERO),
            [(all, k)] if all.is_empty() => return rule!(t.constant(*k)),
            [(all, mask)] => {
                if let [(x, 0)] = all[..] {
                    if self.ones(t, x) & !mask == 0 {
                        return rule!(x);
                    }
                }
            }
            _ => {}
        }
        if let Some(x) = self.names.get(&form) {
            return *x;
        }
        let x = t.leaf();
        self.ones.insert(x, form.iter().fold(0, |all, (_, mask)| all | mask));
        self.names.insert(form, x);
        x
    }

    fn itself(&self, t: &Terms, x: T) -> Form {
        match (t.is_constant(x), self.ones(t, x)) {
            (Some(k), _) => constant(k),
            (_, 0) => Vec::new(),
            (_, ones) => vec![(vec![(x, 0)], ones)],
        }
    }

    fn form(&mut self, t: &mut Terms, x: T, deep: u32) -> Form {
        if deep == 0 || t.is_tired() {
            return self.itself(t, x);
        }
        if let Some(f) = self.forms.get(&x) {
            return f.clone();
        }
        let deep = deep - 1;
        let by_bits = match t.node(x) {
            Node::Const(k) => Some(constant(k)),
            Node::Leaf(_) | Node::Store(..) => Some(self.itself(t, x)),
            Node::Op(op, [a, b, _]) => {
                let k = t.is_constant(b).map(|k| (k & 63) as u32);
                match (op, k) {
                    (Op::Xor, _) => {
                        let (a, b) = (self.form(t, a, deep), self.form(t, b, deep));
                        rule!(either(&[&a, &b]))
                    }
                    (Op::And, _) => {
                        let (a, b) = (self.form(t, a, deep), self.form(t, b, deep));
                        rule!(both(&a, &b))
                    }
                    (Op::Or, _) => {
                        let (a, b) = (self.form(t, a, deep), self.form(t, b, deep));
                        rule!(both(&a, &b).and_then(|c| either(&[&a, &b, &c])))
                    }
                    (Op::Rotate, Some(k)) => rule!(Some(rotated(&self.form(t, a, deep), k, u64::MAX))),
                    (Op::ShrU, Some(k)) => rule!(Some(rotated(&self.form(t, a, deep), 64 - k, low(64 - k)))),
                    // The bits that come from its sign are bits of it itself.
                    (Op::ShrS, Some(k)) => {
                        let rest = rotated(&self.form(t, a, deep), 64 - k, low(64 - k));
                        let all = self.apart(t, x, deep);
                        rule!(either(&[&rest, &rotated(&all, 0, !low(64 - k))]))
                    }
                    (Op::Signed(n), _) => {
                        let n = u32::from(n);
                        let rest = rotated(&self.form(t, a, deep), 0, low(n));
                        let all = self.apart(t, x, deep);
                        rule!(either(&[&rest, &rotated(&all, 0, !low(n))]))
                    }
                    _ => None,
                }
            }
            Node::Off(..) | Node::Plus(..) => self.sum(t, x, deep),
            // Its sign is none.
            Node::In(a, 0, HALF) => {
                let sign = rotated(&self.form(t, a, deep), 1, 1);
                rule!(either(&[&sign, &constant(1)]))
            }
            Node::In(..) | Node::Load(..) => None,
        };
        let form = by_bits.unwrap_or_else(|| self.apart(t, x, deep));
        self.forms.insert(x, form.clone());
        form
    }

    /// `x` as a value of its own, of operands that are the one term for all that are the same.
    fn apart(&mut self, t: &mut Terms, x: T, deep: u32) -> Form {
        let y = match t.node(x) {
            Node::Const(_) | Node::Leaf(_) | Node::Store(..) => x,
            Node::Op(op, args) => {
                t.works(SLOW);
                let new = args.map(|a| self.one(t, a, deep));
                if new == args {
                    x
                } else {
                    t.again(op, new)
                }
            }
            Node::In(a, lo, len) => {
                let a = self.one(t, a, deep);
                t.inside(a, lo, len)
            }
            Node::Load(m, at, n) => {
                let at = self.one(t, at, deep);
                t.word_at(m, at, n)
            }
            Node::Off(..) | Node::Plus(..) => {
                let sum = t.sum_of(x);
                let mut k = sum.k;
                let mut parts = Vec::new();
                for (f, by) in self.parts(t, sum.parts(), deep) {
                    if ones(&f).count_ones() < f.iter().map(|(_, mask)| mask.count_ones()).sum() {
                        parts.push((self.name(t, f), by));
                        continue;
                    }
                    // Nothing of it is on top of something else, so it is the sum of its fields.
                    rule!();
                    for (all, mask) in f {
                        if all.is_empty() {
                            k = k.wrapping_add(mask.wrapping_mul(by));
                            continue;
                        }
                        let turn = if let [(_, turn)] = all[..] { turn } else { 0 };
                        // What was rotated around the end is another one than what was not.
                        for mask in [mask & low(turn), mask & !low(turn)] {
                            let zeros = mask.trailing_zeros();
                            let by = by.checked_shl(zeros).unwrap_or(0);
                            if by != 0 {
                                let field = rotated(&vec![(all.clone(), mask)], (64 - zeros) % 64, low(64 - by.trailing_zeros()));
                                parts.push((self.name(t, field), by));
                            }
                        }
                    }
                }
                parts.sort_unstable();
                let start = t.constant(k);
                parts.into_iter().fold(start, |all, (p, by)| t.add_times(all, p, by))
            }
        };
        self.itself(t, y)
    }

    /// The parts of a sum. Two that are one value rotated are one part.
    fn parts(&mut self, t: &mut Terms, parts: &[(T, u64)], deep: u32) -> Vec<(Form, u64)> {
        let mut parts = parts.to_vec();
        let mut all = Vec::new();
        while let Some(at) = parts.iter().position(|(p, by)| {
            let Node::Op(Op::ShrU, [x, k, _]) = t.node(*p) else { return false };
            let up = t.is_constant(k).filter(|k| (1..64).contains(k)).map(|k| by << (64 - k));
            up.is_some_and(|up| parts.contains(&(x, up)))
        }) {
            let (p, by) = parts.swap_remove(at);
            let Node::Op(Op::ShrU, [x, k, _]) = t.node(p) else { unreachable!("it was one") };
            let up = 64 - t.is_constant(k).expect("it was a constant") as u32;
            parts.retain(|part| *part != (x, by << up));
            all.push((rule!(rotated(&self.form(t, x, deep), up, u64::MAX)), by));
        }
        for (p, by) in parts {
            all.push((self.form(t, p, deep), by));
        }
        all
    }

    /// A sum in which nothing is carried.
    fn sum(&mut self, t: &mut Terms, x: T, deep: u32) -> Option<Form> {
        let sum = t.sum_of(x);
        let parts = self.parts(t, sum.parts(), deep);
        match &parts[..] {
            // `k - x`, where all bits of `x` are some of `k`.
            [(f, u64::MAX)] if ones(f) & !sum.k == 0 => return rule!(either(&[f, &constant(sum.k)])),
            // `x - y`, where they are some of `x`.
            [(f, u64::MAX), (g, 1)] | [(g, 1), (f, u64::MAX)] if sum.k == 0 => {
                return rule!(both(f, g).filter(|c| c == f).and_then(|_| either(&[f, g])));
            }
            _ => {}
        }
        let mut k = sum.k;
        let mut all = Vec::new();
        let mut less = Vec::new();
        for (f, by) in &parts {
            // `k - x` again.
            let bits = ones(f).checked_shl(by.trailing_zeros()).unwrap_or(0);
            if by.wrapping_neg().is_power_of_two() && bits & !k == 0 {
                rule!();
                k &= !bits;
                all.push(either(&[&rotated(f, by.trailing_zeros(), bits), &constant(bits)])?);
                continue;
            }
            // `x * 2^b - x * 2^a`.
            let low = by.trailing_zeros();
            let high = by.wrapping_add(1 << low);
            if high == 0 || high.is_power_of_two() && by.count_ones() > 1 {
                less.push(rotated(f, low, u64::MAX << low));
                if high != 0 {
                    rule!(all.push(rotated(f, high.trailing_zeros(), high.wrapping_neg())));
                }
                continue;
            }
            if by.count_ones() > 3 {
                return None;
            }
            all.extend((0..64).filter(|k| by >> k & 1 == 1).map(|k| rotated(f, k, u64::MAX << k)));
        }
        // `x - y` again, for one of them.
        for f in &less {
            let (at, without) = (all.iter().enumerate())
                .find_map(|(at, g)| both(f, g).filter(|c| c == f).and_then(|_| either(&[f, g])).map(|without| (at, without)))?;
            rule!(all[at] = without);
        }
        all.push(constant(k));
        let mut taken = 0;
        for f in &all {
            let bits = ones(f);
            if taken & bits != 0 {
                return None;
            }
            taken |= bits;
        }
        rule!(either(&all.iter().collect::<Vec<_>>()))
    }

    /// The names of forms, in the order in which they were made.
    #[cfg(test)]
    pub(super) fn names(&self) -> Vec<(T, &Form)> {
        let mut all: Vec<(T, &Form)> = self.names.iter().map(|(f, x)| (*x, f)).collect();
        all.sort_unstable();
        all
    }

    #[cfg(test)]
    pub(super) fn of(&mut self, t: &mut Terms, x: T) -> T {
        self.one(t, x, DEEP)
    }
}

/// The bits that may be 1.
fn ones(f: &Form) -> u64 {
    f.iter().fold(0, |all, (_, mask)| all | mask)
}

fn constant(k: u64) -> Form {
    if k == 0 {
        Vec::new()
    } else {
        vec![(Vec::new(), k)]
    }
}

/// Those bits of `f` rotated to the left that are in `mask`.
fn rotated(f: &Form, by: u32, mask: u64) -> Form {
    let mut new: Form = Vec::with_capacity(f.len());
    for (all, bits) in f {
        let bits = bits.rotate_left(by) & mask;
        if bits != 0 {
            new.push((all.iter().map(|(x, k)| (*x, (k + by) % 64)).collect(), bits));
        }
    }
    new.iter_mut().for_each(|(all, _)| all.sort_unstable());
    new.sort_unstable();
    new
}

/// The exclusive or. `None`: it is too long.
fn either(all: &[&Form]) -> Option<Form> {
    let mut sum: BTreeMap<&[(T, u32)], u64> = BTreeMap::new();
    for (product, bits) in all.iter().flat_map(|f| f.iter()) {
        *sum.entry(product).or_default() ^= bits;
    }
    let sum: Form = sum.into_iter().filter(|(_, bits)| *bits != 0).map(|(p, bits)| (p.to_vec(), bits)).collect();
    (sum.len() <= MOST).then_some(sum)
}

/// The conjunction.
fn both(a: &Form, b: &Form) -> Option<Form> {
    if a.len() * b.len() > MOST * 4 {
        return None;
    }
    let mut all = Form::new();
    for (p, x) in a {
        for (q, y) in b {
            if x & y != 0 {
                let mut both = [&p[..], &q[..]].concat();
                both.sort_unstable();
                both.dedup();
                all.push((both, x & y));
            }
        }
    }
    either(&[&all])
}
