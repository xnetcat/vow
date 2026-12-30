//! A proof as a certificate: the steps that lead to the contradiction, out of all that the solver wrote down (`trace.rs`), in the bytes
//! that the reader of `crates/recheck` follows. What the steps are and say is described there.
//!
//! Nothing here has to be right for a program to be checked: the reader follows each step on its own, and refuses what is wrong. So a step
//! that this module cannot tell, or numbers that are too large, give no certificate.
//!
//! The reader numbers its variables and facts as it meets them, so this module goes through the same motions ([`Writer::touch`],
//! [`Writer::push`]).

use std::hash::BuildHasher;
use std::rc::Rc;

use crate::form::Form;
use crate::num::{Fast, Lin, Map, Poly};
use crate::trace::{Factor, Id, Kept, Node, Op, Out, TermNode, Tid, Tight, Trace, What, PLAIN};
use crate::{Exact, Expr, Fact, Rel};

const GIVEN: u8 = 0;
const AT_MOST: u8 = 1;
const EQUAL: u8 = 2;
const DIVIDES: u8 = 3;
const TIMES: u8 = 4;
const PRODUCT: u8 = 5;
const SQUARE: u8 = 6;
const CORNERS: u8 = 7;
const CUT: u8 = 8;
const REFUTE: u8 = 9;
const CLOSE: u8 = 10;
const RANGE: u8 = 11;
const WRAP: u8 = 12;
const FLOOR: u8 = 13;
const NAME: u8 = 14;
const CHOICE: u8 = 15;
const EITHER: u8 = 16;
const DIVIDE: u8 = 17;
const SIGN: u8 = 18;
const BOUND: u8 = 19;
const LIMIT: u8 = 20;
const UNIQUE: u8 = 21;
const MASK: u8 = 22;
const MASKS: u8 = 23;
const BOTH: u8 = 24;
const APART: u8 = 25;
const FEWER: u8 = 26;
const WITHIN: u8 = 27;
const COVER: u8 = 28;
const TURN: u8 = 29;
const SHIFTED: u8 = 30;
const MOVED: u8 = 31;
const SAME: u8 = 32;
const XORS: u8 = 33;
const DEFINE: u8 = 34;

/// A number as the reader takes it: seven bits in each byte, the lowest first, and one that says whether there are more.
pub(crate) fn number(out: &mut Vec<u8>, n: usize) {
    wide(out, u128::try_from(n).unwrap_or(0));
}

fn wide(out: &mut Vec<u8>, mut n: u128) {
    while n > 127 {
        out.push(u8::try_from(n & 127).unwrap_or(0) | 128);
        n >>= 7;
    }
    out.push(u8::try_from(n).unwrap_or(0));
}

fn bits(n: i128) -> u32 {
    128u32.saturating_sub(n.unsigned_abs().leading_zeros())
}

/// Terms of one sum. The reader takes no more.
const MOST_TERMS: usize = 1 << 10;
/// The bits of a fact with its factor, up to which it is not written for that alone ([`Writer::gather`]). A few of them together stay below
/// the 127 of a number here.
const MOST_SUM: u32 = 120;
/// Facts of a certificate. The reader takes no more either.
const MOST_FACTS: usize = 1 << 14;
/// Bytes of a certificate.
const MOST_BYTES: usize = 1 << 20;

/// Why there is nothing more to write.
enum Stop {
    /// The last step gave a fact that is false.
    Done,
    /// It cannot be told.
    Failed,
}

type Res<T> = Result<T, Stop>;

fn some<T>(x: Option<T>) -> Res<T> {
    x.ok_or(Stop::Failed)
}

/// A sum of products of at most eight variables, 16 bits for each, sorted, with a factor.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
struct Sum {
    terms: Vec<(u128, i128)>,
}

impl Sum {
    fn number(k: i128) -> Sum {
        Sum { terms: if k == 0 { Vec::new() } else { [(0, k)].into() } }
    }

    fn as_number(&self) -> Option<i128> {
        match &*self.terms {
            [] => Some(0),
            [(0, k)] => Some(*k),
            _ => None,
        }
    }

    /// `self + m q`, for `modulo` some `k` modulo `2^k`.
    fn plus(&self, q: &Sum, m: i128, modulo: Option<u32>) -> Res<Sum> {
        if self.terms.is_empty() && m == 1 && modulo.is_none() {
            return Ok(q.clone());
        }
        let (mut a, mut b) = (self.terms.iter().peekable(), q.terms.iter().peekable());
        let mut terms = Vec::with_capacity(self.terms.len().saturating_add(q.terms.len()));
        while let Some(at) = [a.peek(), b.peek()].into_iter().flatten().map(|t| t.0).min() {
            let x = a.next_if(|t| t.0 == at).map_or(0, |t| t.1);
            let y = b.next_if(|t| t.0 == at).map_or(0, |t| t.1);
            let c = match modulo {
                // Multiplying takes long, and nearly every factor is one of these.
                None if m == 1 => some(x.checked_add(y))?,
                None if m == -1 => some(x.checked_sub(y))?,
                None => some(y.checked_mul(m).and_then(|y| x.checked_add(y)))?,
                Some(k) => low(x.wrapping_add(y.wrapping_mul(m)), k),
            };
            if c != 0 {
                terms.push((at, c));
            }
        }
        if terms.len() > MOST_TERMS {
            return Err(Stop::Failed);
        }
        Ok(Sum { terms })
    }

    fn times(&self, q: &Sum, modulo: Option<u32>) -> Res<Sum> {
        if self.terms.len().saturating_mul(q.terms.len()) > MOST_TERMS {
            return Err(Stop::Failed);
        }
        let mut all = Vec::new();
        for (x, a) in &self.terms {
            for (y, b) in &q.terms {
                let c = if modulo.is_some() { a.wrapping_mul(*b) } else { some(a.checked_mul(*b))? };
                all.push((some(product(*x, *y))?, c));
            }
        }
        all.sort_unstable_by_key(|t| t.0);
        let mut terms: Vec<(u128, i128)> = Vec::with_capacity(all.len());
        for (x, a) in all {
            match terms.last_mut() {
                Some(last) if last.0 == x => {
                    last.1 = if modulo.is_some() { last.1.wrapping_add(a) } else { some(last.1.checked_add(a))? };
                }
                _ => terms.push((x, a)),
            }
        }
        if let Some(k) = modulo {
            terms.iter_mut().for_each(|t| t.1 = low(t.1, k));
        }
        terms.retain(|t| t.1 != 0);
        Ok(Sum { terms })
    }

    fn scaled(&self, m: i128) -> Res<Sum> {
        Sum::default().plus(self, m, None)
    }

    fn modulo(&self, k: u32) -> Sum {
        Sum { terms: self.terms.iter().map(|t| (t.0, low(t.1, k))).filter(|t| t.1 != 0).collect() }
    }

    /// Divided by `d`, which divides all but the number at the end. That is rounded up.
    fn divided(&self, d: i128) -> Res<Sum> {
        let part = |&(x, c): &(u128, i128)| {
            let (q, r) = (c.checked_div_euclid(d)?, c.checked_rem_euclid(d)?);
            match (r, x) {
                (0, _) => Some((x, q)),
                (_, 0) => Some((x, q.checked_add(1)?)),
                _ => None,
            }
        };
        let mut terms: Vec<_> = some(self.terms.iter().map(part).collect::<Option<_>>())?;
        terms.retain(|t| t.1 != 0);
        Ok(Sum { terms })
    }

    /// `self - q`, when that is a number.
    fn less(&self, q: &Sum) -> Res<i128> {
        some(self.plus(q, -1, None)?.as_number())
    }

    fn vars(&self) -> impl Iterator<Item = usize> + '_ {
        self.terms.iter().flat_map(|t| factors(t.0))
    }

    /// The variable, if this has only one in all.
    fn only_var(&self) -> Option<usize> {
        let mut vars = self.vars();
        vars.next().filter(|_| vars.next().is_none())
    }
}

/// The lowest `k` bits.
fn low(c: i128, k: u32) -> i128 {
    match 1i128.checked_shl(k).filter(|_| k < 127) {
        Some(all) => c & all.wrapping_sub(1),
        None => c,
    }
}

fn factors(mut x: u128) -> impl Iterator<Item = usize> + Clone {
    std::iter::from_fn(move || {
        let v = usize::try_from(x & 0xFFFF).ok()?.checked_sub(1)?;
        x >>= 16;
        Some(v)
    })
}

fn product(x: u128, y: u128) -> Option<u128> {
    if x == 0 || y == 0 {
        return Some(x | y);
    }
    let mut all: Vec<usize> = factors(x).chain(factors(y)).collect();
    all.sort_unstable();
    if all.len() > 8 {
        return None;
    }
    all.iter().rev().try_fold(0u128, |p, v| Some(p.checked_shl(16)? | u128::try_from(v.checked_add(1)?).ok()?))
}

/// What a variable of the reader is, in the order of its `DEFINE`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Def {
    Atom(u32),
    Flag(u32),
    Wrap(Sum),
    Floor(Sum, u32),
    Name(Sum),
    Quotient(Sum, Sum),
    Remainder(Sum, Sum),
    And(Sum, Sum),
    Shift(Op, Sum, Sum),
    If(Rc<Fact>, Sum, Sum),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Kind {
    AtMost,
    Equal,
    Divides(u32),
}

/// What a fact of the reader says.
#[derive(Clone, Debug)]
enum Said {
    Is(Kind, Sum),
    All(Vec<Said>),
    Any(Vec<Said>),
}

/// A fact that follows from those at the places `from`, with these factors, and that need not have been written.
#[derive(Clone, Debug)]
struct Known {
    kind: Kind,
    /// What it says, unless that is the sum of these facts, which nearly nobody asks for ([`Writer::sum_of`]).
    sum: Option<Sum>,
    from: Vec<(usize, i128)>,
}

/// What is known of a node that the proof uses.
#[derive(Clone, Default)]
struct Own {
    /// What it is here.
    got: Option<Got>,
    /// The assumptions that it rests on.
    rests: Option<Rc<[Id]>>,
    /// How often it is used.
    uses: u32,
    /// The scope that met it last.
    met: u32,
}

#[derive(Clone, Debug)]
enum Got {
    Fact(Rc<Known>),
    /// One of several, and its place.
    Any(Rc<Vec<Said>>, usize),
    Block(Vec<Got>),
}

struct Writer<'t> {
    bits: u32,
    trace: &'t Trace,
    given: &'t [(usize, Form)],
    /// The definitions that were needed, and what the reader calls those that it has seen.
    defs: Vec<Def>,
    ids: Map<Def, usize>,
    names: Vec<Option<usize>>,
    seen: Vec<usize>,
    /// Whether a definition that is looked up is one that the reader sees now.
    touching: bool,
    /// What the reader holds.
    facts: Vec<Option<Rc<Known>>>,
    /// The bits of the largest number in each.
    sizes: Vec<u32>,
    /// For each a number that is made from what it says, to find it by. Several facts may have the same.
    hashes: Vec<u64>,
    /// The nodes that the proof uses, their numbers, and for each node its place here, counted from 1.
    own: Vec<Own>,
    used: Vec<Id>,
    slots: Vec<u32>,
    /// In which order the nodes came.
    order: Vec<Id>,
    scopes: u32,
    open: Vec<Id>,
    terms: Vec<Option<Sum>>,
    /// What the variables of the solver are.
    vars: Vec<Option<Sum>>,
    /// `0 = 0`.
    nothing: Rc<Known>,
    out: Vec<u8>,
}

/// The steps from the facts of `given` to the contradiction `end`.
pub(crate) fn steps(bits: u32, trace: &Trace, given: &[(usize, Form)], end: Id, out: &mut Vec<u8>) -> Option<()> {
    let mut w = Writer {
        bits,
        trace,
        given,
        defs: Vec::new(),
        ids: Map::with_capacity_and_hasher(16, Fast),
        names: Vec::new(),
        seen: Vec::new(),
        touching: false,
        facts: Vec::with_capacity(32),
        sizes: Vec::with_capacity(32),
        hashes: Vec::with_capacity(32),
        own: Vec::with_capacity(64),
        used: Vec::with_capacity(64),
        slots: vec![0; trace.nodes.len()],
        order: Vec::with_capacity(64),
        scopes: 0,
        open: Vec::new(),
        terms: vec![None; trace.terms.len()],
        vars: vec![None; trace.vars.len()],
        nothing: Rc::new(Known { kind: Kind::Equal, sum: None, from: Vec::new() }),
        out: Vec::with_capacity(256),
    };
    w.count(end)?;
    w.scope(end).ok()?;
    out.append(&mut w.out);
    Some(())
}

/// The nodes that `n` comes from.
pub(crate) fn sources(trace: &Trace, n: &Kept, each: &mut dyn FnMut(Id)) {
    let n = match n {
        Kept::Given(_) | Kept::Range(..) | Kept::Wrap(_) => return,
        Kept::Piece(of, _) => return each(*of),
        Kept::Sum(parts, _) | Kept::Divides(_, parts) | Kept::Close(_, _, parts) => return trace.facts(*parts).for_each(each),
        Kept::Other(_) => trace.other(n),
    };
    match n {
        Node::Either(_, _, x, y) => x.iter().chain(y).for_each(|p| each(p.0)),
        Node::Left(of, outs) | Node::Cases(of, outs) => {
            each(*of);
            outs.iter().for_each(|o| each(o.2));
        }
        Node::Corners(vs, _) => vs.iter().for_each(|v| {
            each(v.1);
            each(v.2);
        }),
        Node::Odd(id) | Node::Times(id, _) | Node::Divide(_, _, id) | Node::Fewer(_, _, _, id) => each(*id),
        Node::Product(a, b) | Node::Sign(_, _, a, _, b) | Node::Limit(_, _, a, _, b) => [*a, *b].into_iter().for_each(each),
        Node::Bound(_, _, a, _, b, c, d) => [*a, *b, *c, *d].into_iter().for_each(each),
        Node::Same(_, ids) => ids.iter().copied().for_each(each),
        Node::Unique(.., ids) | Node::Apart(_, _, _, ids, _) => ids.iter().copied().for_each(each),
        Node::Within(.., ids) | Node::Cover(.., ids) | Node::Chain(_, _, _, ids, _) | Node::Shifted(.., ids) => {
            ids.iter().copied().for_each(each)
        }
        Node::ShiftedLess(.., ids) => ids.iter().copied().for_each(each),
        Node::Plain | Node::Assume | Node::Cut(_) | Node::Choice(_) | Node::Floor(..) | Node::Named(_) | Node::Mask(..) => {}
        Node::Masks(..) | Node::Both(_) | Node::Xors(..) | Node::Turn(..) | Node::Divided(..) | Node::Missing => {}
    }
}

impl Writer<'_> {
    fn node(&self, id: Id) -> Option<&Kept> {
        self.trace.node(id)
    }

    fn slot(&self, id: Id) -> Option<usize> {
        usize::try_from(*self.slots.get(self.trace.place_of(id)?)?).ok()?.checked_sub(1)
    }

    fn own(&self, id: Id) -> Option<&Own> {
        self.own.get(self.slot(id)?)
    }

    fn own_mut(&mut self, id: Id) -> Option<&mut Own> {
        let at = self.slot(id)?;
        self.own.get_mut(at)
    }

    fn rests(&self, id: Id) -> &[Id] {
        self.own(id).and_then(|o| o.rests.as_deref()).unwrap_or(&[])
    }

    /// Finds the nodes that the proof uses, and which assumptions each rests on. The nodes that one comes from have smaller numbers.
    fn count(&mut self, end: Id) -> Option<()> {
        let mut stack = vec![end];
        let mut assumes = false;
        while let Some(id) = stack.pop() {
            let slot = self.slots.get_mut(self.trace.place_of(id)?)?;
            if *slot == 0 {
                self.own.push(Own { uses: 1, ..Own::default() });
                self.used.push(id);
                *slot = u32::try_from(self.own.len()).ok()?;
                let node = self.node(id)?;
                assumes |= matches!(self.trace.other(node), Node::Assume);
                sources(self.trace, node, &mut |s| stack.push(s));
            } else {
                let own = self.own_mut(id)?;
                own.uses = own.uses.saturating_add(1);
            }
        }
        if !assumes {
            return Some(());
        }
        let mut used = self.used.clone();
        used.sort_unstable();
        let mut all: Vec<Id> = Vec::new();
        for id in used {
            all.clear();
            let node = self.node(id)?;
            match self.trace.other(node) {
                Node::Assume => all.push(id),
                Node::Left(of, outs) | Node::Cases(of, outs) => {
                    all.extend(self.rests(*of));
                    for (_, assumed, why) in outs {
                        all.extend(self.rests(*why).iter().filter(|r| *r != assumed));
                    }
                }
                _ => sources(self.trace, node, &mut |s| all.extend(self.rests(s))),
            }
            if !all.is_empty() {
                all.sort_unstable();
                all.dedup();
                self.own_mut(id)?.rests = Some(Rc::from(&*all));
            }
        }
        Some(())
    }

    /// Writes steps until the contradiction `end`.
    fn scope(&mut self, end: Id) -> Res<()> {
        self.scopes = self.scopes.saturating_add(1);
        let now = self.scopes;
        let (mut todo, mut stack) = (Vec::new(), vec![end]);
        while let Some(id) = stack.pop() {
            let own = some(self.own_mut(id))?;
            if own.got.is_some() || std::mem::replace(&mut own.met, now) == now {
                continue;
            }
            sources(self.trace, some(self.node(id))?, &mut |s| stack.push(s));
            if self.rests(id).iter().all(|r| self.open.contains(r)) {
                todo.push(id);
            }
        }
        todo.sort_unstable();
        for id in todo {
            let got = match self.step(id) {
                Ok(got) => got,
                Err(Stop::Done) => return Ok(()),
                Err(Stop::Failed) => {
                    return Err(Stop::Failed);
                }
            };
            self.gets(id, got);
        }
        // The contradiction may be a sum that was not written yet.
        let last = self.fact(end)?;
        match self.place(&last) {
            Err(Stop::Done) => Ok(()),
            _ => Err(Stop::Failed),
        }
    }

    // ----- bytes -----

    fn byte(&mut self, b: u8) {
        self.out.push(b);
    }

    fn number(&mut self, n: u128) {
        wide(&mut self.out, n);
    }

    fn size(&mut self, n: usize) {
        self.number(u128::try_from(n).unwrap_or(0));
    }

    fn small(&mut self, n: u32) {
        self.number(u128::from(n));
    }

    fn signed(&mut self, n: i128) -> Res<()> {
        // The lowest bit says whether it is below 0; then it is that of -n - 1.
        let size = if n < 0 { !n } else { n };
        self.number(some(size.cast_unsigned().checked_mul(2))? | u128::from(n < 0));
        Ok(())
    }

    /// Its variables were told before ([`Writer::tell`]).
    fn sum(&mut self, s: &Sum) -> Res<()> {
        self.size(s.terms.len());
        for (x, c) in &s.terms {
            self.signed(*c)?;
            let vars = factors(*x);
            self.size(vars.clone().count());
            for v in vars {
                self.var(v)?;
            }
        }
        Ok(())
    }

    fn var(&mut self, v: usize) -> Res<()> {
        let name = some(self.names.get(v).copied().flatten())?;
        self.size(name);
        Ok(())
    }

    /// A fact, counted from the last one.
    fn at(&mut self, place: usize) {
        self.size(self.facts.len().saturating_sub(place));
    }

    fn at_all(&mut self, places: &[Option<usize>]) {
        for p in places {
            match p {
                Some(p) => self.at(*p),
                None => self.byte(0),
            }
        }
    }

    // ----- variables -----

    /// The variable with this definition.
    fn def(&mut self, d: Def) -> Res<Sum> {
        let v = match self.ids.get(&d) {
            Some(v) => *v,
            None => {
                let v = self.defs.len();
                self.defs.push(d.clone());
                self.names.push(None);
                self.ids.insert(d, v);
                v
            }
        };
        if self.touching {
            self.touch(v);
        }
        self.of_var(v)
    }

    fn of_var(&self, v: usize) -> Res<Sum> {
        let v = some(u16::try_from(v).ok().and_then(|v| v.checked_add(1)))?;
        Ok(Sum { terms: [(u128::from(v), 1)].into() })
    }

    /// The reader meets the variable, for the first time or again.
    fn touch(&mut self, v: usize) {
        if let Some(name @ None) = self.names.get_mut(v) {
            *name = Some(self.seen.len());
            self.seen.push(v);
        }
    }

    /// Makes sure that the reader has met the variables of `s`.
    fn tell(&mut self, s: &Sum) -> Res<()> {
        for v in s.vars() {
            self.tell_var(v)?;
        }
        Ok(())
    }

    fn tell_var(&mut self, v: usize) -> Res<()> {
        if some(self.names.get(v))?.is_some() {
            return Ok(());
        }
        let d = some(self.defs.get(v))?.clone();
        let of: Vec<&Sum> = match &d {
            Def::Atom(_) | Def::Flag(_) => vec![],
            Def::Wrap(a) | Def::Floor(a, _) | Def::Name(a) => vec![a],
            Def::Quotient(a, b) | Def::Remainder(a, b) | Def::And(a, b) | Def::Shift(_, a, b) | Def::If(_, a, b) => vec![a, b],
        };
        for s in &of {
            self.tell(s)?;
        }
        if let Def::If(c, a, b) = &d {
            // Its condition is not a number that could be written: it is met where it stands, in a fact or in the condition of another one.
            let given = self.given;
            for (n, _) in given {
                self.give(*n)?;
                if some(self.names.get(v))?.is_some() {
                    return Ok(());
                }
            }
            let mut next = 0;
            while let Some(w) = self.seen.get(next).copied() {
                next = next.saturating_add(1);
                if matches!(self.defs.get(w), Some(Def::If(..))) {
                    self.choice(w)?;
                }
                if some(self.names.get(v))?.is_some() {
                    return Ok(());
                }
            }
            // Or with other arms, when the solver works with what they are equal to.
            let like = self.seen.iter().copied().find(|w| matches!(self.defs.get(*w), Some(Def::If(other, ..)) if other == c));
            let like = some(like)?;
            self.byte(DEFINE);
            self.byte(11);
            self.var(like)?;
            self.sum(a)?;
            self.sum(b)?;
            self.touch(v);
            return Ok(());
        }
        self.byte(DEFINE);
        self.byte(match &d {
            Def::Atom(_) => 0,
            Def::Flag(_) => 1,
            Def::Wrap(_) => 2,
            Def::Floor(..) => 3,
            Def::Name(_) => 4,
            Def::Quotient(..) => 5,
            Def::Remainder(..) => 6,
            Def::And(..) => 7,
            Def::Shift(Op::Shl, ..) => 8,
            Def::Shift(Op::ShrU, ..) => 9,
            Def::Shift(..) | Def::If(..) => 10,
        });
        if let Def::Atom(n) | Def::Flag(n) = &d {
            self.small(*n);
        }
        for s in of {
            self.sum(s)?;
        }
        if let Def::Floor(_, c) = &d {
            self.small(*c);
        }
        self.touch(v);
        Ok(())
    }

    // ----- the reader's facts -----

    /// The reader adds what holds. What it says, piece by piece.
    fn push(&mut self, s: Said, out: &mut Vec<Got>) -> Res<()> {
        if self.out.len() > MOST_BYTES || self.facts.len() >= MOST_FACTS {
            return Err(Stop::Failed);
        }
        match s {
            Said::All(all) => {
                for s in all {
                    self.push(s, out)?;
                }
            }
            Said::Any(mut any) if any.len() < 2 => match any.pop() {
                Some(s) => self.push(s, out)?,
                None => return Err(Stop::Done),
            },
            Said::Any(any) => {
                out.push(Got::Any(Rc::new(any), self.facts.len()));
                self.facts.push(None);
                self.sizes.push(0);
                self.hashes.push(0);
            }
            Said::Is(kind, sum) => {
                let wrong = sum.as_number().is_some_and(|k| if kind == Kind::AtMost { k > 0 } else { k != 0 });
                let place = self.facts.len();
                if wrong {
                    return Err(Stop::Done);
                }
                self.sizes.push(sum.terms.iter().map(|t| bits(t.1)).max().unwrap_or(0));
                self.hashes.push(Fast.hash_one((kind, &sum)));
                let known = Rc::new(Known { kind, sum: Some(sum), from: [(place, 1)].into() });
                self.facts.push(Some(known.clone()));
                out.push(Got::Fact(known));
            }
        }
        Ok(())
    }

    fn pushed(&mut self, s: Vec<Said>) -> Res<Got> {
        self.touching = false;
        let mut out = Vec::new();
        self.push(Said::All(s), &mut out)?;
        Ok(if out.len() == 1 { out.swap_remove(0) } else { Got::Block(out) })
    }

    fn known(&mut self, s: Said) -> Res<Rc<Known>> {
        match self.pushed(vec![s])? {
            Got::Fact(k) => Ok(k),
            _ => Err(Stop::Failed),
        }
    }

    /// The place of a fact, which is written if it was not yet.
    fn place(&mut self, k: &Known) -> Res<usize> {
        if let [(at, 1)] = &*k.from {
            if self.facts.get(*at).is_some_and(|f| f.as_ref().is_some_and(|f| f.kind == k.kind && (k.sum.is_none() || f.sum == k.sum))) {
                return Ok(*at);
            }
        }
        let sum = self.sum_of(k)?;
        if let Some(at) = self.there_at(k.kind, &sum) {
            return Ok(at);
        }
        self.total(k, sum, 1)?;
        some(self.facts.len().checked_sub(1))
    }

    /// What `k` says.
    fn sum_of(&self, k: &Known) -> Res<Sum> {
        match &k.sum {
            Some(sum) => Ok(sum.clone()),
            None => self.added(k),
        }
    }

    /// The sum of the facts that `k` comes from.
    fn added(&self, k: &Known) -> Res<Sum> {
        let modulo = if let Kind::Divides(k) = k.kind { Some(k) } else { None };
        let mut all = Sum::default();
        for (at, m) in &k.from {
            let f = some(self.facts.get(*at).and_then(|f| f.as_ref()?.sum.as_ref()))?;
            all = all.plus(f, *m, modulo)?;
        }
        Ok(all)
    }

    /// Writes the fact `k`, which says `sum`, divided by `d`.
    fn total(&mut self, k: &Known, sum: Sum, d: i128) -> Res<Rc<Known>> {
        let less = if k.sum.is_none() { 0 } else { self.added(k)?.less(&sum)? };
        self.byte(match k.kind {
            Kind::AtMost => AT_MOST,
            Kind::Equal => EQUAL,
            Kind::Divides(_) => DIVIDES,
        });
        if let Kind::Divides(k) = k.kind {
            self.small(k);
        }
        self.size(k.from.len());
        for (at, m) in &k.from {
            self.at(*at);
            self.signed(*m)?;
        }
        match k.kind {
            Kind::AtMost => {
                self.number(some(u128::try_from(less).ok())?);
                self.number(some(u128::try_from(d).ok())?);
            }
            Kind::Equal if less == 0 => self.number(some(u128::try_from(d).ok())?),
            Kind::Divides(_) if less == 0 && d == 1 => {}
            _ => return Err(Stop::Failed),
        }
        self.known(Said::Is(k.kind, if d == 1 { sum } else { sum.divided(d)? }))
    }

    /// `k`, which is at most 0, as `sum <= 0` for a smaller sum.
    fn weaker(&mut self, k: &Known, sum: Sum) -> Res<Known> {
        if matches!(k.kind, Kind::Divides(_)) || self.sum_of(k)?.less(&sum)? < 0 {
            return Err(Stop::Failed);
        }
        Ok(Known { kind: Kind::AtMost, sum: Some(sum), from: k.from.clone() })
    }

    /// `k`, which is 0 or at most 0, as something that is at most 0.
    fn at_most(&self, k: &Known) -> Res<Known> {
        if matches!(k.kind, Kind::Divides(_)) {
            return Err(Stop::Failed);
        }
        Ok(Known { kind: Kind::AtMost, ..k.clone() })
    }

    // ----- what the nodes are -----

    fn got(&self, id: Id) -> Res<Got> {
        some(self.has(id)).cloned()
    }

    fn has(&self, id: Id) -> Option<&Got> {
        self.own(id)?.got.as_ref()
    }

    fn gets(&mut self, id: Id, got: Got) {
        if let Some(own) = self.own_mut(id) {
            own.got = Some(got);
            self.order.push(id);
        }
    }

    fn known_node(&self, id: Id) -> Res<&Rc<Known>> {
        match self.has(id) {
            Some(Got::Fact(k)) => Ok(k),
            _ => Err(Stop::Failed),
        }
    }

    fn fact(&self, id: Id) -> Res<Rc<Known>> {
        if id == PLAIN {
            return Ok(self.nothing.clone());
        }
        self.known_node(id).cloned()
    }

    /// The sum of facts, that it is 0, at most 0, or divided by `2^k`. Where the factors would get large, each part is written first, and
    /// starts again with the factor 1: a sum of facts with large factors may be too large on the way to what is a small number in the end.
    fn gather(&mut self, parts: &[(Id, i128)], divides: Option<u32>) -> Res<Known> {
        if let Some(k) = self.combined(parts, divides, MOST_SUM)? {
            return Ok(k);
        }
        for (id, _) in parts {
            let k = self.fact(*id)?;
            if !matches!(&*k.from, [] | [(_, 1)]) {
                let at = self.place(&k)?;
                let known = some(some(self.facts.get(at))?.clone())?;
                self.gets(*id, Got::Fact(known));
            }
        }
        some(self.combined(parts, divides, u32::MAX)?)
    }

    /// [`Writer::gather`] without writing anything. `None` when a fact with its factor has numbers of more than `most` bits.
    fn combined(&self, parts: &[(Id, i128)], divides: Option<u32>, most: u32) -> Res<Option<Known>> {
        let mut all = Known { kind: divides.map_or(Kind::Equal, Kind::Divides), sum: None, from: Vec::new() };
        // Whether all of them say the sum of the facts that they come from. A fact that was written does.
        let own = |k: &Rc<Known>| {
            k.sum.is_none()
                || matches!(&*k.from, [(at, 1)] if self.facts.get(*at).is_some_and(|f| f.as_ref().is_some_and(|f| Rc::ptr_eq(f, k))))
        };
        let mut sum = Sum::default();
        let whole = parts.iter().all(|(id, _)| matches!(self.has(*id), Some(Got::Fact(k)) if own(k)) || *id == PLAIN);
        for (id, m) in parts {
            let k = if *id == PLAIN { &self.nothing } else { self.known_node(*id)? };
            match (all.kind, k.kind) {
                (Kind::Equal, Kind::AtMost) if *m > 0 => all.kind = Kind::AtMost,
                (Kind::AtMost, Kind::AtMost) if *m > 0 => {}
                (_, Kind::Equal) => {}
                (Kind::Divides(k), Kind::Divides(j)) if j >= k => {}
                _ => return Err(Stop::Failed),
            }
            if !whole {
                sum = sum.plus(&self.sum_of(k)?, *m, divides)?;
            }
            for (at, n) in &k.from {
                let size = self.sizes.get(*at).copied().unwrap_or(0);
                let old = all.from.iter_mut().find(|f| f.0 == *at);
                let so_far = old.as_ref().map_or(0, |f| f.1);
                let new = if divides.is_some() {
                    so_far.wrapping_add(n.wrapping_mul(*m))
                } else {
                    match n.checked_mul(*m).and_then(|more| so_far.checked_add(more)).filter(|new| bits(*new).saturating_add(size) <= most)
                    {
                        Some(new) => new,
                        None => return Ok(None),
                    }
                };
                match old {
                    Some(f) => f.1 = new,
                    None => all.from.push((*at, new)),
                }
            }
        }
        if let Some(k) = divides {
            // Factors around 0 are shorter than those below 2^k.
            for f in all.from.iter_mut() {
                f.1 = low(f.1, k.min(126));
                if let Some(whole) = 1i128.checked_shl(k).filter(|w| k < 126 && f.1 > w >> 1) {
                    f.1 = f.1.wrapping_sub(whole);
                }
            }
        }
        all.from.retain(|f| f.1 != 0);
        all.sum = (!whole).then_some(sum);
        Ok(Some(all))
    }

    /// A fact that is used often is written, so that it is not added up each time.
    fn kept(&mut self, id: Id, k: Known) -> Res<Got> {
        let often = self.own(id).is_some_and(|o| o.uses > 1);
        if k.from.len() > if often { 2 } else { 12 } {
            let at = self.place(&k)?;
            return Ok(Got::Fact(some(some(self.facts.get(at))?.clone())?));
        }
        Ok(Got::Fact(Rc::new(k)))
    }

    /// The place of a fact for the least or the greatest value of `of`, or nothing for a number.
    fn end(&mut self, id: Id, of: &Sum) -> Res<Option<usize>> {
        if of.as_number().is_some() {
            return Ok(None);
        }
        let k = self.at_most(&*self.fact(id)?)?;
        self.place(&k).map(Some)
    }

    /// The number that such a fact says: `n - of <= 0`.
    fn least(&self, at: Option<usize>, of: &Sum) -> Res<i128> {
        match at {
            None => some(of.as_number()),
            Some(at) => {
                some(self.facts.get(at).and_then(|f| f.as_ref()?.sum.as_ref()))?.plus(of, 1, None).and_then(|n| some(n.as_number()))
            }
        }
    }

    fn most(&self, at: Option<usize>, of: &Sum) -> Res<i128> {
        some(self.least(at, &of.scaled(-1)?)?.checked_neg())
    }

    fn step(&mut self, id: Id) -> Res<Got> {
        let trace = self.trace;
        let node = some(trace.node(id))?;
        let bits = self.bits;
        let node = match node {
            Kept::Given(n) => return self.give(some(usize::try_from(*n).ok())?),
            Kept::Piece(of, n) => {
                return match some(self.has(*of))? {
                    Got::Block(all) => some(usize::try_from(*n).ok().and_then(|n| all.get(n).cloned())),
                    one if *n == 0 => Ok(one.clone()),
                    _ => Err(Stop::Failed),
                }
            }
            Kept::Range(t, greatest) => return Ok(Got::Fact(self.range(*t, *greatest)?)),
            Kept::Wrap(t) => {
                let v = self.variable(*t)?;
                self.tell_var(v)?;
                let Def::Wrap(p) = some(self.defs.get(v))?.clone() else { return Err(Stop::Failed) };
                self.byte(WRAP);
                self.var(v)?;
                let sum = self.of_var(v)?.plus(&p, -1, Some(bits))?;
                return self.pushed(vec![Said::Is(Kind::Divides(bits), sum)]);
            }
            Kept::Sum(parts, tight) => {
                let k = self.gather(&trace.list(*parts), None)?;
                return self.made_tight(id, k, trace.made_smaller(*parts, *tight));
            }
            Kept::Divides(k, parts) => {
                let k = self.gather(&trace.list(*parts), Some(u32::from(*k)))?;
                return self.kept(id, k);
            }
            Kept::Close(x, k, all) => {
                let (what, [by, high, low]) = some(trace.closed(*x, *all))?;
                let x = self.what(what)?;
                if x == Sum::default() {
                    return Ok(Got::Fact(self.fact(PLAIN)?));
                }
                return Ok(Got::Fact(self.close(u32::from(*k), &trace.list(by), &trace.list(high), &trace.list(low), &x)?));
            }
            Kept::Other(_) => trace.other(node),
        };
        Ok(match node {
            Node::Plain => Got::Fact(self.fact(PLAIN)?),
            Node::Assume => return Err(Stop::Failed),
            Node::Left(of, outs) => self.left(*of, outs)?,
            Node::Cases(of, outs) => {
                self.left(*of, outs)?;
                return Err(Stop::Failed);
            }
            Node::Cut(l) => {
                let p = self.lin(l)?;
                self.tell(&p)?;
                self.byte(CUT);
                self.sum(&p)?;
                let other = Sum::number(1).plus(&p, -1, None)?;
                self.pushed(vec![Said::Any(vec![Said::Is(Kind::AtMost, p), Said::Is(Kind::AtMost, other)])])?
            }
            Node::Choice(t) => {
                let v = self.variable(*t)?;
                self.tell_var(v)?;
                self.choice(v)?
            }
            Node::Odd(of) => {
                let k = self.fact(*of)?;
                let g = self.sum_of(&k)?.terms.iter().filter(|t| t.0 != 0).fold(0u128, |g, t| crate::num::gcd(g, t.1.unsigned_abs()));
                let d = some(i128::try_from(g).ok())?.max(1);
                let mut ends = Vec::new();
                for sign in [1i128, -1] {
                    let mut half = self.gather(&[(*of, sign)], None)?;
                    half.kind = Kind::AtMost;
                    let sum = self.sum_of(&half)?;
                    ends.extend(self.total(&half, sum, d)?.from.iter().copied());
                }
                let sum = Sum::number(1);
                self.place(&Known { kind: Kind::AtMost, sum: Some(sum), from: ends.into_iter().collect() })?;
                return Err(Stop::Failed);
            }
            Node::Times(of, by) => {
                let k = self.fact(*of)?;
                let by = self.factor(by)?;
                if by.as_number() == Some(0) || k.from.is_empty() {
                    return Ok(Got::Fact(Rc::new(Known { kind: k.kind, sum: None, from: Vec::new() })));
                }
                self.tell(&by)?;
                let at = self.place(&k)?;
                self.byte(TIMES);
                self.at(at);
                self.sum(&by)?;
                let modulo = if let Kind::Divides(k) = k.kind { Some(k) } else { None };
                let sum = self.sum_of(&k)?.times(&by, modulo)?;
                self.pushed(vec![Said::Is(k.kind, sum)])?
            }
            Node::Product(a, b) => {
                let mut of = Vec::new();
                for id in [a, b] {
                    let k = self.fact(*id)?;
                    let k = self.at_most(&k)?;
                    of.push((self.place(&k)?, self.sum_of(&k)?));
                }
                self.byte(PRODUCT);
                of.iter().for_each(|o| self.at(o.0));
                let [(_, p), (_, q)] = of.as_slice() else { return Err(Stop::Failed) };
                self.pushed(vec![Said::Is(Kind::AtMost, p.times(q, None)?.scaled(-1)?)])?
            }
            Node::Corners(vs, greatest) => Got::Fact(self.corners(vs, *greatest)?),
            Node::Same(what, eqs) => {
                let eqs = eqs.iter().map(|e| self.fact(*e)).collect::<Res<Vec<_>>>()?;
                let k = self.same(what, &eqs)?;
                self.kept(id, k)?
            }
            Node::Either(t, greatest, x, y) => {
                let sign: i128 = if *greatest { 1 } else { -1 };
                let v = self.variable(*t)?;
                let Def::If(_, a, b) = some(self.defs.get(v))?.clone() else { return Err(Stop::Failed) };
                let (x, y) = (self.gather(x, None)?, self.gather(y, None)?);
                Got::Fact(self.either(v, sign, [(a, x), (b, y)])?)
            }
            Node::Floor(x, c) => {
                let p = self.what(x)?;
                self.floor_step(&p, *c)?
            }
            Node::Named(x) => {
                let What::Name(of) = x else { return Err(Stop::Failed) };
                let (p, v) = (self.what(of)?, self.what(x)?);
                let sum = v.plus(&p, -1, None)?;
                if let Some(k) = self.there(Kind::Equal, &sum) {
                    return Ok(Got::Fact(k));
                }
                self.tell(&p)?;
                self.byte(NAME);
                self.sum(&p)?;
                self.touching = true;
                self.def(Def::Name(p))?;
                self.pushed(vec![Said::Is(Kind::Equal, sum)])?
            }
            Node::Divide(..) | Node::Divided(..) | Node::Sign(..) | Node::Bound(..) | Node::Limit(..) | Node::Unique(..) => {
                self.division(node)?
            }
            Node::Mask(..) | Node::Masks(..) | Node::Both(_) | Node::Apart(..) | Node::Fewer(..) | Node::Turn(..) | Node::Xors(..) => {
                self.on_bits(node)?
            }
            Node::Within(..) | Node::Cover(..) | Node::Chain(..) | Node::Shifted(..) | Node::ShiftedLess(..) => self.on_bits(node)?,
            Node::Missing => return Err(Stop::Failed),
        })
    }

    /// A sum of facts, made smaller.
    fn made_tight(&mut self, id: Id, mut k: Known, tight: Tight) -> Res<Got> {
        match tight {
            Tight::No => self.kept(id, k),
            Tight::By(d) => {
                k.kind = Kind::AtMost;
                if d == 1 {
                    return self.kept(id, k);
                }
                let sum = self.sum_of(&k)?;
                if let Some(old) = self.there(Kind::AtMost, &sum.divided(d)?) {
                    return Ok(Got::Fact(old));
                }
                Ok(Got::Fact(self.total(&k, sum, d)?))
            }
            Tight::Exactly(d) if k.kind == Kind::Equal => {
                let sum = self.sum_of(&k)?;
                Ok(Got::Fact(self.total(&k, sum, d)?))
            }
            Tight::Exactly(_) => Err(Stop::Failed),
        }
    }

    /// What an `if` is in its two cases.
    fn choice(&mut self, v: usize) -> Res<Got> {
        let Def::If(c, a, b) = some(self.defs.get(v))?.clone() else { return Err(Stop::Failed) };
        self.byte(CHOICE);
        self.var(v)?;
        self.touching = true;
        let is = self.of_var(v)?;
        let mut arms = Vec::new();
        for (value, arm) in [(true, a), (false, b)] {
            let form = some(crate::form::when(self.bits, &c, value))?;
            arms.push(Said::All(vec![self.form(&form)?, Said::Is(Kind::Equal, is.plus(&arm, -1, None)?)]));
        }
        self.pushed(vec![Said::Any(arms)])
    }

    /// The fact, if the reader has it already.
    fn there(&self, kind: Kind, sum: &Sum) -> Option<Rc<Known>> {
        self.facts.get(self.there_at(kind, sum)?)?.clone()
    }

    fn there_at(&self, kind: Kind, sum: &Sum) -> Option<usize> {
        let hash = Fast.hash_one((kind, sum));
        let is =
            |at: &usize| self.facts.get(*at).is_some_and(|f| f.as_ref().is_some_and(|f| f.kind == kind && f.sum.as_ref() == Some(sum)));
        self.hashes.iter().enumerate().rev().filter(|h| *h.1 == hash).map(|h| h.0).find(is)
    }

    fn give(&mut self, n: usize) -> Res<Got> {
        let given = self.given;
        let (_, form) = some(given.iter().find(|g| g.0 == n))?;
        self.byte(GIVEN);
        self.size(n);
        self.touching = true;
        let said = self.form(form)?;
        self.pushed(vec![said])
    }

    /// Refutes all of several but one, or all.
    fn left(&mut self, of: Id, outs: &[Out]) -> Res<Got> {
        let (mut any, mut at) = match self.got(of)? {
            Got::Any(any, at) => (any.iter().cloned().map(Some).collect::<Vec<_>>(), at),
            _ => return Err(Stop::Failed),
        };
        let mut got = Err(Stop::Failed);
        for (which, assumed, why) in outs {
            if any.iter().flatten().count() == 1 {
                // The reader holds the last one as a fact: what refutes it is the rest of this certificate.
                self.gets(*assumed, got?);
                self.open.push(*assumed);
                self.scope(*why)?;
                return Err(Stop::Done);
            }
            let before = some(any.get(..*which))?.iter().flatten().count();
            let alternative = some(any.get_mut(*which).and_then(Option::take))?;
            self.byte(REFUTE);
            self.at(at);
            self.size(before);
            self.nested(alternative, *assumed, *why)?;
            at = self.facts.len();
            got = Ok(self.pushed(vec![Said::Any(any.iter().flatten().cloned().collect())])?);
        }
        got
    }

    fn nested(&mut self, alternative: Said, assumed: Id, why: Id) -> Res<()> {
        let (seen, facts, order, open) = (self.seen.len(), self.facts.len(), self.order.len(), self.open.len());
        self.open.push(assumed);
        let done = match self.pushed(vec![alternative]) {
            Ok(got) => {
                self.gets(assumed, got);
                self.scope(why)
            }
            Err(Stop::Done) => Ok(()),
            Err(stop) => Err(stop),
        };
        self.open.truncate(open);
        for v in self.seen.drain(seen..) {
            if let Some(name) = self.names.get_mut(v) {
                *name = None;
            }
        }
        self.facts.truncate(facts);
        self.sizes.truncate(facts);
        self.hashes.truncate(facts);
        for id in self.order.split_off(order) {
            if let Some(own) = self.own_mut(id) {
                own.got = None;
            }
        }
        done
    }

    fn close(&mut self, k: u32, by: &[(Id, i128)], high: &[(Id, i128)], low: &[(Id, i128)], x: &Sum) -> Res<Rc<Known>> {
        if let Some(k) = self.there(Kind::Equal, x) {
            return Ok(k);
        }
        let by = self.gather(by, Some(k))?;
        if self.sum_of(&by)? != x.modulo(k) {
            return Err(Stop::Failed);
        }
        let most = Sum::number(some(1i128.checked_shl(k).and_then(|n| n.checked_sub(1)))?);
        let mut ends = Vec::new();
        for (parts, sign) in [(high, 1), (low, -1)] {
            let end = self.gather(parts, None)?;
            let end = self.weaker(&end, x.scaled(sign)?.plus(&most, -1, None)?)?;
            ends.push(self.place(&end)?);
        }
        let by = self.place(&by)?;
        self.byte(CLOSE);
        self.at(by);
        ends.iter().for_each(|e| self.at(*e));
        self.known(Said::Is(Kind::Equal, x.clone()))
    }

    fn range(&mut self, t: Tid, greatest: bool) -> Res<Rc<Known>> {
        let half = some(1i128.checked_shl(self.bits.wrapping_sub(1)))?;
        let sign: i128 = if greatest { 1 } else { -1 };
        let end = if greatest { half.wrapping_sub(1) } else { half };
        let v = match some(self.trace.terms.get(usize::try_from(t).unwrap_or(0)))? {
            TermNode::Const(_) => {
                // A number of the width: nothing to show.
                let sum = self.value(t)?.scaled(sign)?.plus(&Sum::number(end), -1, None)?;
                return Ok(Rc::new(Known { kind: Kind::AtMost, sum: Some(sum), from: Vec::new() }));
            }
            _ => self.variable(t)?,
        };
        if let TermNode::If(_, a, b) = some(self.trace.terms.get(usize::try_from(t).unwrap_or(0)))? {
            let ends = [self.range(*a, greatest)?, self.range(*b, greatest)?];
            let Def::If(_, a, b) = some(self.defs.get(v))?.clone() else { return Err(Stop::Failed) };
            let [x, y] = ends.map(|k| (*k).clone());
            return self.either(v, sign, [(a, x), (b, y)]);
        }
        let of = self.of_var(v)?;
        let flag = matches!(some(self.defs.get(v))?, Def::Flag(_));
        let (low, high) = if flag { (0, 1) } else { (some(half.checked_neg())?, half.wrapping_sub(1)) };
        let low = Sum::number(low).plus(&of, -1, None)?;
        let high = of.plus(&Sum::number(high), -1, None)?;
        let own = if greatest { high.clone() } else { low.clone() };
        if let Some(k) = self.there(Kind::AtMost, &own) {
            return Ok(k);
        }
        self.tell_var(v)?;
        self.byte(RANGE);
        self.var(v)?;
        let Got::Block(all) = self.pushed(vec![Said::Is(Kind::AtMost, low), Said::Is(Kind::AtMost, high)])? else {
            return Err(Stop::Failed);
        };
        match all.get(usize::from(greatest)) {
            Some(Got::Fact(k)) => Ok(k.clone()),
            _ => Err(Stop::Failed),
        }
    }

    /// What is at most 0 for both arms of the `if` with the factor `sign`, is so for the `if`.
    fn either(&mut self, v: usize, sign: i128, arms: [(Sum, Known); 2]) -> Res<Rc<Known>> {
        let rest = |(arm, k): &(Sum, Known)| self.sum_of(k)?.plus(arm, sign.wrapping_neg(), None);
        let (x, y) = (rest(&arms[0])?, rest(&arms[1])?);
        // The same for both: the larger bound.
        let less = x.less(&y)?.max(0);
        let rest = x.plus(&Sum::number(less), -1, None)?;
        let own = rest.plus(&self.of_var(v)?, sign, None)?;
        if let Some(k) = self.there(Kind::AtMost, &own) {
            return Ok(k);
        }
        let mut places = Vec::new();
        for (arm, k) in &arms {
            let k = self.weaker(k, rest.plus(arm, sign, None)?)?;
            places.push(self.place(&k)?);
        }
        self.tell_var(v)?;
        self.byte(EITHER);
        self.var(v)?;
        self.byte(u8::from(sign < 0));
        places.iter().for_each(|p| self.at(*p));
        self.known(Said::Is(Kind::AtMost, own))
    }

    fn floor_step(&mut self, p: &Sum, c: u32) -> Res<Got> {
        let whole = self.floor(p, c)?.scaled(some(1i128.checked_shl(c))?)?;
        let ones = Sum::number(some(1i128.checked_shl(c).and_then(|n| n.checked_sub(1)))?);
        let (low, high) = (whole.plus(p, -1, None)?, p.plus(&whole, -1, None)?.plus(&ones, -1, None)?);
        if let (Some(a), Some(b)) = (self.there(Kind::AtMost, &low), self.there(Kind::AtMost, &high)) {
            return Ok(Got::Block(vec![Got::Fact(a), Got::Fact(b)]));
        }
        self.tell(p)?;
        self.byte(FLOOR);
        self.sum(p)?;
        self.small(c);
        self.touching = true;
        self.floor(p, c)?;
        self.pushed(vec![Said::Is(Kind::AtMost, low), Said::Is(Kind::AtMost, high)])
    }

    fn corners(&mut self, vs: &[(usize, Id, Id)], greatest: bool) -> Res<Rc<Known>> {
        let mut all: Option<(Sum, Known, Known)> = None;
        let mut rest = vs;
        while let [first, more @ ..] = rest {
            rest = more;
            let v = self.lin(&Lin::var(first.0))?;
            let mut own = (v.clone(), (*self.fact(first.1)?).clone(), (*self.fact(first.2)?).clone());
            if let Some((_, more)) = more.split_first().filter(|m| m.0 .0 == first.0) {
                // A square is not below 0.
                rest = more;
                let (low, high) = self.corner(&own, &own)?;
                let square = v.times(&v, None)?;
                self.tell(&v)?;
                let least = match self.there(Kind::AtMost, &square.scaled(-1)?) {
                    Some(k) => (*k).clone(),
                    None => {
                        self.byte(SQUARE);
                        self.sum(&v)?;
                        (*self.known(Said::Is(Kind::AtMost, square.scaled(-1)?))?).clone()
                    }
                };
                let low = if self.sum_of(&low)?.less(&self.sum_of(&least)?)? > 0 { low } else { least };
                own = (square, low, high);
            }
            all = Some(match all {
                None => own,
                Some(so_far) => {
                    let (low, high) = self.corner(&so_far, &own)?;
                    (so_far.0.times(&own.0, None)?, low, high)
                }
            });
        }
        let (_, low, high) = some(all)?;
        Ok(Rc::new(if greatest { high } else { low }))
    }

    /// The least and the greatest product of two sums, from facts for the least and the greatest of each.
    fn corner(&mut self, x: &(Sum, Known, Known), y: &(Sum, Known, Known)) -> Res<(Known, Known)> {
        let mut places = Vec::new();
        for (of, low, high) in [x, y] {
            for k in [low, high] {
                if of.as_number().is_some() {
                    places.push(None);
                } else {
                    let k = self.at_most(k)?;
                    places.push(Some(self.place(&k)?));
                }
            }
        }
        let [a, b, c, d] = places.as_slice() else { return Err(Stop::Failed) };
        let (a, b, c, d) = (self.least(*a, &x.0)?, self.most(*b, &x.0)?, self.least(*c, &y.0)?, self.most(*d, &y.0)?);
        let ends = [(a, c), (a, d), (b, c), (b, d)].map(|(m, n)| m.checked_mul(n)).into_iter().collect::<Option<Vec<_>>>();
        let ends = some(ends)?;
        let both = x.0.times(&y.0, None)?;
        let low = Sum::number(some(ends.iter().min().copied())?).plus(&both, -1, None)?;
        let high = both.plus(&Sum::number(some(ends.iter().max().copied())?), -1, None)?;
        if let (Some(a), Some(b)) = (self.there(Kind::AtMost, &low), self.there(Kind::AtMost, &high)) {
            return Ok(((*a).clone(), (*b).clone()));
        }
        self.tell(&x.0)?;
        self.tell(&y.0)?;
        // Telling a variable may write a fact, and places are counted from the last one.
        self.byte(CORNERS);
        self.sum(&x.0)?;
        self.sum(&y.0)?;
        self.at_all(&places);
        match self.pushed(vec![Said::Is(Kind::AtMost, low), Said::Is(Kind::AtMost, high)])? {
            Got::Block(all) => match all.as_slice() {
                [Got::Fact(a), Got::Fact(b)] => Ok(((**a).clone(), (**b).clone())),
                _ => Err(Stop::Failed),
            },
            _ => Err(Stop::Failed),
        }
    }

    fn division(&mut self, node: &Node) -> Res<Got> {
        let (a, b, positive) = match node {
            Node::Divide(a, b, p) | Node::Sign(a, b, p, ..) | Node::Bound(a, b, p, ..) | Node::Limit(a, b, p, ..) => (a, b, *p),
            Node::Divided(a, b) => {
                let quotient = |by: Lin| What::Sum(vec![(What::Quotient(a.clone(), b.clone()), 1), (What::Lin(by), -1)]);
                let (x, y) = some(a.as_const().zip(b.as_const()))?;
                let k = some(x.checked_div(y))?;
                let up = y > 0;
                let ends = [up, !up].map(|up| self.division(&Node::Bound(a.clone(), b.clone(), PLAIN, up, PLAIN, PLAIN, PLAIN)));
                let [high, low] = ends;
                let x = self.what(&quotient(Lin::constant(k)))?;
                let mut places = Vec::new();
                for (got, sign) in [(high, 1), (low, -1)] {
                    let Got::Fact(k) = got? else { return Err(Stop::Failed) };
                    let k = self.weaker(&k, x.scaled(sign)?)?;
                    places.push(self.place(&k)?);
                }
                let by = self.gather(&[], Some(0))?;
                let by = self.place(&by)?;
                self.byte(CLOSE);
                self.at(by);
                places.iter().for_each(|p| self.at(*p));
                return Ok(Got::Fact(self.known(Said::Is(Kind::Equal, x))?));
            }
            Node::Unique(of, _) => (&of[0], &of[1], PLAIN),
            _ => return Err(Stop::Failed),
        };
        let (a, b) = (self.lin(a)?, self.lin(b)?);
        self.tell(&a)?;
        self.tell(&b)?;
        let (q, r) = (self.def(Def::Quotient(a.clone(), b.clone()))?, self.def(Def::Remainder(a.clone(), b.clone()))?);
        if let Node::Unique(of, facts) = node {
            let [_, _, x, y] = &**of;
            let (x, y) = (self.lin(x)?, self.lin(y)?);
            self.tell(&x)?;
            self.tell(&y)?;
            let room = b.plus(&y, -1, None)?;
            let places = [self.end(facts[0], &x)?, self.end(facts[1], &y)?, self.end(facts[2], &room)?];
            self.byte(UNIQUE);
            for s in [&a, &b] {
                self.sum(s)?;
            }
            self.touch_all(&[&q, &r]);
            for s in [&x, &y] {
                self.sum(s)?;
            }
            self.at_all(&places);
            return self.pushed(vec![Said::Is(Kind::Equal, q.plus(&x, -1, None)?), Said::Is(Kind::Equal, r.plus(&y, -1, None)?)]);
        }
        let literal = b.as_number();
        let (size, turned): (Sum, i128) = match literal {
            Some(d) => (Sum::number(some(d.checked_abs())?), if d < 0 { -1 } else { 1 }),
            None => (b.clone(), 1),
        };
        let mut places = Vec::new();
        if literal.is_none() {
            places.push(self.end(positive, &b)?);
        }
        let (code, said, sign) = match node {
            Node::Divide(..) => {
                let whole = b.times(&q, None)?.plus(&r, 1, None)?;
                let less = size.plus(&Sum::number(1), -1, None)?;
                let said = vec![
                    Said::Is(Kind::Equal, a.plus(&whole, -1, None)?),
                    Said::Is(Kind::AtMost, r.plus(&less, -1, None)?),
                    Said::Is(Kind::AtMost, r.scaled(-1)?.plus(&less, -1, None)?),
                ];
                (DIVIDE, said, None)
            }
            Node::Sign(_, _, _, up, why) => {
                let s: i128 = if *up { 1 } else { -1 };
                let (a, q, r) = (a.scaled(s)?, q.scaled(s.wrapping_mul(turned))?, r.scaled(s)?);
                places.push(self.end(*why, &a)?);
                let said = [r.scaled(-1)?, r.plus(&a, -1, None)?, q.scaled(-1)?, q.plus(&a, -1, None)?];
                (SIGN, said.into_iter().map(|s| Said::Is(Kind::AtMost, s)).collect(), Some(s))
            }
            Node::Bound(_, _, _, up, at, least, most) => {
                let s: i128 = if *up { 1 } else { -1 };
                let (a, q) = (a.scaled(s)?, q.scaled(s.wrapping_mul(turned))?);
                let mut place = self.end(*at, &a)?;
                let mut h = self.most(place, &a)?;
                if h < 0 && *most == PLAIN && size.as_number().is_none() {
                    // How large the divisor can be is not known.
                    (place, h) = (Some(self.not_above(*at, &a)?), 0);
                }
                places.push(place);
                let by = if h >= 0 { self.end(*least, &size)? } else { self.end(*most, &size)? };
                let d = if h >= 0 { self.least(by, &size)? } else { self.most(by, &size)? };
                places.push(by);
                (BOUND, vec![Said::Is(Kind::AtMost, q.plus(&Sum::number(some(h.checked_div(d))?), -1, None)?)], Some(s))
            }
            Node::Limit(_, _, _, up, at) => {
                let s: i128 = if *up { 1 } else { -1 };
                let (a, r) = (a.scaled(s)?, r.scaled(s)?);
                let mut place = self.end(*at, &a)?;
                let mut h = self.most(place, &a)?;
                if h < 0 {
                    (place, h) = (Some(self.not_above(*at, &a)?), 0);
                }
                places.push(place);
                (LIMIT, vec![Said::Is(Kind::AtMost, r.plus(&Sum::number(h), -1, None)?)], Some(s))
            }
            _ => return Err(Stop::Failed),
        };
        self.byte(code);
        self.sum(&a)?;
        self.sum(&b)?;
        self.touch_all(&[&q, &r]);
        let first = usize::from(literal.is_none());
        self.at_all(some(places.get(..first))?);
        if let Some(s) = sign {
            self.byte(u8::from(s < 0));
        }
        self.at_all(some(places.get(first..))?);
        self.pushed(said)
    }

    /// The place of `a <= 0`, for an `a` whose greatest value is below 0, as the fact `at` says if it is no number.
    fn not_above(&mut self, at: Id, a: &Sum) -> Res<usize> {
        let known = if a.as_number().is_some() { PLAIN } else { at };
        let k = self.fact(known)?;
        let k = self.weaker(&k, a.clone())?;
        self.place(&k)
    }

    fn touch_all(&mut self, of: &[&Sum]) {
        for v in of.iter().flat_map(|s| s.vars()) {
            self.touch(v);
        }
    }

    /// The value of a function less its value for the operands that equations give is 0.
    fn same(&mut self, what: &What, eqs: &[Rc<Known>]) -> Res<Known> {
        let nothing = Known { kind: Kind::Equal, sum: None, from: Vec::new() };
        if eqs.iter().any(|e| e.kind != Kind::Equal) {
            return Err(Stop::Failed);
        }
        let mut parts: Vec<(Rc<Known>, i128)> = Vec::new();
        let of = match what {
            What::Lin(_) => return Ok((**some(eqs.first())?).clone()),
            What::Sum(all) => {
                for (what, m) in all {
                    parts.push((Rc::new(self.same(what, eqs)?), *m));
                }
                None
            }
            What::Or(a, b) => {
                parts.extend(eqs.iter().map(|e| (e.clone(), 1)));
                Some((What::and(a, b), -1))
            }
            What::Xor(a, b) => {
                parts.extend(eqs.iter().map(|e| (e.clone(), 1)));
                Some((What::And(a.clone(), b.clone()), -2))
            }
            what => Some((what.clone(), 1)),
        };
        if let Some((what, m)) = of {
            parts.push((Rc::new(self.same_function(&what, eqs)?), m));
        }
        let (mut all, mut sum) = (nothing, Sum::default());
        for (k, m) in parts {
            sum = sum.plus(&self.sum_of(&k)?, m, None)?;
            for (at, n) in &k.from {
                all.from.push((*at, some(n.checked_mul(m))?));
            }
        }
        all.sum = Some(sum);
        Ok(all)
    }

    fn same_function(&mut self, what: &What, eqs: &[Rc<Known>]) -> Res<Known> {
        let nothing = Known { kind: Kind::Equal, sum: None, from: Vec::new() };
        let x = self.what(what)?;
        if x.as_number().is_some() {
            return Ok(nothing);
        }
        let v = some(x.only_var())?;
        let mut d = some(self.defs.get(v))?.clone();
        let of: Vec<&mut Sum> = match &mut d {
            Def::Atom(_) | Def::Flag(_) => return Err(Stop::Failed),
            Def::Wrap(a) | Def::Floor(a, _) | Def::Name(a) => vec![a],
            Def::Quotient(a, b) | Def::Remainder(a, b) | Def::And(a, b) | Def::Shift(_, a, b) | Def::If(_, a, b) => vec![a, b],
        };
        if of.len() > eqs.len() {
            return Err(Stop::Failed);
        }
        for (a, e) in of.into_iter().zip(eqs) {
            *a = a.plus(&self.sum_of(e)?, -1, None)?;
        }
        let y = self.of_def(d.clone())?;
        let sum = x.plus(&y, -1, None)?;
        if sum == Sum::default() {
            return Ok(nothing);
        }
        if let Some(k) = self.there(Kind::Equal, &sum) {
            return Ok((*k).clone());
        }
        let mut places = Vec::new();
        for e in eqs {
            places.push(if self.sum_of(e)? == Sum::default() { None } else { Some(self.place(e)?) });
        }
        self.tell_var(v)?;
        self.byte(SAME);
        self.var(v)?;
        self.at_all(&places);
        self.touching = true;
        self.of_def(d)?;
        Ok((*self.known(Said::Is(Kind::Equal, sum))?).clone())
    }

    /// The variable, or the number for the bits that two numbers both have.
    fn of_def(&mut self, d: Def) -> Res<Sum> {
        match d {
            Def::And(a, b) => self.and(&a, &b),
            d => self.def(d),
        }
    }

    fn on_bits(&mut self, node: &Node) -> Res<Got> {
        let equal = |x: &Sum, y: &Sum| Ok::<_, Stop>(vec![Said::Is(Kind::Equal, x.plus(y, -1, None)?)]);
        Ok(match node {
            Node::Mask(m, b) => {
                let (m, b) = (Sum::number(*m), self.lin(b)?);
                self.tell(&b)?;
                self.byte(MASK);
                self.sum(&m)?;
                self.sum(&b)?;
                self.touching = true;
                let both = self.and(&m, &b)?;
                let m = some(m.as_number())?;
                let mut left = if m < 0 { !m } else { m }.cast_unsigned();
                let (mut taken, mut at) = (Sum::default(), 0u32);
                while left != 0 {
                    let from = left.trailing_zeros();
                    let ones = (left >> from).trailing_ones();
                    left = some((left >> from).checked_shr(ones))?;
                    let i = at.wrapping_add(from);
                    let j = i.wrapping_add(ones);
                    let (low, high) = (self.floor(&b, i)?, self.floor(&b, j)?);
                    taken = taken.plus(&low, some(1i128.checked_shl(i))?, None)?.plus(
                        &high,
                        some(1i128.checked_shl(j))?.wrapping_neg(),
                        None,
                    )?;
                    at = j;
                }
                let is = if m < 0 { b.plus(&taken, -1, None)? } else { taken };
                self.pushed(equal(&both, &is)?)?
            }
            Node::Masks(m, k, x) => {
                let x = self.lin(x)?;
                let v = self.and(&Sum::number(*k), &x)?;
                let n = some(v.only_var())?;
                self.tell_var(n)?;
                self.byte(MASKS);
                self.signed(*m)?;
                self.var(n)?;
                self.touching = true;
                let once = self.and(&Sum::number(*m & *k), &x)?;
                let twice = self.and(&Sum::number(*m), &v)?;
                self.pushed(equal(&twice, &once)?)?
            }
            Node::Both(a) => {
                let a = self.lin(a)?;
                self.tell(&a)?;
                self.byte(BOTH);
                self.sum(&a)?;
                self.sum(&a)?;
                self.touching = true;
                let both = self.and(&a, &a)?;
                self.pushed(equal(&both, &a)?)?
            }
            Node::Turn(a, b) => {
                let (a, b) = (self.what(a)?, self.what(b)?);
                Got::Fact(self.turn(&a, &b)?)
            }
            Node::Apart(x, y, turned, facts, k) => {
                let (x, y) = (self.lin(x)?, self.lin(y)?);
                self.tell(&x)?;
                self.tell(&y)?;
                let both = self.and(&x, &y)?;
                let divides = self.fact(facts[0])?;
                if divides.kind != Kind::Divides(*k) {
                    return Err(Stop::Failed);
                }
                let divides = self.place(&divides)?;
                let ends = [self.end(facts[1], &y)?, self.end(facts[2], &y)?];
                let turn = if *turned { Some(self.turn(&y, &x)?) } else { None };
                self.byte(APART);
                self.sum(&x)?;
                self.sum(&y)?;
                self.touching = true;
                self.and(&x, &y)?;
                self.touching = false;
                self.at(divides);
                self.at_all(&ends);
                let own = self.known(Said::Is(Kind::Equal, both))?;
                Got::Fact(match turn {
                    Some(t) => self.both(&own, &t)?,
                    None => own,
                })
            }
            Node::Fewer(x, y, turned, positive) => {
                let (x, y) = (self.lin(x)?, self.lin(y)?);
                self.tell(&x)?;
                self.tell(&y)?;
                let least = self.end(*positive, &x)?;
                let turn = if *turned { Some(self.turn(&y, &x)?) } else { None };
                self.byte(FEWER);
                self.sum(&x)?;
                self.sum(&y)?;
                self.touching = true;
                let both = self.and(&x, &y)?;
                self.touching = false;
                self.at_all(&[least]);
                let said = vec![Said::Is(Kind::AtMost, both.scaled(-1)?), Said::Is(Kind::AtMost, both.plus(&x, -1, None)?)];
                let Got::Block(mut all) = self.pushed(said)? else { return Err(Stop::Failed) };
                if let Some(t) = turn {
                    // Of the operands in the other order.
                    for (got, sign) in all.iter_mut().zip([-1i128, 1]) {
                        let Got::Fact(k) = got else { return Err(Stop::Failed) };
                        let mut t = (*t).clone();
                        t.sum = Some(self.sum_of(&t)?.scaled(sign)?);
                        t.from.iter_mut().for_each(|f| f.1 = f.1.wrapping_mul(sign));
                        *got = Got::Fact(self.both(k, &t)?);
                    }
                }
                Got::Block(all)
            }
            Node::Within(a, b, k, facts) => {
                let (a, b) = (self.lin(a)?, self.lin(b)?);
                self.within(WITHIN, &a, &b, *k, facts)?
            }
            Node::Cover(a, b, k, facts) => {
                let (a, b) = (self.lin(a)?, self.lin(b)?);
                self.within(COVER, &a, &b, *k, facts)?
            }
            Node::Chain(a, b, k, facts, cover) => {
                let (a, b) = (self.what(a)?, self.lin(b)?);
                let Got::Block(all) = self.within(if *cover { COVER } else { WITHIN }, &a, &b, *k, facts)? else {
                    return Err(Stop::Failed);
                };
                Got::Block(all.into_iter().rev().take(2).rev().collect())
            }
            Node::Xors(a, b) => {
                let (x, y) = (self.what(a)?, self.what(b)?);
                let sum = x.plus(&y, -1, None)?;
                if sum == Sum::default() {
                    return Ok(Got::Fact(self.fact(PLAIN)?));
                }
                self.tell_parts(a)?;
                self.tell_parts(b)?;
                self.byte(XORS);
                self.tree(a)?;
                self.tree(b)?;
                self.pushed(vec![Said::Is(Kind::Equal, sum)])?
            }
            Node::Shifted(t, a, c, facts) => {
                let TermNode::Op(op, _, count) = some(self.trace.terms.get(usize::try_from(*t).unwrap_or(0)))? else {
                    return Err(Stop::Failed);
                };
                let form = self.lin(a)?;
                let by = Sum::number(i128::from(*c));
                let is = self.exact(*op, &form, &by)?;
                let value = self.what(&What::Inner(*t))?;
                let eqs = [self.fact(facts[0])?, self.fact(facts[1])?];
                if self.value(*count)?.as_number().is_some() {
                    // The reader knows the count too.
                    let sum = value.plus(&is, -1, None)?;
                    let same = sum == Sum::default();
                    let mut all = Known { kind: Kind::Equal, sum: Some(sum), from: Vec::new() };
                    if same {
                        return Ok(Got::Fact(Rc::new(all)));
                    }
                    if *op == Op::Shl || *c == 0 {
                        let by = some(1i128.checked_shl(*c))?;
                        for (at, m) in &eqs[0].from {
                            all.from.push((*at, some(m.checked_mul(by))?));
                        }
                        return Ok(Got::Fact(Rc::new(all)));
                    }
                    let half = self.bits.wrapping_sub(1);
                    let sign = some(1i128.checked_shl(self.bits.wrapping_sub(*c)))?.wrapping_neg();
                    let TermNode::Op(_, first, _) = some(self.trace.terms.get(usize::try_from(*t).unwrap_or(0)))? else {
                        return Err(Stop::Failed);
                    };
                    let floors = if *op == Op::ShrU { vec![(*c, 1), (half, sign)] } else { vec![(*c, 1)] };
                    for (c, m) in floors {
                        let one = self.same_function(&What::Floor(Box::new(What::Value(*first)), c), &eqs[..1])?;
                        for (at, n) in one.from {
                            all.from.push((at, some(n.checked_mul(m))?));
                        }
                    }
                    return Ok(Got::Fact(Rc::new(all)));
                }
                let same = self.same_function(&What::Inner(*t), &eqs)?;
                // A shift of the form by the number, which the equations made it.
                let number = self.value(*count)?.plus(&self.sum_of(&eqs[1])?, -1, None)?;
                let shift = self.def(Def::Shift(*op, form.clone(), number))?;
                let n = some(shift.only_var())?;
                let ends = if *op == Op::ShrU { vec![self.end(facts[2], &form)?, self.end(facts[3], &form)?] } else { vec![] };
                self.tell_var(n)?;
                self.byte(SHIFTED);
                self.var(n)?;
                self.at_all(&ends);
                self.touching = true;
                self.exact(*op, &form, &by)?;
                let own = self.known(Said::Is(Kind::Equal, shift.plus(&is, -1, None)?))?;
                Got::Fact(self.both(&own, &same)?)
            }
            Node::ShiftedLess(op, a, k, facts) => {
                let (a, k) = (self.lin(a)?, self.lin(k)?);
                let v = self.def(Def::Shift(*op, a.clone(), k))?;
                let n = some(v.only_var())?;
                let ends = [self.end(facts[0], &a)?, self.end(facts[1], &a)?];
                self.tell_var(n)?;
                self.byte(MOVED);
                self.var(n)?;
                self.at_all(&ends);
                self.pushed(vec![Said::Is(Kind::AtMost, v.scaled(-1)?), Said::Is(Kind::AtMost, v.plus(&a, -1, None)?)])?
            }
            _ => return Err(Stop::Failed),
        })
    }

    /// The sum of a fact and an equation.
    fn both(&self, k: &Known, e: &Known) -> Res<Rc<Known>> {
        let mut from = k.from.clone();
        from.extend(e.from.iter().copied());
        Ok(Rc::new(Known { kind: k.kind, sum: Some(self.sum_of(k)?.plus(&self.sum_of(e)?, 1, None)?), from }))
    }

    /// `(a & b) - (b & a) = 0`.
    fn turn(&mut self, a: &Sum, b: &Sum) -> Res<Rc<Known>> {
        let sum = self.and(a, b)?;
        let sum = sum.plus(&self.and(b, a)?, -1, None)?;
        if sum == Sum::default() {
            return self.fact(PLAIN);
        }
        if let Some(k) = self.there(Kind::Equal, &sum) {
            return Ok(k);
        }
        self.tell(a)?;
        self.tell(b)?;
        self.byte(TURN);
        self.sum(a)?;
        self.sum(b)?;
        self.touching = true;
        self.and(a, b)?;
        self.and(b, a)?;
        self.known(Said::Is(Kind::Equal, sum))
    }

    fn within(&mut self, code: u8, a: &Sum, b: &Sum, k: u32, facts: &[Id; 4]) -> Res<Got> {
        self.tell(a)?;
        self.tell(b)?;
        let ends = [self.end(facts[0], a)?, self.end(facts[1], a)?, self.end(facts[2], b)?, self.end(facts[3], b)?];
        self.byte(code);
        self.sum(a)?;
        self.sum(b)?;
        self.touching = true;
        let both = self.and(a, b)?;
        self.touching = false;
        self.small(k);
        self.at_all(&ends);
        let sum = a.plus(b, 1, None)?;
        let (either, one) = (sum.plus(&both, -1, None)?, sum.plus(&both, -2, None)?);
        let whole = some(1i128.checked_shl(k))?;
        let (each, low) = if code == WITHIN { (vec![both, either, one], whole.wrapping_neg()) } else { (vec![either, one], 0) };
        let mut said = Vec::new();
        for s in each {
            said.push(Said::Is(Kind::AtMost, Sum::number(low).plus(&s, -1, None)?));
            said.push(Said::Is(Kind::AtMost, s.plus(&Sum::number(whole.wrapping_sub(1)), -1, None)?));
        }
        // Not as one piece when some of it is about numbers: they are all there.
        self.touching = false;
        let mut out = Vec::new();
        self.push(Said::All(said), &mut out)?;
        Ok(Got::Block(out))
    }

    fn tell_parts(&mut self, w: &What) -> Res<()> {
        if let What::Xor(a, b) = w {
            self.tell_parts(a)?;
            return self.tell_parts(b);
        }
        let p = self.what(w)?;
        self.tell(&p)
    }

    /// A chain of exclusive ors.
    fn tree(&mut self, w: &What) -> Res<()> {
        if let What::Xor(a, b) = w {
            self.byte(1);
            self.tree(a)?;
            self.tree(b)?;
            let (a, b) = (self.what(a)?, self.what(b)?);
            self.touching = true;
            self.and(&a, &b)?;
            self.touching = false;
            return Ok(());
        }
        self.byte(0);
        let p = self.what(w)?;
        self.sum(&p)
    }

    // ----- numbers -----

    fn value(&mut self, t: Tid) -> Res<Sum> {
        let at = usize::try_from(t).unwrap_or(0);
        if let Some(Some(s)) = self.terms.get(at) {
            return Ok(s.clone());
        }
        let s = match some(self.trace.terms.get(at))?.clone() {
            TermNode::Const(c) => Sum::number(self.wrapped(c)),
            TermNode::Atom(a) => self.def(Def::Atom(a))?,
            TermNode::Flag(a) => self.def(Def::Flag(a))?,
            TermNode::Op(..) => {
                let exact = self.whole(t)?;
                self.def(Def::Wrap(exact))?
            }
            TermNode::If(c, a, b) => {
                let (a, b) = (self.value(a)?, self.value(b)?);
                self.def(Def::If(c, a, b))?
            }
        };
        if let Some(own) = self.terms.get_mut(at) {
            *own = Some(s.clone());
        }
        Ok(s)
    }

    fn wrapped(&self, x: i64) -> i128 {
        let unused = 64u32.saturating_sub(self.bits);
        i128::from(x.wrapping_shl(unused).wrapping_shr(unused))
    }

    /// The variable that the value of a term is.
    fn variable(&mut self, t: Tid) -> Res<usize> {
        some(self.value(t)?.only_var())
    }

    /// What the operation of a term gives over the whole numbers.
    fn whole(&mut self, t: Tid) -> Res<Sum> {
        let TermNode::Op(op, a, b) = some(self.trace.terms.get(usize::try_from(t).unwrap_or(0)))? else { return Err(Stop::Failed) };
        let (a, b) = (self.value(*a)?, self.value(*b)?);
        self.exact(*op, &a, &b)
    }

    fn exact(&mut self, op: Op, a: &Sum, b: &Sum) -> Res<Sum> {
        match op {
            Op::Add => a.plus(b, 1, None),
            Op::Sub => a.plus(b, -1, None),
            Op::Mul => a.times(b, None),
            Op::Div => self.def(Def::Quotient(a.clone(), b.clone())),
            Op::Rem => self.def(Def::Remainder(a.clone(), b.clone())),
            Op::And => self.and(a, b),
            Op::Or | Op::Xor => {
                let both = self.and(a, b)?;
                a.plus(b, 1, None)?.plus(&both, if op == Op::Or { -1 } else { -2 }, None)
            }
            Op::Shl | Op::ShrU | Op::ShrS => {
                let Some(k) = b.as_number() else { return self.def(Def::Shift(op, a.clone(), b.clone())) };
                let c = some(k.checked_rem_euclid(i128::from(self.bits)).and_then(|c| u32::try_from(c).ok()))?;
                match op {
                    Op::Shl => a.scaled(some(1i128.checked_shl(c))?),
                    Op::ShrU if c > 0 => {
                        let sign = self.floor(a, self.bits.wrapping_sub(1))?;
                        self.floor(a, c)?.plus(&sign, some(1i128.checked_shl(self.bits.wrapping_sub(c)))?.wrapping_neg(), None)
                    }
                    _ => self.floor(a, c),
                }
            }
        }
    }

    fn floor(&mut self, p: &Sum, c: u32) -> Res<Sum> {
        if c == 0 {
            return Ok(p.clone());
        }
        self.def(Def::Floor(p.clone(), c))
    }

    fn and(&mut self, a: &Sum, b: &Sum) -> Res<Sum> {
        match (a.as_number(), b.as_number()) {
            (Some(x), Some(y)) => Ok(Sum::number(x & y)),
            _ => self.def(Def::And(a.clone(), b.clone())),
        }
    }

    fn lin(&mut self, l: &Lin) -> Res<Sum> {
        let mut all = Sum::number(l.k);
        for (v, a) in &l.terms {
            let v = self.of_solver(*v)?;
            all = all.plus(&v, *a, None)?;
        }
        Ok(all)
    }

    /// What a variable of the solver is.
    fn of_solver(&mut self, v: usize) -> Res<Sum> {
        let trace = self.trace;
        if self.touching {
            return self.what(some(trace.vars.get(v))?);
        }
        if let Some(Some(s)) = self.vars.get(v) {
            return Ok(s.clone());
        }
        let s = self.what(some(trace.vars.get(v))?)?;
        if let Some(own) = self.vars.get_mut(v) {
            *own = Some(s.clone());
        }
        Ok(s)
    }

    fn factor(&mut self, f: &Factor) -> Res<Sum> {
        match f {
            Factor::Lin(l) => self.lin(l),
            Factor::Value(t) => self.value(*t),
            Factor::Poly(p) => self.poly(p),
            Factor::Replaced(old, v, by) => {
                // v^n - by^n = (v - by) (v^(n - 1) + v^(n - 2) by + .. + by^(n - 1))
                let modulo = Some(self.bits);
                let (var, by) = (self.of_solver(*v)?, self.poly(by)?);
                let mut all = Sum::default();
                for (vars, c) in &old.terms {
                    let n = vars.iter().filter(|w| *w == v).count();
                    let mut rest = Sum::number(i128::from(*c));
                    for w in vars.iter().filter(|w| *w != v) {
                        rest = rest.times(&self.of_solver(*w)?, modulo)?;
                    }
                    for i in 0..n {
                        let mut term = rest.clone();
                        for j in 0..n.saturating_sub(1) {
                            term = term.times(if j < i { &by } else { &var }, modulo)?;
                        }
                        all = all.plus(&term, 1, modulo)?;
                    }
                }
                Ok(all)
            }
        }
    }

    fn poly(&mut self, p: &Poly) -> Res<Sum> {
        let modulo = Some(self.bits);
        let mut all = Sum::default();
        for (vars, c) in &p.terms {
            let mut term = Sum::number(i128::from(*c));
            for v in vars {
                term = term.times(&self.of_solver(*v)?, modulo)?;
            }
            all = all.plus(&term, 1, modulo)?;
        }
        Ok(all)
    }

    fn what(&mut self, w: &What) -> Res<Sum> {
        match w {
            What::Lin(l) => self.lin(l),
            What::Value(t) => self.value(*t),
            What::Inner(t) => match some(self.trace.terms.get(usize::try_from(*t).unwrap_or(0)))? {
                TermNode::Op(Op::And | Op::Or | Op::Xor, a, b) => {
                    let (a, b) = (self.value(*a)?, self.value(*b)?);
                    self.and(&a, &b)
                }
                TermNode::Op(..) => self.whole(*t),
                _ => self.value(*t),
            },
            What::Product(vs) => {
                let mut all = Sum::number(1);
                for v in vs {
                    all = all.times(&self.of_solver(*v)?, None)?;
                }
                Ok(all)
            }
            What::Floor(x, c) => {
                let x = self.what(x)?;
                self.floor(&x, *c)
            }
            What::Quotient(a, b) => {
                let (a, b) = (self.lin(a)?, self.lin(b)?);
                self.def(Def::Quotient(a, b))
            }
            What::Remainder(a, b) => {
                let (a, b) = (self.lin(a)?, self.lin(b)?);
                self.def(Def::Remainder(a, b))
            }
            What::And(a, b) => {
                let (a, b) = (self.what(a)?, self.what(b)?);
                self.and(&a, &b)
            }
            What::Or(a, b) => {
                let (a, b) = (self.lin(a)?, self.lin(b)?);
                self.exact(Op::Or, &a, &b)
            }
            What::Xor(a, b) => {
                let (a, b) = (self.what(a)?, self.what(b)?);
                self.exact(Op::Xor, &a, &b)
            }
            What::Shift(op, a, b) => {
                let (a, b) = (self.lin(a)?, self.lin(b)?);
                self.def(Def::Shift(*op, a, b))
            }
            What::If(c, a, b) => {
                let (a, b) = (self.lin(a)?, self.lin(b)?);
                self.def(Def::If(c.clone(), a, b))
            }
            What::Sum(all) => {
                let mut sum = Sum::default();
                for (w, m) in all {
                    sum = sum.plus(&self.what(w)?, *m, None)?;
                }
                Ok(sum)
            }
            What::Name(x) => {
                let x = self.what(x)?;
                self.def(Def::Name(x))
            }
        }
    }

    // ----- facts of the problem -----

    fn form(&mut self, f: &Form) -> Res<Said> {
        let mut each = |fs: &[Form]| fs.iter().map(|f| self.form(f)).collect::<Res<Vec<_>>>();
        Ok(match f {
            Form::Lit(f) => self.relation(f)?,
            Form::All(fs) => Said::All(each(fs)?),
            Form::Any(fs) => Said::Any(each(fs)?),
        })
    }

    fn relation(&mut self, f: &Fact) -> Res<Said> {
        let (a, b) = (self.number_of(&f.lhs)?, self.number_of(&f.rhs)?);
        let d = a.plus(&b, -1, None)?;
        let below = |p: &Sum, sign: i128, k: i128| Ok::<_, Stop>(Said::Is(Kind::AtMost, Sum::number(k).plus(p, sign, None)?));
        Ok(match (f.rel, f.holds) {
            (Rel::Eq, true) => Said::Is(Kind::Equal, d),
            (Rel::Eq, false) => Said::Any(vec![below(&d, 1, 1)?, below(&d, -1, 1)?]),
            (Rel::Le, true) => below(&d, 1, 0)?,
            (Rel::Lt, true) => below(&d, 1, 1)?,
            (Rel::Le, false) => below(&d, -1, 1)?,
            (Rel::Lt, false) => below(&d, -1, 0)?,
            (Rel::Fits(op), holds) => {
                let exact = self.exact(op_of(op), &a, &b)?;
                let half = some(1i128.checked_shl(self.bits.wrapping_sub(1)))?;
                let minus = half.wrapping_neg();
                if holds {
                    Said::All(vec![below(&exact, 1, minus.wrapping_add(1))?, below(&exact, -1, minus)?])
                } else {
                    Said::Any(vec![below(&exact, -1, half)?, below(&exact, 1, half.wrapping_add(1))?])
                }
            }
        })
    }

    fn number_of(&mut self, e: &Expr) -> Res<Sum> {
        if let Some((op, a, b)) = Op::of(e) {
            let (a, b) = (self.number_of(a)?, self.number_of(b)?);
            let exact = self.exact(op, &a, &b)?;
            return self.def(Def::Wrap(exact));
        }
        match e {
            Expr::Const(c) => Ok(Sum::number(self.wrapped(*c))),
            Expr::Atom(a) => self.def(Def::Atom(*a)),
            Expr::Flag(a) => self.def(Def::Flag(*a)),
            Expr::If(c, a, b) => {
                let (a, b) = (self.number_of(a)?, self.number_of(b)?);
                self.def(Def::If(Rc::new((**c).clone()), a, b))
            }
            _ => Err(Stop::Failed),
        }
    }
}

fn op_of(e: Exact) -> Op {
    Op::exact(e)
}
