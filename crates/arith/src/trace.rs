//! What the solver writes down while it works, so that a proof can be told afterwards (`write.rs`): for each fact that it uses,
//! the facts that it comes from and with which factors.
//!
//! Each fact is a [`Node`] with a number. A fact in the sense of this module is about whole numbers: a form is at most 0, is 0, or is
//! divided by a power of two; or one of several such things holds. Nothing here decides anything. When a trace is not asked for, each
//! number is [`PLAIN`], and nothing is kept.

use std::cell::Cell;
use std::mem::take;
use std::rc::Rc;

use crate::num::{Lin, Poly};
use crate::{Exact, Expr, Fact};

/// The number of a fact.
pub(crate) type Id = u32;

/// `0 = 0`, which adds nothing to a sum.
pub(crate) const PLAIN: Id = 0;

/// The number of a term.
pub(crate) type Tid = u32;

/// Facts, each with a factor.
pub(crate) type Parts = Vec<(Id, i128)>;

/// Beside something, without a say in whether two of these are the same.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Beside<T>(pub T);

impl<T> PartialEq for Beside<T> {
    fn eq(&self, _: &Beside<T>) -> bool {
        true
    }
}

impl<T> Eq for Beside<T> {}

impl<T> std::hash::Hash for Beside<T> {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

impl<T> PartialOrd for Beside<T> {
    fn partial_cmp(&self, other: &Beside<T>) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<T> Ord for Beside<T> {
    fn cmp(&self, _: &Beside<T>) -> std::cmp::Ordering {
        std::cmp::Ordering::Equal
    }
}

/// The fact that says a constraint or a bound.
pub(crate) type Why = Beside<Id>;

/// A term of the problem.
#[derive(Clone, Debug)]
pub(crate) enum TermNode {
    Const(i64),
    Atom(u32),
    Flag(u32),
    Op(Op, Tid, Tid),
    If(Rc<Fact>, Tid, Tid),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    ShrU,
    ShrS,
}

impl Op {
    /// The operation of a term and its operands.
    pub fn of(e: &Expr) -> Option<(Op, &Expr, &Expr)> {
        Some(match e {
            Expr::Const(_) | Expr::Atom(_) | Expr::Flag(_) | Expr::If(..) => return None,
            Expr::Add(a, b) => (Op::Add, a, b),
            Expr::Sub(a, b) => (Op::Sub, a, b),
            Expr::Mul(a, b) => (Op::Mul, a, b),
            Expr::Div(a, b) => (Op::Div, a, b),
            Expr::Rem(a, b) => (Op::Rem, a, b),
            Expr::And(a, b) => (Op::And, a, b),
            Expr::Or(a, b) => (Op::Or, a, b),
            Expr::Xor(a, b) => (Op::Xor, a, b),
            Expr::Shl(a, b) => (Op::Shl, a, b),
            Expr::ShrU(a, b) => (Op::ShrU, a, b),
            Expr::ShrS(a, b) => (Op::ShrS, a, b),
        })
    }

    pub fn exact(e: Exact) -> Op {
        match e {
            Exact::Add => Op::Add,
            Exact::Sub => Op::Sub,
            Exact::Mul => Op::Mul,
        }
    }
}

/// A whole number that the unknowns determine.
#[derive(Clone, Debug)]
pub(crate) enum What {
    Lin(Lin),
    /// The value of a term.
    Value(Tid),
    /// The function in what the operation of a term gives: a quotient, a remainder, `a & b`, a shift by something, an `if`.
    Inner(Tid),
    /// The product of these variables.
    Product(Vec<usize>),
    /// Divided by `2^c`, rounded down.
    Floor(Box<What>, u32),
    Quotient(Lin, Lin),
    Remainder(Lin, Lin),
    And(Box<What>, Box<What>),
    /// `a | b`.
    Or(Lin, Lin),
    Xor(Box<What>, Box<What>),
    Shift(Op, Lin, Lin),
    If(Rc<Fact>, Lin, Lin),
    Sum(Vec<(What, i128)>),
    /// A variable of its own for this.
    Name(Box<What>),
}

impl What {
    pub fn and(a: &Lin, b: &Lin) -> What {
        What::And(Box::new(What::Lin(a.clone())), Box::new(What::Lin(b.clone())))
    }

    pub fn floor(l: &Lin, c: u32) -> What {
        What::Floor(Box::new(What::Lin(l.clone())), c)
    }
}

/// What a fact is multiplied with.
#[derive(Clone, Debug)]
pub(crate) enum Factor {
    Lin(Lin),
    Value(Tid),
    Poly(Poly),
    /// `(p - q) / (v - by)`, where `q` is `p` with `by` for `v`.
    Replaced(Poly, usize, Poly),
}

/// How the sum of facts is made smaller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Tight {
    /// It is not.
    No,
    /// It is at most 0, and divided by this.
    By(i128),
    /// It is 0, and divided by this.
    Exactly(i128),
}

/// One of several, refuted: which one, the assumption that it holds, and the contradiction.
pub(crate) type Out = (usize, Id, Id);

/// Where a fact comes from. A **block** is several facts, which [`Kept::Piece`] counts.
#[derive(Clone, Debug)]
pub(crate) enum Node {
    Plain,
    /// Block: one of several, for the time being.
    Assume,
    /// Block: the one of several that is left when all others are refuted.
    Left(Id, Vec<Out>),
    /// A contradiction: all of several are refuted.
    Cases(Id, Vec<Out>),
    /// `l <= 0` or `1 - l <= 0`.
    Cut(Lin),
    /// What an `if` is in its two cases.
    Choice(Tid),
    /// A contradiction: a form is 0 in which a number divides all but the constant.
    Odd(Id),
    Times(Id, Factor),
    /// `-p q <= 0` for `p <= 0` and `q <= 0`.
    Product(Id, Id),
    /// The greatest value of a product (`true`), or the least, from the least and the greatest of each factor.
    Corners(Vec<(usize, Id, Id)>, bool),
    /// `x - y = 0` for the value `x` of a function and its value `y` for the operands that these equations give.
    Same(What, Vec<Id>),
    /// What is at most 0 for both arms of an `if`, with the factor 1 (`true`) or -1 for them, is so for the `if`.
    Either(Tid, bool, Parts, Parts),
    /// Block: `2^c floor(x / 2^c) - x <= 0`, and `x - 2^c floor(x / 2^c) - (2^c - 1) <= 0`.
    Floor(What, u32),
    /// `v - x = 0` for the name `v` of `x`.
    Named(What),
    /// Block, for `a` and `b`, with the fact that says `b >= 1` unless `b` is a number: `a - b q - r = 0`, `r - |b| + 1 <= 0`, `-r - |b| + 1 <= 0`.
    Divide(Lin, Lin, Id),
    /// Block, with the fact that says `a >= 0` or (`false`) `a <= 0`: the sign and the size of `r` and `q`.
    Sign(Lin, Lin, Id, bool, Id),
    /// How far `q` goes when `a` is at most (`true`) or at least so much, with facts for the least and the greatest `|b|`.
    Bound(Lin, Lin, Id, bool, Id, Id, Id),
    /// The same for `r`.
    Limit(Lin, Lin, Id, bool, Id),
    /// Block, for `a`, `b`, `x` and `y`: `q - x = 0` and `r - y = 0`, with facts for `x >= 0`, `y >= 0`, `b - y >= 1`.
    Unique(Box<[Lin; 4]>, [Id; 3]),
    /// `m & b` for a number `m`, as a sum of shifted parts of `b`.
    Mask(i128, Lin),
    /// `(m & (k & x)) - ((m & k) & x) = 0`.
    Masks(i128, i128, Lin),
    /// `(a & a) - a = 0`.
    Both(Lin),
    /// `(a & b) = 0` when `2^k` divides `a` and `0 <= b < 2^k`; whether the operands are turned; facts for the three.
    Apart(Lin, Lin, bool, [Id; 3], u32),
    /// Block: `-(a & b) <= 0` and `(a & b) - a <= 0` when `a >= 0`; whether that is about the second operand.
    Fewer(Lin, Lin, bool, Id),
    /// Block: `a & b`, `a | b` and `a ^ b`, each the least and the greatest, when `a` and `b` are in `-2^k .. 2^k`, as these facts say.
    Within(Lin, Lin, u32, [Id; 4]),
    /// Block: `a | b` and `a ^ b`, each the least and the greatest, when both are in `0 .. 2^k`.
    Cover(Lin, Lin, u32, [Id; 4]),
    /// Block: the least and the greatest `a ^ b` for what `a` is, when both are in `-2^k .. 2^k`, or (`true`) in `0 .. 2^k`.
    Chain(What, Lin, u32, [Id; 4], bool),
    /// `x - y = 0` for what a shift `x` gives, and what one of `a` by the number `c` does; with equations for the operands of the term and
    /// facts for the least and the greatest `a`.
    Shifted(Tid, Lin, u32, [Id; 4]),
    /// Block: a shift `x` to the right of `a` in `0 .. 2^(bits - 1)`, as the facts say: `-x <= 0` and `x - a <= 0`.
    ShiftedLess(Op, Lin, Lin, [Id; 2]),
    /// `x - y = 0` for two exclusive ors of the same parts.
    Xors(What, What),
    /// `(a & b) - (b & a) = 0`.
    Turn(What, What),
    /// `q - k = 0` for the quotient `q` of two numbers.
    Divided(Lin, Lin),
    /// Something that no step says yet. A proof with it cannot be told.
    Missing,
}

/// Some of [`Trace::parts`]: facts, each with a factor.
#[derive(Clone, Copy, Debug)]
pub(crate) struct List {
    at: u32,
    n: u32,
}

/// A fact, and its factor if that is below [`LARGE`] and above `-LARGE`, or `LARGE` and the place in [`Trace::large`].
#[derive(Clone, Copy, Debug)]
struct Part(Id, i32);

const LARGE: i32 = 1 << 30;

/// Of a sum: whether it is as it is, or it is at most 0, or 0, and divided by what the part behind the list has as its factor.
#[derive(Clone, Copy, Debug)]
pub(crate) enum How {
    No,
    By,
    Exactly,
}

/// A node as the trace keeps it, in 16 bytes. There are hundreds for each question, and the proof uses one in eight.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Kept {
    Given(u32),
    Piece(Id, u32),
    Range(Tid, bool),
    Wrap(Tid),
    Sum(List, How),
    /// Divided by two to this.
    Divides(u8, List),
    /// The place in [`Trace::whats`], and all three lists in one. It is 0: `2^k` divides it, and it is less than that away from 0.
    Close(u32, u8, List),
    /// One of [`Trace::others`].
    Other(u32),
}

const _: () = assert!(std::mem::size_of::<Kept>() == 16 && std::mem::size_of::<Part>() == 8);

/// The nodes of a trace that is written before anybody asks for it ([`Trace::new`]), and those that a spare one has room for at most.
pub(crate) const FEW_NODES: usize = 1 << 14;

#[derive(Default)]
pub(crate) struct Trace {
    pub on: bool,
    /// The nodes that there may be, none in a spare one and in what [`Trace::taken`] gives, and whether there would have been more. Then nothing is left of it.
    most: usize,
    pub lost: bool,
    pub nodes: Vec<Kept>,
    /// The numbers of the nodes in order, if not all are there.
    ids: Vec<Id>,
    parts: Vec<Part>,
    large: Vec<i128>,
    /// What the nodes `Close` say is 0, and how many of the parts of each are in its three lists.
    whats: Vec<(What, [u32; 3])>,
    others: Vec<Node>,
    pub terms: Vec<TermNode>,
    /// What each variable of the solver is.
    pub vars: Vec<What>,
}

thread_local! {
    /// The memory of the last trace: there is one for each question.
    static SPARE: Cell<Option<Trace>> = const { Cell::new(None) };
}

impl Drop for Trace {
    fn drop(&mut self) {
        if self.most > 0 && self.nodes.capacity() <= FEW_NODES {
            let mut t = Trace {
                on: false,
                most: 0,
                lost: false,
                nodes: take(&mut self.nodes),
                ids: Vec::new(),
                parts: take(&mut self.parts),
                large: take(&mut self.large),
                whats: take(&mut self.whats),
                others: take(&mut self.others),
                terms: take(&mut self.terms),
                vars: take(&mut self.vars),
            };
            t.clear();
            // At the end of a thread there may be no place for it any more.
            let _ = SPARE.try_with(|s| s.set(Some(t)));
        }
    }
}

/// The number of the last one.
fn place<T>(all: &[T]) -> u32 {
    u32::try_from(all.len().saturating_sub(1)).unwrap_or(u32::MAX)
}

/// An exponent of two. One that is too large is none that the reader takes.
fn small(k: u32) -> u8 {
    u8::try_from(k).unwrap_or(u8::MAX)
}

impl Trace {
    /// One with at most so many nodes; without any it is off. To write them all takes several times as long as to solve a long question, and
    /// the memory of all that it did. So one that becomes too large is given up, and written anew if somebody asks.
    pub fn new(most: usize) -> Trace {
        let on = most > 0;
        let mut t = if on { SPARE.take().unwrap_or_default() } else { Trace::default() };
        (t.on, t.most) = (on, most);
        if on {
            t.others.push(Node::Plain);
            t.nodes.push(Kept::Other(0));
            t.terms.push(TermNode::Const(0));
        }
        t
    }

    fn clear(&mut self) {
        self.nodes.clear();
        self.parts.clear();
        self.large.clear();
        self.whats.clear();
        self.others.clear();
        self.terms.clear();
        self.vars.clear();
    }

    /// What the proof of the contradiction `end` uses, which is little of all that is written down. This one keeps its memory for the next
    /// question, and nothing else.
    pub fn taken(&mut self, end: Id) -> Trace {
        let mut out = Trace::default();
        let mut met = vec![false; self.nodes.len()];
        let mut todo = vec![end];
        while let Some(id) = todo.pop() {
            let Some(met) = usize::try_from(id).ok().and_then(|n| met.get_mut(n)) else { continue };
            if !std::mem::replace(met, true) {
                out.ids.push(id);
                if let Some(n) = self.node(id) {
                    crate::write::sources(self, n, &mut |s| todo.push(s));
                }
            }
        }
        out.ids.sort_unstable();
        out.nodes.reserve_exact(out.ids.len());
        for n in 0..out.ids.len() {
            let Some(node) = out.ids.get(n).and_then(|id| self.node(*id)).copied() else { continue };
            let node = match node {
                Kept::Sum(l, how) => Kept::Sum(out.copied(self, l, !matches!(how, How::No)), how),
                Kept::Divides(k, l) => Kept::Divides(k, out.copied(self, l, false)),
                Kept::Close(x, k, l) => {
                    let what = usize::try_from(x).ok().and_then(|x| self.whats.get_mut(x));
                    out.whats.extend(what.map(|w| (std::mem::replace(&mut w.0, What::Value(0)), w.1)));
                    Kept::Close(place(&out.whats), k, out.copied(self, l, false))
                }
                Kept::Other(x) => {
                    let other = usize::try_from(x).ok().and_then(|x| self.others.get_mut(x));
                    out.others.push(other.map_or(Node::Missing, |n| std::mem::replace(n, Node::Missing)));
                    Kept::Other(place(&out.others))
                }
                node => node,
            };
            out.nodes.push(node);
        }
        out.terms.append(&mut self.terms);
        out.vars.append(&mut self.vars);
        out
    }

    /// The same list of `from` here, and the part behind it if `more`.
    fn copied(&mut self, from: &Trace, l: List, more: bool) -> List {
        let at = self.parts.len();
        for p in from.some(List { at: l.at, n: l.n.saturating_add(u32::from(more)) }) {
            self.part((p.0, from.factor(p)));
        }
        List { at: u32::try_from(at).unwrap_or(u32::MAX), n: l.n }
    }

    /// The place of a node.
    pub fn place_of(&self, id: Id) -> Option<usize> {
        if self.ids.is_empty() {
            usize::try_from(id).ok()
        } else {
            self.ids.binary_search(&id).ok()
        }
    }

    pub fn node(&self, id: Id) -> Option<&Kept> {
        self.nodes.get(self.place_of(id)?)
    }

    /// About how many bytes of memory it takes.
    pub fn size(&self) -> usize {
        fn of<T>(all: &Vec<T>) -> usize {
            all.capacity().saturating_mul(std::mem::size_of::<T>())
        }
        let all = [
            of(&self.nodes),
            of(&self.ids),
            of(&self.parts),
            of(&self.large),
            of(&self.whats),
            of(&self.others),
            of(&self.terms),
            of(&self.vars),
        ];
        all.into_iter().fold(0, usize::saturating_add)
    }

    /// What a node `Close` is about, and its three lists.
    pub fn closed(&self, n: u32, all: List) -> Option<(&What, [List; 3])> {
        let (what, counts) = self.whats.get(usize::try_from(n).ok()?)?;
        let mut at = all.at;
        let lists = counts.map(|n| {
            let list = List { at, n };
            at = at.saturating_add(n);
            list
        });
        Some((what, lists))
    }

    /// The rare kinds of nodes. Those that [`Kept`] has itself are [`Node::Plain`] here.
    pub fn other(&self, n: &Kept) -> &Node {
        let Kept::Other(n) = n else { return &Node::Plain };
        usize::try_from(*n).ok().and_then(|n| self.others.get(n)).unwrap_or(&Node::Missing)
    }

    fn some(&self, l: List) -> &[Part] {
        let at = usize::try_from(l.at).unwrap_or(usize::MAX);
        let end = at.saturating_add(usize::try_from(l.n).unwrap_or(0));
        self.parts.get(at..end).unwrap_or(&[])
    }

    fn factor(&self, p: &Part) -> i128 {
        match p.1.checked_sub(LARGE).and_then(|n| usize::try_from(n).ok()) {
            Some(n) => self.large.get(n).copied().unwrap_or(0),
            None => i128::from(p.1),
        }
    }

    pub fn list(&self, l: List) -> Parts {
        self.some(l).iter().map(|p| (p.0, self.factor(p))).collect()
    }

    /// The facts of a list.
    pub fn facts(&self, l: List) -> impl Iterator<Item = Id> + '_ {
        self.some(l).iter().map(|p| p.0)
    }

    /// How the sum of the list is made smaller.
    pub fn made_smaller(&self, l: List, how: How) -> Tight {
        let by = self.some(List { at: l.at.saturating_add(l.n), n: 1 }).first().map_or(0, |p| self.factor(p));
        match how {
            How::No => Tight::No,
            How::By => Tight::By(by),
            How::Exactly => Tight::Exactly(by),
        }
    }

    fn part(&mut self, (id, m): (Id, i128)) {
        let small = i32::try_from(m).ok().filter(|m| (LARGE.wrapping_neg()..LARGE).contains(m));
        let m = small.unwrap_or_else(|| {
            self.large.push(m);
            i32::try_from(place(&self.large)).unwrap_or(LARGE).saturating_add(LARGE)
        });
        self.parts.push(Part(id, m));
    }

    /// Keeps the parts that say something.
    fn keep(&mut self, parts: impl IntoIterator<Item = (Id, i128)>) -> List {
        let at = self.parts.len();
        parts.into_iter().filter(|p| p.0 != PLAIN && p.1 != 0).for_each(|p| self.part(p));
        let n = self.parts.len().saturating_sub(at);
        List { at: u32::try_from(at).unwrap_or(u32::MAX), n: u32::try_from(n).unwrap_or(0) }
    }

    fn push(&mut self, node: Kept) -> Id {
        if self.nodes.len() >= self.most {
            (self.on, self.lost) = (false, true);
            self.clear();
            return PLAIN;
        }
        self.nodes.push(node);
        Id::try_from(self.nodes.len().saturating_sub(1)).unwrap_or(PLAIN)
    }

    pub fn add(&mut self, node: impl FnOnce() -> Node) -> Id {
        if !self.on {
            return PLAIN;
        }
        let node = node();
        self.others.push(node);
        self.push(Kept::Other(place(&self.others)))
    }

    pub fn given(&mut self, n: usize) -> Id {
        if self.on {
            self.push(Kept::Given(u32::try_from(n).unwrap_or(u32::MAX)))
        } else {
            PLAIN
        }
    }

    /// The least (`false`) or the greatest value of a term.
    pub fn range(&mut self, t: Tid, greatest: bool) -> Id {
        if self.on {
            self.push(Kept::Range(t, greatest))
        } else {
            PLAIN
        }
    }

    /// `2^bits` divides the value of a term less what its operation gives over the whole numbers.
    pub fn wrap(&mut self, t: Tid) -> Id {
        if self.on {
            self.push(Kept::Wrap(t))
        } else {
            PLAIN
        }
    }

    /// The sum of facts, as it is.
    pub fn sum<P: IntoIterator<Item = (Id, i128)>>(&mut self, parts: impl FnOnce() -> P) -> Id {
        if !self.on {
            return PLAIN;
        }
        let list = self.keep(parts());
        match self.some(list) {
            [] => PLAIN,
            [Part(id, 1)] => {
                let id = *id;
                self.parts.pop();
                id
            }
            _ => self.push(Kept::Sum(list, How::No)),
        }
    }

    /// The sum of facts, made smaller.
    pub fn tight<P: IntoIterator<Item = (Id, i128)>>(&mut self, tight: Tight, parts: impl FnOnce() -> P) -> Id {
        if !self.on {
            return PLAIN;
        }
        let list = self.keep(parts());
        let how = match tight {
            Tight::No => How::No,
            Tight::By(by) => {
                self.part((PLAIN, by));
                How::By
            }
            Tight::Exactly(by) => {
                self.part((PLAIN, by));
                How::Exactly
            }
        };
        self.push(Kept::Sum(list, how))
    }

    /// The same as something that is at most 0, also when the facts say that something is 0.
    pub fn most<P: IntoIterator<Item = (Id, i128)>>(&mut self, parts: impl FnOnce() -> P) -> Id {
        self.tight(Tight::By(1), parts)
    }

    /// `2^k` divides the sum.
    pub fn divides<P: IntoIterator<Item = (Id, i128)>>(&mut self, k: u32, parts: impl FnOnce() -> P) -> Id {
        if !self.on {
            return PLAIN;
        }
        let list = self.keep(parts());
        if list.n == 0 {
            return PLAIN;
        }
        self.push(Kept::Divides(small(k), list))
    }

    /// `2^k` divides what `why` says that it divides, or 0.
    pub fn divided(&mut self, k: u32, why: Id) -> Id {
        if !self.on {
            return PLAIN;
        }
        let list = self.keep([(why, 1)]);
        self.push(Kept::Divides(small(k), list))
    }

    /// `x = 0`: `2^k` divides it, and it is less than that away from 0, as the two sums say.
    pub fn close(
        &mut self,
        k: u32,
        by: impl IntoIterator<Item = (Id, i128)>,
        high: impl IntoIterator<Item = (Id, i128)>,
        low: impl IntoIterator<Item = (Id, i128)>,
        x: impl FnOnce() -> What,
    ) -> Id {
        if !self.on {
            return PLAIN;
        }
        let lists = [self.keep(by), self.keep(high), self.keep(low)];
        self.whats.push((x(), lists.map(|l| l.n)));
        let n = lists.iter().fold(0, |n: u32, l| n.saturating_add(l.n));
        self.push(Kept::Close(place(&self.whats), small(k), List { at: lists[0].at, n }))
    }

    /// `x = 0`, for two sums that say that it is at most 0 and at least 0.
    pub fn between(
        &mut self,
        high: impl IntoIterator<Item = (Id, i128)>,
        low: impl IntoIterator<Item = (Id, i128)>,
        x: impl FnOnce() -> What,
    ) -> Id {
        self.close(0, [], high, low, x)
    }

    /// A contradiction: one of `d + 1 <= 0` and `1 - d <= 0` holds, as the fact `of` says, and `d` plus `more` is 0, as `zero` says.
    pub fn not_zero(&mut self, of: Id, more: &Parts, zero: Id) -> Id {
        let mut out: Vec<Out> = Vec::new();
        for (i, sign) in [1i128, -1].into_iter().enumerate() {
            let assumed = self.add(|| Node::Assume);
            let piece = self.piece(assumed, 0);
            let more = more.iter().map(|(id, m)| (*id, m.saturating_mul(sign)));
            let why = self.sum(|| [(piece, 1), (zero, sign.saturating_neg())].into_iter().chain(more));
            out.push((i, assumed, why));
        }
        self.add(|| Node::Cases(of, out))
    }

    pub fn piece(&mut self, block: Id, n: u32) -> Id {
        if self.on {
            self.push(Kept::Piece(block, n))
        } else {
            PLAIN
        }
    }

    pub fn term(&mut self, term: impl FnOnce() -> TermNode) -> Tid {
        if !self.on {
            return 0;
        }
        self.terms.push(term());
        Tid::try_from(self.terms.len().saturating_sub(1)).unwrap_or(0)
    }

    /// All of a term.
    pub fn expr(&mut self, e: &Expr) -> Tid {
        let node = match (e, Op::of(e)) {
            (_, Some((op, a, b))) => TermNode::Op(op, self.expr(a), self.expr(b)),
            (Expr::Atom(a), _) => TermNode::Atom(*a),
            (Expr::Flag(a), _) => TermNode::Flag(*a),
            (Expr::Const(c), _) => TermNode::Const(*c),
            (Expr::If(c, a, b), _) => TermNode::If(Rc::new((**c).clone()), self.expr(a), self.expr(b)),
            _ => TermNode::Const(0),
        };
        self.term(|| node)
    }

    pub fn var(&mut self, what: impl FnOnce() -> What) {
        if self.on {
            let what = what();
            self.vars.push(what);
        }
    }
}
