//! Intervals: between which two numbers a value lies, for the divisions by constants, which
//! take fewer instructions when the dividend is not negative or not large.
//!
//! The function is walked along its dominator tree, computing the interval of each value
//! from those of its operands, where the conditions that led to a block narrow what they
//! compare. The intervals of block parameters start with what comes in from outside the
//! loop and grow until nothing changes. One that keeps growing is widened to the next of 0,
//! the ends of 32 bits and those of `i64`: a counter that starts at 0 and is below something wherever it is
//! increased comes out as at least 0. A last look at what then comes in for each parameter takes back what widening gave
//! away without need: `x & 65535` is below 65536 whatever `x` is.
//!
//! What is known of parameters and of the results of calls comes from the whole program
//! ([`calls`]).

pub(crate) mod calls;
pub(crate) mod copies;
mod loops;
pub(crate) mod room;

use crate::mir::{Addr, BinOp, Block, Cc, Cfg, Cond, Edge, Elem, Fun, Inst, Lists, Map, Op, Term, B, V};
use calls::Found;
use loops::Link;

/// All numbers from `lo` to `hi`; never empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Range {
    pub(crate) lo: i64,
    pub(crate) hi: i64,
}

pub(crate) const ALL: Range = Range { lo: i64::MIN, hi: i64::MAX };

/// The changes of a parameter's interval before it is widened.
const PATIENCE: u8 = 3;

/// The most walks over a function, and the most instructions visited in all of them (but
/// four walks are always allowed). After that nothing is known.
const MAX_WALKS: usize = 30;
const MAX_VISITS: usize = 8_000_000;

impl Range {
    fn of(k: i64) -> Range {
        Range { lo: k, hi: k }
    }

    fn up_to(hi: i64) -> Range {
        Range { lo: 0, hi }
    }

    fn nonneg(self) -> bool {
        self.lo >= 0
    }

    fn join(self, o: Range) -> Range {
        Range { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi) }
    }

    /// The part between `lo` and `hi`. If there is none, no execution gets here with such a
    /// value, and any interval is right.
    fn within(self, lo: i64, hi: i64) -> Range {
        let r = Range { lo: self.lo.max(lo), hi: self.hi.min(hi) };
        if r.lo <= r.hi {
            r
        } else {
            self
        }
    }

    /// Results from `lo` to `hi`, before they wrap round.
    fn exact(lo: i128, hi: i128) -> Range {
        match (i64::try_from(lo), i64::try_from(hi)) {
            (Ok(lo), Ok(hi)) => Range { lo, hi },
            _ => ALL,
        }
    }

    /// This one, which `old` has grown to, with the ends that moved taken to the next of 0, the ends of 32 bits and those
    /// of `i64`. A remainder that goes into the next product, as in `h = (h * 31 + x) % m`, settles in 32 bits, and never
    /// without them: with any `h` the product is any number.
    fn widened(self, old: Range) -> Range {
        const LOW: i64 = -(1 << 32);
        const HIGH: i64 = (1 << 32) - 1;
        Range {
            lo: match self.lo {
                lo if lo >= old.lo => lo,
                0.. => 0,
                LOW.. => LOW,
                _ => i64::MIN,
            },
            hi: match self.hi {
                hi if hi <= old.hi => hi,
                ..=HIGH => HIGH,
                _ => i64::MAX,
            },
        }
    }

    /// The largest absolute value.
    fn magnitude(self) -> u64 {
        self.lo.unsigned_abs().max(self.hi.unsigned_abs())
    }
}

pub(crate) fn bin(op: BinOp, a: Range, b: Range) -> Range {
    let (al, ah) = (i128::from(a.lo), i128::from(a.hi));
    let count = (b.lo == b.hi).then_some(b.lo & 63);
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            let (lo, hi) = exactly(op, a, b);
            Range::exact(lo, hi)
        }
        BinOp::And => match (a.nonneg(), b.nonneg()) {
            (true, true) => Range::up_to(a.hi.min(b.hi)),
            (true, false) => Range::up_to(a.hi),
            (false, true) => Range::up_to(b.hi),
            (false, false) => ALL,
        },
        // No bit above the highest of either.
        BinOp::Or | BinOp::Xor if a.nonneg() && b.nonneg() => {
            let hi = a.hi.max(b.hi) as u64;
            Range::up_to(u64::MAX.checked_shr(hi.leading_zeros()).unwrap_or(0) as i64)
        }
        BinOp::Or | BinOp::Xor => ALL,
        BinOp::Shl => count.map_or(ALL, |k| Range::exact(al << k, ah << k)),
        BinOp::ShrU => match count {
            Some(0) => a,
            Some(k) if a.nonneg() => Range { lo: a.lo >> k, hi: a.hi >> k },
            Some(k) => Range::up_to((u64::MAX >> k) as i64),
            None if a.nonneg() => Range::up_to(a.hi),
            None => ALL,
        },
        BinOp::ShrS => match count {
            Some(k) => Range { lo: a.lo >> k, hi: a.hi >> k },
            None => Range { lo: a.lo.min(0), hi: a.hi.max(-1) },
        },
        BinOp::Rotl => ALL,
        BinOp::Rotl32 => Range::up_to(u32::MAX.into()),
    }
}

/// The ends of the results of `Add`, `Sub` or `Mul` without wrapping.
fn exactly(op: BinOp, a: Range, b: Range) -> (i128, i128) {
    let (al, ah, bl, bh) = (i128::from(a.lo), i128::from(a.hi), i128::from(b.lo), i128::from(b.hi));
    match op {
        BinOp::Add => (al + bl, ah + bh),
        BinOp::Sub => (al - bh, ah - bl),
        _ => {
            let p = [al * bl, al * bh, ah * bl, ah * bh];
            (p.into_iter().fold(i128::MAX, i128::min), p.into_iter().fold(i128::MIN, i128::max))
        }
    }
}

/// Whether [`Inst::Fits`] holds for all numbers in these intervals.
pub(crate) fn fits(op: BinOp, a: Range, b: Range) -> bool {
    let (lo, hi) = exactly(op, a, b);
    lo >= i64::MIN.into() && hi <= i64::MAX.into()
}

/// The results of a sum behind the test that it fits.
fn tested(op: BinOp, a: Range, b: Range) -> Range {
    let (lo, hi) = exactly(op, a, b);
    let end = |x: i128| x.clamp(i64::MIN.into(), i64::MAX.into()) as i64;
    Range { lo: end(lo), hi: end(hi) }
}

/// `a % b`: the sign of `a`, no larger than `a` and smaller than `b`.
fn remainder(a: Range, b: Range) -> Range {
    let most = b.magnitude().saturating_sub(1) as i64;
    Range { lo: if a.lo >= 0 { 0 } else { a.lo.max(-most) }, hi: if a.hi <= 0 { 0 } else { a.hi.min(most) } }
}

/// `a / b`, rounded toward 0.
fn quotient(a: Range, b: Range) -> Range {
    if b.lo > 0 {
        let lo = a.lo / if a.lo >= 0 { b.hi } else { b.lo };
        let hi = a.hi / if a.hi >= 0 { b.lo } else { b.hi };
        Range { lo, hi }
    } else if b.lo == b.hi && b.lo != 0 {
        let d = i128::from(b.lo);
        Range::exact(i128::from(a.hi) / d, i128::from(a.lo) / d)
    } else {
        ALL
    }
}

/// What came in for a block parameter so far.
#[derive(Clone, Copy, Default)]
struct Param {
    range: Option<Range>,
    changes: u8,
}

/// The intervals of a function's values, at one place at a time: [`Walk::open`] and
/// [`Walk::close`] go down and up its dominator tree.
pub(crate) struct Walk<'a> {
    f: &'a Fun,
    cfg: &'a Cfg,
    /// The interval of each value whose definition dominates the current place, there.
    now: Vec<Range>,
    /// What narrowing replaced, to be put back on the way up the dominator tree.
    undo: Vec<(V, Range)>,
    params: Vec<Param>,
    /// While the intervals are narrowed: what came in for each parameter, given those in `params`.
    fresh: Option<Vec<Option<Range>>>,
    /// The blocks that something leads to. The others never run.
    reached: Vec<bool>,
    changed: bool,
    dividends: Map<V, Range>,
    /// For each function the intervals of its results, `None` if it does not end; empty if nothing
    /// is known.
    results: &'a [Option<Vec<Range>>],
    /// What the last walk came across, if somebody wants to know.
    found: Option<Found>,
    /// The sums that were tested ([`Inst::Fits`]) since the start of the block.
    tested: Vec<(BinOp, Op, Op)>,
    /// Addresses past this do not occur: an access behind which the program goes on had a
    /// smaller one, and not a negative one. 0 if accesses tell nothing.
    memory: i64,
    /// What the counters of loops say about their other parameters, and which of it starts at each counter.
    links: Vec<Link>,
    counters: Map<V, (usize, usize)>,
}

/// Whether `divide` in `mopt.rs` can use the interval of the dividend.
pub(crate) fn wanted(i: &Inst) -> bool {
    matches!(i, Inst::Div { b: Op::I(d), .. } if !matches!(d, -1..=1))
}

/// Numbers that the short form of a division takes, for processors that have one.
const SHORT: Range = Range { lo: 0, hi: u32::MAX as i64 };

/// Whether a division of numbers from `r` by another such number has the short form.
pub(crate) fn short(r: Range) -> bool {
    r.lo >= SHORT.lo && r.hi <= SHORT.hi
}

/// The interval of the dividend of each division by a constant, under the result of the
/// division. A division that is not there may have any dividend. With `variables` the divisions by variables are
/// there, too, with an interval that holds both operands.
///
/// `params` gets the intervals of the parameters of blocks that this follows from.
pub(crate) fn dividends(f: &Fun, cfg: &Cfg, variables: bool, params: &mut Vec<(V, Range)>) -> Map<V, Range> {
    let insts = || cfg.rpo.iter().flat_map(|b| &f.blocks[*b as usize].insts);
    if !insts().any(|i| wanted(i) || variables && matches!(i, Inst::Div { b: Op::V(_), .. })) {
        return Map::default();
    }
    let Some(w) = Walk::new(f, cfg, 0) else { return Map::default() };
    params.extend(w.of_params());
    w.dividends
}

/// The intervals of the parameters of blocks, for the validator, which knows more than the passes of some functions.
pub(crate) fn of_params(f: &Fun) -> Vec<(V, Range)> {
    if f.blocks.iter().all(|b| b.params.is_empty()) {
        return Vec::new();
    }
    let cfg = Cfg::new(f);
    let told = (f.given.params(), f.given.of_others());
    Walk::with(f, &cfg, 0, told.0, told.1, false).map_or_else(Vec::new, |w| w.of_params().collect())
}

/// Takes away the tests ([`Inst::Fits`]) that always hold, and the branches that always go one way. Makes comparisons of the other
/// tests if `written`. Returns whether something changed.
pub(crate) fn drop_checks(f: &mut Fun, written: bool) -> bool {
    let tests = |f: &Fun| f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(i, Inst::Fits { .. })));
    if !tests(f) && (written || !f.blocks.iter().any(|b| matches!(b.term, Term::Br { .. }))) {
        return false;
    }
    let mut ways: Vec<(B, bool)> = Vec::new();
    // `Some`: the intervals of the operands of a test that stays.
    type Operands = Option<(Range, Range)>;
    let mut found: Vec<(B, usize, Operands)> = Vec::new();
    let cfg = Cfg::new(f);
    let Some(mut w) = Walk::new(f, &cfg, 0) else { return false };
    let links = loops::find(&mut w);
    if !links.is_empty() {
        let Some(again) = w.with_links(links) else { return false };
        w = again;
    }
    let children = cfg.children(f.blocks.len());
    let mut stack: Vec<(B, Option<usize>)> = vec![(0, None)];
    while let Some((b, left)) = stack.pop() {
        if let Some(mark) = left {
            w.close(mark);
            continue;
        }
        let mark = w.open(b);
        stack.push((b, Some(mark)));
        for (k, i) in f.blocks[b as usize].insts.iter().enumerate() {
            if let Inst::Fits { op, a, b: c, .. } = i {
                let (x, y) = (w.at(*a), w.at(*c));
                if fits(*op, x, y) {
                    found.push((b, k, None));
                } else if written {
                    found.push((b, k, Some((x, y))));
                }
            }
            w.step(i);
        }
        if let Term::Br { cond, .. } = &f.blocks[b as usize].term {
            ways.extend(w.decided(*cond).map(|holds| (b, holds)));
        }
        stack.extend(children[b as usize].iter().map(|c| (*c, None)));
    }
    for (b, holds) in &ways {
        let term = &mut f.blocks[*b as usize].term;
        if let Term::Br { t, f, .. } = term {
            *term = Term::Jmp(if *holds { t } else { f }.clone());
        }
    }
    // From the last one of each block to the first.
    let mut stops = Map::default();
    for (b, k, left) in found.iter().rev() {
        match left {
            None => drop(f.blocks[*b as usize].insts.remove(*k)),
            Some(ranges) => crate::overflow::write_out(f, (*b, *k), *ranges, &mut stops),
        }
    }
    !found.is_empty() || !ways.is_empty()
}

/// Makes ordinary loads of those of lengths, once nobody asks any more between which numbers they lie. `f.lengths` keeps which.
pub(crate) fn plain_lengths(f: &mut Fun) {
    for i in f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        if let Inst::LoadAs { elem: Elem::Length, dst, addr } = *i {
            *i = Inst::Load { wide: true, dst, addr };
            f.lengths.push(dst);
        }
    }
}

impl<'a> Walk<'a> {
    fn of_params(&self) -> impl Iterator<Item = (V, Range)> + '_ {
        (0..).zip(&self.params).filter_map(|(v, p)| Some((v, p.range.filter(|r| *r != ALL)?)))
    }

    /// The intervals of block parameters, or `None` if they take too long to find. With a
    /// `memory` other than 0 every address behind which the program goes on lies below it.
    pub(crate) fn new(f: &'a Fun, cfg: &'a Cfg, memory: i64) -> Option<Walk<'a>> {
        Walk::with(f, cfg, memory, &f.given.params, &f.given.results, false)
    }

    /// The same with these intervals of the parameters and of the results of all functions.
    fn with(f: &'a Fun, cfg: &'a Cfg, memory: i64, given: &[Range], results: &'a [Option<Vec<Range>>], find: bool) -> Option<Walk<'a>> {
        Walk::linking(f, cfg, memory, given, (results, find), Vec::new())
    }

    fn linking(
        f: &'a Fun,
        cfg: &'a Cfg,
        memory: i64,
        given: &[Range],
        (results, find): (&'a [Option<Vec<Range>>], bool),
        links: Vec<Link>,
    ) -> Option<Walk<'a>> {
        let size = cfg.rpo.iter().map(|b| f.blocks[*b as usize].insts.len() + 1).sum::<usize>();
        let n = f.nv as usize;
        let mut w = Walk {
            f,
            cfg,
            now: vec![ALL; n],
            undo: Vec::new(),
            params: vec![Param::default(); n],
            fresh: None,
            reached: vec![false; f.blocks.len()],
            changed: true,
            dividends: Map::default(),
            results,
            found: None,
            tested: Vec::new(),
            memory,
            counters: loops::counters(&links),
            links,
        };
        w.reached[0] = true;
        f.params.iter().zip(given).for_each(|(p, r)| w.now[*p as usize] = *r);
        let children = cfg.children(f.blocks.len());
        for _ in 0..(MAX_VISITS / size).clamp(4, MAX_WALKS) {
            w.over(&children, find);
            if !w.changed {
                if w.params.iter().any(|p| p.changes > PATIENCE) {
                    w.narrowed(&children, find);
                }
                return Some(w);
            }
        }
        None
    }

    /// One walk over the function.
    fn over(&mut self, children: &Lists<B>, find: bool) {
        self.changed = false;
        self.found = find.then(Found::default);
        // (block, next child, length of `undo` before the block)
        let mut stack: Vec<(B, usize, usize)> = vec![(0, 0, 0)];
        while let Some(&(b, child, mark)) = stack.last() {
            // Every way to a child leads through the end of the block.
            let ends = child > 0 || self.block(b);
            match children[b as usize].get(child) {
                Some(&c) if ends => {
                    stack.last_mut().expect("non-empty").1 += 1;
                    stack.push((c, 0, self.undo.len()));
                }
                _ => {
                    self.restore(mark);
                    stack.pop();
                }
            }
        }
    }

    /// Takes for each parameter what comes in when all of them lie in the intervals that were found. They do, in every
    /// execution, so each value that comes in lies in this interval, too. The second walk goes on from there.
    fn narrowed(&mut self, children: &Lists<B>, find: bool) {
        self.fresh = Some(vec![None; self.params.len()]);
        self.over(children, false);
        for (p, r) in self.params.iter_mut().zip(self.fresh.take().unwrap_or_default()) {
            if let (Some(old), Some(r)) = (p.range, r) {
                p.range = Some(old.within(r.lo, r.hi));
            }
        }
        // What this one finds is only read by whoever asked for the walk: it changes no parameter.
        self.fresh = Some(vec![None; self.params.len()]);
        self.over(children, find);
        self.fresh = None;
    }

    /// Goes to the start of block `b`, whose immediate dominator was left last; returns what
    /// [`Walk::close`] needs to go back there.
    pub(crate) fn open(&mut self, b: B) -> usize {
        let mark = self.undo.len();
        self.enter(b);
        mark
    }

    pub(crate) fn close(&mut self, mark: usize) {
        self.restore(mark);
    }

    /// The interval of the address `a`, if it does not wrap round, before instruction `i`.
    pub(crate) fn address(&self, a: &Addr) -> (i128, i128) {
        let (base, index) = (self.at(a.base), self.at(a.index));
        let part = |b: i64, i: i64| i128::from(b) + (i128::from(i) << a.shift) + i128::from(a.disp);
        (part(base.lo, index.lo), part(base.hi, index.hi))
    }

    /// Takes in that an access at `a` was inside the memory: `base + (index << shift) + disp`
    /// is, modulo 2^64, a number from 0 to `memory`.
    fn accessed(&mut self, a: &Addr) {
        if self.memory == 0 {
            return;
        }
        let exact = |lo: i128, hi: i128| Some((i64::try_from(lo).ok()?, i64::try_from(hi).ok()?));
        let (lo, hi) = (-i128::from(a.disp), i128::from(self.memory) - i128::from(a.disp));
        // Where `index << shift` does not wrap, the other terms are equal to what is left of the
        // address if that fits an `i64`, and not only modulo 2^64.
        let (base, index) = (self.at(a.base), self.at(a.index));
        let Some((ilo, ihi)) = exact(i128::from(index.lo) << a.shift, i128::from(index.hi) << a.shift) else { return };
        if let Some((lo, hi)) = exact(lo - i128::from(ihi), hi - i128::from(ilo)) {
            self.narrow(a.base, base.within(lo, hi));
        }
        if let Some((lo, hi)) = exact(lo - i128::from(base.hi), hi - i128::from(base.lo)) {
            // The least multiple of `1 << shift` in there, and the largest.
            let up = (i128::from(lo) + (1 << a.shift) - 1) >> a.shift;
            if up <= i128::from(hi >> a.shift) {
                self.narrow(a.index, index.within(up as i64, hi >> a.shift));
            }
        }
    }

    pub(crate) fn at(&self, op: Op) -> Range {
        match op {
            Op::I(k) => Range::of(k),
            Op::V(v) => self.now[v as usize],
            Op::F(_) => ALL,
        }
    }

    fn restore(&mut self, mark: usize) {
        for (v, r) in self.undo.drain(mark..).rev() {
            self.now[v as usize] = r;
        }
    }

    fn narrow(&mut self, op: Op, r: Range) {
        if let Op::V(v) = op {
            self.undo.push((v, self.now[v as usize]));
            self.now[v as usize] = r;
            self.linked(v);
        }
    }

    /// Whether `c` holds, if the intervals tell.
    fn decided(&self, c: Cond) -> Option<bool> {
        if c.test || c.cc.float() {
            return None;
        }
        let (a, b) = (self.at(c.a), self.at(c.b));
        let less = |a: Range, b: Range| if a.hi < b.lo { Some(true) } else { (a.lo >= b.hi).then_some(false) };
        let not = |x: Option<bool>| x.map(|x| !x);
        // The order without sign is that of numbers that are not negative.
        let known = a.nonneg() && b.nonneg();
        match c.cc {
            Cc::E | Cc::Ne => {
                let apart = a.hi < b.lo || b.hi < a.lo;
                let equal = if apart { Some(false) } else { (a.lo == a.hi && a == b).then_some(true) };
                if c.cc == Cc::E {
                    equal
                } else {
                    not(equal)
                }
            }
            Cc::L => less(a, b),
            Cc::Ge => not(less(a, b)),
            Cc::G => less(b, a),
            Cc::Le => not(less(b, a)),
            Cc::UL if known => less(a, b),
            Cc::UGe if known => not(less(a, b)),
            Cc::UG if known => less(b, a),
            Cc::ULe if known => not(less(b, a)),
            _ => None,
        }
    }

    /// Takes in that `c` holds, or does not.
    fn assume(&mut self, c: Cond, holds: bool) {
        let mut c = if holds { c } else { c.negate() };
        if c.test || c.cc.float() {
            return;
        }
        if matches!(c.cc, Cc::G | Cc::Ge | Cc::UG | Cc::UGe) {
            c = Cond::cmp(c.cc.swap(), c.b, c.a);
        }
        let (a, b) = (self.at(c.a), self.at(c.b));
        let but = |a: Range, b: Range| match b.lo == b.hi {
            true if a.lo == b.lo && a.hi != b.lo => Range { lo: a.lo + 1, ..a },
            true if a.hi == b.lo && a.lo != b.lo => Range { hi: a.hi - 1, ..a },
            _ => a,
        };
        let (x, y) = match c.cc {
            Cc::E => (a.within(b.lo, b.hi), b.within(a.lo, a.hi)),
            Cc::Ne => (but(a, b), but(b, a)),
            // At the ends of `i64` the condition cannot hold.
            Cc::L => (a.within(i64::MIN, b.hi.saturating_sub(1)), b.within(a.lo.saturating_add(1), i64::MAX)),
            // Below a number that is not negative, without sign: not negative either.
            Cc::UL if b.nonneg() => (a.within(0, b.hi - 1), b),
            Cc::ULe if b.nonneg() => (a.within(0, b.hi), b),
            Cc::UL | Cc::ULe => return,
            _ => (a.within(i64::MIN, b.hi), b.within(a.lo, i64::MAX)),
        };
        self.narrow(c.a, x);
        self.narrow(c.b, y);
    }

    /// Takes in that the sum or the difference of `a` and `b` lies in `i64`.
    fn fitted(&mut self, op: BinOp, a: Op, b: Op) {
        let (x, y) = (self.at(a), self.at(b));
        let end = |x: i128| x.clamp(i64::MIN.into(), i64::MAX.into()) as i64;
        let wide = |r: Range| (i128::from(r.lo), i128::from(r.hi));
        let ((xl, xh), (yl, yh), (min, max)) = (wide(x), wide(y), wide(ALL));
        let (x, y) = match op {
            BinOp::Add => (x.within(end(min - yh), end(max - yl)), y.within(end(min - xh), end(max - xl))),
            BinOp::Sub => (x.within(end(min + yl), end(max + yh)), y.within(end(xl - max), end(xh - min))),
            _ => return,
        };
        self.narrow(a, x);
        self.narrow(b, y);
    }

    /// Takes in the outcome of the branch on `c` at the end of block `b`, where `c` may
    /// compare `x + k` instead of `x`.
    fn branched(&mut self, b: B, c: Cond, holds: bool) {
        self.assume(c, holds);
        let sum = |i: &&Inst| matches!(i, Inst::Bin { op: BinOp::Add, dst, b: Op::I(_), .. } if Op::V(*dst) == c.a);
        let f: &'a Fun = self.f;
        if let Some(Inst::Bin { a: x, b: Op::I(k), .. }) = f.blocks[b as usize].insts.iter().rev().find(sum) {
            let sum = self.at(c.a);
            if let (Some(lo), Some(hi)) = (sum.lo.checked_sub(*k), sum.hi.checked_sub(*k)) {
                self.narrow(*x, self.at(*x).within(lo, hi));
            }
        }
    }

    fn value(&mut self, i: &Inst) -> Range {
        match i {
            Inst::Exact { op, a, b, .. } => tested(*op, self.at(*a), self.at(*b)),
            Inst::Bin { op, a, b, .. } if self.tested.contains(&(*op, *a, *b)) => tested(*op, self.at(*a), self.at(*b)),
            Inst::Bin { op, a, b, .. } => bin(*op, self.at(*a), self.at(*b)),
            Inst::Div { rem, a, b, .. } => (if *rem { remainder } else { quotient })(self.at(*a), self.at(*b)),
            Inst::Set { .. } => Range::up_to(1),
            Inst::Select { cond, t, f, .. } => {
                let mut arm = |op: Op, holds: bool| {
                    let mark = self.undo.len();
                    self.assume(*cond, holds);
                    let r = self.at(op);
                    self.restore(mark);
                    r
                };
                arm(*t, true).join(arm(*f, false))
            }
            Inst::Const { val, .. } => Range::of(*val),
            Inst::Copy { src, .. } => self.at(*src),
            Inst::Ctz { zero, .. } => Range::up_to(if *zero { 64 } else { 63 }),
            Inst::Load { wide: false, .. } => Range::up_to(255),
            Inst::LoadAs { elem, .. } => Range { lo: elem.range().0, hi: elem.range().1 },
            Inst::MemSize { .. } => Range::up_to(i64::MAX),
            _ => ALL,
        }
    }

    /// Whether the end of the block is reached.
    fn block(&mut self, b: B) -> bool {
        if !self.reached[b as usize] {
            return false;
        }
        self.enter(b);
        let block: &'a Block = &self.f.blocks[b as usize];
        for i in &block.insts {
            if let Inst::Call { func, args, .. } = i {
                if let Some(mut found) = self.found.take() {
                    found.calls.push((*func, args.iter().map(|a| self.at(*a)).collect()));
                    self.found = Some(found);
                }
                if matches!(self.results.get(*func as usize), Some(None)) {
                    return false;
                }
            }
            self.step(i);
        }
        match &block.term {
            Term::Br { cond, t, f } => {
                for (e, holds) in [(t, true), (f, false)] {
                    let mark = self.undo.len();
                    self.branched(b, *cond, holds);
                    self.pass(e);
                    self.restore(mark);
                }
            }
            Term::Ret(vals) => {
                if let Some(mut found) = self.found.take() {
                    found.returned(vals.iter().map(|v| self.at(*v)));
                    self.found = Some(found);
                }
            }
            t => t.edges().for_each(|e| self.pass(e)),
        }
        true
    }

    /// To the start of block `b`.
    fn enter(&mut self, b: B) {
        self.tested.clear();
        let block: &'a Block = &self.f.blocks[b as usize];
        for p in &block.params {
            self.now[*p as usize] = self.params[*p as usize].range.unwrap_or(ALL);
        }
        if !self.links.is_empty() {
            block.params.iter().for_each(|p| self.linked(*p));
        }
        // The only way here from outside: the immediate dominator. What its branch compares is not computed anew by a way back, which
        // stays below `b`, so at the head of a loop the outcome holds in every round.
        let mut outside = self.cfg.preds[b as usize].iter().filter(|p| !self.cfg.dominates(b, **p));
        if let (Some(&p), None) = (outside.next(), outside.next()) {
            if let Term::Br { cond, t, f } = &self.f.blocks[p as usize].term {
                if t.to != f.to {
                    self.branched(p, *cond, t.to == b);
                }
            }
        }
    }

    /// Past instruction `i`.
    pub(crate) fn step(&mut self, i: &Inst) {
        if let (true, Inst::Div { dst, a, .. }) = (wanted(i), i) {
            self.dividends.insert(*dst, self.at(*a));
        }
        if let Inst::Div { dst, a, b: b @ Op::V(_), .. } = i {
            self.dividends.insert(*dst, self.at(*a).join(self.at(*b)));
        }
        if let Inst::Fits { op, a, b, .. } = i {
            self.tested.push((*op, *a, *b));
            self.fitted(*op, *a, *b);
        }
        if let Inst::Call { func, rets, .. } = i {
            if let Some(Some(ranges)) = self.results.get(*func as usize) {
                rets.iter().zip(ranges).for_each(|(v, r)| self.now[*v as usize] = *r);
            }
        }
        let r = self.value(i);
        if let Some(d) = i.dst() {
            self.now[d as usize] = r;
        }
        if let Some(addr) = i.address() {
            self.accessed(addr);
        }
    }

    /// Adds the arguments on `e` to what the parameters of its target may be.
    fn pass(&mut self, e: &Edge) {
        self.changed |= !std::mem::replace(&mut self.reached[e.to as usize], true);
        for (p, a) in self.f.blocks[e.to as usize].params.iter().zip(&e.args) {
            let r = self.at(*a);
            if let Some(fresh) = &mut self.fresh {
                let x = &mut fresh[*p as usize];
                *x = Some(x.map_or(r, |x| x.join(r)));
                continue;
            }
            let s = &mut self.params[*p as usize];
            let Some(old) = s.range else {
                (s.range, self.changed) = (Some(r), true);
                continue;
            };
            let mut new = old.join(r);
            if new == old {
                continue;
            }
            s.changes = s.changes.saturating_add(1);
            if s.changes > PATIENCE {
                new = new.widened(old);
            }
            (s.range, self.changed) = (Some(new), true);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ENDS: [i64; 15] = [i64::MIN, i64::MIN + 1, -(1 << 32), -65, -3, -2, -1, 0, 1, 2, 3, 64, 1 << 32, i64::MAX - 1, i64::MAX];

    fn ranges() -> impl Iterator<Item = Range> {
        ENDS.iter().flat_map(|lo| ENDS.iter().filter(move |hi| lo <= hi).map(move |hi| Range { lo: *lo, hi: *hi }))
    }

    /// The ends of `r`, numbers next to them, and the other ends inside.
    fn members(r: Range) -> Vec<i64> {
        let near = [r.lo, r.lo.saturating_add(1), r.lo.saturating_add(7), r.hi.saturating_sub(5), r.hi.saturating_sub(1), r.hi];
        near.into_iter().chain(ENDS).filter(|x| (r.lo..=r.hi).contains(x)).collect()
    }

    #[test]
    fn results_lie_in_their_intervals() {
        use BinOp::*;
        for (a, b) in ranges().flat_map(|a| ranges().map(move |b| (a, b))) {
            let ops = [Add, Sub, Mul, And, Or, Xor, Shl, ShrU, ShrS].map(|op| (op, bin(op, a, b)));
            let (rem, quot) = (remainder(a, b), quotient(a, b));
            for (x, y) in members(a).into_iter().flat_map(|x| members(b).into_iter().map(move |y| (x, y))) {
                let inside = |r: Range, v: i64| (r.lo..=r.hi).contains(&v);
                for (op, r) in ops {
                    assert!(inside(r, op.eval(x, y)), "{x} {op:?} {y} = {} from {a:?} and {b:?} is not in {r:?}", op.eval(x, y));
                }
                if y != 0 {
                    assert!(inside(rem, x.wrapping_rem(y)), "{x} % {y} from {a:?} and {b:?} is not in {rem:?}");
                    assert!(inside(quot, x.wrapping_div(y)), "{x} / {y} from {a:?} and {b:?} is not in {quot:?}");
                }
            }
        }
    }

    /// A condition that holds never rules out the values it holds for.
    #[test]
    fn conditions_keep_the_values_they_hold_for() {
        let mut f = Fun::default();
        f.add_block(vec![], vec![], Term::Exit(Op::I(0)));
        let cfg = Cfg::new(&f);
        for (a, b) in ranges().flat_map(|a| ranges().map(move |b| (a, b))) {
            for cc in [Cc::E, Cc::Ne, Cc::L, Cc::Ge, Cc::Le, Cc::G, Cc::UL, Cc::UGe, Cc::ULe, Cc::UG] {
                for holds in [true, false] {
                    let mut w = Walk {
                        f: &f,
                        cfg: &cfg,
                        now: vec![a, b],
                        undo: vec![],
                        params: vec![],
                        fresh: None,
                        reached: vec![],
                        changed: false,
                        dividends: Map::default(),
                        results: &[],
                        found: None,
                        tested: vec![],
                        memory: 0,
                        links: vec![],
                        counters: Map::default(),
                    };
                    w.assume(Cond::cmp(cc, Op::V(0), Op::V(1)), holds);
                    for (x, y) in members(a).into_iter().flat_map(|x| members(b).into_iter().map(move |y| (x, y))) {
                        if cc.eval(x, y) == holds {
                            let ok = (w.now[0].lo..=w.now[0].hi).contains(&x) && (w.now[1].lo..=w.now[1].hi).contains(&y);
                            assert!(ok, "{x} {cc:?} {y} is {holds}: {a:?}, {b:?} became {:?}", w.now);
                        }
                    }
                    w.restore(0);
                    assert_eq!(w.now, [a, b]);
                }
            }
        }
    }

    /// `loop (i = 0, x = 5) { if cond(i) { continue(i + 1, step(x) % 714025) } else { exit } }`
    /// with `n` as the only parameter; the ranges of the dividends of `step(x) % 714025` and,
    /// in the loop, of `i / 10`.
    fn counting_loop(cond: impl Fn(V, V) -> Cond, factor: i64) -> (Range, Range) {
        let mut f = Fun::default();
        let [n, i, x, y, z, next, up, tenth] = [(); 8].map(|()| f.fresh());
        f.params = vec![n];
        let edge = |to: B, args: Vec<Op>| Edge { to, args };
        f.add_block(vec![], vec![], Term::Jmp(edge(1, vec![Op::I(0), Op::I(5)])));
        f.add_block(vec![i, x], vec![], Term::Br { cond: cond(i, n), t: edge(2, vec![]), f: edge(3, vec![]) });
        let body = vec![
            Inst::Bin { op: BinOp::Mul, dst: y, a: Op::V(x), b: Op::I(factor) },
            Inst::Bin { op: BinOp::Add, dst: z, a: Op::V(y), b: Op::I(150889) },
            Inst::Div { rem: true, dst: next, a: Op::V(z), b: Op::I(714025) },
            Inst::Div { rem: false, dst: tenth, a: Op::V(i), b: Op::I(10) },
            Inst::Bin { op: BinOp::Add, dst: up, a: Op::V(i), b: Op::I(1) },
        ];
        f.add_block(vec![], body, Term::Jmp(edge(1, vec![Op::V(up), Op::V(next)])));
        f.add_block(vec![], vec![], Term::Exit(Op::V(x)));
        let found = dividends(&f, &Cfg::new(&f), false, &mut Vec::new());
        assert_eq!(found.len(), 2);
        (found[&next], found[&tenth])
    }

    #[test]
    fn values_carried_around_a_loop() {
        let below = |i, n| Cond::cmp(Cc::L, Op::V(i), Op::V(n));
        let most = 714024 * 1366 + 150889;
        assert_eq!(counting_loop(below, 1366), (Range { lo: 150889, hi: most }, Range { lo: 0, hi: i64::MAX - 1 }));
        // `n > i` is the same, and so is a constant bound but for its size.
        let above = |i, n| Cond::cmp(Cc::G, Op::V(n), Op::V(i));
        assert_eq!(counting_loop(above, 1366).1, Range { lo: 0, hi: i64::MAX - 1 });
        assert_eq!(counting_loop(|i, _| Cond::cmp(Cc::L, Op::V(i), Op::I(100)), 1366).1, Range { lo: 0, hi: 99 });
        // The product may wrap, so nothing is known; nor of a counter that never stops.
        assert_eq!(counting_loop(below, 1 << 60).0, ALL);
        assert_eq!(counting_loop(|i, n| Cond::cmp(Cc::Ne, Op::V(i), Op::V(n)), 1366).1, ALL);
        // A negative factor makes negative remainders.
        assert!(counting_loop(below, -1366).0.lo < 0);
    }

    /// `if n <= most { loop (i = from, sum = 0) { if i < n { let part = x & mask; continue(i + step, sum + part) } else { exit(sum) } } }`:
    /// how many of the tests of the two sums are left.
    fn tests_left(most: Option<i64>, from: i64, step: i64, mask: i64) -> usize {
        tests_left_from(most, from, step, mask, false)
    }

    /// The same; with `also` the loop starts too when `n > most` and `x` is 7.
    fn tests_left_from(most: Option<i64>, from: i64, step: i64, mask: i64, also: bool) -> usize {
        let mut f = Fun::default();
        let [n, x, i, sum, part, next, more] = [(); 7].map(|()| f.fresh());
        f.params = vec![n, x];
        let edge = |to: B, args: Vec<Op>| Edge { to, args };
        let enter = edge(1, vec![Op::I(from), Op::I(0)]);
        f.add_block(
            vec![],
            vec![],
            match most {
                Some(k) => Term::Br { cond: Cond::cmp(Cc::Le, Op::V(n), Op::I(k)), t: enter, f: edge(4, vec![]) },
                None => Term::Jmp(enter),
            },
        );
        f.add_block(vec![i, sum], vec![], Term::Br { cond: Cond::cmp(Cc::L, Op::V(i), Op::V(n)), t: edge(2, vec![]), f: edge(3, vec![]) });
        let tested = |dst: V, a: V, b: Op| {
            [Inst::Fits { op: BinOp::Add, a: Op::V(a), b, text: 64 }, Inst::Bin { op: BinOp::Add, dst, a: Op::V(a), b }]
        };
        let mut body = vec![Inst::Bin { op: BinOp::And, dst: part, a: Op::V(x), b: Op::I(mask) }];
        body.extend(tested(more, sum, Op::V(part)));
        body.extend(tested(next, i, Op::I(step)));
        f.add_block(vec![], body, Term::Jmp(edge(1, vec![Op::V(next), Op::V(more)])));
        f.add_block(vec![], vec![], Term::Exit(Op::V(sum)));
        let other = Term::Br { cond: Cond::cmp(Cc::E, Op::V(x), Op::I(7)), t: edge(1, vec![Op::I(from), Op::I(0)]), f: edge(5, vec![]) };
        f.add_block(vec![], vec![], if also { other } else { Term::Exit(Op::I(0)) });
        f.add_block(vec![], vec![], Term::Exit(Op::I(1)));
        drop_checks(&mut f, false);
        f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i, Inst::Fits { .. })).count()
    }

    /// A loop that a counter ends adds up what cannot be too much: neither sum is tested. Where one of the numbers is too large,
    /// or not known, its test stays.
    #[test]
    fn sums_over_a_counted_loop() {
        assert_eq!(tests_left(Some(1 << 40), 0, 1, 255), 0);
        assert_eq!(tests_left(Some(1 << 40), -(1 << 40), 1, 255), 0);
        // 2^40 rounds add up to 2^40 * (2^23 - 1), which is less than 2^63, and not to twice that.
        assert_eq!(tests_left(Some(1 << 40), 0, 1, (1 << 23) - 1), 0);
        assert_eq!(tests_left(Some(1 << 40), 0, 1, (1 << 24) - 1), 1);
        // A larger step makes fewer rounds.
        assert_eq!(tests_left(Some(1 << 40), 0, 2, (1 << 24) - 1), 0);
        // `i + 1` fits because `i < n`, for every `n`; what is added up to then does not. A part may be negative with the mask -1.
        assert_eq!(tests_left(None, 0, 1, 255), 1);
        assert_eq!(tests_left(None, 0, 2, 0), 1);
        assert_eq!(tests_left(Some(1 << 40), 0, 1, -1), 1);
        // A bound that not every way in has is none.
        assert_eq!(tests_left_from(Some(1 << 40), 0, 1, 255, true), 1);
        // A counter that does not move says nothing about how often the loop runs.
        assert_eq!(tests_left(Some(1 << 40), 0, 0, 255), 1);
        assert_eq!(tests_left(Some(1 << 40), 0, -1, 255), 2);
    }
}
