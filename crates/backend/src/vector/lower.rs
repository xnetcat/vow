//! From a [`Body`] to instructions on whole registers, for one kind of vector.
//!
//! [`plan`] picks for each integer the width of its lanes: the narrowest in which its interval
//! fits, or in which the bits that its uses look at do not depend on more of the operands.
//! The number of turns done at once is what makes the narrowest value fill a register; a
//! wider one takes several registers ("parts"), in the order of the turns.
//!
//! [`lower`] writes the instructions. A value is computed where it is first needed, but a
//! load not behind the next store of the program, and a store not before the test for a second
//! exit.

use super::graph::{children, Access, Body, Chain, Node, Reduce, ReduceOp, Update, N, TRUE};
use super::quotient::{self, How, Limits};
use super::{Isa, Lane, Mem, Out, Reg, Value, Version, Vi, Vop, NO};
use crate::mir::{BinOp, Cc, ConvOp, Elem, FBinOp, FUnOp, Map, Op};
use crate::range::Range;

/// Where an access is: `ptr + disp + stride * turn`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Place {
    pub(super) ptr: u32,
    pub(super) disp: i64,
    pub(super) stride: i64,
}

/// The widths of the lanes of each node, in bytes.
#[derive(Clone)]
pub(super) struct Plan {
    /// In which width it is computed; 0 if nothing needs it.
    w: Vec<u8>,
    uniform: Vec<bool>,
    /// The narrowest width in use.
    least: u8,
    /// Products of 16-bit numbers of which only the sum is needed.
    pairs: Vec<bool>,
}

impl Plan {
    /// Whether no lane has less than 64 bits.
    pub(super) fn whole(&self) -> bool {
        self.least == 8
    }

    /// Whether anything needs node `n`.
    pub(super) fn wanted(&self, n: N) -> bool {
        self.w[n as usize] != 0
    }

    /// Whether it is the same in every turn.
    pub(super) fn same(&self, n: N) -> bool {
        self.uniform[n as usize]
    }
}

/// Whether numbers in `r` fit `w` bytes, and then whether they are signed there.
pub(super) fn fit(r: Range, w: u8) -> Option<bool> {
    let bits = 8 * u32::from(w);
    if w == 8 {
        return Some(true);
    }
    if r.lo >= 0 && r.hi < 1 << bits {
        Some(false)
    } else {
        (r.lo >= -(1 << (bits - 1)) && r.hi < 1 << (bits - 1)).then_some(true)
    }
}

const WIDTHS: [u8; 4] = [1, 2, 4, 8];

/// The narrowest width in which both fit in the same way.
fn common(a: Range, b: Range) -> u8 {
    let both = Range { lo: a.lo.min(b.lo), hi: a.hi.max(b.hi) };
    WIDTHS.into_iter().find(|w| fit(both, *w).is_some()).expect("everything fits 64 bits")
}

fn narrowest(r: Range) -> u8 {
    common(r, r)
}

/// The multiplier `m < 2^bits` and shift for `floor(a * m >> (bits + shift)) == a / d` for
/// `0 <= a <= most`.
fn magic(d: u64, most: u64, bits: u32) -> Option<(u64, u8)> {
    (0..bits).find_map(|s| {
        let all = 1u128 << (bits + s);
        let m = all.div_ceil(u128::from(d));
        // `a * m` is `a * all / d` and at most `most * (m * d - all) / d` more.
        let ok = m < 1 << bits && u128::from(most) * (m * u128::from(d) - all) < all;
        ok.then_some((m as u64, s as u8))
    })
}

/// The operands of `n` if they are binary32 numbers and `n` rounded to binary32 is what the
/// operation gives in binary32. That is so because binary64 has more than twice as many digits,
/// and 2 more: a result between two binary32 numbers is not rounded to their middle first.
/// (A value that is the same in every turn is rounded once, in front of the loop.)
fn fused(b: &Body, uniform: &[bool], n: N) -> Option<(N, Option<N>)> {
    if uniform[n as usize] {
        return None;
    }
    let is = |n: N| b.single[n as usize];
    match b.nodes[n as usize] {
        Node::FBin(FBinOp::Add | FBinOp::Sub | FBinOp::Mul | FBinOp::Div, x, y) if is(x) && is(y) => Some((x, Some(y))),
        Node::FUn(FUnOp::Sqrt, x) if is(x) => Some((x, None)),
        _ => None,
    }
}

pub(super) fn plan(b: &Body) -> Option<Plan> {
    let count = b.nodes.len();
    let mut uniform = vec![false; count];
    for (k, n) in b.nodes.iter().enumerate() {
        uniform[k] = match n {
            Node::Mask(_) | Node::Inv(_) => true,
            Node::Param(_) | Node::Load(_) => false,
            _ => {
                let mut all = true;
                children(n, |c| all &= uniform[c as usize]);
                all
            }
        };
    }
    // The low bytes of each node that are looked at, and whether a condition is needed.
    let mut need = vec![0u8; count];
    let (mut least, mut stored) = (8, 8);
    let mut want = |need: &mut Vec<u8>, n: N, w: u8| {
        need[n as usize] = need[n as usize].max(w);
        if !uniform[n as usize] {
            least = least.min(w);
        }
    };
    // What `n` rounded to binary32 is made of.
    let round = |need: &mut Vec<u8>, want: &mut dyn FnMut(&mut Vec<u8>, N, u8), n: N| {
        if let Some((x, y)) = fused(b, &uniform, n) {
            want(need, x, 4);
            y.into_iter().for_each(|y| want(need, y, 4));
            4
        } else {
            let w = if b.single[n as usize] { 4 } else { 8 };
            want(need, n, w);
            if uniform[n as usize] {
                4
            } else {
                w
            }
        }
    };
    for a in &b.accesses {
        if a.store {
            let w = match a.elem {
                Elem::F32 => round(&mut need, &mut want, a.val),
                e => {
                    want(&mut need, a.val, e.bytes() as u8);
                    e.bytes() as u8
                }
            };
            stored = stored.min(w);
            need[a.when as usize] = 1;
        }
    }
    let mut pairs = vec![false; count];
    need[b.exit as usize] = 1;
    for u in &b.updates {
        if let Update::Reduce(r) = u {
            if let (ReduceOp::Add, Node::Bin(BinOp::Mul, x, y)) = (r.op, b.nodes[r.of as usize]) {
                let short = |n: N| fit(b.range[n as usize], 1).is_some() || fit(b.range[n as usize], 2) == Some(true);
                if short(x) && short(y) && !uniform[r.of as usize] {
                    pairs[r.of as usize] = true;
                    want(&mut need, x, 2);
                    want(&mut need, y, 2);
                    continue;
                }
            }
            let w = match (r.op, r.wrap) {
                (ReduceOp::FMin | ReduceOp::FMax, _) => 8,
                (_, Some(wrap)) => narrowest(b.range[r.of as usize]).min(wrap.bits / 8),
                _ => narrowest(b.range[r.of as usize]),
            };
            want(&mut need, r.of, w);
        }
        if let Update::Chain(c) = u {
            c.links.iter().for_each(|l| want(&mut need, l.of, if c.single { 4 } else { 8 }));
        }
    }
    for (k, u) in b.updates.iter().enumerate() {
        if let Update::Last(n) = u {
            want(&mut need, *n, last_width(b, k as u32, *n)?);
        }
    }
    let mut w = vec![0u8; count];
    for k in (0..count).rev() {
        if need[k] == 0 {
            continue;
        }
        let r = |n: N| b.range[n as usize];
        // The width that is enough for the result.
        let own = need[k].min(narrowest(b.range[k]));
        w[k] = match b.nodes[k] {
            Node::Mask(_) | Node::Inv(_) | Node::Param(_) => own,
            Node::Load(a) => match b.accesses[a as usize].elem {
                Elem::F32 => 8,
                e => e.bytes() as u8,
            },
            Node::Bin(op, x, y) => {
                let at = match op {
                    BinOp::Mul | BinOp::Shl => own.max(2),
                    BinOp::ShrU | BinOp::ShrS => {
                        let full = if op == BinOp::ShrU && r(x).lo < 0 { 8 } else { narrowest(r(x)) };
                        own.max(2).max(full)
                    }
                    // Bits taken out of a wide number stay in its lanes if they are used in such: else they would become narrow and
                    // wide again.
                    BinOp::And if matches!(b.nodes[y as usize], Node::Inv(Op::I(_))) => own.max(need[k].min(narrowest(r(x)))),
                    _ => own,
                };
                // No processor shifts lanes of 16 bits each by its own number.
                let known = op.is_shift() && matches!(b.nodes[y as usize], Node::Inv(Op::I(_)));
                let at = if op.is_shift() && !known { at.max(4) } else { at };
                want(&mut need, x, at);
                if !known {
                    want(&mut need, y, at);
                }
                at
            }
            Node::Div { a, d, .. } => {
                let x = r(a);
                if d < 2 || x.lo < 0 || x.hi > i64::from(u32::MAX) {
                    return None;
                }
                let mut at = own.max(narrowest(x)).max(2);
                if at == 2 && !(d as u64).is_power_of_two() && magic(d as u64, x.hi as u64, 16).is_none() {
                    at = 4;
                }
                want(&mut need, a, at);
                at
            }
            Node::Quot { a, d, .. } => {
                let at = if quotient::how(r(a), r(d)) == How::Long { 8 } else { 4 };
                want(&mut need, a, at);
                want(&mut need, d, at);
                at
            }
            // The width of the lanes of the mask is that of what is compared.
            Node::Cmp(cc, x, y) => {
                let at = match cc.float() {
                    true if b.single[x as usize] && b.single[y as usize] => 4,
                    true => 8,
                    false => common(r(x), r(y)),
                };
                want(&mut need, x, at);
                want(&mut need, y, at);
                at
            }
            Node::Not(x) => {
                need[x as usize] = 1;
                1
            }
            Node::And(x, y) | Node::Or(x, y) => {
                need[x as usize] = 1;
                need[y as usize] = 1;
                1
            }
            Node::Select(m, x, y) => {
                need[m as usize] = 1;
                want(&mut need, x, own);
                want(&mut need, y, own);
                own
            }
            // Lanes of 32 bits are asked for only where `single` says that they are enough.
            Node::FUn(FUnOp::Narrow, x) => {
                let at = round(&mut need, &mut want, x);
                at.min(need[k])
            }
            Node::FBin(_, x, y) => {
                let at = float_width(need[k]);
                want(&mut need, x, at);
                want(&mut need, y, at);
                at
            }
            Node::FUn(_, x) => {
                let at = float_width(need[k]);
                want(&mut need, x, at);
                at
            }
            Node::Conv(ConvOp::FromInt, x) => {
                if fit(r(x), 4) != Some(true) && narrowest(r(x)) > 2 {
                    return None;
                }
                want(&mut need, x, 4);
                float_width(need[k])
            }
            Node::Conv(ConvOp::ToInt, _) => return None,
            Node::Conv(_, x) => {
                want(&mut need, x, 8);
                8
            }
        };
    }
    let least = least.min(stored);
    for (w, n) in w.iter_mut().zip(&b.nodes) {
        if let (Node::Load(a), true) = (*n, *w != 0) {
            if b.accesses[a as usize].elem == Elem::F32 && least <= 4 {
                *w = 4;
            }
        }
    }
    // Masks of masks take the narrower width of the two, for fewer registers.
    for k in 0..count {
        if w[k] != 0 {
            match b.nodes[k] {
                Node::Not(x) => w[k] = w[x as usize],
                Node::And(x, y) | Node::Or(x, y) => {
                    let of = |n: N| if uniform[n as usize] { 8 } else { w[n as usize] };
                    w[k] = of(x).min(of(y));
                }
                _ => {}
            }
        }
    }
    Some(Plan { w, uniform, least, pairs })
}

/// The width for what the last turn made of parameter `k`, which is `n`: the first value has to fit, too.
fn last_width(b: &Body, k: u32, n: N) -> Option<u8> {
    let p = b.nodes.iter().position(|x| *x == Node::Param(k))?;
    Some(common(b.range[p], b.range[n as usize]))
}

/// The width of a float of which `need` bytes are needed.
fn float_width(need: u8) -> u8 {
    if need == 4 {
        4
    } else {
        8
    }
}

/// One reduction while the vector loop runs: the registers it is in, one for each copy of the
/// body.
struct Acc {
    op: ReduceOp,
    /// The width of its lanes.
    w: u8,
    signed: bool,
    regs: Vec<Reg>,
    /// The sums of the upper halves alone, for each copy of the body that adds numbers of 32 bits
    /// as if two of them were one of 64: see [`Lower::add_words`].
    high: Vec<Option<Reg>>,
    /// Added at the end of each turn, because each lane holds this much too little.
    fix: i64,
    near: Option<Near>,
    /// Whether a chain has binary32 in it.
    single: bool,
}

/// Sums in lanes that are narrower than those of the reduction, one for each copy of the body, for some rounds of the loop:
/// adding to them takes one instruction, and making the numbers wide in every round up to four.
#[derive(Clone, Debug)]
pub(super) struct Near {
    /// The width of the lanes.
    w: u8,
    signed: bool,
    regs: Vec<Reg>,
}

/// After fewer rounds than this it does not pay to put sums into wide lanes.
const LEAST_ROUNDS: u64 = 32;

pub(super) struct Lower<'a> {
    pub(super) b: &'a Body,
    pub(super) plan: &'a Plan,
    limits: &'a Limits,
    places: &'a [Place],
    pub(super) isa: Isa,
    /// Turns done by one copy of the body.
    n: u32,
    /// Copies of the body.
    unroll: u32,
    /// The copy being written.
    u: u32,
    /// The values from outside, shared by all versions.
    values: &'a mut Vec<Value>,
    setup: Vec<Vi>,
    body: Vec<Vi>,
    /// Whether instructions go to `setup`.
    pub(super) front: bool,
    /// The registers set in `setup` that the loop does not change.
    still: Vec<bool>,
    /// What was moved to `setup` because it is the same in every round.
    moved: Map<(Vop, Reg, Reg), Reg>,
    regs: Reg,
    consts: Vec<[u64; 4]>,
    const_at: Map<[u64; 4], Reg>,
    splats: Map<(Value, u8), Reg>,
    /// The counter `k` in lanes of a width, at the start of a turn.
    counters: Map<(u32, u8), Reg>,
    carried: Vec<Reg>,
    /// For each parameter that is what the last turn made: the width of the lanes, and the
    /// register whose last lane is from the turn before this copy of the body.
    lasts: Map<u32, (u8, Reg)>,
    parts: Map<(N, u8), Vec<Reg>>,
    /// Integers as floats, for quotients, and quotients without a fraction ([`Lower::quotient`]).
    pub(super) whole: Map<(N, u8), Vec<Reg>>,
    pub(super) cut: Map<(N, N), Vec<Reg>>,
    /// The last store of this copy of the body that is written.
    stored: Option<usize>,
    same: Map<(N, u8), Reg>,
    /// As in [`Version`].
    flush: Vec<Vi>,
    clear: Vec<Vi>,
    rounds: u32,
}

/// Where NEON reads numbers that become wider: a plan by which one copy of the body does the turns of several. It loads whole registers
/// and makes both halves wider, where each of the others would load eight bytes. Also how many copies that leaves.
/// (Sums stay, because they need the copies: one addition would wait for the one before.)
fn whole_loads(b: &Body, plan: &Plan, places: &[Place], isa: Isa, copies: u32) -> Option<(Plan, u32)> {
    if isa != Isa::Neon || b.updates.iter().any(|u| !matches!(u, Update::Step(_))) {
        return None;
    }
    let loads = || b.accesses.iter().zip(places).filter(|(a, _)| !a.store);
    let least = loads().map(|(a, _)| a.elem.bytes()).min()?;
    let times = (i64::from(plan.least) / least).min(copies.into());
    let next = loads().all(|(a, p)| p.stride == a.elem.bytes());
    (times > 1 && next).then(|| (Plan { least: plan.least / times as u8, ..plan.clone() }, copies / times as u32))
}

/// Writes the vector loop for `isa` with the body copied up to `copies` times, or `None` if
/// something in it has no instructions there that pay.
pub(super) fn lower(
    b: &Body,
    plan: &Plan,
    limits: &Limits,
    places: &[Place],
    isa: Isa,
    copies: u32,
    values: &mut Vec<Value>,
) -> Option<Version> {
    let before = values.len();
    let (whole, unroll) = whole_loads(b, plan, places, isa, copies).unzip();
    let (plan, unroll) = (whole.as_ref().unwrap_or(plan), unroll.unwrap_or(copies));
    let n = isa.bytes() / u32::from(plan.least);
    let mut l = Lower {
        b,
        plan,
        limits,
        places,
        isa,
        n,
        unroll,
        u: 0,
        values,
        setup: Vec::new(),
        body: Vec::new(),
        front: false,
        still: Vec::new(),
        moved: Map::default(),
        regs: 0,
        consts: Vec::new(),
        const_at: Map::default(),
        splats: Map::default(),
        counters: Map::default(),
        carried: Vec::new(),
        lasts: Map::default(),
        parts: Map::default(),
        whole: Map::default(),
        cut: Map::default(),
        stored: None,
        same: Map::default(),
        flush: Vec::new(),
        clear: Vec::new(),
        rounds: 0,
    };
    let done = l.write();
    let (setup, body, regs, consts, carried) = (l.setup, l.body, l.regs, l.consts, l.carried);
    let (flush, clear, rounds) = (l.flush, l.clear, l.rounds);
    match done {
        Some(finish) => {
            let mut v = Version { isa, turns: n * unroll, setup, body, finish, flush, clear, rounds, regs, consts, carried };
            match isa {
                Isa::Neon => super::arm::join(&mut v),
                Isa::Words => super::words::join(&mut v),
                _ => {}
            }
            unused(&mut v);
            if isa == Isa::Neon && unroll > 1 {
                super::arm::apart(&mut v);
            }
            Some(v)
        }
        None => {
            values.truncate(before);
            None
        }
    }
}

/// Takes out the instructions whose results nothing reads.
fn unused(v: &mut Version) {
    let mut read = vec![false; v.regs as usize];
    v.carried.iter().for_each(|r| read[*r as usize] = true);
    // From the last to the first: a register that is not carried is set before it is read.
    for code in [&mut v.finish, &mut v.flush, &mut v.body, &mut v.setup] {
        let mut kept: Vec<Vi> = Vec::with_capacity(code.len());
        for i in code.drain(..).rev() {
            if i.dst == NO || read[i.dst as usize] {
                [i.a, i.b, i.c].into_iter().filter(|r| *r != NO).for_each(|r| read[r as usize] = true);
                kept.push(i);
            }
        }
        kept.reverse();
        *code = kept;
    }
}

impl Lower<'_> {
    fn write(&mut self) -> Option<Vec<Vi>> {
        let mut accs: Vec<Acc> = Vec::new();
        let guarded = !self.limits.each.is_empty();
        if guarded && self.unroll > 1 {
            // Nothing of a round may be done before all of it was looked at.
            return None;
        }
        for (k, u) in self.b.updates.iter().enumerate() {
            if let Update::Last(n) = u {
                accs.push(self.last(k as u32, *n, accs.len())?);
            }
            if let Update::Chain(c) = u {
                accs.push(self.chain(c, accs.len()));
            }
            if let Update::Reduce(r) = u {
                // The lanes of one turn each fill whole registers: every lane counts.
                let least = self.plan.least;
                let w = match (r.op, r.wrap) {
                    (ReduceOp::Add, Some(_)) => least.max(4),
                    (ReduceOp::Add, _) => 8,
                    (ReduceOp::FMin | ReduceOp::FMax, _) => 8,
                    _ => self.plan.w[r.of as usize].max(least),
                };
                let range = self.b.range[r.of as usize];
                let signed = fit(range, w).unwrap_or(true);
                // What such a register holds at first is only as good as nothing in the narrow
                // lanes; if no turn is done, it must not be used. A loop with a second way out may end then. Where a number is too
                // large ([`Self::guard`]), the scalar loop still has that turn to do, and whatever it puts to this is in the range of these lanes.
                if w < 8 && self.b.exit != super::graph::FALSE && matches!(r.op, ReduceOp::And | ReduceOp::Min | ReduceOp::Max) {
                    return None;
                }
                self.front = true;
                let start = match r.op {
                    ReduceOp::Add | ReduceOp::Or | ReduceOp::Xor => self.splat(0, 8),
                    ReduceOp::And => self.splat(-1, 8),
                    ReduceOp::Min => self.splat(
                        if w == 8 {
                            i64::MAX
                        } else if signed {
                            (1 << (8 * w - 1)) - 1
                        } else {
                            (1 << (8 * w)) - 1
                        },
                        w,
                    ),
                    ReduceOp::Max => self.splat(
                        if w == 8 {
                            i64::MIN
                        } else if signed {
                            -1 << (8 * w - 1)
                        } else {
                            0
                        },
                        w,
                    ),
                    // Nothing changes if a number is taken twice.
                    ReduceOp::FMin | ReduceOp::FMax => self.op(Vop::SoFar(Lane::W8, accs.len() as u16), NO, NO),
                    ReduceOp::Last | ReduceOp::Chain => return None,
                };
                let near = self.near(r, w).map(|(w, signed, rounds)| {
                    self.rounds = if self.rounds == 0 { rounds } else { self.rounds.min(rounds) };
                    Near { w, signed, regs: (0..self.unroll).map(|_| self.copy(start)).collect() }
                });
                let regs = (0..if near.is_some() { 1 } else { self.unroll }).map(|_| self.copy(start)).collect();
                self.front = false;
                let high = vec![None; self.unroll as usize];
                accs.push(Acc { op: r.op, w, signed, regs, high, fix: 0, near, single: false });
            }
        }
        accs.iter().for_each(|a| self.carried.extend(a.regs.iter().chain(a.near.iter().flat_map(|n| &n.regs))));
        self.carried.iter().for_each(|r| self.still[*r as usize] = false);
        let writes = self.b.accesses.iter().any(|a| a.store);
        for u in 0..self.unroll {
            self.u = u;
            self.parts.clear();
            self.whole.clear();
            self.cut.clear();
            self.stored = None;
            if self.b.exit != super::graph::FALSE {
                self.leave(!writes && accs.is_empty() && !guarded)?;
            }
            self.guard(&self.limits.each)?;
            for k in 0..self.b.accesses.len() {
                if self.b.accesses[k].store {
                    self.store(k)?;
                }
            }
            let mut next = accs.iter_mut();
            let mut ends = Vec::new();
            for (k, up) in self.b.updates.iter().enumerate() {
                match up {
                    Update::Step(_) => {}
                    Update::Reduce(r) => self.reduce(r.of, next.next().expect("one for each"))?,
                    Update::Chain(c) => self.follow(c, next.next().expect("one for each").regs[0])?,
                    Update::Last(n) => {
                        let (acc, k) = (next.next().expect("one for each"), k as u32);
                        ends.push((k, *self.rep(*n, acc.w)?.last()?, acc.regs[0]));
                    }
                }
            }
            // Others may have read what the turn before made until here.
            for (k, last, home) in ends {
                self.lasts.get_mut(&k)?.1 = last;
                if u + 1 == self.unroll {
                    self.into(Vop::Copy, home, last, NO);
                }
            }
        }
        for a in &accs {
            if a.fix != 0 {
                let k = self.splat(a.fix, 8);
                self.into(Vop::Add(Lane::W8), a.regs[0], a.regs[0], k);
            }
        }
        let mut counters: Vec<_> = self.counters.iter().map(|(k, r)| (*k, *r)).collect();
        counters.sort_unstable();
        for ((k, w), r) in counters {
            let Update::Step(s) = self.b.updates[k as usize] else { return None };
            let step = self.splat(s.wrapping_mul(i64::from(self.n * self.unroll)), w);
            self.into(Vop::Add(Lane::of(w)), r, r, step);
        }
        let mut body = std::mem::take(&mut self.body);
        accs.iter().for_each(|a| self.empty(a));
        std::mem::swap(&mut self.body, &mut self.flush);
        std::mem::swap(&mut self.body, &mut body);
        // Behind the loop: the lanes of each reduction together.
        let body = std::mem::take(&mut self.body);
        for (k, a) in accs.iter().enumerate() {
            self.fold(k as u32, a)?;
        }
        Some(std::mem::replace(&mut self.body, body))
    }

    // ----- Instructions -----

    fn fresh(&mut self) -> Reg {
        self.regs += 1;
        self.still.push(self.front);
        self.regs - 1
    }

    /// A register that is set in `setup` for good.
    fn fixed(&mut self) -> Reg {
        let r = self.fresh();
        self.still[r as usize] = true;
        r
    }

    pub(super) fn push(&mut self, i: Vi) -> Reg {
        if self.front {
            self.setup.push(i)
        } else {
            self.body.push(i)
        }
        i.dst
    }

    pub(super) fn op(&mut self, op: Vop, a: Reg, b: Reg) -> Reg {
        if !self.front && [a, b].iter().all(|r| *r == NO || self.still[*r as usize]) {
            // Once is enough.
            if let Some(r) = self.moved.get(&(op, a, b)) {
                return *r;
            }
            let dst = self.fixed();
            self.setup.push(Vi { op, dst, a, b, c: NO, mem: None });
            self.moved.insert((op, a, b), dst);
            return dst;
        }
        let dst = self.fresh();
        self.into(op, dst, a, b)
    }

    fn into(&mut self, op: Vop, dst: Reg, a: Reg, b: Reg) -> Reg {
        self.push(Vi { op, dst, a, b, c: NO, mem: None })
    }

    fn copy(&mut self, a: Reg) -> Reg {
        self.op(Vop::Copy, a, NO)
    }

    fn mem(&mut self, op: Vop, at: Mem) -> Reg {
        let dst = self.fresh();
        self.push(Vi { op, dst, a: NO, b: NO, c: NO, mem: Some(at) })
    }

    /// A register that holds these 32 bytes, or the first 16 of them.
    fn constant(&mut self, k: [u64; 4]) -> Reg {
        if let Some(r) = self.const_at.get(&k) {
            return *r;
        }
        let dst = self.fixed();
        self.consts.push(k);
        self.setup.push(Vi { op: Vop::Const(self.consts.len() as u16 - 1), dst, a: NO, b: NO, c: NO, mem: None });
        self.const_at.insert(k, dst);
        dst
    }

    /// `k` in every lane of `w` bytes.
    pub(super) fn splat(&mut self, k: i64, w: u8) -> Reg {
        self.constant([repeat(k, w); 4])
    }

    fn lanes(&mut self, w: u8, f: impl Fn(u32) -> i64) -> Reg {
        let mut bytes = [0u8; 32];
        for (i, c) in bytes.chunks_mut(w.into()).enumerate() {
            c.copy_from_slice(&f(i as u32).to_le_bytes()[..w as usize]);
        }
        let mut k = [0; 4];
        for (k, b) in k.iter_mut().zip(bytes.as_chunks::<8>().0) {
            *k = u64::from_le_bytes(*b);
        }
        self.constant(k)
    }

    fn value(&mut self, v: Value, w: u8) -> Reg {
        if let Some(r) = self.splats.get(&(v, w)) {
            return *r;
        }
        let at = self.values.iter().position(|x| *x == v).unwrap_or_else(|| {
            self.values.push(v);
            self.values.len() - 1
        });
        let dst = self.fixed();
        self.setup.push(Vi { op: Vop::Splat(Lane::of(w), at as u16), dst, a: NO, b: NO, c: NO, mem: None });
        self.splats.insert((v, w), dst);
        dst
    }

    fn wasm(&self) -> bool {
        self.isa == Isa::Wasm
    }

    pub(super) fn neon(&self) -> bool {
        self.isa == Isa::Neon
    }

    pub(super) fn words(&self) -> bool {
        self.isa == Isa::Words
    }

    pub(super) fn avx(&self) -> bool {
        self.isa == Isa::Avx2
    }

    // ----- Widths -----

    /// Lanes of `w` bytes in a register.
    fn per(&self, w: u8) -> u32 {
        self.isa.bytes() / u32::from(w)
    }

    /// Registers that a value with lanes of `w` bytes takes.
    pub(super) fn count(&self, w: u8) -> usize {
        self.n.div_ceil(self.per(w)) as usize
    }

    /// The low, or the high, half of the lanes of `a`, each twice as wide.
    pub(super) fn widen(&mut self, a: Reg, w: u8, signed: bool, high: bool) -> Reg {
        let l = Lane::of(w);
        match self.isa {
            Isa::Wasm | Isa::Neon | Isa::Words => self.op(Vop::Extend { from: l, signed, high }, a, NO),
            Isa::Avx2 => {
                let half = if high { self.op(Vop::Upper, a, NO) } else { a };
                self.op(Vop::Extend { from: l, signed, high: false }, half, NO)
            }
            Isa::Sse2 => {
                let unpack = if high { Vop::UnpackHigh(l) } else { Vop::UnpackLow(l) };
                if !signed {
                    let zero = self.splat(0, 8);
                    return self.op(unpack, a, zero);
                }
                if w == 4 {
                    let sign = self.op(Vop::ShrS(Lane::W4, 31), a, NO);
                    return self.op(unpack, a, sign);
                }
                let twice = self.op(unpack, a, a);
                self.op(Vop::ShrS(Lane::of(2 * w), 8 * w), twice, NO)
            }
        }
    }

    /// The lanes of `a` and then those of `b` (absent: anything), each half as wide.
    /// `fits`: whether the numbers fit the narrow lanes, and are signed there.
    fn narrow(&mut self, a: Reg, b: Option<Reg>, w: u8, fits: Option<bool>) -> Reg {
        let half = w / 2;
        let one = b.is_none();
        let (mut x, mut y) = (a, b.unwrap_or(a));
        let r = match (w, fits) {
            // The upper halves are left out, whatever is in them.
            _ if self.neon() => self.op(Vop::Even(Lane::of(half)), x, y),
            (8, _) => match self.isa {
                Isa::Wasm => self.op(Vop::EvenWords, x, y),
                _ => self.op(Vop::ShufPs(0x88), x, y),
            },
            (_, Some(true)) => self.op(Vop::PackS(Lane::of(w)), x, y),
            (4, Some(false) | None) if self.isa == Isa::Sse2 => {
                // There is no unsigned form of the instruction before SSE4.1.
                let cut = |s: &mut Self, r: Reg| {
                    let up = s.op(Vop::Shl(Lane::W4, 16), r, NO);
                    s.op(Vop::ShrS(Lane::W4, 16), up, NO)
                };
                x = cut(self, x);
                y = if one { x } else { cut(self, y) };
                self.op(Vop::PackS(Lane::W4), x, y)
            }
            (_, fits) => {
                if fits.is_none() {
                    let m = self.splat((1 << (8 * half)) - 1, w);
                    x = self.op(Vop::And, x, m);
                    y = if one { x } else { self.op(Vop::And, y, m) };
                }
                self.op(Vop::PackU(Lane::of(w)), x, y)
            }
        };
        // AVX2 packs the two halves of the registers apart.
        let full = self.n * u32::from(w) > 16;
        if self.avx() && full {
            self.op(Vop::Permute(0xD8), r, NO)
        } else {
            r
        }
    }

    /// The registers `parts`, whose lanes are `from` bytes wide, with lanes of `to` bytes.
    fn convert(&mut self, mut parts: Vec<Reg>, from: u8, to: u8, fits: impl Fn(u8) -> Option<bool>, mask: bool, uniform: bool) -> Vec<Reg> {
        let mut w = from;
        while w < to {
            let signed = mask || fits(w) == Some(true);
            let next = 2 * w;
            let count = if uniform { 1 } else { self.count(next) };
            let mut out = Vec::with_capacity(count);
            for i in 0..count {
                out.push(self.widen(parts[i / 2], w, signed, i % 2 == 1));
            }
            (parts, w) = (out, next);
        }
        while w > to {
            let half = w / 2;
            let fits = if mask { Some(true) } else { fits(half) };
            parts = parts
                .chunks(2)
                .map(|c| (c[0], c.get(1).copied()))
                .collect::<Vec<_>>()
                .into_iter()
                .map(|(a, b)| self.narrow(a, b, w, fits))
                .collect();
            w = half;
        }
        parts
    }

    /// `parts`, which are node `n` in lanes of `from` bytes, with lanes of `to` bytes.
    fn resize(&mut self, n: N, parts: Vec<Reg>, from: u8, to: u8) -> Vec<Reg> {
        let uniform = self.plan.uniform[n as usize];
        if self.b.single[n as usize] {
            return match (from, to) {
                (4, 8) => self.double(&parts, if uniform { 1 } else { self.count(8) }),
                (8, 4) => self.single(&parts, uniform),
                _ => parts,
            };
        }
        let r = self.b.range[n as usize];
        self.convert(parts, from, to, |w| fit(r, w), is_mask(&self.b.nodes[n as usize]), uniform)
    }

    /// Binary32 numbers as binary64, in `count` registers.
    fn double(&mut self, parts: &[Reg], count: usize) -> Vec<Reg> {
        (0..count)
            .map(|i| {
                let mut r = parts[i / 2];
                if i % 2 == 1 {
                    if self.neon() {
                        return self.op(Vop::FromF32High, r, NO);
                    }
                    r = self.op(if self.avx() { Vop::Upper } else { Vop::Swap }, r, NO);
                }
                self.op(Vop::FromF32, r, NO)
            })
            .collect()
    }

    /// Binary64 numbers rounded to binary32. `uniform`: the one register has equal lanes, and
    /// all of the result shall have them.
    fn single(&mut self, parts: &[Reg], uniform: bool) -> Vec<Reg> {
        if self.neon() {
            let one = |s: &mut Self, c: &[Reg]| {
                let low = s.op(Vop::ToF32, c[0], NO);
                match c.get(1).or(uniform.then_some(&c[0])) {
                    Some(b) => s.op(Vop::ToF32High, low, *b),
                    None => low,
                }
            };
            return parts.chunks(2).map(|c| one(self, c)).collect();
        }
        let halves: Vec<Reg> = parts.iter().map(|v| self.op(Vop::ToF32, *v, NO)).collect();
        let join = |s: &mut Self, a: Reg, b: Reg| if s.avx() { s.op(Vop::Join, a, b) } else { s.op(Vop::UnpackLow(Lane::W8), a, b) };
        halves
            .chunks(2)
            .map(|c| match *c {
                [a, b] => join(self, a, b),
                _ if uniform => join(self, c[0], c[0]),
                _ => c[0],
            })
            .collect()
    }

    /// Node `n` rounded to binary32, in lanes of 4 bytes.
    fn rounded(&mut self, n: N) -> Option<Vec<Reg>> {
        let Some((x, y)) = fused(self.b, &self.plan.uniform, n) else {
            if self.b.single[n as usize] {
                return self.rep(n, 4);
            }
            if self.plan.uniform[n as usize] {
                let r = self.one(n, 8)?;
                let r = self.single(&[r], true)[0];
                return Some(vec![r; if self.front { 1 } else { self.count(4) }]);
            }
            let parts = self.rep(n, 8)?;
            return Some(self.single(&parts, false));
        };
        let xs = self.rep(x, 4)?;
        Some(match (self.b.nodes[n as usize], y) {
            (Node::FBin(op, ..), Some(y)) => {
                let ys = self.rep(y, 4)?;
                xs.into_iter().zip(ys).map(|(x, y)| self.float_bin(op, x, y, Lane::W4)).collect()
            }
            _ => xs.into_iter().map(|x| self.op(Vop::FSqrt(Lane::W4), x, NO)).collect(),
        })
    }

    /// The registers of node `n` with lanes of `w` bytes.
    pub(super) fn rep(&mut self, n: N, w: u8) -> Option<Vec<Reg>> {
        if self.plan.uniform[n as usize] {
            let r = self.one(n, w)?;
            return Some(vec![r; if self.front { 1 } else { self.count(w) }]);
        }
        if let Some(p) = self.parts.get(&(n, w)) {
            return Some(p.clone());
        }
        let own = self.plan.w[n as usize];
        let parts = match self.b.nodes[n as usize] {
            // Loads and counters come in any width.
            // (On ARM64 a register is loaded, and its two halves are made wider.)
            Node::Load(a) if !self.stored.is_some_and(|s| s > a as usize) && (w == own || w > own && !self.neon()) => self.load(a, w)?,
            // The place may have been written since.
            Node::Load(_) => {
                // A narrower one may hold only the low bits.
                let from = WIDTHS.into_iter().find(|w| *w >= own && self.parts.contains_key(&(n, *w)));
                let parts = match from {
                    Some(from) => self.parts[&(n, from)].clone(),
                    None => self.rep(n, own)?,
                };
                self.resize(n, parts, from.unwrap_or(own), w)
            }
            Node::Param(k) => match self.b.updates[k as usize] {
                Update::Last(of) => {
                    let (own, parts) = self.previous(k, of)?;
                    self.resize(n, parts, own, w)
                }
                _ => self.counter(k, w)?,
            },
            _ if own == w => self.compute(n)?,
            _ => {
                let parts = self.rep(n, own)?;
                self.resize(n, parts, own, w)
            }
        };
        self.parts.insert((n, w), parts.clone());
        Some(parts)
    }

    /// The register that has node `n`, which is the same in every turn, in all its lanes.
    fn one(&mut self, n: N, w: u8) -> Option<Reg> {
        if let Some(r) = self.same.get(&(n, w)) {
            return Some(*r);
        }
        let before = std::mem::replace(&mut self.front, true);
        let own = self.plan.w[n as usize].max(1);
        let r = match self.b.nodes[n as usize] {
            Node::Mask(b) => Some(self.splat(-i64::from(b), 8)),
            Node::Inv(Op::I(k)) => Some(self.splat(k, w)),
            Node::Inv(Op::F(k)) if w == 4 => Some(self.splat((f64::from_bits(k) as f32).to_bits().into(), 4)),
            Node::Inv(Op::F(k)) => Some(self.splat(k as i64, 8)),
            Node::Inv(Op::V(v)) if self.b.single[n as usize] && w == 4 => {
                let r = self.value(Value::Inv(v), 8);
                Some(self.resize(n, vec![r], 8, 4)[0])
            }
            Node::Inv(Op::V(v)) => Some(self.value(Value::Inv(v), w)),
            _ if own == w => self.compute(n).map(|p| p[0]),
            _ => self.one(n, own).map(|p| self.resize(n, vec![p], own, w)[0]),
        };
        self.front = before;
        self.same.insert((n, w), r?);
        r
    }

    fn counter(&mut self, k: u32, w: u8) -> Option<Vec<Reg>> {
        let Update::Step(s) = self.b.updates[k as usize] else { return None };
        let l = Lane::of(w);
        let r = match self.counters.get(&(k, w)) {
            Some(r) => *r,
            None => {
                let start = self.value(Value::Start(k), w);
                let steps = self.lanes(w, |i| s.wrapping_mul(i.into()));
                let r = self.fresh();
                self.setup.push(Vi { op: Vop::Add(l), dst: r, a: start, b: steps, c: NO, mem: None });
                self.counters.insert((k, w), r);
                self.carried.push(r);
                r
            }
        };
        let per = self.per(w);
        Some(
            (0..self.count(w) as u32)
                .map(|p| {
                    let turns = self.u * self.n + p * per;
                    // The register changes at the end of the turn only.
                    if turns == 0 {
                        return r;
                    }
                    let ahead = self.splat(s.wrapping_mul(turns.into()), w);
                    self.op(Vop::Add(l), r, ahead)
                })
                .collect(),
        )
    }

    /// What there is of parameter `k` in front of the loop, which is then `n` of the turn before.
    fn last(&mut self, k: u32, n: N, number: usize) -> Option<Acc> {
        if !self.neon() {
            return None;
        }
        // The last lane of a register is the last turn's.
        let w = last_width(self.b, k, n)?.max(self.plan.w[n as usize]).max(self.plan.least);
        let first = self.b.nodes.iter().position(|x| *x == Node::Param(k))?;
        let fits = |r: Range| fit(r, w) == Some(false);
        let signed = !fits(self.b.range[first]) || !fits(self.b.range[n as usize]);
        self.front = true;
        let start = self.op(Vop::SoFar(Lane::of(w), number as u16), NO, NO);
        let start = self.copy(start);
        self.front = false;
        self.lasts.insert(k, (w, start));
        Some(Acc { op: ReduceOp::Last, w, signed, regs: vec![start], high: Vec::new(), fix: 0, near: None, single: false })
    }

    /// Parameter `k`, which is what node `of` was in the turn before, and the width of its lanes.
    fn previous(&mut self, k: u32, of: N) -> Option<(u8, Vec<Reg>)> {
        let (w, mut before) = self.lasts[&k];
        let parts = self.rep(of, w)?;
        let one = |p: Reg| self.op(Vop::Previous(Lane::of(w)), std::mem::replace(&mut before, p), p);
        Some((w, parts.into_iter().map(one).collect()))
    }

    // ----- Floats in their order -----

    /// What there is of a chain in front of the loop: one register, of which only the lowest lane counts.
    fn chain(&mut self, c: &Chain, number: usize) -> Acc {
        self.front = true;
        let mut start = self.op(Vop::SoFar(Lane::W8, number as u16), NO, NO);
        if c.single {
            start = self.op(Vop::ToF32, start, NO);
        }
        let start = self.copy(start);
        self.front = false;
        Acc { op: ReduceOp::Chain, w: 8, signed: true, regs: vec![start], high: Vec::new(), fix: 0, near: None, single: c.single }
    }

    /// The steps of a chain for the turns of this copy of the body, one after the other.
    fn follow(&mut self, c: &Chain, acc: Reg) -> Option<()> {
        let w = if c.single { 4 } else { 8 };
        let l = Lane::of(w);
        let parts = c.links.iter().map(|x| self.rep(x.of, w)).collect::<Option<Vec<_>>>()?;
        for t in 0..self.n {
            for (x, parts) in c.links.iter().zip(&parts) {
                let y = self.lane(parts[(t / self.per(w)) as usize], t % self.per(w), w);
                if matches!(x.op, FBinOp::Min | FBinOp::Max) {
                    let r = self.float_bin(x.op, acc, y, l);
                    self.into(Vop::Copy, acc, r, NO);
                } else {
                    self.into(Vop::First(x.op, l), acc, acc, y);
                }
                if x.round && !c.single {
                    let r = self.op(Vop::ToF32, acc, NO);
                    self.into(Vop::FromF32, acc, r, NO);
                }
            }
        }
        Some(())
    }

    /// A register whose lowest lane is lane `k` of `a`.
    fn lane(&mut self, a: Reg, k: u32, w: u8) -> Reg {
        let half = 16 / u32::from(w);
        let a = if k >= half { self.op(Vop::Upper, a, NO) } else { a };
        match (k % half, w) {
            (0, _) => a,
            (k, _) if k == half / 2 => self.op(Vop::Swap, a, NO),
            (k, _) if self.wasm() || self.neon() => self.op(Vop::ShrBytes(k as u8 * w), a, NO),
            (k, _) => self.op(Vop::Shuf32(0x55 * k as u8), a, NO),
        }
    }

    // ----- Memory -----

    /// Where turn `turn` of this copy of the body finds access `k`.
    fn at(&self, k: usize, turn: u32) -> Option<Mem> {
        let p = self.places[k];
        let disp = p.disp.checked_add(p.stride.checked_mul(i64::from(self.u * self.n + turn))?)?;
        Some(Mem { ptr: p.ptr, disp: i32::try_from(disp).ok().filter(|d| crate::mopt::disp_ok((*d).into()))? })
    }

    fn load(&mut self, a: u32, w: u8) -> Option<Vec<Reg>> {
        let k = a as usize;
        let Access { elem, .. } = self.b.accesses[k];
        let e = elem.bytes() as u8;
        let stride = self.places[k].stride;
        let count = self.count(w);
        let per = self.per(w);
        if stride == i64::from(e) {
            return (0..count as u32)
                .map(|p| {
                    let at = self.at(k, p * per)?;
                    if elem == Elem::F32 && w == 8 {
                        return Some(match self.isa {
                            Isa::Wasm | Isa::Neon => {
                                let half = self.mem(Vop::Load(8), at);
                                self.op(Vop::FromF32, half, NO)
                            }
                            _ => self.mem(Vop::LoadF32, at),
                        });
                    }
                    if e == w {
                        return Some(self.mem(Vop::Load((self.n * u32::from(w)).min(self.isa.bytes()) as u8), at));
                    }
                    // The register takes only some of the bytes a full load would read.
                    let bytes = (per * u32::from(e)) as u8;
                    let signed = elem.range().0 < 0;
                    if self.avx() || self.words() || self.wasm() && w == 2 * e {
                        return Some(self.mem(Vop::LoadExtend { from: Lane::of(e), to: Lane::of(w), signed }, at));
                    }
                    let mut r = self.mem(Vop::Load(bytes), at);
                    let mut from = e;
                    while from < w {
                        r = self.widen(r, from, signed, false);
                        from *= 2;
                    }
                    Some(r)
                })
                .collect();
        }
        // One lane after another, or the lanes of a register in the opposite order.
        let read = if elem == Elem::F32 { 4 } else { e };
        let per = self.per(read);
        let lanes = self.n;
        let mut parts = Vec::new();
        for p in 0..lanes.div_ceil(per) {
            let first = p * per;
            let r = if stride == -i64::from(e) && lanes >= per && !(self.isa == Isa::Sse2 && e == 1) {
                let at = self.at(k, first + per - 1)?;
                let r = self.mem(Vop::Load(self.isa.bytes() as u8), at);
                self.reverse(r, read)
            } else {
                self.gather(k, first, per.min(lanes - first), read)?
            };
            parts.push(r);
        }
        if elem == Elem::F32 {
            return Some(if w == 8 { self.double(&parts, count) } else { parts });
        }
        let (lo, hi) = elem.range();
        Some(self.convert(parts, read, w, |w| fit(Range { lo, hi }, w), false, false))
    }

    /// The lanes of `w` bytes that turns `first ..` read, `count` of them.
    fn gather(&mut self, k: usize, first: u32, count: u32, w: u8) -> Option<Reg> {
        let half = 16 / u32::from(w);
        if self.isa == Isa::Sse2 && !matches!(w, 2 | 8) {
            return None;
        }
        let mut halves = Vec::new();
        for h in 0..count.div_ceil(half) {
            let at = self.at(k, first + h * half)?;
            let mut r = self.mem(Vop::Load(w), at);
            for i in 1..half.min(count - h * half) {
                let at = self.at(k, first + h * half + i)?;
                let dst = self.fresh();
                self.push(Vi { op: Vop::LoadLane(Lane::of(w), i as u8), dst, a: r, b: NO, c: NO, mem: Some(at) });
                r = dst;
            }
            halves.push(r);
        }
        Some(match halves[..] {
            [a, b] => self.op(Vop::Join, a, b),
            _ => halves[0],
        })
    }

    /// The lanes of `a` in the opposite order.
    fn reverse(&mut self, a: Reg, w: u8) -> Reg {
        match (self.isa, w) {
            (Isa::Wasm, _) => self.op(Vop::Reverse(Lane::of(w)), a, NO),
            (Isa::Neon, 1..=4) => self.op(Vop::Reverse(Lane::of(w)), a, NO),
            (Isa::Neon | Isa::Words, _) => self.op(Vop::Swap, a, NO),
            (Isa::Avx2, 8) => self.op(Vop::Permute(0x1B), a, NO),
            (Isa::Avx2, 4) => {
                let r = self.op(Vop::Shuf32(0x1B), a, NO);
                self.op(Vop::Permute(0x4E), r, NO)
            }
            (Isa::Avx2, _) => {
                let per = 16 / u32::from(w);
                let order = self.lanes(1, |i| {
                    let i = i % 16;
                    ((per - 1 - i / u32::from(w)) * u32::from(w) + i % u32::from(w)).into()
                });
                let r = self.op(Vop::ShufBytes, a, order);
                self.op(Vop::Permute(0x4E), r, NO)
            }
            (Isa::Sse2, 8) => self.op(Vop::Swap, a, NO),
            (Isa::Sse2, 4) => self.op(Vop::Shuf32(0x1B), a, NO),
            (Isa::Sse2, _) => {
                let r = self.op(Vop::ShufLow16(0x1B), a, NO);
                let r = self.op(Vop::ShufHigh16(0x1B), r, NO);
                self.op(Vop::Swap, r, NO)
            }
        }
    }

    /// Everything that is read before access `k` and needed at all.
    fn loads_before(&mut self, k: usize) -> Option<()> {
        for n in 0..self.b.nodes.len() {
            if let Node::Load(a) = self.b.nodes[n] {
                if (a as usize) < k && self.plan.w[n] != 0 && !self.parts.keys().any(|p| p.0 == n as N) {
                    // In the width of the node, from which the others can be made.
                    self.rep(n as N, self.plan.w[n])?;
                }
            }
        }
        Some(())
    }

    fn store(&mut self, k: usize) -> Option<()> {
        let Access { elem, when, val, .. } = self.b.accesses[k];
        let e = elem.bytes() as u8;
        let stride = self.places[k].stride;
        let backwards = stride == -i64::from(e);
        if stride != i64::from(e) && !backwards || when == super::graph::FALSE {
            return None;
        }
        let vals = if elem == Elem::F32 { self.rounded(val)? } else { self.rep(val, e)? };
        let masks = if when == TRUE { None } else { Some(self.rep(when, e)?) };
        self.loads_before(k)?;
        let per = self.per(e);
        let bytes = (self.n * u32::from(e)).min(self.isa.bytes()) as u8;
        if backwards && (u32::from(bytes) < self.isa.bytes() || self.isa == Isa::Sse2 && e == 1) {
            return None;
        }
        for (p, v) in vals.into_iter().enumerate() {
            let p = p as u32;
            let at = self.at(k, p * per + if backwards { per - 1 } else { 0 })?;
            let mut v = v;
            if backwards {
                v = self.reverse(v, e);
            }
            if let Some(m) = &masks {
                let old = self.mem(Vop::Load(bytes), at);
                let m = if backwards { self.reverse(m[p as usize], e) } else { m[p as usize] };
                v = self.blend(m, v, old);
            }
            self.push(Vi { op: Vop::Store(bytes), dst: NO, a: v, b: NO, c: NO, mem: Some(at) });
        }
        self.stored = Some(k);
        Some(())
    }

    /// Leaves the loop if any turn takes a second exit. `exact`: then all the turns before
    /// the first that does are done.
    fn leave(&mut self, exact: bool) -> Option<()> {
        let w = (self.isa.bytes() / self.n) as u8;
        // One register, or less, with lanes that `n` of fill it.
        let m = if self.plan.uniform[self.b.exit as usize] { self.one(self.b.exit, w)? } else { self.rep(self.b.exit, w)?[0] };
        self.push(Vi { op: Vop::Leave { lane: Lane::of(w), exact, before: self.u * self.n }, dst: NO, a: m, b: NO, c: NO, mem: None });
        Some(())
    }

    // ----- Operations -----

    fn blend(&mut self, m: Reg, t: Reg, f: Reg) -> Reg {
        if self.isa != Isa::Sse2 {
            let dst = self.fresh();
            return self.push(Vi { op: Vop::Blend, dst, a: f, b: t, c: m, mem: None });
        }
        let yes = self.op(Vop::And, t, m);
        let no = self.op(Vop::AndNot, m, f);
        self.op(Vop::Or, yes, no)
    }

    fn zero(&mut self) -> Reg {
        self.splat(0, 8)
    }

    fn is_int(&self, n: N, k: i64) -> bool {
        self.b.nodes[n as usize] == Node::Inv(Op::I(k))
    }

    fn compute(&mut self, n: N) -> Option<Vec<Reg>> {
        let w = self.plan.w[n as usize];
        let l = Lane::of(w);
        let r = |s: &Self, n: N| s.b.range[n as usize];
        let node = self.b.nodes[n as usize];
        Some(match node {
            Node::Bin(op, x, y) if op.is_shift() => {
                let Node::Inv(Op::I(k)) = self.b.nodes[y as usize] else { return self.shift_by(op, x, y, w) };
                let k = (k & 63) as u8;
                let xs = self.rep(x, w)?;
                let nonneg = r(self, x).lo >= 0;
                xs.into_iter().map(|x| self.shift(op, x, w, k, nonneg)).collect::<Option<_>>()?
            }
            Node::Bin(BinOp::Mul, x, y) if self.neon() && w >= 4 && self.long(x, y, w / 2).is_some() => {
                let signed = self.long(x, y, w / 2)?;
                let (xs, ys) = (self.rep(x, w / 2)?, self.rep(y, w / 2)?);
                let count = if self.plan.uniform[n as usize] { 1 } else { self.count(w) };
                (0..count)
                    .map(|i| self.op(Vop::MulLong { from: Lane::of(w / 2), signed, high: i % 2 == 1 }, xs[i / 2], ys[i / 2]))
                    .collect()
            }
            Node::Bin(BinOp::Mul, x, y) => {
                let (xs, ys) = (self.rep(x, w)?, self.rep(y, w)?);
                let (a, b) = (r(self, x), r(self, y));
                xs.into_iter().zip(ys).map(|(x, y)| self.multiply(x, y, w, a, b)).collect::<Option<_>>()?
            }
            // A mask that keeps all bits of a lane.
            Node::Bin(BinOp::And, x, y) if matches!(self.b.nodes[y as usize], Node::Inv(Op::I(k)) if !k << (64 - 8 * w) == 0) => {
                self.rep(x, w)?
            }
            Node::Bin(op, x, y) => {
                let (xs, ys) = (self.rep(x, w)?, self.rep(y, w)?);
                let op = match op {
                    BinOp::Add => Vop::Add(l),
                    BinOp::Sub => Vop::Sub(l),
                    BinOp::And => Vop::And,
                    BinOp::Or => Vop::Or,
                    _ => Vop::Xor,
                };
                xs.into_iter().zip(ys).map(|(x, y)| self.op(op, x, y)).collect()
            }
            Node::Div { rem, a, d } => {
                let most = r(self, a).hi as u64;
                let xs = self.rep(a, w)?;
                xs.into_iter().map(|x| self.divide(x, rem, d as u64, most, w)).collect::<Option<_>>()?
            }
            Node::Quot { rem, a, d } => self.quotient(rem, a, d)?,
            Node::Cmp(cc, x, y) => {
                let (xs, ys) = (self.rep(x, w)?, self.rep(y, w)?);
                let both = Range { lo: r(self, x).lo.min(r(self, y).lo), hi: r(self, x).hi.max(r(self, y).hi) };
                let signed = cc.float() || fit(both, w)?;
                xs.into_iter().zip(ys).map(|(x, y)| self.compare(cc, x, y, l, signed)).collect::<Option<_>>()?
            }
            Node::Not(x) if self.neon() && matches!(self.b.nodes[x as usize], Node::Cmp(Cc::G, ..)) => {
                let Node::Cmp(_, x, y) = self.b.nodes[x as usize] else { return None };
                let both = Range { lo: r(self, x).lo.min(r(self, y).lo), hi: r(self, x).hi.max(r(self, y).hi) };
                let signed = fit(both, w)?;
                let (xs, ys) = (self.rep(x, w)?, self.rep(y, w)?);
                xs.into_iter().zip(ys).map(|(x, y)| self.op(Vop::NotLess { lane: l, signed }, y, x)).collect()
            }
            Node::Not(x) => {
                let all = self.splat(-1, 8);
                self.rep(x, w)?.into_iter().map(|x| self.op(Vop::Xor, x, all)).collect()
            }
            Node::And(x, y) | Node::Or(x, y) => {
                let and = matches!(node, Node::And(..));
                let not = |s: &Self, n: N| if let Node::Not(x) = s.b.nodes[n as usize] { Some(x) } else { None };
                let inverted = not(self, y).map(|z| (z, x)).or_else(|| not(self, x).map(|z| (z, y)));
                if let (true, Some((z, x))) = (and, inverted) {
                    let (zs, xs) = (self.rep(z, w)?, self.rep(x, w)?);
                    return Some(zs.into_iter().zip(xs).map(|(z, x)| self.op(Vop::AndNot, z, x)).collect());
                }
                let (xs, ys) = (self.rep(x, w)?, self.rep(y, w)?);
                xs.into_iter().zip(ys).map(|(x, y)| self.op(if and { Vop::And } else { Vop::Or }, x, y)).collect()
            }
            Node::Select(m, t, f) => {
                let ms = self.rep(m, w)?;
                if self.is_int(f, 0) || self.b.nodes[f as usize] == Node::Inv(Op::F(0)) {
                    let ts = self.rep(t, w)?;
                    if self.is_int(t, -1) {
                        return Some(ms);
                    }
                    return Some(ms.into_iter().zip(ts).map(|(m, t)| self.op(Vop::And, m, t)).collect());
                }
                if self.is_int(t, 0) || self.b.nodes[t as usize] == Node::Inv(Op::F(0)) {
                    let fs = self.rep(f, w)?;
                    return Some(ms.into_iter().zip(fs).map(|(m, f)| self.op(Vop::AndNot, m, f)).collect());
                }
                if let Some(v) = self.min_max(m, t, f, w)? {
                    return Some(v);
                }
                let (ts, fs) = (self.rep(t, w)?, self.rep(f, w)?);
                ms.into_iter().zip(ts).zip(fs).map(|((m, t), f)| self.blend(m, t, f)).collect()
            }
            Node::FBin(op, x, y) => {
                let (xs, ys) = (self.rep(x, w)?, self.rep(y, w)?);
                xs.into_iter().zip(ys).map(|(x, y)| self.float_bin(op, x, y, l)).collect()
            }
            Node::FUn(FUnOp::Narrow, x) if w == 4 => self.rounded(x)?,
            Node::FUn(op, x) => self.rep(x, w)?.into_iter().map(|x| self.float_un(op, x, l)).collect::<Option<_>>()?,
            Node::Conv(ConvOp::FromInt, x) => {
                let xs = self.rep(x, 4)?;
                if w == 4 {
                    return Some(xs.into_iter().map(|x| self.op(Vop::FromI32(l), x, NO)).collect());
                }
                let count = if self.plan.uniform[n as usize] { 1 } else { self.count(8) };
                if self.neon() {
                    let wide = |s: &mut Self, i: usize| s.widen(xs[i / 2], 4, true, i % 2 == 1);
                    return Some(
                        (0..count).map(|i| wide(self, i)).collect::<Vec<_>>().into_iter().map(|x| self.op(Vop::FromI64, x, NO)).collect(),
                    );
                }
                (0..count)
                    .map(|i| {
                        let mut x = xs[i / 2];
                        if i % 2 == 1 {
                            x = self.op(if self.avx() { Vop::Upper } else { Vop::Swap }, x, NO);
                        }
                        self.op(Vop::FromI32(l), x, NO)
                    })
                    .collect()
            }
            Node::Conv(_, x) => self.rep(x, 8)?,
            Node::Mask(_) | Node::Inv(_) | Node::Param(_) | Node::Load(_) => return None,
        })
    }

    /// Whether both operands of a product fit lanes of `w` bytes, and then whether these are signed.
    fn long(&self, x: N, y: N, w: u8) -> Option<bool> {
        let (x, y) = (self.b.range[x as usize], self.b.range[y as usize]);
        [false, true]
            .into_iter()
            .find(|signed| [x, y].iter().all(|r| fit(*r, w) == Some(*signed) || *signed && r.lo >= 0 && r.hi < 1 << (8 * w - 1)))
    }

    /// A choice between the two sides of its own comparison, if there is an instruction for it.
    fn min_max(&mut self, m: N, t: N, f: N, w: u8) -> Option<Option<Vec<Reg>>> {
        let Node::Cmp(Cc::G, a, b) = self.b.nodes[m as usize] else { return Some(None) };
        if (t, f) != (a, b) && (t, f) != (b, a) {
            return Some(None);
        }
        let (x, y) = (self.b.range[a as usize], self.b.range[b as usize]);
        let Some(signed) = fit(Range { lo: x.lo.min(y.lo), hi: x.hi.max(y.hi) }, w) else { return Some(None) };
        let op = Vop::Best { lane: Lane::of(w), signed, max: t == a };
        if !self.isa.has(op) {
            return Some(None);
        }
        let (xs, ys) = (self.rep(a, w)?, self.rep(b, w)?);
        Some(Some(xs.into_iter().zip(ys).map(|(x, y)| self.op(op, x, y)).collect()))
    }

    fn shift(&mut self, op: BinOp, x: Reg, w: u8, k: u8, nonneg: bool) -> Option<Reg> {
        let bits = 8 * w;
        let l = Lane::of(w);
        Some(match op {
            BinOp::Shl if k >= bits => self.zero(),
            BinOp::Shl => self.op(Vop::Shl(l, k), x, NO),
            BinOp::ShrU | BinOp::ShrS if nonneg => {
                if k >= bits {
                    self.zero()
                } else {
                    self.op(Vop::ShrU(l, k), x, NO)
                }
            }
            BinOp::ShrU => self.op(Vop::ShrU(l, k), x, NO),
            _ if w < 8 || !matches!(self.isa, Isa::Sse2 | Isa::Avx2) => self.op(Vop::ShrS(l, k.min(bits - 1)), x, NO),
            _ => {
                // The sign bit, moved with the others, is taken off again with all above it.
                let r = self.op(Vop::ShrU(l, k), x, NO);
                let sign = self.splat((1u64 << (63 - k)) as i64, 8);
                let r = self.op(Vop::Xor, r, sign);
                self.op(Vop::Sub(l), r, sign)
            }
        })
    }

    /// `x` by `y`, which is no constant. In Vow only its lowest six bits count, whatever the lanes are.
    fn shift_by(&mut self, op: BinOp, x: N, y: N, w: u8) -> Option<Vec<Reg>> {
        let l = Lane::of(w);
        let (of, by) = (self.b.range[x as usize], self.b.range[y as usize]);
        let op = if op == BinOp::ShrS && of.lo >= 0 { BinOp::ShrU } else { op };
        // Before AVX2 there is only one number for all lanes.
        let all = matches!(self.isa, Isa::Sse2 | Isa::Wasm);
        if self.words() || all && !self.plan.uniform[y as usize] {
            return None;
        }
        let (xs, ys) = (self.rep(x, w)?, self.rep(y, w)?);
        let small = self.splat(63, if self.isa == Isa::Sse2 { 8 } else { w });
        let one = |s: &mut Self, x: Reg, y: Reg| {
            let far = if (by.lo < 0 || by.hi > 63) || s.isa == Isa::Sse2 { s.op(Vop::And, y, small) } else { y };
            match s.isa {
                Isa::Neon if op == BinOp::Shl => s.op(Vop::By(op, l), x, far),
                Isa::Neon => {
                    let zero = s.zero();
                    let back = s.op(Vop::Sub(l), zero, far);
                    s.op(Vop::By(if op == BinOp::ShrU { BinOp::Shl } else { op }, l), x, back)
                }
                Isa::Wasm if w == 4 && !(by.lo >= 0 && by.hi < 32) => {
                    // There the number counts modulo 32.
                    let most = s.splat(31, w);
                    if op == BinOp::ShrS {
                        let far = s.op(Vop::Best { lane: l, signed: true, max: false }, far, most);
                        return s.op(Vop::All(op, l), x, far);
                    }
                    let none = s.op(Vop::Greater(l), far, most);
                    let r = s.op(Vop::All(op, l), x, far);
                    s.op(Vop::AndNot, none, r)
                }
                Isa::Sse2 | Isa::Avx2 if op == BinOp::ShrS && w == 8 => {
                    // As in `shift`.
                    let to = |op: BinOp| if all { Vop::All(op, l) } else { Vop::By(op, l) };
                    let sign = s.splat(i64::MIN, 8);
                    let sign = s.op(to(BinOp::ShrU), sign, far);
                    let r = s.op(to(BinOp::ShrU), x, far);
                    let r = s.op(Vop::Xor, r, sign);
                    s.op(Vop::Sub(l), r, sign)
                }
                _ => s.op(if all { Vop::All(op, l) } else { Vop::By(op, l) }, x, far),
            }
        };
        let of = |v: &[Reg], i: usize| v[i.min(v.len() - 1)];
        Some((0..xs.len().max(ys.len())).map(|i| one(self, of(&xs, i), of(&ys, i))).collect())
    }

    pub(super) fn multiply(&mut self, x: Reg, y: Reg, w: u8, a: Range, b: Range) -> Option<Reg> {
        let short = |r: Range| r.lo >= 0 && r.hi <= u32::MAX.into();
        Some(match w {
            2 => self.op(Vop::Mul16, x, y),
            4 if self.isa != Isa::Sse2 => self.op(Vop::Mul32, x, y),
            4 => {
                // The products of the even lanes and of the odd ones, 64 bits each.
                let even = self.op(Vop::MulU32, x, y);
                let (x1, y1) = (self.op(Vop::ShrU(Lane::W8, 32), x, NO), self.op(Vop::ShrU(Lane::W8, 32), y, NO));
                let odd = self.op(Vop::MulU32, x1, y1);
                let (even, odd) = (self.op(Vop::Shuf32(0x08), even, NO), self.op(Vop::Shuf32(0x08), odd, NO));
                self.op(Vop::UnpackLow(Lane::W4), even, odd)
            }
            _ if self.wasm() || self.words() => self.op(Vop::Mul64, x, y),
            _ if self.neon() => {
                // There is none for 64 bits, and taking it apart costs more than the scalar one.
                if !short(a) || !short(b) {
                    return None;
                }
                let (x, y) = (self.narrow(x, None, 8, None), self.narrow(y, None, 8, None));
                self.op(Vop::MulLong { from: Lane::W4, signed: false, high: false }, x, y)
            }
            _ if short(a) && short(b) => self.op(Vop::MulU32, x, y),
            _ if self.avx() && fit(a, 4) == Some(true) && fit(b, 4) == Some(true) => self.op(Vop::MulS32, x, y),
            _ => {
                let low = self.op(Vop::MulU32, x, y);
                let mut cross = Vec::new();
                for (x, y, r) in [(x, y, a), (y, x, b)] {
                    if !short(r) {
                        let high = self.op(Vop::ShrU(Lane::W8, 32), x, NO);
                        cross.push(self.op(Vop::MulU32, high, y));
                    }
                }
                let mut high = cross[0];
                if let Some(c) = cross.get(1) {
                    high = self.op(Vop::Add(Lane::W8), high, *c);
                }
                let high = self.op(Vop::Shl(Lane::W8, 32), high, NO);
                self.op(Vop::Add(Lane::W8), low, high)
            }
        })
    }

    /// `x / d` or `x % d` for `0 <= x <= most`.
    fn divide(&mut self, x: Reg, rem: bool, d: u64, most: u64, w: u8) -> Option<Reg> {
        let l = Lane::of(w);
        let q = if d > most {
            self.zero()
        } else if d.is_power_of_two() {
            self.op(Vop::ShrU(l, d.trailing_zeros() as u8), x, NO)
        } else if w == 2 {
            let (m, s) = magic(d, most, 16)?;
            let m = self.splat(m as i64, 2);
            let q = self.op(Vop::MulHigh16, x, m);
            if s == 0 {
                q
            } else {
                self.op(Vop::ShrU(l, s), q, NO)
            }
        } else {
            let (m, s) = magic(d, most.min(u32::MAX.into()), 32)?;
            if self.neon() {
                let m = self.splat(m as i64, 4);
                if w == 8 {
                    let x = self.narrow(x, None, 8, None);
                    let q = self.op(Vop::MulLong { from: Lane::W4, signed: false, high: false }, x, m);
                    self.op(Vop::ShrU(Lane::W8, 32 + s), q, NO)
                } else {
                    let q = self.op(Vop::MulHigh32, x, m);
                    if s == 0 {
                        q
                    } else {
                        self.op(Vop::ShrU(l, s), q, NO)
                    }
                }
            } else if w == 8 {
                let m = self.splat(m as i64, 8);
                let q = self.op(if self.wasm() { Vop::Mul64 } else { Vop::MulU32 }, x, m);
                self.op(Vop::ShrU(Lane::W8, 32 + s), q, NO)
            } else {
                let m = self.splat(m as i64, 8);
                let low = self.splat(0xFFFF_FFFF, 8);
                let odd = self.op(Vop::ShrU(Lane::W8, 32), x, NO);
                let (even, odd) = if self.wasm() {
                    let even = self.op(Vop::And, x, low);
                    (self.op(Vop::Mul64, even, m), self.op(Vop::Mul64, odd, m))
                } else {
                    (self.op(Vop::MulU32, x, m), self.op(Vop::MulU32, odd, m))
                };
                let even = self.op(Vop::ShrU(Lane::W8, 32 + s), even, NO);
                // Its place is the upper half, and `s` bits below it are cut.
                let mut odd = if s == 0 { odd } else { self.op(Vop::ShrU(Lane::W8, s), odd, NO) };
                odd = self.op(Vop::AndNot, low, odd);
                self.op(Vop::Or, even, odd)
            }
        };
        if !rem {
            return Some(q);
        }
        let dd = self.splat(d as i64, w);
        let small = Range { lo: 0, hi: u32::MAX.into() };
        let whole = self.multiply(q, dd, w, small, small)?;
        Some(self.op(Vop::Sub(l), x, whole))
    }

    fn compare(&mut self, cc: Cc, mut x: Reg, mut y: Reg, l: Lane, signed: bool) -> Option<Reg> {
        Some(match cc {
            Cc::E if l == Lane::W8 && self.isa == Isa::Sse2 => {
                let half = self.op(Vop::Eq(Lane::W4), x, y);
                let other = self.op(Vop::Shuf32(0xB1), half, NO);
                self.op(Vop::And, half, other)
            }
            Cc::E => self.op(Vop::Eq(l), x, y),
            Cc::G => {
                if l == Lane::W8 && self.isa == Isa::Sse2 {
                    return None;
                }
                if !signed && (self.neon() || self.words()) {
                    return Some(self.op(Vop::GreaterU(l), x, y));
                }
                if !signed {
                    let top = self.splat(1 << (8 * l.bytes() - 1), l.bytes());
                    x = self.op(Vop::Xor, x, top);
                    y = self.op(Vop::Xor, y, top);
                }
                self.op(Vop::Greater(l), x, y)
            }
            Cc::FEq => self.op(Vop::FEq(l), x, y),
            Cc::FLt => self.op(Vop::FLt(l), x, y),
            _ => self.op(Vop::FLe(l), x, y),
        })
    }

    fn float_bin(&mut self, op: FBinOp, x: Reg, y: Reg, l: Lane) -> Reg {
        match op {
            FBinOp::Add => self.op(Vop::FAdd(l), x, y),
            FBinOp::Sub => self.op(Vop::FSub(l), x, y),
            FBinOp::Mul => self.op(Vop::FMul(l), x, y),
            FBinOp::Div => self.op(Vop::FDiv(l), x, y),
            FBinOp::Min if self.wasm() || self.neon() => self.op(Vop::FMin(l), x, y),
            FBinOp::Max if self.wasm() || self.neon() => self.op(Vop::FMax(l), x, y),
            // The instruction gives its second operand if one is a NaN, or for two zeros, so
            // both orders together have the NaN and the right sign. As in `x86opt.rs`.
            FBinOp::Min => {
                let (a, b) = (self.op(Vop::FMin(l), x, y), self.op(Vop::FMin(l), y, x));
                self.op(Vop::Or, a, b)
            }
            FBinOp::Max => {
                let (a, b) = (self.op(Vop::FMax(l), x, y), self.op(Vop::FMax(l), y, x));
                let differ = self.op(Vop::Xor, b, a);
                let all = self.op(Vop::Or, a, differ);
                self.op(Vop::FSub(l), all, differ)
            }
        }
    }

    fn float_un(&mut self, op: FUnOp, x: Reg, l: Lane) -> Option<Reg> {
        let sign = i64::MIN >> (64 - 8 * u32::from(l.bytes()));
        Some(match op {
            FUnOp::Sqrt => self.op(Vop::FSqrt(l), x, NO),
            FUnOp::Abs if self.neon() => self.op(Vop::FAbs(l), x, NO),
            FUnOp::Neg if self.neon() => self.op(Vop::FNeg(l), x, NO),
            FUnOp::Abs => {
                let m = self.splat(!sign, l.bytes());
                self.op(Vop::And, x, m)
            }
            FUnOp::Neg => {
                let m = self.splat(sign, l.bytes());
                self.op(Vop::Xor, x, m)
            }
            FUnOp::Narrow => {
                let r = self.op(Vop::ToF32, x, NO);
                self.op(Vop::FromF32, r, NO)
            }
            _ if self.isa == Isa::Sse2 => return None,
            FUnOp::Nearest => self.op(Vop::Round(l, 0), x, NO),
            FUnOp::Floor => self.op(Vop::Round(l, 1), x, NO),
            FUnOp::Ceil => self.op(Vop::Round(l, 2), x, NO),
            FUnOp::Trunc => self.op(Vop::Round(l, 3), x, NO),
        })
    }

    // ----- Reductions -----

    /// The width of the lanes in which `n` comes to a reduction with lanes of `w` bytes.
    fn reduced(&self, n: N, w: u8) -> u8 {
        self.plan.w[n as usize].max(self.plan.least).min(w)
    }

    /// Whether the sum `r`, whose lanes have `w` bytes, collects in narrower ones ([`Near`]): their width, whether they have
    /// signs, and for how many rounds nothing can be lost.
    fn near(&self, r: &Reduce, w: u8) -> Option<(u8, bool, u32)> {
        if !self.neon() || r.op != ReduceOp::Add || self.plan.uniform[r.of as usize] {
            return None;
        }
        let range = self.b.range[r.of as usize];
        let from = if self.plan.pairs[r.of as usize] { 4 } else { self.reduced(r.of, w) };
        let signed = fit(range, from)?;
        let most = range.lo.unsigned_abs().max(range.hi.unsigned_abs()).max(1);
        // What a round adds to a lane as wide as the numbers, and twice as wide: each two of them.
        [(from, 1), (2 * from, 2)].into_iter().filter(|(near, _)| *near < w).find_map(|(near, lanes)| {
            let holds = (1u64 << (8 * near - u8::from(signed))) - 1;
            let rounds = holds / most.checked_mul(lanes * self.count(from) as u64)?;
            // Without a sign these may be more than fit the narrow lanes with one.
            (rounds >= LEAST_ROUNDS).then_some((near, signed, rounds.min(1 << 16) as u32))
        })
    }

    /// Writes `flush` and `clear` for a reduction.
    fn empty(&mut self, acc: &Acc) {
        let Some(near) = &acc.near else { return };
        let (mut parts, mut w) = (near.regs.clone(), near.w);
        let zero = self.zero();
        let zero = self.setup.iter().find(|i| i.dst == zero).expect("a constant is set there").op;
        self.clear.extend(near.regs.iter().map(|r| Vi { op: zero, dst: *r, a: NO, b: NO, c: NO, mem: None }));
        while 2 * w < acc.w {
            // The sum of each two lanes, over all copies of the body: sixteen bits more than enough for eight numbers.
            let from = Lane::of(w);
            let mut sum = self.op(Vop::Pairs { from, signed: near.signed }, parts[0], NO);
            for x in &parts[1..] {
                sum = self.op(Vop::AddPairs { from, signed: near.signed }, sum, *x);
            }
            (parts, w) = (vec![sum], 2 * w);
        }
        for x in parts {
            self.into(Vop::AddPairs { from: Lane::of(w), signed: near.signed }, acc.regs[0], acc.regs[0], x);
        }
    }

    fn reduce(&mut self, n: N, acc: &mut Acc) -> Option<()> {
        let float = matches!(acc.op, ReduceOp::FMin | ReduceOp::FMax);
        let own = if float { 8 } else { self.reduced(n, acc.w) };
        if acc.op == ReduceOp::Add {
            return self.add_up(n, own, acc);
        }
        let to = acc.regs[self.u as usize];
        let l = Lane::of(acc.w);
        for x in self.rep(n, own)? {
            match acc.op {
                ReduceOp::And => self.into(Vop::And, to, to, x),
                ReduceOp::Or => self.into(Vop::Or, to, to, x),
                ReduceOp::Xor => self.into(Vop::Xor, to, to, x),
                ReduceOp::FMin | ReduceOp::FMax => {
                    let op = if acc.op == ReduceOp::FMin { FBinOp::Min } else { FBinOp::Max };
                    let r = self.float_bin(op, to, x, l);
                    self.into(Vop::Copy, to, r, NO)
                }
                _ => {
                    let max = acc.op == ReduceOp::Max;
                    let op = Vop::Best { lane: l, signed: acc.signed, max };
                    if self.isa.has(op) {
                        self.into(op, to, to, x)
                    } else {
                        let more = self.compare(Cc::G, to, x, l, acc.signed)?;
                        let r = if max { self.blend(more, to, x) } else { self.blend(more, x, to) };
                        self.into(Vop::Copy, to, r, NO)
                    }
                }
            };
        }
        Some(())
    }

    /// Adds the lanes of `n`, which are `w` bytes wide, to an accumulator.
    fn add_up(&mut self, n: N, w: u8, acc: &mut Acc) -> Option<()> {
        if self.neon() {
            return self.add_pairs(n, w, acc);
        }
        // The products of 16-bit numbers and their sums in pairs are one instruction.
        if self.plan.pairs[n as usize] {
            let Node::Bin(_, a, b) = self.b.nodes[n as usize] else { return None };
            let (xs, ys) = (self.rep(a, 2)?, self.rep(b, 2)?);
            // Twice 2^30 does not fit; it is the only sum that looks like -2^31.
            let least = |n: N| self.b.range[n as usize].lo == i16::MIN.into();
            let over = least(a) && least(b);
            for (x, y) in xs.into_iter().zip(ys) {
                let sums = self.op(Vop::MulPairs, x, y);
                self.add_words(sums, self.b.range[n as usize].lo < 0, over, acc);
            }
            return Some(());
        }
        let (mut parts, mut w) = (self.rep(n, w)?, w);
        let range = self.b.range[n as usize];
        let to = acc.regs[self.u as usize];
        while w != acc.w {
            match (w, fit(range, w) != Some(false)) {
                (1, false) => {
                    let zero = self.zero();
                    for x in parts {
                        if self.wasm() {
                            let sums = self.op(Vop::SumBytes, x, NO);
                            self.add_words(sums, false, false, acc);
                        } else {
                            // The upper half of each sum of 64 bits is 0.
                            let sums = self.op(Vop::Sad, x, zero);
                            self.into(Vop::Add(Lane::of(acc.w)), to, to, sums);
                        }
                    }
                    return Some(());
                }
                (2, true) => {
                    let one = self.splat(1, 2);
                    for x in parts {
                        let sums = self.op(Vop::MulPairs, x, one);
                        self.add_words(sums, range.lo < 0, false, acc);
                    }
                    return Some(());
                }
                (4, signed) => {
                    parts.into_iter().for_each(|x| self.add_words(x, signed && range.lo < 0, false, acc));
                    return Some(());
                }
                _ => {
                    parts = self.convert(parts, w, 2 * w, |w| fit(range, w), false, false);
                    w *= 2;
                }
            }
        }
        for x in parts {
            self.into(Vop::Add(Lane::of(w)), to, to, x);
        }
        Some(())
    }

    /// The same for ARM64, which has an instruction that adds each two lanes to one twice as wide.
    fn add_pairs(&mut self, n: N, w: u8, acc: &mut Acc) -> Option<()> {
        let (to, end) = acc.near.as_ref().map_or_else(|| (acc.regs[self.u as usize], acc.w), |a| (a.regs[self.u as usize], a.w));
        if let Node::Select(m, t, f) = self.b.nodes[n as usize] {
            // The lanes of a condition that holds are -1.
            if w == end && self.is_int(t, 1) && self.is_int(f, 0) {
                for x in self.rep(m, w)? {
                    self.into(Vop::Sub(Lane::of(w)), to, to, x);
                }
                return Some(());
            }
        }
        let range = self.b.range[n as usize];
        let (mut parts, mut w, mut signed) = (Vec::new(), w, fit(range, w) != Some(false));
        if self.plan.pairs[n as usize] {
            let Node::Bin(_, a, b) = self.b.nodes[n as usize] else { return None };
            // Numbers of 16 bits, so the products are signed ones of 32.
            let (xs, ys) = (self.rep(a, 2)?, self.rep(b, 2)?);
            for i in 0..self.count(4) {
                parts.push(self.op(Vop::MulLong { from: Lane::W2, signed: true, high: i % 2 == 1 }, xs[i / 2], ys[i / 2]));
            }
            (w, signed) = (4, true);
        } else {
            parts.extend(self.rep(n, w)?);
        }
        for mut x in parts {
            let mut w = w;
            while 2 * w < end {
                x = self.op(Vop::Pairs { from: Lane::of(w), signed }, x, NO);
                w *= 2;
            }
            let op = if w == end { Vop::Add(Lane::of(w)) } else { Vop::AddPairs { from: Lane::of(w), signed } };
            self.into(op, to, to, x);
        }
        Some(())
    }

    /// Adds four or eight numbers of 32 bits. `over`: the least signed one stands for 2^31.
    ///
    /// They are made unsigned by adding 2^31, or that less 1. Then two of them, `h * 2^32 + l`, are
    /// added as one number of 64 bits, and `h` once more to a sum of its own: behind the loop, the
    /// sum of the `l` is the first sum less 2^32 times the second. All of it modulo 2^64.
    fn add_words(&mut self, mut x: Reg, signed: bool, over: bool, acc: &mut Acc) {
        let to = acc.regs[self.u as usize];
        if acc.w <= 4 {
            self.into(Vop::Add(Lane::W4), to, to, x);
            return;
        }
        if signed || over {
            let more = (1 << 31) - i64::from(over);
            let more_lanes = self.splat(more, 4);
            x = self.op(Vop::Add(Lane::W4), x, more_lanes);
            acc.fix -= 2 * more;
        }
        let high = acc.high[self.u as usize].unwrap_or_else(|| {
            let before = std::mem::replace(&mut self.front, true);
            let zero = self.zero();
            let r = self.copy(zero);
            self.front = before;
            self.still[r as usize] = false;
            self.carried.push(r);
            acc.high[self.u as usize] = Some(r);
            r
        });
        self.into(Vop::Add(Lane::W8), to, to, x);
        let up = self.op(Vop::ShrU(Lane::W8, 32), x, NO);
        self.into(Vop::Add(Lane::W8), high, high, up);
    }

    /// Puts the lanes of all registers of a reduction together, and that in the integer
    /// register of the reduction.
    fn fold(&mut self, k: u32, acc: &Acc) -> Option<()> {
        let w = acc.w;
        let out = Vop::Out(Out { reduction: k as u16, op: acc.op, lane: Lane::of(w), signed: acc.signed });
        if acc.op == ReduceOp::Last {
            let last = self.op(Vop::ShrBytes(16 - w), acc.regs[0], NO);
            self.push(Vi { op: out, dst: NO, a: last, b: NO, c: NO, mem: None });
            return Some(());
        }
        if acc.op == ReduceOp::Chain {
            let last = if acc.single { self.op(Vop::FromF32, acc.regs[0], NO) } else { acc.regs[0] };
            self.push(Vi { op: out, dst: NO, a: last, b: NO, c: NO, mem: None });
            return Some(());
        }
        let mut all = acc.regs[0];
        let join = |s: &mut Self, a: Reg, b: Reg| -> Option<Reg> {
            Some(match acc.op {
                ReduceOp::Add => s.op(Vop::Add(Lane::of(w)), a, b),
                ReduceOp::And => s.op(Vop::And, a, b),
                ReduceOp::Or => s.op(Vop::Or, a, b),
                ReduceOp::Xor => s.op(Vop::Xor, a, b),
                ReduceOp::Last | ReduceOp::Chain => return None,
                ReduceOp::FMin => s.float_bin(FBinOp::Min, a, b, Lane::W8),
                ReduceOp::FMax => s.float_bin(FBinOp::Max, a, b, Lane::W8),
                ReduceOp::Min | ReduceOp::Max => {
                    let max = acc.op == ReduceOp::Max;
                    let op = Vop::Best { lane: Lane::of(w), signed: acc.signed, max };
                    if s.isa.has(op) {
                        s.op(op, a, b)
                    } else {
                        let more = s.compare(Cc::G, a, b, Lane::of(w), acc.signed)?;
                        if max {
                            s.blend(more, a, b)
                        } else {
                            s.blend(more, b, a)
                        }
                    }
                }
            })
        };
        for r in &acc.regs[1..] {
            all = join(self, all, *r)?;
        }
        let mut high = NO;
        for r in acc.high.iter().flatten() {
            high = if high == NO { *r } else { self.op(Vop::Add(Lane::W8), high, *r) };
        }
        if high != NO {
            all = self.op(Vop::Add(Lane::W8), all, high);
            let high = self.op(Vop::Shl(Lane::W8, 32), high, NO);
            all = self.op(Vop::Sub(Lane::W8), all, high);
        }
        if self.avx() {
            let up = self.op(Vop::Upper, all, NO);
            all = join(self, all, up)?;
        }
        let mut left = 8;
        while left >= w {
            let up = self.op(Vop::ShrBytes(left), all, NO);
            all = join(self, all, up)?;
            left /= 2;
        }
        self.push(Vi { op: out, dst: NO, a: all, b: NO, c: NO, mem: None });
        Some(())
    }
}

fn is_mask(n: &Node) -> bool {
    matches!(n, Node::Mask(_) | Node::Cmp(..) | Node::Not(_) | Node::And(..) | Node::Or(..))
}

/// The low `w` bytes of `k` as often as they fit 64 bits.
pub(super) fn repeat(k: i64, w: u8) -> u64 {
    match w {
        1 => u64::from(k as u8) * 0x0101_0101_0101_0101,
        2 => u64::from(k as u16) * 0x0001_0001_0001_0001,
        4 => u64::from(k as u32) * 0x0000_0001_0000_0001,
        _ => k as u64,
    }
}
