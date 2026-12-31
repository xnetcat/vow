//! Straight-line code in pairs: two numbers of 64 bits that go through the same operations are
//! kept in one register ([`Class::Pair`]) and computed by one instruction ([`Inst::Wide`]).
//!
//! [`run`] looks at one function after its addresses have their final form. A [`Group`] is two
//! values that one instruction can compute. Groups grow from *seeds*: two stores next to each
//! other, the two operands of a sum that are made alike, two variables of a loop, two square roots
//! or divisions. From there on the operands of a group are tried as a group of their own, across
//! blocks and round loops, as far as they are alike ([`Slp::grow`]). What cannot be a group is
//! put into a register from its two numbers, and a number of a group that something else needs is
//! taken out of it. If all that costs more than it saves, parts of what has grown are given up,
//! or all of it ([`Slp::settle`]).
//!
//! # Why the results are the same
//!
//! - Both lanes of an [`Inst::Wide`] do what the scalar instructions did, with the same operands and
//!   rounded once. Nothing is reassociated; only the operands of a commutative operation change
//!   places, which no program can see (`mir.rs` on NaNs).
//! - The two members of a group are in one block, so where one is computed the other one is, too.
//!   Nothing moves to another block but what is pure.
//! - Within a block the instructions are put in a new order ([`Slp::order`]), in which each still
//!   follows what it needs: its operands, and for an access the ones before it that it may
//!   overlap, where one of the two writes ([`Order::new`]). Two accesses are known to be apart
//!   by `mopt::apart` only. Everything else that is not pure (a call, output, growing the memory, a word
//!   that threads share) keeps its place among all accesses. Two instructions of which one needs the other, directly or
//!   through what is between them, are never a group ([`Slp::circular`]).
//! - An access of 16 bytes covers the bytes of two accesses that the program makes anyway, both in
//!   this block. (Without proofs of the bounds, when each access is tested, the pass does not run.)

pub(crate) mod four;
pub(crate) mod short;

use crate::freq::{frequencies, Asks};
use crate::mir::{Addr, BinOp, Block, Cfg, Class, Edge, Elem, FBinOp, FUnOp, Fun, Inst, Lists, Map, Op, Term, WideOp, B, NONE, V};
use crate::mopt::apart;

/// Blocks with more instructions, or more accesses to memory with nothing between them that
/// keeps its place, are left alone from there on.
const MAX_BLOCK: usize = 4000;
const MAX_ACCESSES: usize = 256;
/// The most groups in a function, and the most that grow from one seed.
const MAX_GROUPS: usize = 400;
const MAX_TREE: usize = 64;
/// The most instructions looked at for the question whether one needs another, and the most that
/// the instructions of a block need directly.
const MAX_SEARCH: usize = 2000;
const MAX_NEEDS: usize = 1 << 16;
/// The most work for one function: instructions looked at for that question, and groups whose
/// costs are added up.
const MAX_WORK: usize = 1 << 22;

/// Instructions that a processor looks at together: it finds the divisions and square roots that can
/// begin among so many on its own. And how many of these are started before the others go on:
/// each holds registers until its result is used.
///
/// Not on ARM64: an Apple M4 looks at several times as many instructions, and there the registers are
/// all that this changes. Without it `nbody` executes a fifth less and takes 5% fewer cycles.
const WINDOW: u32 = 150;
const MAX_STARTED: usize = 12;

/// The place of a parameter in its block is this and its number.
const PARAM: u32 = 1 << 31;

type Pair = [Op; 2];

/// What makes a group.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// Parameters of the block.
    Phi,
    Load,
    Store,
    Op(WideOp),
}

#[derive(Clone, Debug)]
struct Group {
    kind: Kind,
    block: B,
    /// The members: numbers of instructions, or of parameters with [`PARAM`].
    at: [u32; 2],
    /// Their results (none for stores).
    lanes: [V; 2],
    /// What is given to both, first operands first. Not for a [`Kind::Phi`].
    operands: Vec<Pair>,
    active: bool,
}

/// What the instructions of a block have to follow.
struct Order {
    /// For each instruction those of the block that it needs, all in front of it.
    needs: Lists<u32>,
    /// The other member of the group of an instruction, or `NONE`.
    partner: Vec<u32>,
}

impl Order {
    /// `None` if the block is too large.
    fn new(block: &Block, b: B, def: &[(B, u32)]) -> Option<Order> {
        if block.insts.len() > MAX_BLOCK {
            return None;
        }
        // The accesses since the last instruction that keeps its place among them, and that one.
        let mut accesses: Vec<u32> = Vec::new();
        let mut fixed: Option<u32> = None;
        let mut all: Vec<Vec<u32>> = Vec::with_capacity(block.insts.len());
        let mut sum = 0;
        for (k, i) in block.insts.iter().enumerate() {
            let k = k as u32;
            let mut needs = Vec::new();
            i.uses(|v| {
                let (d, at) = def[v as usize];
                if d == b && at < PARAM {
                    needs.push(at);
                }
            });
            if !i.pure() {
                needs.extend(fixed);
                match i.access() {
                    Some((addr, elem)) if accesses.len() < MAX_ACCESSES => {
                        let writes = i.effect();
                        needs.extend(accesses.iter().copied().filter(|j| {
                            let other = &block.insts[*j as usize];
                            let (a, e) = other.access().expect("only accesses are listed");
                            (writes || other.effect()) && !apart(a, e, addr, elem)
                        }));
                        accesses.push(k);
                    }
                    _ => {
                        needs.append(&mut accesses);
                        fixed = Some(k);
                    }
                }
            }
            sum += needs.len();
            if sum > MAX_NEEDS {
                return None;
            }
            all.push(needs);
        }
        let needs = Lists::of(all.iter().map(|n| n.iter().copied()));
        Some(Order { needs, partner: vec![NONE; block.insts.len()] })
    }
}

struct Slp<'a> {
    f: &'a Fun,
    cfg: &'a Cfg,
    /// Whose costs count.
    arm64: bool,
    /// Groups are of two pairs, and not of two numbers ([`four`]).
    four: bool,
    freq: Vec<u64>,
    /// The block and place of each definition.
    def: Vec<(B, u32)>,
    /// How often each value is an operand.
    uses: Vec<u32>,
    /// Where: the block, and the place in it (`PARAM` for its end).
    users: Lists<(B, u32)>,
    /// For each block the edges to it: the block and the number of the edge.
    into: Lists<(B, u32)>,
    /// `None`: not looked at yet; `Some(None)`: too large.
    orders: Vec<Option<Option<Order>>>,
    groups: Vec<Group>,
    /// The group of each value and its lane there, or `NONE`.
    of: Vec<(u32, u8)>,
    /// The integers that a round of a short loop stores: the loop and where a load of the next round finds the word, by the block and
    /// the place of the store; and the other way round. Only for ARM64.
    words: Map<(B, u32), (u32, Addr)>,
    stored: Map<(u32, Addr), Vec<(B, u32)>>,
    /// The instructions of all groups that write.
    stores: Map<(B, u32), u32>,
    /// What [`Slp::total`] gives now.
    sum: i64,
    /// What is left of [`MAX_WORK`].
    left: usize,
}

/// What it costs, in the same measure, to load two integers with one instruction when the round before did not store them with one:
/// an Apple M4 waits some seven cycles.
const STALL: i64 = 16;

/// Costs of one operation, in halves of what an addition takes. They stand for the use of
/// the units and the length of the code on current processors, and not for how long a result takes.
///
/// Those of ARM64 were measured on an Apple M4, which starts a division in every cycle and has instructions for `Min` and `Max`.
/// The others are the same there: `ldp` and `stp` move two words as well as one load or store of 16
/// bytes, but a copy that never leaves the vector registers takes a tenth to a half less time.
fn cost(kind: Kind, arm64: bool) -> i64 {
    match kind {
        Kind::Phi => 0,
        // An operand in memory costs a scalar instruction little.
        Kind::Load => 1,
        Kind::Store => 2,
        Kind::Op(op) => match op {
            WideOp::Float(FBinOp::Div) if arm64 => 4,
            WideOp::Float(FBinOp::Min | FBinOp::Max) if arm64 => 2,
            WideOp::Float(FBinOp::Div) => 10,
            WideOp::Unary(FUnOp::Sqrt) => 12,
            WideOp::Float(FBinOp::Min | FBinOp::Max) => 8,
            WideOp::Int(_) | WideOp::Shift(..) => 1,
            _ => 2,
        },
    }
}

/// Getting two numbers of this class into one register, one of them twice into it, or the one
/// in a lane out of it.
fn join_cost(c: Class) -> i64 {
    if c == Class::Int {
        5
    } else {
        2
    }
}

fn splat_cost(c: Class) -> i64 {
    if c == Class::Int {
        3
    } else {
        2
    }
}

fn lane_cost(c: Class, lane: u8) -> i64 {
    match (c, lane) {
        // A copy, or nothing.
        (Class::Pair, 0) => 1,
        // A scalar instruction reads the lower half of the register.
        (Class::Float, 0) => 0,
        (Class::Int, 1) => 3,
        _ => 2,
    }
}

/// Puts pairs into `f`. `funcs` is the number of functions. Returns whether anything changed.
pub(crate) fn run(f: &mut Fun, funcs: usize, arm64: bool) -> bool {
    let pairs = f.blocks.iter().any(|b| {
        let mut n = 0;
        b.insts.iter().any(|i| {
            n += usize::from(matches!(i, Inst::Store { wide: true, .. } | Inst::FBin { .. } | Inst::FUn { .. }));
            n > 1
        })
    });
    if !pairs {
        return false;
    }
    let cfg = Cfg::new(f);
    let groups = {
        let mut s = Slp::new(f, &cfg, funcs, arm64);
        s.seeds();
        if s.groups.iter().all(|g| !g.active) {
            return false;
        }
        s.result()
    };
    apply(f, groups);
    true
}

impl Slp<'_> {
    fn new<'a>(f: &'a Fun, cfg: &'a Cfg, funcs: usize, arm64: bool) -> Slp<'a> {
        let nv = f.nv as usize;
        let mut def = vec![(NONE, 0); nv];
        for (b, block) in f.blocks.iter().enumerate() {
            block.params.iter().enumerate().for_each(|(k, p)| def[*p as usize] = (b as B, PARAM + k as u32));
            block.insts.iter().enumerate().for_each(|(k, i)| i.defs(|v| def[v as usize] = (b as B, k as u32)));
        }
        let mut list: Vec<(V, (B, u32))> = Vec::with_capacity(2 * nv);
        for (b, block) in f.blocks.iter().enumerate() {
            block.insts.iter().enumerate().for_each(|(k, i)| i.uses(|v| list.push((v, (b as B, k as u32)))));
            block.term.uses(|v| list.push((v, (b as B, PARAM))));
        }
        let mut uses = vec![0; nv];
        list.iter().for_each(|(v, _)| uses[*v as usize] += 1);
        let edges =
            || f.blocks.iter().enumerate().flat_map(|(b, block)| (0..).zip(block.term.edges()).map(move |(k, e)| (e.to, (b as B, k))));
        let mut s = Slp {
            f,
            cfg,
            arm64,
            four: false,
            freq: frequencies(f, cfg, &vec![Asks::Never; funcs]),
            def,
            uses,
            users: Lists::group(nv, || list.iter().copied()),
            into: Lists::group(f.blocks.len(), edges),
            orders: f.blocks.iter().map(|_| None).collect(),
            groups: Vec::new(),
            of: vec![(NONE, 0); nv],
            words: Map::default(),
            stored: Map::default(),
            stores: Map::default(),
            sum: 0,
            left: MAX_WORK,
        };
        if arm64 {
            s.words_of_loops();
        }
        s
    }

    /// Finds which integers the rounds of short loops store. An Apple M4 hands a word that a general register stored to the next
    /// load of it almost at once, and 16 bytes seven cycles later. (Floats take that long one by one as well. And in a long
    /// loop nothing waits for it.)
    fn words_of_loops(&mut self) {
        // One with a loop in it takes long, too.
        let size =
            |b: &B, l: usize| if self.cfg.loop_of[*b as usize] == l as u32 { self.f.blocks[*b as usize].insts.len() } else { MAX_BLOCK };
        let long = |l: usize| self.cfg.loops[l].blocks.iter().map(|b| size(b, l)).sum::<usize>() >= WINDOW as usize;
        let long: Vec<bool> = (0..self.cfg.loops.len()).map(long).collect();
        for (b, block) in self.f.blocks.iter().enumerate() {
            let l = self.cfg.loop_of[b];
            if l == NONE || long[l as usize] {
                continue;
            }
            for (k, i) in (0..).zip(&block.insts) {
                let Inst::Store { wide: true, addr, val } = i else { continue };
                if self.f.class_of(*val) != Class::Int {
                    continue;
                }
                if let Some(next) = self.next_round(*addr, l) {
                    self.words.insert((b as B, k), (l, next));
                    self.stored.entry((l, next)).or_default().push((b as B, k));
                }
            }
        }
    }

    /// The address that has the value of `addr` in the round of the loop `l` after this one, as far as each of its variables
    /// stays the same or grows by a constant.
    fn next_round(&self, addr: Addr, l: u32) -> Option<Addr> {
        let by = |o: Op| {
            let Op::V(v) = o else { return Some(0) };
            let (b, at) = self.def[v as usize];
            if b == NONE || !self.cfg.in_loop(b, l) {
                return Some(0);
            }
            if b != self.cfg.loops[l as usize].header || at < PARAM {
                return None;
            }
            let mut step = None;
            for (from, k) in self.into[b as usize].iter().filter(|(from, _)| self.cfg.in_loop(*from, l)) {
                let e = self.f.blocks[*from as usize].term.edges().nth(*k as usize)?;
                let one = match e.args[(at - PARAM) as usize] {
                    same if same == o => 0,
                    Op::V(n) => match self.inst(n)?.2 {
                        Inst::Bin { op: BinOp::Add, a, b: Op::I(s), .. } if *a == o => *s,
                        Inst::Bin { op: BinOp::Sub, a, b: Op::I(s), .. } if *a == o => s.checked_neg()?,
                        _ => return None,
                    },
                    _ => return None,
                };
                if step.is_some_and(|s| s != one) {
                    return None;
                }
                step = Some(one);
            }
            step
        };
        let moved = by(addr.base)?.checked_add(by(addr.index)?.checked_mul(1 << addr.shift)?)?;
        Some(Addr { disp: addr.disp.checked_sub(moved)?, ..addr })
    }

    /// What a load of the pair of words at `addr` waits for what the round before stored, if not as this pair.
    fn stall(&self, b: B, addr: Addr) -> i64 {
        let l = self.cfg.loop_of[b as usize];
        let first = |g: u32| self.words.get(&(self.groups[g as usize].block, self.groups[g as usize].at[0]));
        let mut most = 0;
        for disp in [Some(addr.disp), addr.disp.checked_add(8)].into_iter().flatten() {
            for at in self.stored.get(&(l, Addr { disp, ..addr })).into_iter().flatten() {
                let whole = self.stores.get(at).is_some_and(|g| first(*g) == Some(&(l, addr)));
                if !whole {
                    most = most.max(self.freq[at.0 as usize].min(self.freq[b as usize]));
                }
            }
        }
        STALL * most as i64
    }

    fn inst(&self, v: V) -> Option<(B, u32, &Inst)> {
        let (b, at) = self.def[v as usize];
        (b != NONE && at < PARAM).then(|| (b, at, &self.f.blocks[b as usize].insts[at as usize]))
    }

    // -----------------------------------------------------------------------------------
    // Seeds

    fn seeds(&mut self) {
        let mut blocks: Vec<B> = self.cfg.rpo.clone();
        blocks.sort_by_key(|b| std::cmp::Reverse(self.freq[*b as usize]));
        for &b in &blocks {
            self.stores_of(b);
        }
        for &b in &blocks {
            self.variables_of(b);
            self.values_of(b);
        }
    }

    /// Stores to places next to each other.
    fn stores_of(&mut self, b: B) {
        // By what their addresses have in common, in the order of the first one of each.
        let mut lists: Vec<Vec<(i64, u32)>> = Vec::new();
        let mut known: Map<(Addr, Class), usize> = Map::default();
        let f = self.f;
        for (k, i) in f.blocks[b as usize].insts.iter().enumerate() {
            let (addr, val) = match i {
                Inst::Store { wide: true, addr, val } if !self.four => (addr, val),
                Inst::StoreAs { elem: Elem::Pair, addr, val } if self.four => (addr, val),
                _ => continue,
            };
            let key = (Addr { disp: 0, ..*addr }, f.class_of(*val));
            let n = *known.entry(key).or_insert_with(|| {
                lists.push(Vec::new());
                lists.len() - 1
            });
            lists[n].push((addr.disp, k as u32));
        }
        let bytes = if self.four { 16 } else { 8 };
        let mut together: Vec<Group> = Vec::new();
        for mut list in lists {
            // Of several stores to one place none can be left out: the last ones are tried.
            list.sort_by_key(|(d, k)| (*d, std::cmp::Reverse(*k)));
            list.dedup_by_key(|(d, _)| *d);
            let mut i = 0;
            while i + 1 < list.len() {
                let ((d, x), (e, y)) = (list[i], list[i + 1]);
                let next = d.checked_add(bytes) == Some(e);
                let seed = if next { self.store_group(b, [x, y]) } else { None };
                let Some(seed) = seed else {
                    i += 1;
                    continue;
                };
                if self.seed(vec![seed.clone()]) {
                    i += 2;
                } else if !self.arm64 && together.last().is_none_or(|g| g.at[1] != x) {
                    together.push(seed);
                    i += 1;
                } else {
                    i += 1;
                }
            }
        }
        // What does not pay for one of them may for several: they share what they take.
        together.retain(|g| g.at.iter().all(|k| !self.member(b, *k)));
        if together.len() > 1 {
            self.seed(together);
        }
    }

    /// The group of two stores, if it may be one.
    fn store_group(&mut self, b: B, at: [u32; 2]) -> Option<Group> {
        let value = |k: u32| match &self.f.blocks[b as usize].insts[k as usize] {
            Inst::Store { val, .. } | Inst::StoreAs { val, .. } => *val,
            _ => unreachable!("a store"),
        };
        let operands = vec![at.map(value)];
        if at.iter().all(|k| self.updates(b, *k)) {
            return None;
        }
        if self.arm64 && self.carries(b, at) {
            return None;
        }
        Some(Group { kind: Kind::Store, block: b, at, lanes: [NONE; 2], operands, active: true })
    }

    /// Whether this store of an integer puts back what was read there after one operation, which is a
    /// single instruction on x86-64: two of them cost no more than doing both at once.
    fn updates(&self, b: B, k: u32) -> bool {
        let Inst::Store { addr, val: Op::V(v), .. } = self.f.blocks[b as usize].insts[k as usize] else { return false };
        let Some((_, _, Inst::Bin { a, b, .. })) = self.inst(v) else { return false };
        let read = |o: &Op| matches!(o, Op::V(v) if matches!(self.inst(*v), Some((_, _, Inst::Load { wide: true, addr: from, .. })) if *from == addr));
        self.uses[v as usize] == 1 && (read(a) || read(b))
    }

    /// Whether one of these two stores writes an integer that the next round of a short loop reads, computes with at most twice, and
    /// writes again, there or to the other of the two places. As a pair every round would wait for it ([`Slp::words_of_loops`]).
    fn carries(&self, b: B, at: [u32; 2]) -> bool {
        let next: Vec<Addr> = at.iter().filter_map(|k| self.words.get(&(b, *k))).map(|w| w.1).collect();
        at.iter().any(|k| {
            let Inst::Store { val, .. } = self.f.blocks[b as usize].insts[*k as usize] else { return false };
            self.comes_from(val, &next, 2)
        })
    }

    /// Whether `o` is what a load from one of these addresses gave, after at most `depth` operations.
    fn comes_from(&self, o: Op, from: &[Addr], depth: u32) -> bool {
        let Op::V(v) = o else { return false };
        match self.inst(v) {
            Some((_, _, Inst::Load { wide: true, addr, .. })) => from.contains(addr),
            Some((_, _, Inst::Bin { a, b, .. } | Inst::FBin { a, b, .. })) if depth > 0 => {
                self.comes_from(*a, from, depth - 1) || self.comes_from(*b, from, depth - 1)
            }
            Some((_, _, Inst::FUn { a, .. })) if depth > 0 => self.comes_from(*a, from, depth - 1),
            _ => false,
        }
    }

    /// Variables of a loop.
    fn variables_of(&mut self, b: B) {
        let l = self.cfg.loop_of[b as usize];
        if l == NONE || self.cfg.loops[l as usize].header != b {
            return;
        }
        let class = if self.four { Class::Pair } else { Class::Float };
        let floats: Vec<V> = self.f.blocks[b as usize].params.iter().copied().filter(|p| self.f.class(*p) == class).take(16).collect();
        for (i, x) in floats.iter().enumerate() {
            for y in &floats[i + 1..] {
                if self.of[*x as usize].0 == NONE && self.of[*y as usize].0 == NONE {
                    self.seed_values([*x, *y]);
                }
            }
        }
    }

    /// The two operands of an operation, and operations that take long.
    fn values_of(&mut self, b: B) {
        let f = self.f;
        let mut long: [Vec<V>; 2] = [Vec::new(), Vec::new()];
        for i in &f.blocks[b as usize].insts {
            match i {
                _ if self.short(i) => {}
                Inst::FBin { op: FBinOp::Div, dst, .. } if !self.four => long[0].push(*dst),
                Inst::FUn { op: FUnOp::Sqrt, dst, .. } if !self.four => long[1].push(*dst),
                Inst::Wide { op: WideOp::Float(FBinOp::Div), dst, .. } if self.four => long[0].push(*dst),
                Inst::Wide { op: WideOp::Unary(FUnOp::Sqrt), dst, .. } if self.four => long[1].push(*dst),
                Inst::FBin { op: FBinOp::Add | FBinOp::Mul, a: Op::V(x), b: Op::V(y), .. }
                | Inst::Wide { op: WideOp::Float(FBinOp::Add | FBinOp::Mul), a: Op::V(x), b: Op::V(y), .. } => {
                    self.seed_values([*x, *y]);
                }
                _ => {}
            }
        }
        for list in long {
            for (i, x) in list.iter().enumerate() {
                for y in list[i + 1..].iter().take(8) {
                    if self.of[*x as usize].0 == NONE && self.of[*y as usize].0 == NONE {
                        self.seed_values([*x, *y]);
                    }
                }
            }
        }
    }

    /// Whether `i` is a division or a square root of floats of 32 bits, with a result that is only wanted with 32 bits. `single.rs` does
    /// that in less time than one half of a pair takes with its conversions, and [`short`] four at a time.
    fn short(&self, i: &Inst) -> bool {
        let (dst, a, b) = match *i {
            Inst::FBin { op: FBinOp::Div, dst, a, b } => (dst, a, b),
            Inst::FUn { op: FUnOp::Sqrt, dst, a } => (dst, a, a),
            _ => return false,
        };
        let of = |o: Op| match o {
            Op::F(k) => crate::float::from_f32(crate::float::to_f32(k)) == k,
            Op::V(v) => {
                matches!(self.inst(v), Some((_, _, Inst::FUn { op: FUnOp::Narrow, .. } | Inst::LoadAs { elem: Elem::F32, .. })))
            }
            Op::I(_) => false,
        };
        let ends = |&(b, k): &(B, u32)| {
            let i = self.f.blocks[b as usize].insts.get(k as usize);
            matches!(i, Some(Inst::FUn { op: FUnOp::Narrow, .. } | Inst::StoreAs { elem: Elem::F32, .. }))
        };
        of(a) && of(b) && self.users[dst as usize].iter().all(ends)
    }

    fn seed_values(&mut self, lanes: [V; 2]) -> bool {
        match self.group(lanes.map(Op::V)) {
            Some(g) => self.seed(vec![g]),
            None => false,
        }
    }

    // -----------------------------------------------------------------------------------
    // Growing

    /// The group that these two could be, if they can.
    fn group(&mut self, pair: Pair) -> Option<Group> {
        let [Op::V(x), Op::V(y)] = pair else { return None };
        let f = self.f;
        let ((b, i), (c, j)) = (self.def[x as usize], self.def[y as usize]);
        if x == y || b != c || b == NONE || f.class(x) != f.class(y) || (f.class(x) == Class::Pair) != self.four {
            return None;
        }
        if self.of[x as usize].0 != NONE || self.of[y as usize].0 != NONE {
            return None;
        }
        let new = |kind, operands| Some(Group { kind, block: b, at: [i, j], lanes: [x, y], operands, active: true });
        if i >= PARAM && j >= PARAM {
            return new(Kind::Phi, Vec::new());
        }
        if i >= PARAM || j >= PARAM {
            return None;
        }
        let insts = &f.blocks[b as usize].insts;
        if self.four {
            let (kind, operands) = self.group_of_pairs(&insts[i as usize], &insts[j as usize])?;
            return new(kind, operands);
        }
        match (&insts[i as usize], &insts[j as usize]) {
            (Inst::Load { wide: true, addr: p, .. }, Inst::Load { wide: true, addr: q, .. }) => {
                let next = Addr { disp: p.disp.checked_add(8)?, ..*p };
                if next == *q {
                    new(Kind::Load, Vec::new())
                } else {
                    None
                }
            }
            (Inst::FBin { op, a: p, b: q, .. }, Inst::FBin { op: o, a: r, b: s, .. }) if op == o => {
                new(Kind::Op(WideOp::Float(*op)), self.matched([*p, *q], [*r, *s], op.commutes()))
            }
            (Inst::FUn { op: op @ (FUnOp::Sqrt | FUnOp::Abs | FUnOp::Neg), a: p, .. }, Inst::FUn { op: o, a: q, .. }) if op == o => {
                new(Kind::Op(WideOp::Unary(*op)), vec![[*p, *q]])
            }
            (Inst::Bin { op, a: p, b: q, .. }, Inst::Bin { op: o, a: r, b: s, .. }) if op == o => match (op, q) {
                (BinOp::Shl | BinOp::ShrU, Op::I(k)) if q == s => new(Kind::Op(WideOp::Shift(*op, *k as u8 & 63)), vec![[*p, *r]]),
                (BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor, _) => {
                    new(Kind::Op(WideOp::Int(*op)), self.matched([*p, *q], [*r, *s], op.commutes()))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// The operands `[a, b]` of one instruction and those of another as pairs. If they may be
    /// exchanged, those of the second one are where the pairs are more alike.
    fn matched(&self, [a, b]: [Op; 2], [c, d]: [Op; 2], commutes: bool) -> Vec<Pair> {
        if commutes && self.alike([a, d], 2) + self.alike([b, c], 2) > self.alike([a, c], 2) + self.alike([b, d], 2) {
            return vec![[a, d], [b, c]];
        }
        vec![[a, c], [b, d]]
    }

    /// How well two values go together, looking at their operands down to some depth.
    fn alike(&self, pair: Pair, depth: u32) -> u32 {
        let (x, y) = match pair {
            [Op::V(x), Op::V(y)] => (x, y),
            [Op::V(_), _] | [_, Op::V(_)] => return 0,
            _ => return 8,
        };
        if x == y {
            return 6;
        }
        let ((g, i), (h, j)) = (self.of[x as usize], self.of[y as usize]);
        if g != NONE && g == h {
            return if i < j { 12 } else { 4 };
        }
        if g != NONE || h != NONE {
            return 1;
        }
        let ((b, i), (c, j)) = (self.def[x as usize], self.def[y as usize]);
        if b != c || b == NONE {
            return 0;
        }
        if i >= PARAM && j >= PARAM {
            return 5;
        }
        let (Some((_, _, i)), Some((_, _, j))) = (self.inst(x), self.inst(y)) else { return 0 };
        let below = |p: [Op; 2], q: [Op; 2], commutes: bool| {
            if depth == 0 {
                return 0;
            }
            let straight = self.alike([p[0], q[0]], depth - 1) + self.alike([p[1], q[1]], depth - 1);
            let crossed = if commutes { self.alike([p[0], q[1]], depth - 1) + self.alike([p[1], q[0]], depth - 1) } else { 0 };
            straight.max(crossed) / 4
        };
        match (i, j) {
            (Inst::Load { wide: true, addr: p, .. }, Inst::Load { wide: true, addr: q, .. }) => {
                if p.disp.checked_add(8).is_some_and(|disp| Addr { disp, ..*p } == *q) {
                    10
                } else {
                    1
                }
            }
            (Inst::LoadAs { elem: Elem::Pair, addr: p, .. }, Inst::LoadAs { elem: Elem::Pair, addr: q, .. }) => {
                if p.disp.checked_add(16).is_some_and(|disp| Addr { disp, ..*p } == *q) {
                    10
                } else {
                    1
                }
            }
            (Inst::Wide { op, a, b, .. }, Inst::Wide { op: o, a: c, b: d, .. }) if op == o && op.two() => {
                6 + below([*a, *b], [*c, *d], op.commutes())
            }
            (Inst::Wide { op, .. }, Inst::Wide { op: o, .. }) if op == o => 6,
            (Inst::FBin { op, a, b, .. }, Inst::FBin { op: o, a: c, b: d, .. }) if op == o => 6 + below([*a, *b], [*c, *d], op.commutes()),
            (Inst::Bin { op, a, b, .. }, Inst::Bin { op: o, a: c, b: d, .. }) if op == o => 6 + below([*a, *b], [*c, *d], op.commutes()),
            (Inst::FUn { op, a, .. }, Inst::FUn { op: o, a: b, .. }) if op == o => {
                6 + if depth == 0 { 0 } else { self.alike([*a, *b], depth - 1) / 4 }
            }
            _ => 0,
        }
    }

    fn order_of(&mut self, b: B) -> Option<&mut Order> {
        let (f, def) = (self.f, &self.def);
        self.orders[b as usize].get_or_insert_with(|| Order::new(&f.blocks[b as usize], b, def)).as_mut()
    }

    /// Whether one of these two instructions of a block needs the other, given the groups there
    /// are, or that is not found out.
    fn circular(&mut self, b: B, at: [u32; 2]) -> bool {
        let mut left = self.left;
        let Some(o) = self.order_of(b) else { return true };
        let mut seen: Map<u32, ()> = Map::default();
        let mut work: Vec<u32> = at.iter().flat_map(|k| o.needs[*k as usize].iter().copied()).collect();
        let mut circular = false;
        while let Some(k) = work.pop() {
            left = left.saturating_sub(1);
            if at.contains(&k) || seen.len() > MAX_SEARCH || left == 0 {
                circular = true;
                break;
            }
            if seen.insert(k, ()).is_none() {
                work.extend(&o.needs[k as usize]);
                let p = o.partner[k as usize];
                if p != NONE {
                    work.push(p);
                }
            }
        }
        self.left = left;
        circular
    }

    /// Takes `g` as a group, unless its members cannot be computed at once.
    fn add(&mut self, g: Group) -> bool {
        if g.kind != Kind::Phi && self.circular(g.block, g.at) {
            return false;
        }
        self.groups.push(g);
        self.switch(self.groups.len() - 1, true);
        true
    }

    /// Makes a group count or not.
    fn switch(&mut self, g: usize, on: bool) {
        let Group { kind, block, at, lanes, .. } = self.groups[g];
        self.groups[g].active = on;
        let n = if on { g as u32 } else { NONE };
        if kind != Kind::Store {
            (0..2).for_each(|k| self.of[lanes[k] as usize] = (n, k as u8));
        } else {
            for k in at {
                if on {
                    self.stores.insert((block, k), n)
                } else {
                    self.stores.remove(&(block, k))
                };
            }
        }
        if kind != Kind::Phi {
            let o = self.order_of(block).expect("the members were looked at");
            (0..2).for_each(|k| o.partner[at[k] as usize] = if on { at[1 - k] } else { NONE });
        }
    }

    /// The pairs that `g` takes, each with the block where it is needed.
    fn taken(&self, g: &Group) -> Vec<(Pair, B)> {
        if g.kind != Kind::Phi {
            return g.operands.iter().map(|p| (*p, g.block)).collect();
        }
        let edge = |&(b, k): &(B, u32)| {
            let e = self.f.blocks[b as usize].term.edges().nth(k as usize).expect("an edge");
            (g.at.map(|p| e.args[(p - PARAM) as usize]), b)
        };
        self.into[g.block as usize].iter().map(edge).collect()
    }

    /// Lets groups grow from `seeds`, all of them at once; whether some of them stay.
    fn seed(&mut self, seeds: Vec<Group>) -> bool {
        let first = self.groups.len();
        for seed in seeds {
            if self.groups.len() < MAX_GROUPS && self.left > 0 {
                self.add(seed);
            }
        }
        if self.groups.len() == first {
            return false;
        }
        self.grow(first);
        self.settle(first)
    }

    fn grow(&mut self, first: usize) {
        let mut next = first;
        while next < self.groups.len() {
            for (pair, _) in self.taken(&self.groups[next]) {
                if self.groups.len() - first >= MAX_TREE {
                    return;
                }
                if let Some(g) = self.group(pair) {
                    self.add(g);
                }
            }
            next += 1;
        }
    }

    /// Gives up those of the groups from `first` on that cost more than they save, and all if the
    /// rest saves too little.
    fn settle(&mut self, first: usize) -> bool {
        let mut now = self.total();
        loop {
            let mut better = false;
            for g in (first..self.groups.len()).rev() {
                if !self.groups[g].active {
                    continue;
                }
                self.switch(g, false);
                let without = self.total();
                if without <= now {
                    now = without;
                    better = true;
                } else {
                    self.switch(g, true);
                }
            }
            if !better {
                break;
            }
        }
        let rest: Vec<usize> = (first..self.groups.len()).filter(|g| self.groups[*g].active).collect();
        // The estimate is rough, so half an addition is no reason.
        let least = rest.iter().map(|g| self.freq[self.groups[*g].block as usize]).max().unwrap_or(0) as i64;
        if now + least < self.sum && !rest.is_empty() {
            self.sum = now;
            return true;
        }
        rest.into_iter().for_each(|g| self.switch(g, false));
        self.groups.truncate(first);
        false
    }

    // -----------------------------------------------------------------------------------
    // Costs

    /// How often a pair is made from numbers that are defined outside of loops around `b`:
    /// `mopt::hoist` moves it there.
    fn made(&self, pair: Pair, b: B) -> i64 {
        let mut at = b;
        loop {
            let l = self.cfg.loop_of[at as usize];
            let inside = |o: &Op| matches!(o, Op::V(v) if self.def[*v as usize].0 != NONE && self.cfg.in_loop(self.def[*v as usize].0, l));
            if l == NONE || pair.iter().any(inside) {
                return self.freq[at as usize] as i64;
            }
            at = self.cfg.idom[self.cfg.loops[l as usize].header as usize];
        }
    }

    /// What the groups cost, less what the instructions they stand for do.
    fn total(&mut self) -> i64 {
        self.left = self.left.saturating_sub(self.groups.len());
        let mut sum = 0;
        let mut served: Map<V, u32> = Map::default();
        // The pairs that are not groups, each made once in a place.
        let mut others: Map<Pair, i64> = Map::default();
        for g in self.groups.iter().filter(|g| g.active) {
            sum -= if self.four { four::cost(g.kind) } else { cost(g.kind, self.arm64) } * self.freq[g.block as usize] as i64;
            if g.kind == Kind::Load && !self.stored.is_empty() {
                let (addr, _) = self.f.blocks[g.block as usize].insts[g.at[0] as usize].access().expect("a load");
                sum += self.stall(g.block, *addr);
            }
            for (pair, b) in self.taken(g) {
                let of = pair.map(|o| if let Op::V(v) = o { self.of[v as usize] } else { (NONE, 0) });
                let grouped = of[0].0 != NONE && of[1].0 != NONE;
                let whole = grouped && of[0].0 == of[1].0 && (of[0].1, of[1].1) == (0, 1);
                // Lanes of different groups go together without being taken out, unless they are pairs.
                let grouped = whole || grouped && !self.four;
                if grouped {
                    for o in pair {
                        if let Op::V(v) = o {
                            *served.entry(v).or_insert(0) += 1;
                        }
                    }
                    if whole {
                        continue;
                    }
                }
                let class = self.f.class_of(pair[0]);
                let constant = |o: &Op| if self.four { self.constant(*o).is_some() } else { !matches!(o, Op::V(_)) };
                let zero = |o: &Op| if self.four { self.constant(*o) == Some((0, 0)) } else { *o == Op::zero(class) };
                let constants = pair.iter().all(constant);
                let each = match () {
                    _ if grouped => 2,
                    _ if constants => i64::from(self.cfg.loop_of[b as usize] == NONE && !pair.iter().all(zero)),
                    _ if pair[0] == pair[1] => splat_cost(class),
                    _ => join_cost(class),
                };
                let made = each * self.made(pair, b);
                let old = others.entry(pair).or_insert(0);
                sum += (made - *old).max(0);
                *old = made.max(*old);
            }
        }
        for g in self.groups.iter().filter(|g| g.active && g.kind != Kind::Store) {
            for (lane, &v) in (0..).zip(&g.lanes) {
                if served.get(&v).copied().unwrap_or(0) >= self.uses[v as usize] {
                    continue;
                }
                let each = lane_cost(self.f.class(v), lane);
                if each == 0 {
                    continue;
                }
                // `mopt::sink` moves it to where it is needed.
                let outside = |&(b, k): &(B, u32)| if self.member(b, k) { 0 } else { self.freq[b as usize] };
                let needed: u64 = self.users[v as usize].iter().map(outside).sum();
                let here = self.freq[g.block as usize];
                sum += each * if needed == 0 { here } else { needed.min(here) } as i64;
            }
        }
        sum
    }

    /// Whether this instruction is part of a group.
    fn member(&self, b: B, k: u32) -> bool {
        k < PARAM && matches!(&self.orders[b as usize], Some(Some(o)) if o.partner[k as usize] != NONE)
    }

    // -----------------------------------------------------------------------------------
    // The result

    /// The groups to make, and the new order of the instructions of each block with some.
    fn result(self) -> Plan {
        let mut blocks: Vec<(B, Vec<u32>)> = Vec::new();
        for (b, o) in self.orders.iter().enumerate() {
            if let Some(Some(o)) = o {
                if o.partner.iter().any(|p| *p != NONE) {
                    blocks.push((b as B, Slp::order(o, &self.start_first(b as B, o))));
                }
            }
        }
        let mut known = Map::default();
        if self.four {
            for (pair, _) in self.groups.iter().filter(|g| g.active).flat_map(|g| self.taken(g)) {
                for v in pair.into_iter().filter_map(|o| if let Op::V(v) = o { Some(v) } else { None }) {
                    if let Some((_, _, i @ Inst::Wide { op: WideOp::Const(..) | WideOp::Splat(_), .. })) = self.inst(v) {
                        known.insert(v, i.clone());
                    }
                }
            }
        }
        Plan { groups: self.groups, of: self.of, stores: self.stores, blocks, four: self.four, known }
    }

    /// The instructions of a block in the order in which they should come, as far as they can: a
    /// group where its last member is, and in a long block the divisions and square roots before
    /// what is around them, where that helps ([`WINDOW`]).
    fn start_first(&self, b: B, o: &Order) -> Vec<u32> {
        let n = o.partner.len() as u32;
        let last = |k: &u32| {
            let p = o.partner[*k as usize];
            p == NONE || p < *k
        };
        let insts = &self.f.blocks[b as usize].insts;
        let long = |k: &u32| matches!(insts[*k as usize], Inst::FBin { op: FBinOp::Div, .. } | Inst::FUn { op: FUnOp::Sqrt, .. });
        let all: Vec<u32> = (0..n).filter(last).collect();
        let first: Vec<u32> = all.iter().copied().filter(long).collect();
        if self.arm64 || n < WINDOW || first.len() < 3 {
            return all;
        }
        let mut out = Vec::with_capacity(all.len() + first.len());
        let mut next = 0;
        for some in first.chunks(MAX_STARTED) {
            out.extend(some);
            while next < all.len() && all[next] <= some[some.len() - 1] {
                out.push(all[next]);
                next += 1;
            }
        }
        out.extend(&all[next..]);
        out
    }

    /// The instructions in an order in which each follows what it needs and the members of
    /// a group are one behind the other. Apart from that they stay in their order; a group
    /// is where the first instruction that needs it or its last member was.
    ///
    /// `roots`: the order in which they are asked for.
    fn order(o: &Order, roots: &[u32]) -> Vec<u32> {
        let n = o.partner.len() as u32;
        // Each is opened once, and its needs are put on the stack then.
        let (mut open, mut done) = (vec![false; n as usize], vec![false; n as usize]);
        let mut out = Vec::with_capacity(n as usize);
        let mut work: Vec<(u32, bool)> = Vec::new();
        for &k in roots {
            work.push((k, false));
            while let Some((k, ready)) = work.pop() {
                if done[k as usize] {
                    continue;
                }
                let p = o.partner[k as usize];
                let members = [k.min(p), if p == NONE { NONE } else { k.max(p) }];
                let members = members.iter().copied().filter(|m| *m != NONE);
                if ready {
                    members.for_each(|m| {
                        done[m as usize] = true;
                        out.push(m);
                    });
                    continue;
                }
                assert!(!open[k as usize], "internal error: a group needs itself");
                work.push((k, true));
                members.for_each(|m| {
                    open[m as usize] = true;
                    work.extend(o.needs[m as usize].iter().filter(|d| !done[**d as usize]).map(|d| (*d, false)));
                });
            }
        }
        out
    }
}

pub(crate) struct Plan {
    groups: Vec<Group>,
    of: Vec<(u32, u8)>,
    stores: Map<(B, u32), u32>,
    blocks: Vec<(B, Vec<u32>)>,
    four: bool,
    known: Map<V, Inst>,
}

/// Writes instructions for groups and what they take.
struct Writer {
    groups: Vec<Group>,
    of: Vec<(u32, u8)>,
    /// The value of each group.
    pair: Vec<V>,
    /// What was made in the current block for pairs that are not groups.
    made: Map<Pair, V>,
    out: Vec<Inst>,
    /// Groups are of two pairs, and these of the pairs that they take are constants or one number twice.
    four: bool,
    known: Map<V, Inst>,
}

impl Writer {
    fn fresh(f: &mut Fun, four: bool) -> V {
        f.fresh_of(if four { Class::Quad } else { Class::Pair })
    }

    /// The register with these two.
    fn take(&mut self, f: &mut Fun, pair: Pair) -> Op {
        let of = pair.map(|o| if let Op::V(v) = o { self.of[v as usize] } else { (NONE, 0) });
        let grouped = of[0].0 != NONE && of[1].0 != NONE;
        if grouped && of[0].0 == of[1].0 && (of[0].1, of[1].1) == (0, 1) {
            return Op::V(self.pair[of[0].0 as usize]);
        }
        if let Some(v) = self.made.get(&pair) {
            return Op::V(*v);
        }
        if self.four {
            let taken = self.take_pairs(f, pair);
            if let Op::V(v) = taken {
                self.made.insert(pair, v);
            }
            return taken;
        }
        let class = f.class_of(pair[0]);
        let bits = |o: Op| match o {
            Op::I(k) => Some(k as u64),
            Op::F(k) => Some(k),
            Op::V(_) => None,
        };
        let none = Op::I(0);
        let (op, a, b) = if grouped {
            (WideOp::Shuffle(of[0].1, of[1].1), Op::V(self.pair[of[0].0 as usize]), Op::V(self.pair[of[1].0 as usize]))
        } else if let (Some(x), Some(y)) = (bits(pair[0]), bits(pair[1])) {
            (WideOp::Const(x, y), none, none)
        } else if pair[0] == pair[1] {
            (WideOp::Splat(class), pair[0], none)
        } else {
            let (a, b) = if slip!(Pair) { (pair[1], pair[0]) } else { (pair[0], pair[1]) };
            (WideOp::Join(class), a, b)
        };
        let dst = Writer::fresh(f, false);
        self.out.push(Inst::Wide { op, dst, a, b });
        self.made.insert(pair, dst);
        Op::V(dst)
    }

    /// Both numbers of group `g` on their own, for what else needs them. `mopt::remove_dead`
    /// drops them where nothing does.
    fn lanes(&mut self, f: &Fun, g: usize) {
        for (k, &v) in (0..).zip(&self.groups[g].lanes) {
            self.out.push(if self.four {
                Writer::half(v, k, self.pair[g])
            } else {
                Inst::Wide { op: WideOp::Lane(f.class(v), k), dst: v, a: Op::V(self.pair[g]), b: Op::I(0) }
            });
        }
    }

    /// The instruction of group `g`, whose first member is `first`.
    fn inst(&mut self, f: &mut Fun, g: usize, first: Inst) {
        let (kind, dst) = (self.groups[g].kind, self.pair[g]);
        let operands = std::mem::take(&mut self.groups[g].operands);
        let taken: Vec<Op> = operands.iter().map(|p| self.take(f, *p)).collect();
        let second = taken.get(1).copied().unwrap_or(Op::I(0));
        let elem = if self.four { Elem::Quad } else { Elem::Pair };
        let inst = match (kind, first) {
            (Kind::Load, Inst::Load { addr, .. } | Inst::LoadAs { addr, .. }) => Inst::LoadAs { elem, dst, addr },
            (Kind::Store, Inst::Store { addr, .. } | Inst::StoreAs { addr, .. }) => Inst::StoreAs { elem, addr, val: taken[0] },
            (Kind::Op(op), _) if self.four => self.on_four(f, op, dst, taken[0], second),
            (Kind::Op(op), _) => Inst::Wide { op, dst, a: taken[0], b: second },
            (kind, first) => unreachable!("{kind:?} of {first:?}"),
        };
        self.out.push(inst);
        if kind != Kind::Store {
            self.lanes(f, g);
        }
    }
}

pub(crate) fn apply(f: &mut Fun, plan: Plan) {
    let Plan { groups, of, stores, blocks, four, known } = plan;
    let pair: Vec<V> = groups.iter().map(|g| if g.active && g.kind != Kind::Store { Writer::fresh(f, four) } else { NONE }).collect();
    let mut w = Writer { groups, of, pair, made: Map::default(), out: Vec::new(), four, known };
    // The variables of each block that are groups.
    let mut variables: Map<B, Vec<usize>> = Map::default();
    for (g, group) in w.groups.iter().enumerate().filter(|(_, g)| g.active && g.kind == Kind::Phi) {
        variables.entry(group.block).or_default().push(g);
    }
    let mut orders: Map<B, Vec<u32>> = blocks.into_iter().collect();
    for b in 0..f.blocks.len() as B {
        let passes = f.blocks[b as usize].term.edges().any(|e| variables.contains_key(&e.to));
        let order = orders.remove(&b);
        let own = variables.get(&b);
        if !passes && order.is_none() && own.is_none() {
            continue;
        }
        w.made.clear();
        own.into_iter().flatten().for_each(|g| w.lanes(f, *g));
        let insts = std::mem::take(&mut f.blocks[b as usize].insts);
        match order {
            None => w.out.extend(insts),
            Some(order) => {
                let mut insts: Vec<Option<Inst>> = insts.into_iter().map(Some).collect();
                let mut k = 0;
                while k < order.len() {
                    let i = insts[order[k] as usize].take().expect("each once");
                    let g = match i.dst() {
                        Some(d) => w.of[d as usize].0,
                        None => stores.get(&(b, order[k])).copied().unwrap_or(NONE),
                    };
                    if g == NONE {
                        w.out.push(i);
                        k += 1;
                        continue;
                    }
                    let other = insts[order[k + 1] as usize].take().expect("each once");
                    let first = if w.groups[g as usize].at[0] == order[k] { i } else { other };
                    w.inst(f, g as usize, first);
                    k += 2;
                }
            }
        }
        // What goes to other blocks: the values of a group go together, as the last arguments.
        let mut term = std::mem::replace(&mut f.blocks[b as usize].term, Term::Exit(Op::I(0)));
        for Edge { to, args } in term.edges_mut() {
            let Some(groups) = variables.get(to) else { continue };
            for &g in groups {
                let at = w.groups[g].at.map(|p| (p - PARAM) as usize);
                args.push(w.take(f, at.map(|k| args[k])));
            }
            let gone: Vec<usize> = groups.iter().flat_map(|g| w.groups[*g].at).map(|p| (p - PARAM) as usize).collect();
            let mut k = 0;
            args.retain(|_| {
                k += 1;
                !gone.contains(&(k - 1))
            });
        }
        let block = &mut f.blocks[b as usize];
        block.term = term;
        block.insts = std::mem::take(&mut w.out);
    }
    for (b, groups) in variables {
        let gone: Vec<V> = groups.iter().flat_map(|g| w.groups[*g].lanes).collect();
        let params = &mut f.blocks[b as usize].params;
        params.retain(|p| !gone.contains(p));
        params.extend(groups.iter().map(|g| w.pair[*g]));
        for g in groups {
            f.is_pair(w.pair[g], w.groups[g].lanes);
        }
    }
}
