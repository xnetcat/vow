//! Four floats of 32 bits at a time in straight-line code: what `slp.rs` does with pairs of 64 bits, for the values that
//! `single.rs` keeps with 32 bits, and behind that pass, as only it knows them.
//!
//! A group begins with four stores next to each other. From there the operands are looked at four at a time ([`Shorts::four`]): four
//! results of one operation are the result of one instruction, four loads next to each other are one load, and anything else is put
//! together from its numbers ([`SingleOp::Zip`]). The new instructions stand beside the old ones. Those that nothing needs any more are
//! what is saved ([`Shorts::saved`]), and if that is not more than what is new, everything stays as it was.
//!
//! # Why the results are the same
//!
//! - Each lane does what the scalar instruction did, with the same operands and rounded once.
//! - A group is computed where the last of its members was. All of them are in one block, and the operands of a member stand in front
//!   of it, so they stand in front of that place too.
//! - The stores move to the last one of the four, and the loads to the last one of theirs. Nothing between the first and the last may write
//!   there, or for the stores read there ([`Shorts::still`]): `mopt::apart` has to know it, and nothing in between may be a call.
//! - Sixteen bytes are those of four accesses that the program makes anyway.

use crate::mir::{Addr, Class, Elem, FBinOp, FUnOp, Fun, Inst, Map, Op, WideOp, B, V};
use crate::mopt::apart;
use crate::simd::lanewise::Lanewise;
use crate::single::SingleOp;
use vow_ir::{Lanes, SimdOp};

/// The most groups that grow from four stores, and the most instructions between the members of one.
const MAX_TREE: usize = 64;
const MAX_FAR: u32 = 4000;

/// Costs in halves of what an addition takes, as in `slp.rs`.
fn cost(i: &Inst, arm64: bool) -> i64 {
    match i {
        Inst::LoadAs { .. } => 1,
        Inst::Single { op: SingleOp::Bin(FBinOp::Div), .. } => 6,
        Inst::Single { op: SingleOp::Un(FUnOp::Sqrt), .. } => 8,
        Inst::Single { op: SingleOp::Bin(FBinOp::Min | FBinOp::Max), .. } if !arm64 => 8,
        _ => 2,
    }
}

type Four = [Op; 4];

/// A place in a block: behind this instruction, or with [`HEAD`] in front of all.
type At = (B, u32);
const HEAD: u32 = u32::MAX;

#[derive(Clone, Debug)]
enum How {
    /// What the four instructions compute that end at this place: the groups of the operands.
    Op(At, SingleOp, usize, Option<usize>),
    Load(At, Addr),
    /// One number four times.
    Splat(Op),
    Const([u64; 2]),
    /// From four numbers.
    Zip(Four),
}

struct Shorts<'a> {
    f: &'a Fun,
    arm64: bool,
    /// Where each value is defined, or [`HEAD`].
    def: Vec<At>,
    /// The instructions that use it, and [`HEAD`] for the end of a block.
    users: Vec<Vec<At>>,
    /// The stores of one float that stay as they are.
    alone: Vec<At>,
    /// The instructions that nothing needs any more.
    dead: Set,
    /// The groups that begin with the stores looked at, and which one gives four values.
    tree: Vec<(Four, How)>,
    known: Map<Four, usize>,
    /// The new instructions, their results, and where what is computed once is.
    new: Map<At, Vec<Inst>>,
    classes: Vec<Class>,
    made: Map<Four, (V, At)>,
}

type Set = std::collections::HashSet<At, std::hash::BuildHasherDefault<crate::mir::Mix>>;

/// Puts groups of four into `f`. `true`: something changed, and there are instructions that nothing needs.
pub(crate) fn run(f: &mut Fun, arm64: bool) -> bool {
    let single = |i: &&Inst| matches!(i, Inst::StoreAs { elem: Elem::Single, .. });
    if !f.blocks.iter().any(|b| b.insts.iter().filter(single).nth(3).is_some()) {
        return false;
    }
    let mut s = Shorts::new(f, arm64);
    let mut gone = Set::default();
    for b in 0..f.blocks.len() as B {
        for at in s.seeds(b) {
            if at.iter().all(|k| !gone.contains(&(b, *k))) && s.take(b, at) {
                gone.extend(at.map(|k| (b, k)));
            }
        }
    }
    let Shorts { mut new, classes, .. } = s;
    if gone.is_empty() {
        return false;
    }
    classes.into_iter().for_each(|c| {
        f.fresh_of(c);
    });
    for (b, block) in (0..).zip(&mut f.blocks) {
        let old = std::mem::take(&mut block.insts);
        block.insts.extend(new.remove(&(b, HEAD)).into_iter().flatten());
        for (k, i) in (0..).zip(old) {
            if !gone.contains(&(b, k)) {
                block.insts.push(i);
            }
            block.insts.extend(new.remove(&(b, k)).into_iter().flatten());
        }
    }
    true
}

impl Shorts<'_> {
    fn new(f: &Fun, arm64: bool) -> Shorts<'_> {
        let mut def = vec![(0, HEAD); f.nv as usize];
        let mut users = vec![Vec::new(); f.nv as usize];
        let mut alone = Vec::new();
        for (b, block) in (0..).zip(&f.blocks) {
            block.params.iter().for_each(|p| def[*p as usize] = (b, HEAD));
            for (k, i) in (0..).zip(&block.insts) {
                i.defs(|v| def[v as usize] = (b, k));
                i.uses(|v| users[v as usize].push((b, k)));
                if matches!(i, Inst::StoreAs { elem: Elem::Single | Elem::F32, .. }) {
                    alone.push((b, k));
                }
            }
            block.term.uses(|v| users[v as usize].push((b, HEAD)));
        }
        let (tree, known, new, made) = (Vec::new(), Map::default(), Map::default(), Map::default());
        Shorts { f, arm64, def, users, alone, dead: Set::default(), tree, known, new, classes: Vec::new(), made }
    }

    fn inst(&self, (b, k): At) -> Option<&Inst> {
        self.f.blocks[b as usize].insts.get(k as usize)
    }

    fn inst_of(&self, o: Op) -> Option<&Inst> {
        let Op::V(v) = o else { return None };
        self.inst(self.def[v as usize])
    }

    /// Four stores next to each other in block `b`, in the order of their addresses. Two such lists may share members.
    fn seeds(&self, b: B) -> Vec<[u32; 4]> {
        let mut all: Vec<(&Addr, u32)> = Vec::new();
        for (k, i) in (0..).zip(&self.f.blocks[b as usize].insts) {
            if let Inst::StoreAs { elem: Elem::Single, addr, .. } = i {
                all.push((addr, k));
            }
        }
        let place = |a: &Addr| (a.base, a.index, a.shift);
        // Those of one place together, in the order in which the places come. Where an address comes again, as in a loop that is written
        // out, a new list begins.
        let mut lists: Vec<(&Addr, Vec<i64>)> = Vec::new();
        let mut key: Vec<(usize, i64, u32)> = Vec::with_capacity(all.len());
        for (a, k) in all {
            let n = match lists.iter().rposition(|(x, _)| place(x) == place(a)) {
                Some(n) if !lists[n].1.contains(&a.disp) => n,
                _ => {
                    lists.push((a, Vec::new()));
                    lists.len() - 1
                }
            };
            lists[n].1.push(a.disp);
            key.push((n, a.disp, k));
        }
        key.sort_unstable();
        key.windows(4)
            .filter(|w| (0..).zip(*w).all(|(n, x)| x.0 == w[0].0 && Some(x.1) == w[0].1.checked_add(4 * n)))
            .map(|w| std::array::from_fn(|n| w[n].2))
            .collect()
    }

    /// Whether the accesses `at`, which are at four numbers from `addr` on, may all be done where the last of them is.
    fn still(&self, b: B, at: [u32; 4], addr: &Addr) -> bool {
        let (from, to) = (at.iter().min().copied().unwrap_or(0), at.iter().max().copied().unwrap_or(0));
        let all = &self.f.blocks[b as usize].insts;
        let stores = all[from as usize].effect();
        to - from <= MAX_FAR
            && (from..to).filter(|k| !at.contains(k)).all(|k| {
                let i = &all[k as usize];
                match i.access() {
                    // As one access of 16 bytes.
                    Some((a, e)) => !(stores || i.effect()) || apart(addr, Elem::Pair, a, e),
                    None => i.pure(),
                }
            })
    }

    /// Makes one store of the four `at`, if that saves something.
    fn take(&mut self, b: B, at: [u32; 4]) -> bool {
        let all = &self.f.blocks[b as usize].insts;
        let mut values = [Op::I(0); 4];
        let mut addr = None;
        for (v, k) in values.iter_mut().zip(at) {
            let Inst::StoreAs { addr: a, val, .. } = &all[k as usize] else { return false };
            *v = *val;
            addr = addr.or(Some(*a));
        }
        let Some(addr) = addr else { return false };
        if !self.still(b, at, &addr) {
            return false;
        }
        self.tree.clear();
        self.known.clear();
        let before = self.alone.len();
        self.alone.retain(|p| p.0 != b || !at.contains(&p.1));
        let top = self.four(values);
        let (cost, dead) = self.balance(b, at);
        if cost >= 0 {
            self.alone.extend(at.map(|k| (b, k)));
            debug_assert_eq!(self.alone.len(), before);
            return false;
        }
        self.dead = dead;
        let to = (b, at.into_iter().max().unwrap_or(0));
        let val = Op::V(self.write(top, to));
        self.put(to, Inst::StoreAs { elem: Elem::Pair, addr, val });
        true
    }

    /// The group that gives these values.
    fn four(&mut self, of: Four) -> usize {
        if let Some(g) = self.known.get(&of) {
            return *g;
        }
        let how = self.how(of);
        self.tree.push((of, how));
        self.known.insert(of, self.tree.len() - 1);
        self.tree.len() - 1
    }

    fn how(&mut self, of: Four) -> How {
        if let [Op::F(a), Op::F(b), Op::F(c), Op::F(d)] = of {
            return How::Const([a | b << 32, c | d << 32]);
        }
        if of[1..].iter().all(|o| *o == of[0]) {
            return How::Splat(of[0]);
        }
        self.group(of).unwrap_or(How::Zip(of))
    }

    /// Four values that one instruction can compute.
    fn group(&mut self, of: Four) -> Option<How> {
        if self.tree.len() >= MAX_TREE {
            return None;
        }
        let mut at = [0; 4];
        let mut b = None;
        for (n, o) in of.into_iter().enumerate() {
            let Op::V(v) = o else { return None };
            let (block, k) = self.def[v as usize];
            if k == HEAD || *b.get_or_insert(block) != block || at[..n].contains(&k) {
                return None;
            }
            at[n] = k;
        }
        let b = b?;
        let last = (b, at.into_iter().max()?);
        let insts: [&Inst; 4] = [self.inst((b, at[0]))?, self.inst((b, at[1]))?, self.inst((b, at[2]))?, self.inst((b, at[3]))?];
        match insts[0] {
            Inst::LoadAs { elem: Elem::Single, addr, .. } => {
                let next =
                    |(n, i): (usize, &&Inst)| matches!(i, Inst::LoadAs { elem: Elem::Single, addr: a, .. } if self.follows(addr, a, n));
                // A processor that has just written the numbers one by one waits before it can read them together.
                let waits = self.alone.iter().any(|p| {
                    let access = self.inst(*p).and_then(Inst::access);
                    access.is_some_and(|(a, e)| {
                        (a.base, a.index, a.shift) == (addr.base, addr.index, addr.shift) && !apart(addr, Elem::Pair, a, e)
                    })
                });
                (insts.iter().enumerate().all(next) && !waits && self.still(b, at, addr)).then_some(How::Load(last, *addr))
            }
            Inst::Single { op: op @ (SingleOp::Bin(_) | SingleOp::Un(_)), .. } => {
                let (op, mut x, mut y) = (*op, [Op::I(0); 4], [Op::I(0); 4]);
                for (n, i) in insts.into_iter().enumerate() {
                    let Inst::Single { op: o, a, b, .. } = i else { return None };
                    if *o != op {
                        return None;
                    }
                    (x[n], y[n]) = (*a, *b);
                    let near = |p: Op, q: Op| self.alike(p, q, n);
                    if n > 0 && op.commutes() && near(x[0], *b) + near(y[0], *a) > near(x[0], *a) + near(y[0], *b) {
                        (x[n], y[n]) = (*b, *a);
                    }
                }
                let first = self.four(x);
                let second = op.two().then(|| self.four(y));
                Some(How::Op(last, op, first, second))
            }
            _ => None,
        }
    }

    /// Whether `b` is `n` floats behind `a`.
    fn follows(&self, a: &Addr, b: &Addr, n: usize) -> bool {
        a.disp.checked_add(4 * n as i64).is_some_and(|disp| Addr { disp, ..*a } == *b)
    }

    /// How well `q` goes into lane `n` of a group that has `p` in lane 0.
    fn alike(&self, p: Op, q: Op, n: usize) -> u32 {
        match (self.inst_of(p), self.inst_of(q)) {
            _ if p == q => 3,
            (Some(Inst::LoadAs { addr: a, .. }), Some(Inst::LoadAs { addr: b, .. })) => 3 * u32::from(self.follows(a, b, n)),
            (Some(Inst::Single { op: a, .. }), Some(Inst::Single { op: b, .. })) => 2 * u32::from(a == b),
            (None, None) => u32::from(matches!((p, q), (Op::F(_), Op::F(_)))),
            _ => 0,
        }
    }

    /// What the groups cost more than the instructions that nothing needs behind them, and which those are.
    fn balance(&self, b: B, at: [u32; 4]) -> (i64, Set) {
        let mut dead = self.dead.clone();
        dead.extend(at.map(|k| (b, k)));
        let mut sum = 2 - 8;
        let mut needed: Vec<Op> = Vec::new();
        let mut members: Vec<(At, V)> = Vec::new();
        for (of, how) in &self.tree {
            sum += match how {
                _ if self.made.contains_key(of) => 0,
                How::Splat(_) => 4,
                How::Const(_) => 1,
                // On x86-64 a scalar instruction takes a number from memory as its operand, and this has to read it first.
                How::Zip(_) => {
                    if self.arm64 {
                        6
                    } else {
                        8
                    }
                }
                How::Load(..) => 2,
                How::Op(..) => self.inst_of(of[0]).map_or(0, |i| cost(i, self.arm64)),
            };
            match how {
                How::Splat(_) | How::Zip(_) => needed.extend(of),
                How::Load(..) | How::Op(..) => {
                    members.extend(of.iter().filter_map(|o| if let Op::V(v) = o { Some((self.def[*v as usize], *v)) } else { None }))
                }
                How::Const(_) => {}
            }
        }
        members.sort_unstable();
        members.dedup();
        // Once from the back is enough within a block.
        loop {
            let count = dead.len();
            for (p, v) in members.iter().rev() {
                if !dead.contains(p) && !needed.contains(&Op::V(*v)) && self.users[*v as usize].iter().all(|u| dead.contains(u)) {
                    dead.insert(*p);
                    sum -= self.inst(*p).map_or(0, |i| cost(i, self.arm64));
                }
            }
            if dead.len() == count {
                return (sum, dead);
            }
        }
    }

    fn fresh(&mut self, c: Class) -> V {
        self.classes.push(c);
        self.f.nv + self.classes.len() as V - 1
    }

    fn put(&mut self, at: At, i: Inst) {
        self.new.entry(at).or_default().push(i);
    }

    fn zip(&mut self, at: At, a: Op, b: Op) -> Op {
        let [a, b] = [a, b].map(|o| match o {
            Op::F(bits) => {
                let dst = self.fresh(Class::Float);
                self.put(at, Inst::FConst { dst, bits });
                Op::V(dst)
            }
            o => o,
        });
        let dst = self.fresh(Class::Float);
        self.put(at, Inst::Single { op: SingleOp::Zip, dst, a, b });
        Op::V(dst)
    }

    /// The register with group `g`. `user`: where it is used first.
    fn write(&mut self, g: usize, user: At) -> V {
        let (of, how) = self.tree[g].clone();
        if let Some((v, (b, k))) = self.made.get(&of) {
            // A number that is spread out where it is used may be there too late for this one. (If that is in another block, it is the one
            // of the number, which comes before this one.)
            if !matches!(how, How::Splat(_)) || *b != user.0 || k.wrapping_add(1) <= user.1.wrapping_add(1) {
                return *v;
            }
        }
        let none = Op::I(0);
        let (v, at) = match how {
            How::Zip([a, b, c, d]) => {
                let (a, b) = (self.zip(user, a, b), self.zip(user, c, d));
                let dst = self.fresh(Class::Pair);
                self.put(user, Inst::Wide { op: WideOp::Join(Class::Float), dst, a, b });
                return dst;
            }
            How::Const([x, y]) => {
                let dst = self.fresh(Class::Pair);
                self.put(user, Inst::Wide { op: WideOp::Const(x, y), dst, a: none, b: none });
                return dst;
            }
            How::Splat(o) => {
                // One from another block next to the number, as this one may be in a loop.
                let at = match o {
                    Op::V(v) if self.def[v as usize].0 != user.0 => self.def[v as usize],
                    _ => user,
                };
                let a = self.zip(at, o, o);
                let dst = self.fresh(Class::Pair);
                self.put(at, Inst::Wide { op: WideOp::Splat(Class::Float), dst, a, b: none });
                (dst, at)
            }
            How::Load(at, addr) => {
                let dst = self.fresh(Class::Pair);
                self.put(at, Inst::LoadAs { elem: Elem::Pair, dst, addr });
                (dst, at)
            }
            How::Op(at, op, a, b) => {
                let a = Op::V(self.write(a, at));
                let b = b.map(|b| Op::V(self.write(b, at)));
                let (act, lanes, b) = match op {
                    SingleOp::Un(op @ (FUnOp::Neg | FUnOp::Abs)) => {
                        let sign = 0x8000_0000_8000_0000;
                        let (act, bits) = if op == FUnOp::Neg { (SimdOp::Xor, sign) } else { (SimdOp::And, !sign) };
                        let mask = self.fresh(Class::Pair);
                        self.put(at, Inst::Wide { op: WideOp::Const(bits, bits), dst: mask, a: none, b: none });
                        (act, Lanes::I64, Op::V(mask))
                    }
                    SingleOp::Un(_) => (SimdOp::Sqrt, Lanes::F32, none),
                    SingleOp::Bin(op) => {
                        let act = match op {
                            FBinOp::Add => SimdOp::Add,
                            FBinOp::Sub => SimdOp::Sub,
                            FBinOp::Mul => SimdOp::Mul,
                            FBinOp::Div => SimdOp::Div,
                            FBinOp::Min => SimdOp::Min,
                            FBinOp::Max => SimdOp::Max,
                        };
                        (act, Lanes::F32, b.expect("the second operand"))
                    }
                    _ => unreachable!("not in a group"),
                };
                let dst = self.fresh(Class::Pair);
                self.put(at, Inst::Lanes { op: Lanewise::ir(act, lanes, false), dst, args: [a, b, none] });
                (dst, at)
            }
        };
        self.made.insert(of, (v, at));
        v
    }
}
