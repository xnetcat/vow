//! Loads on ARM64 of words that were stored a moment before. A processor hands such a word on from the store,
//! without waiting for the memory, and an Apple M4 does that at once for `ldr`, but only after some seven cycles for
//! `ldp`, also if `stp` wrote both words. So `a64opt.rs` makes no pair of two loads if one of the words
//!
//! - was stored earlier in the same block, or
//! - is stored in the innermost loop around the loads, so that the next round reads it: the length of a vector that
//!   grows, which `vec.push` reads together with its capacity.
//!
//! The next round may know the object by another value, since `vec.push` may have moved it. Therefore values that become each
//! other at jumps count as one here. Whether they are the same address does not matter for what the program does:
//! two loads instead of one are always right.

use crate::a64low::ArmOp;
use crate::mir::{Addr, BinOp, Cfg, Elem, Fun, Inst, Map, Op, B, NONE, V};
use crate::near::Groups;

/// A store further back in the block than this many instructions has reached the cache.
const WINDOW: usize = 100;
/// A store counts if it runs in at least one of so many rounds.
const RARE: u64 = 8;

/// What an address is counted from: the start of the memory, or a value.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum From {
    Memory,
    Value(V),
}

/// A store: its first byte, counted from what the address is counted from, how many bytes, and how often it runs.
type Stored = (i64, i64, u64);

/// Where a store is, and how many bytes it writes.
fn store(i: &Inst) -> Option<(&Addr, i64)> {
    match i {
        Inst::Store { wide, addr, .. } => Some((addr, Elem::of(*wide).bytes())),
        Inst::StoreAs { elem, addr, .. } => Some((addr, elem.bytes())),
        Inst::StoreShared { addr, .. } => Some((addr, Elem::Word.bytes())),
        _ => None,
    }
}

pub(crate) struct Recent {
    /// For each value that is another one and a constant: these.
    sums: Vec<Option<(From, i64)>>,
    groups: Groups,
    /// The groups with a value that is another one of them and a constant: an address that moves.
    moves: Vec<bool>,
    /// The stores of each innermost loop to addresses that do not move.
    stored: Map<(u32, From), Vec<Stored>>,
}

impl Recent {
    /// `None` if no block has two loads one after the other.
    pub(crate) fn new(f: &Fun, cfg: &Cfg, freq: &[u64]) -> Option<Recent> {
        let load = |i: &Inst| matches!(i, Inst::Load { .. });
        if !cfg.rpo.iter().any(|b| f.blocks[*b as usize].insts.windows(2).any(|w| load(&w[0]) && load(&w[1]))) {
            return None;
        }
        let nv = f.nv as usize;
        let mut r = Recent { sums: vec![None; nv], groups: Groups::new(f.nv), moves: vec![false; nv], stored: Map::default() };
        // A value comes before its uses in this order, but for what goes around a loop.
        for &b in &cfg.rpo {
            for i in &f.blocks[b as usize].insts {
                let (dst, of, k) = match i {
                    Inst::Arm { op: ArmOp::Memory, dst, .. } => {
                        r.sums[*dst as usize] = Some((From::Memory, 0));
                        continue;
                    }
                    Inst::Arm { op: ArmOp::Pointer, dst, args: [a, Op::I(k), ..] } => (dst, *a, *k),
                    // The start of the memory and an address in it.
                    Inst::Arm { op: ArmOp::Pointer, dst, args: [_, b, ..] } => (dst, *b, 0),
                    Inst::Bin { op: BinOp::Add, dst, a, b: Op::I(k) } => (dst, *a, *k),
                    Inst::Copy { dst, src } => (dst, *src, 0),
                    _ => continue,
                };
                if let Op::V(v) = of {
                    let (from, first) = r.value(v);
                    r.sums[*dst as usize] = Some((from, first.wrapping_add(k)));
                }
            }
        }
        let edges = || {
            let jumps = cfg.rpo.iter().flat_map(|b| f.blocks[*b as usize].term.edges());
            jumps.flat_map(|e| f.blocks[e.to as usize].params.iter().zip(&e.args)).filter_map(|(p, a)| match a {
                Op::V(v) => Some((*p, *v)),
                _ => None,
            })
        };
        for (p, v) in edges() {
            if let (From::Value(v), 0) = r.value(v) {
                r.groups.join(p, v);
            }
        }
        for (p, v) in edges() {
            // Another value and a constant is only another object, as after `vec.push` has moved a vector.
            if let (From::Value(v), k) = r.value(v) {
                let g = r.groups.of(p);
                r.moves[g as usize] |= k != 0 && r.groups.of(v) == g;
            }
        }
        for &b in &cfg.rpo {
            let l = cfg.loop_of[b as usize];
            for (addr, bytes) in f.blocks[b as usize].insts.iter().filter(|_| l != NONE).filter_map(store) {
                if let Some((from, at)) = r.address(addr) {
                    if let Some(from) = r.stays(from) {
                        r.stored.entry((l, from)).or_default().push((at, bytes, freq[b as usize]));
                    }
                }
            }
        }
        Some(r)
    }

    fn value(&self, v: V) -> (From, i64) {
        self.sums[v as usize].unwrap_or((From::Value(v), 0))
    }

    /// What this address is counted from, and how far it is from there, if it is a value and a constant.
    fn address(&self, a: &Addr) -> Option<(From, i64)> {
        let of = |o: Op| match o {
            Op::V(v) => self.value(v),
            _ => (From::Memory, 0),
        };
        let (from, at) = match (of(a.base), a.index) {
            (from, Op::I(0)) => from,
            ((From::Memory, k), index @ Op::V(_)) if a.shift == 0 => {
                let (from, at) = of(index);
                (from, at.wrapping_add(k))
            }
            _ => return None,
        };
        Some((from, at.wrapping_add(a.disp)))
    }

    /// The group of a value, if it does not move.
    fn stays(&mut self, from: From) -> Option<From> {
        let From::Value(v) = from else { return Some(from) };
        let g = self.groups.of(v);
        (!self.moves[g as usize]).then_some(From::Value(g))
    }

    /// Whether one of the two words at `low`, which instruction `k` of the block `b` and the one behind it load, was
    /// stored shortly before.
    pub(crate) fn stored(&mut self, f: &Fun, cfg: &Cfg, freq: &[u64], b: B, k: usize, low: &Addr) -> bool {
        let Some((from, at)) = self.address(low) else { return false };
        let meets = |to: i64, bytes: i64| to < at.saturating_add(16) && at < to.saturating_add(bytes);
        let before = &f.blocks[b as usize].insts[k.saturating_sub(WINDOW)..k];
        let here = |i: &Inst| {
            let (addr, bytes) = store(i)?;
            let (other, to) = self.address(addr)?;
            Some(other == from && meets(to, bytes))
        };
        if before.iter().any(|i| here(i) == Some(true)) {
            return true;
        }
        let Some(from) = self.stays(from) else { return false };
        let often = freq[b as usize] / RARE;
        let around = self.stored.get(&(cfg.loop_of[b as usize], from));
        around.into_iter().flatten().any(|(to, bytes, runs)| *runs >= often && meets(*to, *bytes))
    }
}
