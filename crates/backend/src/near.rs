//! Values that are only addresses. The memory starts at [`HEAP`], which is part of each access as a
//! displacement of four bytes: `mov rax, [rbx + 0x20000008]`. In a large loop that is a good part of the
//! code, and the processor has to fetch and decode all of it. So a value that is mostly the base of
//! accesses holds the address in the process instead (`rbx + HEAP`), and an access needs a displacement of
//! one byte or none.
//!
//! That costs nothing where the value is a sum or a constant, as those take the constant along, and an
//! addition where it comes from elsewhere (a load, a parameter), or where something else than an access
//! needs it. Values that become each other at jumps are treated alike. The pass is for x86-64 only, runs
//! when all else is done, and only without bounds checks, which look at the addresses.

use crate::mir::{Addr, BinOp, Cfg, Class, Fun, Inst, Op, Term, V};
use crate::x86opt::HEAP;

/// What is chosen changes what others would bring.
const ROUNDS: usize = 3;
/// What an additional instruction costs, in accesses that become shorter by three bytes. With 4, `queens`,
/// which passes its arrays down a recursion, took 7% more cycles; from 8 on it takes as many as before.
const ADDITION: i64 = 8;
/// A sum with a longer constant.
const LONGER: i64 = 1;

const BASE: i64 = HEAP as i64;

/// The values that become each other at jumps, by one of them.
pub(crate) struct Groups(Vec<V>);

impl Groups {
    /// `n` values, each on its own.
    pub(crate) fn new(n: u32) -> Groups {
        Groups((0..n).collect())
    }

    pub(crate) fn of(&mut self, v: V) -> V {
        let mut v = v;
        while self.0[v as usize] != v {
            let up = self.0[v as usize];
            self.0[v as usize] = self.0[up as usize];
            v = up;
        }
        v
    }

    pub(crate) fn join(&mut self, a: V, b: V) {
        let (a, b) = (self.of(a), self.of(b));
        self.0[a.max(b) as usize] = a.min(b);
    }
}

/// The address of an access to the memory.
pub(crate) fn access(i: &mut Inst) -> Option<&mut Addr> {
    match i {
        Inst::Load { addr, .. }
        | Inst::LoadAs { addr, .. }
        | Inst::Store { addr, .. }
        | Inst::StoreAs { addr, .. }
        | Inst::LoadShared { addr, .. }
        | Inst::StoreShared { addr, .. }
        | Inst::BinMem { addr, .. }
        | Inst::Update { addr, .. }
        | Inst::FBinMem { addr, .. } => Some(addr),
        _ => None,
    }
}

/// What a sum adds: two values, one of them maybe scaled, and a constant.
fn sum(i: &Inst) -> Option<(V, Addr)> {
    match i {
        Inst::Lea { dst, addr } => Some((*dst, *addr)),
        Inst::Bin { op: BinOp::Add, dst, a, b } => Some((*dst, Addr { base: *a, index: *b, shift: 0, disp: 0 }.normal())),
        Inst::Copy { dst, src } if !matches!(src, Op::F(_)) => Some((*dst, Addr::of(*src))),
        Inst::Const { dst, val } => Some((*dst, Addr::of(Op::I(*val)))),
        _ => None,
    }
}

/// The values in an address that can take the constant along.
fn plain(a: &Addr) -> impl Iterator<Item = V> {
    let index = if a.shift == 0 { a.index } else { Op::I(0) };
    [a.base, index].into_iter().filter_map(|o| if let Op::V(v) = o { Some(v) } else { None })
}

/// The one that cannot, as it is scaled.
fn scaled(a: &Addr) -> Option<V> {
    if let (Op::V(v), true) = (a.index, a.shift > 0) {
        Some(v)
    } else {
        None
    }
}

fn short(disp: i64) -> i64 {
    i64::from(i8::try_from(disp).is_ok())
}

/// Whether the constant can still change by that of two values, for an instruction or an access.
fn room(disp: i64) -> bool {
    (i64::from(i32::MIN) + 3 * BASE..i64::from(i32::MAX) - 2 * BASE).contains(&disp)
}

/// Whether anything changed.
fn round(f: &mut Fun, cfg: &Cfg, freq: &[u64]) -> bool {
    let mut groups = Groups::new(f.nv);
    for &b in &cfg.rpo {
        let term = &f.blocks[b as usize].term;
        if !matches!(term, Term::Jmp(_)) && term.edges().any(|e| !e.args.is_empty()) {
            debug_assert!(false, "the edges are split");
            return false;
        }
        for e in term.edges() {
            for (p, a) in f.blocks[e.to as usize].params.iter().zip(&e.args) {
                if let Op::V(v) = a {
                    groups.join(*p, *v);
                }
            }
        }
    }
    // What it brings for each group, and which ones have the two values of one address.
    let mut gain = vec![0i64; f.nv as usize];
    let mut never = vec![false; f.nv as usize];
    let mut together: Vec<(V, V)> = Vec::new();
    for &b in &cfg.rpo {
        let w = i64::try_from(freq[b as usize]).unwrap_or(i64::MAX).min(1 << 32);
        let block = &mut f.blocks[b as usize];
        for i in &mut block.insts {
            if let Some((dst, addr)) = sum(i) {
                let far = !room(addr.disp);
                for v in plain(&addr).chain([dst]) {
                    never[groups.of(v) as usize] |= far;
                }
                gain[groups.of(dst) as usize] -= LONGER * w;
                if let Some(v) = scaled(&addr) {
                    gain[groups.of(v) as usize] -= ADDITION * w;
                }
                continue;
            }
            if let Some(addr) = access(i) {
                let far = !room(addr.disp);
                let mut two = None;
                for v in plain(addr) {
                    let g = groups.of(v);
                    never[g as usize] |= far;
                    gain[g as usize] += w * (short(addr.disp) - short(addr.disp + BASE));
                    if let Some(first) = two.replace(g) {
                        together.push((first, g));
                    }
                }
                if let Some(v) = scaled(addr) {
                    gain[groups.of(v) as usize] -= ADDITION * w;
                }
                if let Inst::Store { val: Op::V(v), .. }
                | Inst::StoreAs { val: Op::V(v), .. }
                | Inst::StoreShared { val: Op::V(v), .. }
                | Inst::Update { val: Op::V(v), .. }
                | Inst::BinMem { a: Op::V(v), .. } = i
                {
                    gain[groups.of(*v) as usize] -= ADDITION * w;
                }
            } else {
                i.uses(|v| gain[groups.of(v) as usize] -= ADDITION * w);
            }
            i.defs(|v| gain[groups.of(v) as usize] -= ADDITION * w);
        }
        block.term.own_ops(|o, _| {
            if let Op::V(v) = o {
                gain[groups.of(v) as usize] -= ADDITION * w;
            }
        });
        if let Term::Jmp(e) = &block.term {
            let (to, args) = (e.to, e.args.clone());
            for (p, a) in f.blocks[to as usize].params.iter().zip(&args) {
                if let Op::I(k) = a {
                    gain[groups.of(*p) as usize] -= LONGER * w;
                    never[groups.of(*p) as usize] |= !room(*k);
                }
            }
        }
    }
    for p in &f.params {
        let g = groups.of(*p) as usize;
        gain[g] -= ADDITION * i64::try_from(freq[0]).unwrap_or(i64::MAX).min(1 << 32);
        never[g] |= !cfg.preds[0].is_empty();
    }
    let mut good: Vec<V> = (0..f.nv).filter(|v| gain[*v as usize] > 0 && !never[*v as usize] && f.class(*v) == Class::Int).collect();
    good.sort_by_key(|g| std::cmp::Reverse(gain[*g as usize]));
    let mut chosen = vec![false; f.nv as usize];
    for g in good {
        // Two of them in one address: one is enough, and the next round knows that.
        chosen[g as usize] =
            !together.iter().any(|(a, b)| a == b && *a == g || *a == g && chosen[*b as usize] || *b == g && chosen[*a as usize]);
    }
    if !chosen.iter().any(|c| *c) {
        return false;
    }
    let mut moved: Vec<bool> = (0..f.nv).map(|v| chosen[groups.of(v) as usize]).collect();
    apply(f, cfg, &mut moved);
    true
}

/// The values that are `moved` are `HEAP` more than they were.
fn apply(f: &mut Fun, cfg: &Cfg, moved: &mut Vec<bool>) {
    let by = |moved: &[bool], a: &Addr| plain(a).filter(|v| moved[*v as usize]).count() as i64 * BASE;
    let lea = |dst: V, from: V, disp: i64| Inst::Lea { dst, addr: Addr { base: Op::V(from), index: Op::I(0), shift: 0, disp } };
    let fresh = |f: &mut Fun, moved: &mut Vec<bool>| {
        moved.push(false);
        f.fresh()
    };
    let mut start = Vec::new();
    for k in 0..f.params.len() {
        let p = f.params[k];
        if moved[p as usize] {
            f.params[k] = fresh(f, moved);
            start.push(lea(p, f.params[k], BASE));
        }
    }
    for &b in &cfg.rpo {
        let insts = std::mem::take(&mut f.blocks[b as usize].insts);
        let mut out = if b == 0 { std::mem::take(&mut start) } else { Vec::new() };
        out.reserve(insts.len());
        for mut i in insts {
            let mut before = Vec::new();
            let mut needed = |f: &mut Fun, moved: &mut Vec<bool>, o: &mut Op| {
                if let Op::V(v) = *o {
                    if moved[v as usize] {
                        let t = fresh(f, moved);
                        before.push(lea(t, v, -BASE));
                        *o = Op::V(t);
                    }
                }
            };
            if let Some((dst, mut addr)) = sum(&i) {
                let more = i64::from(moved[dst as usize]) * BASE - by(moved, &addr);
                let index = addr.index;
                if addr.shift > 0 {
                    needed(f, moved, &mut addr.index);
                }
                if more != 0 || index != addr.index {
                    let addr = Addr { disp: addr.disp + more, ..addr };
                    i = match (addr.base, addr.index) {
                        (Op::I(_), Op::I(_)) => Inst::Const { dst, val: addr.disp },
                        (a, Op::I(_)) if addr.disp != 0 => Inst::Bin { op: BinOp::Add, dst, a, b: Op::I(addr.disp) },
                        (src, Op::I(_)) => Inst::Copy { dst, src },
                        _ => Inst::Lea { dst, addr },
                    };
                }
                out.append(&mut before);
                out.push(i);
                continue;
            }
            if let Some(addr) = access(&mut i) {
                addr.disp -= by(moved, addr);
                if addr.shift > 0 {
                    needed(f, moved, &mut addr.index);
                }
                if let Inst::Store { val: o, .. }
                | Inst::StoreAs { val: o, .. }
                | Inst::StoreShared { val: o, .. }
                | Inst::Update { val: o, .. }
                | Inst::BinMem { a: o, .. } = &mut i
                {
                    needed(f, moved, o);
                }
            } else {
                i.ops_mut(|o| needed(f, moved, o));
            }
            out.append(&mut before);
            let mut after = Vec::new();
            i.defs_mut(|d| {
                if moved[*d as usize] {
                    let v = std::mem::replace(d, fresh(f, moved));
                    after.push(lea(v, *d, BASE));
                }
            });
            out.push(i);
            out.append(&mut after);
        }
        let mut term = std::mem::replace(&mut f.blocks[b as usize].term, Term::Ret(Vec::new()));
        if let Term::Jmp(e) = &mut term {
            for (p, a) in f.blocks[e.to as usize].params.iter().zip(&mut e.args) {
                if let (Op::I(k), true) = (&mut *a, moved[*p as usize]) {
                    *k += BASE;
                }
            }
        } else {
            term.ops_mut(|o| {
                if let Op::V(v) = *o {
                    if moved[v as usize] {
                        let t = fresh(f, moved);
                        out.push(lea(t, v, -BASE));
                        *o = Op::V(t);
                    }
                }
            });
        }
        let block = &mut f.blocks[b as usize];
        (block.insts, block.term) = (out, term);
    }
    for b in &cfg.rpo {
        for p in f.blocks[*b as usize].params.clone().into_iter().filter(|p| moved[*p as usize]) {
            f.is_sum(p, &[(Op::V(p), 1), (Op::I(BASE), 1)]);
        }
    }
}

pub(crate) fn run(f: &mut Fun, cfg: &Cfg, freq: &[u64]) {
    if cfg.loops.is_empty() {
        return;
    }
    for _ in 0..ROUNDS {
        if !round(f, cfg, freq) {
            break;
        }
        crate::mopt::check(f, "near");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Cond, Edge, B};

    fn at(base: V, disp: i64) -> Addr {
        Addr { base: Op::V(base), index: Op::I(0), shift: 0, disp }
    }

    fn load(dst: V, addr: Addr) -> Inst {
        Inst::Load { wide: true, dst, addr }
    }

    /// `loop (p = first) { insts; continue(next) }` for the parameter `first` 0, `p` 1 and `next` 2; 5 is a parameter, too.
    fn walk(insts: Vec<Inst>, next: Op, last: Vec<Op>) -> Fun {
        let mut f = Fun::default();
        f.nv = 12;
        f.params = vec![0, 5];
        let to = |to: B, args: Vec<Op>| Edge { to, args };
        f.add_block(Vec::new(), Vec::new(), Term::Jmp(to(1, vec![Op::V(0)])));
        f.add_block(vec![1], insts, Term::Br { cond: Cond::cmp(Cc::L, Op::V(3), Op::I(9)), t: to(2, Vec::new()), f: to(3, Vec::new()) });
        f.add_block(Vec::new(), Vec::new(), Term::Jmp(to(1, vec![next])));
        f.add_block(Vec::new(), Vec::new(), Term::Ret(last));
        f
    }

    fn after(mut f: Fun) -> Fun {
        let cfg = Cfg::new(&f);
        run(&mut f, &cfg, &[16, 4096, 4096, 16]);
        f
    }

    fn displacements(f: &Fun) -> Vec<i64> {
        let mut insts: Vec<Inst> = f.blocks.iter().flat_map(|b| b.insts.clone()).collect();
        // As they are in the instruction.
        insts.iter_mut().filter_map(|i| access(i).map(|a| a.disp + BASE)).collect()
    }

    fn next() -> Inst {
        Inst::Bin { op: BinOp::Add, dst: 2, a: Op::V(1), b: Op::I(32) }
    }

    #[test]
    fn a_pointer_holds_the_address_in_the_process() {
        let f = after(walk(vec![load(3, at(1, 8)), load(4, at(1, 16)), next()], Op::V(2), vec![Op::V(1)]));
        assert_eq!(displacements(&f), [8, 16]);
        // Made once in front of the loop, taken back once behind it, and nothing more in it.
        assert_eq!([0, 1, 2, 3].map(|b| f.blocks[b].insts.len()), [1, 3, 0, 1]);
        assert_eq!(f.blocks[1].insts[2], next());
        let Inst::Lea { dst: 0, addr } = &f.blocks[0].insts[0] else { panic!("{:?}", f.blocks[0]) };
        assert_eq!((addr.base, addr.disp), (Op::V(f.params[0]), BASE));
        let Inst::Lea { dst, addr } = &f.blocks[3].insts[0] else { panic!("{:?}", f.blocks[3]) };
        assert_eq!(*addr, at(1, -BASE));
        assert!(matches!(&f.blocks[3].term, Term::Ret(v) if *v == [Op::V(*dst)]));
    }

    #[test]
    fn sums_and_constants_take_the_address_along() {
        let sum = Inst::Lea { dst: 2, addr: Addr { base: Op::V(5), index: Op::V(3), shift: 0, disp: 24 } };
        let f = after(walk(vec![load(3, at(1, 8)), load(4, at(1, 16)), sum], Op::V(2), Vec::new()));
        assert_eq!(displacements(&f), [8, 16]);
        assert!(f.blocks[1].insts.iter().any(|i| matches!(i, Inst::Lea { dst: 2, addr } if addr.disp == 24 + BASE)));
        let f = after(walk(vec![load(3, at(1, 8)), load(4, at(1, 16))], Op::I(640), Vec::new()));
        assert_eq!(displacements(&f), [8, 16]);
        assert!(matches!(&f.blocks[2].term, Term::Jmp(e) if e.args == [Op::I(640 + BASE)]));
    }

    #[test]
    fn a_pointer_stays_a_number_where_that_is_cheaper() {
        let loads = || vec![load(3, at(1, 8)), load(4, at(1, 16))];
        let with = |more: Vec<Inst>| loads().into_iter().chain(more).collect::<Vec<_>>();
        let store = Inst::Store { wide: true, addr: at(5, 1000), val: Op::V(1) };
        for (why, insts, to) in [
            ("comes from a load", with(vec![load(2, at(3, 0))]), Op::V(2)),
            ("is stored", with(vec![next(), store]), Op::V(2)),
            ("is far from what is read", vec![load(3, at(1, 800)), load(4, at(1, 1600)), next()], Op::V(2)),
            ("has no room", with(vec![next()]), Op::I(i64::MAX - 7)),
        ] {
            let f = walk(insts.clone(), to, Vec::new());
            let old: Vec<i64> = displacements(&f);
            let f = after(f);
            assert!(displacements(&f) == old && f.blocks[1].insts == insts, "{why}: {:?}", f.blocks);
        }
    }

    #[test]
    fn one_of_two_pointers_in_an_address_is_enough() {
        let two = |disp| Addr { base: Op::V(1), index: Op::V(5), shift: 0, disp };
        let f = after(walk(vec![load(3, two(8)), load(4, two(16)), load(6, two(-8)), next()], Op::V(2), Vec::new()));
        assert_eq!(displacements(&f), [8, 16, -8]);
        assert_eq!(f.blocks[0].insts.len() + f.blocks[1].insts.len(), 5);
    }
}
