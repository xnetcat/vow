//! When the upper halves of the registers for floats are cleared (`vzeroupper`) in a function that uses all 32
//! bytes: other code has instructions without VEX prefix, and each of those would wait for what is left in
//! them.
//!
//! They may hold something in the blocks where a value of 32 bytes is computed, used or kept for later.
//! There they are cleared before anything is called and before the function ends. A block that comes behind such
//! a one and is none itself begins with clearing them, so that code further on, a loop with calls in it above
//! all, has nothing to do.

use crate::mir::{Cfg, Class, Fun, B, V};

#[derive(Default)]
pub(super) struct Upper {
    /// The blocks where something may be in them.
    pub(super) used: Vec<bool>,
    /// The blocks that begin with clearing them.
    pub(super) clears: Vec<bool>,
}

/// `label`: for each block the one whose code runs in its place, which is another one if it only jumps on.
pub(super) fn find(f: &Fun, cfg: &Cfg, label: &[B]) -> Upper {
    let n = f.blocks.len();
    let quad = |v: V| f.class(v) == Class::Quad;
    let mut from = vec![B::MAX; f.nv as usize];
    let mut used = vec![false; n];
    for (b, block) in f.blocks.iter().enumerate() {
        let mut def = |v: V| {
            if quad(v) {
                (from[v as usize], used[b]) = (b as B, true);
            }
        };
        block.params.iter().for_each(|p| def(*p));
        block.insts.iter().for_each(|i| i.defs(&mut def));
    }
    let mut uses: Vec<(V, B)> = Vec::new();
    for (b, block) in (0..).zip(&f.blocks) {
        let mut add = |v: V| {
            if quad(v) && uses.last() != Some(&(v, b)) {
                uses.push((v, b));
            }
        };
        block.insts.iter().for_each(|i| i.uses(&mut add));
        block.term.uses(&mut add);
    }
    uses.sort_unstable();
    // From each use back to the definition.
    let mut seen: Vec<V> = vec![V::MAX; n];
    for some in uses.chunk_by(|x, y| x.0 == y.0) {
        let v = some[0].0;
        let mut work: Vec<B> = some.iter().map(|u| u.1).collect();
        while let Some(b) = work.pop() {
            if std::mem::replace(&mut seen[b as usize], v) != v {
                used[b as usize] = true;
                if b != from[v as usize] {
                    work.extend(&cfg.preds[b as usize]);
                }
            }
        }
    }
    let mut clears = vec![false; n];
    for b in (0..n).filter(|b| used[*b]) {
        for e in f.blocks[b].term.edges() {
            let to = label[e.to as usize] as usize;
            clears[to] |= !used[to];
        }
    }
    Upper { used, clears }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Cond, Edge, Inst, Op, Term};
    use crate::simd::lanewise::{Act, Lanewise};
    use vow_ir::{Lanes, SimdOp};

    /// `x` is made in block 0, goes round the loop 1 unused, and is used behind it in 2. Then come a loop, 3, and the
    /// end, 4.
    #[test]
    fn cleared_once_behind_the_last_use() {
        let mut f = Fun::default();
        let n = f.fresh();
        let (x, y) = (f.fresh_of(Class::Quad), f.fresh_of(Class::Quad));
        f.params = vec![n];
        let edge = |to: B| Edge { to, args: vec![] };
        let again = |b: B, next: B| Term::Br { cond: Cond::cmp(Cc::L, Op::V(n), Op::I(7)), t: edge(b), f: edge(next) };
        let one =
            Inst::Lanes { op: Lanewise { act: Act::Repeat, lanes: Lanes::I64, wide: true }, dst: x, args: [Op::I(1), Op::I(2), Op::I(0)] };
        let sum = Inst::Lanes { op: Lanewise::ir(SimdOp::Add, Lanes::F64, true), dst: y, args: [Op::V(x), Op::V(x), Op::I(0)] };
        f.add_block(vec![], vec![one], Term::Jmp(edge(1)));
        f.add_block(vec![], vec![], again(1, 2));
        f.add_block(vec![], vec![sum], Term::Jmp(edge(3)));
        f.add_block(vec![], vec![], again(3, 4));
        f.add_block(vec![], vec![], Term::Exit(Op::I(0)));
        let found = find(&f, &Cfg::new(&f), &[0, 1, 2, 3, 4]);
        assert_eq!(found.used, [true, true, true, false, false]);
        assert_eq!(found.clears, [false, false, false, true, false]);
        // Block 3 has no code, and what runs in its place is 4.
        assert_eq!(find(&f, &Cfg::new(&f), &[0, 1, 2, 4, 4]).clears, [false, false, false, false, true]);
    }
}
