//! Copies of the small end of a loop, one for each way into it (`docs/internals/speed.md`).
//!
//! A turn that ends in a `continue` jumps to the end of the loop, which counts, tests and jumps back. Where
//! that end is only a few instructions, each way gets its own: a turn then takes one jump, and the
//! processor sees apart what follows after each of them. The way that the code goes on into the end from keeps the
//! first one, and so do branches that lead to it at once, for which a copy would save nothing.

use super::layout;
use crate::mir::{Cfg, Fun, Inst, Term, B};
use crate::mopt::{clean_blocks, duplicate, repair};

/// The most instructions in an end that is copied, and the most that a function grows by.
const MAX_END: usize = 3;
const MAX_GROWTH: usize = 200;

/// Returns whether there was anything to copy.
pub(crate) fn run(f: &mut Fun) -> bool {
    let cfg = Cfg::new(f);
    if cfg.loops.is_empty() {
        return false;
    }
    let mut header = vec![false; f.blocks.len()];
    cfg.loops.iter().for_each(|l| header[l.header as usize] = true);
    let mut order: Option<Vec<usize>> = None;
    let mut values = Vec::new();
    let mut left = MAX_GROWTH;
    for &b in &cfg.rpo {
        let block = &f.blocks[b as usize];
        let small = block.insts.len() <= MAX_END && !block.rare && matches!(block.term, Term::Br { .. });
        if !small || cfg.depth[b as usize] == 0 || header[b as usize] || cfg.preds[b as usize].len() < 2 {
            continue;
        }
        if !block.term.edges().any(|e| header[e.to as usize] && cfg.dominates(e.to, b)) {
            continue;
        }
        if block.insts.iter().any(|i| matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. })) {
            continue;
        }
        let place = order.get_or_insert_with(|| {
            let mut place = vec![0; f.blocks.len()];
            layout(f, &cfg).iter().enumerate().for_each(|(k, b)| place[*b as usize] = k);
            place
        });
        // The block that the code comes from without a jump.
        let above = place[b as usize].wrapping_sub(1);
        let mut from: Vec<B> = cfg.preds[b as usize].to_vec();
        from.retain(|p| {
            let p = &f.blocks[*p as usize];
            matches!(p.term, Term::Jmp(_)) && !p.rare
        });
        from.retain(|p| place[*p as usize] != above);
        // One way stays, if only for the loop to have its end.
        if from.len() == cfg.preds[b as usize].len() {
            from.pop();
        }
        let cost = from.len() * (block.insts.len() + 2);
        if from.is_empty() || cost > left {
            continue;
        }
        left -= cost;
        let groups: Vec<Vec<(B, usize)>> = from.into_iter().map(|p| vec![(p, 0)]).collect();
        values.extend(duplicate(f, b, &groups));
    }
    if left == MAX_GROWTH {
        return false;
    }
    repair(f, values);
    clean_blocks(f);
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{verify, BinOp, Cc, Cond, Edge, Op};

    /// `loop i { if i == 5 { work; i += 1 } else { i += 2 }; if i < n { continue } }`, and `i` is needed behind it.
    /// `extra` more instructions stand in the end.
    fn two_ways(extra: usize) -> Fun {
        let mut f = Fun::default();
        let [n, i, up, up2, next, w] = [(); 6].map(|()| f.fresh());
        f.params = vec![n];
        let to = |to: B, args: Vec<Op>| Edge { to, args };
        let plus = |dst, a, k| Inst::Bin { op: BinOp::Add, dst, a: Op::V(a), b: Op::I(k) };
        let more: Vec<Inst> = (0..extra).map(|k| plus(f.fresh(), next, k as i64)).collect();
        f.add_block(vec![], vec![], Term::Jmp(to(1, vec![Op::I(0)])));
        f.add_block(vec![i], vec![], Term::Br { cond: Cond::cmp(Cc::E, Op::V(i), Op::I(5)), t: to(2, vec![]), f: to(3, vec![]) });
        f.add_block(vec![], vec![plus(w, i, 7), plus(up, w, 1)], Term::Jmp(to(4, vec![Op::V(up)])));
        f.add_block(vec![], vec![plus(up2, i, 2)], Term::Jmp(to(4, vec![Op::V(up2)])));
        let cond = Cond::cmp(Cc::L, Op::V(next), Op::V(n));
        f.add_block(vec![next], more, Term::Br { cond, t: to(1, vec![Op::V(next)]), f: to(5, vec![]) });
        f.add_block(vec![], vec![], Term::Exit(Op::V(next)));
        f
    }

    #[test]
    fn each_way_gets_its_own_end() {
        let mut f = two_ways(1);
        assert!(run(&mut f));
        verify(&f, "tails");
        let cfg = Cfg::new(&f);
        // Both ways now end in the test, and the block behind the loop is told which number it was.
        let tests = cfg.rpo.iter().filter(|b| f.blocks[**b as usize].term.edges().any(|e| e.to == 1) && **b != 0).count();
        assert_eq!(tests, 2);
        assert!(!run(&mut f), "once is enough");
    }

    #[test]
    fn a_larger_end_stays() {
        assert!(!run(&mut two_ways(MAX_END + 1)));
    }
}
