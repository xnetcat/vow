//! Loops that begin with their last block (`docs/internals/speed.md`).
//!
//! `mopt::rotate` puts the test for another turn at the end of a loop, so that a turn takes one
//! jump: the one back. But where a turn can end early, in a `continue`, it takes two: one to the
//! end, and from there one back to the start. If most turns end like that, the end goes in front of the
//! start, and what comes after it is the start of the next turn. Then a turn takes one jump again. For
//! that each entry of the loop takes one, over the end to the start.
//!
//! A loop that is left from its middle ends in a jump back to its start. There the part behind the way out goes in
//! front: the test is then last and jumps back itself.

use crate::mir::{Cfg, Fun, Term, B};

/// The share of the turns that have to save a jump, as a divisor.
const SHARE: u64 = 4;

/// Changes `order`, that of the code, for the innermost loops where this takes fewer jumps.
pub(super) fn turn_loops(f: &Fun, cfg: &Cfg, freq: &[u64], order: &mut [B]) {
    let mut place = vec![usize::MAX; f.blocks.len()];
    for (k, b) in order.iter().enumerate() {
        place[*b as usize] = k;
    }
    let mut innermost = vec![true; cfg.loops.len()];
    for lp in &cfg.loops {
        if let Some(outer) = innermost.get_mut(lp.parent as usize) {
            *outer = false;
        }
    }
    for (l, lp) in cfg.loops.iter().enumerate().filter(|(l, _)| innermost[*l]) {
        let first = place[lp.header as usize];
        let inside = |b: B| cfg.in_loop(b, l as u32);
        // Blocks of the loop that seldom run may stand at the end of the function.
        let n = order[first..].iter().take_while(|b| inside(**b)).count();
        let end = first + n;
        let far = lp.blocks.iter().filter(|b| place[**b as usize] >= end);
        if lp.header == 0 || n < lp.blocks.len() && far.map(|b| freq[*b as usize]).max() > Some(freq[lp.header as usize] / 8) {
            continue;
        }
        let last = order[end - 1];
        if !f.blocks[last as usize].term.edges().any(|e| e.to == lp.header) {
            continue;
        }
        let order = &mut order[first..];
        if !end_first(f, cfg, freq, l as u32, order, n) {
            test_last(f, cfg, freq, l as u32, order, n);
        }
    }
}

/// `order` begins with the `n` blocks of loop `l`. Puts the end in front if enough turns jump to it.
fn end_first(f: &Fun, cfg: &Cfg, freq: &[u64], l: u32, order: &mut [B], n: usize) -> bool {
    let (header, last) = (order[0], order[n - 1]);
    // The end of a turn: back to where several ways meet.
    let mut at = n - 1;
    while at > 0 && matches!(cfg.preds[order[at] as usize][..], [p] if p == order[at - 1]) {
        at -= 1;
    }
    // Blocks that only jump on have no code, mostly.
    let empty = |b: B| f.blocks[b as usize].insts.is_empty() && matches!(f.blocks[b as usize].term, Term::Jmp(_));
    let Some(before) = order[..at].iter().rfind(|b| !empty(**b)).copied() else { return false };
    let latch = order[at];
    let edges = f.blocks[before as usize].term.edges().count() as u64;
    let falls: u64 = f.blocks[before as usize]
        .term
        .edges()
        .map(|e| match &f.blocks[e.to as usize].term {
            _ if e.to == latch => freq[before as usize] / edges,
            Term::Jmp(on) if on.to == latch && empty(e.to) => freq[e.to as usize],
            _ => 0,
        })
        .sum();
    let entered: u64 = cfg.preds[header as usize].iter().filter(|p| !cfg.in_loop(**p, l)).map(|p| freq[*p as usize]).sum();
    let turns = freq[last as usize];
    let pays = turns.saturating_sub(falls + entered) > turns / SHARE;
    if pays {
        order[..n].rotate_left(at);
    }
    pays
}

/// A loop that is left from its middle and otherwise ends in a jump to its start: what stands behind the way out goes in
/// front. Then the last instruction is the test, and it jumps back. The jump at the end is saved for a jump behind the
/// test, so nearly all turns that pass the test must get to the end: in an interpreter most leave through a `switch` before.
fn test_last(f: &Fun, cfg: &Cfg, freq: &[u64], l: u32, order: &mut [B], n: usize) {
    if !matches!(f.blocks[order[n - 1] as usize].term, Term::Jmp(_)) {
        return;
    }
    // Whether the block in front of `order[k]` goes on there or out of the loop: the place it goes to then.
    let out = |k: usize| {
        let Term::Br { t, f: e, .. } = &f.blocks[order[k - 1] as usize].term else { return None };
        let out = if t.to == order[k] { e.to } else { t.to };
        ((t.to == order[k] || e.to == order[k]) && !cfg.in_loop(out, l)).then_some(out)
    };
    // Best the way to what follows the loop, which then takes no jump either.
    let next = order.get(n).copied();
    let turns = freq[order[n - 1] as usize];
    let ways = || (1..n).rev().filter(|k| out(*k).is_some() && turns >= freq[order[*k] as usize] / 4 * 3);
    if let Some(at) = ways().find(|k| out(*k) == next).or_else(|| ways().next()) {
        order[..n].rotate_left(at);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::freq::frequencies;
    use crate::mir::{Cc, Cond, Edge, Op, V};
    use crate::x86opt::layout;

    fn branch(v: V, t: B, f: B) -> Term {
        let to = |to| Edge { to, args: vec![] };
        Term::Br { cond: Cond::cmp(Cc::Ne, Op::V(v), Op::I(0)), t: to(t), f: to(f) }
    }

    /// The order before and after for blocks that end so.
    fn turned(terms: Vec<Term>) -> (Vec<B>, Vec<B>) {
        let mut f = Fun::default();
        f.params = vec![f.fresh()];
        for t in terms {
            f.add_block(vec![], vec![], t);
            // With code, so that none counts as a mere jump.
            let v = f.fresh();
            f.blocks.last_mut().unwrap().insts.push(crate::mir::Inst::Copy { dst: v, src: Op::I(7) });
        }
        let cfg = Cfg::new(&f);
        let before = layout(&f, &cfg);
        let mut after = before.clone();
        turn_loops(&f, &cfg, &frequencies(&f, &cfg, &[]), &mut after);
        (before, after)
    }

    fn jump(to: B) -> Term {
        Term::Jmp(Edge { to, args: vec![] })
    }

    fn ret() -> Term {
        Term::Ret(vec![])
    }

    /// The loop of `queens`: three tests that each end the turn, the work, and the end.
    #[test]
    fn a_loop_with_many_early_ends_begins_with_its_end() {
        let (before, after) = turned(vec![jump(1), branch(0, 5, 2), branch(0, 5, 3), branch(0, 5, 4), jump(5), branch(0, 1, 6), ret()]);
        assert_eq!(before, [0, 1, 2, 3, 4, 5, 6]);
        assert_eq!(after, [0, 5, 1, 2, 3, 4, 6]);
    }

    /// A test, work, and a jump back: the test comes last. Of two ways out it is the one to what follows the loop.
    #[test]
    fn a_loop_that_ends_in_a_jump_ends_with_its_test() {
        let (before, after) = turned(vec![jump(1), branch(0, 2, 3), jump(1), ret()]);
        assert_eq!((before, after), (vec![0, 1, 2, 3], vec![0, 2, 1, 3]));
        let (before, after) = turned(vec![jump(1), branch(0, 2, 5), branch(0, 3, 4), jump(1), ret(), ret()]);
        assert_eq!(before[..4], [0, 1, 2, 3]);
        let last = if before[4] == 5 { 1 } else { 2 };
        assert_eq!(after[3], last, "{before:?} {after:?}");
    }

    /// Behind the test most turns go another way than to the jump at the end, so the test stays where it is.
    #[test]
    fn a_rare_end_does_not_move_the_test() {
        let to = |to| Edge { to, args: vec![] };
        let many = Term::Switch { v: Op::V(0), edges: vec![to(3), to(4), to(4), to(4), to(4)], exact: true };
        let (before, after) = turned(vec![jump(1), branch(0, 2, 4), many, jump(1), ret()]);
        assert_eq!(before, after);
    }

    /// Where a turn goes on into the end anyway there is nothing to save.
    #[test]
    fn other_loops_stay() {
        for terms in [
            // One block; one after the other; one side of a branch goes on into the end.
            vec![jump(1), branch(0, 1, 2), ret()],
            vec![jump(1), branch(0, 2, 3), branch(0, 1, 3), ret()],
            vec![jump(1), jump(2), branch(0, 1, 3), ret()],
            // Entered and left again at once, as far as anybody knows.
            vec![branch(0, 1, 2), jump(2), ret()],
        ] {
            let (before, after) = turned(terms);
            assert_eq!(before, after);
        }
    }

    /// An outer loop keeps its order around an inner one that is turned.
    #[test]
    fn the_rest_of_the_order_stays() {
        let terms = vec![jump(1), jump(2), branch(0, 5, 3), branch(0, 5, 4), jump(5), branch(0, 2, 6), branch(0, 1, 7), ret()];
        let (before, after) = turned(terms);
        assert_eq!(before, [0, 1, 2, 3, 4, 5, 6, 7]);
        assert_eq!(after, [0, 1, 5, 2, 3, 4, 6, 7]);
    }
}
