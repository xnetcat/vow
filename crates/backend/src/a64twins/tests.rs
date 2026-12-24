//! Functions with sides that are alike, or almost, do the same before and after the pass.

use super::*;
use crate::mir::{verify, Addr, BinOp, Cc, Cond};

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize % n
    }
}

/// The parameters of every function here, which are what is known in front of the sides.
const OUTSIDE: usize = 7;

fn at(base: Op, disp: i64) -> Addr {
    Addr { base, index: Op::I(0), shift: 0, disp }
}

/// Everything that a function does: its stores in order, then what it returns.
fn trace(f: &Fun, args: [i64; OUTSIDE]) -> Vec<i64> {
    let (mut values, mut memory, mut out) = (vec![0i64; f.nv as usize], [3i64, 1, 4, 1, 5, 9, 2, 6], Vec::new());
    f.params.iter().zip(args).for_each(|(p, a)| values[*p as usize] = a);
    let of = |values: &[i64], o: Op| match o {
        Op::V(v) => values[v as usize],
        Op::I(k) => k,
        Op::F(_) => unreachable!("not made here"),
    };
    let holds = |values: &[i64], c: &Cond| match c.cc {
        Cc::L => of(values, c.a) < of(values, c.b),
        Cc::E => of(values, c.a) == of(values, c.b),
        _ => unreachable!("not made here"),
    };
    let mut b = 0;
    loop {
        let block = &f.blocks[b];
        for i in &block.insts {
            match i {
                Inst::Bin { op, dst, a, b } => {
                    let (a, b) = (of(&values, *a), of(&values, *b));
                    values[*dst as usize] = if *op == BinOp::Add { a.wrapping_add(b) } else { a.wrapping_sub(b) };
                }
                Inst::Select { dst, cond, t, f } => values[*dst as usize] = of(&values, if holds(&values, cond) { *t } else { *f }),
                Inst::Load { dst, addr, .. } => {
                    values[*dst as usize] = memory[(of(&values, addr.base).wrapping_add(addr.disp) & 7) as usize]
                }
                Inst::Store { addr, val, .. } => {
                    let (to, val) = (of(&values, addr.base).wrapping_add(addr.disp) & 7, of(&values, *val));
                    memory[to as usize] = val;
                    out.extend([to, val]);
                }
                _ => unreachable!("not made here"),
            }
        }
        let edge = match &block.term {
            Term::Jmp(e) => e,
            Term::Br { cond, t, f } => {
                if holds(&values, cond) {
                    t
                } else {
                    f
                }
            }
            Term::Ret(r) => {
                out.extend(r.iter().map(|o| of(&values, *o)));
                return out;
            }
            _ => unreachable!("not made here"),
        };
        let args: Vec<i64> = edge.args.iter().map(|a| of(&values, *a)).collect();
        b = edge.to as usize;
        f.blocks[b].params.iter().zip(args).for_each(|(p, a)| values[*p as usize] = a);
    }
}

fn empty(blocks: usize) -> Fun {
    let mut f = Fun::default();
    f.params = (0..OUTSIDE).map(|_| f.fresh()).collect();
    (0..blocks).for_each(|_| _ = f.add_block(vec![], vec![], Term::Ret(vec![])));
    f
}

fn less(a: V, b: V) -> Cond {
    Cond::cmp(Cc::L, Op::V(a), Op::V(b))
}

fn to(b: B) -> Edge {
    Edge { to: b, args: vec![] }
}

/// A random side that begins in block `b` and goes on in new ones and in `join`.
fn side(f: &mut Fun, rng: &mut Rng, b: B, join: B, known: &mut Vec<V>, deep: usize) {
    let before = known.len();
    let mut insts = Vec::new();
    let any = |rng: &mut Rng, known: &[V]| Op::V(known[rng.below(known.len())]);
    for _ in 0..rng.below(4) {
        let (a, c) = (any(rng, known), any(rng, known));
        match rng.below(4) {
            0 => insts.push(Inst::Store { wide: true, addr: at(a, rng.below(3) as i64), val: c }),
            1 => {
                known.push(f.fresh());
                insts.push(Inst::Load { wide: true, dst: known[known.len() - 1], addr: at(a, rng.below(3) as i64) });
            }
            k => {
                known.push(f.fresh());
                let (op, b) =
                    (if k == 2 { BinOp::Add } else { BinOp::Sub }, if rng.below(3) == 0 { Op::I(rng.below(4) as i64) } else { c });
                insts.push(Inst::Bin { op, dst: known[known.len() - 1], a, b });
            }
        }
    }
    let mut edge = |f: &mut Fun, rng: &mut Rng| {
        if deep == 0 || rng.below(2) == 0 {
            return Edge { to: join, args: vec![any(rng, known)] };
        }
        let next = f.add_block(vec![], vec![], Term::Ret(vec![]));
        side(f, rng, next, join, known, deep - 1);
        to(next)
    };
    let term = match rng.below(4) {
        0 => Term::Jmp(edge(f, rng)),
        1 => Term::Ret(vec![any(rng, known), Op::I(1)]),
        _ => {
            let (t, e) = (edge(f, rng), edge(f, rng));
            let cond = Cond::cmp(if rng.below(2) == 0 { Cc::L } else { Cc::E }, any(rng, known), any(rng, known));
            Term::Br { cond, t, f: e }
        }
    };
    known.truncate(before);
    (f.blocks[b as usize].insts, f.blocks[b as usize].term) = (insts, term);
}

/// Copies the side that is block 1 and all from block `from` on into block 2 and new ones.
/// Values from outside are other ones now and then; `wrong` counts down to a change.
fn copy(f: &mut Fun, rng: &mut Rng, from: B, mut wrong: usize) {
    let end = f.blocks.len() as B;
    let block = |b: B| {
        if b == 1 {
            2
        } else if b >= from {
            b - from + end
        } else {
            b
        }
    };
    (from..end).for_each(|_| _ = f.add_block(vec![], vec![], Term::Ret(vec![])));
    let mut names: Vec<V> = (0..f.nv).collect();
    let made = (from..end).chain([1]).flat_map(|b| f.blocks[b as usize].insts.iter().filter_map(Inst::dst)).collect::<Vec<_>>();
    made.into_iter().for_each(|v| names[v as usize] = f.fresh());
    for b in (from..end).chain([1]) {
        let (mut insts, mut term) = (f.blocks[b as usize].insts.clone(), f.blocks[b as usize].term.clone());
        let mut op = |o: &mut Op| {
            wrong = wrong.wrapping_sub(1);
            match o {
                Op::V(v) if (*v as usize) < OUTSIDE => {
                    if rng.below(5) == 0 {
                        *v = rng.below(OUTSIDE) as V;
                    }
                }
                // An outside value in place of a computed one.
                Op::V(v) => *v = if wrong == 0 { 1 } else { names[*v as usize] },
                Op::I(k) => *k += i64::from(wrong == 0),
                Op::F(_) => {}
            }
        };
        for i in &mut insts {
            i.ops_mut(&mut op);
            i.defs_mut(|v| *v = names[*v as usize]);
        }
        term.edges_mut().for_each(|e| {
            e.args.iter_mut().for_each(&mut op);
            e.to = block(e.to);
        });
        match &mut term {
            Term::Br { cond, .. } => {
                op(&mut cond.a);
                op(&mut cond.b);
            }
            Term::Ret(r) => r.iter_mut().for_each(&mut op),
            _ => {}
        }
        let copy = &mut f.blocks[block(b) as usize];
        (copy.insts, copy.term) = (insts, term);
    }
}

#[test]
fn alike_sides_do_the_same_as_one() {
    let mut rng = Rng(0x7715);
    let (mut joined, mut kept) = (0, 0);
    for _ in 0..20_000 {
        let mut f = empty(4);
        f.blocks[0].term = Term::Br { cond: less(rng.below(OUTSIDE) as V, rng.below(OUTSIDE) as V), t: to(1), f: to(2) };
        let result = f.fresh();
        f.blocks[3].params = vec![result];
        f.blocks[3].term = Term::Ret(vec![Op::V(result)]);
        side(&mut f, &mut rng, 1, 3, &mut (0..OUTSIDE as V).collect(), 2);
        let wrong = if rng.below(3) == 0 { 1 + rng.below(12) } else { 0 };
        copy(&mut f, &mut rng, 4, wrong);
        verify(&f, "made");
        let before = f.clone();
        if run(&mut f) {
            joined += 1
        } else {
            kept += 1
        }
        verify(&f, "twins");
        for _ in 0..8 {
            let args = [0; OUTSIDE].map(|_| rng.below(5) as i64);
            let (want, got) = (trace(&before, args), trace(&f, args));
            assert_eq!(want, got, "{args:?}\n{}\n{}", crate::mir::show(&before), crate::mir::show(&f));
        }
    }
    assert!(joined > 10_000 && kept > 1_000, "{joined} joined, {kept} kept");
}

/// Block 1 stores value 2 at value 3, block 2 stores value 4 at value 3; both go on in block 3.
fn stores() -> Fun {
    let mut f = empty(4);
    f.blocks[0].term = Term::Br { cond: less(0, 1), t: to(1), f: to(2) };
    for (b, v) in [(1, 2), (2, 4)] {
        f.blocks[b].insts.push(Inst::Store { wide: true, addr: at(Op::V(3), 8), val: Op::V(v) });
        f.blocks[b].term = Term::Jmp(to(3));
    }
    f
}

#[test]
fn a_store_of_either_value_needs_no_branch() {
    let mut f = stores();
    assert!(run(&mut f));
    let nv = OUTSIDE as V;
    let store = Inst::Store { wide: true, addr: at(Op::V(3), 8), val: Op::V(nv) };
    assert_eq!(f.blocks[0].insts, [Inst::Select { dst: nv, cond: less(0, 1), t: Op::V(2), f: Op::V(4) }, store]);
    assert_eq!(f.blocks[0].term, Term::Jmp(to(3)));
}

#[test]
fn what_differs_in_more_than_values_stays() {
    let same = |change: &dyn Fn(&mut Fun)| {
        let mut f = stores();
        change(&mut f);
        verify(&f, "made");
        !run(&mut f)
    };
    let more = |f: &mut Fun, n: V| {
        for (b, from) in [(1, 0), (2, 1)] {
            let store = |v: V| Inst::Store { wide: true, addr: at(Op::V(3), 16), val: Op::V(from + v) };
            f.blocks[b].insts.extend((0..n).map(store));
        }
    };
    assert!(!same(&|f| more(f, MOST_VALUES as V - 1)), "as many values as one condition may choose");
    assert!(same(&|f| more(f, MOST_VALUES as V)), "one value too many");
    assert!(same(&|f| f.blocks[2].insts[0] = Inst::Store { wide: false, addr: at(Op::V(3), 8), val: Op::V(4) }), "another width");
    assert!(same(&|f| f.blocks[2].insts[0] = Inst::Store { wide: true, addr: at(Op::V(3), 9), val: Op::V(4) }), "another place");
    assert!(same(&|f| f.blocks[2].insts[0] = Inst::Store { wide: true, addr: at(Op::V(3), 8), val: Op::I(4) }), "a constant");
    assert!(same(&|f| f.blocks[2].insts.clear()), "nothing to do");
    assert!(same(&|f| f.blocks[2].term = Term::Ret(vec![])), "another end");
    assert!(same(&|f| f.blocks[2].rare = true), "a side that runs seldom");
    // A second way into one side needs that side.
    assert!(same(&|f| {
        let first = f.blocks[0].term.clone();
        let next = f.add_block(vec![], vec![], first);
        f.blocks[0].term = Term::Br { cond: less(5, 6), t: to(2), f: to(next) };
    }));
    // There is no conditional move of floats that `Select` promises.
    assert!(same(&|f| {
        for b in [1, 2] {
            let x = f.fresh_of(Class::Float);
            f.blocks[0].insts.push(Inst::Load { wide: true, dst: x, addr: at(Op::V(5), b as i64 * 8) });
            f.blocks[b].insts[0] = Inst::Store { wide: true, addr: at(Op::V(3), 8), val: Op::V(x) };
        }
    }));
}

#[test]
fn values_that_the_sides_compute_correspond() {
    // Both compute a sum and a difference. The first stores the sum; the second another value.
    let stays = |other: fn(sum: V, difference: V) -> V| {
        let mut f = stores();
        for b in [1, 2] {
            let (sum, difference) = (f.fresh(), f.fresh());
            let made = [(BinOp::Add, sum), (BinOp::Sub, difference)].map(|(op, dst)| Inst::Bin { op, dst, a: Op::V(2), b: Op::V(4) });
            let val = Op::V(if b == 1 { sum } else { other(sum, difference) });
            f.blocks[b].insts = made.into_iter().chain([Inst::Store { wide: true, addr: at(Op::V(3), 8), val }]).collect();
        }
        !run(&mut f)
    };
    assert!(!stays(|sum, _| sum), "the same");
    assert!(stays(|_, difference| difference), "another one that it computed");
    assert!(stays(|_, _| 4), "one from outside, which no conditional move in front of the sides can choose");
}
