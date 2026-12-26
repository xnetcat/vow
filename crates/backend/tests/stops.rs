//! Sums, differences and products that end the program if they do not fit (`AddOrStop` and the others in `vow-ir`), on the
//! interpreter and all backends in all modes: every pair of numbers at the ends, the forms that the optimiser gives them, and
//! the places where it takes a test away. Many random programs of the other tests run with such sums, too
//! (`with_stops`).

mod common;
use common::*;

use std::primitive::i64 as I;
const TEXT: i64 = 4096;
const ENDS: [i64; 14] =
    [0, 1, -1, 2, -2, 10, 1 << 31, (1 << 31) - 1, -(1 << 31) - 1, 1 << 32, 72_340_172_838_076_673, 1 << 62, I::MAX, I::MIN];

fn stop(op: PrimOp, a: Expr, b: Expr) -> Expr {
    prim(op, vec![a, b, int(TEXT)])
}

fn plus(a: Expr, b: Expr) -> Expr {
    stop(PrimOp::AddOrStop, a, b)
}

fn texts(mut p: Program) -> Program {
    p.data = vec![message(TEXT, &format!("{STOPPED}the end\n"))];
    p
}

type Exact = fn(i64, i64) -> Option<i64>;
const OPS: [(PrimOp, Exact); 3] =
    [(PrimOp::AddOrStop, i64::checked_add), (PrimOp::SubOrStop, i64::checked_sub), (PrimOp::MulOrStop, i64::checked_mul)];

/// `op` of `a` and `b` as the optimiser sees it with both unknown, with one or the other a constant, and with a result that nothing needs.
fn forms(op: PrimOp, a: i64, b: i64) -> Vec<Program> {
    let program = |form: usize| {
        let mut pb = ProgramBuilder::new();
        let f = pb.func("f", &[Ty::I64, Ty::I64], Ty::I64, |fb, p| {
            let (x, y) = (p[0].clone(), p[1].clone());
            let e = match form {
                0 | 3 => stop(op, x.clone(), y),
                1 => stop(op, x.clone(), int(b)),
                _ => stop(op, int(a), y),
            };
            if form == 3 {
                fb.let_(Ty::I64, e, |_, _| x)
            } else {
                e
            }
        });
        let m = pb.func("main", &[], Ty::I64, |fb, _| fb.let_(Ty::I64, call(f, vec![int(a), int(b)]), |fb, r| fb.seq(print(r), int(7))));
        texts(pb.finish(m))
    };
    (0..4).map(program).collect()
}

#[test]
fn every_pair_of_ends() {
    let mut programs = Vec::new();
    let mut want = Vec::new();
    for (op, exact) in OPS {
        for (a, b) in ENDS.iter().flat_map(|a| ENDS.iter().map(move |b| (*a, *b))) {
            for (form, p) in forms(op, a, b).into_iter().enumerate() {
                // The rest behaves alike in all forms.
                if exact(a, b).is_some() && form != (a ^ b) as usize % 4 {
                    continue;
                }
                programs.push((format!("{op:?} {a} {b}, form {form}"), p));
                want.push(match exact(a, b) {
                    Some(r) => Outcome::returned(&[if form == 3 { a } else { r }], 7),
                    None => Outcome { output: vec![], exit: Exit::Abort(134 + 256 * TEXT) },
                });
            }
        }
    }
    // Not more than 99 at once: these need no second version with more stops.
    for (part, want) in programs.chunks(99).zip(want.chunks(99)) {
        assert_eq!(check_all(part), want);
    }
}

/// `f(n) = if n < 2 { leaf } else { f(n - 1) + f(n - 2) + more }`, which becomes a loop that adds up only where nobody can
/// tell: `leaf` and `more` must not be negative, and `f` must not print.
#[test]
fn results_that_are_added_up() {
    let program = |leaf: i64, more: i64, prints: bool, n: i64| {
        let mut pb = ProgramBuilder::new();
        let f = pb.declare("f", &[Ty::I64], Ty::I64);
        pb.define(f, |fb, p| {
            let n = p[0].clone();
            let both = plus(plus(call(f, vec![sub(n.clone(), int(1))]), call(f, vec![sub(n.clone(), int(2))])), int(more));
            let both = if prints { fb.seq(print(n.clone()), both) } else { both };
            if_(lt(n, int(2)), int(leaf), both, Ty::I64)
        });
        let m = pb.func("main", &[], Ty::I64, |fb, _| fb.let_(Ty::I64, call(f, vec![int(n)]), |_, r| r));
        texts(pb.finish(m))
    };
    let mut programs = Vec::new();
    for (leaf, more) in [
        (1, 1),
        (0, 0),
        (1 << 60, 1),
        (1 << 61, 0),
        (I::MAX, 0),
        (I::MAX, 1),
        (1, I::MAX - 20),
        (I::MIN, 1),
        (-(1 << 61), 1 << 62),
        (1 << 62, -(1 << 62)),
    ] {
        for (n, prints) in [(1, false), (2, false), (3, false), (6, false), (4, true)] {
            programs.push((format!("leaf {leaf}, {more} more, {n}, prints {prints}"), program(leaf, more, prints, n)));
        }
    }
    let ends = check_all(&programs);
    assert!(ends.iter().any(|o| o.exit == Exit::Abort(134 + 256 * TEXT)) && ends.iter().any(|o| matches!(o.exit, Exit::Return(_))));
}

/// A loop that counts the numbers with a property and adds up those of a bounded size, from a start that may be near the end: the
/// tests become part of sums without a branch, or go away where the number of rounds says that the sum fits.
#[test]
fn counters_and_sums_in_loops() {
    let program = |n: i64, count: i64, sum: i64, step: i64, mask: i64| {
        let mut pb = ProgramBuilder::new();
        let run = pb.declare("run", &[Ty::I64; 5], Ty::I64);
        pb.define(run, |fb, p| {
            let [n, i, x, count, sum] = [0, 1, 2, 3, 4].map(|k| p[k].clone());
            let next = add(mul(x.clone(), int(6_364_136_223_846_793_005)), int(1_442_695_040_888_963_407));
            let part = prim(PrimOp::And, vec![prim(PrimOp::ShrU, vec![x.clone(), int(40)]), int(mask)]);
            let odd = eq(prim(PrimOp::And, vec![prim(PrimOp::ShrU, vec![x, int(33)]), int(1)]), int(1));
            let counted = if_(odd, plus(count.clone(), int(1)), count.clone(), Ty::I64);
            let turn = call(run, vec![n.clone(), plus(i.clone(), int(step)), next, counted, plus(sum.clone(), part)]);
            let end = fb.seq(print(count), sum);
            if_(lt(i, n), turn, end, Ty::I64)
        });
        let m = pb.func("main", &[], Ty::I64, |_, _| call(run, vec![int(n), int(0), int(12345), int(count), int(sum)]));
        texts(pb.finish(m))
    };
    let mut programs = Vec::new();
    for n in [0, 1, 1000] {
        for (count, sum) in [(0, 0), (I::MAX, 0), (I::MAX - 300, 5), (0, I::MAX - 1000), (0, I::MAX - 255 * 1000), (I::MIN, I::MIN)] {
            for (step, mask) in [(1, 255), (3, 1), (1, I::MAX), (1 << 62, 7)] {
                programs.push((format!("{n} rounds from {count}, {sum} by {step}, {mask}"), program(n, count, sum, step, mask)));
            }
        }
    }
    check_all(&programs);
}

/// A sum for a value in memory, which the processor adds to where it is. The program stops before the store, but after all that it wrote.
#[test]
fn values_in_memory() {
    let program = |old: i64, by: i64, prints: bool| {
        let mut pb = ProgramBuilder::new();
        let bump = pb.func("bump", &[Ty::I64, Ty::I64], Ty::I64, |fb, p| {
            let (at, by) = (p[0].clone(), p[1].clone());
            fb.let_(Ty::I64, plus(load64(at.clone()), by.clone()), |fb, new| {
                let store = store64(at.clone(), new);
                let rest = fb.seq(store, plus(by.clone(), load64(add(at, int(8)))));
                if prints {
                    fb.seq(print(by), rest)
                } else {
                    rest
                }
            })
        });
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let after = fb.let_(Ty::I64, call(bump, vec![int(64), int(by)]), |fb, r| fb.seq(print(r), load64(int(64))));
            let after = fb.seq(store64(int(72), int(5)), after);
            fb.seq(store64(int(64), int(old)), after)
        });
        texts(pb.finish(m))
    };
    let mut programs = Vec::new();
    for (old, by) in [(1, 2), (I::MAX, 1), (I::MAX, -1), (I::MIN, -1), (7, I::MAX - 7), (7, I::MAX - 6), (-9, I::MAX)] {
        programs.extend([true, false].map(|p| (format!("{old} by {by}, prints {p}"), program(old, by, p))));
    }
    check_all(&programs);
}

/// What the text of such a sum has to be, for `validate`.
#[test]
fn texts_that_are_not_there() {
    let sum = |at: Expr| main_only(|_| prim(PrimOp::AddOrStop, vec![int(1), int(2), at]));
    assert!(vow_backend::validate(&texts(sum(int(TEXT)))).is_ok());
    for at in [int(0), int(TEXT + 1), int(-1), int(1 << 31), add(int(TEXT), int(0))] {
        assert!(vow_backend::validate(&texts(sum(at))).is_err());
    }
    let mut short = texts(sum(int(TEXT)));
    short.data[0].1.truncate(12);
    assert!(vow_backend::validate(&short).is_err());
}
