//! Work on the low 32 bits of a number: masks with `0xffff_ffff`, and
//! `((x & 0xffff_ffff) | (x << 32)) >>> k & 0xffff_ffff`, the rotation of the low half, which
//! `mopt::lower` makes one or two instructions of on x86-64 and ARM64. What looks like it and is not one must
//! stay what it is.

mod common;
use common::*;

const LOW: i64 = 0xffff_ffff;

fn and(a: Expr, k: i64) -> Expr {
    prim(PrimOp::And, vec![a, int(k)])
}

fn shl(a: Expr, k: i64) -> Expr {
    prim(PrimOp::Shl, vec![a, int(k)])
}

fn shr_u(a: Expr, k: i64) -> Expr {
    prim(PrimOp::ShrU, vec![a, int(k)])
}

fn shr(x: i64, k: i64) -> i64 {
    ((x as u64) >> k) as i64
}

/// The low half turned right by `k`; for more than 32, which is no rotation, zeros come in.
fn rotated(x: i64, k: i64) -> i64 {
    if k <= 32 {
        i64::from((x as u32).rotate_right(k as u32))
    } else {
        i64::from(x as u32 >> (k - 32))
    }
}

/// `(low op x << 32) >>> k & LOW`.
fn turned(op: PrimOp, low: Expr, x: Expr, k: i64) -> Expr {
    and(shr_u(prim(op, vec![low, shl(x, 32)]), k), LOW)
}

type Shape = (&'static str, fn(Expr, i64) -> Expr, fn(i64, i64) -> i64);

const SHAPES: &[Shape] = &[
    ("mask", |x, k| and(add(x, int(k)), LOW), |x, k| x.wrapping_add(k) & LOW),
    ("or", |x, k| turned(PrimOp::Or, and(x.clone(), LOW), x, k), |x, k| rotated(x, k)),
    ("xor", |x, k| turned(PrimOp::Xor, and(x.clone(), LOW), x, k), |x, k| rotated(x, k)),
    ("sum", |x, k| turned(PrimOp::Add, and(x.clone(), LOW), x, k), |x, k| rotated(x, k)),
    // The number has no high half, and the mask in the middle goes away.
    (
        "narrow",
        |x, k| turned(PrimOp::Or, and(and(x.clone(), LOW), LOW), and(x, LOW), k),
        |x, k| rotated(x, k),
    ),
    (
        "shifted",
        |x, k| turned(PrimOp::Or, and(shr_u(x.clone(), 32), LOW), shr_u(x, 32), k),
        |x, k| rotated(shr(x, 32), k),
    ),
    // No rotations: the low part has a high half; it is of another number; it has fewer bits; the
    // other part is not shifted by 32; and the shift repeats the sign.
    ("wide", |x, k| turned(PrimOp::Or, x.clone(), x, k), |x, k| shr(x | (x << 32), k) & LOW),
    ("other", |x, k| turned(PrimOp::Or, and(add(x.clone(), int(1)), LOW), x, k), |x, k| shr((x.wrapping_add(1) & LOW) | (x << 32), k) & LOW),
    ("fewer", |x, k| turned(PrimOp::Or, and(x.clone(), 0xffff), x, k), |x, k| shr((x & 0xffff) | (x << 32), k) & LOW),
    (
        "nearer",
        |x, k| and(shr_u(prim(PrimOp::Xor, vec![and(x.clone(), LOW), shl(x, 31)]), k), LOW),
        |x, k| shr((x & LOW) ^ (x << 31), k) & LOW,
    ),
    (
        "signed",
        |x, k| and(prim(PrimOp::ShrS, vec![prim(PrimOp::Or, vec![and(x.clone(), LOW), shl(x, 32)]), int(k)]), LOW),
        |x, k| (((x & LOW) | (x << 32)) >> k) & LOW,
    ),
];

const VALUES: &[i64] =
    &[0, 1, -1, 5, LOW, 1 << 31, 1 << 32, i64::MIN, i64::MAX, 0x0123_4567_89AB_CDEF, -0x7000_0000_0000_1234, 0x8000_0001, 0x7fff_ffff];

#[test]
fn low_halves_and_their_rotations() {
    for &(name, make, means) in SHAPES {
        let mut pb = ProgramBuilder::new();
        let counts: Vec<i64> = (0..35).collect();
        let fs: Vec<FuncId> = counts.iter().map(|k| pb.func("turn", &[Ty::I64], Ty::I64, |_, p| make(p[0].clone(), *k))).collect();
        let mut want = Vec::new();
        let mut steps = Vec::new();
        for (f, k) in fs.iter().zip(&counts) {
            for &x in VALUES {
                steps.push(print(call(*f, vec![int(x)])));
                want.push(means(x, *k));
            }
        }
        let main = pb.func("main", &[], Ty::I64, |fb, _| steps.into_iter().rev().fold(int(0), |rest, s| fb.seq(s, rest)));
        expect(name, pb.finish(main), &want, 0);
    }
}

/// Twenty numbers at once, more than there are registers, each turned again and again: so operands
/// and results also stand in memory.
#[test]
fn rotations_of_more_numbers_than_registers() {
    const N: usize = 20;
    let step = |x: i64, y: i64, k: u32| i64::from((x.wrapping_add(y) as u32).rotate_right(k));
    let mut pb = ProgramBuilder::new();
    let params = vec![Ty::I64; N + 1];
    let f = pb.declare("mix", &params, Ty::I64);
    pb.define(f, |fb, p| {
        let done = p[1..].iter().cloned().reduce(add).expect("some");
        // `let x = p[i] + p[i + 1]` for all, then the call with each turned.
        let xs: Vec<LocalId> = (0..N).map(|_| fb.fresh(Ty::I64)).collect();
        let mut args = vec![sub(p[0].clone(), int(1))];
        args.extend(xs.iter().enumerate().map(|(i, x)| {
            let x = || Expr::Local(*x);
            turned(PrimOp::Or, and(x(), LOW), x(), 1 + i as i64)
        }));
        let again = xs.iter().enumerate().rev().fold(call(f, args), |body, (i, x)| Expr::Let {
            local: *x,
            val: Box::new(add(p[1 + i].clone(), p[1 + (i + 1) % N].clone())),
            body: Box::new(body),
        });
        if_(eq(p[0].clone(), int(0)), done, again, Ty::I64)
    });
    let mut want: Vec<i64> = (0..N as i64).map(|i| i * 0x1234_5678_9abc).collect();
    let args = std::iter::once(int(50)).chain(want.iter().map(|x| int(*x))).collect();
    let main = pb.func("main", &[], Ty::I64, |fb, _| fb.seq(print(call(f, args)), int(0)));
    for _ in 0..50 {
        want = (0..N).map(|i| step(want[i], want[(i + 1) % N], 1 + i as u32)).collect();
    }
    expect("many", pb.finish(main), &[want.iter().fold(0, |a: i64, x| a.wrapping_add(*x))], 0);
}
