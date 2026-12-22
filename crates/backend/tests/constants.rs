//! Division, remainder and multiplication by constants, which the native optimiser turns
//! into other instructions: every constant from -70 to 70, every power of two and its
//! neighbours with both signs, and random ones, over extreme and random operands. The
//! interpreter divides, so it is the reference.

mod common;
use common::*;

fn divisors() -> Vec<i64> {
    let mut d: Vec<i64> = (-70..=70).collect();
    for k in 6..64 {
        let p = 1i64 << k;
        for n in [p.wrapping_sub(1), p, p.wrapping_add(1)] {
            d.extend([n, n.wrapping_neg()]);
        }
    }
    let mut rng = Rng(1);
    for _ in 0..200 {
        let r = rng.next() as i64;
        d.push(r >> rng.below(60));
    }
    d.extend([100, 1000, 10_000, 65_521, 1_000_003, 1_000_000_007, i64::MAX - 1]);
    d.retain(|d| *d != 0);
    d
}

fn operands() -> Vec<i64> {
    let mut x: Vec<i64> = (-9..=9).collect();
    for k in [6, 31, 32, 33, 62, 63] {
        let p = 1i64 << k;
        x.extend([p.wrapping_sub(1), p, p.wrapping_add(1), p.wrapping_neg(), p.wrapping_neg().wrapping_sub(1)]);
    }
    let mut rng = Rng(2);
    x.extend((0..12).map(|i| rng.next() as i64 >> (5 * i)));
    x
}

/// For each divisor `d` a function that folds, over the operands `x` in memory, the values
/// `body(x, d)`, and prints the result; so a wrong line names the divisor.
fn check_constants(name: &str, body: impl Fn(Expr, i64) -> Vec<Expr>) {
    let xs = operands();
    let programs: Vec<(String, Program)> = divisors()
        .chunks(80)
        .map(|chunk| {
            let mut pb = ProgramBuilder::new();
            let fs: Vec<FuncId> = chunk
                .iter()
                .map(|&d| {
                    let f = pb.declare(&format!("by_{}", d), &[Ty::I64, Ty::I64], Ty::I64);
                    pb.define(f, |fb, p| {
                        let (i, sum) = (p[0].clone(), p[1].clone());
                        let step = fb.let_(Ty::I64, load64(mul(i.clone(), int(8))), |_, x| {
                            // `d` itself is an operand as well: `d / d`, `(d - 1) / d`.
                            let near = add(x.clone(), int(d));
                            let all = body(x, d).into_iter().chain(body(near, d));
                            let sum = all.fold(sum.clone(), |s, v| add(mul(s, int(0x5851_F42D_4C95_7F2D)), v));
                            call(f, vec![add(i.clone(), int(1)), sum])
                        });
                        if_(lt(i, int(xs.len() as i64)), step, sum, Ty::I64)
                    });
                    f
                })
                .collect();
            let main = pb.func("main", &[], Ty::I64, |fb, _| {
                let calls = fs.iter().rev().fold(int(0), |rest, f| fb.seq(print(call(*f, vec![int(0), int(0)])), rest));
                xs.iter().enumerate().fold(calls, |rest, (i, x)| fb.seq(store64(int(8 * i as i64), int(*x)), rest))
            });
            (format!("{} by {}..{}", name, chunk[0], chunk[chunk.len() - 1]), pb.finish(main))
        })
        .collect();
    check_all(&programs);
}

#[test]
fn quotients() {
    check_constants("quotients", |x, d| vec![div(x, int(d))]);
}

#[test]
fn remainders() {
    check_constants("remainders", |x, d| vec![rem(x, int(d))]);
}

#[test]
fn quotients_and_remainders_of_values_that_are_not_negative() {
    let clear = |x| prim(PrimOp::And, vec![x, int(i64::MAX)]);
    check_constants("non-negative", |x, d| {
        let half = prim(PrimOp::ShrU, vec![x.clone(), int(1)]);
        vec![div(clear(x.clone()), int(d)), rem(clear(x), int(d)), div(half.clone(), int(d)), rem(half, int(d))]
    });
}

/// The smaller the dividend can be, the shorter the code: limits on each side of where a
/// 32-bit multiplier stops being enough, and ones only a comparison tells.
#[test]
fn quotients_and_remainders_of_values_with_a_limit() {
    let masked = |x: &Expr, k: u32| prim(PrimOp::And, vec![x.clone(), int((1i64 << k) - 1)]);
    check_constants("limited", |x, d| {
        let mut all: Vec<Expr> = Vec::new();
        for k in [7, 20, 32, 47, 57] {
            all.extend([div(masked(&x, k), int(d)), rem(masked(&x, k), int(d))]);
        }
        // `if 0 <= x && x < 1000000 { x / d + x % d } else { x }`
        let sum = add(div(x.clone(), int(d)), rem(x.clone(), int(d)));
        let below = if_(lt(x.clone(), int(1_000_000)), sum.clone(), x.clone(), Ty::I64);
        all.push(if_(le(int(0), x.clone()), below, x.clone(), Ty::I64));
        // The same with a lower limit that lets negative numbers in.
        all.push(if_(le(int(-1), x.clone()), sum, x, Ty::I64));
        all
    });
}

#[test]
fn products_and_divisibility() {
    check_constants("products", |x, d| {
        let divides = if_(eq(rem(x.clone(), int(d)), int(0)), int(5), int(9), Ty::I64);
        vec![mul(x.clone(), int(d)), mul(add(x, int(3)), int(d)), divides]
    });
}

#[test]
fn division_by_variables() {
    // Both operands from memory, so the general code runs, on each side of 2^32.
    let mut pb = ProgramBuilder::new();
    let xs = operands();
    let n = xs.len() as i64;
    let f = pb.declare("pairs", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(f, |fb, p| {
        let (k, sum) = (p[0].clone(), p[1].clone());
        let at = |i| load64(mul(i, int(8)));
        let (row, column) = (div(k.clone(), int(n)), rem(k.clone(), int(n)));
        let step = fb.let_(Ty::I64, at(row), |fb, x| {
            fb.let_(Ty::I64, at(column), |fb, y| {
                let y = if_(eq(y.clone(), int(0)), int(1), y, Ty::I64);
                fb.let_(Ty::I64, y, |fb, y| {
                    fb.let_(Ty::I64, div(x.clone(), y.clone()), |fb, q| {
                        fb.let_(Ty::I64, rem(x, y), |fb, r| {
                            let shown = print(add(q.clone(), mul(r.clone(), int(1_000_003))));
                            let next = add(mul(sum.clone(), int(31)), sub(q, r));
                            fb.seq(shown, call(f, vec![add(k.clone(), int(1)), next]))
                        })
                    })
                })
            })
        });
        if_(lt(k.clone(), int(n * n)), step, sum, Ty::I64)
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let run = call(f, vec![int(0), int(0)]);
        xs.iter().enumerate().fold(run, |rest, (i, x)| fb.seq(store64(int(8 * i as i64), int(*x)), rest))
    });
    check("division by variables", pb.finish(main));
}
