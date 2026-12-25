//! Random programs whose functions divide what they get from each other: `range/calls.rs` finds out what
//! the parameters and results of a function may be from all calls of the program, and a division by a
//! constant whose dividend cannot be negative gets shorter code. The interpreter is the reference.

mod common;
use common::*;

const SEEDS: u64 = 300;

/// Divisors with code of their own: powers of two, small and large ones, and negative ones.
const BY: [i64; 14] = [2, 3, 7, 8, 10, 16, 1000, 4096, 714_025, 1 << 40, i64::MAX, -2, -7, i64::MIN];

/// Numbers around the places where intervals are cut off.
const ENDS: [i64; 13] = [i64::MIN, i64::MIN + 1, -(1 << 40), -4097, -1, 0, 1, 5, 4096, 714_024, 1 << 31, 1 << 40, i64::MAX];

/// What a function does with the result of a call.
type Rest = Box<dyn FnOnce(&mut Fb, Expr) -> Expr>;

fn number(rng: &mut Rng) -> i64 {
    match rng.below(4) {
        0 => ENDS[rng.below(ENDS.len())],
        1 => rng.below(2000) as i64 - 300,
        _ => rng.below(100_000) as i64,
    }
}

/// Something computed from `x` and `y`, most of the time with a division on the way.
fn step(rng: &mut Rng, x: &Expr, y: &Expr) -> Expr {
    let by = BY[if rng.chance(70) { rng.below(9) } else { rng.below(BY.len()) }];
    match rng.below(9) {
        0 | 1 => rem(add(mul(x.clone(), int(1366)), int(150_889)), int(by)),
        2 => rem(x.clone(), int(by)),
        3 => prim(PrimOp::Div, vec![x.clone(), int(by)]),
        4 => add(x.clone(), int(number(rng))),
        5 => prim(PrimOp::And, vec![x.clone(), y.clone()]),
        6 => sub(x.clone(), y.clone()),
        7 => if_(lt(x.clone(), y.clone()), y.clone(), x.clone(), Ty::I64),
        _ => rem(add(x.clone(), y.clone()), int(by)),
    }
}

/// Some functions of `n`, which gets smaller with each call, and two more numbers. They call each other and
/// themselves, with what they computed, got back or got themselves.
#[test]
fn functions_that_divide_what_they_get() {
    let programs: Vec<(String, Program)> = (0..SEEDS)
        .map(|s| {
            let rng = &mut Rng(s * 104_729 + 5);
            let mut pb = ProgramBuilder::new();
            let count = 2 + rng.below(4);
            let funs: Vec<FuncId> = (0..count).map(|k| pb.declare(&format!("f{k}"), &[Ty::I64; 3], Ty::I64)).collect();
            for f in &funs {
                pb.define(*f, |fb, p| {
                    let (n, x, y) = (p[0].clone(), p[1].clone(), p[2].clone());
                    let calls = 1 + rng.below(2);
                    let (first, last) = (step(rng, &x, &y), step(rng, &y, &x));
                    let end = [step(rng, &x, &y), x.clone(), int(number(rng))][rng.below(3)].clone();
                    let plan: Vec<(FuncId, u64, bool)> = (0..calls).map(|_| (funs[rng.below(count)], rng.next(), rng.chance(40))).collect();
                    let body = fb.let_(Ty::I64, first, |fb, a| {
                        let mut then: Rest = Box::new(move |_, r| add(rem(r, int(1_000_003)), last));
                        for (g, seed, guarded) in plan {
                            let (a, x, n, y, next) = (a.clone(), x.clone(), n.clone(), y.clone(), then);
                            then = Box::new(move |fb, r| {
                                let rng = &mut Rng(seed);
                                let given = [a.clone(), x.clone(), y.clone(), r.clone(), int(number(rng))];
                                let mut args = vec![sub(n, int(1 + rng.below(2) as i64))];
                                args.extend((0..2).map(|_| given[rng.below(5)].clone()));
                                let mut result = call(g, args);
                                if guarded {
                                    // Only numbers from here on get to the call.
                                    result = if_(lt(a.clone(), int(number(rng))), r.clone(), result, Ty::I64);
                                }
                                let result = step(rng, &result, &a);
                                fb.let_(Ty::I64, result, |fb, r| next(fb, r))
                            });
                        }
                        then(fb, a)
                    });
                    if_(lt(n, int(1)), end, body, Ty::I64)
                });
            }
            let starts: Vec<(FuncId, i64, i64, i64)> =
                (0..1 + rng.below(4)).map(|_| (funs[rng.below(count)], rng.below(7) as i64, number(rng), number(rng))).collect();
            // `again(i, x)`: a loop that calls each of them, with its own state now and then.
            let own = rng.next();
            let again = pb.declare("again", &[Ty::I64, Ty::I64], Ty::I64);
            pb.define(again, |fb, p| {
                let rng = &mut Rng(own);
                let next = step(rng, &p[1], &p[0]);
                let mut rest = call(again, vec![sub(p[0].clone(), int(1)), next]);
                for (f, n, x, y) in &starts {
                    let x = if rng.chance(40) { p[1].clone() } else { int(*x) };
                    let shown = fb.let_(Ty::I64, call(*f, vec![int(*n), x, int(*y)]), |_, r| print(r));
                    rest = fb.seq(shown, rest);
                }
                if_(lt(int(0), p[0].clone()), rest, p[1].clone(), Ty::I64)
            });
            let (turns, first) = (1 + rng.below(4) as i64, number(rng));
            let main = pb.func("main", &[], Ty::I64, |_, _| call(again, vec![int(turns), int(first)]));
            (format!("across {s}"), pb.finish(main))
        })
        .collect();
    for part in programs.chunks(100) {
        check_all(part);
    }
}

/// Calls that start at 5 and go on with remainders, from two places, and one with a negative number where
/// `negative`: then the sign counts.
#[test]
fn a_generator_that_is_called_from_several_places() {
    for negative in [false, true] {
        let mut pb = ProgramBuilder::new();
        let run = pb.declare("run", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
        pb.define(run, |fb, p| {
            let (n, x, sum) = (p[0].clone(), p[1].clone(), p[2].clone());
            let next = fb.let_(Ty::I64, rem(add(mul(x.clone(), int(1366)), int(150_889)), int(714_025)), |_, y| {
                call(run, vec![sub(n.clone(), int(1)), y.clone(), add(mul(sum, int(3)), rem(y, int(250_000)))])
            });
            if_(lt(n, int(1)), add(mul(rem(p[2].clone(), int(1 << 30)), int(1 << 20)), x), next, Ty::I64)
        });
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            let first = call(run, vec![int(20), int(if negative { -600_000 } else { 5 }), int(0)]);
            fb.let_(Ty::I64, first, |fb, a| {
                let start = prim(PrimOp::And, vec![a.clone(), int((1 << 20) - 1)]);
                let second = call(run, vec![int(30), start, int(1)]);
                fb.let_(Ty::I64, second, |fb, b| {
                    let end = fb.seq(print(b), int(0));
                    fb.seq(print(a), end)
                })
            })
        });
        check_all(&[(format!("generator, negative: {negative}"), pb.finish(main))]);
    }
}

/// `f(n, x) = (f(n - 1, x * 5 + 1) * 31) ^ (x % 1009)`: each call gets a larger number than all before, up to
/// the end of `i64` and over it. A bound found too early would be too small for the division.
#[test]
fn a_number_that_grows_with_each_call() {
    let mut pb = ProgramBuilder::new();
    let f = pb.declare("f", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(f, |fb, p| {
        let below = call(f, vec![sub(p[0].clone(), int(1)), add(mul(p[1].clone(), int(5)), int(1))]);
        let more = fb.let_(Ty::I64, below, |_, r| {
            let rest = prim(PrimOp::Xor, vec![mul(r, int(31)), rem(p[1].clone(), int(1009))]);
            prim(PrimOp::Xor, vec![rest, prim(PrimOp::Div, vec![p[1].clone(), int(8)])])
        });
        if_(lt(p[0].clone(), int(1)), rem(p[1].clone(), int(7)), more, Ty::I64)
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        [3, 12, 26, 29, 60].iter().fold(int(0), |all, n| {
            let shown = print(call(f, vec![int(*n), int(1)]));
            fb.seq(shown, all)
        })
    });
    check_all(&[("growing".to_string(), pb.finish(main))]);
}

/// Divisions of two numbers out of memory that a mask or a comparison bounds, around the 32 bits below which x86-64 has
/// a short form: each bound by itself, too large by one, or for one of the two only.
#[test]
fn divisions_by_a_variable_with_known_bounds() {
    const EDGES: [i64; 14] =
        [0, 1, 2, 3, 1000, i32::MAX as i64, 1 << 31, u32::MAX as i64 - 1, u32::MAX as i64, 1 << 32, (1 << 32) + 1, i64::MAX, -1, i64::MIN];
    let bounds = [0xFF, i32::MAX as i64, u32::MAX as i64, 1 << 32, 0x1_FFFF_FFFF, i64::MAX, -1];
    let programs: Vec<(String, Program)> = (0..80)
        .map(|s| {
            let rng = &mut Rng(s * 31 + 7);
            let mut pb = ProgramBuilder::new();
            // `x` within a bound, or 1 where a divisor would be 0 or a comparison says that it is not.
            let mut within = |x: Expr, divisor: bool, fb: &mut Fb| {
                let k = int(bounds[rng.below(bounds.len())]);
                let lowest = i64::from(divisor);
                let masked = rng.chance(50);
                fb.let_(Ty::I64, if masked { prim(PrimOp::And, vec![x, k.clone()]) } else { x }, |_, x| {
                    let least = if masked {
                        if_(eq(x.clone(), int(0)), int(lowest), x, Ty::I64)
                    } else {
                        if_(lt(x.clone(), int(lowest)), int(1), x, Ty::I64)
                    };
                    if masked {
                        least
                    } else {
                        if_(le(least.clone(), k), least, int(1), Ty::I64)
                    }
                })
            };
            let f = pb.func("f", &[Ty::I64, Ty::I64], Ty::Unit, |fb, p| {
                let mut all = print(int(7));
                for op in [PrimOp::Div, PrimOp::Rem, PrimOp::Div, PrimOp::Rem] {
                    let (a, b) = (within(p[0].clone(), false, fb), within(p[1].clone(), true, fb));
                    let one = fb.let_(Ty::I64, a, |fb, a| fb.let_(Ty::I64, b, |_, b| print(prim(op, vec![a, b]))));
                    all = fb.seq(one, all);
                }
                all
            });
            let main = pb.func("main", &[], Ty::I64, |fb, _| {
                let mut all = int(0);
                for k in 0..(EDGES.len() * EDGES.len()) as i64 {
                    let n = EDGES.len() as i64;
                    let one = call(f, vec![load64(int(64 + 8 * (k / n))), load64(int(64 + 8 * (k % n)))]);
                    all = fb.seq(one, all);
                }
                all
            });
            let mut p = pb.finish(main);
            p.data = vec![(64, EDGES.iter().flat_map(|e| e.to_le_bytes()).collect())];
            (format!("bounds {s}"), p)
        })
        .collect();
    check_all(&programs);
}
