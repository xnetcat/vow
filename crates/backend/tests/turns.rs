//! Random programs for two rewrites of the native optimiser: loops whose turns mostly end early, in one of
//! several `continue`s (`x86opt/place.rs` lets such a loop begin with its end), and branches whose two
//! sides do the same with other values (`a64twins.rs` leaves one side). The interpreter is the reference.

mod common;
use common::*;

const SEEDS: u64 = 200;

fn check_shape(name: &str, build: impl Fn(&mut Rng) -> Program) {
    let programs: Vec<(String, Program)> = (0..SEEDS).map(|s| (format!("{name} {s}"), build(&mut Rng(s * 7919 + 17)))).collect();
    for part in programs.chunks(100) {
        check_all(part);
    }
}

fn pick(rng: &mut Rng, from: &[Expr]) -> Expr {
    from[rng.below(from.len())].clone()
}

fn arith(a: Expr, b: Expr, rng: &mut Rng) -> Expr {
    let ops = [PrimOp::Add, PrimOp::Sub, PrimOp::Mul, PrimOp::And, PrimOp::Or, PrimOp::Xor];
    prim(ops[rng.below(ops.len())], vec![a, b])
}

/// The word of the 64 at address 64 that `x` chooses.
fn word(x: Expr) -> Expr {
    add(int(64), mul(prim(PrimOp::And, vec![x, int(63)]), int(8)))
}

/// `body` after 64 words of random numbers are in memory, and then a sum over them.
fn with_words(fb: &mut Fb, rng: &mut Rng, sum: FuncId, body: Expr) -> Expr {
    let mut all = fb.let_(Ty::I64, body, |fb, r| {
        let left = call(sum, vec![int(0), int(0)]);
        fb.seq(print(r.clone()), fb_print(left, r))
    });
    for k in 0..64 {
        all = fb.seq(store64(int(64 + 8 * k), int(rng.next() as i64 >> rng.below(63))), all);
    }
    all
}

fn fb_print(shown: Expr, then: Expr) -> Expr {
    if_(eq(shown.clone(), int(0)), then.clone(), add(then, shown), Ty::I64)
}

fn sum_of_words(pb: &mut ProgramBuilder) -> FuncId {
    let sum = pb.declare("sum", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(sum, |_, p| {
        let next = add(mul(p[1].clone(), int(31)), load64(word(p[0].clone())));
        if_(lt(p[0].clone(), int(64)), call(sum, vec![add(p[0].clone(), int(1)), next]), p[1].clone(), Ty::I64)
    });
    sum
}

/// `for i in 0..n`, `for c in 0..m`: some tests that each end the turn, and then work: stores, output, a
/// call of the outer function or an early way out.
#[test]
fn turns_that_end_early() {
    check_shape("early", |rng| {
        let mut pb = ProgramBuilder::new();
        let sum = sum_of_words(&mut pb);
        let nested = rng.chance(60);
        let inner = pb.declare("inner", &[Ty::I64; 4], Ty::I64);
        let outer = pb.declare("outer", &[Ty::I64; 3], Ty::I64);
        let tests = 1 + rng.below(4);
        let (leaves, prints, recursive) = (rng.chance(30), rng.chance(20), nested && rng.chance(30));
        pb.define(inner, |fb, p| {
            let (c, m, x, acc) = (p[0].clone(), p[1].clone(), p[2].clone(), p[3].clone());
            let turn = |x: Expr, acc: Expr| call(inner, vec![add(c.clone(), int(1)), m.clone(), x, acc]);
            let next = add(mul(x.clone(), int(6_364_136_223)), int(12_345));
            let mut work = turn(next.clone(), arith(acc.clone(), load64(word(add(c.clone(), int(3)))), rng));
            if recursive {
                let below = call(outer, vec![sub(m.clone(), int(3)), int(2), acc.clone()]);
                work = fb.let_(Ty::I64, below, |_, r| turn(next.clone(), r));
            }
            if prints {
                work = fb.seq(print(acc.clone()), work);
            }
            work = fb.seq(store64(word(x.clone()), arith(acc.clone(), c.clone(), rng)), work);
            if leaves {
                work = if_(eq(rem(x.clone(), int(97)), int(5)), acc.clone(), work, Ty::I64);
            }
            for k in 0..tests {
                let at = pick(rng, &[c.clone(), add(c.clone(), x.clone()), prim(PrimOp::ShrU, vec![x.clone(), int(20 + k as i64)])]);
                let test = match rng.below(3) {
                    0 => eq(prim(PrimOp::And, vec![load64(word(at)), int(3)]), int(0)),
                    1 => lt(load64(word(at)), pick(rng, &[acc.clone(), int(0), int(1000)])),
                    _ => le(arith(at, c.clone(), rng), pick(rng, &[x.clone(), int(7)])),
                };
                // Some change nothing but the counter, some a value, too.
                let changed = if rng.chance(60) { acc.clone() } else { arith(acc.clone(), int(k as i64 + 1), rng) };
                let end = turn(if rng.chance(70) { next.clone() } else { x.clone() }, changed);
                work = if_(test, end, work, Ty::I64);
            }
            if_(lt(c.clone(), m.clone()), work, acc.clone(), Ty::I64)
        });
        pb.define(outer, |fb, p| {
            let (m, i, acc) = (p[0].clone(), p[1].clone(), p[2].clone());
            let row = call(inner, vec![int(0), m.clone(), add(mul(i.clone(), int(77_777)), acc.clone()), acc.clone()]);
            let rest = fb.let_(Ty::I64, row, |_, r| call(outer, vec![m.clone(), sub(i.clone(), int(1)), r]));
            if_(lt(int(0), i.clone()), rest, acc.clone(), Ty::I64)
        });
        let sizes: Vec<i64> = (0..4).map(|_| [0, 1, 2, 3, 9, 14][rng.below(6)]).collect();
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            let mut body = int(1);
            for m in sizes {
                body = fb.let_(Ty::I64, body, |_, r| call(outer, vec![int(m), int(if nested { 6 } else { 1 }), r]));
            }
            with_words(fb, rng, sum, body)
        });
        pb.finish(main)
    });
}

/// `loop (at, x, y, n)`: a branch whose sides store, print and go on alike, with values that may be
/// different, the same or exchanged; the condition is of integers or of floats, NaN among them.
#[test]
fn sides_that_are_alike() {
    check_shape("sides", |rng| {
        let mut pb = ProgramBuilder::new();
        let sum = sum_of_words(&mut pb);
        let run = pb.declare("run", &[Ty::I64; 4], Ty::I64);
        let steps = 1 + rng.below(3);
        // Now and then one side has something of its own, and then both have to stay.
        let (floats, odd, inner) = (rng.chance(30), rng.chance(15), rng.chance(40));
        let seed = rng.next();
        pb.define(run, |fb, p| {
            let (at, x, y, n) = (p[0].clone(), p[1].clone(), p[2].clone(), p[3].clone());
            let loaded = [load64(word(at.clone())), load64(word(add(at.clone(), int(1))))];
            let [l, r] = loaded;
            let body = fb.let_(Ty::I64, l, |fb, l| {
                fb.let_(Ty::I64, r, |fb, r| {
                    let side = |fb: &mut Fb, first: bool| {
                        let mut same = Rng(seed);
                        let other = |same: &mut Rng, of: [&Expr; 2]| match same.below(4) {
                            0 => of[0].clone(),
                            1 => of[usize::from(!first)].clone(),
                            _ => of[usize::from(first)].clone(),
                        };
                        let to = other(&mut same, [&at, &x]);
                        let next = vec![
                            add(mul(other(&mut same, [&at, &y]), int(2)), int(1)),
                            other(&mut same, [&l, &r]),
                            other(&mut same, [&y, &x]),
                            sub(n.clone(), int(1)),
                        ];
                        let mut rest = call(run, next);
                        if inner {
                            let c = lt(other(&mut same, [&l, &r]), int(100));
                            let again = vec![other(&mut same, [&r, &l]), y.clone(), int(3), sub(n.clone(), int(2))];
                            rest = if_(c, rest, call(run, again), Ty::I64);
                        }
                        for k in 0..steps {
                            let v = other(&mut same, [&l, &r]);
                            rest = match same.below(5) {
                                0 => fb.seq(print(v), rest),
                                1 => fb.seq(store8(word(to.clone()), v), rest),
                                _ => fb.seq(store64(word(add(to.clone(), int(k as i64))), v), rest),
                            };
                        }
                        if odd && first {
                            rest = fb.seq(print(int(-1)), rest);
                        }
                        rest
                    };
                    let cond = if floats {
                        let f = |x: &Expr| prim(PrimOp::FFromBits, vec![x.clone()]);
                        prim(PrimOp::FLt, vec![f(&l), f(&r)])
                    } else {
                        lt(l.clone(), r.clone())
                    };
                    let (t, f) = (side(fb, true), side(fb, false));
                    if_(cond, t, f, Ty::I64)
                })
            });
            if_(lt(int(0), n), body, add(x.clone(), y.clone()), Ty::I64)
        });
        let start = rng.next() as i64 >> rng.below(60);
        let turns = 1 + rng.below(40) as i64;
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            let body = call(run, vec![int(0), int(start), int(9), int(turns)]);
            with_words(fb, rng, sum, body)
        });
        pb.finish(main)
    });
}
