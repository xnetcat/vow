//! Random programs of the shapes that particular rewrites of the native optimiser look
//! for, in every mode: chains of comparisons with constants (jump tables, copies of a
//! loop's dispatch), functions that return early on some paths (registers saved later or
//! not at all), values in memory that are changed in place or written back as they were,
//! loads that only a condition makes valid, the same two values compared several times
//! over, and recursion whose results are added up.

mod common;
use common::*;

const EXTREMES: [i64; 10] = [0, 1, -1, 2, 255, 256, 1 << 31, i64::MAX, i64::MIN, -(1 << 40)];
const SEEDS: u64 = 250;

fn pick(rng: &mut Rng, from: &[Expr]) -> Expr {
    from[rng.below(from.len())].clone()
}

fn arith(a: Expr, b: Expr, rng: &mut Rng) -> Expr {
    let ops = [PrimOp::Add, PrimOp::Sub, PrimOp::Mul, PrimOp::And, PrimOp::Or, PrimOp::Xor];
    prim(ops[rng.below(ops.len())], vec![a, b])
}

fn check_shape(name: &str, build: impl Fn(&mut Rng) -> Program) {
    let programs: Vec<(String, Program)> = (0..SEEDS).map(|s| (format!("{name} {s}"), build(&mut Rng(s * 7919 + 17)))).collect();
    for part in programs.chunks(125) {
        check_all(part);
    }
}

/// `run(i, x, y)`: each time around, `op` comes from `x` or from memory and selects a case.
#[test]
fn chains_of_comparisons_with_constants() {
    check_shape("dispatch", |rng| {
        let mut pb = ProgramBuilder::new();
        let run = pb.declare("run", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
        let cases = 2 + rng.below(9);
        let spread = [1, 1, 1, 2, 5, 40][rng.below(6)];
        let from = [0, 0, 0, 1, -3][rng.below(5)];
        // Some constants repeat; the first case with a constant decides.
        let keys: Vec<i64> = (0..cases).map(|k| from + spread * if rng.chance(15) { rng.below(cases) } else { k } as i64).collect();
        let range = spread * cases as i64 + 3;
        let (memory, shuffled, tail) = (rng.chance(50), rng.chance(30), rng.chance(70));
        let seeds: Vec<u64> = (0..=cases).map(|_| rng.next()).collect();
        let order: Vec<usize> = (0..cases).map(|k| if shuffled { (k * 5 + 3) % cases } else { k }).collect();
        pb.define(run, |fb, p| {
            let (i, x, y) = (p[0].clone(), p[1].clone(), p[2].clone());
            let raw = sub(rem(x.clone(), int(range)), int(1));
            let op = if memory { load64(add(int(64), mul(prim(PrimOp::And, vec![x.clone(), int(7)]), int(8)))) } else { raw };
            let body = fb.let_(Ty::I64, op, |fb, op| {
                let arm = |fb: &mut Fb, k: usize| {
                    let mut r = Rng(seeds[k]);
                    let new = arith(y.clone(), pick(&mut r, &[x.clone(), i.clone(), op.clone(), int(k as i64 * 3 + 1)]), &mut r);
                    let next = add(mul(x.clone(), int(6_364_136_223)), int(k as i64 + 1));
                    match r.below(6) {
                        0 => fb.seq(print(add(y.clone(), int(k as i64))), call(run, vec![sub(i.clone(), int(1)), next, new])),
                        1 if memory => fb.seq(
                            store64(add(int(64), mul(prim(PrimOp::And, vec![i.clone(), int(7)]), int(8))), sub(op.clone(), int(2))),
                            call(run, vec![sub(i.clone(), int(1)), next, new]),
                        ),
                        2 if !tail => new,
                        _ => call(run, vec![sub(i.clone(), int(1)), next, new]),
                    }
                };
                let mut chain = arm(fb, cases);
                for &k in order.iter().rev() {
                    chain = if_(eq(op.clone(), int(keys[k])), arm(fb, k), chain, Ty::I64);
                }
                chain
            });
            if_(lt(int(0), i.clone()), body, y.clone(), Ty::I64)
        });
        let start = rng.next() as i64;
        let values: Vec<i64> =
            (0..8).map(|_| if rng.chance(20) { EXTREMES[rng.below(10)] } else { from + rng.below(range as usize) as i64 }).collect();
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let mut body = fb.let_(Ty::I64, call(run, vec![int(300), int(start), int(5)]), |fb, r| fb.seq(print(r.clone()), r));
            if memory {
                for (k, v) in values.iter().enumerate() {
                    body = fb.seq(store64(int(64 + 8 * k as i64), int(*v)), body);
                }
            }
            body
        });
        pb.finish(m)
    });
}

/// Recursive functions with a way out before the first call.
#[test]
fn functions_that_return_early() {
    check_shape("early return", |rng| {
        let mut pb = ProgramBuilder::new();
        let pair = pb.data("Pair", &[("mk", &[Ty::I64, Ty::I64]), ("none", &[])]);
        let n = 1 + rng.below(8);
        let wide = rng.chance(40);
        let ret = if wide { Ty::Data(pair) } else { Ty::I64 };
        let f = pb.declare("f", &vec![Ty::I64; n], ret);
        let calls = 1 + rng.below(3);
        let second = rng.chance(50);
        pb.define(f, |fb, p| {
            let make = |a: Expr, b: Expr| if wide { ctor(pair, 0, vec![a, b]) } else { sub(a, b) };
            let early = make(arith(pick(rng, p), int(3), rng), pick(rng, p));
            let other = if wide { ctor(pair, 1, vec![]) } else { arith(pick(rng, p), pick(rng, p), rng) };
            // The calls, each with one argument less by one, then a sum that needs values
            // from before them.
            let mut sums = Vec::new();
            let kept = arith(pick(rng, p), pick(rng, p), rng);
            let slow = fb.let_(Ty::I64, kept, |fb, kept| {
                let locals: Vec<LocalId> = (0..calls).map(|_| fb.fresh(ret)).collect();
                sums.push(kept);
                let mut parts = Vec::new();
                for (k, v) in locals.iter().enumerate() {
                    let args = (0..n).map(|i| if i == 0 { sub(p[0].clone(), int(1 + k as i64)) } else { pick(rng, p) }).collect();
                    parts.push((*v, call(f, args)));
                }
                let mut total = add(pick(rng, p), sums[0].clone());
                for v in &locals {
                    let part = if wide {
                        fb.match_(Expr::Local(*v), pair, Ty::I64, |_, c, x| if c == 0 { sub(x[0].clone(), x[1].clone()) } else { int(77) })
                    } else {
                        Expr::Local(*v)
                    };
                    total = arith(total, part, rng);
                }
                let mut body = make(total, pick(rng, p));
                for (v, val) in parts.into_iter().rev() {
                    body = Expr::Let { local: v, val: Box::new(val), body: Box::new(body) };
                }
                body
            });
            let slow = if second { if_(eq(rem(pick(rng, p), int(5)), int(2)), other, slow, ret) } else { slow };
            if_(le(p[0].clone(), int(0)), early, slow, ret)
        });
        let args: Vec<Vec<Expr>> =
            (0..4).map(|k| (0..n).map(|i| if i == 0 { int(k * 2) } else { int(rng.next() as i64 >> rng.below(60)) }).collect()).collect();
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let mut body = int(0);
            for a in args {
                let shown = fb.let_(ret, call(f, a), |fb, r| {
                    if wide {
                        fb.match_(
                            r,
                            pair,
                            Ty::Unit,
                            |fb, c, x| if c == 0 { fb.seq(print(x[0].clone()), print(x[1].clone())) } else { print(int(-7)) },
                        )
                    } else {
                        print(r)
                    }
                });
                body = fb.seq(shown, body);
            }
            body
        });
        pb.finish(m)
    });
}

/// Loads, arithmetic and stores of the same few places, in and out of a loop.
#[test]
fn values_changed_in_place() {
    check_shape("in place", |rng| {
        let mut pb = ProgramBuilder::new();
        let f = pb.declare("f", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
        let steps = 2 + rng.below(8);
        pb.define(f, |fb, p| {
            let (i, base, x) = (p[0].clone(), p[1].clone(), p[2].clone());
            // `base` is 256; the third kind of place may be any of the others.
            let place = |rng: &mut Rng| match rng.below(3) {
                0 => int(256 + 8 * rng.below(4) as i64),
                1 => add(base.clone(), int(8 * rng.below(4) as i64)),
                _ => add(base.clone(), mul(prim(PrimOp::And, vec![i.clone(), int(3)]), int(8))),
            };
            let mut body = call(f, vec![sub(i.clone(), int(1)), base.clone(), add(x.clone(), int(1))]);
            for _ in 0..steps {
                let at = place(rng);
                let by = [x.clone(), i.clone(), int(1), int(-129), int(1 << 40), load64(place(rng))][rng.below(6)].clone();
                let step = match rng.below(6) {
                    0 => store64(at.clone(), arith(by, load64(at), rng)),
                    1 => fb.let_(Ty::I64, load64(at.clone()), |fb, v| fb.seq(store64(at, arith(v.clone(), by, rng)), print(v))),
                    2 => {
                        let between = place(rng);
                        fb.let_(Ty::I64, load64(at.clone()), |fb, v| fb.seq(store64(between, x.clone()), store64(at, arith(v, by, rng))))
                    }
                    3 => store8(add(at.clone(), int(rng.below(8) as i64)), arith(load8(at), by, rng)),
                    _ => store64(at.clone(), arith(load64(at), by, rng)),
                };
                body = fb.seq(step, body);
            }
            if_(lt(int(0), i.clone()), body, x.clone(), Ty::I64)
        });
        let start: Vec<i64> = (0..5).map(|_| rng.next() as i64).collect();
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let mut body = int(1);
            for k in 0..5 {
                body = fb.seq(print(load64(int(256 + 8 * k))), body);
            }
            body = fb.seq(print(call(f, vec![int(7), int(256), int(start[0] >> 7)])), body);
            for (k, v) in start.iter().enumerate() {
                body = fb.seq(store64(int(256 + 8 * k as i64), int(*v)), body);
            }
            body
        });
        pb.finish(m)
    });
}

/// Records read whole and stored whole, with most fields as they were: what is already in
/// memory need not be written, unless something else was written there in between, or the
/// value was read with another width.
#[test]
fn records_written_back() {
    check_shape("written back", |rng| {
        let mut pb = ProgramBuilder::new();
        let f = pb.declare("f", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
        let fields = 2 + rng.below(3) as i64;
        let steps = 1 + rng.below(3);
        pb.define(f, |fb, p| {
            let (i, base, x) = (p[0].clone(), p[1].clone(), p[2].clone());
            let mut body = call(f, vec![sub(i.clone(), int(1)), base.clone(), add(x.clone(), int(1))]);
            for _ in 0..steps {
                // Records overlap by some of their bytes.
                let at = add(base.clone(), mul(prim(PrimOp::And, vec![i.clone(), int(3)]), int([8, 8, 1, 3][rng.below(4)])));
                let narrow: Vec<bool> = (0..fields).map(|_| rng.chance(25)).collect();
                let vals: Vec<LocalId> = narrow.iter().map(|_| fb.fresh(Ty::I64)).collect();
                let field = |k: i64| add(at.clone(), int(8 * k));
                let mut store = Expr::Unit;
                for (k, v) in vals.iter().enumerate().rev() {
                    let v = match rng.below(5) {
                        0 => add(Expr::Local(*v), x.clone()),
                        _ => Expr::Local(*v),
                    };
                    // Now and then with the other width.
                    let to = if narrow[k] != rng.chance(15) { store8(field(k as i64), v) } else { store64(field(k as i64), v) };
                    store = fb.seq(to, store);
                }
                let other = add(base.clone(), int(rng.below(40) as i64));
                store = match rng.below(4) {
                    // Something in between, always or on one path.
                    0 => fb.seq(store8(other, x.clone()), store),
                    1 => fb.seq(if_(lt(load8(other.clone()), x.clone()), store64(other, i.clone()), Expr::Unit, Ty::Unit), store),
                    2 => if_(lt(load64(other), x.clone()), store, Expr::Unit, Ty::Unit),
                    _ => store,
                };
                for (k, v) in vals.iter().enumerate().rev() {
                    let val = if narrow[k] { load8(field(k as i64)) } else { load64(field(k as i64)) };
                    store = Expr::Let { local: *v, val: Box::new(val), body: Box::new(store) };
                }
                body = fb.seq(store, body);
            }
            if_(lt(int(0), i.clone()), body, x.clone(), Ty::I64)
        });
        let start: Vec<i64> = (0..10).map(|_| rng.next() as i64).collect();
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let mut body = int(1);
            for k in 0..10 {
                body = fb.seq(print(load64(int(256 + 8 * k))), body);
            }
            body = fb.seq(print(call(f, vec![int(9), int(256), int(start[0] >> 7)])), body);
            for (k, v) in start.iter().enumerate() {
                body = fb.seq(store64(int(256 + 8 * k as i64), int(*v)), body);
            }
            body
        });
        pb.finish(m)
    });
}

/// Storing a record of which one field changes takes the code of storing that field.
#[test]
fn unchanged_fields_are_not_stored() {
    let program = |whole: bool| {
        let mut pb = ProgramBuilder::new();
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let vals: Vec<LocalId> = (0..3).map(|_| fb.fresh(Ty::I64)).collect();
            let at = |k: usize| add(mem_size(), int(8 * k as i64 - 64));
            let mut body = fb.seq(store64(at(2), add(Expr::Local(vals[2]), int(1))), int(0));
            for k in (0..2).rev().filter(|_| whole) {
                body = fb.seq(store64(at(k), Expr::Local(vals[k])), body);
            }
            for (k, v) in vals.iter().enumerate().rev() {
                body = Expr::Let { local: *v, val: Box::new(load64(at(k))), body: Box::new(body) };
            }
            body
        });
        pb.finish(m)
    };
    let options = vow_backend::Options::default();
    for target in Target::NATIVE {
        let [whole, one] = [true, false].map(|w| vow_backend::emit_native(&program(w), &options, target).unwrap());
        assert_eq!(whole, one, "{target:?}");
    }
}

/// Loads whose address is only valid if a condition holds, which conditional moves or code
/// moved out of a loop would execute although it does not: that crashes the program.
#[test]
fn loads_under_a_condition() {
    const TABLE: i64 = 256;
    const INDICES: i64 = 512;
    // Eight indices of the table, half of them far outside all memory.
    const WILD: [i64; 6] = [1 << 20, -(1 << 20), 1 << 40, -(1 << 40), (1 << 60) - 1, 100_000];
    check_shape("guarded", |rng| {
        let mut pb = ProgramBuilder::new();
        // `f(i, k, sum)`: `k` is the index, or it comes from memory each time around.
        let f = pb.declare("f", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
        let fresh_index = rng.chance(50);
        let two_tests = rng.chance(50);
        let narrow = rng.chance(30);
        let disp = 8 * rng.below(3) as i64;
        let near = [None, Some(-8), Some(8)][rng.below(3)];
        let otherwise = [int(0), int(-7), load64(int(TABLE)), Expr::Local(LocalId(2))][rng.below(4)].clone();
        let use_loaded = rng.below(3);
        pb.define(f, |fb, p| {
            let (i, given, sum) = (p[0].clone(), p[1].clone(), p[2].clone());
            let index = if fresh_index {
                load64(add(int(INDICES), mul(prim(PrimOp::And, vec![i.clone(), int(7)]), int(8))))
            } else {
                given.clone()
            };
            let step = fb.let_(Ty::I64, index, |fb, k| {
                let at = |d: i64| add(add(int(TABLE + 8), mul(k.clone(), int(8))), int(d));
                let loaded = if narrow { load8(at(disp)) } else { load64(at(disp)) };
                let value = match use_loaded {
                    0 => loaded,
                    1 => add(loaded, sum.clone()),
                    _ => sub(mul(i.clone(), int(3)), loaded),
                };
                let guarded = if two_tests {
                    let below = if_(lt(k.clone(), int(8)), value, otherwise.clone(), Ty::I64);
                    if_(le(int(0), k.clone()), below, otherwise.clone(), Ty::I64)
                } else {
                    if_(eq(prim(PrimOp::And, vec![k.clone(), int(-8)]), int(0)), value, otherwise.clone(), Ty::I64)
                };
                fb.let_(Ty::I64, guarded, |fb, v| {
                    // An access next to it, which says nothing about it if it is guarded too.
                    let v = match near {
                        Some(d) => {
                            let other = if_(eq(prim(PrimOp::ShrU, vec![k.clone(), int(3)]), int(0)), load64(at(d)), int(1), Ty::I64);
                            fb.let_(Ty::I64, other, |_, o| prim(PrimOp::Xor, vec![v, o]))
                        }
                        None => v,
                    };
                    call(f, vec![sub(i.clone(), int(1)), given, add(mul(sum.clone(), int(31)), v)])
                })
            });
            if_(lt(int(0), i.clone()), step, sum.clone(), Ty::I64)
        });
        let indices: Vec<i64> = (0..8).map(|_| if rng.chance(50) { rng.below(8) as i64 } else { WILD[rng.below(WILD.len())] }).collect();
        let table: Vec<i64> = (0..13).map(|_| rng.next() as i64).collect();
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let mut body = int(0);
            for k in &indices {
                body = fb.seq(print(call(f, vec![int(9), int(*k), int(1)])), body);
            }
            for (at, values) in [(TABLE, &table), (INDICES, &indices)] {
                for (k, v) in values.iter().enumerate() {
                    body = fb.seq(store64(int(at + 8 * k as i64), int(*v)), body);
                }
            }
            body
        });
        pb.finish(m)
    });
}

/// Decision trees over comparisons of the same values.
#[test]
fn the_same_values_compared_again() {
    fn tree(rng: &mut Rng, fb: &mut Fb, vals: &[Expr], depth: usize) -> Expr {
        if depth == 0 {
            return if rng.chance(30) { int(0) } else { arith(pick(rng, vals), int(rng.below(9) as i64), rng) };
        }
        let cmp = |a: Expr, b: Expr, k: usize| match k {
            0 => lt(a, b),
            1 => le(a, b),
            2 => eq(a, b),
            3 => lt(b, a),
            _ => le(b, a),
        };
        let (a, b) = (vals[0].clone(), vals[rng.below(2) + 1].clone());
        let cond = cmp(a, b, rng.below(5));
        match rng.below(4) {
            // A value chosen by the comparison, between it and the next one.
            0 => {
                let v = if_(cond, pick(rng, vals), int([0, 1, 9][rng.below(3)]), Ty::I64);
                fb.let_(Ty::I64, v, |fb, v| {
                    let mut more = vals.to_vec();
                    more.push(v);
                    tree(rng, fb, &more, depth - 1)
                })
            }
            _ => {
                let (t, e) = (tree(rng, fb, vals, depth - 1), tree(rng, fb, vals, depth - 1));
                if_(cond, t, e, Ty::I64)
            }
        }
    }
    check_shape("compared again", |rng| {
        let mut pb = ProgramBuilder::new();
        let k = [0, 1, 32, -5, 1 << 40, 300][rng.below(6)];
        let f = pb.func("f", &[Ty::I64, Ty::I64], Ty::I64, |fb, p| tree(rng, fb, &[p[0].clone(), int(k), p[1].clone()], 4));
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let mut body = int(0);
            for a in [k - 1, k, k + 1, i64::MIN, i64::MAX] {
                for b in [a, k, 7, i64::MIN, i64::MAX] {
                    body = fb.seq(print(call(f, vec![int(a), int(b)])), body);
                }
            }
            body
        });
        pb.finish(m)
    });
}

/// Both sides of a branch are the same code, with the values they work on in another order, as
/// where a heap moves up the smaller of two entries: one side is enough for both.
#[test]
fn sides_that_do_the_same_with_other_values() {
    const WORDS: i64 = 256;
    fn word(at: Expr) -> Expr {
        add(int(WORDS), mul(prim(PrimOp::And, vec![at, int(7)]), int(8)))
    }
    fn side(rng: &mut Rng, fb: &mut Fb, vals: &[Expr], steps: usize, f: FuncId) -> Expr {
        let (a, b) = (pick(rng, vals), pick(rng, vals));
        if steps == 0 {
            let on = call(f, vec![sub(vals[0].clone(), int(1)), a, b.clone()]);
            return if rng.chance(20) { b } else { on };
        }
        match rng.below(5) {
            0 | 1 => {
                let rest = side(rng, fb, vals, steps - 1, f);
                fb.seq(store64(word(a), b), rest)
            }
            2 => {
                let (t, e) = (side(rng, fb, vals, steps - 1, f), side(rng, fb, vals, 0, f));
                if_(lt(a, b), t, e, Ty::I64)
            }
            k => fb.let_(Ty::I64, if k == 3 { load64(word(a)) } else { arith(a, b, rng) }, |fb, v| {
                let mut more = vals.to_vec();
                more.push(v);
                side(rng, fb, &more, steps - 1, f)
            }),
        }
    }
    check_shape("alike", |rng| {
        let mut pb = ProgramBuilder::new();
        let f = pb.declare("f", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
        pb.define(f, |fb, p| {
            let step = fb.let_(Ty::I64, load64(word(p[0].clone())), |fb, x| {
                fb.let_(Ty::I64, load64(word(add(p[0].clone(), int(1)))), |fb, y| {
                    let first = [p[0].clone(), x.clone(), y.clone(), p[1].clone(), p[2].clone()];
                    let mut second = first.clone();
                    second.swap(1, 2);
                    if rng.chance(30) {
                        second.swap(3, 1 + rng.below(4));
                    }
                    let (seed, steps) = (rng.next(), 1 + rng.below(5));
                    let t = side(&mut Rng(seed), fb, &first, steps, f);
                    // Seldom not quite the same.
                    let e = side(&mut Rng(seed), fb, &second, if rng.chance(10) { steps + 1 } else { steps }, f);
                    if_(lt(x, y), t, e, Ty::I64)
                })
            });
            if_(lt(int(0), p[0].clone()), step, add(p[1].clone(), p[2].clone()), Ty::I64)
        });
        let words: Vec<i64> =
            (0..8).map(|_| if rng.chance(20) { EXTREMES[rng.below(EXTREMES.len())] } else { rng.below(50) as i64 }).collect();
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let sum = (0..8).fold(int(0), |sum, k| add(mul(sum, int(31)), load64(int(WORDS + 8 * k))));
            let runs = [print(call(f, vec![int(40), int(1), int(2)])), print(sum), print(call(f, vec![int(9), int(-5), int(5)]))];
            let body = runs.into_iter().rev().fold(int(0), |rest, r| fb.seq(r, rest));
            words.iter().enumerate().fold(body, |body, (k, v)| fb.seq(store64(int(WORDS + 8 * k as i64), int(*v)), body))
        });
        pb.finish(m)
    });
}

/// `f` calls itself and does arithmetic with the results before it returns: sums and
/// products that a loop can accumulate, next to ones that it cannot because of another
/// operation, a second use of the result, or an effect after the call.
#[test]
fn recursion_that_accumulates() {
    check_shape("accumulate", |rng| {
        let mut pb = ProgramBuilder::new();
        let f = pb.declare("f", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
        let paths = 1 + rng.below(4);
        let main_op = if rng.chance(70) { PrimOp::Add } else { PrimOp::Mul };
        pb.define(f, |fb, p| {
            let (i, x, y) = (p[0].clone(), p[1].clone(), p[2].clone());
            let mut body = pick(rng, &[int(0), int(1), x.clone(), add(x.clone(), y.clone())]);
            for path in 0..paths {
                let calls = 1 + rng.below(3);
                let locals: Vec<LocalId> = (0..calls).map(|_| fb.fresh(Ty::I64)).collect();
                let kept = fb.fresh(Ty::I64);
                let mut terms: Vec<Expr> = locals.iter().map(|v| Expr::Local(*v)).collect();
                for _ in 0..rng.below(3) {
                    let other = arith(pick(rng, p), int(rng.below(9) as i64 - 4), rng);
                    terms.push(pick(rng, &[x.clone(), i.clone(), int(1), int(-3), other, Expr::Local(kept), load64(int(256))]));
                }
                if rng.chance(15) {
                    terms.push(terms[0].clone());
                }
                let mut sum = terms.swap_remove(rng.below(terms.len()));
                while !terms.is_empty() {
                    let term = terms.swap_remove(rng.below(terms.len()));
                    let op = if rng.chance(85) { main_op } else { [PrimOp::Sub, PrimOp::Xor, PrimOp::Mul][rng.below(3)] };
                    sum = if rng.chance(50) { prim(op, vec![sum, term]) } else { prim(op, vec![term, sum]) };
                }
                if rng.chance(20) {
                    sum = fb.seq(if rng.chance(50) { print(x.clone()) } else { store64(int(256), y.clone()) }, sum);
                }
                if rng.chance(10) {
                    sum = call(f, vec![sub(i.clone(), int(3)), sum, y.clone()]);
                }
                for (k, v) in locals.iter().enumerate().rev() {
                    let next = arith(pick(rng, p), pick(rng, p), rng);
                    let val = call(f, vec![sub(i.clone(), int(1 + k as i64)), next, pick(rng, p)]);
                    sum = Expr::Let { local: *v, val: Box::new(val), body: Box::new(sum) };
                }
                if rng.chance(30) {
                    sum = fb.seq(store64(int(256), add(load64(int(256)), x.clone())), sum);
                }
                sum = Expr::Let { local: kept, val: Box::new(arith(x.clone(), y.clone(), rng)), body: Box::new(sum) };
                body = if_(
                    eq(rem(prim(PrimOp::ShrU, vec![add(x.clone(), i.clone()), int(1)]), int(paths as i64)), int(path as i64)),
                    sum,
                    body,
                    Ty::I64,
                );
            }
            if_(le(i, int(0)), pick(rng, &[int(0), int(1), x.clone(), y.clone(), sub(x, y)]), body, Ty::I64)
        });
        let args: Vec<i64> =
            (0..6).map(|k| if k % 2 == 0 { rng.next() as i64 >> rng.below(63) } else { EXTREMES[rng.below(10)] }).collect();
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let mut body = load64(int(256));
            for (k, a) in args.chunks(2).enumerate() {
                body = fb.seq(print(call(f, vec![int(3 + 2 * k as i64), int(a[0]), int(a[1])])), body);
            }
            body
        });
        pb.finish(m)
    });
}
