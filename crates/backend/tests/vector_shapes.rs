//! The loops that `docs/VECTORS.md` promises vector instructions for, each on its own: that
//! there are any, and that every number of turns from 0 to 70 gives what the interpreter does,
//! wherever the arrays start. And the loops that must stay as they are, and the places where a
//! vector loop could go wrong: arrays that overlap by any number of bytes, elements that end
//! with the memory, searches whose limit lies far behind it.

mod common;
use common::vectors::*;
use common::*;
use vow_backend::Vectors;

/// Where the arrays of a test are; each has room for 4 kB.
const A: i64 = 0x1000;
const B: i64 = 0x2000;
const C: i64 = 0x3000;
/// binary64 and binary32 numbers.
const D: i64 = 0x4000;
const F: i64 = 0x5000;
/// The arguments of the calls.
const ARGS: i64 = 0x6000;

/// What a loop does in a turn: the writes, and the next values of the reductions.
struct Turn {
    /// What it reads before all else, and the variable that holds it.
    first: Option<(LocalId, Expr)>,
    writes: Vec<Expr>,
    next: Vec<Expr>,
    /// Leaves the loop, before the writes.
    leave: Option<Expr>,
}

fn turn(writes: Vec<Expr>, next: Vec<Expr>) -> Turn {
    Turn { first: None, writes, next, leave: None }
}

/// `fn name(i, n, a, b, reductions..)`: a loop with `i` from its first value while `i < n` (or,
/// for a negative step, while `n < i`), which returns the counter and prints the reductions.
fn counted(pb: &mut ProgramBuilder, step: i64, accs: &[Ty], body: impl FnOnce(&mut Fb, &[Expr]) -> Turn) -> FuncId {
    let mut params = vec![Ty::I64; 4];
    params.extend(accs);
    let f = pb.declare("run", &params, Ty::I64);
    pb.define(f, |fb, p| {
        let t = body(fb, p);
        let finish = |fb: &mut Fb| {
            let mut e = p[0].clone();
            for (a, ty) in p[4..].iter().zip(accs).rev() {
                e = fb.seq(print(if *ty == Ty::F64 { bits(a.clone()) } else { a.clone() }), e);
            }
            e
        };
        let mut args = vec![add(p[0].clone(), int(step)), p[1].clone(), p[2].clone(), p[3].clone()];
        args.extend(t.next);
        let mut e = call(f, args);
        for w in t.writes.into_iter().rev() {
            e = fb.seq(w, e);
        }
        if let Some(c) = t.leave {
            let out = finish(fb);
            e = if_(c, out, e, Ty::I64);
        }
        if let Some((local, val)) = t.first {
            e = Expr::Let { local, val: Box::new(val), body: Box::new(e) };
        }
        let more = if step > 0 { lt(p[0].clone(), p[1].clone()) } else { lt(p[1].clone(), p[0].clone()) };
        let out = finish(fb);
        if_(more, e, out, Ty::I64)
    });
    f
}

fn load(e: Elem, base: &Expr, i: Expr) -> Expr {
    prim(e.load(), vec![at(e, base, i)])
}

fn store(e: Elem, base: &Expr, i: Expr, v: Expr) -> Expr {
    prim(e.store(), vec![at(e, base, i), v])
}

fn at(e: Elem, base: &Expr, i: Expr) -> Expr {
    add(base.clone(), if e.bytes() == 1 { i } else { mul(i, int(e.bytes())) })
}

/// Integers of all sizes at `A`, `B` and `C`, and floats at `D` and `F`.
fn contents() -> Vec<(i64, Vec<u8>)> {
    let mut rng = Rng(99);
    let mut bytes =
        |from: i64, small: bool| (from, (0..4096).map(|k| if small && k % 8 > 1 { 0 } else { rng.next() as u8 }).collect::<Vec<u8>>());
    let mut data = vec![bytes(A, false), bytes(B, false), bytes(C, true)];
    // The number that ends a search, once for each width where only its loops get to: random bytes have it in a wide element hardly ever.
    for (at, width) in [(2 * 45, 2), (4 * 30, 4), (8 * 40, 8)] {
        data[0].1[at..at + width].copy_from_slice(&100i64.to_le_bytes()[..width]);
    }
    let special = [0.0, -0.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY, 1.0e-40, f64::MAX];
    let x = |k: usize| if k % 11 == 7 { special[k / 11 % 7] } else { (k * k % 1013) as f64 / 8.0 - 60.0 };
    data.push((D, (0..512).flat_map(|k| x(k).to_le_bytes()).collect()));
    data.push((F, (0..1024).flat_map(|k| (x(k) as f32).to_le_bytes()).collect()));
    data
}

/// `main` calls `f` once for each list of arguments, and prints what it returns and a sum of the
/// memory after every call: what one call does wrong the next may write over. The
/// arguments are read from memory: a loop whose arrays and counts were known would be tested as it is compiled.
fn runs(pb: ProgramBuilder, f: FuncId, calls: &[Vec<Expr>]) -> Program {
    runs_with(pb, f, calls, contents())
}

fn runs_with(mut pb: ProgramBuilder, f: FuncId, calls: &[Vec<Expr>], mut data: Vec<(i64, Vec<u8>)>) -> Program {
    let width = calls[0].len();
    let table: Vec<u8> = calls
        .iter()
        .inspect(|args| assert_eq!(args.len(), width))
        .flatten()
        .flat_map(|x| match x {
            Expr::Int(n) => n.to_le_bytes(),
            Expr::F64(bits) => bits.to_le_bytes(),
            _ => panic!("an argument that is no constant"),
        })
        .collect();
    assert!(ARGS + table.len() as i64 <= INITIAL_MEMORY - 1024);
    data.push((ARGS, table));
    data.sort_by_key(|(at, _)| *at);
    // The sum of the integers, binary64 or binary32 numbers from one address to another. Which
    // NaN a number is does not count. Not a loop of vectors: every sum needs the one before.
    let show = pb.declare("show", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(show, |_, p| {
        let read = |op| prim(op, vec![p[0].clone()]);
        let below = |end| lt(p[0].clone(), int(end));
        let x = if_(below(F), bits(read(PrimOp::FLoad)), bits(read(PrimOp::FLoad32)), Ty::I64);
        let x = if_(below(D), read(PrimOp::Load64), x, Ty::I64);
        let step = if_(below(F), int(8), int(4), Ty::I64);
        let sum = prim(PrimOp::Xor, vec![mul(p[2].clone(), int(0x0100_0000_01B3)), x]);
        let go = call(show, vec![add(p[0].clone(), step), p[1].clone(), sum]);
        if_(lt(p[0].clone(), p[1].clone()), go, p[2].clone(), Ty::I64)
    });
    let all = pb.declare("all", &[Ty::I64], Ty::Unit);
    pb.define(all, |fb, p| {
        let args = calls[0].iter().enumerate().map(|(k, x)| {
            let at = add(int(ARGS + 8 * k as i64), mul(p[0].clone(), int(8 * width as i64)));
            prim(if matches!(x, Expr::F64(_)) { PrimOp::FLoad } else { PrimOp::Load64 }, vec![at])
        });
        let one = fb.seq(print(call(f, args.collect())), print(call(show, vec![int(A), int(ARGS), int(0)])));
        let go = fb.seq(one, call(all, vec![add(p[0].clone(), int(1))]));
        if_(lt(p[0].clone(), int(calls.len() as i64)), go, Expr::Unit, Ty::Unit)
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let e = fb.seq(call(all, vec![int(0)]), print_bytes(int(A), int(3 * 4096)));
        fb.seq(e, int(0))
    });
    let mut p = pb.finish(main);
    p.data = data;
    p
}

/// Whether there are vector loops: in the program for x86-64, in one for SSE2 only, in Wasm, and for ARM64.
fn vectors(p: &Program) -> [bool; 4] {
    let wasm = |v| vow_backend::emit_wasm(p, &Options { vectors: v, ..Options::default() }).expect("emit Wasm");
    let off = native(p, Vectors::Off);
    [
        native(p, Vectors::Auto) != off,
        native(p, Vectors::Base) != off,
        wasm(Vectors::Auto) != wasm(Vectors::Off),
        neon(p, Vectors::Auto) != neon(p, Vectors::Off),
    ]
}

/// The arguments for every count from 0 to 70, each with arrays that start somewhere else.
fn all_counts(a: i64, b: i64, unit: i64, accs: &[Expr]) -> Vec<Vec<Expr>> {
    (0..=70)
        .map(|n| {
            let mut args = vec![int(0), int(n), int(a + unit * (n % 13)), int(b + unit * (n * 7 % 19))];
            args.extend(accs.iter().cloned());
            args
        })
        .collect()
}

/// A loop of the given body, for every count.
fn shape(name: &str, unit: i64, from: (i64, i64), accs: &[(Ty, Expr)], body: impl FnOnce(&mut Fb, &[Expr]) -> Turn) -> (String, Program) {
    let mut pb = ProgramBuilder::new();
    let types: Vec<Ty> = accs.iter().map(|a| a.0).collect();
    let first: Vec<Expr> = accs.iter().map(|a| a.1.clone()).collect();
    let f = counted(&mut pb, 1, &types, body);
    (name.into(), runs(pb, f, &all_counts(from.0, from.1, unit, &first)))
}

const INTS: [Elem; 4] = [Elem::U8, Elem::I16, Elem::I32, Elem::I64];

/// `x` as the number that its low bits are in an element of `e`.
fn wrapped(e: Elem, x: Expr) -> Expr {
    match e {
        Elem::U8 => prim(PrimOp::And, vec![x, int(255)]),
        Elem::I64 => x,
        _ => {
            let up = int(64 - 8 * e.bytes());
            prim(PrimOp::ShrS, vec![prim(PrimOp::Shl, vec![x, up.clone()]), up])
        }
    }
}

fn shapes() -> Vec<(String, Program)> {
    let mut all = Vec::new();
    let i64s = |k: i64| (Ty::I64, int(k));
    for e in INTS {
        let z = e.bytes();
        all.push(shape(&format!("fill {e:?}"), z, (A, B), &[], |_, p| turn(vec![store(e, &p[2], p[0].clone(), int(77))], vec![])));
        all.push(shape(&format!("copy {e:?}"), z, (A, B), &[], |_, p| {
            turn(vec![store(e, &p[2], p[0].clone(), load(e, &p[3], p[0].clone()))], vec![])
        }));
        all.push(shape(&format!("a + 3 b {e:?}"), z, (A, B), &[], |_, p| {
            let x = add(load(e, &p[2], p[0].clone()), mul(load(e, &p[3], p[0].clone()), int(3)));
            turn(vec![store(e, &p[2], p[0].clone(), x)], vec![])
        }));
        all.push(shape(&format!("sum {e:?}"), z, (A, B), &[i64s(5)], |_, p| {
            turn(vec![], vec![add(p[4].clone(), load(e, &p[2], p[0].clone()))])
        }));
        all.push(shape(&format!("least and greatest {e:?}"), z, (A, B), &[i64s(i64::MAX), i64s(i64::MIN)], |_, p| {
            let x = load(e, &p[2], p[0].clone());
            let least = if_(lt(x.clone(), p[4].clone()), x.clone(), p[4].clone(), Ty::I64);
            turn(vec![], vec![least, if_(lt(p[5].clone(), x.clone()), x, p[5].clone(), Ty::I64)])
        }));
        all.push(shape(&format!("and, or, xor {e:?}"), z, (A, B), &[i64s(-1), i64s(0), i64s(9)], |_, p| {
            let x = load(e, &p[2], p[0].clone());
            turn(
                vec![],
                [PrimOp::And, PrimOp::Or, PrimOp::Xor].iter().zip(&p[4..]).map(|(op, a)| prim(*op, vec![a.clone(), x.clone()])).collect(),
            )
        }));
        all.push(shape(&format!("how many are below {e:?}"), z, (A, B), &[i64s(0)], |_, p| {
            let c = lt(load(e, &p[2], p[0].clone()), int(100));
            turn(vec![], vec![if_(c, add(p[4].clone(), int(1)), p[4].clone(), Ty::I64)])
        }));
        // Two tests that the optimiser makes one of, without sign.
        for (lo, hi) in [(97, 122), (-3, 70)] {
            all.push(shape(&format!("how many are between {lo} and {hi} {e:?}"), z, (A, B), &[i64s(0)], |_, p| {
                let x = load(e, &p[2], p[0].clone());
                let more = add(p[4].clone(), int(1));
                let upper = if_(le(x.clone(), int(hi)), more, p[4].clone(), Ty::I64);
                turn(vec![], vec![if_(le(int(lo), x), upper, p[4].clone(), Ty::I64)])
            }));
        }
        all.push(shape(&format!("sum of some {e:?}"), z, (A, B), &[i64s(0)], |_, p| {
            let (x, y) = (load(e, &p[2], p[0].clone()), load(e, &p[3], p[0].clone()));
            turn(vec![], vec![if_(lt(x, y.clone()), add(p[4].clone(), y), p[4].clone(), Ty::I64)])
        }));
        // The sum is cut in every turn, also in one that adds nothing: the start does not fit.
        let start = [i64s((1 << 40) + 65530), i64s((1 << 40) + 7)];
        all.push(shape(&format!("how many are below, cut {e:?}"), z, (A, B), &start, |_, p| {
            let c = lt(load(e, &p[2], p[0].clone()), int(100));
            let more = |a: &Expr| if_(c.clone(), add(a.clone(), int(1)), a.clone(), Ty::I64);
            turn(vec![], vec![prim(PrimOp::And, vec![more(&p[4]), int(65535)]), wrapped(Elem::I32, more(&p[5]))])
        }));
        all.push(shape(&format!("update of some {e:?}"), z, (A, B), &[], |_, p| {
            let (x, i) = (load(e, &p[2], p[0].clone()), p[0].clone());
            turn(vec![if_(lt(x.clone(), load(e, &p[3], i.clone())), store(e, &p[2], i, sub(x, int(1))), Expr::Unit, Ty::Unit)], vec![])
        }));
        all.push(shape(&format!("search {e:?}"), z, (A, B), &[], |_, p| Turn {
            leave: Some(eq(load(e, &p[2], p[0].clone()), int(100))),
            ..turn(vec![], vec![])
        }));
        // Up to and with the element that ends it.
        all.push(shape(&format!("copy up to an element {e:?}"), z, (A, C), &[], |fb, p| {
            let (x, none) = (fb.fresh(Ty::I64), fb.fresh(Ty::Unit));
            let write = store(e, &p[3], p[0].clone(), Expr::Local(x));
            let leave = Expr::Let { local: none, val: Box::new(write), body: Box::new(eq(Expr::Local(x), int(100))) };
            Turn { first: Some((x, load(e, &p[2], p[0].clone()))), leave: Some(leave), ..turn(vec![], vec![]) }
        }));
        all.push(shape(&format!("search and a sum of 32 bits {e:?}"), z, (A, B), &[i64s((1 << 40) + 7)], |_, p| {
            let x = load(e, &p[2], p[0].clone());
            Turn { leave: Some(eq(x.clone(), int(100))), ..turn(vec![], vec![wrapped(Elem::I32, add(p[4].clone(), x))]) }
        }));
        all.push(shape(&format!("comparison {e:?}"), z, (A, C), &[], |_, p| Turn {
            leave: Some(if_(eq(load(e, &p[2], p[0].clone()), load(e, &p[3], p[0].clone())), boolean(false), boolean(true), Ty::Bool)),
            ..turn(vec![], vec![])
        }));
        all.push(shape(&format!("stencil {e:?}"), z, (A + 8, C + 8), &[], |_, p| {
            let x = |d: i64| load(e, &p[2], add(p[0].clone(), int(d)));
            turn(vec![store(e, &p[3], p[0].clone(), wrapped(e, sub(add(x(-1), x(1)), x(0))))], vec![])
        }));
        // From the end to the start.
        let mut pb = ProgramBuilder::new();
        let f = counted(&mut pb, -1, &[], |_, p| turn(vec![store(e, &p[2], p[0].clone(), load(e, &p[3], p[0].clone()))], vec![]));
        let calls: Vec<Vec<Expr>> = (0..=70).map(|n| vec![int(n - 1), int(-1), int(A + z * (n % 5)), int(B + z * (n % 9))]).collect();
        all.push((format!("copy backwards {e:?}"), runs(pb, f, &calls)));
    }
    all.push(shape("mean of three bytes", 1, (A, B), &[], |_, p| {
        let x = |d: i64| load8(add(add(p[2].clone(), p[0].clone()), int(d)));
        turn(vec![store8(add(p[3].clone(), p[0].clone()), div(add(add(x(0), x(1)), x(2)), int(3)))], vec![])
    }));
    all.push(shape("product of 32-bit rows", 4, (A, B), &[i64s(0)], |_, p| {
        let x = mul(load(Elem::I32, &p[2], p[0].clone()), load(Elem::I32, &p[3], p[0].clone()));
        turn(vec![], vec![add(p[4].clone(), x)])
    }));
    all.push(shape("product of 16-bit rows", 2, (A, B), &[i64s(0)], |_, p| {
        let x = mul(load(Elem::I16, &p[2], p[0].clone()), load(Elem::I16, &p[3], p[0].clone()));
        turn(vec![], vec![add(p[4].clone(), x)])
    }));
    all.push(shape("a row times a column of 16 bits", 2, (A, B), &[i64s(0)], |_, p| {
        let x = mul(load(Elem::I16, &p[2], p[0].clone()), load(Elem::I16, &p[3], mul(p[0].clone(), int(9))));
        turn(vec![], vec![add(p[4].clone(), x)])
    }));
    for e in [Elem::F64, Elem::F32] {
        let z = e.bytes();
        let from = if e == Elem::F64 { (D, D + 2048) } else { (F, F + 2048) };
        all.push(shape(&format!("a x + y {e:?}"), z, from, &[], |_, p| {
            let x = prim(PrimOp::FMul, vec![float(1.1), load(e, &p[2], p[0].clone())]);
            turn(vec![store(e, &p[3], p[0].clone(), prim(PrimOp::FAdd, vec![x, load(e, &p[3], p[0].clone())]))], vec![])
        }));
        if e == Elem::F32 {
            // Each result is rounded, so all of it is done in binary32.
            let round = |x: Expr| prim(PrimOp::FRound32, vec![x]);
            all.push(shape("a x + y in binary32", z, from, &[], |_, p| {
                let x = round(prim(PrimOp::FMul, vec![round(float(1.1)), load(e, &p[2], p[0].clone())]));
                turn(vec![store(e, &p[3], p[0].clone(), prim(PrimOp::FAdd, vec![x, load(e, &p[3], p[0].clone())]))], vec![])
            }));
            all.push(shape("quotients and roots in binary32", z, from, &[], |_, p| {
                let (x, y) = (load(e, &p[2], p[0].clone()), load(e, &p[3], p[0].clone()));
                let q = round(prim(PrimOp::FDiv, vec![x, y.clone()]));
                let r = round(prim(PrimOp::FSqrt, vec![prim(PrimOp::FAbs, vec![q])]));
                turn(vec![store(e, &p[3], p[0].clone(), prim(PrimOp::FMin, vec![prim(PrimOp::FNeg, vec![r]), y]))], vec![])
            }));
        }
        all.push(shape(
            &format!("least and greatest {e:?}"),
            z,
            from,
            &[(Ty::F64, float(f64::INFINITY)), (Ty::F64, float(-0.0))],
            |_, p| {
                let x = load(e, &p[2], p[0].clone());
                turn(vec![], vec![prim(PrimOp::FMin, vec![p[4].clone(), x.clone()]), prim(PrimOp::FMax, vec![x, p[5].clone()])])
            },
        ));
        all.push(shape(&format!("roots, rounded {e:?}"), z, from, &[], |_, p| {
            let x = prim(PrimOp::FSqrt, vec![prim(PrimOp::FAbs, vec![load(e, &p[2], p[0].clone())])]);
            turn(vec![store(e, &p[3], p[0].clone(), prim(PrimOp::FFloor, vec![x]))], vec![])
        }));
        // Where there is no AVX2 the kernel does no turn, and gives back a start that does not fit.
        all.push(shape(&format!("roots, rounded, and a sum of 32 bits {e:?}"), z, from, &[i64s((1 << 40) + 7)], |_, p| {
            let x = prim(PrimOp::FSqrt, vec![prim(PrimOp::FAbs, vec![load(e, &p[2], p[0].clone())])]);
            turn(
                vec![store(e, &p[3], p[0].clone(), prim(PrimOp::FFloor, vec![x]))],
                vec![wrapped(Elem::I32, add(p[4].clone(), p[0].clone()))],
            )
        }));
        all.push(shape(&format!("how many are negative {e:?}"), z, from, &[i64s(0)], |_, p| {
            let c = prim(PrimOp::FLt, vec![load(e, &p[2], p[0].clone()), float(0.0)]);
            turn(vec![], vec![if_(c, add(p[4].clone(), int(1)), p[4].clone(), Ty::I64)])
        }));
    }
    all.push(shape("floats of 32-bit numbers", 4, (A, D), &[], |_, p| {
        let x = prim(PrimOp::FFromI64, vec![load(Elem::I32, &p[2], p[0].clone())]);
        // The arrays start at any multiple of 4, the floats at one of 8.
        turn(vec![prim(PrimOp::FStore, vec![add(int(D), mul(p[0].clone(), int(8))), x])], vec![])
    }));
    // Those of 16 bits are binary32 numbers, of those of 32 bits only some are.
    for e in [Elem::I16, Elem::I32] {
        all.push(shape(&format!("products in binary32 of {e:?}"), 4, (A, F), &[], |_, p| {
            let x = prim(PrimOp::FFromI64, vec![load(e, &p[2], p[0].clone())]);
            turn(vec![store(Elem::F32, &p[3], p[0].clone(), prim(PrimOp::FMul, vec![x, float(3.0)]))], vec![])
        }));
    }
    all
}

/// Loops that have to be right; whether they have vectors is another matter on each target.
fn more_shapes() -> Vec<(String, Program)> {
    let mut all = Vec::new();
    let i64s = |k: i64| (Ty::I64, int(k));
    // A product that is added or subtracted, in lanes as wide as the numbers and twice as wide.
    for (e, to) in [
        (Elem::U8, Elem::U8),
        (Elem::U8, Elem::I16),
        (Elem::I16, Elem::I16),
        (Elem::I16, Elem::I32),
        (Elem::I32, Elem::I32),
        (Elem::I32, Elem::I64),
    ] {
        for (name, op) in [("+", PrimOp::Add), ("-", PrimOp::Sub)] {
            let z = e.bytes();
            all.push(shape(&format!("c {name} a b, {e:?} to {to:?}"), z, (A, B), &[], |_, p| {
                let (x, y) = (load(e, &p[2], p[0].clone()), load(e, &p[3], p[0].clone()));
                let c = load(to, &int(C), p[0].clone());
                turn(vec![store(to, &int(C), p[0].clone(), prim(op, vec![c, mul(x, y)]))], vec![])
            }));
            all.push(shape(&format!("a {name} a b, a {name} a a, a b {name} b b, {e:?} to {to:?}"), z, (A, B), &[], |_, p| {
                let (x, y) = (load(e, &p[2], p[0].clone()), load(e, &p[3], p[0].clone()));
                let one = prim(op, vec![x.clone(), mul(x.clone(), y.clone())]);
                let two = prim(op, vec![x.clone(), mul(x.clone(), x.clone())]);
                let three = prim(op, vec![mul(x, y.clone()), mul(y.clone(), y)]);
                let at = |k: i64| int(C + 1024 * k);
                let writes = [one, two, three].into_iter().zip(0..).map(|(v, k)| store(to, &at(k), p[0].clone(), v));
                turn(writes.collect(), vec![])
            }));
            // An operand of the product is what the turn before read.
            all.push(shape(&format!("c {name} b (a of the turn before), {e:?} to {to:?}"), z, (A, B), &[i64s(3)], |fb, p| {
                let first = (fb.fresh(Ty::I64), load(e, &p[2], p[0].clone()));
                let x = Expr::Local(first.0);
                let c = load(to, &int(C), p[0].clone());
                let product = mul(p[4].clone(), load(e, &p[3], p[0].clone()));
                let write = store(to, &int(C), p[0].clone(), prim(op, vec![c, product]));
                Turn { first: Some(first), ..turn(vec![write], vec![x]) }
            }));
        }
    }
    // Shifts that round, and some that nearly do, on sums that may be greater than the wide lanes.
    for e in INTS.into_iter().filter(|e| e.bytes() < 8) {
        for k in [1, 3, 4, 8 * e.bytes() - 1, 8 * e.bytes()] {
            for more in [-1, 0, 1] {
                for op in [PrimOp::ShrS, PrimOp::ShrU] {
                    let half = (1 << (k - 1)) + more;
                    all.push(shape(&format!("(a b + b + half + {more}) {op:?} {k} {e:?}"), e.bytes(), (A, B), &[], |_, p| {
                        let (x, y) = (load(e, &p[2], p[0].clone()), load(e, &p[3], p[0].clone()));
                        let sum = add(add(mul(x, y.clone()), y), int(half));
                        turn(vec![store(e, &int(C), p[0].clone(), prim(op, vec![sum, int(k)]))], vec![])
                    }));
                }
            }
        }
    }
    // Conditions that the program keeps as the numbers 0 and 1.
    let number = |c: Expr| if_(c, int(1), int(0), Ty::I64);
    for e in INTS {
        let z = e.bytes();
        for (k, op) in [PrimOp::And, PrimOp::Or, PrimOp::Xor].into_iter().enumerate() {
            for ends in 0..4 {
                let name = format!("conditions as numbers {op:?} {ends} {e:?}");
                all.push(shape(&name, z, (A, B), &[i64s(0), i64s(1)], |_, p| {
                    let (x, y) = (load(e, &p[2], p[0].clone()), load(e, &p[3], p[0].clone()));
                    let below = number(lt(x.clone(), y.clone()));
                    let other = if ends & 1 == 0 { number(lt(y, int(50))) } else { if_(lt(int(20), x.clone()), int(0), int(1), Ty::I64) };
                    let both = prim(op, vec![below.clone(), other.clone()]);
                    let m = eq(both.clone(), int((ends >> 1) & 1));
                    // 2 is neither, and a choice between a condition and 0 or 1 is a condition again.
                    let never = number(eq(both.clone(), int(2)));
                    let chosen = if_(lt(x, int(70)), below, int(k as i64 & 1), Ty::I64);
                    let sum = add(add(p[4].clone(), both), never);
                    turn(vec![store(e, &int(C), p[0].clone(), number(m))], vec![sum, add(p[5].clone(), chosen)])
                }));
            }
        }
    }
    all
}

/// A variable that holds what the turn before made is known to all lanes but the first. Only ARM64 has
/// vector loops for it so far.
/// Sums and differences with a product, and conditions that are numbers.
#[test]
fn products_that_are_added_and_conditions_as_numbers() {
    let all = more_shapes();
    let found = parallel(&all, |(_, p)| vectors(p)[3]);
    let scalar: Vec<_> = all.iter().zip(found).filter(|(s, v)| !v && !s.0.ends_with("I64")).map(|(s, _)| &s.0).collect();
    assert!(scalar.is_empty(), "no vectors on ARM64: {scalar:?}");
    compare(&all);
}

/// Sums whose narrow lanes are full before the loop ends, on numbers that fill them fastest. One of the counts is just as many
/// turns as they hold, for bytes (8192), for what is counted (16320), and for 24 bits in lanes of 32 (2048).
#[test]
fn sums_over_many_turns() {
    let mut all = Vec::new();
    let i64s = |k: i64| (Ty::I64, int(k));
    let signed =
        |e, x| if e == Elem::U8 { wrapped(Elem::I32, prim(PrimOp::ShrS, vec![prim(PrimOp::Shl, vec![x, int(56)]), int(56)])) } else { x };
    let data: [(&str, &[u8]); 6] = [
        ("255", &[255]),
        ("128", &[128]),
        ("127", &[127]),
        ("1, 0", &[1, 0]),
        ("greatest", &[255, 255, 255, 127]),
        ("least", &[0, 0, 0, 128]),
    ];
    for e in INTS {
        let z = e.bytes();
        let mut add_all = |name: &str, accs: &[(Ty, Expr)], body: &dyn Fn(&mut Fb, &[Expr]) -> Turn| {
            for (values, bytes) in data {
                let mut pb = ProgramBuilder::new();
                let types: Vec<Ty> = accs.iter().map(|a| a.0).collect();
                let f = counted(&mut pb, 1, &types, body);
                let counts = [2047, 2048, 2049, 2064, 4096, 8191, 8192, 8193, 8256, 8257, 16319, 16320, 16321, 16384, 17000];
                let calls = counts.iter().filter(|n| **n * z <= 17000).map(|n| {
                    let from = [int(0), int(*n), int(A + z * (n % 5)), int(A + 1024 + z * (n % 3))];
                    from.into_iter().chain(accs.iter().map(|a| a.1.clone())).collect()
                });
                let mut array: Vec<u8> = bytes.iter().copied().cycle().take((ARGS - A) as usize).collect();
                // Not all the same: a lane that is lost or done twice has to be seen.
                array.iter_mut().step_by(1009).for_each(|x| *x ^= 0x11);
                all.push((format!("{name} {e:?}, {values}"), runs_with(pb, f, &calls.collect::<Vec<_>>(), vec![(A, array)])));
            }
        };
        let get = |p: &[Expr], k: usize| load(e, &p[2 + k], p[0].clone());
        add_all("sum", &[i64s(5)], &|_, p| turn(vec![], vec![add(p[4].clone(), get(p, 0))]));
        add_all("sum with signs", &[i64s(5)], &|_, p| turn(vec![], vec![add(p[4].clone(), signed(e, get(p, 0)))]));
        add_all("sum of 32 bits", &[i64s(i32::MAX.into())], &|_, p| turn(vec![], vec![wrapped(Elem::I32, add(p[4].clone(), get(p, 0)))]));
        add_all("sum of 24 bits", &[i64s(5)], &|_, p| {
            turn(vec![], vec![add(p[4].clone(), prim(PrimOp::And, vec![get(p, 0), int(0xFF_FFFF)]))])
        });
        add_all("negative sum", &[i64s(5)], &|_, p| turn(vec![], vec![sub(p[4].clone(), get(p, 0))]));
        add_all("sum of differences", &[i64s(5)], &|_, p| turn(vec![], vec![add(p[4].clone(), sub(get(p, 0), get(p, 1)))]));
        add_all("sum of products", &[i64s(5)], &|_, p| turn(vec![], vec![add(p[4].clone(), mul(get(p, 0), get(p, 1)))]));
        // Three that are full after different numbers of turns.
        add_all("count, sum and products", &[i64s(0), i64s(1), i64s(2)], &|_, p| {
            let (x, y) = (get(p, 0), get(p, 1));
            let more = if_(lt(int(0), x.clone()), add(p[4].clone(), int(1)), p[4].clone(), Ty::I64);
            turn(vec![], vec![more, add(p[5].clone(), x.clone()), add(p[6].clone(), mul(x, y))])
        });
        add_all("count and a store", &[i64s(0)], &|_, p| {
            let (x, i) = (get(p, 0), p[0].clone());
            let more = if_(le(x.clone(), int(200)), add(p[4].clone(), int(1)), p[4].clone(), Ty::I64);
            turn(vec![store(e, &p[2], i, x)], vec![more])
        });
        add_all("sum with a second exit", &[i64s(0)], &|_, p| Turn {
            leave: Some(eq(get(p, 0), int(0x55))),
            ..turn(vec![], vec![add(p[4].clone(), get(p, 0))])
        });
    }
    let found = compare(&all);
    assert!(found > all.len() / 2, "only {found} of {} have vector loops", all.len());
}

/// Lanes of 32 bits hold the sum of 1048544 numbers that are -32768. The interpreter would take too long here,
/// but the sum is known.
#[test]
fn a_sum_of_a_million_numbers() {
    for (word, each) in [(0x8000_8000_8000_8000_u64 as i64, -32768), (0x7FFF_7FFF_7FFF_7FFF, 32767), (-1, -1)] {
        let counts = [1_048_543, 1_048_544, 1_048_545, 1_048_576, 2_097_088, 2_097_152, 2_200_001];
        let mut pb = ProgramBuilder::new();
        let f = counted(&mut pb, 1, &[Ty::I64], |_, p| turn(vec![], vec![add(p[4].clone(), load(Elem::I16, &p[2], p[0].clone()))]));
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            let mut e = int(0);
            for k in (0..counts.len() as i64).rev() {
                let one = print(call(f, vec![int(0), load64(int(ARGS + 8 * k)), int(INITIAL_MEMORY), int(0), int(0)]));
                e = fb.seq(one, e);
            }
            let e = fb.seq(fill64(int(INITIAL_MEMORY), int(600_000), int(word)), e);
            fb.seq(print(mem_grow(int(4_800_000))), e)
        });
        let mut p = pb.finish(main);
        p.data = vec![(ARGS, counts.iter().flat_map(|n: &i64| n.to_le_bytes()).collect())];
        vow_backend::validate(&p).expect("valid");
        let want: String =
            std::iter::once(format!("{INITIAL_MEMORY}\n")).chain(counts.iter().map(|n| format!("{}\n{n}\n", n * each))).collect();
        for vectors in [Vectors::Auto, Vectors::Base, Vectors::Off] {
            let exe = vow_backend::emit_native(&p, &Options { vectors, ..Options::default() }, host()).expect("emit");
            let (output, status) = run_elf_bounded(&exe).expect("runs");
            assert_eq!((String::from_utf8_lossy(&output).as_ref(), status), (want.as_str(), 0), "{vectors:?}, {each}");
        }
    }
}

#[test]
fn what_the_turn_before_made() {
    let mut all = Vec::new();
    for e in INTS {
        // The first value is one of the element's numbers: a wider one would need wider lanes.
        let mut add_shape = |name: &str, accs: usize, body: &dyn Fn(&mut Fb, &[Expr]) -> Turn| {
            let mut pb = ProgramBuilder::new();
            let types = vec![Ty::I64; accs];
            let f = counted(&mut pb, 1, &types, |fb, p| body(fb, p));
            let cut = pb.func("cut", &vec![Ty::I64; 4 + accs], Ty::I64, |_, p| {
                let last = p.len() - 1;
                call(f, p.iter().enumerate().map(|(k, x)| if k == last { wrapped(e, x.clone()) } else { x.clone() }).collect())
            });
            let mut first = vec![int(3); accs];
            first[accs - 1] = int(200);
            all.push((format!("{name} {e:?}"), runs(pb, cut, &all_counts(A, C, e.bytes(), &first))));
        };
        let differ = |x: Expr, y: Expr| if_(eq(x, y), int(0), int(1), Ty::I64);
        add_shape("how often it changes", 2, &|_, p| {
            let x = load(e, &p[2], p[0].clone());
            turn(vec![], vec![add(p[4].clone(), differ(x.clone(), p[5].clone())), x])
        });
        add_shape("runs of large numbers", 2, &|_, p| {
            let large = lt(int(50), load(e, &p[2], p[0].clone()));
            let starts = add(p[4].clone(), if_(eq(p[5].clone(), int(1)), int(0), int(1), Ty::I64));
            turn(vec![], vec![if_(large.clone(), starts, p[4].clone(), Ty::I64), if_(large, int(1), int(0), Ty::I64)])
        });
        let read = |fb: &mut Fb, p: &[Expr]| (fb.fresh(Ty::I64), load(e, &p[2], p[0].clone()));
        add_shape("differences", 1, &|fb, p| {
            let first = read(fb, p);
            let x = Expr::Local(first.0);
            let write = store(e, &p[3], p[0].clone(), wrapped(e, sub(x.clone(), p[4].clone())));
            Turn { first: Some(first), ..turn(vec![write], vec![x]) }
        });
        // It is wider in the sum than in memory.
        add_shape("sum of products of neighbours", 2, &|_, p| {
            let x = load(e, &p[2], p[0].clone());
            let some = if e == Elem::I64 { add(p[5].clone(), x.clone()) } else { mul(p[5].clone(), x.clone()) };
            turn(vec![], vec![add(p[4].clone(), some), x])
        });
        add_shape("two equal ones in a row", 1, &|_, p| {
            let x = load(e, &p[2], p[0].clone());
            Turn { leave: Some(eq(x.clone(), p[4].clone())), ..turn(vec![], vec![x]) }
        });
        add_shape("the last one, and a copy", 1, &|fb, p| {
            let first = read(fb, p);
            let x = Expr::Local(first.0);
            Turn { first: Some(first), ..turn(vec![store(e, &p[3], p[0].clone(), x.clone())], vec![x]) }
        });
    }
    let found = parallel(&all, |(_, p)| vectors(p));
    let other: Vec<_> = all.iter().zip(found).filter(|(_, v)| *v != [false, false, false, true]).map(|(p, v)| (&p.0, v)).collect();
    assert!(other.is_empty(), "{other:?}");
    compare(&all);
    // What is read behind a store may be what that wrote; and what a turn makes of the one before it
    // needs all turns, one after the other.
    let mut plain = Vec::new();
    for (name, chain) in [("read behind a write", false), ("a chain", true)] {
        plain.push(shape(name, 1, (A, A + 1), &[(Ty::I64, int(7))], |fb, p| {
            let x = load(Elem::U8, &p[2], p[0].clone());
            let write = store(Elem::U8, &p[3], p[0].clone(), p[4].clone());
            if chain {
                return turn(vec![], vec![prim(PrimOp::And, vec![add(mul(p[4].clone(), int(5)), x), int(255)])]);
            }
            let next = fb.let_(Ty::Unit, write, |_, _| x);
            turn(vec![], vec![next])
        }));
    }
    assert!(parallel(&plain, |(_, p)| vectors(p)).iter().all(|v| *v == [false; 4]));
    check_all(&plain);
}

/// Every shape has a vector loop on both targets, and gives the right results.
#[test]
fn the_loops_that_are_promised() {
    let all = shapes();
    let which = parallel(&all, |(_, p)| vectors(p));
    // What SSE2 has no instruction for, and what does not pay there.
    let narrow_only = |name: &str| {
        let sse2 = [
            "least and greatest I64",
            "least and greatest F",
            "roots, rounded",
            "how many are below I64",
            "how many are below, cut I64",
            "how many are between 97 and 122 I64",
            "how many are between -3 and 70 I64",
            "sum of some I64",
            "update of some I64",
            "search I64",
            "comparison I64",
            "copy backwards U8",
            "product of 32-bit rows",
        ];
        sse2.iter().any(|s| name.starts_with(s))
    };
    let mut missing = Vec::new();
    for ((name, _), [auto, base, wasm, neon]) in all.iter().zip(which) {
        if !auto || !wasm || !base && !narrow_only(name) || !neon {
            missing.push(format!("{name}: AVX2 or SSE2 {auto}, SSE2 {base}, Wasm {wasm}, ARM64 {neon}"));
        }
    }
    assert!(missing.is_empty(), "loops without vectors:\n{}", missing.join("\n"));
    compare(&all);
}

/// Loops with products of 64 bits, for which NEON has no instruction: ARM64 does two turns side by side in
/// general registers. Each has another operation next to the product.
#[test]
fn products_of_64_bits() {
    let e = Elem::I64;
    let mut all = Vec::new();
    let from = (A, C);
    let mut add_shape = |name: &str, accs: &[i64], body: &dyn Fn(&mut Fb, &[Expr]) -> Turn| {
        let accs: Vec<(Ty, Expr)> = accs.iter().map(|k| (Ty::I64, int(*k))).collect();
        all.push(shape(name, 8, from, &accs, |fb, p| body(fb, p)));
    };
    let x = |p: &[Expr]| load(e, &p[2], p[0].clone());
    let y = |p: &[Expr]| load(e, &p[3], p[0].clone());
    let write = |p: &[Expr], v: Expr| store(e, &p[3], p[0].clone(), v);
    let op = |op: PrimOp, a: Expr, b: Expr| prim(op, vec![a, b]);
    add_shape("a row of a product", &[], &|_, p| turn(vec![write(p, add(y(p), mul(x(p), int(0x1234_5678_9ABC))))], vec![]));
    add_shape("a sum of products", &[5], &|_, p| turn(vec![], vec![add(p[4].clone(), mul(x(p), y(p)))]));
    add_shape("a difference of products", &[], &|_, p| turn(vec![write(p, sub(mul(x(p), x(p)), mul(x(p), int(1 << 40 | 1))))], vec![]));
    add_shape("the greatest and the least product", &[i64::MIN, i64::MAX], &|_, p| {
        let m = mul(x(p), y(p));
        let best = |fb_a: Expr, b: Expr, max: bool| {
            if max {
                if_(lt(b.clone(), fb_a.clone()), fb_a, b, Ty::I64)
            } else {
                if_(lt(fb_a.clone(), b.clone()), fb_a, b, Ty::I64)
            }
        };
        turn(vec![], vec![best(p[4].clone(), m.clone(), true), best(p[5].clone(), m, false)])
    });
    add_shape("some of the products", &[0], &|_, p| {
        let m = mul(x(p), int(0x1_0000_0001));
        turn(vec![], vec![add(p[4].clone(), if_(lt(m.clone(), y(p)), m, y(p), Ty::I64))])
    });
    let bits = |p: &[Expr]| {
        let m = mul(x(p), int(-7));
        op(PrimOp::Xor, op(PrimOp::ShrU, m.clone(), int(9)), op(PrimOp::ShrS, op(PrimOp::Shl, m, int(3)), int(5)))
    };
    for (name, first, all) in [("all bits", -1, PrimOp::And), ("some bits", 0, PrimOp::Or), ("odd bits", 77, PrimOp::Xor)] {
        add_shape(name, &[first], &|_, p| turn(vec![], vec![op(all, p[4].clone(), bits(p))]));
    }
    // There are five registers of this kind, and nothing goes to the stack.
    add_shape("too many values", &[-1, 0, 0, 1, 2], &|_, p| {
        turn(vec![], (4..9).map(|k| add(p[k].clone(), mul(x(p), int(k as i64)))).collect())
    });
    add_shape("products of a counter", &[1], &|_, p| turn(vec![], vec![add(p[4].clone(), mul(p[0].clone(), mul(p[0].clone(), x(p))))]));
    add_shape("a product or nothing", &[0], &|_, p| {
        turn(vec![], vec![add(p[4].clone(), if_(lt(x(p), y(p)), int(0), mul(x(p), y(p)), Ty::I64))])
    });
    add_shape("equal ones among products", &[0], &|_, p| {
        turn(vec![], vec![add(p[4].clone(), if_(eq(mul(x(p), x(p)), y(p)), int(1), mul(y(p), int(3)), Ty::I64))])
    });
    for small in [Elem::U8, Elem::I16, Elem::I32] {
        add_shape(&format!("numbers made wider {small:?}"), &[0], &|_, p| {
            turn(vec![], vec![add(p[4].clone(), mul(load(small, &p[2], p[0].clone()), mul(y(p), y(p))))])
        });
    }
    add_shape("a column", &[0], &|_, p| turn(vec![], vec![add(p[4].clone(), mul(y(p), load(e, &p[2], mul(p[0].clone(), int(3)))))]));
    add_shape("backwards", &[0], &|_, p| turn(vec![], vec![add(p[4].clone(), mul(y(p), load(e, &p[2], sub(int(80), p[0].clone()))))]));
    let found = parallel(&all, |(_, p)| {
        let off = neon(p, Vectors::Off);
        [Vectors::Auto, Vectors::Words].map(|v| neon(p, v) != off)
    });
    let fits = |name: &str| name != "too many values";
    let other: Vec<_> = all.iter().zip(found).filter(|(p, v)| *v != [fits(&p.0); 2]).map(|(p, v)| (&p.0, v)).collect();
    assert!(other.is_empty(), "{other:?}");
    compare(&all);
}

/// The same loops on the least and the greatest numbers of each width, where a sum or a product
/// needs one bit more than it seems to: twice the square of -32768 is 2^31.
#[test]
fn numbers_at_the_ends_of_their_ranges() {
    let mut rng = Rng(7);
    let mut all = Vec::new();
    for (k, (name, mut p)) in shapes().into_iter().chain(more_shapes()).flat_map(|s| [s.clone(), s]).enumerate() {
        for (at, bytes) in &mut p.data {
            if ![A, B, C].contains(at) {
                continue;
            }
            for chunk in bytes.chunks_mut(16) {
                // First 16-bit numbers only, all of them the least one.
                let (w, x) = if k % 2 == 0 {
                    (2, i64::from(i16::MIN))
                } else {
                    let w = [1, 2, 4, 8][rng.below(4)];
                    let least = i64::MIN >> (64 - 8 * w);
                    (w, [least, !least, least + 1, -1, 0][rng.below(5)])
                };
                for lane in chunk.chunks_mut(w) {
                    lane.copy_from_slice(&x.to_le_bytes()[..w]);
                }
            }
        }
        all.push((format!("{name}, data {k}"), p));
    }
    compare(&all);
}

/// What must not be done in vectors: the code is byte for byte what it is without them.
#[test]
fn the_loops_that_stay_as_they_are() {
    let i64s = |k: i64| (Ty::I64, int(k));
    let (w, f64s) = (Elem::I64, Elem::F64);
    let mut all = vec![
        // The order of the additions can be seen in the result.
        shape("sum of floats", 8, (D, D + 2048), &[(Ty::F64, float(0.0))], |_, p| {
            turn(vec![], vec![prim(PrimOp::FAdd, vec![p[4].clone(), load(f64s, &p[2], p[0].clone())])])
        }),
        shape("product of rows of floats", 8, (D, D + 2048), &[(Ty::F64, float(0.0))], |_, p| {
            let x = prim(PrimOp::FMul, vec![load(f64s, &p[2], p[0].clone()), load(f64s, &p[3], p[0].clone())]);
            turn(vec![], vec![prim(PrimOp::FAdd, vec![p[4].clone(), x])])
        }),
        // Every sum is that of the one before.
        shape("running sum", 8, (A, B), &[], |_, p| {
            let x = add(load(w, &p[2], p[0].clone()), load(w, &p[2], add(p[0].clone(), int(1))));
            turn(vec![store(w, &p[2], add(p[0].clone(), int(1)), x)], vec![])
        }),
        shape("recurrence", 8, (A, B), &[i64s(1)], |_, p| {
            turn(vec![], vec![add(mul(p[4].clone(), int(31)), load(w, &p[2], p[0].clone()))])
        }),
        shape("output in a turn", 8, (A, B), &[i64s(1)], |_, p| {
            let say = if_(eq(load(w, &p[3], p[0].clone()), int(50)), print(p[4].clone()), Expr::Unit, Ty::Unit);
            turn(vec![say], vec![add(p[4].clone(), load(w, &p[2], p[0].clone()))])
        }),
        shape("a write before what the way out reads", 8, (A, B), &[], |fb, p| {
            let x = load(w, &p[2], p[0].clone());
            let mut t = turn(vec![], vec![]);
            let zero = fb.fresh(Ty::Unit);
            let write = store(w, &p[3], p[0].clone(), int(1));
            t.leave = Some(Expr::Let { local: zero, val: Box::new(write), body: Box::new(eq(x, int(0))) });
            t
        }),
        shape("a table", 8, (A, C), &[i64s(0)], |_, p| {
            let k = prim(PrimOp::And, vec![load(w, &p[2], p[0].clone()), int(255)]);
            turn(vec![], vec![add(p[4].clone(), load(w, &int(B), k))])
        }),
        shape("a table that is written", 8, (A, C), &[], |_, p| {
            let k = prim(PrimOp::And, vec![load(w, &p[2], p[0].clone()), int(255)]);
            turn(vec![store(w, &int(B), k.clone(), add(load(w, &int(B), k), int(1)))], vec![])
        }),
        // Words that another thread writes, and words that it reads.
        shape("shared words that are read", 8, (A, B), &[i64s(0)], |_, p| {
            let at = add(p[2].clone(), mul(p[0].clone(), int(8)));
            turn(vec![], vec![add(p[4].clone(), prim(PrimOp::LoadWord, vec![at]))])
        }),
        shape("shared words that are written", 8, (A, C), &[], |_, p| {
            let at = add(p[3].clone(), mul(p[0].clone(), int(8)));
            turn(vec![prim(PrimOp::StoreWord, vec![at, load(w, &p[2], p[0].clone())])], vec![])
        }),
        // Another thread may have the places that are not written, or there is no memory there.
        shape("a write under a condition", 8, (A, C), &[], |_, p| {
            let c = lt(load(w, &p[2], p[0].clone()), int(0));
            turn(vec![if_(c, store(w, &p[3], p[0].clone(), int(1)), Expr::Unit, Ty::Unit)], vec![])
        }),
        shape("two writes under conditions that leave something out", 8, (A, C), &[], |_, p| {
            let x = load(w, &p[2], p[0].clone());
            let write = |c: Expr, v: i64| if_(c, store(w, &p[3], p[0].clone(), int(v)), Expr::Unit, Ty::Unit);
            turn(vec![write(lt(x.clone(), int(0)), 1), write(lt(int(0), x), 2)], vec![])
        }),
        // What the scalar loop reads only sometimes and nothing says is there.
        shape("a read under a condition", 8, (A, B), &[i64s(0)], |_, p| {
            let c = lt(load(Elem::U8, &p[3], p[0].clone()), int(100));
            let far = if_(c, int(0), load(w, &add(p[2].clone(), int(1 << 40)), p[0].clone()), Ty::I64);
            turn(vec![], vec![add(p[4].clone(), if_(lt(p[0].clone(), int(1 << 50)), int(1), far, Ty::I64))])
        }),
    ];
    // The last one is only a sum of ones, and folded; it is there for its result.
    let folded = all.pop().expect("there are some");
    for ((name, _), v) in all.iter().zip(parallel(&all, |(_, p)| vectors(p))) {
        assert_eq!(v, [false; 4], "{name}: has vectors");
    }
    all.push(folded);
    check_all(&all);
}

/// A program that ends in one of the turns is one that leaves the loop there: the turns before it
/// are done in vectors, and what it prints at the end is what they made.
#[test]
fn programs_that_end_in_some_turn() {
    let all: Vec<(String, Program)> = (0..=70)
        .map(|k| {
            let mut pb = ProgramBuilder::new();
            let f = counted(&mut pb, 1, &[Ty::I64], |fb, p| {
                let x = load(Elem::I32, &p[2], p[0].clone());
                let stop = fb.let_(Ty::Unit, print(p[4].clone()), |_, _| abort(int(3)));
                turn(vec![if_(eq(x.clone(), int(-1)), stop, Expr::Unit, Ty::Unit)], vec![add(p[4].clone(), x)])
            });
            let data = vec![(A, (0..80).flat_map(|i| (if i == k { -1i32 } else { 7 * i }).to_le_bytes()).collect())];
            (format!("turn {k}"), runs_with(pb, f, &[vec![int(0), int(70), int(A), int(0), int(0)]], data))
        })
        .collect();
    assert!(parallel(&all, |(_, p)| vectors(p)).iter().all(|v| v[0] && v[2] && v[3]));
    compare(&all);
}

/// `a[i] = b[i]`, `a[i] + b[i]`, `b[i - 1] + b[i] + b[i + 1]` and `a[i] + b[3]` with `b` at every
/// distance from `a` in both directions, forwards and backwards: what a turn writes is what a
/// later one reads.
#[test]
fn arrays_that_overlap_by_any_number_of_bytes() {
    let mut all = Vec::new();
    for e in [Elem::U8, Elem::I16, Elem::I32, Elem::I64] {
        for step in [1, -1] {
            for kind in ["copy", "sum of both", "sum of three neighbours", "one element for all"] {
                let mut pb = ProgramBuilder::new();
                let f = counted(&mut pb, step, &[], |_, p| {
                    let at = |d: i64| load(e, &p[3], add(p[0].clone(), int(d)));
                    let x = match kind {
                        "copy" => at(0),
                        "sum of both" => add(at(0), load(e, &p[2], p[0].clone())),
                        "sum of three neighbours" => wrapped(e, add(add(at(-1), at(0)), at(1))),
                        _ => add(load(e, &p[3], int(3)), load(e, &p[2], p[0].clone())),
                    };
                    turn(vec![store(e, &p[2], p[0].clone(), x)], vec![])
                });
                let mut calls = Vec::new();
                for d in -140..=140 {
                    for n in [70, 33] {
                        let (from, to) = if step > 0 { (0, n) } else { (n - 1, -1) };
                        calls.push(vec![int(from), int(to), int(A + 1024), int(A + 1024 + d)]);
                    }
                }
                all.push((format!("{e:?} step {step} {kind}"), runs(pb, f, &calls)));
            }
        }
    }
    // Floats, whose places are multiples of their width.
    for (e, base) in [(Elem::F64, D), (Elem::F32, F)] {
        let mut pb = ProgramBuilder::new();
        let f = counted(&mut pb, 1, &[], |_, p| {
            let x = prim(PrimOp::FAdd, vec![load(e, &p[3], p[0].clone()), float(0.5)]);
            turn(vec![store(e, &p[2], p[0].clone(), x)], vec![])
        });
        let calls: Vec<Vec<Expr>> = (-40..=40).map(|d| vec![int(0), int(70), int(base + 1024), int(base + 1024 + d * e.bytes())]).collect();
        all.push((format!("{e:?}"), runs(pb, f, &calls)));
    }
    assert!(parallel(&all, |(_, p)| vectors(p)).iter().all(|v| v[0] && v[2] && v[3]));
    compare(&all);
}

/// Loops whose last (or first) element is the last (or first) of the memory: what is read or
/// written beyond it ends the program.
#[test]
fn elements_at_both_ends_of_the_memory() {
    let mut all = Vec::new();
    for e in [Elem::U8, Elem::I16, Elem::I32, Elem::I64] {
        let z = e.bytes();
        for step in [1, -1] {
            let mut pb = ProgramBuilder::new();
            let f = counted(&mut pb, step, &[Ty::I64], |_, p| {
                let x = load(e, &p[2], p[0].clone());
                turn(vec![store(e, &p[2], p[0].clone(), add(x.clone(), int(1)))], vec![add(p[4].clone(), x)])
            });
            let mut calls = Vec::new();
            for n in 0..=70 {
                let (from, to) = if step > 0 { (0, n) } else { (n - 1, -1) };
                calls.push(vec![int(from), int(to), int(INITIAL_MEMORY - n * z), int(0), int(0)]);
                calls.push(vec![int(from), int(to), int(0), int(0), int(0)]);
            }
            all.push((format!("{e:?} step {step}"), runs(pb, f, &calls)));
        }
    }
    assert!(parallel(&all, |(_, p)| vectors(p)).iter().all(|v| v[0] && v[2] && v[3]));
    compare(&all);
}

/// Searches that find something in time, though their limit lies behind the end of the memory
/// or is the largest number there is.
#[test]
fn searches_that_stop_before_the_end_of_the_memory() {
    let mut all = Vec::new();
    for e in [Elem::U8, Elem::I16, Elem::I32, Elem::I64] {
        let z = e.bytes();
        let mut calls = Vec::new();
        let mut pb = ProgramBuilder::new();
        let f = counted(&mut pb, 1, &[Ty::I64], |_, p| {
            let x = load(e, &p[2], p[0].clone());
            let y = load(e, &p[3], p[0].clone());
            Turn { leave: Some(if_(eq(x.clone(), y), boolean(false), boolean(true), Ty::Bool)), ..turn(vec![], vec![add(p[4].clone(), x)]) }
        });
        for n in 1..=70 {
            // The last element of the memory is the first that is different.
            for limit in [n, n + 1, n + 40, INITIAL_MEMORY, 1 << 40, 1 << 62, i64::MAX] {
                calls.push(vec![int(0), int(limit), int(INITIAL_MEMORY - n * z), int(A), int(0)]);
            }
        }
        // Zeros everywhere but at the end.
        let data = vec![(A, vec![0; 4096]), (INITIAL_MEMORY - z, vec![1; z as usize])];
        all.push((format!("{e:?}"), runs_with(pb, f, &calls, data)));
    }
    // Reads under a condition that never holds where the memory has ended.
    for e in [Elem::U8, Elem::I16, Elem::I32, Elem::I64] {
        let z = e.bytes();
        let mut pb = ProgramBuilder::new();
        let f = counted(&mut pb, 1, &[Ty::I64], |_, p| {
            let c = eq(load(e, &p[2], p[0].clone()), int(1));
            turn(vec![], vec![if_(c, add(p[4].clone(), load(e, &p[3], p[0].clone())), p[4].clone(), Ty::I64)])
        });
        let calls: Vec<Vec<Expr>> =
            (0..=70).map(|k| vec![int(0), int(70), int(A + (70 - k) * z), int(INITIAL_MEMORY - k * z), int(0)]).collect();
        let ones = (0..140 * z).map(|b| u8::from(b < 70 * z && b % z == 0)).collect();
        let data = vec![(A, ones), (INITIAL_MEMORY - 70 * z, (0..70 * z).map(|b| (b * 37 % 251) as u8).collect())];
        all.push((format!("under a condition {e:?}"), runs_with(pb, f, &calls, data)));
    }
    // Backwards to the start of the memory, with a limit below it.
    let mut pb = ProgramBuilder::new();
    let f =
        counted(&mut pb, -1, &[], |_, p| Turn { leave: Some(eq(load8(add(p[2].clone(), p[0].clone())), int(9))), ..turn(vec![], vec![]) });
    let calls: Vec<Vec<Expr>> = (0..=70).flat_map(|n| [-1, -2, -100, i64::MIN].map(|to| vec![int(n), int(to), int(0), int(0)])).collect();
    all.push(("backwards".into(), runs_with(pb, f, &calls, vec![(0, vec![9]), (1, vec![0; 200])])));
    assert!(parallel(&all, |(_, p)| vectors(p)).iter().all(|v| v[0] && v[2] && v[3]));
    compare(&all);
}

/// Counters that start or stop at the ends of the numbers, and steps that jump over the limit.
#[test]
fn counters_at_the_ends_of_the_numbers() {
    let mut all = Vec::new();
    // The step of the last one is too large for the vectors' own arithmetic.
    let steps = [1i64, 3, 8, 1 << 20, -1, -5, 1 << 40];
    for (step, product) in steps.into_iter().flat_map(|s| [(s, true), (s, false)]) {
        let mut pb = ProgramBuilder::new();
        let f = counted(&mut pb, step, &[Ty::I64, Ty::I64], |_, p| {
            let i = p[0].clone();
            let odd = eq(prim(PrimOp::And, vec![i.clone(), int(1)]), int(1));
            // Without memory it would stay as it is.
            let sum = add(i, load(Elem::I64, &p[2], int(0)));
            let x = if product { mul(sum, int(0x1234_5678_9ABC_DEF1)) } else { sum };
            turn(vec![], vec![prim(PrimOp::Xor, vec![p[4].clone(), x]), if_(odd, add(p[5].clone(), int(1)), p[5].clone(), Ty::I64)])
        });
        let mut calls = Vec::new();
        for n in (0..=70).chain([1000]) {
            for slack in [0, 1] {
                let way = step.wrapping_mul(n);
                let ends = if step > 0 {
                    // The counter must not jump over the largest number.
                    let last = i64::MAX - step + 1;
                    [(i64::MIN, i64::MIN.wrapping_add(way)), (last.wrapping_sub(way), last - slack), (-way / 2, way / 2 + slack)]
                } else {
                    let last = i64::MIN - step - 1;
                    [(i64::MAX, i64::MAX.wrapping_add(way)), (last.wrapping_sub(way), last + slack), (-way / 2, way / 2 - slack)]
                };
                // Counts that do not fit between the two are none.
                calls.extend(
                    ends.into_iter()
                        .filter(|(a, b)| a.abs_diff(*b) / step.unsigned_abs() <= 2000)
                        .map(|(a, b)| vec![int(a), int(b), int(A), int(0), int(0), int(0)]),
                );
                // The start is behind the limit, so far that the distance does not fit 64 bits.
                let (a, b) = if step > 0 { (i64::MAX - 500, i64::MIN + way) } else { (i64::MIN + 500, i64::MAX + way) };
                calls.push(vec![int(a), int(b), int(A), int(0), int(0), int(0)]);
            }
        }
        all.push((format!("step {step}, product {product}"), runs(pb, f, &calls)));
    }
    let found = parallel(&all, |(_, p)| vectors(p));
    // ARM64 has no products of vectors with lanes of 64 bits.
    let some = [[true, true, true, false], [true; 4]];
    assert_eq!(found, [some.repeat(6), vec![[false; 4]; 2]].concat());
    compare(&all);
}

/// What is known of a counter inside its loop does not hold behind it, where it is one more: a
/// value of 9 bits must not become one of 8.
#[test]
fn a_counter_is_one_more_behind_its_loop() {
    let mut pb = ProgramBuilder::new();
    let start = pb.declare("start", &[Ty::I64], Ty::I64);
    let clear = pb.declare("clear", &[Ty::I64, Ty::I64], Ty::I64);
    let below = pb.declare("below", &[Ty::I64, Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    // Where the counter starts is known.
    pb.define(start, |_, p| call(clear, vec![int(0), p[0].clone()]));
    pb.define(clear, |fb, p| {
        // `while i < min(n, 256) { b[i] = 1 }`, and then what is below `i` in `a`.
        let n = if_(lt(p[1].clone(), int(256)), p[1].clone(), int(256), Ty::I64);
        let write = store8(add(int(B), p[0].clone()), int(1));
        let go = fb.seq(write, call(clear, vec![add(p[0].clone(), int(1)), p[1].clone()]));
        if_(lt(p[0].clone(), n), go, call(below, vec![int(0), int(200), p[0].clone(), int(0)]), Ty::I64)
    });
    pb.define(below, |_, p| {
        let c = lt(load8(add(int(A), p[0].clone())), p[2].clone());
        let count = if_(c, add(p[3].clone(), int(1)), p[3].clone(), Ty::I64);
        let go = call(below, vec![add(p[0].clone(), int(1)), p[1].clone(), p[2].clone(), count]);
        if_(lt(p[0].clone(), p[1].clone()), go, p[3].clone(), Ty::I64)
    });
    let calls: Vec<Vec<Expr>> = [0, 1, 100, 255, 256, 257, 1000].iter().map(|n| vec![int(*n)]).collect();
    let all = [("counter".to_string(), runs(pb, start, &calls))];
    assert_eq!(vectors(&all[0].1), [true; 4]);
    compare(&all);
}

/// A copy up to a zero or up to a length that is read again in every turn, where one of the
/// first turns, or one of the later ones, writes over the length.
#[test]
fn a_length_that_the_loop_writes_over() {
    let mut pb = ProgramBuilder::new();
    let start = pb.declare("start", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    let copy = pb.declare("copy", &[Ty::I64; 4], Ty::I64);
    pb.define(start, |fb, p| {
        let at = add(int(C), p[0].clone());
        let set = prim(PrimOp::Store64, vec![at.clone(), p[1].clone()]);
        fb.seq(set, call(copy, vec![int(0), at, p[2].clone(), int(C)]))
    });
    pb.define(copy, |fb, p| {
        let x = load8(add(p[2].clone(), p[0].clone()));
        let write = store8(add(p[3].clone(), p[0].clone()), x.clone());
        let go = fb.seq(write, call(copy, vec![add(p[0].clone(), int(1)), p[1].clone(), p[2].clone(), p[3].clone()]));
        let one = if_(eq(x, int(0)), p[0].clone(), go, Ty::I64);
        if_(lt(p[0].clone(), prim(PrimOp::Load64, vec![p[1].clone()])), one, p[0].clone(), Ty::I64)
    });
    let calls: Vec<Vec<Expr>> = (-9..=110).flat_map(|k| [70, 100].map(|n| vec![int(k), int(n), int(A + (k + 9) * 17 % 1000)])).collect();
    let all = [("length".to_string(), runs(pb, start, &calls))];
    assert_eq!(vectors(&all[0].1), [true; 4]);
    compare(&all);
}

/// Floats that go into a variable one after the other, which gives another result in any other order: the rest of the turn is done
/// in vectors. The numbers have both zeros, NaN, infinities, subnormal ones and the largest one among them.
#[test]
fn floats_in_the_order_of_the_turns() {
    let f2 = |op: PrimOp, a: Expr, b: Expr| prim(op, vec![a, b]);
    let round = |x: Expr| prim(PrimOp::FRound32, vec![x]);
    let mut all = Vec::new();
    for e in [Elem::F64, Elem::F32] {
        let z = e.bytes();
        let from = if e == Elem::F64 { (D, D + 2048) } else { (F, F + 2048) };
        // The root of a distance, two quotients, and as `f32` with each step rounded.
        let step = |x: Expr| if e == Elem::F32 { round(x) } else { x };
        let work = |p: &[Expr]| {
            let (x, y) = (load(e, &p[2], p[0].clone()), load(e, &p[3], p[0].clone()));
            let squares =
                step(f2(PrimOp::FAdd, step(f2(PrimOp::FMul, x.clone(), x.clone())), step(f2(PrimOp::FMul, y.clone(), y.clone()))));
            let root = step(prim(PrimOp::FSqrt, vec![squares]));
            step(f2(PrimOp::FDiv, step(f2(PrimOp::FDiv, x, root)), step(f2(PrimOp::FAdd, y, float(0.5)))))
        };
        for op in [PrimOp::FAdd, PrimOp::FSub, PrimOp::FMul, PrimOp::FDiv, PrimOp::FMin] {
            for start in [0.0, -0.0, 1.0e-40, -3.5, f64::NAN] {
                let start = f64::from(start as f32);
                all.push(shape(&format!("{op:?} from {start:?} {e:?}"), z, from, &[(Ty::F64, float(start))], |_, p| {
                    let x = step(f2(op, p[4].clone(), work(p)));
                    // Not the same as a minimum, for which there is another way.
                    turn(vec![], vec![if op == PrimOp::FMin { step(f2(PrimOp::FAdd, x, float(0.25))) } else { x }])
                }));
            }
        }
        // The start is a number of binary64, so the first sum is not one of two numbers of binary32.
        all.push(shape(&format!("a start that is not rounded {e:?}"), z, from, &[(Ty::F64, float(0.1))], |_, p| {
            turn(vec![], vec![step(f2(PrimOp::FAdd, p[4].clone(), work(p)))])
        }));
        // Three at once, one of which takes two steps, and one that could be in any order.
        let zeros = [(Ty::F64, float(0.0)), (Ty::F64, float(1.0)), (Ty::F64, float(-1.0)), (Ty::I64, int(3))];
        all.push(shape(&format!("four variables {e:?}"), z, from, &zeros, |_, p| {
            let x = work(p);
            let two = step(f2(PrimOp::FAdd, step(f2(PrimOp::FMul, p[5].clone(), float(0.5))), x.clone()));
            let next = vec![
                step(f2(PrimOp::FAdd, p[4].clone(), x.clone())),
                two,
                prim(PrimOp::FMax, vec![p[6].clone(), x]),
                add(p[7].clone(), p[0].clone()),
            ];
            turn(vec![], next)
        }));
        // It is written as well, over what the next turns read or not.
        all.push(shape(&format!("a sum of what is written {e:?}"), z, from, &[(Ty::F64, float(0.0))], |_, p| {
            let x = work(p);
            turn(vec![store(e, &p[3], p[0].clone(), x.clone())], vec![step(f2(PrimOp::FAdd, p[4].clone(), x))])
        }));
        // Under a condition: nothing is added in the other turns, not even a zero with the wrong sign.
        for both in [false, true] {
            all.push(shape(&format!("a sum of some, {both} {e:?}"), z, from, &[(Ty::F64, float(-0.0))], |_, p| {
                let x = work(p);
                let heavy = (0..14).fold(x, |x, k| step(f2(PrimOp::FAdd, step(f2(PrimOp::FMul, x, float(0.5))), float(f64::from(k)))));
                let some = step(f2(PrimOp::FAdd, p[4].clone(), heavy));
                let other = if both { step(f2(PrimOp::FAdd, p[4].clone(), float(-0.0))) } else { p[4].clone() };
                turn(vec![], vec![if_(prim(PrimOp::FLt, vec![load(e, &p[2], p[0].clone()), float(9.0)]), some, other, Ty::F64)])
            }));
        }
        // No turn takes its step, so a zero keeps its sign.
        all.push(shape(&format!("a sum of nothing {e:?}"), z, from, &[(Ty::F64, float(-0.0))], |_, p| {
            let heavy = (0..14).fold(work(p), |x, k| step(f2(PrimOp::FAdd, step(f2(PrimOp::FMul, x, float(0.5))), float(f64::from(k)))));
            let some = step(f2(PrimOp::FAdd, p[4].clone(), heavy));
            let never = prim(PrimOp::FLt, vec![load(e, &p[2], p[0].clone()), float(f64::NEG_INFINITY)]);
            turn(vec![], vec![if_(never, some, p[4].clone(), Ty::F64)])
        }));
        // The loop ends somewhere in the middle.
        all.push(shape(&format!("a sum up to an infinity {e:?}"), z, from, &[(Ty::F64, float(0.0))], |_, p| Turn {
            leave: Some(prim(PrimOp::FEq, vec![load(e, &p[2], p[0].clone()), float(f64::INFINITY)])),
            ..turn(vec![], vec![step(f2(PrimOp::FAdd, p[4].clone(), work(p)))])
        }));
    }
    let missing: Vec<_> =
        all.iter().zip(parallel(&all, |(_, p)| vectors(p))).filter(|(_, v)| !v[0] || !v[2]).map(|(s, v)| (&s.0, v)).collect();
    assert!(missing.is_empty(), "loops without vectors: {missing:?}");
    compare(&all);
}

/// Quotients and remainders through floats. The numbers lie where one of the ways ends (2^21, 2^31, 2^50) or a sign or a multiple
/// changes the result, and in some turns there is one that is too large for every way, or a divisor of 0 that nothing divides by.
#[test]
fn quotients_and_remainders() {
    let small = |rng: &mut Rng, most: i64| {
        let near = [most, most - 1, most / 2, most / 3, 7 * 1009, 3 * 1009, 1009, 1008, 10, 7, 3, 2, 1, 0, 0];
        let x = if rng.chance(40) { (rng.next() >> 1) as i64 % most } else { near[rng.below(near.len())] };
        if rng.chance(40) {
            -x
        } else {
            x
        }
    };
    // Arrays at `A` and `B`, and what is done with them is written to `C`.
    let data = |e: Elem, most: i64, large: i64| {
        let mut rng = Rng(e.bytes() as u64 + most as u64);
        let mut of = |from: i64, seldom: usize| {
            let n = 512;
            let bytes = (0..n).flat_map(|_| {
                let x = if large != 0 && rng.below(seldom) == 0 {
                    [large, -large, i64::MIN, i64::MAX, 1 << 62][rng.below(5)]
                } else {
                    small(&mut rng, most)
                };
                x.to_le_bytes()[..e.bytes() as usize].to_vec()
            });
            (from, bytes.collect::<Vec<u8>>())
        };
        vec![of(A, 25), of(B, 70), (C, vec![0; 4096])]
    };
    let kinds: Vec<(Elem, i64, i64)> = vec![
        (Elem::U8, 255, 0),
        (Elem::I16, 1 << 15, 0),
        (Elem::I32, 1 << 21, 0),
        (Elem::I32, 1 << 31, 0),
        (Elem::I64, 1 << 21, 0),
        (Elem::I64, 1 << 31, 0),
        (Elem::I64, 1 << 50, 0),
        (Elem::I64, 1 << 50, (1 << 50) + 1),
    ];
    let mut all = Vec::new();
    for (e, most, large) in kinds {
        let mut one = |what: &str, d: &[i64], body: &dyn Fn(&mut Fb, &[Expr]) -> Turn| {
            let mut pb = ProgramBuilder::new();
            let f = counted(&mut pb, 1, &[Ty::I64], |fb, p| body(fb, p));
            let mut calls: Vec<_> = d.iter().flat_map(|d| all_counts(A, B, e.bytes(), &[int(*d)])).collect();
            // Not over the end of what is there.
            calls.iter_mut().enumerate().for_each(|(k, c)| c[2] = int(A + e.bytes() * 3 * (k as i64 % 2)));
            all.push((format!("{what}, {e:?} up to {most} and {large}"), runs_with(pb, f, &calls, data(e, most, large))));
        };
        let to = |p: &[Expr], x: Expr| store(Elem::I64, &int(C), p[0].clone(), x);
        let both = |x: Expr, d: Expr| add(div(x.clone(), d.clone()), mul(rem(x, d), int(3)));
        for d in [3, -7, 10, 1009, 1 << 20, (1 << 21) + 1, i64::from(i32::MIN), -(1 << 50)] {
            one(&format!("by {d}"), &[0], &|_, p| turn(vec![to(p, both(load(e, &p[2], p[0].clone()), int(d)))], vec![p[4].clone()]));
        }
        // By something that is the same in every turn, which nobody knows before.
        let some = [1, -1, 3, -10, 1009, 1 << 21, i64::from(i32::MIN), (1 << 31) + 1, 1 << 50, -(1 << 50) - 1, i64::MIN, i64::MAX];
        one("by the argument", &some, &|_, p| {
            turn(vec![to(p, both(load(e, &p[2], p[0].clone()), prim(PrimOp::Or, vec![p[4].clone(), int(1)])))], vec![p[4].clone()])
        });
        one("the argument by an element", &some, &|_, p| {
            let d = load(e, &p[3], p[0].clone());
            let x = if_(eq(d.clone(), int(0)), int(-1), both(p[4].clone(), d), Ty::I64);
            turn(vec![to(p, x)], vec![p[4].clone()])
        });
        one("by an element", &[0], &|_, p| {
            let (x, d) = (load(e, &p[2], p[0].clone()), load(e, &p[3], p[0].clone()));
            turn(vec![], vec![add(p[4].clone(), if_(eq(d.clone(), int(0)), x.clone(), both(x, d), Ty::I64))])
        });
        one("up to a quotient", &[0], &|_, p| {
            let (x, d) = (load(e, &p[2], p[0].clone()), prim(PrimOp::Or, vec![load(e, &p[3], p[0].clone()), int(1)]));
            let q = div(x.clone(), d.clone());
            Turn { leave: Some(eq(q, int(1009))), ..turn(vec![to(p, rem(x, d))], vec![add(p[4].clone(), int(1))]) }
        });
    }
    for ((name, _), v) in all.iter().zip(parallel(&all, |(_, p)| vectors(p))) {
        // Large numbers need lanes of 64 bits: SSE2 cuts no fraction off them, and on ARM64 two are no faster than its division.
        let all = ["by 3, I16", "by 3, I32", "by the argument, I16", "by the argument, I32", "by an element, U8", "by an element, I16"];
        let small = all.iter().any(|n| name.starts_with(n));
        assert!(v[0] && v[2] && (!small || v[1] && v[3]), "{name}: {v:?}");
    }
    compare(&all);
}

/// A running sum of binary64 that is rounded to binary32 in front of a step, behind one, or on one side of a condition only. That it starts
/// as a number of binary32 says nothing of the next turn.
#[test]
fn sums_that_are_rounded_here_and_there() {
    let round = |x: Expr| prim(PrimOp::FRound32, vec![x]);
    let two = |op, x: Expr, y: Expr| prim(op, vec![x, y]);
    // The numbers stay small: one that is none would hide a rounding that is missing.
    let numbers: Vec<u8> = (0..512).flat_map(|k| f64::from(k * 37 % 101).to_le_bytes()).collect();
    let work = |p: &[Expr]| {
        let y = two(PrimOp::FMul, prim(PrimOp::FSqrt, vec![load(Elem::F64, &p[2], p[0].clone())]), float(0.5));
        (0..10).fold(y.clone(), |x, k| {
            prim(PrimOp::FSqrt, vec![two(PrimOp::FAdd, two(PrimOp::FMul, x, y.clone()), float(f64::from(k) + 0.3))])
        })
    };
    type Body<'a> = &'a dyn Fn(Expr, Expr, Expr) -> Expr;
    let plus = |x: Expr, y: Expr| prim(PrimOp::FAdd, vec![x, y]);
    let choose = |c: Expr, t: Expr, f: Expr| if_(c, t, f, Ty::F64);
    let bodies: [(&str, Body); 9] = [
        ("in front", &|s, y, _| plus(round(s), y)),
        ("in front of a product", &|s, y, _| two(PrimOp::FMul, round(s), plus(two(PrimOp::FMul, y, float(0.0001)), float(1.0)))),
        ("one more step", &|s, y, c| choose(c, round(plus(plus(s.clone(), y.clone()), y.clone())), plus(s, y))),
        ("instead of a step", &|s, y, c| choose(c, round(s.clone()), plus(s, y))),
        ("a step or nothing, and then one", &|s, y, c| {
            plus(choose(c, round(plus(s.clone(), y.clone())), s), two(PrimOp::FMul, y, float(-0.3)))
        }),
        ("a step or nothing", &|s, y, c| choose(c, round(plus(s.clone(), y)), s)),
        ("behind and on both sides", &|s, y, c| {
            let t = round(plus(s, y.clone()));
            choose(c, plus(t.clone(), y), round(t))
        }),
        ("the smaller one", &|s, y, c| {
            plus(choose(c, round(two(PrimOp::FMin, s.clone(), float(90.1))), two(PrimOp::FMin, s, float(90.1))), y)
        }),
        ("always, and from binary32", &|s, y, c| round(plus(choose(c, round(s.clone()), s), round(y)))),
    ];
    let mut all = Vec::new();
    for (name, body) in bodies {
        for start in [0.0, 0.1, -2.5] {
            let mut pb = ProgramBuilder::new();
            let f = counted(&mut pb, 1, &[Ty::F64], |_, p| {
                let c = prim(PrimOp::FLt, vec![load(Elem::F64, &p[2], p[0].clone()), float(50.0)]);
                turn(vec![], vec![body(p[4].clone(), work(p), c)])
            });
            // Known where the loop begins, and read from memory.
            all.push((
                format!("{name}, from {start}"),
                runs_with(pb, f, &all_counts(A, B, 8, &[float(start)]), vec![(A, numbers.clone())]),
            ));
            let mut pb = ProgramBuilder::new();
            let run = counted(&mut pb, 1, &[Ty::F64], |_, p| {
                let c = prim(PrimOp::FLt, vec![load(Elem::F64, &p[2], p[0].clone()), float(50.0)]);
                turn(vec![], vec![body(p[4].clone(), work(p), c)])
            });
            let f = pb.func("known", &[Ty::I64; 4], Ty::I64, |_, p| call(run, p.iter().cloned().chain([float(start)]).collect()));
            all.push((format!("{name}, known from {start}"), runs_with(pb, f, &all_counts(A, B, 8, &[]), vec![(A, numbers.clone())])));
        }
    }
    compare(&all);
}

/// Quotients where the floats are only just long enough, or are not: multiples of divisors whose reciprocal is rounded down, numbers around
/// each limit, and one number that is too large in the turns that vectors do, in the dividends or in the divisors.
#[test]
fn quotients_at_their_limits() {
    let to = |p: &[Expr], x: Expr| store(Elem::I64, &int(C), p[0].clone(), x);
    let both = |x: Expr, d: Expr| add(div(x.clone(), d.clone()), mul(rem(x, d), int(3)));
    let bytes =
        |e: Elem, x: &dyn Fn(i64) -> i64| (0..512).flat_map(|k| x(k).to_le_bytes()[..e.bytes() as usize].to_vec()).collect::<Vec<u8>>();
    // The low `n` bits of `x`, with a sign.
    let bits = |x: Expr, n: i64| prim(PrimOp::ShrS, vec![prim(PrimOp::Shl, vec![x, int(64 - n)]), int(64 - n)]);
    let calls = |e: Elem, d: i64| {
        let mut calls = all_counts(A, B, e.bytes(), &[int(d)]);
        calls.extend([150, 300].map(|n| vec![int(0), int(n), int(A), int(B), int(d)]));
        calls
    };
    let mut all = Vec::new();
    let mut one = |name: String, e: Elem, d: i64, a: &dyn Fn(i64) -> i64, b: &dyn Fn(i64) -> i64, body: &dyn Fn(&[Expr]) -> Turn| {
        let mut pb = ProgramBuilder::new();
        let f = counted(&mut pb, 1, &[Ty::I64], |_, p| body(p));
        all.push((name, runs_with(pb, f, &calls(e, d), vec![(A, bytes(e, a)), (B, bytes(e, b)), (C, vec![0; 4096])])));
    };
    let a = |e: Elem, p: &[Expr]| load(e, &p[2], p[0].clone());
    let b = |e: Elem, p: &[Expr]| load(e, &p[3], p[0].clone());
    let not_zero = |d: &Expr, x: Expr| if_(eq(d.clone(), int(0)), int(-1), x, Ty::I64);
    // 25 bits are too many for floats of 32.
    for (e, n) in [(Elem::I32, 22), (Elem::I32, 25), (Elem::I32, 32), (Elem::I64, 51)] {
        let top = (1i64 << (n - 1)) - 1;
        for d in [3i64, 41, 47, 49, 55, 61, 97, 107, -49] {
            // Small multiples and the largest ones, with their neighbours.
            let near = move |k: i64| {
                let x = d.abs() * if k % 2 == 0 { k / 2 + 1 } else { top / d.abs() - k } + [0, -1, 0, 1][k as usize / 2 % 4];
                x.min(top) * if k % 5 == 0 { -1 } else { 1 }
            };
            let divisors = move |k: i64| [d, d, -d, 1, top, top - 1][k as usize % 6];
            one(format!("{n} bits by {d}"), e, 0, &near, &divisors, &|p| {
                turn(vec![to(p, both(bits(a(e, p), n), int(d)))], vec![p[4].clone()])
            });
            one(format!("{n} bits by the argument {d}"), e, d, &near, &divisors, &|p| {
                turn(vec![to(p, not_zero(&p[4], both(bits(a(e, p), n), p[4].clone())))], vec![p[4].clone()])
            });
            one(format!("{n} bits by an element like {d}"), e, 0, &near, &divisors, &|p| {
                let d = bits(b(e, p), n);
                turn(vec![to(p, not_zero(&d, both(bits(a(e, p), n), d.clone())))], vec![p[4].clone()])
            });
        }
    }
    // The least number of 32 bits by -1 is no number of 32 bits.
    let least = |k: i64| if k % 3 == 0 { i64::from(i32::MIN) } else { k - 200 };
    let ones = |k: i64| if k % 7 == 6 { 3 } else { -1 };
    let e = Elem::I32;
    one("the least number by -1".into(), e, 0, &least, &ones, &|p| turn(vec![to(p, both(a(e, p), int(-1)))], vec![p[4].clone()]));
    one("the least number by the argument".into(), e, -1, &least, &ones, &|p| {
        turn(vec![to(p, not_zero(&p[4], both(a(e, p), p[4].clone())))], vec![p[4].clone()])
    });
    one("the least number by an element".into(), e, 0, &least, &ones, &|p| {
        turn(vec![to(p, not_zero(&b(e, p), both(a(e, p), b(e, p))))], vec![p[4].clone()])
    });
    let e = Elem::I64;
    let small = |k: i64| (k * 7919 % 1000 + 1) * if k % 3 == 0 { -1 } else { 1 };
    for large in [
        (1 << 50) - 1,
        1 << 50,
        (1 << 50) + 1,
        (1 << 51) + 3,
        -(1 << 51) - 3,
        (1 << 52) + 5,
        (1 << 53) + 1,
        (1 << 62) + 7,
        i64::MIN,
        i64::MAX,
    ] {
        // In the middle of the vector loop, and from its first round on.
        for (place, last) in [(45, 45), (0, 12)] {
            let some = move |k: i64| if (place..=last).contains(&k) { large } else { small(k) };
            let name = |what: &str| format!("{what}, {large} at {place}");
            one(name("the dividend by 7"), e, 0, &some, &small, &|p| turn(vec![to(p, both(a(e, p), int(7)))], vec![p[4].clone()]));
            one(name("the dividend by the argument"), e, 7, &some, &small, &|p| {
                turn(vec![to(p, not_zero(&p[4], both(a(e, p), p[4].clone())))], vec![p[4].clone()])
            });
            for (which, x, d) in [("dividend", &some as &dyn Fn(i64) -> i64, &small as &dyn Fn(i64) -> i64), ("divisor", &small, &some)] {
                one(name(&format!("the {which} of two elements")), e, 0, x, d, &|p| {
                    turn(vec![to(p, not_zero(&b(e, p), both(a(e, p), b(e, p))))], vec![p[4].clone()])
                });
            }
            // What is smaller than all numbers of 32 bits or has bits that they have not, where no round may be done at all.
            for (op, start) in [("min", 1 << 40), ("max", -(1 << 40)), ("and", 0x0123_4567_89AB_CDEF)] {
                one(name(&format!("a {op} beside a quotient")), e, start, &some, &small, &|p| {
                    let x = load(Elem::I32, &p[3], p[0].clone());
                    let next = match op {
                        "min" => if_(lt(x.clone(), p[4].clone()), x, p[4].clone(), Ty::I64),
                        "max" => if_(lt(p[4].clone(), x.clone()), x, p[4].clone(), Ty::I64),
                        _ => prim(PrimOp::And, vec![p[4].clone(), x]),
                    };
                    turn(vec![to(p, both(a(e, p), int(7)))], vec![next])
                });
            }
        }
    }
    let few: Vec<_> = all
        .iter()
        .zip(parallel(&all, |(_, p)| vectors(p)))
        .filter(|((n, _), v)| !v[0] && !n.contains(" beside "))
        .map(|x| &x.0 .0)
        .collect();
    assert!(few.is_empty(), "loops without vectors: {few:?}");
    compare(&all);
}

/// A shift takes its number modulo 64, whatever the lanes are: in vectors of 32 bits one by 32 to 63 is not one by 0 to 31, and one
/// by 64 changes nothing.
#[test]
fn shifts_by_numbers_that_nobody_knows() {
    let mut all = Vec::new();
    let to = |p: &[Expr], x: Expr| store(Elem::I64, &int(C), p[0].clone(), x);
    let from = |rng: &mut Rng, at: i64, e: Elem| {
        let numbers = [0, 1, 7, 31, 32, 33, 62, 63, 64, 65, 127, 128, -1, -64, i64::MIN, i64::MAX, 1 << 31];
        let bytes = (0..512).flat_map(|_| {
            let x = if rng.chance(30) { rng.next() as i64 } else { numbers[rng.below(numbers.len())] };
            x.to_le_bytes()[..e.bytes() as usize].to_vec()
        });
        (at, bytes.collect::<Vec<u8>>())
    };
    for e in INTS {
        for op in [PrimOp::Shl, PrimOp::ShrU, PrimOp::ShrS] {
            for (narrow, known) in [(false, false), (true, false), (false, true)] {
                let mut rng = Rng(5);
                let data = vec![from(&mut rng, A, e), from(&mut rng, B, e), (C, vec![0; 4096])];
                let mut pb = ProgramBuilder::new();
                let f = counted(&mut pb, 1, &[Ty::I64], |_, p| {
                    let by = if known { p[4].clone() } else { load(e, &p[3], p[0].clone()) };
                    let x = prim(op, vec![load(e, &p[2], p[0].clone()), by]);
                    turn(vec![to(p, if narrow { wrapped(Elem::I32, x) } else { x })], vec![p[4].clone()])
                });
                let by: &[i64] = if known { &[0, 5, 31, 32, 40, 63, 64, 69, -1] } else { &[0] };
                let mut calls: Vec<_> = by.iter().flat_map(|k| all_counts(A, B, e.bytes(), &[int(*k)])).collect();
                calls.iter_mut().enumerate().for_each(|(k, c)| c[2] = int(A + e.bytes() * 3 * (k as i64 % 2)));
                all.push((format!("{op:?} {e:?} {known} {narrow}"), runs_with(pb, f, &calls, data)));
            }
        }
    }
    for ((name, _), v) in all.iter().zip(parallel(&all, |(_, p)| vectors(p))) {
        // With SSE2 and in WebAssembly only by one number for all lanes.
        assert!(v[0] && v[3], "{name}: no vectors, {v:?}");
        if name.contains("true false") {
            assert!(v[1] && v[2], "{name}: no vectors, {v:?}");
        }
    }
    compare(&all);
}
