//! Floating point on every target: each operation on a table of values that includes every
//! special one, against Rust's arithmetic, both as values the compiler knows and as values
//! it does not; NaN in branches; floats passed around in more places than there are
//! registers; and what the host sees.

mod common;
use common::*;

const VALUES: [f64; 34] = [
    0.0,
    -0.0,
    1.0,
    -1.0,
    0.5,
    -0.5,
    1.5,
    2.5,
    -2.5,
    3.5,
    0.1,
    0.49999999999999994,
    0.5000000000000001,
    -0.9999999999999999,
    1e300,
    -1e300,
    f64::MAX,
    f64::MIN_POSITIVE,
    5e-324,
    -2.2250738585072e-308,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
    // Around the first floats without a fraction, and the ends of `i64`.
    2251799813685248.5,
    4503599627370495.5,
    -4503599627370494.5,
    4503599627370496.0,
    -4503599627370497.0,
    9007199254740993.0,
    9223372036854774784.0,
    9223372036854775808.0,
    -9223372036854775808.0,
    -9223372036854777856.0,
    1.8446744073709552e19,
];

/// Bits of NaNs of every kind: quiet, signalling, negative.
const NANS: [i64; 5] = [0x7ff8_0000_0000_0000, 0x7ff0_0000_0000_0001, -1, i64::MIN | 0x7ff4_0000_0000_0000, 0x7fff_ffff_ffff_fff0];

fn canonical(x: f64) -> i64 {
    if x.is_nan() {
        0x7ff8_0000_0000_0000
    } else {
        x.to_bits() as i64
    }
}

fn min(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else if a == 0.0 && b == 0.0 {
        if a.is_sign_negative() {
            a
        } else {
            b
        }
    } else {
        a.min(b)
    }
}

type Unary = (PrimOp, fn(f64) -> f64);
type Binary = (PrimOp, fn(f64, f64) -> f64);
type Compare = (PrimOp, fn(f64, f64) -> bool);

const UNARY: [Unary; 8] = [
    (PrimOp::FSqrt, f64::sqrt),
    (PrimOp::FAbs, f64::abs),
    (PrimOp::FNeg, |x| -x),
    (PrimOp::FFloor, f64::floor),
    (PrimOp::FCeil, f64::ceil),
    (PrimOp::FTrunc, f64::trunc),
    (PrimOp::FNearest, f64::round_ties_even),
    (PrimOp::FRound32, |x| f64::from(x as f32)),
];
const BINARY: [Binary; 6] = [
    (PrimOp::FAdd, |a, b| a + b),
    (PrimOp::FSub, |a, b| a - b),
    (PrimOp::FMul, |a, b| a * b),
    (PrimOp::FDiv, |a, b| a / b),
    (PrimOp::FMin, min),
    (PrimOp::FMax, |a, b| -min(-a, -b)),
];
const COMPARE: [Compare; 3] = [(PrimOp::FEq, |a, b| a == b), (PrimOp::FLt, |a, b| a < b), (PrimOp::FLe, |a, b| a <= b)];

fn block(fb: &mut Fb, stmts: Vec<Expr>, last: Expr) -> Expr {
    stmts.into_iter().rev().fold(last, |body, s| fb.seq(s, body))
}

fn as_int(b: Expr) -> Expr {
    if_(b, int(1), int(0), Ty::I64)
}

/// Asserts that `stmts` print `want` everywhere, in chunks of a size every backend takes.
fn prints(name: &str, cases: Vec<(Expr, i64)>) {
    let programs: Vec<(String, Program)> = cases
        .chunks(400)
        .enumerate()
        .map(|(i, chunk)| {
            let stmts = chunk.iter().map(|(e, _)| print(e.clone())).collect();
            (format!("{name} {i}"), main_only(|fb| block(fb, stmts, int(0))))
        })
        .collect();
    let outcomes = check_all(&programs);
    for ((outcome, chunk), (name, _)) in outcomes.iter().zip(cases.chunks(400)).zip(&programs) {
        let want: Vec<i64> = chunk.iter().map(|c| c.1).collect();
        let got = String::from_utf8(outcome.output.clone()).unwrap();
        for ((got, want), (e, _)) in got.lines().zip(&want).zip(chunk) {
            assert_eq!(got.parse::<i64>().unwrap(), *want, "{name}: {e:?}");
        }
        assert_eq!(outcome.output, lines(&want), "{name}");
    }
}

/// Constants: what the compilers fold is what the interpreter gives, which is what Rust
/// gives.
#[test]
fn operations_on_constants() {
    let mut cases = Vec::new();
    for x in VALUES {
        for (op, f) in UNARY {
            cases.push((bits(prim(op, vec![float(x)])), canonical(f(x))));
        }
        cases.push((prim(PrimOp::FToI64, vec![float(x)]), x as i64));
        cases.push((bits(float(x)), canonical(x)));
        for y in VALUES {
            for (op, f) in BINARY {
                cases.push((bits(prim(op, vec![float(x), float(y)])), canonical(f(x, y))));
            }
            for (op, f) in COMPARE {
                cases.push((as_int(prim(op, vec![float(x), float(y)])), i64::from(f(x, y))));
            }
        }
    }
    prints("constants", cases);
}

/// The same with operands from memory, one operand from memory, and in registers.
#[test]
fn operations_on_unknown_values() {
    let all: Vec<f64> = VALUES.to_vec();
    let n = all.len() as i64;
    let at = |i: Expr| prim(PrimOp::FLoad, vec![add(mul(i, int(8)), int(1024))]);
    let mut programs = Vec::new();
    let mut wants = Vec::new();
    let store: Vec<Expr> = all.iter().enumerate().map(|(i, x)| prim(PrimOp::FStore, vec![int(1024 + 8 * i as i64), float(*x)])).collect();
    // `f(i)` prints for element `i` and goes on.
    let each = |name: &str, n: i64, body: &dyn Fn(&mut Fb, Expr) -> Vec<Expr>| {
        let mut pb = ProgramBuilder::new();
        let f = pb.declare("each", &[Ty::I64], Ty::I64);
        pb.define(f, |fb, p| {
            let stmts = body(fb, p[0].clone());
            let next = call(f, vec![add(p[0].clone(), int(1))]);
            let step = block(fb, stmts, next);
            if_(lt(p[0].clone(), int(n)), step, int(0), Ty::I64)
        });
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let first = call(f, vec![int(0)]);
            block(fb, store.clone(), first)
        });
        (name.to_string(), pb.finish(m))
    };
    for (op, f) in UNARY {
        programs.push(each(&format!("{op:?}"), n, &|_, i| vec![print(bits(prim(op, vec![at(i)])))]));
        wants.push(all.iter().map(|x| canonical(f(*x))).collect::<Vec<i64>>());
    }
    programs.push(each("FToI64", n, &|_, i| vec![print(prim(PrimOp::FToI64, vec![at(i)]))]));
    wants.push(all.iter().map(|x| *x as i64).collect());
    let pairs = || all.iter().flat_map(|x| all.iter().map(move |y| (*x, *y)));
    let (first, second) = (|i: Expr| at(div(i, int(34))), |i: Expr| at(rem(i, int(34))));
    for (op, f) in BINARY {
        programs.push(each(&format!("{op:?}"), n * n, &|_, i| vec![print(bits(prim(op, vec![first(i.clone()), second(i)])))]));
        wants.push(pairs().map(|(x, y)| canonical(f(x, y))).collect());
        // A constant on either side.
        for c in [0.0, -0.0, 1.0, -1.0, 2.0, 0.25, 3.0, 1e-310, f64::MIN_POSITIVE, 2f64.powi(1023), f64::INFINITY, f64::NAN] {
            programs.push(each(&format!("{op:?} {c:?}"), n, &|_, i| {
                vec![print(bits(prim(op, vec![at(i.clone()), float(c)]))), print(bits(prim(op, vec![float(c), at(i)])))]
            }));
            wants.push(all.iter().flat_map(|x| [canonical(f(*x, c)), canonical(f(c, *x))]).collect());
        }
    }
    for (op, f) in COMPARE {
        programs.push(each(&format!("{op:?}"), n * n, &|_, i| {
            let c = prim(op, vec![first(i.clone()), second(i.clone())]);
            // As a value, as a branch either way round, and as a choice between integers.
            let branch = |a: i64, b: i64| if_(c.clone(), print(int(a)), print(int(b)), Ty::Unit);
            vec![
                print(as_int(c.clone())),
                branch(10, 20),
                print(if_(c.clone(), i.clone(), int(-1), Ty::I64)),
                print(if_(c.clone(), int(-1), i, Ty::I64)),
            ]
        }));
        wants.push(
            pairs()
                .enumerate()
                .flat_map(|(i, (x, y))| {
                    let (c, i) = (f(x, y), i as i64);
                    [i64::from(c), if c { 10 } else { 20 }, if c { i } else { -1 }, if c { -1 } else { i }]
                })
                .collect(),
        );
        // One of the two floats, which may be one instruction.
        programs.push(each(&format!("choice {op:?}"), n * n, &|fb, i| {
            let (x, y) = (fb.fresh(Ty::F64), fb.fresh(Ty::F64));
            let l = |v: LocalId| Expr::Local(v);
            let c = prim(op, vec![l(x), l(y)]);
            let both = block(fb, vec![print(bits(if_(c.clone(), l(x), l(y), Ty::F64)))], print(bits(if_(c, l(y), l(x), Ty::F64))));
            let inner = Expr::Let { local: y, val: Box::new(second(i.clone())), body: Box::new(both) };
            vec![Expr::Let { local: x, val: Box::new(first(i)), body: Box::new(inner) }]
        }));
        wants.push(pairs().flat_map(|(x, y)| if f(x, y) { [canonical(x), canonical(y)] } else { [canonical(y), canonical(x)] }).collect());
    }
    for (outcome, (want, (name, _))) in check_all(&programs).iter().zip(wants.iter().zip(&programs)) {
        assert_eq!(outcome.output, lines(want), "{name}");
    }
}

#[test]
fn integers_become_the_nearest_floats() {
    let ints = [
        0,
        1,
        -1,
        7,
        i64::MAX,
        i64::MIN,
        (1 << 53) + 1,
        (1 << 53) + 3,
        -(1 << 53) - 1,
        i64::MAX - 511,
        i64::MAX - 512,
        0x7fff_ffff_ffff_fdff,
    ];
    let mut cases = Vec::new();
    for n in ints {
        // The memory is zero there, which the compiler does not know.
        let hidden = add(int(n), load64(int(512)));
        for e in [int(n), hidden] {
            cases.push((bits(prim(PrimOp::FFromI64, vec![e.clone()])), (n as f64).to_bits() as i64));
            cases.push((prim(PrimOp::FToI64, vec![prim(PrimOp::FFromI64, vec![e])]), n as f64 as i64));
        }
    }
    prints("from integers", cases);
}

/// Nothing tells one NaN from another: not its bits, nor what is computed from it, nor
/// what it becomes in memory, a data type or a call.
#[test]
fn every_nan_is_one_value() {
    let mut pb = ProgramBuilder::new();
    // The slot is an integer in one constructor and a float in the other.
    let mixed = pb.data("Mixed", &[("I", &[Ty::I64]), ("F", &[Ty::F64]), ("Both", &[Ty::F64, Ty::I64])]);
    let id = pb.func("id", &[Ty::F64, Ty::I64], Ty::F64, |_, p| if_(lt(p[1].clone(), int(0)), float(1.0), p[0].clone(), Ty::F64));
    let wrap = pb.func("wrap", &[Ty::I64], Ty::Data(mixed), |_, p| {
        let x = prim(PrimOp::FFromBits, vec![p[0].clone()]);
        if_(eq(p[0].clone(), int(5)), ctor(mixed, 0, vec![p[0].clone()]), ctor(mixed, 1, vec![x]), Ty::Data(mixed))
    });
    let show = pb.func("show", &[Ty::I64], Ty::I64, |fb, p| {
        let x = prim(PrimOp::FFromBits, vec![p[0].clone()]);
        fb.let_(Ty::F64, x, |fb, x| {
            let mut stmts = vec![
                print(bits(x.clone())),
                print(bits(prim(PrimOp::FNeg, vec![x.clone()]))),
                print(bits(prim(PrimOp::FAbs, vec![x.clone()]))),
                print(bits(prim(PrimOp::FAdd, vec![x.clone(), float(1.0)]))),
                print(bits(prim(PrimOp::FMin, vec![float(1.0), x.clone()]))),
                print(bits(prim(PrimOp::FMax, vec![x.clone(), float(f64::INFINITY)]))),
                print(bits(call(id, vec![x.clone(), int(1)]))),
                prim(PrimOp::FStore, vec![int(4096), x.clone()]),
                print(bits(prim(PrimOp::FLoad, vec![int(4096)]))),
                print(as_int(prim(PrimOp::FEq, vec![x.clone(), x.clone()]))),
            ];
            let l = fb.fresh(Ty::Data(mixed));
            let arms = |fb: &mut Fb, scrut: Expr| {
                fb.match_(scrut, mixed, Ty::I64, |fb, c, b| match c {
                    0 => b[0].clone(),
                    1 => bits(b[0].clone()),
                    _ => fb.seq(print(b[1].clone()), bits(b[0].clone())),
                })
            };
            let scrut = Expr::Local(l);
            let m1 = arms(fb, scrut.clone());
            let m2 = arms(fb, ctor(mixed, 2, vec![x, int(77)]));
            stmts.push(Expr::Let { local: l, val: Box::new(call(wrap, vec![p[0].clone()])), body: Box::new(print(m1)) });
            stmts.push(print(m2));
            block(fb, stmts, int(0))
        })
    });
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let stmts = NANS.iter().map(|n| print(call(show, vec![int(*n)]))).collect();
        block(fb, stmts, int(0))
    });
    let nan = 0x7ff8_0000_0000_0000;
    let one = [nan, nan, nan, nan, nan, nan, nan, nan, 0, nan, 77, nan, 0];
    let want: Vec<i64> = NANS.iter().flat_map(|_| one).collect();
    expect("nan", pb.finish(m), &want, 0);
}

/// 24 loop variables of both kinds that change places in every iteration: cycles through
/// registers and memory, of floats and integers together.
#[test]
fn rotating_more_values_than_registers() {
    for (floats, ints) in [(3, 0), (2, 2), (7, 3), (18, 4), (20, 20), (4, 18)] {
        let mut pb = ProgramBuilder::new();
        let mut params = vec![Ty::I64];
        params.extend(vec![Ty::F64; floats]);
        params.extend(vec![Ty::I64; ints]);
        let f = pb.declare("turn", &params, Ty::F64);
        pb.define(f, |_, p| {
            let (fs, is) = p[1..].split_at(floats);
            let mut args = vec![sub(p[0].clone(), int(1))];
            args.extend((0..floats).map(|i| fs[(i + 1) % floats].clone()));
            args.extend((0..ints).map(|i| is[(i + 1) % ints].clone()));
            // The place counts, so a wrong order gives another sum.
            let sum = fs.iter().fold(float(0.0), |s, x| prim(PrimOp::FAdd, vec![prim(PrimOp::FMul, vec![s, float(1.5)]), x.clone()]));
            let isum = is.iter().fold(int(0), |s, x| add(mul(s, int(3)), x.clone()));
            let done = prim(PrimOp::FAdd, vec![sum, prim(PrimOp::FFromI64, vec![isum])]);
            if_(eq(p[0].clone(), int(0)), done, call(f, args), Ty::F64)
        });
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let stmts = (0..23)
                .map(|n| {
                    let mut args = vec![int(n)];
                    args.extend((0..floats).map(|i| float(i as f64 + 0.25)));
                    args.extend((0..ints).map(|i| int(i as i64 * 7)));
                    print(bits(call(f, args)))
                })
                .collect();
            block(fb, stmts, int(0))
        });
        let want: Vec<i64> = (0..23)
            .map(|n: usize| {
                let sum = (0..floats).fold(0.0, |s, i| s * 1.5 + ((i + n) % floats) as f64 + 0.25);
                let isum = (0..ints).fold(0i64, |s, i| s.wrapping_mul(3).wrapping_add(((i + n) % ints) as i64 * 7));
                (sum + isum as f64).to_bits() as i64
            })
            .collect();
        expect(&format!("{floats} floats and {ints} integers"), pb.finish(m), &want, 0);
    }
}

/// Many arguments and results of both kinds, in registers and on the stack, through a
/// recursion that is not a loop, with values that live across the calls.
#[test]
fn calls_with_many_floats() {
    let mut pb = ProgramBuilder::new();
    let fields: Vec<Ty> = (0..22).map(|i| if i % 3 == 1 { Ty::I64 } else { Ty::F64 }).collect();
    let wide = pb.data("Wide", &[("W", &fields)]);
    let rec = pb.declare("rec", &[Ty::I64, Ty::Data(wide), Ty::F64], Ty::Data(wide));
    pb.define(rec, |fb, p| {
        let (n, w, x) = (p[0].clone(), p[1].clone(), p[2].clone());
        // Each field moves on by one of its kind, and `x` is added after the call.
        let inner = fb.match_(w.clone(), wide, Ty::Data(wide), |_, _, b| {
            let of = |ty: Ty| (0..22).filter(|i| fields[*i] == ty).collect::<Vec<usize>>();
            let args = (0..22)
                .map(|i| {
                    let same = of(fields[i]);
                    b[same[(same.iter().position(|j| *j == i).unwrap() + 1) % same.len()]].clone()
                })
                .collect();
            ctor(wide, 0, args)
        });
        let result = call(rec, vec![sub(n.clone(), int(1)), inner, prim(PrimOp::FAdd, vec![x.clone(), float(1.0)])]);
        let after = fb.match_(result, wide, Ty::Data(wide), |_, _, b| {
            let args = (0..22)
                .map(|i| match fields[i] {
                    Ty::F64 => prim(PrimOp::FAdd, vec![b[i].clone(), x.clone()]),
                    _ => add(b[i].clone(), n.clone()),
                })
                .collect();
            ctor(wide, 0, args)
        });
        if_(eq(n.clone(), int(0)), w, after, Ty::Data(wide))
    });
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let args = (0..22).map(|i| if fields[i] == Ty::F64 { float(i as f64) } else { int(100 * i as i64) }).collect();
        let result = call(rec, vec![int(9), ctor(wide, 0, args), float(0.5)]);
        fb.match_(result, wide, Ty::I64, |fb, _, b| {
            let stmts = (0..22).map(|i| print(if fields[i] == Ty::F64 { bits(b[i].clone()) } else { b[i].clone() })).collect();
            block(fb, stmts, int(0))
        })
    });
    let mut w: Vec<f64> = (0..22).map(|i| if fields[i] == Ty::F64 { i as f64 } else { 100.0 * i as f64 }).collect();
    for _ in 0..9 {
        for ty in [Ty::F64, Ty::I64] {
            let same: Vec<usize> = (0..22).filter(|i| fields[*i] == ty).collect();
            let old: Vec<f64> = same.iter().map(|i| w[*i]).collect();
            same.iter().enumerate().for_each(|(k, i)| w[*i] = old[(k + 1) % old.len()]);
        }
    }
    let added: f64 = (0..9).map(|k| 0.5 + k as f64).sum();
    let want: Vec<i64> = (0..22).map(|i| if fields[i] == Ty::F64 { (w[i] + added).to_bits() as i64 } else { w[i] as i64 + 45 }).collect();
    expect("many floats", pb.finish(m), &want, 0);
}

/// Values that would travel from a register of one kind to one of the other through a
/// stack slot, in one cycle.
#[test]
fn slots_shared_by_both_kinds() {
    let mut pb = ProgramBuilder::new();
    let f = pb.declare("f", &[Ty::I64], Ty::I64);
    pb.define(f, |fb, p| {
        let n = 20;
        let fs: Vec<LocalId> = (0..n).map(|_| fb.fresh(Ty::F64)).collect();
        let is: Vec<LocalId> = (0..n).map(|_| fb.fresh(Ty::I64)).collect();
        let again = fb.fresh(Ty::I64);
        let mut sum = Expr::Local(again);
        for i in 0..n {
            sum = add(mul(sum, int(3)), Expr::Local(is[i]));
            sum = add(sum, bits(prim(PrimOp::FMul, vec![Expr::Local(fs[i]), float(1.25)])));
        }
        let rec = if_(lt(int(0), p[0].clone()), call(f, vec![sub(p[0].clone(), int(1))]), int(1), Ty::I64);
        let mut body = Expr::Let { local: again, val: Box::new(rec), body: Box::new(sum) };
        for i in 0..n {
            let x = add(p[0].clone(), prim(PrimOp::Load64, vec![int(8 * i as i64 + 256)]));
            body = Expr::Let { local: is[i], val: Box::new(add(x.clone(), int(i as i64))), body: Box::new(body) };
            body = Expr::Let { local: fs[i], val: Box::new(prim(PrimOp::FFromI64, vec![add(x, int(i as i64))])), body: Box::new(body) };
        }
        body
    });
    let m = pb.func("main", &[], Ty::I64, |_, _| call(f, vec![int(12)]));
    check("shared slots", pb.finish(m));
}

/// A module's floats as the host sees them.
const HOST: &str = r#"
const fs = require('fs');
const hex = (x) => { const v = new DataView(new ArrayBuffer(8)); v.setFloat64(0, x); return v.getBigUint64(0).toString(16); };
const float = (h) => { const v = new DataView(new ArrayBuffer(8)); v.setBigUint64(0, BigInt('0x' + h)); return v.getFloat64(0); };
const out = [];
const env = {
  mix: (a, n, b) => { out.push(`mix ${typeof a} ${hex(a)} ${typeof n} ${n} ${hex(b)}`); return a + b; },
  nan: () => float('fff0000000000001'),
  unit: (a) => { out.push(`unit ${hex(a)}`); },
};
const instance = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[2])), { env, vow: { print_i64: (x) => out.push(String(BigInt.asUintN(64, x).toString(16))) } });
const e = instance.exports;
out.push('half ' + hex(e.half(3.0)));
out.push('half ' + hex(e.half(NaN)));
out.push('pick ' + hex(e.pick(1n, 1.5, -0.0)) + ' ' + hex(e.pick(0n, 1.5, -0.0)));
out.push('raw ' + e.raw(float('fff8000000000123')).toString(16));
for (const b of ['7ff0000000000001', 'fff8000000000000', '3ff0000000000000']) out.push('back ' + hex(e.back(BigInt.asIntN(64, BigInt('0x' + b)))));
out.push('all ' + hex(e.all(2.0)));
out.push('main ' + e.main());
console.log(out.join('\n'));
"#;

#[test]
fn floats_cross_the_host_interface_as_numbers() {
    let mut pb = ProgramBuilder::new();
    let f = Ty::F64;
    let mix = pb.import("env", "mix", &[f, Ty::I64, f], f);
    let nan = pb.import("env", "nan", &[], f);
    let unit = pb.import("env", "unit", &[f], Ty::Unit);
    let half = pb.func("half", &[f], f, |_, p| prim(PrimOp::FMul, vec![p[0].clone(), float(0.5)]));
    let pick = pb.func("pick", &[Ty::Bool, f, f], f, |_, p| if_(p[0].clone(), p[1].clone(), p[2].clone(), f));
    let raw = pb.func("raw", &[f], Ty::I64, |_, p| bits(p[0].clone()));
    let back = pb.func("back", &[Ty::I64], f, |_, p| prim(PrimOp::FFromBits, vec![p[0].clone()]));
    let all = pb.func("all", &[f], f, |fb, p| {
        let bad = prim(PrimOp::FFromBits, vec![int(-1)]);
        let stmts = vec![
            call_import(unit, vec![bad.clone()]),
            call_import(unit, vec![call_import(nan, vec![])]),
            print(bits(call_import(nan, vec![]))),
        ];
        let last = call_import(mix, vec![call_import(mix, vec![p[0].clone(), int(-3), float(0.25)]), int(4), bad]);
        block(fb, stmts, last)
    });
    let m = pb.func("main", &[], Ty::I64, |_, _| int(0));
    for (name, func) in [("half", half), ("pick", pick), ("raw", raw), ("back", back), ("all", all)] {
        pb.export(name, func);
    }
    let p = pb.finish(m);
    let nan = "7ff8000000000000";
    let want = [
        "half 3ff8000000000000".to_string(),
        format!("half {nan}"),
        "pick 3ff8000000000000 8000000000000000".into(),
        format!("raw {nan}"),
        format!("back {nan}"),
        format!("back {nan}"),
        "back 3ff0000000000000".into(),
        format!("unit {nan}"),
        format!("unit {nan}"),
        nan.into(),
        "mix number 4000000000000000 bigint -3 3fd0000000000000".into(),
        format!("mix number 4002000000000000 bigint 4 {nan}"),
        format!("all {nan}"),
        "main 0".into(),
    ];
    let runner = scratch_path("floats", "js");
    std::fs::write(&runner, HOST).unwrap();
    for opt in MODES {
        let wasm = scratch_path("floats", "wasm");
        std::fs::write(&wasm, emit_wasm_with(&p, opt).unwrap()).unwrap();
        let out = std::process::Command::new("node").arg(&runner).arg(&wasm).output().expect("node");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let got = String::from_utf8(out.stdout).unwrap();
        assert_eq!(got.lines().collect::<Vec<_>>(), want, "optimize {opt}");
    }
    // The interpreter takes and gives the bits.
    let mut it = Interpreter::new(&p).unwrap();
    assert_eq!(it.call_export("half", &[3.0f64.to_bits() as i64]).unwrap(), Exit::Return(1.5f64.to_bits() as i64));
    assert_eq!(it.call_export("back", &[-1]).unwrap(), Exit::Return(0x7ff8_0000_0000_0000));
    assert_eq!(it.call_export("raw", &[-1]).unwrap(), Exit::Return(0x7ff8_0000_0000_0000));
}

/// How often `code` moves a float between an SSE register and an integer one, reads or
/// writes one relative to the stack pointer, and copies one from register to register.
fn moves(code: &[u8]) -> (usize, usize, usize) {
    let (mut crossed, mut stack, mut copied) = (0, 0, 0);
    for w in code.windows(6) {
        let prefixed = matches!(w[0], 0x66 | 0xF2 | 0xF3);
        let rex = usize::from(prefixed && w[1] & 0xF0 == 0x40);
        let at = usize::from(prefixed) + rex;
        let [0x0F, op, modrm] = w[at..at + 3] else { continue };
        if w[0] == 0x66 && rex == 1 && w[1] & 8 != 0 && matches!(op, 0x6E | 0x7E) {
            crossed += 1;
        }
        // The base is the stack pointer and there is no index.
        if w[0] == 0xF2 && matches!(op, 0x10 | 0x11 | 0x51..=0x5F) && modrm >> 6 != 3 && modrm & 7 == 4 && w[at + 3] == 0x24 {
            stack += 1;
        }
        if op == 0x28 && modrm >> 6 == 3 {
            copied += 1;
        }
    }
    (crossed, stack, copied)
}

/// The bodies of a system pull on one body: 13 floats at once at most, in a loop.
#[test]
fn a_loop_keeps_its_floats_in_registers() {
    let mut pb = ProgramBuilder::new();
    let f = |op, a: &Expr, b: &Expr| prim(op, vec![a.clone(), b.clone()]);
    let mut params = vec![Ty::I64];
    params.extend([Ty::F64; 6]);
    let pull = pb.declare("pull", &params, Ty::F64);
    pb.define(pull, |fb, p| {
        let place = |k: i64| add(mul(p[0].clone(), int(56)), int(k * 8));
        let load = |k: i64| prim(PrimOp::FLoad, vec![place(k)]);
        let names = [load(0), load(1), load(2), load(6)];
        let step = fb.let_(Ty::F64, f(PrimOp::FSub, &p[1], &names[0]), |fb, dx| {
            fb.let_(Ty::F64, f(PrimOp::FSub, &p[2], &names[1]), |fb, dy| {
                fb.let_(Ty::F64, f(PrimOp::FSub, &p[3], &names[2]), |fb, dz| {
                    let square = [&dx, &dy, &dz].map(|d| f(PrimOp::FMul, d, d));
                    let square = f(PrimOp::FAdd, &f(PrimOp::FAdd, &square[0], &square[1]), &square[2]);
                    fb.let_(Ty::F64, square, |fb, square| {
                        let far = f(PrimOp::FMul, &square, &prim(PrimOp::FSqrt, vec![square.clone()]));
                        fb.let_(Ty::F64, f(PrimOp::FDiv, &names[3], &far), |fb, m| {
                            let stores = [&dx, &dy, &dz]
                                .into_iter()
                                .zip(3..)
                                .map(|(d, k)| prim(PrimOp::FStore, vec![place(k), f(PrimOp::FAdd, &load(k), &f(PrimOp::FMul, d, &m))]));
                            let mut args = vec![sub(p[0].clone(), int(1)), p[1].clone(), p[2].clone(), p[3].clone()];
                            args.extend([&dx, &dy, &dz].into_iter().zip(4..).map(|(d, k)| f(PrimOp::FSub, &p[k], &f(PrimOp::FMul, d, &m))));
                            block(fb, stores.collect(), call(pull, args))
                        })
                    })
                })
            })
        });
        let done = f(PrimOp::FAdd, &f(PrimOp::FAdd, &p[4], &p[5]), &p[6]);
        if_(eq(p[0].clone(), int(0)), done, step, Ty::F64)
    });
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let x = |k: i64| prim(PrimOp::FFromI64, vec![load64(int(k))]);
        let mut stmts: Vec<Expr> =
            (0..56).map(|k| prim(PrimOp::FStore, vec![int(k * 8), prim(PrimOp::FFromI64, vec![int(k * k + 3)])])).collect();
        stmts.push(print(bits(call(pull, vec![int(7), x(8), x(16), x(24), x(32), x(40), x(48)]))));
        fb.let_(Ty::I64, mem_grow(int(4096)), |fb, _| block(fb, stmts, int(0)))
    });
    let program = pb.finish(m);
    // The code for x86-64 is looked at, whatever machine this is.
    let options = Options { bounds_checks: true, ..Options::default() };
    let (crossed, stack, copied) = moves(&vow_backend::emit_elf_x86_64(&program, &options).expect("builds"));
    // The bits that are printed, after the loop, are the only ones that leave the class.
    assert_eq!((crossed, stack), (1, 0));
    // One for each operation whose left side is still needed. More mean that the allocator
    // gave a value another register than the variable it becomes.
    assert!(copied <= 10, "{copied} copies");
    check_all(&[("pull".to_string(), program)]);
}

/// Halves of the last place of a binary32 number, and what is close to its largest and least.
const NARROWED: [f64; 14] = [
    // 1 and a half of the last place: to the even one, then just above and below.
    1.0000000596046448,
    1.000000059604645,
    1.0000000596046446,
    1.0000001788139343,
    // The largest finite one is 3.4028234663852886e38; a half more is infinity.
    3.4028234663852886e38,
    3.4028235677973362e38,
    3.4028235677973366e38,
    -3.4028235677973366e38,
    // Subnormal ones, the least of which is 1.401298464324817e-45.
    1.1754943508222875e-38,
    1.1754942807573643e-38,
    1.401298464324817e-45,
    7.006492321624085e-46,
    7.006492321624087e-46,
    -7.006492321624085e-46,
];

/// A store of 32 bits rounds to the nearest binary32 number, as Rust's `as f32` does, and a load
/// is exact. `FRound32` does the same without the memory.
#[test]
fn narrow_floats_are_rounded_once() {
    let all: Vec<f64> = VALUES.into_iter().chain(NARROWED).collect();
    let want: Vec<i64> = all
        .iter()
        .flat_map(|x| {
            [
                canonical(f64::from(*x as f32)),
                i64::from(0x7F7F_7F7Fu32) << 32 | i64::from(if x.is_nan() { 0 } else { (*x as f32).to_bits() }),
                canonical(f64::from(*x as f32)),
            ]
        })
        .collect();
    // The number again, and the word around it, whose other half stays. (The bits of a NaN in
    // memory are not specified.)
    let show = |x: Expr, at: i64| {
        let rounded = print(bits(prim(PrimOp::FRound32, vec![x.clone()])));
        let word = if_(prim(PrimOp::FEq, vec![x.clone(), x.clone()]), load64(int(at)), int(0x7F7F_7F7F << 32), Ty::I64);
        vec![
            store64(int(at), int(0x7F7F_7F7F_7F7F_7F7F)),
            prim(PrimOp::FStore32, vec![int(at), x]),
            print(bits(prim(PrimOp::FLoad32, vec![int(at)]))),
            print(word),
            rounded,
        ]
    };
    let constants = main_only(|fb| {
        let stmts = all.iter().flat_map(|x| show(float(*x), 512)).collect();
        block(fb, stmts, int(0))
    });
    // Numbers that the optimiser does not know: they come from memory.
    let unknown = main_only(|fb| {
        let mut stmts: Vec<Expr> =
            all.iter().enumerate().map(|(i, x)| prim(PrimOp::FStore, vec![int(1024 + 8 * i as i64), float(*x)])).collect();
        stmts.push(prim(PrimOp::PrintBytes, vec![int(0), int(0)]));
        for i in 0..all.len() as i64 {
            stmts.extend(show(prim(PrimOp::FLoad, vec![int(1024 + 8 * i)]), 512));
        }
        block(fb, stmts, int(0))
    });
    for (name, p) in [("narrowed constants", constants), ("narrowed numbers", unknown)] {
        assert_eq!(check(name, p).output, lines(&want), "{name}");
    }
}
