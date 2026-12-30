//! Hand-written programs, each run on the interpreter, under Node (Wasm) and natively
//! (ELF), with the interpreter's outcome also checked against a value computed here.

mod common;
use common::*;

const MIN: i64 = i64::MIN;
const MAX: i64 = i64::MAX;

/// main prints each expression in order and returns `result`.
fn prints(exprs: Vec<Expr>, result: Expr) -> Program {
    main_only(|fb| {
        let mut body = result;
        for e in exprs.into_iter().rev() {
            body = fb.seq(print(e), body);
        }
        body
    })
}

/// Keeps operands opaque to any reader of the IR by passing them through a function.
fn opaque_binop(op: PrimOp, pairs: &[(i64, i64)]) -> Program {
    let mut pb = ProgramBuilder::new();
    let f = pb.func("op", &[Ty::I64, Ty::I64], Ty::I64, |_, p| prim(op, vec![p[0].clone(), p[1].clone()]));
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut body = int(0);
        for &(a, b) in pairs.iter().rev() {
            body = fb.seq(print(call(f, vec![int(a), int(b)])), body);
        }
        body
    });
    pb.finish(m)
}

/// An operation, its meaning in Rust, and the operand pairs to try.
type BinCase = (PrimOp, fn(i64, i64) -> i64, &'static [(i64, i64)]);

#[test]
fn arithmetic_wraps_at_both_ends() {
    let cases: &[BinCase] = &[
        (PrimOp::Add, i64::wrapping_add, &[(1, 2), (MAX, 1), (MIN, -1), (MAX, MAX), (MIN, MIN), (-5, 3)]),
        (PrimOp::Sub, i64::wrapping_sub, &[(1, 2), (MIN, 1), (MAX, -1), (0, MIN), (MIN, MAX), (-5, -3)]),
        (PrimOp::Mul, i64::wrapping_mul, &[(6, 7), (MAX, 2), (MIN, -1), (MIN, 2), (MAX, MAX), (-3, 4), (1 << 32, 1 << 32)]),
    ];
    for (op, f, pairs) in cases {
        let want: Vec<i64> = pairs.iter().map(|&(a, b)| f(a, b)).collect();
        expect(&format!("{:?}", op), opaque_binop(*op, pairs), &want, 0);
    }
}

#[test]
fn division_and_remainder_for_all_signs() {
    let mut pairs = Vec::new();
    for a in [7, -7, 0, 1, -1, 6, MIN, MAX, MIN + 1] {
        for b in [2, -2, 3, -3, 1, -1, 7, MIN, MAX] {
            pairs.push((a, b));
        }
    }
    let divs: Vec<i64> = pairs.iter().map(|&(a, b)| a.wrapping_div(b)).collect();
    let rems: Vec<i64> = pairs.iter().map(|&(a, b)| a.wrapping_rem(b)).collect();
    assert!(divs.contains(&MIN) && pairs.contains(&(MIN, -1)));
    expect("div", opaque_binop(PrimOp::Div, &pairs), &divs, 0);
    expect("rem", opaque_binop(PrimOp::Rem, &pairs), &rems, 0);
    // The MIN / -1 cases with literal operands too.
    expect("min div -1", prints(vec![div(int(MIN), int(-1)), rem(int(MIN), int(-1))], int(3)), &[MIN, 0], 3);
}

/// An operation and its meaning in Rust.
type BinOp = (PrimOp, fn(i64, i64) -> i64);

#[test]
fn bit_operations_and_shifts_with_any_count() {
    let ops: [BinOp; 6] = [
        (PrimOp::And, |a, b| a & b),
        (PrimOp::Or, |a, b| a | b),
        (PrimOp::Xor, |a, b| a ^ b),
        (PrimOp::Shl, |a, b| a.wrapping_shl(b as u32)),
        (PrimOp::ShrU, |a, b| (a as u64).wrapping_shr(b as u32) as i64),
        (PrimOp::ShrS, |a, b| a.wrapping_shr(b as u32)),
    ];
    let values = [0, 1, -1, 5, -6, MIN, MAX, 0x0123_4567_89AB_CDEF, -0x7000_0000_0000_1234];
    let counts = [0, 1, 2, 7, 31, 32, 33, 62, 63, 64, 65, 127, 128, -1, -63, -64, MIN, MAX, 1 << 32, (1 << 40) + 3];
    for (op, f) in ops {
        every_way(op, f, &values, &counts);
    }
}

/// `op` of every pair, with both operands unknown, with each constant in turn, and with both.
fn every_way(op: PrimOp, f: fn(i64, i64) -> i64, values: &[i64], others: &[i64]) {
    let pairs: Vec<(i64, i64)> = values.iter().flat_map(|a| others.iter().map(|b| (*a, *b))).collect();
    let want: Vec<i64> = pairs.iter().map(|&(a, b)| f(a, b)).collect();
    expect(&format!("{:?}", op), opaque_binop(op, &pairs), &want, 0);
    let mut pb = ProgramBuilder::new();
    let right: Vec<FuncId> =
        others.iter().map(|b| pb.func("right", &[Ty::I64], Ty::I64, |_, p| prim(op, vec![p[0].clone(), int(*b)]))).collect();
    let left: Vec<FuncId> =
        values.iter().map(|a| pb.func("left", &[Ty::I64], Ty::I64, |_, p| prim(op, vec![int(*a), p[0].clone()]))).collect();
    let mut want = Vec::new();
    let mut prints = Vec::new();
    for (i, &a) in values.iter().enumerate() {
        for (j, &b) in others.iter().enumerate() {
            prints.push(call(right[j], vec![int(a)]));
            prints.push(call(left[i], vec![int(b)]));
            prints.push(prim(op, vec![int(a), int(b)]));
            want.extend([f(a, b); 3]);
        }
    }
    let m = pb.func("main", &[], Ty::I64, |fb, _| prints.into_iter().rev().fold(int(0), |body, e| fb.seq(print(e), body)));
    expect(&format!("{:?} with constants", op), pb.finish(m), &want, 0);
}

#[test]
fn the_high_half_of_a_product_of_numbers_without_sign() {
    let high = |a: i64, b: i64| ((a as u64 as u128 * b as u64 as u128) >> 64) as i64;
    let values = [
        0,
        1,
        -1,
        2,
        -2,
        3,
        MIN,
        MAX,
        MIN + 1,
        0xffff_ffff,
        1 << 32,
        (1 << 32) + 1,
        -(1 << 32),
        0x0123_4567_89AB_CDEF,
        -0x7000_0000_0000_1234,
        0x7fff_ffff_ffff_0001,
        -0xffff_ffff,
    ];
    every_way(PrimOp::MulHigh, high, &values, &values);
}

/// How many zeros are below the lowest bit: 64 for 0. In all forms that the optimiser treats in its own way:
/// of a number that is known, that is known not to be 0, and that was compared with 0.
#[test]
fn zeros_below_the_lowest_bit() {
    let ctz = |a: Expr| prim(PrimOp::Ctz, vec![a]);
    let mut values = vec![0, -1, MIN, MAX, 12, -12, 0x0080_0000_8000_0000, -0x7000_0000_0000_0000];
    values.extend((0..64).map(|k| 1i64 << k));
    values.extend((0..64).map(|k| -1i64 << k));
    let mut pb = ProgramBuilder::new();
    let opaque = |pb: &mut ProgramBuilder, name: &str, f: &dyn Fn(Expr) -> Expr| pb.func(name, &[Ty::I64], Ty::I64, |_, p| f(p[0].clone()));
    let forms = [
        opaque(&mut pb, "any", &|a| ctz(a)),
        opaque(&mut pb, "known", &|a| if_(eq(a.clone(), int(0)), int(-1), ctz(a), Ty::I64)),
        opaque(&mut pb, "either", &|a| if_(eq(a.clone(), int(0)), ctz(a.clone()), add(ctz(a), int(100)), Ty::I64)),
        opaque(&mut pb, "bit", &|a| ctz(prim(PrimOp::Or, vec![a, int(1 << 40)]))),
        opaque(&mut pb, "byte", &|a| prim(PrimOp::And, vec![prim(PrimOp::ShrU, vec![ctz(a), int(3)]), int(7)])),
        opaque(&mut pb, "is zero", &|a| if_(eq(ctz(a), int(64)), int(1), int(0), Ty::I64)),
        opaque(&mut pb, "twice", &|a| add(ctz(a.clone()), mul(ctz(ctz(a)), int(1000)))),
    ];
    let mut want = Vec::new();
    let mut prints = Vec::new();
    for &a in &values {
        let n = i64::from(a.trailing_zeros());
        prints.push(ctz(int(a)));
        prints.extend(forms.iter().map(|f| call(*f, vec![int(a)])));
        want.extend([n, n, if a == 0 { -1 } else { n }, if a == 0 { 64 } else { n + 100 }, n.min(40), (n >> 3) & 7]);
        want.extend([i64::from(a == 0), n + i64::from(n.trailing_zeros()) * 1000]);
    }
    let m = pb.func("main", &[], Ty::I64, |fb, _| prints.into_iter().rev().fold(int(0), |body, e| fb.seq(print(e), body)));
    expect("ctz", pb.finish(m), &want, 0);
}

#[test]
fn comparisons() {
    let pairs = [(1, 2), (2, 1), (2, 2), (MIN, MAX), (MAX, MIN), (-1, 0), (0, -1), (MIN, MIN)];
    for op in [PrimOp::Eq, PrimOp::Lt, PrimOp::Le] {
        let mut pb = ProgramBuilder::new();
        let f = pb.func("cmp", &[Ty::I64, Ty::I64], Ty::Bool, |_, p| prim(op, vec![p[0].clone(), p[1].clone()]));
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let mut body = int(0);
            for &(a, b) in pairs.iter().rev() {
                let r = if_(call(f, vec![int(a), int(b)]), int(1), int(0), Ty::I64);
                body = fb.seq(print(r), body);
            }
            body
        });
        let want: Vec<i64> = pairs
            .iter()
            .map(|&(a, b)| {
                let r = match op {
                    PrimOp::Eq => a == b,
                    PrimOp::Lt => a < b,
                    _ => a <= b,
                };
                r as i64
            })
            .collect();
        expect(&format!("{:?}", op), pb.finish(m), &want, 0);
    }
}

#[test]
fn printing_edge_values() {
    let values = [0, -1, 1, 9, 10, -10, MIN, MAX, MIN + 1, 1_234_567_890_123, -987_654_321];
    expect("print", prints(values.iter().map(|v| int(*v)).collect(), int(0)), &values, 0);
}

#[test]
fn results_beyond_eight_bits() {
    for r in [0, 1, 255, 256, 257, -1, -256, MIN, MAX, 1_000_000_007] {
        expect(&format!("result {}", r), main_only(|_| int(r)), &[], r);
    }
}

#[test]
fn if_and_match_nesting() {
    let mut pb = ProgramBuilder::new();
    let shape = pb.data("Shape", &[("Dot", &[]), ("Line", &[Ty::I64]), ("Rect", &[Ty::I64, Ty::I64])]);
    let classify = pb.func("classify", &[Ty::I64], Ty::I64, |fb, p| {
        let x = p[0].clone();
        // match (if x < 0 { Dot } else if x < 10 { Line(x) } else { Rect(x, x/2) }) { .. }
        let s = if_(
            lt(x.clone(), int(0)),
            ctor(shape, 0, vec![]),
            if_(lt(x.clone(), int(10)), ctor(shape, 1, vec![x.clone()]), ctor(shape, 2, vec![x.clone(), div(x, int(2))]), Ty::Data(shape)),
            Ty::Data(shape),
        );
        fb.match_(s, shape, Ty::I64, |fb, c, f| match c {
            0 => int(-1),
            1 => if_(eq(f[0].clone(), int(5)), int(500), f[0].clone(), Ty::I64),
            _ => {
                let inner = ctor(shape, 1, vec![sub(f[0].clone(), f[1].clone())]);
                let (a, b) = (f[0].clone(), f[1].clone());
                fb.match_(inner, shape, Ty::I64, move |_, c2, g| match c2 {
                    1 => if_(le(g[0].clone(), int(10)), add(mul(a.clone(), int(100)), b.clone()), g[0].clone(), Ty::I64),
                    _ => int(0),
                })
            }
        })
    });
    let inputs = [-5, 0, 5, 9, 10, 20, 21, 100];
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut body = int(7);
        for &x in inputs.iter().rev() {
            body = fb.seq(print(call(classify, vec![int(x)])), body);
        }
        body
    });
    let want: Vec<i64> = inputs
        .iter()
        .map(|&x| match x {
            x if x < 0 => -1,
            5 => 500,
            x if x < 10 => x,
            x => {
                let d = x - x / 2;
                if d <= 10 {
                    x * 100 + x / 2
                } else {
                    d
                }
            }
        })
        .collect();
    expect("nesting", pb.finish(m), &want, 7);
}

#[test]
fn data_types_of_every_shape() {
    let mut pb = ProgramBuilder::new();
    let unit_box = pb.data("UnitBox", &[("U", &[Ty::Unit, Ty::Unit])]);
    let flag = pb.data("Flag", &[("F", &[Ty::Bool, Ty::Unit, Ty::I64])]);
    let wide = pb.data(
        "Wide",
        &[
            ("W0", &[]),
            ("W1", &[Ty::I64]),
            ("W2", &[Ty::Bool, Ty::I64]),
            ("W3", &[Ty::I64, Ty::Unit, Ty::I64]),
            ("W4", &[Ty::I64, Ty::I64, Ty::I64, Ty::Bool]),
            ("W5", &[Ty::I64, Ty::I64, Ty::I64, Ty::I64, Ty::I64]),
        ],
    );
    let nest = pb.data("Nest", &[("N", &[Ty::Data(wide), Ty::Data(flag), Ty::Data(unit_box), Ty::Data(wide)]), ("Empty", &[])]);
    // sum(w): adds a Wide's integer fields, counting a true Bool as 1000.
    let b2i = |b: Expr| if_(b, int(1000), int(0), Ty::I64);
    let sum = pb.func("sum", &[Ty::Data(wide)], Ty::I64, |fb, p| {
        fb.match_(p[0].clone(), wide, Ty::I64, |_, c, f| match c {
            0 => int(-7),
            1 => f[0].clone(),
            2 => add(b2i(f[0].clone()), f[1].clone()),
            3 => sub(f[0].clone(), f[2].clone()),
            4 => add(add(f[0].clone(), mul(f[1].clone(), f[2].clone())), b2i(f[3].clone())),
            _ => add(add(add(f[0].clone(), f[1].clone()), add(f[2].clone(), f[3].clone())), mul(f[4].clone(), int(10))),
        })
    });
    // make(k): returns a different Wide for each k mod 6.
    let make = pb.func("make", &[Ty::I64], Ty::Data(wide), |_, p| {
        let k = p[0].clone();
        let mut e = ctor(wide, 5, vec![k.clone(), int(2), int(3), int(4), int(5)]);
        let options = [
            ctor(wide, 0, vec![]),
            ctor(wide, 1, vec![k.clone()]),
            ctor(wide, 2, vec![boolean(true), k.clone()]),
            ctor(wide, 3, vec![k.clone(), Expr::Unit, int(1)]),
            ctor(wide, 4, vec![k.clone(), k.clone(), int(3), boolean(false)]),
        ];
        for (i, o) in options.into_iter().enumerate().rev() {
            e = if_(eq(rem(k.clone(), int(6)), int(i as i64)), o, e, Ty::Data(wide));
        }
        e
    });
    // describe(n): takes nested data, returns an integer summarising every part.
    let describe = pb.func("describe", &[Ty::Data(nest)], Ty::I64, |fb, p| {
        fb.match_(p[0].clone(), nest, Ty::I64, |fb, c, f| {
            if c == 1 {
                return int(-1);
            }
            let (a, flag_v, ub, b) = (f[0].clone(), f[1].clone(), f[2].clone(), f[3].clone());
            let fl = fb.match_(flag_v, flag, Ty::I64, |_, _, g| add(b2i(g[0].clone()), g[2].clone()));
            let u = fb.match_(ub, unit_box, Ty::I64, |_, _, _| int(3));
            add(add(call(sum, vec![a]), mul(call(sum, vec![b]), int(100_000))), add(fl, u))
        })
    });
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut body = call(describe, vec![ctor(nest, 1, vec![])]);
        for k in (0..8).rev() {
            let n = ctor(
                nest,
                0,
                vec![
                    call(make, vec![int(k)]),
                    ctor(flag, 0, vec![lt(int(k), int(4)), Expr::Unit, int(k * 7)]),
                    ctor(unit_box, 0, vec![Expr::Unit, Expr::Unit]),
                    call(make, vec![int(k + 1)]),
                ],
            );
            body = fb.seq(print(call(describe, vec![n])), body);
        }
        body
    });
    let sum_r = |k: i64| match k % 6 {
        0 => -7,
        1 => k,
        2 => 1000 + k,
        3 => k - 1,
        4 => k + k * 3,
        _ => k + 2 + 3 + 4 + 50,
    };
    let want: Vec<i64> = (0..8).map(|k| sum_r(k) + sum_r(k + 1) * 100_000 + if k < 4 { 1000 } else { 0 } + k * 7 + 3).collect();
    expect("data", pb.finish(m), &want, -1);
}

#[test]
fn functions_taking_and_returning_data() {
    let mut pb = ProgramBuilder::new();
    let pair = pb.data("Pair", &[("P", &[Ty::I64, Ty::I64])]);
    let opt = pb.data("Opt", &[("None", &[]), ("Some", &[Ty::Data(pair)])]);
    let swap = pb.func("swap", &[Ty::Data(pair)], Ty::Data(pair), |fb, p| {
        fb.match_(p[0].clone(), pair, Ty::Data(pair), |_, _, f| ctor(pair, 0, vec![f[1].clone(), f[0].clone()]))
    });
    let find = pb.func("find", &[Ty::I64], Ty::Data(opt), |_, p| {
        if_(
            lt(p[0].clone(), int(0)),
            ctor(opt, 0, vec![]),
            ctor(opt, 1, vec![ctor(pair, 0, vec![p[0].clone(), mul(p[0].clone(), int(3))])]),
            Ty::Data(opt),
        )
    });
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut body = int(11);
        for x in [-4, 5, 9] {
            let got = fb.match_(call(find, vec![int(x)]), opt, Ty::I64, |fb, c, f| {
                if c == 0 {
                    int(-100)
                } else {
                    fb.match_(call(swap, vec![f[0].clone()]), pair, Ty::I64, |_, _, g| sub(g[0].clone(), g[1].clone()))
                }
            });
            body = fb.seq(print(got), body);
        }
        body
    });
    // body was built in reverse order of x: prints for 9, 5, -4.
    expect("data calls", pb.finish(m), &[18, 10, -100], 11);
}

#[test]
fn deeply_nested_lets() {
    // A chain of 2000 lets (each the previous plus one) and lets nested 200 deep inside
    // let values.
    let p = main_only(|fb| {
        fn chain(fb: &mut Fb, prev: Expr, left: u32) -> Expr {
            if left == 0 {
                return prev;
            }
            fb.let_(Ty::I64, add(prev, int(1)), |fb, x| chain(fb, x, left - 1))
        }
        fn nested(fb: &mut Fb, depth: u32) -> Expr {
            if depth == 0 {
                return int(1);
            }
            let inner = nested(fb, depth - 1);
            fb.let_(Ty::I64, inner, |_, x| add(x.clone(), x))
        }
        let a = chain(fb, int(0), 2000);
        let b = nested(fb, 40);
        fb.let_(Ty::I64, a, |fb, a| fb.let_(Ty::I64, b, |fb, b| fb.seq(print(a.clone()), add(a, b))))
    });
    expect("lets", p, &[2000], 2000 + (1 << 40));
}

#[test]
fn evaluation_order_is_left_to_right() {
    let mut pb = ProgramBuilder::new();
    let triple = pb.data("Triple", &[("T", &[Ty::I64, Ty::I64, Ty::I64])]);
    let f = pb.func("f", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64, |_, p| {
        add(mul(p[0].clone(), int(100)), add(mul(p[1].clone(), int(10)), p[2].clone()))
    });
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let tagged = |fb: &mut Fb, n: i64| fb.seq(print(int(n)), int(n));
        let call_args = vec![tagged(fb, 1), tagged(fb, 2), tagged(fb, 3)];
        let a = call(f, call_args);
        let prim_args = sub(tagged(fb, 4), tagged(fb, 5));
        let fields = ctor(triple, 0, vec![tagged(fb, 6), tagged(fb, 7), tagged(fb, 8)]);
        let cond = if_(fb.seq(print(int(9)), boolean(false)), tagged(fb, 100), tagged(fb, 10), Ty::I64);
        let let_val = tagged(fb, 11);
        fb.let_(Ty::I64, a, |fb, a| {
            fb.let_(Ty::I64, prim_args, |fb, b| {
                let m = fb.match_(fields, triple, Ty::I64, |_, _, g| add(g[0].clone(), add(g[1].clone(), g[2].clone())));
                fb.let_(Ty::I64, m, |fb, c| {
                    fb.let_(Ty::I64, cond, |fb, d| fb.let_(Ty::I64, let_val, |_, e| add(add(a, b), add(add(c, d), e))))
                })
            })
        })
    });
    expect("order", pb.finish(m), &(1..=11).collect::<Vec<_>>(), 123 - 1 + 21 + 10 + 11);
}

fn fib_program(n: i64) -> Program {
    let mut pb = ProgramBuilder::new();
    let fib = pb.declare("fib", &[Ty::I64], Ty::I64);
    pb.define(fib, |_, p| {
        let n = p[0].clone();
        if_(lt(n.clone(), int(2)), n.clone(), add(call(fib, vec![sub(n.clone(), int(1))]), call(fib, vec![sub(n, int(2))])), Ty::I64)
    });
    let m = pb.func("main", &[], Ty::I64, |_, _| call(fib, vec![int(n)]));
    pb.finish(m)
}

#[test]
fn fibonacci_27() {
    expect("fib", fib_program(27), &[], 196_418);
}

#[test]
fn mutual_recursion() {
    let mut pb = ProgramBuilder::new();
    let even = pb.declare("even", &[Ty::I64], Ty::Bool);
    let odd = pb.declare("odd", &[Ty::I64], Ty::Bool);
    pb.define(even, |_, p| if_(eq(p[0].clone(), int(0)), boolean(true), call(odd, vec![sub(p[0].clone(), int(1))]), Ty::Bool));
    pb.define(odd, |_, p| if_(eq(p[0].clone(), int(0)), boolean(false), call(even, vec![sub(p[0].clone(), int(1))]), Ty::Bool));
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut body = int(0);
        for n in [0, 1, 7, 1000, 2001] {
            body = fb.seq(print(if_(call(even, vec![int(n)]), int(1), int(0), Ty::I64)), body);
        }
        body
    });
    // Printed in reverse order of construction: 2001, 1000, 7, 1, 0.
    expect("even/odd", pb.finish(m), &[0, 1, 0, 0, 1], 0);
}

/// `sum(i, acc) = if i == 0 { acc } else { sum(i - 1, acc + i) }`, with the accumulator
/// inside a data value so that the loop carries data across the jump, and a `Match` and
/// `Let` between the function body and the tail call.
fn sum_loop(n: i64) -> Program {
    let mut pb = ProgramBuilder::new();
    let acc = pb.data("Acc", &[("A", &[Ty::I64, Ty::Unit, Ty::I64])]);
    let sum = pb.declare("sum", &[Ty::I64, Ty::Data(acc)], Ty::I64);
    pb.define(sum, |fb, p| {
        let (i, a) = (p[0].clone(), p[1].clone());
        fb.match_(a, acc, Ty::I64, |fb, _, f| {
            let (total, steps) = (f[0].clone(), f[2].clone());
            if_(
                eq(i.clone(), int(0)),
                add(total.clone(), mul(steps.clone(), int(0))),
                fb.let_(Ty::I64, sub(i.clone(), int(1)), |_, next| {
                    call(sum, vec![next, ctor(acc, 0, vec![add(total, i.clone()), Expr::Unit, add(steps, int(1))])])
                }),
                Ty::I64,
            )
        })
    });
    let m = pb.func("main", &[], Ty::I64, |_, _| call(sum, vec![int(n), ctor(acc, 0, vec![int(0), Expr::Unit, int(0)])]));
    pb.finish(m)
}

#[test]
fn self_tail_call_loop_small_on_all_three() {
    expect("sum 100000", sum_loop(100_000), &[], 100_000 * 100_001 / 2);
}

#[test]
fn self_tail_call_loop_50_million_native() {
    in_both_modes(|| {
        let n: i64 = 50_000_000;
        let want = n * (n + 1) / 2;
        let p = print_result(sum_loop(n));

        let wasm = emit_wasm(&p).unwrap();
        let start = std::time::Instant::now();
        let out = run_wasm_batch(&[wasm]).remove(0);
        eprintln!("50M-iteration loop under Node (incl. startup): {:?}", start.elapsed());
        assert_eq!(out, Ok(Outcome::returned(&[want], want)));

        let elf = emit_executable(&p).unwrap();
        let start = std::time::Instant::now();
        let (output, status) = run_elf(&elf).unwrap();
        eprintln!("50M-iteration loop as ELF: {:?}", start.elapsed());
        assert_eq!(output, lines(&[want]));
        assert_eq!(status, (want & 0xFF) as i32);
    });
}

#[test]
fn many_parameters_and_data_parameters() {
    let mut pb = ProgramBuilder::new();
    let pair = pb.data("Pair", &[("P", &[Ty::I64, Ty::I64])]);
    let either = pb.data("Either", &[("L", &[Ty::I64]), ("R", &[Ty::Data(pair), Ty::Bool])]);
    let params = [Ty::I64, Ty::Data(pair), Ty::I64, Ty::Bool, Ty::I64, Ty::Unit, Ty::Data(either), Ty::I64, Ty::I64, Ty::I64];
    // weigh(a, p, b, flag, c, u, e, d, x, y) = a + 2b + 3c + 4d + 5x + 6y + 7p.0 + 8p.1 + flag*1000 + e-part
    let weigh = pb.func("weigh", &params, Ty::I64, |fb, p| {
        let pp = fb.match_(p[1].clone(), pair, Ty::I64, |_, _, f| add(mul(f[0].clone(), int(7)), mul(f[1].clone(), int(8))));
        let ep = fb.match_(p[6].clone(), either, Ty::I64, |fb, c, f| {
            if c == 0 {
                mul(f[0].clone(), int(-1))
            } else {
                let fl = f[1].clone();
                fb.match_(f[0].clone(), pair, Ty::I64, |_, _, g| if_(fl.clone(), sub(g[0].clone(), g[1].clone()), int(0), Ty::I64))
            }
        });
        let ints = [(0, 1), (2, 2), (4, 3), (7, 4), (8, 5), (9, 6)];
        let mut e = add(pp, ep);
        for (i, w) in ints {
            e = add(e, mul(p[i].clone(), int(w)));
        }
        add(e, if_(p[3].clone(), int(1000), int(0), Ty::I64))
    });
    // rotate(n, a..i): a self tail call with 9 parameters that rotates them n times.
    let nine = [Ty::I64; 9];
    let mut rot_params = vec![Ty::I64];
    rot_params.extend(nine);
    let rotate = pb.declare("rotate", &rot_params, Ty::I64);
    pb.define(rotate, |_, p| {
        let mut done = int(0);
        for x in &p[1..] {
            done = add(mul(done, int(10)), x.clone());
        }
        let mut args = vec![sub(p[0].clone(), int(1))];
        args.extend(p[2..].iter().cloned());
        args.push(p[1].clone());
        if_(eq(p[0].clone(), int(0)), done, call(rotate, args), Ty::I64)
    });
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let w1 = call(
            weigh,
            vec![
                int(1),
                ctor(pair, 0, vec![int(10), int(20)]),
                int(2),
                boolean(true),
                int(3),
                Expr::Unit,
                ctor(either, 1, vec![ctor(pair, 0, vec![int(50), int(8)]), boolean(true)]),
                int(4),
                int(5),
                int(6),
            ],
        );
        let w2 = call(
            weigh,
            vec![
                int(-1),
                ctor(pair, 0, vec![int(0), int(1)]),
                int(0),
                boolean(false),
                int(0),
                Expr::Unit,
                ctor(either, 0, vec![int(9)]),
                int(0),
                int(0),
                int(MAX),
            ],
        );
        let r = call(rotate, (0..10).map(|i| int(if i == 0 { 3 } else { i })).collect());
        let rest = fb.seq(print(w2), r);
        fb.seq(print(w1), rest)
    });
    let w1 = 1 + 4 + 9 + 16 + 25 + 36 + 70 + 160 + 1000 + 42;
    let w2 = (-1i64).wrapping_add(8).wrapping_add(-9).wrapping_add(MAX.wrapping_mul(6));
    expect("params", pb.finish(m), &[w1, w2], 456_789_123);
}

/// Functions that return one of their parameters in some cases, all cases or none, directly or
/// through a call of themselves: all ways to have three of these in one function.
#[test]
fn results_that_are_sometimes_an_argument() {
    type Case = fn(FuncId, &[Expr]) -> Expr;
    const CASES: [Case; 6] = [
        |_, p| p[1].clone(),
        |_, p| p[2].clone(),
        |_, _| int(7),
        |_, p| add(p[1].clone(), int(1)),
        |f, p| call(f, vec![int(0), p[1].clone(), p[2].clone()]),
        |f, p| call(f, vec![int(0), p[2].clone(), p[1].clone()]),
    ];
    let mut programs = Vec::new();
    // The first may not call: it is what the calls lead to.
    for (number, first) in CASES[..4].iter().enumerate() {
        let mut pb = ProgramBuilder::new();
        let mut shown = Vec::new();
        for (second, third) in (0..36).map(|k| (k / 6, k % 6)) {
            let f = pb.declare("f", &[Ty::I64; 3], Ty::I64);
            pb.define(f, |fb, p| {
                let n = || p[0].clone();
                // Not at the end, so that this stays a function that calls itself.
                let again = call(f, vec![sub(n(), int(3)), p[1].clone(), p[2].clone()]);
                let again = fb.let_(Ty::I64, again, |fb, r| fb.seq(print(n()), r));
                let more = if_(eq(n(), int(2)), CASES[third](f, p), again, Ty::I64);
                let more = if_(eq(n(), int(1)), CASES[second](f, p), more, Ty::I64);
                if_(eq(n(), int(0)), first(f, p), more, Ty::I64)
            });
            shown.extend(
                (0..6).map(|n| print(call(f, vec![add(sub(mem_size(), mem_size()), int(n)), mem_size(), sub(mem_size(), int(5 + n))]))),
            );
        }
        let main = pb.func("main", &[], Ty::I64, |fb, _| shown.into_iter().rev().fold(int(0), |rest, s| fb.seq(s, rest)));
        programs.push((format!("the first case is {number}"), pb.finish(main)));
    }
    check_all(&programs);
}

#[test]
fn unit_and_bool_values_cross_calls() {
    let mut pb = ProgramBuilder::new();
    let say = pb.func("say", &[Ty::I64, Ty::Unit], Ty::Unit, |_, p| print(p[0].clone()));
    let not = pb.func("not", &[Ty::Bool], Ty::Bool, |_, p| if_(p[0].clone(), boolean(false), boolean(true), Ty::Bool));
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let u = call(say, vec![int(42), Expr::Unit]);
        fb.let_(Ty::Unit, u, |fb, u| {
            let again = call(say, vec![int(-42), u]);
            fb.seq(again, if_(call(not, vec![call(not, vec![boolean(true)])]), int(9), int(8), Ty::I64))
        })
    });
    expect("unit/bool", pb.finish(m), &[42, -42], 9);
}

#[test]
fn emitted_files_have_the_expected_shape() {
    in_both_modes(|| {
        let p = fib_program(10);
        let wasm = emit_wasm(&p).unwrap();
        assert_eq!(&wasm[..8], b"\0asm\x01\0\0\0");
        let options = Options { optimize: optimize(), ..Options::default() };
        for (target, machine) in [(Target::X86_64Linux, "X86-64"), (Target::Arm64Linux, "AArch64")] {
            let elf = vow_backend::emit_native(&p, &options, target).unwrap();
            assert_eq!(&elf[..4], b"\x7fELF");
            // FreeBSD's own `readelf` uses other words.
            if which("readelf") && !cfg!(target_os = "freebsd") {
                readelf(&elf, machine);
            }
        }
        let macos = vow_backend::emit_native(&p, &options, Target::Arm64Macos).unwrap();
        assert_eq!(&macos[..4], [0xCF, 0xFA, 0xED, 0xFE]); // see `arm64.rs`
    });
}

fn readelf(elf: &[u8], machine: &str) {
    let path = scratch_path("readelf", "elf");
    std::fs::write(&path, elf).unwrap();
    for flag in ["-h", "-l"] {
        let out = std::process::Command::new("readelf").arg("-W").arg(flag).arg(&path).output().unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success() && err.trim().is_empty(), "readelf {}: {}", flag, err);
        if flag == "-h" {
            assert!(text.contains("EXEC (Executable file)") && text.contains(machine), "{}", text);
        } else {
            assert!(text.contains("LOAD") && text.contains("GNU_STACK"), "{}", text);
            assert!(!text.contains("INTERP") && !text.contains("DYNAMIC"), "{}", text);
        }
    }
    let _ = std::fs::remove_file(path);
}

fn which(cmd: &str) -> bool {
    std::process::Command::new("sh").arg("-c").arg(format!("command -v {}", cmd)).output().map(|o| o.status.success()).unwrap_or(false)
}
