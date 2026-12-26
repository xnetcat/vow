//! Functions of a WebAssembly module that are the same are one (`same.rs`).

mod common;
use common::*;

fn modules(p: &Program) -> Vec<Vec<u8>> {
    let options = |small, stoppable| Options { small, stoppable, ..Options::default() };
    let all = [options(false, false), options(true, false), options(false, true), options(true, true)];
    all.iter().map(|o| vow_backend::optimized_wasm_with(p, o).expect("a module")).collect()
}

fn runs(p: &Program, want: &Outcome) {
    for run in run_wasm_batch(&modules(p)) {
        assert_eq!(run.as_ref(), Ok(want));
    }
}

/// Too large to be put into its callers: prints `n`, a sum, and whether `x` is less than `limit`.
fn body(fb: &mut Fb, x: &Expr, limit: i64) -> Expr {
    let mut e = print(if_(lt(x.clone(), int(limit)), int(1), int(0), Ty::I64));
    for k in 0..40 {
        e = fb.seq(print(add(prim(PrimOp::Xor, vec![x.clone(), int(k)]), int(k * k))), e);
    }
    e
}

fn printed(x: i64, limit: i64) -> Vec<i64> {
    let mut out: Vec<i64> = (0..40).rev().map(|k| (x ^ k).wrapping_add(k * k)).collect();
    out.push(i64::from(x < limit));
    out
}

/// What the callers of one function are known to pass does not hold for those of the other.
#[test]
fn callers_that_pass_other_numbers() {
    let program = |limits: [i64; 2]| {
        let mut pb = ProgramBuilder::new();
        let [a, b] = [0, 1].map(|i| pb.func(["a", "b"][i], &[Ty::I64], Ty::Unit, |fb, p| body(fb, &p[0], limits[i])));
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            [(a, 3), (b, 5000), (a, 7), (b, 100)].iter().rev().fold(int(0), |rest, (f, x)| fb.seq(call(*f, vec![int(*x)]), rest))
        });
        pb.finish(main)
    };
    let p = program([100, 100]);
    let want: Vec<i64> = [3, 5000, 7, 100].iter().flat_map(|x| printed(*x, 100)).collect();
    runs(&p, &Outcome::returned(&want, 0));
    // They are one: with another number in one of them the module is larger by about the size of it.
    for (same, other) in modules(&p).iter().zip(modules(&program([100, 99]))) {
        assert!(same.len() + 200 < other.len(), "{} and {} bytes", same.len(), other.len());
    }
}

/// Three that differ only in what they return: the first one does not hide that the others are equal.
#[test]
fn one_that_is_alike_and_not_equal() {
    let program = |ends: [i64; 3]| {
        let mut pb = ProgramBuilder::new();
        let made = [0, 1, 2].map(|i| {
            pb.func(["a", "b", "c"][i], &[Ty::I64], Ty::I64, |fb, p| {
                let e = body(fb, &p[0], 100);
                fb.seq(e, int(ends[i]))
            })
        });
        let main = pb.func("main", &[], Ty::I64, |_, _| {
            made.iter().flat_map(|f| [call(*f, vec![int(3)]), call(*f, vec![int(200)])]).reduce(add).unwrap()
        });
        pb.finish(main)
    };
    let p = program([0, 1, 1]);
    let want: Vec<i64> = [3, 200, 3, 200, 3, 200].iter().flat_map(|x| printed(*x, 100)).collect();
    runs(&p, &Outcome::returned(&want, 4));
    for (same, other) in modules(&p).iter().zip(modules(&program([0, 1, 2]))) {
        assert!(same.len() + 200 < other.len(), "{} and {} bytes", same.len(), other.len());
    }
}

/// None returns, so nothing in them tells that their callers expect different types.
#[test]
fn functions_that_do_not_return() {
    // They end the program, or go on for ever.
    for ends in [true, false] {
        let mut pb = ProgramBuilder::new();
        let mut never = |name: &str, ret: Ty, result: Expr| {
            let f = pb.declare(name, &[Ty::I64], ret);
            pb.define(f, |fb, p| {
                let e = body(fb, &p[0], 100);
                let end = if ends { fb.seq(abort(int(9)), result) } else { call(f, vec![add(p[0].clone(), int(1))]) };
                fb.seq(e, end)
            });
            f
        };
        let word = never("word", Ty::I64, int(0));
        let number = never("number", Ty::F64, float(0.0));
        let unit = never("unit", Ty::Unit, Expr::Unit);
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            fb.let_(Ty::I64, load64(int(4096)), |fb, x| {
                let more = |n: i64, e: Expr, rest: Expr| if_(eq(x.clone(), int(n)), e, rest, Ty::I64);
                let unit = fb.seq(call(unit, vec![int(4)]), int(2));
                let last = if ends { call(word, vec![int(2)]) } else { more(3, call(word, vec![int(2)]), int(5)) };
                more(1, bits(call(number, vec![int(1)])), more(2, unit, last))
            })
        });
        let want =
            if ends { Outcome { exit: Exit::Abort(9), ..Outcome::returned(&printed(2, 100), 0) } } else { Outcome::returned(&[], 5) };
        runs(&pb.finish(main), &want);
    }
}

/// Functions that call themselves are the same if the rest is, and the calls among equal functions lead to the one that is left.
#[test]
fn functions_that_call_themselves() {
    let mut pb = ProgramBuilder::new();
    let mut fib = |name: &str| {
        let f = pb.declare(name, &[Ty::I64], Ty::I64);
        pb.define(f, |fb, p| {
            let n = p[0].clone();
            let again = add(call(f, vec![sub(n.clone(), int(1))]), call(f, vec![sub(n.clone(), int(2))]));
            let long = body(fb, &n, 3);
            let some = fb.seq(long, n.clone());
            if_(lt(n, int(2)), some, again, Ty::I64)
        });
        let g = pb.func(&format!("{name} twice"), &[Ty::I64], Ty::I64, |_, p| add(call(f, vec![p[0].clone()]), call(f, vec![int(2)])));
        (f, g)
    };
    let ((a, twice_a), (b, twice_b)) = (fib("a"), fib("b"));
    let main = pb.func("main", &[], Ty::I64, |_, _| {
        let calls = [call(a, vec![int(4)]), call(twice_b, vec![int(5)]), call(twice_a, vec![int(3)]), call(b, vec![int(6)])];
        calls.into_iter().reduce(add).unwrap()
    });
    let p = pb.finish(main);
    let want = check("functions that call themselves", p.clone());
    assert_eq!(want.value(), 3 + (5 + 1) + (2 + 1) + 8);
    runs(&p, &want);
}
