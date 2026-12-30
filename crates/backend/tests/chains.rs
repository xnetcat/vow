//! The smallest and the largest number in a loop where one of them is the result of the turn before (`chain.rs`): random choices and sums of
//! numbers of which many are at the ends of what 64 bits hold, so that sums wrap around or end the program.

mod common;
use common::*;

const A: i64 = 4096;
/// How many numbers are in memory.
const N: i64 = 64;
/// What sums that end the program say.
const TEXTS: [i64; 2] = [8192, 8256];

fn texts() -> [(i64, Vec<u8>); 2] {
    [0, 1].map(|k| message(TEXTS[k], &format!("{STOPPED}sum {k}\n")))
}

/// `a + k`, which ends the program with a text if it does not fit.
fn checked(a: Expr, k: i64, text: usize) -> Expr {
    prim(PrimOp::AddOrStop, vec![a, int(k), int(TEXTS[text])])
}

fn two(op: PrimOp, a: Expr, b: Expr) -> Expr {
    prim(op, vec![a, b])
}

/// Near an end or 0, or anything.
fn number(rng: &mut Rng) -> i64 {
    let near = rng.below(5) as i64;
    match rng.below(8) {
        0 | 1 => i64::MAX - near,
        2 | 3 => i64::MIN + near,
        4 => rng.next() as i64,
        _ => near - 2,
    }
}

/// The smaller or the larger one, written in one of the ways there are.
fn choice(rng: &mut Rng, more: bool, a: Expr, b: Expr) -> Expr {
    let (a, b) = if rng.chance(50) { (a, b) } else { (b, a) };
    let op = if rng.chance(50) { PrimOp::Lt } else { PrimOp::Le };
    let cond = two(op, a.clone(), b.clone());
    if more {
        if_(cond, b, a, Ty::I64)
    } else {
        if_(cond, a, b, Ty::I64)
    }
}

fn program(seed: u64) -> Program {
    let mut rng = Rng(seed);
    let mut pb = ProgramBuilder::new();
    let chains = 1 + rng.below(3);
    let turn = pb.declare("turn", &vec![Ty::I64; 2 + chains], Ty::I64);
    let data: Vec<u8> = {
        // Sometimes all of them are small, and only the start is not.
        let small = rng.chance(30);
        (0..N).flat_map(|_| if small { rng.below(100) as i64 } else { number(&mut rng) }.to_le_bytes()).collect()
    };
    let starts: Vec<i64> = (0..chains).map(|_| number(&mut rng)).collect();
    pb.define(turn, |fb, p| {
        let i = p[0].clone();
        let mut steps: Vec<(LocalId, Expr)> = Vec::new();
        let mut bind = |fb: &mut Fb, ty: Ty, x: Expr| {
            let l = fb.fresh(ty);
            steps.push((l, x));
            Expr::Local(l)
        };
        let mut next = vec![add(i.clone(), int(1))];
        let mut sum = p[1].clone();
        let mut news = Vec::new();
        for c in 0..chains {
            let at = |k: i64| load64(add(int(A), mul(two(PrimOp::And, add(i.clone(), int(k)), int(N - 1)), int(8))));
            let mut old = p[2 + c].clone();
            let more = rng.chance(50);
            for _ in 0..1 + rng.below(3) {
                // Mostly what the pass looks for, and sometimes nearly that.
                let b = match rng.below(8) {
                    0 => old.clone(),
                    1 => int(number(&mut rng)),
                    _ => at(rng.below(4) as i64),
                };
                let b = bind(fb, Ty::I64, b);
                let inner = choice(&mut rng, more, b, old.clone());
                let mut x = bind(fb, Ty::I64, inner);
                if rng.chance(75) {
                    let k = [1, 1, -1, 3, -3, 1 << 20, 1 << 40, i64::MIN][rng.below(8)];
                    let made = add(x.clone(), int(k));
                    if rng.chance(25) {
                        // The same sum twice, once with a test, and between them what may not change places with the test.
                        let test = checked(x.clone(), k, 0);
                        let (first, second) = if rng.chance(75) { (made, test) } else { (test, made) };
                        x = bind(fb, Ty::I64, first);
                        for _ in 0..1 + rng.below(2) {
                            if rng.chance(50) {
                                let shown = print(add(i.clone(), int(c as i64)));
                                bind(fb, Ty::Unit, shown);
                            } else {
                                let other = [i.clone(), p[1].clone(), p[2 + rng.below(chains)].clone()][rng.below(3)].clone();
                                bind(fb, Ty::I64, checked(other, 3, 1));
                            }
                        }
                        let second = bind(fb, Ty::I64, second);
                        x = if rng.chance(50) { x } else { second };
                    } else {
                        x = bind(fb, Ty::I64, made);
                    }
                }
                let a = match rng.below(8) {
                    0 => p[2 + rng.below(chains)].clone(),
                    1 => add(at(5), i.clone()),
                    _ => at(rng.below(4) as i64),
                };
                let more = if rng.chance(90) { more } else { !more };
                if rng.chance(15) {
                    sum = add(sum, x.clone());
                }
                let a = bind(fb, Ty::I64, a);
                let outer = choice(&mut rng, more, a, x);
                old = bind(fb, Ty::I64, outer);
            }
            sum = add(mul(sum, int(31)), old.clone());
            news.push(old);
        }
        let sum = bind(fb, Ty::I64, sum);
        // A chain may go on in the place of another one.
        if rng.chance(20) {
            news.reverse();
        }
        next.push(sum.clone());
        next.extend(news);
        let end = if_(two(PrimOp::Lt, i, int(100)), call(turn, next), sum, Ty::I64);
        steps.into_iter().rev().fold(end, |body, (local, val)| Expr::Let { local, val: Box::new(val), body: Box::new(body) })
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut args = vec![int(0), int(7)];
        args.extend(starts.iter().map(|x| int(*x)));
        let sum = print(call(turn, args));
        fb.seq(sum, int(0))
    });
    let mut p = pb.finish(main);
    p.data = vec![(A, data)];
    p.data.extend(texts());
    p
}

/// `m = min(MAX - 2 + i, old); y = m + 1; BETWEEN; test that m + 1 fits; old = min(MAX, y)` for `i` from 0. In the second turn `m + 1` is the largest
/// number, and in the third it does not fit.
fn late(ty: Ty, between: fn(&Expr) -> Expr) -> Program {
    let mut pb = ProgramBuilder::new();
    let turn = pb.declare("turn", &[Ty::I64; 2], Ty::I64);
    let min = |a: Expr, b: Expr| if_(two(PrimOp::Lt, a.clone(), b.clone()), a, b, Ty::I64);
    pb.define(turn, |fb, p| {
        let (i, old) = (p[0].clone(), p[1].clone());
        // From memory, so that nobody knows what fits.
        let numbers = [0, 1].map(|k| load64(add(int(A + 64 * k), mul(i.clone(), int(8)))));
        let [first, last] = numbers;
        let next = fb.let_(Ty::I64, first, |fb, first| {
            fb.let_(Ty::I64, last, |fb, last| {
                fb.let_(Ty::I64, min(first, old.clone()), |fb, m| {
                    fb.let_(Ty::I64, add(m.clone(), int(1)), |fb, y| {
                        let again = call(turn, vec![add(i.clone(), int(1)), min(last, y)]);
                        let test = fb.let_(Ty::I64, checked(m, 1, 0), |_, _| again);
                        fb.let_(ty, between(&i), |_, _| test)
                    })
                })
            })
        });
        if_(lt(i, int(5)), next, old, Ty::I64)
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let r = print(call(turn, vec![int(0), int(i64::MAX)]));
        fb.seq(r, int(0))
    });
    let mut p = pb.finish(main);
    let numbers = (0..8).map(|i| i64::MAX - 2 + i64::min(i, 2)).chain([i64::MAX; 8]);
    p.data = vec![(A, numbers.flat_map(i64::to_le_bytes).collect())];
    p.data.extend(texts());
    p
}

/// A sum that stands in front of its test: what is between the two comes before the program ends. `check` compares the text at the end, too.
#[test]
fn what_stands_in_front_of_a_test_stays_there() {
    let seen = |name: &str, p: Program| String::from_utf8(check(name, p).output).expect("text");
    assert_eq!(seen("output in front of a test", late(Ty::Unit, |i| print(i.clone()))), "0\n1\n2\n");
    // This one does not fit in the third turn, either.
    let other = late(Ty::I64, |i| checked(add(i.clone(), int(i64::MAX - 4)), 3, 1));
    assert_eq!(seen("a test in front of a test", other), "");
}

/// A quarter of them also with sums that end the program (`check_all`), at which it must not go by.
#[test]
fn chains_in_random_loops() {
    let wanted = if std::env::var_os("VOW_SEEDS").is_some() { seeds() } else { 0..300 };
    let programs: Vec<(String, Program)> = wanted.map(|s| (format!("chain {s}"), program(s))).collect();
    check_all(&programs);
}
