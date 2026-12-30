//! The smallest and the largest number in a loop where one of them is the result of the turn before (`chain.rs`): random choices and sums of
//! numbers of which many are at the ends of what 64 bits hold, so that sums wrap around or end the program.

mod common;
use common::*;

const A: i64 = 4096;
/// How many numbers are in memory.
const N: i64 = 64;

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
        let mut bind = |fb: &mut Fb, x: Expr| {
            let l = fb.fresh(Ty::I64);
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
                let b = bind(fb, b);
                let inner = choice(&mut rng, more, b, old.clone());
                let mut x = bind(fb, inner);
                if rng.chance(75) {
                    let k = [1, 1, -1, 3, -3, 1 << 20, 1 << 40, i64::MIN][rng.below(8)];
                    x = bind(fb, add(x.clone(), int(k)));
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
                let a = bind(fb, a);
                let outer = choice(&mut rng, more, a, x);
                old = bind(fb, outer);
            }
            sum = add(mul(sum, int(31)), old.clone());
            news.push(old);
        }
        let sum = bind(fb, sum);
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
    p
}

/// A quarter of them also with sums that end the program (`check_all`), at which it must not go by.
#[test]
fn chains_in_random_loops() {
    let wanted = if std::env::var_os("VOW_SEEDS").is_some() { seeds() } else { 0..300 };
    let programs: Vec<(String, Program)> = wanted.map(|s| (format!("chain {s}"), program(s))).collect();
    check_all(&programs);
}
