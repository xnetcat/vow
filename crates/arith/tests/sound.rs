//! Attempts to prove what is false, with problems shaped like those of programs in which some
//! unknowns are replaced by choices, quotients, products, masks and shifts of others, the same
//! one in several places and written in terms of what is equal to it. At narrow widths every
//! answer `true` is checked by brute force; at 64 bits by the values for which the facts were
//! made and by others near them. `VOW_ARITH_SOUND` overrides the number of problems.

mod common;

use common::shapes::*;
use common::*;
use vow_arith::{prove_width, Expr, Fact};

fn count(default: u64) -> u64 {
    std::env::var("VOW_ARITH_SOUND").ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

/// A value computed from the unknowns below `atoms`.
fn computed(rng: &mut Rng, w: u32, atoms: u32, depth: u32) -> Expr {
    let atom = |rng: &mut Rng| a(rng.below(u64::from(atoms)) as u32);
    let small = |rng: &mut Rng| c((rng.below(7) as i64 - 2).min(max_of(w)));
    let part = |rng: &mut Rng| match rng.below(4) {
        0 => small(rng),
        1 if depth > 0 => computed(rng, w, atoms, depth - 1),
        2 => add(atom(rng), small(rng)),
        _ => atom(rng),
    };
    match rng.below(12) {
        // A function defined by a table.
        0..=3 => {
            let x = part(rng);
            let mut out = part(rng);
            for _ in 0..1 + rng.below(4) {
                let (limit, value) = (if rng.chance(70) { small(rng) } else { atom(rng) }, part(rng));
                out = ite(fact(rng.pick(&[Rel::Lt, Rel::Le, Rel::Eq]), x.clone(), limit), value, out);
            }
            out
        }
        4 | 5 => div(part(rng), if rng.chance(60) { c(rng.pick(&[2, 3, -2])) } else { atom(rng) }),
        6 => rem(part(rng), if rng.chance(60) { c(rng.pick(&[2, 3, -2])) } else { atom(rng) }),
        7 | 8 => mul(part(rng), part(rng)),
        9 => and(part(rng), c(rng.pick(&[1, 3, -2]))),
        10 => shl(part(rng), c(1)),
        _ => rng.pick(&[shr_u, shr_s])(part(rng), c(1)),
    }
}

/// "And", "or" and "not" of comparisons like those of `facts`, as a number that is 0 or 1.
fn formula(rng: &mut Rng, facts: &[Fact], depth: u32) -> Expr {
    if depth == 0 || rng.chance(20) {
        let f = rng.pick(facts);
        return truth(if rng.chance(50) { f } else { not(f) });
    }
    let (x, y) = (formula(rng, facts, depth - 1), formula(rng, facts, depth - 1));
    match rng.below(5) {
        0 | 1 => ite(eq(x, c(1)), y, c(0)),
        2 | 3 => ite(eq(x, c(1)), c(1), y),
        _ => ite(eq(x, c(1)), c(0), y),
    }
}

/// `p` over at most `atoms` unknowns, with some of them replaced by computed values.
fn enriched(rng: &mut Rng, w: u32, p: &Problem, atoms: u32) -> (Vec<Fact>, Fact) {
    let values: Vec<Expr> = (0..2).map(|_| computed(rng, w, atoms, 1)).collect();
    // The same value with an unknown in it replaced by another one, which may be equal.
    let (v, by) = (rng.below(u64::from(atoms)) as u32, a(rng.below(u64::from(atoms)) as u32));
    let again: Vec<Expr> = values.iter().map(|e| replace(e, v, &by)).collect();
    fn go(e: &Expr, rng: &mut Rng, atoms: u32, values: &[Expr], again: &[Expr]) -> Expr {
        match e {
            Expr::Atom(_) if rng.chance(22) => {
                let k = rng.below(values.len() as u64) as usize;
                if rng.chance(65) {
                    values[k].clone()
                } else {
                    again[k].clone()
                }
            }
            Expr::Atom(x) => a(x % atoms),
            _ => map(e, &mut |x| go(x, rng, atoms, values, again)),
        }
    }
    let mut hyps: Vec<Fact> = p.hyps.iter().map(|h| map_fact(h, &mut |e| go(e, rng, atoms, &values, &again))).collect();
    if rng.chance(60) {
        hyps.push(eq(a(v), by));
    }
    let goal = map_fact(&p.goal, &mut |e| go(e, rng, atoms, &values, &again));
    // Some facts, and the goal, about whether a result fits.
    let fits = |rng: &mut Rng, f: &mut Fact| {
        if rng.chance(15) {
            f.rel = Rel::Fits(rng.pick(&[Exact::Add, Exact::Sub, Exact::Mul]));
        }
    };
    let mut goal = goal;
    fits(rng, &mut goal);
    hyps.iter_mut().for_each(|h| fits(rng, h));
    // Some of the facts only inside of others.
    for _ in 0..rng.below(4) {
        let mut f = formula(rng, &hyps, 3);
        if rng.chance(80) && eval(&f, w, &p.model) == 0 {
            f = ite(eq(f, c(1)), c(0), c(1));
        }
        let k = rng.below(hyps.len() as u64) as usize;
        hyps[k] = eq(f, c(1));
    }
    (hyps, goal)
}

fn lines(hyps: &[Fact], goal: &Fact) -> String {
    format!("{} |- {}", hyps.iter().map(show).collect::<Vec<_>>().join(", "), show(goal))
}

/// Runs `check` on the numbers below `n` in four threads and adds up what it returns.
fn sum(n: u64, check: impl Fn(u64) -> [u64; 3] + Sync) -> [u64; 3] {
    std::thread::scope(|s| {
        let check = &check;
        let hs: Vec<_> = (0..4u64)
            .map(|t| s.spawn(move || (t..n).step_by(4).map(check).fold([0; 3], |a, b| [a[0] + b[0], a[1] + b[1], a[2] + b[2]])))
            .collect();
        hs.into_iter().map(|h| h.join().expect("a thread panicked")).fold([0; 3], |a, b| [a[0] + b[0], a[1] + b[1], a[2] + b[2]])
    })
}

#[test]
fn proofs_agree_with_brute_force() {
    for w in [2, 3, 4] {
        let n = count(6_000);
        let [valid, proved, _] = sum(n, |i| {
            let seed = (u64::from(w) << 50) ^ i.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let p = Shapes::new(w, seed).problem();
            let mut rng = Rng::new(seed ^ 1);
            let (mut hyps, goal) = enriched(&mut rng, w, &p, 3);
            // Mostly facts that do not contradict each other.
            if rng.chance(80) {
                hyps.retain(|h| holds(h, w, &p.model));
            }
            let false_for = counterexample(w, &hyps, &goal);
            let proved = prove_width(w, &hyps, &goal);
            assert!(!proved || false_for.is_none(), "width {w}, problem {i}: {} for {false_for:?}", lines(&hyps, &goal));
            // Nothing but a contradiction in the facts proves this.
            let absurd = eq(c(0), c(1));
            if prove_width(w, &hyps, &absurd) {
                let holds = counterexample(w, &hyps, &absurd);
                assert!(holds.is_none(), "width {w}, problem {i}: {} for {holds:?}", lines(&hyps, &absurd));
            }
            [u64::from(false_for.is_none()), u64::from(proved), 0]
        });
        println!("width {w}: {n} problems, {valid} valid, {proved} proved");
        assert!(proved * 10 > valid * 9, "width {w}: {proved} of {valid}");
    }
}

#[test]
fn proofs_agree_with_values_of_64_bits() {
    let n = count(8_000);
    let [proved, is_false, tried] = sum(n, |i| {
        let seed = i.wrapping_mul(0xD134_2543_DE82_EF95) ^ 64;
        let p = Shapes::new(64, seed).problem();
        let mut rng = Rng::new(seed ^ 1);
        let (mut hyps, goal) = enriched(&mut rng, 64, &p, 5);
        // Only what holds for the values that were chosen, so that the facts are consistent.
        hyps.retain(|h| holds(h, 64, &p.model));
        assert!(!prove_width(64, &hyps, &eq(c(0), c(1))), "problem {i}: False from {} for {:?}", lines(&hyps, &goal), p.model);
        let is_false = !holds(&goal, 64, &p.model);
        if !prove_width(64, &hyps, &goal) {
            return [0, u64::from(is_false), 0];
        }
        assert!(!is_false, "problem {i}: {} for {:?}", lines(&hyps, &goal), p.model);
        // Values nearby and at the edges.
        let mut tried = 0;
        for _ in 0..200 {
            let mut env = p.model.clone();
            for _ in 0..1 + rng.below(4) {
                let v = rng.below(5) as usize;
                env[v] = match rng.below(6) {
                    0 => i64::MAX - rng.below(4) as i64,
                    1 => i64::MIN + rng.below(4) as i64,
                    2 => rng.next() as i64,
                    3 => env[rng.below(5) as usize],
                    _ => env[v].wrapping_add(rng.below(9) as i64 - 4),
                };
            }
            if hyps.iter().all(|h| holds(h, 64, &env)) {
                tried += 1;
                assert!(holds(&goal, 64, &env), "problem {i}: {} for {env:?}", lines(&hyps, &goal));
            }
        }
        [1, 0, tried]
    });
    println!("{n} problems, {proved} proved, tried with {tried} other values, {is_false} false goals refused");
    assert!(proved * 6 > n && is_false * 20 > n && tried > proved);
}
