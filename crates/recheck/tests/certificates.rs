//! The reader of certificates against the solver that writes them.

#[path = "../../arith/tests/common/mod.rs"]
mod common;

use common::shapes::{map_fact, Shapes};
use common::{text, valid, Gen, Rng};
use vow_arith::{Exact, Expr, Fact as Asked};
use vow_recheck::certificate::proves;
use vow_recheck::numbers::{Fact, Number, Op, Rel};

/// A term of the solver as the second checker has it.
fn number(e: &Expr) -> Number {
    let two = |op: Op, a: &Expr, b: &Expr| Number::Op(op, Box::new(number(a)), Box::new(number(b)));
    match e {
        Expr::Const(c) => Number::Const(*c),
        Expr::Atom(a) => Number::Unknown(*a),
        Expr::Flag(a) => Number::Flag(*a),
        Expr::Add(a, b) => two(Op::Add, a, b),
        Expr::Sub(a, b) => two(Op::Sub, a, b),
        Expr::Mul(a, b) => two(Op::Mul, a, b),
        Expr::Div(a, b) => two(Op::Div, a, b),
        Expr::Rem(a, b) => two(Op::Rem, a, b),
        Expr::And(a, b) => two(Op::And, a, b),
        Expr::Or(a, b) => two(Op::Or, a, b),
        Expr::Xor(a, b) => two(Op::Xor, a, b),
        Expr::Shl(a, b) => two(Op::Shl, a, b),
        Expr::ShrU(a, b) => two(Op::ShrU, a, b),
        Expr::ShrS(a, b) => two(Op::ShrS, a, b),
        Expr::If(c, a, b) => Number::If(Box::new(fact(c)), Box::new(number(a)), Box::new(number(b))),
    }
}

fn fact(f: &Asked) -> Fact {
    let rel = match f.rel {
        vow_arith::Rel::Eq => Rel::Eq,
        vow_arith::Rel::Lt => Rel::Lt,
        vow_arith::Rel::Le => Rel::Le,
        vow_arith::Rel::Fits(Exact::Add) => Rel::Fits(Op::Add),
        vow_arith::Rel::Fits(Exact::Sub) => Rel::Fits(Op::Sub),
        vow_arith::Rel::Fits(Exact::Mul) => Rel::Fits(Op::Mul),
    };
    Fact { rel, lhs: number(&f.lhs), rhs: number(&f.rhs), holds: f.holds }
}

fn all(fs: &[Asked]) -> Vec<Fact> {
    fs.iter().map(fact).collect()
}

/// Whether the reader follows this certificate for this question.
fn followed(bits: u32, hyps: &[Asked], goal: &Asked, certificate: &[u8]) -> bool {
    proves(bits, &all(hyps), &fact(goal), certificate)
}

/// Every proof that the solver finds has a certificate, and the reader follows it. If not, a program that was accepted would be refused.
fn told(bits: u32, hyps: &[Asked], goal: &Asked) -> Option<Vec<u8>> {
    let proved = vow_arith::prove_width(bits, hyps, goal);
    let certificate = vow_arith::certificate_width(bits, hyps, goal);
    let line = || format!("{bits} bits: {}", text::write(hyps, goal));
    assert_eq!(proved, certificate.is_some(), "{}", line());
    if let Some(c) = &certificate {
        assert!(followed(bits, hyps, goal, c), "{}\n{c:?}", line());
    }
    certificate
}

#[test]
fn every_proof_is_told_and_followed() {
    let mut count = [0; 6];
    for (n, bits) in [3, 4, 5, 8, 32, 64].into_iter().enumerate() {
        for seed in 0..1200 {
            let (hyps, goal) = Gen::new(bits, 0xCE_0000 + seed).problem();
            count[n] += usize::from(told(bits, &hyps, &goal).is_some());
        }
        let mut shapes = Shapes::new(bits, 0xCE + u64::from(bits));
        for _ in 0..150 {
            let p = shapes.problem();
            count[n] += usize::from(told(bits, &p.hyps, &p.goal).is_some());
        }
    }
    assert!(count.iter().all(|n| *n > 300), "{count:?}");
}

/// A question about two unknowns and numbers near the ends of the width, near 0, and powers of two.
fn far(rng: &mut Rng, bits: u32) -> (Vec<Asked>, Asked) {
    let term = |rng: &mut Rng| {
        let near = rng.below(4) as i64;
        let k = common::c(match rng.below(4) {
            0 => common::max_of(bits) - near,
            1 => common::min_of(bits) + near,
            2 => 1 << rng.below(u64::from(bits) - 1),
            _ => near - 2,
        });
        let x = common::a(rng.below(2) as u32);
        match rng.below(8) {
            0 | 1 => x,
            2 => k,
            3 => common::add(x, k),
            4 => common::sub(x, k),
            5 => common::shl(x, k),
            6 => common::mul(x, k),
            _ => common::shr_u(x, k),
        }
    };
    let fact = |rng: &mut Rng| {
        let (l, r) = (term(rng), term(rng));
        match rng.below(5) {
            0 => common::eq(l, r),
            1 | 2 => common::lt(l, r),
            _ => common::le(l, r),
        }
    };
    let hyps = (0..1 + rng.below(3)).map(|_| fact(rng)).collect();
    (hyps, fact(rng))
}

/// There a sum of facts may be too large on the way to what is a small number in the end.
#[test]
fn a_proof_near_the_ends_is_told_and_followed() {
    for bits in [32, 63, 64] {
        let mut rng = Rng::new(5 + u64::from(bits));
        let questions = (0..10_000).map(|_| far(&mut rng, bits));
        let count = questions.filter(|(hyps, goal)| told(bits, hyps, goal).is_some()).count();
        assert!(count > 2_000, "{count}");
    }
}

/// The hardest questions of the library and the examples, and one in a hundred of the others (`questions.txt`).
#[test]
fn the_questions_of_the_library_are_told_and_followed() {
    let mut count = 0;
    for line in include_str!("../../arith/tests/common/goals.txt").lines().chain(include_str!("questions.txt").lines()) {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (hyps, goal) = text::read(line);
        assert!(told(64, &hyps, &goal).is_some(), "{line}");
        count += 1;
    }
    assert!(count > 500, "{count}");
}

/// Changes a certificate in one place or a few.
fn damaged(rng: &mut Rng, mut c: Vec<u8>, other: &[u8]) -> Vec<u8> {
    for _ in 0..1 + rng.below(3) {
        let at = rng.below(c.len() as u64 + 1) as usize;
        let byte = |rng: &mut Rng| if rng.chance(80) { rng.below(40) as u8 } else { rng.below(256) as u8 };
        match rng.below(6) {
            0 | 1 if at < c.len() => c[at] = byte(rng),
            2 if at < c.len() => c[at] = c[at].wrapping_add(if rng.chance(50) { 1 } else { 255 }),
            3 => c.insert(at, byte(rng)),
            4 if at < c.len() => drop(c.remove(at)),
            // The rest of another one.
            _ => {
                c.truncate(at);
                c.extend(&other[rng.below(other.len() as u64) as usize..]);
            }
        }
    }
    c
}

/// Whatever the bytes are: what the reader accepts is true for all numbers of the width.
#[test]
fn a_damaged_certificate_proves_nothing_false() {
    let (mut accepted, mut other, mut rng) = (0, vec![3], Rng::new(99));
    for seed in 0..5000 {
        let bits = 3 + (seed % 2) as u32;
        let (hyps, goal) = Gen::new(bits, 0xDA_0000 + seed).problem();
        let Some(c) = told(bits, &hyps, &goal) else { continue };
        // A question that is nearly this one, and false.
        let mut wrong = hyps.clone();
        let without = (!wrong.is_empty()).then(|| wrong.remove(rng.below(hyps.len() as u64) as usize));
        let wrong = without.filter(|_| !valid(bits, &wrong, &goal)).map(|_| wrong);
        for _ in 0..40 {
            let d = damaged(&mut rng, c.clone(), &other);
            // The question itself holds: this only shows that not everything is refused.
            accepted += usize::from(d != c && followed(bits, &hyps, &goal, &d));
            if let Some(wrong) = &wrong {
                assert!(!followed(bits, wrong, &goal, &d), "{bits} bits: {}\n{d:?}", text::write(wrong, &goal));
            }
        }
        other = c;
    }
    assert!(accepted > 400, "{accepted}");
}

/// What a solver would say that proves too much: the certificate for a question, given for another one. Another width, one fact less, a
/// fact or the goal the other way round, another number, another unknown.
#[test]
fn a_certificate_for_another_question_proves_nothing_false() {
    let (mut refused, mut accepted) = (0, 0);
    for seed in 0..3000 {
        let bits = 3 + (seed % 2) as u32;
        let mut g = Gen::new(bits, 0xBE_0000 + seed);
        let (hyps, goal) = g.problem();
        let Some(c) = told(bits, &hyps, &goal) else { continue };
        for _ in 0..12 {
            let (mut hyps, mut goal, mut width) = (hyps.clone(), goal.clone(), bits);
            let n = g.rng.below(hyps.len() as u64 + 1) as usize;
            let k = g.rng.below(7) as i64 - 3;
            let mut other = |e: &Expr| match e {
                Expr::Const(_) => Expr::Const(k),
                Expr::Atom(a) if k == *a as i64 => Expr::Atom(0),
                e => e.clone(),
            };
            let f = hyps.get_mut(n).unwrap_or(&mut goal);
            match g.rng.below(5) {
                0 => f.holds = !f.holds,
                1 => *f = map_fact(f, &mut other),
                2 => f.rel = if f.rel == vow_arith::Rel::Le { vow_arith::Rel::Lt } else { vow_arith::Rel::Le },
                3 if n < hyps.len() => drop(hyps.remove(n)),
                _ => width = 7 - bits,
            }
            let holds = valid(width, &hyps, &goal);
            let yes = followed(width, &hyps, &goal, &c);
            assert!(holds || !yes, "{width} bits: {}\n{c:?}", text::write(&hyps, &goal));
            refused += usize::from(!holds);
            accepted += usize::from(yes);
        }
    }
    assert!(refused > 3000 && accepted > 1000, "{refused} {accepted}");
}

/// Lies of a solver, step by step. The numbers of the steps are those of `certificate/rules.rs`.
#[test]
fn a_lie_is_refused() {
    use common::{a, add, c, eq, le, lt, not};
    const STEPS: u8 = 3;
    let [given, at_most, refute, close, range, wrap] = [0, 1, 9, 10, 11, 12];
    // x <= 5, so x <= 6: the goal is false, 7 - x <= 0; the fact, x - 5 <= 0; their sum, 2 <= 0.
    let (hyps, goal) = (vec![le(a(0), c(5))], le(a(0), c(6)));
    let sum = |m: u8, n: u8, less: u8, by: u8| vec![STEPS, given, 0, given, 1, at_most, 2, 2, m, 1, n, less, by];
    assert!(followed(64, &hyps, &goal, &sum(2, 2, 0, 1)));
    assert!(followed(64, &hyps, &goal, &sum(4, 4, 3, 1)));
    // Another factor for one of them, one below 0, and 0.
    for (m, n) in [(4, 2), (2, 4), (1, 1), (3, 3), (0, 0), (0, 2), (2, 0)] {
        assert!(!followed(64, &hyps, &goal, &sum(m, n, 0, 1)), "{m} {n}");
    }
    // Made larger than it is, and divided by nothing.
    assert!(!followed(64, &hyps, &goal, &sum(2, 2, 2, 1)));
    assert!(!followed(64, &hyps, &goal, &sum(2, 2, 0, 0)));
    // The same steps for x <= 7, and for a fact that is not there.
    assert!(!followed(64, &[le(a(0), c(7))], &goal, &sum(2, 2, 0, 1)));
    assert!(!followed(64, &[], &goal, &sum(2, 2, 0, 1)));
    // More behind the end, and an end too soon.
    assert!(!followed(64, &hyps, &goal, &[sum(2, 2, 0, 1), vec![0]].concat()));
    for n in 0..13 {
        assert!(!followed(64, &hyps, &goal, &sum(2, 2, 0, 1)[..n]), "{n}");
    }
    // Overflow: x < x + 1 for all but the greatest number.
    let next = lt(a(0), add(a(0), c(1)));
    assert!(vow_arith::certificate_width(64, &[], &next).is_none());
    // w = wrap(x + 1), 2^64 divides w - x - 1, and w - x <= 0 as the goal is false. That w - x - 1 is 0 needs a bound that is not there.
    let start = vec![STEPS, given, 0, wrap, 1, range, 0, range, 1];
    let below = |c: &[u8]| followed(64, &[], &next, &[&start[..], c].concat());
    for (high, low) in [(1, 2), (2, 1), (3, 4), (4, 3), (6, 6), (1, 1)] {
        assert!(!below(&[close, 5, high, low]), "{high} {low}");
    }
    // x != 3, so x < 3: when it is not, x <= 2 or 4 <= x, and only the first is refuted.
    let (hyps, goal) = (vec![not(eq(a(0), c(3)))], lt(a(0), c(3)));
    let first = [refute, 1, 0, at_most, 2, 1, 2, 3, 2, 0, 1];
    let start = [STEPS, given, 0, given, 1];
    let one = [&start[..], &first].concat();
    assert!(!followed(64, &hyps, &goal, &one));
    // The other one is refuted in the same words, or it is said to be the first again.
    assert!(!followed(64, &hyps, &goal, &[&one[..], &first].concat()));
    assert!(!followed(64, &hyps, &goal, &[&one[..], &first[3..]].concat()));
    // With x <= 3 it is a proof.
    let hyps = vec![hyps[0].clone(), le(a(0), c(3))];
    assert!(followed(64, &hyps, &goal, &[&one[..], &[given, 2, at_most, 2, 1, 2, 2, 2, 0, 1]].concat()));
}

/// `a && b && ..` as the language writes it has each `&&` in the condition of the next one. What it says is as long as it is.
#[test]
fn a_long_chain_of_conditions_is_followed() {
    use common::{a, c, eq, ite, le};
    let truth = |f| ite(f, c(1), c(0));
    let mut chain = truth(le(c(0), a(0)));
    for i in 1..60 {
        chain = ite(eq(chain, c(1)), truth(le(c(0), a(i))), c(0));
        let (hyps, goal) = (vec![eq(chain.clone(), c(1))], le(c(0), a(i / 2)));
        let certificate = vow_arith::certificate(&hyps, &goal);
        assert_eq!(certificate.is_some(), vow_arith::prove(&hyps, &goal), "{i}");
        if let Some(certificate) = certificate {
            assert!(proves(64, &all(&hyps), &fact(&goal), &certificate), "{i}");
        }
    }
    // The solver follows such a chain too.
    assert!(vow_arith::prove(&[eq(chain, c(1))], &le(c(0), a(30))));
}
