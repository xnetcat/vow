//! The numbers for which the solver says no before it looks for a proof: with them every hypothesis holds and the goal does not, as another
//! program computes it.

mod common;

use common::shapes::Shapes;
use common::*;
use vow_arith::example;

/// The numbers as the other program takes them.
fn env((atoms, flags, others): (Vec<i64>, Vec<i64>, i64)) -> Vec<i64> {
    assert!(flags.iter().all(|f| [0, 1].contains(f)), "{flags:?}");
    let mut env = vec![others; FLAGS + MAX_FLAGS];
    env[..atoms.len()].copy_from_slice(&atoms);
    env[FLAGS..FLAGS + flags.len()].copy_from_slice(&flags);
    env
}

#[test]
fn the_numbers_are_an_example() {
    let (mut shapes, mut other) = (Shapes::new(64, 21), Gen::new(64, 22));
    let mut found = 0;
    for i in 0..40_000 {
        let (hyps, goal) = if i % 2 == 0 {
            other.problem()
        } else {
            let p = shapes.problem();
            (p.hyps, p.goal)
        };
        for goal in [not(goal.clone()), goal] {
            let Some(numbers) = example(&hyps, &goal) else { continue };
            let env = env(numbers);
            let shown = || format!("{:?} => {} with {env:?}", hyps.iter().map(show).collect::<Vec<_>>(), show(&goal));
            assert!(hyps.iter().all(|h| holds(h, 64, &env)) && !holds(&goal, 64, &env), "{}", shown());
            found += 1;
        }
    }
    assert!(found > 20_000, "{found}");
}

#[test]
fn the_ends_of_the_numbers() {
    let (min, max) = (i64::MIN, i64::MAX);
    let fits = |op, x, y| fact(Rel::Fits(op), x, y);
    let some: Vec<(Vec<Fact>, Fact)> = vec![
        // The greatest number is below no other one, and the least above none.
        (vec![le(c(max), a(0))], lt(a(0), c(max))),
        (vec![le(a(0), c(min))], lt(c(min), a(0))),
        (vec![], lt(a(0), add(a(0), c(max)))),
        (vec![], fits(Exact::Add, a(0), a(1))),
        (vec![], fits(Exact::Sub, a(0), a(1))),
        (vec![], fits(Exact::Mul, a(0), a(1))),
        (vec![lt(a(0), c(0))], fits(Exact::Sub, c(0), a(0))),
        // Numbers of places are taken modulo 64, and dividing the least number by -1 gives itself.
        (vec![], eq(shl(c(1), c(64)), c(0))),
        (vec![], lt(c(0), div(c(min), c(-1)))),
        (vec![], eq(flag(0), c(0))),
        (vec![eq(ite(lt(a(0), a(1)), a(2), c(0)), c(7))], lt(a(1), a(0))),
    ];
    let mut found = 0;
    for (hyps, goal) in &some {
        if let Some(numbers) = example(hyps, goal) {
            let env = env(numbers);
            assert!(hyps.iter().all(|h| holds(h, 64, &env)) && !holds(goal, 64, &env), "{} with {env:?}", show(goal));
            found += 1;
        }
    }
    assert!(found >= 9, "{found}");
    // Nothing is said of a division by 0, whatever its number would be: no program does it.
    for goal in [eq(div(a(0), c(0)), c(5)), eq(rem(c(3), c(0)), c(5))] {
        assert_eq!(example(&[], &goal), None);
        assert_eq!(example(&[goal], &lt(a(1), a(2))), None);
    }
    // Nor of a goal that holds, or of facts that never hold together.
    assert_eq!(example(&[lt(a(0), a(1))], &lt(a(0), a(1))), None);
    assert_eq!(example(&[lt(a(0), a(1)), lt(a(1), a(0))], &lt(a(2), a(3))), None);
}
