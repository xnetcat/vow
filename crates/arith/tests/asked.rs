//! What was asked before changes no answer: questions about the same unknowns, one after the other and again, are answered as
//! by the solver alone. `VOW_ARITH_ASKED` overrides the number of problems.

mod common;

use common::shapes::Shapes;
use common::*;
use vow_arith::{prove, prove_width_counted, prove_within, questions};

#[test]
fn what_was_asked_before_changes_no_answer() {
    let count = std::env::var("VOW_ARITH_ASKED").ok().and_then(|v| v.parse().ok()).unwrap_or(500);
    let (mut proved, mut remembered) = (0, 0);
    let mut shapes = Shapes::new(64, 11);
    let mut other = Gen::new(64, 12);
    for i in 0..count {
        let (hyps, goal) = if i % 3 == 0 {
            other.problem()
        } else {
            let p = shapes.problem();
            (p.hyps, p.goal)
        };
        // The questions of a search: the same facts in part, with other goals and against them.
        let mut asked = vec![(hyps.clone(), goal.clone()), (hyps.clone(), not(goal.clone()))];
        for (k, h) in hyps.iter().enumerate() {
            let rest: Vec<Fact> = hyps.iter().enumerate().filter(|(j, _)| *j != k).map(|(_, h)| h.clone()).collect();
            asked.push((rest.clone(), goal.clone()));
            asked.push((rest, h.clone()));
        }
        for (hyps, goal) in &asked {
            let (alone, steps) = prove_width_counted(64, hyps, goal);
            let shown = || format!("{:?} => {}", hyps.iter().map(show).collect::<Vec<_>>(), show(goal));
            assert_eq!(prove(hyps, goal), alone, "{}", shown());
            questions();
            assert_eq!(prove_within(hyps, goal, u64::MAX), (alone, steps), "{}", shown());
            remembered += usize::from(questions().1 == 0);
            // In less time it can have another answer, which is another question.
            let less = prove_within(hyps, goal, steps / 2);
            assert!(!less.0 && less.1 <= steps / 2 || less.0 && alone, "{}", shown());
            proved += usize::from(alone);
        }
    }
    assert!(proved > count / 2 && remembered > count / 2, "{proved} proved, {remembered} remembered");
}
