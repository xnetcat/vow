//! That the exact result of a sum, a difference or a product fits: what is proved, what is not, and what follows from it.

mod common;

use common::*;
use vow_arith::{explain, prove, prove_width};

fn fits(op: Exact, x: Expr, y: Expr) -> Fact {
    fact(Rel::Fits(op), x, y)
}

const MAX: i64 = i64::MAX;

#[test]
fn what_programs_need() {
    use Exact::{Add, Mul, Sub};
    let (i, n, x) = (a(0), a(1), a(2));
    let proved: Vec<(&str, Vec<Fact>, Fact)> = vec![
        ("the next index", vec![lt(i.clone(), n.clone())], fits(Add, i.clone(), c(1))),
        ("the one before", vec![lt(n.clone(), i.clone())], fits(Sub, i.clone(), c(1))),
        ("the middle", vec![le(c(0), i.clone()), le(i.clone(), n.clone())], fits(Sub, n.clone(), i.clone())),
        (
            "half of it on top",
            vec![le(c(0), i.clone()), le(i.clone(), n.clone())],
            fits(Add, i.clone(), div(sub(n.clone(), i.clone()), c(2))),
        ),
        (
            "a step that is left",
            vec![le(c(0), x.clone()), le(c(0), i.clone()), le(i.clone(), n.clone()), le(x.clone(), sub(n.clone(), i.clone()))],
            fits(Add, i.clone(), x.clone()),
        ),
        ("a digit", vec![le(c(0), i.clone()), le(i.clone(), c(1000))], fits(Mul, i.clone(), c(10))),
        (
            "small factors",
            vec![le(c(-1000), i.clone()), le(i.clone(), c(1000)), le(c(0), n.clone()), le(n.clone(), c(1 << 40))],
            fits(Mul, i.clone(), n.clone()),
        ),
        (
            "a place in a matrix",
            vec![le(c(0), i.clone()), lt(i.clone(), n.clone()), fits(Mul, n.clone(), n.clone())],
            fits(Mul, i.clone(), n.clone()),
        ),
        ("the negation of all but one", vec![lt(c(i64::MIN), i.clone())], fits(Sub, c(0), i.clone())),
        ("what was tested", vec![fits(Mul, i.clone(), n.clone())], fits(Mul, n.clone(), i.clone())),
        (
            "a sum that fits is not less",
            vec![le(c(0), x.clone()), fits(Add, i.clone(), x.clone())],
            le(i.clone(), add(i.clone(), x.clone())),
        ),
        (
            "one that does not is negative",
            vec![le(c(0), x.clone()), le(c(0), i.clone()), not(fits(Add, i.clone(), x.clone()))],
            lt(add(i.clone(), x.clone()), c(0)),
        ),
        ("a literal that does not", vec![], not(fits(Mul, c(MAX), c(2)))),
        ("a condition inside", vec![lt(i.clone(), c(10))], fits(Add, ite(lt(i.clone(), c(0)), c(0), i.clone()), c(MAX - 9))),
    ];
    for (what, hyps, goal) in proved {
        assert!(prove(&hyps, &goal), "{what}: {}", show(&goal));
        assert!(!prove(&hyps, &not(goal.clone())), "{what}, denied: {}", show(&goal));
    }
    let open: Vec<(&str, Vec<Fact>, Fact)> = vec![
        ("any sum", vec![], fits(Add, i.clone(), n.clone())),
        ("the next number", vec![], fits(Add, i.clone(), c(1))),
        ("a negation", vec![], fits(Sub, c(0), i.clone())),
        ("the largest is not passed by equality", vec![le(i.clone(), n.clone())], fits(Add, i.clone(), c(1))),
        ("the difference of any two", vec![le(i.clone(), n.clone())], fits(Sub, n.clone(), i.clone())),
        ("a square below 2^64", vec![le(c(0), i.clone()), le(i.clone(), c(3_037_000_500))], fits(Mul, i.clone(), i.clone())),
        ("a test of the sum itself", vec![lt(add(i.clone(), n.clone()), x.clone())], fits(Add, i.clone(), n.clone())),
    ];
    for (what, hyps, goal) in open {
        assert!(!prove(&hyps, &goal), "{what}: {}", show(&goal));
    }
    let square = [le(c(0), i.clone()), le(i.clone(), c(3_037_000_499))];
    assert!(prove(&square, &fits(Mul, i.clone(), i.clone())));
}

/// Every pair of values at narrow widths, under bounds of every kind.
#[test]
fn the_exact_border() {
    for w in [2u32, 3, 4, 5] {
        for op in [Exact::Add, Exact::Sub, Exact::Mul] {
            for hi in min_of(w)..=max_of(w) {
                for lo in [min_of(w), -1, 0] {
                    for (x, y) in [(a(0), a(1)), (a(0), c(1)), (c(0), a(1)), (a(0), a(0)), (add(a(0), c(1)), a(1))] {
                        let goal = fits(op, x, y);
                        let hyps = [le(a(0), c(hi)), le(c(lo), a(0)), le(c(lo), a(1)), le(a(1), a(0))];
                        for goal in [goal.clone(), not(goal)] {
                            let valid = counterexample(w, &hyps, &goal).is_none();
                            let proved = prove_width(w, &hyps, &goal);
                            assert!(!proved || valid, "width {w}, {lo}..={hi}: {}", show(&goal));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn what_is_said_when_it_fails() {
    let e = explain(&[], &fits(Exact::Add, a(0), a(1)));
    let v = e.counterexample.expect("values for which it does not fit");
    assert!(i128::from(v[0].1) + i128::from(v[1].1) != i128::from(v[0].1.wrapping_add(v[1].1)), "{v:?}");
    assert!(!e.missing.is_empty(), "bounds that would do");
    let e = explain(&[], &fits(Exact::Add, a(0), c(1)));
    assert_eq!(e.counterexample.map(|v| v[0].1), Some(MAX));
    assert_eq!(e.missing.len(), 1);
}
