//! Hand-written tests for each ownership rule of LANGUAGE.md 7.2.

mod common;

use common::*;
use std::rc::Rc;
use vow_core::{Arm, Decl, Span, Term};
use vow_linear::codes::*;

fn eqelim(base: N) -> N {
    N::EqElim(
        [Box::new(N::Hole), Box::new(N::Hole), Box::new(N::Hole), Box::new(N::Hole), Box::new(N::Hole)],
        Box::new(base),
    )
}

// ---------------------------------------------------------------- rule 1 and 9

#[test]
fn array_threaded_through_three_sets() {
    ok(&[("a", L)], drop_(set(set(set(v("a"))))));
    ok(&[("a", L)], let_(L, "b", set(v("a")), let_(L, "c", set(v("b")), let_(L, "d", set(v("c")), v("d")))));
}

#[test]
fn get_after_set_through_ref() {
    ok(&[("a", L)], let_(L, "b", set(v("a")), let_(M, "x", get(v("b")), let_(M, "y", get(v("b")), drop_(v("b"))))));
}

#[test]
fn double_use() {
    let d = errs(&[("a", L)], call("Pair.mk", vec![v("a"), v("a")]), &[(E_CONSUMED_TWICE, "a")]);
    assert!(d[0].notes.iter().any(|n| n.starts_with("first consumed here: ")), "{d:#?}");
    assert!(d[0].notes.iter().any(|n| n.contains("`ref`")), "{d:#?}");
}

#[test]
fn primary_span_is_second_use_and_note_gives_first() {
    let decl = proc_(&[("a", L)], call("Pair.mk", vec![v("a"), v("a")]));
    let Decl::Fn(f) = &decl else { unreachable!() };
    let (first, second) = match &*f.body {
        Term::App { fun, arg, .. } => match &**fun {
            Term::App { arg: a1, .. } => (a1.span(), arg.span()),
            _ => unreachable!(),
        },
        _ => unreachable!(),
    };
    let d = vow_linear::check_decl(&decl, &std_sigs());
    assert_eq!(d[0].span, second);
    assert!(d[0].notes.contains(&format!("first consumed here: {}..{}", first.start, first.end)), "{d:#?}");
}

#[test]
fn use_after_drop() {
    errs(&[("a", L)], let_(M, "_", drop_(v("a")), get(v("a"))), &[(E_USE_AFTER_CONSUME, "a")]);
    errs(&[("a", L)], let_(M, "_", drop_(v("a")), drop_(v("a"))), &[(E_CONSUMED_TWICE, "a")]);
}

#[test]
fn forgotten_drop() {
    let d = errs(&[("a", L)], N::Int, &[(E_NOT_CONSUMED, "a")]);
    // Without a type, the hint names no function.
    assert!(d[0].notes.iter().any(|n| n.starts_with("hint: take it apart with a `match`")), "{d:#?}");
    errs(&[("a", L)], let_(L, "b", set(v("a")), N::Int), &[(E_NOT_CONSUMED, "b")]);
}

#[test]
fn forgotten_drop_in_one_arm_only() {
    let d = errs(&[("a", L), ("c", M)], ite(v("c"), drop_(v("a")), N::Int), &[(E_ARMS_DISAGREE, "a")]);
    assert!(d[0].message.contains("arm `true`") && d[0].message.contains("arm `false`"), "{d:#?}");
    // Consuming it after the match in the arm that did not is still a mismatch.
    // Consuming it after the match does not help the arm that did not; no cascade either.
    errs(
        &[("a", L), ("c", M)],
        let_(M, "_", ite(v("c"), drop_(v("a")), N::Int), drop_(v("a"))),
        &[(E_ARMS_DISAGREE, "a")],
    );
    ok(&[("a", L), ("c", M)], ite(v("c"), drop_(v("a")), drop_(v("a"))));
    ok(&[("a", L), ("c", M)], let_(M, "_", ite(v("c"), N::Int, N::Int), drop_(v("a"))));
}

#[test]
fn many_and_ghost_variables_are_free() {
    ok(&[("n", M), ("h", G)], call("add", vec![v("n"), v("n")]));
    ok(&[("n", M)], N::Int);
}

#[test]
fn underscore_is_a_binder() {
    let d = errs(&[], let_(L, "_", new_arr(), N::Int), &[(E_NOT_CONSUMED, "")]);
    assert_eq!(d[0].message, "this linear value is discarded");
    ok(&[("a", L)], let_(M, "_", drop_(v("a")), N::Int));
    let d = errs(&[], mat(N::Int, vec![arm("mk", &[("_", L)], N::Int)]), &[(E_NOT_CONSUMED, "")]);
    assert_eq!(d[0].message, "the wildcard discards the linear field 1 of `mk`; bind it and consume it");
}

#[test]
fn shadowed_names_are_distinct_binders() {
    ok(&[("a", L)], let_(L, "a", set(v("a")), drop_(v("a"))));
    // The inner `a` is dropped; the parameter `a` is forgotten.
    let d = errs(&[("a", L)], let_(L, "a", new_arr(), drop_(v("a"))), &[(E_NOT_CONSUMED, "a")]);
    assert_eq!(d[0].span, Span::new(0, 0, 1), "the parameter is the one reported");
    errs(&[("a", L)], let_(M, "a", N::Int, drop_(v("a"))), &[(E_NOT_CONSUMED, "a")]);
}

// ---------------------------------------------------------------- rules 2 and 5

#[test]
fn ref_parameter_returned() {
    errs(&[("r", R)], v("r"), &[(E_BORROW_CONSUMED, "r")]);
}

#[test]
fn ref_parameter_stored_in_constructor() {
    errs(&[("r", R)], call("Box.mk", vec![v("r")]), &[(E_BORROW_CONSUMED, "r")]);
}

#[test]
fn ref_parameter_bound_by_let() {
    errs(&[("r", R)], let_(L, "x", v("r"), drop_(v("x"))), &[(E_BORROW_CONSUMED, "r")]);
}

#[test]
fn ref_parameter_passed_to_consuming_parameter() {
    errs(&[("r", R)], call("consume", vec![v("r")]), &[(E_BORROW_CONSUMED, "r")]);
    // An unknown global consumes every argument.
    errs(&[("r", R)], call("mystery", vec![v("r")]), &[(E_BORROW_CONSUMED, "r")]);
}

#[test]
fn ref_parameter_borrowed_many_times() {
    ok(&[("r", R)], call("add", vec![get(v("r")), call("Array.len", vec![N::Hole, N::Hole, v("r")])]));
    ok(&[("r", R)], call("two_refs", vec![v("r"), v("r")]));
}

/// A literal is static data, and so is what ends in literals only; anything else there would
/// have no owner, and what is evaluated on the way obeys the usual rules.
#[test]
fn a_string_literal_as_a_ref_argument() {
    ok(&[], call("peek", vec![N::Str]));
    ok(&[("a", L)], let_(M, "_", call("sink", vec![v("a")]), call("two_refs", vec![N::Str, N::Str])));
    let choose = |t: N, e: N| ite(v("c"), t, e);
    ok(&[("c", M)], call("peek", vec![choose(N::Str, choose(let_(M, "x", N::Int, N::Str), N::Str))]));
    errs(&[("c", M)], call("peek", vec![choose(N::Str, new_arr())]), &[(E_REF_NOT_VAR, "")]);
    errs(&[("c", M), ("a", R)], call("peek", vec![choose(N::Str, v("a"))]), &[(E_REF_NOT_VAR, ""), (E_BORROW_CONSUMED, "a")]);
    let one = call("peek", vec![choose(let_(M, "_", call("sink", vec![v("a")]), N::Str), N::Str)]);
    errs(&[("c", M), ("a", L)], one, &[(E_ARMS_DISAGREE, "a")]);
}

#[test]
fn ref_argument_must_be_a_variable() {
    errs(&[], call("peek", vec![new_arr()]), &[(E_REF_NOT_VAR, "")]);
    errs(&[("a", L)], let_(M, "_", call("peek", vec![set(v("a"))]), N::Int), &[(E_REF_NOT_VAR, "")]);
}

// ---------------------------------------------------------------- rule 3

#[test]
fn borrow_after_consume() {
    errs(&[("a", L)], let_(M, "_", drop_(v("a")), call("peek", vec![v("a")])), &[(E_USE_AFTER_CONSUME, "a")]);
}

#[test]
fn match_after_consume() {
    errs(
        &[("a", L)],
        let_(M, "_", call("consume", vec![v("a")]), mat(v("a"), vec![arm("mk", &[], N::Int)])),
        &[(E_CONSUMED_TWICE, "a")],
    );
}

// ---------------------------------------------------------------- rule 4

#[test]
fn ref_then_consume_in_same_call() {
    errs(&[("a", L)], call("f", vec![v("a"), call("consume", vec![v("a")])]), &[(E_BORROW_AND_CONSUME, "a")]);
    // Consumed deep inside another argument.
    errs(
        &[("a", L)],
        call("f", vec![v("a"), call("g", vec![N::Int, call("consume", vec![v("a")])])]),
        &[(E_BORROW_AND_CONSUME, "a")],
    );
}

#[test]
fn consume_then_ref_in_same_call() {
    errs(&[("a", L)], call("f2", vec![call("consume", vec![v("a")]), v("a")]), &[(E_BORROW_AND_CONSUME, "a")]);
}

#[test]
fn inner_call_finished_before_consumption() {
    ok(&[("a", L)], call("g", vec![get(v("a")), drop_(v("a"))]));
}

#[test]
fn same_variable_as_two_ref_arguments() {
    ok(&[("a", L)], let_(M, "_", call("two_refs", vec![v("a"), v("a")]), drop_(v("a"))));
}

#[test]
fn consume_before_the_call_is_plain_use_after_consume() {
    errs(&[("a", L)], let_(M, "_", drop_(v("a")), call("f", vec![v("a"), new_arr()])), &[(E_USE_AFTER_CONSUME, "a")]);
}

// ---------------------------------------------------------------- rule 6

#[test]
fn consuming_match_binds_linear_fields() {
    let body = mat(v("p"), vec![arm("mk", &[("x", L), ("y", L)], let_(M, "_", drop_(v("x")), drop_(v("y"))))]);
    ok(&[("p", L)], body);
    let body = mat(v("p"), vec![arm("mk", &[("x", L), ("y", L)], drop_(v("x")))]);
    errs(&[("p", L)], body, &[(E_NOT_CONSUMED, "y")]);
    // The scrutinee is consumed.
    let body = let_(
        M,
        "_",
        mat(v("p"), vec![arm("mk", &[("x", L), ("y", L)], call("Pair.mk", vec![v("x"), v("y")]))]),
        drop_(v("p")),
    );
    let d = check(&[("p", L)], body);
    assert!(d.iter().any(|d| d.code == E_CONSUMED_TWICE && d.message.contains("`p`")), "{d:#?}");
}

#[test]
fn borrowing_match_binds_ref_fields() {
    let body = mat(v("p"), vec![arm("mk", &[("x", R), ("y", R)], call("add", vec![get(v("x")), get(v("y"))]))]);
    ok(&[("p", R)], body);
    let body = mat(v("p"), vec![arm("mk", &[("x", R), ("y", R)], drop_(v("x")))]);
    errs(&[("p", R)], body, &[(E_BORROW_CONSUMED, "x")]);
    // Matching on a borrowed variable does not consume it.
    let body = let_(M, "_", mat(v("p"), vec![arm("mk", &[("x", R), ("y", R)], N::Int)]), call("peek", vec![v("p")]));
    ok(&[("p", R)], body);
}

#[test]
fn match_binder_multiplicities_must_fit_the_scrutinee() {
    // A linear field of a borrowed scrutinee would let the arm free memory it does not own.
    let body = mat(v("p"), vec![arm("mk", &[("x", L)], drop_(v("x")))]);
    errs(&[("p", R)], body, &[(E_INTERNAL, "")]);
    let body = mat(v("p"), vec![arm("mk", &[("x", R)], N::Int)]);
    errs(&[("p", L)], body, &[(E_INTERNAL, "")]);
}

#[test]
fn recursive_list_by_borrow() {
    let body = mat(
        v("l"),
        vec![
            arm("nil", &[], N::Int),
            arm("cons", &[("h", M), ("t", R)], call("add", vec![v("h"), call("sum", vec![v("t")])])),
        ],
    );
    ok(&[("l", R)], body);
}

#[test]
fn recursive_list_by_consumption() {
    let body =
        mat(v("l"), vec![arm("nil", &[], N::Int), arm("cons", &[("h", M), ("t", L)], call("free", vec![v("t")]))]);
    ok(&[("l", L)], body.clone());
    let leak = mat(v("l"), vec![arm("nil", &[], N::Int), arm("cons", &[("h", M), ("t", L)], v("h"))]);
    errs(&[("l", L)], leak, &[(E_NOT_CONSUMED, "t")]);
}

#[test]
fn match_with_equation_binder() {
    let body = N::Match(
        Box::new(v("p")),
        Some("h"),
        vec![arm("mk", &[("x", L)], let_(G, "q", N::Refl(Box::new(v("h"))), drop_(v("x"))))],
    );
    ok(&[("p", L)], body);
}

// ---------------------------------------------------------------- rule 7

#[test]
fn arms_must_agree_on_outer_variables() {
    let body = mat(
        v("c"),
        vec![
            arm("a", &[], let_(M, "_", drop_(v("x")), N::Int)),
            arm("b", &[], let_(M, "_", drop_(v("y")), N::Int)),
            arm("c", &[], N::Int),
        ],
    );
    let d = errs(&[("x", L), ("y", L), ("c", M)], body, &[(E_ARMS_DISAGREE, "x"), (E_ARMS_DISAGREE, "y")]);
    assert!(d[1].message.contains("arm `b`") && d[1].message.contains("arm `a`"), "{d:#?}");
}

// ---------------------------------------------------------------- rule 8

/// `loop (i = 0, b = a) { if lt(i, 10) { continue(add(i, 1), set(b)) } else { break(b) } }`
fn fill_loop(init: N) -> N {
    lp(
        vec![(M, "i", N::Int), (L, "b", init)],
        ite(call("lt", vec![v("i"), N::Int]), cont(vec![call("add", vec![v("i"), N::Int]), set(v("b"))]), brk(v("b"))),
    )
}

#[test]
fn loop_threads_an_array() {
    ok(&[("a", L)], fill_loop(v("a")));
    ok(&[("a", L)], let_(L, "r", fill_loop(v("a")), drop_(v("r"))));
}

#[test]
fn loop_consuming_an_outer_array() {
    let body = let_(M, "n", lp(vec![(M, "i", N::Int)], ite(v("i"), cont(vec![N::Int]), brk(drop_(v("x"))))), N::Int);
    let d = errs(&[("x", L)], body, &[(E_LOOP_OUTER_CONSUMED, "x")]);
    assert!(d[0].notes.iter().any(|n| n.contains("loop variable")), "{d:#?}");
}

#[test]
fn loop_borrowing_an_outer_array() {
    let body = let_(
        M,
        "n",
        lp(
            vec![(M, "i", N::Int)],
            ite(v("i"), cont(vec![call("add", vec![v("i"), get(v("x"))])]), brk(call("peek", vec![v("x")]))),
        ),
        drop_(v("x")),
    );
    ok(&[("x", L)], body);
}

#[test]
fn loop_branch_forgets_a_loop_variable() {
    let body = lp(vec![(L, "b", v("a"))], ite(N::Int, cont(vec![v("b")]), brk(N::Int)));
    errs(&[("a", L)], body, &[(E_NOT_CONSUMED, "b")]);
}

#[test]
fn loop_body_binder_must_be_consumed_before_continue() {
    let body = lp(
        vec![(L, "b", v("a"))],
        let_(L, "t", new_arr(), ite(N::Int, cont(vec![v("b")]), let_(M, "_", drop_(v("t")), brk(v("b"))))),
    );
    errs(&[("a", L)], body, &[(E_NOT_CONSUMED, "t")]);
}

#[test]
fn ghost_loop_variable_is_skipped() {
    let body =
        lp(vec![(G, "inv", v("a")), (L, "b", v("a"))], ite(N::Int, cont(vec![v("b"), set(v("b"))]), brk(v("b"))));
    ok(&[("a", L)], body);
}

#[test]
fn nested_loops() {
    // The inner loop receives the outer loop variable through its initial value.
    let inner = lp(vec![(L, "c", v("b"))], ite(N::Int, cont(vec![set(v("c"))]), brk(v("c"))));
    let body = lp(vec![(L, "b", v("a"))], let_(L, "r", inner, ite(N::Int, cont(vec![v("r")]), brk(v("r")))));
    ok(&[("a", L)], body);
    // The inner loop body may not consume the outer loop variable.
    let inner = lp(vec![(M, "j", N::Int)], ite(N::Int, cont(vec![v("j")]), brk(set(v("b")))));
    let body = lp(vec![(L, "b", v("a"))], let_(L, "r", inner, brk(v("r"))));
    let d = check(&[("a", L)], body);
    assert_eq!(d[0].code, E_LOOP_OUTER_CONSUMED, "{d:#?}");
    assert!(d[0].message.contains("`b`"));
}

#[test]
fn loop_body_must_end_in_continue_or_break() {
    errs(&[], lp(vec![(M, "i", N::Int)], N::Int), &[(E_INTERNAL, "")]);
}

#[test]
fn continue_and_break_placement() {
    errs(&[], cont(vec![]), &[(E_INTERNAL, "")]);
    errs(
        &[],
        lp(vec![(M, "i", N::Int)], call("add", vec![brk(N::Int), N::Int])),
        &[(E_INTERNAL, ""), (E_INTERNAL, "")],
    );
    errs(&[], lp(vec![(M, "i", N::Int)], cont(vec![])), &[(E_INTERNAL, "")]);
    // `continue` inside a lambda inside a loop does not belong to the loop.
    let body = lp(vec![(M, "i", N::Int)], let_(M, "k", lam(M, "x", cont(vec![N::Int])), brk(N::Int)));
    errs(&[], body, &[(E_INTERNAL, "")]);
}

// ---------------------------------------------------------------- ghost positions

#[test]
fn ghost_uses_of_a_consumed_variable() {
    let body = let_(
        M,
        "_",
        drop_(v("a")),
        let_(
            G,
            "p",
            N::Eq(Box::new(v("a")), Box::new(v("a"))),
            let_(
                M,
                "_",
                call("ghostf", vec![v("a")]),
                let_(
                    M,
                    "_",
                    call("Array.get", vec![v("a"), v("a"), v("b"), N::Int, v("a"), N::Refl(Box::new(v("a")))]),
                    drop_(v("b")),
                ),
            ),
        ),
    );
    ok(&[("a", L), ("b", L)], body);
}

#[test]
fn linear_value_in_eq_elim_base() {
    ok(&[("a", L)], eqelim(v("a")));
    let ghosts = [Box::new(v("a")), Box::new(v("a")), Box::new(v("a")), Box::new(v("a")), Box::new(v("a"))];
    ok(&[("a", L)], N::EqElim(ghosts, Box::new(v("a"))));
    errs(&[("a", L)], call("Pair.mk", vec![eqelim(v("a")), v("a")]), &[(E_CONSUMED_TWICE, "a")]);
    errs(&[("r", R)], eqelim(v("r")), &[(E_BORROW_CONSUMED, "r")]);
}

// ---------------------------------------------------------------- lambdas

#[test]
fn lambda_capturing_a_linear_variable() {
    errs(&[("a", L)], let_(M, "k", lam(M, "x", drop_(v("a"))), N::Int), &[(E_CAPTURED, "a")]);
    errs(&[("a", L)], call("hof", vec![lam(M, "x", drop_(v("a"))), v("a")]), &[(E_CAPTURED, "a")]);
    // Borrowing it is another matter: see functions.rs.
    errs(&[("a", L)], call("hof", vec![lam(M, "x", get(v("a"))), v("a")]), &[(E_BORROW_AND_CONSUME, "a")]);
    ok(&[("r", R)], let_(M, "k", lam(M, "x", get(v("r"))), N::Int));
}

#[test]
fn lambda_mentioning_only_ordinary_or_ghost_variables() {
    ok(&[("n", M), ("a", L)], call("hof", vec![lam(M, "x", call("add", vec![v("x"), v("n")])), v("a")]));
    ok(&[("a", L)], let_(M, "k", lam(M, "x", call("ghostf", vec![v("a")])), drop_(v("a"))));
}

#[test]
fn lambda_own_linear_binder() {
    ok(&[("a", L)], N::Ap(Box::new(lam(L, "x", drop_(v("x")))), vec![v("a")]));
    errs(&[], let_(M, "k", lam(L, "x", N::Int), N::Int), &[(E_NOT_CONSUMED, "x")]);
    errs(&[("a", L)], N::Ap(Box::new(lam(M, "x", N::Int)), vec![v("a")]), &[]);
}

#[test]
fn lambda_with_ref_binder_is_rejected() {
    // Applying it consumes `a` into a borrow that nothing frees.
    errs(&[("a", L)], N::Ap(Box::new(lam(R, "x", get(v("x")))), vec![v("a")]), &[(E_CAPTURED, "x")]);
}

#[test]
fn partial_application_holding_a_linear_argument() {
    errs(&[("a", L)], let_(M, "k", call("f2", vec![v("a")]), N::Int), &[(E_CAPTURED, "")]);
    ok(&[], let_(M, "k", call("add", vec![N::Int]), N::Int));
}

#[test]
fn over_application_is_a_call_whose_result_is_applied_to_the_rest() {
    // `add(1, 2)(3)`: the kernel accepts a call with more arguments than the declaration
    // has parameters when the result is a function. The extra arguments are evaluated.
    ok(&[], call("add", vec![N::Int, N::Int, N::Int]));
    ok(&[("a", L)], call("add", vec![N::Int, N::Int, v("a")]));
    errs(&[("a", L)], call("add", vec![N::Int, N::Int, v("a"), v("a")]), &[(E_CONSUMED_TWICE, "a")]);
    errs(&[("a", L)], call("consume", vec![v("a"), v("a")]), &[(E_CONSUMED_TWICE, "a")]);
}

// ---------------------------------------------------------------- reporting

#[test]
fn every_violation_is_reported_once() {
    let body = call("mystery", vec![v("a"), v("a"), v("a"), call("peek", vec![v("a")]), v("r"), v("r")]);
    errs(
        &[("a", L), ("r", R), ("b", L)],
        body,
        &[(E_CONSUMED_TWICE, "a"), (E_BORROW_CONSUMED, "r"), (E_NOT_CONSUMED, "b")],
    );
}

#[test]
fn declarations_without_bodies_have_nothing_to_check() {
    let d = Decl::Axiom(vow_core::AxiomDecl { name: Rc::from("ax"), ty: hole(), span: Span::NONE });
    assert!(vow_linear::check_decl(&d, &std_sigs()).is_empty());
}

#[test]
fn codes_are_unique_and_in_range() {
    let mut seen = std::collections::HashSet::new();
    for (code, desc) in ALL {
        assert!(seen.insert(*code), "duplicate {code}");
        let n: u32 = code[1..].parse().unwrap();
        assert!((2501..=2549).contains(&n), "{code}");
        assert!(!desc.is_empty() && !desc.contains('\n'));
    }
    assert_eq!(ALL.len(), 16);
}

// ---------------------------------------------------------------- malformed input

#[test]
fn ill_scoped_index() {
    errs(&[("a", L)], let_(M, "_", N::Idx(7), drop_(v("a"))), &[(E_INTERNAL, "")]);
    errs(&[("a", L)], call("peek", vec![N::Idx(7)]), &[(E_INTERNAL, ""), (E_NOT_CONSUMED, "a")]);
}

#[test]
fn missing_arm_multiplicities() {
    let mut a = arm("mk", &[("x", L)], N::Int);
    a.raw_mults = Some(vec![]);
    errs(&[("p", L)], mat(v("p"), vec![a]), &[(E_INTERNAL, "")]);
}

#[test]
fn wrong_argument_counts() {
    // Extra call arguments are not malformed: they are evaluated as consumed (7.2 rule 9,
    // see `over_application_is_a_call_whose_result_is_applied_to_the_rest`).
    ok(&[("a", L)], call("consume", vec![v("a"), N::Int]));
    // A `continue` with more arguments than the loop has variables is.
    let body = lp(vec![(L, "b", v("a"))], ite(N::Int, cont(vec![v("b"), N::Int]), brk(v("b"))));
    errs(&[("a", L)], body, &[(E_INTERNAL, "")]);
}

#[test]
fn ref_let_and_ref_loop_variable_are_rejected() {
    errs(&[("a", L)], let_(R, "x", v("a"), N::Int), &[(E_INTERNAL, "")]);
    errs(&[("a", L)], lp(vec![(R, "x", v("a"))], brk(N::Int)), &[(E_INTERNAL, "")]);
}

/// `peek(ghost T: Own, ref x: T)` called at a type whose values may be copied: any number
/// of borrows, with other uses in the same call, also inside a function value.
#[test]
fn ref_argument_that_may_be_copied() {
    ok(&[("n", M)], call("peek", vec![v("n")]));
    ok(&[("n", M)], call("two_refs", vec![v("n"), v("n")]));
    ok(&[("n", M), ("a", L)], call("f", vec![v("n"), call("g", vec![v("n"), v("a")])]));
    ok(&[("n", M)], call("hof", vec![N::Lam(M, "x", Box::new(call("two_refs", vec![v("x"), v("n")]))), N::Int]));
    errs(&[("n", G)], call("peek", vec![v("n")]), &[(E_INTERNAL, "")]);
}

#[test]
fn match_without_arms_ends_the_path() {
    ok(&[("a", L)], let_(M, "_", mat(v("e"), vec![]), N::Int).with_param_e());
}

trait WithE {
    fn with_param_e(self) -> N;
}
impl WithE for N {
    fn with_param_e(self) -> N {
        // `e` is bound by a ghost let so the scrutinee is in scope; a ghost variable in a
        // runtime position carries no ownership.
        let_(G, "e", N::Int, self)
    }
}

// ---------------------------------------------------------------- depth

fn sp() -> Span {
    Span::NONE
}

fn global(name: &str) -> Rc<Term> {
    Rc::new(Term::Global { name: Rc::from(name), span: sp() })
}

fn app(f: Rc<Term>, args: Vec<Rc<Term>>) -> Rc<Term> {
    args.into_iter().fold(f, |fun, arg| Rc::new(Term::App { fun, arg, span: sp() }))
}

fn var(idx: u32) -> Rc<Term> {
    Rc::new(Term::Var { idx, span: sp() })
}

fn set_t(a: Rc<Term>) -> Rc<Term> {
    app(global("Array.set"), vec![hole(), hole(), a, int(), int(), hole(), hole()])
}

fn int() -> Rc<Term> {
    Rc::new(Term::Int { value: 0, span: sp() })
}

const DEEP: usize = 4000;

/// Runs on a thread with a small stack so that recursion over the depth would overflow.
fn small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(256 * 1024).spawn(f).unwrap().join().unwrap();
}

#[test]
fn deep_nested_lets() {
    small_stack(|| {
        // let x1 = set(a); let x2 = set(x1); ... drop(x_DEEP)
        let mut t = app(global("Array.drop"), vec![hole(), hole(), var(0)]);
        for _ in 0..DEEP {
            t = Rc::new(Term::Let { mult: L, name: Rc::from("x"), ty: None, val: set_t(var(0)), body: t, span: sp(), run: Default::default() });
        }
        let d = vow_linear::check_decl(&fn_decl(&[("a", L)], t.clone()), &std_sigs());
        assert!(d.is_empty(), "{d:?}");
        std::mem::forget(t);
    });
}

#[test]
fn deep_nested_calls() {
    small_stack(|| {
        let mut t = var(0);
        for _ in 0..DEEP {
            t = set_t(t);
        }
        let t = app(global("Array.drop"), vec![hole(), hole(), t]);
        let d = vow_linear::check_decl(&fn_decl(&[("a", L)], t.clone()), &std_sigs());
        assert!(d.is_empty(), "{d:?}");
        // Dropping a deep `Rc` chain recurses in the drop glue; that is not under test.
        std::mem::forget(t);
        // Now with the parameter used twice at the bottom.
        let mut t = app(global("Pair.mk"), vec![var(0), var(0)]);
        for _ in 0..DEEP {
            t = app(global("consume"), vec![t]);
        }
        let d = vow_linear::check_decl(&fn_decl(&[("a", L)], t.clone()), &std_sigs());
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, E_CONSUMED_TWICE);
        std::mem::forget(t);
    });
}

#[test]
fn deep_nested_matches() {
    small_stack(|| {
        // match c { true => match c { ... drop(a) ... }, false => drop(a) }
        let drop0 = |i: u32| app(global("Array.drop"), vec![hole(), hole(), var(i)]);
        let mut t = drop0(1);
        for _ in 0..DEEP {
            let arms = vec![
                Arm { ctor: Rc::from("true"), binders: vec![], mults: vec![], body: t, span: sp() },
                Arm { ctor: Rc::from("false"), binders: vec![], mults: vec![], body: drop0(1), span: sp() },
            ];
            t = Rc::new(Term::Match { scrut: var(0), scrut_ty: None, eq_name: None, motive: None, arms, borrow: false, span: sp() });
        }
        let d = vow_linear::check_decl(&fn_decl(&[("a", L), ("c", M)], t.clone()), &std_sigs());
        assert!(d.is_empty(), "{d:?}");
        std::mem::forget(t);
    });
}

/// `par let`: what is a branch, and what two branches may do with one variable.
#[test]
fn par_let() {
    let peek = |x| call("peek", vec![v(x)]);
    let eat = |x| call("consume", vec![v(x)]);
    let a = &[("a", L)];
    let ab = &[("a", L), ("b", L)];
    // Two borrows, and one freed after both.
    ok(a, par(vec![(M, "x", peek("a")), (M, "y", call("two_refs", vec![v("a"), v("a")]))], eat("a")));
    // Each has its own.
    ok(ab, par(vec![(M, "x", eat("a")), (M, "y", eat("b"))], N::Int));
    // Results that are linear are owned by what follows.
    ok(ab, par(vec![(L, "x", eat("a")), (L, "y", eat("b"))], call("Pair.mk", vec![v("x"), v("y")])));
    errs(ab, par(vec![(L, "x", eat("a")), (M, "y", eat("b"))], N::Int), &[("E2503", "x")]);
    // Borrowed by one and consumed by the other, in both orders.
    errs(a, par(vec![(M, "x", peek("a")), (M, "y", eat("a"))], N::Int), &[("E2532", "a")]);
    errs(a, par(vec![(M, "x", eat("a")), (M, "y", peek("a"))], N::Int), &[("E2501", "a")]);
    errs(a, par(vec![(M, "x", eat("a")), (M, "y", eat("a"))], N::Int), &[("E2502", "a")]);
    // With one between them.
    errs(ab, par(vec![(M, "x", peek("a")), (M, "y", eat("b")), (M, "z", eat("a"))], N::Int), &[("E2532", "a")]);
    // A part of it.
    let part = |x| call("peek", vec![at(field(v(x), &[("f", R), ("g", R)], "g"), N::Int)]);
    errs(a, par(vec![(M, "x", part("a")), (M, "y", eat("a"))], N::Int), &[("E2532", "a")]);
    ok(a, par(vec![(M, "x", part("a")), (M, "y", part("a"))], eat("a")));
    // A part in an argument that is copied has been read before any branch starts.
    ok(a, par(vec![(M, "x", call("twice", vec![get(v("a"))])), (M, "y", eat("a"))], N::Int));
    // But not after it is gone.
    errs(a, par(vec![(M, "x", eat("a")), (M, "y", call("twice", vec![get(v("a"))]))], N::Int), &[("E2501", "a")]);
    // Only a call can be a branch, and not of a constructor or a builtin.
    let one = || call("twice", vec![N::Int]);
    for bad in [N::Int, v("m"), call("Pair.mk", vec![N::Str, N::Str]), new_arr(), call("unknown", vec![]), call("twice", vec![])] {
        errs(&[("m", M)], par(vec![(M, "x", bad.clone()), (M, "y", one())], N::Int), &[("E2530", "par let")]);
        errs(&[("m", M)], par(vec![(M, "x", one()), (M, "y", bad)], N::Int), &[("E2530", "par let")]);
    }
    // A function that is a variable; what it borrows is known from its type.
    ok(a, let_fn(&[R], "h", lam(R, "z", N::Int), par(vec![(M, "x", ap("h", vec![v("a")])), (M, "y", peek("a"))], eat("a"))));
    let h = par(vec![(M, "x", ap("h", vec![v("a")])), (M, "y", eat("a"))], N::Int);
    errs(a, let_fn(&[R], "h", lam(R, "z", N::Int), h), &[("E2532", "a")]);
    // An earlier result, which the parser reports first.
    errs(&[], par(vec![(M, "x", one()), (M, "y", call("twice", vec![v("x")]))], N::Int), &[("E2549", "")]);
    let owned = check(&[], par(vec![(L, "x", one()), (M, "y", call("consume", vec![v("x")]))], N::Int));
    assert!(owned.iter().any(|d| d.code == "E2549"), "{owned:?}");
    // One inside another, and in a branch of an `if`.
    let inner = par(vec![(M, "p", peek("a")), (M, "q", peek("b"))], call("two_refs", vec![v("a"), v("b")]));
    ok(ab, let_(M, "r", inner, par(vec![(M, "x", eat("a")), (M, "y", eat("b"))], N::Int)));
}

/// Marks that no source program gives.
#[test]
fn marks_that_make_no_group() {
    let one = || Box::new(call("twice", vec![N::Int]));
    let next = |m, body| N::Run(vow_core::Run::WithNext, m, "x", one(), Box::new(body));
    errs(&[], next(M, N::Int), &[("E2549", "")]);
    errs(&[], next(M, spawn(*one(), N::Int)), &[("E2549", "")]);
    errs(&[], next(G, let_(M, "y", *one(), N::Int)), &[("E2549", "")]);
    ok(&[], next(M, let_(M, "y", *one(), N::Int)));
}

#[test]
fn spawn_owns_what_it_gets() {
    let a = &[("a", L)];
    ok(a, spawn(call("consume", vec![v("a")]), N::Int));
    ok(a, spawn(call("twice", vec![get(v("a"))]), call("consume", vec![v("a")])));
    errs(a, spawn(call("consume", vec![v("a")]), call("peek", vec![v("a")])), &[("E2501", "a")]);
    errs(a, spawn(call("peek", vec![v("a")]), call("consume", vec![v("a")])), &[("E2533", "")]);
    errs(a, spawn(call("f", vec![v("a"), N::Str]), call("consume", vec![v("a")])), &[("E2533", "")]);
    // A constructor, a builtin, something that is no call, and a function without effects.
    for bad in [call("Box.mk", vec![v("a")]), drop_(v("a")), v("a"), call("sum", vec![v("a")])] {
        let d = check(a, spawn(bad, N::Int));
        assert!(d.iter().any(|d| d.code == "E2530"), "{d:?}");
    }
}
