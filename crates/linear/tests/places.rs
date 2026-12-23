//! Places (docs/v2/types.md, section 4): what may be done with a part of a value.

mod common;

use common::*;
use vow_linear::codes::*;

/// A pair with a linear, a copyable and a ghost field.
const MK: &[(&str, vow_core::Mult)] = &[("a", R), ("n", M), ("p", G)];

#[test]
fn a_part_can_be_lent_and_matched_on() {
    // peek(v[i]); peek(v[i].a); peek(q.a)
    ok(&[("v", R), ("i", M)], call("peek", vec![at(v("v"), v("i"))]));
    ok(&[("v", R), ("i", M)], call("peek", vec![field(at(v("v"), v("i")), MK, "a")]));
    ok(&[("q", L)], let_(M, "x", call("peek", vec![field(v("q"), MK, "a")]), call("free", vec![v("q")])));
    ok(&[("v", R)], call("peek", vec![at(at(v("v"), N::Int), field(v("v"), MK, "n"))]));
    // match v[i] { mk(a, n, p) => peek(a) }
    let body = |scrut| borrow(scrut, vec![arm("mk", MK, call("peek", vec![v("a")]))]);
    ok(&[("v", R), ("i", M)], body(at(v("v"), v("i"))));
    ok(&[("v", L), ("i", M)], let_(M, "x", body(at(v("v"), v("i"))), call("free", vec![v("v")])));
    // The same variable may be lent twice in one call.
    ok(&[("v", R)], call("two_refs", vec![at(v("v"), N::Int), v("v")]));
}

#[test]
fn a_part_is_not_owned() {
    // let x = v.a (as a value); free(v[i].a)
    errs(&[("v", R)], let_(L, "x", field(v("v"), MK, "a"), call("free", vec![v("x")])), &[(E_BORROW_CONSUMED, "a")]);
    errs(
        &[("v", R)],
        borrow(at(v("v"), N::Int), vec![arm("mk", MK, call("free", vec![v("a")]))]),
        &[(E_BORROW_CONSUMED, "a")],
    );
    // A borrowing match on an owned variable does not consume it.
    errs(&[("q", L)], borrow(v("q"), vec![arm("mk", MK, v("n"))]), &[(E_NOT_CONSUMED, "q")]);
}

#[test]
fn the_root_is_not_consumed_in_the_same_call() {
    // f(v[i], v)
    errs(&[("v", L)], call("f", vec![at(v("v"), N::Int), v("v")]), &[(E_BORROW_AND_CONSUME, "v")]);
    // peek(v[free(v)]): the index is evaluated after the place it is an index of was found.
    errs(&[("v", L)], call("peek", vec![at(v("v"), call("free", vec![v("v")]))]), &[(E_BORROW_AND_CONSUME, "v")]);
    // match v[free(v)] { .. }
    errs(
        &[("v", L)],
        borrow(at(v("v"), call("free", vec![v("v")])), vec![arm("mk", MK, v("n"))]),
        &[(E_BORROW_AND_CONSUME, "v")],
    );
    // Deeper: f(v[i].a, v)
    let deep = field(at(v("v"), N::Int), MK, "a");
    errs(&[("v", L)], call("f", vec![deep, v("v")]), &[(E_BORROW_AND_CONSUME, "v")]);
    // Before the call it is gone.
    errs(&[("v", L)], call("f2", vec![v("v"), at(v("v"), N::Int)]), &[(E_BORROW_AND_CONSUME, "v")]);
}

#[test]
fn a_part_dies_with_its_owner() {
    let m = |body| borrow(at(v("v"), N::Int), vec![arm("mk", MK, body)]);
    // The owner may be consumed in the arm once its parts are not used any more.
    ok(&[("v", L)], m(let_(M, "x", call("peek", vec![v("a")]), call("free", vec![v("v")]))));
    // A copy taken from it stays valid.
    ok(&[("v", L)], m(let_(M, "x", call("free", vec![v("v")]), call("add", vec![v("x"), v("n")]))));
    // Use after free through a part.
    let free_then = |e| let_(M, "x", call("free", vec![v("v")]), e);
    errs(&[("v", L)], m(free_then(call("peek", vec![v("a")]))), &[(E_PART_OF_CONSUMED, "a")]);
    errs(&[("v", L)], m(free_then(borrow(v("a"), vec![arm("mk", &[], N::Int)]))), &[(E_PART_OF_CONSUMED, "a")]);
    // The part and the owner in one call.
    errs(&[("v", L)], m(call("f", vec![v("a"), v("v")])), &[(E_BORROW_AND_CONSUME, "v")]);
    // A part of a part: the owner is the variable that owns all of it.
    let inner = |e| m(borrow(v("a"), vec![arm("mk", &[("b", R)], free_then(e))]));
    errs(&[("v", L)], inner(call("peek", vec![v("b")])), &[(E_PART_OF_CONSUMED, "b")]);
    ok(&[("v", L)], inner(N::Int));
    // Only on the path that consumed it.
    let c = |t, e| m(ite(v("n"), t, e));
    let peek_free = let_(M, "x", call("peek", vec![v("a")]), call("free", vec![v("v")]));
    ok(&[("v", L)], c(peek_free.clone(), peek_free.clone()));
    errs(&[("v", L)], c(peek_free, free_then(call("peek", vec![v("a")]))), &[(E_PART_OF_CONSUMED, "a")]);
}

#[test]
fn a_part_of_a_borrowed_value_has_no_owner_here() {
    ok(
        &[("v", R), ("w", L)],
        borrow(at(v("v"), N::Int), vec![arm("mk", MK, let_(M, "x", call("free", vec![v("w")]), call("peek", vec![v("a")])))]),
    );
}

#[test]
fn a_part_across_a_loop() {
    // The part of an outer variable can be lent inside a loop; the loop cannot consume the owner.
    let m = |body| borrow(at(v("v"), N::Int), vec![arm("mk", MK, body)]);
    ok(
        &[("v", L)],
        let_(M, "x", m(lp(vec![(M, "i", N::Int)], brk(call("peek", vec![v("a")])))), call("free", vec![v("v")])),
    );
    errs(
        &[("v", L)],
        let_(M, "x", m(lp(vec![(M, "i", N::Int)], brk(call("free", vec![v("v")])))), N::Int),
        &[(E_LOOP_OUTER_CONSUMED, "v")],
    );
    // A loop variable can be handed on from an arm that saw a part of it.
    ok(&[("v", L)], call("free", vec![lp(vec![(L, "v", v("v"))], m(ite(call("peek", vec![v("a")]), brk(v("v")), cont(vec![v("v")]))))]));
}

#[test]
fn not_a_place() {
    errs(&[("i", M)], call("peek", vec![call("at", vec![N::Hole, new_arr(), v("i")])]), &[(E_REF_NOT_VAR, "")]);
    errs(&[("v", R)], borrow(call("sink", vec![v("v")]), vec![arm("mk", &[], N::Int)]), &[(E_REF_NOT_VAR, ""), (E_BORROW_CONSUMED, "v")]);
    // Captured by a function value.
    errs(&[("v", R)], lam(M, "z", call("peek", vec![at(v("v"), N::Int)])), &[(E_CAPTURED, "v")]);
    let d = borrow(at(v("v"), N::Int), vec![arm("mk", MK, lam(M, "z", call("peek", vec![v("a")])))]);
    errs(&[("v", R)], d, &[(E_CAPTURED, "a")]);
}
