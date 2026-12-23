//! Functions as arguments (docs/v2/types.md, section 6): what a call of a function variable
//! does with its arguments, and what a lambda may hold.

mod common;

use common::*;
use vow_linear::codes::*;

/// `let f: (these) -> _ = global; body`
fn with_f(ms: &[vow_core::Mult], body: N) -> N {
    let_fn(ms, "f", N::G("some_function"), body)
}

#[test]
fn a_call_of_a_variable_follows_its_type() {
    // Consumed.
    ok(&[("a", L)], with_f(&[L], ap("f", vec![v("a")])));
    errs(&[("a", L)], with_f(&[L], let_(M, "x", ap("f", vec![v("a")]), drop_(v("a")))), &[(E_CONSUMED_TWICE, "a")]);
    // Borrowed: still owned afterwards.
    ok(&[("a", L)], with_f(&[R], let_(M, "x", ap("f", vec![v("a")]), drop_(v("a")))));
    errs(&[("a", L)], with_f(&[R], ap("f", vec![v("a")])), &[(E_NOT_CONSUMED, "a")]);
    ok(&[("r", R)], with_f(&[R], ap("f", vec![v("r")])));
    errs(&[("r", R)], with_f(&[L], ap("f", vec![v("r")])), &[(E_BORROW_CONSUMED, "r")]);
    // A place is borrowed like anywhere else, its root too.
    ok(&[("r", R)], with_f(&[R, M], ap("f", vec![at(v("r"), N::Int), N::Int])));
    errs(&[("a", L)], with_f(&[R, L], ap("f", vec![at(v("a"), N::Int), v("a")])), &[(E_BORROW_AND_CONSUME, "a")]);
    // Ghost arguments use nothing.
    ok(&[("a", L)], with_f(&[G, L], ap("f", vec![v("a"), v("a")])));
}

#[test]
fn a_borrowed_argument_is_a_place() {
    errs(&[("a", L)], with_f(&[R], ap("f", vec![call("Box.mk", vec![v("a")])])), &[(E_REF_NOT_VAR, "")]);
}

#[test]
fn a_function_may_be_called_again_and_so_holds_nothing_owned() {
    // Partial applications.
    errs(&[("a", L)], with_f(&[L, M], let_(M, "g", ap("f", vec![v("a")]), N::Int)), &[(E_CAPTURED, "f")]);
    errs(&[("r", R)], with_f(&[R, M], let_(M, "g", ap("f", vec![v("r")]), N::Int)), &[(E_CAPTURED, "f")]);
    ok(&[("n", M)], with_f(&[M, L], let_(M, "g", ap("f", vec![v("n")]), N::Int)));
    // Lambdas, also inside another lambda.
    let steal = |x| lam(M, "i", call("free", vec![v(x)]));
    errs(&[("a", L)], let_fn(&[M], "g", steal("a"), N::Int), &[(E_CAPTURED, "a")]);
    errs(&[], let_fn(&[L, M], "g", lam(L, "a", call("hof", vec![steal("a"), N::Int])), N::Int), &[(E_CAPTURED, "a")]);
}

#[test]
fn the_parameters_of_a_lambda_belong_to_one_function() {
    // fn(a, b) => f2(a, b)
    ok(&[], let_fn(&[L, R], "g", lam(L, "a", lam(R, "b", call("f2", vec![v("a"), v("b")]))), N::Int));
    errs(&[], let_fn(&[L, R], "g", lam(L, "a", lam(R, "b", call("peek", vec![v("b")]))), N::Int), &[(E_NOT_CONSUMED, "a")]);
    errs(&[], let_fn(&[R, M], "g", lam(R, "a", lam(M, "b", call("free", vec![v("a")]))), N::Int), &[(E_BORROW_CONSUMED, "a")]);
    // Applied where it stands: with one argument of two it is a function that holds the
    // argument, and could be called twice.
    let two = || Box::new(lam(L, "a", lam(M, "b", call("free", vec![v("a")]))));
    ok(&[("x", L)], N::Ap(two(), vec![v("x"), N::Int]));
    errs(&[("x", L)], let_(M, "g", N::Ap(two(), vec![v("x")]), N::Int), &[(E_CAPTURED, "a")]);
}

#[test]
fn a_type_that_does_not_show_its_parameters_is_a_compiler_bug() {
    errs(&[("a", L)], with_f(&[], ap("f", vec![v("a")])), &[(E_INTERNAL, "f")]);
    errs(&[("a", L)], with_f(&[M], ap("f", vec![N::Int, v("a")])), &[(E_INTERNAL, "f")]);
}
