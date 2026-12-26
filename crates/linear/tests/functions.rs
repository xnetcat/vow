//! Functions as arguments (docs/LANGUAGE.md 5.5): what a call of a function variable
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
    errs(&[("a", L)], with_f(&[R], ap("f", vec![call("make", vec![v("a")])])), &[(E_REF_NOT_VAR, "")]);
    // A value that is put together from parts of others, for the length of the call.
    let boxed = || with_f(&[R], ap("f", vec![call("Box.mk", vec![v("a")])]));
    errs(&[("a", L)], boxed(), &[(E_NOT_CONSUMED, "a")]);
    ok(&[("a", L)], let_(M, "x", boxed(), call("free", vec![v("a")])));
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

/// `peek(x)`, as the body of a lambda of one parameter.
fn looks_at(x: &'static str) -> N {
    lam(M, "i", call("peek", vec![v(x)]))
}

#[test]
fn a_lambda_that_is_an_argument_borrows_for_the_call() {
    // `twice` runs a function that it is given; `s` is still owned afterwards.
    ok(&[("s", L)], let_(M, "x", call("twice", vec![looks_at("s")]), drop_(v("s"))));
    errs(&[("s", L)], call("twice", vec![looks_at("s")]), &[(E_NOT_CONSUMED, "s")]);
    ok(&[("r", R)], call("twice", vec![looks_at("r")]));
    // Also when a function variable is what is called, and from two lambdas deep.
    ok(&[("r", R)], with_f(&[M], ap("f", vec![looks_at("r")])));
    ok(&[("s", L)], let_(M, "x", call("twice", vec![lam(M, "j", call("twice", vec![looks_at("s")]))]), drop_(v("s"))));
    // Only borrowing: it can be called again, so it consumes nothing.
    errs(&[("s", L)], call("twice", vec![lam(M, "i", drop_(v("s")))]), &[(E_CAPTURED, "s")]);
    errs(&[("r", R)], call("twice", vec![lam(M, "i", drop_(v("r")))]), &[(E_CAPTURED, "r")]);
    // Nor in a lambda that may not, whatever stands around that.
    errs(&[("r", R)], call("twice", vec![lam(M, "j", N::Ap(Box::new(N::G("Box.mk")), vec![looks_at("r")]))]), &[(E_CAPTURED, "r")]);
    // The same call must not consume it, before or after.
    errs(&[("s", L)], call("hof", vec![looks_at("s"), v("s")]), &[(E_BORROW_AND_CONSUME, "s")]);
    errs(&[("s", L)], call("hof", vec![lam(M, "j", call("twice", vec![looks_at("s")])), v("s")]), &[(E_BORROW_AND_CONSUME, "s")]);
}

#[test]
fn what_keeps_a_function_gets_none_that_borrows() {
    // A constructor or builtin, a call without all arguments, and one of an unknown value.
    errs(&[("r", R)], call("add", vec![looks_at("r"), N::Int]), &[(E_CAPTURED, "r")]);
    errs(&[("r", R)], call("List.cons", vec![N::Hole, looks_at("r"), N::Int]), &[(E_CAPTURED, "r")]);
    errs(&[("r", R)], with_f(&[M, M], ap("f", vec![looks_at("r")])), &[(E_CAPTURED, "r")]);
    errs(&[("r", R)], looks_at("r"), &[(E_CAPTURED, "r")]);
    // A thread.
    errs(&[("r", R)], spawn(call("twice", vec![looks_at("r")]), N::Int), &[(E_SPAWN_BORROWS, "")]);
    errs(&[("s", L)], spawn(call("twice", vec![looks_at("s")]), drop_(v("s"))), &[(E_SPAWN_BORROWS, "")]);
}

#[test]
fn a_named_function_that_borrows_is_used_while_its_variables_are_there() {
    let g = |body| let_fn(&[M], "g", looks_at("s"), body);
    let then = |a, b| let_(M, "x", a, b);
    let run = |f| ap(f, vec![N::Int]);
    ok(&[("s", L)], g(then(run("g"), then(run("g"), drop_(v("s"))))));
    errs(&[("s", L)], g(then(drop_(v("s")), run("g"))), &[(E_HOLDS_CONSUMED, "g")]);
    errs(&[("s", L)], g(call("hof", vec![v("g"), v("s")])), &[(E_BORROW_AND_CONSUME, "s")]);
    // Another name for it, and another function that uses it, hold the same.
    errs(&[("s", L)], g(let_fn(&[M], "h", v("g"), then(drop_(v("s")), run("h")))), &[(E_HOLDS_CONSUMED, "h")]);
    errs(&[("s", L)], g(let_fn(&[M], "h", lam(M, "i", run("g")), then(drop_(v("s")), run("h")))), &[(E_HOLDS_CONSUMED, "h")]);
    errs(&[("s", L)], g(call("hof", vec![lam(M, "i", run("g")), v("s")])), &[(E_BORROW_AND_CONSUME, "s")]);
    // It is not a value: not a part of data, not chosen, not given a part of its arguments.
    errs(&[("s", L)], g(then(call("add", vec![v("g"), N::Int]), drop_(v("s")))), &[(E_CAPTURED, "g")]);
    errs(&[("s", L)], let_fn(&[M, M], "g", lam(M, "j", looks_at("s")), then(run("g"), drop_(v("s")))), &[(E_CAPTURED, "g")]);
    errs(&[("s", L)], g(spawn(call("twice", vec![v("g")]), drop_(v("s")))), &[(E_SPAWN_BORROWS, "")]);
    // One that borrows nothing stays a value like any other.
    ok(&[], let_fn(&[M], "g", lam(M, "i", v("i")), call("add", vec![v("g"), N::Int])));
}

/// Each function calls the one before twice. What the last one holds is `s`, once: with what each call
/// adds it would be 2 to the 60th.
#[test]
fn a_function_holds_a_variable_once() {
    let name = |i: usize| -> &'static str { Box::leak(format!("g{i}").into_boxed_str()) };
    let chain = |last: N| {
        (0..60).rev().fold(last, |body, i| {
            let twice = || ap(name(i), vec![N::Int]);
            let_fn(&[M], name(i + 1), lam(M, "i", let_(M, "x", twice(), twice())), body)
        })
    };
    let then = |a, b| let_(M, "x", a, b);
    let run = || ap(name(60), vec![N::Int]);
    ok(&[("s", L)], let_fn(&[M], name(0), looks_at("s"), chain(then(run(), drop_(v("s"))))));
    errs(&[("s", L)], let_fn(&[M], name(0), looks_at("s"), chain(then(drop_(v("s")), run()))), &[(E_HOLDS_CONSUMED, "g60")]);
}

#[test]
fn a_branch_of_a_par_let_may_get_a_function_that_borrows() {
    let look = || call("twice", vec![looks_at("s")]);
    ok(&[("s", L)], par(vec![(M, "x", look()), (M, "y", look())], drop_(v("s"))));
    errs(&[("s", L)], par(vec![(M, "x", look()), (M, "y", call("free", vec![v("s")]))], N::Int), &[(E_PAR_BORROW_AND_CONSUME, "s")]);
    let g = |body| let_fn(&[M], "g", looks_at("s"), body);
    errs(
        &[("s", L)],
        g(par(vec![(M, "x", ap("g", vec![N::Int])), (M, "y", call("free", vec![v("s")]))], N::Int)),
        &[(E_PAR_BORROW_AND_CONSUME, "s")],
    );
}

#[test]
fn a_part_that_a_function_borrows_belongs_to_its_owner() {
    // match s { mk(p) => .. } where `p` is a part of the owned `s`.
    let part = |body| N::Borrow(Box::new(v("s")), vec![arm("Box.mk", &[("p", R)], body)]);
    let named = |body| let_fn(&[M], "g", looks_at("p"), body);
    ok(&[("s", L)], let_(M, "x", part(named(ap("g", vec![N::Int]))), drop_(v("s"))));
    errs(&[("s", L)], part(named(let_(M, "x", drop_(v("s")), ap("g", vec![N::Int])))), &[(E_HOLDS_CONSUMED, "g")]);
    errs(&[("s", L)], part(call("hof", vec![looks_at("p"), v("s")])), &[(E_BORROW_AND_CONSUME, "s")]);
}
