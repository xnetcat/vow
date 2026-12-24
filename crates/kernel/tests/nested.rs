//! Data types that contain themselves as an argument of another data type (docs/LANGUAGE.md 5.3): the
//! parameters that a type carries, everything that keeps a parameter from being carried, and
//! recursion through such a type.

mod common;
use common::*;

use vow_core::Decl;
use vow_kernel::Env;

fn list() -> Decl {
    data("List", vec![p("A", typ())], 0, vec![("nil", vec![]), ("cons", vec![p("h", x("A")), p("t", ap(x("List"), vec![x("A")]))])])
}

fn env() -> Env {
    let mut env = prelude();
    ok(&mut env, list());
    ok(&mut env, data("Pair", vec![p("A", typ()), p("B", typ())], 0, vec![("mk", vec![p("a", x("A")), p("b", x("B"))])]));
    env
}

fn l(t: N) -> N {
    ap(x("List"), vec![t])
}
fn pair(a: N, b: N) -> N {
    ap(x("Pair"), vec![a, b])
}

/// `type D { mk(f: field) }`, and the same with a ghost field.
fn holds(field: N) -> [Decl; 2] {
    [data("D", vec![], 0, vec![("mk", vec![p("f", field.clone())])]), data("D", vec![], 0, vec![("mk", vec![gp("f", field)])])]
}

fn accepts(env: impl Fn() -> Env, field: N) {
    for d in holds(field) {
        ok(&mut env(), d);
    }
}

fn refuses(env: impl Fn() -> Env, field: N) {
    for d in holds(field) {
        rejects(&mut env(), d, "E2010");
    }
}

#[test]
fn a_carried_parameter_may_be_the_type_itself() {
    let d = || x("D");
    for field in [l(d()), l(l(d())), pair(d(), x("i64")), pair(d(), d()), pair(l(pair(x("Nat"), d())), l(d()))] {
        accepts(env, field);
    }
    // With parameters of its own, in order.
    ok(&mut env(), data("Rose", vec![p("A", typ())], 0, vec![("rose", vec![p("a", x("A")), p("kids", l(ap(x("Rose"), vec![x("A")])))])]));
    // And then it carries them: a type through a type through a type.
    let mut e = env();
    ok(&mut e, data("Rose", vec![p("A", typ())], 0, vec![("rose", vec![p("a", x("A")), p("kids", l(ap(x("Rose"), vec![x("A")])))])]));
    ok(&mut e, data("D", vec![], 0, vec![("mk", vec![p("f", ap(x("Rose"), vec![pair(x("D"), x("D"))]))])]));
    // Statements that contain expressions that contain statements.
    let mut e = env();
    let stmt = data(
        "Stmt",
        vec![p("E", typ())],
        0,
        vec![("eval", vec![p("e", x("E"))]), ("both", vec![p("a", ap(x("Stmt"), vec![x("E")])), p("e", x("E"))])],
    );
    ok(&mut e, stmt);
    ok(&mut e, data("Expr", vec![], 0, vec![("num", vec![p("n", x("i64"))]), ("block", vec![p("b", l(ap(x("Stmt"), vec![x("Expr")])))])]));
    // A parameter that occurs nowhere is carried too.
    let mut e = env();
    ok(&mut e, data("Phantom", vec![p("A", typ())], 0, vec![("ph", vec![])]));
    ok(&mut e, data("D", vec![], 0, vec![("mk", vec![p("f", ap(x("Phantom"), vec![x("D")]))])]));
}

/// Each of these types does something else with its parameter than to contain values of it, so
/// that `type D { mk(f: W(D)) }` has no meaning, or none that recursion can use.
#[test]
fn everything_else_in_a_field_refuses_the_parameter() {
    let a = || x("A");
    let with = |ps: Vec<P>, fields: Vec<P>| {
        move || {
            let mut e = env();
            ok(&mut e, func("Not", vec![p("X", typ())], typ(), arr(x("X"), x("Empty"))));
            ok(&mut e, func("Id", vec![p("X", typ())], typ(), x("X")));
            ok(&mut e, func("Const", vec![p("X", typ())], typ(), x("i64")));
            ok(&mut e, data("Fn", vec![p("X", typ()), p("Y", typ())], 0, vec![("mk", vec![p("f", arr(x("X"), x("Y")))])]));
            ok(&mut e, data("W", ps.clone(), 0, vec![("mk", fields.clone())]));
            e
        }
    };
    let one = || vec![p("A", typ())];
    for fields in [
        // To the left of an arrow, to the right, on both sides, twice to the left.
        vec![p("f", arr(a(), x("Empty")))],
        vec![p("f", arr(x("i64"), a()))],
        vec![p("f", arr(a(), a()))],
        vec![p("f", arr(arr(a(), x("Empty")), x("Empty")))],
        vec![gp("f", arr(a(), x("Empty")))],
        // Under a binder, where indices shift.
        vec![p("n", x("i64")), p("f", pi("m", x("i64"), arr(a(), x("Empty"))))],
        // In an equation.
        vec![p("v", a()), gp("e", eq(a(), x("v"), x("v")))],
        // Behind a function on types, whatever it computes to.
        vec![p("f", ap(x("Not"), vec![a()]))],
        vec![p("f", ap(x("Id"), vec![a()]))],
        vec![p("f", ap(x("Const"), vec![a()]))],
        vec![p("f", let_t("T", typ(), a(), x("T")))],
        vec![p("f", ap(lam("T", typ(), x("T")), vec![a()]))],
        // In a type that does not carry it, directly and further inside.
        vec![p("f", ap(x("Fn"), vec![a(), x("Empty")]))],
        vec![p("f", ap(x("Fn"), vec![x("i64"), a()]))],
        vec![p("f", l(ap(x("Fn"), vec![a(), x("Empty")])))],
        vec![p("f", ap(x("Fn"), vec![l(a()), x("Empty")]))],
        // Fine in one field, not in the next; and the other way round.
        vec![p("v", a()), p("f", arr(a(), x("Empty")))],
        vec![p("f", arr(a(), x("Empty"))), p("v", a())],
    ] {
        refuses(with(one(), fields), ap(x("W"), vec![x("D")]));
    }
    // A later parameter that depends on it, used or not.
    let field = vec![p("n", x("i64"))];
    let two = |t: N| vec![p("A", typ()), p("g", t)];
    for t in [arr(a(), typ()), arr(a(), x("Empty")), arr(x("i64"), a())] {
        let e = with(two(t.clone()), field.clone());
        let mut e = e();
        // `W(D, g)` needs such a `g`; a parameter of `D` is one if it could be written at all.
        rejects(&mut e, data("D", vec![], 0, vec![("mk", vec![p("f", pi("g", hide(&t), ap(x("W"), vec![x("D"), x("g")])))])]), "E2010");
    }
    // One of two parameters is carried, the other is not.
    let ab = || vec![p("A", typ()), p("B", typ())];
    let fields = vec![p("a", a()), p("f", arr(x("B"), x("Empty")))];
    accepts(with(ab(), fields.clone()), ap(x("W"), vec![x("D"), x("i64")]));
    refuses(with(ab(), fields.clone()), ap(x("W"), vec![x("i64"), x("D")]));
    refuses(with(ab(), fields.clone()), ap(x("W"), vec![x("D"), x("D")]));
    refuses(with(ab(), fields), ap(x("W"), vec![x("i64"), l(x("D"))]));
    // Swapped in the recursion, a parameter goes where the other one is.
    let e = || {
        let mut e = env();
        // Not even a type of its own accord.
        rejects(
            &mut e,
            data("Swap", vec![p("A", typ()), p("B", typ())], 0, vec![("mk", vec![p("f", ap(x("Swap"), vec![x("B"), x("A")]))])]),
            "E2010",
        );
        e
    };
    refuses(e, ap(x("Swap"), vec![x("D"), x("D")]));
}

/// `t` with the parameter `A` replaced by `D`.
fn hide(t: &N) -> N {
    match t {
        N::X(n) if n == "A" => x("D"),
        N::Pi(m, n, a, b) => pi_m(*m, n, hide(a), hide(b)),
        other => other.clone(),
    }
}

/// The occurrence itself: only the whole type with its parameters in order is one.
#[test]
fn what_stands_in_a_carried_parameter_is_the_type_itself() {
    for field in [
        l(arr(x("D"), x("Empty"))),
        l(arr(x("i64"), x("D"))),
        eq(typ(), x("D"), x("D")),
        pair(x("D"), arr(x("D"), x("Empty"))),
        arr(l(x("D")), x("Empty")),
        arr(x("i64"), l(x("D"))),
        let_t("T", typ(), l(x("D")), x("T")),
        ap(lam("T", typ(), l(x("T"))), vec![x("D")]),
    ] {
        refuses(env, field);
    }
    // An equation between types is in a higher universe, so it is no element of a list at all.
    for d in holds(l(eq(typ(), x("D"), x("D")))) {
        rejects(&mut env(), d, "E2002");
    }
    // Non-uniform recursion through another type: `D(List(A))` inside of `D(A)`.
    let d = |arg: N| data("D", vec![p("A", typ())], 0, vec![("mk", vec![p("f", l(ap(x("D"), vec![arg])))])]);
    rejects(&mut env(), d(l(x("A"))), "E2010");
    rejects(&mut env(), d(x("i64")), "E2010");
    rejects(&mut env(), d(ap(x("D"), vec![x("A")])), "E2010");
    ok(&mut env(), d(x("A")));
    let swap = data("D", vec![p("A", typ()), p("B", typ())], 0, vec![("mk", vec![p("f", l(ap(x("D"), vec![x("B"), x("A")])))])]);
    rejects(&mut env(), swap, "E2010");
}

/// The type of a field is judged as it was elaborated, where a `let` has the type of its value.
#[test]
fn a_type_that_was_left_out_is_an_occurrence() {
    let d = |field: N| data("D", vec![], 0, vec![("e", vec![]), ("mk", vec![p("x", x("D")), gp("f", field)])]);
    let three = |v: N| let_("y", v, int(3));
    for (left_out, field) in [
        (true, let_("y", x("x"), x("i64"))),
        (true, glet("y", x("x"), x("i64"))),
        (true, eq(x("i64"), three(x("x")), int(3))),
        (true, l(let_("y", x("x"), x("i64")))),
        (false, let_("y", int(1), x("i64"))),
        (false, eq(x("i64"), three(int(1)), int(3))),
        (false, l(let_("y", x("Nat.zero"), x("i64")))),
    ] {
        if left_out {
            rejects(&mut env(), d(field), "E2010");
        } else {
            ok(&mut env(), d(field));
        }
    }
}

/// `Empty` cannot be reached: the usual paradox, with its negative occurrence moved through a
/// type that would have to carry it.
#[test]
fn the_paradox_stays_out() {
    let e = || {
        let mut e = env();
        ok(&mut e, data("Neg", vec![p("A", typ())], 0, vec![("mk", vec![p("f", arr(x("A"), x("Empty")))])]));
        ok(&mut e, data("Wrap", vec![p("A", typ())], 0, vec![("mk", vec![p("n", ap(x("Neg"), vec![x("A")]))])]));
        e
    };
    for field in
        [ap(x("Neg"), vec![x("Bad")]), ap(x("Wrap"), vec![x("Bad")]), l(ap(x("Wrap"), vec![x("Bad")])), ap(x("Wrap"), vec![l(x("Bad"))])]
    {
        rejects(&mut e(), data("Bad", vec![], 0, vec![("mk", vec![p("f", field)])]), "E2010");
    }
    let mut e = env();
    ok(&mut e, data("Neg", vec![p("A", typ())], 0, vec![("mk", vec![p("f", arr(x("A"), x("Empty")))])]));
    // Two negations are positive, but not strictly: in stronger logics that
    // would be enough for a paradox, and recursion has nothing smaller to go to.
    rejects(&mut e, data("Bad", vec![], 0, vec![("mk", vec![p("f", ap(x("Neg"), vec![ap(x("Neg"), vec![x("Bad")])]))])]), "E2010");
}

fn tree_env() -> Env {
    let mut e = env();
    ok(&mut e, data("Tree", vec![], 0, vec![("node", vec![p("v", x("Nat")), p("kids", l(x("Tree")))])]));
    e
}

/// Recursion through a nested type: what is inside of a value inside of the argument is smaller.
#[test]
fn recursion_on_what_a_nested_value_contains() {
    let mut e = tree_env();
    let first =
        |rec: N| mat(x("t"), vec![arm("node", &["v", "ks"], mat(x("ks"), vec![arm("nil", &[], x("v")), arm("cons", &["h", "r"], rec)]))]);
    let t = || vec![p("t", x("Tree"))];
    ok(&mut e, func("leftmost", t(), x("Nat"), first(ap(x("leftmost"), vec![x("h")]))));
    // It computes.
    let leaf = |n: u32| ap(x("Tree.node"), vec![num(n), ap(x("List.nil"), vec![x("Tree")])]);
    let node = ap(x("Tree.node"), vec![num(1), ap(x("List.cons"), vec![x("Tree"), leaf(4), ap(x("List.nil"), vec![x("Tree")])])]);
    ok(&mut e, func("four", vec![], eq(x("Nat"), ap(x("leftmost"), vec![node.clone()]), num(4)), refl(x("Nat"), num(4))));
    rejects(&mut e, func("five", vec![], eq(x("Nat"), ap(x("leftmost"), vec![node]), num(5)), refl(x("Nat"), num(5))), "E2002");
    // The argument itself, one built again from its parts, or one built around a part.
    rejects(&mut e, func("again", t(), x("Nat"), first(ap(x("again"), vec![x("t")]))), "E2011");
    let rebuilt = |k: N| ap(x("Tree.node"), vec![x("v"), k]);
    rejects(&mut e, func("same", t(), x("Nat"), first(ap(x("same"), vec![rebuilt(x("ks"))]))), "E2011");
    rejects(&mut e, func("rest", t(), x("Nat"), first(ap(x("rest"), vec![rebuilt(x("r"))]))), "E2011");
    // The list of children is no argument of its own.
    rejects(&mut e, func("ill", t(), x("Nat"), first(ap(x("ill"), vec![x("r")]))), "E2002");
    // A type that is nested but has no first value stays empty, and recursion on it proves so.
    ok(&mut e, data("Inf", vec![], 0, vec![("mk", vec![p("i", pair(x("Inf"), x("i64")))])]));
    ok(
        &mut e,
        func(
            "no_inf",
            vec![p("i", x("Inf"))],
            x("Empty"),
            mat(x("i"), vec![arm("mk", &["q"], mat(x("q"), vec![arm("mk", &["j", "n"], ap(x("no_inf"), vec![x("j")]))]))]),
        ),
    );
    rejects(
        &mut e,
        func("inf", vec![], x("Inf"), ap(x("Inf.mk"), vec![ap(x("Pair.mk"), vec![x("Inf"), x("i64"), x("inf"), int(0)])])),
        "E2011",
    );
}

/// A declaration that comes out of the cache carries what the checked one does.
#[test]
fn an_assumed_type_carries_the_same_parameters() {
    let mut full = env();
    let decls: Vec<Decl> = [
        data("Good", vec![p("A", typ())], 0, vec![("mk", vec![p("v", l(x("A")))])]),
        data("Neg", vec![p("A", typ())], 0, vec![("mk", vec![p("f", arr(x("A"), x("Empty")))])]),
    ]
    .into_iter()
    .map(|d| ok(&mut full, d))
    .collect();
    let mut warm = env();
    for d in &decls {
        warm.assume_decl(d).expect("assumed");
    }
    for e in [&mut full, &mut warm] {
        ok(e, data("D", vec![], 0, vec![("mk", vec![p("f", ap(x("Good"), vec![x("D")]))])]));
        rejects(e, data("E", vec![], 0, vec![("mk", vec![p("f", ap(x("Neg"), vec![x("E")]))])]), "E2010");
    }
}
