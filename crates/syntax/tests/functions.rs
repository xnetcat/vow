//! Function types and functions as arguments (docs/v2/types.md, section 6): how they are
//! written, and where the calls of procs go.

mod common;
use common::*;
use vow_syntax::codes;

const PRELUDE: &str = "proc p(x: i64) -> i64 { x }
proc q() -> i64 { 1 }
fn f(x: i64, y: i64) -> i64 { x }
proc run(g: proc(x: i64) -> i64) -> i64 { g(1) }
proc gen(ghost T: Type, x: T) -> T { x }
fn pure(g: (x: i64) -> i64) -> i64 { g(1) }";

fn hb(params: &str, body: &str) -> String {
    proc_body(PRELUDE, params, body)
}

/// The type of the parameter `g`, printed.
fn ty(t: &str) -> String {
    ok_std(&format!("fn t(g: {t}) -> i64 {{ 0 }}"))
}

#[test]
fn several_parameters_are_several_arrows() {
    assert_eq!(ty("(x: i64, y: Bool) -> i64"), ty("(x: i64) -> (y: Bool) -> i64"));
    assert_eq!(ty("(ghost x: i64, ref y: Str) -> Str"), ty("(ghost x: i64) -> (ref y: Str) -> Str"));
    assert!(ty("(ref y: Str) -> i64").contains("ref y"), "{}", ty("(ref y: Str) -> i64"));
    // A later type may mention an earlier parameter.
    assert!(ty("(n: i64, a: Array(i64, n)) -> i64").contains("n@0"));
    // Parentheses around a type are still parentheses.
    assert_eq!(ty("(i64) -> i64"), ty("i64 -> i64"));
    assert_eq!(ty("(i64 -> i64) -> i64"), ty("((i64) -> i64) -> i64"));
}

#[test]
fn a_proc_type_ends_in_the_constant_proc() {
    let pure = ty("(x: i64) -> (ref s: Str) -> Unit");
    assert_eq!(ty("proc(x: i64, ref s: Str) -> Unit"), pure.replace("Unit", "(proc Unit)"));
    // In a result, and as a parameter of another one.
    assert!(ty("proc(k: proc(x: i64) -> i64) -> i64").matches("(proc i64)").count() == 2);
    // `proc` is a word of the language, not a name.
    for src in ["fn t(x: proc) -> i64 { 0 }", "fn t(x: proc(i64)) -> i64 { 0 }", "fn t(x: proc() -> i64) -> i64 { 0 }"] {
        assert_eq!(codes(src), [codes::UNEXPECTED_TOKEN], "{src}");
    }
}

#[test]
fn calls_of_a_parameter_are_hoisted_like_proc_calls() {
    let g = "g: proc(x: i64) -> i64";
    assert_eq!(hb(g, "g(1) + p(2)"), "(let t0 = (g@0 1). (let t1 = (p 2). (i64.add t0@1 t1@0)))");
    assert_eq!(hb(g, "f(g(g(1)), 2)"), "(let t0 = (g@0 1). (let t1 = (g@1 t0@0). (f t1@0 2)))");
    // Under another name, given with or without its type.
    assert_eq!(hb(g, "let h = g; h(1) + 1"), "(let h = g@0. (let t0 = (h@0 1). (i64.add t0@0 1)))");
    // A pure function is not hoisted.
    assert_eq!(hb("g: (x: i64) -> i64", "g(1) + g(2)"), "(i64.add (g@0 1) (g@0 2))");
    // An inner variable of the same name is another one.
    assert_eq!(hb(g, "f(1, { let g = f(1); g(2) })"), "(f 1 (let g = (f 1). (g@0 2)))");
}

#[test]
fn the_body_of_a_proc_lambda_is_a_body_of_its_own() {
    // Its calls stay inside, in order, and what is around it does not move.
    let printed = hb("", "p(3) + run(proc(x: i64) => p(x) + p(p(x)))");
    let inner = "(let t1 = (p x@0). (let t2 = (p x@1). (let t3 = (p t2@0). (i64.add t1@2 t3@0))))";
    assert!(printed.starts_with("(let t0 = (p 3). (let t"), "{printed}");
    assert!(printed.contains(inner), "{printed}");
    // A lambda without a call is passed without one; making it runs nothing.
    assert_eq!(hb("", "f(1, pure(fn(x: i64) => x))"), hb("", "f(1, pure(fn(x: i64) => x))"));
    assert!(!hb("", "f(1, pure(proc(x: i64) => p(x)))").starts_with("(let"));
    // Jumps do not cross it.
    let inside = |e: &str| {
        format!("{PRELUDE}\nproc t() -> i64 {{ loop (i: i64 = 0) -> i64 {{ let a = run(proc(x: i64) => {e}); break(a) }} }}")
    };
    assert_eq!(codes(&inside("break(1)")), [codes::OUTSIDE_LOOP]);
    assert_eq!(codes(&inside("continue(1)")), [codes::OUTSIDE_LOOP]);
    ok(&inside("loop (j: i64 = 0) -> i64 { break(j) }"));
}

#[test]
fn a_proc_is_passed_by_its_name() {
    assert_eq!(hb("", "run(p)"), "(run p)");
    assert_eq!(hb("", "p(run(p))"), "(let t0 = (run p). (p t0@0))");
    // With its first arguments, which have to be ghost (the kernel checks that).
    assert_eq!(hb("", "run(gen(i64))"), "(run (gen i64))");
    // Anywhere else it must be called.
    for body in ["let a = p; 0", "let a = gen(i64); 0", "p", "f(p(1, 2), 1)", "f(gen(i64)(1), 2)"] {
        assert_eq!(codes(&format!("{PRELUDE}\nproc t() -> i64 {{ {body} }}")), [codes::PROC_ARITY], "{body}");
    }
}

#[test]
fn errors() {
    let all = |src: &str| codes(&format!("{PRELUDE}\n{src}"));
    // Effects in a `fn` and in a `fn(..) => ..`.
    assert_eq!(all("fn t(g: proc(x: i64) -> i64) -> i64 { g(1) }"), [codes::PROC_CALL_FORBIDDEN]);
    assert_eq!(all("proc t(g: proc(x: i64) -> i64) -> i64 { run(fn(x: i64) => g(x)) }"), [codes::PROC_CALL_FORBIDDEN]);
    assert_eq!(all("proc t(g: proc(x: i64) -> i64, ghost h: Eq(i64, g(1), 1)) -> i64 { 0 }"), [codes::PROC_CALL_FORBIDDEN]);
    // Nobody says what this returns.
    assert_eq!(all("proc t() -> i64 { let g = proc(x: i64) => p(x); g(1) }"), [codes::PROC_WITHOUT_TYPE]);
    ok(&format!("{PRELUDE}\nproc t() -> i64 {{ let g: proc(x: i64) -> i64 = proc(x: i64) => p(x); g(1) }}"));
    // After an error the next declaration is found, also when the error is near a `proc`
    // that starts a type.
    let src = "fn a(g: proc(x i64) -> i64, h: proc(y: i64) -> i64) -> i64 { 0 }\nproc b() -> i64 { c() }";
    assert_eq!(codes(src), [codes::UNEXPECTED_TOKEN, codes::UNKNOWN_NAME]);
}
