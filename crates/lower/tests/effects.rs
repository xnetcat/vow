//! Erasing a value never erases an effect (the rule in the lowering's module comment):
//! one test per position in which a value of an erased type can stand. Each runs on all
//! three executors, which must agree on the output and leave no live block.

mod common;

use common::*;

/// `eat` frees its argument and gives a proof; `loud` also prints; `noisy` only prints.
/// `Z` is the erased type of all of them.
const PRELUDE: &str = r#"
fn io_free(s: Str) -> Eq(i64, 0, 0) { let u = Str.drop(s); refl(i64, 0) }
fn eat(s: Str) -> Eq(i64, 0, 0) { io_free(s) }
proc loud(s: Str) -> Eq(i64, 0, 0) { io.print_str(s); Str.drop(s); refl(i64, 0) }
proc noisy(k: i64) -> Eq(i64, 0, 0) { io.print_i64(k); refl(i64, 0) }
proc say(k: i64) -> i64 { io.print_i64(k); k }
"#;

fn runs(body: &str, output: &str, result: i64) {
    let src = format!("{PRELUDE}\n{body}");
    assert_eq!(run_all(&src), (output.to_string(), result), "{body}");
}

#[test]
fn function_argument() {
    // The reviewer's program.
    runs(
        r#"fn g(p: Eq(i64, 0, 0), k: i64) -> i64 { k }
           proc main() -> i64 { let s2 = "def"; g(eat(s2), 5) }"#,
        "",
        5,
    );
    // First, in the middle and last, in order with the runtime arguments between them.
    runs(
        r#"fn g(p: Eq(i64, 0, 0), k: i64, q: Eq(i64, 0, 0), l: i64, r: Eq(i64, 0, 0)) -> i64 { k - l }
           proc main() -> i64 {
             let a = "a\n"; let b = "b\n"; let c = "c\n";
             g(loud(a), say(9), loud(b), say(4), loud(c))
           }"#,
        "a\n9\nb\n4\nc\n",
        5,
    );
}

#[test]
fn runtime_argument_reads_what_a_later_erased_argument_frees() {
    // The length is read before `eat` frees the string (`Str.len` borrows inside a block).
    runs(
        r#"fn g(k: i64, p: Eq(i64, 0, 0)) -> i64 { k }
           fn both(s: Str) -> i64 { let n = Str.len(s); g(n, eat(s)) }
           proc main() -> i64 { let s = "four"; both(s) }"#,
        "",
        4,
    );
}

#[test]
fn proc_argument() {
    runs(
        r#"proc pg(p: Eq(i64, 0, 0), k: i64, q: Eq(i64, 0, 0)) -> i64 { io.print_i64(100); k }
           proc main() -> i64 {
             let s = "s\n"; let t = "t";
             pg(loud(s), say(6), eat(t))
           }"#,
        "s\n6\n100\n",
        6,
    );
}

#[test]
fn erased_argument_of_an_erased_call() {
    // At any depth: the outer call is itself erased.
    runs(
        r#"fn outer(p: Eq(i64, 0, 0), k: i64) -> Eq(i64, 0, 0) { p }
           fn g(p: Eq(i64, 0, 0), k: i64) -> i64 { k }
           proc main() -> i64 {
             let s = "deep"; let t = "x\n";
             let r = g(outer(outer(eat(s), 1), 2), 3);
             let h = outer(outer(loud(t), say(1)), say(2));
             r
           }"#,
        "x\n1\n2\n",
        3,
    );
}

#[test]
fn constructor_field() {
    runs(
        r#"type T { mk(p: Eq(i64, 0, 0), k: i64, q: Eq(i64, 0, 0)) }
           fn kk(t: T) -> i64 { match t { mk(p, k, q) => k } }
           proc main() -> i64 {
             let s3 = "ghi"; let a = "a\n"; let b = "b\n";
             let x = kk(T.mk(eat(s3), 6, refl(i64, 0)));
             x + kk(T.mk(loud(a), say(1), loud(b)))
           }"#,
        "a\n1\nb\n",
        7,
    );
}

#[test]
fn field_of_a_linear_recursive_constructor() {
    // The recursive field is boxed; the erased one stands before and after it.
    runs(
        r#"type L : Own { nil, cons(p: Eq(i64, 0, 0), t: L, q: Eq(i64, 0, 0)) }
           proc len(l: L) -> i64 {
             loop (cur: L = l, n: i64 = 0) -> i64 { match cur { nil => break(n), cons(p, t, q) => continue(t, n + 1) } }
           }
           proc main() -> i64 {
             let a = "a\n"; let b = "b\n"; let c = "c\n"; let d = "d";
             len(L.cons(loud(a), L.cons(loud(b), L.nil, eat(d)), loud(c)))
           }"#,
        "a\nb\nc\n",
        2,
    );
}

#[test]
fn let_value_used_or_not() {
    runs(
        r#"proc main() -> i64 {
             let a = "a"; let b = "b\n";
             let h = eat(a);
             let unused = loud(b);
             let n = noisy(3);
             ghost let g = h;
             1
           }"#,
        "b\n3\n",
        1,
    );
}

#[test]
fn block_and_branches_in_an_erased_argument() {
    // The erased argument is a block, a match on a runtime value, and a match that takes
    // a linear value apart.
    runs(
        r#"type W : Own { one(s: Str), two(s: Str, t: Str) }
           fn g(p: Eq(i64, 0, 0), k: i64) -> i64 { k }
           fn wipe(w: W) -> i64 { g(match w { one(s) => eat(s), two(s, t) => { let h = eat(s); eat(t) } }, 1) }
           proc main() -> i64 {
             let s = "s"; let t = "t\n"; let u = "u";
             let a = g({ let k = say(1); eat(s) }, say(2));
             let c = say(3) == 3;
             let b = g(if c { loud(t) } else { eat(t) }, say(4));
             a + b + wipe(W.one(u)) + wipe(W.two("v", "w"))
           }"#,
        "1\n2\n3\nt\n4\n",
        8,
    );
}

#[test]
fn loop_initial_value_continue_and_break() {
    runs(
        r#"proc main() -> i64 {
             let t = "init\n";
             let z = loop (i: i64 = say(0), p: Eq(i64, 0, 0) = loud(t), j: i64 = say(10)) -> i64 {
               if i < 2 { let u = Str.from_i64(i); continue(say(i + 1), loud(u), say(j + 1)) } else { break(i + j) }
             };
             let e = loop (i: i64 = 0) -> Eq(i64, 0, 0) {
               if i < 2 { continue(i + 1) } else { let w = "broken\n"; break(loud(w)) }
             };
             z
           }"#,
        "0\ninit\n10\n1\n011\n2\n112\nbroken\n",
        14,
    );
}

#[test]
fn builtin_arguments() {
    // Elements of an erased type: `Array.new`'s fill and `Array.set`'s value; and erased
    // arguments below the integer and string arguments of builtins and primitives.
    runs(
        r#"fn g(p: Eq(i64, 0, 0), k: i64) -> i64 { k }
           fn gs(p: Eq(i64, 0, 0), s: Str) -> Str { s }
           proc main() -> i64 {
             let a = "a\n"; let b = "b\n"; let c = "c"; let d = "d"; let e = "e\n"; let f = "f"; let h = "h";
             let arr = Array.new(Eq(i64, 0, 0), g(eat(c), 3), loud(a), refl(Bool, true));
             let arr2 = Array.set(Eq(i64, 0, 0), 3, arr, 1, loud(b), refl(Bool, true), refl(Bool, true));
             let pr = Array.get(Eq(i64, 0, 0), 3, arr2, 0, refl(Bool, true), refl(Bool, true));
             Array.drop(Eq(i64, 0, 0), 3, arr2);
             let x = i64.div(g(loud(e), say(12)), g(eat(d), 4), refl(Bool, false));
             let s = Str.push(gs(eat(f), "xy"), g(eat(h), 33), refl(Bool, true), refl(Bool, true));
             let n = Str.len(s);
             Str.drop(s);
             io.print_i64(g(noisy(7), 8));
             x + n
           }"#,
        "a\nb\ne\n12\n7\n8\n",
        6,
    );
}

#[test]
fn eq_elim_base_and_function_result() {
    runs(
        r#"fn g(p: Eq(i64, 0, 0), k: i64) -> i64 { k }
           fn through(s: Str) -> Eq(i64, 0, 0) {
             Eq.elim(i64, 0, 0, fn(y: i64, e: Eq(i64, 0, y)) => Eq(i64, 0, 0), refl(i64, 0), eat(s))
           }
           proc tail(k: i64) -> Eq(i64, 0, 0) { noisy(k) }
           proc main() -> i64 { let s = "s"; let h = tail(1); g(through(s), 2) }"#,
        "1\n",
        2,
    );
}

#[test]
fn unit_argument() {
    // `Unit` is a runtime type without content: passed, never erased.
    runs(
        r#"fn g(u: Unit, k: i64) -> i64 { k }
           proc main() -> i64 { let s = "s"; g(Str.drop(s), g(io.print_i64(1), 5)) }"#,
        "1\n",
        5,
    );
}

#[test]
fn extern_argument_and_export_body() {
    let src = format!(
        r#"{PRELUDE}
        extern proc host.odd(x: i64) -> Bool = "env" "odd";
        fn g(p: Eq(i64, 0, 0), k: i64) -> i64 {{ k }}
        export proc run(k: i64) -> i64 {{
          let s = Str.from_i64(k); let t = "t\n";
          if host.odd(g(eat(s), k)) {{ g(loud(t), 1) }} else {{ g(eat(t), 0) }}
        }}
        proc main() -> i64 {{ 0 }}"#
    );
    let s = wasm_session(&lower(&src), &[("run", vec![3]), ("run", vec![4])]);
    assert_eq!(s.exits, [vow_backend::Exit::Return(1), vow_backend::Exit::Return(0)]);
    assert_eq!(s.output, b"t\n");
    assert_eq!((s.live_blocks, s.live_bytes), (0, 0));
}

#[test]
fn pure_and_ghost_arguments_are_still_erased() {
    // Nothing is evaluated, or even compiled, for a proof without effects, nor for a
    // ghost argument that mentions a linear variable without consuming it.
    let p = lower(
        r#"fn lemma(x: i64) -> Eq(i64, x, x) { refl(i64, x) }
           fn g(ghost n: i64, p: Eq(i64, 1, 1), k: i64) -> i64 { k }
           proc main() -> i64 {
             let s = "abc";
             let r = g(Str.len(s), lemma(1), 5);
             Str.drop(s);
             r
           }"#,
    );
    assert!(p.funcs.iter().all(|f| f.name != "lemma"));
    assert_eq!(p.funcs.iter().find(|f| f.name == "g").map(|f| f.params), Some(1));
    assert_eq!(interp(&p).exit, vow_backend::Exit::Return(5));
}
