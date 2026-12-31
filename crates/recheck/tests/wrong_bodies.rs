//! Whole functions that are not what the text says, compared with the text (docs/LANGUAGE.md 9.6). The wrong ones are programs, too, so that the
//! term that is compared is one that both checkers accept. A variable `made_..` of a wrong program is one that elaboration could have made.

mod common;

use common::terms::*;
use common::texts::Checked;
use vow_core::{Decl, FnDecl, Overflow, Term, TermRef};
use vow_recheck::statement::Statements;

/// What a program needs, the text of `f`, and wrong programs for `f`.
struct Case {
    what: &'static str,
    needs: &'static str,
    right: &'static str,
    wrong: &'static [&'static str],
}

const fn case(what: &'static str, needs: &'static str, right: &'static str, wrong: &'static [&'static str]) -> Case {
    Case { what, needs, right, wrong }
}

const P: &str = "type P { p(x: i64, y: i64) }\nfn mk(a: i64) -> P { P.p(a + 1, 2) }\nproc say(n: i64) -> i64 { print_line(n); n }\n";
const G: &str = "fn g(a: i64, b: i64) -> i64 { a + b }\nproc say(n: i64) -> i64 { print_line(n); n }\nfn two(a: i64, b: i64) -> i64 { a -% b }\nproc ap(f: proc(n: i64) -> i64) -> i64 { 0 }\n";
const R: &str = "type R { ok(n: i64), bad(w: i64) }\nproc g(n: i64) -> R { if n < 0 { R.bad(n) } else { R.ok(n) } }\nproc say(n: i64) -> i64 { print_line(n); n }\nproc door.close(n: i64) -> Unit { print_line(n) }\n";
const D: &str = "type D { d(x: i64) }\nfn D.show(a: D) -> Str { $\"high{a.x}\" }\nfn low.show(a: D) -> Str { $\"low\" }\nfn D.at(a: D, i: i64) -> i64 where 0 <= i, i < 5 { a.x +% i }\ntype E { e(x: i64) }\nfn E.at(a: D, i: i64) -> i64 where 0 <= i, i < 5 { a.x -% i }\nfn E.show(ref a: Str) -> Str { \"E\" }\nfn low.len(ref v: vec.Vec(i64)) -> i64 { 1 }\n";
const W: &str = "type W : Own { w(n: i64) }\nproc W.free(w: W) { let w(n) = w; print_line(n); }\nfn W.drop(w: W) -> Unit { let w(_) = w; Unit.unit }\ntype R { ok(n: i64), bad(n: i64) }\nproc g(n: i64) -> R { if n < 0 { R.bad(n) } else { R.ok(n) } }\n";

const OWNED: &str = "proc say(n: i64) -> i64 { print_line(n); n }\nproc shown(ref s: Str) -> Bool { print_line(s); true }\nproc any(T: Type, x: T) -> Bool { print_line(3); true }\ntype W : Own { w(n: i64) }\nfn W.free(w: W) -> Unit { let w(_) = w; Unit.unit }\n";
const FREES: &str = "type V : Own { v(n: i64) }\nfn V.free(w: V) -> Unit { let v(_) = w; Unit.unit }\nproc V.free_with(w: V) -> Unit { let v(n) = w; print_line(n) }\ntype W : Own { w(n: i64) }\nproc W.free(w: W) -> Unit { let w(n) = w; print_line(n) }\nproc W.gone(w: W) -> Unit { let w(n) = w; print_line(n +% 1) }\ntype Q : Own { ok, bad(a: W, n: i64, b: W) }\ntype R { ok(n: i64), bad(n: i64) }\nproc g(n: i64) -> R { if n < 0 { R.bad(n) } else { R.ok(n) } }\nproc say(n: i64) -> Unit { print_line(n) }\nproc end(q: Q) { match q { ok => {}, bad(a, _, b) => { W.free(a); W.free(b); } } }\n";
const SERVES: &str = "service C { now(n: i64) -> i64, hop(n: i64) -> i64 }\nfn g(n: i64) -> i64 { n + 1 }\nproc a.now(k: i64, n: i64) -> i64 { k +% n }\nproc a.hop(k: i64, n: i64) -> i64 { k -% n }\nproc use(n: i64) -> i64 needs C { if n < 0 { C.now(n) } else { n } }\n";

/// In a package where a sum that does not fit stops the program.
const TRAP: &[Case] = &[
    // The function of an operator.
    case("a sum of `u64` that wraps around", "", "fn f(a: u64, b: u64) -> u64 { a + b }", &["fn f(a: u64, b: u64) -> u64 { a +% b }"]),
    case("one that should", "", "fn f(a: u64, b: u64) -> u64 { a -% b }", &["fn f(a: u64, b: u64) -> u64 { a - b }"]),
    case("a product of `i128`", "", "fn f(a: i128, b: i128) -> i128 { a * b }", &["fn f(a: i128, b: i128) -> i128 { a *% b }"]),
    case(
        "the function of the library for a sum of `i64`",
        "",
        "fn f(a: i64, b: i64) -> i64 { a + b }",
        &["fn f(a: i64, b: i64) -> i64 { std.Add.add(a, b) }", "fn f(a: i64, b: i64) -> i64 { a +% b }"],
    ),
    case("one for `==`", "", "fn f(a: i64, b: i64) -> Bool { a == b }", &["fn f(a: i64, b: i64) -> Bool { std.Equal.eq(a, b) }"]),
    case("one for `<=`", "", "fn f(ref a: Str, ref b: Str) -> Bool { a <= b }", &["fn f(ref a: Str, ref b: Str) -> Bool { std.Ord.le(a, b) }"]),
    case("a sum in a constant", "", "const f: i64 = 5 + 6;", &["const f: i64 = 5 +% 6;"]),
    case("one in a list", "", "const f: vec.Table(i64, _) = [1 + 2, 5];", &["const f: vec.Table(i64, _) = [1 +% 2, 5];"]),
    // The function of a form.
    case("the text of a value", D, "proc f(a: D) { print_line($\"{a}!\") }", &["proc f(a: D) { print_line($\"{low.show(a)}!\") }"]),
    case(
        "the text of a text",
        D,
        "proc f(ref a: Str) { print_line($\"{a}!\") }",
        &["proc f(ref a: Str) { print_line($\"{E.show(a)}!\") }", "proc f(ref a: Str) { print_line($\"{std.show_str(a)}!\") }"],
    ),
    case("the text of a number", D, "fn f(a: i64) -> Str { $\"{a}\" }", &["fn f(a: i64) -> Str { $\"{std.Show.show(a)}\" }"]),
    case("the element of a value", D, "fn f(a: D) -> i64 { a[1] }", &["fn f(a: D) -> i64 { E.at(a, 1) }"]),
    case(
        "the number of elements",
        D,
        "proc f(ref v: vec.Vec(i64)) -> i64 { for _ in v with n: i64 = 0 { n +% 1 } }",
        &["proc f(ref v: vec.Vec(i64)) -> i64 { for _ in 0..low.len(v) with n: i64 = 0 { n +% 1 } }"],
    ),
    // What can end the program, in another branch or not in the text.
    case(
        "a sum out of its branch",
        G,
        "proc f(a: i64, b: i64) -> i64 { if a < 0 { a + b } else { 0 } }",
        &[
            "proc f(a: i64, b: i64) -> i64 { let made_q = a + b; if a < 0 { made_q } else { 0 } }",
            "proc f(a: i64, b: i64) -> i64 { let made_q = i64.add_must_fit(a, b); if a < 0 { i64.add_exact(a, b, made_q) } else { 0 } }",
        ],
    ),
    case(
        "a call out of its branch",
        G,
        "fn f(a: i64, b: i64) -> i64 { if a < 0 { g(a, b) } else { 0 } }",
        &["fn f(a: i64, b: i64) -> i64 { let made_q = g(a, b); if a < 0 { made_q } else { 0 } }"],
    ),
    case(
        "a sum from behind `&&`",
        G,
        "fn f(a: i64, b: i64) -> Bool { a < 3 && a + b < 7 && b < 3 }",
        &["fn f(a: i64, b: i64) -> Bool { let made_q = a + b < 7; a < 3 && made_q && b < 3 }"],
    ),
    case(
        "a sum out of an arm",
        G,
        "fn f(o: option.Option(i64), b: i64) -> i64 { match o { some(x) => x, none => b + 1 } }",
        &["fn f(o: option.Option(i64), b: i64) -> i64 { let made_q = b + 1; match o { some(x) => x, none => made_q } }"],
    ),
    case(
        "a sum out of a loop",
        G,
        "proc f(a: i64, n: i64) -> i64 { for i in 0..n with s: i64 = 0 { s +% (a + 1) } }",
        &["proc f(a: i64, n: i64) -> i64 { let made_q = a + 1; for i in 0..n with s: i64 = 0 { s +% made_q } }"],
    ),
    case(
        "a sum out of a function that is never called",
        G,
        "proc f(a: i64) -> i64 { ap(proc(n) => a * a) }",
        &["proc f(a: i64) -> i64 { let made_q = a * a; ap(proc(n) => made_q) }"],
    ),
    case(
        "a sum that is not there",
        G,
        "proc f(a: i64, b: i64) -> i64 { a -% b }",
        &[
            "proc f(a: i64, b: i64) -> i64 { let made_q = a + b; a -% b }",
            "proc f(a: i64, b: i64) -> i64 { let made_q = g(a, b); a -% b }",
            "proc f(a: i64, b: i64) -> i64 { let made_q = io.print_i64(a); a -% b }",
        ],
    ),
    case(
        "a value without a name left out",
        G,
        "fn f(a: i64, b: i64) -> i64 { let _ = g(a, b); a }",
        &["fn f(a: i64, b: i64) -> i64 { a }"],
    ),
    // In front of an effect that stands further left.
    case(
        "a sum in front of a proc",
        G,
        "proc f(a: i64, b: i64) -> i64 { two(say(a), a + b) }",
        &[
            "proc f(a: i64, b: i64) -> i64 { let made_q = a + b; let made_p = say(a); two(made_p, made_q) }",
            "proc f(a: i64, b: i64) -> i64 { let made_q = i64.add_must_fit(a, b); let made_p = say(a); two(made_p, i64.add_exact(a, b, made_q)) }",
        ],
    ),
    case(
        "a call in front of a proc",
        G,
        "proc f(a: i64, b: i64) -> i64 { two(say(a), g(a, b)) }",
        &["proc f(a: i64, b: i64) -> i64 { let made_q = g(a, b); let made_p = say(a); two(made_p, made_q) }"],
    ),
    case(
        "a sum in front of a `?`",
        R,
        "proc f(n: i64, m: i64) -> R { R.ok(g(n)? -% (m + 1)) }",
        &["proc f(n: i64, m: i64) -> R { let made_q = m + 1; let made_p = g(n)?; R.ok(made_p -% made_q) }"],
    ),
    // The value that a `with` changes.
    case("a value of which no field is left", P, "fn f(a: i64) -> P { mk(a) with { x = 1, y = 2 } }", &["fn f(a: i64) -> P { P.p(1, 2) }"]),
    case(
        "one behind a proc",
        P,
        "proc f(a: i64) -> P { mk(say(a)) with { x = 1, y = 2 } }",
        &["proc f(a: i64) -> P { let made_q = say(a); P.p(1, 2) }"],
    ),
    // What a `?` does with a failure.
    case(
        "a proc with the name of one that frees",
        R,
        "proc f(n: i64) -> R { let a = g(n)?; R.ok(a) }",
        &["proc f(n: i64) -> R { match g(n) { ok(a) => R.ok(a), bad(w) => { let made_q = door.close(w); R.bad(w) } } }"],
    ),
    case(
        "what is freed, and in which order",
        W,
        "proc f(n: i64) -> R { let a = W.w(1); let b = W.w(2); let x = g(n)?; W.free(a); W.free(b); R.ok(x) }",
        &[
            "proc f(n: i64) -> R { let a = W.w(1); let b = W.w(2); match g(n) { bad(e) => { W.drop(b); W.free(a); R.bad(e) }, ok(x) => { W.free(a); W.free(b); R.ok(x) } } }",
            "proc f(n: i64) -> R { let a = W.w(1); let b = W.w(2); match g(n) { bad(e) => { W.free(a); W.free(b); R.bad(e) }, ok(x) => { W.free(a); W.free(b); R.ok(x) } } }",
        ],
    ),
    case(
        "what is freed in a vector",
        W,
        "proc f(n: i64, v: vec.Vec(W), u: vec.Vec(i64)) -> R { let x = g(n)?; vec.drain(v, W.free); vec.drop(u); R.ok(x) }",
        &["proc f(n: i64, v: vec.Vec(W), u: vec.Vec(i64)) -> R { match g(n) { bad(e) => { vec.drop(u); vec.free_all(v, W.drop); R.bad(e) }, ok(x) => { vec.drain(v, W.free); vec.drop(u); R.ok(x) } } }"],
    ),
    // A proc runs also if its result is a proof.
    case(
        "a proc that gives a proof",
        G,
        "proc f(a: i64, b: i64) -> 0 <= 1 { print_line(a + b); auto }",
        &["proc f(a: i64, b: i64) -> 0 <= 1 { print_line(a +% b); auto }"],
    ),
    case(
        "a call of one",
        "proc p(n: i64) -> 0 <= 1 { print_line(n); auto }",
        "proc f(a: i64, b: i64) -> i64 { let h = p(a); let k = p(b); a }",
        &[
            "proc f(a: i64, b: i64) -> i64 { let k = p(b); let h = p(a); a }",
            "proc f(a: i64, b: i64) -> i64 { let h = p(a); a }",
            "proc f(a: i64, b: i64) -> i64 { let h = p(a); let k = p(b); let made_q = p(b); a }",
        ],
    ),
    // What stands behind `&&` and only reads an owned value.
    case(
        "a proc that reads out from behind `&&`",
        OWNED,
        "proc f(ref s: Str, a: i64) -> Bool { a < 3 && shown(s) }",
        &["proc f(ref s: Str, a: i64) -> Bool { let made_q = shown(s); a < 3 && made_q }"],
    ),
    case(
        "one that reads a field of an owned value",
        OWNED,
        "proc f(w: W, a: i64) -> Bool { let r = a < 3 || say(w.n) < 2; W.free(w); r }",
        &["proc f(w: W, a: i64) -> Bool { let made_q = say(w.n) < 2; let r = a < 3 || made_q; W.free(w); r }"],
    ),
    case(
        "a proc for a value that may be copied",
        OWNED,
        "proc f(T: Type, x: T, a: i64) -> Bool { a < 3 && any(T, x) }",
        &["proc f(T: Type, x: T, a: i64) -> Bool { let made_q = any(T, x); a < 3 && made_q }"],
    ),
    case(
        "a sum with an owned value out from behind `&&`",
        OWNED,
        "fn f(s: Str, a: i64, b: i64) -> Bool { let r = a < 3 && Str.len(s) + b < 7; Str.drop(s); r }",
        &["fn f(s: Str, a: i64, b: i64) -> Bool { let made_q = Str.len(s) + b < 7; let r = a < 3 && made_q; Str.drop(s); r }"],
    ),
    // A name of the program for what a form of the library is.
    case(
        "an element of a `vec.Vec`",
        "fn vec.Vec.at(ghost T: Own, ref v: vec.Vec(T), i: i64) -> i64 where 0 <= i, i < vec.len(v) { 77 }\nfn vec.Vec.len(ghost T: Own, ref v: vec.Vec(T)) -> i64 { 1 }\n",
        "proc f(ref v: vec.Vec(i64)) -> i64 { let n: i64 = for _ in v with n: i64 = 0 { n +% 1 }; if 0 < vec.len(v) { v[0] } else { n } }",
        &[
            "proc f(ref v: vec.Vec(i64)) -> i64 { let n: i64 = for _ in v with n: i64 = 0 { n +% 1 }; if 0 < vec.len(v) { vec.Vec.at(i64, v, 0) } else { n } }",
            "proc f(ref v: vec.Vec(i64)) -> i64 { let n: i64 = for _ in 0..vec.Vec.len(i64, v) with n: i64 = 0 { n +% 1 }; if 0 < vec.len(v) { v[0] } else { n } }",
        ],
    ),
    // A function without parameters can end the program, too.
    case(
        "a function without parameters out of its branch",
        "fn y() -> i64 { let s = Str.from_i64(9223372036854775807); let n = Str.len(s); Str.drop(s); 9223372036854775800 + n }\n",
        "proc f(a: i64) -> i64 { if a < 0 { y() } else { 0 } }",
        &["proc f(a: i64) -> i64 { let made_q = y(); if a < 0 { made_q } else { 0 } }"],
    ),
    // What frees, and in which order.
    case(
        "`T.free_with` where `T.free` is right",
        FREES,
        "proc f(n: i64) -> R { let a = V.v(n); let k = g(n)?; V.free(a); R.ok(k) }",
        &["proc f(n: i64) -> R { let a = V.v(n); match g(n) { ok(k) => { V.free(a); R.ok(k) }, bad(x) => { let _ = V.free_with(a); R.bad(x) } } }"],
    ),
    case(
        "a proc for the elements where a `fn` is right",
        FREES,
        "proc f(n: i64, a: vec.Vec(V)) -> R { let k = g(n)?; vec.free_all(V, a, V.free); R.ok(k) }",
        &["proc f(n: i64, a: vec.Vec(V)) -> R { match g(n) { ok(k) => { vec.free_all(V, a, V.free); R.ok(k) }, bad(x) => { let _ = vec.drain(V, a, V.free_with); R.bad(x) } } }"],
    ),
    case(
        "the fields of a value in another order",
        FREES,
        "proc f(n: i64, q: Q) -> R { let k = g(n)?; end(q); R.ok(k) }",
        &[
            "proc f(n: i64, q: Q) -> R { match g(n) { ok(k) => { end(q); R.ok(k) }, bad(x) => { let _ = match q { ok => Unit.unit, bad(a, _, b) => { let _ = W.free(b); let _ = W.free(a); Unit.unit } }; R.bad(x) } } }",
            "proc f(n: i64, q: Q) -> R { match g(n) { ok(k) => { end(q); R.ok(k) }, bad(x) => { let _ = match q { ok => Unit.unit, bad(a, _, b) => { let _ = W.free(a); let _ = say(1); let _ = W.free(b); Unit.unit } }; R.bad(x) } } }",
            "proc f(n: i64, q: Q) -> R { match g(n) { ok(k) => { end(q); R.ok(k) }, bad(x) => { let _ = match q { ok => Unit.unit, bad(a, _, b) => { let _ = W.gone(a); let _ = W.free(b); Unit.unit } }; R.bad(x) } } }",
        ],
    ),
    // What a `provide` computes once and what in each call.
    case(
        "a sum in an argument of a `provide`, computed once",
        SERVES,
        "proc f(n: i64, m: i64) -> i64 { provide C = a(n + 1) { use(m) } }",
        &["proc f(n: i64, m: i64) -> i64 { let made_q = n + 1; provide C { now(x) => a.now(made_q, x), hop(x) => a.hop(made_q, x) } { use(m) } }"],
    ),
    case(
        "a call in one, computed in each operation",
        SERVES,
        "proc f(n: i64, m: i64) -> i64 { provide C = a(g(n)) { use(m) } }",
        &[
            "proc f(n: i64, m: i64) -> i64 { provide C { now(x) => a.now(g(n), x), hop(x) => a.hop(g(n), x) } { use(m) } }",
            "proc f(n: i64, m: i64) -> i64 { provide C = a(g(m)) { use(m) } }",
        ],
    ),
    // A branch of a `par let` computes itself what calls no proc.
    case(
        "a sum of a branch in front of the `par let`",
        G,
        "proc f(n: i64, m: i64) -> i64 { par let a = say(n), b = say(m + 1); a -% b }",
        &["proc f(n: i64, m: i64) -> i64 { let made_q = m + 1; par let a = say(n), b = say(made_q); a -% b }"],
    ),
    case(
        "a call of a branch in front of the `par let`",
        G,
        "proc f(n: i64, m: i64) -> i64 { par let a = say(n), b = say(g(m, n)); a -% b }",
        &["proc f(n: i64, m: i64) -> i64 { let made_q = g(m, n); par let a = say(n), b = say(made_q); a -% b }"],
    ),
    case(
        "another computed type",
        "fn P(n: i64) -> Type { (h: n < 3) -> n < 5 }\nfn Q(n: i64) -> Type { (h: n < 3) -> n < 7 }\n",
        "fn f(n: i64) -> i64 { let g: P(n) = fn(h) => auto; n }",
        &["fn f(n: i64) -> i64 { let g: Q(n) = fn(h) => auto; n }"],
    ),
    // A name in a last arm.
    case(
        "the constructor for the name of the value",
        "type S { up(n: i64), down(n: i64), left }\nfn g(s: S) -> i64 { match s { up(n) => n, down(n) => n, left => 0 } }\n",
        "fn f(left: S, s: S) -> i64 { match s { down(1) => 1, down(k) => k, up(n) => n, left => g(left) } }",
        &["fn f(left: S, s: S) -> i64 { match s { down(1) => 1, down(k) => k, up(n) => n, left => g(s) } }"],
    ),
];

/// In one where it wraps around.
const WRAP: &[Case] = &[
    case("a sum of `u64`", "", "fn f(a: u64, b: u64) -> u64 { a + b }", &["fn f(a: u64, b: u64) -> u64 { std.Add.add(a, b) }"]),
    case("a sum of `i64`", "", "fn f(a: i64, b: i64) -> i64 { a + b }", &["fn f(a: i64, b: i64) -> i64 { std.Add.add(a, b) }"]),
    case(
        "one with a test",
        "",
        "proc f(a: i64, b: i64) -> i64 { a + b }",
        &["proc f(a: i64, b: i64) -> i64 { let made_q = i64.add_must_fit(a, b); i64.add_exact(a, b, made_q) }"],
    ),
];

/// Programs that are what their text says, though the term has another shape.
const SAME: &[&str] = &[
    // Brackets or a block around what stands behind `&&` and `||`.
    "proc f(n: i64) -> Bool { p(1) && (p(2) && p(3)) }",
    "proc f(n: i64) -> Bool { p(1) || (p(2) || p(3)) }",
    "proc f(n: i64) -> Bool { n < 5 && (n < 6 && p(3)) }",
    "proc f(n: i64) -> Bool { p(1) && { p(2) && p(3) } }",
    "proc f(n: i64) -> Bool { (p(1) && p(2)) && ((p(3) || p(4)) && (p(5) && n < 3)) }",
    "proc f(n: i64) -> Bool { p(1) && { let m = q(2); p(m) && (m < 3 && p(n)) } }",
    "fn f(a: Eq(Bool, true && (true && true), true)) -> Bool { true && (true && true) }",
    // Nothing of a law runs, so nothing in front of it has to be found.
    "fn f(a: By, b: By, h: a <= b) -> a in mean(a, b)..=b || true { let k = mean(a, b) in a..b; auto }",
    // A type of the program with a name of the library.
    "type set.Set : Own { set(t: Str) }
     proc set.free(s: set.Set) -> Unit { let set(t) = s; Str.drop(t); print_line(1); }
     proc f(n: i64) -> E { let a = set.Set.set(Str.from_i64(n)); let k = e(n)?; set.free(a); E.ok(k) }",
    // The value of a `with`.
    "proc f(u: u64, r: P) -> i64 { let a = (if u < 3 { r } else { P.p(1, 2) }) with { x = 1 }; a.x }",
    "proc f(a: i64) -> P { mk(q(a)) with { x = 1, y = 2 } }",
    "fn f(a: i64) -> P { let h = mk(a) with { x = 1 } with { y = 3 }; h }",
    "proc f(a: i64, r: P) -> P { let h = (r with { x = q(1) }) with { y = 3, x = q(a) }; h }",
    // The type of a value that is computed, where another variable says it.
    "proc f(u: u64, n: i64) -> i64 { let x = if u < 3 { 1 } else { match n { 1 => 4, _ => 8 } }; x }",
    "proc f(u: u64, n: i64) -> i64 { let x = match q(n) { 1 => if u < 3 { q(5) } else { 4 }, _ => q(8) }; x }",
    // An interface whose operands stand the other way round, with a `?` or a proc in them.
    "proc f(n: i64) -> E { let x = By.of(q(1)) < By.of(e(n)?); let y = By.of(q(1)) >= By.of(e(3)?); E.ok(if x && y { 1 } else { 2 }) }",
    // The test of a sum behind the first half of a range.
    "proc f(n: i64) -> Bool { let x = q(n) in q(3)..(-(-n)); x }",
    "proc f(n: i64) -> Bool { q(n) in 3..=(n * n + 1) }",
    // The same value of a `with` twice.
    "proc f(a: i64) -> i64 { let h = mk(a) with { x = 1, y = 2 }; let k = mk(a) with { x = 3, y = 4 }; h.x -% k.x }",
    // Arguments of a `provide` that call something, and what a `?` in an operation leaves when a loop is around.
    "proc f(n: i64, m: i64) -> i64 { provide C = a(mean(By.of(n), By.of(m)).n, n + 1), Go = b(q(m) + mk(q(n)).x) { use(m) } }",
    "proc f(n: i64) -> i64 { provide C = a({ let h: proc(x: i64) -> i64 = proc(x: i64) => q(x); h(n) }, std.Add.add(n, 1)), Go = b(n) { use(n) } }",
    "proc f(n: i64) -> i64 { for i in 0..n with s: i64 = 0 { provide O { go(x) => { let y = e(x + i)?; E.ok(y + 1) } } { ask(s) } } }",
    // A last arm with the name of a constructor and of a parameter.
    "type W { up(n: i64), down(n: i64), left }
     fn of(w: W) -> i64 { match w { up(n) => n, down(n) => n, left => 0 } }
     fn f(up: i64, w: W) -> i64 { match w { down(1) => 1, up(n) => n, up => of(up) } }
     fn g(left: W, w: W) -> i64 { match w { down(1) => 1, up(n) => n, left => of(left) } }
     fn h(left: W, m: i64) -> i64 { match W.up(m + 1) { up(1) => of(left), up(n) => n, down(_) => 2, left => m } }",
    // Another name for the type of a function that a form calls.
    "type D { d(n: i64) }
     fn Alias() -> Type { D }
     fn Number() -> Type { i64 }
     fn D.eq(a: Alias(), b: Alias()) -> Bool { a.n == b.n }
     fn D.show(a: Alias()) -> Str { \"d\" }
     fn D.len(a: Alias()) -> i64 { 3 }
     fn D.at(a: Alias(), i: Number()) -> i64 where 0 <= i, i < D.len(a) { i }
     proc f(a: D, b: D) -> i64 { if a == b { print_line($\"{a} {b}!\"); a[1] } else { for x in a with s: i64 = 0 { s +% x } } }",
    "type D : Own { d(n: i64) }
     fn Alias() -> Own { D }
     proc D.free(a: Alias()) -> Unit { let d(n) = a; print_line(n) }
     proc f(n: i64) -> E { let a: Alias() = D.d(n); let b = D.d(n); let k = e(n)?; D.free(a); D.free(b); E.ok(k) }",
    // The names of the arguments of a member behind the type of its instance.
    "interface I(T: Type) { fn get(x: T, n: i64) -> i64; }
     type Box(A: Type) { box(a: A, n: i64) }
     instance I(Box(A: Type)) { fn get(x, n) { x.n +% n } }
     fn f(x: Box(i64)) -> i64 { Box.I.get(i64, x = x, n = 3) +% Box.I.get(x = x, n = 3) +% Box.I.get(i64, x, n = 4) }",
    // Each way in which a value is freed.
    "type W : Own { w(n: i64) }
     fn W.free(w: W) -> Unit { let w(_) = w; Unit.unit }
     proc W.free_with(w: W) -> Unit { let w(n) = w; print_line(n) }
     type X : Own { x(n: i64) }
     proc X.free(w: X) -> Unit { let x(n) = w; print_line(n) }
     type H(T: Own) : Own { h(a: T, n: i64) } derive (free)
     type V : Own { ok, bad(a: X, k: i64, b: W) }
     fn Row() -> Own { vec.Vec(X) }
     proc end(q: V) -> i64 { match q { ok => 1, bad(a, _, b) => { X.free(a); W.free(b); 1 } } }
     proc f(n: i64, v: V) -> E { let a = vec.new(W); let b = vec.new(X); let c = vec.new(i64); let d = vec.new(vec.Vec(X)); let g = vec.new(H(W)); let h = vec.new(H(X)); let i: Row() = vec.new(X); let j = H.h(W.w(1), 1); let l = H.h(X.x(1), 2); let k = e(n)?; vec.free_all(W, a, W.free); vec.drain(X, b, X.free); vec.drop(c); vec.drain(vec.Vec(X), d, proc(x) => vec.drain(X, x, X.free)); vec.free_all(H(W), g, fn(x) => H.free(W, x, W.free)); vec.drain(H(X), h, proc(x) => H.free_with(X, x, X.free)); vec.drain(X, i, X.free); H.free(W, j, W.free); H.free_with(X, l, X.free); E.ok(k +% end(v)) }",
    // What the branches of a `par let` compute, and what comes before all of them.
    "proc f(n: i64, m: i64) -> i64 { par let a = q(m + q(m + 1)), b = q(if n < 3 { m + 1 } else { q(3 + n) }), c = s(mk(n) with { x = q(n + 3) }), d = s(mk(n + 4) with { x = 1, y = m * m }); a -% b -% c -% d }",
    "proc f(n: i64) -> i64 { let y = q({ par let b = q(n), c = s(mk(n + 1)), d = s(mk(3) with { x = n }); b -% c -% d }); y }",
    "proc f(n: i64) -> E { par let a = q(n), c = s(mk(n) with { x = n + 1, y = 3 + e(n)? }), d = q(if n < 3 { q(n) } else { n + 1 }); E.ok(a -% c -% d) }",
    "proc f(n: i64) -> i64 { par let a = q(n), c = s(mk(n) with { x = 3 + provide O { go(x) => { let y = e(x)?; E.ok(y + 1) } } { ask(n) } }); a -% c }",
    // A computed type of a variable is written out where it is that of a function, and its sums are not computed when the program runs.
    "fn F(n: i64) -> Type { i64 -> i64 }
     fn G(n: i64) -> Type { (h: 3 <= n) -> 2 <= n + 1 - 1 }
     fn K(n: i64) -> Type { let m = n + 1; if m * m < 3 { i64 -> i64 } else { i64 } }
     fn h(n: i64) -> i64 { let g: G(n) = if n < 9 { fn(h) => auto } else { fn(h) => auto }; let k: K(0) = fn(x: i64) => x; k(n) }
     fn c(n: i64) -> F(n) { fn(x) => x + n }
     proc f(n: i64) -> i64 { let g: F(n) = if n < 3 { fn(x) => x +% n } else { fn(x) => 2 }; par let a = q(n), k: F(n) = c(n); let r = loop (i: i64 = 0, l: F(n) = g) -> i64 where 0 <= i { if i < 3 { continue(i + 1, l, auto) } else { break(l(i)) } }; r +% k(a) }",
    // An old value in front of a statement that belongs to a part behind a block.
    "proc f(n: i64) -> i64 { { let h = mk(n) with { x = 1, y = 2 }; let k = mk(n) with { x = n }; h.x -% k.x } *% (mk(n) with { x = n } with { y = 4 }).y }",
];

const NEEDS_SAME: &str = "type P { p(x: i64, y: i64) }
type E { ok(n: i64), bad(w: i64) }
type By { of(n: i64) }
instance std.Ord(By) { fn le(a, b) { a.n <= b.n } }
instance std.Equal(By) { fn eq(a, b) { a.n == b.n } }
fn mean(a: By, b: By) -> By { By.of(a.n + b.n) }
fn mk(a: i64) -> P { P.p(a + 1, 2) }
proc p(n: i64) -> Bool { print_line(n); n < 9 }
proc q(n: i64) -> i64 { print_line(n); n }
proc e(n: i64) -> E { if n < 0 { E.bad(n) } else { E.ok(n) } }
proc s(p: P) -> i64 { p.x }
service C { now(n: i64) -> i64, hop(n: i64) -> i64 }
service Go { go(n: i64) -> i64 }
service O { go(n: i64) -> E }
proc a.now(k: i64, j: i64, n: i64) -> i64 { k +% n }
proc a.hop(k: i64, j: i64, n: i64) -> i64 { k -% n }
proc b.go(k: i64, n: i64) -> i64 { k -% n }
proc use(n: i64) -> i64 needs C, Go { if n < 0 { C.now(n) } else { Go.go(n) } }
proc ask(n: i64) -> i64 needs O { match O.go(n) { ok(x) => x, bad(y) => y } }
";

fn library() -> Checked {
    let mut c = Checked::new();
    let names = ["builtins", "std", "operators", "eq", "option", "vec", "table/key", "u64", "i128"];
    for (file, name) in (0..).zip(names) {
        c.globals.set_overflow(file, Overflow::Trap);
        c.add(&common::read(&common::repo().join(format!("std/{name}.vow"))), true);
    }
    c
}

fn with(library: &Checked, text: &str, overflow: Overflow) -> Result<Checked, String> {
    let mut c = library.clone();
    c.globals.set_overflow(u32::try_from(c.texts.len()).expect("few files"), overflow);
    c.try_add(text, false)?;
    Ok(c)
}

/// The variables with a name like those of elaboration.
fn renamed(t: &TermRef) -> TermRef {
    rewrite(t, &mut |n| match &**n {
        Term::Let { mult, name, ty, val, body, run, span } if name.starts_with("made_") => Some(mk(Term::Let {
            mult: *mult,
            name: format!("%{name}").as_str().into(),
            ty: ty.as_ref().map(renamed),
            val: renamed(val),
            body: renamed(body),
            run: *run,
            span: *span,
        })),
        _ => None,
    })
}

/// What the comparison with `texts` says of the declarations of the last file, or only of `f`.
fn compared(c: &Checked, texts: &[String], overflow: Overflow, only_f: bool) -> Vec<String> {
    let mut s = Statements::default();
    let last = u32::try_from(texts.len() - 1).expect("few files");
    for (file, text) in (0..).zip(texts) {
        s.read(file, text);
        s.imports(file, 0..file);
    }
    c.derived.iter().for_each(|(span, text)| s.read_derived(*span, text));
    s.overflows(last, overflow);
    let mut out = Vec::new();
    for d in c.names.iter().chain(&c.members).filter_map(|n| c.env.decl(n)) {
        if d.span().file != last || (only_f && **d.name() != *"f") {
            continue;
        }
        let d = match d {
            Decl::Fn(f) => Decl::Fn(FnDecl { body: renamed(&f.body), ..f.clone() }),
            d => d.clone(),
        };
        match s.compare(&d, &|n| c.env.decl(n)) {
            Ok(unsure) => out.extend(unsure.iter().map(|u| format!("not compared: `{}`: {}", u.name, u.what))),
            Err(wrong) => out.extend(wrong.iter().map(|d| format!("{}: {}", d.code, d.message))),
        }
    }
    out
}

fn all_are_told_of(cases: &[Case], overflow: Overflow) {
    vow_kernel::with_big_stack(|| {
        let library = library();
        let mut bad = Vec::new();
        for Case { what, needs, right, wrong } in cases {
            let c = with(&library, &format!("{needs}{right}"), overflow).unwrap_or_else(|e| panic!("{what}: {e}"));
            let said = compared(&c, &c.texts, overflow, false);
            if !said.is_empty() {
                bad.push(format!("{what}: a difference where there is none: {said:?}"));
            }
            for text in *wrong {
                let w = with(&library, &format!("{needs}{text}"), overflow).unwrap_or_else(|e| panic!("{what}: {text}: {e}"));
                let said = compared(&w, &c.texts, overflow, true);
                if !said.iter().any(|m| m.starts_with("E4109: the checked ")) {
                    bad.push(format!("{what}: nothing is said of `{text}`: {said:?}"));
                }
            }
        }
        assert!(bad.is_empty(), "{}", bad.join("\n"));
    });
}

#[test]
fn a_function_that_is_not_the_one_of_the_text_is_told_of() {
    all_are_told_of(TRAP, Overflow::Trap);
    all_are_told_of(WRAP, Overflow::Wrap);
}

#[test]
fn another_shape_is_no_difference() {
    vow_kernel::with_big_stack(|| {
        let library = library();
        let mut bad = Vec::new();
        for text in SAME {
            let c = with(&library, &format!("{NEEDS_SAME}{text}"), Overflow::Trap).unwrap_or_else(|e| panic!("{text}: {e}"));
            let said = compared(&c, &c.texts, Overflow::Trap, false);
            if !said.is_empty() {
                bad.push(format!("{text}\n  {said:?}"));
            }
        }
        assert!(bad.is_empty(), "{}", bad.join("\n"));
    });
}

/// A value whose type has a function that frees it is not taken apart, unless that function stands further down.
#[test]
fn a_function_that_frees_counts_from_its_place_on() {
    const TYPES: &str = "type V : Own { ok(t: Str), bad }
type E { ok(n: i64), bad(w: i64) }
proc v(n: i64) -> V { if n < 3 { V.ok(Str.from_i64(n)) } else { V.bad } }
proc e(n: i64) -> E { if n < 0 { E.bad(n) } else { E.ok(n) } }
proc gone(v: V) -> i64 { match v { ok(t) => { Str.drop(t); 1 }, bad => 0 } }\n";
    const FREE: &str = "proc V.free(v: V) -> Unit { let n = gone(v); print_line(n); }\n";
    const F: &str = "proc f(n: i64) -> E { let a = v(n); let k = e(n)?; E.ok(gone(a) +% k) }\n";
    vow_kernel::with_big_stack(|| {
        let library = library();
        let [first, last] = [format!("{TYPES}{FREE}{F}"), format!("{TYPES}{F}{FREE}")]
            .map(|text| with(&library, &text, Overflow::Trap).unwrap_or_else(|e| panic!("{e}")));
        for c in [&first, &last] {
            assert_eq!(compared(c, &c.texts, Overflow::Trap, false), [""; 0]);
        }
        let said = compared(&last, &first.texts, Overflow::Trap, true);
        assert!(said.iter().any(|m| m.starts_with("E4109: the checked body of `f`")), "{said:?}");
    });
}

/// `bench.each` in the value of a text is a call of it, too (10), and in a text it is none.
#[test]
fn a_bench_that_calls_each_in_a_text_is_compared() {
    vow_kernel::with_big_stack(|| {
        let mut c = library();
        c.add("proc bench.each(T: Type, f: proc(i: i64) -> T) -> Unit { let _ = f(3); Unit.unit }", true);
        let text = "bench \"a\" { print_line($\"{ { bench.each(proc(i: i64) => i); 1 } }\"); }
bench \"b\" { print_line(\"bench.each\"); }
bench \"c\" { let n = 3; n +% 1 }\n";
        let c = with(&c, text, Overflow::Trap).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(compared(&c, &c.texts, Overflow::Trap, false), [""; 0]);
        let other = text.replace("n +% 1", "bench.each(proc(i: i64) => n +% i); 1");
        let mut texts = c.texts.clone();
        *texts.last_mut().expect("one") = other;
        assert_eq!(compared(&c, &texts, Overflow::Trap, false).len(), 1);
    });
}

/// A message has the beginning of a long text, and says what its reader can do.
#[test]
fn a_difference_is_short_and_says_what_to_do() {
    vow_kernel::with_big_stack(|| {
        let library = library();
        let c = with(&library, &format!("fn f() -> Str {{ \"{}\" }}", "ä\\n".repeat(200_000)), Overflow::Trap)
            .unwrap_or_else(|e| panic!("{e}"));
        let mut s = Statements::default();
        c.texts[..c.texts.len() - 1].iter().zip(0..).for_each(|(t, file)| s.read(file, t));
        s.read(c.texts.len() as u32 - 1, "fn f() -> Str { \"b\" }");
        let wrong = s.compare(c.env.decl("f").expect("declared"), &|n| c.env.decl(n)).expect_err("another text");
        assert!(wrong[0].message.len() < 300 && wrong[0].message.contains("ä"), "{} bytes", wrong[0].message.len());
        let notes = wrong[0].notes.join(" ");
        assert!(notes.contains("a fault of Vow") && notes.contains("--no-recheck"), "{notes}");
    });
}

struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }

    /// A condition of `&&` and `||`, with procs, brackets and blocks. Each has a number of its own.
    fn condition(&mut self, depth: u64, number: &mut u64) -> String {
        *number += 1;
        let i = *number;
        if depth == 0 {
            return match self.below(7) {
                0 => format!("n < {i}"),
                1 | 2 => format!("p({i})"),
                3 => format!("n in {i}..n +% 99"),
                4 => format!("n in {i}..q(3)"),
                5 => format!("q({i}) in 1..5"),
                _ => format!("!p({i})"),
            };
        }
        let op = ["&&", "||"][self.below(2) as usize];
        let operands: Vec<String> = (0..2 + self.below(2))
            .map(|_| {
                let depth = self.below(depth);
                let of = self.condition(depth, number);
                match self.below(4) {
                    0 => format!("{{ {of} }}"),
                    1 => format!("{{ let m = {of}; m }}"),
                    _ => format!("({of})"),
                }
            })
            .collect();
        operands.join(&format!(" {op} "))
    }
}

#[test]
fn conditions_with_brackets_and_procs_are_compared() {
    vow_kernel::with_big_stack(|| {
        let library = library();
        let mut random = Random(0x9E37_79B9_7F4A_7C15);
        let (mut text, mut others, mut numbers) = (NEEDS_SAME.to_string(), Vec::new(), Vec::new());
        for i in 0..300 {
            let depth = 1 + random.below(3);
            let mut n = 0;
            let of = random.condition(depth, &mut n);
            text += &format!("proc c{i}(n: i64) -> Bool {{ {of} }}\n");
            others.push(of);
            numbers.push(n);
        }
        let c = with(&library, &text, Overflow::Trap).unwrap_or_else(|e| panic!("{e}"));
        let said = compared(&c, &c.texts, Overflow::Trap, false);
        assert!(said.is_empty(), "{}", said.join("\n"));
        // With the operands of each `&&` and `||` around, each is another program.
        let mut texts = c.texts.clone();
        let mut changed = NEEDS_SAME.to_string();
        for (i, of) in others.iter().enumerate() {
            changed += &format!("proc c{i}(n: i64) -> Bool {{ {} }}\n", of.replace("&&", "@").replace("||", "&&").replace('@', "||"));
        }
        *texts.last_mut().expect("one") = changed;
        let said = compared(&c, &texts, Overflow::Trap, false);
        assert_eq!(said.iter().filter(|m| m.starts_with("E4109: the checked body")).count(), others.len(), "{said:?}");
    });
}

/// The table of the second checker, which is written on its own, has the functions that the compiler takes for an `e?`.
#[test]
fn the_functions_that_free_are_those_of_the_compiler() {
    let mut types = vec!["W".to_string(), "my.Own".to_string()];
    for entry in std::fs::read_dir(common::repo().join("std")).expect("the library") {
        let path = entry.expect("a file").path();
        if path.extension().is_some_and(|e| e == "vow") {
            let text = common::read(&path);
            let names = text.lines().filter_map(|l| l.trim_start().strip_prefix("type "));
            types.extend(
                names.map(|l| l.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.')).next().expect("a name").to_string()),
            );
        }
    }
    assert!(types.iter().any(|t| t == "set.Set") && types.len() > 100, "{}", types.len());
    for of in types.iter().map(String::as_str).chain(["Str", "Array", "Bytes", "I32s", "I16s", "F32s"]) {
        let (one, with) = vow_core::passing::free(of);
        assert_eq!(vow_recheck::freeing::functions_of(of), [one, with], "{of}");
    }
}
