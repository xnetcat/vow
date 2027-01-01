//! Functions as arguments (docs/LANGUAGE.md 5.5), run on all three targets with leak
//! checks.

mod common;

use common::*;

const VEC: &str = "std/vec.vow";

const TOOLS: &str = r#"
fn count_if(ghost T: Own, ref v: vec.Vec(T), keep: (ref x: T) -> Bool, i: i64, n: i64,
            ghost lo: Eq(Bool, 0 <= i, true)) -> i64 decreases vec.len(T, v) - i {
  if i < vec.len(T, v) with h {
    let more = if keep(vec.at(T, v, i, lo, h)) { n + 1 } else { n };
    count_if(T, v, keep, i + 1, more, auto)
  } else { n }
}
proc each(ghost T: Own, ref v: vec.Vec(T), run: proc(i: i64, ref x: T) -> Unit) -> Unit {
  let n = vec.len(T, v);
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = auto) -> Unit {
    if i < n with h { run(i, vec.at(T, v, i, lo, h)); continue(i + 1, auto) } else { break(Unit.unit) }
  }
}
// Empties a vector from the end, giving each element away.
proc drain(ghost T: Own, v: vec.Vec(T), take: proc(x: T) -> Unit) -> Unit {
  loop (v: vec.Vec(T) = v) -> Unit {
    if 0 < vec.len(T, v) with h {
      match vec.pop(T, v, h) { taken(rest, x) => { take(x); continue(rest) } }
    } else {
      ghost let nn = vec.len_nonneg(T, v);
      break(vec.free(T, v, auto))
    }
  }
}
proc build(ghost T: Own, n: i64, make: proc(i: i64) -> T) -> vec.Vec(T) {
  loop (i: i64 = 0, v: vec.Vec(T) = vec.new(T)) -> vec.Vec(T) {
    if i < n { let x = make(i); continue(i + 1, vec.push(T, v, x)) } else { break(v) }
  }
}
"#;

fn run(src: &str) -> (String, i64) {
    let src = format!("{TOOLS}{src}");
    run_all_files(&[VEC, &src])
}

fn fails(src: &str, code: &str) -> vow_core::Diag {
    let env = check_files(&[src]).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    match vow_lower::lower(&env) {
        Ok(_) => panic!("expected {code}"),
        Err(d) => {
            assert!(d.iter().all(|d| d.code == code), "expected {code}, got {d:#?}");
            d[0].clone()
        }
    }
}

#[test]
fn over_vectors_of_strings_and_numbers() {
    let (out, code) = run(r#"
proc free_str(s: Str) -> Unit { Str.drop(s) }
proc main() -> i64 {
  let v = build(Str, 5, proc(i: i64) => std.push_i64("n", i * 7));
  each(Str, v, proc(i: i64, ref s: Str) => { io.print_i64(i); io.print_str(s) });
  let limit = 2;
  let long = count_if(Str, v, fn(ref s: Str) => limit < Str.len(s), 0, 0, auto);
  drain(Str, v, free_str);
  let w = build(i64, 4, proc(i: i64) => i * i);
  let small = count_if(i64, w, fn(x: i64) => x < 5, 0, 0, auto);
  drain(i64, w, io.print_i64);
  (long * 10) + small
}
"#);
    assert_eq!(out, "0\nn01\nn72\nn143\nn214\nn289\n4\n1\n0\n");
    assert_eq!(code, 33);
}

/// A lambda holds values of every shape: a word, a `Bool`, a value of several words, another
/// function and what that one holds. The same lambda runs with other values.
#[test]
fn captures() {
    let (out, code) = run(r#"
type P { mk(a: i64, b: Bool, c: i64) }
fn apply(f: (x: i64) -> i64, x: i64) -> i64 { f(x) }
fn twice(f: (x: i64) -> i64, x: i64) -> i64 { apply(fn(y: i64) => f(f(y)), x) }
fn shifted(p: P, k: i64, x: i64) -> i64 {
  let g = fn(y: i64) => if p.b { y + p.a } else { y - p.c };
  twice(g, x) + apply(fn(z: i64) => g(z) * k, 1)
}
proc main() -> i64 {
  io.print_i64(shifted(P.mk(3, true, 100), 2, 10));
  io.print_i64(shifted(P.mk(3, false, 100), 1000, 10));
  let h = fn(x: i64) => x * 3;
  let same = h;
  same(h(2))
}
"#);
    // 10 + 3 + 3 + (1 + 3) * 2; 10 - 200 + (1 - 100) * 1000
    assert_eq!(out, "24\n-99190\n");
    assert_eq!(code, 18);
}

/// Every kind of thing with a name may be passed.
#[test]
fn names_of_functions() {
    let (out, _) = run(r#"
type Pair(A: Type, B: Type) { mk(a: A, b: B) }
fn pick(f: (x: i64, y: i64) -> Bool, x: i64, y: i64) -> i64 { if f(x, y) { x } else { y } }
fn gt(x: i64, y: i64) -> Bool { y < x }
fn first(ghost A: Type, ghost B: Type, p: Pair(A, B)) -> A { p.a }
fn second(ghost A: Type, ghost B: Type, p: Pair(A, B)) -> B { p.b }
fn both(f: (x: i64, y: i64) -> Pair(i64, i64), g: (p: Pair(i64, i64)) -> i64) -> i64 { g(f(4, 9)) }
fn swap(x: i64, y: i64) -> Pair(i64, i64) { Pair.mk(i64, i64, y, x) }
proc say(f: proc(x: i64) -> Unit) -> Unit { f(77) }
proc loud(x: i64) -> Unit { io.print_i64(x); io.print_i64(x) }
fn quiet(x: i64) -> Unit { Unit.unit }
proc drop_with(ghost T: Own, x: T, free: proc(x: T) -> Unit) -> Unit { free(x) }
proc look_at(ghost T: Own, ref x: T, look: proc(ref x: T) -> Unit) -> Unit { look(x) }
proc show_len(ghost T: Own, ghost n: i64, ref v: vec.Vec(T)) -> Unit { io.print_i64(vec.len(T, v)) }
fn neq(x: i64, y: i64, eq: (x: i64, y: i64) -> Bool) -> Bool { if eq(x, y) { false } else { true } }
proc main() -> i64 {
  io.print_i64(pick(i64.lt, 5, 6));
  io.print_i64(pick(gt, 5, 6));
  io.print_i64(both(Pair.mk(i64, i64), first(i64, i64)));
  io.print_i64(both(swap, first(i64, i64)));
  io.print_i64(both(swap, second(i64, i64)));
  say(loud);
  say(quiet);
  say(io.print_i64);
  io.print_i64(if neq(3, 4, i64.eq) { 1 } else { 0 });
  drop_with(Str, "abc", Str.drop);
  let v = vec.push(i64, vec.new(i64), 8);
  look_at(vec.Vec(i64), v, show_len(i64, 5));
  drain(i64, v, io.print_i64);
  0
}
"#);
    assert_eq!(out, "5\n6\n4\n9\n4\n77\n77\n77\n1\n1\n8\n");
}

/// Recursion that passes its functions on: as they are, swapped, or in a lambda that is the
/// same each time. All of these need a bounded number of instances.
#[test]
fn recursion_with_a_function_argument() {
    let (out, _) = run(r#"
fn sum(f: (x: i64) -> i64, n: i64, acc: i64) -> i64 decreases n {
  if 0 < n with h { sum(f, n - 1, acc + f(n)) } else { acc }
}
fn zigzag(f: (x: i64) -> i64, g: (x: i64) -> i64, n: i64, acc: i64) -> i64 decreases n {
  if 0 < n with h { zigzag(g, f, n - 1, acc + f(n)) } else { acc }
}
// The lambda depends on nothing but itself and the numbers it holds.
fn fresh(f: (x: i64) -> i64, n: i64, acc: i64) -> i64 decreases n {
  if 0 < n with h { let k = n * 2; fresh(fn(x: i64) => x + k, n - 1, acc + f(n)) } else { acc }
}
proc main() -> i64 {
  let k = 10;
  io.print_i64(sum(fn(x: i64) => x * k, 100000, 0));
  io.print_i64(zigzag(fn(x: i64) => x, fn(x: i64) => 0 - k, 5, 0));
  io.print_i64(fresh(fn(x: i64) => 0, 4, 0));
  0
}
"#);
    // 5 - 10 + 3 - 10 + 1; f(4) = 0, then 3 + 8, 2 + 6, 1 + 4
    assert_eq!(out, "50000500000\n-11\n24\n");
}

#[test]
fn an_ever_larger_function_is_rejected() {
    let d = fails(
        r#"
fn grow(f: (x: i64) -> i64, n: i64) -> i64 decreases n {
  if 0 < n with h { grow(fn(x: i64) => f(x) + 1, n - 1) } else { f(0) }
}
proc main() -> i64 { grow(fn(x: i64) => x, 3) }
"#,
        "E3013",
    );
    assert!(d.message.contains("`grow`"), "{d:?}");
}

/// Callbacks that print, loop, allocate, call each other and take callbacks themselves.
#[test]
fn procs_that_take_procs() {
    let (out, code) = run(r#"
proc times(n: i64, run: proc(i: i64) -> Unit) -> Unit {
  loop (i: i64 = 0) -> Unit { if i < n { run(i); continue(i + 1) } else { break(Unit.unit) } }
}
// The callback is given a callback.
proc with_printer(k: proc(print: proc(x: i64) -> Unit) -> i64) -> i64 {
  let base = 1000;
  k(proc(x: i64) => io.print_i64(base + x))
}
proc main() -> i64 {
  let step = 10;
  times(2, proc(i: i64) => {
    let low = i * step;
    times(2, proc(j: i64) => {
      io.print_i64(low + j);
      let s = std.push_i64("s", low * j);
      Str.drop(s)
    })
  });
  let total = with_printer(proc(print: proc(x: i64) -> Unit) => {
    print(1);
    times(2, print);
    times(3, proc(i: i64) => if i < 1 { Unit.unit } else { print(i * 100) });
    loop (i: i64 = 0, acc: i64 = 0) -> i64 {
      if i < 4 { print(acc); continue(i + 1, acc + i) } else { break(acc) }
    }
  });
  total
}
"#);
    assert_eq!(out, "0\n1\n10\n11\n1001\n1000\n1001\n1100\n1200\n1000\n1000\n1001\n1003\n");
    assert_eq!(code, 6);
}

/// The result of a callback may be a proof, which does not exist at run time. The callback
/// runs all the same, whatever is done with the result.
#[test]
fn a_callback_that_returns_a_proof_is_called() {
    let (out, _) = run(r#"
proc ask(n: i64, check: proc(i: i64) -> Eq(i64, i, i)) -> Unit {
  let p = check(n);
  check(n + 1);
  Unit.unit
}
proc last(n: i64, check: proc(i: i64) -> Eq(i64, i, i)) -> Eq(i64, n, n) { check(n) }
proc main() -> i64 {
  ask(3, proc(i: i64) => { io.print_i64(i); refl(i64, i) });
  let q = last(9, proc(i: i64) => { io.print_i64(i); refl(i64, i) });
  0
}
"#);
    assert_eq!(out, "3\n4\n9\n");
}

/// Arguments of an erased type do not exist at run time, but their effects do.
#[test]
fn proofs_as_arguments() {
    let (out, code) = run(r#"
proc noisy(i: i64) -> Eq(i64, i, i) { io.print_i64(i); refl(i64, i) }
proc go(f: proc(h: Eq(i64, 1, 1), x: i64) -> i64) -> i64 { let h = noisy(1); f(h, 20) }
fn weigh(f: (x: i64, ghost h: Eq(Bool, x < 10, true)) -> i64) -> i64 { f(3, auto) }
proc main() -> i64 {
  go(proc(h: Eq(i64, 1, 1), x: i64) => x + 1) + weigh(fn(x: i64, ghost h: Eq(Bool, x < 10, true)) => x)
}
"#);
    assert_eq!((out.as_str(), code), ("1\n", 24));
}

/// Values that are owned go in and out of a function argument exactly once.
#[test]
fn owned_values_through_functions() {
    let (out, code) = run(r#"
type Two : Own { mk(a: Str, b: Str) }
fn map(ghost T: Own, ghost U: Own, x: T, f: (x: T) -> U) -> U { f(x) }
fn split(s: Str) -> Two { let t = Str.clone(s); Two.mk(s, t) }
fn longer(ref a: Str, ref b: Str, less: (ref x: Str, ref y: Str) -> Bool) -> Bool { less(b, a) }
proc main() -> i64 {
  let s = map(i64, Str, 42, fn(x: i64) => std.push_i64("x", x));
  let two = map(Str, Two, s, split);
  let l = longer(two.a, two.b, fn(ref x: Str, ref y: Str) => Str.len(x) < Str.len(y));
  io.print_str(two.a);
  let one = map(Two, Str, two, fn(t: Two) => match t { mk(a, b) => { let c = Str.concat(a, b); Str.drop(b); c } });
  io.print_str(one);
  let n = Str.len(one);
  Str.drop(one);
  if l { 100 } else { n }
}
"#);
    assert_eq!((out.as_str(), code), ("x42x42x42", 6));
}

/// Types, proofs and ghost arguments may mention a function that the program also calls.
#[test]
fn functions_in_ghost_code() {
    let (out, _) = run(r#"
type Good(f: (x: i64) -> Bool) { mk(value: i64, ghost ok: Eq(Bool, f(value), true)) }
fn search(f: (x: i64) -> Bool, i: i64, n: i64, d: i64, ghost ok: Eq(Bool, f(d), true),
          ghost lo: Eq(Bool, 0 <= i, true)) -> Good(f) decreases n - i {
  if i < n with h {
    if f(i) with yes { Good.mk(f, i, yes) } else { search(f, i + 1, n, d, ok, auto) }
  } else { Good.mk(f, d, ok) }
}
fn checked(ghost f: (x: i64) -> Bool, x: i64, ghost ok: Eq(Bool, f(x), true)) -> i64 { x }
fn pass(f: (x: i64) -> Bool, i: i64, d: i64, ghost ok: Eq(Bool, f(d), true)) -> i64 {
  match search(f, 0, i, d, ok, auto) { mk(v, good) => checked(f, v, good) }
}
fn always(f: (x: i64) -> i64, ghost law: (x: i64) -> Eq(i64, f(x), 7)) -> i64 { f(1) }
proc main() -> i64 {
  let k = 50;
  io.print_i64(pass(fn(x: i64) => k < x * x, 100, 8, auto));
  io.print_i64(pass(fn(x: i64) => k * 100 < x * x, 10, 80, auto));
  io.print_i64(always(fn(x: i64) => 7, fn(x: i64) => refl(i64, 7)));
  0
}
"#);
    assert_eq!(out, "8\n80\n7\n");
}

/// What cannot be done with a function at run time, each with an error that says so.
#[test]
fn what_a_function_cannot_do() {
    const F: &str = "fn id(x: i64) -> i64 { x }\nfn neg(x: i64) -> i64 { 0 - x }\nfn add3(a: i64, b: i64, c: i64) -> i64 { a + b + c }\nfn call(f: (x: i64) -> i64) -> i64 { f(1) }\n";
    let cases: &[(&str, &str)] = &[
        // Chosen at run time.
        ("fn pick(b: Bool) -> i64 { let f = if b { id } else { neg }; f(1) }\nproc main() -> i64 { pick(true) }", "E3003"),
        ("proc main() -> i64 { call(if 1 < 2 { id } else { neg }) }", "E3003"),
        // Also one whose type is computed. It was an internal error.
        ("fn F(n: i64) -> Type { (x: i64) -> i64 }\nproc main() -> i64 { loop (i: i64 = 0, f: F(1) = id) -> i64 where 0 <= i { if i < 3 { continue(i + 1, f, auto) } else { break(f(i)) } } }", "E3003"),
        // Returned.
        ("fn get(b: Bool) -> (x: i64) -> i64 { id }\nproc main() -> i64 { call(get(true)) }", "E3003"),
        ("fn get(b: Bool) -> (x: i64) -> i64 { id }\nproc main() -> i64 { get(true)(3) }", "E3004"),
        ("fn same(ghost T: Type, x: T) -> T { x }\nproc main() -> i64 { call(same((x: i64) -> i64, id)) }", "E3003"),
        // Stored.
        ("type B { mk(f: (x: i64) -> i64) }\nproc main() -> i64 { match B.mk(id) { mk(f) => f(1) } }", "E3003"),
        ("proc main() -> i64 { let a = Array.new((x: i64) -> i64, 3, id, auto); Array.drop((x: i64) -> i64, 3, a); 0 }", "E3003"),
        // A loop variable.
        ("proc main() -> i64 { loop (f: (x: i64) -> i64 = id) -> i64 { if f(1) < 5 { continue(neg) } else { break(0) } } }", "E3003"),
        // Some of the arguments.
        ("proc main() -> i64 { call(add3(1, 2)) }", "E3004"),
        ("fn two(f: (x: i64, y: i64) -> i64) -> i64 { call(f(1)) }\nproc main() -> i64 { two(i64.add) }", "E3003"),
        // Types that only the caller knows.
        ("fn poly(f: (ghost T: Type, x: T) -> T) -> i64 { f(i64, 1) }\nfn same(ghost T: Type, x: T) -> T { x }\nproc main() -> i64 { poly(same) }", "E3009"),
        // The host cannot pass one.
        ("export fn hook(f: (x: i64) -> i64) -> i64 { f(1) }\nproc main() -> i64 { 0 }", "E3015"),
    ];
    for (src, code) in cases {
        fails(&format!("{F}{src}"), code);
    }
}

/// A type parameter that is given a function type does not smuggle a function through code
/// that the ownership checker saw without knowing.
#[test]
fn a_function_type_for_a_type_parameter() {
    // `f(s)` is a `T`, a type that may be copied. If `T` is a function type, calling it
    // twice would free `s` twice. The checkers refuse to give such a `T`.
    let held = r#"
type Two(T: Type) { mk(a: T, b: T) }
fn dup(ghost T: Type, s: Str, f: (s: Str) -> T) -> Two(T) { let r = f(s); Two.mk(T, r, r) }
proc use(p: Two((x: i64) -> Unit)) -> i64 { 0 }
proc main() -> i64 { use(dup((x: i64) -> Unit, "abc", fn(s: Str) => fn(x: i64) => Str.drop(s))) }
"#;
    // A function that only borrows and comes back would outlive what it borrows, in whatever it is hidden.
    let back = |ty: &str, call: &str| {
        format!(
            r#"
type Has(T: Type) {{ no, has(value: T) }}
type Both {{ both(f: (x: i64) -> i64, n: i64) }}
fn same(ghost T: Type, x: T) -> T {{ x }}
fn wrap(ghost T: Type, x: T) -> Has(T) {{ Has.has(x) }}
fn put(f: (x: i64) -> i64) -> Both {{ Both.both(f, 1) }}
fn made(ghost T: Type, ghost U: Type, x: T, f: (x: T) -> U) -> U {{ f(x) }}
fn f(s: Str) -> i64 {{ let g: {ty} = {call}; Str.drop(s); 0 }}
proc main() -> i64 {{ f("abc") }}
"#
        )
    };
    let add = "fn(x: i64) => x + Str.len(s)";
    let programs = [
        held.to_string(),
        back("(x: i64) -> i64", &format!("same((x: i64) -> i64, {add})")),
        back("Has((x: i64) -> i64)", &format!("wrap((x: i64) -> i64, {add})")),
        back("Both", &format!("put({add})")),
        back("Both", &format!("made((x: i64) -> i64, Both, {add}, put)")),
    ];
    for p in programs {
        let refused = check_files(&[&p]).err().unwrap_or_else(|| panic!("accepted: {p}"));
        assert!(refused.iter().all(|d| d.code == "E2509"), "{p}{refused:#?}");
    }
    // One that borrows nothing may come back.
    check_files(&[&back("(x: i64) -> i64", "same((x: i64) -> i64, fn(x: i64) => x + 1)")]).expect("accepted");
}

/// Code that is generic over `T` cannot see that a `T` keeps a function. The message names the type that is given, as its caller writes it,
/// the call in the generic code because of which it may have none, and what to write instead.
#[test]
fn a_type_that_hides_a_function_is_named() {
    let keep = "fn keep(ghost T: Type, k: (f: (n: i64) -> i64) -> T, use: (x: T) -> i64) -> i64 {\n\
                let m = Str.from_i64(1); let r = k(fn(n) => n + Str.len(m)); Str.drop(m); use(r) }";
    let lent = "fn lent(ghost A: Type, s: Str, k: (s: Str) -> A, use: (x: A) -> i64) -> i64 { use(k(s)) }";
    let f = "(n: i64) -> i64";
    let cases = [
        (keep, format!("fn f() -> i64 {{ keep({f}, fn(f) => f, fn(f) => f(1)) }}"), "T = i64 -> i64", "a `T` has no function in it", "k(|fn(n) => n + Str.len(m)"),
        (lent, format!("fn f() -> i64 {{ lent({f}, \"a\", fn(s) => {{ Str.drop(s); fn(n) => n }}, fn(f) => f(1)) }}"), "A = i64 -> i64", "`A` is no function type", "k(|s"),
        // With the names of the caller, those of its caller, and one that is only known by a number.
        (
            keep,
            format!("type Of(n: i64) {{ of(x: if n == 0 {{ {f} }} else {{ i64 }}) }} fn f(ghost first: i64, ghost second: i64, k: (f: {f}) -> Of(second)) -> i64 {{ keep(Of(second), k, fn(x) => 1) }}"),
            "T = Of(second)",
            "a `T` has no function in it",
            "k(|fn(n) => n + Str.len(m)",
        ),
        (
            keep,
            format!("fn mid(ghost B: Type, k: (f: {f}) -> B) -> i64 {{ keep(B, k, fn(x) => 1) }} fn f() -> i64 {{ mid({f}, fn(f) => f) }}"),
            "B = i64 -> i64",
            "a `B` has no function in it",
            "keep(|B",
        ),
    ];
    for (code, more, given, without, because) in cases {
        let p = format!("{code}\n{more}\nproc main() -> i64 {{ 0 }}\n");
        let refused = check_files(&[&p]).err().unwrap_or_else(|| panic!("accepted: {p}"));
        let d = refused.iter().find(|d| d.code == "E2509").unwrap_or_else(|| panic!("{refused:#?}"));
        assert!(d.message.contains(without), "{d:#?}");
        assert_eq!(d.notes[0], format!("given: {given}"), "{d:#?}");
        // The place is that of the argument, by which one finds the call.
        let at = d.notes[1].strip_prefix("because: the call at ").and_then(|n| n.split_once(" ")).unwrap_or_else(|| panic!("{d:#?}"));
        let (from, to) = at.0.split_once("..").unwrap_or_else(|| panic!("{d:#?}"));
        let place = |n: &str| n.parse::<usize>().unwrap_or_else(|_| panic!("{d:#?}"));
        let (before, argument) = because.split_once('|').expect("a mark");
        assert!(&p[place(from)..place(to)] == argument && p[..place(from)].ends_with(before), "{d:#?}");
        assert!(d.notes[2].starts_with("hint: give a type without a function"), "{d:#?}");
    }
    let right = format!("{keep}\nfn f() -> i64 {{ keep(i64, fn(f) => f(1), fn(x) => x) }}\nproc main() -> i64 {{ f() }}\n");
    check_files(&[&right]).expect("accepted");
    let value = format!("{keep}\nfn ask(h: (ghost T: Type, k: (f: {f}) -> T, use: (x: T) -> i64) -> i64) -> i64 {{ 1 }}\nfn f() -> i64 {{ ask(keep) }}\nproc main() -> i64 {{ 0 }}\n");
    let refused = check_files(&[&value]).err().expect("refused");
    assert!(refused[0].message.ends_with("so it is no function for all types"), "{refused:#?}");
}

/// What to write instead depends on why the type may be that of a function.
#[test]
fn what_helps_against_a_hidden_function() {
    let main = "proc main() -> i64 { 0 }\n";
    let keep = "fn keep(ghost T: Type, k: (f: (n: i64) -> i64) -> T, use: (x: T) -> i64) -> i64 {\n\
                let m = Str.from_i64(1); let r = k(fn(n) => n + Str.len(m)); Str.drop(m); use(r) }";
    // `X(n)` is written out with 2^n parts.
    let parts: String = (0..16).map(|i| format!("fn X{}(b: Bool, A: Type) -> Type {{ P(X{i}(b, A), X{i}(b, i64)) }}\n", i + 1)).collect();
    let cases = [
        // All arguments are there, and a declaration can be asked for `R`.
        (
            "fn f(s: Str) -> i64 { let go = fn(ghost R: Type, s: Str, k: (s: Str) -> R) => k(s); go(i64, s, fn(s: Str) => { let n = Str.len(s); Str.drop(s); n }) }".to_string(),
            "make a declaration of this code, with the type as a parameter",
        ),
        (
            "fn f(ref s: Str) -> i64 { let go = fn(ghost R: Type, k: (f: (n: i64) -> i64) -> R) => k(fn(n) => n + Str.len(s)); go(i64, fn(f) => f(1)) }".into(),
            "make a declaration of this code, with the type as a parameter",
        ),
        (
            format!("{keep}\ntype P(A: Type, B: Type) {{ p(a: A, b: B) }}\nfn X0(b: Bool, A: Type) -> Type {{ if b {{ A }} else {{ i64 }} }}\n{parts}fn f(b: Bool, k: (f: (n: i64) -> i64) -> X16(b, i64)) -> i64 {{ keep(X16(b, i64), k, fn(x) => 1) }}"),
            "more than 10,000 parts",
        ),
        (
            "fn f(s: Str, k: (s: Str) -> (n: i64) -> i64) -> i64 { let g = k(s); g(1) }".into(),
            "give it all its arguments",
        ),
        (
            "fn same(ghost T: Type, ref s: Str, x: T) -> T { x }\nfn f(ref s: Str) -> i64 { let g = same((n: i64) -> i64, s, fn(n) => n); g(1) }".into(),
            "let the call give a value that is no function",
        ),
    ];
    for (code, helps) in cases {
        let p = format!("{code}\n{main}");
        let refused = check_files(&[&p]).err().unwrap_or_else(|| panic!("accepted: {p}"));
        let d = refused.iter().find(|d| d.code == "E2509").unwrap_or_else(|| panic!("{refused:#?}"));
        assert!(d.notes.iter().any(|n| n.starts_with("hint: ") && n.contains(helps)), "{d:#?}");
    }
}
