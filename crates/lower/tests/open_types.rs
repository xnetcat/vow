//! Type arguments that depend on values of the caller (docs/v2/types.md, section 2), run on
//! all three targets with leak checks.

mod common;

use common::*;

const VEC: &str = "std/vec.vow";

#[test]
fn arrays_of_any_length_as_type_arguments() {
    let src = r#"
type Box(T: Own) : Own { box(tag: i64, value: T) }

fn unbox(ghost T: Own, b: Box(T)) -> T { match b { box(t, v) => v } }
fn wrap(ghost T: Own, t: i64, x: T) -> Box(T) { Box.box(T, t, x) }

fn use(ghost T: Own, x: T, f: (x: T) -> i64) -> i64 { f(x) }

fn sum(ghost n: i64, ref a: Array(i64, n), i: i64, s: i64, ghost i0: Eq(Bool, 0 <= i, true)) -> i64 decreases Array.len(i64, n, a) - i {
  ghost let l = Array.len_is(i64, n, a);
  if i < Array.len(i64, n, a) with h { sum(n, a, i + 1, s + Array.get(i64, n, a, i, i0, auto), auto) } else { s }
}

fn done(ghost n: i64, a: Array(i64, n)) -> i64 {
  let s = sum(n, a, 0, 0, auto);
  let u = Array.drop(i64, n, a);
  s
}

fn deep(ghost T: Own, k: i64, x: T, f: (x: T) -> i64) -> i64 decreases k {
  if 0 < k with h { deep(T, k - 1, unbox(T, wrap(T, k, x)), f) } else { f(x) }
}

proc drain(ghost n: i64, v: vec.Vec(Array(i64, n)), k: i64, s: i64) -> i64 {
  if 0 < vec.len(Array(i64, n), v) with h {
    match vec.pop(Array(i64, n), v, h) {
      taken(rest, a) => drain(n, rest, k, s + done(n, a)),
    }
  } else {
    ghost let nn = vec.len_nonneg(Array(i64, n), v);
    let u = vec.free(Array(i64, n), v, auto);
    s
  }
}

proc go(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> Unit {
  let a = Array.new(i64, n, 5, h);
  let b = wrap(Array(i64, n), 1, a);
  let c = deep(Array(i64, n), 3, unbox(Array(i64, n), b), fn(x: Array(i64, n)) => done(n, x));
  io.print_i64(c);
  let v = vec.push(Array(i64, n), vec.push(Array(i64, n), vec.new(Array(i64, n)), Array.new(i64, n, 1, h)), Array.new(i64, n, 2, h));
  let s = sum(n, vec.at(Array(i64, n), v, 0, auto, vec.len_push_pos(Array(i64, n), vec.push(Array(i64, n), vec.new(Array(i64, n)), Array.new(i64, n, 1, h)), Array.new(i64, n, 2, h))), 0, 0, auto);
  io.print_i64(s);
  let t: i64 = drain(n, v, 0, 0);
  io.print_i64(t)
}

proc main() -> i64 {
  go(3, auto);
  go(7, auto);
  0
}
"#;
    assert_eq!(run_all_files(&[VEC, src]), ("15\n3\n9\n35\n7\n21\n".into(), 0));
}

/// The arguments for `A`, `P` and `B` depend on the same variables, some through a `let`,
/// and the type of `P` mentions `A`: they have to agree in the instance.
#[test]
fn arguments_that_depend_on_each_other() {
    let src = r#"
type Pair(A: Own, P: A -> Type) : Own { mk(a: A, ghost p: P(a)) }
type Bounded(n: i64) { bounded(v: i64, ghost hi: Eq(Bool, v < n, true)) }
type Two(A: Own, B: Own) : Own { two(a: A, b: B) }
fn first(ghost A: Own, ghost P: A -> Type, p: Pair(A, P)) -> A { match p { mk(a, h) => a } }
fn keep(ghost A: Own, ghost P: A -> Type, a: A, ghost p: P(a)) -> Pair(A, P) { Pair.mk(A, P, a, p) }
fn swap(ghost A: Own, ghost B: Own, t: Two(A, B)) -> Two(B, A) { match t { two(a, b) => Two.two(B, A, b, a) } }
fn free(ghost n: i64, a: Array(Bounded(n), n)) -> i64 {
  let l = Array.len(Bounded(n), n, a);
  let u = Array.drop(Bounded(n), n, a);
  l
}
proc go(k: i64, ghost h: Eq(Bool, 0 < k, true), ghost small: Eq(Bool, k < 100, true)) -> Unit {
  let n = k + 1;
  ghost let m = n;
  let x = Bounded.bounded(n, k, auto);
  let a: Array(Bounded(n), n) = Array.new(Bounded(n), n, x, auto);
  let p = keep(Array(Bounded(m), m), fn(a: Array(Bounded(n), n)) => Eq(i64, Array.len(Bounded(n), n, a), n), a, Array.len_is(Bounded(n), n, a));
  let a = first(Array(Bounded(m), m), fn(a: Array(Bounded(n), n)) => Eq(i64, Array.len(Bounded(n), n, a), n), p);
  let t = Two.two(Array(Bounded(n), n), Array(i64, k), a, Array.new(i64, k, 0, auto));
  let t = swap(Array(Bounded(n), n), Array(i64, k), t);
  match t {
    two(b, a) => {
      let u = Array.drop(i64, k, b);
      let l = free(m, a);
      io.print_i64(l)
    },
  }
}
proc main() -> i64 {
  go(1, auto, auto);
  go(8, auto, auto);
  0
}
"#;
    assert_eq!(run_all(src), ("2\n9\n".into(), 0));
}

/// A recursion that changes the value a type depends on needs one instance: values are
/// not told apart.
#[test]
fn recursion_that_changes_the_length() {
    let src = r#"
type Box(T: Own) : Own { box(value: T) }
fn wrap(ghost T: Own, x: T) -> Box(T) { Box.box(T, x) }
proc rows(n: i64, ghost h: Eq(Bool, 0 <= n, true), s: i64) -> i64 {
  if 0 < n with more {
    match wrap(Array(i64, n), Array.new(i64, n, n, h)) {
      box(a) => {
        let x = Array.get(i64, n, a, n - 1, auto, auto);
        let u = Array.drop(i64, n, a);
        rows(n - 1, auto, s + x)
      },
    }
  } else { s }
}
proc main() -> i64 { io.print_i64(rows(4, auto, 0)); 0 }
"#;
    let ir = vow_lower::lower(&check_files(&[src]).unwrap()).unwrap();
    assert_eq!(ir.funcs.iter().filter(|f| f.name.starts_with("wrap")).count(), 1);
    assert_eq!(run_all(src), ("10\n".into(), 0));
}

/// A function that captures values whose type is open, and one whose own parameter is.
#[test]
fn functions_over_open_types() {
    let src = r#"
fn using(ghost T: Own, x: T, f: (ref x: T) -> i64, free: (x: T) -> i64) -> i64 { let r = f(x); r + free(x) }
proc go(n: i64, ghost h: Eq(Bool, 0 < n, true)) -> i64 {
  let a = Array.new(i64, n, 7, auto);
  using(Array(i64, n), a, fn(ref a: Array(i64, n)) => Array.get(i64, n, a, n - 1, auto, auto), fn(a: Array(i64, n)) => { let u = Array.drop(i64, n, a); n })
}
proc main() -> i64 { io.print_i64(go(5, auto)); io.print_i64(go(6, auto)); 0 }
"#;
    assert_eq!(run_all(src), ("12\n13\n".into(), 0));
}

/// What a type parameter stands for has to be known: nothing says how a value of an unknown
/// type is passed. And a value must not decide about a representation.
#[test]
fn unknown_types_are_rejected() {
    rejects(
        "fn twice(f: (ghost T: Type, x: T) -> i64) -> i64 { f(i64, 1) + f(Bool, true) }\nproc main() -> i64 { twice(fn(ghost T: Type, x: T) => 0) }",
        vow_lower::codes::E_OPEN_TYPE_ARG,
    );
    rejects(
        "type Any(T: Type) { any(x: T) }\ntype Hide : Type(1) { hide(ghost T: Type, x: Any(T)) }\nfn one(h: Hide) -> i64 { match h { hide(T, x) => 1 } }\nproc main() -> i64 { one(Hide.hide(i64, Any.any(i64, 1))) }",
        vow_lower::codes::E_OPEN_TYPE_ARG,
    );
    rejects(
        "type Hide : Type(1) { hide(ghost T: Type, x: i64) }\nfn id(ghost T: Type) -> i64 { 1 }\nfn one(h: Hide) -> i64 { match h { hide(T, x) => id(T) } }\nproc main() -> i64 { one(Hide.hide(i64, 1)) }",
        vow_lower::codes::E_OPEN_TYPE_ARG,
    );
    rejects(
        "fn pick(b: Bool) -> Type { if b { i64 } else { Bool } }\ntype Box(T: Own) : Own { box(x: T) }\nfn id(ghost T: Own, x: T) -> T { x }\nproc go(b: Bool, x: pick(b)) -> i64 { 0 }\nproc main() -> i64 { go(true, 1) }",
        vow_lower::codes::E_NOT_RUNTIME_TYPE,
    );
}
