//! Type parameters that range over linear types (docs/v2/types.md, sections 1 and 2), run
//! on all three targets with leak checks.

mod common;

use common::*;

const LIST: &str = r#"
type List(T: Own) : Own { nil, cons(head: T, tail: List(T)) }
type Pop(T: Own) : Own { empty, popped(head: T, rest: List(T)) }

proc length(ghost T: Own, ref l: List(T)) -> i64 {
  match l { nil => 0, cons(h, t) => 1 + length(T, t) }
}

fn pop(ghost T: Own, l: List(T)) -> Pop(T) {
  match l { nil => Pop.empty(T), cons(h, t) => Pop.popped(T, h, t) }
}

proc reverse(ghost T: Own, l: List(T)) -> List(T) {
  loop (cur: List(T) = l, acc: List(T) = List.nil(T)) -> List(T) {
    match cur { nil => break(acc), cons(h, t) => continue(t, List.cons(T, h, acc)) }
  }
}

fn append(ghost T: Own, a: List(T), b: List(T)) -> List(T) {
  match a { nil => b, cons(h, t) => List.cons(T, h, append(T, t, b)) }
}
"#;

#[test]
fn one_list_for_numbers_strings_and_lists() {
    let src = format!(
        r#"{LIST}
proc show(ref l: List(Str)) -> Unit {{
  match l {{ nil => {{ let end = "\n"; io.print_str(end); Str.drop(end) }}, cons(h, t) => {{ io.print_str(h); show(t) }} }}
}}
proc free(l: List(Str)) -> Unit {{
  match l {{ nil => Unit.unit, cons(h, t) => {{ Str.drop(h); free(t) }} }}
}}
proc free_all(l: List(List(Str))) -> Unit {{
  match l {{ nil => Unit.unit, cons(h, t) => {{ free(h); free_all(t) }} }}
}}
proc sum(l: List(i64)) -> i64 {{
  match l {{ nil => 0, cons(h, t) => h + sum(t) }}
}}
proc main() -> i64 {{
  let nums = reverse(i64, List.cons(i64, 1, List.cons(i64, 20, List.nil(i64))));
  io.print_i64(length(i64, nums));
  io.print_i64(sum(append(i64, nums, List.cons(i64, 300, List.nil(i64)))));
  let words = List.cons(Str, "a", List.cons(Str, "b", List.cons(Str, "", List.nil(Str))));
  let back = reverse(Str, words);
  show(back);
  let nested = List.cons(List(Str), back, List.cons(List(Str), List.nil(Str), List.nil(List(Str))));
  io.print_i64(length(List(Str), nested));
  let nested = reverse(List(Str), nested);
  let nested = append(List(Str), nested, List.cons(List(Str), List.cons(Str, "z", List.nil(Str)), List.nil(List(Str))));
  match pop(List(Str), nested) {{
    empty => 1,
    popped(h, rest) => {{ free(h); io.print_i64(length(List(Str), rest)); free_all(rest); 0 }},
  }}
}}
"#
    );
    assert_eq!(run_all(&src), ("2\n321\nba\n2\n2\n".into(), 0));
}

#[test]
fn data_with_linear_parameters_of_every_shape() {
    let src = r#"
type Box(T: Own) : Own { box(x: T) }
type Two(A: Own, B: Own) : Own { two(a: A, b: B) }
type Tree(K: Type, V: Own) : Own { leaf, node(l: Tree(K, V), k: K, v: V, r: Tree(K, V)) }
type Color { red, green, rgb(r: i64, g: i64, b: i64) }

fn id(ghost T: Own, x: T) -> T { x }
fn swap(ghost A: Own, ghost B: Own, t: Two(A, B)) -> Two(B, A) { match t { two(a, b) => Two.two(B, A, b, a) } }
fn unbox(ghost T: Own, b: Box(T)) -> T { match b { box(x) => x } }
proc both(ghost A: Own, ghost B: Own, ref t: Two(A, B), f: i64) -> i64 { match t { two(a, b) => f } }

fn insert(ghost V: Own, t: Tree(i64, V), k: i64, v: V) -> Tree(i64, V) {
  match t {
    leaf => Tree.node(i64, V, Tree.leaf(i64, V), k, v, Tree.leaf(i64, V)),
    node(l, x, w, r) =>
      if k < x { Tree.node(i64, V, insert(V, l, k, v), x, w, r) }
      else { Tree.node(i64, V, l, x, w, insert(V, r, k, v)) },
  }
}
proc walk(ref t: Tree(i64, Str)) -> Unit {
  match t { leaf => Unit.unit, node(l, k, v, r) => { walk(l); io.print_i64(k); io.print_str(v); walk(r) } }
}
proc free(t: Tree(i64, Str)) -> i64 {
  match t { leaf => 0, node(l, k, v, r) => { let a = free(l); Str.drop(v); let b = free(r); a + b + k } }
}
proc weight(c: Color) -> i64 { match c { red => 1, green => 2, rgb(r, g, b) => r + g + b } }

proc main() -> i64 {
  // An element with several words, through every generic function.
  let c = unbox(Color, id(Box(Color), Box.box(Color, Color.rgb(1, 20, 300))));
  io.print_i64(weight(c) + weight(c) + weight(id(Color, Color.green)));
  let t = swap(i64, Str, Two.two(i64, Str, 7, "seven\n"));
  io.print_i64(both(Str, i64, t, 9));
  match t { two(s, n) => { io.print_str(s); io.print_i64(n); Str.drop(s) } };
  let m = insert(Str, insert(Str, insert(Str, Tree.leaf(i64, Str), 5, "five\n"), 3, "three\n"), 8, "eight\n");
  walk(m);
  io.print_i64(free(m));
  // `Unit`, `Bool` and a proof as elements.
  let u: Unit = unbox(Unit, Box.box(Unit, Unit.unit));
  let b = unbox(Bool, Box.box(Bool, 1 < 2));
  let p = unbox(Eq(i64, 1, 1), Box.box(Eq(i64, 1, 1), refl(i64, 1)));
  if b { 0 } else { 1 }
}
"#;
    assert_eq!(run_all(src), ("644\n9\nseven\n7\n3\nthree\n5\nfive\n8\neight\n16\n".into(), 0));
}

#[test]
fn instances_that_never_end_are_a_diagnostic() {
    let src = r#"
type Box(T: Own) : Own { box(x: T) }
proc drop(ghost T: Own, x: T) -> i64 { drop(T, x) }
proc f(ghost T: Own, n: i64, x: T) -> i64 { if n < 1 { drop(T, x) } else { f(Box(T), n - 1, Box.box(T, x)) } }
proc main() -> i64 { f(i64, 3, 1) }
"#;
    rejects(src, vow_lower::codes::E_TOO_MANY_INSTANCES);
    rejects(
        "proc f(ghost T: Own, x: T) -> T { x }\nproc g(ghost T: Own) -> i64 { 0 }\nproc h(n: i64) -> i64 { g(Array(i64, n)) }\nproc main() -> i64 { h(3) }",
        vow_lower::codes::E_OPEN_TYPE_ARG,
    );
}

#[test]
fn a_linear_binder_of_a_generic_function_may_have_an_erased_type() {
    let src = r#"
type Box(T: Own) : Own { box(x: T) }
type Pair(A: Own, B: Own) : Own { pair(a: A, b: B) }
fn wrap(ghost T: Own, x: T) -> Box(T) { Box.box(T, x) }
fn id(ghost T: Own, x: T) -> T { x }
fn keep(ghost T: Own, x: T) -> T { let y = id(T, x); y }
proc swap(ghost A: Own, ghost B: Own, p: Pair(A, B)) -> Pair(B, A) { match p { pair(a, b) => Pair.pair(B, A, b, keep(A, a)) } }
proc main() -> i64 {
  match wrap(Eq(i64, 2, 2), refl(i64, 2)) {
    box(h) => match swap(Eq(i64, 2, 2), Str, Pair.pair(Eq(i64, 2, 2), Str, h, "s\n")) {
      pair(s, h) => { io.print_str(s); Str.drop(s); 0 }
    }
  }
}
"#;
    assert_eq!(run_all(src), ("s\n".into(), 0));
}
