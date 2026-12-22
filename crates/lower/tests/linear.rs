//! Recursive linear data, loops, `decreases` functions and the erasure rules of 9.10,
//! on all three targets with leak checks.

mod common;

use common::*;

const LIST: &str = r#"
type List : Own { nil, cons(head: i64, tail: List) }

proc build(n: i64) -> List {
  loop (i: i64 = n, acc: List = List.nil) -> List {
    if i <= 0 { break(acc) } else { continue(i - 1, List.cons(i, acc)) }
  }
}

proc sum(ref l: List) -> i64 {
  match l { nil => 0, cons(h, t) => h + sum(t) }
}

proc show(ref l: List) -> Unit {
  match l { nil => Unit.unit, cons(h, t) => { io.print_i64(h); show(t) } }
}

proc reverse(l: List) -> List {
  loop (cur: List = l, acc: List = List.nil) -> List {
    match cur { nil => break(acc), cons(h, t) => continue(t, List.cons(h, acc)) }
  }
}

// Consumes the list and allocates new cells.
proc map_square(l: List) -> List {
  let backwards = loop (cur: List = l, acc: List = List.nil) -> List {
    match cur { nil => break(acc), cons(h, t) => continue(t, List.cons(h * h, acc)) }
  };
  reverse(backwards)
}

proc free(l: List) -> Unit {
  loop (cur: List = l) -> Unit {
    match cur { nil => break(Unit.unit), cons(h, t) => continue(t) }
  }
}

// Sums while consuming, with a loop: no stack growth however long the list is.
proc drain(l: List) -> i64 {
  loop (cur: List = l, acc: i64 = 0) -> i64 {
    match cur { nil => break(acc), cons(h, t) => continue(t, acc + h) }
  }
}

proc main() -> i64 {
  let l = build(5);
  show(l);
  io.print_i64(sum(l));
  let r = reverse(l);
  show(r);
  let m = map_square(r);
  show(m);
  io.print_i64(sum(m));
  free(m);
  let big = build(100000);
  let big2 = reverse(big);
  io.print_i64(drain(big2));
  free(List.nil);
  0
}
"#;

#[test]
fn list_built_borrowed_mapped_reversed_and_freed() {
    let (out, code) = run_all(LIST);
    let expect = "1\n2\n3\n4\n5\n15\n5\n4\n3\n2\n1\n25\n16\n9\n4\n1\n55\n5000050000\n";
    assert_eq!((out.as_str(), code), (expect, 0));
}

const TREE: &str = r#"
type Tree : Own { leaf, node(l: Tree, v: i64, r: Tree) }

proc insert(t: Tree, x: i64) -> Tree {
  match t {
    leaf => Tree.node(Tree.leaf, x, Tree.leaf),
    node(l, v, r) => if x < v { Tree.node(insert(l, x), v, r) } else { Tree.node(l, v, insert(r, x)) },
  }
}

proc sum(ref t: Tree) -> i64 {
  match t { leaf => 0, node(l, v, r) => sum(l) + v + sum(r) }
}

proc in_order(ref t: Tree) -> Unit {
  match t { leaf => Unit.unit, node(l, v, r) => { in_order(l); io.print_i64(v); in_order(r) } }
}

proc free(t: Tree) -> Unit {
  match t { leaf => Unit.unit, node(l, v, r) => { free(l); free(r) } }
}

// A list of owned strings: a linear field inside a boxed value.
type Words : Own { none, word(s: Str, rest: Words) }

proc print_words(ref w: Words) -> Unit {
  match w { none => Unit.unit, word(s, rest) => { io.print_str(s); print_words(rest) } }
}

proc free_words(w: Words) -> Unit {
  loop (cur: Words = w) -> Unit {
    match cur { none => break(Unit.unit), word(s, rest) => { Str.drop(s); continue(rest) } }
  }
}

proc main() -> i64 {
  let t = loop (i: i64 = 0, acc: Tree = Tree.leaf) -> Tree {
    if i < 15 { continue(i + 1, insert(acc, i64.rem((i * 7) + 3, 15, refl(Bool, false)))) } else { break(acc) }
  };
  in_order(t);
  io.print_i64(sum(t));
  free(t);
  let w = Words.word("one ", Words.word("two ", Words.word("three\n", Words.none)));
  print_words(w);
  free_words(w);
  0
}
"#;

#[test]
fn binary_tree_and_list_of_strings() {
    let nums: String = (0..15).map(|i| format!("{i}\n")).collect();
    assert_eq!(run_all(TREE), (format!("{nums}105\none two three\n"), 0));
}

const LOOPS: &str = r#"
type P { mk(a: i64, b: i64) }
type Opt { none, some(v: i64) }

proc pick(o: Opt) -> i64 {
  match o {
    none => 0,
    some(k) => loop (i: i64 = 0, acc: i64 = 0) -> i64 { if i < k { continue(i + 1, acc + i) } else { break(acc) } },
  }
}

proc main() -> i64 {
  // Only ghost variables besides the counter.
  let n = loop (
    i: i64 = 0,
    ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true),
    ghost hi: Eq(Bool, i <= 100, true) = refl(Bool, true),
  ) -> i64 {
    if i < 100 with h { continue(i + 1, auto, auto) } else { break(i) }
  };
  io.print_i64(n);
  // A loop returning a data value.
  let p = loop (i: i64 = 0, x: i64 = 1, y: i64 = 0) -> P {
    if i < 10 { continue(i + 1, x + y, x) } else { break(P.mk(x, y)) }
  };
  io.print_i64(match p { mk(a, b) => (a * 1000) + b });
  // Loops inside match arms.
  io.print_i64(pick(Opt.some(10)));
  io.print_i64(pick(Opt.none));
  // A loop whose result is erased: it still runs.
  let proof = loop (i: i64 = 0) -> Eq(i64, 0, 0) {
    if i < 3 { io.print_i64(i); continue(i + 1) } else { break(refl(i64, 0)) }
  };
  // Nested loops, the inner one using an outer loop variable.
  let tri = loop (i: i64 = 0, acc: i64 = 0) -> i64 {
    if i < 20 {
      let inner = loop (j: i64 = 0, c: i64 = 0) -> i64 { if j < i { continue(j + 1, c + j) } else { break(c) } };
      continue(i + 1, acc + inner)
    } else {
      break(acc)
    }
  };
  io.print_i64(tri);
  0
}
"#;

#[test]
fn loops_of_every_shape() {
    let tri: i64 = (0..20).map(|i| (0..i).sum::<i64>()).sum();
    let expect = format!("100\n89055\n45\n0\n0\n1\n2\n{tri}\n");
    assert_eq!(run_all(LOOPS), (expect, 0));
}

fn counting(n: i64) -> String {
    format!(
        r#"
proc main() -> i64 {{
  let s = loop (i: i64 = 0, acc: i64 = 0) -> i64 {{
    if i < {n} {{ continue(i + 1, acc + i64.rem(i, 7, refl(Bool, false))) }} else {{ break(acc) }}
  }};
  io.print_i64(s);
  0
}}
"#
    )
}

#[test]
fn two_hundred_million_iterations_in_constant_stack() {
    let n: i64 = 200_000_000;
    let expect: i64 = (0..n).map(|i| i % 7).sum();
    let p = lower(&counting(n));
    let w = wasm(&p);
    let x = native(&p);
    let want = Outcome { output: format!("{expect}\n").into_bytes(), exit: vow_backend::Exit::Return(0) };
    assert_eq!(w, want);
    assert_eq!(x, want);
    // The interpreter is slower: two million iterations there.
    let small = 2_000_000;
    let expect_small: i64 = (0..small).map(|i| i % 7).sum();
    assert_eq!(run_interp(&counting(small)), (format!("{expect_small}\n"), 0));
}

const DECREASES: &str = r#"
fn depth(n: i64) -> i64 decreases n {
  if n <= 0 with h { 0 } else { depth(n - 1) + 1 }
}

fn depth_zero() -> Eq(i64, depth(0), 0) { depth.unfold(0) }

fn depth_one() -> Eq(i64, depth(1), 1) {
  Eq.elim(i64, depth(0), 0, fn(y: i64, e: Eq(i64, depth(0), y)) => Eq(i64, depth(1), y + 1), depth_zero(), depth.unfold(1))
}

// Uses the lemma to turn a runtime value into one with a known type.
fn one(x: i64, h: Eq(i64, x, depth(1))) -> Eq(i64, x, 1) {
  Eq.elim(i64, depth(1), 1, fn(y: i64, e: Eq(i64, depth(1), y)) => Eq(i64, x, y), depth_one(), h)
}

proc main() -> i64 {
  let d = depth(1);
  let h = one(d, refl(i64, depth(1)));
  io.print_i64(d);
  io.print_i64(depth(10000));
  0
}
"#;

#[test]
fn decreases_function_at_run_time_and_its_lemma() {
    assert_eq!(run_all(DECREASES), ("1\n10000\n".to_string(), 0));
    // `depth.unfold` and `one` are erased: no function of them exists.
    let p = lower(DECREASES);
    assert!(p.funcs.iter().all(|f| !f.name.contains("unfold") && f.name != "one" && !f.name.starts_with("depth_")));
}

const NEVER_DROPPED: &str = r#"
// A `fn` whose result is erased but which frees its argument.
fn consume(s: Str) -> Eq(i64, 1, 1) {
  Str.drop(s);
  refl(i64, 1)
}

fn consume_array(n: i64, a: Array(i64, n)) -> Eq(i64, n, n) {
  Array.drop(i64, n, a);
  refl(i64, n)
}

proc main() -> i64 {
  let s = "abc";
  let h = consume(s);
  let a = Array.new(i64, 3, 1, refl(Bool, true));
  let h2 = consume_array(3, a);
  let t = "xyz";
  // The value is used only in a type, but the call consumes `t`.
  ghost let g = h;
  let unused = consume(t);
  0
}
"#;

#[test]
fn fn_calls_with_linear_arguments_are_never_dropped() {
    // The interpreter run asserts that every block was freed.
    assert_eq!(run_all(NEVER_DROPPED), (String::new(), 0));
    let p = lower(NEVER_DROPPED);
    assert!(p.funcs.iter().any(|f| f.name == "consume"));
    assert!(p.funcs.iter().any(|f| f.name == "consume_array"));
}
