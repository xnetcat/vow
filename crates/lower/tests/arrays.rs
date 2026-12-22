//! Arrays (LANGUAGE.md 9.10): every program runs in the interpreter (with leak checks),
//! under Node and natively, with identical results.

mod common;

use common::*;

/// Fill, sum, sum by `ref` through several calls, reverse in place.
const BASICS: &str = r#"
proc fill(n: i64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Array(i64, n) {
  let a = Array.new(i64, n, 0, nonneg);
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), arr: Array(i64, n) = a) -> Array(i64, n) {
    if i < n with h { continue(i + 1, auto, Array.set(i64, n, arr, i, i * 3, lo, h)) } else { break(arr) }
  }
}

proc sum(n: i64, ref a: Array(i64, n)) -> i64 {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), acc: i64 = 0) -> i64 {
    if i < n with h { continue(i + 1, auto, acc + Array.get(i64, n, a, i, lo, h)) } else { break(acc) }
  }
}

proc sum3(n: i64, ref a: Array(i64, n)) -> i64 { sum(n, a) + 3 }
proc sum2(n: i64, ref a: Array(i64, n)) -> i64 { sum3(n, a) + 2 }
proc sum1(n: i64, ref a: Array(i64, n)) -> i64 { sum2(n, a) + 1 }

proc reverse(n: i64, a: Array(i64, n), ghost nonneg: Eq(Bool, 0 <= n, true)) -> Array(i64, n) {
  loop (
    i: i64 = 0,
    j: i64 = n - 1,
    ghost ilo: Eq(Bool, 0 <= i, true) = refl(Bool, true),
    ghost jhi: Eq(Bool, j < n, true) = auto,
    arr: Array(i64, n) = a,
  ) -> Array(i64, n) {
    if i < j with h {
      let x = Array.get(i64, n, arr, i, ilo, auto);
      let y = Array.get(i64, n, arr, j, auto, jhi);
      let a1 = Array.set(i64, n, arr, i, y, ilo, auto);
      let a2 = Array.set(i64, n, a1, j, x, auto, jhi);
      continue(i + 1, j - 1, auto, auto, a2)
    } else {
      break(arr)
    }
  }
}

proc print_all(n: i64, ref a: Array(i64, n)) -> Unit {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true)) -> Unit {
    if i < n with h { io.print_i64(Array.get(i64, n, a, i, lo, h)); continue(i + 1, auto) } else { break(Unit.unit) }
  }
}

proc main() -> i64 {
  let a = fill(7, refl(Bool, true));
  io.print_i64(sum(7, a));
  io.print_i64(sum1(7, a));
  io.print_i64(Array.len(i64, 7, a));
  let r = reverse(7, a, refl(Bool, true));
  print_all(7, r);
  let r2 = reverse(7, r, refl(Bool, true));
  print_all(7, r2);
  Array.drop(i64, 7, r2);
  let z = Array.new(i64, 0, 5, refl(Bool, true));
  io.print_i64(sum(0, z));
  io.print_i64(Array.len(i64, 0, z));
  let z2 = reverse(0, z, refl(Bool, true));
  Array.drop(i64, 0, z2);
  0
}
"#;

#[test]
fn fill_sum_ref_reverse_and_empty() {
    let (out, code) = run_all(BASICS);
    let expect = "63\n69\n7\n18\n15\n12\n9\n6\n3\n0\n0\n3\n6\n9\n12\n15\n18\n0\n0\n";
    assert_eq!((out.as_str(), code), (expect, 0));
}

#[test]
fn insertion_sort_of_three_thousand_numbers() {
    let (n, seed) = (3000, 7);
    let (out, code) = run_all(&sort_program(n, seed));
    assert_eq!(code, 0);
    assert!(out == expected_sorted(n, seed), "wrong order");
}

/// Arrays of a data type with several fields, of `Bool` and of `Unit`.
const ELEMENTS: &str = r#"
type P { mk(x: i64, b: Bool, ghost g: Eq(i64, x, x), y: i64) }

proc main() -> i64 {
  let ps = Array.new(P, 4, P.mk(1, false, refl(i64, 1), 10), refl(Bool, true));
  let ps1 = Array.set(P, 4, ps, 2, P.mk(5, true, refl(i64, 5), 50), refl(Bool, true), refl(Bool, true));
  let ps2 = Array.set(P, 4, ps1, 0, P.mk(-3, true, refl(i64, -3), 7), refl(Bool, true), refl(Bool, true));
  let total = loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), acc: i64 = 0) -> i64 {
    if i < 4 with h {
      let p = Array.get(P, 4, ps2, i, lo, h);
      let v = match p { mk(x, b, g, y) => if b { x + y } else { x - y } };
      continue(i + 1, auto, acc + v)
    } else {
      break(acc)
    }
  };
  io.print_i64(total);
  Array.drop(P, 4, ps2);

  let bs = Array.new(Bool, 6, false, refl(Bool, true));
  let bs1 = Array.set(Bool, 6, bs, 1, true, refl(Bool, true), refl(Bool, true));
  let bs2 = Array.set(Bool, 6, bs1, 4, true, refl(Bool, true), refl(Bool, true));
  let count = loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), acc: i64 = 0) -> i64 {
    if i < 6 with h {
      if Array.get(Bool, 6, bs2, i, lo, h) { continue(i + 1, auto, (acc * 10) + i) } else { continue(i + 1, auto, acc) }
    } else {
      break(acc)
    }
  };
  io.print_i64(count);
  Array.drop(Bool, 6, bs2);

  let us = Array.new(Unit, 1000, Unit.unit, refl(Bool, true));
  let us1 = Array.set(Unit, 1000, us, 999, Unit.unit, refl(Bool, true), refl(Bool, true));
  let u = Array.get(Unit, 1000, us1, 3, refl(Bool, true), refl(Bool, true));
  io.print_i64(match u { unit => Array.len(Unit, 1000, us1) });
  Array.drop(Unit, 1000, us1);
  0
}
"#;

#[test]
fn arrays_of_data_bool_and_unit() {
    // (-3 + 7) + (1 - 10) + (5 + 50) + (1 - 10) = 41
    assert_eq!(run_all(ELEMENTS), ("41\n14\n1000\n".to_string(), 0));
}

/// Nested loops over two arrays; the inner loop borrows arrays owned by an outer `let`.
const NESTED: &str = r#"
proc fill(n: i64, k: i64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Array(i64, n) {
  let a = Array.new(i64, n, 0, nonneg);
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), arr: Array(i64, n) = a) -> Array(i64, n) {
    if i < n with h { continue(i + 1, auto, Array.set(i64, n, arr, i, i * k, lo, h)) } else { break(arr) }
  }
}

proc main() -> i64 {
  let a = fill(50, 3, refl(Bool, true));
  let b = fill(40, 4, refl(Bool, true));
  let pairs = loop (i: i64 = 0, ghost ilo: Eq(Bool, 0 <= i, true) = refl(Bool, true), acc: i64 = 0) -> i64 {
    if i < 50 with hi {
      let x = Array.get(i64, 50, a, i, ilo, hi);
      let row = loop (j: i64 = 0, ghost jlo: Eq(Bool, 0 <= j, true) = refl(Bool, true), c: i64 = 0) -> i64 {
        if j < 40 with hj {
          if x < Array.get(i64, 40, b, j, jlo, hj) { continue(j + 1, auto, c + 1) } else { continue(j + 1, auto, c) }
        } else {
          break(c)
        }
      };
      continue(i + 1, auto, acc + row)
    } else {
      break(acc)
    }
  };
  io.print_i64(pairs);
  Array.drop(i64, 50, a);
  Array.drop(i64, 40, b);
  0
}
"#;

#[test]
fn nested_loops_over_two_arrays() {
    let mut pairs = 0;
    for i in 0..50 {
        for j in 0..40 {
            if 3 * i < 4 * j {
                pairs += 1;
            }
        }
    }
    assert_eq!(run_all(NESTED), (format!("{pairs}\n"), 0));
}

/// Regression: an array whose elements are proofs stores nothing per element, and its
/// proof arguments are erased rather than lowered as runtime values.
#[test]
fn arrays_of_proofs() {
    let src = r#"
proc main() -> i64 {
  let a = Array.new(Eq(i64, 0, 0), 3, refl(i64, 0), refl(Bool, true));
  let a1 = Array.set(Eq(i64, 0, 0), 3, a, 1, refl(i64, 0), refl(Bool, true), refl(Bool, true));
  let p = Array.get(Eq(i64, 0, 0), 3, a1, 2, refl(Bool, true), refl(Bool, true));
  io.print_i64(Array.len(Eq(i64, 0, 0), 3, a1));
  Array.drop(Eq(i64, 0, 0), 3, a1);
  0
}
"#;
    assert_eq!(run_all(src), ("3\n".to_string(), 0));
}

/// New arrays of every small length and of some large ones, for elements of one word and of
/// several, all 0 or not, in memory that held other values, between two arrays that must not
/// change.
#[test]
fn fills_of_every_length_over_used_memory() {
    let src = r#"
type Shape { none, some(x: i64, y: i64), flag(b: Bool) }

fn weight(s: Shape) -> i64 {
  match s { none => 1, some(x, y) => 2 + (3 * x) + (5 * y), flag(b) => if b { 7 } else { 11 } }
}

proc dirt(n: i64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Unit {
  let a = Array.new(i64, n, -1, nonneg);
  let b = Array.new(i64, n, 77, nonneg);
  Array.drop(i64, n, a);
  Array.drop(i64, n, b)
}

proc sum(n: i64, ref a: Array(i64, n)) -> i64 {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), acc: i64 = 0) -> i64 {
    if i < n with h { continue(i + 1, auto, (acc * 3) + Array.get(i64, n, a, i, lo, h) + 1) } else { break(acc) }
  }
}

proc shapes(n: i64, ref a: Array(Shape, n)) -> i64 {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), acc: i64 = 0) -> i64 {
    if i < n with h { continue(i + 1, auto, (acc * 3) + weight(Array.get(Shape, n, a, i, lo, h))) } else { break(acc) }
  }
}

proc words(n: i64, fill: i64, ghost nonneg: Eq(Bool, 0 <= n, true), ghost small: Eq(Bool, n < 4000, true)) -> Unit {
  dirt((3 * n) + 8, auto);
  let before = Array.new(i64, 5, 2, auto);
  let a = Array.new(i64, n, fill, nonneg);
  let after = Array.new(i64, 5, 4, auto);
  io.print_i64(sum(n, a));
  io.print_i64((1000000 * sum(5, before)) + sum(5, after));
  Array.drop(i64, 5, before);
  Array.drop(i64, n, a);
  Array.drop(i64, 5, after)
}

proc data(n: i64, fill: Shape, ghost nonneg: Eq(Bool, 0 <= n, true), ghost small: Eq(Bool, n < 4000, true)) -> Unit {
  dirt((3 * n) + 8, auto);
  let before = Array.new(i64, 5, 2, auto);
  let a = Array.new(Shape, n, fill, nonneg);
  let after = Array.new(i64, 5, 4, auto);
  io.print_i64(shapes(n, a));
  io.print_i64((1000000 * sum(5, before)) + sum(5, after));
  Array.drop(i64, 5, before);
  Array.drop(Shape, n, a);
  Array.drop(i64, 5, after)
}

proc all(n: i64, ghost nonneg: Eq(Bool, 0 <= n, true), ghost small: Eq(Bool, n < 4000, true)) -> Unit {
  words(n, 0, nonneg, small);
  words(n, -1, nonneg, small);
  words(n, 72340172838076673, nonneg, small);
  words(n, 1234567890123, nonneg, small);
  data(n, Shape.none, nonneg, small);
  data(n, Shape.some(0, 0), nonneg, small);
  data(n, Shape.some(0, 9), nonneg, small);
  data(n, Shape.flag(false), nonneg, small);
  data(n, Shape.flag(true), nonneg, small)
}

proc main() -> i64 {
  let small = loop (n: i64 = 0, ghost lo: Eq(Bool, 0 <= n, true) = refl(Bool, true)) -> i64 {
    if n <= 40 with hi { all(n, lo, auto); continue(n + 1, auto) } else { break(0) }
  };
  all(127, auto, auto);
  all(128, auto, auto);
  all(129, auto, auto);
  all(3000, auto, auto);
  small
}
"#;
    let hash = |n: i64, each: i64| (0..n).fold(0i64, |acc, _| acc.wrapping_mul(3).wrapping_add(each));
    let mut want = String::new();
    for n in (0..=40).chain([127, 128, 129, 3000]) {
        for each in [1, 0, 72340172838076674, 1234567890124, 1, 2, 47, 11, 7] {
            want += &format!("{}\n{}\n", hash(n, each), 1_000_000 * hash(5, 3) + hash(5, 5));
        }
    }
    assert_eq!(run_all(src), (want, 0));
}
