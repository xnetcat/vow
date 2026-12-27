//! How deep the calls of a program go (`Nesting`): the number for each function is never less than what the interpreter counts
//! while the program runs, and there is none where nothing says so. The programs named after an attack are written to
//! have more calls active than a careless count says.

mod common;

use common::*;
use vow_backend::{Interpreter, Options};
use vow_lower::{lower_counted, Nesting};

/// Lowers `src`, runs it, and compares what was active with what `Nesting` says. Returns that and the most that was active, for the
/// function that a name of the lowered program starts with.
fn counted(files: &[&str]) -> Vec<(String, u64, u64)> {
    let env = check_files(files).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    let (p, Nesting { nested, origins }) = lower_counted(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}"));
    assert_eq!((nested.len(), origins.len()), (p.funcs.len(), p.funcs.len()));
    let mut it = Interpreter::new(&p).expect("valid program");
    it.count_active();
    let exit = it.run_main().expect("interpreter run");
    let deepest = it.deepest();
    let out: Vec<_> = p.funcs.iter().zip(nested.iter().zip(&deepest)).map(|(f, (n, d))| (f.name.clone(), *n, *d)).collect();
    for (name, n, d) in &out {
        assert!(*n == 0 || d <= n, "{name}: {d} active, at most {n} expected\n{out:#?}");
    }
    // The program does the same with the stack that this makes for it.
    let options = Options { nested, ..Options::default() };
    assert_eq!(native_with(&p, &options).exit, native_with(&p, &Options::default()).exit, "{exit:?}");
    out
}

/// The number for `name` and the most that was active.
fn of(all: &[(String, u64, u64)], name: &str) -> (u64, u64) {
    let (_, n, d) = all.iter().find(|(f, ..)| f == name).unwrap_or_else(|| panic!("no {name} in {all:#?}"));
    (*n, *d)
}

#[test]
fn a_measure_with_a_bound_gives_a_number() {
    let all = counted(&[r#"
fn sum(n: i64) -> i64 where n <= 100 decreases n { if n <= 0 { 0 } else { sum(n - 1) + n } }
fn between(lo: i64, hi: i64) -> i64 where 0 <= lo, hi <= 50 decreases hi - lo {
  if lo < hi { between(lo + 1, hi) + lo } else { 0 }
}
proc main() -> i64 { i64.rem(sum(100) + between(0, 50), 100) }
"#]);
    assert_eq!(of(&all, "sum"), (101, 101));
    assert_eq!(of(&all, "between"), (51, 51));
    assert_eq!(of(&all, "main"), (1, 1));
}

#[test]
fn what_has_no_bound_has_no_number() {
    let all = counted(&[r#"
fn sum(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { sum(n - 1) + n } }
type Nat: Own { zero, succ(n: Nat) }
fn size(n: Nat) -> i64 { match n { zero => 0, succ(m) => size(m) + 1 } }
proc down(n: i64) -> i64 { if n <= 0 { 0 } else { let r = down(n - 1); r + 1 } }
fn loops(n: i64, k: i64) -> i64 decreases n { if n <= 0 { k } else { loops(n - 1, k + 1) } }
proc main() -> i64 { let d = down(5); sum(20) + size(Nat.succ(Nat.succ(Nat.zero))) + d + loops(10, 0) }
"#]);
    assert_eq!(of(&all, "sum").0, 0);
    assert_eq!(of(&all, "size").0, 0);
    assert_eq!(of(&all, "down").0, 0);
    // A call in the last place is a loop.
    assert_eq!(of(&all, "loops"), (1, 1));
}

#[test]
fn halves_need_no_bound() {
    let all = counted(&[r#"
fn depth(n: i64) -> i64 decreases n { if n <= 1 { 1 } else { depth(i64.shr_u(n, 1)) + 1 } }
// The larger half of an odd number is more than a half.
fn count(lo: i64, hi: i64) -> i64 where 0 <= lo, lo <= hi decreases hi - lo {
  if hi - lo < 2 { hi - lo } else {
    let mid = lo + i64.shr_u(hi - lo, 1);
    count(lo, mid) + count(mid, hi)
  }
}
fn digits(n: i64) -> i64 decreases n { if n < 10 { 1 } else { digits(i64.div(n, 10)) + 1 } }
// Only one of the two calls halves.
fn skew(n: i64) -> i64 decreases n { if n <= 1 { 1 } else { skew(i64.div(n, 2)) + skew(n - 1) } }
proc main() -> i64 { depth(9223372036854775807) + i64.rem(count(0, 777), 7) + digits(9223372036854775807) + i64.rem(skew(9), 5) }
"#]);
    assert_eq!(of(&all, "depth"), (110, 63));
    assert_eq!(of(&all, "count").0, 110);
    assert_eq!(of(&all, "digits"), (110, 19));
    assert_eq!(of(&all, "skew").0, 0);
}

/// `inner` starts anew each time that `outer` calls it.
#[test]
fn attack_an_inner_recursion_starts_again() {
    let all = counted(&[r#"
fn inner(n: i64, k: (x: i64) -> i64) -> i64 where n <= 6 decreases n {
  if n <= 0 { k(0) } else { inner(n - 1, k) + 1 }
}
fn outer(n: i64) -> i64 where n <= 4 decreases n {
  if n <= 0 { 0 } else { inner(6, fn(x: i64) => outer(n - 1)) + 1 }
}
proc main() -> i64 { outer(4) }
"#]);
    assert_eq!(of(&all, "outer"), (5, 5));
    let (n, d) = of(&all, "inner");
    assert_eq!((n, d), (6 * 7, 4 * 7));
}

/// Three levels, each starting the next one anew.
#[test]
fn attack_three_levels() {
    let all = counted(&[r#"
fn a(n: i64, k: (x: i64) -> i64) -> i64 where n <= 2 decreases n { if n <= 0 { k(0) } else { a(n - 1, k) + 1 } }
fn b(n: i64, k: (x: i64) -> i64) -> i64 where n <= 3 decreases n {
  if n <= 0 { k(0) } else { a(2, fn(x: i64) => b(n - 1, k)) + 1 }
}
fn c(n: i64) -> i64 where n <= 2 decreases n { if n <= 0 { 0 } else { b(3, fn(x: i64) => c(n - 1)) + 1 } }
proc main() -> i64 { c(2) }
"#]);
    assert_eq!(of(&all, "c"), (3, 3));
    assert!(all.iter().filter(|(f, ..)| f == "a" || f == "b").all(|(_, n, d)| *n > 0 && *d > 1), "{all:#?}");
}

/// A lambda that an older call made runs on top of a newer one, with the same measure once more.
#[test]
fn attack_a_lambda_of_an_older_call() {
    let all = counted(&[r#"
fn zero(x: i64) -> i64 { 0 }
fn f(n: i64, k: (x: i64) -> i64) -> i64 where n <= 9 decreases n {
  if n <= 0 { k(0) + 1 } else if i64.rem(n, 2) == 0 { k(1) + 1 } else { f(n - 1, fn(x: i64) => f(n - 1, zero) + f(n - 1, fn(y: i64) => f(n - 1, zero))) + 1 }
}
proc main() -> i64 { f(9, zero) }
"#]);
    let versions: Vec<_> = all.iter().filter(|(f, ..)| f == "f").collect();
    assert!(versions.iter().any(|(_, n, _)| *n == 0), "{all:#?}");
}

/// The functions passed change places, and what is passed calls the function too.
#[test]
fn attack_functions_that_change_places() {
    counted(&[r#"
fn f(n: i64, a: (x: i64) -> i64, b: (x: i64) -> i64) -> i64 where n <= 5 decreases n {
  if n <= 0 { a(0) + b(0) } else { f(n - 1, b, a) + 1 }
}
fn g(n: i64) -> i64 where n <= 3 decreases n {
  if n <= 0 { 0 } else { f(5, fn(x: i64) => g(n - 1), fn(x: i64) => x) + 1 }
}
proc main() -> i64 { g(3) + f(5, fn(x: i64) => f(4, fn(y: i64) => g(2), fn(y: i64) => 1), fn(x: i64) => 2) }
"#]);
}

/// Several instances of one function in one circle count together.
#[test]
fn attack_instances_for_several_types() {
    let all = counted(&[r#"
type Pair(A: Type, B: Type) { pair(a: A, b: B) }
fn f(ghost A: Type, ghost B: Type, n: i64, a: A, b: B) -> i64 where n <= 9 decreases n {
  if n <= 0 { 0 } else { f(B, A, n - 1, b, a) + 1 }
}
proc main() -> i64 { f(i64, Bool, 9, 1, true) }
"#]);
    let total: u64 = all.iter().filter(|(f, ..)| f.starts_with("f(")).map(|(_, _, d)| d).sum();
    assert_eq!(total, 10, "{all:#?}");
}

/// The recursion under a constructor becomes a loop, the one beside it stays.
#[test]
fn the_second_version_of_a_function_counts_as_the_first() {
    let all = counted(&[r#"
type Tree: Own { leaf, node(l: Tree, x: i64, r: Tree) }
fn make(n: i64) -> Tree where n <= 8 decreases n {
  if n <= 0 { Tree.leaf } else { Tree.node(make(n - 1), n, make(n - 1)) }
}
fn sum(t: Tree) -> i64 { match t { leaf => 0, node(l, x, r) => sum(l) + x + sum(r) } }
proc main() -> i64 { i64.rem(sum(make(8)), 200) }
"#]);
    assert_eq!(of(&all, "make"), (1, 1));
    assert_eq!(of(&all, "make.to"), (9, 8));
    assert_eq!(of(&all, "sum").0, 0);
}

#[test]
fn a_loop_in_a_recursion_and_a_recursion_in_a_loop() {
    let all = counted(&[r#"
fn f(n: i64) -> i64 where n <= 4 decreases n { if n <= 0 { 1 } else { f(n - 1) + f(n - 1) } }
proc main() -> i64 {
  let t = loop (i: i64 = 0, s: i64 = 0) -> i64 { if i < 5 { continue(i + 1, s + f(4)) } else { break(s) } };
  i64.rem(t, 100)
}
"#]);
    assert_eq!(of(&all, "f"), (5, 5));
    assert!(all.iter().filter(|(f, ..)| f.contains("loop")).all(|(_, n, d)| (*n, *d) == (1, 1)), "{all:#?}");
}

/// The call in the last place is a loop, and the other one gets the smaller part. With two instances the call in the last
/// place is one of the other function, which is a jump.
#[test]
fn a_call_in_the_last_place_takes_no_stack() {
    let all = counted(&[r#"
fn less(n: i64, s: i64) -> i64 decreases n {
  if n < 2 { s } else {
    let half = i64.shr_u(n, 1);
    let s = less(half, s + 1);
    less(n - 1, s)
  }
}
proc main() -> i64 { i64.rem(less(40, 0), 100) }
"#]);
    assert_eq!(of(&all, "less").0, 110);
    let all = counted(&[r#"
fn swap(ghost A: Type, ghost B: Type, n: i64, a: A, b: B) -> i64 decreases n {
  if n <= 0 { 0 } else { swap(B, A, n - 1, b, a) }
}
proc main() -> i64 { swap(i64, Bool, 500, 1, true) }
"#]);
    assert!(all.iter().filter(|(f, ..)| f.starts_with("swap")).all(|(_, n, d)| *n == 1 && *d <= 1), "{all:#?}");
}

/// Procs that call each other only last are one function that is active once, however long they go on.
#[test]
fn jumps_are_no_recursion() {
    let all = counted(&[r#"
rec {
  proc even(n: i64) -> i64 { if n == 0 { 7 } else { odd(n - 1) } }
  proc odd(n: i64) -> i64 { if n == 0 { 8 } else { third(n - 1, n) } }
  proc third(n: i64, m: i64) -> i64 {
    let k = loop (i: i64 = 0) -> i64 { if i < 3 { continue(i + 1) } else { break(i) } };
    if n == 0 { m + k } else if n < 0 { third(n + 1, k) } else { even(n - 1) }
  }
}
proc main() -> i64 { even(3_000_000) + odd(1) }
"#]);
    assert_eq!(of(&all, "even+odd+third"), (1, 1));
    assert!(all.iter().all(|(_, n, d)| *n == 1 && *d <= 1), "{all:#?}");
}

/// One call that is not the last makes it a recursion, for ever for all that is known.
#[test]
fn a_call_beside_the_jumps_has_no_bound() {
    let all = counted(&[r#"
rec {
  proc even(n: i64) -> i64 { if n == 0 { 7 } else { odd(n - 1) } }
  proc odd(n: i64) -> i64 { if n == 0 { 8 } else if n < 40 { let r = even(n - 1); r + 1 } else { even(n - 1) } }
}
proc main() -> i64 { even(100) }
"#]);
    let (n, d) = of(&all, "even+odd");
    assert!(n == 0 && d > 10, "{all:#?}");
}

/// `outer` starts `inner` anew by a jump, on top of the calls of `inner` that wait: there are more of these than one `inner` has.
#[test]
fn attack_a_jump_starts_an_inner_recursion_again() {
    let all = counted(&[r#"
fn inner(n: i64, k: (x: i64) -> i64) -> i64 where n <= 6 decreases n {
  if n <= 0 { k(0) } else { inner(n - 1, k) + 1 }
}
fn outer(n: i64) -> i64 where n <= 4 decreases n {
  if n <= 0 { 0 } else { inner(6, fn(x: i64) => outer(n - 1)) }
}
proc main() -> i64 { outer(4) }
"#]);
    let whole = |(f, ..): &&(String, u64, u64)| f.contains('+');
    let (_, n, d) = all.iter().find(whole).expect("they are one function");
    assert!(*d > 4 * 6 && n >= d && *n <= 6 * 7 + 1, "{all:#?}");
    // The same where a jump leaves a loop, which is a function of its own then.
    let all = counted(&[r#"
fn inner(n: i64, k: (x: i64) -> i64) -> i64 where n <= 6 decreases n {
  if n <= 0 { k(0) } else if n == 5 { inner(n - 1, k) } else { inner(n - 1, k) + 1 }
}
fn outer(n: i64) -> i64 where n <= 4 decreases n {
  if n <= 0 { 0 } else { inner(6, fn(x: i64) => if x > 0 { 1 } else { outer(n - 1) }) }
}
proc main() -> i64 { outer(4) }
"#]);
    // A call that waits is one of the loop: what has the old name runs it first.
    let (n, d) = of(&all, "inner.rounds");
    assert!(d > 4 * 5 && n >= d, "{all:#?}");
    let (_, n, d) = all.iter().find(whole).expect("they are one function");
    assert!(*d > 1 && n >= d, "{all:#?}");
}

/// What the library does with sorting has a bound for vectors of any length.
#[test]
fn sorting_has_a_bound() {
    let all = counted(&[
        "std/vec.vow",
        "std/sort.vow",
        r#"
fn next(x: i64) -> i64 { x * 6364136223846793005 + 1442695040888963407 }
proc build(n: i64) -> vec.Vec(i64) {
  loop (i: i64 = 0, x: i64 = 1, v: vec.Vec(i64) = vec.new(i64)) -> vec.Vec(i64) {
    if i < n { continue(i + 1, next(x), vec.push(i64, v, i64.shr_u(x, 40))) } else { break(v) }
  }
}
proc main() -> i64 {
  let v = sort.vec(i64, build(3000), fn(a: i64, b: i64) => a <= b);
  let n = vec.len(i64, v);
  vec.drop(i64, v);
  let v = sort.stable(i64, build(3000), fn(a: i64, b: i64) => a <= b);
  let m = vec.len(i64, v);
  vec.drop(i64, v);
  i64.div(n + m, 100)
}
"#,
    ]);
    assert!(all.iter().any(|(_, _, d)| *d > 3), "nothing is recursive: {all:#?}");
    assert!(all.iter().all(|(_, n, _)| *n > 0), "{all:#?}");
}

/// The `fn`s of a group decrease one measure together, so their calls together are at most as many as it allows.
#[test]
fn functions_that_call_each_other() {
    let all = counted(&[r#"
rec {
  fn up(n: i64) -> i64 where n <= 30 decreases n { if n <= 0 { 1 } else { down(n - 1) + n } }
  fn down(n: i64) -> i64 where n <= 30 decreases n { if n <= 0 { 2 } else { up(n - 1) * 3 - up(n - 1) } }
}
proc main() -> i64 { i64.rem(up(18), 100) }
"#]);
    assert_eq!((of(&all, "up").0, of(&all, "down").0), (31, 31), "{all:#?}");
    // Each step takes one of the measure, and `half` calls itself, too.
    let all = counted(&[r#"
rec {
  fn whole(n: i64) -> i64 where n <= 20 decreases 2 * n + 1 { if n <= 0 { 0 } else { half(n) + 1 } }
  fn half(n: i64) -> i64 where 0 <= n, n <= 20 decreases 2 * n { if n <= 1 { 0 } else if n < 5 { half(n - 1) + 1 } else { whole(n - 1) + 2 } }
}
proc main() -> i64 { i64.rem(whole(20), 100) }
"#]);
    let (n, d) = of(&all, "whole");
    assert!((d..=60).contains(&n) && d > 10, "{all:#?}");
}

/// One member without a bound takes it from all: the other would count only its own calls.
#[test]
fn attack_a_group_with_one_bound() {
    let all = counted(&[r#"
rec {
  fn first(n: i64) -> i64 where n <= 1000 decreases n { if n <= 0 { 1 } else if n < 5 { first(n - 1) + 1 } else { second(n - 1) + n } }
  fn second(n: i64) -> i64 decreases n { if n <= 0 { 2 } else if n < 900 { first(n - 1) + 1 } else { second(n - 1) + 1 } }
}
proc main() -> i64 { i64.rem(second(5000), 100) }
"#]);
    assert_eq!((of(&all, "first").0, of(&all, "second").0), (0, 0), "{all:#?}");
    assert!(of(&all, "second").1 > 4000, "{all:#?}");
}

/// A member calls the other in a function that it passes on, and a function of the circle that is no member calls itself in between.
#[test]
fn attack_a_group_through_a_function() {
    let all = counted(&[r#"
fn times(k: i64, f: (x: i64) -> i64) -> i64 where k <= 4 decreases k { if k <= 0 { 0 } else { times(k - 1, f) + f(k) } }
rec {
  fn left(n: i64) -> i64 where n <= 6 decreases n { if n <= 0 { 1 } else { times(2, fn(x: i64) => right(n - 1) + x) + 1 } }
  fn right(n: i64) -> i64 where n <= 6 decreases n { if n <= 0 { 1 } else { times(3, fn(x: i64) => left(n - 1) - x) + 1 } }
}
proc main() -> i64 { i64.rem(left(6), 100) }
"#]);
    assert!(all.iter().filter(|(f, ..)| f.starts_with("left") || f.starts_with("right")).all(|(_, n, _)| *n > 0), "{all:#?}");
    assert!(all.iter().any(|(f, _, d)| f.starts_with("times") && *d > 6), "{all:#?}");
}

/// The same of procs that say what they end by, also where only some of the calls take stack, and with a member that is on no circle.
#[test]
fn procs_that_call_each_other_and_end() {
    let all = counted(&[r#"
rec {
  proc up(n: i64) -> i64 where n <= 30 ends by n { if n <= 0 { 1 } else { let r = down(n - 1); r + n } }
  proc down(n: i64) -> i64 where n <= 30 ends by n { if n <= 0 { out(4) } else { let a = up(n - 1); let b = up(n - 1); a * 3 - b } }
  proc out(n: i64) -> i64 where n <= 5 ends by n { if n <= 0 { 1 } else { let r = out(n - 1); r + 1 } }
}
proc main() -> i64 { let r = up(18); i64.rem(r, 100) }
"#]);
    assert_eq!((of(&all, "up").0, of(&all, "down").0, of(&all, "out").0), (31, 31, 6), "{all:#?}");
    let all = counted(&[r#"
rec {
  proc a(n: i64) -> i64 where n <= 40 ends by n { if n <= 0 { 1 } else if n < 20 { b(n - 1) } else { let r = b(n - 1); r + n } }
  proc b(n: i64) -> i64 where n <= 40 ends by n { if n <= 0 { 2 } else if n < 10 { let r = a(n - 1); r + 1 } else { a(n - 1) } }
}
proc main() -> i64 { let r = a(40); i64.rem(r, 100) }
"#]);
    assert!(all.iter().any(|(_, _, d)| *d > 5) && all.iter().all(|(_, n, _)| *n > 0), "{all:#?}");
    // Nothing says how large the measure of one of them is, so nobody knows.
    let all = counted(&[r#"
rec {
  proc a(n: i64) -> i64 where n <= 40 ends by n { if n <= 0 { 1 } else { let r = b(n - 1); r + n } }
  proc b(n: i64) -> i64 ends by n { if n <= 0 { 2 } else if n < 40 { let r = a(n - 1); r + 1 } else { let r = b(n - 1); r + 1 } }
}
proc main() -> i64 { let r = b(300); i64.rem(r, 100) }
"#]);
    assert_eq!((of(&all, "a").0, of(&all, "b").0), (0, 0), "{all:#?}");
    assert!(of(&all, "b").1 > 200, "{all:#?}");
}

/// Members that go on with each other last are jumps, and take one frame whatever the measure.
#[test]
fn members_that_only_jump() {
    let all = counted(&[r#"
rec {
  fn even(n: i64) -> Bool decreases n { if n <= 0 { true } else { odd(n - 1) } }
  fn odd(n: i64) -> Bool decreases n { if n <= 0 { false } else { even(n - 1) } }
}
proc main() -> i64 { if even(100000) { 0 } else { 1 } }
"#]);
    assert_eq!(of(&all, "even+odd").0, 1, "{all:#?}");
}

/// `outer` is written with `via`, and what runs in the circle is `via.deep`, which has calls below that of `k` and more than one of them
/// active. The number for `outer` stays, and those for the others are never too small.
#[test]
fn a_function_that_is_replaced_in_a_circle() {
    let text = r#"
fn via(k: (x: i64) -> i64, n: i64) -> i64 { k(n) }
fn via.down(k: (x: i64) -> i64, n: i64, left: i64) -> i64 where left <= 7 decreases left {
  if left <= 0 { k(n) } else { via.down(k, n, left - 1) +% 0 }
}
fn via.down_is(k: (x: i64) -> i64, n: i64, left: i64) -> Eq(i64, via.down(k, n, left), k(n)) where left <= 7 decreases left {
  if left <= 0 { auto } else { let h = via.down_is(k, n, left - 1); auto }
}
fn via.deep(k: (x: i64) -> i64, n: i64) -> i64 { via.down(k, n, 7) }
fn via.deep_is(k: (x: i64) -> i64, n: i64) -> Eq(i64, via(k, n), via.deep(k, n)) { via.down_is(k, n, 7); auto }
fn outer(n: i64) -> i64 where n <= 4 decreases n { if n <= 0 { 0 } else { via(fn(x: i64) => outer(n - 1), n) + 1 } }
proc main() -> i64 { outer(4) }
"#;
    let slow = counted(&[text]);
    assert_eq!(of(&slow, "outer"), (5, 5));
    let all = counted(&[&text.replace("fn via.deep_is", "compile fn via.deep_is")]);
    assert_eq!(of(&all, "outer"), (5, 5));
    assert!(!all.iter().any(|(f, ..)| f == "via"), "{all:#?}");
    let (n, d) = of(&all, "via.down");
    assert_eq!(d, 4 * 8);
    assert!(d <= n, "{n}");
}
