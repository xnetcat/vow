//! `std/sort.vow` on vectors longer than its sorting networks take, compared with Rust's sort:
//! inputs with a pattern, elements that own memory, numbers of any size as keys, orders that
//! are none, and an input made against the choice of the pivots. Everything runs on all targets with leak checks.

mod common;

use common::*;
use vow_backend::Interpreter;

const VEC: &str = "std/vec.vow";
const SORT: &str = "std/sort.vow";

const PATTERNS: i64 = 9;

/// The key at `i` of `n`, from the pseudo-random `x`; `VALUE` is the same in Vow.
fn value(pattern: i64, i: i64, n: i64, x: i64) -> i64 {
    match pattern {
        0 => x,
        1 => i,
        2 => n - i,
        3 => x & 3,
        4 => i.min(n - i),
        5 => {
            if i < n - 5 {
                i * 1000
            } else {
                x & 0xFFFF
            }
        }
        6 => 7,
        7 => i & 15,
        _ => {
            if i == 0 {
                1 << 40
            } else {
                i
            }
        }
    }
}

const VALUE: &str = "
fn value(pattern: i64, i: i64, n: i64, x: i64) -> i64 {
  match pattern {
    0 => x,
    1 => i,
    2 => n - i,
    3 => i64.and(x, 3),
    4 => if i < n - i { i } else { n - i },
    5 => if i < n - 5 { i * 1000 } else { i64.and(x, 65535) },
    6 => 7,
    7 => i64.and(i, 15),
    _ => if i == 0 { 1099511627776 } else { i },
  }
}
fn next(x: i64) -> i64 { x * 6364136223846793005 + 1442695040888963407 }
";

fn keys(pattern: i64, n: i64) -> Vec<i64> {
    let mut x = n;
    (0..n)
        .map(|i| {
            x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            value(pattern, i, n, (x as u64 >> 20) as i64)
        })
        .collect()
}

/// Lengths around the one from which on a range is divided, and around the growth of vectors.
const LENGTHS: [i64; 20] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 32, 33, 64, 65, 129, 1000];

/// Records of a key, a string that they own, and where they were: in order, and still the
/// same records.
#[test]
fn records_that_own_memory() {
    let src = format!(
        r#"{VALUE}
type Item : Own {{ item(key: i64, name: Str, at: i64) }}
proc items(pattern: i64, n: i64) -> vec.Vec(Item) {{
  loop (i: i64 = 0, x: i64 = n, v: vec.Vec(Item) = vec.new(Item)) -> vec.Vec(Item) {{
    if i < n {{
      let x = next(x);
      let k = value(pattern, i, n, i64.shr_u(x, 20));
      continue(i + 1, x, vec.push(Item, v, Item.item(k, Str.from_i64(k), i)))
    }} else {{ break(v) }}
  }}
}}
fn by_key(ref a: Item, ref b: Item) -> Bool {{ a.key <= b.key }}
fn by_name(ref a: Item, ref b: Item) -> Bool {{ sort.str_le(a.name, b.name) }}
fn by_last_digit(ref a: Item, ref b: Item) -> Bool {{ i64.and(a.key, 7) <= i64.and(b.key, 7) }}
fn drop(i: Item) -> Unit {{ let item(key, name, at) = i; Str.drop(name) }}
// One number for the keys in their order, and one for the pairs of key and place in any order.
proc report(ref v: vec.Vec(Item)) -> Unit {{
  io.print_i64(vec.fold(Item, i64, v, 7, fn(h: i64, ref i: Item) => h * 31 + i.key));
  io.print_i64(vec.fold(Item, i64, v, 0, fn(h: i64, ref i: Item) => h + (i.key + 1) * (i.at * i.at + 5) + Str.len(i.name)));
}}
proc one(pattern: i64, n: i64) -> Unit {{
  let v = sort.vec(Item, items(pattern, n), by_key);
  report(v);
  let v = sort.vec(Item, v, by_name);
  report(v);
  vec.free_all(Item, v, drop);
  // Equal ones keep their order: that of `items` first, then that by the keys.
  let v = sort.stable(Item, items(pattern, n), by_last_digit);
  io.print_i64(vec.fold(Item, i64, v, 7, fn(h: i64, ref i: Item) => h * 31 + i.at));
  let v = sort.stable(Item, v, by_name);
  io.print_i64(vec.fold(Item, i64, v, 7, fn(h: i64, ref i: Item) => h * 31 + i.at));
  report(v);
  vec.free_all(Item, v, drop)
}}
proc main() -> i64 {{
  loop (p: i64 = 0) -> Unit {{
    if p < {PATTERNS} {{ {} continue(p + 1) }} else {{ break(Unit.unit) }}
  }};
  0
}}
"#,
        LENGTHS.map(|n| format!("one(p, {n}); ")).concat()
    );
    let mut want = String::new();
    for p in 0..PATTERNS {
        for n in LENGTHS {
            let mut all: Vec<(i64, i64)> = keys(p, n).into_iter().zip(0..).collect();
            let start = all.clone();
            let report = |want: &mut String, all: &[(i64, i64)]| {
                let order = all.iter().fold(7i64, |h, (k, _)| h.wrapping_mul(31).wrapping_add(*k));
                let same = all
                    .iter()
                    .fold(0i64, |h, (k, at)| h.wrapping_add((k + 1).wrapping_mul(at * at + 5)).wrapping_add(k.to_string().len() as i64));
                want.push_str(&format!("{order}\n{same}\n"));
            };
            all.sort_by_key(|(k, _)| *k);
            report(&mut want, &all);
            all.sort_by_key(|(k, _)| k.to_string());
            report(&mut want, &all);
            let places = |all: &[(i64, i64)]| all.iter().fold(7i64, |h, (_, at)| h.wrapping_mul(31).wrapping_add(*at));
            let mut all = start;
            all.sort_by_key(|(k, _)| k & 7);
            want += &format!("{}\n", places(&all));
            all.sort_by_key(|(k, _)| k.to_string());
            want += &format!("{}\n", places(&all));
            report(&mut want, &all);
        }
    }
    assert_eq!(run_all_files(&[VEC, SORT, &src]), (want, 0));
}

/// The keys that `sort.by_key` gets: all bits, few bits, both ends of the numbers, numbers whose
/// first digits are the same for many, and an order that is there already or turned round.
const KEYS: &str = "
fn key(pattern: i64, i: i64, n: i64, x: i64) -> i64 {
  match pattern {
    0 => x,
    1 => i64.shr_s(x, i64.and(x, 63)),
    2 => if i64.and(x, 1048576) == 0 { -9223372036854775808 + i64.and(x, 3) } else { 9223372036854775807 - i64.and(x, 3) },
    3 => i64.and(i64.shr_u(x, 30), 1) - 1,
    4 => i64.shl(i64.and(i64.shr_u(x, 30), 4095), 52),
    5 => 5 - i,
    6 => i64.div(i, 3) - 700,
    7 => if i == n - 1 { -1 } else { i },
    _ => 1311768467463790320 + i64.and(i64.shr_u(x, 30), 65535),
  }
}
fn next(x: i64) -> i64 { x * 6364136223846793005 + 1442695040888963407 }
";

fn key(pattern: i64, i: i64, n: i64, x: i64) -> i64 {
    match pattern {
        0 => x,
        1 => x >> (x & 63),
        2 if x & 1_048_576 == 0 => i64::MIN + (x & 3),
        2 => i64::MAX - (x & 3),
        3 => ((x as u64 >> 30) & 1) as i64 - 1,
        4 => (((x as u64 >> 30) & 4095) << 52) as i64,
        5 => 5 - i,
        6 => i / 3 - 700,
        7 if i == n - 1 => -1,
        7 => i,
        _ => 1_311_768_467_463_790_320 + ((x as u64 >> 30) & 65535) as i64,
    }
}

/// Records by a number: in order, and still the same records.
#[test]
fn records_by_a_number() {
    const BY: [i64; 4] = [7, 1023, 1024, 6000];
    let src = format!(
        r#"{KEYS}
type Item : Own {{ item(key: i64, name: Str, at: i64) }}
fn drop(i: Item) -> Unit {{ let item(key, name, at) = i; Str.drop(name) }}
proc one(pattern: i64, n: i64) -> Unit {{
  let v = loop (i: i64 = 0, x: i64 = n, v: vec.Vec(Item) = vec.new(Item)) -> vec.Vec(Item) {{
    if i < n {{
      let x = next(x);
      let k = key(pattern, i, n, x);
      continue(i + 1, x, vec.push(Item, v, Item.item(k, Str.from_i64(k), i)))
    }} else {{ break(v) }}
  }};
  let v = sort.by_key(v, fn(ref i: Item) => i.key);
  io.print_i64(vec.fold(Item, i64, v, 7, fn(h: i64, ref i: Item) => h * 31 + i.key));
  io.print_i64(vec.fold(Item, i64, v, 0, fn(h: i64, ref i: Item) => h + (i.key + 1) * (i.at * i.at + 5) + Str.len(i.name)));
  vec.free_all(Item, v, drop)
}}
proc main() -> i64 {{
  loop (p: i64 = 0) -> Unit {{
    if p < {PATTERNS} {{ {} continue(p + 1) }} else {{ break(Unit.unit) }}
  }};
  0
}}
"#,
        BY.map(|n| format!("one(p, {n}); ")).concat()
    );
    let mut want = String::new();
    for p in 0..PATTERNS {
        for n in BY {
            let mut x = n;
            let mut all: Vec<(i64, i64)> = (0..n)
                .map(|i| {
                    x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
                    (key(p, i, n, x), i)
                })
                .collect();
            all.sort_unstable();
            let order = all.iter().fold(7i64, |h, (k, _)| h.wrapping_mul(31).wrapping_add(*k));
            let same = all.iter().fold(0i64, |h, (k, at)| {
                h.wrapping_add(k.wrapping_add(1).wrapping_mul(at * at + 5)).wrapping_add(k.to_string().len() as i64)
            });
            want.push_str(&format!("{order}\n{same}\n"));
        }
    }
    assert_eq!(run_all_files(&[VEC, SORT, &src]), (want, 0));
}

/// No order of the elements makes the stable sort much slower: the interpreter counts.
#[test]
fn stable_for_any_input() {
    let calls: Vec<u64> = (0..PATTERNS)
        .map(|p| {
            let src = format!(
                "{VALUE}
proc main() -> i64 {{
  let v = loop (i: i64 = 0, x: i64 = 3, v: vec.Vec(i64) = vec.new(i64)) -> vec.Vec(i64) {{
    if i < 6000 {{ let x = next(x); continue(i + 1, x, vec.push(i64, v, value({p}, i, 6000, i64.shr_u(x, 20)))) }} else {{ break(v) }}
  }};
  vec.drop(i64, sort.stable(i64, v, fn(a: i64, b: i64) => i64.shr_s(a, 2) <= i64.shr_s(b, 2)));
  0
}}
"
            );
            let env = check_files(&[VEC, SORT, &src]).unwrap_or_else(|d| panic!("{d:#?}"));
            let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("{d:#?}"));
            let mut it = Interpreter::new(&p).expect("valid program");
            it.set_fuel(1 << 40);
            it.run_main().expect("interpreter run");
            (1u64 << 40) - it.fuel()
        })
        .collect();
    println!("{calls:?}");
    assert!(calls.iter().all(|n| *n < 2 * calls[0]), "{calls:?}");
}

/// What is no order ends as well, with the same elements: answers that depend on the pair,
/// that are always the same, and that contradict each other.
#[test]
fn answers_that_are_no_order() {
    let src = r#"
fn first(ref s: Str) -> i64 { if 0 < Str.len(s) { Str.byte(s, 0) } else { 0 } }
fn mixed(a: i64, b: i64) -> i64 { i64.shr_u((a * 7919 + b) * 6364136223846793005, 40) }
proc go(n: i64, le: (ref a: Str, ref b: Str) -> Bool) -> Unit {
  let v = loop (i: i64 = 0, v: vec.Vec(Str) = vec.new(Str)) -> vec.Vec(Str) {
    if i < n { continue(i + 1, vec.push(Str, v, Str.from_i64(i * i * i))) } else { break(v) }
  };
  let v = sort.stable(Str, sort.vec(Str, v, le), le);
  io.print_i64(vec.fold(Str, i64, v, 0, fn(a: i64, ref s: Str) => a + Str.len(s) * Str.len(s) + first(s)));
  vec.free_all(Str, v, Str.drop)
}
proc all(n: i64) -> Unit {
  go(n, fn(ref a: Str, ref b: Str) => i64.and(mixed(Str.len(a), first(b)), 1) == 0);
  go(n, fn(ref a: Str, ref b: Str) => i64.and(mixed(first(a), Str.len(b)), 7) == 0);
  go(n, fn(ref a: Str, ref b: Str) => true);
  go(n, fn(ref a: Str, ref b: Str) => false);
  go(n, fn(ref a: Str, ref b: Str) => !sort.str_le(a, b));
}
proc main() -> i64 { all(5); all(18); all(100); all(700); 0 }
"#;
    let mut want = String::new();
    for n in [5i64, 18, 100, 700] {
        let sum: i64 = (0..n).map(|i| (i * i * i).to_string()).map(|s| (s.len() * s.len()) as i64 + i64::from(s.as_bytes()[0])).sum();
        want.push_str(&format!("{sum}\n").repeat(5));
    }
    assert_eq!(run_all_files(&[VEC, SORT, src]), (want, 0));
}

/// The pairs that `sort.few` puts in order, for each number of elements.
#[rustfmt::skip]
const NETWORKS: [&[(usize, usize)]; 9] = [
    &[],
    &[],
    &[(0, 1)],
    &[(0, 2), (0, 1), (1, 2)],
    &[(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)],
    &[(0, 3), (1, 4), (0, 2), (1, 3), (0, 1), (2, 4), (1, 2), (3, 4), (2, 3)],
    &[(0, 5), (1, 3), (2, 4), (1, 2), (3, 4), (0, 3), (2, 5), (0, 1), (2, 3), (4, 5), (1, 2), (3, 4)],
    &[(0, 6), (2, 3), (4, 5), (0, 2), (1, 4), (3, 6), (0, 1), (2, 5), (3, 4), (1, 2), (4, 6), (2, 3), (4, 5), (1, 2), (3, 4), (5, 6)],
    &[(0, 2), (1, 3), (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7), (0, 1), (2, 3), (4, 5), (6, 7), (2, 4), (3, 5), (1, 4), (3, 6), (1, 2), (3, 4), (5, 6)],
];

/// The same steps as `sort.quick`, without its limit, on elements whose order an adversary
/// chooses while it is asked (M. D. McIlroy, "A Killer Adversary for Quicksort").
struct Killer {
    v: Vec<usize>,
    /// The value of each element, `GAS` as long as it is open.
    val: Vec<i64>,
    solid: i64,
    candidate: usize,
    asked: u64,
}

const GAS: i64 = i64::MAX;

impl Killer {
    fn against(n: usize) -> Killer {
        let mut k = Killer { v: (0..n).collect(), val: vec![GAS; n], solid: 0, candidate: 0, asked: 0 };
        k.quick(0, n);
        k
    }

    fn test(&mut self, i: usize, j: usize) -> bool {
        self.asked += 1;
        let (x, y) = (self.v[i], self.v[j]);
        if self.val[x] == GAS && self.val[y] == GAS && x != y {
            let fixed = if x == self.candidate { x } else { y };
            self.val[fixed] = self.solid;
            self.solid += 1;
        }
        if self.val[x] == GAS {
            self.candidate = x;
        } else if self.val[y] == GAS {
            self.candidate = y;
        }
        self.val[x] <= self.val[y]
    }

    fn median(&mut self, i: usize, j: usize, k: usize) -> usize {
        match (self.test(i, j), self.test(i, k)) {
            (true, true) => {
                if self.test(j, k) {
                    j
                } else {
                    k
                }
            }
            (true, false) | (false, true) => i,
            _ => {
                if self.test(j, k) {
                    k
                } else {
                    j
                }
            }
        }
    }

    fn pivot(&mut self, x: usize, step: usize) -> usize {
        let at = [x, x + step * 4, x + step * 7];
        let [i, j, k] = if step < 8 { at } else { at.map(|x| self.pivot(x, step / 8)) };
        self.median(i, j, k)
    }

    fn quick(&mut self, mut lo: usize, mut hi: usize) {
        while hi - lo > 8 {
            let p = self.pivot(lo, (hi - lo) / 8);
            let least = lo > 0 && self.test(p, lo - 1);
            self.v.swap(lo, p);
            let mut m = lo + 1;
            for i in lo + 1..hi {
                let first = if least { self.test(i, lo) } else { !self.test(lo, i) };
                self.v.swap(i, m);
                m += usize::from(first);
            }
            if least {
                lo = m;
                continue;
            }
            self.v.swap(lo, m - 1);
            if m - lo < hi - m {
                self.quick(lo, m - 1);
                lo = m;
            } else {
                self.quick(m, hi);
                hi = m - 1;
            }
        }
        for (i, j) in NETWORKS[hi - lo] {
            if !self.test(lo + i, lo + j) {
                self.v.swap(lo + i, lo + j);
            }
        }
    }
}

/// An input made against the pivots does not take more than O(n log n) steps: the division
/// stops, and what is left is a heapsort. The interpreter counts the calls.
#[test]
fn no_input_takes_much_longer_than_others() {
    // As `vow` runs the interpreter: Windows gives a test less stack than this takes.
    vow_core::stack::with_big_stack(steps_of_the_worst_input);
}

fn steps_of_the_worst_input() {
    let n = 12000usize;
    let killer = Killer::against(n);
    // `sort.budget`: with 14 halvings of `n`.
    let limit = 2 * 14 * n as u64;
    assert!(killer.asked > 5 * limit, "{} comparisons: this is no bad input", killer.asked);
    let random: Vec<i64> = keys(0, n as i64).iter().map(|k| k & 0xFFFF_FFFF).collect();
    let calls = |keys: &[i64]| {
        let list: Vec<String> = keys.iter().map(|k| if *k == GAS { n.to_string() } else { k.to_string() }).collect();
        let src = format!(
            r#"
proc numbers(ref s: Str) -> vec.Vec(i64) {{
  loop (i: i64 = 0, k: i64 = 0, v: vec.Vec(i64) = vec.new(i64), ghost lo: Eq(Bool, 0 <= i, true)) -> vec.Vec(i64) {{
    if i < Str.len(s) {{
      let b = Str.byte(s, i);
      if b == ',' {{ continue(i + 1, 0, vec.push(i64, v, k)) }} else {{ continue(i + 1, k * 10 + b - '0', v) }}
    }} else {{ break(v) }}
  }}
}}
proc main() -> i64 {{
  let s = "{},";
  let v = numbers(s);
  Str.drop(s);
  let v = sort.vec(i64, v, fn(a: i64, b: i64) => a <= b);
  io.print_i64(vec.len(i64, v));
  io.print_i64(vec.fold(i64, i64, v, 7, fn(h: i64, x: i64) => h * 31 + x));
  vec.drop(i64, v);
  0
}}
"#,
            list.join(",")
        );
        let mut sorted: Vec<i64> = list.iter().map(|k| k.parse().unwrap()).collect();
        sorted.sort_unstable();
        let sum = sorted.iter().fold(7i64, |h, x| h.wrapping_mul(31).wrapping_add(*x));
        let env = check_files(&[VEC, SORT, &src]).unwrap_or_else(|d| panic!("{d:#?}"));
        let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("{d:#?}"));
        let mut it = Interpreter::new(&p).expect("valid program");
        it.set_fuel(1 << 40);
        it.run_main().expect("interpreter run");
        assert_eq!(String::from_utf8_lossy(it.output()), format!("{n}\n{sum}\n"));
        (1u64 << 40) - it.fuel()
    };
    let (bad, common) = (calls(&killer.val), calls(&random));
    // Twice as much and more: so the pivots here are those of the library, and the limit was
    // reached.
    println!("{bad} calls, {common} for a random input");
    assert!(bad > 2 * common && bad < 6 * common, "{bad} calls, and {common} for a random input");
}
