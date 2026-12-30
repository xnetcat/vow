//! `std/map.vow` and `std/intmap.vow` while they grow and shrink: long pseudo-random
//! sequences of all their operations, with sizes that go back and forth over every size at
//! which the index or a vector gets a new block, compared with a model. Keys and values own
//! memory. Everything runs on all targets with leak checks.

mod common;

use common::*;
use std::collections::HashMap;

const FILES: [&str; 6] = ["std/vec.vow", "std/option.vow", "std/table/key.vow", "std/table.vow", "std/map.vow", "std/intmap.vow"];

/// The sizes to go to, one after the other. The index is full at 3/4 of a power of two, a
/// vector at one.
const SIZES: [i64; 24] = [1, 7, 5, 13, 0, 25, 12, 49, 48, 50, 97, 20, 96, 193, 192, 129, 194, 0, 65, 385, 384, 388, 300, 2];
/// Keys are numbered below this.
const KEYS: i64 = 1024;

/// Contents in their order, and where each key is.
#[derive(Default)]
struct Model<V> {
    entries: Vec<(i64, V)>,
    at: HashMap<i64, usize>,
}

impl<V: Clone> Model<V> {
    fn get(&self, k: i64) -> Option<&V> {
        self.at.get(&k).map(|i| &self.entries[*i].1)
    }
    fn set(&mut self, k: i64, v: V) -> Option<V> {
        if let Some(i) = self.at.get(&k) {
            return Some(std::mem::replace(&mut self.entries[*i].1, v));
        }
        self.at.insert(k, self.entries.len());
        self.entries.push((k, v));
        None
    }
    /// The key that a removal takes: mostly one that is there.
    fn chosen(&self, op: i64, k: i64) -> i64 {
        if op == 0 || self.entries.is_empty() {
            k
        } else {
            self.entries[k as usize % self.entries.len()].0
        }
    }
    fn remove(&mut self, k: i64) -> Option<V> {
        let i = self.at.remove(&k)?;
        let v = self.entries.swap_remove(i).1;
        if let Some((moved, _)) = self.entries.get(i) {
            self.at.insert(*moved, i);
        }
        Some(v)
    }
}

fn next(x: i64) -> i64 {
    x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407)
}

fn shr(x: i64, n: u32) -> i64 {
    ((x as u64) >> n) as i64
}

fn mix(h: i64, x: i64) -> i64 {
    h.wrapping_mul(1_000_003).wrapping_add(x)
}

/// What both programs share: `go(s, n, ..)` calls `one` until `size` is `n`.
fn driver(new: &str) -> String {
    let sizes: String = SIZES.iter().zip(1..).map(|(n, i)| format!("let s = go(s, {n}, {i}); report(s); ")).collect();
    format!(
        r#"
fn next(x: i64) -> i64 {{ x * 6364136223846793005 + 1442695040888963407 }}
// Towards `n`, three steps forward for each one back.
proc go(s: State, n: i64, i0: i64) -> State {{
  loop (i: i64 = i0, s: State = s) -> State {{
    if size(s.m) == n {{ break(s) }} else {{
      let state(m, x, sum) = s;
      let x = next(x);
      let back = i64.and(i64.shr_u(x, 60), 3) == 0;
      let more = if size(m) < n {{ !back }} else {{ back }};
      match one(m, more, i64.and(i64.shr_u(x, 57), 7), i64.and(i64.shr_u(x, 40), {}), i) {{
        step(m, r) => continue(i + 1, State.state(m, x, mix(sum, r))),
      }}
    }}
  }}
}}
proc main() -> i64 {{
  let s = State.state({new}, 77, 0);
  {sizes}
  let state(m, x, sum) = s;
  free(m);
  0
}}
"#,
        KEYS - 1
    )
}

/// The same walk over a model: `one` is one step, `report` what is printed for each size.
fn walk<V: Clone>(mut one: impl FnMut(&mut Model<V>, bool, i64, i64, i64) -> i64, mut report: impl FnMut(&Model<V>, i64)) {
    let (mut m, mut x, mut sum) = (Model { entries: vec![], at: HashMap::new() }, 77, 0);
    for (size, start) in SIZES.iter().zip(1..) {
        let mut i = start;
        while m.entries.len() as i64 != *size {
            x = next(x);
            let more = ((m.entries.len() as i64) < *size) == (shr(x, 60) & 3 != 0);
            let r = one(&mut m, more, shr(x, 57) & 7, shr(x, 40) & (KEYS - 1), i);
            sum = mix(sum, r);
            i += 1;
        }
        report(&m, sum);
    }
}

#[test]
fn strings_to_strings_of_all_sizes() {
    let src = format!(
        r#"
type Step : Own {{ step(m: map.Map(Str), r: i64) }}
fn mix(h: i64, x: i64) -> i64 {{ h * 1000003 + x }}
fn size(ref m: map.Map(Str)) -> i64 {{ map.len(Str, m) }}
fn name(k: i64) -> Str {{ let s = Str.from_i64(k * 7919); if i64.and(k, 1) == 0 {{ s }} else {{ let t = Str.concat("a longer key ", s); Str.drop(s); t }} }}
fn put(m: map.Map(Str), k: Str, op: i64, i: i64) -> Step {{
  if op < 5 {{
    match map.insert(Str, m, k, Str.from_i64(i)) {{
      fresh(m) => Step.step(m, 1),
      replaced(m, old) => {{ let n = Str.len(old); Str.drop(old); Step.step(m, 2 + n) }},
    }}
  }} else {{
    let m = map.change(Str, m, k, fn(o: option.Owned(Str)) => match o {{ none => Str.from_i64(-i), some(s) => Str.push(s, '!') }});
    Str.drop(k);
    Step.step(m, 3)
  }}
}}
fn take(m: map.Map(Str), k: Str) -> Step {{
  let r = map.remove(Str, m, k);
  Str.drop(k);
  match r {{
    missing(m) => Step.step(m, -1),
    removed(m, k, v) => {{ let n = Str.len(k) * 100 + Str.len(v); Str.drop(k); Str.drop(v); Step.step(m, n) }},
  }}
}}
// The key at a place that `k` picks, so that most removals find something.
fn there(ref m: map.Map(Str), k: i64) -> Str {{
  let n = vec.len(Str, m.keys);
  let i = if n == 0 {{ 0 }} else {{ i64.rem(k, n) }};
  if 0 <= i && i < n {{ Str.clone(vec.at(Str, m.keys, i)) }} else {{ name(k) }}
}}
fn one(m: map.Map(Str), more: Bool, op: i64, k: i64, i: i64) -> Step {{
  if more {{ put(m, name(k), op, i) }} else if op == 0 {{ take(m, name(k)) }} else {{ let k = there(m, k); take(m, k) }}
}}
fn hash(ref s: Str, i: i64, h: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 decreases Str.len(s) - i {{
  if i < Str.len(s) {{ hash(s, i + 1, mix(h, Str.byte(s, i))) }} else {{ h }}
}}
type State : Own {{ state(m: map.Map(Str), x: i64, sum: i64) }}
proc report(ref s: State) -> Unit {{
  io.print_i64(s.sum);
  io.print_i64(map.fold(Str, i64, s.m, 5, fn(h: i64, ref k: Str, ref v: Str) => hash(v, 0, hash(k, 0, h))));
  io.print_i64(loop (k: i64 = 0, h: i64 = 0) -> i64 {{
    if k < {KEYS} {{ let n = name(k); let r = map.look(Str, i64, s.m, n, -3, fn(ref v: Str) => hash(v, 0, 0)); Str.drop(n); continue(k + 1, mix(h, r)) }}
    else {{ break(h) }}
  }})
}}
proc free(m: map.Map(Str)) -> Unit {{ map.free(Str, m, Str.drop) }}
{}"#,
        driver("map.new(Str)")
    );
    let name = |k: i64| if k & 1 == 0 { (k * 7919).to_string() } else { format!("a longer key {}", k * 7919) };
    let hash = |s: &str, h: i64| s.bytes().fold(h, |h, b| mix(h, i64::from(b)));
    let mut want = String::new();
    walk(
        |m: &mut Model<String>, more, op, k, i| {
            if !more {
                let k = m.chosen(op, k);
                m.remove(k).map_or(-1, |v| (name(k).len() * 100 + v.len()) as i64)
            } else if op < 5 {
                m.set(k, i.to_string()).map_or(1, |old| 2 + old.len() as i64)
            } else {
                let v = m.get(k).map_or((-i).to_string(), |s| format!("{s}!"));
                m.set(k, v);
                3
            }
        },
        |m, sum| {
            let all = m.entries.iter().fold(5, |h, (k, v)| hash(v, hash(&name(*k), h)));
            let each = (0..KEYS).fold(0, |h, k| mix(h, m.get(k).map_or(-3, |v| hash(v, 0))));
            want.push_str(&format!("{sum}\n{all}\n{each}\n"));
        },
    );
    let [a, b, c, d, e, f] = FILES;
    assert_eq!(run_all_files(&[a, b, c, d, e, f, &src]), (want, 0));
}

#[test]
fn numbers_to_numbers_of_all_sizes() {
    let src = format!(
        r#"
type Step : Own {{ step(m: intmap.Map(i64), r: i64) }}
fn size(ref m: intmap.Map(i64)) -> i64 {{ intmap.len(i64, m) }}
// The key at a place that `k` picks, so that most removals find something.
fn there(ref m: intmap.Map(i64), k: i64, key: i64) -> i64 {{
  let n = vec.len(i64, m.keys);
  let i = if n == 0 {{ 0 }} else {{ i64.rem(k, n) }};
  if 0 <= i && i < n {{ vec.at(i64, m.keys, i) }} else {{ key }}
}}
fn one(m: intmap.Map(i64), more: Bool, op: i64, n: i64, i: i64) -> Step {{
  let k = n * n * n - 1000;
  let k = if more || op == 0 {{ k }} else {{ there(m, n, k) }};
  if more {{
    if op < 4 {{ Step.step(intmap.set(i64, m, k, i), 1) }}
    else {{ let r = intmap.get(i64, m, k, -1); Step.step(intmap.update(i64, m, k, i, fn(v: i64) => v * 3 + 1), r) }}
  }} else {{
    match intmap.remove(i64, m, k) {{ missing(m) => Step.step(m, -1), removed(m, k, v) => Step.step(m, k + v) }}
  }}
}}
fn mix(h: i64, x: i64) -> i64 {{ h * 1000003 + x }}
type State : Own {{ state(m: intmap.Map(i64), x: i64, sum: i64) }}
proc report(ref s: State) -> Unit {{
  io.print_i64(s.sum);
  io.print_i64(intmap.fold(i64, i64, s.m, 5, fn(h: i64, k: i64, v: i64) => mix(mix(h, k), v)));
  io.print_i64(loop (k: i64 = 0, h: i64 = 0) -> i64 {{
    if k < {KEYS} {{ continue(k + 1, mix(h, intmap.get(i64, s.m, k * k * k - 1000, -3))) }} else {{ break(h) }}
  }})
}}
proc free(m: intmap.Map(i64)) -> Unit {{ intmap.free(i64, m, fn(v: i64) => Unit.unit) }}
{}"#,
        driver("intmap.new(i64)")
    );
    let number = |k: i64| k * k * k - 1000;
    let mut want = String::new();
    walk(
        |m: &mut Model<i64>, more, op, k, i| {
            if !more {
                let k = m.chosen(op, k);
                m.remove(k).map_or(-1, |v| number(k).wrapping_add(v))
            } else if op < 4 {
                m.set(k, i);
                1
            } else {
                let old = m.get(k).copied();
                m.set(k, old.unwrap_or(i).wrapping_mul(3).wrapping_add(1));
                old.unwrap_or(-1)
            }
        },
        |m, sum| {
            let all = m.entries.iter().fold(5, |h, (k, v)| mix(mix(h, number(*k)), *v));
            let each = (0..KEYS).fold(0, |h, k| mix(h, m.get(k).copied().unwrap_or(-3)));
            want.push_str(&format!("{sum}\n{all}\n{each}\n"));
        },
    );
    let [a, b, c, d, e, f] = FILES;
    assert_eq!(run_all_files(&[a, b, c, d, e, f, &src]), (want, 0));
}
