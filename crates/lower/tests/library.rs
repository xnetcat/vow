//! `std/map.vow`, `std/intmap.vow`, `std/list.vow`, `std/sort.vow`, `std/option.vow` and the functions of
//! `std/vec.vow` that are written in Vow (docs/LIBRARY.md and LANGUAGE.md 6.7), run on all
//! three targets with leak checks. What the library proves is checked when it is loaded;
//! these tests compare the rest with models written in Rust.

mod common;

use common::*;

const VEC: &str = "std/vec.vow";
const OPTION: &str = "std/option.vow";
const KEY: &str = "std/table/key.vow";
const TABLE: &str = "std/table.vow";
const MAP: &str = "std/map.vow";
const INTMAP: &str = "std/intmap.vow";
const LIST: &str = "std/list.vow";
const SORT: &str = "std/sort.vow";

fn next(x: i64) -> i64 {
    x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407)
}

fn shr(x: i64, n: u32) -> i64 {
    ((x as u64) >> n) as i64
}

/// `table.mix` of the library, with the secret `s`.
fn mix(s: &[i64; 5], x: i64) -> i64 {
    let a = x.wrapping_add(s[0]);
    let b = (a ^ shr(a, 32)).wrapping_mul(s[1] | 1);
    (b ^ shr(b, 32)).wrapping_mul(s[2] | 1)
}

/// Keys of three sets, made by the program from the secret it has, and the number `j` of each: small
/// numbers; keys with the same tag, so that every search looks at all of them; and keys whose
/// searches start at the last slots of the index and go on at its start. `index_of` gives back `j`,
/// which is what the output shows, so that it is the same for every secret.
const KEYS: &str = r#"
fn better(a: i64, x: i64) -> i64 { x * (2 - (a * x)) }
// The inverse of an odd number modulo 2^64: each step doubles the bits that are right, of which there are 3 at first.
fn inverse(a: i64) -> i64 { better(a, better(a, better(a, better(a, better(a, a))))) }
// `x ^ (x >>> 32)` is its own inverse.
fn unmix(h: i64) -> i64 {
  let f = h * inverse(i64.or(table.secret2(), 1));
  let b = i64.xor(f, i64.shr_u(f, 32)) * inverse(i64.or(table.secret1(), 1));
  i64.xor(b, i64.shr_u(b, 32)) - table.secret0()
}
fn key_of(mode: i64, j: i64) -> i64 {
  if mode == 0 { j - 20 }
  else { if mode == 1 { unmix(i64.or(305419896 * 4294967296, j)) } else { unmix(i64.or((-1 - i64.and(j, 3)) * 4294967296, j)) } }
}
fn index_of(mode: i64, k: i64) -> i64 { if mode == 0 { k + 20 } else { i64.and(table.mix(k), 4294967295) } }
fn next(x: i64) -> i64 { (x * 6364136223846793005) + 1442695040888963407 }
"#;

#[test]
fn the_hash_of_numbers_is_the_one_described() {
    let src = r#"
proc main() -> i64 {
  io.print_i64(table.mix(0)); io.print_i64(table.mix(1)); io.print_i64(table.mix(-1)); io.print_i64(table.mix(9223372036854775807));
  0
}
"#;
    let s = vow_backend::DEFAULT_SECRET;
    let want: String = [0, 1, -1, i64::MAX].iter().map(|x| format!("{}\n", mix(&s, *x))).collect();
    assert_eq!(run_interp_files(&[VEC, OPTION, KEY, TABLE, src]), (want, 0));
}

#[test]
fn the_keys_of_the_tests_have_the_hashes_they_should() {
    let src = format!(
        r#"{KEYS}
proc main() -> i64 {{
  let n = loop (j: i64 = 0, tag: i64 = 0, last: i64 = 0, back: i64 = 0) -> i64 {{
    if j < 64 {{
      let t = i64.shr_u(table.mix(key_of(1, j)), 32) == 305419896;
      let l = i64.and(i64.shr_u(table.mix(key_of(2, j)), 32), 3) == 3 - i64.and(j, 3);
      let b = index_of(1, key_of(1, j)) == j && index_of(2, key_of(2, j)) == j && index_of(0, key_of(0, j)) == j;
      continue(j + 1, if t {{ tag + 1 }} else {{ tag }}, if l {{ last + 1 }} else {{ last }}, if b {{ back + 1 }} else {{ back }})
    }} else {{ break((tag * 10000 + last) * 100 + back) }}
  }};
  io.print_i64(n);
  let same = loop (j: i64 = 0, n: i64 = 0, x: i64 = 5) -> i64 {{
    if j < 1000 {{ let x = next(x); continue(j + 1, if unmix(table.mix(x)) == x {{ n + 1 }} else {{ n }}, x) }} else {{ break(n) }}
  }};
  io.print_i64(same);
  0
}}
"#
    );
    assert_eq!(run_all_files(&[VEC, OPTION, KEY, TABLE, &src]), ("64006464\n1000\n".into(), 0));
}

/// A map as `std/map.vow` describes it: in the order of insertion, and a removed key is
/// replaced by the last one.
#[derive(Default)]
struct Model<V> {
    entries: Vec<(i64, V)>,
}

impl<V> Model<V> {
    fn at(&mut self, k: i64) -> Option<&mut V> {
        self.entries.iter_mut().find(|(x, _)| *x == k).map(|(_, v)| v)
    }
    fn set(&mut self, k: i64, v: V) -> Option<V> {
        match self.at(k) {
            Some(old) => Some(std::mem::replace(old, v)),
            None => {
                self.entries.push((k, v));
                None
            }
        }
    }
    fn remove(&mut self, k: i64) -> Option<V> {
        let i = self.entries.iter().position(|(x, _)| *x == k)?;
        Some(self.entries.swap_remove(i).1)
    }
}

#[test]
fn numbers_to_numbers_against_a_model() {
    let steps = 6000;
    let src = format!(
        r#"{KEYS}
fn some_or(o: option.Owned(i64), other: i64) -> i64 {{ match o {{ none => other, some(v) => v }} }}
type Step : Own {{ step(m: intmap.Map(i64), r: i64) }}
proc one(m: intmap.Map(i64), op: i64, k: i64, i: i64) -> Step {{
  if op < 2 {{ Step.step(intmap.set(i64, m, k, i), 0) }}
  else {{ if op == 2 {{ Step.step(intmap.update(i64, m, k, i, fn(v: i64) => (v * 3) + 1), 1) }}
  else {{ if op < 5 {{ match intmap.remove(i64, m, k) {{ missing(m) => Step.step(m, -1), removed(m, k, v) => Step.step(m, v) }} }}
  else {{ if op == 5 {{ let r = intmap.get(i64, m, k, -5); Step.step(m, r) }}
  else {{ if op == 6 {{ match intmap.insert(i64, m, k, i) {{ fresh(m) => Step.step(m, -7), replaced(m, old) => Step.step(m, old) }} }}
  else {{ let r = if intmap.has(i64, m, k) {{ 1 }} else {{ 2 }}; Step.step(intmap.change(i64, m, k, fn(o: option.Owned(i64)) => some_or(o, i) * 5), r) }} }} }} }} }}
}}
proc report(mode: i64, ref m: intmap.Map(i64), sum: i64) -> Unit {{
  io.print_i64(sum);
  io.print_i64(intmap.len(i64, m));
  io.print_i64(intmap.fold(i64, i64, m, 7, fn(acc: i64, k: i64, v: i64) => (((acc * 31) + index_of(mode, k)) * 31) + v))
}}
proc run(mode: i64, seed: i64) -> Unit {{
  let m = loop (i: i64 = 0, x: i64 = seed, sum: i64 = 0, m: intmap.Map(i64) = intmap.new(i64)) -> intmap.Map(i64) {{
    if i < {steps} {{
      let x = next(x);
      let k = key_of(mode, i64.shr_u(x, 58));
      match one(m, i64.and(i64.shr_u(x, 40), 7), k, i) {{
        step(m, r) => {{
          let sum = (sum * 31) + r;
          let u: Unit = if i64.and(i, 511) == 0 {{ report(mode, m, sum) }} else {{ Unit.unit }};
          continue(i + 1, x, sum, m)
        }},
      }}
    }} else {{ report(mode, m, sum); break(m) }}
  }};
  let all = loop (j: i64 = 0, sum: i64 = 0) -> i64 {{
    if j < 64 {{ continue(j + 1, (sum * 31) + intmap.get(i64, m, key_of(mode, j), -9)) }} else {{ break(sum) }}
  }};
  io.print_i64(all);
  intmap.free(i64, m, fn(v: i64) => Unit.unit)
}}
proc main() -> i64 {{ run(0, 1); run(1, 2); run(2, 3); 0 }}
"#,
    );
    let mut want = String::new();
    // The keys of each set are given by their numbers, which is all that the output shows of them.
    for seed in [1, 2, 3] {
        let mut m: Model<i64> = Model::default();
        let (mut x, mut sum): (i64, i64) = (seed, 0);
        let report = |m: &Model<i64>, sum: i64, want: &mut String| {
            let fold = m.entries.iter().fold(7i64, |a, (k, v)| a.wrapping_mul(31).wrapping_add(*k).wrapping_mul(31).wrapping_add(*v));
            want.push_str(&format!("{sum}\n{}\n{fold}\n", m.entries.len()));
        };
        for i in 0..steps {
            x = next(x);
            let k = shr(x, 58);
            let r = match shr(x, 40) & 7 {
                0 | 1 => {
                    m.set(k, i);
                    0
                }
                2 => {
                    let v = m.at(k).map_or(i, |v| *v);
                    m.set(k, v.wrapping_mul(3).wrapping_add(1));
                    1
                }
                3 | 4 => m.remove(k).unwrap_or(-1),
                5 => m.at(k).map_or(-5, |v| *v),
                6 => m.set(k, i).unwrap_or(-7),
                _ => {
                    let old = m.at(k).map(|v| *v);
                    m.set(k, old.unwrap_or(i).wrapping_mul(5));
                    if old.is_some() {
                        1
                    } else {
                        2
                    }
                }
            };
            sum = sum.wrapping_mul(31).wrapping_add(r);
            if i & 511 == 0 {
                report(&m, sum, &mut want);
            }
        }
        report(&m, sum, &mut want);
        let all = (0..64).fold(0i64, |s, j| s.wrapping_mul(31).wrapping_add(m.at(j).map_or(-9, |v| *v)));
        want.push_str(&format!("{all}\n"));
    }
    assert_eq!(run_all_files(&[VEC, OPTION, KEY, TABLE, MAP, INTMAP, &src]), (want, 0));
}

/// Keys and values that own memory: each is freed once, whatever happens to it.
#[test]
fn strings_to_strings_against_a_model() {
    let steps = 2500;
    let src = format!(
        r#"{KEYS}
fn name(j: i64) -> Str {{
  let s = Str.from_i64(j);
  if i64.and(j, 1) == 0 {{ s }} else {{ let t = Str.concat("key with a longer name ", s); let u = Str.drop(s); t }}
}}
fn text(i: i64) -> Str {{ let s = Str.from_i64(i * i); s }}
fn longer(o: option.Owned(Str), i: i64) -> Str {{
  match o {{ none => text(i), some(s) => {{ let p = "+"; let r = Str.concat(s, p); let u = Str.drop(p); r }} }}
}}
fn drop_len(s: Str) -> i64 {{ let n = Str.len(s); let u = Str.drop(s); n }}
type Step : Own {{ step(m: map.Map(Str), r: i64) }}
fn one(m: map.Map(Str), op: i64, k: Str, i: i64) -> Step {{
  if op < 3 {{
    match map.insert(Str, m, k, text(i)) {{ fresh(m) => Step.step(m, -7), replaced(m, old) => {{ let r = drop_len(old); Step.step(m, r) }} }}
  }} else {{
    let s = if op == 3 {{ Step.step(map.change(Str, m, k, fn(o: option.Owned(Str)) => longer(o, i)), 1) }}
    else {{ if op < 6 {{ match map.remove(Str, m, k) {{
      missing(m) => Step.step(m, -1),
      removed(m, key, v) => {{ let a = drop_len(key); let b = drop_len(v); Step.step(m, (a * 100) + b) }},
    }} }} else {{ let r = map.look(Str, i64, m, k, -3, Str.len); Step.step(m, r) }} }};
    let u = Str.drop(k);
    s
  }}
}}
proc main() -> i64 {{
  let m = loop (i: i64 = 0, x: i64 = 5, sum: i64 = 0, m: map.Map(Str) = map.new(Str)) -> map.Map(Str) {{
    if i < {steps} {{
      let x = next(x);
      match one(m, i64.and(i64.shr_u(x, 40), 7), name(i64.shr_u(x, 59)), i) {{ step(m, r) => continue(i + 1, x, (sum * 31) + r, m) }}
    }} else {{ io.print_i64(sum); break(m) }}
  }};
  map.each(Str, m, proc(ref k: Str, ref v: Str) => {{ io.print_str(k); let c = ": "; io.print_str(c); Str.drop(c); let l = Str.concat(Str.clone(v), k); io.print_i64(Str.len(l)); Str.drop(l) }});
  // A value where it is, found through the map.
  let k = "4";
  let u: Unit = match map.find(Str, m, k) {{
    absent => io.print_i64(-1),
    at(i, lo, khi, vhi, same) => io.print_i64(Str.len(vec.at(Str, m.values, i, lo, vhi))),
  }};
  Str.drop(k);
  map.free(Str, m, Str.drop);
  0
}}
"#,
    );
    let name = |j: i64| if j & 1 == 0 { j.to_string() } else { format!("key with a longer name {j}") };
    let text = |i: i64| (i * i).to_string();
    let mut m: Model<String> = Model::default();
    let (mut x, mut sum) = (5i64, 0i64);
    for i in 0..steps {
        x = next(x);
        let j = shr(x, 59);
        let r = match shr(x, 40) & 7 {
            0..=2 => m.set(j, text(i)).map_or(-7, |v| v.len() as i64),
            3 => {
                let v = m.at(j).map_or(text(i), |v| format!("{v}+"));
                m.set(j, v);
                1
            }
            4 | 5 => m.remove(j).map_or(-1, |v| name(j).len() as i64 * 100 + v.len() as i64),
            _ => m.at(j).map_or(-3, |v| v.len() as i64),
        };
        sum = sum.wrapping_mul(31).wrapping_add(r);
    }
    let mut want = format!("{sum}\n");
    for (j, v) in &m.entries {
        want.push_str(&format!("{}: {}\n", name(*j), v.len() + name(*j).len()));
    }
    want.push_str(&format!("{}\n", m.at(4).map_or(-1, |v| v.len() as i64)));
    assert_eq!(run_all_files(&[VEC, OPTION, KEY, TABLE, MAP, INTMAP, &src]), (want, 0));
}

/// A map of maps, and one of vectors: values of any type.
#[test]
fn maps_of_containers() {
    let src = r#"
fn add(m: map.Map(vec.Vec(i64)), ref k: Str, x: i64) -> map.Map(vec.Vec(i64)) {
  map.change(vec.Vec(i64), m, k, fn(o: option.Owned(vec.Vec(i64))) =>
    match o { none => vec.push(i64, vec.new(i64), x), some(v) => vec.push(i64, v, x) })
}
fn sum(ref v: vec.Vec(i64)) -> i64 { vec.fold(i64, i64, v, 0, fn(a: i64, x: i64) => a + x) }
fn free_counts(m: intmap.Map(i64)) -> Unit { intmap.free(i64, m, fn(x: i64) => Unit.unit) }
proc main() -> i64 {
  let a = "a";
  let b = "b";
  let m = add(add(add(map.new(vec.Vec(i64)), a, 1), b, 20), a, 300);
  io.print_i64(map.look(vec.Vec(i64), i64, m, a, -1, sum));
  io.print_i64(map.look(vec.Vec(i64), i64, m, b, -1, sum));
  map.free(vec.Vec(i64), m, fn(v: vec.Vec(i64)) => vec.drop(i64, v));
  let n = intmap.set(i64, intmap.new(i64), 4, 40);
  let nested: map.Map(intmap.Map(i64)) = match map.insert(intmap.Map(i64), map.new(intmap.Map(i64)), a, n) {
    fresh(m) => m,
    replaced(m, old) => { let u = free_counts(old); m },
  };
  let nested = map.change(intmap.Map(i64), nested, b, fn(o: option.Owned(intmap.Map(i64))) =>
    match o { none => intmap.set(i64, intmap.new(i64), 5, 50), some(m) => m });
  io.print_i64(map.look(intmap.Map(i64), i64, nested, b, -1, fn(ref m: intmap.Map(i64)) => intmap.get(i64, m, 5, 0)));
  io.print_i64(map.len(intmap.Map(i64), nested));
  Str.drop(b);
  map.free(intmap.Map(i64), nested, free_counts);
  0
}
"#;
    assert_eq!(run_all_files(&[VEC, OPTION, KEY, TABLE, MAP, INTMAP, src]), ("301\n20\n50\n2\n".into(), 0));
}

#[test]
fn lists() {
    let src = r#"
proc show(ref l: list.List(Str)) -> Unit {
  list.each(Str, l, proc(ref s: Str) => io.print_str(s));
  let end = "\n";
  io.print_str(end);
  Str.drop(end)
}
fn number(s: Str) -> i64 { let n = Str.len(s); let u = Str.drop(s); n }
proc many(n: i64) -> list.List(i64) {
  loop (i: i64 = 0, l: list.List(i64) = list.List.nil(i64)) -> list.List(i64) {
    if i < n { continue(i + 1, list.push(i64, l, i)) } else { break(l) }
  }
}
proc main() -> i64 {
  let a = list.push(Str, list.push(Str, list.push(Str, list.List.nil(Str), "ccc"), "bb"), "a");
  let b = list.push(Str, list.List.nil(Str), "dddd");
  show(a);
  let l = list.append(Str, a, b);
  show(l);
  let l = list.reverse(Str, l);
  show(l);
  io.print_i64(list.len(Str, l));
  io.print_i64(list.fold(Str, i64, l, 0, fn(acc: i64, ref s: Str) => (acc * 10) + Str.len(s)));
  let v = list.to_vec(Str, l);
  let l = list.of_vec(Str, v);
  show(l);
  let l: list.List(Str) = match list.pop(Str, l) { empty => list.List.nil(Str), popped(s, rest) => { Str.drop(s); rest } };
  let n = list.map(Str, i64, l, number);
  io.print_i64(list.fold(i64, i64, n, 0, fn(acc: i64, x: i64) => (acc * 10) + x));
  list.free_all(i64, n, fn(x: i64) => Unit.unit);
  // Nothing here needs stack space for each element.
  let l = list.append(i64, many(20000), many(10000));
  let l = list.map(i64, i64, list.reverse(i64, l), fn(x: i64) => x + 1);
  io.print_i64(list.fold(i64, i64, l, 0, fn(acc: i64, x: i64) => acc + x));
  let v = list.to_vec(i64, l);
  io.print_i64(vec.len(i64, v));
  let l = list.of_vec(i64, v);
  io.print_i64(list.len(i64, l));
  list.free_all(i64, l, fn(x: i64) => Unit.unit);
  0
}
"#;
    let want = "abbccc\nabbcccdddd\nddddcccbba\n4\n4321\nddddcccbba\n321\n250015000\n30000\n30000\n";
    assert_eq!(run_all_files(&[VEC, LIST, src]), (want.into(), 0));
}

#[test]
fn functions_of_vectors() {
    let src = r#"
fn three() -> vec.Vec(Str) { vec.push(Str, vec.push(Str, vec.push(Str, vec.new(Str), "a"), "bb"), "ccc") }
proc show(ref v: vec.Vec(Str)) -> Unit {
  vec.each(Str, v, proc(i: i64, ref s: Str) => { io.print_i64(i); io.print_str(s); let e = "\n"; io.print_str(e); Str.drop(e) })
}
fn twice(s: Str) -> Str { let t = Str.clone(s); let r = Str.concat(s, t); let u = Str.drop(t); r }
proc remove(i: i64) -> Unit {
  let v = three();
  if 0 <= i with lo { if i < vec.len(Str, v) with hi {
    match vec.remove(Str, v, i, lo, hi) { removed(rest, s, len) => { show(rest); io.print_str(s); io.print_i64(0); Str.drop(s); vec.free_all(Str, rest, Str.drop) } }
  } else { vec.free_all(Str, v, Str.drop) } } else { vec.free_all(Str, v, Str.drop) }
}
proc update(i: i64) -> Unit {
  let v = three();
  if 0 <= i with lo { if i < vec.len(Str, v) with hi {
    match vec.update(Str, v, i, twice, lo, hi) { sized(v, len) => { show(v); vec.free_all(Str, v, Str.drop) } }
  } else { vec.free_all(Str, v, Str.drop) } } else { vec.free_all(Str, v, Str.drop) }
}
proc main() -> i64 {
  remove(0);
  remove(1);
  remove(2);
  update(0);
  update(2);
  let v = vec.truncate(Str, three(), 1, Str.drop);
  show(v);
  let v = vec.truncate(Str, v, 5, Str.drop);
  io.print_i64(vec.len(Str, v));
  let v = vec.truncate(Str, v, -3, Str.drop);
  io.print_i64(vec.len(Str, v));
  vec.free_all(Str, v, Str.drop);
  let s = option.Owned.some(Str, "x");
  io.print_i64(if option.has(Str, s) { 1 } else { 0 });
  option.free(Str, s, Str.drop);
  option.free(Str, option.Owned.none(Str), Str.drop);
  0
}
"#;
    let want = "0\nccc\n1\nbb\na0\n0\na\n1\nccc\nbb0\n0\na\n1\nbb\nccc0\n0\naa\n1\nbb\n2\nccc\n0\na\n1\nbb\n2\ncccccc\n0\na\n1\n0\n1\n";
    assert_eq!(run_all_files(&[VEC, OPTION, src]), (want.into(), 0));
}

/// Vectors and arrays of every length up to 40 and a longer one, with few and with many
/// different elements, by an order and by its opposite.
#[test]
fn sorting_numbers() {
    let src = r#"
fn next(x: i64) -> i64 { (x * 6364136223846793005) + 1442695040888963407 }
fn sum(ref v: vec.Vec(i64)) -> i64 { vec.fold(i64, i64, v, 7, fn(a: i64, x: i64) => (a * 31) + x) }
proc by_vec(n: i64, seed: i64, shift: i64, ghost hs: Eq(Bool, 0 <= shift, true)) -> Unit {
  let v = loop (i: i64 = 0, x: i64 = seed, v: vec.Vec(i64) = vec.new(i64)) -> vec.Vec(i64) {
    if i < n { let x = next(x); continue(i + 1, x, vec.push(i64, v, i64.shr_u(x, shift))) } else { break(v) }
  };
  let v = sort.vec(i64, v, fn(x: i64, y: i64) => x <= y);
  io.print_i64(sum(v));
  let v = sort.vec(i64, v, fn(x: i64, y: i64) => y <= x);
  io.print_i64(sum(v));
  let u = vec.drop(i64, v);
  u
}
fn array_sum(ghost n: i64, ref a: Array(i64, n), i: i64, s: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 decreases Array.len(i64, n, a) - i {
  ghost let l = Array.len_is(i64, n, a);
  if i < Array.len(i64, n, a) with h { array_sum(n, a, i + 1, (s * 31) + Array.get(i64, n, a, i, lo, auto), auto) } else { s }
}
proc by_array(n: i64, seed: i64, shift: i64, ghost h: Eq(Bool, 0 <= n, true)) -> Unit {
  let a = loop (i: i64 = 0, x: i64 = seed, a: Array(i64, n) = Array.new(i64, n, 0, h), ghost lo: Eq(Bool, 0 <= i, true) = auto) -> Array(i64, n) {
    if i < n with more { let x = next(x); continue(i + 1, x, Array.set(i64, n, a, i, i64.shr_u(x, shift), lo, more), auto) } else { break(a) }
  };
  let a = sort.array(i64, n, a, fn(x: i64, y: i64) => x <= y);
  io.print_i64(array_sum(n, a, 0, 7, auto));
  Array.drop(i64, n, a)
}
proc main() -> i64 {
  loop (n: i64 = 0, ghost lo: Eq(Bool, 0 <= n, true) = auto) -> i64 {
    if n <= 40 with small {
      by_vec(n, n, 61, auto);
      by_vec(n, n + 1, 1, auto);
      by_array(n, n, 61, lo);
      continue(n + 1, auto)
    } else { by_vec(3000, 9, 54, auto); by_array(3000, 9, 1, auto); break(0) }
  }
}
"#;
    let sorted = |n: i64, seed: i64, shift: u32| {
        let mut x = seed;
        let mut v: Vec<i64> = (0..n)
            .map(|_| {
                x = next(x);
                shr(x, shift)
            })
            .collect();
        v.sort_unstable();
        v
    };
    let sum = |v: &[i64]| v.iter().fold(7i64, |a, x| a.wrapping_mul(31).wrapping_add(*x));
    let mut want = String::new();
    let mut vector = |n, seed, shift, both: bool| {
        let mut v = sorted(n, seed, shift);
        want.push_str(&format!("{}\n", sum(&v)));
        if both {
            v.reverse();
            want.push_str(&format!("{}\n", sum(&v)));
        }
    };
    for n in 0..=40 {
        vector(n, n, 61, true);
        vector(n, n + 1, 1, true);
        vector(n, n, 61, false);
    }
    vector(3000, 9, 54, true);
    vector(3000, 9, 1, false);
    assert_eq!(run_all_files(&[VEC, SORT, src]), (want, 0));
}

/// Records that own memory, by two keys: first by a number, then by a string.
#[test]
fn sorting_records_by_two_keys() {
    let src = r#"
type Person : Own { person(name: Str, age: i64) }
fn older(ref a: Person, ref b: Person) -> Bool { b.age <= a.age }
fn named(ref a: Person, ref b: Person) -> Bool { sort.str_le(a.name, b.name) }
fn add(v: vec.Vec(Person), name: Str, age: i64) -> vec.Vec(Person) { vec.push(Person, v, Person.person(name, age)) }
proc main() -> i64 {
  let v = add(add(add(add(add(add(add(vec.new(Person), "bob", 30), "al", 30), "zoe", 4), "", 30), "alice", 30), "bo", 71), "al", 4);
  let v = sort.vec(Person, v, fn(ref a: Person, ref b: Person) => sort.both(Person, older, named, a, b));
  vec.each(Person, v, proc(i: i64, ref p: Person) => { io.print_str(p.name); let s = " "; io.print_str(s); Str.drop(s); io.print_i64(p.age) });
  vec.free_all(Person, v, fn(p: Person) => match p { person(name, age) => Str.drop(name) });
  0
}
"#;
    assert_eq!(run_all_files(&[VEC, SORT, src]), ("bo 71\n 30\nal 30\nalice 30\nbob 30\nal 4\nzoe 4\n".into(), 0));
}

/// A comparison that is no order gives some order of the same elements, and nothing worse.
#[test]
fn sorting_by_what_is_no_order() {
    let src = r#"
proc go(v: vec.Vec(Str), le: (ref a: Str, ref b: Str) -> Bool) -> Unit {
  let v = sort.vec(Str, v, le);
  io.print_i64(vec.fold(Str, i64, v, 0, fn(a: i64, ref s: Str) => a + (Str.len(s) * Str.len(s))));
  vec.free_all(Str, v, Str.drop)
}
fn five() -> vec.Vec(Str) { vec.push(Str, vec.push(Str, vec.push(Str, vec.push(Str, vec.push(Str, vec.new(Str), "aaaaa"), "bb"), "cccc"), "d"), "") }
proc main() -> i64 {
  go(five(), fn(ref a: Str, ref b: Str) => true);
  go(five(), fn(ref a: Str, ref b: Str) => false);
  go(five(), fn(ref a: Str, ref b: Str) => Str.len(a) == Str.len(b));
  go(five(), fn(ref a: Str, ref b: Str) => i64.and(Str.len(a) + Str.len(b), 1) == 0);
  0
}
"#;
    assert_eq!(run_all_files(&[VEC, SORT, src]), ("46\n46\n46\n46\n".into(), 0));
}

/// A program that uses what was proved: the element at the front of a sorted array is not
/// greater than any other, so a search can stop at the first one that is too large.
#[test]
fn what_is_proved_about_sorting_can_be_used() {
    let src = r#"
type Least(n: i64, from: Array(i64, n)) : Own {
  least(a: Array(i64, n), ghost first: (i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true), ghost n0: Eq(Bool, 0 < n, true)) ->
    Eq(Bool, Array.get(i64, n, a, 0, auto, n0) <= Array.get(i64, n, a, i, lo, hi), true))
}
fn least(ghost n: i64, a: Array(i64, n)) -> Least(n, a) {
  match sort.sorted_array(i64, n, a, fn(x: i64, y: i64) => x <= y) {
    sorted(b, swaps, same, ordered) => Least.least(n, a, b,
      fn(i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true), ghost n0: Eq(Bool, 0 < n, true)) =>
        ordered(sort.i64_order(), 0, i, auto, n0, lo, hi, lo)),
  }
}
fn ordered(ghost v: vec.Vec(Str), ghost s: sort.Sorted(Str, sort.str_le, v), ghost i: i64, ghost j: i64,
  ghost lo: Eq(Bool, 0 <= i, true), ghost ij: Eq(Bool, i <= j, true), ghost hi: Eq(Bool, j < vec.len(Str, s.value), true)) ->
    Eq(Bool, sort.str_le(vec.at(Str, s.value, i, lo, auto), vec.at(Str, s.value, j, auto, hi)), true) {
  sort.by(sort.str_le(vec.at(Str, s.value, i, lo, auto), vec.at(Str, s.value, j, auto, hi)),
    s.ordered(sort.str_order(), i, j, lo, auto, auto, hi, ij))
}
proc main() -> i64 {
  let a = Array.set(i64, 3, Array.set(i64, 3, Array.new(i64, 3, 5, auto), 1, 2, auto, auto), 2, 9, auto, auto);
  match least(3, a) { least(a, first) => { io.print_i64(Array.get(i64, 3, a, 0, auto, auto)); Array.drop(i64, 3, a) } };
  0
}
"#;
    assert_eq!(run_all_files(&[VEC, SORT, src]), ("2\n".into(), 0));
}

/// Each version of a map is a `let` whose type and value mention the one before it, and the
/// types of what is found mention the map. Neither the time to check nor the size of the
/// types may grow with what the versions compute to.
#[test]
fn many_versions_of_a_map() {
    let steps: String = (0..60).map(|i| format!("let m = map.set(i64, m, {}, {i});\n", if i % 3 == 0 { "a" } else { "b" })).collect();
    let src = format!(
        r#"
fn paired_too(ghost V: Own, ref m: map.Map(V), i: i64, ghost h: Eq(Bool, i < vec.len(Str, m.keys), true)) -> Eq(Bool, i < vec.len(V, m.values), true) {{
  ghost let same = m.paired;
  auto
}}
proc main() -> i64 {{
  let a = "a";
  let b = "b";
  let m = map.new(i64);
  {steps}
  let n = map.len(i64, m);
  let first = if 0 < n with some {{ vec.at(i64, m.values, n - 1, auto, paired_too(i64, m, n - 1, auto)) }} else {{ 0 }};
  let r = match map.find(i64, m, a) {{ absent => 0, at(i, lo, khi, vhi, same) => vec.at(i64, m.values, i, lo, vhi) }};
  Str.drop(a);
  Str.drop(b);
  map.free(i64, m, fn(x: i64) => Unit.unit);
  (first * 1000) + r
}}
"#
    );
    assert_eq!(run_all_files(&[OPTION, VEC, KEY, TABLE, MAP, INTMAP, &src]), (String::new(), 59057));
}

/// Ways to use the library that would touch memory that is gone, or lose some.
#[test]
fn misuse_of_the_library_is_rejected() {
    const TOOLS: &str = "
fn no(x: i64) -> Unit { Unit.unit }
fn show(ref s: Str) -> i64 { Str.len(s) }
";
    let cases: &[(&str, &str)] = &[
        // The place found in a map that is freed, or changed, before it is used.
        (
            "fn f(m: map.Map(Str), ref k: Str) -> i64 {
            match map.find(Str, m, k) {
              absent => match map.free(Str, m, Str.drop) { unit => 0 },
              at(i, lo, khi, vhi, same) => match map.free(Str, m, Str.drop) { unit => show(vec.at(Str, m.values, i, lo, vhi)) },
            } }",
            "E2501",
        ),
        // A position in one map used in another one.
        (
            "fn f(ref m: map.Map(i64), ref n: map.Map(i64), ref k: Str) -> i64 {
            match map.find(i64, m, k) { absent => 0, at(i, lo, khi, vhi, same) => vec.at(i64, n.values, i, lo, vhi) } }",
            "E2002",
        ),
        // A value taken out of a map that keeps it.
        (
            "fn f(ref m: map.Map(Str), ref k: Str) -> Str {
            match map.find(Str, m, k) { absent => \"\", at(i, lo, khi, vhi, same) => vec.at(Str, m.values, i, lo, vhi) } }",
            "E2050",
        ),
        // A map given to a function that already borrows it.
        (
            "fn f(m: map.Map(Str)) -> i64 {
            map.fold(Str, i64, m, 0, fn(a: i64, ref k: Str, ref v: Str) => match map.free(Str, m, Str.drop) { unit => a }) }",
            "E2509",
        ),
        // Values that own memory: not set and forgotten, not read as a copy, not dropped.
        ("fn f(m: map.Map(Str), ref k: Str, v: Str) -> map.Map(Str) { map.set(Str, m, k, v) }", "E2002"),
        ("fn f(ref m: map.Map(Str), ref k: Str) -> Str { map.get(Str, m, k, \"\") }", "E2002"),
        ("fn f(m: map.Map(Str)) -> Unit { map.free(Str, m, fn(s: Str) => Unit.unit) }", "E2503"),
        ("fn f(m: map.Map(i64)) -> i64 { map.len(i64, m) }", "E2503"),
        // Fields that are there to be read only.
        ("fn f(m: map.Map(i64)) -> i64 { vec.len(i64, vec.push(i64, m.values, 1)) }", "E2050"),
        // An order that is none has no proof, and the one of other values does not fit.
        (
            "fn bad() -> sort.Preorder(i64, fn(x: i64, y: i64) => x < y) {
            sort.Preorder.preorder(i64, fn(x: i64, y: i64) => x < y, fn(x: i64, y: i64, ghost no: Eq(Bool, x < y, false)) => auto,
              fn(x: i64, y: i64, z: i64, ghost xy: Eq(Bool, x < y, true), ghost yz: Eq(Bool, y < z, true)) => auto) }",
            "E2035",
        ),
        (
            "fn f(v: vec.Vec(i64), ghost some: Eq(Bool, 1 < vec.len(i64, v), true)) -> Unit {
            match sort.sorted(i64, v, fn(x: i64, y: i64) => y <= x) {
              sorted(w, len, swaps, same, ordered) => {
                ghost let h = ordered(sort.i64_order(), 0, 1, auto, auto, auto, auto, auto);
                vec.drop(i64, w)
              } } }",
            "E2002",
        ),
        // A comparison that keeps what it is lent.
        (
            "fn f(v: vec.Vec(Str)) -> vec.Vec(Str) { sort.vec(Str, v, fn(ref a: Str, ref b: Str) => match Str.drop(a) { unit => true }) }",
            "E2505",
        ),
    ];
    let mut wrong = Vec::new();
    for (src, code) in cases {
        let r = check_files(&[OPTION, VEC, KEY, TABLE, MAP, INTMAP, LIST, SORT, &format!("{TOOLS}{src}")]);
        match r.map(|_| ()) {
            Err(d) if d[0].code == *code => {}
            r => wrong.push(format!("expected {code}: {r:?}\n{src}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}
