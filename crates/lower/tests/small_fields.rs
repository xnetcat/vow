//! Fields of small numbers take one, two or four bytes in memory (docs/LANGUAGE.md 9.3). Random records in arrays and
//! vectors: made, written, read, copied, compared, printed and changed in loops. The generator knows what each program
//! prints. Every program runs in the interpreter, natively with and without the optimiser and as WebAssembly, and its
//! machine code for ARM64 is made and checked. Types that contain themselves, with parameters or with something to
//! free, are in `nested_random.rs`.
//!
//! `VOW_SMALL=FROM..TO cargo test -p vow-lower --test small_fields` runs these seeds instead.

mod common;

use std::fmt::Write as _;

use common::*;
use vow_backend::{Exit, Interpreter, Options, Target};
use vow_lower::runtime::LIVE_BYTES;

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % n as u64) as usize
    }
    fn percent(&mut self, p: usize) -> bool {
        self.below(100) < p
    }
}

const FILES: [&str; 13] = [
    "std/option.vow",
    "std/vec.vow",
    "std/table/key.vow",
    "std/u8.vow",
    "std/i8.vow",
    "std/u16.vow",
    "std/i16.vow",
    "std/u32.vow",
    "std/i32.vow",
    "std/simd.vow",
    "std/float.vow",
    "std/operators.vow",
    "std/f32.vow",
];

/// The numbers that a field can have, and what takes some of the bits of any number: `W` is that number.
struct Small {
    name: &'static str,
    lo: i64,
    hi: i64,
    wrap: &'static str,
}

const fn small(name: &'static str, lo: i64, hi: i64, wrap: &'static str) -> Small {
    Small { name, lo, hi, wrap }
}

/// The name of each number of this list is used as a type.
const NUMBERS: [Small; 17] = [
    small("u8", 0, 255, "u8.wrap(W)"),
    small("i8", -128, 127, "i8.wrap(W)"),
    small("u16", 0, 65535, "u16.wrap(W)"),
    small("i16", -32768, 32767, "i16.wrap(W)"),
    small("u32", 0, 4294967295, "u32.wrap(W)"),
    small("i32", -2147483648, 2147483647, "i32.wrap(W)"),
    small("i64", i64::MIN, i64::MAX, "(W)"),
    small("Under(256)", 0, 255, "i64.and(W, 255)"),
    small("Under(257)", 0, 256, "u8.wrap(W)"),
    small("Around(128)", -128, 128, "i8.wrap(W)"),
    small("Around(127)", -127, 127, "i64.and(W, 127)"),
    small("From(-129, 3)", -129, 3, "-i64.and(W, 127)"),
    small("From(0, 4294967296)", 0, 4294967296, "u32.wrap(W)"),
    small("Tiny", 7, 9, "7 + i64.and(W, 1)"),
    // 26 bits, of which an `f32` has 24.
    small("f32", -(1 << 25), 1 << 25, "f32.from_i64(i64.shr_s(i64.shl(W, 38), 38))"),
    small("Half", 0, 255, "u8.wrap(W)"),
    small("Moved", -32768, 32767, "i16.wrap(W)"),
];

/// The place of `f32` in it.
const SINGLE: usize = 14;

const TYPES: &str = "
type Under(n: i64) = i64 where self in 0..n
type Around(n: i64) = i64 where -n <= self && self <= n
type From(lo: i64, hi: i64) = i64 where lo <= self && self <= hi
type Tiny = u8 where self in 7..10
type Half = i64 where 0 <= self && self * 2 in 0..512
type Moved = i64 where self - 100 in -32868..32668
";

fn wrapped(k: usize, w: i64) -> i64 {
    match k {
        0 | 7 | 8 | 15 => i64::from(w as u8),
        1 | 9 => i64::from(w as i8),
        2 => i64::from(w as u16),
        3 | 16 => i64::from(w as i16),
        4 | 12 => i64::from(w as u32),
        5 => i64::from(w as i32),
        6 => w,
        10 => w & 127,
        11 => -(w & 127),
        SINGLE => ((w << 38 >> 38) as f32) as i64,
        _ => 7 + (w & 1),
    }
}

#[derive(Clone)]
enum Ty {
    Number(usize),
    Bool,
    Data(usize),
}

/// The names of the types are `T0`, `T1` and so on; each has constructors with fields.
struct Types(Vec<Vec<Vec<Ty>>>);

#[derive(Clone, PartialEq)]
enum Value {
    Number(i64),
    Bool(bool),
    Single(f32),
    Data(usize, Vec<Value>),
}

impl Types {
    fn random(r: &mut Rng) -> Types {
        let mut types: Vec<Vec<Vec<Ty>>> = Vec::new();
        for _ in 0..1 + r.below(4) {
            let ctors = [1, 1, 1, 2, 3, 6][r.below(6)];
            // A type with few different fields is often smaller than one with all of them.
            let kinds: Vec<usize> = (0..1 + r.below(4)).map(|_| r.below(NUMBERS.len())).collect();
            let fields = |r: &mut Rng, least: usize| {
                (0..least + r.below(6))
                    .map(|_| match r.below(10) {
                        0 | 1 => Ty::Bool,
                        2 | 3 if !types.is_empty() => Ty::Data(r.below(types.len())),
                        _ => Ty::Number(kinds[r.below(kinds.len())]),
                    })
                    .collect()
            };
            let made = (0..ctors).map(|_| fields(r, usize::from(ctors == 1))).collect();
            types.push(made);
        }
        Types(types)
    }

    fn show(&self, t: &Ty) -> String {
        match t {
            Ty::Number(k) => NUMBERS[*k].name.into(),
            Ty::Bool => "Bool".into(),
            Ty::Data(k) => format!("T{k}"),
        }
    }

    fn declarations(&self) -> String {
        let mut s = String::new();
        for (k, ctors) in self.0.iter().enumerate() {
            let ctors: Vec<String> = ctors
                .iter()
                .enumerate()
                .map(|(c, fields)| {
                    let fields: Vec<String> = fields.iter().enumerate().map(|(j, t)| format!("f{j}: {}", self.show(t))).collect();
                    if fields.is_empty() {
                        format!("c{c}")
                    } else {
                        format!("c{c}({})", fields.join(", "))
                    }
                })
                .collect();
            let _ = writeln!(s, "type T{k} {{ {} }} derive (eq, show)", ctors.join(", "));
        }
        s
    }

    fn value(&self, r: &mut Rng, t: &Ty) -> Value {
        match t {
            Ty::Number(SINGLE) => Value::Single([0.0, -0.0, 0.1, -16777216.0, 3.5e9, (r.0 as i32 >> 14) as f32 / 16.0][r.below(6)]),
            Ty::Number(k) => {
                let Small { lo, hi, .. } = NUMBERS[*k];
                let between = |w: i64| lo.saturating_add((w as u64 % (hi.wrapping_sub(lo) as u64).max(1)) as i64);
                Value::Number([lo, hi, lo.max(-1), hi.min(1), between(r.0 as i64)][r.below(5)].clamp(lo, hi))
            }
            Ty::Bool => Value::Bool(r.percent(50)),
            Ty::Data(k) => {
                let c = r.below(self.0[*k].len());
                Value::Data(c, self.0[*k][c].iter().map(|f| self.value(r, f)).collect())
            }
        }
    }

    fn expr(&self, t: &Ty, v: &Value) -> String {
        match (t, v) {
            (_, Value::Number(i64::MIN)) => format!("(-{} - 1)", i64::MAX),
            (Ty::Data(k), Value::Data(c, vs)) if vs.is_empty() => format!("T{k}.c{c}"),
            (Ty::Data(k), Value::Data(c, vs)) => {
                let fields: Vec<String> = self.0[*k][*c].iter().zip(vs).map(|(t, v)| self.expr(t, v)).collect();
                format!("T{k}.c{c}({})", fields.join(", "))
            }
            (_, v) => shown(v),
        }
    }

    /// The numbers and truth values in a type with one constructor that has such types in it only: `.f0.f2`.
    fn leaves(&self, t: &Ty, path: &str, out: &mut Vec<(String, Ty)>) -> bool {
        match t {
            Ty::Data(k) => {
                let [fields] = &self.0[*k][..] else { return false };
                fields.iter().enumerate().all(|(j, t)| self.leaves(t, &format!("{path}.f{j}"), out))
            }
            t => {
                out.push((path.into(), t.clone()));
                true
            }
        }
    }

    /// The value whose number `j`, in the order of `leaves`, is what `leaf` says; and its expression.
    fn with_leaves<V>(&self, t: &Ty, next: &mut usize, leaf: &dyn Fn(usize) -> V, data: &dyn Fn(usize, Vec<V>) -> V) -> V {
        match t {
            Ty::Data(k) => {
                let fields = self.0[*k][0].iter().map(|t| self.with_leaves(t, next, leaf, data)).collect();
                data(*k, fields)
            }
            _ => {
                *next += 1;
                leaf(*next - 1)
            }
        }
    }
}

/// The text of a value as `derive (show)` writes it.
fn shown(v: &Value) -> String {
    match v {
        Value::Number(n) => n.to_string(),
        Value::Bool(b) => b.to_string(),
        // With a point, as a literal has one.
        Value::Single(x) => format!("{x:?}"),
        Value::Data(c, vs) if vs.is_empty() => format!("c{c}"),
        Value::Data(c, vs) => format!("c{c}({})", vs.iter().map(shown).collect::<Vec<_>>().join(", ")),
    }
}

/// Elements that are written one at a time, copied from one array into another one, moved to a vector, exchanged and compared.
/// `T` is the type.
const ELEMENTS: &str = "
proc showK(n: i64, ref a: Array(T, n)) {
  loop (i: i64 = 0) -> Unit where 0 <= i {
    if i < n { std.print_line(T.show(a[i])); continue(i + 1) } else { break(Unit.unit) }
  }
}
proc copyK(n: i64, ref a: Array(T, n), first: T) -> Array(T, n) where 0 < n {
  loop (i: i64 = 0, b: Array(T, n) = Array.new(n, first)) -> Array(T, n) where 0 <= i {
    if i < n { continue(i + 1, Array.set(b, i, a[n - 1 - i])) } else { break(b) }
  }
}
const tableK: vec.Table(T, LENGTH) = [TABLE];
proc elementsK() {
  let before = Array.new(3, FIRST);
  let a = Array.new(COUNT, FIRST);
  let after = Array.new(3, FIRST);
SETS
  showK(a);
  let b = copyK(a, FIRST);
  showK(b);
  showK(before); showK(after);
  Array.drop(before); Array.drop(after);
  let v = loop (i: i64 = 0, v: vec.Vec(T) = vec.new(T)) -> vec.Vec(T) where 0 <= i {
    if i < COUNT { continue(i + 1, vec.push(v, if i64.and(i, 1) == 0 { a[i] } else { b[i] })) } else { break(v) }
  };
  let v = if 1 < vec.len(v) { vec.exchange(T, v, 0, vec.len(v) - 1) } else { v };
  loop (i: i64 = 0) -> Unit where 0 <= i {
    if i < vec.len(v) { std.print_line(T.show(v[i])); continue(i + 1) } else { break(Unit.unit) }
  };
  let same = loop (i: i64 = 0, n: i64 = 0) -> i64 where 0 <= i {
    if i < COUNT { continue(i + 1, if T.eq(a[i], b[i]) { n + 1 } else { n }) } else { break(n) }
  };
  io.print_i64(same);
  loop (i: i64 = 0) -> Unit where 0 <= i {
    if i < vec.len(tableK) { std.print_line(T.show(tableK[i])); continue(i + 1) } else { break(Unit.unit) }
  };
  vec.drop(v); Array.drop(a); Array.drop(b);
}
";

fn elements(types: &Types, t: usize, r: &mut Rng, name: &str) -> (String, String) {
    let ty = Ty::Data(t);
    let n = 1 + r.below(9);
    let first = types.value(r, &ty);
    let mut a = vec![first.clone(); n];
    let mut sets = String::new();
    for _ in 0..r.below(2 * n + 1) {
        let (i, v) = (r.below(n), types.value(r, &ty));
        let _ = writeln!(sets, "  let a = Array.set(a, {i}, {});", types.expr(&ty, &v));
        a[i] = v;
    }
    let table: Vec<Value> = (0..1 + r.below(5)).map(|_| types.value(r, &ty)).collect();
    let b: Vec<Value> = a.iter().rev().cloned().collect();
    let mut v: Vec<Value> = (0..n).map(|i| if i % 2 == 0 { a[i].clone() } else { b[i].clone() }).collect();
    v.swap(0, n - 1);
    let mut want = String::new();
    let ends = vec![first.clone(); 6];
    for v in a.iter().chain(&b).chain(&ends).chain(&v) {
        let _ = writeln!(want, "{}", shown(v));
    }
    let _ = writeln!(want, "{}", a.iter().zip(&b).filter(|(a, b)| a == b).count());
    for v in &table {
        let _ = writeln!(want, "{}", shown(v));
    }
    let table: Vec<String> = table.iter().map(|v| types.expr(&ty, v)).collect();
    let src = ELEMENTS
        .replace("LENGTH", &table.len().to_string())
        .replace("TABLE", &table.join(", "))
        .replace("FIRST", &types.expr(&ty, &first))
        .replace("COUNT", &n.to_string())
        .replace("SETS", &sets);
    (named(&src, name, t), want)
}

/// `K` ends the names of functions, and `T` is a type.
fn named(src: &str, name: &str, t: usize) -> String {
    let mut out = String::new();
    let bytes = src.as_bytes();
    for (i, c) in src.char_indices() {
        let word = |j: Option<&u8>| j.is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
        let (before, after) = (word(i.checked_sub(1).and_then(|j| bytes.get(j))), word(bytes.get(i + 1)));
        match c {
            'T' if !before && !after => {
                let _ = write!(out, "T{t}");
            }
            'K' if before && !after => out += name,
            c => out.push(c),
        }
    }
    out
}

/// Loops over all elements, whose numbers follow from their place: some may become loops over vectors.
const LOOPS: &str = "
proc fillK(n: i64, a: Array(T, n)) -> Array(T, n) {
  loop (i: i64 = 0, a: Array(T, n) = a) -> Array(T, n) where 0 <= i {
    if i < n { continue(i + 1, Array.set(a, i, FILL)) } else { break(a) }
  }
}
proc changeK(n: i64, a: Array(T, n)) -> Array(T, n) {
  loop (i: i64 = 0, a: Array(T, n) = a) -> Array(T, n) where 0 <= i {
    if i < n { let x = a[i]; continue(i + 1, Array.set(a, i, CHANGE)) } else { break(a) }
  }
}
proc allK(n: i64, ref a: Array(T, n)) -> i64 {
  loop (i: i64 = 0, s: i64 = 0) -> i64 where 0 <= i {
    if i < n { let x = a[i]; continue(i + 1, s SUM) } else { break(s) }
  }
}
SINGLE
proc loopsK(n: i64) where 0 <= n {
  let a = fillK(Array.new(n, ZERO));
  io.print_i64(allK(a));PRINT
  let a = changeK(a);
  io.print_i64(allK(a));PRINT
  Array.drop(a);
}
";

fn loops(types: &Types, t: usize, r: &mut Rng, name: &str) -> Option<(String, String, String)> {
    let ty = Ty::Data(t);
    let mut leaves = Vec::new();
    if !types.leaves(&ty, "", &mut leaves) {
        return None;
    }
    let count = leaves.len();
    let start: Vec<(i64, i64)> = (0..count).map(|_| ([1, 3, 7, 1000003, -5][r.below(5)], r.below(70000) as i64 - 35000)).collect();
    let from: Vec<(usize, i64)> = (0..count).map(|j| (if r.percent(60) { j } else { r.below(count) }, r.below(300) as i64 - 150)).collect();
    let by: Vec<i64> = (0..count).map(|_| [1, 1, 2, -3, 100][r.below(5)]).collect();
    let bounds: Vec<i64> = (0..count).map(|_| [0, 100, -1, 200, 65535, 1][r.below(6)]).collect();
    // As the program calculates it, and here.
    let made = |t: &Ty, w: &str| match t {
        Ty::Number(k) => NUMBERS[*k].wrap.replace('W', w),
        _ => format!("(i64.and({w}, 1) == 1)"),
    };
    let make = |t: &Ty, w: i64| match t {
        Ty::Number(k) => wrapped(*k, w),
        _ => w & 1,
    };
    let number = |j: usize, of: &str| match &leaves[j].1 {
        Ty::Bool => format!("(if {of}{} {{ 1 }} else {{ 0 }})", leaves[j].0),
        Ty::Number(SINGLE) => format!("f32.to_i64({of}{})", leaves[j].0),
        _ => format!("{of}{}", leaves[j].0),
    };
    let record =
        |leaf: &dyn Fn(usize) -> String| types.with_leaves(&ty, &mut 0, leaf, &|k, fields| format!("T{k}.c0({})", fields.join(", ")));
    let fill = record(&|j| made(&leaves[j].1, &format!("i *% {} +% {}", start[j].0, start[j].1).replace("% -", "% -")));
    let change = record(&|j| made(&leaves[j].1, &format!("{} +% {}", number(from[j].0, "x"), from[j].1)));
    let sum: String = (0..count).map(|j| format!(" +% {} *% {}", number(j, "x"), by[j])).collect();
    let (mut single, mut print) = (String::new(), String::new());
    for (j, bound) in bounds.iter().enumerate() {
        let _ = writeln!(
            single,
            "proc sum{j}K(n: i64, ref a: Array(T, n)) -> i64 {{
  loop (i: i64 = 0, s: i64 = 0) -> i64 where 0 <= i {{ if i < n {{ continue(i + 1, s +% {}) }} else {{ break(s) }} }}
}}
proc count{j}K(n: i64, ref a: Array(T, n)) -> i64 {{
  loop (i: i64 = 0, s: i64 = 0) -> i64 where 0 <= i {{ if i < n {{ let x = {}; continue(i + 1, if x == 0 {{ s + 1000 }} else if x < {bound} {{ s + 1 }} else {{ s }}) }} else {{ break(s) }} }}
}}",
            number(j, "a[i]"),
            number(j, "a[i]"),
        );
        let _ = write!(print, " io.print_i64(sum{j}K(a)); io.print_i64(count{j}K(a));");
    }
    let zero = types.value(r, &ty);
    let src = LOOPS
        .replace("FILL", &fill)
        .replace("CHANGE", &change)
        .replace("SUM", &sum)
        .replace("SINGLE", &single)
        .replace("PRINT", &print)
        .replace("ZERO", &types.expr(&ty, &zero));
    let (mut calls, mut want) = (String::new(), String::new());
    for n in [0, 1, r.below(20) as i64, 33 + r.below(100) as i64] {
        let _ = writeln!(calls, "  loops{name}({n});");
        let mut a: Vec<Vec<i64>> =
            (0..n).map(|i| (0..count).map(|j| make(&leaves[j].1, i.wrapping_mul(start[j].0).wrapping_add(start[j].1))).collect()).collect();
        for again in [false, true] {
            if again {
                a = a.iter().map(|x| (0..count).map(|j| make(&leaves[j].1, x[from[j].0].wrapping_add(from[j].1))).collect()).collect();
            }
            let all = a.iter().flatten().enumerate().fold(0i64, |s, (k, x)| s.wrapping_add(x.wrapping_mul(by[k % count])));
            let _ = writeln!(want, "{all}");
            for (j, bound) in bounds.iter().enumerate() {
                let _ = writeln!(want, "{}", a.iter().fold(0i64, |s, x| s.wrapping_add(x[j])));
                let _ = writeln!(want, "{}", a.iter().map(|x| if x[j] == 0 { 1000 } else { i64::from(x[j] < *bound) }).sum::<i64>());
            }
        }
    }
    Some((named(&src, name, t), calls, want))
}

/// Runs one program: how many of its types are in loops.
fn program(seed: u64) -> usize {
    let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let types = Types::random(&mut r);
    let (mut src, mut main, mut want, mut found) = (types.declarations(), String::new(), String::new(), 0);
    for t in 0..types.0.len() {
        let (text, out) = elements(&types, t, &mut r, &format!("_e{t}"));
        let _ = writeln!(main, "  elements_e{t}();");
        src += &text;
        want += &out;
        if let Some((text, calls, out)) = loops(&types, t, &mut r, &format!("_l{t}")) {
            src += &text;
            main += &calls;
            want += &out;
            found += 1;
        }
    }
    let names = eq_and_show(&[
        ("u8", &[]),
        ("i8", &[]),
        ("u16", &[]),
        ("i16", &[]),
        ("u32", &[]),
        ("i32", &[]),
        ("Under", &["n"]),
        ("Around", &["n"]),
        ("From", &["lo", "hi"]),
        ("Tiny", &[]),
        ("Half", &[]),
        ("Moved", &[]),
    ]);
    let src = format!("{TYPES}{names}{src}proc main() -> i64 {{\n{main}  0\n}}\n");
    let files: Vec<&str> = FILES.into_iter().chain([&*src]).collect();
    let ran = std::panic::catch_unwind(|| {
        let env = check_files(&files).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
        let p = vow_lower::lower_for(&env, Target::Arm64Linux).unwrap_or_else(|d| panic!("lower failed: {d:#?}"));
        for optimize in [true, false] {
            vow_backend::emit_native(&p, &Options { optimize, ..Options::default() }, Target::Arm64Linux).expect("ARM64");
        }
        run_all_files(&files)
    });
    match ran {
        Ok((out, code)) => assert_eq!((&*out, code), (&*want, 0), "seed {seed}:\n{src}"),
        Err(_) => panic!("seed {seed}:\n{src}"),
    }
    found
}

#[test]
fn random_records() {
    let given = std::env::var("VOW_SMALL").ok();
    let range = given.as_deref().and_then(|v| v.split_once("..")).and_then(|(a, b)| Some((a.parse().ok()?, b.parse().ok()?)));
    assert_eq!(given.is_some(), range.is_some(), "VOW_SMALL is FROM..TO");
    let (from, to): (u64, u64) = range.unwrap_or((0, 24));
    let next = std::sync::atomic::AtomicU64::new(from);
    let work = || {
        let mut found = 0;
        loop {
            let seed = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            if seed >= to {
                return found;
            }
            found += program(seed);
        }
    };
    let found: usize = std::thread::scope(|scope| {
        let all: Vec<_> =
            (0..4).map(|_| std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, work).expect("a thread")).collect();
        all.into_iter().map(|t| t.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).sum()
    });
    println!("{} programs, {found} types in loops", to - from);
    assert!(found as u64 * 2 >= to - from, "{found}");
}

/// A refinement whose condition computes something with its parameter.
const HALF: &str = "type Halved(n: i64) = i64 where 0 <= self && self * 2 in 0..n\n";

/// The bytes that 1000 elements take, `src` declares `T` and `x: T`.
fn bytes_each(types: &str, value: &str) -> f64 {
    let src = format!(
        "{TYPES}{types}
proc main() {{
  let a = Array.new(1000, {value});
  // There is no such block, and the program ends with the array in its memory.
  let b = Bytes.new(1152921504606846976, 0);
  Bytes.drop(b); Array.drop(a);
}}"
    );
    let env = check_files(&FILES.into_iter().chain([&*src]).collect::<Vec<_>>()).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}"));
    let mut it = Interpreter::new(&p).expect("valid program");
    assert!(matches!(it.run_main(), Ok(Exit::Abort(_))));
    word(it.memory(), LIVE_BYTES) as f64 / 1000.0
}

/// From the declaration to the memory: which conditions make a field small, and which do not.
#[test]
fn how_much_an_element_takes() {
    for (types, value, bytes) in [
        ("type Rgb { rgb(r: u8, g: u8, b: u8) }", "Rgb.rgb(1, 2, 3)", 3),
        ("type Token { token(kind: u8, start: u32, len: u32) }", "Token.token(1, 2, 3)", 12),
        ("type P { p(x: i16, y: i16) }", "P.p(-1, 2)", 4),
        ("type P { p(x: i64, y: u8) }", "P.p(1, 2)", 16),
        ("type P { p(x: Under(256)) }", "P.p(1)", 1),
        ("type P { p(x: Under(257)) }", "P.p(1)", 2),
        ("type P { p(x: Around(127)) }", "P.p(1)", 1),
        ("type P { p(x: Around(128)) }", "P.p(1)", 2),
        ("type P { p(x: Tiny, y: Tiny) }", "P.p(7, 9)", 2),
        ("type P { p(x: From(0, 4294967295)) }", "P.p(7)", 4),
        ("type P { p(x: From(0, 4294967296)) }", "P.p(7)", 8),
        ("type P { p(x: From(-1, 4294967295)) }", "P.p(7)", 8),
        // Written with other words.
        ("type Q = i64 where self >= 0 && self < 256\ntype P { p(x: Q) }", "P.p(7)", 1),
        ("type Q = i64 where 0 <= self && !(self > 255)\ntype P { p(x: Q) }", "P.p(7)", 1),
        ("type Q = i64 where self == 3 || self == 200\ntype P { p(x: Q) }", "P.p(3)", 1),
        ("const MOST: i64 = 255;\ntype Q = i64 where self in 0..=MOST\ntype P { p(x: Q) }", "P.p(255)", 1),
        // What follows from a calculation.
        ("type Q = i64 where 0 <= self && self * 2 in 0..512\ntype P { p(x: Q) }", "P.p(255)", 1),
        ("type Q = i64 where 0 <= self && self * 2 in 0..514\ntype P { p(x: Q) }", "P.p(256)", 2),
        ("type Q = i64 where self - 48 in 0..10\ntype P { p(x: Q) }", "P.p(48)", 1),
        ("type Q = i64 where self + 100 in 0..200\ntype P { p(x: Q) }", "P.p(-100)", 1),
        ("type Q = Under(1000000) where self * 3 <= 700\ntype P { p(x: Q) }", "P.p(233)", 1),
        ("type Q(n: i64) = i64 where 0 <= self && self <= n - 1 && 0 <= n && n <= 200\ntype P { p(x: Q(100)) }", "P.p(99)", 1),
        // Of both, what is less.
        ("type Q = i64 where self in 0..256 && self * 2 in 0..100000\ntype P { p(x: Q) }", "P.p(255)", 1),
        // One end is no range. For 2^62, `self * 2` is less than 0, and for the least number it is 0.
        ("type Q = i64 where self < 256\ntype P { p(x: Q) }", "P.p(7)", 8),
        ("type Q = i64 where 0 <= self && self * 2 < 256\ntype P { p(x: Q) }", "P.p(7)", 8),
        ("type Q = i64 where self * 2 in 0..256\ntype P { p(x: Q) }", "P.p(7)", 8),
        ("type Q(n: i64) = i64 where 0 <= self && self + 1 <= n\ntype P { p(x: Q(100)) }", "P.p(7)", 8),
        // For the number that the field has, also through other conditions and other types.
        (&format!("{HALF}type P {{ p(x: Halved(100)) }}"), "P.p(49)", 1),
        (&format!("{HALF}type P {{ p(x: Halved(512)) }}"), "P.p(255)", 1),
        (&format!("{HALF}type P {{ p(x: Halved(514)) }}"), "P.p(256)", 2),
        (&format!("{HALF}type P {{ p(x: Halved(8589934592)) }}"), "P.p(4294967295)", 4),
        (&format!("{HALF}type P {{ p(x: Halved(8589934594)) }}"), "P.p(4294967296)", 8),
        (&format!("{HALF}const MOST: i64 = 50 * 2;\ntype P {{ p(x: Halved(MOST), y: Halved(MOST + 500)) }}"), "P.p(49, 299)", 4),
        (&format!("{HALF}type Low(n: i64) = Halved(n) where 3 < self\ntype P {{ p(x: Low(40)) }}"), "P.p(19)", 1),
        (&format!("{HALF}type Low = Halved(100) where 3 < self\ntype P {{ p(x: Low) }}"), "P.p(49)", 1),
        // The program makes no `p`.
        (&format!("{HALF}type P {{ none, p(x: i64, y: u8), q(x: Halved(100), y: Halved(1000)) }}"), "P.q(49, 499)", 4),
        // Where the field does not say the number, there is one layout for all.
        (&format!("{HALF}type P(n: i64) {{ p(x: Halved(n)) }}"), "P.p(100, 49)", 8),
        (&format!("{HALF}type P {{ p(n: i64, x: Halved(n)) }}"), "P.p(100, 49)", 16),
        (&format!("{HALF}type Two(A: Type) {{ two(a: A, b: A) }}"), "Two.two(Halved(100), 1, 2)", 16),
        // The numbers of a parameter are not looked at: `Below(n)` has one layout.
        ("fn show_all(n: i64, k: i64, ref a: Array(Under(n), k)) -> i64 { k }", "Under.of(3, 2)", 8),
        // Floats of 32 bits, alone, in others and with a condition.
        ("", "f32.of(0.5)", 4),
        ("type P { p(x: f32, y: f32) }", "P.p(0.5, 1.0)", 8),
        ("type P { p(on: Bool, x: f32, y: f32, z: f32) }", "P.p(true, 0.5, 1.0, 2.0)", 16),
        ("type Q = f32 where 0.0 <=. self\ntype P { p(x: Q, y: u8) }\nfn p(x: f32) -> option.Option(P) { if 0.0 <=. x { option.Option.some(P, P.p(x, 1)) } else { option.Option.none(P) } }", "p(0.5)", 12),
        ("type P { p(x: f64, y: f32) }", "P.p(0.5, 1.0)", 16),
        // The proof has to be about this number, and about rounding it.
        ("type P { p(x: f64, ghost r: Eq(f64, F32s.round(x), x)) }", "P.p(F32s.round(0.1), F32s.round_twice(0.1))", 4),
        ("type P { p(x: f64, ghost r: Eq(f64, x, F32s.round(x))) }", "P.p(F32s.round(0.1), std.sym(F32s.round_twice(0.1)))", 4),
        ("type P { p(x: f64, y: f64, ghost r: Eq(f64, F32s.round(x), x)) }", "P.p(F32s.round(0.1), 0.1, F32s.round_twice(0.1))", 16),
        ("type P { p(x: f64, ghost r: Eq(f64, F32s.round(0.1), x)) }", "P.p(F32s.round(0.1), refl(f64, F32s.round(0.1)))", 8),
        ("type P { p(x: f64, ghost r: Eq(f64, f64.abs(x), f64.abs(x))) }", "P.p(0.1, refl(f64, f64.abs(0.1)))", 8),
        ("type P(x: f64) { p(y: f64, ghost r: Eq(f64, F32s.round(x), x)) }", "P.p(F32s.round(0.1), 0.1, F32s.round_twice(0.1))", 8),
        // Types with nothing but names, and truth values.
        ("type C { red, green, blue }", "C.blue", 1),
        ("type C { red, green, blue }\ntype P { p(a: C, b: Bool, c: Bool, d: C) }", "P.p(C.red, true, false, C.blue)", 4),
        ("type S { none, small(x: u8), wide(x: u16, y: u8) }", "S.wide(1, 2)", 4),
        // A type argument has the layout that it has everywhere.
        ("type Two(A: Type) { two(a: A, b: A) }", "Two.two(u8, 1, 2)", 2),
        ("type Two(A: Type) { two(a: A, b: A) }", "Two.two(i64, 1, 2)", 16),
    ] {
        let each = bytes_each(types, value);
        assert_eq!(each.floor() as i64, bytes, "{types}: {each}");
    }
}

/// WebAssembly reads a number that is only compared with 0, or of which only the low bits are used, with another instruction.
#[test]
fn a_number_that_is_compared_with_zero() {
    let types = ["u8", "i8", "u16", "i16", "u32", "i32"];
    let fields: Vec<String> = types.iter().enumerate().map(|(i, t)| format!("f{i}: {t}")).collect();
    let of = |i: usize| {
        format!(
            "  if a[k].f{i} == 0 {{ io.print_i64(0) }} else {{ io.print_i64(1) }};
  if i64.and(a[k].f{i}, 6) != 0 {{ io.print_i64(2) }} else {{ io.print_i64(3) }};
  if a[k].f{i} != 0 && a[k].f{i} < 5 {{ io.print_i64(4) }} else {{ io.print_i64(5) }};\n"
        )
    };
    let tests: String = (0..6).map(of).collect();
    let src = format!(
        "type P {{ p({}) }}
proc show(n: i64, ref a: Array(P, n), k: i64) where 0 <= k, k < n {{\n{tests}}}
proc main() {{
  let a = Array.set(Array.set(Array.new(3, P.p(0, 0, 0, 0, 0, 0)), 1, P.p(128, -128, 32768, -32768, 2147483648, -2147483648)), 2, P.p(2, 2, 2, 2, 2, 2));
  show(a, 0); show(a, 1); show(a, 2);
  Array.drop(a);
}}",
        fields.join(", ")
    );
    let files: Vec<&str> = FILES.into_iter().chain([&*src]).collect();
    // The numbers with their highest bit only: below 5 if there is a sign.
    let want = "0\n3\n5\n".repeat(6) + &"1\n3\n5\n1\n3\n4\n".repeat(3) + &"1\n2\n4\n".repeat(6);
    assert_eq!(run_all_files(&files), (want, 0));
}

/// One function for all bounds: it reads what other functions have written with another one.
#[test]
fn a_bound_that_is_a_parameter_has_one_layout() {
    let src = format!(
        "{TYPES}
type Has {{ has(small: Under(200), wide: Under(70000)) }}
fn at(n: i64, k: i64, ref a: Array(Under(n), k), i: i64) -> i64 where 0 <= i && i < k {{ a[i] }}
proc put(n: i64, k: i64, a: Array(Under(n), k), i: i64, x: Under(n)) -> Array(Under(n), k) where 0 <= i && i < k {{ Array.set(a, i, x) }}
proc main() {{
  let a: Array(Under(3), 5) = Array.new(5, 2);
  let b: Array(Under(5000000000), 5) = Array.new(5, 4999999999);
  let a = put(a, 1, 1);
  let b = put(b, 1, 4294967296);
  io.print_i64(at(a, 0)); io.print_i64(at(a, 1)); io.print_i64(at(b, 0)); io.print_i64(at(b, 1)); io.print_i64(at(b, 4));
  let h = Array.new(2, Has.has(199, 69999));
  // From a small field to an array of whole words, and back.
  let x = h[1];
  let c: Array(Under(200), 3) = Array.new(3, x.small);
  let h = Array.set(h, 0, Has.has(c[2], x.wide));
  io.print_i64(at(c, 1)); io.print_i64(h[0].small); io.print_i64(h[0].wide);
  Array.drop(a); Array.drop(b); Array.drop(c); Array.drop(h);
}}"
    );
    let files: Vec<&str> = FILES.into_iter().chain([&*src]).collect();
    assert_eq!(run_all_files(&files), ("2\n1\n4999999999\n4294967296\n4999999999\n199\n199\n69999\n".into(), 0));
}

/// A value goes from a field of one width through a function for all bounds to a field of another, and comes back the same.
#[test]
fn a_field_for_one_number_is_read_as_any_other() {
    let src = format!(
        "{TYPES}{HALF}
type Has {{ has(small: Halved(512), wide: Halved(140000)) }}
fn at(n: i64, k: i64, ref a: Array(Halved(n), k), i: i64) -> i64 where 0 <= i && i < k {{ a[i] }}
fn twice(n: i64, x: Halved(n)) -> i64 {{ x * 2 }}
proc main() {{
  let h = Array.new(3, Has.has(255, 69999));
  let x = h[1];
  let c: Array(Halved(512), 3) = Array.new(3, x.small);
  let h = Array.set(h, 0, Has.has(c[2], x.wide));
  let h = Array.set(h, 1, Has.has(0, 0));
  io.print_i64(at(c, 1)); io.print_i64(h[0].small); io.print_i64(h[0].wide); io.print_i64(h[1].small); io.print_i64(h[2].small);
  io.print_i64(twice(512, h[2].small)); io.print_i64(twice(140000, h[2].wide));
  Array.drop(c); Array.drop(h);
}}"
    );
    let files: Vec<&str> = FILES.into_iter().chain([&*src]).collect();
    assert_eq!(run_all_files(&files), ("255\n255\n69999\n0\n255\n510\n139998\n".into(), 0));
}

/// What a condition says about another number called `self`, or about a parameter, is not said about the number in the field.
#[test]
fn a_condition_about_another_number_is_not_one_about_this_one() {
    for (types, value) in [
        ("type P(self: i64) { p(x: W(self)) }", "P.p(7, 100000)"),
        ("type P { p(self: i64, x: W(self), y: W(self), z: W(self)) }", "P.p(7, 100000, 100000, 100000)"),
        ("type P(n: i64) { p(x: W(n)) }", "P.p(7, 100000)"),
        ("type P { p(n: i64, x: W(n), y: W(n), z: W(n)) }", "P.p(7, 100000, 100000, 100000)"),
        ("type P { p(x: W(7)) }", "P.p(100000)"),
        ("type V(self: i64) = W(self) where self in 0..=255\ntype P { p(x: V(7)) }", "P.p(200)"),
    ] {
        let src = format!(
            "type W(n: i64) = i64 where n in 0..=255
{types}
proc main() {{
  let a = Array.new(3, {value});
  io.print_i64(a[1].x);
  Array.drop(a);
}}"
        );
        let want = if value.contains("200") { "200\n" } else { "100000\n" };
        assert_eq!(run_all(&src), (want.into(), 0), "{types}");
    }
}

/// The width of a field cannot depend on a number either.
#[test]
fn a_type_that_a_number_selects_is_no_field() {
    let src = format!(
        "{TYPES}
fn Kind(n: i64) -> Type {{ if n < 5 {{ u8 }} else {{ Under(9999) }} }}
type P(n: i64) {{ p(x: Kind(n)) }}
proc main() {{
  let x: Kind(3) = 200;
  let a = Array.new(4, P.p(3, x));
  Array.drop(a);
}}"
    );
    let env = check_files(&FILES.into_iter().chain([&*src]).collect::<Vec<_>>()).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    let refused = vow_lower::lower(&env).map(|_| ()).expect_err("a type without a layout");
    assert_eq!(refused.iter().map(|d| d.code).collect::<Vec<_>>(), ["E3007"]);
}

/// A number from outside of the program gets into a small field by a test only.
#[test]
fn a_number_that_does_not_fit_is_refused() {
    let types = "type Rgb { rgb(r: u8, g: u8, b: i8) }\n";
    let src = format!(
        "{types}
proc one(x: i64) {{
  match u8.check(x) {{ none => std.print_line(\"no byte\"), some(b) => match i8.check(x) {{
    none => std.print_line(\"no signed byte\"),
    some(c) => {{ let a = Array.new(3, Rgb.rgb(b, b, c)); io.print_i64(a[2].g); Array.drop(a) }} }} }}
}}
proc main() {{ one(0); one(127); one(128); one(255); one(256); one(-1); one(4294967296); one(9223372036854775807) }}"
    );
    let files: Vec<&str> = FILES.into_iter().chain([&*src]).collect();
    let want = "0\n127\nno signed byte\nno signed byte\nno byte\nno byte\nno byte\nno byte\n";
    assert_eq!(run_all_files(&files), (want.into(), 0));
    // Without the test there is no value of the type.
    let src = format!("{types}fn grey(x: i64) -> Rgb where 0 <= x, x <= 256 {{ Rgb.rgb(x, x, 0) }}");
    let refused = check_files(&FILES.into_iter().chain([&*src]).collect::<Vec<_>>()).map(|_| ()).expect_err("256 is no u8");
    assert_eq!(refused.iter().map(|d| d.code).collect::<Vec<_>>(), ["E1104"]);
}

/// What goes through a channel stands in its buffer, next to values that another thread writes.
#[test]
fn small_values_go_through_a_channel() {
    let src = "
type Token { token(kind: u8, at: i16, last: Bool) }
proc give(s: chan.Sender(Token), n: i64) -> Unit {
  loop (i: i64 = 0) -> Unit {
    if i < n {
      match chan.send(Token, s, Token.token(u8.wrap(i * 77), i16.wrap(i * -9999), i == n - 1)) { sent => Unit.unit, refused(v) => Unit.unit };
      continue(i + 1)
    } else { break(Unit.unit) }
  };
  chan.close(Token, s)
}
proc main() -> i64 {
  match chan.new(Token, 3, auto) { ends(s, r) => {
    spawn give(s, 40);
    let n = loop (n: i64 = 0) -> i64 {
      match chan.recv(Token, r) {
        closed => break(n),
        got(x) => { let y = x.kind + 1000 * x.at; continue(n *% 31 +% (if x.last { y + 1 } else { y })) },
      }
    };
    chan.drop(Token, r);
    io.print_i64(n);
    0
  } }
}
";
    let want = (0..40i64).fold(0i64, |n, i| {
        let y = i64::from((i * 77) as u8) + 1000 * i64::from((i * -9999) as i16);
        n.wrapping_mul(31).wrapping_add(y + i64::from(i == 39))
    });
    let files: Vec<&str> = FILES.into_iter().chain(["std/chan.vow", src]).collect();
    let env = check_files(&files).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}"));
    assert_eq!(interp(&p), Outcome { output: format!("{want}\n").into_bytes(), exit: Exit::Return(0) });
    for run in race_runs(&p, 4) {
        assert_eq!(run, (race::End::Returned(0), format!("{want}\n"), 0, 0));
    }
    let here = native(&vow_lower::lower_for(&env, host()).unwrap_or_else(|d| panic!("lower failed: {d:#?}")));
    assert_eq!(here, Outcome { output: format!("{want}\n").into_bytes(), exit: Exit::Return(0) });
}
