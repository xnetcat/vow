//! `I32s(n)`, `I16s(n)` and `F32s(n)` (docs/VECTORS.md): every program runs in the interpreter
//! (with leak checks), under Node and natively, with identical results, which are those of the
//! same steps in Rust; and what `auto` and the laws prove about them, and what they do not.

mod common;

use common::*;
use std::fmt::Write;
use vow_backend::Exit;

/// The name of the type, the least and the greatest number that fits.
const INTS: [(&str, i64, i64); 2] = [("I32s", i32::MIN as i64, i32::MAX as i64), ("I16s", i16::MIN as i64, i16::MAX as i64)];

/// The programs below for each of the types: `$T` is its name, `$LO` and `$HI` its range, the
/// second end not included.
fn of(src: &str, (name, lo, hi): (&str, i64, i64)) -> String {
    src.replace("$T", name).replace("$LO", &lo.to_string()).replace("$HI", &(hi + 1).to_string())
}

/// An array of each length from 0 to 40, made in memory that earlier blocks have filled with
/// other values: every element is the fill value, writing the last one changes nothing else,
/// and the blocks around it keep their contents.
#[test]
fn every_small_length_in_memory_used_before() {
    let src = r#"
proc dirt(n: i64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Unit {
  let a = Bytes.new(n, 171);
  let b = Bytes.new(n, 205);
  Bytes.drop(n, a);
  Bytes.drop(n, b)
}

proc sum(n: i64, ref a: $T(n)) -> i64 {
  loop (i: i64 = 0, acc: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 {
    if i < n { continue(i + 1, acc + $T.get(n, a, i) * (i + 1)) } else { break(acc) }
  }
}

proc one(
  n: i64, fill: i64, last: i64, ghost nonneg: Eq(Bool, 0 <= n, true),
  ghost lo: Eq(Bool, $LO <= fill, true), ghost hi: Eq(Bool, fill < $HI, true),
  ghost llo: Eq(Bool, $LO <= last, true), ghost lhi: Eq(Bool, last < $HI, true),
) -> Unit {
  let before = $T.new(n, 1);
  let a = $T.new(n, fill);
  let after = $T.new(n, 2);
  io.print_i64(sum(n, a));
  let a = if 0 < n { $T.set(n, a, n - 1, last) } else { a };
  io.print_i64(sum(n, a) + $T.len(n, a));
  io.print_i64(sum(n, before) + 1000 * sum(n, after));
  $T.drop(n, before);
  $T.drop(n, a);
  $T.drop(n, after)
}

proc main() -> i64 {
  loop (n: i64 = 0, ghost lo: Eq(Bool, 0 <= n, true)) -> i64 {
    if n <= 40 {
      dirt(4 * n + 24);
      one(n, 0, -1);
      dirt(4 * n + 24);
      one(n, $LO, $HI - 1);
      dirt(2 * n + 24);
      one(n, -300, 77);
      continue(n + 1)
    } else {
      break(0)
    }
  }
}
"#;
    for t in INTS {
        let mut want = String::new();
        for n in 0..=40i64 {
            let tri = n * (n + 1) / 2;
            for (fill, last) in [(0, -1), (t.1, t.2), (-300, 77)] {
                writeln!(want, "{}\n{}\n{}", fill * tri, fill * (tri - n) + last * n + n, 2001 * tri).unwrap();
            }
        }
        assert_eq!(run_all(&of(src, t)), (want, 0), "{}", t.0);
    }
}

/// Random writes to an array of 23 elements, read back after each: every number that fits is
/// read as it was written, whatever its neighbours are.
#[test]
fn numbers_are_read_as_they_were_written() {
    for t in INTS {
        let mut x = 0x2545_f491_4f6c_dd1du64;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x >> 8
        };
        let mut src = of("proc show(ref a: $T(23)) -> Unit {\n  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true)) -> Unit {\n    if i < 23 { io.print_i64($T.get(23, a, i)); continue(i + 1) } else { break(Unit.unit) }\n  }\n}\nproc main() -> i64 {\n  let a = $T.new(23, -1);\n", t);
        let (mut model, mut want) = (vec![-1i64; 23], String::new());
        for k in 0..60 {
            let i = (next() % 23) as usize;
            let v = match next() % 4 {
                0 => t.1,
                1 => t.2,
                _ => (next() as i64).rem_euclid(t.2 - t.1 + 1) + t.1,
            };
            model[i] = v;
            writeln!(src, "  let a = {}.set(23, a, {i}, {v});", t.0).unwrap();
            if k % 6 == 5 {
                src.push_str("  show(a);\n");
                model.iter().for_each(|v| writeln!(want, "{v}").unwrap());
            }
        }
        writeln!(src, "  {}.drop(23, a);\n  0\n}}", t.0).unwrap();
        assert_eq!(run_all(&src), (want, 0), "{}", t.0);
    }
}

/// `F32s.new` and `F32s.set` round as Rust's `as f32` does, and so does `F32s.round`.
#[test]
fn floats_are_rounded_when_they_are_stored() {
    let values: Vec<f64> = vec![
        0.0,
        -0.0,
        0.1,
        -2.5,
        16777217.0,
        16777219.0,
        1.0000000596046448,
        1.0000000596046446,
        3.4028235677973362e38,
        3.4028235677973366e38,
        -1e300,
        1e-300,
        1.401298464324817e-45,
        7.006492321624085e-46,
        7.006492321624087e-46,
        1.1754943508222875e-38,
        f64::NAN,
        f64::INFINITY,
    ];
    let mut src = String::from(
        r#"
proc show(n: i64, bits: i64, ghost ok: Eq(Bool, 2 <= n, true)) -> Unit {
  let x = f64.from_bits(bits);
  let a = F32s.set(n, F32s.new(n, x), 1, -7.0);
  io.print_i64(f64.to_bits(F32s.get(n, a, 0)));
  io.print_i64(f64.to_bits(F32s.get(n, a, 1)));
  let b = F32s.set(n, F32s.new(n, 3.25), 1, x);
  io.print_i64(f64.to_bits(F32s.get(n, b, 0)));
  io.print_i64(f64.to_bits(F32s.get(n, b, 1)));
  io.print_i64(f64.to_bits(F32s.get(n, a, n - 1)));
  F32s.drop(n, a);
  F32s.drop(n, b);
  io.print_i64(f64.to_bits(F32s.round(x)))
}
proc main() -> i64 {
"#,
    );
    let mut want = String::new();
    let bits = |x: f64| if x.is_nan() { 0x7ff8_0000_0000_0000 } else { x.to_bits() as i64 };
    for x in values {
        let r = bits(f64::from(x as f32));
        for n in [3, 8] {
            writeln!(src, "  show({n}, {});", bits(x)).unwrap();
            writeln!(want, "{r}\n{}\n{}\n{r}\n{r}\n{r}", bits(-7.0), bits(3.25)).unwrap();
        }
    }
    src.push_str("  0\n}\n");
    assert_eq!(run_all(&src), (want, 0));
}

/// More elements than the memory can hold end the program as `Array.new` does, also where
/// their size in bytes would wrap round.
#[test]
fn too_many_elements_are_out_of_memory() {
    for n in [1i64 << 40, i64::MAX, i64::MAX / 4 + 2, i64::MAX / 2 + 5, 1 << 62] {
        for make in ["I32s.new(n, 1)", "I16s.new(n, 1)", "F32s.new(n, 1.0)"] {
            let ty = &make[..4];
            let src = format!(
                "proc main() -> i64 {{\n  let n = {n};\n  let a = {make};\n  let k = {ty}.len(n, a);\n  {ty}.drop(n, a);\n  k\n}}\n"
            );
            let p = lower(&src);
            assert_eq!(interp_counted(&p).0.exit, Exit::Abort(134), "{make} of {n}");
            assert_eq!(native(&p).exit, Exit::Return(134), "{make} of {n}");
        }
    }
}

/// What a program may rely on: the laws, and the range of what is read, which `auto` knows.
#[test]
fn the_laws_prove_what_they_say() {
    for t in INTS {
        check(&of(
            r#"
fn low(n: i64, ref a: $T(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> Bool { $LO <= $T.get(n, a, i) }
fn in_range(ghost n: i64, ghost a: $T(n), ghost i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true))
  -> Eq(Bool, $T.get(n, a, i) + 1 <= $HI, true) { auto }
fn above(ghost n: i64, ghost a: $T(n), ghost i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true))
  -> Eq(Bool, $LO - 1 < $T.get(n, a, i), true) { auto }
fn length(ghost n: i64, ghost a: $T(n)) -> Eq(Bool, 0 <= n, true) { auto }
fn written(ghost n: i64, ghost a: $T(n), ghost i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true))
  -> Eq(i64, $T.get(n, $T.set(n, a, i, -5, lo, hi, auto, auto), i, lo, hi), -5) { $T.get_set_same(n, a, i, -5, lo, hi, auto, auto, lo, hi) }
// What is read from one array can be stored in another.
fn copy(ghost n: i64, ref a: $T(n), b: $T(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> $T(n) {
  $T.set(n, b, i, $T.get(n, a, i))
}
"#,
            t,
        ));
    }
    check(
        r#"
// A number read from an array is stored as it is.
fn copied(ghost n: i64, ghost a: F32s(n), ghost i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true))
  -> Eq(f64, F32s.get(n, F32s.set(n, a, i, F32s.get(n, a, i, lo, hi), lo, hi), i, lo, hi), F32s.get(n, a, i, lo, hi)) {
  std.trans(
    f64,
    F32s.get(n, F32s.set(n, a, i, F32s.get(n, a, i, lo, hi), lo, hi), i, lo, hi),
    F32s.round(F32s.get(n, a, i, lo, hi)),
    F32s.get(n, a, i, lo, hi),
    F32s.get_set_same(n, a, i, F32s.get(n, a, i, lo, hi), lo, hi, lo, hi),
    F32s.get_rounded(n, a, i, lo, hi),
  )
}
"#,
    );
}

/// What is not so has no proof.
#[test]
fn what_does_not_fit_is_not_stored_and_false_claims_do_not_check() {
    for t in INTS {
        let (over, under) = (t.2 + 1, t.1 - 1);
        for (src, code) in [
            (format!("proc main() -> i64 {{ let a = $T.new(3, {over}); $T.drop(3, a); 0 }}"), "E2035"),
            (format!("proc main() -> i64 {{ let a = $T.new(3, {under}); $T.drop(3, a); 0 }}"), "E2035"),
            ("proc main() -> i64 { let a = $T.new(-1, 0); $T.drop(-1, a); 0 }".into(), "E2035"),
            ("fn f(a: $T(3), v: i64) -> $T(3) { $T.set(3, a, 0, v) }".into(), "E2035"),
            ("fn f(a: $T(3), v: i64, ghost lo: Eq(Bool, $LO <= v, true)) -> $T(3) { $T.set(3, a, 0, v) }".into(), "E2035"),
            ("fn f(a: $T(3), v: i64, ghost hi: Eq(Bool, v < $HI, true)) -> $T(3) { $T.set(3, a, 0, v) }".into(), "E2035"),
            ("fn f(a: $T(3)) -> $T(3) { $T.set(3, a, 3, 0) }".into(), "E2035"),
            // One less than the range.
            ("fn f(ref a: $T(3)) -> Eq(Bool, $T.get(3, a, 0) < $HI - 1, true) { auto }".into(), "E2035"),
            ("fn f(ref a: $T(3)) -> Eq(Bool, $LO < $T.get(3, a, 0), true) { auto }".into(), "E2035"),
            ("fn f(ref a: $T(3)) -> Eq(Bool, 0 <= $T.get(3, a, 0), true) { auto }".into(), "E2035"),
            // One type is not another, and an array is owned.
            ("fn f(a: $T(3)) -> Bytes(3) { a }".into(), "E2002"),
            ("fn f(a: $T(3)) -> $T(4) { a }".into(), "E2002"),
            ("fn f(a: $T(3)) -> i64 { 0 }".into(), "E2503"),
            ("type P : Own { p(a: $T(3), b: $T(3)) }\nfn f(a: $T(3)) -> P { P.p(a, a) }".into(), "E2502"),
        ] {
            let src = of(&src, t);
            let errors = check_files(&[&src]).err().unwrap_or_else(|| panic!("this should not check:\n{src}"));
            assert!(errors.iter().any(|d| d.code == code), "expected {code} for:\n{src}\n{errors:?}");
        }
    }
    for (src, code) in [
        // What is stored is rounded, and nothing says that a number is one of 32 bits.
        ("fn f(ghost a: F32s(3), ghost v: f64) -> Eq(f64, F32s.get(3, F32s.set(3, a, 0, v), 0), v) { F32s.get_set_same(3, a, 0, v, auto, auto, auto, auto) }", "E2002"),
        ("fn f(ghost v: f64) -> Eq(f64, F32s.round(v), v) { auto }", "E2034"),
        ("fn f() -> Eq(f64, F32s.round(0.5), 0.5) { refl(f64, 0.5) }", "E2002"),
        ("fn f(a: F32s(3)) -> F32s(3) { F32s.set(3, a, 0, 1) }", "E2002"),
        ("fn f(a: F32s(3)) -> F32s(3) { F32s.set(3, a, -1, 1.0) }", "E2035"),
    ] {
        let errors = check_files(&[src]).err().unwrap_or_else(|| panic!("this should not check:\n{src}"));
        assert!(errors.iter().any(|d| d.code == code), "expected {code} for:\n{src}\n{errors:?}");
    }
}

/// An export takes and returns them as handles, like the other owned arrays.
#[test]
fn exports_take_them_as_handles() {
    let env = check(
        "export fn make(x: i64) -> I32s(4) { I32s.new(4, 7) }\nexport fn first(ref a: I32s(4)) -> i64 { I32s.get(4, a, 0) }\nexport fn end(a: I32s(4)) -> Unit { I32s.drop(4, a) }\nproc main() -> i64 { 0 }",
    );
    let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(p.exports.len(), 3 + p.exports.iter().filter(|e| !["make", "first", "end"].contains(&&*e.name)).count());
}
