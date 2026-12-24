//! Strings (LANGUAGE.md 5.6, 9.3) on all three targets, with leak checks.

mod common;

use common::*;
use vow_backend::{Exit, Interpreter};
use vow_lower::runtime::HEAP_TOP;

const BASICS: &str = r#"
proc line(ref s: Str) -> Unit {
  io.print_str(s);
  let nl = "\n";
  io.print_str(nl);
  Str.drop(nl)
}

proc show(n: i64) -> Unit {
  let s = Str.from_i64(n);
  line(s);
  Str.drop(s)
}

proc main() -> i64 {
  let e = "";
  io.print_str(e);
  io.print_i64(Str.len(e));
  Str.drop(e);
  let esc = "<\t|\r|\n|\0|\\|\"|\x41\x7f\xff|é>";
  line(esc);
  io.print_i64(Str.len(esc));
  Str.drop(esc);
  show(0);
  show(7);
  show(-1);
  show(-42);
  show(1234567890123);
  show(9223372036854775807);
  show(-9223372036854775807 - 1);
  show(10);
  show(-100);
  let a = "same bytes";
  let b = Str.clone(a);
  io.print_i64(if Str.eq(a, b) { 1 } else { 0 });
  let b2 = Str.push(b, 33, refl(Bool, true), refl(Bool, true));
  io.print_i64(if Str.eq(a, b2) { 1 } else { 0 });
  line(b2);
  let c = "same byteS";
  io.print_i64(if Str.eq(a, c) { 1 } else { 0 });
  Str.drop(a);
  Str.drop(b2);
  Str.drop(c);
  0
}
"#;

#[test]
fn literals_escapes_from_i64_clone_and_eq() {
    let p = lower(BASICS);
    let i = interp(&p);
    assert_eq!(wasm(&p), i);
    let n = native(&p);
    assert_eq!((n.output.clone(), n.exit), (i.output.clone(), i.exit));
    let mut expect: Vec<u8> = b"0\n<\t|\r|\n|\0|\\|\"|A\x7f\xff|".to_vec();
    expect.extend("é>\n".as_bytes());
    expect.extend(b"20\n0\n7\n-1\n-42\n1234567890123\n9223372036854775807\n-9223372036854775808\n10\n-100\n1\n0\nsame bytes!\n0\n");
    assert_eq!(String::from_utf8_lossy(&i.output), String::from_utf8_lossy(&expect));
    assert_eq!(i.output, expect);
}

/// Pushes past many capacity growths, concatenates large strings, reads bytes back.
const GROWTH: &str = r#"
proc letters(n: i64) -> Str {
  let s = "";
  loop (
    i: i64 = 0,
    c: i64 = 97,
    ghost clo: Eq(Bool, 97 <= c, true) = refl(Bool, true),
    ghost chi: Eq(Bool, c <= 122, true) = refl(Bool, true),
    acc: Str = s,
  ) -> Str {
    if i < n {
      let next = Str.push(acc, c, auto, auto);
      if c < 122 with h { continue(i + 1, c + 1, auto, auto, next) } else { continue(i + 1, 97, refl(Bool, true), refl(Bool, true), next) }
    } else {
      break(acc)
    }
  }
}

proc byte_at(ref s: Str, i: i64) -> i64 {
  if 0 <= i with lo {
    if i < Str.len(s) with hi { Str.byte(s, i, lo, hi) } else { -1 }
  } else {
    -1
  }
}

proc main() -> i64 {
  let s = letters(1000);
  io.print_i64(Str.len(s));
  io.print_i64(byte_at(s, 0));
  io.print_i64(byte_at(s, 25));
  io.print_i64(byte_at(s, 26));
  io.print_i64(byte_at(s, 999));
  io.print_i64(byte_at(s, 1000));
  let doubled = loop (k: i64 = 0, acc: Str = s) -> Str {
    if k < 9 {
      let copy = Str.clone(acc);
      let bigger = Str.concat(acc, copy);
      Str.drop(copy);
      continue(k + 1, bigger)
    } else {
      break(acc)
    }
  };
  io.print_i64(Str.len(doubled));
  io.print_i64(byte_at(doubled, 511999));
  io.print_i64(byte_at(doubled, 256000));
  let head = letters(26);
  let nl = "\n";
  let printed = Str.concat(head, nl);
  io.print_str(printed);
  Str.drop(printed);
  Str.drop(nl);
  let tail = letters(20000);
  io.print_str(tail);
  Str.drop(tail);
  Str.drop(doubled);
  0
}
"#;

#[test]
fn growth_concatenation_and_long_strings() {
    let (out, code) = run_all(GROWTH);
    assert_eq!(code, 0);
    let alphabet: String = (b'a'..=b'z').map(char::from).collect();
    let long: String = alphabet.chars().cycle().take(20000).collect();
    // 1000 letters doubled nine times: byte 511999 is letter 999 % 26 = 11 ('l'), byte 256000 is letter 0.
    let expect = format!("1000\n97\n122\n97\n108\n-1\n512000\n108\n97\n{alphabet}\n{long}");
    assert_eq!(out, expect);
}

/// The empty string from each source through every builtin that takes a string, and what is
/// built from it.
const EMPTY: &str = r#"
proc empty(k: i64) -> Str {
  if k == 0 { "" } else {
    if k == 1 { let e = ""; let c = Str.clone(e); Str.drop(e); c } else {
      if k == 2 { Bytes.to_str(0, Bytes.new(0, 7, auto, auto, auto)) } else { Str.concat("", "") }
    }
  }
}

proc bit(b: Bool) -> i64 { if b { 1 } else { 0 } }

proc through(k: i64) -> Unit {
  let e = empty(k);
  io.print_i64(Str.len(e));
  io.print_str(e);
  let f = Str.concat(e, empty(0));
  let g = empty(k);
  let x = "x";
  io.print_i64(bit(Str.eq(f, g)) + (10 * bit(Str.eq(f, x))) + (100 * bit(Str.eq(x, g))));
  // Nothing appended to something and something to nothing.
  let y = Str.concat(x, f);
  std.print_line(Str.concat(g, y));
  let z = Str.push(f, 122, refl(Bool, true), refl(Bool, true));
  std.print_line(Str.concat(z, y));
  Str.drop(y);
  std.print_line(std.push_i64(empty(k), -12));
  std.print_line(empty(k));
  let s = empty(k);
  let m = Str.len(s);
  let b = Str.to_bytes(s);
  io.print_i64(Bytes.len(m, b));
  let long = Str.concat(Bytes.to_str(m, b), "0123456789 0123456789 0123456789");
  std.print_line(long);
  let t = empty(k);
  let u = Str.clone(t);
  Str.drop(t);
  Str.drop(u)
}

proc main() -> i64 {
  loop (k: i64 = 0) -> i64 {
    if k < 4 { through(k); continue(k + 1) } else {
      // The empty string is still empty after all that.
      let e = "";
      let n = Str.len(e);
      Str.drop(e);
      break(n)
    }
  }
}
"#;

#[test]
fn empty_strings_through_every_builtin() {
    // `Str.concat` borrows its second argument, so a temporary there leaks: bind it.
    let src = EMPTY
        .replace(r#"Str.concat("", "")"#, r#"let e = ""; let r = Str.concat("", e); Str.drop(e); r"#)
        .replace(r#"let f = Str.concat(e, empty(0));"#, r#"let o = empty(0); let f = Str.concat(e, o); Str.drop(o);"#)
        .replace(
            r#"let long = Str.concat(Bytes.to_str(m, b), "0123456789 0123456789 0123456789");"#,
            r#"let digits = "0123456789 0123456789 0123456789"; let long = Str.concat(Bytes.to_str(m, b), digits); Str.drop(digits);"#,
        );
    let one = "0\n1\nx\nzx\n-12\n\n0\n0123456789 0123456789 0123456789\n";
    assert_eq!(run_all(&src), (one.repeat(4), 0));
}

/// `""` is a fixed address, not a block: a program that uses no other string allocates nothing.
#[test]
fn the_empty_string_takes_no_memory() {
    let p = lower(
        r#"
proc main() -> i64 {
  loop (i: i64 = 0, s: Str = "") -> i64 {
    if i < 100 {
      let c = Str.clone(s);
      let j = Str.concat(s, c);
      Str.drop(c);
      continue(i + 1, j)
    } else {
      let n = Str.len(s);
      Str.drop(s);
      break(n)
    }
  }
}
"#,
    );
    let mut it = Interpreter::new(&p).unwrap();
    assert_eq!(it.run_main().unwrap(), Exit::Return(0));
    assert_eq!(word(it.memory(), HEAP_TOP), 0, "nothing was ever allocated");
    assert_eq!(it.memory().len() as i64, vow_ir::INITIAL_MEMORY);
    assert_eq!(wasm(&p), interp(&p));
    assert_eq!(native(&p).exit, Exit::Return(0));
}

/// Concatenation and equality work on whole words: every pair of small lengths, in memory
/// that held other bytes, with a difference at every position.
#[test]
fn every_small_length_joined_and_compared() {
    let src = r#"
// `n` bytes from `first` on.
proc run(n: i64, first: i64, ghost lo: Eq(Bool, 97 <= first, true), ghost hi: Eq(Bool, first < 100, true)) -> Str {
  loop (i: i64 = 0, ghost ilo: Eq(Bool, 0 <= i, true) = refl(Bool, true), s: Str = "") -> Str {
    if i < n with h { continue(i + 1, auto, Str.push(s, first + i64.rem(i, 23, refl(Bool, false)), auto, auto)) } else { break(s) }
  }
}

proc dirt(n: i64) -> Unit {
  if 0 <= n with lo {
    let a = Bytes.new(n, 171, lo, auto, auto);
    let b = Bytes.new(n, 205, lo, auto, auto);
    Bytes.drop(n, a);
    Bytes.drop(n, b)
  } else { Unit.unit }
}

// How many of the strings that differ from `s` in one byte are equal to it.
proc wrong(ref s: Str) -> i64 {
  let n = Str.len(s);
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), bad: i64 = 0) -> i64 {
    if i < n with hi {
      let c = Str.clone(s);
      let m = Str.len(c);
      let d = if i < m with h { Bytes.to_str(m, Bytes.set(m, Str.to_bytes(c), i, 1, lo, h, auto, auto)) } else { c };
      let same = Str.eq(s, d);
      Str.drop(d);
      continue(i + 1, auto, if same { bad + 1 } else { bad })
    } else {
      break(bad)
    }
  }
}

proc main() -> i64 {
  loop (n: i64 = 0, bad: i64 = 0) -> i64 {
    if n <= 18 {
      let more = loop (m: i64 = 0, bad: i64 = 0) -> i64 {
        if m <= 18 {
          dirt(n + m + 8);
          let a = run(n, 97, auto, auto);
          let b = run(m, 99, auto, auto);
          dirt(m);
          let c = Str.concat(a, b);
          let d = Str.clone(c);
          let e = Str.push(Str.clone(c), 0, auto, auto);
          let x = if Str.eq(c, d) { 0 } else { 1 };
          let y = if Str.eq(c, e) { 1 } else { 0 };
          let z = wrong(c);
          Str.drop(b);
          Str.drop(d);
          Str.drop(e);
          std.print_line(c);
          continue(m + 1, bad + x + y + z)
        } else {
          break(bad)
        }
      };
      continue(n + 1, bad + more)
    } else {
      break(bad)
    }
  }
}
"#;
    let run = |n: u8, first: u8| (0..n).map(|i| char::from(first + i % 23)).collect::<String>();
    let mut want = String::new();
    for n in 0..=18 {
        for m in 0..=18 {
            want += &format!("{}{}\n", run(n, 97), run(m, 99));
        }
    }
    assert_eq!(run_all(src), (want, 0));
}

/// Every number of digits, on both sides of where it changes, with both signs.
#[test]
fn numbers_of_every_length() {
    let src = r#"
proc show(n: i64) -> Unit { let s = Str.from_i64(n); io.print_str(s); io.print_i64(Str.len(s)); Str.drop(s) }
proc around(n: i64) -> Unit { show(n - 1); show(n); show(n + 1); show(1 - n); show(0 - n); show(0 - n - 1) }
proc main() -> i64 {
  loop (p: i64 = 1, k: i64 = 0) -> Unit { if k < 19 { around(p); continue(p * 10, k + 1) } else { break(Unit.unit) } };
  around(9223372036854775807);
  0
}
"#;
    let mut want = String::new();
    let powers = (0..19).map(|k| 10i64.pow(k)).chain([i64::MAX]);
    for n in powers.flat_map(|n| [n - 1, n, n.wrapping_add(1), 1 - n, -n, -n - 1]) {
        want += &format!("{n}{}\n", n.to_string().len());
    }
    assert_eq!(run_all(src), (want, 0));
}

/// What the checkers say of the lengths of literals, pushes and joins is what a program measures.
#[test]
fn proved_lengths_are_the_lengths() {
    let mut checks = String::new();
    let mut expected = String::new();
    for (text, n) in [
        (r#""""#, 0),
        (r#""abc""#, 3),
        (r#""\0""#, 1),
        (r#""é""#, 2),
        (r#""\u{10ffff}\xff\r\n""#, 7),
        (r#"Str.push("é", 0)"#, 3),
        (r#"Str.concat("a\0", "\u{fffd}")"#, 5),
        (r#"Str.push(Str.concat(Str.push("", 255), "bc"), 1)"#, 4),
    ] {
        checks +=
            &format!("{{ ghost let _: Eq(i64, Str.len({text}), {n}) = auto; let s = {text}; io.print_i64(Str.len(s)); Str.drop(s); }}\n");
        expected += &format!("{n}\n");
    }
    let (out, _) = run_all(&format!("proc main() -> i64 {{\n{checks} 0 }}"));
    assert_eq!(out, expected);
}
