//! `std/float.vow` against Rust's printing and parsing, which are correct for every value:
//! the shortest text, fixed decimals and the parser on random values, values with special
//! bits, text of any length, and numbers exactly halfway between two values.
//!
//! `VOW_FLOATS=N` runs N values of each kind of test instead of the default.

mod common;
use common::*;

use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;

fn count(default: usize) -> usize {
    std::env::var("VOW_FLOATS").ok().and_then(|s| s.parse().ok()).unwrap_or(default)
}

/// Builds `src` for this machine, runs it and returns what it printed.
fn run(tag: &str, src: &str) -> String {
    let dir = TempDir::new(tag);
    let (file, exe): (PathBuf, PathBuf) = (dir.path("p.vow"), dir.path("p"));
    std::fs::write(&file, src).expect("write");
    let built = vow(&["build", s(&file), "--target", native(), "-o", s(&exe)]);
    assert_eq!(built.status, Some(0), "{}{}", built.stdout, built.stderr);
    let out = run_cmd(&mut Command::new(&exe), Duration::from_secs(900));
    assert!(!out.timed_out && out.status == Some(0), "status {:?}: {}", out.status, out.stderr);
    out.stdout
}

/// A program that prints a line for each `i` in 0..n, appended by `line(s, i, x, r)` where
/// `x` is a value made from the random word `r`: any bits, few bits, bits next to a power
/// of two, a decimal with few digits, or a small whole number.
fn program(items: &str, n: usize, seed: u64) -> String {
    format!(
        r#"
import "std/float.vow";

fn space(s: Str) -> Str {{ Str.push(s, 32, auto, auto) }}

fn mix(x: i64) -> i64 {{
  let a = (i64.xor(x, i64.shr_u(x, 30))) *% -4658895280553007687;
  let b = (i64.xor(a, i64.shr_u(a, 27))) *% -7723592293110705685;
  i64.xor(b, i64.shr_u(b, 31))
}}

fn value(kind: i64, r: i64) -> f64 {{
  let exponent = i64.and(r, -4503599627370496);
  if kind == 0 {{ f64.from_bits(r) }} else {{
  if kind == 1 {{ f64.from_bits(i64.or(exponent, i64.shl(i64.and(r, 7), 49))) }} else {{
  if kind == 2 {{ f64.from_bits(exponent +% (i64.and(r, 7) - 3)) }} else {{
  if kind == 3 {{
    let p = f64.from_i64(float.ten(i64.shr_u(r, 60)));
    let d = f64.from_i64(i64.shr_s(i64.shl(r, 8), 32 + i64.and(r, 31)));
    if i64.and(r, 32) == 0 {{ d /. p }} else {{ d *. p }}
  }} else {{
  if kind == 4 {{ f64.from_i64(i64.shr_s(r, i64.and(r, 63))) }} else {{
  if kind == 5 {{ f64.from_bits(i64.or(i64.and(r, -9223372036854775808), i64.shr_u(r, 12 + i64.and(r, 31)))) }} else {{
    f64.from_i64(i64.shr_s(r, 16)) /. 65536.0
  }} }} }} }} }} }}
}}
{items}
proc main() -> i64 {{
  loop (i: i64 = 0, state: i64 = {seed}, s: Str = "") -> i64 {{
    if i < {n} {{
      let r = mix(state);
      let t = std.push_newline(line(s, i, value(i64.rem(i, 7, refl(Bool, false)), r), mix(r)));
      if i64.and(i, 255) == 255 {{
        io.print_str(t);
        Str.drop(t);
        continue(i + 1, state +% -7046029254386353131, "")
      }} else {{
        continue(i + 1, state +% -7046029254386353131, t)
      }}
    }} else {{
      io.print_str(s);
      Str.drop(s);
      break(0)
    }}
  }}
}}
"#
    )
}

/// Checks the text of `x`: Rust's shortest digits, except that when the exact value is halfway
/// between the two closest of that length, the last digit is the even one (as in JavaScript
/// and Python), where Rust takes the larger.
fn check_shortest(text: &str, x: f64) {
    let want = shortest(x);
    if text != want {
        let digits =
            |s: &str| s.split('e').next().unwrap().chars().filter(char::is_ascii_digit).collect::<String>().trim_matches('0').to_string();
        let (got, exact) = (digits(text), digits(&format!("{x:.1100}")));
        assert_eq!(exact, format!("{got}5"), "{text}, not {want}");
        assert!(got.ends_with(['2', '4', '6', '8']) && text.len() == want.len(), "{text}, not {want}");
        assert_eq!(text.parse::<f64>().unwrap().to_bits(), x.to_bits(), "{text}");
    }
}

/// Rust's shortest digits, written as `float.push` writes them.
fn shortest(x: f64) -> String {
    if !x.is_finite() {
        return format!("{x:?}");
    }
    let t = format!("{x:?}");
    match t.split_once('e') {
        Some((m, e)) if !m.contains('.') => format!("{m}.0e{e}"),
        _ => t,
    }
}

fn bits(word: &str) -> f64 {
    f64::from_bits(word.parse::<i64>().unwrap_or_else(|_| panic!("bits: {word}")) as u64)
}

#[test]
fn the_shortest_text_reads_back() {
    let items = r#"
fn line(s: Str, i: i64, x: f64, r: i64) -> Str {
  let t = float.to_str(x);
  let back = match float.parse(t) { none => -1, some(y) => f64.to_bits(y) };
  let u = Str.concat(space(std.push_i64(s, f64.to_bits(x))), t);
  Str.drop(t);
  std.push_i64(space(u), back)
}
"#;
    let n = count(200_000);
    let out = run("shortest", &program(items, n, 1));
    assert_eq!(out.lines().count(), n);
    for l in out.lines() {
        let w: Vec<&str> = l.split(' ').collect();
        assert_eq!(w.len(), 3, "{l}");
        check_shortest(w[1], bits(w[0]));
        assert_eq!(w[0], w[2], "{l}");
    }
}

/// Every power of two and the values next to it, the first subnormal values, every power
/// of ten and the values next to it.
#[test]
fn the_shortest_text_of_edges() {
    let items = r#"
fn line(s: Str, i: i64, x: f64, r: i64) -> Str {
  let k = i - 20000;
  let p = neighbour(k);
  let bits = if i < 14336 { i64.shl(i64.shr_u(i, 3), 52) + (i64.and(i, 7) - 4) } else { if i < 20000 { i - 14336 } else { p } };
  let u = space(std.push_i64(s, bits));
  float.push(u, f64.from_bits(bits))
}
"#;
    let tens = r#"
// The bits of 10^(k / 8 - 330) and what is next to it.
fn neighbour(k: i64) -> i64 {
  let s = std.push_i64("1e", i64.shr_s(k, 3) - 330);
  let x = match float.parse(s) { none => float.nan(), some(x) => x };
  Str.drop(s);
  f64.to_bits(x) + (i64.and(k, 7) - 4)
}
"#;
    let n = 20000 + 8 * 640;
    let out = run("edges", &program(&format!("{tens}{items}"), n, 1));
    assert_eq!(out.lines().count(), n);
    for (i, l) in out.lines().enumerate() {
        let (b, text) = l.split_once(' ').unwrap();
        check_shortest(text, bits(b));
        if i >= 20000 {
            let k = i as i64 - 20000;
            let ten: f64 = format!("1e{}", (k >> 3) - 330).parse().unwrap();
            assert_eq!(b.parse::<i64>().unwrap(), ten.to_bits() as i64 + (k & 7) - 4, "10^{}", (k >> 3) - 330);
        }
    }
}

#[test]
fn fixed_decimals_are_the_exact_value_rounded() {
    // 0 to 24 decimals for most values, and up to 1100 for one in 64.
    let items = r#"
fn line(s: Str, i: i64, x: f64, r: i64) -> Str {
  let n = if i64.and(i, 63) == 5 { i64.and(r, 1023) + 77 } else { i64.rem(i64.and(r, 65535), 25, refl(Bool, false)) };
  // One in four is a tie at this number of decimals.
  let x = if i64.and(i, 3) == 1 { f64.from_i64(i64.shr_s(r, 34)) /. f64.from_i64(i64.shl(2, i64.and(n, 31))) } else { x };
  let t = space(std.push_i64(space(std.push_i64(s, f64.to_bits(x))), n));
  float.push_fixed(t, x, n)
}
"#;
    let n = count(150_000);
    let out = run("fixed", &program(items, n, 2));
    assert_eq!(out.lines().count(), n);
    let mut ties = 0;
    for l in out.lines() {
        let w: Vec<&str> = l.split(' ').collect();
        let (x, n): (f64, usize) = (bits(w[0]), w[1].parse().unwrap());
        assert_eq!(w[2], format!("{x:.n$}"), "{l}");
        let y = x.abs() * 10f64.powi(n.min(20) as i32);
        ties += usize::from(n < 20 && y < 1e15 && y.fract() == 0.5);
    }
    assert!(ties > n / 25, "{ties} ties");
}

/// Text that is close to the middle of two values: the exact digits of the middle, cut
/// anywhere, one more or less in the last digit, and with more digits after them.
#[test]
fn text_of_any_length_reads_as_the_nearest_value() {
    let items = r#"
fn digits(s: Str, n: i64, r: i64) -> Str decreases n {
  if 0 < n with more {
    digits(Str.push(s, 48 + i64.rem(i64.shr_u(r, 8), 10, refl(Bool, false)), auto, auto), n - 1, (r *% 6364136223846793005) +% 1442695040888963407)
  } else { s }
}

// `(2 c + 1) * 2^(q - 1)`, halfway between two values.
fn push_middle(s: Str, c: i64, q: i64, n: i64) -> Str {
  if 0 <= n with lo { float.push_exact(s, (2 * c) + 1, q - 1, n, lo) } else { s }
}

fn middle(s: Str, x: f64, r: i64) -> Str {
  match float.binary(f64.to_bits(f64.abs(x))) {
    mk(c, q) => {
      let c = if c < 9007199254740992 { c } else { 1 };
      let q = if q < 972 { q } else { 971 };
      let kind = i64.and(r, 7);
      // All decimals, or as many as give 17 to 48 digits when the value is small.
      let all = float.places(q - 1);
      let near = i64.shr_s((0 - (q + 52)) * 1233, 12) + 17 + i64.and(i64.shr_u(r, 8), 31);
      let n = if std.and(kind < 3, near < all) { near } else { all };
      let t = push_middle(s, c, q, std.max(n, 0));
      if kind == 4 { digits(if all == 0 { float.push_point(t) } else { t }, 1 + i64.and(i64.shr_u(r, 8), 63), r) } else {
      if kind == 5 {
        let u = float.push_zeros(if all == 0 { float.push_point(t) } else { t }, i64.and(i64.shr_u(r, 8), 1023));
        if i64.and(r, 65536) == 0 { digits(u, 1, r) } else { u }
      } else {
      if kind == 6 { std.push_i64(Str.push(t, 69, auto, auto), i64.rem(i64.shr_u(r, 16), 40, refl(Bool, false)) - 20) } else { t } } }
    },
  }
}

fn line(s: Str, i: i64, x: f64, r: i64) -> Str {
  let kind = i64.and(i, 3);
  let e = i64.rem(i64.shr_u(r, 32), 700, refl(Bool, false)) - 360;
  let a = if kind < 2 { middle("", x, r) } else {
    let t = float.push_point(digits("", 1 + i64.and(r, 15), r));
    let u = digits(t, i64.and(i64.shr_u(r, 4), 15 + (240 * (kind - 2))), mix(r));
    std.push_i64(Str.push(u, 101, auto, auto), if i64.and(r, 1048576) == 0 { e } else { i64.rem(e, 40, refl(Bool, false)) })
  };
  let got = match float.parse(a) { none => -1, some(y) => f64.to_bits(y) };
  let t = std.push_i64(space(Str.concat(s, a)), got);
  Str.drop(a);
  t
}
"#;
    let n = count(100_000);
    let out = run("parse", &program(items, n, 3));
    assert_eq!(out.lines().count(), n);
    let mut long = 0;
    for l in out.lines() {
        let (text, got) = l.split_once(' ').unwrap();
        let want: f64 = text.parse().unwrap_or_else(|_| panic!("{text}"));
        assert_eq!(got, (want.to_bits() as i64).to_string(), "{text}");
        long += usize::from(text.len() > 400);
    }
    assert!(long > n / 40, "{long} long texts");
}

/// Which text is a number, and values at the ends of the range.
#[test]
fn what_is_a_number() {
    let halfway = "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880";
    let least = format!("{:.1075}", f64::from_bits(1));
    // Half of the smallest value: every digit of it halved.
    let mut half = String::new();
    let mut rest = 0;
    for c in least.chars() {
        if let Some(d) = c.to_digit(10) {
            let v = rest * 10 + d;
            half.push(char::from_digit(v / 2, 10).unwrap());
            rest = v % 2;
        } else {
            half.push(c);
        }
    }
    assert_eq!(rest, 0);
    let zeros = "0".repeat(5000);
    let mut texts: Vec<String> = [
        "0",
        "-0",
        "+0",
        "0.0",
        "-0.0e5",
        "1",
        "12",
        ".5",
        "5.",
        "-.5",
        "+5.e1",
        "1e5",
        "1E+5",
        "1e-5",
        "00012.500",
        "1_000",
        "",
        "+",
        "-",
        ".",
        "-.",
        "e5",
        ".e5",
        "1e",
        "1e+",
        "1e-",
        "1.5.2",
        "1e5.0",
        "1e5e5",
        " 1",
        "1 ",
        "--1",
        "+-1",
        "0x10",
        "1,5",
        "inf",
        "-inf",
        "+inf",
        "Infinity",
        "-iNFINITY",
        "nan",
        "NaN",
        "-nan",
        "in",
        "infin",
        "infinit",
        "infinityy",
        "nane",
        "nan1",
        "\\x69\\x4e\\x66",
        "1e308",
        "1.7976931348623157e308",
        "1.7976931348623158e308",
        "1.7976931348623159e308",
        "1e309",
        "-1e309",
        "1e310",
        "123456789012345678e291",
        "123456789012345678e292",
        "5e-324",
        "2.4703282292062327e-324",
        "2.4703282292062328e-324",
        "2.5e-324",
        "2e-324",
        "1e-342",
        "999999999999999999e-342",
        "999999999999999999e-343",
        "1e-400",
        "2.2250738585072014e-308",
        "2.2250738585072011e-308",
        "2.2250738585072012e-308",
        "4.9406564584124654e-324",
        "9007199254740993",
        "9007199254740992.99999999999999999999",
        "9007199254740993.00000000000000000001",
        "9007199254740991.5",
        "9007199254740991.49999999999999999999999999999999999",
        "9223372036854775807",
        "9223372036854775808",
        "18446744073709551616",
        "18014398509481985",
        "0.500000000000000000000000",
        "0.50000000000000000000000001",
        "1.00000000000000011102230246251565404236316680908203125",
        "1.00000000000000011102230246251565404236316680908203124",
        "1.00000000000000011102230246251565404236316680908203126",
        "1e99999999999999999999",
        "1e-99999999999999999999",
        "0e99999999999999999999",
        "0.0e-99999999999999999999",
        "1e000000000000000000000000000000000000005",
        "7.4505805969238281e-9",
        "7.450580596923828125e-9",
        "298023223876953125e-25",
        "8.988465674311579539e307",
        "6.9294956446009195e15",
        "2.0416944148530884e-309",
        "8.41e21",
        "9.5367431640625e-7",
        "1.448997445238699",
        "0.000244140625",
        "3.518437208883201171875e13",
        "1.0e23",
        "8.5e22",
        "9.5e-322",
        "89255e-22",
        "1e23",
        "7e-10",
        "0.3",
        "2.98023223876953125E-8",
    ]
    .map(String::from)
    .to_vec();
    texts.push(halfway.into());
    texts.push(format!("{}{}", &halfway[..halfway.len() - 1], 1));
    texts.push(format!("{halfway}.{zeros}1"));
    texts.push(format!("{}7999", &halfway[..halfway.len() - 1]));
    texts.push(half.clone());
    texts.push(format!("{half}{zeros}1"));
    texts.push(half[..half.len() - 1].to_string());
    texts.push(format!("0.{zeros}1e5001"));
    texts.push(format!("0.{zeros}123456789012345678901234567890e5001"));
    texts.push(format!("1{zeros}e-5000"));
    texts.push(format!("123456789012345678901234567890{zeros}e-5000"));
    texts.push(format!("{zeros}1.5"));
    texts.push(format!("1.5{zeros}"));

    let mut src = String::from("import \"std/float.vow\";\nproc show(s: Str) -> Unit {\n  let r = float.parse(s);\n  Str.drop(s);\n  io.print_i64(match r { none => 7, some(x) => f64.to_bits(x) })\n}\n");
    for (i, chunk) in texts.chunks(40).enumerate() {
        src += &format!("proc part{i}() -> Unit {{\n");
        chunk.iter().for_each(|t| src += &format!("  show(\"{t}\");\n"));
        src += "  Unit.unit\n}\n";
    }
    src += "proc main() -> i64 {\n";
    (0..texts.chunks(40).len()).for_each(|i| src += &format!("  part{i}();\n"));
    src += r#"
  // A part of a text. (The kernel does not compute the length of a literal.)
  let s = "x-12.5e1y";
  if Str.len(s) == 9 with nine {
  let r = float.parse_part(s, 1, 6, auto, auto);
  io.print_i64(match r { none => 7, some(x) => f64.to_bits(x) });
  let r = float.parse_part(s, 1, 8, auto, auto);
  io.print_i64(match r { none => 7, some(x) => f64.to_bits(x) });
  let r = float.parse_part(s, 5, 2, auto, auto);
  io.print_i64(match r { none => 7, some(x) => f64.to_bits(x) });
  Str.drop(s);
  0
  } else { Str.drop(s); 1 }
}
"#;
    let out = run("numbers", &src);
    let mut lines = out.lines();
    for t in &texts {
        let t = t.replace("\\x69\\x4e\\x66", "iNf");
        let want = match t.parse::<f64>() {
            Ok(x) if x.is_nan() => 0x7ff8 << 48,
            Ok(x) => x.to_bits() as i64,
            Err(_) => 7,
        };
        let shown: String = t.chars().take(80).collect();
        assert_eq!(lines.next(), Some(want.to_string().as_str()), "{shown:?} ({} bytes)", t.len());
    }
    assert_eq!(lines.next(), Some((-12.5f64).to_bits().cast_signed().to_string().as_str()));
    assert_eq!(lines.next(), Some((-125.0f64).to_bits().cast_signed().to_string().as_str()));
    assert_eq!(lines.next(), Some("7"));
    assert_eq!(lines.next(), None);
}

/// The powers of five that the fast paths use, each compared with exact arithmetic.
#[test]
fn every_power_of_five_is_exact() {
    let items = r#"
fn line(s: Str, i: i64, x: f64, r: i64) -> Str {
  match float.power(i - 351) { mk(a, b) => std.push_i64(space(std.push_i64(s, a)), b) }
}
"#;
    let out = run("powers", &program(items, 702, 1));
    let read = |l: &str| {
        let (a, b) = l.split_once(' ').unwrap();
        (u128::from(a.parse::<i64>().unwrap() as u64) << 64) | u128::from(b.parse::<i64>().unwrap() as u64)
    };
    let got: Vec<u128> = out.lines().map(read).collect();
    // A number in base 2^32, lowest digit first, and the number of its bits.
    let times = |x: &[u32], m: u128| -> Vec<u32> {
        let mut r = vec![0u32; x.len() + 5];
        for (i, d) in x.iter().enumerate() {
            let mut carry = 0u128;
            for (j, word) in r[i..].iter_mut().enumerate() {
                let m = if j < 4 { (m >> (32 * j)) as u32 } else { 0 };
                let t = u128::from(*word) + u128::from(*d) * u128::from(m) + carry;
                *word = t as u32;
                carry = t >> 32;
            }
        }
        r
    };
    let length = |x: &[u32]| {
        let i = x.iter().rposition(|d| *d != 0).unwrap();
        32 * i + 32 - x[i].leading_zeros() as usize
    };
    let bit = |x: &[u32], i: usize| x.get(i / 32).is_some_and(|d| d >> (i % 32) & 1 == 1);
    let mut five = vec![1u32];
    for k in 0..=351usize {
        let n = length(&five);
        if k <= 350 {
            // The first 128 bits of 5^k.
            let want = (0..128).fold(0u128, |v, i| v << 1 | u128::from(n > i && bit(&five, n - 1 - i)));
            assert_eq!(got[351 + k], want, "5^{k}");
        }
        if k > 0 {
            // g is the largest with g * 5^k < 2^s, where s puts it in 2^127 .. 2^128.
            let g = got[351 - k];
            assert!(g >> 127 == 1, "5^-{k}");
            let (low, high) = (
                times(&five, g),
                times(&five, g)
                    .iter()
                    .zip(five.iter().chain(std::iter::repeat(&0)))
                    .fold((Vec::new(), 0u64), |(mut v, c), (a, b)| {
                        let t = u64::from(*a) + u64::from(*b) + c;
                        v.push(t as u32);
                        (v, t >> 32)
                    })
                    .0,
            );
            let s = length(&low);
            let pure = (0..s).all(|i| bit(&low, i) == (i == s - 1));
            assert!(!pure && length(&high) == s + 1, "5^-{k}");
        }
        five = times(&five, 5);
        five.truncate(length(&five).div_ceil(32));
    }
}
