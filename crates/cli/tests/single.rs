//! `f32` (docs/FLOATS.md): against the type of Rust with this name, natively, without the optimiser and in Node; its places in types,
//! tables, functions and derived formats; C; what is refused; and claims that are false.

mod common;
use common::*;

/// The random numbers of `next` in [`PAIRS`].
struct Mix(u64);

impl Mix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// 32 bits: any, a small number of the subnormal ones, one next to a power of two, or one near 1.
    fn float(&mut self) -> f32 {
        let (r, kind) = (self.next(), self.next());
        let (bits, two) = (r as u32, (r >> 40) as u32 & 3);
        f32::from_bits(match kind % 6 {
            0 => bits,
            1 => bits & 0x807f_ffff,
            2 => bits & 0xff80_0000 | two,
            3 => bits & 0xff80_0000 | 0x7f_fffc | two,
            4 => bits & 0x81ff_ffff | 0x3e00_0000,
            _ => bits & 0x80ff_f000 | 0x4b00_0000,
        })
    }
}

const PAIRS: &str = r#"
import "std/f32.vow";

fn next(at: i64) -> i64 {
  let z = i64.xor(at, i64.shr_u(at, 30)) *% -4658895280553007687;
  let z = i64.xor(z, i64.shr_u(z, 27)) *% -7723592293110705685;
  i64.xor(z, i64.shr_u(z, 31))
}
const STEP: i64 = -7046029254386353131;
fn rem6(k: i64) -> i64 { i64.rem(i64.rem(i64.shr_u(k, 1), 3) * 2 + i64.and(k, 1), 6) }
fn made(r: i64, k: i64) -> f32 {
  let two = i64.and(i64.shr_u(r, 40), 3);
  f32.from_bits(match rem6(k) {
    0 => r,
    1 => i64.and(r, 2155872255),
    2 => i64.or(i64.and(r, 4286578688), two),
    3 => i64.or(i64.or(i64.and(r, 4286578688), 8388604), two),
    4 => i64.or(i64.and(r, 2181038079), 1040187392),
    _ => i64.or(i64.and(r, 2164256768), 1258291200),
  })
}
fn bits(x: f32) -> i64 { f32.to_bits(x) }
proc main() {
  for i in 0..COUNT with at: i64 = SEED {
    let x = made(next(at +% STEP), next(at +% STEP *% 2));
    let y = made(next(at +% STEP *% 3), next(at +% STEP *% 4));
    let r = next(at +% STEP *% 5);
    let n = i64.shr_s(r, i64.and(next(at +% STEP *% 6), 63));
    print_line($"{bits(x)} {bits(x +. y)} {bits(x -. y)} {bits(x *. y)} {bits(x /. y)} {bits(f32.sqrt(x))} {bits(f32.neg(x))} {bits(f32.abs(x))}");
    print_line($"{bits(f32.floor(x))} {bits(f32.ceil(x))} {bits(f32.trunc(x))} {bits(f32.round(x))} {bits(f32.from_i64(n))} {f32.to_i64(x)} {bits(f32.of(f64.from_bits(r)))}");
    print_line($"{x <. y} {x <=. y} {x ==. y} {x !=. y} {x >. y} {x >=. y} {f32.is_nan(x)} {f32.is_finite(x)} {f32.is_negative(x)}");
    let s = $"{x}";
    let back = match f32.parse(s) { some(z) => bits(z), none => -1 };
    print_line($"{s} {back == bits(x)}");
    Str.drop(s);
    let short = f32.short(x);
    if !(bits(f32.of(short)) == bits(x)) { print_line("not the same"); }
    at +% STEP *% 6
  };
}
"#;

/// The bits, with one NaN for all.
fn bits(x: f32) -> u32 {
    let b = std::hint::black_box(x).to_bits();
    if b & 0x7fff_ffff > 0x7f80_0000 {
        0x7fc0_0000
    } else {
        b
    }
}

/// The digits of a number that are not zeros at an end.
fn digits(text: &str) -> usize {
    let mantissa = text.split('e').next().expect("a part").replace(['-', '.'], "");
    mantissa.trim_matches('0').len()
}

#[test]
fn like_that_of_rust() {
    const COUNT: usize = 4000;
    for seed in [3i64, 20_261_229] {
        let out = everywhere("single-pairs", &PAIRS.replace("SEED", &seed.to_string()).replace("COUNT", &COUNT.to_string()));
        let mut mix = Mix(seed as u64);
        let mut lines = out.stdout.lines();
        for i in 0..COUNT {
            let (x, y, r) = (mix.float(), mix.float(), mix.next());
            let n = r as i64 >> (mix.next() & 63);
            let results = [x, x + y, x - y, x * y, x / y, x.sqrt(), -x, x.abs()].map(|z| bits(z).to_string()).join(" ");
            assert_eq!(lines.next(), Some(&*results), "{i}: {x:?} {y:?}");
            let whole = [x.floor(), x.ceil(), x.trunc(), x.round_ties_even(), n as f32].map(|z| bits(z).to_string()).join(" ");
            let of = bits(f64::from_bits(r) as f32);
            assert_eq!(lines.next(), Some(&*format!("{whole} {} {of}", x as i64)), "{i}: {x:?} {n}");
            #[allow(clippy::float_cmp)]
            let compared = [x < y, x <= y, x == y, x != y, x > y, x >= y].map(|b| b.to_string()).join(" ");
            let negative = x.is_sign_negative() && !x.is_nan();
            assert_eq!(lines.next(), Some(&*format!("{compared} {} {} {negative}", x.is_nan(), x.is_finite())), "{i}: {x:?} {y:?}");
            // The shortest text: Rust reads the same number from it, and its own has as many digits. Which one of two that are
            // equally near is not said.
            let (text, back) = lines.next().and_then(|l| l.split_once(' ')).expect("a text");
            assert_eq!(back, "true", "{i}: {text}");
            assert_eq!(bits(text.parse().expect("a number")), bits(x), "{i}: {text}");
            assert_eq!(digits(text), digits(&format!("{x:e}")), "{i}: {text} {x:e}");
        }
        assert_eq!(lines.next(), None);
    }
}

/// Texts of any length, most of them next to the middle between two `f32`, where a number that was rounded to an `f64` first says too
/// little.
#[test]
fn texts_are_rounded_once() {
    let mut mix = Mix(7);
    let mut texts: Vec<String> = [
        "0",
        "-0",
        "0.0",
        "1",
        "-1.5",
        "+2",
        "16777217",
        "16777219",
        "1e999",
        "-1e999",
        "1e-999",
        "inf",
        "-inf",
        "NaN",
        "nan",
        "1e38",
        "3.4028235e38",
        "3.4028235677973366e38",
        "3.4028235677973365e38",
        "340282356779733661637539395458142568447",
        "340282356779733661637539395458142568448",
        "-340282356779733661637539395458142568448.0001",
        "1e-45",
        "7.006492321624085e-46",
        "7.006492321624086e-46",
        "7.0064923216240853546186479164495806564013097093825788587853e-46",
        "7.0064923216240853546186479164495806564013097093825788587854e-46",
        "2.1019476964872256e-45",
        "1.1754943508222875e-38",
        "",
        ".",
        "e5",
        "1e",
        "1x",
        "--1",
        "1.",
        ".5",
        "00000000000000000000000000000000001",
        "0x10",
        "1e+5",
        "1E5",
    ]
    .map(String::from)
    .to_vec();
    let mut twice = 0;
    for _ in 0..1500 {
        let x = loop {
            let x = mix.float();
            if x.is_finite() && x.abs() < f32::MAX {
                break x;
            }
        };
        let next = f32::from_bits(x.to_bits() + 1);
        let middle = (f64::from(x) + f64::from(next)) / 2.0;
        // All its digits, up to 770, and what is a little larger or smaller.
        let exact = format!("{middle:.*}", if middle.abs() < 1e-30 { 160 } else { 60 });
        let text = match mix.next() % 6 {
            0 => exact,
            1 => format!("{exact}1"),
            2 => format!("{exact}000000000000000000000000000000000000000000000000001"),
            3 => {
                let short = format!("{middle:e}");
                short.replacen('e', "00000000000000000000001e", 1)
            }
            4 => {
                // The digits of `middle` cut off: a number below it.
                let (m, e) = format!("{middle:.60e}").split_once('e').map(|(m, e)| (m.to_string(), e.to_string())).expect("an e");
                let m = m.trim_end_matches('0').to_string();
                format!("{}e{e}", m[..m.len() - 1].trim_end_matches('.'))
            }
            _ => format!("{x:e}"),
        };
        let right: f32 = text.parse().expect("a number");
        let double: f64 = text.parse().expect("a number");
        twice += usize::from(bits(double as f32) != bits(right));
        texts.push(text);
    }
    assert!(twice > 100, "{twice} would be wrong when rounded twice");
    let program = r#"
import "std/f32.vow";
proc main() {
  let s = "TEXTS";
  loop (i: i64 = 0, from: i64 = 0) -> Unit where 0 <= from, from <= i {
    if i < Str.len(s) {
      if s[i] == '|' {
        match f32.parse_part(s, from, i) { some(x) => print_line(f32.to_bits(x)), none => print_line("none") }
        continue(i + 1, i + 1)
      } else {
        continue(i + 1, from)
      }
    } else {
      break(Unit.unit)
    }
  };
  Str.drop(s);
}
"#;
    let out = everywhere("single-texts", &program.replace("TEXTS", &format!("{}|", texts.join("|"))));
    let got: Vec<&str> = out.stdout.lines().collect();
    assert_eq!(got.len(), texts.len());
    for (text, got) in texts.iter().zip(got) {
        // What is a number is what `float.parse` reads.
        let want = match text.as_str() {
            "" | "." | "e5" | "1e" | "1x" | "--1" | "0x10" => "none".to_string(),
            t => bits(t.parse().expect("a number")).to_string(),
        };
        assert_eq!(got, want, "{text}");
    }
}

/// Literals on both sides, refinements, constants and tables, vectors, arrays, choices, recursion, a stored function, a channel and a loop.
#[test]
fn places() {
    let out = everywhere("single-places", PLACES);
    let lines = [
        "1.01 0.10000000149011612 0.1 true true false true",
        "0.75 0.6 1.5 -0.5 -0.0",
        "0.1 -0.1 0.25 16777216.0 2",
        "[p(0.5, 0.1), p(1.0, -2.5)] 0.05",
        "3.5 0.3 7.0",
        "1.5",
        "0.84147096 3.1415927",
        "0.1 0.2 2.0 inf NaN -1 0 1",
        "16777216.0 9.223372e18 9223372036854775807 -9223372036854775808 0",
    ];
    assert_eq!(out.stdout.lines().collect::<Vec<_>>(), lines);
}

const PLACES: &str = r#"import "std/f32.vow";
import "std/math.vow";
import "std/u8.vow";
import "std/vec.vow";

type P { p(x: f32, y: f32) } derive (eq, show)
type Part = f32 where 0.0 <=. self && self <=. 1.0
type Shape { dot, circle(r: f32), box(w: f32, h: f32, name: u8) }
type List : Own { nil, cons(head: f32, tail: List) }
const LIMIT: f32 = 0.1;
const LEAST: f32 = -0.1;
const TABLE: vec.Table(P, _) = [P.p(0.25, -1.0), P.p(16777217.0, 0.1)];

fn size(s: Shape) -> f32 { match s { dot => 0.0, circle(r) => r *. r *. 3.0, box(w, h, _) => w *. h } }
fn sum(l: List) -> f32 { match l { nil => 0.0, cons(x, l) => x +. sum(l) } }
fn halved(x: f32) -> f32 where 0.0 <. x { x /. 2.0 }
fn half(x: f32) -> f32 { if 0.0 <. x { halved(x) } else { x } }
fn part(x: f32, d: Part) -> Part { if 0.0 <=. x && x <=. 1.0 { x } else { d } }
fn whole(p: Part) -> f32 { p }
proc all(ref v: vec.Vec(P), f: (p: P) -> f32) -> f32 { for i in 0..vec.len(v) with s: f32 = 0.0 { s +. f(v[i]) } }
fn applied(f: (x: f32) -> f32, x: f32) -> f32 { f(x) }

proc main() {
  let a: f32 = 0.1;
  let pick = if a <. 0.2 { a } else { 2.0 };
  print_line($"{a *. a +. 1.0} {f32.to_f64(a)} {pick} {a <. 0.2} {0.2 >. a} {0.2 <=. a} {1.0 !=. a}");
  let d: f32 = 0.6;
  let d = if 0.0 <=. d && d <=. 1.0 { whole(part(3.0, d)) } else { 7.0 };
  let e = if 0.0 <=. d && d <=. 1.0 { whole(part(0.75, d)) } else { 7.0 };
  print_line($"{e} {d} {half(3.0)} {half(1.0) -. 1.0} {f32.neg(0.0)}");
  print_line($"{LIMIT} {LEAST} {TABLE[0].x} {TABLE[1].x} {vec.len(TABLE)}");
  let v = vec.push(vec.push(vec.new(P), P.p(0.5, a)), P.p(1.0, -2.5));
  let v = vec.set(v, 0, v[0] with { x = 0.5 });
  let sums = all(v, fn(p) => p.x *. TABLE[1].y);
  print_line($"[{v[0]}, {v[1]}] {sums /. 3.0}");
  vec.drop(v);
  let b = Array.new(3, a);
  let b = Array.set(b, 1, 3.5);
  let shapes = size(Shape.box(2.0, 3.0, 9)) +. size(Shape.dot) +. 1.0;
  print_line($"{b[1]} {sum(List.cons(0.1, List.cons(0.2, List.nil)))} {shapes}");
  Array.drop(b);
  print_line(applied(fn(x) => 3.0 *. x, 0.5));
  print_line($"{f32.of(math.sin(1.0))} {f32.of(math.pi())}");
  let sorted = $"{f32.cmp(1.0, 2.0)} {f32.cmp(f32.nan(), f32.nan())} {f32.cmp(f32.nan(), 1.0)}";
  print_line($"{f32.min(a, 0.2)} {f32.max(a, 0.2)} {f32.round(2.5)} {f32.inf()} {f32.nan()} {sorted}");
  Str.drop(sorted);
  let much = f32.from_i64(9223372036854775807);
  print_line($"{f32.from_i64(16777217)} {much} {f32.to_i64(much)} {f32.to_i64(f32.neg(f32.inf()))} {f32.to_i64(f32.nan())}");
}
"#;

/// From one thread to another, natively: `run_wasm.mjs` starts none.
#[test]
fn in_a_channel() {
    let text = r#"import "std/chan.vow";
import "std/f32.vow";
proc sent(c: chan.Sender(f32), x: f32) { chan.put(c, x); chan.put(c, x +. 1.0); chan.put(c, 0.1); chan.close(c); }
proc next(ref c: chan.Receiver(f32)) -> f32 { match chan.recv(c) { got(x) => x, closed => -1.0 } }
proc main() {
  let ends(to, from) = chan.new(f32, 2);
  spawn sent(to, 1.5);
  let one = next(from);
  let two = next(from);
  let three = next(from);
  print_line($"{one} {two} {three} {next(from)}");
  chan.drop(from);
}
"#;
    let dir = TempDir::new("single-channel");
    let main = dir.path("main.vow");
    std::fs::write(&main, text).expect("write");
    for more in [&[][..], &["--no-opt"]] {
        let out = vow(&[&["run", s(&main)], more].concat());
        assert_eq!((out.stdout.as_str(), out.status), ("1.5 2.5 0.1 -1.0\n", Some(0)), "{}", out.stderr);
    }
}

/// `derive` with every word that takes numbers, and rows of a database, a command line and an HTTP API.
#[test]
fn derived() {
    let out = everywhere("single-derived", DERIVED);
    let lines = [
        "dot(0.1, [0.5, 10000000000.0], some(-0.0)) true false -1 true",
        r#"{"x":0.1,"all":[0.5,10000000000.0],"maybe":-0.0}"#,
        r#"{"type":"object","properties":{"p":{"type":"number","description":"It holds: 0.0 <=. self."}},"required":["p"]}"#,
        "dot(16777216.0, [0.1], none)",
        ".x: a number is expected",
        "part(0.25)",
        ".p: this does not hold: 0.0 <=. self",
        "star(1.5, 2.5) 2",
        "args(0.1, 2.5, none)",
        "args(1.0, 2.0, some(0.3))",
        "--rate: \"x\" is not a number",
        "0.3",
        // As for an `f64`: a NaN is the key that it is, also with other bits, and 0.0 and -0.0 are one.
        "true 0 true, true 0 true, false -1",
    ];
    assert_eq!(out.stdout.lines().collect::<Vec<_>>(), lines);
}

const DERIVED: &str = r#"import "std/cli.vow";
import "std/f32.vow";
import "std/hash.vow";
import "std/json.vow";
import "std/option.vow";
import "std/soa.vow";
import "std/text.vow";
import "std/vec.vow";

type Dot : Own { dot(x: f32, all: vec.Vec(f32), maybe: option.Option(f32)) } derive (eq, cmp, hash, show, json, schema, free, clone)
type Key { key(x: f32) } derive (eq, cmp, hash)
type Share = f32 where 0.0 <=. self derive (json, schema, show)
type Part { part(p: Share) } derive (json, schema, show)
type Star { star(x: f32, y: f32) } derive (soa, show)
type Args : Own { args(rate: f32 @default(f32.of(0.1)), size: f32, maybe: option.Option(f32)) } derive (cli, free, show)

proc told(ref line: Str) {
  match Args.parse(text.split(line, " ")) {
    ok(o) => { print_line(o); Args.free(o); },
    help(s) => { Str.drop(s); },
    error(s) => { print_line(s); Str.drop(s); },
  }
}
proc back(ref s: Str) {
  match json.read(s, Dot.from_json) { ok(d) => { print_line(d); Dot.free(d); }, error(w) => { print_line(w); Str.drop(w); } }
}
proc part(ref s: Str) {
  match json.read(s, Part.from_json) { ok(d) => print_line(d), error(w) => { print_line(w); Str.drop(w); } }
}
proc main() {
  let d = Dot.dot(0.1, vec.push(vec.push(vec.new(f32), 0.5), 1.0e10), option.Option.some(f32, -0.0));
  let e = Dot.dot(0.2, vec.new(f32), option.Option.none());
  let f = Dot.clone(d);
  print_line($"{d} {Dot.eq(d, f)} {Dot.eq(d, e)} {Dot.cmp(d, e)} {Dot.hash(d) == Dot.hash(f)}");
  let s = json.write(d, Dot.to_json); print_line(s); Str.drop(s);
  Dot.free(d); Dot.free(e); Dot.free(f);
  let v = Part.schema(); let s = json.to_str(v); print_line(s); Str.drop(s);
  back("{\"x\": 16777217, \"all\": [0.1]}");
  back("{\"x\": \"1\", \"all\": []}");
  part("{\"p\": 0.25}");
  part("{\"p\": -0.25}");
  let v = Star.Soa.push(Star.Soa.new(), Star.star(1.5, 2.5));
  if 0 < Star.Soa.len(v) { print_line($"{Star.Soa.get(v, 0)} {1 + vec.len(v.x)}"); }
  Star.Soa.free(v);
  told("2.5");
  told("--rate 1 2 --maybe 0.3");
  told("--rate x 2");
  let a: f32 = 0.1;
  print_line(a +. 0.2);
  let n = Key.key(f32.nan());
  let m = Key.key(f32.neg(f32.nan()));
  let o = Key.key(0.0);
  let z = Key.key(-0.0);
  print_line(
    $"{Key.eq(n, m)} {Key.cmp(n, m)} {Key.hash(n) == Key.hash(m)}, {Key.eq(o, z)} {Key.cmp(o, z)} {Key.hash(o) == Key.hash(z)}, {Key.eq(o, n)} {Key.cmp(o, n)}"
  );
}
"#;

fn check(name: &str, line: &str) -> Out {
    let dir = TempDir::new(name);
    let main = dir.path("main.vow");
    let text = format!("import \"std/f32.vow\";\nimport \"std/vec.vow\";\n{line}\nproc main() {{ print_line(1); }}\n");
    std::fs::write(&main, text).expect("write");
    vow(&["check", s(&main)])
}

/// An `f64` is no `f32` without `f32.of`, and nobody makes one of a number that is none.
#[test]
fn what_is_proved_and_what_is_not() {
    for line in [
        "fn f(x: f32) -> Eq(f64, F32s.round(f32.to_f64(x)), f32.to_f64(x)) { std.sym(std.sym(x.rounded)) }",
        "fn f(x: f64, ghost r: Eq(f64, F32s.round(x), x)) -> f32 { f32.exact(x, r) }",
        "fn f(x: f64) -> Eq(f64, f32.to_f64(f32.of(x)), F32s.round(x)) { refl(f64, F32s.round(x)) }",
        "fn f() -> Eq(f32, 0.5, f32.of(0.5)) { refl(f32, 0.5) }",
        "fn f(a: f32, b: f32) -> Eq(f32, a +. b, f32.add(a, b)) { refl(f32, a +. b) }",
        "fn f(x: f32) -> i64 where 0.5 <. x, x !=. 2.0, x *. 2.0 >. 1.0 { 1 }\nfn g(x: f32) -> i64 { if 0.5 <. x && x !=. 2.0 && x *. 2.0 >. 1.0 { f(x) } else { 0 } }",
        "fn f(c: Bool, x: f32) -> f32 { (if c { 0.5 } else { x }) +. x }",
        "fn f(c: Bool, x: f32) -> i64 where (if c { 0.5 } else { x }) <. x { 1 }",
        "fn f(x: f64, y: f32) -> f64 { x +. f32.to_f64(y) *. 0.5 }",
        // Both are the same function in the core term.
        "fn f(x: f32) -> i64 where f32.lt(x, 0.5) { 1 }\nfn g(x: f32) -> i64 { if x <. 0.5 { f(x) } else { 0 } }",
    ] {
        let out = check("single-good", line);
        assert_eq!(out.status, Some(0), "{line}\n{}", out.stderr);
        assert!(out.stdout.contains("axioms used: none"), "{}", out.stdout);
    }
    for (line, says) in [
        // The two types do not mix.
        ("fn f(x: f64) -> f32 { x }", "E2002"),
        ("fn f(x: f32) -> f64 { x }", "E2002"),
        ("fn f(x: f32, y: f64) -> f32 { x +. y }", "E2002"),
        ("fn f(x: f32, y: f64) -> f64 { y *. x }", "E2002"),
        ("fn f(x: f32, y: f64) -> Bool { y <. x }", "E2002"),
        ("fn f(x: f32) -> f32 { x + x }", "E"),
        ("fn f(x: f32) -> f32 { f64.add(x, 0.5) }", "E2002"),
        ("fn f(x: f32) -> i64 where f64.lt(x, 0.5) { 1 }", "E2002"),
        ("fn f(x: f32) -> f32 { x +. 1 }", "E2002"),
        ("fn f(x: f32) -> Bool { x == x }", "==."),
        ("fn f(x: f32) -> i64 { match x { 0.5 => 1, _ => 2 } }", "E"),
        ("fn f(ref v: vec.Vec(f32)) -> f64 where 0 < vec.len(v) { v[0] }", "E2002"),
        ("fn f(v: vec.Vec(f64)) -> vec.Vec(f32) { v }", "E2002"),
        ("fn f(v: Array(f32, 4)) -> F32s(4) { v }", "E2002"),
        // The constructor needs the proof, and the proof has to be about this number.
        ("fn f(x: f64) -> f32 { f32.exact(x) }", "E"),
        ("fn f(x: f64) -> f32 { f32.exact(x, refl(f64, x)) }", "E2002"),
        ("fn f(x: f64) -> f32 { f32.exact(x, F32s.round_twice(x)) }", "E2002"),
        ("fn f() -> f32 { f32.exact(0.1, refl(f64, 0.1)) }", "E2002"),
        ("fn f(x: f64) -> f32 { f32.exact(x, auto) }", "E"),
        // Not true: 0.1 is no `f32`, and sums are rounded.
        ("fn f(x: f64) -> Eq(f64, f32.to_f64(f32.of(x)), x) { refl(f64, x) }", "E2002"),
        ("fn f() -> Eq(Bool, f32.to_f64(0.1) ==. 0.1, true) { auto }", "E"),
        ("fn f(a: f32, b: f32) -> Eq(f64, f32.to_f64(a +. b), f32.to_f64(a) +. f32.to_f64(b)) { refl(f64, f32.to_f64(a +. b)) }", "E2002"),
        ("fn f(a: f32) -> Eq(Bool, a ==. a, true) { auto }", "E"),
        ("type S = f32 where 0.0 <=. self\nfn f() -> S { -1.0 }", "error[E1104]: `f32.of(-1.0)` is not known to be a `S`\n"),
        (
            "type S = f32 where 0.0 <=. self\nfn f(x: f32) -> S { x +. 1.0 }",
            "`f32.of(x.value +. F32s.round(1.0))` is not known to be a `S`\n",
        ),
    ] {
        let out = check("single-bad", line);
        assert_eq!(out.status, Some(1), "{line}\n{}", out.stdout);
        assert!(out.stderr.contains(says), "{line}\n{}", out.stderr);
        assert!(!out.stderr.contains("internal"), "{line}\n{}", out.stderr);
    }
}

/// A row of SQLite, natively: it needs files.
#[test]
fn rows() {
    let text = r#"import "std/f32.vow";
import "std/option.vow";
import "std/row.vow";
import "std/sql.vow";
import "std/sqlite.vow";

type Dot : Own { dot(id: i64, x: f32, y: option.Option(f32)) } derive (free, row, show)

proc work(ref c: sql.Conn) -> sql.Done {
  let columns = Dot.columns();
  let q = $"create table dots({columns})";
  Str.drop(columns);
  sql.script(c, q)?;
  Str.drop(q);
  sql.insert(c, "dots", Dot.columns(), Dot.to_row(Dot.dot(1, 0.1, option.Option.none())))?;
  sql.script(c, "insert into dots values (2, 0.1, 16777217)")?;
  let all = sql.all(c, "select * from dots order by id", sql.none(), Dot.columns(), Dot.of_row, Dot.free)?;
  for i in 0..vec.len(all) { print_line(all[i]) };
  vec.free_all(all, Dot.free);
  sql.Done.ok
}

proc main() {
  let c = sqlite.memory();
  let r = work(c);
  sql.close(c);
  match r { ok => print_line("ok"), error(e) => { let s = sql.message(e); print_line(s); Str.drop(s); } }
}
"#;
    let dir = TempDir::new("single-rows");
    let main = dir.path("main.vow");
    std::fs::write(&main, text).expect("write");
    let out = vow(&["run", s(&main)]);
    assert_eq!((out.stdout.as_str(), out.status), ("dot(1, 0.1, none)\ndot(2, 0.1, some(16777216.0))\nok\n", Some(0)), "{}", out.stderr);
}

/// `vow test` makes values of the type, and smaller ones.
#[test]
fn tests_with_parameters() {
    let text = "import \"std/f32.vow\";\nimport \"std/gen.vow\";\n\
                type P { p(x: f32) } derive (gen, show)\n\
                proc test.fine(p: P, y: f32) -> Bool { f32.to_bits(p.x +. y) == f32.to_bits(y +. p.x) }\n\
                proc test.small(p: P) -> Bool { p.x <. 10.0 }\nproc main() { }\n";
    let dir = TempDir::new("single-tests");
    let main = dir.path("main.vow");
    std::fs::write(&main, text).expect("write");
    let out = vow(&["test", s(&main)]);
    for part in ["test.fine (200 cases)", "p = p(", "1 passed, 1 failed"] {
        assert!(out.stdout.contains(part), "{part}\n{}{}", out.stdout, out.stderr);
    }
}
