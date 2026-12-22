//! Bit operations (LANGUAGE.md 5.3), byte buffers and packed `Bool` arrays (9.10) at run
//! time: every program runs in the interpreter (with leak checks), under Node and natively,
//! with identical results, which are those of the same steps in Rust.

mod common;

use common::*;
use std::fmt::Write;
use vow_backend::Exit;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        (self.next() >> 8) % n
    }
}

#[test]
fn bit_operations_on_edge_and_random_values() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut pairs = Vec::new();
    let edge = [0, 1, -1, 63, 64, 65, -64, 1 << 32, i64::MAX, i64::MIN];
    for a in edge {
        for b in edge {
            pairs.push((a, b));
        }
    }
    for _ in 0..60 {
        pairs.push((rng.next() as i64, rng.next() as i64));
    }
    // The operands reach `all` as parameters, so nothing is computed at compile time; `lits`
    // has a literal on one side.
    let mut src = String::from(
        r#"
proc all(a: i64, b: i64) -> Unit {
  io.print_i64(i64.and(a, b));
  io.print_i64(i64.or(a, b));
  io.print_i64(i64.xor(a, b));
  io.print_i64(i64.shl(a, b));
  io.print_i64(i64.shr_u(a, b));
  io.print_i64(i64.shr_s(a, b))
}
proc lits(a: i64) -> Unit {
  io.print_i64(i64.and(a, 255));
  io.print_i64(i64.or(-256, a));
  io.print_i64(i64.xor(a, -1));
  io.print_i64(i64.shl(a, 67));
  io.print_i64(i64.shr_u(a, 60));
  io.print_i64(i64.shr_s(a, -1));
  io.print_i64(i64.shr_u(-1, a))
}
proc main() -> i64 {
"#,
    );
    let mut want = String::new();
    for (a, b) in pairs {
        let c = (b & 63) as u32;
        writeln!(src, "  all({a}, {b});\n  lits({a});").unwrap();
        for v in [a & b, a | b, a ^ b, a << c, ((a as u64) >> c) as i64, a >> c] {
            writeln!(want, "{v}").unwrap();
        }
        for v in [a & 255, a | -256, !a, a << 3, ((a as u64) >> 60) as i64, a >> 63, (u64::MAX >> (a & 63)) as i64] {
            writeln!(want, "{v}").unwrap();
        }
    }
    src.push_str("  0\n}\n");
    assert_eq!(run_all(&src), (want, 0));
}

/// A buffer or a packed array of each length from 0 to 40, made in memory that earlier
/// blocks have filled with other values: every element is the fill value, writing the last
/// one changes nothing else, and the blocks around it keep their contents.
#[test]
fn every_small_length_in_memory_used_before() {
    let src = r#"
proc dirt(n: i64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Unit {
  let a = Bytes.new(n, 171, nonneg, auto, auto);
  let b = Bytes.new(n, 205, nonneg, auto, auto);
  Bytes.drop(n, a);
  Bytes.drop(n, b)
}

proc sum(n: i64, ref b: Bytes(n)) -> i64 {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), acc: i64 = 0) -> i64 {
    if i < n with h { continue(i + 1, auto, acc + (Bytes.get(n, b, i, lo, h) * (i + 1))) } else { break(acc) }
  }
}

proc count(n: i64, ref a: Array(Bool, n)) -> i64 {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), acc: i64 = 0) -> i64 {
    if i < n with h {
      if Array.get(Bool, n, a, i, lo, h) { continue(i + 1, auto, acc + (i + 1)) } else { continue(i + 1, auto, acc) }
    } else {
      break(acc)
    }
  }
}

proc bytes(n: i64, fill: i64, ghost nonneg: Eq(Bool, 0 <= n, true), ghost lo: Eq(Bool, 0 <= fill, true), ghost hi: Eq(Bool, fill < 256, true)) -> Unit {
  let before = Bytes.new(n, 1, nonneg, auto, auto);
  let b = Bytes.new(n, fill, nonneg, lo, hi);
  let after = Bytes.new(n, 2, nonneg, auto, auto);
  io.print_i64(sum(n, b));
  let b = if 0 < n with some { Bytes.set(n, b, n - 1, 255 - fill, auto, auto, auto, auto) } else { b };
  io.print_i64(sum(n, b) + Bytes.len(n, b));
  io.print_i64(sum(n, before) + (1000 * sum(n, after)));
  Bytes.drop(n, before);
  Bytes.drop(n, b);
  Bytes.drop(n, after)
}

proc bools(n: i64, fill: Bool, ghost nonneg: Eq(Bool, 0 <= n, true)) -> Unit {
  let before = Array.new(Bool, n, false, nonneg);
  let a = Array.new(Bool, n, fill, nonneg);
  let after = Array.new(Bool, n, true, nonneg);
  io.print_i64(count(n, a));
  let a = if 0 < n with some { Array.set(Bool, n, a, n - 1, std.not(fill), auto, auto) } else { a };
  io.print_i64(count(n, a) + Array.len(Bool, n, a));
  io.print_i64(count(n, before) + (1000 * count(n, after)));
  Array.drop(Bool, n, before);
  Array.drop(Bool, n, a);
  Array.drop(Bool, n, after)
}

proc main() -> i64 {
  loop (n: i64 = 0, ghost lo: Eq(Bool, 0 <= n, true) = refl(Bool, true)) -> i64 {
    if n <= 40 with h {
      dirt(n + 24, auto);
      bytes(n, 0, lo, auto, auto);
      dirt(n + 24, auto);
      bytes(n, 130, lo, auto, auto);
      dirt(n + 24, auto);
      bools(n, false, lo);
      dirt(n + 24, auto);
      bools(n, true, lo);
      continue(n + 1, auto)
    } else {
      break(0)
    }
  }
}
"#;
    let mut want = String::new();
    for n in 0..=40i64 {
        let tri = n * (n + 1) / 2;
        for (fill, last, guard) in [(0, 255, tri + 2000 * tri), (130, 125, tri + 2000 * tri), (0, 1, 1000 * tri), (1, 0, 1000 * tri)] {
            writeln!(want, "{}\n{}\n{guard}", fill * tri, fill * (tri - n) + last * n + n).unwrap();
        }
    }
    assert_eq!(run_all(src), (want, 0));
}

/// A string from a buffer and back: the bytes stay, and both can go on being used, also to
/// grow the string.
#[test]
fn buffers_and_strings_become_each_other() {
    let src = r#"
proc put(n: i64, b: Bytes(n), i: i64, v: i64) -> Bytes(n) {
  if 0 <= i with lo { if i < n with hi { if 0 <= v with vlo { if v < 256 with vhi {
    Bytes.set(n, b, i, v, lo, hi, vlo, vhi)
  } else { b } } else { b } } else { b } } else { b }
}

proc main() -> i64 {
  let b = put(5, put(5, Bytes.new(5, 45, auto, auto, auto), 0, 60), 4, 62);
  let s = Bytes.to_str(5, b);
  io.print_str(s);
  let s = std.push_i64(s, 1234567890123456789);
  let n = Str.len(s);
  let c = put(n, put(n, Str.to_bytes(s), 1, 255), 2, 0);
  io.print_i64(Bytes.len(n, c));
  let t = std.push_newline(Bytes.to_str(n, c));
  let u = Str.clone(t);
  io.print_i64(if Str.eq(t, u) { 1 } else { 0 });
  io.print_str(t);
  Str.drop(t);
  let v = put(Str.len(u), Str.to_bytes(u), 3, 33);
  let v = Bytes.to_str(Str.len(u), v);
  io.print_str(v);
  Str.drop(v);
  let lit = Bytes.to_str(3, Bytes.set(3, Bytes.new(3, 97, auto, auto, auto), 1, 10, auto, auto, auto, auto));
  io.print_str(lit);
  let empty = Bytes.to_str(0, Bytes.new(0, 7, auto, auto, auto));
  io.print_i64(Str.len(empty));
  let joined = Str.concat(empty, lit);
  std.print_line(joined);
  Str.drop(lit);
  // A literal is a new string each time, so writing to its bytes changes no other.
  loop (i: i64 = 0) -> i64 {
    if i < 2 {
      let s = "constant";
      let m = Str.len(s);
      let s = Bytes.to_str(m, put(m, Str.to_bytes(s), i, 42));
      std.print_line(s);
      continue(i + 1)
    } else {
      break(0)
    }
  }
}
"#;
    let p = lower(src);
    let i = interp(&p);
    assert_eq!(wasm(&p), i);
    let n = native(&p);
    assert_eq!((n.output.clone(), n.exit), (i.output.clone(), i.exit));
    let want = b"<--->24\n1\n<\xff\0->1234567890123456789\n<\xff\0!>1234567890123456789\na\na0\na\na\n*onstant\nc*nstant\n";
    assert_eq!(i.exit, Exit::Return(0));
    assert_eq!(i.output.escape_ascii().to_string(), want.escape_ascii().to_string());
}

/// Straight-line programs of random operations on a few buffers, packed arrays and arrays
/// of integers of small sizes that come and go, against vectors in Rust.
#[test]
fn random_programs_agree_with_vectors() {
    std::thread::scope(|scope| {
        for part in 0..4 {
            scope.spawn(move || (1..=40).filter(|seed| seed % 4 == part).for_each(random_program));
        }
    });
}

fn random_program(seed: u64) {
    let mut rng = Rng(seed.wrapping_mul(0x2545_f491_4f6c_dd1d));
    // The values are proved in range from literals; the indices are literals.
    let mut src = String::from("proc main() -> i64 {\n");
    let mut want = String::new();
    // (kind, name number, contents): `Bytes`, `Array(Bool)`, `Array(i64)`.
    let mut live: Vec<(u8, u32, Vec<i64>)> = Vec::new();
    let mut names = 0;
    let ty = |kind: u8| if kind == 1 { "Bool" } else { "i64" };
    let val = |kind: u8, v: i64| if kind == 1 { (v != 0).to_string() } else { v.to_string() };
    for _ in 0..120 {
        let op = rng.below(10);
        if live.is_empty() || (op == 0 && live.len() < 6) {
            let (kind, n) = (rng.below(3) as u8, rng.below(50) as usize);
            let v = if kind == 1 { rng.below(2) as i64 } else { rng.below(256) as i64 };
            names += 1;
            match kind {
                0 => writeln!(src, "  let x{names} = Bytes.new({n}, {v}, auto, auto, auto);").unwrap(),
                _ => writeln!(src, "  let x{names} = Array.new({}, {n}, {}, auto);", ty(kind), val(kind, v)).unwrap(),
            }
            live.push((kind, names, vec![v; n]));
            continue;
        }
        let at = rng.below(live.len() as u64) as usize;
        let (kind, name, data) = &mut live[at];
        let (kind, n) = (*kind, data.len());
        if op == 1 || n == 0 {
            // Everything it holds, and its end.
            for i in (0..n).filter(|i| i % 5 == 0 || i + 1 == n) {
                match kind {
                    0 => writeln!(src, "  io.print_i64(Bytes.get({n}, x{name}, {i}, auto, auto));").unwrap(),
                    1 => writeln!(src, "  io.print_i64(if Array.get(Bool, {n}, x{name}, {i}, auto, auto) {{ 1 }} else {{ 0 }});").unwrap(),
                    _ => writeln!(src, "  io.print_i64(Array.get(i64, {n}, x{name}, {i}, auto, auto));").unwrap(),
                }
                writeln!(want, "{}", data[i]).unwrap();
            }
            match kind {
                0 => writeln!(src, "  Bytes.drop({n}, x{name});").unwrap(),
                _ => writeln!(src, "  Array.drop({}, {n}, x{name});", ty(kind)).unwrap(),
            }
            live.remove(at);
        } else {
            let i = rng.below(n as u64) as usize;
            let v = if kind == 1 { rng.below(2) as i64 } else { rng.below(256) as i64 };
            names += 1;
            match kind {
                0 => writeln!(src, "  let x{names} = Bytes.set({n}, x{name}, {i}, {v}, auto, auto, auto, auto);").unwrap(),
                _ => writeln!(src, "  let x{names} = Array.set({}, {n}, x{name}, {i}, {}, auto, auto);", ty(kind), val(kind, v)).unwrap(),
            }
            data[i] = v;
            *name = names;
        }
    }
    for (kind, name, data) in &live {
        match kind {
            0 => writeln!(src, "  Bytes.drop({}, x{name});", data.len()).unwrap(),
            _ => writeln!(src, "  Array.drop({}, {}, x{name});", ty(*kind), data.len()).unwrap(),
        }
    }
    src.push_str("  0\n}\n");
    // All three executors for some; the interpreter with its leak check for each.
    let got = if seed <= 6 { run_all(&src) } else { run_interp(&src) };
    assert_eq!(got, (want, 0), "seed {seed}:\n{src}");
}

/// One byte per element, for a buffer and for an array of `Bool`: ten million of each fit
/// in a little over ten megabytes.
#[test]
fn an_element_takes_one_byte() {
    for (make, drop) in [
        ("Bytes.new(10000000, 1, auto, auto, auto)", "Bytes.drop(10000000, a)"),
        ("Array.new(Bool, 10000000, true, auto)", "Array.drop(Bool, 10000000, a)"),
    ] {
        let p = lower(&format!("proc main() -> i64 {{\n  let a = {make};\n  {drop};\n  0\n}}\n"));
        let (o, blocks, bytes, mem) = interp_counted(&p);
        assert_eq!((o.exit, blocks, bytes), (Exit::Return(0), 0, 0));
        assert!((10_000_000..12_000_000).contains(&mem), "{make}: {mem} bytes of memory");
    }
}

/// A length that no memory can hold ends the program, whatever is added to it on the way.
#[test]
fn impossible_lengths_run_out_of_memory() {
    for n in [i64::MAX, i64::MAX - 7, i64::MAX - 15, i64::MAX - 16, 1 << 62, (1 << 40) + 1] {
        for make in [format!("Bytes.new({n}, 0, auto, auto, auto)"), format!("Array.new(Bool, {n}, false, auto)")] {
            let free = if make.starts_with('B') { format!("Bytes.drop({n}, a)") } else { format!("Array.drop(Bool, {n}, a)") };
            let p = lower(&format!("proc main() -> i64 {{\n  let a = {make};\n  {free};\n  0\n}}\n"));
            assert_eq!(interp_counted(&p).0.exit, Exit::Abort(134), "{make}");
            assert_eq!(native(&p).exit, Exit::Return(134), "{make}");
        }
    }
}

/// A buffer does not pass to or from the host.
#[test]
fn a_buffer_is_not_a_host_value() {
    for src in [
        "extern proc f(ref b: Bytes(4)) -> Unit = \"env\" \"f\";\nproc main() -> i64 { let b = Bytes.new(4, 0, auto, auto, auto); f(b); Bytes.drop(4, b); 0 }",
        "extern proc f() -> Bytes(4) = \"env\" \"f\";\nproc main() -> i64 { Bytes.drop(4, f()); 0 }",
    ] {
        rejects(src, vow_lower::codes::E_EXTERN_SIG);
    }
}
