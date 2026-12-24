//! Allocation stress, and timings of larger programs (`--ignored`).

mod common;

use common::*;
use std::time::Instant;

const STRESS: &str = r#"
type List : Own { nil, cons(head: i64, tail: List) }

proc build(n: i64) -> List {
  loop (i: i64 = n, acc: List = List.nil) -> List {
    if i <= 0 { break(acc) } else { continue(i - 1, List.cons(i, acc)) }
  }
}

proc drain(l: List) -> i64 {
  loop (cur: List = l, acc: i64 = 0) -> i64 {
    match cur { nil => break(acc), cons(h, t) => continue(t, acc + h) }
  }
}

proc main() -> i64 {
  let total = loop (i: i64 = 0, acc: i64 = 0) -> i64 {
    if i < 80000 {
      let k = i64.rem(i * 7919, 41, refl(Bool, false));
      if 0 <= k with nonneg {
        let a = Array.new(i64, k, i, nonneg);
        let s = Str.from_i64(i * k);
        let t = Str.clone(s);
        let u = Str.concat(t, s);
        let big = if i64.rem(i, 500, refl(Bool, false)) == 0 {
          let l = build(i64.rem(i, 3000, refl(Bool, false)));
          drain(l)
        } else {
          0
        };
        let len = Str.len(u);
        Array.drop(i64, k, a);
        Str.drop(s);
        Str.drop(u);
        continue(i + 1, acc + len + big)
      } else {
        continue(i + 1, acc)
      }
    } else {
      break(acc)
    }
  };
  io.print_i64(total);
  0
}
"#;

#[test]
fn hundreds_of_thousands_of_blocks_in_bounded_memory() {
    let mut expect: i64 = 0;
    for i in 0..80_000i64 {
        let k = (i * 7919) % 41;
        let len = 2 * (i * k).to_string().len() as i64;
        let big = if i % 500 == 0 {
            let n = i % 3000;
            n * (n + 1) / 2
        } else {
            0
        };
        expect += len + big;
    }
    let p = lower(STRESS);
    let (o, blocks, bytes, mem) = interp_counted(&p);
    assert_eq!(String::from_utf8(o.output.clone()).unwrap(), format!("{expect}\n"));
    assert_eq!((blocks, bytes), (0, 0));
    // About 320,000 blocks were allocated; with reuse everything fits in the first growth.
    assert!(mem as i64 <= vow_ir::INITIAL_MEMORY + vow_lower::runtime::GROW_MIN, "memory grew to {mem}");
    let w = wasm_session(&p, &[("main", vec![])]);
    assert_eq!(w.output, o.output);
    assert_eq!((w.live_blocks, w.live_bytes), (0, 0));
    assert_eq!(w.memory_size as usize, mem);
    assert_eq!(native(&p).output, o.output);
}

/// Three live arrays of up to 48 KB whose sizes change on every iteration, allocated and
/// freed out of order, under a slowly growing string.
fn churn(iterations: i64) -> String {
    CHURN.replace("ITERATIONS", &iterations.to_string())
}

const CHURN: &str = r#"
proc churn(k: i64) -> i64 {
  let n = 1 + i64.rem(k * 7919, 3000, refl(Bool, false));
  if 0 <= n with nn { if n < 4000 with nb {
    let a = Array.new(i64, n, k, nn);
    let s = Array.len(i64, n, a);
    let b = Array.new(i64, n + 1, k, auto);
    let t = Array.len(i64, n + 1, b);
    Array.drop(i64, n, a);
    let c = Array.new(i64, 2 * n, k, auto);
    Array.drop(i64, n + 1, b);
    let u = Array.len(i64, 2 * n, c);
    Array.drop(i64, 2 * n, c);
    s + t + u
  } else { 0 } } else { 0 }
}

proc main() -> i64 {
  let r = loop (i: i64 = 0, acc: i64 = 0, s: Str = "") -> i64 {
    if i < ITERATIONS {
      let w = churn(i);
      let c = i64.rem(i, 10, refl(Bool, false));
      let s2 = if 0 <= c with l { if c < 10 with h { Str.push(s, 48 + c, auto, auto) } else { s } } else { s };
      continue(i + 1, acc + w, s2)
    } else {
      let n = Str.len(s);
      Str.drop(s);
      break(acc + n)
    }
  };
  io.print_i64(r);
  0
}
"#;

#[test]
fn blocks_of_changing_sizes_in_bounded_memory_and_linear_time() {
    // An allocator that never merges free blocks needs 13 MB for 1,000 iterations, and more
    // than a minute for 8,000.
    let limit = vow_ir::INITIAL_MEMORY + vow_lower::runtime::GROW_MIN;
    let expect = |n: i64| {
        let sum: i64 = (0..n).map(|k| 4 * (1 + k * 7919 % 3000) + 1).sum();
        format!("{}\n", sum + n).into_bytes()
    };
    let (o, blocks, bytes, mem) = interp_counted(&lower(&churn(1_000)));
    assert_eq!((o.output, blocks, bytes), (expect(1_000), 0, 0));
    assert!(mem as i64 <= limit, "memory grew to {mem}");

    let p = lower(&churn(20_000));
    let w = wasm_session(&p, &[("main", vec![])]);
    assert_eq!((w.output, w.live_blocks), (expect(20_000), 0));
    assert!(w.memory_size <= limit, "memory grew to {}", w.memory_size);
    let t = Instant::now();
    assert_eq!(native(&p).output, expect(20_000));
    // Well under a second on an idle machine.
    assert!(t.elapsed().as_secs() < 30, "20,000 iterations took {:?}", t.elapsed());
}

fn timed(what: &str, src: &str, expect: &str) {
    let p = lower(src);
    let t = Instant::now();
    let n = native(&p);
    let tn = t.elapsed();
    let t = Instant::now();
    let w = wasm(&p);
    let tw = t.elapsed();
    assert_eq!(String::from_utf8(n.output).unwrap(), expect, "{what} native");
    assert_eq!(String::from_utf8(w.output).unwrap(), expect, "{what} wasm");
    eprintln!("TIMING {what}: native {:.3}s, wasm (node, incl. startup) {:.3}s", tn.as_secs_f64(), tw.as_secs_f64());
}

/// `cargo test -p vow-lower --test stress -- --ignored --nocapture`
#[test]
#[ignore]
fn timings() {
    let n: i64 = 10_000_000;
    let sum = format!(
        r#"
proc main() -> i64 {{
  let a = Array.new(i64, {n}, 0, refl(Bool, true));
  let filled = loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), arr: Array(i64, {n}) = a) -> Array(i64, {n}) {{
    if i < {n} with h {{ continue(i + 1, auto, Array.set(i64, {n}, arr, i, i, lo, h)) }} else {{ break(arr) }}
  }};
  let s = loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), acc: i64 = 0) -> i64 {{
    if i < {n} with h {{ continue(i + 1, auto, acc + Array.get(i64, {n}, filled, i, lo, h)) }} else {{ break(acc) }}
  }};
  Array.drop(i64, {n}, filled);
  io.print_i64(s);
  0
}}
"#
    );
    timed("fill and sum a 10,000,000-element array", &sum, &format!("{}\n", n * (n - 1) / 2));
    let list = r#"
type List : Own { nil, cons(head: i64, tail: List) }
proc main() -> i64 {
  let l = loop (i: i64 = 1000000, acc: List = List.nil) -> List {
    if i <= 0 { break(acc) } else { continue(i - 1, List.cons(i, acc)) }
  };
  let s = loop (cur: List = l, acc: i64 = 0) -> i64 {
    match cur { nil => break(acc), cons(h, t) => continue(t, acc + h) }
  };
  io.print_i64(s);
  0
}
"#;
    timed("build and free a 1,000,000-node list", list, "500000500000\n");
    timed("insertion sort of 5,000 numbers", &sort_program(5000, 11), &expected_sorted(5000, 11));
}
