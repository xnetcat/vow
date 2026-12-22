//! The host interface (LANGUAGE.md 9.11): externs receiving integers, booleans and
//! strings, exports called repeatedly, under the interpreter with host callbacks and
//! under Node, which must agree.

mod common;

use common::*;
use vow_backend::{Exit, HostCall, Interpreter};

const HOST: &str = r#"
extern proc host.ints(a: i64, b: i64, c: i64) -> i64 = "env" "ints";
extern proc host.flag(b: Bool) -> i64 = "env" "flag";
extern proc host.odd(x: i64) -> Bool = "env" "odd";
extern proc host.show(ref s: Str) -> Unit = "env" "show";
extern proc host.mixed(n: i64, ref s: Str, b: Bool) -> Unit = "env" "mixed";

export fn twice(x: i64) -> i64 { x + x }

export proc negate(b: Bool) -> Bool { if b { false } else { true } }

// Builds a new string on every call and frees it: memory is reused across calls.
export proc render(n: i64) -> i64 {
  let s = Str.from_i64(n);
  let pre = "value=";
  let line = Str.concat(pre, s);
  host.show(line);
  let len = Str.len(line);
  Str.drop(line);
  Str.drop(s);
  len
}

export proc check(x: i64) -> Bool {
  let o = host.odd(x);
  let f = host.flag(o);
  io.print_i64(host.ints(x, f, 1));
  o
}

export proc mixed(n: i64, b: Bool) -> Unit {
  let s = "mid";
  host.mixed(n, s, b);
  let empty = "";
  host.show(empty);
  Str.drop(empty);
  Str.drop(s)
}

proc main() -> i64 {
  let s = "hello";
  host.show(s);
  Str.drop(s);
  io.print_i64(twice(21));
  0
}
"#;

fn text(mem: &[u8], addr: i64, len: i64) -> String {
    mem[addr as usize..(addr + len) as usize].iter().map(|b| char::from(*b)).collect()
}

/// The interpreter's version of the Node runner's `env` functions.
fn host(call: HostCall<'_>) -> Result<i64, String> {
    let a = call.args;
    let line = |s: String, out: &mut Vec<u8>| out.extend(s.chars().map(|c| c as u8));
    match call.name {
        "ints" => {
            line(format!("ints {} {} {}\n", a[0], a[1], a[2]), call.output);
            Ok(a[0].wrapping_mul(100).wrapping_add(a[1] * 10).wrapping_add(a[2]))
        }
        "flag" => {
            line(format!("flag {}\n", a[0]), call.output);
            Ok(if a[0] == 1 { 10 } else { 20 })
        }
        "odd" => Ok(i64::from(a[0] % 2 != 0)),
        "show" => {
            let t = text(call.memory, a[0], a[1]);
            line(format!("<{t}>\n"), call.output);
            Ok(0)
        }
        "mixed" => {
            let t = text(call.memory, a[1], a[2]);
            line(format!("mixed {} {t} {}\n", a[0], a[3]), call.output);
            Ok(0)
        }
        other => Err(format!("unknown import {other}")),
    }
}

#[test]
fn externs_and_exports_agree_between_interpreter_and_node() {
    let p = lower(HOST);
    let mut calls: Vec<Call> = vec![("main", vec![]), ("twice", vec![5]), ("negate", vec![1]), ("negate", vec![0]), ("negate", vec![2])];
    for n in [123, -9223372036854775807 - 1, 0, 42, 7] {
        calls.push(("render", vec![n]));
    }
    calls.extend([("check", vec![3]), ("check", vec![4]), ("mixed", vec![7, 1]), ("mixed", vec![-2, 0])]);
    for k in 0..200 {
        calls.push(("render", vec![k * 1_000_003]));
    }
    let s = wasm_session(&p, &calls);
    assert_eq!(s.imports, "vow.print_i64,vow.abort,env.show,env.odd,env.flag,env.ints,env.mixed");
    assert_eq!(s.exports, "main,check,mixed,negate,render,twice,memory");

    let mut it = Interpreter::new(&p).unwrap();
    it.set_host(host);
    let mut exits = Vec::new();
    let mut sizes = Vec::new();
    for (name, args) in &calls {
        exits.push(if *name == "main" { it.run_main().unwrap() } else { it.call_export(name, args).unwrap() });
        let mem = it.memory();
        assert_eq!((word(mem, 16), word(mem, 24)), (0, 0), "live blocks after {name}");
        sizes.push(mem.len());
    }
    assert_eq!(s.exits, exits);
    assert_eq!(s.output, it.output());
    assert_eq!((s.live_blocks, s.live_bytes), (0, 0));
    // State persists between calls and freed blocks are reused: the memory never grows
    // after the first call that allocates.
    assert!(sizes.windows(2).all(|w| w[0] == w[1]), "memory grew across calls: {sizes:?}");
    assert_eq!(s.memory_size as usize, sizes[0]);

    let out = String::from_utf8(it.output().to_vec()).unwrap();
    let head: Vec<&str> = out.lines().take(14).collect();
    assert_eq!(
        head,
        [
            "<hello>",
            "42",
            "<value=123>",
            "<value=-9223372036854775808>",
            "<value=0>",
            "<value=42>",
            "<value=7>",
            "flag 1",
            "ints 3 10 1",
            "401",
            "flag 0",
            "ints 4 20 1",
            "601",
            "mixed 7 mid 1"
        ]
    );
    assert_eq!(exits[1..5], [Exit::Return(10), Exit::Return(0), Exit::Return(1), Exit::Return(0)]);
    assert_eq!(exits[5], Exit::Return(9));
    assert_eq!(exits[10..12], [Exit::Return(1), Exit::Return(0)]);
}

#[test]
fn externs_of_one_import_with_one_signature_are_aliases() {
    let p = lower(
        r#"extern proc a(b: Bool) -> i64 = "env" "flag";
           extern proc b(x: Bool) -> i64 = "env" "flag";
           proc main() -> i64 { let x = a(true); let y = b(false); (x * 100) + y }"#,
    );
    let s = wasm_session(&p, &[("main", vec![])]);
    assert_eq!((s.exits, s.output), (vec![Exit::Return(1020)], b"flag 1\nflag 0\n".to_vec()));
    let mut it = Interpreter::new(&p).unwrap();
    it.set_host(host);
    assert_eq!(it.run_main().unwrap(), Exit::Return(1020));
    assert_eq!(it.output(), b"flag 1\nflag 0\n");
}
