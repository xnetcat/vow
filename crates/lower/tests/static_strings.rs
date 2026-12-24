//! A string literal as a `ref` argument: static data that is there when the program starts,
//! which no call allocates, writes or frees. On all three targets.

mod common;
use common::*;
use vow_backend::{Exit, Interpreter};
use vow_lower::runtime::{HEAP_START, HEAP_TOP};

/// Every kind of call that a literal can be lent to, twice, with the empty string too.
const CALLS: &str = r#"
fn size(ref s: Str) -> i64 { Str.len(s) }
proc show(ref s: Str, n: i64) -> i64 { io.print_str(s); n + 1 }
proc twice(n: i64, f: proc(ref s: Str, n: i64) -> i64) -> i64 { f("again ", f("twice ", n)) }
type Pair { pair(a: i64, b: i64) }
fn both(ref a: Str, ref b: Str) -> Pair { Pair.pair(Str.len(a), Str.len(b)) }

proc main() -> i64 {
  io.print_str("show ");
  io.print_i64(size("show "));
  io.print_i64(show("", show("show ", 3)));
  io.print_i64(twice(4, proc(ref s: Str, n: i64) => show(s, n * 2)));
  io.print_i64(if Str.eq("show ", "show") { 1 } else { 0 });
  io.print_i64(if Str.eq("show", "show") { 1 } else { 0 });
  let s = Str.concat("con", "cat");
  let t = Str.concat(s, "show");
  io.print_str(t);
  io.print_i64(if Str.eq(t, "concatshow") { 1 } else { 0 });
  Str.drop(t);
  let copy = Str.clone("show");
  let copy = Str.push(copy, 10, auto, auto);
  io.print_str(copy);
  Str.drop(copy);
  io.print_str(if size("ab") == 2 && size("") == 0 { "both" } else if true { "a" } else { "" });
  io.print_str({ let n = size("abc"); match n { 1 => "one", 3 => "three", _ => { Str.drop(Str.clone("x")); "many" } } });
  match both("a", "bc") { pair(a, b) => a * 10 + b }
}
"#;

#[test]
fn every_kind_of_call_takes_a_literal() {
    let want = "show 5\nshow 5\ntwice again 19\n0\n1\nconcatshow1\nshow\nboththree";
    assert_eq!(run_all(CALLS), (want.to_string(), 12));
}

/// Each different literal is there once, as a block in use, and only when it is borrowed.
#[test]
fn what_the_memory_starts_with() {
    let p =
        lower(r#"proc main() -> i64 { io.print_str("one"); io.print_str("one"); io.print_str(""); io.print_str("0123456789abcdef"); 0 }"#);
    let [(at, top), (first, blocks)] = &p.data[..] else { panic!("{:?}", p.data) };
    assert_eq!((*at, *first), (HEAP_TOP, HEAP_START));
    assert_eq!(top[..], (HEAP_START + 96).to_le_bytes());
    assert_eq!((word(blocks, 0), word(blocks, 8), word(blocks, 16), &blocks[24..32]), (32, 3, 8, &b"one\0\0\0\0\0"[..]));
    // Their sizes are multiples of 32 bytes, so the heap starts at one, as without them.
    assert_eq!((word(blocks, 32), word(blocks, 40), &blocks[56..72]), (64, 16, &b"0123456789abcdef"[..]));
    assert_eq!(blocks[72..], [0; 24]);
    // Nothing is allocated: the top stays, and the counters, which do not count these, are 0.
    let mut it = Interpreter::new(&p).unwrap();
    assert_eq!(it.run_main().unwrap(), Exit::Return(0));
    assert_eq!(it.memory()[8..16], top[..]);
    assert_eq!(it.memory()[16..HEAP_START as usize], vec![0; HEAP_START as usize - 16]);

    for owned in [r#"let s = "one"; io.print_str(s); Str.drop(s); 0"#, r#"io.print_str(""); 0"#, "0"] {
        assert_eq!(lower(&format!("proc main() -> i64 {{ {owned} }}")).data, []);
    }
}

/// The blocks that a program allocates come after the static ones, and freeing them all does
/// not touch these: strings are lent, grown, joined and freed around them, and at the end
/// the memory holds the same static bytes.
#[test]
fn the_heap_leaves_them_alone() {
    let src = r#"
proc main() -> i64 {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = auto, s: Str = "") -> i64 {
    if i < 3000 {
      let s = Str.concat(s, if i64.rem(i, 3, auto) == 0 { "abc" } else { "defghijklmnopqrstuvwxyz" });
      let s = Str.concat(s, "-static-");
      let copy = Str.clone("xyz");
      Str.drop(Str.push(Str.push(copy, 65), 66));
      if Str.len(s) > 5000 { Str.drop(s); continue(i + 1, auto, Str.clone("xyz")) } else { continue(i + 1, auto, s) }
    } else {
      let n = Str.len(s);
      io.print_i64(if Str.eq("xyz", "xyz") { n } else { -1 });
      Str.drop(s);
      break(0)
    }
  }
}
"#;
    let p = lower(src);
    let mut it = Interpreter::new(&p).unwrap();
    assert_eq!(it.run_main().unwrap(), Exit::Return(0));
    for (at, bytes) in &p.data[1..] {
        assert_eq!(&it.memory()[*at as usize..][..bytes.len()], &bytes[..]);
    }
    assert_eq!(word(it.memory(), HEAP_TOP) % 16, 0);
    assert_eq!(run_all(src).1, 0);
}

/// `rt.more` computes what the quick lists hold from the heap top. It must not take the static
/// strings for that, or a program with many would give the lists back at every step.
#[test]
fn the_quick_lists_do_not_seem_full() {
    let more = |text: &str| {
        let p = lower(&format!("proc main() -> i64 {{ let s = Str.clone(\"{text}\"); let n = Str.len(s); Str.drop(s); n }}"));
        assert_eq!(interp(&p).exit, Exit::Return(text.len() as i64));
        let f = p.funcs.iter().find(|f| &*f.name == "rt.more").expect("allocates");
        let size = p.data.iter().find(|(at, _)| *at == HEAP_START).map_or(0, |(_, bytes)| bytes.len() as i64);
        (format!("{:?}", f.body), size)
    };
    let (none, size) = more("");
    assert_eq!((none.matches(&format!("Int({HEAP_START})")).count(), size), (1, 0));
    let (many, size) = more(&"x".repeat(100_000));
    assert!(size > 100_000);
    assert_eq!(many, none.replace(&format!("Int({HEAP_START})"), &format!("Int({})", HEAP_START + size)));
}

/// More literals than the usual first 64 KiB hold.
#[test]
fn many_and_long_literals() {
    let mut body = String::new();
    let mut want = 0;
    for i in 0..60 {
        let text = format!("{i}-").repeat(500 + i);
        want += text.len() as i64;
        body.push_str(&format!("let n = n + Str.len(\"{text}\");\n"));
    }
    let src = format!(
        "proc main() -> i64 {{\nlet n = 0;\n{body}let s = Str.clone(\"0-\");\nio.print_str(s);\nStr.drop(s);\nio.print_i64(n);\n0\n}}"
    );
    let p = lower(&src);
    assert!(p.initial_memory() > vow_ir::INITIAL_MEMORY);
    assert_eq!(run_all(&src), (format!("0-{want}\n"), 0));
}

/// A program with threads has another allocator, whose heap starts elsewhere: the static
/// strings are before its first block, and branches that borrow the same ones, allocate and
/// free leave them alone.
#[test]
fn in_a_program_with_threads() {
    let src = r#"
proc work(ref tag: Str, n: i64) -> i64 {
  loop (i: i64 = 0, s: Str = "", total: i64 = 0) -> i64 {
    if i < n {
      let s = Str.concat(s, "shared by all");
      let s = Str.concat(s, tag);
      let same = Str.eq(tag, "left") || Str.eq(tag, "right");
      let more = total + Str.len(s) + (if same { 1 } else { 1000000 });
      if Str.len(s) > 3000 { Str.drop(s); continue(i + 1, Str.clone("shared by all"), more) } else { continue(i + 1, s, more) }
    } else { Str.drop(s); break(total) }
  }
}
proc tree(depth: i64) -> i64 {
  if depth <= 0 { work("left", 40) } else {
    par let a = tree(depth - 1), b = work("right", 200), c = tree(depth - 1);
    a + b + c
  }
}
proc main() -> i64 {
  io.print_i64(tree(6));
  io.print_str("shared by all");
  0
}
"#;
    let p = lower(src);
    let (start, blocks) = p.data.last().expect("static strings");
    assert_eq!(*start, vow_lower::runtime::SHARED_HEAP_START);
    let mut it = Interpreter::new(&p).unwrap();
    assert_eq!(it.run_main().unwrap(), Exit::Return(0));
    assert_eq!(&it.memory()[*start as usize..][..blocks.len()], &blocks[..]);
    let (output, code) = run_all(src);
    assert!(output.ends_with("\nshared by all"), "{output}");
    assert_eq!(code, 0);
}
