//! `e?` (docs/LANGUAGE.md 6.9) through the command line: both checkers, `vow expand`, `vow query`, and
//! the functions of the real library that free something. How it behaves is tested in
//! `crates/lower/tests/passing.rs`.

mod common;
use common::*;

const PROGRAM: &str = r#"import "std/vec.vow";
import "std/time.vow";
type Num { ok(n: i64), error(code: i64) }
type Read : Own { ok(text: Str), late, error(code: i64) } derive (free)
proc read(n: i64) -> Read { if n < 3 { Read.ok(Str.from_i64(n)) } else if n < 4 { Read.late } else { Read.error(n) } }
proc again(ref a: Str, n: i64) -> Read needs time.Clock {
  let later = vec.push(Read, vec.new(Read), read(n + Str.len(a)));
  let b = read(n + time.Clock.now())?;
  vec.free_all(Read, later, Read.free);
  Read.ok(b)
}
proc loops(n: i64) -> Num {
  loop (i: i64 = 0, s: Str = Str.from_i64(n)) -> Num {
    let k = few(i, n)?;
    if i < 4 { continue(k + 1, s) } else { Str.drop(s); break(Num.ok(k)) }
  }
}
fn few(i: i64, n: i64) -> Num { if i < n { Num.ok(i) } else { Num.error(i) } }
proc show(r: Read) -> i64 { match r { ok(s) => { io.print_str(s); let n = Str.len(s); Str.drop(s); n }, late => 40, error(code) => code } }
proc main() -> i64 {
  let clock = 1;
  let n = provide time.Clock { now() => clock, monotonic() => 0, sleep(ns) => io.Done.ok } {
    show(again("ab", 0)) + show(again("ab", 2)) + show(again("ab", 7))
  };
  let found = match loops(3) { ok(n) => 0, error(code) => code };
  n * 10 + found
}
"#;

fn write(dir: &TempDir, name: &str, text: &str) -> std::path::PathBuf {
    std::fs::write(dir.path(name), text).expect("write");
    dir.path(name)
}

/// With the declarations used from top to bottom, `few` stands before `loops`.
fn program() -> String {
    let few = PROGRAM.lines().find(|l| l.starts_with("fn few")).expect("few");
    PROGRAM.replace(&format!("{few}\n"), "").replace("proc loops", &format!("{few}\nproc loops"))
}

/// Checked by both, from the cache too, and run.
#[test]
fn both_checkers_and_the_cache() {
    let dir = TempDir::new("passing");
    let file = write(&dir, "a.vow", &program());
    for _ in 0..2 {
        let o = vow(&["run", s(&file)]);
        // 1, then 40 for `late`, then 8; and 3 from the loop.
        assert_eq!((o.status, o.stdout.as_str()), (Some((49 * 10 + 3) % 256), "1"), "{}", o.stderr);
    }
    // Another function that frees: what was checked with the old one is not reused.
    let changed = program().replace(" derive (free)\n", "\nproc Read.free(r: Read) -> Unit { io.print_str(\"gone \"); match r { ok(s) => Str.drop(s), late => Unit.unit, error(code) => Unit.unit } }\n");
    let changed = changed.replace("vec.free_all(Read, later, Read.free)", "vec.drain(Read, later, Read.free)");
    write(&dir, "a.vow", &changed);
    let o = vow(&["run", s(&file)]);
    assert_eq!((o.status, o.stdout.as_str()), (Some(493 % 256), "gone 1gone gone "), "{}", o.stderr);
}

/// What the file does not say: the parameters that `needs` adds, and the arms of each `?`, in its order.
#[test]
fn expand_shows_what_is_not_written() {
    let dir = TempDir::new("passing-expand");
    let file = write(&dir, "a.vow", &program());
    let o = vow(&["expand", s(&file)]);
    assert_eq!(o.status, Some(0), "{}", o.stderr);
    let shown: Vec<&str> = o.stdout.lines().skip_while(|l| *l != "}").skip(2).collect();
    let file = s(&file);
    let want = format!(
        "// `again` takes what it `needs` after its other arguments
//   time.Clock.now: proc(x: Unit) -> i64
//   time.Clock.monotonic: proc(x: Unit) -> i64
//   time.Clock.sleep: proc(ns: i64) -> io.Done

// `?` at {file}:8:37
//   late => {{ vec.free_all(Read, later, Read.free); Read.late }}
//   error(code) => {{ vec.free_all(Read, later, Read.free); Read.error(code) }}

// `?` at {file}:15:22
//   error(code) => {{ Str.drop(s); break(Num.error(code)) }}"
    );
    assert_eq!(shown.join("\n"), want, "{}", o.stdout);
    assert!(o.stdout.starts_with("// `free` of `Read`\n"), "{}", o.stdout);
    // The declarations are needed for this, so an error in one is told.
    let broken = write(&dir, "b.vow", &program().replace("let k = few(i, n)?;", "let k = few(i, s)?;"));
    let o = vow(&["expand", s(&broken)]);
    assert!(o.status == Some(1) && o.stdout.is_empty() && o.stderr.contains("E2002") && o.stderr.contains("1 error(s)"), "{}", o.stderr);
    // A service says itself what it is, and a type is not checked for it.
    let service = write(&dir, "c.vow", "service S { now() -> i64 }\nproc f(x: i64) -> i64 { x }\n");
    let o = vow(&["expand", s(&service)]);
    assert_eq!((o.status, o.stdout.as_str()), (Some(0), ""), "{}", o.stderr);
}

/// At a `?` a query says what it does with a failure.
#[test]
fn query_at_a_question_mark() {
    let dir = TempDir::new("passing-query");
    let file = write(&dir, "a.vow", &program());
    let o = vow(&["query", s(&file), "--at", "15:22"]);
    let want = "goal: Num\nfailure: error(code) => { Str.drop(s); break(Num.error(code)) }\nscope:\n  n: i64\n  i: i64\n  s: Str\n";
    assert!(o.status == Some(0) && o.stdout.contains(want), "{}{}", o.stdout, o.stderr);
    let o = vow(&["query", s(&file), "--at", "8:37", "--json"]);
    assert!(
        o.stdout.contains(r#""failure":["late => { vec.free_all(Read, later, Read.free); Read.late }","error(code) =>"#),
        "{}{}",
        o.stdout,
        o.stderr
    );
}

/// Every function that `vow_core::passing::free` names is in the library and frees the type that it is
/// named for: a value of each such type is alive at a `?`.
#[test]
fn the_functions_of_the_library_that_free() {
    let source = std::fs::read_to_string(root().join("crates/core/src/passing.rs")).expect("the table");
    let table = source.split_once("match head {").and_then(|(_, t)| t.split_once("_ =>")).expect("its arms").0;
    let patterns = table.lines().filter(|l| l.contains("=>")).map(|l| l.split_once("=>").expect("an arm").0);
    let named: Vec<&str> = patterns.flat_map(|p| p.split('"').skip(1).step_by(2)).collect();
    assert!(named.len() > 35, "{named:?}");
    // Types with arguments, with some that are owned.
    let with = |t: &str| match t {
        "Array" => "Array(i64, n)".into(),
        "Bytes" | "I32s" | "I16s" | "F32s" => format!("{t}(n)"),
        "fun.Proc" | "fun.Once" => format!("{t}(Str, vec.Vec(Str))"),
        "box.Box" | "arc.Arc" | "chan.Sender" | "chan.Receiver" | "shared.Cell" | "vec.Vec" | "list.List" | "deque.Deque" | "map.Map"
        | "intmap.Map" => {
            format!("{t}(vec.Vec(Str))")
        }
        "table.Table" => "table.Table(Str, vec.Vec(json.Value))".into(),
        "ordmap.Map" => "ordmap.Map(Str, vec.Vec(Str), order)".into(),
        "heap.Heap" => "heap.Heap(Str, order)".into(),
        "html.Node" => "html.Node(i64)".into(),
        _ => t.to_string(),
    };
    let mut imports: Vec<String> = named
        .iter()
        .filter_map(|t| Some(format!("import \"std/{}.vow\";\n", t.split_once('.')?.0.replace("x509", "crypto/x509"))))
        .collect();
    imports.sort();
    imports.dedup();
    let mut src = imports.concat() + "type Num { ok(n: i64), error(code: i64) }\nfn order(ref a: Str, ref b: Str) -> Bool { true }\nproc keep(ghost T: Own, v: T) -> Unit { keep(T, v) }\n";
    for (i, t) in named.iter().enumerate() {
        let t = with(t);
        src += &format!("proc used{i}(n: i64, r: Num, v: {t}) -> Num {{ let k = r?; keep({t}, v); Num.ok(k) }}\n");
    }
    let dir = TempDir::new("passing-library");
    let file = write(&dir, "a.vow", &src);
    let o = vow(&["check", s(&file)]);
    assert_eq!(o.status, Some(0), "{}", o.stderr);
}
