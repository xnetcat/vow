//! Programs that call C (docs/FFI.md). The C side, `ffi/lib.c`, is compiled by the C compiler of the system, so that its
//! convention is the one that counts, and the programs run with the shared library that it makes. On Linux the programs for Windows run
//! too (`common/c.rs`).

mod common;
use common::*;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::Duration;

/// The name of this system in a `link` line.
const SYSTEM: &str = if cfg!(target_os = "macos") {
    "macos"
} else if cfg!(windows) {
    "windows"
} else {
    "linux"
};

/// Where the shared libraries of `ffi/lib.c` are, and their `link` line.
fn library() -> &'static (PathBuf, String) {
    static LIBRARY: OnceLock<(PathBuf, String)> = OnceLock::new();
    LIBRARY.get_or_init(|| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("ffi");
        std::fs::create_dir_all(&dir).expect("directory");
        // Without optimisation too much would be on the stack, and with more of it calls could disappear.
        let line = c::library(&dir, "test", &root().join("crates/cli/tests/ffi/lib.c"), &["-O1"]);
        (dir, line)
    })
}

/// The file of `ffi/lib.c` for this system.
fn file() -> PathBuf {
    library().0.join(if cfg!(windows) { "test.dll" } else { "libtest.so" })
}

/// A package `t` with `lines` in its manifest and the program `src`.
struct Project(TempDir);

impl Project {
    fn new(lines: &str, src: &str) -> Project {
        let dir = TempDir::new("ffi");
        std::fs::write(dir.path("vow.pkg"), format!("package t\nversion 0.1.0\n{lines}")).expect("write");
        std::fs::write(dir.path("p.vow"), src).expect("write");
        Project(dir)
    }

    /// With the library of the tests.
    fn with_library(src: &str) -> Project {
        Project::new(&format!("ffi\n{}", library().1), src)
    }

    fn vow(&self, args: &[&str]) -> Out {
        let file = self.0.path("p.vow");
        vow(&[&args[..1], &[s(&file)], &args[1..]].concat())
    }

    /// What the program does, built without and with the optimiser: the same. On a Mac with Rosetta also as a program for Intel, and on
    /// Linux as one for Windows.
    fn run(&self) -> Out {
        let here = self.run_on(native());
        for target in c::targets().into_iter().skip(1) {
            let there = self.run_on(target);
            // A process that a signal ended has no status.
            assert_eq!((here.status, &here.stdout), (there.status, &there.stdout), "{target}: {}", there.stderr);
            assert_eq!(here.stderr.is_empty(), there.stderr.is_empty(), "{target}: {}", there.stderr);
        }
        here
    }

    fn run_on(&self, target: &str) -> Out {
        let run = |options: &[&str]| {
            let exe = self.0.path(&format!("{target}{}", options.len()));
            let out = self.vow(&[&["build", "--target", target, "-o", s(&exe)], options].concat());
            assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
            run_cmd(&mut c::command(target, &exe), Duration::from_secs(60))
        };
        let (plain, out) = (run(&["--no-opt"]), run(&[]));
        // The loader says which file it is, and more.
        assert_eq!(
            (plain.status, &plain.stdout),
            (out.status, &out.stdout),
            "without the optimiser and with it: {} {}",
            plain.stderr,
            out.stderr
        );
        assert!(!out.timed_out);
        out
    }

    /// The program ends with this status and output, and says this on standard error.
    fn gives(&self, status: Option<i32>, stdout: &str, says: &str) {
        let out = self.run();
        assert_eq!((out.status, &out.stdout[..]), (status, stdout), "{}", out.stderr);
        assert!(if says.is_empty() { out.stderr.is_empty() } else { out.stderr.contains(says) }, "{:?} lacks {says:?}", out.stderr);
        assert!(!out.stderr.contains("memory"), "{}", out.stderr);
    }

    /// The program is refused with this one diagnostic.
    fn refused(&self, code: &str, says: &str) {
        let target = native();
        let out = self.vow(&["build", "--target", target, "-o", s(&self.0.path("none"))]);
        assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
        assert_eq!(out.stderr.matches("error[").count(), 1, "{}", out.stderr);
        assert!(out.stderr.contains(&format!("error[{code}]")) && out.stderr.contains(says), "{code} {says}: {}", out.stderr);
        assert!(!self.0.path("none").exists());
    }
}

const COUNTER: &str = r#"
extern "C" type t.Counter;
extern "C" proc t.sure(n: c.long) -> t.Counter = "test" "counter_new";
extern "C" proc t.count(ref c: t.Counter) -> c.long = "test" "counter_next";
extern "C" proc t.Counter.free(c: t.Counter) = "test" "counter_free";
"#;

/// The version of a program that has no vectors has other numbers for its types, also for what C gives.
#[test]
fn vectors_and_structs_of_c_in_one_program() {
    let src = r#"import "std/simd.vow";
extern "C" type t.Pair { pair(a: c.long, b: c.long) }
extern "C" proc t.copy(to: c.out(t.Pair), from: c.in(t.Pair), size: c.is(16)) = "c" "memcpy";
proc main() {
  let p = t.copy(t.Pair.pair(3, 4));
  let v = simd.i64x2.add(simd.i64x2.splat(p.a), simd.i64x2.splat(p.b));
  print_line(simd.i64x2.lane(v, 0))
}
"#;
    assert_eq!(Project::new("ffi\n", src).run().stdout, "7\n");
}

/// Behind 16 KiB of constants the others lie in pages that nobody can write to, and the texts here take more than that. For C a
/// text gets a zero into its own block when there is room. The program also starts itself again, which maps the pages once more.
#[test]
fn texts_in_pages_that_nobody_can_write_to() {
    if native().starts_with("macos-") {
        texts_in_read_only_pages(true, true);
    } else {
        // To start a program takes a lock, which a program that calls C has only on macOS.
        texts_in_read_only_pages(true, false);
        texts_in_read_only_pages(false, true);
    }
}

fn texts_in_read_only_pages(for_c: bool, starts_again: bool) {
    let word = |n: usize| "abcdefgh".chars().cycle().take(n).collect::<String>();
    let words: Vec<String> = (1..=70).map(|n| format!("{:?}", word(n))).collect();
    let literals: String = (71..=250).map(|n| format!("      let sum = sum + t.len({:?});\n", word(n))).collect();
    let len = if for_c {
        "extern \"C\" proc t.len(ref s: c.string) -> c.ulong = \"c\" \"strlen\";"
    } else {
        "proc t.len(ref s: Str) -> i64 { Str.len(s) }"
    };
    let again = if starts_again {
        r#"proc again(me: Str) {
  let c = process.env(process.command(me), "IN_HERE", "a value");
  match process.run(process.arg(c, "one argument")) {
    exited(code) => print_line($"ended with {code}"),
    _ => print_line("did not end"),
  }
}"#
    } else {
        ""
    };
    let start = if starts_again {
        r#"      match env.strings("/proc/self/cmdline") {
        ok(names) => match names {
          cons(me, rest) => { text.drop_list(rest); again(me) },
          nil => print_line("no name"),
        },
        error(code) => print_line("no name"),
      }
"#
    } else {
        ""
    };
    let process = if starts_again { "import \"std/process.vow\";" } else { "" };
    let src = format!(
        r#"import "std/env.vow";
import "std/fs.vow";
import "std/vec.vow";
{process}
{again}
{len}
const WORDS: vec.Table(Str, _) = [{}];

proc here(value: Str) {{
  print_line(value);
  Str.drop(value);
  match env.args() {{
    ok(args) => {{ print_line(text.join(args, "+")); text.drop_list(args) }},
    error(code) => print_line("no arguments"),
  }}
}}

proc main() {{
  match env.var("IN_HERE") {{
    value(s) => here(s),
    _ => {{
      let sum = loop (i: i64 = 0, sum: i64 = 0) -> i64 {{ if i in 0..70 {{ continue(i + 1, sum + t.len(WORDS[i])) }} else {{ break(sum) }} }};
{literals}      print_line(sum);
{start}    }},
  }}
}}
"#,
        words.join(", ")
    );
    let sum = 250 * 251 / 2;
    let rest = if starts_again { "a value\none argument\nended with 0\n" } else { "" };
    let (p, want) = (Project::new("ffi\n", &src), format!("{sum}\n{rest}"));
    if for_c {
        return p.gives(Some(0), &want, "");
    }
    // `host.c` starts no programs.
    let out = p.run_on(native());
    assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), &want[..], ""));
}

#[test]
fn every_kind_of_value_reaches_c_and_comes_back() {
    let src = std::fs::read_to_string(root().join("crates/cli/tests/ffi/calls.vow")).expect("read");
    let output = std::fs::read_to_string(root().join("crates/cli/tests/ffi/calls.out")).expect("read");
    Project::with_library(&src).gives(Some(0), &output, "");
}

/// The memory grows while C runs, and C calls a proc that calls C.
#[test]
fn a_proc_that_c_calls_does_what_any_other_does() {
    let src = r#"
import "std/vec.vow";
extern "C" proc t.each(ghost T: Own, n: c.int, ref data: c.data(T), step: proc(ref data: c.data(T), n: c.int, x: c.float) -> c.int) -> c.long = "test" "each";
extern "C" proc t.labs(n: c.long) -> c.long = "c" "labs";

proc fill(v: vec.Vec(i64), n: i64) -> vec.Vec(i64) { if n <= 0 { v } else { fill(vec.push(v, n), n - 1) } }

proc small(ref data: vec.Vec(i64), n: i64, x: f64) -> i64 { 1 }

proc grow(ref data: vec.Vec(i64), n: i64, x: f64) -> i64 {
  let v = fill(vec.new(i64), 300000);
  let last = if 299999 < vec.len(v) { v[299999] } else { 0 };
  vec.drop(v);
  let inner = if n <= 0 || 9 < n { 0 } else { t.each(n, data, small) };
  let first = if 0 < vec.len(data) { data[0] } else { 0 };
  let sum = first + last + inner + t.labs(0 - n);
  if 0 <= sum && sum < 1000000 { sum } else { 0 - 1 }
}

proc main() {
  let v = vec.push(vec.new(i64), 40);
  print_line(t.each(3, v, grow));
  let more = fill(vec.new(i64), 1000000);
  print_line(vec.len(more));
  vec.drop(more);
  vec.drop(v);
}
"#;
    Project::with_library(src).gives(Some(0), "129\n1000000\n", "");
}

/// Threads of the program call C, which calls back on the same thread: the proc allocates large blocks, which a thread may
/// keep for itself, calls C again, and what the callers had is still there afterwards.
#[test]
#[cfg(any(target_os = "macos", windows))]
fn threads_call_c_and_are_called_back() {
    let src = r#"
import "std/vec.vow";
import "std/chan.vow";
import "std/float.vow";
extern "C" proc t.each(ghost T: Own, n: c.int, ref data: c.data(T), step: proc(ref data: c.data(T), n: c.int, x: c.float) -> c.int) -> c.long = "test" "each";

proc fill(v: vec.Vec(i64), n: i64) -> vec.Vec(i64) { if n <= 0 { v } else { fill(vec.push(v, n), n - 1) } }
proc small(ref data: vec.Vec(i64), n: i64, x: f64) -> i64 { if 0 < vec.len(data) && 0 <= data[0] && data[0] < 1000 { data[0] } else { 0 } }
proc grow(ref data: vec.Vec(i64), n: i64, x: f64) -> i64 {
  let v = fill(vec.new(i64), 60000);
  let last = if 59999 < vec.len(v) { v[59999] } else { 0 };
  let inner = t.each(2, v, small) + t.each(2, data, small);
  vec.drop(v);
  let sum = inner + last;
  if 0 <= sum && sum < 100000 { sum } else { 0 - 1 }
}
proc work(k: i64, x: f64) -> f64 {
  let v = vec.push(vec.new(i64), k);
  let a = t.each(2, v, grow);
  vec.drop(v);
  f64.add(f64.mul(x, 2.0), f64.from_i64(a))
}
proc many(from: i64, to: i64) -> f64 {
  if to - from < 2 { work(from, 0.5) } else {
    let middle = from + i64.div(to - from, 2);
    par let a = many(from, middle), b = many(middle, to);
    f64.add(a, b)
  }
}
proc send(c: chan.Sender(f64), k: i64) { chan.put(c, work(k, 0.0)); chan.close(c); }
proc main() {
  print_line(many(0, 400));
  // One thread after the other.
  let sum = loop (i: i64 = 0, sum: f64 = 0.0) -> f64 {
    if i < 300 {
      let ends(s, r) = chan.new(f64, 1);
      spawn send(s, 7);
      let x = match chan.recv(r) { got(x) => x, closed => 0.0 };
      chan.drop(r);
      continue(i + 1, f64.add(sum, x))
    } else { break(sum) }
  };
  print_line(sum);
}
"#;
    Project::with_library(src).gives(Some(0), "320400.0\n9000.0\n", "");
}

/// The same on threads that start while C runs: a proc that C calls divides its work among threads and starts one, and the first thing that
/// each of these does is a call of C that calls back.
#[test]
#[cfg(any(target_os = "macos", windows))]
fn threads_that_start_within_a_call_back_call_c() {
    let src = r#"
import "std/vec.vow";
import "std/chan.vow";
extern "C" proc t.each(ghost T: Own, n: c.int, ref data: c.data(T), step: proc(ref data: c.data(T), n: c.int, x: c.float) -> c.int) -> c.long = "test" "each";

proc first(ref data: vec.Vec(i64), n: i64, x: f64) -> i64 { if 0 < vec.len(data) && 0 <= data[0] && data[0] < 1000 { data[0] + 1 } else { 0 } }
proc work(k: i64) -> i64 {
  let v = vec.push(vec.new(i64), k);
  let n = t.each(2, v, first);
  vec.drop(v);
  if 0 <= n && n < 10000 { n } else { 0 }
}
proc many(from: i64, to: i64) -> i64 {
  if to - from < 2 { work(from) } else {
    let middle = from + i64.div(to - from, 2);
    par let a = many(from, middle), b = many(middle, to);
    a +% b
  }
}
proc send(c: chan.Sender(i64), k: i64) { chan.put(c, work(k)); chan.close(c); }
proc outer(ref data: vec.Vec(i64), n: i64, x: f64) -> i64 {
  let ends(s, r) = chan.new(i64, 1);
  spawn send(s, 9);
  let sum = many(0, 100);
  let last = match chan.recv(r) { got(x) => x, closed => 0 };
  chan.drop(r);
  let all = sum +% last;
  if 0 <= all && all < 100000 { all } else { 0 - 1 }
}
proc main() {
  let v = vec.new(i64);
  print_line(t.each(3, v, outer));
  vec.drop(v);
}
"#;
    Project::with_library(src).gives(Some(0), "30360\n", "");
}

/// The compiler finds out what a number may be from all calls of the program, and divides one that is not negative with
/// shorter code. About one that C gives it knows nothing.
#[test]
fn numbers_of_c_may_be_negative() {
    let src = r#"
extern "C" proc t.atol(ref s: c.string) -> c.long = "c" "atol";

proc part(x: i64) -> i64 { i64.rem(x, 1000) + i64.div(x, 7) }
proc sum(ref s: Str, i: i64, all: i64) -> i64 { if i <= 0 { all } else { sum(s, i - 1, all + part(t.atol(s))) } }

proc main() {
  let s = "-1234567";
  print_line(sum(s, 3, 0));
  print_line(part(t.atol(s)));
  Str.drop(s);
}
"#;
    Project::with_library(src).gives(Some(0), "-530799\n-176933\n", "");
}

/// The output of both sides is written at the end, and the status of the program is what C gets.
#[test]
fn c_ends_with_the_program() {
    let src = "extern \"C\" proc t.puts(ref s: c.string) -> c.int = \"c\" \"puts\";
proc main() -> i64 { let n = t.puts(\"from C\"); print_line(\"from Vow\"); 7 }";
    let out = Project::new("ffi\n", src).run();
    assert_eq!(out.status, Some(7), "{}", out.stderr);
    let mut lines: Vec<&str> = out.stdout.lines().collect();
    lines.sort_unstable();
    assert_eq!(lines, ["from C", "from Vow"]);
}

#[test]
fn a_wrong_library_or_symbol_is_found_before_the_program_starts() {
    let src = "extern \"C\" proc t.f(n: c.int) -> c.int = \"nothing\" \"no_such_function\";\nproc main() { print_line(\"started\"); print_line(t.f(1)); }";
    // No file for the library, on Linux: there the names have versions. macOS has a rule for them.
    let p = Project::new("ffi\n", src);
    if SYSTEM == "linux" {
        p.refused("E4046", "nothing says which file the library `nothing` is");
    }
    let out = Project::new(&format!("ffi\nlink nothing {SYSTEM} \"/no/such/library.so\"\n"), src).run();
    assert!(out.status != Some(0) && out.stdout.is_empty(), "{:?} {}", out.status, out.stdout);
    assert!(out.stderr.contains("/no/such/library.so"), "{}", out.stderr);
    // The library is there, and the function is not in it.
    let out = Project::new(&format!("ffi\nlink nothing {SYSTEM} \"{}\"\n", s(&file()).replace('\\', "/")), src).run();
    assert!(out.status != Some(0) && out.stdout.is_empty(), "{:?} {}", out.status, out.stdout);
    assert!(out.stderr.contains("no_such_function"), "{}", out.stderr);
}

#[test]
fn a_handle_is_freed_once_and_not_used_again() {
    let p = |body: &str| Project::with_library(&format!("{COUNTER}\nproc main() -> i64 {{ let c = t.sure(1); {body} }}"));
    p("t.Counter.free(c); t.count(c)").refused("E2501", "`c`");
    p("t.Counter.free(c); t.Counter.free(c); 0").refused("E2502", "`c`");
    p("t.count(c)").refused("E2503", "`c`");
    p("let n = t.count(c); t.Counter.free(c); n").gives(Some(2), "", "");
}

/// What C gives is tested where the declaration says more than its type.
#[test]
fn what_c_gives_is_tested() {
    let null = "C gave a null pointer where the declaration says that there is a value\n";
    let main = "proc main() -> i64 { let c = t.sure(0 - 1); let n = t.count(c); t.Counter.free(c); n }";
    Project::with_library(&format!("{COUNTER}{main}")).gives(Some(133), "", null);
    let text = "extern \"C\" proc t.name(n: c.int) -> c.string = \"test\" \"name_of\";\nproc main() { let s = t.name(0); print_line(s); Str.drop(s); }";
    Project::with_library(text).gives(Some(133), "", null);
    let zero = "extern \"C\" proc t.strlen(ref s: c.string) -> c.size = \"c\" \"strlen\";
proc main() { let s = \"a\\0b\"; print_line(\"before\"); print_line(t.strlen(s)); Str.drop(s); }";
    Project::with_library(zero).gives(Some(133), "before\n", "a text for C has a zero byte inside");
}

/// Nothing from C counts as a value of a type with a condition before a test.
#[test]
fn a_type_with_a_condition_is_tested() {
    let types = "import \"std/option.vow\";
type Month = i64 where 1 <= self && self <= 12
extern \"C\" type t.H;
type Good : Own = t.H where 0 < 1
type Pair = t.S where 0 < self.a
";
    let types = types.replace("type Pair", "extern \"C\" type t.S { s(a: c.int) }\ntype Pair");
    let p = |src: &str| Project::with_library(&format!("{types}{src}"));
    let abs = "extern \"C\" proc t.abs(n: c.int) -> c.int = \"c\" \"abs\";\n";
    let test =
        "proc main() { for n in 11..14 { match Month.check(t.abs(0 - n)) { some(m) => print_line(m), none => print_line(\"none\") } } }";
    p(&format!("{abs}{test}")).gives(Some(0), "11\n12\nnone\n", "");
    p(&format!("{abs}proc main() {{ let m: Month = t.abs(3); print_line(m); }}")).refused("E1104", "`Month`");
    for result in ["Month", "option.Option(Month)", "Good", "option.Owned(Good)", "Pair"] {
        p(&format!("extern \"C\" proc t.f(n: c.int) -> {result} = \"c\" \"abs\";\nproc main() {{ }}")).refused("E4042", "`T.check(n)`");
    }
    for params in ["m: Month", "o: c.out(Month)", "o: c.inout(Month)", "ref o: c.in(Month)", "g: Good", "f: proc(m: Month) -> Unit"] {
        p(&format!("extern \"C\" proc t.f({params}) = \"c\" \"abs\";\nproc main() {{ }}")).refused("E4042", "");
    }
    p("extern \"C\" type t.Q { q(m: Month) }\nproc main() { }").refused("E4042", "field");
}

/// A `size_t` from 2^63 on is no size in Vow. In a struct, whose type says that it is none, it ends the program however C gives the struct.
/// Alone it is an `i64` of which nothing is said. C writes to no array whose elements are more than numbers.
#[test]
fn a_size_of_c_that_is_no_number() {
    let types = r#"
extern "C" type t.S { s(n: c.size, m: i64) }
extern "C" proc t.out(s: c.out(t.S)) = "test" "sized_out";
extern "C" proc t.change(s: c.inout(t.S)) = "test" "sized_change";
extern "C" proc t.give() -> t.S = "test" "sized_give";
extern "C" proc t.point(f: proc(s: c.in(t.S)) -> c.int) = "test" "sized_point";
extern "C" proc t.pass(f: proc(s: t.S) -> c.int) = "test" "sized_pass";
extern "C" proc t.size() -> c.size = "test" "size_give";
extern "C" proc t.size_out(n: c.out(c.size)) = "test" "size_out";
extern "C" proc t.size_pass(f: proc(n: c.size) -> c.int) = "test" "size_pass";
proc see(s: t.S) -> i64 { let s(n, m, fits) = s; print_line(n); 0 }
"#;
    let p = |main: &str| Project::with_library(&format!("{types}proc main() {{ print_line(\"before\"); {main} }}"));
    for main in ["see(t.out());", "see(t.change(t.S.s(1, 2)));", "see(t.give());", "t.point(see);", "t.pass(see);"] {
        p(main).gives(Some(133), "before\n", "C gave a struct with a size of 2^63 or more\n");
    }
    p("print_line(t.size()); print_line(t.size_out()); t.size_pass(proc(n: i64) => { print_line(n); 0 });").gives(
        Some(0),
        "before\n-1\n-1\n-1\n",
        "",
    );
    for of in ["t.S", "Bool", "u8", "Even"] {
        let types = format!("import \"std/u8.vow\";\ntype Even = i64 where i64.rem(self, 2) == 0\n{types}");
        let src = format!("{types}extern \"C\" proc t.f(ghost n: i64, a: c.inout(Array({of}, n))) = \"c\" \"abs\";\nproc main() {{ }}");
        Project::with_library(&src).refused("E4042", "expected numbers as in C in the array");
    }
}

/// The number has to fit in the type of C, and the range in the buffer.
#[test]
fn the_caller_proves_what_c_needs() {
    let abs = "extern \"C\" proc t.abs(n: c.int) -> c.int = \"c\" \"abs\";\n";
    let p = |src: &str| Project::with_library(&format!("{abs}{src}"));
    p("proc main() -> i64 { t.abs(2147483648) }").refused("E2035", "");
    p("proc f(n: i64) -> i64 { t.abs(n) }\nproc main() -> i64 { f(1) }").refused("E2035", "");
    p("proc main() -> i64 { t.abs(-2147483647) - 2147483640 }").gives(Some(7), "", "");
    let fill = "extern \"C\" proc t.fill(ghost n: i64, to: c.inout(Bytes(n)), size: c.size) where size <= n = \"test\" \"fill\";\n";
    p(&format!("{fill}proc main() {{ Bytes.drop(t.fill(Bytes.new(4, 0), 5)); }}")).refused("E2035", "");
}

/// What C writes into a number does not change the size of the buffer beside it, whatever the names are.
#[test]
fn c_does_not_say_how_long_a_buffer_is() {
    let p = |src: &str| {
        let resize = "extern \"C\" proc t.resize(size: c.inout(c.size), b: c.inout(Bytes(size))) -> c.int = \"test\" \"resize\";";
        Project::with_library(&format!(
            "{resize}\nproc main() {{ let got(r, size, b) = t.resize(16, Bytes.new(16, 0)); {src} Bytes.drop(b); }}"
        ))
    };
    p("print_line($\"{r} {size} {b[15]}\");").gives(Some(0), "7 1000000 9\n", "");
    p("if 900000 < size { print_line(b[900000]); }").refused("E2035", "");
    // Nor does a function whose name is that of a result.
    let src = "fn result() -> i64 { 16 }
extern \"C\" proc t.open(n: c.long, b: c.inout(Bytes(result()))) -> c.int = \"test\" \"seven\";
proc main() { let got(r, b) = t.open(1, Bytes.new(16, 0)); print_line($\"{r} {b[15]}\"); Bytes.drop(b); }";
    Project::with_library(src).gives(Some(0), "7 0\n", "");
    // Each type means what it does in the declaration, where it knows the parameters in front of it and all constants. The buffer
    // has four bytes in every one of these.
    let s = "extern \"C\" type t.S { s(n: c.long) }";
    for (constants, names, params, args) in [
        ("", "_, _, b", "s: c.inout(t.S), b: c.inout(Bytes(s.n))", "t.S.s(4), Bytes.new(4, 0)"),
        ("const s.n: i64 = 4000;", "_, _, b", "s: c.inout(t.S), b: c.inout(Bytes(s.n))", "t.S.s(4), Bytes.new(4, 0)"),
        ("const n: i64 = 4;", "_, b, _", "b: c.inout(Bytes(n)), n: c.inout(c.size)", "Bytes.new(4, 0), 4000"),
        ("const p.n: i64 = 4;", "_, b, _", "b: c.inout(Bytes(p.n)), p: c.inout(t.S)", "Bytes.new(4, 0), t.S.s(4000)"),
        ("const result: i64 = 4;", "_, b, _", "b: c.inout(Bytes(result)), n: c.inout(c.size)", "Bytes.new(4, 0), 4000"),
        ("const result: t.S = t.S.s(4);", "_, b, _", "b: c.inout(Bytes(result.n)), n: c.inout(c.size)", "Bytes.new(4, 0), 4000"),
        ("const n: i64 = 4;", "_, b", "b: c.inout(Bytes(n)), n: c.size", "Bytes.new(4, 0), 4000"),
    ] {
        let p = |at: i64| {
            Project::with_library(&format!(
                "{s}\n{constants}\nextern \"C\" proc t.f({params}) -> c.long = \"test\" \"zero\";
proc main() {{ let got({names}) = t.f({args}); print_line(b[{at}]); Bytes.drop(b); }}"
            ))
        };
        p(3).gives(Some(0), "0\n", "");
        p(4).refused("E2035", "4 < 4");
    }
    // The same when the buffer is all that comes back.
    for (constants, params, args) in [
        ("const n: i64 = 4;", "b: c.inout(Bytes(n)), n: c.size", "Bytes.new(4, 0), 4000"),
        ("const p.n: i64 = 4;", "b: c.inout(Bytes(p.n)), p: t.S", "Bytes.new(4, 0), t.S.s(4000)"),
        ("const p.n: i64 = 4000;", "p: t.S, b: c.inout(Bytes(p.n))", "t.S.s(4), Bytes.new(4, 0)"),
        ("const n: i64 = 4000;", "n: c.size, b: c.inout(Bytes(n))", "4, Bytes.new(4, 0)"),
    ] {
        let p = |at: i64| {
            Project::with_library(&format!(
                "{s}\n{constants}\nextern \"C\" proc t.f({params}) = \"test\" \"zero\";
proc main() {{ let b = t.f({args}); print_line(b[{at}]); Bytes.drop(b); }}"
            ))
        };
        p(3).gives(Some(0), "0\n", "");
        p(4).refused("E2035", "4 < 4");
    }
}

/// A proof takes `x *. y` for one value. So the program computes in the same way whatever C did to the processor, also before the
/// program started, and C finds its own way again after a proc that it called.
#[test]
fn c_does_not_change_how_the_program_computes() {
    let src = "extern \"C\" proc t.leave(what: c.int, usual: c.out(c.int)) -> c.float = \"test\" \"leave_mode\";
extern \"C\" proc t.only(what: c.int) = \"test\" \"only_mode\";
extern \"C\" proc t.inside(what: c.int, x: c.double, f: proc(x: c.double, y: c.float) -> c.double) -> c.bool = \"test\" \"in_mode\";
type C : Own { c(x: f64, y: f64, a: Array(i64, 4)) where ok: 0 <= f64.to_i64(x *. y) && f64.to_i64(x *. y) < 4 }
fn make(x: f64, y: f64) -> C where 0 <= f64.to_i64(x *. y), f64.to_i64(x *. y) < 4 { C.c(x, y, Array.set(Array.new(4, 8), 3, 11)) }
fn look(ref c: C) -> i64 { c.a[f64.to_i64(c.x *. c.y)] }
fn tiny(x: f64, y: f64) -> i64 { f64.to_bits(x *. y) }
proc one(x: f64, y: f64, big: f64, small: f64) {
  if 0 <= f64.to_i64(x *. y) && f64.to_i64(x *. y) < 4 {
    let c = make(x, y);
    print_line(tiny(small, 1.0));
    for what in 0..4 {
      let got(r, usual) = t.leave(what);
      let after = look(c);
      t.only(what);
      let again = look(c);
      let near = tiny(small, 1.0);
      let whole = f64.to_i64(big);
      let inside = t.inside(what, 1.0000100000000001, proc(x, y) => {
        let at = f64.to_i64(x *. 3.9999600003999953);
        if at == 3 && f64.to_bits(y) == 3976678470968147968 { 3.14 } else { 0.0 }
      });
      print_line($\"{usual} {f64.to_bits(r)} {after} {again} {near} {whole} {inside}\");
    }
    let c(_, _, a) = c;
    Array.drop(a);
  }
}
proc main() { one(1.0000100000000001, 3.9999600003999953, f64.from_bits(9094988921128908188), f64.from_bits(16384)) }";
    let bits = 0x3730_0000_0000_0000_i64;
    let line = format!("1 {bits} 11 11 16384 {} true\n", i64::MAX);
    Project::with_library(src).gives(Some(0), &format!("16384\n{}", line.repeat(4)), "");
}

/// A null pointer in place of a struct that C passes ends the program, which has written before what it held back.
#[test]
fn c_gives_a_null_pointer_for_a_struct() {
    let p = |none: i32| {
        let src = format!(
            "extern \"C\" type t.P {{ p(a: c.int, b: c.long) }}
extern \"C\" proc t.pair(none: c.int, f: proc(p: c.in(t.P)) -> Unit) = \"test\" \"no_pair\";
proc main() {{ t.pair({none}, proc(p) => print_line(p.a + p.b)) }}"
        );
        Project::with_library(&src)
    };
    p(0).gives(Some(0), "3\n3\n", "");
    p(1).gives(Some(133), "3\n", "C gave a null pointer where the declaration says that there is a value\n");
}

/// Constants where C is declared, and the names of parameters where it is called.
#[test]
fn constants_and_names_of_arguments() {
    let abs = "extern \"C\" proc t.abs(n: c.int) -> c.int where n < LIMIT = \"c\" \"abs\";";
    let set =
        "extern \"C\" proc t.set(ref from: Bytes(t.SIZE), to: c.inout(Bytes(n)), n: c.size) -> c.long where n <= LIMIT = \"test\" \"zero\";";
    let p = |src: &str| Project::with_library(&format!("const LIMIT: i64 = 8;\nconst t.SIZE: i64 = LIMIT - 4;\nconst n: i64 = 4;\n{src}"));
    p(&format!("{abs}\nproc main() {{ print_line(t.abs(n = -5) + t.abs(LIMIT - 1)); }}")).gives(Some(0), "12\n", "");
    p(&format!("{abs}\nproc main() {{ print_line(t.abs(LIMIT)); }}")).refused("E2035", "8 < 8");
    p(&format!("{abs}\nproc main() {{ print_line(t.abs(m = 5)); }}")).refused("E0126", "expected `n`");
    p("extern \"C\" proc t.abs(n: c.is(LIMIT)) -> c.int = \"c\" \"abs\";\nproc main() { }").refused("E4042", "for a `const`");
    p("extern \"C\" proc LIMIT(n: c.int) -> c.int = \"c\" \"abs\";\nproc main() { }").refused("E1003", "`LIMIT`");
    p(&format!(
        "{set}\nproc main() {{ let a = Bytes.new(t.SIZE, 1); let got(r, b) = t.set(from = a, to = Bytes.new(4, 7), n = 8); print_line(b[3]); Bytes.drop(a); Bytes.drop(b); }}"
    ))
    .gives(Some(0), "7\n", "");
    // The names of the parameters are those of the type of the results, too.
    let sized = "extern \"C\" proc t.fill(m: c.size, b: c.inout(Bytes(m))) -> c.long = \"test\" \"zero\";";
    let size = |of: &str| {
        p(&format!("{sized}\nproc last(r: t.fill.Result({of})) -> i64 {{ let got(_, b) = r; let x = b[3]; Bytes.drop(b); x }}\nproc main() {{ print_line(last(t.fill(m = 4, b = Bytes.new(4, 7)))); }}"))
    };
    size("m = 4").gives(Some(0), "7\n", "");
    size("k = 4").refused("E0126", "expected `m`");
    let text = "extern \"C\" proc t.atoi(ref s: c.string) -> c.int = \"c\" \"atoi\";\nconst TWELVE: Str = \"12\";";
    p(&format!("{text}\nproc main() {{ print_line(t.atoi(TWELVE) + t.atoi(s = TWELVE)); }}")).gives(Some(0), "24\n", "");
}

/// The second checker reads the declarations for C itself, with nothing that it leaves out (docs/LANGUAGE.md 9.6).
#[test]
fn the_second_checker_reads_every_declaration() {
    let calls = include_str!("ffi/calls.vow");
    assert!(calls.contains("c.inout(") && calls.contains("c.data(") && calls.contains("c.rest"));
    let p = Project::with_library(calls);
    let out = p.vow(&["check"]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    assert!(!format!("{}{}", out.stdout, out.stderr).contains("not compared"), "{}{}", out.stdout, out.stderr);
}

/// Every number of a narrow type is the same on both sides, in every place where it can be: also where C leaves something
/// else in the rest of the register.
#[test]
fn narrow_numbers_are_what_they_were() {
    let types: [(&str, &str, i64, i64); 7] = [
        ("schar", "signed char", -128, 127),
        ("uchar", "unsigned char", 0, 255),
        ("short", "short", -32768, 32767),
        ("ushort", "unsigned short", 0, 65535),
        ("int", "int", -(1 << 31), (1 << 31) - 1),
        ("uint", "unsigned", 0, (1 << 32) - 1),
        ("bool", "_Bool", 0, 1),
    ];
    let mut values = vec![];
    for bits in [7, 8, 15, 16, 31, 32] {
        values.extend([(1 << bits) - 1, 1 << bits, -(1i64 << bits), -(1 << bits) - 1, 200 << (bits - 7)]);
    }
    values.extend([0, 1, -1, 200, -56]);
    values.sort_unstable();
    values.dedup();
    let (mut c, mut vow, mut main, mut expected) = (String::from("#include <stdint.h>\n"), String::new(), String::new(), String::new());
    let (mut plain, mut cases) = (String::new(), 0);
    for (name, in_c, min, max) in types {
        // `rest` is in the bits that do not count.
        c += &format!(
            "typedef {in_c} T_{name}; typedef struct {{ T_{name} a, b, c; }} S_{name}; typedef T_{name} (*F_{name})(T_{name}, T_{name});
T_{name} one_{name}(int64_t v, int64_t rest) {{ return (T_{name})(v + rest); }}
T_{name} two_{name}(int64_t v, int64_t rest, T_{name} *o, T_{name} *io) {{ T_{name} was = *io; *o = *io = (T_{name})(v + rest); return was; }}
S_{name} three_{name}(S_{name} s) {{ S_{name} r = {{ s.c, s.a, s.b }}; return r; }}
int64_t same_{name}(T_{name} v, int64_t w) {{ return v == w; }}
T_{name} back_{name}(F_{name} f, int64_t v, int64_t rest) {{ return f((T_{name})(v + rest), (T_{name})v); }}\n"
        );
        vow += &format!(
            "extern \"C\" type t.S_{name} {{ s_{name}(a: c.{name}, b: c.{name}, c: c.{name}) }}
extern \"C\" proc t.one_{name}(v: i64, rest: i64) -> c.{name} = \"narrow\" \"one_{name}\";
extern \"C\" proc t.two_{name}(v: i64, rest: i64, o: c.out(c.{name}), io: c.inout(c.{name})) -> c.{name} = \"narrow\" \"two_{name}\";
extern \"C\" proc t.three_{name}(s: t.S_{name}) -> t.S_{name} = \"narrow\" \"three_{name}\";
extern \"C\" proc t.same_{name}(v: c.{name}, w: i64) -> i64 = \"narrow\" \"same_{name}\";
extern \"C\" proc t.back_{name}(f: proc(a: c.{name}, b: c.{name}) -> c.{name}, v: i64, rest: i64) -> c.{name} = \"narrow\" \"back_{name}\";
proc hear_{name}(a: {of}, b: {of}) -> {of} {{ print_line($\"heard {{a}} {{b}}\"); a }}\n",
            of = if name == "bool" { "Bool" } else { "i64" }
        );
        let bits = match in_c {
            "int" | "unsigned" => 32,
            _ if max > 255 || min < -128 => 16,
            _ => 8,
        };
        for &v in values.iter().filter(|v| (min..=max).contains(v)) {
            let rest = if name == "bool" { 0 } else { 0x5A5A_5A5A_5A5A_i64 >> bits << bits };
            let w = if name == "bool" { (v == 1).to_string() } else { v.to_string() };
            let one = if name == "bool" { "true" } else { "1" };
            plain += &format!(
                "proc case{cases}() {{
  print_line($\"{name} {{t.one_{name}({v}, {rest})}} {{t.same_{name}({w}, {v})}}\");
  let got(result, o, io) = t.two_{name}({v}, {rest}, {w});
  print_line($\"{{result}} {{o}} {{io}}\");
  let s_{name}(a, b, c) = t.three_{name}(t.S_{name}.s_{name}({w}, {one}, {w}));
  print_line($\"{{a}} {{b}} {{c}} {{t.back_{name}(hear_{name}, {v}, {rest})}}\");
}}\n"
            );
            main += &format!("case{cases}(); ");
            expected += &format!("{name} {w} 1\n{w} {w} {w}\nheard {w} {w}\n{w} {w} {one} {w}\n");
            cases += 1;
        }
    }
    assert!(cases > 60, "{cases}");
    let dir = TempDir::new("narrow");
    std::fs::write(dir.path("narrow.c"), c).expect("write");
    for level in ["-O0", "-O2"] {
        let lines = format!("ffi\n{}", c::library(&dir.0, "narrow", &dir.path("narrow.c"), &[level]));
        Project::new(&lines, &format!("{vow}{plain}proc main() {{ {main}}}")).gives(Some(0), &expected, "");
    }
}

/// A thread of C has none of what a proc needs, so the program ends with a message.
#[test]
fn c_calls_only_on_threads_that_the_program_started() {
    let src = "extern \"C\" proc t.on_a_thread(f: proc(ref s: c.string) -> Unit) = \"test\" \"on_a_thread\";
proc hear(ref s: Str) -> Unit { print_line(s); }
proc main() { print_line(\"before\"); t.on_a_thread(hear); print_line(\"after\"); }";
    let out = Project::with_library(src).run();
    assert_eq!(out.status, Some(133), "{}", out.stderr);
    assert!(!out.stdout.contains("another") && !out.stdout.contains("after"), "{}", out.stdout);
    assert!(out.stderr.contains("C called a proc of the program on a thread that the program did not start"), "{}", out.stderr);
}

/// A recursion through C runs out of stack like any other.
#[test]
fn a_recursion_through_c_ends_with_a_message() {
    let src = "extern \"C\" proc t.call_text(f: proc(ref s: c.string) -> Unit) = \"test\" \"call_text\";
proc again(ref s: Str) -> Unit { t.call_text(again); print_line(s); }
proc main() { t.call_text(again); }";
    let out = Project::with_library(src).run();
    assert!(out.status != Some(0) && out.stdout.is_empty(), "{:?} {}", out.status, out.stdout);
    assert!(out.stderr.contains("stack overflow"), "{}", out.stderr);
}

/// C keeps a proc and calls it from a function that does not mention it: `again` calls itself, and nothing in it says so.
#[test]
fn attack_a_circle_through_c_does_not_end() {
    let program = |word: &str| {
        format!(
            "extern \"C\" proc t.keep(f: proc(n: c.long) -> Unit) = \"test\" \"keep\";
extern \"C\" proc t.fire(n: c.long) = \"test\" \"fire\";
proc again(n: i64) -> Unit {word} {{ if n < 0 {{ print_line(\"never\") }} else {{ t.fire(n) }} }}
proc main() {{ t.keep(again); again(1); }}"
        )
    };
    for word in ["ends", "ends by n", "forever"] {
        Project::with_library(&program(word)).refused("E2702", "a function of C, which may call back");
    }
    let p = Project::with_library(&program(""));
    let out = p.vow(&["check", "--ends"]);
    assert!(out.stdout.contains("0 of 2 procs end") && out.stdout.contains("a function of C"), "{}{}", out.stdout, out.stderr);
    let out = p.run();
    assert!(out.status != Some(0) && out.stderr.contains("stack overflow"), "{}", out.stderr);
}

/// `fib` alone has a bound. Nobody knows what C takes, so nothing that reaches a call of C has one: not a recursion with a measure,
/// not what C calls back, and not `main`, whose stack stays the usual one.
#[test]
fn a_call_of_c_leaves_no_bound_for_the_stack() {
    let fib = "fn fib(n: i64) -> i64 where n <= 25 decreases n { if n < 2 { n } else { fib(n - 1) + i64.xor(fib(n - 2), n) } }";
    let deep = format!(
        "extern \"C\" proc t.labs(n: c.long) -> c.long = \"c\" \"labs\";
extern \"C\" proc t.call_text(f: proc(ref s: c.string) -> Unit) = \"test\" \"call_text\";
{fib}
proc down(n: i64) -> i64 {{ if n <= 0 {{ 0 }} else {{ let r = down(n - 1); i64.xor(t.labs(0 - r), n) }} }}
proc hear(ref s: Str) -> Unit {{ print_line(s); io.print_i64(fib(20)); }}
proc main() {{ t.call_text(hear); io.print_i64(down(3)); }}"
    );
    let p = Project::with_library(&deep);
    let out = p.vow(&["check", "--stack"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    assert!(out.stdout.contains("stack of main (") && out.stdout.contains("): no bound"), "{}", out.stdout);
    assert!(out.stdout.lines().any(|l| l.starts_with("no bound: ") && l.contains("the function of C takes")), "{}", out.stdout);
    let out = p.vow(&["check", "--stack", "--most", "1G"]);
    assert!(out.status == Some(1) && out.stderr.contains("E2700") && out.stderr.contains("-> C ?"), "{}", out.stderr);
    assert_eq!(p.run().status, Some(0));
    // The declaration alone does not matter.
    let p = Project::with_library(&format!(
        "extern \"C\" proc t.labs(n: c.long) -> c.long = \"c\" \"labs\";\n{fib}\nproc main() {{ io.print_i64(fib(25)); }}"
    ));
    // On macOS 64 KB are for the functions of the system alone.
    let out = p.vow(&["check", "--stack", "--most", "1M"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

#[test]
fn only_a_package_that_says_ffi_calls_c() {
    let src = "extern \"C\" proc t.abs(n: c.int) -> c.int = \"c\" \"abs\";\nproc main() -> i64 { t.abs(-3) }";
    Project::new("", src).refused("E4040", "`t.abs` is a function of C");
    Project::new("ffi\n", src).gives(Some(3), "", "");
    // A type for C says nothing about what C does.
    let ty = "extern \"C\" type t.H;\nextern \"C\" type t.S { s(x: c.int) }\nproc main() -> i64 { let s(x) = t.S.s(4); x }";
    Project::new("", ty).gives(Some(4), "", "");
    let dir = TempDir::new("ffi");
    std::fs::write(dir.path("p.vow"), src).expect("write");
    let out = vow(&["check", s(&dir.path("p.vow"))]);
    assert!(out.status == Some(1) && out.stderr.contains("error[E4040]"), "{}", out.stderr);

    // The package of the program says so too when one that it uses calls C.
    let write = |file: &str, text: &str| {
        let file = dir.path(file);
        std::fs::create_dir_all(file.parent().expect("parent")).expect("directory");
        std::fs::write(file, text).expect("write");
    };
    write("a/vow.pkg", "package a\nversion 0.1.0\nffi\n");
    write("a/a.vow", "extern \"C\" proc a.abs(n: c.int) -> c.int = \"c\" \"abs\";\n");
    write("m/m.vow", "import \"pkg:a/a.vow\";\nproc main() -> i64 { a.abs(-4) }");
    let check = |dep: &str| {
        write("m/vow.pkg", &format!("package m\nversion 0.1.0\ndep a path \"../a\"{dep}\n"));
        let fetched = run_cmd(Command::new(vow_bin()).arg("fetch").current_dir(dir.path("m")), Duration::from_secs(60));
        if fetched.status != Some(0) {
            return fetched;
        }
        vow(&["check", s(&dir.path("m/m.vow"))])
    };
    let out = check("");
    assert!(out.status == Some(1) && out.stderr.contains("error[E4041]"), "{}", out.stderr);
    let out = check(" ffi");
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    assert!(out.stdout.contains("assumed of C by package a: 1 function\n  a.abs is \"c\" int32_t abs(int32_t)"), "{}", out.stdout);
}

/// The program at the start of docs/FFI.md.
#[test]
fn the_example_of_the_guide() {
    let guide = std::fs::read_to_string(root().join("docs/FFI.md")).expect("read");
    let blocks: Vec<&str> = guide.split("```").skip(1).step_by(2).filter_map(|b| b.strip_prefix("text\n")).collect();
    let dir = TempDir::new("ffi");
    // Windows has no zlib.
    let crc =
        "unsigned long crc32(unsigned long h, const unsigned char *p, unsigned n) {\n    h = ~h;\n    while (n--) {\n        h ^= *p++;\n\
               \x20       for (int k = 0; k < 8; k++) h = h >> 1 ^ (h & 1 ? 0xEDB88320u : 0);\n    }\n    return ~h;\n}\n";
    std::fs::write(dir.path("z.c"), crc).expect("write");
    let line = if cfg!(windows) { c::library(&dir.0, "z", &dir.path("z.c"), &[]) } else { String::new() };
    let manifest =
        if cfg!(windows) { blocks[0].replace(blocks[0].lines().last().expect("a line"), line.trim_end()) } else { blocks[0].to_string() };
    std::fs::write(dir.path("vow.pkg"), manifest).expect("write");
    std::fs::write(dir.path("count.vow"), blocks[1]).expect("write");
    let out = vow(&["run", s(&dir.path("count.vow"))]);
    assert_eq!((out.status, &out.stderr[..]), (Some(0), ""));
    assert_eq!(blocks[2], format!("$ vow run count.vow\n{}", out.stdout));
    let out = vow(&["check", s(&dir.path("count.vow"))]);
    let lines = |s: &str| s.lines().skip_while(|l| !l.starts_with("assumed")).map(str::to_string).collect::<Vec<_>>();
    assert_eq!(lines(blocks[3]), lines(&out.stdout));
}

/// `vow test` builds the tests of a program for this system, and those can call C.
#[test]
fn tests_that_call_c() {
    let dir = TempDir::new("ffi");
    std::fs::write(dir.path("vow.pkg"), "package t\nversion 0.1.0\nffi\n").expect("write");
    let src = "extern \"C\" proc c.abs(n: c.int) -> c.int = \"c\" \"abs\";\nproc test.good() -> Bool { c.abs(-7) == 7 }\n\
               proc test.bad() -> Bool { c.abs(-7) == -7 }\n";
    std::fs::write(dir.path("t.vow"), src).expect("write");
    let out = vow(&["test", s(&dir.path("t.vow"))]);
    assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
    let said = out.stdout + &out.stderr;
    assert!(said.contains("test.good") && said.contains("test.bad") && said.contains("1 passed"), "{said}");
}

/// An exception of C++ stops at a proc: the program ends, and the `catch` further out does not run.
#[test]
fn an_exception_does_not_pass_through_a_proc() {
    let dir = TempDir::new("ffi");
    let throw = r#"
extern "C" void thrower(void) { throw 1; }
extern "C" int catches(void (*f)(void)) { try { f(); } catch (...) { return 1; } return 0; }
"#;
    std::fs::write(dir.path("throw.cpp"), throw).expect("write");
    let library = c::shared(native(), &dir.0, "throw", &dir.path("throw.cpp"), &["-fexceptions"]);
    let src = r#"
extern "C" proc t.thrower() = "throw" "thrower";
extern "C" proc t.catches(f: proc(none: c.int) -> Unit) -> c.int = "throw" "catches";
proc through(none: i64) -> Unit { t.thrower(); }
proc main() -> i64 { print_line("before"); let n = t.catches(through); print_line("after"); n }
"#;
    let out = Project::new(&format!("ffi\nlink throw {SYSTEM} \"{}\"\n", s(&library).replace('\\', "/")), src).run_on(native());
    let (status, says) =
        if cfg!(windows) { (Some(133), "an exception or a longjmp of C reached a call of the program\n") } else { (None, "terminat") };
    assert_eq!((out.status, out.stdout.contains("after")), (status, false), "{}", out.stdout);
    assert!(out.stderr.contains(says), "{}", out.stderr);
}

/// The example with the SQLite of the system.
#[test]
fn the_example_with_sqlite() {
    let there = |f: &str| Path::new(f).exists();
    if SYSTEM == "linux"
        && !["/usr/lib/x86_64-linux-gnu", "/usr/lib/aarch64-linux-gnu", "/usr/lib64"].iter().any(|d| there(&format!("{d}/libsqlite3.so.0")))
    {
        println!("skipped: this system has no libsqlite3.so.0");
        return;
    }
    let dir = root().join("examples/sqlite");
    let out = vow(&["run", s(&dir.join("main.vow"))]);
    assert_eq!((out.status, &out.stderr[..]), (Some(0), ""));
    assert_eq!(out.stdout, std::fs::read_to_string(dir.join("output.txt")).expect("read"));
}

/// The example with a window: a button of AppKit calls a method that is a proc.
#[test]
fn the_example_with_a_window() {
    let main = root().join("examples/cocoa/main.vow");
    if SYSTEM != "macos" {
        let out = vow(&["check", s(&main)]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        return;
    }
    let out = vow(&["run", s(&main), "--", "test"]);
    assert_eq!((out.status, &out.stderr[..]), (Some(0), ""));
    assert_eq!(out.stdout, std::fs::read_to_string(main.with_file_name("output.txt")).expect("read"));
}

/// What C calls is an address alone.
#[test]
fn a_proc_for_c_has_no_variables_from_outside() {
    let src = "extern \"C\" proc t.call_text(f: proc(ref s: c.string) -> Unit) = \"test\" \"call_text\";
proc go(n: i64) { t.call_text(proc(ref s: Str) => print_line(n)); }
proc main() { go(3); }";
    Project::with_library(src).refused("E4045", "a variable from outside");
}

/// C knows nothing of borrowing: a proc that it calls gives a value that nobody else has, or none.
#[test]
fn c_gets_no_part_of_what_it_lends() {
    let start = "type Held : Own { held(s: Str) }
extern \"C\" proc t.pick(ghost T: Own, d: c.data(T), f: proc(ref d: c.data(T)) -> c.data(T)) = \"test\" \"pick\";
proc same(ref d: Held) -> ref Held { d }
proc main() { t.pick(Held.held(Str.clone(\"a\")), ";
    let refused = |f: &str, code: &str, says: &str| Project::with_library(&format!("{start}{f}); }}")).refused(code, says);
    refused("same", "E2050", "`same`");
    refused("proc(ref d: Held) => same(d)", "E2050", "");
    refused("proc(ref d: Held) => d", "E2505", "`d`");
}

/// What C keeps for a program is one word.
#[test]
fn a_value_that_c_passes_on_is_one_word() {
    let src = "type two : Own { two(a: i64, b: i64) }
extern \"C\" proc t.each(ghost T: Own, n: c.int, ref data: c.data(T), step: proc(ref data: c.data(T), n: c.int, x: c.float) -> c.int) -> c.long = \"test\" \"each\";
proc step(ref data: two, n: i64, x: f64) -> i64 { 1 }
proc main() -> i64 { let d = two.two(1, 2); let n = t.each(3, d, step); let two(a, b) = d; n }";
    Project::with_library(src).refused("E4045", "has to be one word");
}

#[test]
fn other_targets() {
    let src = "extern \"C\" proc t.abs(n: c.int) -> c.int = \"c\" \"abs\";\nproc main() -> i64 { t.abs(-3) }";
    let p = Project::new("ffi\n", src);
    let build = |target: &str| p.vow(&["build", "--target", target, "-o", s(&p.0.path("other"))]);
    let out = build("wasm");
    assert!(out.status == Some(1) && out.stderr.contains("error[E3900]"), "{}", out.stderr);
    let out = build("freebsd-x86_64");
    let said = "error[E3900]: `t.abs` is a function of C, and a program for FreeBSD cannot call C yet";
    assert!(out.status == Some(1) && out.stderr.contains(said), "{}", out.stderr);
    for target in ["windows-x86_64", "windows-arm64", "linux-x86_64", "linux-arm64", "macos-arm64", "macos-x86_64"] {
        let out = build(target);
        assert_eq!(out.status, Some(0), "{target}: {}", out.stderr);
    }
}

/// What C holds back is written once: a process that could not become the other program ends without it.
#[test]
#[cfg(unix)]
fn a_program_that_does_not_start_writes_nothing_of_c() {
    let src = r#"
import "std/process.vow";
extern "C" proc t.puts(ref s: c.string) -> c.int = "c" "puts";
// `process.run` needs threads, which a program that calls C does not have on Linux.
proc start(c: process.Command) {
  match process.start(c) {
    ok(child) => print_line(process.reap(process.drop_ends(child))),
    error(code) => print_line(code),
  }
}
proc main() -> i64 {
  t.puts("held back");
  start(process.command("/none"));
  start(process.dir(process.command("/bin/sh"), "/none"));
  0
}
"#;
    // C writes at the end, after all that Vow writes.
    let out = Project::new("ffi\n", src).run_on(native());
    assert_eq!((out.status, &out.stdout[..]), (Some(0), "2\n2\nheld back\n"), "{}", out.stderr);
}

/// A `float` of C is an `f64` in Vow, and an `f32` goes there and comes back as it is.
#[test]
fn a_float_of_c_is_an_f32() {
    let src = r#"import "std/f32.vow";
extern "C" proc t.half_of(x: c.float) -> c.float = "test" "half_of";
proc half(x: f32) -> f32 { f32.of(t.half_of(f32.to_f64(x))) }
proc main() {
  let a: f32 = 0.1;
  print_line($"{half(a)} {half(16777217.0)} {half(-1.0e-45)} {half(f32.inf())} {half(3.0e-45)} {half(a) ==. a /. 2.0}");
}
"#;
    assert_eq!(Project::with_library(src).run().stdout, "0.05 8388608.0 -0.0 inf 1.0e-45 true\n");
}

/// The target of the programs for Windows that run here: that of a machine with Windows, and on Linux where `common/c.rs` can run them.
fn on_windows() -> Option<&'static str> {
    c::targets().into_iter().find(|t| c::system(t) == "windows")
}

const LONGS: &str = r#"
extern "C" type t.Around { around(a: c.schar, n: c.long, b: c.schar) }
extern "C" proc t.same(n: c.long) -> c.long = "test" "same_long";
extern "C" proc t.usame(n: c.ulong) -> c.long = "test" "same_long";
extern "C" proc t.largest() -> c.ulong = "test" "largest";
extern "C" proc t.turn(a: t.Around) -> t.Around = "test" "turn_around";
extern "C" proc t.size(a: c.in(t.Around)) -> c.int = "test" "size_of_around";
extern "C" proc t.out(n: c.out(c.long), m: c.out(c.ulong)) = "test" "long_out";
extern "C" proc t.in(n: c.in(c.long)) -> c.int = "test" "long_in";
extern "C" proc t.change(n: c.inout(c.long)) = "test" "long_change";
extern "C" proc t.ask(f: proc(n: c.long) -> c.long) -> c.long = "test" "ask_long";
"#;

/// The same program has a `long` of 32 bits on Windows and of 64 elsewhere, in structs, too.
#[test]
fn a_long_is_as_wide_as_that_of_c() {
    let src = format!(
        "{LONGS}proc main() {{
  let around(a, n, b) = t.turn(t.Around.around(1, 2147483647, 2));
  print_line($\"{{a}} {{n}} {{b}} {{t.size(t.Around.around(1, -2147483648, 3))}}\");
  print_line($\"{{t.same(-2147483648)}} {{t.same(2147483647)}} {{t.largest()}} {{t.in(-8)}} {{t.change(-2147483647)}}\");
  let got(n, m) = t.out();
  print_line($\"{{n}} {{m}} {{t.ask(proc(n) => n * 2)}}\");
}}"
    );
    let p = Project::with_library(&src);
    for target in c::targets() {
        let (size, largest) = if c::system(target) == "windows" { (12403, "4294967295") } else { (24803, "-1") };
        let out = p.run_on(target);
        let want = format!("2 -2147483647 1 {size}\n-2147483648 2147483647 {largest} 1 -2147483648\n-7 4000000000 -10\n");
        assert_eq!((out.status, &out.stdout[..]), (Some(0), &want[..]), "{target}: {}", out.stderr);
    }
}

/// A number that does not fit into 32 bits gets to C as it is, or, on Windows, ends the program: never another number.
#[test]
fn a_number_that_does_not_fit_into_a_long_ends_the_program() {
    for (call, value) in [
        ("t.same(big(2147483648))", "2147483648"),
        ("t.same(big(-2147483649))", "-2147483649"),
        ("t.usame(big(4294967296))", "4294967296"),
        ("t.usame(big(-1))", "-1"),
        ("t.turn(t.Around.around(1, big(4294967296), 2)).n", "-4294967296"),
        ("t.size(t.Around.around(1, big(4294967296), 2))", "24802"),
        ("t.in(big(4294967288))", "0"),
        ("t.change(big(4294967296))", "4294967295"),
        ("t.ask(proc(n) => 4294967296)", "4294967296"),
    ] {
        let src = format!("{LONGS}proc big(n: i64) -> i64 {{ n }}\nproc main() {{ print_line(\"before\"); print_line({call}); }}");
        let p = Project::with_library(&src);
        for target in c::targets() {
            let out = p.run_on(target);
            if c::system(target) == "windows" {
                assert_eq!((out.status, &out.stdout[..]), (Some(133), "before\n"), "{call}: {}", out.stderr);
                let says = if call.contains("ask") {
                    "a proc that C called gave a number that does not fit the type in C\n"
                } else {
                    "a number does not fit into a `long` of C, which has 32 bits on Windows\n"
                };
                assert!(out.stderr.contains(says), "{}", out.stderr);
            } else {
                assert_eq!((out.status, out.stdout), (Some(0), format!("before\n{value}\n")), "{call}: {}", out.stderr);
            }
        }
    }
}

/// `exit` in C ends the process with that status, and what the program had held back is not written (docs/FFI.md).
#[test]
fn c_ends_the_process() {
    let src = "extern \"C\" proc t.leave(status: c.int) = \"test\" \"leave\";\nproc main() { t.leave(3); print_line(\"never\"); }";
    Project::with_library(src).gives(Some(3), "", "");
}

/// Where a program for Windows looks for a DLL, and what it says when that or a function in it is not there. `main` does not begin then.
#[test]
fn a_dll_is_found_or_the_program_says_what_is_missing() {
    let Some(target) = on_windows() else {
        println!("skipped: no program for Windows runs here");
        return;
    };
    let src = "extern \"C\" proc t.same(n: c.long) -> c.long = \"my\" \"same_long\";\nproc main() { print_line(t.same(5)); }";
    let dll = library().0.join("test.dll");
    let built = |line: &str, src: &str| {
        let p = Project::new(&format!("ffi\n{line}"), src);
        let exe = p.0.path("p.exe");
        let out = p.vow(&["build", "--target", target, "-o", s(&exe)]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        (p, exe)
    };
    let run = |exe: &Path, path: Option<&Path>| {
        let mut c = c::command(target, exe);
        // `host.c` has a name of its own for it, since its own libraries are looked for in `PATH`, too.
        if let Some(path) = path {
            // The files of Linux are on the disk `Z:` there.
            let (name, disk) = if cfg!(windows) { ("PATH", "") } else { ("WINDOWS_PATH", "Z:") };
            c.env(name, format!("{disk}{}", s(path)));
        }
        run_cmd(&mut c, Duration::from_secs(60))
    };
    let missing = |out: &Out, says: &str| {
        assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(127), "", says));
    };
    // Without a line `NAME.dll`, and with one another name, also one that ASCII does not have.
    for (line, name) in
        [("", "my.dll"), ("link my windows \"mine-1.dll\"\n", "mine-1.dll"), ("link my windows \"żółć 日本.dll\"\n", "żółć 日本.dll")]
    {
        let (p, exe) = built(line, src);
        missing(&run(&exe, None), &format!("the library {name} is not there, or one that it needs\n"));
        // In `PATH`, and beside the program.
        let elsewhere = p.0.path("elsewhere ü");
        std::fs::create_dir(&elsewhere).expect("directory");
        std::fs::copy(&dll, elsewhere.join(name)).expect("copy");
        assert_eq!(run(&exe, Some(&elsewhere)).stdout, "5\n", "{name}");
        missing(&run(&exe, None), &format!("the library {name} is not there, or one that it needs\n"));
        std::fs::copy(&dll, p.0.path(name)).expect("copy");
        assert_eq!(run(&exe, None).stdout, "5\n", "{name}");
    }
    let (_p, exe) = built("link my windows \"C:/no/such/directory/my.dll\"\n", src);
    missing(&run(&exe, None), "the library C:/no/such/directory/my.dll is not there, or one that it needs\n");
    let named = c::linked(target, &dll);
    let line = format!("link my windows \"{named}\"\n");
    let (_p, exe) = built(&line, &src.replace("\"same_long\"", "\"no_such_function\""));
    missing(&run(&exe, None), &format!("the library {named} has no function no_such_function\n"));
    let (_p, exe) = built("", &src.replace("\"my\"", "\"c\"").replace("same_long", "getpid"));
    missing(&run(&exe, None), "the library ucrtbase.dll has no function getpid\n");
}

/// A file in the directory where the program is started is no library of it: anybody may have put it there. Neither an entry of `PATH` that is empty or
/// relative leads there nor a `link` without a disk, and not what a library needs itself.
#[test]
fn no_dll_comes_from_the_current_directory() {
    let Some(target) = on_windows() else {
        println!("skipped: no program for Windows runs here");
        return;
    };
    let disk = if cfg!(windows) { "" } else { "Z:" };
    let src = "extern \"C\" proc t.which() -> c.int = \"my\" \"which\";\nproc main() { print_line(t.which()); }";
    let made = TempDir::new("dlls");
    let dll = |name: &str, source: &str| {
        let file = made.path(&format!("{name}.c"));
        std::fs::write(&file, source).expect("write");
        c::shared(target, &made.path(""), name, &file, &["-O1"])
    };
    let (good, bad) = (dll("good", "int which(void) { return 1; }\n"), dll("bad", "int which(void) { return 2; }\n"));
    // Where somebody else can write, with the same names.
    let here = TempDir::new("here");
    std::fs::create_dir(here.path("lib")).expect("directory");
    std::fs::copy(&bad, here.path("my.dll")).expect("copy");
    std::fs::copy(&bad, here.path("lib/my.dll")).expect("copy");
    let run = |exe: &Path, path: &str| {
        let mut c = c::command(target, exe);
        run_cmd(c.current_dir(&here.0).env(if cfg!(windows) { "PATH" } else { "WINDOWS_PATH" }, path), Duration::from_secs(60))
    };
    let missing = |out: &Out, name: &str| {
        let says = format!("the library {name} is not there, or one that it needs\n");
        assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(127), "", &says[..]));
    };
    let built = |line: &str| {
        let p = Project::new(&format!("ffi\n{line}"), src);
        let exe = p.0.path("p.exe");
        let out = p.vow(&["build", "--target", target, "-o", s(&exe)]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        (p, exe)
    };

    let (p, exe) = built("");
    let elsewhere = p.0.path("elsewhere");
    std::fs::create_dir(&elsewhere).expect("directory");
    for path in ["", ";", ";;", ".", "lib", ".;lib;;", "/lib", "\\lib"] {
        missing(&run(&exe, path), "my.dll");
    }
    let last = format!(";.;lib;{disk}{};", s(&elsewhere));
    missing(&run(&exe, &last), "my.dll");
    std::fs::create_dir(elsewhere.join("my.dll")).expect("directory");
    missing(&run(&exe, &last), "my.dll");
    std::fs::remove_dir(elsewhere.join("my.dll")).expect("remove");
    std::fs::copy(&good, elsewhere.join("my.dll")).expect("copy");
    assert_eq!(run(&exe, &last).stdout, "1\n");

    // What a library from `PATH` needs is beside it, and not where the program was started.
    let part = dll("part", "int part(void) { return 3; }\n");
    let import = s(&part.with_extension("lib")).replace('\\', "/");
    let whole =
        format!("#pragma comment(lib, \"{import}\")\n__declspec(dllimport) int part(void);\nint which(void) {{ return part(); }}\n");
    std::fs::copy(dll("whole", &whole), elsewhere.join("my.dll")).expect("copy");
    std::fs::copy(&part, here.path("part.dll")).expect("copy");
    missing(&run(&exe, &last), "my.dll");
    std::fs::copy(&part, elsewhere.join("part.dll")).expect("copy");
    assert_eq!(run(&exe, &last).stdout, "3\n");

    // A `link` with a directory and without a disk.
    let (p, exe) = built("link my windows \"lib/my.dll\"\n");
    missing(&run(&exe, ""), "lib/my.dll");
    std::fs::create_dir(p.0.path("lib")).expect("directory");
    std::fs::copy(&good, p.0.path("lib/my.dll")).expect("copy");
    assert_eq!(run(&exe, "").stdout, "1\n");
}

/// Windows on x86-64 wants the copy of a struct at a multiple of 16: C may read it with an instruction that needs that. On ARM64 the
/// alignment of the struct is enough, and C itself gives no more.
#[test]
fn the_copy_of_a_struct_is_at_a_multiple_of_16() {
    let src = "extern \"C\" type t.Three { three(a: i64, b: i64, c: i64) }\n\
        extern \"C\" proc t.places(a: t.Three, n: c.int, b: t.Three, c: t.Three) -> i64 = \"test\" \"places\";\n\
        proc main() { let a = t.Three.three(1, 2, 3); print_line(t.places(a, 1, a, a)); }";
    Project::with_library(src).gives(Some(0), "18\n", "");
}

/// What `printf` and the others get is what they get in C, and `sscanf` writes where it is told.
#[test]
fn the_functions_with_a_format() {
    let src = r#"import "std/float.vow";
extern "C" proc t.printf(ref f: c.string, rest: c.rest, a: c.int, x: c.double, ref s: c.string, n: i64) -> c.int = "c" "printf";
extern "C" proc t.sprintf(to: c.inout(Bytes(64)), ref f: c.string, rest: c.rest, x: c.double, a: c.int) -> c.int = "c" "sprintf";
extern "C" proc t.snprintf(to: c.inout(Bytes(4)), n: c.is(4), ref f: c.string, rest: c.rest, a: c.int) -> c.int = "c" "snprintf";
extern "C" proc t.sscanf(ref s: c.string, ref f: c.string, rest: c.rest, a: c.out(c.int), x: c.out(c.double)) -> c.int = "c" "sscanf";
proc main() {
  let got(n, b) = t.sprintf(Bytes.new(64, 0), "%.1f|%d", 2.5, -7);
  print_line($"{n} {b[0]} {b[3]} {b[5]} {b[6]}");
  Bytes.drop(b);
  let got(n, b) = t.snprintf(Bytes.new(4, 9), "%d", 1234567);
  print_line($"{n} {b[2]} {b[3]}");
  Bytes.drop(b);
  let got(n, a, x) = t.sscanf("12 -0.5", "%d %lf");
  print_line($"{n} {a} {x}");
  t.printf("%d %.2f %s %lld\n", -3, 1.25, "text", 1234567890123);
}
"#;
    // The order of both outputs is not fixed.
    let out = Project::new("ffi\n", src).run();
    let mut lines: Vec<&str> = out.stdout.lines().collect();
    lines.sort_unstable();
    assert_eq!(lines, ["-3 1.25 text 1234567890123", "2 12 -0.5", "6 50 124 55 0", "7 51 0"]);
}
