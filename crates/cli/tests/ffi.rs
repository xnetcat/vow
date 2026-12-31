//! Programs that call C (docs/FFI.md). The C side, `ffi/lib.c`, is compiled by the C compiler of the system, so that its
//! convention is the one that counts, and the programs run with the shared library that it makes.
// Not on Windows, where a program cannot call C yet.
#![cfg(unix)]

mod common;
use common::*;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::Duration;

/// The name of this system in a `link` line.
const SYSTEM: &str = if cfg!(target_os = "macos") { "macos" } else { "linux" };

/// The shared library of `ffi/lib.c`.
fn library() -> &'static Path {
    static LIBRARY: OnceLock<PathBuf> = OnceLock::new();
    LIBRARY.get_or_init(|| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("ffi");
        std::fs::create_dir_all(&dir).expect("directory");
        let file = dir.join("libtest.so");
        let source = root().join("crates/cli/tests/ffi/lib.c");
        // Without optimisation too much would be on the stack, and with more of it calls could disappear.
        let mut cc = Command::new("cc");
        if cfg!(target_os = "macos") {
            // One file for both processors.
            cc.args(["-arch", "arm64", "-arch", "x86_64"]);
        }
        cc.args(["-shared", "-fPIC", "-O1", "-pthread", "-o"]).arg(&file).arg(source);
        let out = run_cmd(&mut cc, Duration::from_secs(60));
        assert_eq!(out.status, Some(0), "cc: {}", out.stderr);
        file
    })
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
        Project::new(&format!("ffi\nlink test {SYSTEM} \"{}\"\n", s(library())), src)
    }

    fn vow(&self, args: &[&str]) -> Out {
        let file = self.0.path("p.vow");
        vow(&[&args[..1], &[s(&file)], &args[1..]].concat())
    }

    /// What the program does, built without and with the optimiser: the same. On a Mac with Rosetta also as a program
    /// for Intel.
    fn run(&self) -> Out {
        if rosetta() {
            let (here, there) = (self.run_on(native()), self.run_on("macos-x86_64"));
            assert_eq!((here.status, &here.stdout), (there.status, &there.stdout), "on Intel: {}", there.stderr);
            assert_eq!(here.stderr.is_empty(), there.stderr.is_empty(), "on Intel: {}", there.stderr);
            return here;
        }
        self.run_on(native())
    }

    fn run_on(&self, target: &str) -> Out {
        let run = |options: &[&str]| {
            let exe = self.0.path(&format!("{target}{}", options.len()));
            let out = self.vow(&[&["build", "--target", target, "-o", s(&exe)], options].concat());
            assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
            run_cmd(&mut Command::new(exe), Duration::from_secs(60))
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
        "proc again(me: Str) { Str.drop(me); }"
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
      match env.strings("/proc/self/cmdline") {{
        ok(names) => match names {{
          cons(me, rest) => {{ text.drop_list(rest); again(me) }},
          nil => print_line("no name"),
        }},
        error(code) => print_line("no name"),
      }}
    }},
  }}
}}
"#,
        words.join(", ")
    );
    let sum = 250 * 251 / 2;
    let rest = if starts_again { "a value\none argument\nended with 0\n" } else { "" };
    Project::new("ffi\n", &src).gives(Some(0), &format!("{sum}\n{rest}"), "");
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
#[cfg(target_os = "macos")]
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
    let out = Project::new(&format!("ffi\nlink nothing {SYSTEM} \"{}\"\n", s(library())), src).run();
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
                "{s}\n{constants}\nextern \"C\" proc t.f({params}) -> c.long = \"c\" \"getpid\";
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
                "{s}\n{constants}\nextern \"C\" proc t.f({params}) = \"c\" \"getpid\";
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
        "extern \"C\" proc t.set(ref from: Bytes(t.SIZE), to: c.inout(Bytes(n)), n: c.size) -> c.long where n <= LIMIT = \"c\" \"getpid\";";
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
    let sized = "extern \"C\" proc t.fill(m: c.size, b: c.inout(Bytes(m))) -> c.long = \"c\" \"getpid\";";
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
    let (mut c, mut vow, mut main, mut expected) = (String::new(), String::new(), String::new(), String::new());
    let (mut plain, mut cases) = (String::new(), 0);
    for (name, in_c, min, max) in types {
        // `rest` is in the bits that do not count.
        c += &format!(
            "typedef {in_c} T_{name}; typedef struct {{ T_{name} a, b, c; }} S_{name}; typedef T_{name} (*F_{name})(T_{name}, T_{name});
T_{name} one_{name}(long long v, long long rest) {{ return (T_{name})(v + rest); }}
T_{name} two_{name}(long long v, long long rest, T_{name} *o, T_{name} *io) {{ T_{name} was = *io; *o = *io = (T_{name})(v + rest); return was; }}
S_{name} three_{name}(S_{name} s) {{ S_{name} r = {{ s.c, s.a, s.b }}; return r; }}
long long same_{name}(T_{name} v, long long w) {{ return v == w; }}
T_{name} back_{name}(F_{name} f, long long v, long long rest) {{ return f((T_{name})(v + rest), (T_{name})v); }}\n"
        );
        vow += &format!(
            "extern \"C\" type t.S_{name} {{ s_{name}(a: c.{name}, b: c.{name}, c: c.{name}) }}
extern \"C\" proc t.one_{name}(v: c.long, rest: c.long) -> c.{name} = \"narrow\" \"one_{name}\";
extern \"C\" proc t.two_{name}(v: c.long, rest: c.long, o: c.out(c.{name}), io: c.inout(c.{name})) -> c.{name} = \"narrow\" \"two_{name}\";
extern \"C\" proc t.three_{name}(s: t.S_{name}) -> t.S_{name} = \"narrow\" \"three_{name}\";
extern \"C\" proc t.same_{name}(v: c.{name}, w: c.long) -> c.long = \"narrow\" \"same_{name}\";
extern \"C\" proc t.back_{name}(f: proc(a: c.{name}, b: c.{name}) -> c.{name}, v: c.long, rest: c.long) -> c.{name} = \"narrow\" \"back_{name}\";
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
        let library = dir.path(&format!("libnarrow{level}.so"));
        let mut cc = Command::new("cc");
        if cfg!(target_os = "macos") {
            cc.args(["-arch", "arm64", "-arch", "x86_64"]);
        }
        cc.args(["-shared", "-fPIC", level, "-o"]).arg(&library).arg(dir.path("narrow.c"));
        let out = run_cmd(&mut cc, Duration::from_secs(60));
        assert_eq!(out.status, Some(0), "cc: {}", out.stderr);
        let lines = format!("ffi\nlink narrow {SYSTEM} \"{}\"\n", s(&library));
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
    std::fs::write(dir.path("vow.pkg"), blocks[0]).expect("write");
    std::fs::write(dir.path("count.vow"), blocks[1]).expect("write");
    let out = vow(&["run", s(&dir.path("count.vow"))]);
    assert_eq!((out.status, &out.stderr[..]), (Some(0), ""));
    assert_eq!(blocks[2], format!("$ vow run count.vow\n{}", out.stdout));
    let out = vow(&["check", s(&dir.path("count.vow"))]);
    let lines = |s: &str| s.lines().skip_while(|l| !l.starts_with("assumed")).map(str::to_string).collect::<Vec<_>>();
    assert_eq!(lines(blocks[3]), lines(&out.stdout));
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
    let library = dir.path("libthrow.so");
    let out =
        run_cmd(Command::new("c++").args(["-shared", "-fPIC", "-o"]).arg(&library).arg(dir.path("throw.cpp")), Duration::from_secs(60));
    assert_eq!(out.status, Some(0), "c++: {}", out.stderr);
    let src = r#"
extern "C" proc t.thrower() = "throw" "thrower";
extern "C" proc t.catches(f: proc(none: c.int) -> Unit) -> c.int = "throw" "catches";
proc through(none: i64) -> Unit { t.thrower(); }
proc main() -> i64 { print_line("before"); let n = t.catches(through); print_line("after"); n }
"#;
    let out = Project::new(&format!("ffi\nlink throw {SYSTEM} \"{}\"\n", s(&library)), src).run();
    assert!(out.status.is_none() && !out.stdout.contains("after"), "{:?} {}", out.status, out.stdout);
    assert!(out.stderr.contains("terminat"), "{}", out.stderr);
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
    if SYSTEM == "linux" {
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
    let out = build("windows-x86_64");
    assert!(out.status == Some(1) && out.stderr.contains("error[E4070]"), "{}", out.stderr);
    let out = build("freebsd-x86_64");
    let said = "error[E3900]: `t.abs` is a function of C, and a program for FreeBSD cannot call C yet";
    assert!(out.status == Some(1) && out.stderr.contains(said), "{}", out.stderr);
    for target in ["linux-x86_64", "linux-arm64", "macos-arm64", "macos-x86_64"] {
        let out = build(target);
        assert_eq!(out.status, Some(0), "{target}: {}", out.stderr);
    }
}

/// What C holds back is written once: a process that could not become the other program ends without it.
#[test]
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
    Project::new("ffi\n", src).gives(Some(0), "2\n2\nheld back\n", "");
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
