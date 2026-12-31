//! What an `export` takes from C and gives to it besides numbers and texts (docs/FFI.md, "Calling Vow from C"): structs, arrays,
//! results in parts, values that C only holds, and functions of C. The callers are compiled by the C compiler of the system, so it says
//! what the calling convention is. `library.rs` has the tests of libraries as such.

mod common;
use common::*;

use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::Duration;

const TIME: Duration = Duration::from_secs(120);

/// A Mac with a processor of Intel has no libraries.
fn none_here() -> bool {
    native() == "macos-x86_64"
}

fn done(cmd: &mut Command) -> Out {
    let out = run_cmd(cmd, TIME);
    assert_eq!(out.status, Some(0), "{cmd:?}: {}{}", out.stdout, out.stderr);
    out
}

fn source(name: &str) -> PathBuf {
    root().join("crates/cli/tests/library").join(name)
}

/// The targets whose libraries run here.
fn targets() -> impl Iterator<Item = &'static str> {
    c::targets().into_iter().filter(|t| *t != "macos-x86_64")
}

/// The object file of `file` in `dir`, with its header beside it.
fn emit(target: &str, dir: &TempDir, file: &str, options: &[&str]) -> PathBuf {
    let out = vow(&[&["build", s(&dir.path(file)), "--emit", "obj", "--target", target], options].concat());
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    c::emitted(target, &dir.path(""), file.strip_suffix(".vow").expect("a program"), "obj")
}

fn compile(target: &str, dir: &TempDir, main: &Path, object: &Path, exe: &str, options: &[&str]) -> PathBuf {
    c::program(target, &dir.path(""), exe, &[main, object], options)
}

/// Whether the compiler has this `-fsanitize` with its library, and programs with it run here as `run` starts them.
fn sanitizes(dir: &TempDir, option: &str, run: &dyn Fn(&Path) -> Command) -> bool {
    let (c, exe) = (dir.path("empty.c"), dir.path("empty"));
    std::fs::write(&c, "int main(void) { return 0; }\n").expect("write");
    let built = Command::new("cc").arg(option).arg(&c).arg("-o").arg(&exe).output();
    built.is_ok_and(|o| o.status.success()) && run(&exe).output().is_ok_and(|o| o.status.success())
}

/// `geo.c` with what every kind of value looks like in C, from both compilers. Its arrays end and start where the memory does.
#[test]
fn every_kind_of_value() {
    for target in targets() {
        let dir = TempDir::new("geo");
        std::fs::copy(source("geo.vow"), dir.path("geo.vow")).expect("copy");
        let want = std::fs::read_to_string(source("geo.txt")).expect("read");
        let checked = ["-O2", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"];
        let sanitizers = target == native() && !cfg!(windows) && sanitizes(&dir, checked[2], &|exe| Command::new(exe));
        for options in [&[][..], &["--no-opt"], &["--cpu", if target == native() { "native" } else { "avx2" }]] {
            let object = emit(target, &dir, "geo.vow", options);
            for c in [&["-O0"][..], &["-O2"], &checked] {
                if c.len() > 1 && !sanitizers {
                    continue;
                }
                let exe = compile(target, &dir, &source("geo.c"), &object, "geo", c);
                let out = run_cmd(&mut c::command(target, &exe), TIME);
                assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), &want[..], ""), "{options:?} {c:?}");
            }
        }
        // The header is one for C++, and for C before `_Static_assert`.
        for language in [&["-x", "c++", "-std=c++98"][..], &["-x", "c++", "-std=c++17"], &["-x", "c", "-std=c99"], &["-x", "c", "-std=c11"]]
        {
            let mut cc = Command::new(if cfg!(windows) { "clang" } else { "cc" });
            done(cc.args(["-Wall", "-Wextra", "-Werror", "-fsyntax-only"]).args(language).arg(dir.path("geo.h")));
        }
    }
}

/// A library whose constants are pages of its file, and which works on arrays of C, so that its code does not ask whether an address is in
/// its own memory. Threads of C use both, with an array from the heap and one on the stack.
#[test]
fn a_large_table_and_arrays_of_c() {
    if none_here() {
        return;
    }
    let dir = TempDir::new("table-array");
    let numbers: Vec<String> = (0..20_000).map(|i| (i * 7919 % 100_003).to_string()).collect();
    let words: Vec<String> = (0..1000).map(|i| format!("\"word {i}\"")).collect();
    let src = format!(
        "import \"std/vec.vow\";
extern \"C\" proc t.len(ref s: c.string) -> c.ulong = \"c\" \"strlen\";
const BIG: vec.Table(i64, _) = [{}];
const WORDS: vec.Table(Str, _) = [{}];
export proc sum(n: i64, ref a: Array(i64, n)) -> i64 {{
  for i in 0..n with s: i64 = 0 {{ s +% (if a[i] in 0..20000 {{ BIG[a[i]] }} else {{ -1 }}) }}
}}
export proc fill(n: i64, a: Array(i64, n), from: i64) -> Array(i64, n) {{
  for i in 0..n with a: Array(i64, n) = a {{ let k = from +% i; Array.set(a, i, if k in 0..20000 {{ BIG[k] }} else {{ -1 }}) }}
}}
export proc length(i: i64) -> i64 where i in 0..1000 {{ t.len(WORDS[i]) }}
",
        numbers.join(", "),
        words.join(", ")
    );
    std::fs::write(dir.path("vow.pkg"), "package t\nversion 0.1.0\nffi\n").expect("write");
    std::fs::write(dir.path("big.vow"), src).expect("write");
    let main = dir.path("main.c");
    let c = r#"#include "big.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int64_t want(int64_t i) { return i < 20000 ? i * 7919 % 100003 : -1; }
static void *run(void *seed) {
    int64_t near[64], first = (intptr_t)seed * 4321, *far = malloc(30000 * sizeof *far);
    for (int turn = 0; turn < 20; turn++) {
        big_fill(64, near, first);
        big_fill(30000, far, 0);
        for (int64_t i = 0; i < 64; i++) if (near[i] != want(first + i)) return "near";
        for (int64_t i = 0; i < 30000; i++) if (far[i] != want(i)) return "far";
        int64_t sum = 0;
        for (int64_t i = 0; i < 30000; i++) { sum += want(i); far[i] = i; }
        if (big_sum(30000, far) != sum) return "sum";
        for (int64_t i = 0; i < 1000; i++) {
            char word[16];
            if (big_length(i) != snprintf(word, sizeof word, "word %d", (int)i)) return "length";
        }
    }
    free(far);
    return NULL;
}
int main(void) {
    pthread_t threads[4];
    for (int i = 0; i < 4; i++) pthread_create(&threads[i], NULL, run, (void *)(intptr_t)i);
    for (int i = 0; i < 4; i++) {
        void *wrong;
        pthread_join(threads[i], &wrong);
        if (wrong) { puts(wrong); return 1; }
    }
    puts("fine");
}
"#;
    std::fs::write(&main, c).expect("write");
    for target in targets() {
        for options in [&[][..], &["--no-opt"], &["--no-simd"]] {
            let object = emit(target, &dir, "big.vow", options);
            let out = run_cmd(&mut c::command(target, &compile(target, &dir, &main, &object, "main", &["-O1"])), TIME);
            assert_eq!((out.status, &out.stdout.replace('\r', "")[..], &out.stderr[..]), (Some(0), "fine\n", ""), "{target} {options:?}");
        }
    }
}

/// What C does wrong and a function can see ends the process with a message.
#[test]
fn wrong_values_end_the_process() {
    for target in targets() {
        let dir = TempDir::new("geo-wrong");
        std::fs::copy(source("geo.vow"), dir.path("geo.vow")).expect("copy");
        let gone = |f: &str, p: &str, ty: &str| format!("geo.{f}: `{p}` is no `{ty}`, or one that a function took or is working with\n");
        let shared = |f: &str, p: &str| {
            format!("geo.{f}: `{p}` shares memory with another array or with the library, and one of the two is changed\n")
        };
        let other = |f: &str, p: &str| format!("geo.{f}: the function gave another array back than the one that C lent for `{p}`\n");
        let kept = "an array that C lent cannot be freed, and a function has to give it back\n".to_string();
        let path = "geo.Path";
        let all = [
            ("range", "geo.mix: what C gave for `r` is no `geo.Range`\n".to_string()),
            ("odd number", "geo.even: what C gave for `e` is no `Even`\n".into()),
            ("even", "geo.mix: what C gave for `b` is no `geo.Big`\n".into()),
            ("small", "geo.small: the caller has to make sure of `n < 100`\n".into()),
            ("null point", "geo.length: C gave a null pointer for `p`\n".into()),
            ("negative", "geo.sum: no array has the length of `a`\n".into()),
            ("huge", "geo.sum: no array has the length of `a`\n".into()),
            ("null array", "geo.sum: C gave a null pointer for `a`\n".into()),
            ("odd", "geo.check: what the function of C for `give` gave is no `Even`\n".into()),
            ("null function", "geo.check: C gave a null pointer for `give`\n".into()),
            ("odd element", "geo.evens: what C gave for `a` is no `Array(Even, n)`\n".into()),
            ("taken inside", "geo.free: `p` is lent to a function that has not returned yet\n".into()),
            ("changed inside", "geo.push: `path` is lent to a function that has not returned yet\n".into()),
            ("array changed inside", shared("fill", "a")),
            ("array read inside", shared("sum", "a")),
            ("overlap", shared("add_to", "b")),
            ("array read twice inside", shared("sum", "a")),
            ("in the library", shared("fill", "a")),
            ("overlap of a byte", shared("mask", "b")),
            ("overlap of a byte at the end", shared("mask", "b")),
            ("overlap of two kinds", shared("mask", "c")),
            ("used while it is changed", gone("points", "p", path)),
            ("freed inside", "free of vec.Vec(i64): a function has not returned yet to which the value is lent\n".into()),
            ("wrapped", "size of vec.Vec(i64): C gave no `vec.Vec(i64)`, or one that a function took or is working with\n".into()),
            ("swap", other("swap", "a")),
            ("lose", kept.clone()),
            ("lose nothing", kept.clone()),
            ("text of an array", kept),
            ("empty", "geo.pop: the caller has to make sure of `0 < vec.len(geo.Point, path.points)`\n".into()),
            ("null result", "geo.pop: C gave a null pointer for `left`\n".into()),
            ("twice", gone("free", "p", path)),
            ("same", gone("joined", "b", path)),
            ("same lent", gone("joined", "c", path)),
            ("type", gone("free", "p", path)),
            ("garbage", gone("free", "p", path)),
            ("odd pointer", gone("free", "p", path)),
            ("null", gone("free", "p", path)),
            ("freed vector", "size of vec.Vec(i64): C gave no `vec.Vec(i64)`, or one that a function took or is working with\n".into()),
        ];
        let c = std::fs::read_to_string(source("geo.c")).expect("read");
        assert_eq!(c.matches("    WRONG(\"").count(), all.len(), "each case of `geo.c` is here");
        for options in [&[][..], &["--no-opt"]] {
            let object = emit(target, &dir, "geo.vow", options);
            let exe = compile(target, &dir, &source("geo.c"), &object, "wrong", &["-O1"]);
            for (what, says) in &all {
                let out = run_cmd(c::command(target, &exe).arg(what), TIME);
                assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(133), "", &says[..]), "{what} {options:?}");
            }
        }
    }
}

/// Eight threads of C in one library, which is loaded and closed three times. One more thread ends after it was closed.
#[test]
fn threads_of_c() {
    for target in targets() {
        let dir = TempDir::new("geo-threads");
        std::fs::copy(source("geo.vow"), dir.path("geo.vow")).expect("copy");
        // The sanitizer for threads does not find room everywhere that a program may be.
        let still = |exe: &Path| {
            let mut cmd = Command::new(if cfg!(target_os = "linux") { "setarch" } else { "env" });
            if cfg!(target_os = "linux") {
                cmd.arg("-R");
            }
            cmd.arg(exe);
            cmd
        };
        let sanitizers = target == native() && !cfg!(windows) && sanitizes(&dir, "-fsanitize=thread", &still);
        for options in [&[][..], &["--no-opt"]] {
            let out = vow(&[&["build", s(&dir.path("geo.vow")), "--emit", "shared", "--target", target], options].concat());
            assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
            let library = c::emitted(target, &dir.path(""), "geo", "shared");
            for how in [&["-O2"][..], &["-O1", "-g", "-fsanitize=thread"]] {
                let sanitized = how.len() > 1;
                if sanitized && !sanitizers {
                    continue;
                }
                let files = [&source("threads.c"), Path::new("-ldl")];
                let exe = c::program(target, &dir.path(""), "threads", &files[..if c::system(target) == "linux" { 2 } else { 1 }], how);
                let mut run = if sanitized { still(&exe) } else { c::command(target, &exe) };
                let out = run_cmd(run.arg(&library), TIME);
                assert_eq!(
                    (out.status, &out.stdout[..], &out.stderr[..]),
                    (Some(0), &"12000 12000\n".repeat(3)[..], ""),
                    "{options:?} {how:?}"
                );
            }
        }
    }
}

/// `curve.vow` of docs/FFI.md with its program in C, as they stand there.
#[test]
fn the_example_of_the_guide() {
    for target in targets() {
        let guide = std::fs::read_to_string(root().join("docs/FFI.md")).expect("read");
        let part = &guide[guide.find("`curve.vow` has").expect("the example")..];
        let mut blocks = ["vow", "c", "text"].map(|language| {
            let from = &part[part.find(&format!("```{language}\n")).expect("a block") + language.len() + 4..];
            from[..from.find("```").expect("its end")].to_string()
        });
        let want = std::mem::take(&mut blocks[2]);
        let dir = TempDir::new("curve");
        std::fs::write(dir.path("curve.vow"), &blocks[0]).expect("write");
        std::fs::write(dir.path("main.c"), &blocks[1]).expect("write");
        let object = emit(target, &dir, "curve.vow", &[]);
        let exe = compile(target, &dir, &dir.path("main.c"), &object, "main", &["-O2"]);
        let out = run_cmd(&mut c::command(target, &exe), TIME);
        assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), &want[..], ""));
    }
}

/// What no `export` for C can be, with the reason.
#[test]
fn what_c_cannot_have() {
    let types = "import \"std/vec.vow\";\nimport \"std/ptr.vow\";\nimport \"std/u8.vow\";\n\
                 type t.Gap { gap(a: u8, b: i64, c: u8) }\ntype t.Two { a, b }\ntype t.Odd { odd(n: i64, ghost p: Eq(i64, n, n * 1)) }\n\
                 type t.Held : Own { held(n: i64) } derive (free)\ntype t.Kept(n: i64) : Own { kept(a: Array(i64, n), b: Array(i64, n)) }\n";
    let cases = [
        ("fn t.f(n: i64, ref a: Array(t.Gap, n)) -> i64 { n }", "E3055", "the fields of a `t.Gap` are in other places than in C"),
        (
            "fn t.f(a: t.Two) -> i64 { 1 }",
            "E3015",
            "C has no `t.Two`, only numbers, `Bool` and types with one constructor whose values may be copied",
        ),
        ("fn t.f(a: t.Odd) -> i64 { 1 }", "E3015", "nothing can test `Eq(i64, n, n * 1)` for a `t.Odd` from C"),
        (
            "fn t.f(n: i64, a: Array(i64, n)) -> i64 { Array.drop(a); 1 }",
            "E3055",
            "`a` is memory of C, which the function cannot keep or free, and it is no part of the result",
        ),
        ("fn t.f(n: i64, ref a: Array(t.Held, n)) -> i64 { n }", "", "t.Held"),
        (
            "proc t.f(f: (i: i64) -> i64) -> i64 { f(1) }",
            "E3015",
            "a function of C can do anything, so it is a `proc(..)` and no function without effects",
        ),
        (
            "proc t.f(f: proc(s: Str) -> i64) -> i64 { f(\"\") }",
            "E3015",
            "a function of C can get numbers, `Bool`, structs and a `ref Str`, and `s` is something else",
        ),
        (
            "proc t.f(f: proc(n: i64) -> Str) -> i64 { let s = f(1); Str.drop(s); 1 }",
            "E3015",
            "a function of C can give a number, a `Bool`, a struct or nothing",
        ),
        ("proc t.f(f: proc(n: i64, ref v: vec.Vec(i64)) -> i64) -> i64 { 1 }", "E3015", "and `v` is something else"),
        (
            "fn t.f(p: ptr.Parts(t.Held)) -> i64 { let parts(h) = p; let held(n) = h; n }",
            "E3015",
            "which is only for the result of a function",
        ),
        (
            "fn t.f(v: vec.Vec(i64)) -> ptr.Parts(Str) { vec.drop(v); ptr.Parts.parts(\"\") }",
            "E3015",
            "`Str` has no parts: `ptr.Parts` takes a type with one constructor",
        ),
        ("proc t.f(n: i64, f: proc(k: i64, ghost p: Eq(Bool, 0 < k, true)) -> i64) -> i64 { 1 }", "E3015", "C proves nothing"),
    ];
    // The addresses of a program with an axiom are tested, which is not possible for memory of C, whichever way it comes in.
    let axiom = [
        ("export fn t.f(n: i64, ref a: Array(i64, n)) -> i64 { Array.len(a) }", "which it would for `a`"),
        ("export fn t.f(n: i64, a: Bytes(n)) -> Bytes(n) { a }", "in place of an array, a `Str`"),
        ("export fn t.f(ref p: ptr.To(i64)) -> i64 { match p { to(n) => n } }", "which it would for `p`"),
        ("export fn t.f(p: ptr.To(i64)) -> ptr.To(i64) { p }", "in place of a `ptr.To(T)`, a `T`"),
        ("export fn t.f(n: i64) -> ptr.Parts(t.Gap) { ptr.Parts.parts(t.Gap.gap(1, n, 2)) }", "which it would for `b` of the result"),
        (
            "export fn t.g(n: i64) -> i64 { n }\nexport fn t.f(n: i64) -> ptr.Parts(t.New) { ptr.Parts.parts(t.New.new(ptr.To.to(n))) }",
            "`export t.f`: a",
        ),
    ];
    let axiom = axiom.map(|(f, says)| {
        (format!("type t.New : Own {{ new(p: ptr.To(i64)) }}\naxiom t.a: (n: i64) -> Eq(Bool, n < n, false);\n{f}\n"), "E3015", says)
    });
    let cases = cases.iter().map(|(f, code, says)| (format!("export {f}\n"), code, says));
    static TARGET: OnceLock<&str> = OnceLock::new();
    let target = TARGET.get_or_init(|| if none_here() { "macos-arm64" } else { native() });
    for (f, code, says) in cases.chain(axiom.iter().map(|(f, code, says)| (f.clone(), code, says))) {
        let dir = TempDir::new("no-export");
        std::fs::write(dir.path("t.vow"), format!("{types}{f}")).expect("write");
        let out = vow(&["build", s(&dir.path("t.vow")), "--emit", "obj", "--target", target]);
        assert_eq!(out.status, Some(1), "{f}: {}{}", out.stdout, out.stderr);
        assert!(out.stderr.contains(*code) && out.stderr.contains(*says), "{f}: {}", out.stderr);
        assert!(!c::emitted(target, &dir.path(""), "t", "obj").exists() && !dir.path("t.h").exists(), "{f}");
    }
    // Without memory of C it is a library, and has its tests.
    if none_here() {
        return;
    }
    for target in targets() {
        let dir = TempDir::new("axiom");
        let fine = "axiom t.a: (n: i64, k: i64) -> Eq(Bool, 0 <= k && k < n, true);\n\
                    fn t.get(n: i64, ref a: Array(i64, n), k: i64) -> i64 { let h = t.a(n, k); a[k] }\n\
                    export fn t.f(k: i64) -> ptr.Parts(t.One) { let a = Array.new(4, 7); let r = t.get(4, a, k); Array.drop(a); ptr.Parts.parts(t.One.one(r)) }\n";
        std::fs::write(dir.path("t.vow"), format!("{types}type t.One {{ one(a: i64) }}\n{fine}")).expect("write");
        let out = vow(&["build", s(&dir.path("t.vow")), "--emit", "obj", "--target", target]);
        assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
        let c = "#include \"t.h\"\n#include <stdio.h>\nint main(int n, char **v) { (void)v; printf(\"%ld\\n\", (long)t_f(n > 1 ? -1000000000 : 2)); }\n";
        std::fs::write(dir.path("main.c"), c).expect("write");
        let exe = compile(target, &dir, &dir.path("main.c"), &c::emitted(target, &dir.path(""), "t", "obj"), "main", &[]);
        assert_eq!(done(&mut c::command(target, &exe)).stdout, "7\n");
        let out = c::command(target, &exe).arg("far").output().expect("run");
        // An instruction that stops the program, and no access.
        match (c::system(target), cfg!(windows)) {
            ("windows", true) => assert_eq!(out.status.code(), Some(0xC000_0409_u32 as i32)),
            ("windows", false) => assert_eq!(String::from_utf8_lossy(&out.stderr), "host: int 29h with 7\n"),
            #[cfg(unix)]
            _ => assert!([4, 5].contains(&std::os::unix::process::ExitStatusExt::signal(&out.status).unwrap_or(0)), "{:?}", out.status),
            #[cfg(not(unix))]
            _ => unreachable!("a target of another system"),
        }
    }
}

/// A result in parts of which nothing is left, and one with a new value behind a pointer.
#[test]
fn a_result_without_parts() {
    for target in targets() {
        let dir = TempDir::new("no-parts");
        let vow_source = "import \"std/ptr.vow\";\ntype t.None : Own { none }\ntype t.Ghost : Own { ghost_(ghost n: i64) }\n\
                      type t.New : Own { new(p: ptr.To(i64), a: i64, b: i64) }\n\
                      export fn t.unit() -> ptr.Parts(Unit) { ptr.Parts.parts(Unit.unit) }\n\
                      export fn t.none() -> ptr.Parts(t.None) { ptr.Parts.parts(t.None.none) }\n\
                      export fn t.ghost_() -> ptr.Parts(t.Ghost) { ptr.Parts.parts(t.Ghost.ghost_(1)) }\n\
                      export fn t.new(n: i64) -> ptr.Parts(t.New) { ptr.Parts.parts(t.New.new(ptr.To.to(n), i64.xor(n, 1), i64.xor(n, 2))) }\n";
        std::fs::write(dir.path("t.vow"), vow_source).expect("write");
        let object = emit(target, &dir, "t.vow", &[]);
        let header = std::fs::read_to_string(dir.path("t.h")).expect("read");
        for name in ["unit", "none", "ghost_"] {
            assert!(header.contains(&format!("\nvoid t_{name}(void);\n")), "{header}");
        }
        // A new `ptr.To` is never what the function returns.
        assert!(header.contains("\nint64_t t_new(int64_t n, int64_t *p, int64_t *b);\n"), "{header}");
        let c = "#include \"t.h\"\n#include <stdio.h>\nint main(void) {\n    int64_t p, b;\n    t_unit(); t_none(); t_ghost_();\n\
             \x20   int64_t a = t_new(8, &p, &b);\n    printf(\"%d %d %d\\n\", (int)a, (int)p, (int)b);\n}\n";
        std::fs::write(dir.path("main.c"), c).expect("write");
        let exe = compile(target, &dir, &dir.path("main.c"), &object, "main", &["-O2"]);
        assert_eq!(done(&mut c::command(target, &exe)).stdout, "9 8 10\n");
    }
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 8) % n
    }
}

/// A number of C: its name in Vow and in C.
const NUMBERS: [(&str, &str); 10] = [
    ("i64", "int64_t"),
    ("f64", "double"),
    ("Bool", "bool"),
    ("u8", "uint8_t"),
    ("i8", "int8_t"),
    ("u16", "uint16_t"),
    ("i16", "int16_t"),
    ("u32", "uint32_t"),
    ("i32", "int32_t"),
    ("f32", "float"),
];
const F64: usize = 1;
const BOOL: usize = 2;
const F32: usize = 9;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Number(usize),
    Struct(usize),
}

/// Random structs, and calls with them.
struct Shapes {
    rng: Rng,
    structs: Vec<Vec<Kind>>,
}

impl Shapes {
    fn kind(&mut self) -> Kind {
        if !self.structs.is_empty() && self.rng.below(2) == 0 {
            return Kind::Struct(self.rng.below(self.structs.len() as u64) as usize);
        }
        // Often a floating point number: which of them go together in a register is most of the convention.
        let any = self.rng.below(NUMBERS.len() as u64) as usize;
        Kind::Number(if self.rng.below(2) == 0 { [F64, F32][any % 2] } else { any })
    }

    fn numbers(&self, k: Kind) -> usize {
        match k {
            Kind::Number(_) => 1,
            Kind::Struct(s) => self.structs[s].iter().map(|k| self.numbers(*k)).sum(),
        }
    }

    fn add(&mut self) {
        let fields = 1 + self.rng.below(5);
        let mut all = Vec::new();
        for _ in 0..fields {
            let k = self.kind();
            if all.iter().map(|k| self.numbers(*k)).sum::<usize>() + self.numbers(k) <= 12 {
                all.push(k);
            }
        }
        if all.is_empty() {
            all.push(Kind::Number(0));
        }
        self.structs.push(all);
    }

    fn vow(&self, k: Kind) -> String {
        match k {
            Kind::Number(n) => NUMBERS[n].0.into(),
            Kind::Struct(s) => format!("shape.S{s}"),
        }
    }

    fn c(&self, k: Kind) -> String {
        match k {
            Kind::Number(n) => NUMBERS[n].1.into(),
            Kind::Struct(s) => format!("shape_S{s}"),
        }
    }

    /// The type of a parameter and of a result, where every whole number is an `int64_t`.
    fn direct(&self, k: Kind) -> String {
        match k {
            Kind::Number(n) if ![F64, BOOL, F32].contains(&n) => "int64_t".into(),
            k => self.c(k),
        }
    }

    /// A random value, as C writes it, and each number of it with the way to it.
    fn value(&mut self, k: Kind, way: &str, leaves: &mut Vec<(String, usize, String)>) -> String {
        match k {
            Kind::Number(n) => {
                let r = self.rng.below(1 << 50) as i64;
                let text = match NUMBERS[n].0 {
                    "Bool" => (r % 2).to_string(),
                    "f64" | "f32" => format!("{}.{}", r % 100_000 - 50_000, ["0", "5", "25"][(r % 3) as usize]),
                    "i64" => (r - (1 << 49)).to_string(),
                    "u8" => (r & 0xFF).to_string(),
                    "i8" => (r & 0xFF).wrapping_sub(128).to_string(),
                    "u16" => (r & 0xFFFF).to_string(),
                    "i16" => ((r & 0xFFFF) - 32768).to_string(),
                    "u32" => format!("{}u", r & 0xFFFF_FFFF),
                    _ => ((r & 0x7FFF_FFFF) - (1 << 30)).to_string(),
                };
                let text = if n == F32 { text + "f" } else { text };
                leaves.push((way.into(), n, text.clone()));
                text
            }
            Kind::Struct(s) => {
                let fields = self.structs[s].clone();
                let all: Vec<String> = fields.iter().enumerate().map(|(i, k)| self.value(*k, &format!("{way}.f{i}"), leaves)).collect();
                format!("(shape_S{s}){{{}}}", all.join(", "))
            }
        }
    }

    /// A value of the type `k` in Vow, made of the numbers in `from`, and what each number of it is in C.
    fn made(&mut self, k: Kind, way: &str, from: &[(String, usize, String)], out: &mut Vec<(String, String)>) -> String {
        match k {
            Kind::Number(n) => {
                let same: Vec<_> = from.iter().filter(|f| f.1 == n).collect();
                if same.is_empty() {
                    let (vow, c) = match n {
                        F64 => ("1.5", "1.5"),
                        BOOL => ("true", "1"),
                        F32 => ("f32.of(2.5)", "2.5f"),
                        _ => ("77", "77"),
                    };
                    out.push((way.into(), c.into()));
                    return vow.into();
                }
                let one = same[self.rng.below(same.len() as u64) as usize];
                out.push((way.into(), one.2.clone()));
                one.0.clone()
            }
            Kind::Struct(s) => {
                let fields = self.structs[s].clone();
                let all: Vec<String> = fields.iter().enumerate().map(|(i, k)| self.made(*k, &format!("{way}.f{i}"), from, out)).collect();
                format!("shape.S{s}.s({})", all.join(", "))
            }
        }
    }
}

/// Random structs and lists of parameters, from C to Vow and from Vow to a function of C, compared with what the C compiler does.
#[test]
fn random_shapes() {
    for target in targets() {
        const STRUCTS: usize = 60;
        const CALLS: usize = 240;
        let mut g = Shapes { rng: Rng(0x5EED_CAFE), structs: Vec::new() };
        let mut vow = String::new();
        for name in ["f32", "u8", "i8", "u16", "i16", "u32", "i32"] {
            let _ = writeln!(vow, "import \"std/{name}.vow\";");
        }
        for s in 0..STRUCTS {
            g.add();
            let fields: Vec<String> = g.structs[s].iter().enumerate().map(|(i, k)| format!("f{i}: {}", g.vow(*k))).collect();
            let _ = writeln!(vow, "type shape.S{s} {{ s({}) }}", fields.join(", "));
        }
        let mut c = String::from(
        "#include \"shape.h\"\n#include <stdio.h>\n#include <stdlib.h>\n\
         static int token, bad;\nstatic void test(int fine, int call, const char *what) { if (!fine) { bad = 1; printf(\"%d: %s\\n\", call, what); } }\n",
    );
        let mut main = String::new();
        for n in 0..CALLS {
            let count = 1 + g.rng.below(11);
            let kinds: Vec<Kind> = (0..count).map(|_| g.kind()).collect();
            let ret = g.kind();
            let (mut leaves, mut wants) = (Vec::new(), Vec::new());
            let values: Vec<String> = kinds.iter().enumerate().map(|(i, k)| g.value(*k, &format!("p{i}"), &mut leaves)).collect();
            let vow_params: Vec<String> = kinds.iter().enumerate().map(|(i, k)| format!("p{i}: {}", g.vow(*k))).collect();
            let names: Vec<String> = (0..count).map(|i| format!("p{i}")).collect();
            let result = g.vow(ret);
            if n % 3 != 0 {
                let body = g.made(ret, "r", &leaves, &mut wants);
                let _ = writeln!(vow, "export fn shape.f{n}({}) -> {result} {{ {body} }}", vow_params.join(", "));
                let _ = writeln!(main, "    {{ {} r = shape_f{n}({});", g.direct(ret), values.join(", "));
            } else {
                // C gets what it gave, and gives something back.
                let mut gives = Vec::new();
                let value = g.value(ret, "r", &mut gives);
                wants.extend(gives.into_iter().map(|(way, _, v)| (way, v)));
                let p = vow_params.join(", ");
                let _ =
                    writeln!(vow, "export proc shape.f{n}({p}, run: proc({p}) -> {result}) -> {result} {{ run({}) }}", names.join(", "));
                let c_params: Vec<String> = kinds.iter().enumerate().map(|(i, k)| format!("{} p{i}", g.direct(*k))).collect();
                let _ = writeln!(
                    c,
                    "static {} back{n}(void *data, {}) {{\n    test(data == &token, {n}, \"data\");",
                    g.direct(ret),
                    c_params.join(", ")
                );
                for (way, _, v) in &leaves {
                    let _ = writeln!(c, "    test({way} == {v}, {n}, \"{way}\");");
                }
                let _ = writeln!(c, "    return {value};\n}}");
                let _ = writeln!(main, "    {{ {} r = shape_f{n}({}, back{n}, &token);", g.direct(ret), values.join(", "));
            }
            for (way, v) in wants {
                let _ = writeln!(main, "      test({way} == {v}, {n}, \"{way}\");");
            }
            main.push_str("    }\n");
        }
        let _ = write!(c, "int main(void) {{\n{main}    puts(bad ? \"bad\" : \"fine\");\n    return bad;\n}}\n");
        let dir = TempDir::new("shapes");
        std::fs::write(dir.path("shape.vow"), vow).expect("write");
        std::fs::write(dir.path("shape.c"), c).expect("write");
        for (options, how) in [(&[][..], &["-O0"][..]), (&[], &["-O2"]), (&["--no-opt"], &["-O2"])] {
            let object = emit(target, &dir, "shape.vow", options);
            let exe = compile(target, &dir, &dir.path("shape.c"), &object, "shape", how);
            let out = run_cmd(&mut c::command(target, &exe), TIME);
            assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), "fine\n", ""), "{options:?} {how:?}");
        }
    }
}

/// A `size_t` in a struct that C gives is no number of Vow from 2^63 on, wherever the struct is.
#[test]
fn a_size_that_is_no_number() {
    for target in targets() {
        let dir = TempDir::new("sizes");
        std::fs::write(dir.path("vow.pkg"), "package sz\nversion 0.1.0\nffi\n").expect("write");
        let look = "let s(k, m) = s; if k < 4 { m + k } else { 100 }";
        let vow_source = format!(
            "import \"std/ptr.vow\";\n\
         extern \"C\" type sz.S {{ s(n: c.size, m: i64) }}\nextern \"C\" type sz.T {{ t(a: c.size, b: i64, s: sz.S) }}\n\
         extern \"C\" proc sz.none(t: sz.T) = \"c\" \"abort\";\ntype sz.W {{ w(a: i64, t: sz.T) }}\n\
         fn look(s: sz.S) -> i64 {{ {look} }}\nfn inner(t: sz.T) -> i64 {{ let t(a, b, s) = t; look(s) }}\n\
         fn outer(w: sz.W) -> i64 {{ let w(a, t) = w; inner(t) }}\n\
         export proc sz.row(n: i64, ref a: Array(sz.S, n)) -> i64 {{ if 1 < n {{ look(a[1]) }} else {{ 0 }} }}\n\
         export proc sz.nested(n: i64, ref a: Array(sz.T, n)) -> i64 {{ if 1 < n {{ inner(a[1]) }} else {{ 0 }} }}\n\
         export proc sz.mixed(n: i64, a: Array(sz.W, n)) -> Array(sz.W, n) {{ a }}\n\
         export proc sz.value(w: sz.W) -> i64 {{ outer(w) }}\n\
         export proc sz.behind(ref p: ptr.To(sz.W)) -> i64 {{ match p {{ to(w) => outer(w) }} }}\n\
         export proc sz.given(give: proc(n: i64) -> sz.W) -> i64 {{ let w = give(1); outer(w) }}\n"
        );
        std::fs::write(dir.path("sz.vow"), vow_source).expect("write");
        let c = "#include \"sz.h\"\n#include <stdio.h>\n#include <stdlib.h>\n\
        static sz_W give(void *data, int64_t n) { (void)n; return *(sz_W *)data; }\n\
        int main(int argc, char **argv) {\n    size_t n = argc > 2 ? (size_t)1 << 63 : 2;\n    int64_t r = 0;\n\
        \x20   sz_S s[2] = {{1, 1}, {n, 5}};\n    sz_T t[2] = {{1, 1, s[0]}, {2, 2, s[1]}};\n    sz_W w[2] = {{1, t[0]}, {2, t[1]}};\n\
        \x20   switch (atoi(argv[1])) {\n        case 0: r = sz_row(2, s); break;\n        case 1: r = sz_nested(2, t); break;\n\
        \x20       case 2: sz_mixed(2, w); r = 7; break;\n        case 3: r = sz_value(w[1]); break;\n\
        \x20       case 4: r = sz_behind(&w[1]); break;\n        case 5: r = sz_given(give, &w[1]); break;\n    }\n\
        \x20   printf(\"%ld\\n\", (long)r);\n}\n";
        std::fs::write(dir.path("main.c"), c).expect("write");
        let one = "C gave a struct with a size of 2^63 or more\n";
        let says = [
            "sz.row: what C gave for `a` is no `Array(sz.S, n)`\n",
            "sz.nested: what C gave for `a` is no `Array(sz.T, n)`\n",
            "sz.mixed: what C gave for `a` is no `Array(sz.W, n)`\n",
            one,
            one,
            one,
        ];
        for options in [&[][..], &["--no-opt"]] {
            let object = emit(target, &dir, "sz.vow", options);
            let exe = compile(target, &dir, &dir.path("main.c"), &object, "main", &["-O1"]);
            for (k, says) in says.iter().enumerate() {
                let out = run_cmd(c::command(target, &exe).arg(k.to_string()), TIME);
                assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), "7\n", ""), "{k} {options:?}");
                let out = run_cmd(c::command(target, &exe).args([&k.to_string(), "large"]), TIME);
                assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(133), "", *says), "{k} {options:?}");
            }
        }
        let header = std::fs::read_to_string(dir.path("sz.h")).expect("read");
        assert!(header.contains("ends the process unless a makes a `Array(sz.S, n)`"), "{header}");
    }
}

/// A `long` in a struct of an `export` is one of C, whose width is that of the system, by value and through a function of C. One that does not
/// fit into 32 bits on Windows ends the process. An array of them is read in place, which it cannot be there: Vow has 64 bits in its memory.
#[test]
fn a_long_in_an_export() {
    let dir = TempDir::new("long");
    std::fs::write(dir.path("vow.pkg"), "package l\nversion 0.1.0\nffi\n").expect("write");
    let vow_source = "extern \"C\" type l.L { l(c: i64, a: c.long, b: c.ulong) }\n\
        extern \"C\" proc l.none(l: l.L) = \"c\" \"abort\";\n\
        proc weigh(l: l.L) -> i64 { let l(c, a, b) = l; a + b * 10 + c * 100 }\n\
        export proc l.sum(x: i64, l: l.L) -> i64 { x + weigh(l) }\n\
        export proc l.give(n: i64) -> l.L { l.L.l(n, n, 2) }\n\
        export proc l.ask(n: i64, f: proc(l: l.L) -> l.L) -> i64 { weigh(f(l.L.l(7, n, 0))) }\n";
    std::fs::write(dir.path("l.vow"), vow_source).expect("write");
    let c = "#include \"l.h\"\n#include <stdio.h>\n#include <string.h>\n\
        static l_L turn(void *data, l_L l) { (void)data; l_L r = {l.a, (long)l.c, 1}; return r; }\n\
        int main(int argc, char **argv) {\n    int64_t big = (int64_t)1 << 40;\n\
        \x20   if (argc > 1 && !strcmp(argv[1], \"give\")) { l_L l = l_give(big); printf(\"%d\\n\", (int64_t)l.a == big); return 0; }\n\
        \x20   if (argc > 1) { printf(\"%d\\n\", l_ask(big, turn, NULL) == big * 100 + 17); return 0; }\n\
        \x20   l_L a = {3, -1, 4000000000u}, g = l_give(-7);\n\
        \x20   printf(\"%lld %d %lld\\n\", (long long)l_sum(5, a), g.a == -7 && g.b == 2 && g.c == -7,\n\
        \x20          (long long)l_ask(-3, turn, NULL));\n}\n";
    std::fs::write(dir.path("main.c"), c).expect("write");
    for target in targets() {
        for options in [&[][..], &["--no-opt"]] {
            let object = emit(target, &dir, "l.vow", options);
            let exe = compile(target, &dir, &dir.path("main.c"), &object, "main", &["-O1"]);
            let run = |arguments: &[&str]| {
                let out = run_cmd(c::command(target, &exe).args(arguments), TIME);
                (out.status, out.stdout, out.stderr)
            };
            assert_eq!(run(&[]), (Some(0), "40000000304 1 -283\n".to_string(), String::new()), "{target} {options:?}");
            for what in ["give", "ask"] {
                let far = "a number does not fit into a `long` of C, which has 32 bits on Windows\n";
                let want = if c::system(target) == "windows" { (Some(133), "", far) } else { (Some(0), "1\n", "") };
                let (status, out, err) = run(&[what]);
                assert_eq!((status, &out[..], &err[..]), want, "{target} {what} {options:?}");
            }
        }
        let row =
            format!("{vow_source}export proc l.first(n: i64, ref a: Array(l.L, n)) -> i64 {{ if 0 < n {{ weigh(a[0]) }} else {{ 0 }} }}\n");
        std::fs::write(dir.path("row.vow"), row).expect("write");
        let out = vow(&["build", s(&dir.path("row.vow")), "--emit", "obj", "--target", target]);
        let refused = out.stderr.contains("error[E3015]") && out.stderr.contains("the fields of a `l.L` are in other places than in C");
        assert_eq!(
            (out.status, refused),
            if c::system(target) == "windows" { (Some(1), true) } else { (Some(0), false) },
            "{}",
            out.stderr
        );
    }
}

/// Names of fields and parameters that are macros in some header of C, or the name of a type, in a program that includes them all.
#[cfg(unix)]
#[test]
fn names_that_c_has() {
    if none_here() {
        return;
    }
    let target = native();
    let dir = TempDir::new("names");
    let names = ["errno", "I", "M_PI", "stdin", "stdout", "si_pid", "st_atime", "s6_addr", "sa_handler", "h_errno", "EOF", "complex", "N"];
    let fields: Vec<String> = names.iter().map(|n| format!("{n}: i64")).collect();
    let fields = fields.join(", ");
    let vow_source = format!(
        "type name.Point {{ point(x: f64) }}\ntype name.All {{ all({fields}) }}\ntype name.Held {{ held(name_Point: name.Point, name_All: i64, name_Held: i64) }}\n\
         export fn name.all(a: name.All) -> i64 {{ a.errno }}\nexport fn name.each({fields}) -> i64 {{ errno }}\n\
         export fn name.own(o: name.Held, name_Point: i64) -> i64 {{ o.name_All + name_Point }}\n\
         export proc name.back(f: proc(name_Point: i64, p: name.Point, errno: i64) -> i64) -> i64 {{ f(1, name.Point.point(2.0), 3) }}\n"
    );
    std::fs::write(dir.path("name.vow"), vow_source).expect("write");
    let object = emit(target, &dir, "name.vow", &[]);
    let mut c = String::new();
    let headers = "assert complex ctype errno fenv float inttypes iso646 limits locale math setjmp signal stdarg stdio stdlib string time wchar wctype \
                   fcntl netdb netinet/in poll pthread pwd sched sys/mman sys/socket sys/stat sys/time sys/types sys/wait termios unistd";
    for h in headers.split_whitespace() {
        let _ = writeln!(c, "#include <{h}.h>");
    }
    c.push_str("#include \"name.h\"\nint main(void) {\n    name_All a = {7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};\n");
    c.push_str("    name_Held o = {{1}, 2, 3};\n    printf(\"%d %d\\n\", (int)name_all(a), (int)name_own(o, 5));\n}\n");
    std::fs::write(dir.path("main.c"), &c).expect("write");
    let exe = compile(target, &dir, &dir.path("main.c"), &object, "main", &["-D_GNU_SOURCE"]);
    assert_eq!(done(&mut c::command(target, &exe)).stdout, "7 7\n");
    // C++ has another `<complex.h>`, and with it the names of types matter.
    std::fs::write(dir.path("main.cc"), c.replace("#include <complex.h>\n", "")).expect("write");
    let mut cc = Command::new("cc");
    done(cc.args(["-Wall", "-Wextra", "-Werror", "-fsyntax-only", "-x", "c++"]).arg(dir.path("main.cc")));
}

/// What a result is in C can be seen at the export: `ptr.Parts`, or an array that has to come back. No other export changes it.
#[cfg(unix)]
#[test]
fn a_result_has_parts_if_the_export_says_so() {
    if none_here() {
        return;
    }
    let target = native();
    let dir = TempDir::new("parts");
    let types = "import \"std/vec.vow\";\nimport \"std/ptr.vow\";\ntype t.P : Own { p(v: vec.Vec(i64), closed: Bool) }\ntype t.W : Own { w(v: vec.Vec(i64)) }\n";
    let wrap = "export fn t.wrap(v: vec.Vec(i64)) -> t.W { t.W.w(v) }\nexport fn t.path(v: vec.Vec(i64), closed: Bool) -> t.P { t.P.p(v, closed) }\n";
    let parts = "export fn t.parts(v: vec.Vec(i64), closed: Bool) -> ptr.Parts(t.P) { ptr.Parts.parts(t.P.p(v, closed)) }\n";
    for more in ["", parts] {
        std::fs::write(dir.path("t.vow"), format!("{types}{wrap}{more}")).expect("write");
        emit(target, &dir, "t.vow", &[]);
        let header = std::fs::read_to_string(dir.path("t.h")).expect("read");
        for prototype in ["\nt_W *t_wrap(t_vec_Vec_i64 *v);\n", "\nt_P *t_path(t_vec_Vec_i64 *v, bool closed);\n"] {
            assert!(header.contains(prototype), "{prototype}{header}");
        }
        assert_eq!(header.contains("\nbool t_parts(t_vec_Vec_i64 *v, bool closed);\n"), !more.is_empty(), "{header}");
    }
}
