//! Programs as libraries for C (docs/FFI.md): `vow build --emit obj|lib|shared`. The callers are compiled and linked by the
//! tools of the system, which so also read the files.

mod common;
use common::*;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::Duration;

const MAC: bool = cfg!(target_os = "macos");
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

fn cc() -> Command {
    let mut cc = Command::new("cc");
    cc.args(["-Wall", "-Wextra", "-Werror", "-O1", "-pthread"]);
    cc
}

fn source(name: &str) -> PathBuf {
    root().join("crates/cli/tests/library").join(name)
}

/// A directory with `src` as `all.vow`, in a package that may use `libhook.so` beside it.
fn project(src: &str) -> TempDir {
    let dir = TempDir::new("library");
    let hook = dir.path("libhook.so");
    let system = if MAC { "macos" } else { "linux" };
    std::fs::write(dir.path("vow.pkg"), format!("package t\nversion 0.1.0\nffi\nlink hook {system} \"{}\"\n", s(&hook))).expect("write");
    std::fs::write(dir.path("all.vow"), src).expect("write");
    let mut shared = cc();
    shared.args(["-shared", "-fPIC", "-o"]).arg(&hook).arg(source("hook.c"));
    if MAC {
        shared.arg(format!("-Wl,-install_name,{}", s(&hook)));
    }
    done(&mut shared);
    dir
}

/// Builds `file` in `dir` as a library; the path of what it wrote.
fn emit(dir: &TempDir, file: &str, kind: &str, options: &[&str]) -> PathBuf {
    let name = Path::new(file).file_stem().and_then(|n| n.to_str()).expect("name");
    let out = vow(&[&["build", s(&dir.path(file)), "--emit", kind], options].concat());
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    dir.path(&match kind {
        "obj" => format!("{name}.o"),
        "lib" => format!("lib{name}.a"),
        _ if MAC => format!("lib{name}.dylib"),
        _ => format!("lib{name}.so"),
    })
}

/// Compiles `main` with `library`.
fn link(dir: &TempDir, main: &Path, library: &Path, exe: &str) -> PathBuf {
    let exe = dir.path(exe);
    let mut c = cc();
    c.arg("-I").arg(dir.path("")).arg(main).arg(library);
    if dir.path("libhook.so").exists() {
        c.arg(dir.path("libhook.so"));
    }
    let out = done(c.arg(format!("-Wl,-rpath,{}", s(&dir.path("")))).arg("-o").arg(&exe));
    // The linker has nothing to say about the file.
    assert_eq!(out.stderr, "");
    exe
}

/// `main.c` with every kind of file, from both compilers.
#[test]
fn c_calls_a_library() {
    if none_here() {
        return;
    }
    let dir = project(&std::fs::read_to_string(source("all.vow")).expect("read"));
    for options in [&[][..], &["--no-opt"]] {
        for kind in ["obj", "lib", "shared"] {
            let library = emit(&dir, "all.vow", kind, options);
            let exe = link(&dir, &source("main.c"), &library, kind);
            let out = run_cmd(Command::new(exe).args(["one", "two"]).env("LIBRARY", "from C"), TIME);
            let want = "step 0\nstep 1\nstep 2\ncafé\n\nfine\n";
            assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), want, ""), "{kind} {options:?}");
        }
    }
}

/// What C does wrong and a function can see ends the process with a message. The rest is a promise.
#[test]
fn wrong_calls_end_the_process() {
    if none_here() {
        return;
    }
    let dir = project(&std::fs::read_to_string(source("all.vow")).expect("read"));
    for options in [&[][..], &["--no-opt"]] {
        let library = emit(&dir, "all.vow", "obj", options);
        let exe = link(&dir, &source("main.c"), &library, "wrong");
        let run = |what: &str| run_cmd(Command::new(&exe).arg(what), TIME);
        for (what, status, says) in [
            ("div", 133, "t.div: the caller has to make sure of `b != 0`\n"),
            ("div2", 133, "t.div: the caller has to make sure of `0 <= a`\n"),
            ("top", 133, "t.top: the caller has to make sure of `0 < vec.len(i64, s.v)`\n"),
            ("null", 133, "C gave a null pointer in place of a value\n"),
            ("text", 133, "C gave a null pointer to a text that is not empty\n"),
            ("size", 134, "out of memory\n"),
        ] {
            let out = run(what);
            assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(status), "", says), "{what}");
        }
        // The guard of the stack of each thread stops a recursion without end, whoever made it.
        for what in ["deep", "deep thread"] {
            let out = run(what);
            assert!(out.status.is_none() && !out.timed_out && out.stdout.is_empty(), "{what}: {:?} {}", out.status, out.stdout);
        }
    }
}

fn there(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|o| o.status.success())
}

/// The programs of `examples/library`. Each language is tested where its compiler is.
#[test]
fn other_languages_call_the_example() {
    if none_here() {
        return;
    }
    let example = |name: &str| root().join("examples/library").join(name);
    let want = std::fs::read_to_string(example("output.txt")).expect("read");
    let dir = TempDir::new("languages");
    std::fs::copy(example("series.vow"), dir.path("series.vow")).expect("copy");
    let says = |cmd: &mut Command| assert_eq!(done(cmd).stdout, want, "{cmd:?}");

    let shared = emit(&dir, "series.vow", "shared", &[]);
    says(&mut Command::new(link(&dir, &example("main.c"), &shared, "c-shared")));
    if there("python3") {
        says(Command::new("python3").arg(example("main.py")).arg(&shared));
        // Closed and opened again.
        let again = "import sys, ctypes, _ctypes
for _ in range(3):
    lib = ctypes.CDLL(sys.argv[1])
    lib.series_new.restype = ctypes.c_void_p
    assert lib.series_new(b'x', 1)
    _ctypes.dlclose(lib._handle)";
        done(Command::new("python3").args(["-c", again]).arg(&shared));
    }
    // The tools of the system can change it.
    if MAC {
        done(Command::new("install_name_tool").arg("-id").arg(&shared).arg(&shared));
        done(Command::new("strip").arg("-x").arg(&shared));
        done(Command::new("codesign").args(["-f", "-s", "-"]).arg(&shared));
    } else {
        let read = done(Command::new("readelf").args(["--all", "--wide"]).arg(&shared));
        assert!(read.stderr.is_empty() && read.stdout.contains("series_mean_unchecked"), "{}{}", read.stdout, read.stderr);
        done(Command::new("strip").arg("--strip-unneeded").arg(&shared));
    }
    says(&mut Command::new(link(&dir, &example("main.c"), &shared, "c-stripped")));
    std::fs::remove_file(&shared).expect("remove");
    let archive = emit(&dir, "series.vow", "lib", &[]);
    says(&mut Command::new(link(&dir, &example("main.c"), &archive, "c-static")));
    // The header is one for C++, too.
    done(cc().args(["-x", "c++", "-fsyntax-only"]).arg(dir.path("series.h")));
    let rust = dir.path("rust");
    done(
        Command::new("rustc")
            .args(["--edition", "2021", "-l", "static=series", "-L"])
            .arg(dir.path(""))
            .arg(example("main.rs"))
            .arg("-o")
            .arg(&rust),
    );
    says(&mut Command::new(rust));
    if MAC && there("swiftc") {
        let swift = dir.path("swift");
        let mut c = Command::new("swiftc");
        c.arg(example("main.swift")).arg("-import-objc-header").arg(dir.path("series.h")).arg(&archive);
        done(c.arg("-module-cache-path").arg(dir.path("modules")).arg("-o").arg(&swift));
        says(&mut Command::new(swift));
    }
}

/// Two libraries in one process have nothing to do with each other.
#[test]
fn two_libraries_in_one_process() {
    if none_here() {
        return;
    }
    let dir = TempDir::new("two");
    let main = dir.path("main.c");
    std::fs::write(dir.path("one.vow"), "export fn one.up(s: Str) -> Str { Str.push(s, '1') }").expect("write");
    std::fs::write(dir.path("two.vow"), "export fn two.up(s: Str) -> Str { Str.push(s, '2') }").expect("write");
    let c = "#include \"one.h\"\n#include \"two.h\"\n#include <stdio.h>\n#include <stdlib.h>\n
int main(void) {
    size_t n = 1;
    char *s = one_up(\"0\", 1, &n);
    for (int i = 0; i < 1000; i++) {
        char *t = i % 2 ? one_up(s, n, &n) : two_up(s, n, &n);
        free(s);
        s = t;
    }
    printf(\"%zu %.4s\\n\", n, s);
    free(s);
}\n";
    std::fs::write(&main, c).expect("write");
    let (one, two) = (emit(&dir, "one.vow", "obj", &[]), emit(&dir, "two.vow", "shared", &[]));
    let exe = dir.path("main");
    let mut c = cc();
    done(c.arg(&main).arg(one).arg(two).arg(format!("-Wl,-rpath,{}", s(&dir.path("")))).arg("-o").arg(&exe));
    let out = run_cmd(&mut Command::new(exe), TIME);
    if native() == "linux-x86_64" {
        // Both want the same place in memory, and the second says so.
        assert_eq!((out.status, &out.stdout[..]), (Some(134), ""), "{}", out.stderr);
        assert!(out.stderr.contains("one library made by Vow"), "{}", out.stderr);
    } else {
        assert_eq!((out.status, &out.stdout[..]), (Some(0), "1002 0121\n"), "{}", out.stderr);
    }
}

/// Programs that cannot be a library, and what else is in the way.
#[test]
fn what_is_no_library() {
    static TARGET: OnceLock<&str> = OnceLock::new();
    let target = TARGET.get_or_init(|| if none_here() { "macos-arm64" } else { native() });
    let refused = |src: &str, code: &str, says: &str| {
        let dir = TempDir::new("refused");
        std::fs::write(dir.path("p.vow"), src).expect("write");
        let out = vow(&["build", s(&dir.path("p.vow")), "--emit", "obj", "--target", target]);
        assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
        assert!(out.stderr.contains(&format!("error[{code}]")) && out.stderr.contains(says), "{code} {says}: {}", out.stderr);
        assert!(!dir.path("p.o").exists() && !dir.path("p.h").exists());
    };
    refused("proc main() { print_line(\"hello\"); }", "E4050", "exports none");
    refused("export fn a.b_c(n: i64) -> i64 { n }\nexport fn a_b.c(n: i64) -> i64 { n }", "E4051", "`a_b_c`");
    refused("export fn f(n: i64) -> i64 where n != 0 { n }\nexport fn f_unchecked(n: i64) -> i64 { n }", "E4051", "`p_f_unchecked`");
    refused("proc f() -> Unit { }\nexport proc g() -> Unit { spawn f(); }", "E3900", "threads");
    refused("export fn f(ghost n: i64) -> i64 { 1 }", "E3015", "ghost");

    let dir = TempDir::new("refused");
    let file = dir.path("p.vow");
    std::fs::write(&file, "export fn f(n: i64) -> i64 { n }").expect("write");
    let usage = |args: &[&str], says: &str| {
        let out = vow(&[&["build", s(&file)], args].concat());
        assert_eq!(out.status, Some(2), "{}{}", out.stdout, out.stderr);
        assert!(out.stderr.contains(says), "{says}: {}", out.stderr);
    };
    usage(&["--emit", "exe"], "unknown kind of library `exe`");
    for other in ["wasm", "web", "macos-x86_64"] {
        usage(&["--emit", "lib", "--target", other], &format!("not for {other}"));
    }
    // A header that somebody wrote stays, and the library is not written either.
    std::fs::write(dir.path("p.h"), "int mine;\n").expect("write");
    usage(&["--emit", "obj", "--target", target], "not from `vow build`");
    assert_eq!(std::fs::read_to_string(dir.path("p.h")).expect("read"), "int mine;\n");
    assert!(!dir.path("p.o").exists());
}

/// Every target gets its files on every machine, and the same ones each time.
#[test]
fn libraries_for_other_systems() {
    let dir = TempDir::new("cross");
    let src = "export proc f(n: i64) -> i64 { if n < 2 { n } else { par let a = f(n - 1), b = f(n - 2); a + b } }";
    std::fs::write(dir.path("p.vow"), src).expect("write");
    for target in ["linux-x86_64", "linux-arm64", "macos-arm64"] {
        for kind in ["obj", "lib", "shared"] {
            let read = |name: &str| {
                let out = dir.path(name);
                let built = vow(&["build", s(&dir.path("p.vow")), "--emit", kind, "--target", target, "-o", s(&out)]);
                assert_eq!(built.status, Some(0), "{target} {kind}: {}", built.stderr);
                std::fs::read(out).expect("read")
            };
            let bytes = read("a");
            let start: &[u8] = match (kind, target) {
                ("lib", _) => b"!<arch>\n",
                (_, "macos-arm64") => &[0xCF, 0xFA, 0xED, 0xFE],
                _ => b"\x7FELF",
            };
            assert!(bytes.starts_with(start), "{target} {kind}");
            assert_eq!(bytes, read("a"), "{target} {kind}");
        }
    }
}
