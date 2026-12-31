//! Programs as libraries for C (docs/FFI.md): `vow build --emit obj|lib|shared`. The callers are compiled and linked by the
//! tools of the system, which so also read the files.
// Some tests are for the tools of Unix.
#![cfg_attr(windows, allow(dead_code))]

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

/// Whether this processor has AVX2.
fn avx2() -> bool {
    #[cfg(target_arch = "x86_64")]
    return std::arch::is_x86_feature_detected!("avx2");
    #[cfg(not(target_arch = "x86_64"))]
    false
}

fn source(name: &str) -> PathBuf {
    root().join("crates/cli/tests/library").join(name)
}

/// The targets whose libraries run here.
fn targets() -> impl Iterator<Item = &'static str> {
    c::targets().into_iter().filter(|t| *t != "macos-x86_64")
}

/// The `link` line for the library `name` of `source`. A library for Windows names those that it needs without a directory.
fn beside(dir: &TempDir, name: &str, source: &Path) -> String {
    let line = c::library(&dir.path(""), name, source, &["-O1"]);
    line.replace(&c::linked("windows-x86_64", &dir.path(&format!("{name}.dll"))), &format!("{name}.dll"))
}

/// A directory with `src` as `all.vow`, in a package that may use the library `hook.c` beside it.
fn project(src: &str) -> TempDir {
    let dir = TempDir::new("library");
    let hook = beside(&dir, "hook", &source("hook.c"));
    std::fs::write(dir.path("vow.pkg"), format!("package t\nversion 0.1.0\nffi\n{hook}")).expect("write");
    std::fs::write(dir.path("all.vow"), src).expect("write");
    dir
}

/// Builds `file` in `dir` as a library; the path of what it wrote.
fn emit(target: &str, dir: &TempDir, file: &str, kind: &str, options: &[&str]) -> PathBuf {
    let name = Path::new(file).file_stem().and_then(|n| n.to_str()).expect("name");
    let out = vow(&[&["build", s(&dir.path(file)), "--emit", kind, "--target", target], options].concat());
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    c::emitted(target, &dir.path(""), name, kind)
}

/// Compiles `main` with `library`.
fn link(target: &str, dir: &TempDir, main: &Path, library: &Path, exe: &str) -> PathBuf {
    let hook = dir.path(if c::system(target) == "windows" { "hook.dll" } else { "libhook.so" });
    let files = [main, library, &hook];
    c::program(target, &dir.path(""), exe, &files[..if hook.exists() { 3 } else { 2 }], &["-O1"])
}

/// `main.c` with every kind of file, from both compilers.
#[test]
fn c_calls_a_library() {
    for target in targets() {
        let dir = project(&std::fs::read_to_string(source("all.vow")).expect("read"));
        let mut all = vec![&[][..], &["--no-opt"]];
        if target == native() {
            all.push(&["--cpu", "native"]);
        } else if avx2() {
            // The programs for another system run on this processor, too.
            all.push(&["--cpu", "avx2"]);
        }
        for options in all {
            for kind in ["obj", "lib", "shared"] {
                let library = emit(target, &dir, "all.vow", kind, options);
                let exe = link(target, &dir, &source("main.c"), &library, kind);
                let out = run_cmd(c::command(target, &exe).args(["one", "two"]).env("LIBRARY", "from C"), TIME);
                let want = "step 0\nstep 1\nstep 2\ncafé\n\nfine\n";
                assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), want, ""), "{kind} {options:?}");
            }
        }
    }
}

/// What C does wrong and a function can see ends the process with a message. The rest is a promise.
#[test]
fn wrong_calls_end_the_process() {
    for target in targets() {
        let dir = project(&std::fs::read_to_string(source("all.vow")).expect("read"));
        for options in [&[][..], &["--no-opt"]] {
            let library = emit(target, &dir, "all.vow", "obj", options);
            let exe = link(target, &dir, &source("main.c"), &library, "wrong");
            let run = |what: &str| run_cmd(c::command(target, &exe).arg(what), TIME);
            for (what, status, says) in [
                ("div", 133, "t.div: the caller has to make sure of `b != 0`\n"),
                ("div2", 133, "t.div: the caller has to make sure of `0 <= a`\n"),
                ("top", 133, "t.top: the caller has to make sure of `0 < vec.len(i64, s.v)`\n"),
                ("null", 133, "t.depth: `s` is no `t.Stack`, or one that a function took or is working with\n"),
                ("text", 133, "C gave a null pointer to a text that is not empty\n"),
                ("size", 134, "out of memory\n"),
            ] {
                let out = run(what);
                assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(status), "", says), "{what}");
            }
            // The guard of the stack of each thread stops a recursion without end, whoever made it.
            for what in ["deep", "deep thread"] {
                let out = run(what);
                // `host.c` makes a signal of STATUS_STACK_OVERFLOW.
                let stopped = if cfg!(windows) { out.status == Some(0xC000_00FD_u32 as i32) } else { out.status.is_none() };
                assert!(stopped && !out.timed_out && out.stdout.is_empty(), "{what}: {:?} {}", out.status, out.stdout);
            }
        }
    }
}

fn there(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|o| o.status.success())
}

/// The programs of `examples/library`. Each language is tested where its compiler is.
#[cfg(unix)]
#[test]
fn other_languages_call_the_example() {
    if none_here() {
        return;
    }
    let target = native();
    let example = |name: &str| root().join("examples/library").join(name);
    let want = std::fs::read_to_string(example("output.txt")).expect("read");
    let dir = TempDir::new("languages");
    std::fs::copy(example("series.vow"), dir.path("series.vow")).expect("copy");
    let says = |cmd: &mut Command| assert_eq!(done(cmd).stdout, want, "{cmd:?}");

    let shared = emit(target, &dir, "series.vow", "shared", &[]);
    says(&mut c::command(target, &link(target, &dir, &example("main.c"), &shared, "c-shared")));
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
    says(&mut c::command(target, &link(target, &dir, &example("main.c"), &shared, "c-stripped")));
    std::fs::remove_file(&shared).expect("remove");
    let archive = emit(target, &dir, "series.vow", "lib", &[]);
    says(&mut c::command(target, &link(target, &dir, &example("main.c"), &archive, "c-static")));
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

/// The same with the tools of Windows: the compiler and the linker of Visual Studio, Python and Rust.
#[cfg(windows)]
#[test]
fn other_languages_call_the_example_on_windows() {
    let example = |name: &str| root().join("examples/library").join(name);
    let want = std::fs::read_to_string(example("output.txt")).expect("read");
    let dir = TempDir::new("languages");
    std::fs::copy(example("series.vow"), dir.path("series.vow")).expect("copy");
    let says = |cmd: &mut Command| assert_eq!(done(cmd).stdout.replace("\r\n", "\n"), want, "{cmd:?}");
    let studio = Path::new("C:/Program Files (x86)/Microsoft Visual Studio/Installer/vswhere.exe");
    let found = done(Command::new(studio).args(["-latest", "-products", "*", "-property", "installationPath"]));
    let tools = if cfg!(target_arch = "aarch64") { "vcvarsarm64.bat" } else { "vcvars64.bat" };
    let start = Path::new(found.stdout.trim()).join("VC/Auxiliary/Build").join(tools);
    // Every warning of the compiler and of the linker is an error.
    let cl = |arguments: &str| {
        let lines = format!("@call \"{}\" >nul\r\n@cl /nologo /W4 /WX /MD {arguments} /link /WX\r\n", start.display());
        // Not `cl.bat`: `cl` would be this file, which is in the directory where it runs.
        std::fs::write(dir.path("build.bat"), lines).expect("write");
        done(Command::new("cmd").args(["/d", "/c", "build.bat"]).current_dir(dir.path("")));
    };
    std::fs::copy(example("main.c"), dir.path("main.c")).expect("copy");
    for (kind, with) in [("obj", "series.obj"), ("lib", "series.lib"), ("shared", "series.dll.lib")] {
        for options in [&[][..], &["--no-opt"]] {
            emit(native(), &dir, "series.vow", kind, options);
            // What a program is protected with has to fit to the library, too.
            for more in ["", "/guard:cf", "/Od /Zi"] {
                cl(&format!("{more} main.c {with} /Fe{kind}.exe"));
                says(&mut Command::new(dir.path(&format!("{kind}.exe"))));
            }
        }
    }
    // The header is one for C++, too.
    std::fs::write(dir.path("header.cpp"), "#include \"series.h\"\nint main() { return 0; }\n").expect("write");
    cl("/EHsc header.cpp");
    let shared = dir.path("series.dll");
    says(Command::new("python").arg(example("main.py")).arg(&shared));
    // Closed and opened again, many times: the memory of the library does not stay behind.
    let again = "import sys, ctypes, _ctypes
for _ in range(3000):
    lib = ctypes.CDLL(sys.argv[1])
    lib.series_new.restype = ctypes.c_void_p
    assert lib.series_new(b'x', 1)
    _ctypes.FreeLibrary(lib._handle)";
    done(Command::new("python").args(["-c", again]).arg(&shared));
    let rust = dir.path("rust.exe");
    let mut rustc = Command::new("rustc");
    rustc.args(["--edition", "2021", "-l", "static=series", "-L"]).arg(dir.path("")).arg(example("main.rs"));
    done(rustc.arg("-o").arg(&rust));
    says(&mut Command::new(rust));
}

/// `windows.h` has macros with small letters. The names in a header are none of them, whichever of the two is included first.
#[cfg(windows)]
#[test]
fn a_header_goes_with_that_of_windows() {
    let dir = TempDir::new("macros");
    let src = "import \"std/ptr.vow\";\ntype t.S { s(near: i64, far: i64, small: i64, interface: i64, rad1: i64) }\n\
               export fn t.sum(p: ptr.To(t.S), hyper: i64, pascal: i64, s_addr: i64) -> i64 {\n  \
                 match p { to(s) => match s { s(a, b, c, d, e) => i64.add(hyper, i64.add(a, e)) } }\n}\n";
    std::fs::write(dir.path("t.vow"), src).expect("write");
    let object = emit(native(), &dir, "t.vow", "obj", &[]);
    for (name, first, second) in [("before", "t.h", "windows.h"), ("behind", "windows.h", "t.h")] {
        let main = format!(
            "#include <winsock2.h>\n#include <commdlg.h>\n#include \"{first}\"\n#include \"{second}\"\n#include <stdio.h>\n\
             int main(void) {{ t_S s = {{ .near_ = 1, .far_ = 2, .small_ = 3, .interface_ = 4, .rad1_ = 5 }}; printf(\"%d\\n\", (int)t_sum(&s, 10, 0, 0)); }}\n"
        );
        std::fs::write(dir.path("main.c"), main).expect("write");
        let exe = link(native(), &dir, &dir.path("main.c"), &object, name);
        assert_eq!(done(&mut Command::new(exe)).stdout, "16\n", "{name}");
    }
}

/// C can catch a full stack on Windows, with `__except`, as `ctypes` of Python does around every call. It would go on with a library that is locked for
/// ever, so the process ends with 0xC00000FD, wherever the stack ran out: in a function of Vow, in its allocator, in C that it called or in what C calls. The
/// thread may be any: a new one, one with 64 KiB, one whose stack was full once before, whether it had used the library or not, and one with little left of it. In which place of a page the
/// stack ends is different in each run. On a processor with AMX Windows needs 12 KiB there, and calls no handler if they are not kept.
#[cfg(windows)]
#[test]
fn nobody_catches_a_full_stack() {
    let dir = TempDir::new("full");
    let hook = "#include <stdint.h>\nint64_t large(int64_t n) { volatile char room[200000]; room[0] = (char)n; room[199999] = 1; return room[0] + room[199999]; }\n\
        int64_t ask(int64_t (*f)(int64_t), int64_t n) { return f(n) + 1; }\n";
    std::fs::write(dir.path("hook.c"), hook).expect("write");
    let line = beside(&dir, "hook", &dir.path("hook.c"));
    std::fs::write(dir.path("vow.pkg"), format!("package r\nversion 0.1.0\nffi\n{line}")).expect("write");
    let row = |name: &str, of: &str| {
        let fields: Vec<String> = (0..8).map(|i| format!("f{i}: {of}")).collect();
        format!("extern \"C\" type r.{name} {{ {}({}) }}\n", name.to_lowercase(), fields.join(", "))
    };
    let src = row("A", "i64")
        + &row("B", "r.A")
        + &row("C", "r.B")
        + "extern \"C\" proc r.large(n: i64) -> i64 = \"hook\" \"large\";\n\
        extern \"C\" proc r.ask(f: proc(n: i64) -> i64, n: i64) -> i64 = \"hook\" \"ask\";\n\
        proc deep(n: i64) -> i64 { if n == 0 { 1 } else { let r = deep(n + 1); if r < n { n - r } else { r - n } } }\n\
        proc big(n: i64, c: r.C) -> i64 { if n == 0 { c.f7.f7.f7 } else { let r = big(n + 1, c); if r < c.f1.f1.f1 { n - r } else { r - c.f3.f4.f5 } } }\n\
        proc text(n: i64, s: Str) -> i64 { if n == 0 { Str.drop(s); 1 } else { let r = text(n + 1, Str.concat(Str.clone(s), \"a\")); Str.drop(s); if r < n { n - r } else { r - n } } }\n\
        proc through(n: i64) -> i64 { if n == 0 { r.large(1) } else { let r = through(n + 1); let k = r.large(n); if r < k { k - r } else { r - k } } }\n\
        proc down(n: i64) -> i64 { if n == 0 { 1 } else { let k = r.large(n); let r = down(n + 1); if r < k { k - r } else { r - k } } }\n\
        proc circle(n: i64) -> i64 { if n == 0 { 1 } else { let k = r.ask(circle, n + 1); if k < n { n - k } else { k - n } } }\n\
        export proc r.deep(n: i64) -> i64 { deep(n) }\n\
        export proc r.big(n: i64, c: r.C) -> i64 { big(n, c) }\n\
        export proc r.text(n: i64) -> i64 { text(n, \"\") }\n\
        export proc r.through(n: i64) -> i64 { through(n) }\n\
        export proc r.down(n: i64) -> i64 { down(n) }\n\
        export proc r.circle(n: i64) -> i64 { circle(n) }\n\
        export fn r.one(n: i64) -> i64 { n }\n";
    std::fs::write(dir.path("r.vow"), src).expect("write");
    // The arguments: what to call, on which thread, and how many bytes further down the stack.
    let main = r#"#include "r.h"
#include <windows.h>
#include <malloc.h>
#include <stdio.h>
#include <string.h>
static const char *what, *thread;
static int more;
static r_C zero;
static DWORD caught;
static __declspec(noinline) long long again(long long n) { volatile long long k = n; return n == -1 ? 0 : again(n + 1) + k; }
static __declspec(noinline) void call(void) {
    __try {
        if (!strcmp(what, "deep")) r_deep(1);
        if (!strcmp(what, "big")) r_big(1, zero);
        if (!strcmp(what, "text")) r_text(1);
        if (!strcmp(what, "through")) r_through(1);
        if (!strcmp(what, "down")) r_down(1);
        if (!strcmp(what, "circle")) r_circle(1);
    } __except (EXCEPTION_EXECUTE_HANDLER) { caught = GetExceptionCode(); }
}
static __declspec(noinline) int until(ULONG_PTR to) {
    volatile char here = 1;
    if ((ULONG_PTR)&here <= to) { call(); return 1; }
    return until(to) + here;
}
static DWORD WINAPI run(void *none) {
    (void)none;
    if (!strcmp(thread, "used")) r_one(1);
    if (!strcmp(thread, "again") || !strcmp(thread, "used")) {
        // Or this one ends the process on a processor with AMX.
        ULONG room = 32768;
        SetThreadStackGuarantee(&room);
        __try { again(1); } __except (EXCEPTION_EXECUTE_HANDLER) { }
    }
    if (!strcmp(thread, "little")) {
        ULONG_PTR low, high;
        GetCurrentThreadStackLimits(&low, &high);
        // The struct is on the stack twice before the function of Vow begins.
        until(low + (strcmp(what, "big") ? 32 : 44) * 1024 + 8 * (ULONG_PTR)more);
    } else {
        volatile char *room = _alloca(16 + more);
        room[0] = 1;
        call();
    }
    printf("caught %lx, and goes on\n", caught);
    return 0;
}
int main(int argc, char **argv) {
    if (argc < 4) return 2;
    what = argv[1];
    thread = argv[2];
    more = atoi(argv[3]);
    if (!strcmp(thread, "main")) return (int)run(NULL);
    HANDLE t = CreateThread(NULL, strcmp(thread, "small") ? 0 : 65536, run, NULL, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
    WaitForSingleObject(t, INFINITE);
    return 0;
}
"#;
    std::fs::write(dir.path("main.c"), main).expect("write");
    let full = Some(0xC000_00FD_u32 as i32);
    for options in [&[][..], &["--no-opt"]] {
        for kind in ["obj", "shared"] {
            let library = emit(native(), &dir, "r.vow", kind, options);
            let exe = c::program(
                native(),
                &dir.path(""),
                kind,
                &[&dir.path("main.c"), &library, &dir.path("hook.dll")],
                &["-fms-extensions", "-Wno-language-extension-token"],
            );
            std::thread::scope(|s| {
                for thread in ["main", "new", "small", "again", "used", "little"] {
                    let exe = &exe;
                    s.spawn(move || {
                        for what in ["deep", "big", "text", "through", "down", "circle"] {
                            for more in (0..4096).step_by(1024 - 16) {
                                let out = run_cmd(Command::new(exe).args([what, thread, &more.to_string()]), TIME);
                                let got = (out.status, &out.stdout[..], &out.stderr[..]);
                                assert_eq!(got, (full, "", ""), "{kind} {options:?} {what} {thread} {more}");
                            }
                        }
                    });
                }
            });
        }
        let call = "import sys, ctypes\nlib = ctypes.CDLL(sys.argv[1])\ntry:\n    getattr(lib, sys.argv[2])(ctypes.c_int64(1))\nexcept OSError as e:\n    print('caught', e)\nprint('goes on')";
        for what in ["r_deep", "r_text", "r_through", "r_down", "r_circle"] {
            let out = run_cmd(Command::new("python").args(["-c", call]).arg(dir.path("r.dll")).arg(what), TIME);
            assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (full, "", ""), "ctypes {what} {options:?}");
        }
    }
}

/// A program can switch to a stack of its own, as coroutines do. A library puts no guard into it: that would stay in the memory after `free`.
#[cfg(windows)]
#[test]
fn a_stack_of_the_host_gets_no_guard() {
    let dir = TempDir::new("switch");
    std::fs::write(dir.path("s.vow"), "export fn s.one(n: i64) -> i64 { n + 1 }\n").expect("write");
    let main = r#"#include "s.h"
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
static long long got;
static void call(void) { got = s_one(6); }
int main(void) {
    enum { SIZE = 200000 };
    char *room = calloc(1, SIZE);
    ULONG_PTR low = (ULONG_PTR)room, top = (low + SIZE) & ~(ULONG_PTR)63;
    // Where Windows has the ends of the stack of this thread, as `boost::context` and others set them.
    volatile ULONG_PTR *of_thread = (ULONG_PTR *)NtCurrentTeb();
    const int fields[3] = {1, 2, 0x1478 / 8};
    const ULONG_PTR mine[3] = {top, low, low};
    ULONG_PTR old[3];
    for (int k = 0; k < 3; k++) { old[k] = of_thread[fields[k]]; of_thread[fields[k]] = mine[k]; }
#ifdef __aarch64__
    __asm__ volatile("mov x19, sp\n mov sp, %0\n blr %1\n mov sp, x19\n"
                     : : "r"(top), "r"(call) : "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13",
                         "x14", "x15", "x16", "x17", "x19", "x30", "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v16", "v17", "v18",
                         "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31", "memory", "cc");
#else
    __asm__ volatile("movq %%rsp, %%rbx\n movq %0, %%rsp\n subq $32, %%rsp\n callq *%1\n movq %%rbx, %%rsp\n"
                     : : "r"(top), "r"(call) : "rax", "rbx", "rcx", "rdx", "r8", "r9", "r10", "r11", "memory");
#endif
    for (int k = 0; k < 3; k++) of_thread[fields[k]] = old[k];
    int guards = 0;
    for (ULONG_PTR at = low; at < top; at += 4096) {
        MEMORY_BASIC_INFORMATION about;
        VirtualQuery((void *)at, &about, sizeof about);
        guards += (about.Protect & PAGE_GUARD) != 0;
    }
    printf("%lld %d\n", got, guards);
}
"#;
    std::fs::write(dir.path("main.c"), main).expect("write");
    let library = emit(native(), &dir, "s.vow", "obj", &[]);
    let exe = c::program(native(), &dir.path(""), "main", &[&dir.path("main.c"), &library], &["-O1", "-fms-extensions"]);
    assert_eq!(done(&mut Command::new(&exe)).stdout.replace('\r', ""), "7 0\n");
}

/// What a debugger, a profiler or an exception reads about the functions for C: from inside of a call, the way back to C has all registers that C keeps
/// as they were.
#[cfg(windows)]
#[test]
fn the_unwind_data_has_all_registers() {
    let dir = TempDir::new("unwind");
    let hook = r#"#include <windows.h>
#include <stdint.h>
// Back from here to the function that has `end` behind its call, and whether it finds there what it had.
int64_t walk(int64_t n) {
    CONTEXT c;
    RtlCaptureContext(&c);
#ifdef __aarch64__
    for (int k = 0; k < 40; k++) {
        DWORD64 base;
        // Behind a call the place may be that of the next function already.
        DWORD64 at = c.Pc - (c.ContextFlags & CONTEXT_UNWOUND_TO_CALL ? 4 : 0);
        PRUNTIME_FUNCTION f = RtlLookupFunctionEntry(at, &base, NULL);
        if (!f) return -1 - k;
        void *data;
        DWORD64 frame;
        RtlVirtualUnwind(UNW_FLAG_NHANDLER, base, at, f, &c, &data, &frame, NULL);
        // The function that C calls is the last one to save registers, and `x28` is one of them.
        if (c.X[28] == 0x111C) {
            int64_t wrong = 0;
            for (int i = 19; i < 29; i++) if (c.X[i] != 0x1100u + i) wrong |= 1 << (i - 19);
            for (int i = 8; i < 16; i++) if (c.V[i].Low != 0xF8u + i) wrong |= 1024 << (i - 8);
            return wrong + 1000000 * (n - 1);
        }
    }
#else
    for (int k = 0; k < 40; k++) {
        DWORD64 base;
        PRUNTIME_FUNCTION f = RtlLookupFunctionEntry(c.Rip, &base, NULL);
        if (!f) return -1 - k;
        void *data;
        DWORD64 frame;
        RtlVirtualUnwind(UNW_FLAG_NHANDLER, base, c.Rip, f, &c, &data, &frame, NULL);
        if (c.Rbx == 0x1111 && c.R12 == 0x5555) {
            int64_t wrong = 0;
            if (c.Rsi != 0x2222) wrong |= 1;
            if (c.Rdi != 0x3333) wrong |= 2;
            if (c.R13 != 0x6666) wrong |= 4;
            if (c.R14 != 0x7777) wrong |= 8;
            if (c.R15 != 0x8888) wrong |= 16;
            M128A *x = &c.Xmm6;
            for (int i = 0; i < 10; i++) if (x[i].Low != 0x100u + i || x[i].High != 0x100u + i) wrong |= 32 << i;
            return wrong + 1000000 * (n - 1);
        }
    }
#endif
    return -100;
}
"#;
    std::fs::write(dir.path("hook.c"), hook).expect("write");
    let line = beside(&dir, "hook", &dir.path("hook.c"));
    std::fs::write(dir.path("vow.pkg"), format!("package t\nversion 0.1.0\nffi\n{line}")).expect("write");
    // Numbers that live across the call, so that the program needs the registers of C.
    let src = "extern \"C\" proc t.walk(n: i64) -> i64 = \"hook\" \"walk\";\n\
        proc all(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, x: f64, y: f64) -> i64 {\n  \
          let r = t.walk(1);\n  if x <. y && a < b && b < c && c < d && d < e && e < f { r } else { 0 - 7 }\n}\n\
        export proc t.go(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, x: f64, y: f64) -> i64 { all(a, b, c, d, e, f, x, y) }\n";
    std::fs::write(dir.path("t.vow"), src).expect("write");
    // The registers have these values at the call, and the process ends before anybody misses the old ones.
    let main = r#"#include "t.h"
#include <stdio.h>
#include <stdlib.h>
static long long result;
int main(void) {
#ifdef __aarch64__
    register long long x0 __asm__("x0");
    __asm__ volatile(
        "mov x9, #0x100\n .irp k, 8, 9, 10, 11, 12, 13, 14, 15\n fmov d\\k, x9\n add x9, x9, #1\n .endr\n"
        ".irp k, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28\n mov x\\k, #(0x1100 + \\k)\n .endr\n"
        "mov x0, #1\n mov x1, #2\n mov x2, #3\n mov x3, #4\n mov x4, #5\n mov x5, #6\n fmov d0, xzr\n fmov d1, #1.0\n"
        "bl t_go\n mov x10, #0\n"
        // And they are back after it.
        ".irp k, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28\n mov x9, #(0x1100 + \\k)\n eor x9, x9, x\\k\n orr x10, x10, x9\n .endr\n"
        ".irp k, 8, 9, 10, 11, 12, 13, 14, 15\n fmov x9, d\\k\n sub x9, x9, #(0xF8 + \\k)\n orr x10, x10, x9\n .endr\n"
        "orr x0, x0, x10\n"
        : "=r"(x0) : : "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17",
          "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x30", "memory", "cc",
          "d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7", "d8", "d9", "d10", "d11", "d12", "d13", "d14", "d15");
    result = x0;
#else
    __asm__ volatile(
        "subq $96, %%rsp\n andq $-16, %%rsp\n"
        "movl $0x100, %%eax\n"
        ".irp k, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15\n movq %%rax, %%xmm\\k\n punpcklqdq %%xmm\\k, %%xmm\\k\n incq %%rax\n .endr\n"
        "movl $0x1111, %%ebx\n movl $0x2222, %%esi\n movl $0x3333, %%edi\n movl $0x5555, %%r12d\n"
        "movl $0x6666, %%r13d\n movl $0x7777, %%r14d\n movl $0x8888, %%r15d\n"
        "movq $5, 32(%%rsp)\n movq $6, 40(%%rsp)\n movq $0, 48(%%rsp)\n movabsq $0x3FF0000000000000, %%rax\n movq %%rax, 56(%%rsp)\n"
        "movl $1, %%ecx\n movl $2, %%edx\n movl $3, %%r8d\n movl $4, %%r9d\n"
        "callq t_go\n movq %%rax, %0\n"
        // And they are back after it.
        "xorl $0x1111, %%ebx\n xorl $0x2222, %%esi\n xorl $0x3333, %%edi\n xorl $0x8888, %%r15d\n"
        "orl %%esi, %%ebx\n orl %%edi, %%ebx\n orl %%r15d, %%ebx\n movl %%ebx, %%eax\n orq %%rax, %0\n"
        : "=m"(result) : : "rax", "rcx", "rdx", "r8", "r9", "r10", "r11", "memory");
#endif
    printf("%lld\n", result);
    fflush(stdout);
    _Exit(0);
}
"#;
    std::fs::write(dir.path("main.c"), main).expect("write");
    for options in [&[][..], &["--no-opt"]] {
        let library = emit(native(), &dir, "t.vow", "obj", options);
        let hook = dir.path("hook.dll");
        let exe = c::program(native(), &dir.path(""), "main", &[&dir.path("main.c"), &library, &hook], &["-O0", "-fno-omit-frame-pointer"]);
        assert_eq!(done(&mut Command::new(&exe)).stdout.trim_end(), "0", "{options:?}");
    }
}

/// An exception of C++ from a function that a library calls ends the process at the library: nobody could go on with a lock that stays closed.
#[cfg(windows)]
#[test]
fn an_exception_does_not_pass_through_a_library() {
    let dir = TempDir::new("exception");
    std::fs::write(dir.path("throw.cpp"), "extern \"C\" void thrower(void) { throw 1; }\n").expect("write");
    let line = beside(&dir, "throw", &dir.path("throw.cpp"));
    std::fs::write(dir.path("vow.pkg"), format!("package t\nversion 0.1.0\nffi\n{line}")).expect("write");
    let src =
        "extern \"C\" proc t.thrower() = \"throw\" \"thrower\";\nexport proc t.go() -> i64 { print_line(\"goes\"); t.thrower(); 1 }\n";
    std::fs::write(dir.path("t.vow"), src).expect("write");
    let main = "#include \"t.h\"\n#include <stdio.h>\nint main() { try { t_go(); } catch (...) { puts(\"caught\"); } return 0; }\n";
    std::fs::write(dir.path("main.cpp"), main).expect("write");
    for kind in ["obj", "shared"] {
        for options in [&[][..], &["--no-opt"]] {
            let library = emit(native(), &dir, "t.vow", kind, options);
            let exe =
                c::program(native(), &dir.path(""), kind, &[&dir.path("main.cpp"), &library, &dir.path("throw.dll")], &["-fexceptions"]);
            let out = run_cmd(&mut Command::new(exe), TIME);
            let says = "an exception or a longjmp of C reached a call of the program\n";
            assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(133), "goes\n", says), "{kind} {options:?}");
        }
    }
}

/// Two libraries in one process have nothing to do with each other, also where one is called while the other runs. The
/// host uses the segment register `gs`, with which a library for x86-64 finds its memory, and gets it back, on a
/// processor that lets a program change it and (`-DSLOW`) on one that does not.
#[test]
fn two_libraries_in_one_process() {
    for target in targets() {
        let dir = TempDir::new("two");
        std::fs::write(dir.path("cross.c"), "#include <stdint.h>\nint64_t (*other)(int64_t);\nint64_t cross(int64_t n) { return other(n); }\nvoid set_other(int64_t (*to)(int64_t)) { other = to; }\n")
        .expect("write");
        let cross = beside(&dir, "cross", &dir.path("cross.c"));
        std::fs::write(dir.path("vow.pkg"), format!("package t\nversion 0.1.0\nffi\n{cross}")).expect("write");
        for name in ["one", "two"] {
            let src = format!(
                "extern \"C\" proc {name}.cross(n: i64) -> i64 = \"cross\" \"cross\";
export fn {name}.up(s: Str) -> Str {{ Str.push(s, '{digit}') }}
export proc {name}.down(n: i64) -> i64 {{
  let s = Str.push(Str.clone(\"{name}\"), '{digit}');
  let inner = if n <= 0 || 100 < n {{ 0 }} else {{ {name}.cross(n - 1) }};
  print_line(s);
  let size = Str.len(s);
  Str.drop(s);
  if 0 <= inner && inner < 1000 {{ inner + size }} else {{ 0 }}
}}\n",
                digit = if name == "one" { 1 } else { 2 }
            );
            std::fs::write(dir.path(&format!("{name}.vow")), src).expect("write");
        }
        let c = r#"#include "one.h"
#include "two.h"
#include <stdio.h>
#include <stdlib.h>
#if defined __linux__ && defined __x86_64__
#include <sys/syscall.h>
#include <unistd.h>
static unsigned long gs(void) { unsigned long v = 1; syscall(SYS_arch_prctl, 0x1004, &v); return v; }
static void set_gs(unsigned long v) { syscall(SYS_arch_prctl, 0x1001, v); }
#ifdef SLOW
unsigned long getauxval(unsigned long type) { (void)type; return 0; }
#endif
#else
static unsigned long kept;
static unsigned long gs(void) { return kept; }
static void set_gs(unsigned long v) { kept = v; }
#endif
void set_other(int64_t (*to)(int64_t));
static int64_t turn(int64_t n) { return n % 2 ? one_down(n) : two_down(n); }
int main(void) {
    set_gs(0x1234000);
    size_t n = 1;
    char *s = one_up("0", 1, &n);
    for (int i = 0; i < 1000; i++) {
        char *t = i % 2 ? one_up(s, n, &n) : two_up(s, n, &n);
        free(s);
        s = t;
    }
    printf("%zu %.4s\n", n, s);
    free(s);
    set_other(turn);
    printf("%d\n", (int)one_down(5));
    printf("%lx\n", gs());
}
"#;
        let main = dir.path("main.c");
        std::fs::write(&main, c).expect("write");
        for options in [&[][..], &["--no-opt"]] {
            let (one, two) = (emit(target, &dir, "one.vow", "obj", options), emit(target, &dir, "two.vow", "shared", options));
            for define in ["-DFAST", "-DSLOW"] {
                let cross = dir.path(if c::system(target) == "windows" { "cross.dll" } else { "libcross.so" });
                let exe = c::program(target, &dir.path(""), "main", &[&main, &one, &two, &cross], &["-O1", define]);
                let out = run_cmd(&mut c::command(target, &exe), TIME);
                assert_eq!((out.status, &out.stderr[..]), (Some(0), ""), "{define} {options:?}");
                let mut lines: Vec<&str> = out.stdout.lines().collect();
                lines.sort_unstable();
                let want = ["1002 0121", "1234000", "24", "one1", "one1", "one1", "two2", "two2", "two2"];
                assert_eq!(lines, want, "{define} {options:?}");
            }
        }
    }
}

/// The values of `const` are data of the library: each library has its own, wherever the system loads it, and none is left when
/// the host lets it go. The big one is one of those that a program on Linux moves to its memory instead of copying it.
#[test]
fn constants_and_tables() {
    let dir = TempDir::new("tables");
    const N: i64 = 6000;
    let number = |i: i64, by: i64| (i * by) % 100_003;
    let source = |by: i64, words: &str| {
        let big: Vec<String> = (0..N).map(|i| number(i, by).to_string()).collect();
        format!(
            "import \"std/vec.vow\";
const SIZE: i64 = 2 + 2;
const BIG: vec.Table(i64, _) = [{}];
const SMALL: vec.Table(i64, SIZE) = [{by}, 20, 30, 40];
const WORDS: vec.Table(Str, 3) = [{words}];
const HALF: f64 = 0.5;
const NAME: Str = \"n{by}\";
export fn at(i: i64) -> i64 where i in 0..{N} {{ BIG[i] }}
export fn small(i: i64) -> i64 where i in 0..SIZE {{ SMALL[i] }}
export fn half(x: f64) -> f64 {{ x *. HALF }}
export fn word(i: i64) -> Str where i in 0..SIZE - 1 {{ $\"{{NAME}}{{WORDS[i]}}\" }}
",
            big.join(", ")
        )
    };
    std::fs::write(dir.path("one.vow"), source(7919, "\"zero\", \"one\", \"two\"")).expect("write");
    std::fs::write(dir.path("two.vow"), source(31, "\"null\", \"eins\", \"zwei\"")).expect("write");
    // A program for Linux moves the pages of its constants with `mremap`. From a library it would take them away, and the host could
    // not let it go: there a copy of the mapping stays (`mov r10d, FLAGS; mov eax, 25; syscall`). macOS has no such call.
    std::fs::write(dir.path("three.vow"), source(7919, "\"\", \"\", \"\"") + "proc main() { print_line(at(1)); }\n").expect("write");
    let shared = ["--emit", "shared"];
    for (file, target, how, moves) in [
        ("one.vow", "linux-x86_64", &shared[..], [false, true]),
        ("one.vow", "linux-arm64", &shared, [false, false]),
        ("one.vow", "macos-arm64", &shared, [false, false]),
        ("three.vow", "linux-x86_64", &[], [true, false]),
        ("three.vow", "macos-x86_64", &[], [false, false]),
    ] {
        for more in [&[][..], &["--no-opt"]] {
            let out = dir.path("other");
            let built = vow(&[&["build", s(&dir.path(file)), "--target", target, "-o", s(&out)], how, more].concat());
            assert_eq!(built.status, Some(0), "{target}: {}", built.stderr);
            let bytes = std::fs::read(&out).expect("read");
            let with = |flags: u8| bytes.windows(13).any(|w| w == [0x41, 0xBA, flags, 0, 0, 0, 0xB8, 25, 0, 0, 0, 0x0F, 0x05]);
            assert_eq!([with(3), with(7)], moves, "{file} {target} {more:?}");
            // On ARM64: `mov x3, FLAGS; mov x4, x21`.
            let with =
                |flags: u32| bytes.windows(8).any(|w| w == [(0xD280_0003 | flags << 5).to_le_bytes(), [0xE4, 0x03, 0x15, 0xAA]].concat());
            assert_eq!([with(3), with(7)], [false, target == "linux-arm64"], "{file} {target} {more:?}");
        }
    }
    for target in targets() {
        let c = r#"#include "one.h"
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int64_t (*at)(int64_t);
static void *all(void *by) {
    for (int64_t i = 0; i < 6000; i++) if (at(i) != i * (intptr_t)by % 100003 || one_at(i) != i * 7919 % 100003) return by;
    return NULL;
}
int main(int argc, char **argv) {
    (void)argc;
    for (int turn = 0; turn < 20; turn++) {
        void *two = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
        if (!two) { puts(dlerror()); return 1; }
        *(void **)&at = dlsym(two, "two_at");
        char *(*word)(int64_t, size_t *);
        *(void **)&word = dlsym(two, "two_word");
        double (*half)(double);
        *(void **)&half = dlsym(two, "two_half");
        pthread_t threads[4];
        for (int i = 0; i < 4; i++) pthread_create(&threads[i], NULL, all, (void *)(intptr_t)31);
        for (int i = 0; i < 4; i++) {
            void *wrong;
            pthread_join(threads[i], &wrong);
            if (wrong) return 2;
        }
        char *a = word(2, NULL), *b = one_word(2, NULL);
        if (strcmp(a, "n31zwei") || strcmp(b, "n7919two") || one_small(0) != 7919 || one_small(3) != 40 || half(3) != 1.5) return 3;
        free(a);
        free(b);
        if (dlclose(two)) return 4;
    }
    puts("fine");
}
"#;
        let main = dir.path("main.c");
        std::fs::write(&main, c).expect("write");
        for options in [&[][..], &["--no-opt"]] {
            let two = emit(target, &dir, "two.vow", "shared", options);
            for kind in ["obj", "lib", "shared"] {
                let one = emit(target, &dir, "one.vow", kind, options);
                let header = std::fs::read_to_string(dir.path("one.h")).expect("read");
                assert!(header.contains("0 <= i && i < 4 */") && header.contains("i < 4 - 1 */") && !header.contains("SIZE"), "{header}");
                let files = [&main, &one, Path::new("-ldl")];
                let exe = c::program(target, &dir.path(""), "main", &files[..if c::system(target) == "linux" { 3 } else { 2 }], &["-O1"]);
                let out = run_cmd(c::command(target, &exe).arg(&two), TIME);
                assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), "fine\n", ""), "{kind} {options:?}");
            }
        }
    }
}

/// What was proved of a value is true for the host, too, however that lets the processor compute. It has its own way again afterwards.
#[test]
fn the_host_computes_in_its_own_way() {
    for target in targets() {
        let dir = TempDir::new("mode");
        let src = "type C : Own { c(x: f64, y: f64, a: Array(i64, 4)) where ok: 0 <= f64.to_i64(x *. y) && f64.to_i64(x *. y) < 4 }
export fn mode.make(x: f64, y: f64) -> C where 0 <= f64.to_i64(x *. y), f64.to_i64(x *. y) < 4 {
  C.c(x, y, Array.set(Array.new(4, 8), 3, 11))
}
export fn mode.look(ref c: C) -> i64 { c.a[f64.to_i64(c.x *. c.y)] }
export fn mode.drop(c: C) -> Unit { let c(_, _, a) = c; Array.drop(a) }
export fn mode.times(x: f64, y: f64) -> f64 { x *. y }
export fn mode.whole(x: f64) -> i64 { f64.to_i64(x) }
export proc mode.say(x: f64) { print_line(f64.to_i64(x)); }";
        std::fs::write(dir.path("mode.vow"), src).expect("write");
        let c = r#"#include "mode.h"
#include <pthread.h>
#include <stdio.h>
#ifdef __x86_64__
static const uint32_t modes[] = {0x1F80, 0x5F80, 0x9FC0, 0x1F00};
static uint32_t get(void) { uint32_t v; __asm__ volatile("stmxcsr %0" : "=m"(v)); return v & 0xFFC0; }
static void set(uint32_t v) { __asm__ volatile("ldmxcsr %0" : : "m"(v)); }
#else
static const uint64_t modes[] = {0, 1 << 22, 1 << 24, 1 << 8};
static uint64_t get(void) { uint64_t v; __asm__ volatile("mrs %0, fpcr" : "=r"(v)); return v; }
static void set(uint64_t v) { __asm__ volatile("msr fpcr, %0" : : "r"(v)); }
#endif
static void *all(void *first) {
    // The first call of the library is with the mode `first`.
    for (int i = 0; i < 4; i++) {
        set(modes[((intptr_t)first + i) % 4]);
        uint64_t was = get();
        mode_C *c = mode_make(1.0000100000000001, 3.9999600003999953);
        int64_t look = mode_look(c), whole = mode_whole(1e300);
        double tiny = mode_times(0x1p-1060, 1);
        mode_say(3.5);
        mode_drop(c);
        uint64_t now = get();
        set(modes[0]);
        if (look != 11 || whole != INT64_MAX || tiny != 0x1p-1060 || was != now) return "wrong";
    }
    return NULL;
}
int main(int argc, char **argv) {
    (void)argv;
    pthread_t threads[4];
    void *wrong = all((void *)(intptr_t)argc), *more;
    for (int i = 0; i < 4; i++) pthread_create(&threads[i], NULL, all, (void *)(intptr_t)i);
    for (int i = 0; i < 4; i++) {
        pthread_join(threads[i], &more);
        if (more) wrong = more;
    }
    puts(wrong ? "wrong" : "fine");
}
"#;
        let main = dir.path("main.c");
        std::fs::write(&main, c).expect("write");
        for options in [&[][..], &["--no-opt"]] {
            let library = emit(target, &dir, "mode.vow", "obj", options);
            let exe = link(target, &dir, &main, &library, "main");
            for arguments in [&[][..], &["a"], &["a", "b"]] {
                let out = run_cmd(c::command(target, &exe).args(arguments), TIME);
                assert_eq!((out.status, &out.stderr[..]), (Some(0), ""), "{options:?}");
                assert_eq!(out.stdout, "3\n".repeat(20) + "fine\n", "{options:?} {arguments:?}");
            }
        }
    }
}

/// A function that ends the process does not wait for other threads, which may wait for the library: what the host does at its
/// end does not run then.
#[test]
fn the_end_waits_for_nobody() {
    for target in targets() {
        let dir = TempDir::new("end");
        let src = "export fn end.small(n: i64) -> i64 where n < 5 { n }
export proc end.big(n: i64) where 0 <= n, n < 1152921504606846976 { print_line(\"held\"); Array.drop(Array.new(n, 0)) }";
        std::fs::write(dir.path("end.vow"), src).expect("write");
        let c = r#"#include "end.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <unistd.h>
static atomic_int stop, calls;
static pthread_t worker;
static void *work(void *none) { while (!stop) calls += (int)end_small(1); return none; }
static void at_end(void) { stop = 1; pthread_join(worker, NULL); }
int main(int argc, char **argv) {
    (void)argv;
    atexit(at_end);
    pthread_create(&worker, NULL, work, NULL);
    while (calls < 100) usleep(100);
    if (argc == 1) end_small(7);
    end_big((int64_t)1 << 50);
}
"#;
        let main = dir.path("main.c");
        std::fs::write(&main, c).expect("write");
        for options in [&[][..], &["--no-opt"]] {
            let library = emit(target, &dir, "end.vow", "obj", options);
            let exe = link(target, &dir, &main, &library, "main");
            // About one run in two did not end.
            for _ in 0..8 {
                let out = run_cmd(&mut c::command(target, &exe), TIME);
                let says = "end.small: the caller has to make sure of `n < 5`\n";
                assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(133), "", says), "{options:?}");
                let out = run_cmd(c::command(target, &exe).arg("big"), TIME);
                assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(134), "held\n", "out of memory\n"), "{options:?}");
            }
        }
    }
}

/// A source may have the name of a file that is written beside the library.
#[test]
fn the_import_library_is_not_the_source() {
    let dir = TempDir::new("import");
    let src = "export fn t.f(n: i64) -> i64 { n }\n";
    let (source, out) = (dir.path("p.dll.lib"), dir.path("p.dll"));
    std::fs::write(&source, src).expect("write");
    let args = ["build", s(&source), "--emit", "shared", "--target", "windows-x86_64", "-o", s(&out)];
    // The second time from the cache.
    for _ in 0..2 {
        let ran = vow(&args);
        assert_eq!(ran.status, Some(2), "{}{}", ran.stdout, ran.stderr);
        assert!(ran.stderr.contains("p.dll.lib is the input file"), "{}", ran.stderr);
        assert_eq!(std::fs::read_to_string(&source).expect("read"), src);
        assert!(!out.exists());
    }
}

/// Only its handler sees a full stack in all of a library, so a call without one does not begin. `host.c` can refuse it.
#[test]
fn a_library_needs_its_handler() {
    for target in targets().filter(|t| c::system(t) == "windows" && !cfg!(windows)) {
        let dir = TempDir::new("handler");
        std::fs::write(dir.path("t.vow"), "export fn t.one(n: i64) -> i64 { n + 1 }\n").expect("write");
        std::fs::write(dir.path("main.c"), "#include \"t.h\"\nint main(void) { return (int)t_one(4); }\n").expect("write");
        for kind in ["obj", "shared"] {
            let library = emit(target, &dir, "t.vow", kind, &[]);
            let exe = link(target, &dir, &dir.path("main.c"), &library, kind);
            assert_eq!(run_cmd(&mut c::command(target, &exe), TIME).status, Some(5), "{kind}");
            let out = run_cmd(c::command(target, &exe).env("NO_HANDLERS", "1"), TIME);
            assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(134), "", "out of memory\n"), "{kind}");
        }
    }
}

/// The library that ends the process does not call the other ones: one of them may wait for a thread that is gone.
#[test]
fn the_end_calls_no_other_library() {
    for target in targets() {
        let dir = TempDir::new("last");
        let c = "#include <stdio.h>\n#ifdef _WIN32\n\
            __declspec(dllimport) void *__stdcall GetStdHandle(unsigned n);\n\
            __declspec(dllimport) int __stdcall WriteFile(void *f, const void *from, unsigned n, unsigned *done, void *none);\n\
            int DllMain(void *self, unsigned why, void *ending) {\n    \
                unsigned n;\n    if (why == 0) WriteFile(GetStdHandle(-11), \"called\\n\", 7, &n, 0);\n    return 1;\n}\n#else\n\
            __attribute__((destructor)) static void last(void) { puts(\"called\"); fflush(stdout); }\n#endif\n\
            int other(void) { return 5; }\n";
        std::fs::write(dir.path("hook.c"), c).expect("write");
        let line = beside(&dir, "hook", &dir.path("hook.c"));
        std::fs::write(dir.path("vow.pkg"), format!("package t\nversion 0.1.0\nffi\n{line}")).expect("write");
        let src = "extern \"C\" proc t.other() -> c.int = \"hook\" \"other\";\n\
            export proc t.end(n: i64) -> i64 where n < 5 { if n < 0 { Array.drop(Array.new(1125899906842624, 0)); 0 } else { t.other() } }\n";
        std::fs::write(dir.path("t.vow"), src).expect("write");
        let main = "#include \"t.h\"\n#include <stdlib.h>\nint main(int argc, char **argv) { (void)argv; return (int)t_end(argc == 2 ? 7 : argc == 3 ? -1 : 1); }\n";
        std::fs::write(dir.path("main.c"), main).expect("write");
        for kind in ["obj", "shared"] {
            let library = emit(target, &dir, "t.vow", kind, &[]);
            let exe = link(target, &dir, &dir.path("main.c"), &library, kind);
            let run = |arguments: &[&str]| {
                let out = run_cmd(c::command(target, &exe).args(arguments), TIME);
                (out.status, out.stdout.replace('\r', ""), out.stderr)
            };
            assert_eq!(run(&[]), (Some(5), "called\n".into(), String::new()), "{target} {kind}");
            let says = "t.end: the caller has to make sure of `n < 5`\n";
            assert_eq!(run(&["x"]), (Some(133), String::new(), says.into()), "{target} {kind}");
            assert_eq!(run(&["x", "y"]), (Some(134), String::new(), "out of memory\n".into()), "{target} {kind}");
        }
    }
}

/// A value of 4 KiB is on the stack of whoever has it. Each function touches the pages of its frame in their order, or a thread that has just started
/// is ended by Windows.
#[test]
fn large_frames_on_new_threads() {
    let row = |name: &str, of: &str| {
        let fields: Vec<String> = (0..8).map(|i| format!("f{i}: {of}")).collect();
        format!("extern \"C\" type t.{name} {{ {}({}) }}\n", name.to_lowercase(), fields.join(", "))
    };
    let types = row("A", "i64") + &row("B", "t.A") + &row("C", "t.B");
    let functions = "extern \"C\" proc t.twice(c: t.C) -> t.C = \"hook\" \"b_twice\";\n\
        extern \"C\" proc t.ask(f: proc(c: t.C) -> i64) -> i64 = \"hook\" \"b_ask\";\n\
        export fn t.same(c: t.C) -> t.C { c }\n\
        export proc t.go(c: t.C) -> t.C { t.twice(c) }\n\
        proc last(c: t.C) -> i64 { c.f7.f7.f7 }\n\
        export proc t.back() -> i64 { t.ask(last) }\n";
    let hook = "#include <stdint.h>\ntypedef struct { int64_t f[512]; } b_c;\nstatic b_c given;\n\
        b_c b_twice(b_c c) { for (int i = 0; i < 512; i++) c.f[i] *= 2; return c; }\n\
        int64_t b_ask(int64_t (*f)(b_c c)) {\n    given.f[511] = 7;\n    return f(given);\n}\n";
    let main = "#include \"t.h\"\n#include <pthread.h>\n#include <stdio.h>\n#include <string.h>\n\
        static t_C given, got[2];\nstatic int64_t seven;\n\
        static void *same(void *n) { got[0] = t_same(given); return n; }\n\
        static void *go(void *n) { got[1] = t_go(given); return n; }\n\
        static void *back(void *n) { seven = t_back(); return n; }\n\
        static void on_a_new_thread(void *(*f)(void *)) { pthread_t t; pthread_create(&t, NULL, f, NULL); pthread_join(t, NULL); }\n\
        int main(void) {\n    int64_t words[512];\n    for (int i = 0; i < 512; i++) words[i] = i + 1;\n    \
        memcpy(&given, words, sizeof words);\n    on_a_new_thread(same);\n    on_a_new_thread(go);\n    on_a_new_thread(back);\n    \
        int good = memcmp(&got[0], words, sizeof words) == 0;\n    for (int i = 0; i < 512; i++) words[i] *= 2;\n    \
        printf(\"%d %d %d\\n\", good, memcmp(&got[1], words, sizeof words) == 0, (int)seven);\n}\n";
    for target in targets() {
        let dir = TempDir::new("frames");
        std::fs::write(dir.path("hook.c"), hook).expect("write");
        let line = beside(&dir, "hook", &dir.path("hook.c"));
        std::fs::write(dir.path("vow.pkg"), format!("package t\nversion 0.1.0\nffi\n{line}")).expect("write");
        std::fs::write(dir.path("t.vow"), format!("{types}{functions}")).expect("write");
        std::fs::write(dir.path("main.c"), main).expect("write");
        for options in [&[][..], &["--no-opt"]] {
            let library = emit(target, &dir, "t.vow", "obj", options);
            let exe = link(target, &dir, &dir.path("main.c"), &library, "main");
            assert_eq!(done(&mut c::command(target, &exe)).stdout, "1 1 7\n", "{target} {options:?}");
        }
    }
}

/// The host may have its own memory anywhere, as a program with a fixed address has its heap in the low part.
#[cfg(target_os = "linux")]
#[test]
fn the_memory_of_the_host_is_anywhere() {
    let target = native();
    let dir = TempDir::new("heap");
    std::fs::write(dir.path("up.vow"), "export fn up.up(s: Str) -> Str { Str.push(s, '!') }").expect("write");
    let c = r#"#include "up.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/personality.h>
#include <unistd.h>
int main(int argc, char **argv) {
    // The heap is somewhere in the first 1 GiB, and without this in another place each time.
    if (argc == 1 && personality(ADDR_NO_RANDOMIZE) != -1) execl("/proc/self/exe", argv[0], "again", (char *)NULL);
    enum { MORE = 1 << 30, STEP = 1 << 16, SIZE = 100 << 20 };
    char *heap = sbrk(MORE);
    if (heap == (void *)-1) return 2;
    for (size_t at = 0; at < MORE; at += STEP) heap[at] = (char)(at / STEP);
    char *text = malloc(SIZE);
    memset(text, 'a', SIZE);
    size_t n = 0;
    char *out = up_up(text, SIZE, &n);
    if (n != SIZE + 1 || memcmp(text, out, SIZE) || out[SIZE] != '!') return 3;
    for (size_t at = 0; at < MORE; at += STEP) if (heap[at] != (char)(at / STEP)) return 4;
    printf("%d\n", (uintptr_t)heap < 0x18000000 && 0x20000000 < (uintptr_t)heap + MORE);
}
"#;
    let main = dir.path("main.c");
    std::fs::write(&main, c).expect("write");
    for options in [&[][..], &["--no-opt"]] {
        let up = emit(target, &dir, "up.vow", "shared", options);
        let exe = dir.path("main");
        done(cc().arg("-no-pie").arg(&main).arg(&up).arg(format!("-Wl,-rpath,{}", s(&dir.path("")))).arg("-o").arg(&exe));
        let out = run_cmd(&mut c::command(target, &exe), TIME);
        // Where the heap of such a program is on x86-64 is known: it covers the addresses in the code of the library.
        assert_eq!((out.status, &out.stderr[..]), (Some(0), ""), "{options:?}");
        assert!(out.stdout == "1\n" || native() != "linux-x86_64", "{}", out.stdout);
    }
}

/// The memory of a library is one for all threads of its host. What one of them leaves, another gets, and what nobody needs
/// goes back to the system, whether the thread that allocated it is still there or not.
#[test]
fn memory_goes_back_whatever_thread_had_it() {
    for target in targets() {
        let dir = TempDir::new("back");
        let src = "import \"std/vec.vow\";
type Big : Own = vec.Vec(i64) where 0 < vec.len(self)
fn fill(v: vec.Vec(i64), n: i64) -> vec.Vec(i64) decreases n { if 0 < n { fill(vec.push(v, n), n - 1) } else { v } }
export fn big.new(n: i64) -> Big { vec.push(fill(vec.new(i64), n), 7) }
export fn big.last(ref b: Big) -> i64 { b[vec.len(b) - 1] }
export fn big.end(b: Big) -> i64 { let n = b[0]; vec.drop(b); n }
// Allocates, uses and frees within one call.
export proc big.once(n: i64) -> i64 { let b = big.new(n); let a = big.last(b); a + big.end(b) }
";
        std::fs::write(dir.path("big.vow"), src).expect("write");
        let c = "#include \"big.h\"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef __APPLE__
#include <mach/mach.h>
static long mib(void) {
    task_vm_info_data_t i;
    mach_msg_type_number_t n = TASK_VM_INFO_COUNT;
    if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&i, &n)) abort();
    return (long)(i.phys_footprint >> 20);
}
#elif defined _WIN32
struct memory { unsigned long size, faults; size_t most, now, others[7]; };
__declspec(dllimport) void *GetCurrentProcess(void);
__declspec(dllimport) int K32GetProcessMemoryInfo(void *process, struct memory *to, unsigned long size);
static long mib(void) {
    struct memory m;
    if (!K32GetProcessMemoryInfo(GetCurrentProcess(), &m, sizeof m)) abort();
    return (long)(m.now >> 20);
}
#else
#include <unistd.h>
static long mib(void) {
    long all, here;
    FILE *f = fopen(\"/proc/self/statm\", \"r\");
    if (!f || fscanf(f, \"%ld %ld\", &all, &here) != 2) abort();
    fclose(f);
    return here * sysconf(_SC_PAGESIZE) >> 20;
}
#endif
#define N 6000000 /* 48 MB, and as much again while it grows */
#define CHECK(c) do { if (!(c)) { printf(\"line %d: %ld MiB\\n\", __LINE__, mib()); exit(1); } } while (0)
static void *once(void *p) { CHECK(big_once((intptr_t)p) == (intptr_t)p + 7); return NULL; }
static void *make(void *p) { return big_new((intptr_t)p); }
static void *with(void *(*f)(void *), void *p) {
    pthread_t t;
    void *out;
    if (pthread_create(&t, NULL, f, p) || pthread_join(t, &out)) abort();
    return out;
}
int main(void) {
    big_once(1);
    long start = mib(), most = 0;
    // The threads of one end after the other.
    for (int i = 0; i < 40; i++) {
        with(once, (void *)N);
        if (mib() > most) most = mib();
    }
    CHECK(most < start + 400 && mib() < start + 60);
    // A value outlives the thread that made it, and is freed on another.
    big_Big *b[4];
    for (int i = 0; i < 4; i++) b[i] = with(make, (void *)(intptr_t)(N + i));
    CHECK(mib() > start + 150);
    for (int i = 0; i < 4; i++) CHECK(big_last(b[i]) == 7 && big_end(b[i]) == N + i);
    CHECK(mib() < start + 60);
    // And many small threads, of which none leaves anything.
    for (int i = 0; i < 3000; i++) with(once, (void *)1000);
    CHECK(mib() < start + 60);
    pthread_t t[8];
    for (int i = 0; i < 8; i++) if (pthread_create(&t[i], NULL, once, (void *)(intptr_t)(N / 4 + i))) abort();
    for (int i = 0; i < 8; i++) pthread_join(t[i], NULL);
    CHECK(mib() < start + 60);
    puts(\"fine\");
}
";
        std::fs::write(dir.path("main.c"), c).expect("write");
        for options in [&[][..], &["--no-opt"]] {
            let library = emit(target, &dir, "big.vow", "shared", options);
            let exe = link(target, &dir, &dir.path("main.c"), &library, "main");
            let out = run_cmd(&mut c::command(target, &exe), TIME);
            assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), "fine\n", ""), "{options:?}");
        }
    }
}

/// A function of a library takes the place of none many arms jumps through a table, and the addresses in it depend on where the library is.
#[test]
fn a_match_with_many_arms() {
    for target in targets() {
        let dir = TempDir::new("arms");
        let src = r#"
type arms.Op { a, b, c, d, e, f }
fn op(n: i64) -> arms.Op {
  if n == 0 { arms.Op.a } else { if n == 1 { arms.Op.b } else { if n == 2 { arms.Op.c } else {
    if n == 3 { arms.Op.d } else { if n == 4 { arms.Op.e } else { arms.Op.f } }
  } } }
}
export proc arms.run(seed: i64, turns: i64) -> i64 {
  loop (i: i64 = 0, x: i64 = seed) -> i64 {
    if i < turns {
      continue(i + 1, match op(i64.and(x, 7)) { a => x *% 3 +% 1, b => x +% 11, c => i64.xor(x, i), d => x -% i * 5, e => x *% 5 +% 2, f => x *% 7 +% i })
    } else { break(x) }
  }
}
"#;
        std::fs::write(dir.path("arms.vow"), src).expect("write");
        let c = "#include \"arms.h\"\n#include <stdio.h>\nint main(void) { for (int i = 0; i < 40; i++) printf(\"%lld\\n\", (long long)arms_run(i, 25 * i)); }\n";
        std::fs::write(dir.path("main.c"), c).expect("write");
        let runs = [&["--no-opt"][..], &[]].map(|options| {
            ["obj", "shared"].map(|kind| {
                let library = emit(target, &dir, "arms.vow", kind, options);
                let out = run_cmd(&mut c::command(target, &link(target, &dir, &dir.path("main.c"), &library, kind)), TIME);
                assert_eq!((out.status, &out.stderr[..]), (Some(0), ""), "{kind} {options:?}");
                out.stdout
            })
        });
        assert_eq!(runs[0][0].lines().count(), 40);
        assert!(runs.iter().flatten().all(|out| *out == runs[0][0]), "{runs:?}");
    }
}

/// Where a process may have little address space, a library takes a part of it, or says that there is not enough.
#[cfg(target_os = "linux")]
#[test]
fn a_host_with_little_address_space() {
    let target = native();
    let dir = TempDir::new("little");
    std::fs::write(dir.path("up.vow"), "export fn up.up(s: Str) -> Str { Str.push(s, '!') }").expect("write");
    let c = "#include \"up.h\"\n#include <stdio.h>\nint main(void) { size_t n = 0; char *s = up_up(\"a\", 1, &n); printf(\"%s %zu\\n\", s, n); }\n";
    std::fs::write(dir.path("main.c"), c).expect("write");
    for options in [&[][..], &["--no-opt"]] {
        let up = emit(target, &dir, "up.vow", "shared", options);
        let exe = link(target, &dir, &dir.path("main.c"), &up, "main");
        let with = |kib: u32| run_cmd(Command::new("sh").arg("-c").arg(format!("ulimit -v {kib}; exec \"$0\"")).arg(&exe), TIME);
        for kib in [4 << 20, 1 << 20] {
            let out = with(kib);
            assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), "a! 2\n", ""), "{kib} {options:?}");
        }
        let out = with(20 << 10);
        let good = out.status == Some(0) && out.stdout == "a! 2\n";
        assert!(good || (out.status, &out.stderr[..]) == (Some(134), "out of memory\n"), "{options:?} {:?} {}", out.status, out.stderr);
    }
}

/// A value whose type has a condition is a handle of a type of its own in C, and C gets one only from the function that
/// tested it. A number with a condition is tested where it comes in.
#[test]
fn types_with_a_condition() {
    for target in targets() {
        let dir = TempDir::new("conditions");
        let src = "import \"std/option.vow\";
import \"std/vec.vow\";
type Month = i64 where 1 <= self && self <= 12
type Full : Own = vec.Vec(i64) where 0 < vec.len(self)
fn next(m: Month) -> Month { if m < 12 { m + 1 } else { 1 } }
export fn w.next(n: i64) -> i64 where 1 <= n && n <= 12 { next(n) }
export fn w.new(n: i64) -> vec.Vec(i64) { let v = vec.new(i64); if n == 0 { v } else { vec.push(vec.push(v, 5), n) } }
export fn w.full(v: vec.Vec(i64)) -> option.Owned(Full) { Full.check(v) }
export fn w.sure(o: option.Owned(Full)) -> Full { match o { some(v) => v, none => vec.push(vec.new(i64), 77) } }
export fn w.first(ref v: Full) -> i64 { v[0] }
export fn w.last(v: Full) -> i64 { let n = v[vec.len(v) - 1]; vec.drop(v); n }
";
        std::fs::write(dir.path("w.vow"), src).expect("write");
        let c = "#include \"w.h\"
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    for (int n = 0; n < 4; n += 3) {
        w_Full *v = w_sure(w_full(w_new(n)));
        long first = (long)w_first(v);
        printf(\"%ld %ld\\n\", first, (long)w_last(v));
    }
    printf(\"%ld\\n\", (long)w_next(12));
    fflush(stdout);
    return argc > 1 ? (int)w_next(atoi(argv[1])) : 0;
}
";
        std::fs::write(dir.path("main.c"), c).expect("write");
        for options in [&[][..], &["--no-opt"]] {
            let w = emit(target, &dir, "w.vow", "shared", options);
            let exe = link(target, &dir, &dir.path("main.c"), &w, "main");
            for (arg, status) in [("11", 12), ("0", 133), ("13", 133)] {
                let out = run_cmd(c::command(target, &exe).arg(arg), TIME);
                assert_eq!((out.status, &out.stdout[..]), (Some(status), "77 77\n5 3\n1\n"), "{arg} {options:?}: {}", out.stderr);
            }
        }
    }
}

/// A function of a library takes the place of none in the C library, whatever it is called: the threads of the host still
/// have their locks. In the header no name is one that C has, in the mode of each compiler.
#[cfg(unix)]
#[test]
fn names_of_c_stay_those_of_c() {
    if none_here() {
        return;
    }
    let target = native();
    let dir = TempDir::new("names");
    let headers = "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n";
    std::fs::write(dir.path("headers.h"), headers).expect("write");
    // What the compilers define without being asked, and the headers.
    let mut names: Vec<String> =
        "int64_t size_t bool int class new linux unix i386 template typeof f_f f_Box f_t_Box".split(' ').map(str::to_string).collect();
    for language in ["c", "c++"] {
        let out = done(Command::new("cc").args(["-dM", "-E", "-x", language]).arg(dir.path("headers.h")));
        let defined = out.stdout.lines().filter_map(|l| l.split_whitespace().nth(1)).map(|n| n.split('(').next().unwrap_or(n));
        names.extend(defined.filter(|n| n.starts_with(|c: char| c.is_ascii_alphabetic())).map(str::to_string));
    }
    names.sort_unstable();
    names.dedup();
    // Words of Vow cannot be the name of a parameter there either.
    names.retain(|n| !["true", "false", "type", "proc", "match"].contains(&&n[..]));
    let mut src = String::from(
        "type t.Box : Own { box(n: i64) }\nexport fn t.free(b: t.Box, size_t: Str) -> i64 { let box(n) = b; Str.drop(size_t); n }\n",
    );
    for name in ["pthread.mutex_lock", "pthread.mutex_unlock", "malloc", "int64.t", "size_t", "f.linux"] {
        src += &format!("export fn {name}(n: i64) -> i64 {{ n }}\n");
    }
    for (k, names) in names.chunks(6).enumerate() {
        let params: Vec<String> = names.iter().map(|n| format!("{n}: i64")).collect();
        src += &format!("export fn many{k}({}, box: t.Box, s: Str) -> Str {{ let box(n) = box; s }}\n", params.join(", "));
    }
    std::fs::write(dir.path("f.vow"), src).expect("write");
    let shared = emit(target, &dir, "f.vow", "shared", &[]);
    let c = r#"#include "f.h"
#include <pthread.h>
#include <stdio.h>
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static int count;
static void *add(void *none) {
    for (int i = 0; i < 100000; i++) {
        pthread_mutex_lock(&lock);
        count++;
        pthread_mutex_unlock(&lock);
    }
    return none;
}
int main(void) {
    int sum = (int)(f_pthread_mutex_lock(1) + f_pthread_mutex_unlock(2) + f_malloc(3) + f_int64_t(4) + f_size_t(5) + f_linux(6));
    pthread_t a, b;
    pthread_create(&a, NULL, add, NULL);
    pthread_create(&b, NULL, add, NULL);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    printf("%d %d\n", sum, count);
}
"#;
    std::fs::write(dir.path("main.c"), c).expect("write");
    let out = done(&mut c::command(target, &link(target, &dir, &dir.path("main.c"), &shared, "main")));
    assert_eq!(out.stdout, "21 200000\n");
    for options in [&["-x", "c"][..], &["-x", "c", "-std=c99"], &["-x", "c", "-std=gnu17"], &["-x", "c++"], &["-x", "c++", "-std=c++11"]] {
        done(Command::new("cc").args(["-Wall", "-Wextra", "-Werror", "-fsyntax-only"]).args(options).arg(dir.path("f.h")));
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
        std::fs::write(
            dir.path("vow.pkg"),
            "package p\nversion 0.1.0\nffi\nlink q linux \"libq.so\" macos \"/q.dylib\" windows \"q.dll\"\n",
        )
        .expect("write");
        let out = vow(&["build", s(&dir.path("p.vow")), "--emit", "obj", "--target", target]);
        assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
        assert!(out.stderr.contains(&format!("error[{code}]")) && out.stderr.contains(says), "{code} {says}: {}", out.stderr);
        assert!(!c::emitted(target, &dir.path(""), "p", "obj").exists() && !dir.path("p.h").exists());
    };
    refused("proc main() { print_line(\"hello\"); }", "E4050", "exports none");
    refused("export fn a.b_c(n: i64) -> i64 { n }\nexport fn a_b.c(n: i64) -> i64 { n }", "E4051", "`p_a_b_c`");
    refused("export fn f(n: i64) -> i64 where n != 0 { n }\nexport fn f_unchecked(n: i64) -> i64 { n }", "E4051", "`p_f_unchecked`");
    refused(
        "extern \"C\" proc t.g(n: c.int) -> c.int = \"q\" \"p_f\";\nexport fn f(n: i64) -> i64 { n }\nexport proc g() -> i64 { t.g(1) }",
        "E4051",
        "that this library calls",
    );
    refused("proc f() -> Unit { }\nexport proc g() -> Unit { spawn f(); }", "E3900", "threads");
    // C would not know how long it may use the result.
    refused("export fn f(ref s: Str) -> ref Str { s }", "E2550", "no Vow program");
    refused("export fn f(ghost n: i64) -> i64 { 1 }", "E3015", "ghost");
    let month = "type Month = i64 where 1 <= self && self <= 12\n";
    refused(&format!("{month}export fn f(n: i64) -> i64 {{ let m: Month = n; m }}"), "E1104", "`Month`");

    let dir = TempDir::new("refused");
    let file = dir.path("p.vow");
    std::fs::write(&file, "export fn f(n: i64) -> i64 { n }").expect("write");
    let usage = |args: &[&str], says: &str| {
        let out = vow(&[&["build", s(&file)], args].concat());
        assert_eq!(out.status, Some(2), "{}{}", out.stdout, out.stderr);
        assert!(out.stderr.contains(says), "{says}: {}", out.stderr);
    };
    usage(&["--emit", "exe"], "unknown kind of library `exe`");
    for other in ["wasm", "web", "macos-x86_64", "freebsd-x86_64", "wasi", "component"] {
        usage(&["--emit", "lib", "--target", other], &format!("not for {other}"));
    }
    // Names that C has already, because of the name of the file.
    for (file, name, says) in [
        ("pthread", "pthread.mutex_lock", "`pthread_mutex_lock`"),
        ("sem", "wait", "the C library"),
        ("int64", "int64.t", "a header of C"),
        ("--", "f", "the compilers of C"),
    ] {
        let file = dir.path(&format!("./{file}.vow"));
        std::fs::write(&file, format!("export fn {name}(n: i64) -> i64 {{ n }}")).expect("write");
        let out = vow(&["build", s(&file), "--emit", "shared", "--target", target]);
        assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
        assert!(out.stderr.contains("error[E4051]") && out.stderr.contains(says), "{says}: {}", out.stderr);
    }
    // A header that somebody wrote stays, and the library is not written either.
    std::fs::write(dir.path("p.h"), "int mine;\n").expect("write");
    usage(&["--emit", "obj", "--target", target], "not from `vow build`");
    assert_eq!(std::fs::read_to_string(dir.path("p.h")).expect("read"), "int mine;\n");
    assert!(!c::emitted(target, &dir.path(""), "p", "obj").exists());
}

/// Every target gets its files on every machine, and the same ones each time.
#[test]
fn libraries_for_other_systems() {
    let dir = TempDir::new("cross");
    let src = "export proc f(n: i64) -> i64 { if n < 2 { n } else { par let a = f(n - 1), b = f(n - 2); a + b } }";
    std::fs::write(dir.path("p.vow"), src).expect("write");
    for target in ["linux-x86_64", "linux-arm64", "macos-arm64", "windows-x86_64", "windows-arm64"] {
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
                ("obj", "windows-x86_64") => &[0x64, 0x86],
                ("obj", "windows-arm64") => &[0x64, 0xAA],
                (_, "windows-x86_64" | "windows-arm64") => b"MZ",
                _ => b"\x7FELF",
            };
            assert!(bytes.starts_with(start), "{target} {kind}");
            assert_eq!(bytes, read("a"), "{target} {kind}");
        }
    }
}

/// A linker adds to the address what an instruction for ARM64 has in its field already. So `adrp` and the `add` behind it have nothing there.
#[test]
fn an_object_for_arm64_adds_nothing_to_its_symbols() {
    let dir = TempDir::new("addends");
    std::fs::write(dir.path("p.vow"), "export proc p.say(n: i64) { print_line(n) }").expect("write");
    let built = vow(&["build", s(&dir.path("p.vow")), "--emit", "obj", "--target", "windows-arm64"]);
    assert_eq!(built.status, Some(0), "{}", built.stderr);
    let file = std::fs::read(dir.path("p.obj")).expect("read");
    let half = |at: usize| u16::from_le_bytes([file[at], file[at + 1]]);
    let word = |at: usize| u32::from(half(at)) | u32::from(half(at + 2)) << 16;
    // The code is the first section, behind the header of the file: where it is, its fields, and how many they are.
    assert_eq!(&file[20..28], b".text\0\0\0");
    let (code, fields, count) = (word(40) as usize, word(44) as usize, half(52) as usize);
    assert!(count > 100, "{count} fields");
    for at in (0..count).map(|k| fields + 10 * k) {
        let instruction = word(code + word(at) as usize);
        let (what, bits) = match half(at + 8) {
            // PAGEBASE_REL21 and PAGEOFFSET_12A
            4 => (0x9000_0000, 0x60FF_FFE0),
            6 => (0x9100_0000, 0x003F_FC00),
            kind => panic!("a field of kind {kind}"),
        };
        assert_eq!(instruction & (0x9F00_0000 | bits), what, "{instruction:08x} at {:#x}", word(at));
    }
}

/// A DLL has its import library beside it, which is written again with it, also when other functions are in it.
#[test]
fn the_import_library_follows_the_dll() {
    let dir = TempDir::new("import");
    for (src, names) in [
        ("export fn f(n: i64) -> i64 { n }", &["p_f"][..]),
        ("export fn g(n: i64) -> i64 { n }\nexport fn h() -> i64 { 1 }", &["p_g", "p_h"]),
    ] {
        std::fs::write(dir.path("p.vow"), src).expect("write");
        let built = vow(&["build", s(&dir.path("p.vow")), "--emit", "shared", "--target", "windows-x86_64"]);
        assert_eq!(built.status, Some(0), "{}", built.stderr);
        assert!(
            built.stdout.contains("p.dll (") && built.stdout.contains(" bytes), and p.h and p.dll.lib beside it\n"),
            "{}",
            built.stdout
        );
        let bytes = std::fs::read(dir.path("p.dll.lib")).expect("read");
        assert!(bytes.starts_with(b"!<arch>\n"));
        for name in ["p_f", "p_g", "p_h"] {
            let symbol = format!("\0__imp_{name}\0");
            assert_eq!(bytes.windows(symbol.len()).any(|w| w == symbol.as_bytes()), names.contains(&name), "{name}");
        }
    }
}

/// A terminal that a library holds stays so until the library lets go of it, or the process ends: not only until C runs again. The
/// memory of the host is not that of the library, whose process that watches gives its own back.
#[cfg(unix)]
#[test]
fn a_library_holds_a_terminal() {
    if none_here() {
        return;
    }
    let target = native();
    let dir = TempDir::new("library");
    std::fs::write(
        dir.path("t.vow"),
        "import \"std/process.vow\";
import \"std/term.vow\";
import \"std/fs.vow\";
export proc t.hold(ref path: Str) -> Bool {
  match fs.open_with(path, 2, 0) {
    ok(h) => {
      let r = term.hold(h, term.RAW, \"\", h);
      io.close(h);
      match r { ok => true, error(code) => false }
    },
    error(code) => false,
  }
}
export proc t.release() { term.release(); }
export proc t.runs() -> i64 { match process.run(process.shell(\"exit 7\")) { exited(n) => n, _ => -1 } }
",
    )
    .expect("write");
    std::fs::write(dir.path("vow.pkg"), "package t\nversion 0.1.0\n").expect("write");
    std::fs::write(dir.path("main.c"), HOLDS).expect("write");
    for options in [&[][..], &["--no-opt"]] {
        let library = emit(target, &dir, "t.vow", "shared", options);
        let exe = link(target, &dir, &dir.path("main.c"), &library, "holds");
        let out = run_cmd(&mut c::command(target, &exe), TIME);
        assert_eq!(
            (out.status, &out.stdout[..], &out.stderr[..]),
            (Some(0), "before 1, held 1 0, a program 7, still 0, then 1, a process held 1 0, then 1\n", ""),
            "{options:?}"
        );
    }
}

/// The process that watches a terminal for a library is a copy of the host: it gives back the memory of the library, and that of
/// nobody else.
#[test]
#[cfg(target_os = "linux")]
fn who_watches_a_terminal_gives_back_the_memory_of_the_library() {
    use std::io::{BufRead, BufReader};
    use std::process::Stdio;
    if none_here() {
        return;
    }
    let target = native();
    // Parts of the memory that lie next to each other are one.
    fn memory(process: &str) -> Vec<(u64, u64)> {
        let mut all: Vec<(u64, u64)> = Vec::new();
        for line in std::fs::read_to_string(format!("/proc/{process}/maps")).expect("maps").lines() {
            let (from, rest) = line.split_once('-').expect("a range");
            let to = rest.split(' ').next().expect("an end");
            let (from, to) = (u64::from_str_radix(from, 16).expect("hex"), u64::from_str_radix(to, 16).expect("hex"));
            match all.last_mut() {
                Some(last) if last.1 == from => last.1 = to,
                _ => all.push((from, to)),
            }
        }
        all
    }
    fn less(all: &[(u64, u64)], without: &[(u64, u64)]) -> Vec<(u64, u64)> {
        let mut left = Vec::new();
        for &(mut from, to) in all {
            for &(a, b) in without.iter().filter(|(a, b)| *a < to && from < *b).collect::<Vec<_>>() {
                if from < a {
                    left.push((from, a));
                }
                from = from.max(b);
            }
            if from < to {
                left.push((from, to));
            }
        }
        left
    }
    let dir = TempDir::new("library");
    let holds = "import \"std/term.vow\";
import \"std/fs.vow\";
export proc t.hold(ref path: Str) -> Bool {
  Bytes.drop(Bytes.new(32000000, 1));
  match fs.open_with(path, 2, 0) {
    ok(h) => { let r = term.hold(h, term.RAW, \"\", h); io.close(h); match r { ok => true, error(code) => false } },
    error(code) => false,
  }
}
";
    std::fs::write(dir.path("t.vow"), holds).expect("write");
    std::fs::write(dir.path("vow.pkg"), "package t\nversion 0.1.0\n").expect("write");
    std::fs::write(dir.path("main.c"), WATCHED).expect("write");
    for options in [&[][..], &["--no-opt"]] {
        let library = emit(target, &dir, "t.vow", "shared", options);
        let exe = link(target, &dir, &dir.path("main.c"), &library, "watched");
        let mut host = c::command(target, &exe).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("start");
        let mut line = String::new();
        BufReader::new(host.stdout.take().expect("stdout")).read_line(&mut line).expect("a line");
        assert_eq!(line, "held 1\n", "{options:?}");
        let id = host.id().to_string();
        // `PID (NAME) STATE PARENT ..`
        let parent = |of: &str| {
            let stat = std::fs::read_to_string(format!("/proc/{of}/stat")).ok()?;
            stat.rsplit_once(") ")?.1.split(' ').nth(1).map(str::to_string)
        };
        let watcher = std::fs::read_dir("/proc")
            .expect("/proc")
            .filter_map(|e| e.ok()?.file_name().into_string().ok())
            .find(|p| p.bytes().all(|b| b.is_ascii_digit()) && parent(p).as_ref() == Some(&id))
            .expect("a process that watches");
        let all = memory(&id);
        // It may still be about to do it.
        let mut given = Vec::new();
        for _ in 0..500 {
            given = less(&all, &memory(&watcher));
            if !given.is_empty() {
                break;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        let more = less(&memory(&watcher), &all);
        let mut files: Vec<_> =
            std::fs::read_dir(format!("/proc/{watcher}/fd")).expect("fd").map(|e| e.expect("entry").file_name()).collect();
        files.sort();
        drop(host.stdin.take());
        assert!(host.wait().expect("wait").success());
        // What the library has used of its memory, 32 MB here. All that it may use is the only part of the host's that is so large.
        let (first, last) = *all.iter().find(|(from, to)| to - from > 1 << 32).expect("the memory of the library");
        assert!(
            matches!(given[..], [(from, to)] if to - from >= 32_000_000 && first <= from && to <= last),
            "{options:?}: {given:x?} of {all:x?}"
        );
        assert_eq!(more, [], "{options:?}");
        // And the terminal, the pipe and where the last words go are all the files that it keeps.
        assert_eq!(files, ["0", "1", "2"], "{options:?}");
    }
}

#[cfg(target_os = "linux")]
const WATCHED: &str = r#"
#define _GNU_SOURCE
#include "t.h"
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int main(void) {
    int outer = posix_openpt(O_RDWR | O_NOCTTY);
    if (outer < 0 || grantpt(outer) != 0 || unlockpt(outer) != 0) return 1;
    const char *name = ptsname(outer);
    if (dup2(outer, 900) != 900) return 1;
    /* The memory for this is there before the process that watches. */
    printf("held ");
    printf("%d\n", t_hold(name, strlen(name)));
    fflush(stdout);
    char end;
    return (int)read(0, &end, 1);
}
"#;

/// What is written at the end waits for room when the other side does not read at once, though the output is one that does not wait.
#[cfg(unix)]
#[test]
fn the_last_words_wait_for_room() {
    if none_here() {
        return;
    }
    let target = native();
    let dir = TempDir::new("library");
    let holds = "import \"std/term.vow\";
import \"std/fs.vow\";
export proc t.hold(ref path: Str, ref to: Str) -> Bool {
  match fs.open_with(path, 2, 0) {
    ok(h) => {
      let good = match fs.open_with(to, 2049, 0) {
        ok(to) => {
          let r = term.hold(h, term.RAW, \"undone\", to);
          io.close(to);
          match r { ok => true, error(code) => false }
        },
        error(code) => false,
      };
      io.close(h);
      good
    },
    error(code) => false,
  }
}
export proc t.release() { term.release(); }
";
    std::fs::write(dir.path("t.vow"), holds).expect("write");
    std::fs::write(dir.path("vow.pkg"), "package t\nversion 0.1.0\n").expect("write");
    std::fs::write(dir.path("main.c"), FULL).expect("write");
    for options in [&[][..], &["--no-opt"]] {
        let library = emit(target, &dir, "t.vow", "shared", options);
        let exe = link(target, &dir, &dir.path("main.c"), &library, "full");
        let pipe = dir.path(&format!("pipe{}", options.len()));
        let out = run_cmd(c::command(target, &exe).arg(&pipe), TIME);
        assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), "held 1, found 1\n", ""), "{options:?}");
    }
}

const FULL: &str = r#"
#define _GNU_SOURCE
#include "t.h"
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
    int outer = posix_openpt(O_RDWR | O_NOCTTY);
    if (outer < 0 || grantpt(outer) != 0 || unlockpt(outer) != 0 || argc < 2) return 1;
    const char *name = ptsname(outer), *path = argv[1];
    int full[2];
    if (mkfifo(path, 0600) != 0 || pipe(full) != 0) return 1;
    int both = open(path, O_RDWR | O_NONBLOCK);
    if (both < 0) return 1;
    pid_t reader = fork();
    if (reader == 0) {
        /* Reads long after the last words should have come. */
        static char all[1 << 21];
        size_t n = 0;
        char c;
        close(full[1]);
        if (read(full[0], &c, 1) != 0) exit(2);
        usleep(500000);
        for (int i = 0; i < 1000; i++) {
            ssize_t k = read(both, all + n, sizeof all - n);
            if (k > 0) n += (size_t)k;
            if (n >= 6 && memcmp(all + n - 6, "undone", 6) == 0) exit(0);
            if (k <= 0) usleep(5000);
        }
        exit(1);
    }
    int held = t_hold(name, strlen(name), path, strlen(path));
    printf("held %d, ", held);
    fflush(stdout);
    while (write(both, "x", 1) == 1) {}
    close(full[0]);
    close(full[1]);
    t_release();
    int status = 1;
    waitpid(reader, &status, 0);
    printf("found %d\n", status == 0);
    return 0;
}
"#;

const HOLDS: &str = r#"
#define _GNU_SOURCE
#include "t.h"
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <termios.h>
#include <unistd.h>

static int by_lines(int fd) {
    struct termios t;
    return tcgetattr(fd, &t) == 0 && (t.c_lflag & ICANON) != 0;
}

int main(void) {
    int outer = posix_openpt(O_RDWR | O_NOCTTY);
    if (outer < 0 || grantpt(outer) != 0 || unlockpt(outer) != 0) return 1;
    const char *name = ptsname(outer);
    int fd = open(name, O_RDWR | O_NOCTTY);
    printf("before %d, ", by_lines(fd));
    int held = t_hold(name, strlen(name));
    printf("held %d %d, ", held, by_lines(fd));
    int status = (int)t_runs();
    printf("a program %d, still %d, ", status, by_lines(fd));
    t_release();
    printf("then %d, ", by_lines(fd));
    fflush(stdout);
    if (fork() == 0) {
        held = t_hold(name, strlen(name));
        printf("a process held %d %d, ", held, by_lines(fd));
        fflush(stdout);
        kill(getpid(), SIGKILL);
    }
    wait(NULL);
    for (int i = 0; i < 500 && !by_lines(fd); i++) usleep(10000);
    printf("then %d\n", by_lines(fd));
    return 0;
}
"#;

/// The instructions for AES and SHA-256: a library knows what the processor has as well as a program does. A program reads it from the
/// stack it starts with, which a library never sees.
#[test]
fn what_the_processor_has() {
    for target in targets() {
        let dir = project(
            "import \"std/crypto/sha2.vow\";
import \"std/crypto/hard.vow\";
export proc one.has(what: i64) -> Bool { hard.has(what) }
export proc one.hash(ref s: Str) -> i64 {
  let h = sha2.of(256, s);
  let n = loop (i: i64 = 0, n: i64 = 0) -> i64 { if i < 7 { continue(i + 1, 256 * n + text.byte_at(h, i)) } else { break(n) } };
  Str.drop(h);
  n
}
proc main() {
  let s = loop (i: i64 = 0, s: Str = \"\") -> Str { if i < 1000 { continue(i + 1, Str.push(s, 48 + i64.rem(i, 10))) } else { break(s) } };
  print_line($\"{one.has(1)} {one.has(2)} {one.hash(s)}\");
  Str.drop(s);
}
",
        );
        // The first seven bytes of the hash, as Python's hashlib has them.
        let hash = 48251377137743185_u64;
        for options in [&[][..], &["--no-opt"]] {
            let exe = dir.path("program");
            let out = vow(&[&["build", s(&dir.path("all.vow")), "--target", target, "-o", s(&exe)], options].concat());
            assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
            let program = run_cmd(&mut c::command(target, &exe), TIME);
            assert!(program.stdout.ends_with(&format!(" {hash}\n")), "{}{}", program.stdout, program.stderr);
            for kind in ["obj", "shared"] {
                let library = emit(target, &dir, "all.vow", kind, options);
                let exe = link(target, &dir, &source("processor.c"), &library, kind);
                let out = run_cmd(&mut c::command(target, &exe), TIME);
                assert_eq!((out.status, &out.stdout, &out.stderr[..]), (Some(0), &program.stdout, ""), "{kind} {options:?}");
            }
        }
    }
}
