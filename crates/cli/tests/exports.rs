//! What an `export` takes from C and gives to it besides numbers and texts (docs/FFI.md, "Calling Vow from C"): structs, arrays,
//! results in parts, values that C only holds, and functions of C. The callers are compiled by the C compiler of the system, so it says
//! what the calling convention is. `library.rs` has the tests of libraries as such.
#![cfg(unix)]

mod common;
use common::*;

use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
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

/// The object file of `file` in `dir`, with its header beside it.
fn emit(dir: &TempDir, file: &str, options: &[&str]) -> PathBuf {
    let out = vow(&[&["build", s(&dir.path(file)), "--emit", "obj"], options].concat());
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    dir.path(file).with_extension("o")
}

fn compile(dir: &TempDir, main: &Path, object: &Path, exe: &str, options: &[&str]) -> PathBuf {
    let exe = dir.path(exe);
    let mut cc = Command::new("cc");
    cc.args(["-Wall", "-Wextra", "-Werror", "-pthread", "-I"]).arg(dir.path("")).args(options);
    done(cc.arg(main).arg(object).arg("-o").arg(&exe));
    exe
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
    if none_here() {
        return;
    }
    let dir = TempDir::new("geo");
    std::fs::copy(source("geo.vow"), dir.path("geo.vow")).expect("copy");
    let want = std::fs::read_to_string(source("geo.txt")).expect("read");
    let checked = ["-O2", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"];
    let sanitizers = sanitizes(&dir, checked[2], &|exe| Command::new(exe));
    for options in [&[][..], &["--no-opt"], &["--cpu", "native"]] {
        let object = emit(&dir, "geo.vow", options);
        for c in [&["-O0"][..], &["-O2"], &checked] {
            if c.len() > 1 && !sanitizers {
                continue;
            }
            let exe = compile(&dir, &source("geo.c"), &object, "geo", c);
            let out = run_cmd(&mut Command::new(exe), TIME);
            assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), &want[..], ""), "{options:?} {c:?}");
        }
    }
    // The header is one for C++, and for C before `_Static_assert`.
    for language in [&["-x", "c++", "-std=c++98"][..], &["-x", "c++", "-std=c++17"], &["-x", "c", "-std=c99"], &["-x", "c", "-std=c11"]] {
        let mut cc = Command::new("cc");
        done(cc.args(["-Wall", "-Wextra", "-Werror", "-fsyntax-only"]).args(language).arg(dir.path("geo.h")));
    }
}

/// What C does wrong and a function can see ends the process with a message.
#[test]
fn wrong_values_end_the_process() {
    if none_here() {
        return;
    }
    let dir = TempDir::new("geo-wrong");
    std::fs::copy(source("geo.vow"), dir.path("geo.vow")).expect("copy");
    let gone = |f: &str, p: &str, ty: &str| format!("geo.{f}: `{p}` is no `{ty}`, or one that a function took or is working with\n");
    let shared =
        |f: &str, p: &str| format!("geo.{f}: `{p}` shares memory with another array or with the library, and one of the two is changed\n");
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
        let object = emit(&dir, "geo.vow", options);
        let exe = compile(&dir, &source("geo.c"), &object, "wrong", &["-O1"]);
        for (what, says) in &all {
            let out = run_cmd(Command::new(&exe).arg(what), TIME);
            assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(133), "", &says[..]), "{what} {options:?}");
        }
    }
}

/// Eight threads of C in one library, which is loaded and closed three times. One more thread ends after it was closed.
#[test]
fn threads_of_c() {
    if none_here() {
        return;
    }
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
    let sanitizers = sanitizes(&dir, "-fsanitize=thread", &still);
    for options in [&[][..], &["--no-opt"]] {
        let out = vow(&[&["build", s(&dir.path("geo.vow")), "--emit", "shared"], options].concat());
        assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
        let library = dir.path(if cfg!(target_os = "macos") { "libgeo.dylib" } else { "libgeo.so" });
        for how in [&["-O2"][..], &["-O1", "-g", "-fsanitize=thread"]] {
            let sanitized = how.len() > 1;
            if sanitized && !sanitizers {
                continue;
            }
            let exe = dir.path("threads");
            let mut cc = Command::new("cc");
            cc.args(["-Wall", "-Wextra", "-Werror", "-pthread", "-I"]).arg(dir.path("")).args(how);
            done(cc.arg(source("threads.c")).arg("-o").arg(&exe).args(if cfg!(target_os = "linux") { &["-ldl"][..] } else { &[] }));
            let mut run = if sanitized { still(&exe) } else { Command::new(&exe) };
            let out = run_cmd(run.arg(&library), TIME);
            assert_eq!(
                (out.status, &out.stdout[..], &out.stderr[..]),
                (Some(0), &"12000 12000\n".repeat(3)[..], ""),
                "{options:?} {how:?}"
            );
        }
    }
}

/// `curve.vow` of docs/FFI.md with its program in C, as they stand there.
#[test]
fn the_example_of_the_guide() {
    if none_here() {
        return;
    }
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
    let object = emit(&dir, "curve.vow", &[]);
    let exe = compile(&dir, &dir.path("main.c"), &object, "main", &["-O2"]);
    let out = run_cmd(&mut Command::new(exe), TIME);
    assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), &want[..], ""));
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
        ("proc t.f(n: i64, f: proc(k: i64, ghost p: Eq(Bool, 0 < k, true)) -> i64) -> i64 { 1 }", "E3015", "C proves nothing"),
    ];
    let axiom = "proc t.g() -> Unit { }\naxiom t.a: (n: i64) -> Eq(Bool, n < n, false);\nexport fn t.f(n: i64, ref a: Array(i64, n)) -> i64 { Array.len(a) }\n";
    let more = [(axiom, "E3015", "a program with an `axiom` of its own can have no array of C")];
    let cases = cases.iter().map(|(f, code, says)| (format!("export {f}\n"), code, says));
    for (f, code, says) in cases.chain(more.iter().map(|(f, code, says)| (f.to_string(), code, says))) {
        let dir = TempDir::new("no-export");
        std::fs::write(dir.path("t.vow"), format!("{types}{f}")).expect("write");
        let out = vow(&["build", s(&dir.path("t.vow")), "--emit", "obj"]);
        assert_eq!(out.status, Some(1), "{f}: {}{}", out.stdout, out.stderr);
        assert!(out.stderr.contains(*code) && out.stderr.contains(*says), "{f}: {}", out.stderr);
        assert!(!dir.path("t.o").exists() && !dir.path("t.h").exists(), "{f}");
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
    if none_here() {
        return;
    }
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
            let _ = writeln!(vow, "export proc shape.f{n}({p}, run: proc({p}) -> {result}) -> {result} {{ run({}) }}", names.join(", "));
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
        let object = emit(&dir, "shape.vow", options);
        let exe = compile(&dir, &dir.path("shape.c"), &object, "shape", how);
        let out = run_cmd(&mut Command::new(exe), TIME);
        assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), "fine\n", ""), "{options:?} {how:?}");
    }
}
