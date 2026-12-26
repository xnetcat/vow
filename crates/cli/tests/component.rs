//! `vow build --target component`.

mod outside;

use outside::{run, Dir};
use std::path::{Path, PathBuf};
use std::process::Command;
use vow_backend::Options;
use vow_cli::component::{build, Component};

fn made(name: &str, text: &str) -> Component {
    let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "p.vow", text);
    assert!(checked.ok(), "{:?}", checked.diags);
    let c = build(&checked, name, &Options::default()).unwrap_or_else(|d| panic!("{name}: {d:?}"));
    if let Some(tool) = tool() {
        same_as_theirs(&tool, name, &c);
    }
    c
}

/// Another tool makes the same component of the module and the `.wit` file, and finds it valid.
fn same_as_theirs(tool: &Path, name: &str, c: &Component) {
    let (ours, theirs) = (bare(&c.bytes), bare(&theirs(tool, c, &Dir::new(name))));
    let differs = ours.iter().zip(&theirs).position(|(a, b)| a != b);
    assert!(ours == theirs, "{name}: {} and {} bytes, the first that differs is {differs:?}", ours.len(), theirs.len());
}

/// The tool of Rust that makes components of modules, which the toolchain has beside its own linker.
fn tool() -> Option<PathBuf> {
    if cfg!(windows) {
        println!("skipped: the linker that it gets here is a script for a shell");
        return None;
    }
    let out = Command::new("rustc").args(["--print", "sysroot"]).output().ok()?;
    let sysroot = PathBuf::from(String::from_utf8(out.stdout).ok()?.trim());
    let mut host = std::fs::read_dir(sysroot.join("lib/rustlib")).ok()?.filter_map(|e| Some(e.ok()?.path().join("bin/wasm-component-ld")));
    let tool = host.find(|p| p.exists());
    if tool.is_none() {
        println!("skipped: the toolchain has no wasm-component-ld");
    }
    tool
}

/// What that tool makes of the module and the `.wit` file. It checks all it reads and the component that it writes.
fn theirs(tool: &Path, c: &Component, dir: &Dir) -> Vec<u8> {
    std::fs::write(dir.path("module.wasm"), &c.module).expect("write");
    std::fs::write(dir.path("world.wit"), &c.wit).expect("write");
    // It asks a linker for the module.
    let linker = "#!/bin/sh\nwhile [ $# -gt 0 ]; do [ \"$1\" = -o ] && out=$2; shift; done\nexec cp module.wasm \"$out\"\n";
    std::fs::write(dir.path("ld"), linker).expect("write");
    #[cfg(unix)]
    std::fs::set_permissions(dir.path("ld"), std::os::unix::fs::PermissionsExt::from_mode(0o755)).expect("chmod");
    let args = [
        "--wasm-ld-path",
        "./ld",
        "--validate-component=true",
        "--wasi-adapter",
        "none",
        "--component-type",
        "world.wit",
        "-o",
        "out.wasm",
        "x.o",
    ];
    let ran = run(Command::new(tool).args(args).current_dir(&dir.0), b"");
    assert_eq!(ran.status, Some(0), "{}\n{}", String::from_utf8_lossy(&ran.stderr), c.wit);
    std::fs::read(dir.path("out.wasm")).expect("read")
}

const PROGRAMS: [(&str, &str); 6] = [
    ("numbers", "export fn add(a: i64, b: i64) -> i64 { a + b }\nexport fn add_around(a: i64, b: i64) -> i64 { a +% b }\nexport fn half.of(x: f64, up: Bool) -> f64 { if up { x } else { x *. 0.5 } }\nexport fn is_even(n: i64) -> Bool { i64.rem(n, 2) == 0 }\nexport proc nothing() { }\n"),
    ("texts", "export fn twice(ref s: Str) -> Str { Str.concat(Str.clone(s), s) }\nexport fn len(s: Str, func: i64) -> i64 { let n = Str.len(s); Str.drop(s); n + func }\n"),
    (
        "tallies",
        "type Tally : Own { mk(n: i64, name: Str) }\n\
         export fn tally.new(name: Str) -> Tally { Tally.mk(0, name) }\n\
         export fn tally.add(t: Tally, n: i64) -> Tally { match t { mk(m, name) => Tally.mk(m + n, name) } }\n\
         export fn tally.count(ref t: Tally) -> i64 { match t { mk(n, name) => n } }\n\
         export fn tally.end(t: Tally) -> Str { match t { mk(n, name) => name } }\n",
    ),
    ("hosted", "extern proc next(n: i64, up: Bool) -> i64 = \"some.host\" \"next_one\";\nextern proc ok(x: f64) -> Bool = \"some.host\" \"ok\";\nexport proc f(n: i64) -> i64 { if ok(1.0) { next(n, true) } else { 0 } }\n"),
    (
        "maps",
        "import \"std/map.vow\";\nexport proc f(n: i64, ref s: Str) -> i64 { n + table.secret0() }\n",
    ),
    (
        "api",
        "import \"std/map.vow\";\ntype Future : Own { mk(n: i64) }\n\
         extern proc now() -> i64 = \"clock\" \"now\";\n\
         export proc new() -> Future { Future.mk(now() + table.secret1()) }\nexport fn list(o: Future) -> vec.Vec(i64) { match o { mk(n) => vec.push(vec.new(i64), n) } }\n\
         export fn len(ref v: vec.Vec(i64)) -> i64 { vec.len(v) }\nexport fn free(v: vec.Vec(i64)) -> Unit { vec.drop(v) }\n\
         export fn sum(a: i64, b: i64) -> i64 { a + b }\nexport fn difference(a: i64, b: i64) -> i64 { a - b }\n",
    ),
];

/// A component without its custom sections and those of the modules and components inside, which only say names.
fn bare(bytes: &[u8]) -> Vec<u8> {
    let outer = bytes[4] != 1; // else it is a module, whose sections 1 and 4 are something else
    let (mut out, mut at) = (bytes[..8].to_vec(), 8);
    while at < bytes.len() {
        let kind = bytes[at];
        let (mut size, mut shift) = (0, 0);
        loop {
            at += 1;
            size |= usize::from(bytes[at] & 127) << shift;
            shift += 7;
            if bytes[at] < 128 {
                break;
            }
        }
        at += 1;
        let body = &bytes[at..at + size];
        at += size;
        if kind != 0 {
            let body = if outer && matches!(kind, 1 | 4) { bare(body) } else { body.to_vec() };
            out.push(kind);
            out.extend(u32::try_from(body.len()).expect("size").to_be_bytes());
            out.extend(body);
        }
    }
    out
}

/// The same programs as components of `vow` and of the tool of the Bytecode Alliance that Rust has.
#[test]
fn components_are_those_of_another_tool() {
    for (name, text) in PROGRAMS {
        made(name, text);
    }
    // Names that are taken elsewhere: the interface, the world, the memory of the module in an interface, and those of the runtime.
    let state = "type T : Own { mk(n: i64) }\nextern proc next() -> i64 = \"HOST\" \"next\";\nexport proc begin() -> T { T.mk(next()) }\n\
                 export fn Memory(ref t: T) -> i64 { match t { mk(n) => n } }\nexport fn cabi_realloc(t: T) -> i64 { match t { mk(n) => n } }\n";
    for host in ["api", "names", "functions", "begin", "t", "wasi:random/random@0.2.0"] {
        made("names", &state.replace("HOST", host));
        made("api", &state.replace("HOST", host));
    }
}

/// Runs `script` with the module of a component: `host(imports)` starts it and does what the canonical ABI says of strings and resources.
fn in_node(name: &str, text: &str, script: &str) -> String {
    let dir = Dir::new(name);
    std::fs::write(dir.path("module.wasm"), made(name, text).module).expect("write");
    std::fs::write(dir.path("test.mjs"), format!("{}\n{script}", include_str!("component.mjs"))).expect("write");
    let ran = run(Command::new("node").arg("test.mjs").current_dir(&dir.0), b"");
    assert_eq!(ran.status, Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
    ran.text().to_owned()
}

#[test]
fn numbers_and_truth() {
    let script = "const { f } = await host();\n\
        say(f.add(2n ** 63n - 1n, 0n), f[\"half-of\"](5, 0), f[\"half-of\"](5, 1), f[\"half-of\"](5, 256), f[\"is-even\"](4n), f[\"is-even\"](3n), f.nothing());\n\
        say(f[\"add-around\"](2n ** 63n - 1n, 1n));\n\
        try { say(f.add(2n ** 63n - 1n, 1n)); } catch (e) { say(e.name); }";
    // A sum that does not fit is a trap: a component has nothing to say why.
    assert_eq!(in_node("numbers", PROGRAMS[0].1, script), "9223372036854775807 2.5 5 5 1 0 \n-9223372036854775808\nRuntimeError\n");
}

/// Strings of every small length, and that nothing is left of them.
#[test]
fn strings() {
    let script = r#"const { f, given, text, memory, realloc } = await host();
for (let n = 0; n < 70; n++) {
  const s = "x".repeat(n);
  if (text("twice", ...given(s)) !== s + s || f.len(...given(s), 5n) !== BigInt(n) + 5n) throw new Error(`${n}`);
}
say(text("twice", ...given("zażółć 🦀")));
// A host makes room longer and shorter, from nothing and to nothing.
let at = realloc(0, 0, 1, 3);
new Uint8Array(memory.buffer).set([97, 98, 99], at);
at = realloc(at, 3, 1, 4000);
new Uint8Array(memory.buffer).fill(100, at + 3, at + 4000);
at = realloc(at, 4000, 1, 5);
say(text("twice", at, 5), realloc(realloc(0, 0, 1, 9), 9, 1, 0) === realloc(0, 0, 1, 0));
const big = "y".repeat(100000);
for (let i = 0; i < 50; i++) text("twice", ...given(big));
const before = memory.buffer.byteLength;
for (let i = 0; i < 2000; i++) { text("twice", ...given(big)); f.len(...given(big), 0n); realloc(realloc(0, 0, 1, 90000), 90000, 1, 0); }
say(memory.buffer.byteLength === before);"#;
    assert_eq!(in_node("texts", PROGRAMS[1].1, script), "zażółć 🦀zażółć 🦀\nabcddabcdd true\ntrue\n");
}

/// A size above two gigabytes is no negative number, and room that there is not ends the program.
#[test]
fn too_long_strings() {
    let script = r#"for (const size of [2 ** 31, 2 ** 32 - 1, 2 ** 32 - 8, 2 ** 31 - 1 + 2 ** 30]) {
  const { realloc, memory } = await host();
  let at;
  try { at = realloc(0, 0, 1, size) >>> 0; } catch (e) { say(e instanceof WebAssembly.RuntimeError); continue; }
  say(at + size <= memory.buffer.byteLength);
}"#;
    assert_eq!(in_node("texts", PROGRAMS[1].1, script), "true\n".repeat(4));
}

/// A resource is the value itself whatever it is made of, and a handle ends when its value is given away.
#[test]
fn resources() {
    let text = "type Wide : Own { mk(n: i64) }\ntype Flag : Own { off, on }\ntype Pair : Own { two(a: i64, b: f64) }\n\
        export fn new.wide(n: i64) -> Wide { Wide.mk(n) }\nexport fn see(ref w: Wide) -> i64 { match w { mk(n) => n } }\n\
        export fn unwide(w: Wide) -> i64 { match w { mk(n) => n } }\n\
        export fn new.flag(b: Bool) -> Flag { if b { Flag.on } else { Flag.off } }\n\
        export fn unflag(f: Flag) -> Bool { match f { on => true, off => false } }\n\
        export fn new.pair(a: i64, b: f64) -> Pair { Pair.two(a, b) }\nexport fn first(p: Pair) -> i64 { match p { two(a, b) => a } }\nexport fn second(ref p: Pair) -> f64 { match p { two(a, b) => b } }\n";
    let script = r#"const { f, value, live } = await host();
const huge = 2n ** 62n + 12345678901n;
const w = f["new-wide"](huge), v = f["new-wide"](-1n);
say(f.see(value(w)), f.see(value(v)), f.unwide(w), f.unwide(v));
say(f.unflag(f["new-flag"](1)), f.unflag(f["new-flag"](0)));
const p = f["new-pair"](huge, 1.5), q = f["new-pair"](1n, 2.5);
say(f.second(value(p)), f.second(value(q)), f.first(p), live());"#;
    let want = "4611686030773066805 -1 4611686030773066805 -1\n1 0\n1.5 2.5 4611686030773066805 1\n";
    assert_eq!(in_node("resources", text, script), want);
}

/// Every hash map of a component has the secret that its host gave, and it asks for it once.
#[test]
fn random_numbers_and_functions_of_the_host() {
    let script = r#"let n = 0n;
const { f, given } = await host({ "wasi:random/random@0.2.0": { "get-random-u64": () => 2n ** 60n + ++n } });
const first = f.f(1n, ...given("a"));
say(first > 2n ** 60n, f.f(2n, ...given("")) - first, n > 0n);
const drawn = n;
f.f(1n, ...given("a"));
say(n === drawn);"#;
    assert_eq!(in_node("maps", PROGRAMS[4].1, script), "true 1 true\ntrue\n");
    let script = r#"const { f } = await host({ "some-host": { ok: (x) => (x === 1 ? 7 : 0), "next-one": (n, up) => n * 2n + BigInt(up) } });
say(f.f(20n));"#;
    assert_eq!(in_node("hosted", PROGRAMS[3].1, script), "41\n");
}

/// Two names in the program for one function of the host are one import.
#[test]
fn one_function_with_two_names() {
    let text = "extern proc a() -> i64 = \"some.host\" \"next_one\";\nextern proc b() -> i64 = \"some.host\" \"next_one\";\nextern proc c() -> i64 = \"some.host\" \"other\";\n\
                export proc f() -> i64 { a() * 100 + b() * 10 + c() }\n";
    let script = "let n = 0n;\nconst { f } = await host({ \"some-host\": { \"next-one\": () => ++n, other: () => 7n } });\nsay(f.f());";
    assert_eq!(in_node("two-names", text, script), "127\n");
}

/// Every word of WIT can be a name in a program.
#[test]
fn words_of_wit() {
    // `f64` is a function of Vow already.
    let words =
        "use func u8 u16 u32 u64 s8 s16 s32 s64 f32 char record resource own borrow flags variant enum bool string option result future \
                 stream list from static interface tuple world package constructor include async map union error.context";
    let text: String =
        words.split_whitespace().map(|w| format!("export fn {w}({}_: i64) -> i64 {{ {0}_ }}\n", w.replace('.', "_"))).collect();
    let c = made("words", &text);
    assert!(c.wit.contains("export %error-context: func("), "{}", c.wit);
}

/// What a component cannot be says so.
#[test]
fn refusals() {
    let many: String = (0..9).map(|i| format!("s{i}: Str, ")).collect();
    let cases = [
        ("proc main() -> i64 { 0 }\n".to_owned(), "has none"),
        ("export proc f() { io.print_i64(1); }\n".into(), "outside world"),
        ("import \"std/time.vow\";\nexport proc f() -> i64 { time.now() }\n".into(), "outside world"),
        (format!("export proc f({}) {{ }}\n", many.replace("s", "ref s").trim_end_matches(", ")), "more than 16"),
        ("extern proc say(ref s: Str) = \"a\" \"b\";\nexport proc f(ref s: Str) { say(s); }\n".into(), "takes a string"),
        ("export fn a.b(n: i64) -> i64 { n }\nexport fn a_b(n: i64) -> i64 { n }\n".into(), "two names of the program are `a-b`"),
        ("export fn f(a_b: i64, aB: i64) -> i64 { a_b }\n".into(), "two parameters of `f` are `a-b`"),
        ("type Tally : Own { mk(n: i64) }\nexport fn tally(n: i64) -> Tally { Tally.mk(n) }\n".into(), "two names of the program are `tally`"),
        (
            "extern proc a() -> i64 = \"h\" \"x_y\";\nextern proc b() -> i64 = \"h\" \"xY\";\nexport proc f() -> i64 { a() + b() }\n".into(),
            "\"x_y\" and \"xY\" of the host \"h\" are both `x-y`",
        ),
        (
            "extern proc a() -> i64 = \"some.host\" \"a\";\nextern proc b() -> i64 = \"some_host\" \"b\";\nexport proc f() -> i64 { a() + b() }\n".into(),
            "the hosts \"some.host\" and \"some_host\" are both `some-host`",
        ),
        (
            "extern proc a() -> i64 = \"x/y\" \"a\";\nextern proc b() -> i64 = \"x:y\" \"a\";\nexport proc f() -> i64 { a() + b() }\n".into(),
            "the hosts \"x/y\" and \"x:y\" are both `x-y`",
        ),
        ("export fn Memory(n: i64) -> i64 { n }\n".into(), "which is the name that its memory has"),
    ];
    for (text, want) in cases {
        let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "p.vow", &text);
        assert!(checked.ok(), "{text}{:?}", checked.diags);
        let Err(d) = build(&checked, "p", &Options::default()) else { panic!("built: {text}") };
        assert!(d[0].code == "E3900" && d[0].message.contains(want), "{text}{d:?}");
    }
}

/// The command writes the `.wit` file beside the component, under its name, and not over somebody's own.
#[test]
fn the_command() {
    let dir = Dir::new("command");
    std::fs::write(dir.path("p.vow"), PROGRAMS[0].1).expect("write");
    let vow = |args: &[&str]| {
        let ran = run(
            Command::new(env!("CARGO_BIN_EXE_vow")).args(["build", "p.vow", "--target", "component"]).args(args).current_dir(&dir.0),
            b"",
        );
        (ran.status, String::from_utf8_lossy(&ran.stderr).into_owned() + ran.text())
    };
    let (status, said) = vow(&["-o", "half_adder.wasm", "--small"]);
    assert!(status == Some(0) && said.contains("half_adder.wit beside it"), "{said}");
    let wit = std::fs::read_to_string(dir.path("half_adder.wit")).expect("read");
    assert!(wit.contains("package vow:half-adder;") && wit.contains("  export half-of: func(x: f64, up: bool) -> f64;\n"), "{wit}");
    assert!(std::fs::read(dir.path("half_adder.wasm")).expect("read").starts_with(b"\0asm\x0d\0\x01\0"));
    assert_eq!(vow(&["-o", "half_adder.wasm"]).0, Some(0), "its own file is written anew");
    std::fs::write(dir.path("p.wit"), "package my:own;\n\nworld w { }\n").expect("write");
    let (status, said) = vow(&[]);
    assert!(status == Some(2) && said.contains("is not from `vow build`") && !dir.path("p.wasm").exists(), "{said}");
    let (status, said) = vow(&["-o", "x.wit"]);
    assert!(status == Some(2) && said.contains("choose another one"), "{said}");
    for option in ["--threads", "--stoppable", "--loader"] {
        assert_eq!(vow(&[option]).0, Some(2), "{option}");
    }
}

/// Components in a host of the Bytecode Alliance: with the path of `wasmtime` in `VOW_WASMTIME`, as CI has it.
#[test]
fn components_in_wasmtime() {
    let Some(wasmtime) = std::env::var_os("VOW_WASMTIME") else {
        println!("skipped: VOW_WASMTIME is not set");
        return;
    };
    let dir = Dir::new("wasmtime");
    for (name, text) in PROGRAMS {
        for small in [false, true] {
            let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "p.vow", text);
            let c = build(&checked, name, &Options { small, ..Options::default() }).expect("build");
            std::fs::write(dir.path(&format!("{name}.wasm")), c.bytes).expect("write");
            let ran = run(Command::new(&wasmtime).args(["compile", "-o", "out.cwasm", &format!("{name}.wasm")]).current_dir(&dir.0), b"");
            assert_eq!(ran.status, Some(0), "{name}: {}", String::from_utf8_lossy(&ran.stderr));
        }
    }
    for (name, invoke, want) in [
        ("numbers", "add(9223372036854775806, 1)", "9223372036854775807"),
        ("numbers", "add-around(9223372036854775807, 1)", "-9223372036854775808"),
        ("numbers", "half-of(5, false)", "2.5"),
        ("numbers", "is-even(4)", "true"),
        ("texts", "twice(\"zażółć \")", "\"zażółć zażółć \""),
        ("texts", "twice(\"\")", "\"\""),
        ("texts", "len(\"żó\", 3)", "7"),
    ] {
        let ran = run(Command::new(&wasmtime).args(["run", "--invoke", invoke, &format!("{name}.wasm")]).current_dir(&dir.0), b"");
        assert_eq!((ran.status, ran.text().trim()), (Some(0), want), "{invoke}: {}", String::from_utf8_lossy(&ran.stderr));
    }
    // A sum that does not fit is a trap.
    let far = ["run", "--invoke", "add(9223372036854775807, 1)", "numbers.wasm"];
    let ran = run(Command::new(&wasmtime).args(far).current_dir(&dir.0), b"");
    let said = String::from_utf8_lossy(&ran.stderr);
    assert!(ran.status != Some(0) && ran.text().is_empty() && said.contains("wasm trap"), "{:?} {}{said}", ran.status, ran.text());
    // The secret of a hash map is there.
    let ran = run(Command::new(&wasmtime).args(["run", "--invoke", "f(1, \"\")", "maps.wasm"]).current_dir(&dir.0), b"");
    assert!(ran.status == Some(0) && ran.text().trim().parse::<i64>().is_ok(), "{}", String::from_utf8_lossy(&ran.stderr));
}

/// The other side proves nothing, so an export tests its conditions. A component has no standard error to say which was false.
#[test]
fn an_export_tests_its_conditions() {
    let text = "export fn half(n: i64) -> i64 where 2 <= n, n <= 100 { i64.div(n, 2) }\n\
                export fn first(ref s: Str) -> i64 where 0 < Str.len(s) { s[0] }\n";
    let c = made("conditions", text);
    let line = "  /// Traps unless `2 <= n`.\n  /// Traps unless `n <= 100`.\n  export half: func(n: s64) -> s64;\n";
    assert!(c.wit.contains(line), "{}", c.wit);
    let script = "const { f } = await host();
const traps = async (n) => { const { f } = await host(); try { f.half(n); return false; } catch (e) { return e instanceof WebAssembly.RuntimeError; } };
say(f.half(6n), await traps(1n), await traps(101n));\n";
    assert_eq!(in_node("conditions", text, script), "3 true true\n");
}
