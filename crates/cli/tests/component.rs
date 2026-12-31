//! `vow build --target component`.

mod outside;

use outside::{run, slow_server, Dir};
use std::path::{Path, PathBuf};
use std::process::Command;
use vow_backend::Options;
use vow_cli::component::{build, Component};

fn made(name: &str, text: &str) -> Component {
    let mut checked = vow_cli::check_program(vow_cli::new_checker(true, true), "p.vow", text);
    assert!(checked.ok(), "{:?}", checked.diags);
    let c = build(&mut checked, name, &Options::default()).unwrap_or_else(|d| panic!("{name}: {d:?}"));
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
        "type Tally : Own { mk(n: i64, name: Str) } derive (free)\n\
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
        "import \"std/map.vow\";\ntype Future : Own { mk(n: i64) } derive (free)\n\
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
    let state = "type T : Own { mk(n: i64) } derive (free)\nextern proc next() -> i64 = \"HOST\" \"next\";\nexport proc begin() -> T { T.mk(next()) }\n\
                 export fn Memory(ref t: T) -> i64 { match t { mk(n) => n } }\nexport fn cabi_realloc(t: T) -> i64 { match t { mk(n) => n } }\n";
    for host in ["api", "names", "functions", "begin", "t", "wasi:random/random@0.2.0"] {
        made("names", &state.replace("HOST", host));
        made("api", &state.replace("HOST", host));
    }
    // Numbers from 64 on take a byte more in some places, and those from 128 on in all.
    let many: String = (0..130)
        .map(|i| format!("type T{i} : Own {{ t(n: i64) }} derive (free)\nexport fn make{i}(n: i64) -> T{i} {{ T{i}.t(n) }}\n"))
        .collect();
    made("many", &many);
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
    let text = "type Wide : Own { mk(n: i64) } derive (free)\ntype Flag : Own { off, on } derive (free)\ntype Pair : Own { two(a: i64, b: f64) } derive (free)\n\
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
    // The library has some of them, and there they are names of parameters.
    let line = |w: &str| match vow_cli::library_names::module_of(w) {
        Some(_) => format!("export fn of_{w}({w}: i64) -> i64 {{ {w} }}\n"),
        None => format!("export fn {w}({}_: i64) -> i64 {{ {0}_ }}\n", w.replace('.', "_")),
    };
    let text: String = words.split_whitespace().map(line).collect();
    let c = made("words", &text);
    assert!(c.wit.contains("export %error-context: func(") && c.wit.contains("export of-u8: func(%u8: s64)"), "{}", c.wit);
}

/// What a component cannot be says so.
#[test]
fn refusals() {
    let many: String = (0..9).map(|i| format!("s{i}: Str, ")).collect();
    let cases = [
        ("proc main() -> i64 { 0 }\n".to_owned(), "--target wasi2 makes a component that runs `main`"),
        ("proc hello(n: i64) -> Unit { io.print_i64(n); }\nexport proc f() { spawn hello(1); }\n".into(), "WASI 0.2 cannot start a thread"),
        (format!("export proc f({}) {{ }}\n", many.replace("s", "ref s").trim_end_matches(", ")), "more than 16"),
        ("extern proc say(ref s: Str) = \"a\" \"b\";\nexport proc f(ref s: Str) { say(s); }\n".into(), "takes a string"),
        ("export fn a.b(n: i64) -> i64 { n }\nexport fn a_b(n: i64) -> i64 { n }\n".into(), "two names of the program are `a-b`"),
        ("export fn f(a_b: i64, aB: i64) -> i64 { a_b }\n".into(), "two parameters of `f` are `a-b`"),
        ("type Tally : Own { mk(n: i64) } derive (free)\nexport fn tally(n: i64) -> Tally { Tally.mk(n) }\n".into(), "two names of the program are `tally`"),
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
        let mut checked = vow_cli::check_program(vow_cli::new_checker(true, false), "p.vow", &text);
        assert!(checked.ok(), "{text}{:?}", checked.diags);
        let Err(d) = build(&mut checked, "p", &Options::default()) else { panic!("built: {text}") };
        assert!(d[0].code == "E3900" && d[0].message.contains(want), "{text}{d:?}");
    }
}

/// Both targets write a `.wit` file, and one may take the place of the other's. A program without a `main` is told which of them is for it.
#[test]
fn two_targets_in_turn() {
    let dir = Dir::new("turns");
    std::fs::write(dir.path("p.vow"), "export fn f(n: i64) -> i64 { n }\nproc main() -> i64 { 0 }\n").expect("write");
    std::fs::write(dir.path("only.vow"), "export fn f(n: i64) -> i64 { n }\n").expect("write");
    let vow = |file: &str, target: &str| {
        let ran = run(Command::new(env!("CARGO_BIN_EXE_vow")).args(["build", file, "--target", target]).current_dir(&dir.0), b"");
        (ran.status, String::from_utf8_lossy(&ran.stderr).into_owned() + ran.text())
    };
    for target in ["component", "wasi2", "component"] {
        let (status, said) = vow("p.vow", target);
        assert_eq!(status, Some(0), "{target}: {said}");
        let wit = std::fs::read_to_string(dir.path("p.wit")).expect("read");
        assert!(wit.contains(&format!("`vow build --target {target}`")), "{wit}");
    }
    let (status, said) = vow("only.vow", "wasi2");
    assert!(status == Some(1) && said.contains("E3001") && said.contains("--target component"), "{said}");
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
            let mut checked = vow_cli::check_program(vow_cli::new_checker(true, false), "p.vow", text);
            let c = build(&mut checked, name, &Options { small, ..Options::default() }).expect("build");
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

/// Resources in a host that somebody else wrote: with the path of `jco` in `VOW_JCO`, as CI has it. It makes bindings for JavaScript,
/// whose handles end by `Symbol.dispose` or when the collector finds them.
#[test]
fn resources_in_jco() {
    let Some(jco) = std::env::var_os("VOW_JCO") else {
        println!("skipped: VOW_JCO is not set");
        return;
    };
    let text = "import \"std/vec.vow\";\ntype Tally : Own { tally(name: Str, all: vec.Vec(Str), n: i64) } derive (free)\n\
        extern proc ask(n: i64) -> i64 = \"host\" \"ask\";\n\
        export fn make(ref name: Str, n: i64) -> Tally { Tally.tally(Str.clone(name), vec.push(vec.new(Str), Str.clone(name)), n) }\n\
        export proc see(ref t: Tally) -> i64 { match t { tally(name, all, n) => ask(n) } }\n\
        export fn add(t: Tally, n: i64) -> Tally { match t { tally(name, all, m) => Tally.tally(name, all, m + n) } }\n\
        export proc end(t: Tally) -> Str {\n  match t { tally(name, all, n) => {\n    let m = ask(n);\n    vec.free_all(all, Str.drop);\n\
        let s = $\"{name} {m}\";\n    Str.drop(name);\n    s\n  } }\n}\n";
    let dir = Dir::new("jco");
    std::fs::write(dir.path("kept.wasm"), made("kept", text).bytes).expect("write");
    std::fs::write(dir.path("test.mjs"), include_str!("component_jco.mjs")).expect("write");
    let args = ["transpile", "kept.wasm", "-o", "out", "--instantiation", "sync", "-q"];
    let ran = run(Command::new(jco).args(args).current_dir(&dir.0), b"");
    assert_eq!(ran.status, Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
    let ran = run(Command::new("node").args(["--expose-gc", "test.mjs"]).current_dir(&dir.0), b"");
    assert_eq!((ran.status, ran.text()), (Some(0), "0 0\n1000 1000 1000 1000 true 0 0\n"), "{}", String::from_utf8_lossy(&ran.stderr));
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

/// A host that drops a handle has given up the value, and nothing of it is left. An export that takes a value frees it once: the
/// destructor of the handle that ends then does nothing.
#[test]
fn a_dropped_handle_is_freed() {
    let text = "export fn make(n: i64) -> Bytes(65536) { Bytes.new(65536, i64.and(n, 255)) }\nexport fn first(ref b: Bytes(65536)) -> i64 { b[0] }\n\
                export fn end(b: Bytes(65536)) -> i64 { let n = b[0]; Bytes.drop(b); n }\n\
                export fn same(b: Bytes(65536)) -> Bytes(65536) { b }\n";
    let script = r#"const { f, value, drop, live, blocks, memory } = await host();
say(blocks());
for (let i = 0; i < 20; i++) drop("bytes-n65536", f.make(1n));
const before = memory.buffer.byteLength;
for (let i = 0; i < 10000; i++) drop("bytes-n65536", f.make(1n));
say(blocks(), memory.buffer.byteLength === before);
let sum = 0n;
const kept = [];
for (let i = 0; i < 3000; i++) {
  let h = f.make(BigInt(i % 200));
  if (i % 4 === 3) h = f.same(h);
  sum += f.first(value(h));
  if (i % 3 === 0) sum -= f.end(h);
  else if (i % 3 === 1) (drop("bytes-n65536", h), (sum -= BigInt(i % 200)));
  else kept.push([h, BigInt(i % 200)]);
  if (kept.length > 9) {
    const [old, n] = kept.shift();
    if (f.first(value(old)) !== n) throw new Error(`${i}`);
    sum -= f.end(old);
  }
}
say(live(), blocks().split(" ")[0]);
for (const [h, n] of kept) (drop("bytes-n65536", h), (sum -= n));
say(sum, live(), blocks(), memory.buffer.byteLength < before + 32 * 65536);"#;
    assert_eq!(in_node("dropped", text, script), "0 0\n0 0 true\n9 9\n0 0 0 0 true\n");
}

/// Whatever a value holds is freed as the program would do it, for every type that can be a resource.
#[test]
fn destructors_of_every_type() {
    let text = "import \"std/vec.vow\";\nimport \"std/map.vow\";\nimport \"std/option.vow\";\n\
        type Leaf : Own { leaf(name: Str), none } derive (free)\n\
        type Tree(T: Own) : Own { node(here: T, more: vec.Vec(Leaf), left: Tree(T), right: Tree(T)), end } derive (free)\n\
        type Got : Own { ok(text: Str), error(why: vec.Vec(Str)) }\n\
        const size: i64 = 40;\n\
        extern proc freed(n: i64) = \"host\" \"freed\";\n\
        type Told : Own { told(n: i64, s: Str) }\n\
        proc Told.free(t: Told) { match t { told(n, s) => { Str.drop(s); freed(n) } } }\n\
        fn leaves(ref s: Str) -> vec.Vec(Leaf) { vec.push(vec.push(vec.new(Leaf), Leaf.leaf(Str.clone(s))), Leaf.none) }\n\
        export fn a(n: i64) -> Array(i64, 40) { Array.new(i64, 40, n) }\n\
        export fn a.again(n: i64) -> Array(i64, size) { Array.new(i64, size, n) }\n\
        export fn a.end(a: Array(i64, size)) -> i64 { let n = a[39]; Array.drop(a); n }\n\
        export fn b(n: i64) -> Bytes(0) { Bytes.new(0, 0) }\n\
        export fn c(ref s: Str) -> vec.Vec(Str) { vec.push(vec.push(vec.new(Str), Str.clone(s)), Str.clone(s)) }\n\
        export fn d(ref s: Str) -> vec.Vec(vec.Vec(Str)) { vec.push(vec.new(vec.Vec(Str)), vec.push(vec.new(Str), Str.clone(s))) }\n\
        export fn e(n: i64) -> vec.Vec(i64) { vec.push(vec.new(i64), n) }\n\
        export fn g(ref s: Str) -> Tree(Str) {\n\
          Tree.node(Str.clone(s), leaves(s), Tree.node(Str.clone(s), leaves(s), Tree.end(), Tree.end()), Tree.end())\n\
        }\n\
        export fn h(ref s: Str, good: Bool) -> Got { if good { Got.ok(Str.clone(s)) } else { Got.error(vec.push(vec.new(Str), Str.clone(s))) } }\n\
        export fn i(ref s: Str, some: Bool) -> option.Owned(Str) { if some { option.Owned.some(Str.clone(s)) } else { option.Owned.none() } }\n\
        export fn j(ref s: Str, n: i64) -> Told { Told.told(n, Str.clone(s)) }\n\
        export proc j.end(t: Told) { Told.free(t) }\n\
        export proc k(ref s: Str) -> map.Map(Str) {\n\
          match map.insert(map.new(Str), Str.clone(s), Str.clone(s)) { fresh(m) => m, replaced(m, old) => { Str.drop(old); m } }\n\
        }\n";
    let script = r#"const told = [];
const { f, value, given, live, blocks, drop } = await host({
  host: { freed: (n) => void told.push(n) },
  "wasi:random/random@0.2.0": { "get-random-u64": () => 7n },
});
const s = () => given("a text that is longer than a word");
const kinds = { a: ["array-i64-n40", 1n], b: ["bytes-n0", 1n], e: ["vec-vec-i64", 1n], c: ["vec-vec-str"], d: ["vec-vec-vec-vec-str"],
  g: ["tree-str"], k: ["table-table-str-str"], h: ["got", 1, 0], i: ["option-owned-str", 1, 0], j: ["told", 1n, 2n] };
for (const [name, [type, ...more]] of Object.entries(kinds)) {
  const makes = more.length ? more : [undefined];
  for (const m of [...makes, ...makes]) {
    const args = typeof m === "bigint" && name !== "j" ? [m] : m === undefined ? s() : [...s(), m];
    const some = [f[name](...args)];
    const full = blocks();
    drop(type, some[0]);
    if (blocks() !== "0 0") throw new Error(`${name}: ${full} and then ${blocks()}`);
  }
}
say(told.join(" "));
// One type by two names is one resource.
drop("array-i64-n40", f["a-again"](5n));
say(f["a-end"](f.a(7n)), f["a-end"](f["a-again"](8n)));
f["j-end"](f.j(...s(), 9n));
say(told.at(-1), told.length, live(), blocks());"#;
    assert_eq!(in_node("every-type", text, script), "1 2 1 2\n7 8\n9 5 0 0 0\n");
}

/// A host may make and drop handles while an export runs and has called it. What the export has is not touched by that.
#[test]
fn a_handle_dropped_while_an_export_runs() {
    let text = "import \"std/vec.vow\";\ntype Note : Own { note(text: Str, n: i64) } derive (free)\n\
                extern proc ask(n: i64) -> i64 = \"host\" \"ask\";\n\
                export fn new(s: Str, n: i64) -> Note { Note.note(s, n) }\n\
                export proc see(ref a: Note) -> Str { match a { note(text, n) => { let m = ask(n); $\"{text} {n} {m}\" } } }\n\
                export proc take(a: Note) -> Str { match a { note(text, n) => { let m = ask(n); let s = $\"{text} {n} {m}\"; Str.drop(text); s } } }\n";
    let script = r#"let within = () => 0n;
const h = await host({ host: { ask: (n) => within(n) } });
const make = (n) => h.f.new(...h.given(`note number ${n}`), BigInt(n));
let other = make(1);
const mine = make(2);
within = (n) => {
  h.drop("note", other);
  for (let i = 0; i < 50; i++) h.drop("note", make(i + 100));
  other = make(3);
  return n * 10n;
};
say(h.text("see", h.value(mine)));
say(h.text("take", mine));
say(h.text("take", make(4)), h.live());
h.drop("note", other);
say(h.live(), h.blocks());"#;
    assert_eq!(in_node("within", text, script), "note number 2 2 20\nnote number 2 2 20\nnote number 4 4 40 1\n0 0 0\n");
}

/// A resource whose value nothing frees is refused, and the message says at which export and what to write.
#[test]
fn a_resource_that_nothing_frees() {
    for (types, made, why) in [
        ("type T : Own { t(n: i64) }", "T", "there is no `T.free` (`derive (free)` at the type declares one)"),
        ("type T : Own { t(n: i64) }", "vec.Vec(T)", "there is no `T.free`"),
        (
            "type T : Own { t(n: i64) }\nfn T.free(t: T, n: i64) -> Unit { match t { t(_) => Unit.unit } }",
            "T",
            "it has to be `T.free(x: T) -> Unit`, and is `T.free(t: T, n: i64) -> Unit`",
        ),
        (
            "type T : Own { t(n: i64) }\nfn T.free(ref t: T) -> Unit { Unit.unit }",
            "T",
            "it has to be `T.free(x: T) -> Unit`, and is `T.free(ref t: T) -> Unit`",
        ),
        (
            "type T : Own { t(n: i64) }\nfn T.free(t: T) -> Unit where 1 <= 2 { match t { t(_) => Unit.unit } }",
            "T",
            "nothing proves its condition `Eq(Bool, 1 <= 2, true)` where a value is freed",
        ),
        (
            "type S(ghost n: i64) : Own { s(b: Bytes(n)) }\nfn S.free(x: S(64)) -> Unit { match x { s(b) => Bytes.drop(64, b) } }",
            "S(64)",
            "it has to be `S.free(ghost n: i64, x: S(n)) -> Unit`, and is `S.free(x: S(64)) -> Unit`",
        ),
        (
            "type Log : Own { log(n: i64) }\nextern proc gone(n: i64) = \"host\" \"gone\";\nproc Log.free(x: Log) { match x { log(n) => gone(n) } }",
            "deque.Deque(Log)",
            "`deque.free` takes a `fn` for what it holds, which the proc `Log.free` frees: make that a `fn`, or hold the `deque.Deque(Log)` in a type",
        ),
        ("type T : Own { t(n: i64) }", "arena.Arena(T)", "there is no `arena.Arena.free`: declare one at the type (`derive (free)`), or hold"),
        ("type T : Own { t(n: i64) }\nfn T.free(n: i64) -> Unit { Unit.unit }", "T", "what would free it does not fit: type mismatch"),
    ] {
        let text = format!("import \"std/vec.vow\";\nimport \"std/deque.vow\";\nimport \"std/arena.vow\";\n{types}\nexport fn see(ref x: {made}) -> i64 {{ 1 }}\n");
        let mut checked = vow_cli::check_program(vow_cli::new_checker(true, true), "p.vow", &text);
        assert!(checked.ok(), "{text}{:?}", checked.diags);
        let Err(d) = build(&mut checked, "p", &Options::default()) else { panic!("built: {text}") };
        let at = &text[d[0].span.start as usize..];
        assert!(d.len() == 1 && d[0].code == "E3900" && at.starts_with("export fn see"), "{at} {d:?}");
        assert!(d[0].message.contains(&format!("`{made}` cannot be a resource")) && d[0].notes[0].contains(why), "{d:?}");
    }
}

/// A destructor that only the second checker refuses is refused however often it is asked for: the kernel knows it from the first time on.
#[test]
fn both_checkers_have_to_accept_a_destructor() {
    let second = vow_cli::testing::RejectNamed::new("[dtor]0");
    let mut checked = vow_cli::check_program(vow_cli::new_checker_with(true, Some(Box::new(second))), "p.vow", PROGRAMS[2].1);
    assert!(checked.ok(), "{:?}", checked.diags);
    for round in 0..3 {
        let Err(d) = build(&mut checked, "p", &Options::default()) else { panic!("built in round {round}") };
        assert!(d.len() == 1 && d[0].message.contains("rejected by the test second checker"), "{round}: {d:?}");
    }
}

/// What these messages advise builds, and frees every value.
#[test]
fn what_is_advised_frees() {
    let sized = "type S(ghost n: i64) : Own { s(b: Bytes(n)) }\nfn S.free(ghost n: i64, x: S(n)) -> Unit { match x { s(b) => Bytes.drop(n, b) } }\n\
                 export fn make() -> S(64) { S.s(Bytes.new(64, 1)) }\n";
    let script =
        "const { f, drop, live, blocks } = await host();\nfor (let i = 0; i < 100; i++) drop(\"s-n64\", f.make());\nsay(live(), blocks());";
    assert_eq!(in_node("sized", sized, script), "0 0 0\n");
    let held = "import \"std/deque.vow\";\nimport \"std/vec.vow\";\ntype Log : Own { log(n: i64) }\nextern proc gone(n: i64) = \"host\" \"gone\";\n\
                proc Log.free(x: Log) { match x { log(n) => gone(n) } }\ntype Logs : Own { logs(all: deque.Deque(Log)) }\n\
                proc Logs.free(x: Logs) {\n  let logs(all) = x;\n  let deque(front, back, dry) = all;\n  vec.drain(front, Log.free);\n  vec.drain(back, Log.free)\n}\n\
                export fn make() -> Logs { Logs.logs(deque.push_back(deque.push_back(deque.new(Log), Log.log(1)), Log.log(2))) }\n";
    let script = "let gone = 0n;\nconst { f, drop, live, blocks } = await host({ host: { gone: (n) => { gone += n; } } });\n\
                  for (let i = 0; i < 100; i++) drop(\"logs\", f.make());\nsay(live(), blocks(), gone);";
    assert_eq!(in_node("held", held, script), "0 0 0 300\n");
    let boxed = "type Log : Own { log(n: i64) }\nextern proc gone(n: i64) = \"host\" \"gone\";\nproc Log.free(x: Log) { match x { log(n) => gone(n) } }\n\
                 type Box(A: Own) : Own { box(a: A) }\nfn Box.free(ghost A: Own, b: Box(A), drop: (x: A) -> Unit) -> Unit { match b { box(a) => drop(a) } }\n\
                 proc Box.free_with(ghost A: Own, b: Box(A), drop: proc(x: A)) { match b { box(a) => drop(a) } }\n\
                 export fn make() -> Box(Log) { Box.box(Log.log(3)) }\n";
    assert_eq!(in_node("boxed", boxed, &script.replace("logs", "box-log")), "0 0 0 300\n");
}

/// A component without resources has nothing for them.
#[test]
fn no_resources_no_destructors() {
    let has = |c: &Component| [&b"[dtor]"[..], b"$imports", b"resource"].map(|w| c.bytes.windows(w.len()).any(|b| b == w));
    assert_eq!(has(&made("numbers", PROGRAMS[0].1)), [false; 3]);
    assert_eq!(has(&made("tallies", PROGRAMS[2].1)), [true; 3]);
}

/// What the exports of these reach of the outside world is what the component imports, and nothing else.
const OUTSIDE: [(&str, &str, &[&str]); 11] = [
    ("now", "import \"std/time.vow\";\nexport proc f() -> i64 { time.now() }\n", &["clocks/wall-clock"]),
    ("steady", "import \"std/time.vow\";\nexport proc f() -> i64 { time.monotonic() }\n", &["clocks/monotonic-clock"]),
    ("sleep", "import \"std/time.vow\";\nexport proc f(ns: i64) { time.sleep(ns); }\n", &["io/poll", "clocks/monotonic-clock"]),
    ("random", "import \"std/random.vow\";\nexport proc f() -> i64 { match random.seed() { ok(n) => n, error(code) => code } }\n", &["random/random"]),
    ("say", "export proc f(ref s: Str) { print_line(s); }\n", &["io/error", "io/streams", "cli/stdout"]),
    ("warn", "import \"std/io.vow\";\nexport proc f(ref s: Str) { io.eprint_str(s); }\n", &["io/error", "io/streams", "cli/stderr"]),
    ("environment", "import \"std/env.vow\";\nexport proc f(ref s: Str) -> Str { match env.var(s) { value(v) => v, missing => \"none\", error(code) => \"error\" } }\n", &["cli/environment"]),
    (
        "files",
        "import \"std/fs.vow\";\n\
         export proc put(ref path: Str, ref s: Str) -> i64 { match fs.write(path, s) { ok => 0, error(code) => code } }\n\
         export proc add(ref path: Str, ref s: Str) -> i64 { match fs.append(path) { error(code) => code, ok(h) => {\n\
         \x20 let r = match io.write_all(h, s) { ok => 0, error(code) => code };\n  io.close(h);\n  r\n} } }\n\
         export proc get(ref path: Str) -> Str { match fs.read(path) { ok(s) => s, error(code) => $\"error {code}\" } }\n",
        // A time of a file has the type of the clock.
        &["io/error", "io/streams", "clocks/wall-clock", "filesystem/types", "filesystem/preopens"],
    ),
    (
        "talk",
        "import \"std/net.vow\";\n\
         export proc f(ref s: Str) -> i64 {\n\
         \x20 let ok(l) = net.listen(net.local(0)) else { error(code) => 0 - code };\n\
         \x20 let ok(a) = net.listener_address(l) else { error(code) => { net.close_listener(l); 0 - code } };\n\
         \x20 let ok(c) = net.connect(a, 0) else { error(code) => { net.close_listener(l); 0 - code } };\n\
         \x20 let r = match net.accept(l) { error(code) => 0 - code, ok(h) => {\n\
         \x20   io.write_all(h, s);\n    io.close(h);\n\
         \x20   match io.read_all(c) { ok(t) => { let n = Str.len(t); Str.drop(t); n }, error(code) => 0 - code }\n  } };\n\
         \x20 io.close(c);\n  net.close_listener(l);\n  r\n}\n",
        &[
            "io/error",
            "io/poll",
            "io/streams",
            "clocks/monotonic-clock",
            "sockets/network",
            "sockets/instance-network",
            "sockets/tcp",
            "sockets/tcp-create-socket",
        ],
    ),
    // It opens nothing, and uses the directories of the host all the same.
    (
        "names",
        "import \"std/fs.vow\";\n\
         proc code(d: io.Done) -> i64 { match d { ok => 0, error(code) => code } }\n\
         export proc f() -> i64 {\n\
         \x20 let a = if fs.exists(\"dir\") { 1 } else { 0 };\n\
         \x20 let b = code(fs.create_dir(\"dir\"));\n  let c = code(fs.rename(\"dir\", \"other\"));\n\
         \x20 let d = if fs.exists(\"other\") { 0 } else { 1 };\n\
         \x20 let e = code(fs.remove_dir(\"other\"));\n  let g = code(fs.remove(\"other\"));\n\
         \x20 a * 100000 + b * 10000 + c * 1000 + d * 100 + e * 50 + g\n}\n",
        &["clocks/wall-clock", "filesystem/types", "filesystem/preopens"],
    ),
    (
        "datagrams",
        "import \"std/net.vow\";\n\
         export proc f(ref s: Str) -> i64 {\n\
         \x20 let ok(u) = net.udp(net.local(0)) else { error(code) => 0 - code };\n\
         \x20 let ok(a) = net.udp_address(u) else { error(code) => { net.close_udp(u); 0 - code } };\n\
         \x20 net.send_to(u, a, s);\n\
         \x20 let r = match net.receive_from(u) { error(code) => 0 - code, ok(from, t) => { let n = Str.len(t); Str.drop(t); n } };\n\
         \x20 net.close_udp(u);\n  r\n}\n",
        &[
            "io/poll",
            "clocks/monotonic-clock",
            "sockets/network",
            "sockets/instance-network",
            "sockets/udp",
            "sockets/udp-create-socket",
        ],
    ),
];

/// The interfaces that a `.wit` file imports.
fn imports(wit: &str) -> std::collections::BTreeSet<String> {
    let name = |l: &str| Some(l.strip_prefix("  import wasi:")?.strip_suffix("@0.2.0;")?.to_owned());
    wit.lines().filter_map(name).collect()
}

#[test]
fn a_component_imports_what_it_needs() {
    for (name, text, want) in OUTSIDE {
        let c = made(name, text);
        assert_eq!(imports(&c.wit), want.iter().map(|w| w.to_string()).collect(), "{name}: {}", c.wit);
        assert_eq!(c.wit.matches("  import ").count(), want.len(), "{name}: {}", c.wit);
    }
}

/// What frees a value may reach the outside world, too, when the host drops the value.
#[test]
fn a_destructor_that_prints() {
    let text = "type Log : Own { log(n: i64) }\nproc Log.free(l: Log) { match l { log(n) => io.print_i64(n) } }\nexport fn make() -> Log { Log.log(7) }\n";
    let Some(jco) = std::env::var_os("VOW_JCO") else {
        println!("skipped: VOW_JCO is not set");
        return;
    };
    let dir = Dir::new("destructor");
    std::fs::write(dir.path("log.wasm"), made("log", text).bytes).expect("write");
    let ran = run(Command::new(&jco).args(["transpile", "log.wasm", "--name", "prog", "-q", "-o", "."]).current_dir(&dir.0), b"");
    assert_eq!(ran.status, Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
    let modules = Path::new(&jco).parent().and_then(Path::parent).expect("a directory");
    #[cfg(unix)]
    std::os::unix::fs::symlink(modules, dir.path("node_modules")).expect("link");
    let script = "import { api } from './prog.js';\nconst t = api.make();\nconsole.log('made');\nt[Symbol.dispose]();\n";
    std::fs::write(dir.path("test.mjs"), script).expect("write");
    let ran = run(Command::new("node").arg("test.mjs").current_dir(&dir.0), b"");
    assert_eq!((ran.status, ran.text()), (Some(0), "made\n7\n"), "{}", String::from_utf8_lossy(&ran.stderr));
}

/// A whole program is a component that another tool makes in the same way, too.
#[test]
fn programs_are_those_of_another_tool() {
    let Some(tool) = tool() else { return };
    let least = "proc main() -> i64 { 0 }\n";
    let read = |p: &str| std::fs::read_to_string(outside::root().join(p)).expect("read");
    let cases = [
        ("least".to_owned(), least.to_owned()),
        ("prints".into(), "proc main() -> i64 { print_line(\"hello\"); 3 }\n".into()),
        ("run".into(), "extern proc next(n: i64) -> i64 = \"cli\" \"run\";\nproc main() -> i64 { next(1) }\n".into()),
        ("wc".into(), read("examples/wc.vow")),
        ("files".into(), read("crates/cli/tests/outside/files.vow")),
        ("net".into(), read("crates/cli/tests/outside/net.vow")),
        ("serve".into(), read("crates/cli/tests/outside/serve.vow")),
    ];
    for (name, text) in cases {
        for small in [false, true] {
            let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "p.vow", &text);
            assert!(checked.ok(), "{name}: {:?}", checked.diags);
            let c = vow_cli::component::build_program(&checked, &name, &Options { small, ..Options::default() }).expect("build");
            same_as_theirs(&tool, &name, &c);
            if name == "least" {
                assert!(!c.wit.contains("import "), "{}", c.wit);
            }
        }
    }
}

/// Exports with files, streams, clocks and random numbers in both hosts.
#[test]
fn exports_that_reach_the_outside() {
    let dir = Dir::new("exports");
    let build = |name: &str| {
        let (_, text, _) = OUTSIDE.iter().find(|(n, ..)| *n == name).expect("a program");
        std::fs::write(dir.path(&format!("{name}.wasm")), made(name, text).bytes).expect("write");
    };
    OUTSIDE.iter().for_each(|(name, ..)| build(name));
    if let Some(wasmtime) = std::env::var_os("VOW_WASMTIME") {
        let invoke = |name: &str, call: &str| {
            let mut c = Command::new(&wasmtime);
            c.args(["run", "--dir", ".", "-S", "inherit-network", "--env", "WHO=me", "--invoke", call]).arg(format!("{name}.wasm"));
            let ran = run(c.current_dir(&dir.0), b"");
            let said = String::from_utf8_lossy(&ran.stderr).into_owned();
            assert_eq!(ran.status, Some(0), "{call}: {said}");
            (ran.text().trim_end().to_owned(), said)
        };
        let number = |name: &str| invoke(name, "f()").0.parse::<i64>().expect("a number");
        assert!(number("now") > 1_600_000_000_000_000_000 && number("steady") >= 0 && number("random") != number("random"));
        assert_eq!(invoke("say", "f(\"hello\")").0, "hello\n()");
        assert_eq!(invoke("warn", "f(\"hello\")"), ("()".into(), "hello".into()));
        assert_eq!(invoke("sleep", "f(1000000)").0, "()");
        assert_eq!((invoke("environment", "f(\"WHO\")").0, invoke("environment", "f(\"NOBODY\")").0), ("\"me\"".into(), "\"none\"".into()));
        assert_eq!(invoke("files", "put(\"a\", \"one\")").0, "0");
        assert_eq!(invoke("files", "add(\"a\", \" two\")").0, "0");
        assert_eq!((invoke("files", "get(\"a\")").0, invoke("files", "get(\"b\")").0), ("\"one two\"".into(), "\"error 2\"".into()));
        assert_ne!(invoke("files", "put(\"../a\", \"one\")").0, "0");
        assert_eq!(invoke("talk", "f(\"twelve bytes\")").0, "12");
        assert_eq!((invoke("names", "f()").0, invoke("datagrams", "f(\"twelve bytes\")").0), ("2".into(), "12".into()));
    }
    let Some(jco) = std::env::var_os("VOW_JCO") else {
        println!("skipped: VOW_JCO is not set");
        return;
    };
    for (name, ..) in OUTSIDE {
        let args = ["transpile", &format!("{name}.wasm"), "--name", "prog", "--instantiation", "sync", "-q", "-o", name];
        let ran = run(Command::new(&jco).args(args).current_dir(&dir.0), b"");
        assert_eq!(ran.status, Some(0), "{name}: {}", String::from_utf8_lossy(&ran.stderr));
    }
    std::fs::write(dir.path("test.mjs"), include_str!("component_outside.mjs")).expect("write");
    let shim = Path::new(&jco).parent().and_then(Path::parent).expect("a directory").join("@bytecodealliance/preview2-shim");
    let ran = run(Command::new("node").arg("test.mjs").arg(shim).env("WHO", "me").current_dir(&dir.0), b"");
    let want = "true true true\nhello\ntrue\nme none\n0 0 one two error 2 true\n2000 rounds\n12 12\n2 12\n";
    let said = String::from_utf8_lossy(&ran.stderr);
    assert_eq!((ran.status, ran.text(), &*said), (Some(0), want, "hello\n"));
}

/// An export that closes a connection returns when the other side has everything and its end, although nobody calls the component again. So does the
/// destructor of a value that has a connection.
#[test]
fn an_export_that_leaves_a_connection() {
    let dir = Dir::new("leaves");
    std::fs::write(dir.path("leaves.wasm"), made("leaves", include_str!("outside/leaves.vow")).bytes).expect("write");
    let wait = std::time::Duration::from_secs(60);
    if let Some(wasmtime) = std::env::var_os("VOW_WASMTIME") {
        let (port, came) = slow_server();
        let mut c = Command::new(wasmtime);
        c.args(["run", "-S", "inherit-network", "--env", "WHO=me", "--invoke", &format!("send({port}, \"WHO\")"), "leaves.wasm"]);
        let ran = run(c.current_dir(&dir.0), b"");
        let came = came.recv_timeout(wait).expect("a connection").expect("the end");
        let said = String::from_utf8_lossy(&ran.stderr);
        assert!(0 < came && ran.status == Some(0), "{came} came, {:?} {said}", ran.status);
        assert_eq!(ran.text().trim(), format!("\"{came} me\""), "{said}");
    }
    let Some(jco) = std::env::var_os("VOW_JCO") else {
        println!("skipped: VOW_JCO is not set");
        return;
    };
    let args = ["transpile", "leaves.wasm", "--name", "prog", "--instantiation", "sync", "-q", "-o", "leaves"];
    let ran = run(Command::new(&jco).args(args).current_dir(&dir.0), b"");
    assert_eq!(ran.status, Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
    let test = include_str!("component_outside.mjs").split("const [now,").next().expect("how to load one");
    let last = "const c = await load(\"leaves\");\nconst port = BigInt(process.argv[3]);\nlet n;\n\
                if (process.argv[4] === \"drop\") {\n  const t = c.open(port);\n  n = `${c.sent(t)} me`;\n  t[Symbol.dispose]();\n} else {\n  n = c.send(port, \"WHO\");\n}\n\
                console.log(n);\n// Whoever started this has seen the end of the connection when this ends.\nreadFileSync(0);\n";
    std::fs::write(dir.path("test.mjs"), format!("{test}{last}")).expect("write");
    let shim = Path::new(&jco).parent().and_then(Path::parent).expect("a directory").join("@bytecodealliance/preview2-shim");
    for how in ["send", "drop"] {
        let (port, came) = slow_server();
        let pipe = std::process::Stdio::piped;
        let mut node = Command::new("node");
        node.arg("test.mjs").arg(&shim).args([&port.to_string(), how]).env("WHO", "me").current_dir(&dir.0);
        let mut child = node.stdin(pipe()).stdout(pipe()).stderr(pipe()).spawn().expect("start");
        let input = child.stdin.take();
        let came = came.recv_timeout(wait);
        drop(input);
        if came.is_err() {
            child.kill().expect("end it");
        }
        let ran = child.wait_with_output().expect("wait");
        let (sent, said) = (String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
        let came = came.expect("a connection").unwrap_or_else(|e| panic!("{how}: no end: {e}; {sent} {said}"));
        assert!(0 < came && sent.trim() == format!("{came} me"), "{how}: {came} came, {sent} {said}");
    }
}
