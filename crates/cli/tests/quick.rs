//! The functions of the library that run in another way on a processor with instructions for it (`crates/lower/src/quick.rs`) give the same as
//! their bodies in Vow. `std/quick.vow` compares them.

mod common;
mod outside;
#[path = "../../backend/tests/common/processor.rs"]
mod processor_here;

use common::*;

fn text() -> String {
    std::fs::read_to_string(root().join("crates/cli/tests/std/quick.vow")).expect("read")
}

const LONG: std::time::Duration = std::time::Duration::from_secs(100);

/// How often `quick.vow` compares: remainders of three kinds, three hashes, four kinds of base64, base64 that is read, and both in buffers of all sizes.
const SAID: &str = "9408 9408 9408\n9920 9920 9920\n9920 9920 9920 9920\n20160 20160\n11041 11041\n";

#[test]
fn both_ways_give_the_same() {
    let text = text();
    let dir = TempDir::new("quick-ways");
    let main = dir.path("main.vow");
    std::fs::write(&main, &text).expect("write");
    std::thread::scope(|scope| {
        scope.spawn(|| assert_eq!(everywhere("quick", &text).stdout, SAID));
        scope.spawn(|| {
            let ran = outside::source("quick.vow", &text).run(outside::Target::Wasi, &[""; 0], b"", &dir.0);
            assert_eq!((ran.status, &*ran.lossy()), (Some(0), SAID), "wasi: {}", String::from_utf8_lossy(&ran.stderr));
        });
        for more in [&["--no-simd"][..], &["--no-simd", "--no-opt"]] {
            let args = [&["run", s(&main)], more].concat();
            scope.spawn(move || {
                let out = vow(&args);
                assert_eq!((out.status, &*out.stdout), (Some(0), SAID), "{more:?}: {}", out.stderr);
            });
        }
    });
}

fn lowered(text: String) -> vow_ir::Program {
    vow_kernel::with_big_stack(move || {
        let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "quick.vow", &text);
        assert!(checked.ok(), "{:?}", checked.diags);
        vow_lower::lower(checked.checker.env()).expect("lowers")
    })
}

/// Each function of the table is compared, and has both ways in the program: what runs instead, and what its body calls.
#[test]
fn every_function_of_the_table() {
    let text = text();
    let program = lowered(text.clone());
    let quick: Vec<(&str, String, i64)> = vow_lower::quick_functions().collect();
    assert!(!quick.is_empty());
    for (name, way, _) in quick {
        assert!(text.contains(&format!("{name}(")), "`quick.vow` does not compare `{name}`");
        let of = |f: &&vow_ir::Func| f.name == name || f.name.starts_with(&format!("{name}<"));
        let f = program.funcs.iter().find(of).unwrap_or_else(|| panic!("`{name}` is not in the program"));
        let body = format!("{:?}", f.body);
        let other = program.funcs.iter().position(|f| f.name == way);
        let way = other.map_or(way, |i| format!("Call {{ func: FuncId({i}),"));
        for part in ["Sys(Processor)", &way] {
            assert!(body.contains(part), "`{name}` has no `{part}`: {body}");
        }
        assert_eq!(body.matches("Call {").count(), 1 + usize::from(other.is_some()), "{name}: {body}");
    }
}

/// Without AVX2 `shuffle` is a loop, so what has it does not run: the bodies are compared with themselves, and the rest as before. The answers are the
/// known ones, too.
#[cfg(target_os = "linux")]
#[test]
fn vectors_of_16_bytes() {
    use std::os::unix::fs::PermissionsExt;
    let target = vow_backend::Target::host().expect("a machine");
    let options = vow_backend::Options { vectors: vow_backend::Vectors::Base, ..Default::default() };
    let dir = TempDir::new("quick-base");
    for (name, text, want) in [("ways", text(), SAID), ("known", known(), KNOWN)] {
        let code = vow_backend::emit_native(&lowered(text), &options, target).expect("builds");
        let exe = dir.path(name);
        std::fs::write(&exe, code).expect("write");
        std::fs::set_permissions(&exe, PermissionsExt::from_mode(0o755)).expect("chmod");
        let out = run_cmd(&mut std::process::Command::new(&exe), LONG);
        assert_eq!((out.status, &*out.stdout), (Some(0), want), "{}", out.stderr);
    }
}

/// `u64.quotient` is the instruction `div` on x86-64, which the backend finds by the name (`crates/backend/src/wide.rs`): nothing of its body
/// is left there. That both give the same is what `widths.vow` says, whose numbers are Python's, as WebAssembly and the interpreter run the body.
#[test]
fn the_quotient_of_128_bits_is_one_instruction() {
    let text =
        "import \"std/i128.vow\";\nimport \"std/option.vow\";\nimport \"std/time.vow\";\nproc main() -> i64 {\n  let n = time.now();\n  \
                if n != 0 { option.or(i128.mul_div(n *% 6364136223846793005, n +% 97000000679, n), 0) } else { 0 }\n}\n";
    let program = lowered(text.into());
    let mut other = program.clone();
    other.funcs.iter_mut().find(|f| f.name == "u64.quotient").expect("the function").name = "another".into();
    // `div` of a register, with 64 bits.
    let divides = |p: &vow_ir::Program| {
        let code = vow_backend::emit_native(p, &vow_backend::Options::default(), vow_backend::Target::X86_64Linux).expect("builds");
        let there = code.windows(3).filter(|w| matches!(w[0], 0x48 | 0x49) && w[1] == 0xF7 && w[2] & 0xF8 == 0xF0).count();
        (there, code.len())
    };
    let (with, without) = (divides(&program), divides(&other));
    assert!(with.0 > without.0 && with.1 + 200 < without.1, "{with:?} {without:?}");
}

/// The table goes by names, so a program must not have a function with one of them.
#[test]
fn nobody_else_has_these_names() {
    let quick = vow_lower::quick_functions();
    let names = quick.flat_map(|(name, way, _)| [name.to_string(), way]).filter(|n| !n.starts_with("Sys("));
    for name in names {
        let text = format!("fn {name}(a: i64) -> i64 {{ a }}\nproc main() -> i64 {{ {name}(0) }}\n");
        let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "t.vow", &text);
        let codes: Vec<String> = checked.diags.iter().map(|d| d.code.to_string()).collect();
        assert_eq!(codes, ["E1003"], "{name}");
    }
}

/// The comparison says nothing where the body is all that runs. So a program has to see what the processor has, here as Rust and the kernel say
/// it, and with it goes the other way (`every_function_of_the_table`, and `quick.rs` in `vow-lower`). Prints which of the functions do.
#[test]
fn the_other_ways_run_where_they_can() {
    use vow_backend::{Options, Vectors};
    // With base64, as only a program with vectors asks for AVX2.
    let text = "import \"std/crypto/hard.vow\";\nimport \"std/encoding.vow\";\nproc main() {\n  let t = encoding.base64(\"0123456789012345678901234567890123456789\");\n  \
                match hard.processor_once() { ok(all) => std.print_line($\"{all} {t}\"), error(code) => std.print_line(\"nobody knows\") };\n  Str.drop(t)\n}\n";
    let program = lowered(text.to_string());
    let dir = TempDir::new("quick-has");
    let compare = |what: &str, out: Out, has: i64| {
        let ways = |there: bool| {
            let some = vow_lower::quick_functions().filter(|(_, _, bit)| (has & bit != 0) == there).map(|(name, ..)| name);
            some.collect::<Vec<_>>().join(", ")
        };
        eprintln!("{what}: the other way for [{}], the body for [{}]", ways(true), ways(false));
        let want = format!("{has} MDEyMzQ1Njc4OTAxMjM0NTY3ODkwMTIzNDU2Nzg5MDEyMzQ1Njc4OQ==\n");
        assert_eq!((out.stdout.strip_suffix("main: 0\n").unwrap_or(&out.stdout), out.status), (&*want, Some(0)), "{what}: {}", out.stderr);
    };
    let plain = Options { optimize: false, ..Default::default() };
    let with = |vectors| Options { vectors, ..Default::default() };
    for (what, options) in
        [("as built", with(Vectors::Auto)), ("16 bytes", with(Vectors::Base)), ("--no-simd", with(Vectors::Off)), ("--no-opt", plain)]
    {
        let code = vow_backend::emit_native(&program, &options, vow_backend::Target::host().expect("a machine")).expect("builds");
        let exe = dir.path(&format!("main{}", std::env::consts::EXE_SUFFIX));
        outside::write_executable(&exe, &code);
        compare(what, run_cmd(&mut std::process::Command::new(&exe), LONG), processor_here::has(&options));
        let module = dir.path("m.wasm");
        std::fs::write(&module, vow_backend::emit_wasm(&program, &options).expect("builds")).expect("write");
        let runner = root().join("crates/cli/tests/run_wasm.mjs");
        let vectors = options.optimize && options.vectors != Vectors::Off;
        let has = if vectors { vow_ir::processor::SHUFFLE } else { 0 };
        compare(&format!("WebAssembly, {what}"), run_cmd(std::process::Command::new("node").arg(runner).arg(&module), LONG), has);
    }
}

/// What Node and Python say of the text of `known.vow`.
const KNOWN: &str = "\
sha1 4231a8a50a10fa9758db8ec71fdef855b751048a
sha256 1e9bc38cbf860b9ec31918b065f9b52476c549a782e0e7990bed8ce3868d2371
sha384 94c38db521ca733b8904c2d14b6e82d33dcfcc26e1318c579dbee1fc2f472019034e792263b9d46e90e700de2f6e7e91
sha512 00e36fccf193e59697a92b5ab24666ce6326d7fa16bf10832d0991ddc591112e9dfa6a636950ed9c4d67344a760654c2ff7785e1d60094d651038735b5dccabd
sha1 abc a9993e364706816aba3e25717850c26c9cd0d89d
sha256 abc ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
sha512 abc ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f
hmac256 30b7fb8eeeae6f980a87bdb8d037fb5cb3b9c86faabefcd72e27f00f0d96ff66
hmac384 7f153bf309d8388686729487264839b3acb45ac9745ee2842af1f1c251de1d476208a45cf7ac1a910f6544adf7bacd86
hmac512 f5caf39d10ed807217a8d0fb47be5f4d0dda0e332e0d545f3ec050bd5c68efce85101eccf3a9bd2c05d8a205c1ac746a6e8a27a49656ab424a84ceef23ba86f5
crc32 398207558
crc32c 3710836727
crc64 -1138436422801421530
base64 fefd1a9a6a2fa6be3815faed81d19c8ffeb5bce4aed9d681bc7ea33521599fab
unbase64 right
ed25519 right
ed25519 of another text wrong
";

const KNOWN_TEXT: &str = include_str!("std/known.vow");

/// A program that prints them.
fn known() -> String {
    format!("{KNOWN_TEXT}\nproc main() {{ std.print(known()) }}\n")
}

/// The answers are known, so a target where neither the body nor the other way runs as it should cannot hide behind the comparison of the two.
#[test]
fn known_answers_on_every_target() {
    let text = known();
    let program = outside::source("known.vow", &text);
    let (mut it, status) = program.interpret(|_| ());
    assert_eq!((status, String::from_utf8_lossy(&it.take_output()).as_ref()), (0, KNOWN), "the interpreter");
    let dir = TempDir::new("quick-known");
    let mut wrong = Vec::new();
    for target in outside::with_wasi() {
        let ran = program.run(target, &[""; 0], b"", &dir.0);
        if ran.lossy() != KNOWN || ran.status != Some(0) {
            wrong.push(format!("{target:?}: {:?}\n{}{}", ran.status, ran.lossy(), String::from_utf8_lossy(&ran.stderr)));
        }
    }
    let main = dir.path("main.vow");
    std::fs::write(&main, &text).expect("write");
    for (target, more) in [("wasm", "--no-opt"), ("wasm", "--no-simd"), ("wasi", "--no-opt"), ("wasi", "--no-simd")] {
        let module = dir.path("m.wasm");
        let built = vow(&["build", s(&main), "--target", target, more, "-o", s(&module)]);
        assert_eq!(built.status, Some(0), "{target} {more}: {}", built.stderr);
        let runner = root().join(format!("crates/cli/tests/run_{target}.mjs"));
        let ran =
            run_cmd(std::process::Command::new("node").args(["--no-warnings", "--no-turbo-fast-api-calls"]).arg(runner).arg(&module), LONG);
        let want = if target == "wasm" { format!("{KNOWN}main: 0\n") } else { KNOWN.to_string() };
        if (&ran.stdout, ran.status) != (&want, Some(0)) {
            wrong.push(format!("{target} {more}: {:?}\n{}{}", ran.status, ran.stdout, ran.stderr));
        }
    }
    let part = KNOWN_TEXT.replace("\nproc known()", "\nexport proc known()");
    let mut checked = vow_cli::check_program(vow_cli::new_checker(true, false), "known.vow", &part);
    assert!(checked.ok(), "{:?}", checked.diags);
    match vow_cli::component::build(&mut checked, "known", &vow_backend::Options::default()) {
        Err(e) => wrong.push(format!("a component: {e:?}")),
        Ok(c) => {
            std::fs::write(dir.path("module.wasm"), c.module).expect("write");
            let host = std::fs::read_to_string(root().join("crates/cli/tests/component.mjs")).expect("read");
            let script = dir.path("test.mjs");
            std::fs::write(&script, format!("{host}\nconst {{ text }} = await host();\nprocess.stdout.write(text(\"known\"));\n"))
                .expect("write");
            let ran = run_cmd(std::process::Command::new("node").arg(&script).current_dir(&dir.0), LONG);
            if (&*ran.stdout, ran.status) != (KNOWN, Some(0)) {
                wrong.push(format!("a component: {:?}\n{}{}", ran.status, ran.stdout, ran.stderr));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
