//! The functions of the library that run in another way on a processor with instructions for it (`crates/lower/src/quick.rs`) give the same as
//! their bodies in Vow. `std/quick.vow` compares them.

mod common;

use common::*;

fn text() -> String {
    std::fs::read_to_string(root().join("crates/cli/tests/std/quick.vow")).expect("read")
}

/// How often `quick.vow` compares: remainders of three kinds, three hashes, four kinds of base64, and base64 that is read.
const SAID: &str = "9408 9408 9408\n9920 9920 9920\n9920 9920 9920 9920\n20160 20160\n";

#[test]
fn both_ways_give_the_same() {
    let text = text();
    let dir = TempDir::new("quick-ways");
    let main = dir.path("main.vow");
    std::fs::write(&main, &text).expect("write");
    std::thread::scope(|scope| {
        scope.spawn(|| assert_eq!(everywhere("quick", &text).stdout, SAID));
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
    let quick: Vec<(&str, String)> = vow_lower::quick_functions().collect();
    assert!(!quick.is_empty());
    for (name, way) in quick {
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

/// Without AVX2 `shuffle` is a loop, so what has it does not run: the bodies are compared with themselves, and the rest as before.
#[cfg(target_os = "linux")]
#[test]
fn vectors_of_16_bytes() {
    use std::os::unix::fs::PermissionsExt;
    let target = vow_backend::Target::host().expect("a machine");
    let options = vow_backend::Options { vectors: vow_backend::Vectors::Base, ..Default::default() };
    let code = vow_backend::emit_native(&lowered(text()), &options, target).expect("builds");
    let dir = TempDir::new("quick-base");
    let exe = dir.path("main");
    std::fs::write(&exe, code).expect("write");
    std::fs::set_permissions(&exe, PermissionsExt::from_mode(0o755)).expect("chmod");
    let out = run_cmd(&mut std::process::Command::new(&exe), std::time::Duration::from_secs(100));
    assert_eq!((out.status, &*out.stdout), (Some(0), SAID), "{}", out.stderr);
}

/// The table goes by names, so a program must not have a function with one of them.
#[test]
fn nobody_else_has_these_names() {
    let quick = vow_lower::quick_functions();
    let names = quick.flat_map(|(name, way)| [name.to_string(), way]).filter(|n| !n.starts_with("Sys("));
    for name in names {
        let text = format!("fn {name}(a: i64) -> i64 {{ a }}\nproc main() -> i64 {{ {name}(0) }}\n");
        let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "t.vow", &text);
        let codes: Vec<String> = checked.diags.iter().map(|d| d.code.to_string()).collect();
        assert_eq!(codes, ["E1003"], "{name}");
    }
}
