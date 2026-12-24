//! The modules of the standard library that are written in Vow alone: containers, text formats, numbers.
//! `tests/std/NAME.vow` holds the tests of `std/NAME.vow`. Each file runs under `vow test`, and once more
//! as one program for WebAssembly under Node, where a heap block that is still in use at the end fails it.

mod common;
use common::*;

use std::process::Command;
use std::time::Duration;

/// Runs the tests of `tests/std/NAME.vow` on both targets.
fn passes(name: &str) {
    let file = root().join(format!("crates/cli/tests/std/{name}.vow"));
    let text = std::fs::read_to_string(&file).expect("read");
    let tests: Vec<&str> = text.lines().filter_map(|l| l.strip_prefix("proc ")?.split_once("() -> Bool")).map(|(n, _)| n).filter(|n| n.starts_with("test.")).collect();
    assert_eq!(tests.len(), text.matches("proc test.").count(), "{name}: a test that this function does not see");
    let native = run_cmd(Command::new(vow_bin()).args(["test", s(&file), "--timeout", "100"]), Duration::from_secs(300));
    assert_eq!(native.status, Some(0), "{name}:\n{}{}", native.stdout, native.stderr);
    assert!(native.stdout.contains(&format!("{} passed, 0 failed", tests.len())), "{name}:\n{}", native.stdout);

    let dir = TempDir::new(name);
    let calls: String = tests.iter().map(|t| format!("  io.print_str(if {t}() {{ \"\\nok {t}\\n\" }} else {{ \"\\nfailed {t}\\n\" }});\n")).collect();
    let all = dir.path("all.vow");
    std::fs::write(&all, format!("{text}\nproc main() -> i64 {{\n{calls}  0\n}}\n")).expect("write");
    let wasm = dir.path("all.wasm");
    let built = vow(&["build", s(&all), "--target", "wasm", "-o", s(&wasm)]);
    assert_eq!(built.status, Some(0), "{name}:\n{}", built.stderr);
    let runner = root().join("crates/cli/tests/run_wasm.mjs");
    let out = run_cmd(Command::new("node").arg(&runner).arg(&wasm), Duration::from_secs(300));
    assert_eq!(out.status, Some(0), "{name} in WebAssembly:\n{}{}", out.stdout, out.stderr);
    for t in &tests {
        assert!(out.stdout.contains(&format!("\nok {t}\n")), "{name}: {t} in WebAssembly");
    }
}

/// No module adds an assumption: the kernel proves all of it from the laws of the library.
fn adds_nothing_to_trust(name: &str) {
    let text = std::fs::read_to_string(root().join(format!("std/{name}.vow"))).expect("read");
    for line in text.lines() {
        assert!(!line.starts_with("axiom ") && !line.starts_with("builtin "), "std/{name}.vow: {line}");
    }
}

macro_rules! modules {
    ($($name:ident)*) => {
        const WITH_TESTS: &[&str] = &[$(stringify!($name)),*];
        $(
        #[test]
        fn $name() {
            adds_nothing_to_trust(stringify!($name));
            passes(stringify!($name));
        }
        )*
    };
}

modules! { deque heap set intset ordmap encoding url }

/// Compares `std/NAME.vow` with Node: `tests/std/peer/NAME.mjs` makes random and damaged inputs and knows
/// the answers, `tests/std/peer/NAME.vow` answers them.
fn agrees_with_node(name: &str) {
    let peer = root().join("crates/cli/tests/std/peer");
    let dir = TempDir::new(&format!("peer-{name}"));
    let program = dir.path("peer");
    let built = vow(&["build", s(&peer.join(format!("{name}.vow"))), "--target", "linux-x86_64", "-o", s(&program)]);
    assert_eq!(built.status, Some(0), "{name}:\n{}", built.stderr);
    let out = run_cmd(Command::new("node").arg(peer.join(format!("{name}.mjs"))).arg(&program), Duration::from_secs(300));
    assert_eq!(out.status, Some(0), "{name}:\n{}{}", out.stdout, out.stderr);
}

macro_rules! peers {
    ($($test:ident $name:ident)*) => {$(
        #[test]
        fn $test() {
            agrees_with_node(stringify!($name));
        }
    )*};
}

peers! { encoding_like_node encoding url_like_node url }

/// Every function of these modules that docs/LIBRARY.md names is declared.
#[test]
fn the_library_text_names_what_is_there() {
    let text = std::fs::read_to_string(root().join("docs/LIBRARY.md")).expect("read");
    let mut seen = 0;
    for name in text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')) {
        let Some((module, item)) = name.trim_end_matches('.').split_once('.') else { continue };
        if item == "vow" || !WITH_TESTS.contains(&module) {
            continue;
        }
        let source = std::fs::read_to_string(root().join(format!("std/{module}.vow"))).expect("read");
        let item = item.split('.').next().unwrap_or(item);
        let declared = ["fn", "proc", "type"].iter().any(|k| {
            source.lines().any(|l| {
                l.strip_prefix(&format!("{k} {module}.{item}")).is_some_and(|rest| !rest.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_'))
            })
        });
        assert!(declared, "docs/LIBRARY.md names `{module}.{item}`, which std/{module}.vow does not declare");
        seen += 1;
    }
    assert!(seen > 20, "{seen} names");
}
