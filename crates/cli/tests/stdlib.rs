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
    let tests: Vec<&str> =
        text.lines().filter_map(|l| l.strip_prefix("proc ")?.strip_suffix("() -> Bool {")).filter(|n| n.starts_with("test.")).collect();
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
    ($($name:ident)*) => {$(
        #[test]
        fn $name() {
            adds_nothing_to_trust(stringify!($name));
            passes(stringify!($name));
        }
    )*};
}

modules! { deque heap set intset ordmap }
