//! Copies the kernel's own test programs into `OUT_DIR` so that `tests/kernel_suite.rs`
//! can run them with every accepted declaration re-verified (agreement test, part 2).
//! Only the module header lines that cannot appear inside `include!` are dropped.

use std::path::PathBuf;

const FILES: &[&str] = &["positive.rs", "v1.rs", "with_solver.rs", "infer_match.rs", "negative.rs", "attacks.rs"];

fn main() {
    let manifest = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap_or_default());
    let out = PathBuf::from(std::env::var("OUT_DIR").unwrap_or_default());
    for f in FILES {
        let src = manifest.join("../kernel/tests").join(f);
        println!("cargo:rerun-if-changed={}", src.display());
        let text = std::fs::read_to_string(&src).unwrap_or_default();
        let kept: Vec<&str> = text
            .lines()
            .filter(|l| {
                let t = l.trim_start();
                !(t.starts_with("//!") || t.starts_with("#![") || t == "mod common;")
            })
            .collect();
        let _ = std::fs::write(out.join(f), kept.join("\n"));
    }
}
