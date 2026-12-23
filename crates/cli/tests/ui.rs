//! The web part of the standard library (`std/html.vow` and what builds on it), driven by the scripts in
//! `tests/browser/` under Node and, where a Chromium is found, in a real browser.

mod common;

use common::*;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

fn work_dir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("ui-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

/// Runs `tests/browser/NAME.mjs` with `args` and a new directory for its files as the last argument. The
/// script says on its standard error what it leaves out, and why.
fn script(name: &str, args: &[&Path], limit: u64) {
    if !Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
        eprintln!("skipping: node is not installed");
        return;
    }
    let dir = work_dir(name);
    let path = root().join("crates/cli/tests/browser").join(format!("{name}.mjs"));
    let res = run_cmd(Command::new("node").arg(path).args(args).arg(dir.join("files")), Duration::from_secs(limit));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(res.status == Some(0) && !res.timed_out, "{name}.mjs failed:\n{}{}", res.stdout, res.stderr);
    eprint!("{}", res.stderr);
}

/// Builds `tests/browser/NAME.vow` to WebAssembly.
fn build(name: &str) -> PathBuf {
    let source = root().join("crates/cli/tests/browser").join(format!("{name}.vow"));
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("ui-{}-{name}.wasm", std::process::id()));
    let res = vow(&["build", source.to_str().unwrap(), "--target", "wasm", "-o", out.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "vow build {} failed:\n{}{}", source.display(), res.stdout, res.stderr);
    out
}

#[test]
fn no_string_can_add_markup() {
    let wasm = build("html");
    script("html", &[&wasm], 300);
    let _ = std::fs::remove_file(wasm);
}

#[test]
fn pages_change_as_told() {
    let wasm = build("ui");
    script("ui", &[&wasm], 300);
    let _ = std::fs::remove_file(wasm);
}

#[test]
fn json_agrees_with_node() {
    let wasm = build("json");
    script("json", &[&wasm], 300);
    let _ = std::fs::remove_file(wasm);
}
