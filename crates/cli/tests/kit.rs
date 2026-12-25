//! The boxes and controls of `std/ui/`: on the stage, which needs no browser; under Node; and, where a Chromium is found,
//! as pages, together with the programs of `examples/ui/`.

mod common;

use common::*;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

fn has_node() -> bool {
    let is = Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success());
    if !is {
        eprintln!("skipping: node is not installed");
    }
    is
}

fn work_dir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("kit-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

/// `tests/browser/NAME.mjs` with `what` and a directory for the files of the browser.
fn script(name: &str, what: &Path, dir: &Path) {
    let path = root().join("crates/cli/tests/browser").join(format!("{name}.mjs"));
    let res = run_cmd(Command::new("node").arg(path).arg(what).arg(dir.join("files")), Duration::from_secs(300));
    assert!(res.status == Some(0) && !res.timed_out, "{name}.mjs failed:\n{}{}", res.stdout, res.stderr);
    eprint!("{}", res.stderr);
}

/// Runs the tests in `file`, of which there are `n`.
fn on_the_stage(file: &str, n: usize) {
    let res = vow(&["test", root().join(file).to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{file}:\n{}{}", res.stdout, res.stderr);
    assert!(format!("{}{}", res.stdout, res.stderr).contains(&format!("{n} passed, 0 failed")), "{file}:\n{}{}", res.stdout, res.stderr);
}

#[test]
fn the_controls_do_what_their_keys_say() {
    on_the_stage("crates/cli/tests/ui/kit.vow", 11);
}

#[test]
fn the_example_programs_pass_their_tests() {
    std::thread::scope(|s| {
        for (name, n) in [("gallery", 3), ("board", 3), ("mail", 2), ("settings", 2)] {
            s.spawn(move || on_the_stage(&format!("examples/ui/{name}.vow"), n));
        }
    });
}

/// A page that went through many pictures is the same as one that begins with the last of them.
#[test]
fn a_page_changes_to_what_is_drawn() {
    if !has_node() {
        return;
    }
    let dir = work_dir("pictures");
    let (source, wasm) = (root().join("crates/cli/tests/browser/kit.vow"), dir.join("kit.wasm"));
    let res = vow(&["build", source.to_str().unwrap(), "--target", "wasm", "-o", wasm.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    script("kit", &wasm, &dir);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn the_example_pages_work_with_the_keyboard() {
    if !has_node() {
        return;
    }
    let dir = work_dir("apps");
    for name in ["gallery", "board", "mail", "settings"] {
        let (source, out) = (root().join(format!("examples/ui/{name}.vow")), dir.join("pages").join(name));
        std::fs::create_dir_all(dir.join("pages")).expect("create");
        let res = vow(&["build", source.to_str().unwrap(), "--target", "web", "-o", out.to_str().unwrap()]);
        assert_eq!(res.status, Some(0), "{name}: {}{}", res.stdout, res.stderr);
    }
    script("kit_apps", &dir.join("pages"), &dir);
    let _ = std::fs::remove_dir_all(&dir);
}
