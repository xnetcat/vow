//! `std/mcp.vow` and `vow mcp`: servers and clients of the Model Context Protocol, spoken to by Node as the revisions of the protocol say.

mod outside;

use outside::*;
use std::process::Command;

/// Runs a part of `talk.mjs`.
fn talk(part: &str) {
    let dir = Dir::new(part);
    let exe = program("crates/cli/tests/mcp/peer.vow").build(Target::Native);
    let mut cmd = Command::new("node");
    cmd.arg(root().join("crates/cli/tests/mcp/talk.mjs")).arg(exe).env("PARTS", part);
    let ran = cmd.env("VOW", env!("CARGO_BIN_EXE_vow")).env("DIR", &dir.0).output().expect("node");
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    assert!(ran.status.success(), "{part}: {}{}", text(&ran.stdout), text(&ran.stderr));
    eprint!("{}", text(&ran.stdout));
}

#[test]
fn a_server_over_http() {
    talk("http");
}

#[test]
fn a_server_over_lines() {
    talk("stdio");
}

#[test]
fn a_client() {
    talk("client");
}

#[test]
fn noise() {
    talk("noise");
}

/// `vow mcp`: the commands as tools, for the files of one directory.
#[test]
fn the_commands_as_tools() {
    talk("tools");
}

/// `std/sse.vow`: what is written is read again, for any text.
#[test]
fn events() {
    let file = root().join("crates/cli/tests/mcp/sse.vow");
    let ran = Command::new(env!("CARGO_BIN_EXE_vow")).args(["test", "--no-cache"]).arg(file).output().expect("vow");
    assert!(ran.status.success(), "{}{}", String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
}
