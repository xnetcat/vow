//! Clients of `std/http.vow` that stop in the middle: of a handshake, a record, a head, a body or a frame. More of them than the server has threads hold up
//! nobody, their time ends however often they send one more byte, and a connection that was put aside loses nothing.

mod outside;

use outside::*;
use std::process::Command;

/// Runs a part of `talk.mjs`.
fn talk(part: &str) {
    let dir = Dir::new(&format!("stalls-{part}"));
    let exe = program("crates/cli/tests/stalls/peer.vow").build(Target::Native);
    let mut cmd = Command::new("node");
    cmd.arg(root().join("crates/cli/tests/stalls/talk.mjs")).arg(exe).env("PARTS", part).env("DIR", &dir.0);
    let ran = node(&mut cmd, 120);
    assert!(ran.status == Some(0), "{part}: {}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
    eprint!("{}", ran.lossy());
}

#[test]
fn more_than_threads() {
    talk("stalls");
}

#[test]
fn byte_by_byte() {
    talk("drips");
}

#[test]
fn cut_at_every_byte() {
    talk("cuts");
}

#[test]
fn the_end_of_a_server() {
    talk("end");
}

#[test]
fn unfinished_bodies() {
    talk("memory");
}

#[test]
fn fields_that_hold_more_than_was_sent() {
    talk("fields");
}

#[test]
fn goodbye_to_silent_clients() {
    talk("goodbye");
}
