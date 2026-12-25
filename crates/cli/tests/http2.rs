//! HTTP/2 (`std/hpack.vow`, `std/http2.vow` and what `std/http.vow` does with them): the examples of RFC 7541, talks with Node and curl in both directions,
//! frames that are wrong, floods of them, clients that take nothing, and noise.

mod outside;

use outside::*;
use std::process::Command;

/// Runs parts of `talk.mjs`.
fn talk(parts: &str) {
    let dir = Dir::new(&format!("http2-{parts}"));
    let exe = program("crates/cli/tests/http2/peer.vow").build(Target::Native);
    let mut cmd = Command::new("node");
    cmd.arg(root().join("crates/cli/tests/http2/talk.mjs")).arg(exe).env("PARTS", parts).env("DIR", &dir.0);
    let ran = cmd.output().expect("node");
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    assert!(ran.status.success(), "{parts}: {}{}", text(&ran.stdout), text(&ran.stderr));
    eprint!("{}", text(&ran.stdout));
}

#[test]
fn blocks_of_fields() {
    talk("blocks");
}

#[test]
fn a_server() {
    talk("server");
}

#[test]
fn a_server_with_tls() {
    talk("tls");
}

#[test]
fn a_client() {
    talk("client");
}

#[test]
fn frames_that_are_wrong() {
    talk("wrong");
}

#[test]
fn floods() {
    talk("floods");
}

#[test]
fn clients_that_are_slow() {
    talk("slow");
}

/// What comes byte by byte has the time of one message, and holds no thread or client for longer.
#[test]
fn what_drips() {
    talk("drips");
}

#[test]
fn noise() {
    talk("noise");
}

/// Two minutes for each of the two parsers, with other seeds each time: `cargo test --release --test http2 -- --ignored`.
#[test]
#[ignore = "takes two minutes"]
fn long_noise() {
    let seed = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).expect("a clock").as_secs();
    let dir = Dir::new("http2-long");
    let exe = program("crates/cli/tests/http2/peer.vow").build(Target::Native);
    let mut cmd = Command::new("node");
    cmd.arg(root().join("crates/cli/tests/http2/talk.mjs")).arg(exe).env("PARTS", "noise").env("DIR", &dir.0);
    let ran = cmd.env("SEEDS", format!("{seed},{}", seed + 1)).env("NOISE_MS", "120000").output().expect("node");
    assert!(ran.status.success(), "{}", String::from_utf8_lossy(&ran.stdout));
}
