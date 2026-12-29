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
    let ran = node(&mut cmd, 120);
    assert!(ran.status == Some(0), "{parts}: {}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
    eprint!("{}", ran.lossy());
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

/// A server that has said everything and is silent after that, and one that goes away in the middle.
#[test]
fn servers_that_are_silent() {
    talk("silent");
}

/// Bodies that do not come, next to requests that are complete.
#[test]
fn beside_a_slow_body() {
    talk("beside");
}

/// A frame of which only a part is there when the time of a body is over: at many places, for each way to run a server, with TLS, and for the client.
#[test]
fn frames_that_are_cut() {
    talk("cuts");
}

/// A body that is waited for gets no more memory because of what the client does beside it, and more time only while the server answers something else.
#[test]
fn time_and_memory_of_bodies() {
    talk("limits");
}

/// The time of a body runs only while the server listens to its connection.
#[test]
fn bodies_behind_long_answers() {
    talk("away");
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
    cmd.env("SEEDS", format!("{seed},{}", seed + 1)).env("NOISE_MS", "120000");
    let ran = node(&mut cmd, 300);
    assert!(ran.status == Some(0), "{}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
}
