//! What HTTP has besides messages: ranges, tags, compression, forms with files, cookies, redirections, proxies, and connections that are used again
//! (`std/{content,multipart,cookie,client}.vow`), against Node.

mod outside;

use outside::*;
use std::process::Command;

/// Runs a part of `talk.mjs`.
fn talk(part: &str) {
    let dir = Dir::new(&format!("http-{part}"));
    let exe = program("crates/cli/tests/http_more/peer.vow").build(Target::Native);
    let mut cmd = Command::new("node");
    cmd.arg(root().join("crates/cli/tests/http_more/talk.mjs")).arg(exe).env("PARTS", part).env("DIR", &dir.0);
    let ran = node(&mut cmd, 120);
    assert!(ran.status == Some(0), "{part}: {}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
    eprint!("{}", ran.lossy());
}

#[test]
fn a_server() {
    talk("server");
}

#[test]
fn a_client() {
    talk("client");
}

#[test]
fn proxies() {
    talk("proxy");
}

/// Other certificates and proxies hold for connections that are open, too, and nothing leads from TLS to none.
#[test]
fn changes() {
    talk("changes");
}

#[test]
fn noise() {
    talk("noise");
}
