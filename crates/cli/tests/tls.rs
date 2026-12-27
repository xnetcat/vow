//! `std/tls.vow`: the secrets of RFC 8448, what comes after a handshake, attacks on every message
//! and on the bytes of connections, and talks with OpenSSL and Node in both directions.

mod outside;

use outside::*;
use std::process::Command;

fn peer(mode: &str) -> String {
    let dir = Dir::new("tls");
    let ran = program("crates/cli/tests/tls/peer.vow").run(Target::Native, &[mode], b"", &dir.0);
    assert_eq!(ran.status, Some(0), "{mode}: {}", ran.text());
    ran.text().to_string()
}

/// All lines begin with `ok`, and there are as many as there should be.
fn all_well(text: &str, count: usize) {
    let wrong: Vec<&str> = text.lines().filter(|l| !l.starts_with("ok ")).collect();
    assert!(wrong.is_empty(), "{wrong:?}");
    assert_eq!(text.lines().count(), count);
}

#[test]
fn secrets_of_rfc_8448() {
    all_well(&peer("known"), 11);
}

#[test]
fn after_the_handshake() {
    all_well(&peer("late"), 2137);
}

/// Runs parts of `talk.mjs`; of its attacks every `step`th is made, on data of `size` MiB.
fn talk(parts: &str, seed: u64, step: usize, size: usize) {
    // Version 1.1.1 has not all of the options, and its server ends without the goodbye of TLS. LibreSSL is no OpenSSL.
    let version = Command::new("openssl").arg("version").output().map(|o| String::from_utf8_lossy(&o.stdout).into_owned());
    let version = version.unwrap_or_else(|e| e.to_string());
    let major = version.strip_prefix("OpenSSL ").and_then(|v| v.split('.').next()?.parse::<u32>().ok());
    assert!(major.is_some_and(|m| m >= 3), "these tests need OpenSSL 3 or later as `openssl`: {}", version.trim());
    let dir = Dir::new("talk");
    let exe = program("crates/cli/tests/tls/peer.vow").build(Target::Native);
    let mut cmd = Command::new("node");
    if parts == "web" {
        cmd.env("SERVER", program("examples/https_server.vow").build(Target::Native));
        cmd.env("FETCH", program("examples/fetch.vow").build(Target::Native));
    }
    cmd.arg(root().join("crates/cli/tests/tls/talk.mjs")).arg(exe).arg(&dir.0).args([seed.to_string(), step.to_string()]);
    cmd.env("PARTS", parts).env("SIZE", size.to_string());
    // The attacks are thousands of connections.
    let ran = node(&mut cmd, if parts == "web" { 120 } else { 240 });
    assert!(ran.status == Some(0), "{parts}: {}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
    eprint!("{}", ran.lossy());
}

#[test]
fn servers_and_clients_of_others() {
    talk("withServers,withClients,big", 1, 1, 8);
}

#[test]
fn certificates_that_are_wrong() {
    talk("refusals", 1, 1, 1);
}

#[test]
fn changed_messages() {
    talk("memory", 1, 29, 1);
}

#[test]
fn changed_bytes() {
    talk("attacks", 1, 29, 1);
}

/// A server of its own that has the right keys and says something wrong with them.
#[test]
fn servers_that_lie() {
    talk("lies", 1, 1, 1);
}

#[test]
fn sessions_that_go_on() {
    talk("sessions", 1, 1, 1);
}

/// Also with the first messages cut at every seventh place.
#[test]
fn key_exchange_with_ml_kem() {
    talk("hybrid", 1, 7, 1);
}

#[test]
fn certificates_of_clients_and_answers_about_certificates() {
    talk("clients,answers", 1, 1, 1);
}

#[test]
fn time_limits_and_noise() {
    talk("early,waits", 1, 1, 1);
}

#[test]
fn https_with_curl_and_node() {
    talk("web", 1, 1, 1);
}

#[test]
#[ignore = "takes minutes"]
fn every_byte_changed_and_much_data() {
    talk("memory,attacks", 5, 1, 1);
    talk("big", 5, 1, 100);
}
