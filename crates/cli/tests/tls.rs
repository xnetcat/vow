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

fn needs_openssl_3() {
    // Version 1.1.1 has not all of the options, and its server ends without the goodbye of TLS. LibreSSL is no OpenSSL.
    let version = Command::new("openssl").arg("version").output().map(|o| String::from_utf8_lossy(&o.stdout).into_owned());
    let version = version.unwrap_or_else(|e| e.to_string());
    let major = version.strip_prefix("OpenSSL ").and_then(|v| v.split('.').next()?.parse::<u32>().ok());
    assert!(major.is_some_and(|m| m >= 3), "these tests need OpenSSL 3 or later as `openssl`: {}", version.trim());
}

/// Runs parts of `talk.mjs`; of its attacks every `step`th is made, on data of `size` MiB.
fn talk(parts: &str, seed: u64, step: usize, size: usize) {
    needs_openssl_3();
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

/// The client over TLS as a component of WASI 0.2 says of right and wrong servers what the native one says.
#[cfg(unix)]
#[test]
fn https_from_a_component() {
    use std::os::unix::fs::PermissionsExt;
    needs_openssl_3();
    let fetch = program("examples/fetch.vow");
    for target in hosts_of_two() {
        let dir = Dir::new(&format!("fetching-{target:?}"));
        let host = two(&fetch.build(target), target, &["/", "."]);
        let word = |w: &std::ffi::OsStr| format!("'{}'", w.to_str().expect("text"));
        let of_the_environment = host.get_envs().filter_map(|(k, v)| Some(format!("{}={} ", k.to_str()?, word(v?)))).collect::<String>();
        let line: Vec<String> = std::iter::once(host.get_program()).chain(host.get_args()).map(word).collect();
        let script = dir.path("fetch");
        std::fs::write(&script, format!("#!/bin/sh\n{of_the_environment}exec {} \"$@\"\n", line.join(" "))).expect("write");
        std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).expect("chmod");
        let mut cmd = Command::new("node");
        cmd.arg(root().join("crates/cli/tests/tls/talk.mjs")).arg("none").arg(&dir.0).args(["1", "1"]);
        let ran = node(cmd.env("PARTS", "fetching").env("FETCH", &script), 120);
        assert!(ran.status == Some(0), "{target:?}: {}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
        eprint!("{target:?}: {}", ran.lossy());
    }
}

/// Runs a part of `several.mjs`.
fn several(part: &str) {
    needs_openssl_3();
    let dir = Dir::new("several");
    let exe = program("crates/cli/tests/tls/several.vow").build(Target::Native);
    let mut cmd = Command::new("node");
    if part == "example" {
        cmd.env("EXAMPLE", program("examples/two_names.vow").build(Target::Native));
    }
    let ran = node(cmd.arg(root().join("crates/cli/tests/tls/several.mjs")).arg(exe).arg(&dir.0).env("PARTS", part), 120);
    assert!(ran.status == Some(0), "{part}: {}{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
}

/// By the name that the client asks for and the keys that it knows; and names that nobody has.
#[test]
fn servers_with_several_certificates() {
    several("choice");
}

/// By what the client says about signatures, for keys and in certificates.
#[test]
fn certificates_that_the_client_can_check_go_first() {
    several("signatures");
}

#[test]
fn certificates_exchanged_while_the_server_runs() {
    several("exchange");
}

#[test]
fn a_server_with_two_names() {
    several("example");
}

#[test]
fn lists_of_revoked_certificates_in_connections() {
    several("lists");
}

#[test]
#[ignore = "takes minutes"]
fn every_byte_changed_and_much_data() {
    talk("memory,attacks", 5, 1, 1);
    talk("big", 5, 1, 100);
}
