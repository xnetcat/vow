//! The primitives of `std/crypto`: published vectors, the answers of Node's crypto module (OpenSSL)
//! and of its big integers on many inputs, on every target; and whether the machine code does
//! the same work whatever the secrets are.

mod outside;

use outside::*;
use std::path::Path;
use std::process::Command;

const TOOL: &str = "crates/cli/tests/crypto/tool.vow";

/// Asks `tool.vow` all questions in one run and compares the answers. `!x` means anything but `x`.
fn compare(target: Target, what: &str, asked: &[(String, String)]) {
    let questions: String = asked.iter().map(|(q, _)| format!("{q}\n")).collect();
    let ran = program(TOOL).run::<&str>(target, &[], questions.as_bytes(), Path::new("."));
    assert_eq!(ran.status, Some(0), "{what} on {target:?}: {}", ran.text());
    let answers: Vec<&str> = ran.text().lines().collect();
    for ((question, want), answer) in asked.iter().zip(&answers) {
        let right = want.strip_prefix('!').map_or(want == answer, |not| not != *answer);
        assert!(right, "{what} on {target:?}: {question}\n  gives {answer}\n  not   {want}");
    }
    assert_eq!(answers.len(), asked.len(), "{what} on {target:?}");
}

fn vectors() -> Vec<(String, String)> {
    let text = std::fs::read_to_string(root().join("crates/cli/tests/crypto/vectors.txt")).unwrap();
    let pair = |line: &str| line.split_once(" = ").map(|(q, a)| (q.to_string(), a.to_string())).unwrap();
    text.lines().filter(|l| !l.starts_with('#')).map(pair).collect()
}

fn asked_of_node(group: &str, count: usize, seed: u64) -> Vec<(String, String)> {
    asked_of("oracle.mjs", &[group, &count.to_string(), &seed.to_string()])
}

/// The questions and answers that a script prints.
fn asked_of(script: &str, args: &[&str]) -> Vec<(String, String)> {
    let mut cmd = Command::new("node");
    cmd.arg(root().join("crates/cli/tests/crypto").join(script)).args(args);
    let ran = run(&mut cmd, b"");
    assert_eq!(ran.status, Some(0), "{script} {args:?}: {}", String::from_utf8_lossy(&ran.stderr));
    ran.text().lines().map(|l| l.split_once('\t').map(|(q, a)| (q.to_string(), a.to_string())).unwrap()).collect()
}

#[test]
fn published_vectors() {
    for target in TARGETS {
        compare(target, "vectors", &vectors());
    }
}

/// How many random questions of each kind; the wide test asks 25 times as many.
const GROUPS: &[(&str, usize)] = &[
    ("sha", 420), ("hmac", 150), ("chacha", 360), ("gcm", 380), ("f25519", 2000), ("x25519", 60), ("power", 120), ("ecdsa", 24),
    ("rsa", 10), ("base64", 400), ("signature", 200), ("time", 300), ("ecdh", 20), ("keys", 8),
];

#[test]
fn random_inputs_give_what_openssl_gives() {
    for (group, count) in GROUPS {
        for target in TARGETS {
            compare(target, group, &asked_of_node(group, *count, 7));
        }
    }
}

/// Certificates that are good or wrong in one way each, and one with every third byte changed or missing.
#[test]
fn certificates() {
    for target in TARGETS {
        compare(target, "certificates", &asked_of("certs.mjs", &[]));
    }
}

#[test]
#[ignore = "takes minutes"]
fn many_random_inputs() {
    for seed in 100..110 {
        for (group, count) in GROUPS {
            compare(Target::Native, group, &asked_of_node(group, count * 5, seed));
        }
    }
}

/// Instructions and branches of `secret.vow` with these secrets, the fewest of some runs: what
/// interrupts the program is counted as well, one instruction each time. `None` without `perf`.
fn work(what: &str, secrets: &[u8]) -> Option<(i64, i64)> {
    let exe = program("crates/cli/tests/crypto/secret.vow").build(Target::Native);
    let count = || {
        let mut cmd = Command::new("perf");
        cmd.args(["stat", "-x,", "-e", "instructions:u,branches:u"]).arg(&exe).arg(what);
        cmd.stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
        let mut child = cmd.spawn().ok()?;
        std::io::Write::write_all(&mut child.stdin.take()?, secrets).ok()?;
        let out = child.wait_with_output().ok()?;
        assert!(out.status.code() != Some(1), "{what} gave no result");
        let text = String::from_utf8_lossy(&out.stderr).into_owned();
        let mut counts = text.lines().filter_map(|l| l.split(',').next()?.parse().ok());
        Some((counts.next()?, counts.next()?))
    };
    let runs: Vec<(i64, i64)> = (0..5).map(|_| count()).collect::<Option<_>>()?;
    runs.into_iter().min()
}

/// The time must not depend on secrets: neither which branches are taken nor how often. (Which
/// addresses are read is not seen here; the sources use no secret as an index.)
#[test]
fn the_same_work_for_all_secrets() {
    if work("sha256", b"abc").is_none() {
        eprintln!("skipped: `perf stat` cannot count instructions here");
        return;
    }
    let cases = [
        ("sha256", 500), ("sha384", 500), ("hkdf", 32), ("chacha-seal", 1532), ("chacha-open", 1532), ("aes128-seal", 1516),
        ("aes256-seal", 1532), ("aes256-open", 1532), ("x25519", 64),
        ("power", 384), ("ecdsa-256", 32), ("ecdsa-384", 48), ("ecdh", 32),
    ];
    let mut rng = Rng(5);
    for (what, size) in cases {
        let mut inputs = vec![vec![1; size], vec![0x7f; size], [vec![0; size - 1], vec![9]].concat()];
        // An order of a curve starts with 255: these stay below it.
        inputs.extend((0..5).map(|_| (0..size).map(|i| if i == 0 { 0x55 } else { rng.next() as u8 }).collect()));
        same_work(what, &inputs);
    }
    // Whole signatures with RSA keys of 2048 bits.
    let script = "const { generateKeyPairSync } = require('crypto');
        const k = generateKeyPairSync('rsa', { modulusLength: 2048 }).privateKey.export({ format: 'jwk' });
        const part = (s, n) => { const b = Buffer.from(s, 'base64url'); return Buffer.concat([Buffer.alloc(n - b.length), b]); };
        process.stdout.write(Buffer.concat([part(k.n, 256), ...[k.p, k.q, k.dp, k.dq, k.qi].map((s) => part(s, 128))]));";
    let keys: Vec<Vec<u8>> = (0..5).map(|_| Command::new("node").args(["-e", script]).output().expect("node").stdout).collect();
    assert!(keys.iter().all(|k| k.len() == 896));
    same_work("rsa", &keys);
}

/// Requires as many instructions and as many branches for all these secrets.
fn same_work(what: &str, inputs: &[Vec<u8>]) {
    let mut counts: Vec<(i64, i64)> = inputs.iter().map(|s| work(what, s).expect("counted before")).collect();
    let low = |counts: &[(i64, i64)]| (counts.iter().map(|c| c.0).min().unwrap(), counts.iter().map(|c| c.1).min().unwrap());
    let noise = 4 + low(&counts).0 / 1_000_000;
    // On a busy machine all runs of one input may be interrupted often. Counting again only takes
    // that away: a difference that comes from the secrets stays.
    for _ in 0..10 {
        let least = low(&counts);
        for (count, secrets) in counts.iter_mut().zip(inputs) {
            if count.0 - least.0 > noise || count.1 - least.1 > noise {
                let again = work(what, secrets).expect("counted before");
                *count = (count.0.min(again.0), count.1.min(again.1));
            }
        }
    }
    let least = low(&counts);
    assert!(counts.iter().all(|c| c.0 - least.0 <= noise && c.1 - least.1 <= noise), "{what}: {counts:?}");
}
