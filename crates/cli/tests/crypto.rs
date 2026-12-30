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
    // Which of the algorithms are wrong, how often, and one example of each.
    let mut wrong: std::collections::BTreeMap<&str, (usize, String)> = Default::default();
    for ((question, want), answer) in asked.iter().zip(&answers) {
        if !want.strip_prefix('!').map_or(want == answer, |not| not != *answer) {
            let of = wrong.entry(question.split(' ').next().unwrap_or("")).or_default();
            of.0 += 1;
            if of.0 == 1 {
                of.1 = format!("{question}\n  gives {answer}\n  not   {want}");
            }
        }
    }
    let wrong: Vec<String> = wrong.iter().map(|(name, (n, example))| format!("{name}: {n} wrong, such as {example}")).collect();
    assert!(wrong.is_empty(), "{what} on {target:?}:\n{}", wrong.join("\n"));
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
    ("sha", 420),
    ("hmac", 150),
    ("chacha", 360),
    ("gcm", 380),
    ("f25519", 2000),
    ("x25519", 60),
    ("ed25519", 25),
    ("sha3", 420),
    ("mlkem", 6),
    ("power", 120),
    ("ecdsa", 24),
    ("rsa", 10),
    ("base64", 400),
    ("signature", 200),
    ("time", 300),
    ("ecdh", 20),
    ("keys", 8),
];

#[test]
fn random_inputs_give_what_openssl_gives() {
    for (group, count) in GROUPS {
        for target in TARGETS {
            compare(target, group, &asked_of_node(group, *count, 7));
        }
    }
}

/// The test vectors of Project Wycheproof and of NIST, which hold what other implementations got wrong. They are not in this repository:
/// `VOW_VECTORS=DIRECTORY cargo test --release --test crypto -- --ignored vectors_of_others`; `vectors.mjs` says which files it takes.
#[test]
#[ignore = "needs files from elsewhere"]
fn vectors_of_others() {
    let directory = std::env::var("VOW_VECTORS").expect("VOW_VECTORS: the directory with the files");
    let asked = asked_of("vectors.mjs", &[&directory]);
    for target in [Target::Native, Target::Wasm] {
        compare(target, "vectors of others", &asked);
    }
}

/// Certificates that are good or wrong in one way each, and one with every third byte changed or missing.
#[test]
fn certificates() {
    in_parts("certificates", &asked_of("certs.mjs", &[]));
}

/// Lists of revoked certificates that are good or wrong in one way each, one of them cut off everywhere, and some that OpenSSL made.
#[test]
fn lists_of_revoked_certificates() {
    in_parts("lists", &asked_of("crls.mjs", &[]));
}

/// 100,000 entries in 5 MB are read twice and looked up; with a copy of them for each of the 20,000 connections it would take much longer.
#[test]
fn a_large_list_of_revoked_certificates() {
    let dir = Dir::new("lists");
    let ran = run(Command::new("node").arg(root().join("crates/cli/tests/crypto/crls.mjs")).arg("large").arg(&dir.0).arg("100000"), b"");
    assert_eq!(ran.status, Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
    let exe = program("crates/cli/tests/crypto/lists.vow").build(Target::Native);
    let ran = run_for(10, &exe, &[dir.0.to_str().unwrap()], &root(), b"");
    assert_eq!(ran.status, Some(0), "{}", ran.text());
    for want in ["\ngood: fine\nbad: the certificate was revoked\npools: 20000\nfound 0 times,", "\nfound 200000 times,"] {
        assert!(ran.text().contains(want), "{}", ran.text());
    }
}

fn in_parts(what: &str, asked: &[(String, String)]) {
    for target in TARGETS {
        // In four processes: without optimisation one would take over a minute.
        std::thread::scope(|scope| {
            for part in asked.chunks(asked.len().div_ceil(4)) {
                scope.spawn(move || compare(target, what, part));
            }
        });
    }
}

/// What takes the most work of all that fits into the largest message: a tenth of a second on our machines, and
/// here one second of processor time for each.
#[test]
fn certificates_that_take_much_work() {
    let exe = program(TOOL).build(Target::Native);
    let asked = asked_of("certs.mjs", &["costly"]);
    assert!(asked.len() >= 12);
    for (question, answer) in asked {
        let (answer, what) = answer.split_once('\t').unwrap();
        let ran = run_for(1, &exe, &[], &root(), format!("{question}\n").as_bytes());
        assert_eq!((ran.status, ran.text()), (Some(0), &*format!("{answer}\n")), "{what}");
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
        let text = String::from_utf8_lossy(&out.stderr).into_owned();
        let mut counts = text.lines().filter_map(|l| l.split(',').next()?.parse().ok());
        let counts = (counts.next()?, counts.next()?);
        // Only now: without counts it may be `perf` itself that ended with 1.
        assert!(out.status.code() != Some(1), "{what} gave no result");
        Some(counts)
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
        ("sha256", 500),
        ("sha384", 500),
        ("hkdf", 32),
        ("chacha-seal", 1532),
        ("chacha-open", 1532),
        ("aes128-seal", 1516),
        ("aes256-seal", 1532),
        ("aes256-open", 1532),
        ("aes128-plain", 1516),
        ("aes256-plain", 1532),
        ("sha256-plain", 128),
        ("sha512", 500),
        ("sha512-plain", 128),
        ("sha1", 500),
        ("sha1-plain", 64),
        ("x25519", 64),
        ("ed25519", 32),
        ("mlkem", 64),
        ("power", 384),
        ("ecdsa-256", 32),
        ("ecdsa-384", 48),
        ("ecdh", 32),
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
    let count = |s: &Vec<u8>| work(what, s).expect("counted before");
    let mut counts: Vec<(i64, i64)> = inputs.iter().map(count).collect();
    let ends = |counts: &[(i64, i64)]| (counts.iter().min().unwrap().0, counts.iter().max().unwrap().0);
    let (mut low, mut high) = ends(&counts);
    let noise = 4 + low / 1_000_000;
    // On a busy machine all runs may have been interrupted. More of them take that away, but no real difference.
    for _ in 0..10 {
        if high - low <= noise {
            break;
        }
        for (c, s) in counts.iter_mut().zip(inputs).filter(|(c, _)| c.0 > low) {
            *c = count(s).min(*c);
        }
        (low, high) = ends(&counts);
    }
    assert!(high - low <= noise, "{what}: {counts:?}");
    let branches = |f: fn(i64, i64) -> i64| counts.iter().map(|c| c.1).reduce(f).unwrap();
    assert!(branches(i64::max) - branches(i64::min) <= noise, "{what}: {counts:?}");
}

/// The operations on instructions of the processor read and write whole blocks, up to 240 bytes of keys and 128 of powers, so their proofs are all
/// that keeps them inside. Every call here would leave a buffer.
#[test]
fn instructions_of_the_processor_stay_inside() {
    let check = |body: &str| {
        let text = format!(
            "import \"std/crypto/hard.vow\";\nimport \"std/crypto/sha1.vow\";\nimport \"std/crypto/sha2.vow\";\nproc f(n: i64, b: Bytes(n), ref k: Bytes(240), ref c: Bytes(16), ref p: Bytes(128), s: Bytes(32), z: Bytes(16), ref t: Str, at: i64, len: i64) -> Unit {{\n{body}\n}}\nproc main() -> i64 {{ 0 }}\n"
        );
        let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "hard_t.vow", &text);
        checked.diags.iter().map(|d| d.code.to_string()).collect::<Vec<_>>()
    };
    let rest = [
        ("Bytes.drop(hard.done(CALL)); Bytes.drop(s); Bytes.drop(z);", "hard.cipher_once(k, 10, c, b, AT, LEN)", "n"),
        ("Bytes.drop(hard.done(CALL)); Bytes.drop(s); Bytes.drop(b);", "hard.multiply_once(z, p, b, AT, LEN)", "n"),
        (
            "Bytes.drop(CALL); Bytes.drop(s); Bytes.drop(z); Bytes.drop(b);",
            "sha2.text256(sha2.pack256(Bytes.new(64, 0), sha2.start(256)), t, AT, LEN)",
            "Str.len(t)",
        ),
        ("Bytes.drop(CALL); Bytes.drop(s); Bytes.drop(z); Bytes.drop(b);", "sha2.text512(Bytes.new(64, 0), t, AT, LEN)", "Str.len(t)"),
        ("Bytes.drop(CALL); Bytes.drop(s); Bytes.drop(z); Bytes.drop(b);", "sha1.blocks(Bytes.new(20, 0), t, AT, LEN)", "Str.len(t)"),
    ];
    for (body, call, size) in rest {
        let with = |guard: &str| {
            let call = call.replace("AT", "at").replace("LEN", "len");
            check(&format!(
                "if {} {{ {} }} else {{ Bytes.drop(s); Bytes.drop(z); Bytes.drop(b); }}",
                guard.replace("SIZE", size),
                body.replace("CALL", &call)
            ))
        };
        assert_eq!(with("0 <= at && 0 <= len && len <= SIZE - at"), [""; 0], "{call}");
        for wrong in [
            "0 <= at && 0 <= len && at <= SIZE",
            "0 <= at && len <= SIZE - at",
            "0 <= len && len <= SIZE - at",
            "0 <= at && 0 <= len && at + len <= SIZE",
        ] {
            assert_eq!(with(wrong), ["E2035"], "{call} if {wrong}");
        }
    }
    // Buffers of another size.
    for wrong in [
        "Bytes.drop(hard.done(hard.cipher_once(p, 10, c, z, 0, 16))); Bytes.drop(s); Bytes.drop(b);",
        "Bytes.drop(hard.done(hard.cipher_once(k, 10, p, z, 0, 16))); Bytes.drop(s); Bytes.drop(b);",
        "Bytes.drop(hard.done(hard.multiply_once(z, c, s, 0, 32))); Bytes.drop(b);",
        "Bytes.drop(sha2.text256(z, t, 0, 0)); Bytes.drop(s); Bytes.drop(b);",
        "Bytes.drop(sha2.text512(s, t, 0, 0)); Bytes.drop(z); Bytes.drop(b);",
        "Bytes.drop(sha1.blocks(z, t, 0, 0)); Bytes.drop(s); Bytes.drop(b);",
    ] {
        assert!(!check(wrong).is_empty(), "{wrong}");
    }
}
