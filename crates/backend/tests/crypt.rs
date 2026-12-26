//! The operations that are instructions for cryptography: the interpreter's against published examples, and native code against the interpreter.

mod common;
use common::*;

/// Where the operands are in the memory.
const KEYS: i64 = 4096;
const COUNTER: i64 = 4400;
const STATE: i64 = 4432;
const DATA: i64 = 8192;

/// Bytes in the memory before the operation, the operation, and which bytes are printed after its result.
struct Case {
    before: Vec<(i64, Vec<u8>)>,
    op: SysOp,
    args: Vec<i64>,
    shows: (i64, i64),
}

fn cipher(keys: Vec<u8>, rounds: i64, counter: Vec<u8>, data: Vec<u8>) -> Case {
    let len = data.len() as i64;
    let before = vec![(KEYS, keys), (COUNTER, counter), (DATA, data)];
    Case { before, op: SysOp::Cipher, args: vec![KEYS, rounds, COUNTER, DATA, len], shows: (DATA, len + 16) }
}

fn multiply(sum: Vec<u8>, powers: Vec<u8>, data: Vec<u8>) -> Case {
    let args = vec![STATE, KEYS, DATA, data.len() as i64];
    Case { before: vec![(STATE, sum), (KEYS, powers), (DATA, data)], op: SysOp::Multiply, args, shows: (STATE, 32) }
}

fn digest(state: Vec<u8>, data: Vec<u8>) -> Case {
    let args = vec![STATE, DATA, data.len() as i64];
    Case { before: vec![(STATE, state), (DATA, data)], op: SysOp::Digest, args, shows: (STATE, 48) }
}

/// Prints what the processor has, and for each case the result and the bytes in words.
fn program(cases: &[Case]) -> Program {
    main_only(|fb| {
        let mut steps = vec![print(sys(SysOp::Processor, vec![]))];
        for c in cases {
            for (at, bytes) in &c.before {
                for (i, chunk) in bytes.chunks(8).enumerate() {
                    let mut word = [0; 8];
                    word[..chunk.len()].copy_from_slice(chunk);
                    steps.push(store64(int(at + 8 * i as i64), int(i64::from_le_bytes(word))));
                }
            }
            steps.push(print(sys(c.op, c.args.iter().map(|a| int(*a)).collect())));
            for i in 0..(c.shows.1 + 7) / 8 {
                steps.push(print(load64(int(c.shows.0 + 8 * i))));
            }
        }
        steps.into_iter().rev().fold(int(0), |rest, e| fb.seq(e, rest))
    })
}

fn lines(out: &[u8]) -> Vec<i64> {
    String::from_utf8_lossy(out).lines().map(|l| l.parse().expect("a number")).collect()
}

fn here(p: &Program) -> Vec<i64> {
    let mut it = Interpreter::new(p).expect("valid");
    it.run_main().expect("runs");
    lines(&it.take_output())
}

fn hex(s: &str) -> Vec<u8> {
    let digits: Vec<u8> = s.bytes().filter(u8::is_ascii_hexdigit).collect();
    digits.chunks(2).map(|d| u8::from_str_radix(std::str::from_utf8(d).expect("text"), 16).expect("hex")).collect()
}

fn words(bytes: &[u8]) -> Vec<i64> {
    bytes.chunks(8).map(|b| i64::from_le_bytes(b.try_into().expect("eight"))).collect()
}

/// FIPS 197 (A.1 and B), FIPS 180-4 for the message "abc", and RFC 8452 (appendix A), whose product is that of two numbers.
#[test]
fn published_examples() {
    let keys = hex(
        "2b7e151628aed2a6abf7158809cf4f3c a0fafe1788542cb123a339392a6c7605 f2c295f27a96b9435935807a7359f67f 3d80477d4716fe3e1e237e446d7a883b \
         ef44a541a8525b7fb671253bdb0bad00 d4d1c6f87c839d87caf2b8bc11f915bc 6d88a37a110b3efddbf98641ca0093fd 4e54f70e5f5fc9f384a64fb24ea6dc4f \
         ead27321b58dbad2312bf5607f8d292f ac7766f319fadc2128d12941575c006e d014f9a8c9ee2589e13f0cc8b6630ca6",
    );
    let block = cipher(keys, 10, hex("3243f6a8885a308d313198a2e0370734"), vec![0; 16]);
    let start: Vec<u8> = [0x6a09e667_u32, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    let mut abc = b"abc\x80".to_vec();
    abc.resize(63, 0);
    abc.push(24);
    let end: Vec<u8> =
        hex("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad").chunks(4).flat_map(|w| [w[3], w[2], w[1], w[0]]).collect();
    // The data has its bytes turned around.
    let h = [hex("25629347589242761d31f826ba4b757b"), vec![0; 112]].concat();
    let mut x = hex("4f4f95668c83dfb6401762bb2d01a262");
    x.reverse();
    let mut y = hex("d1a24ddd2721d006bbe45f20d3c9f362");
    y.reverse();
    let hash = multiply(vec![0; 16], h, [x, y].concat());
    let p = program(&[block, digest(start, abc), hash]);
    let out = here(&p);
    assert_eq!(out[1..4], [&[0][..], &words(&hex("3925841d02dc09fbdc118597196a0b32"))].concat());
    assert_eq!(out[6..11], [&[0][..], &words(&end)].concat());
    assert_eq!(out[13..16], [&[0][..], &words(&hex("f7a3b47b846119fae5b7866cf5e5b77e"))].concat());
}

/// Fails with all cases whose results differ, so that one run says which of the operations are wrong.
#[track_caller]
fn same(what: &str, cases: &[Case], got: &[i64], want: &[i64]) {
    assert_eq!(got.len(), want.len(), "{what}");
    let (mut at, mut wrong) = (1, Vec::new());
    for (i, c) in cases.iter().enumerate() {
        let n = 1 + (c.shows.1 as usize).div_ceil(8);
        if got[at..at + n] != want[at..at + n] {
            wrong.push(format!("case {i}, {:?} {:?}", c.op, c.args));
        }
        at += n;
    }
    assert!(wrong.is_empty(), "{what}: {} of {} cases are wrong:\n{}", wrong.len(), cases.len(), wrong.join("\n"));
}

/// What a program for ARM64 Linux prints in `qemu-aarch64`, or `None` where that is not installed.
fn emulated(elf: &[u8]) -> Option<Vec<u8>> {
    let path = std::env::temp_dir().join(format!("vow-crypt-{}.elf", std::process::id()));
    std::fs::write(&path, elf).expect("write");
    // The emulator refuses a file that is not executable.
    #[cfg(unix)]
    std::fs::set_permissions(&path, std::os::unix::fs::PermissionsExt::from_mode(0o700)).expect("mode");
    let ran = ["qemu-aarch64", "qemu-aarch64-static"].iter().find_map(|q| std::process::Command::new(q).arg(&path).output().ok());
    let _ = std::fs::remove_file(&path);
    ran.map(|o| {
        assert!(!o.stdout.is_empty(), "{:?}: {}", o.status, String::from_utf8_lossy(&o.stderr));
        o.stdout
    })
}

/// All lengths up to three times what is done at once, all numbers of rounds, counters that begin again, and operands that are refused.
#[test]
fn native_code_does_what_the_interpreter_does() {
    let mut rng = Rng(7);
    let mut some = |n: usize| (0..n).map(|_| rng.next() as u8).collect::<Vec<u8>>();
    let mut cases = Vec::new();
    for len in (0..=24).map(|n| 16 * n).chain([1, 15, 17, 127, 129, 255]) {
        let mut counter = some(16);
        if len % 32 == 0 {
            counter[12..].copy_from_slice(&[0xFF, 0xFF, 0xFF, 0xFC]);
        }
        cases.push(cipher(some(240), 1 + len as i64 / 16 % 14, counter, some(len)));
    }
    for rounds in [1, 2, 9, 10, 13, 14, 0, 15, -1, i64::MIN, i64::MAX] {
        cases.push(cipher(some(240), rounds, some(16), some(144)));
    }
    // The powers of a key, as the program makes them.
    let key = some(16);
    let mut powers = key.clone();
    for _ in 1..8 {
        let last = powers[powers.len() - 16..].to_vec();
        let p = program(&[multiply(last, [key.clone(), vec![0; 112]].concat(), vec![0; 16])]);
        powers.extend(here(&p)[2..4].iter().flat_map(|w| w.to_le_bytes()));
    }
    for len in (0..=24).map(|n| 16 * n).chain([1, 15, 17, 127, 129, 255]) {
        cases.push(multiply(some(16), powers.clone(), some(len)));
    }
    for len in [0, 63, 64, 65, 128, 191, 640] {
        cases.push(digest(some(32), some(len)));
    }
    let p = program(&cases);
    let want = here(&p);
    assert_eq!(want[0], 0, "the interpreter's processor has none");
    for mode in NATIVE_MODES {
        let got = lines(&run_elf(&emit_native(&p, mode).expect("emit")).expect("run").0);
        eprintln!("the processor has {}", got[0]);
        if got[0] != 3 {
            // Those that are not there say so, and `sys.rs` tests that they leave the memory alone.
            assert!(got.contains(&-38));
            continue;
        }
        same(&format!("{mode:?}"), &cases, &got, &want);
    }
    // The other processor in an emulator, which has all of the instructions.
    if !host().arm64() {
        for optimize in MODES {
            let options = vow_backend::Options { optimize, ..Default::default() };
            let elf = vow_backend::emit_native(&p, &options, vow_backend::Target::Arm64Linux).expect("emit");
            let Some(out) = emulated(&elf) else {
                eprintln!("skipped: there is no `qemu-aarch64`, so the instructions of ARM64 are only tested on ARM64");
                break;
            };
            let got = lines(&out);
            assert_eq!(got[0], 3, "the emulator has the instructions");
            same(&format!("ARM64, optimize: {optimize}"), &cases, &got, &want);
        }
    }
    // In WebAssembly nobody has them, and the module asks nobody.
    let refused = program(&[cipher(some(240), 10, some(16), some(16))]);
    for optimize in MODES {
        let module = emit_wasm_with(&refused, optimize).expect("emit");
        assert!(!module.windows(3).any(|w| w == b"sys"), "it imports `sys`");
        let out = lines(&run_wasm_batch(&[module])[0].as_ref().expect("run").output);
        assert_eq!(out[..2], [0, -38]);
    }
}
