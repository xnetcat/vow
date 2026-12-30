//! The operations that are instructions for cryptography: the interpreter's against published examples, and native code against the interpreter.

mod common;
#[path = "common/processor.rs"]
mod processor_here;
use common::*;
use vow_ir::processor;

/// Where the operands are in the memory.
const KEYS: i64 = 4096;
const COUNTER: i64 = 4400;
const STATE: i64 = 4432;
const DATA: i64 = 8192;

/// What the processor has when it has all of these instructions.
const ALL: i64 = processor::AES | processor::SHA256 | processor::SHA1 | processor::SHA512 | processor::FOLD | processor::SHUFFLE;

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

fn digest1(state: Vec<u8>, data: Vec<u8>) -> Case {
    let args = vec![STATE, DATA, data.len() as i64];
    Case { before: vec![(STATE, state), (DATA, data)], op: SysOp::Digest1, args, shows: (STATE, 32) }
}

fn digest512(state: Vec<u8>, data: Vec<u8>) -> Case {
    let args = vec![KEYS, DATA, data.len() as i64];
    Case { before: vec![(KEYS, state), (DATA, data)], op: SysOp::Digest512, args, shows: (KEYS, 80) }
}

/// `at`: how far the data is from a multiple of 16. Its result is the remainder.
fn fold(crc: i64, at: i64, data: Vec<u8>, kind: i64) -> Case {
    let args = vec![crc, DATA + at, data.len() as i64, kind];
    Case { before: vec![(DATA + at, data)], op: SysOp::Fold, args, shows: (DATA, 0) }
}

/// What is in the bytes that a case shows before it puts its own there. So no case sees what another one left.
const OLD: u8 = 0xA5;

impl Case {
    fn words(&self) -> usize {
        (self.shows.1 as usize).div_ceil(8)
    }

    /// How many steps of the program it takes, each of which is inside of the one before.
    fn steps(&self) -> usize {
        1 + 2 * self.words() + self.before.iter().map(|(_, b)| b.len().div_ceil(8)).sum::<usize>()
    }

    /// The result and the words of a processor without the instructions: an error, and nothing has changed.
    fn refused(&self) -> Vec<i64> {
        let mut shown = vec![OLD; 8 * self.words()];
        for (at, bytes) in &self.before {
            // They are stored in whole words.
            let mut stored = bytes.clone();
            stored.resize(bytes.len().next_multiple_of(8), 0);
            for (i, b) in stored.iter().enumerate() {
                let place = usize::try_from(at + i as i64 - self.shows.0);
                if let Some(old) = place.ok().and_then(|p| shown.get_mut(p)) {
                    *old = *b;
                }
            }
        }
        [vec![-38], words(&shown)].concat()
    }
}

/// The operations, and the bit that says whether the processor has them: written here again, and compared with `SysOp::needs`.
const OPS: [(SysOp, i64); 6] = [
    (SysOp::Cipher, processor::AES),
    (SysOp::Multiply, processor::AES),
    (SysOp::Digest, processor::SHA256),
    (SysOp::Digest1, processor::SHA1),
    (SysOp::Digest512, processor::SHA512),
    (SysOp::Fold, processor::FOLD),
];

/// Prints what the processor has, and for each case the result and the bytes in words.
fn program(cases: &[Case]) -> Program {
    main_only(|fb| {
        let mut steps = vec![print(sys(SysOp::Processor, vec![]))];
        for c in cases {
            for i in 0..c.words() {
                steps.push(store64(int(c.shows.0 + 8 * i as i64), int(i64::from_le_bytes([OLD; 8]))));
            }
            for (at, bytes) in &c.before {
                for (i, chunk) in bytes.chunks(8).enumerate() {
                    let mut word = [0; 8];
                    word[..chunk.len()].copy_from_slice(chunk);
                    steps.push(store64(int(at + 8 * i as i64), int(i64::from_le_bytes(word))));
                }
            }
            steps.push(print(sys(c.op, c.args.iter().map(|a| int(*a)).collect())));
            for i in 0..c.words() {
                steps.push(print(load64(int(c.shows.0 + 8 * i as i64))));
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
    // FIPS 180-4 for the same message, and what the catalogue of CRCs says of "123456789", here behind seven zeros.
    let start1: Vec<u8> = [0x67452301_u32, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0].iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut end1: Vec<u8> = hex("a9993e364706816aba3e25717850c26c9cd0d89d").chunks(4).flat_map(|w| [w[3], w[2], w[1], w[0]]).collect();
    end1.extend([0; 4]);
    let start512: Vec<u8> = [
        0x6a09e667f3bcc908_u64,
        0xbb67ae8584caa73b,
        0x3c6ef372fe94f82b,
        0xa54ff53a5f1d36f1,
        0x510e527fade682d1,
        0x9b05688c2b3e6c1f,
        0x1f83d9abfb41bd6b,
        0x5be0cd19137e2179,
    ]
    .iter()
    .flat_map(|w| w.to_le_bytes())
    .collect();
    let mut long = b"abc\x80".to_vec();
    long.resize(127, 0);
    long.push(24);
    let end512: Vec<u8> = hex(
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
    )
    .chunks(8)
    .flat_map(|w| w.iter().rev().copied().collect::<Vec<u8>>())
    .collect();
    let digits = |crc: i64, kind| fold(crc, 0, [vec![0; 7], b"123456789".to_vec()].concat(), kind);
    // The remainder in front of seven zeros that is all ones behind them.
    let before = |poly: u64, ones: u64| {
        (0..56).fold(ones, |x, _| if x & 1 << (63 - ones.leading_zeros()) != 0 { (x ^ poly) << 1 | 1 } else { x << 1 }) as i64
    };
    let crcs = [
        (0xEDB8_8320, 0xFFFF_FFFF, 0xCBF4_3926),
        (0x82F6_3B78, 0xFFFF_FFFF, 0xE306_9283),
        (0xC96C_5795_D787_0F42, u64::MAX, 0x995D_C9BB_DF19_39FA_u64),
    ];
    let p = program(&[
        block,
        digest(start, abc.clone()),
        hash,
        digest1(start1, abc),
        digest512(start512, long),
        digits(before(crcs[0].0, crcs[0].1), 0),
        digits(before(crcs[1].0, crcs[1].1), 1),
        digits(before(crcs[2].0, crcs[2].1), 2),
    ]);
    let out = here(&p);
    assert_eq!(out[1..4], [&[0][..], &words(&hex("3925841d02dc09fbdc118597196a0b32"))].concat());
    assert_eq!(out[6..11], [&[0][..], &words(&end)].concat());
    assert_eq!(out[13..16], [&[0][..], &words(&hex("f7a3b47b846119fae5b7866cf5e5b77e"))].concat());
    assert_eq!(out[18..22], [&[0][..], &words(&end1)].concat());
    assert_eq!(out[23..32], [&[0][..], &words(&end512)].concat());
    for ((_, ones, sum), got) in crcs.iter().zip(&out[34..]) {
        assert_eq!(*got as u64 ^ ones, *sum);
    }
}

/// Each operation that the processor has does what it does in the interpreter, and one that it has not gives -38 and changes nothing. Prints which
/// were compared. Fails with all cases that are wrong, so that one run says which of the operations are.
#[track_caller]
fn same(what: &str, cases: &[Case], got: &[i64], want: &[i64]) {
    assert_eq!(got.len(), want.len(), "{what}");
    let names = |there: bool| {
        let of = OPS
            .iter()
            .filter(|(op, bit)| (got[0] & bit != 0) == there && cases.iter().any(|c| c.op == *op))
            .map(|(op, _)| format!("{op:?}"));
        let names = of.collect::<Vec<_>>().join(", ");
        if names.is_empty() {
            "none".to_string()
        } else {
            names
        }
    };
    eprintln!("{what}: compared {}; not there: {}", names(true), names(false));
    let (mut at, mut wrong) = (1, Vec::new());
    for (i, c) in cases.iter().enumerate() {
        let (_, bit) = OPS.iter().find(|(op, _)| *op == c.op).expect("one of them");
        let n = 1 + c.words();
        let right = if got[0] & bit != 0 { want[at..at + n].to_vec() } else { c.refused() };
        if got[at..at + n] != right {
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
        cases.push(digest1(some(20), some(len)));
    }
    for len in [0, 127, 128, 129, 255, 256, 384, 400, 512, 1280] {
        cases.push(digest512(some(64), some(len)));
    }
    let number = |b: Vec<u8>| i64::from_le_bytes(b.try_into().expect("eight"));
    for len in (0..=150).chain([191, 192, 193, 255, 256, 257, 1000, 4096]) {
        for kind in 0..3 {
            let crc = if len % 7 == 0 { -1 } else { number(some(8)) };
            cases.push(fold(crc, len as i64 % 16, some(len), kind));
        }
    }
    for kind in [-1, 3, i64::MIN, i64::MAX] {
        cases.push(fold(1, 0, some(64), kind));
    }
    for (op, bit) in OPS {
        assert_eq!(op.needs(), bit, "{op:?}");
    }
    // One program for all of them would be an expression so deep that the thread of a test on Windows has no stack left to free it.
    const MOST: usize = 1000;
    let mut rest = &cases[..];
    while !rest.is_empty() {
        let mut steps = 0;
        let fits = |c: &&Case| {
            steps += c.steps();
            steps <= MOST
        };
        let n = rest.iter().take_while(fits).count().max(1);
        let (some, more) = rest.split_at(n);
        the_same_everywhere(some);
        rest = more;
    }
}

fn the_same_everywhere(cases: &[Case]) {
    let p = program(cases);
    let want = here(&p);
    assert_eq!(want[0], 0, "the interpreter's processor has none");
    for mode in NATIVE_MODES {
        let got = lines(&run_elf(&emit_native(&p, mode).expect("emit")).expect("run").0);
        // A program without vectors does not ask x86-64 for AVX2. `crates/cli/tests/quick.rs` looks at `SHUFFLE`.
        let has = processor_here::has(&vow_backend::Options { optimize: mode.0, bounds_checks: mode.1, ..Default::default() });
        assert_eq!(
            got[0] & !processor::SHUFFLE,
            has & !processor::SHUFFLE,
            "{mode:?}: the program and the system say what the processor has"
        );
        same(&format!("{mode:?}"), cases, &got, &want);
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
            assert_eq!(got[0], if optimize { ALL } else { ALL & !processor::SHUFFLE }, "the emulator has the instructions");
            same(&format!("ARM64, optimize: {optimize}"), cases, &got, &want);
        }
    }
    // In WebAssembly nobody has them, but for `shuffle` where vectors are vectors, and the module asks nobody.
    for optimize in MODES {
        for vectors in [vow_backend::Vectors::Auto, vow_backend::Vectors::Off] {
            let options = vow_backend::Options { optimize, vectors, ..Default::default() };
            let module = vow_backend::emit_wasm(&p, &options).expect("emit");
            assert!(!module.windows(3).any(|w| w == b"sys"), "it imports `sys`");
            let out = lines(&run_wasm_batch(&[module])[0].as_ref().expect("run").output);
            let has = if optimize && vectors != vow_backend::Vectors::Off { processor::SHUFFLE } else { 0 };
            assert_eq!(out[0], has);
            same(&format!("WebAssembly, optimize: {optimize}, vectors: {vectors:?}"), cases, &out, &want);
        }
    }
}
