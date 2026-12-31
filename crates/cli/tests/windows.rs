//! Programs for Windows (docs/internals/windows.md). What their files say is looked at on every system; that they run, on
//! Windows, where also all other tests of programs run them.

mod outside;

use outside::{program, root, run, Target};
use std::collections::BTreeMap;
use vow_backend::Options;

/// A PE file, as the loader of Windows reads it.
struct Image<'a> {
    file: &'a [u8],
    /// Name, address, size in memory, offset and size in the file, flags.
    sections: Vec<(String, [u32; 5])>,
    directories: Vec<[u32; 2]>,
}

impl Image<'_> {
    fn u16(&self, at: usize) -> u16 {
        u16::from_le_bytes(self.file[at..at + 2].try_into().expect("2 bytes"))
    }

    fn u32(&self, at: usize) -> u32 {
        u32::from_le_bytes(self.file[at..at + 4].try_into().expect("4 bytes"))
    }

    fn u64(&self, at: usize) -> u64 {
        u64::from_le_bytes(self.file[at..at + 8].try_into().expect("8 bytes"))
    }

    fn header(&self) -> usize {
        self.u32(0x3C) as usize
    }

    fn new(file: &[u8]) -> Image<'_> {
        let mut i = Image { file, sections: Vec::new(), directories: Vec::new() };
        let h = i.header();
        assert_eq!((&file[..2], &file[h..h + 4]), (&b"MZ"[..], &b"PE\0\0"[..]));
        assert!([0x8664, 0xAA64].contains(&i.u16(h + 4)) && i.u16(h + 24) == 0x20B, "x86-64 or ARM64, PE32+");
        let optional = h + 24;
        i.directories = (0..i.u32(optional + 108) as usize).map(|d| [0, 4].map(|k| i.u32(optional + 112 + 8 * d + k))).collect();
        let table = optional + usize::from(i.u16(h + 20));
        for k in 0..usize::from(i.u16(h + 6)) {
            let at = table + 40 * k;
            let name = String::from_utf8_lossy(&file[at..at + 8]).trim_end_matches('\0').to_string();
            i.sections.push((name, [12, 8, 20, 16, 36].map(|o| i.u32(at + o))));
        }
        i
    }

    /// The place in the file of what is loaded at `rva`.
    fn at(&self, rva: u32) -> usize {
        let of = |s: &&(String, [u32; 5])| (s.1[0]..s.1[0] + s.1[3]).contains(&rva);
        let (_, [address, _, offset, ..]) =
            self.sections.iter().find(of).unwrap_or_else(|| panic!("nothing in the file is loaded at {rva:#x}"));
        (rva - address + offset) as usize
    }

    fn section(&self, name: &str) -> [u32; 5] {
        self.sections.iter().find(|s| s.0 == name).unwrap_or_else(|| panic!("{name}")).1
    }

    fn text(&self, rva: u32) -> String {
        let at = self.at(rva);
        let size = self.file[at..].iter().position(|b| *b == 0).expect("an end");
        String::from_utf8(self.file[at..at + size].to_vec()).expect("a name")
    }

    /// The functions that it wants, by library.
    fn imports(&self) -> BTreeMap<String, Vec<String>> {
        let mut all = BTreeMap::new();
        let mut at = self.at(self.directories[1][0]);
        while self.u32(at + 12) != 0 {
            let mut names = Vec::new();
            let (mut wanted, mut place) = (self.at(self.u32(at)), self.at(self.u32(at + 16)));
            while self.u64(wanted) != 0 {
                assert_eq!(self.u64(wanted), self.u64(place), "the same twice, until it is loaded");
                names.push(self.text(self.u64(wanted) as u32 + 2));
                wanted += 8;
                place += 8;
            }
            assert!(all.insert(self.text(self.u32(at + 12)), names).is_none());
            at += 20;
        }
        all
    }

    /// The addresses of the words that move with the program.
    fn moved(&self) -> Vec<u32> {
        let [start, size] = self.directories[5];
        let (mut at, mut all) = (self.at(start), Vec::new());
        let end = at + size as usize;
        while at < end {
            let (page, block) = (self.u32(at), self.u32(at + 4) as usize);
            for k in (at + 8..at + block).step_by(2) {
                match self.u16(k) >> 12 {
                    0 => {}
                    10 => all.push(page + u32::from(self.u16(k) & 0xFFF)),
                    kind => panic!("a relocation of kind {kind}"),
                }
            }
            at += block;
        }
        all
    }
}

const PROGRAMS: [&str; 6] = [
    "examples/fib.vow",
    "examples/wc.vow",
    "examples/parallel.vow",
    "examples/echo_server.vow",
    "examples/word_index.vow",
    "examples/floats.vow",
];

fn built(path: &str, target: vow_cli::Target, optimize: bool) -> Vec<u8> {
    let path = outside::root().join(path);
    let loaded = vow_cli::load::load(path.to_str().expect("path"), None, vow_cli::FIRST_USER_FILE).expect("read");
    let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
    let options = Options { optimize, ..Default::default() };
    let build = || vow_cli::build(&checked, target, &options).unwrap_or_else(|d| panic!("{}: {d:?}", path.display()));
    let file = build();
    assert!(file == build(), "{}: the same program gives the same file", path.display());
    file
}

/// How a program for ARM64 says what its prologues and epilogues do.
mod arm64 {
    use super::Image;

    fn lower(bytes: u32) -> Vec<u8> {
        match bytes / 16 {
            n @ 0..=31 => vec![n as u8],
            n @ 32..=2047 => vec![0xC0 | (n >> 8) as u8, n as u8],
            n => vec![0xE0, (n >> 16) as u8, (n >> 8) as u8, n as u8],
        }
    }

    /// The constant in `x16` behind the instructions that load it: `movz` or `movn`, and any number of `movk`. `before(1)` is the last of them.
    fn constant(before: &dyn Fn(u32) -> u32) -> i64 {
        let mut later = Vec::new();
        for k in 1.. {
            let word = before(k);
            let (part, at) = (i64::from(word >> 5 & 0xFFFF), word >> 21 & 3);
            let first = match word & 0xFF80_001F {
                0xF280_0010 => {
                    later.push((part, at));
                    continue;
                }
                0xD280_0010 => part << (16 * at),
                0x9280_0010 => !(part << (16 * at)),
                _ => panic!("{word:08x} loads no constant into x16"),
            };
            return later.iter().rev().fold(first, |all, (part, at)| all & !(0xFFFF << (16 * at)) | part << (16 * at));
        }
        unreachable!("a constant has an end")
    }

    /// The same for the instruction `before(0)`, with those in front of it: a frame that is no immediate comes from `x16`.
    fn code_at(before: &dyn Fn(u32) -> u32) -> Vec<u8> {
        match before(0) {
            // `add sp, sp, x16` and `sub sp, sp, x16`
            0x8B30_63FF | 0xCB30_63FF => lower(u32::try_from(constant(before).unsigned_abs()).expect("a frame")),
            word => code(word),
        }
    }

    /// The code for what this instruction does to the stack pointer or to a register that the caller wants back. Two registers
    /// together have the number of the first. An epilogue has the same code for what undoes it.
    fn code(word: u32) -> Vec<u8> {
        let (first, base, second) = (word & 31, word >> 5 & 31, word >> 10 & 31);
        let pair = (word >> 15 & 0x7F) as i32;
        let pair = if pair > 63 { pair - 128 } else { pair };
        let one = (word >> 12 & 0x1FF) as i32;
        let one = if one > 255 { one - 512 } else { one };
        let two = |start: u32, x: u32, z: u32| (start | x << 6 | z).to_be_bytes()[2..].to_vec();
        let one_of = |start: u32, x: u32, z: u32| (start | x << 5 | z).to_be_bytes()[2..].to_vec();
        // `mov sp, x29`
        if word == 0x9100_03BF {
            return vec![0xE1];
        }
        if base != 31 {
            return vec![0xE3];
        }
        match word {
            // `sub sp, sp, #n` and `add sp, sp, #n`
            w if [0xD100_03FF, 0x9100_03FF].contains(&(w & 0xFF80_03FF)) => lower((w >> 10 & 0xFFF) << (12 * (w >> 22 & 1))),
            // `mov x29, sp`
            0x9100_03FD => vec![0xE1],
            // `stp` and `ldp`: at a place, below `sp`, and what goes back up from there.
            w if w >> 23 == 0x152 && (first, second) == (29, 30) => vec![0x40 | pair as u8],
            w if w >> 22 == 0x2A6 && (first, second) == (29, 30) => vec![0x80 | (-pair - 1) as u8],
            w if w >> 22 == 0x2A3 && (first, second) == (29, 30) => vec![0x80 | (pair - 1) as u8],
            w if w >> 23 == 0x152 && (19..30).contains(&first) && second == first + 1 => two(0xC800, first - 19, pair as u32),
            w if w >> 22 == 0x2A6 && (19..30).contains(&first) && second == first + 1 => two(0xCC00, first - 19, (-pair - 1) as u32),
            w if w >> 22 == 0x2A3 && (19..30).contains(&first) && second == first + 1 => two(0xCC00, first - 19, (pair - 1) as u32),
            w if w >> 23 == 0xDA && (8..16).contains(&first) && second == first + 1 => two(0xD800, first - 8, pair as u32),
            w if w >> 22 == 0x1B6 && (8..16).contains(&first) && second == first + 1 => two(0xDA00, first - 8, (-pair - 1) as u32),
            w if w >> 22 == 0x1B3 && (8..16).contains(&first) && second == first + 1 => two(0xDA00, first - 8, (pair - 1) as u32),
            // One register is saved with `xzr` beside it.
            w if w >> 23 == 0x152 && (19..31).contains(&first) && second == 31 => two(0xD000, first - 19, pair as u32),
            w if w >> 22 == 0x2A6 && (19..31).contains(&first) && second == 31 => one_of(0xD400, first - 19, (-pair - 1) as u32),
            w if w >> 22 == 0x2A3 && (19..31).contains(&first) && second == 31 => one_of(0xD400, first - 19, (pair - 1) as u32),
            // `str` and `ldr`
            w if w >> 23 == 0x1F2 && (19..31).contains(&first) => two(0xD000, first - 19, w >> 10 & 0xFFF),
            w if w >> 21 == 0x7C0 && w >> 10 & 3 == 3 && (19..31).contains(&first) => one_of(0xD400, first - 19, (-one / 8 - 1) as u32),
            w if w >> 21 == 0x7C2 && w >> 10 & 3 == 1 && (19..31).contains(&first) => one_of(0xD400, first - 19, (one / 8 - 1) as u32),
            w if w >> 23 == 0x1FA && (8..16).contains(&first) => two(0xDC00, first - 8, w >> 10 & 0xFFF),
            w if w >> 21 == 0x7E0 && w >> 10 & 3 == 3 && (8..16).contains(&first) => one_of(0xDE00, first - 8, (-one / 8 - 1) as u32),
            w if w >> 21 == 0x7E2 && w >> 10 & 3 == 1 && (8..16).contains(&first) => one_of(0xDE00, first - 8, (one / 8 - 1) as u32),
            _ => vec![0xE3],
        }
    }

    #[test]
    fn some_codes() {
        for (word, bytes) in [
            (0xD101_03FF, &[4][..]),      // sub sp, sp, #64
            (0xA9BF_7BFD, &[0x81]),       // stp x29, x30, [sp, #-16]!
            (0xA942_53F3, &[0xC8, 4]),    // ldp x19, x20, [sp, #32]
            (0xF900_0BFE, &[0xD2, 0xC2]), // str x30, [sp, #16]
            (0xF81F_0FFE, &[0xD5, 0x61]), // str x30, [sp, #-16]!
            (0x9100_03BF, &[0xE1]),       // mov sp, x29
            (0xA9BF_7FFE, &[0xD5, 0x61]), // stp x30, xzr, [sp, #-16]!
            (0x6D01_27E8, &[0xD8, 2]),    // stp d8, d9, [sp, #16]
            (0xD140_07FF, &[0xC1, 0]),    // sub sp, sp, #1, lsl #12
            (0xF900_0BE0, &[0xE3]),       // str x0, [sp, #16]
        ] {
            assert_eq!(code(word), bytes, "{word:#x}");
        }
    }

    #[test]
    fn a_frame_from_a_register_is_compared() {
        // 16 MiB and 16 bytes: movz x16, #0x10; movk x16, #0x100, lsl #16; add sp, sp, x16
        let up = [0xD280_0210, 0xF2A0_2010, 0x8B30_63FF];
        // The same down: movn x16, #0xf; movk x16, #0xfeff, lsl #16; add sp, sp, x16
        let down = [0x9280_01F0, 0xF2BF_DFF0, 0x8B30_63FF];
        for words in [up, down] {
            let says = code_at(&|k| words[2 - k as usize]);
            assert_eq!(says, [0xE0, 0x10, 0, 1]);
            for wrong in [vec![0xE0, 0x10, 0, 2], vec![0xE0, 0x10, 0, 0], vec![0xC0, 0x20], vec![1], vec![0xE3]] {
                assert_ne!(says, wrong);
            }
        }
        let other = [0xD280_0210, 0xF2A0_4010, 0x8B30_63FF];
        assert_eq!(code_at(&|k| other[2 - k as usize]), [0xE0, 0x20, 0, 1]);
    }

    /// Each entry: in order, no place twice, and one code for each instruction of a prologue and of an epilogue, which are what that instruction does. Gives how
    /// many epilogues end with a jump to a function that is far away.
    pub fn unwinds(i: &Image, what: &str) -> usize {
        let [text, text_size, ..] = i.section(".text");
        let [start, bytes] = i.directories[3];
        assert_eq!(bytes % 8, 0, "{what}");
        let (mut last, mut prologues, mut epilogues, mut far) = (text, 0, 0, 0);
        for k in 0..bytes / 8 {
            let at = i.at(start + 8 * k);
            let (from, record) = (i.u32(at), i.at(i.u32(at + 4)));
            let head = i.u32(record);
            let size = 4 * (head & 0x3_FFFF);
            assert!(last <= from && from % 4 == 0 && size > 0 && from + size <= text + text_size, "{what}: {from:#x}, {size:#x} bytes");
            last = from + size;
            assert_eq!(head >> 18 & 3, 0, "{what}: the version");
            let (alone, count, words) = (head >> 21 & 1 == 1, head >> 22 & 31, head >> 27);
            let (count, words, mut at) = if count == 0 && words == 0 {
                (i.u32(record + 4) & 0xFFFF, i.u32(record + 4) >> 16 & 0xFF, record + 8)
            } else {
                (count, words, record + 4)
            };
            let mut ends = Vec::new();
            for _ in 0..if alone { 0 } else { count } {
                ends.push((Some(i.u32(at) & 0x3_FFFF), i.u32(at) >> 22));
                at += 4;
            }
            if alone {
                ends.push((None, count));
            }
            // The codes from one of them to the end of the row.
            let row = |from: usize| {
                let (mut k, mut all) = (at + from, Vec::new());
                loop {
                    assert!(k < at + 4 * words as usize, "{what}: codes without an end");
                    let b = i.file[k];
                    let n = match b {
                        0xE4 | 0xE5 => return (all, b == 0xE5),
                        0xC0..=0xDF => 2,
                        0xE0 => 4,
                        _ => 1,
                    };
                    all.push(i.file[k..k + n].to_vec());
                    k += n;
                }
            };
            let same = |rva: u32, c: &[u8]| {
                let word = |k: u32| i.u32(i.at(rva - 4 * k));
                assert!(code_at(&word) == c, "{what}: {:08x} at {rva:#x} is said to be {c:x?}", word(0));
            };
            let (codes, _) = row(0);
            for (k, c) in codes.iter().rev().enumerate() {
                same(from + 4 * k as u32, c);
                prologues += 1;
            }
            for (start, index) in ends {
                let (codes, _) = row(index as usize);
                let start = from + 4 * start.unwrap_or(size / 4 - codes.len() as u32 - 1);
                for (k, c) in codes.iter().enumerate() {
                    same(start + 4 * k as u32, c);
                    epilogues += 1;
                }
                // `br x16`
                far += usize::from(i.u32(i.at(start + 4 * codes.len() as u32)) == 0xD61F_0200);
            }
        }
        assert!(prologues > 20 && epilogues > 20, "{what}: {prologues} and {epilogues}");
        far
    }
}

#[test]
fn a_program_says_what_the_system_should_know() {
    use vow_cli::Target::{WindowsArm64, WindowsX86_64};
    for (path, target, optimize) in
        PROGRAMS.iter().flat_map(|p| [WindowsX86_64, WindowsArm64].map(|t| (p, t))).flat_map(|(p, t)| [(p, t, true), (p, t, false)])
    {
        let file = built(path, target, optimize);
        let i = Image::new(&file);
        let what = format!("{path} for {}, optimised: {optimize}", target.name());
        let optional = i.header() + 24;
        assert_eq!(i.u16(i.header() + 4), if target == WindowsArm64 { 0xAA64 } else { 0x8664 }, "{what}");

        // Any address, all 64 bits of it, no code in data, checked calls, and knows about terminal servers.
        assert_eq!(i.u16(optional + 70), 0x8000 | 0x4000 | 0x100 | 0x40 | 0x20, "{what}");
        assert_eq!(i.u32(i.header() + 8), 0, "{what}: no time of the build");
        for (name, [.., flags]) in &i.sections {
            assert!(flags >> 29 & 1 == 0 || flags >> 31 == 0, "{what}: {name} can be written and run");
        }

        // Only what every Windows has.
        let imports = i.imports();
        let libraries: Vec<&str> = imports.keys().map(|k| &k[..]).collect();
        let sockets = path.contains("server");
        let threads = path.contains("parallel");
        assert!(libraries.iter().all(|l| ["kernel32.dll", "ntdll.dll", "ws2_32.dll"].contains(l)), "{what}: {libraries:?}");
        assert_eq!(libraries.contains(&"ws2_32.dll"), sockets, "{what}: {libraries:?}");
        assert_eq!(imports["kernel32.dll"].iter().any(|f| f == "CreateThread"), threads, "{what}");

        // What moves is pointers in the data, and every one of them points into the program.
        let [text, text_size, ..] = i.section(".text");
        let base = i.u64(optional + 24);
        let size = i.u32(optional + 56);
        for at in i.moved() {
            assert!(!(text..text + text_size).contains(&at), "{what}: the code moves as it is");
            let to = i.u64(i.at(at));
            assert!((base..base + u64::from(size)).contains(&to), "{what}: {to:#x}");
        }

        // How to unwind: in order, no function twice, and a prologue that is inside of its function.
        let [start, bytes] = i.directories[3];
        let mut last = text;
        if target == WindowsArm64 {
            arm64::unwinds(&i, &what);
        }
        let entries = if target == WindowsArm64 { 0 } else { bytes / 12 };
        assert!(bytes > 12 && (entries == 0 || bytes % 12 == 0));
        for k in 0..entries {
            let at = i.at(start + 12 * k);
            let [from, to, info] = [0, 4, 8].map(|o| i.u32(at + o));
            assert!(last <= from && from < to && to <= text + text_size, "{what}: {from:#x} to {to:#x} after {last:#x}");
            last = to;
            let info = i.at(info);
            let (version, prologue, codes) = (file[info] & 7, u32::from(file[info + 1]), usize::from(file[info + 2]));
            assert!((1..=2).contains(&version) && from + prologue <= to, "{what}");
            let mut before = prologue;
            let mut k = 0;
            while k < codes {
                let code = i.u16(info + 4 + 2 * k);
                let (offset, op) = (u32::from(code & 0xFF), code >> 8 & 15);
                assert!(offset <= before, "{what}: the last step comes first");
                before = offset;
                k += match (op, code >> 12) {
                    (0 | 2 | 3, _) => 1,
                    (1, 0) => 2,
                    (1, 1) => 3,
                    other => panic!("{what}: an unwind code {other:?}"),
                };
            }
            assert_eq!(k, codes, "{what}");
        }

        // The functions that may be called by address: the entry point is one, and they are in order.
        let config = i.at(i.directories[10][0]);
        assert_eq!(i.u32(config) as usize, 148, "{what}");
        assert_eq!(i.u16(config + 78), 0x800, "{what}: libraries come from the directory of the system");
        // Windows writes a random number there before the start, over the one that it knows. Without that it refuses the file.
        let cookie = (i.u64(config + 88) - base) as u32;
        let [data, _, ..] = i.section(".data");
        assert_eq!((cookie, i.u64(i.at(cookie))), (data, 0x2B99_2DDF_A232), "{what}");
        assert!(i.moved().contains(&(i.directories[10][0] + 88)), "{what}");
        let (table, count) = (i.u64(config + 128) - base, i.u64(config + 136) as usize);
        let table = i.at(table as u32);
        let targets: Vec<u32> = (0..count).map(|k| i.u32(table + 4 * k)).collect();
        assert!(
            targets.is_sorted_by(|a, b| a < b) && targets.iter().all(|t| t % 16 == 0 && (text..text + text_size).contains(t)),
            "{what}"
        );
        assert!(targets.contains(&i.u32(optional + 16)), "{what}");
    }
}

/// Every program of `examples/` with a known output and every tool of `apps/`, for ARM64: how each function is unwound is what its instructions do. The
/// compiler looks through the instructions itself and makes no program with one that names `x18`, so that is seen for all of these, too.
#[test]
fn every_program_for_arm64_can_be_unwound() {
    let files = |dir: &str| std::fs::read_dir(root().join(dir)).expect("a directory").map(|e| e.expect("an entry").path());
    let examples = files("examples").filter(|p| p.extension().is_some_and(|e| e == "vow") && p.with_extension("expected").exists());
    let apps = files("apps").map(|p| p.join("main.vow")).filter(|p| p.exists());
    let programs: Vec<_> = examples.chain(apps).collect();
    assert!(programs.len() > 55, "{}", programs.len());
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(1, |n| n.get().min(4)) {
            scope.spawn(|| {
                while let Some(path) = programs.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    let loaded = vow_cli::load::load(path.to_str().expect("path"), None, vow_cli::FIRST_USER_FILE).expect("read");
                    let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
                    assert!(checked.ok(), "{}: {:?}", path.display(), checked.diags);
                    let program = vow_lower::lower(checked.checker.env()).expect("lower");
                    for optimize in [true, false] {
                        let options = Options { optimize, ..Default::default() };
                        let made = vow_backend::emit_native(&program, &options, vow_backend::Target::Arm64Windows);
                        let file = made.unwrap_or_else(|e| panic!("{}: {e}", path.display()));
                        arm64::unwinds(&Image::new(&file), &format!("{}, optimised: {optimize}", path.display()));
                    }
                }
            });
        }
    });
}

/// Frames of more than 4 KiB that are no multiple of it, which takes two instructions: in the prologue, and in each epilogue. Both with branches that are near, and
/// as if every function were too far away for one instruction, so that a call in the last place is three behind the epilogue.
#[test]
fn a_large_frame_for_arm64_can_be_unwound() {
    let mut text = String::from("proc g(x: i64) -> i64 { if x <= 0 { 1 } else { i64.rem(g(x - 1), 1000) } }\nproc many(x: i64) -> i64 {\n");
    let all = |line: &dyn Fn(usize) -> String| (0..600).map(line).collect::<String>();
    text += &all(&|k| format!("  let a{k} = g(i64.xor(x, {k}));\n"));
    text += "  let s0 = g(3);\n";
    text += &all(&|k| format!("  let s{} = i64.xor(s{k}, a{k});\n", k + 1));
    text += "  g(s600)\n}\nproc main() { print_line(many(2)); print_line(many(3)); }\n";
    let loaded = vow_cli::load::load("large.vow", Some(text), vow_cli::FIRST_USER_FILE).expect("read");
    let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
    assert!(checked.ok(), "{:?}", checked.diags);
    let program = vow_lower::lower(checked.checker.env()).expect("lower");
    let target = vow_backend::Target::Arm64Windows;
    for optimize in [true, false] {
        let options = Options { optimize, ..Default::default() };
        let near = vow_backend::emit_native(&program, &options, target).expect("emit");
        let far = vow_backend::emit_arm64_with_long_branches(&program, &options, target).expect("emit");
        for (file, what) in [(near, "near"), (far, "far")] {
            // `add sp, sp, #4096`, which such an epilogue begins with.
            let up = file.as_chunks::<4>().0.iter().filter(|w| **w == 0x9140_07FF_u32.to_le_bytes()).count();
            assert!(up > 0, "{what}, optimised: {optimize}");
            let jumps = arm64::unwinds(&Image::new(&file), &format!("{what}, optimised: {optimize}"));
            // The plain code has only calls.
            assert_eq!(jumps > 0, what == "far" && optimize);
        }
    }
}

/// Every machine builds a program for Windows that calls C. The file of a library is its name with `.dll`, or the one in the manifest.
#[test]
fn a_program_that_calls_c_names_its_libraries() {
    let dir = outside::Dir::new("calls-c");
    let main = dir.path("main.vow");
    std::fs::write(dir.path("vow.pkg"), "package t\nversion 0.1.0\nffi\nlink other windows \"some/where.dll\"\n").expect("write");
    let text =
        "extern \"C\" proc t.abs(x: c.int) -> c.int = \"msvcrt\" \"abs\";\nextern \"C\" proc t.f(x: c.long) -> c.long = \"other\" \"f\";\n\
                proc main() -> i64 { t.abs(7) + t.f(1) }\n";
    std::fs::write(&main, text).expect("write");
    for (target, more) in ["windows-x86_64", "windows-arm64"].into_iter().flat_map(|t| [(t, &[][..]), (t, &["--no-opt"])]) {
        let mut c = std::process::Command::new(env!("CARGO_BIN_EXE_vow"));
        c.arg("build").arg(&main).args(["--target", target, "--no-cache", "-o"]).arg(dir.path("out")).args(more);
        let out = c.output().expect("run");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let bytes = std::fs::read(dir.path("out")).expect("read");
        for name in ["msvcrt.dll\0", "some/where.dll\0", "abs\0"] {
            assert!(bytes.windows(name.len()).any(|w| w == name.as_bytes()), "{name} {target} {more:?}");
        }
    }
}

/// A program can ask whether `term.suspend` stops it. On Windows it does not.
#[test]
fn a_program_knows_whether_it_can_be_suspended() {
    let p = outside::source("suspends", "import \"std/term.vow\";\nproc main() { print_line(term.can_suspend()); }\n");
    for target in [Target::Native, Target::Plain] {
        let dir = outside::Dir::new("suspends");
        assert_eq!(p.run(target, &[""; 0], b"", &dir.0).text(), format!("{}\n", !cfg!(windows)));
    }
}

/// `fs.resize` through handles of every kind. The position stays, and what is new is zeros.
#[test]
fn the_size_of_an_open_file() {
    let want = "both: ok 3, at 6\nlonger: ok 100000, at 6\nthen: abc and 99997 zeros\nwrites: ok 2, at 0\nappends: ok 1, at 0\nreads: 22\ndirectory: 22\n\
                less than nothing: 22\ntoo much: true\nlast: 1\n";
    let p = program("crates/cli/tests/outside/sizes.vow");
    for target in [Target::Native, Target::Plain, Target::Loaded, Target::Wasi] {
        let dir = outside::Dir::new("sizes");
        let ran = p.run(target, &[""; 0], b"", &dir.0);
        // There a handle that appends can do nothing else, and the WASI of Node has no other one.
        let want = match target {
            Target::Wasi if cfg!(windows) => want.replace("appends: ok 1, at 0", "appends: 22").replace("last: 1", "last: 2"),
            _ => want.to_string(),
        };
        assert_eq!((ran.text(), ran.status), (&want[..], Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
    let (it, _) = p.interpret(|_| ());
    assert_eq!(String::from_utf8_lossy(it.output()), want, "the interpreter");
}

/// Two names of one file stay when one is renamed to the other, and a directory can be renamed to itself while a file in it is open.
#[test]
fn a_file_that_is_renamed_to_itself() {
    let p = program("crates/cli/tests/outside/rename.vow");
    for target in [Target::Native, Target::Plain] {
        let dir = outside::Dir::new("rename");
        std::fs::create_dir(dir.path("d")).expect("mkdir");
        for name in ["one", "d/open"] {
            std::fs::write(dir.path(name), name).expect("write");
        }
        std::fs::hard_link(dir.path("one"), dir.path("two")).expect("link");
        std::fs::hard_link(dir.path("one"), dir.path("d/one")).expect("link");
        let ran = p.run(target, &["d/open", "one", "two", "d/one", "one", "one", "./one", "d", "d", "d", "./d"], b"", &dir.0);
        assert_eq!((ran.text(), ran.status), ("0\n".repeat(5).as_str(), Some(0)), "{target:?}");
        let names = |at: &str| {
            let all = std::fs::read_dir(dir.path(at)).expect("read").map(|e| e.expect("read").file_name().into_string().expect("a name"));
            all.collect::<std::collections::BTreeSet<_>>().into_iter().collect::<Vec<_>>().join(" ")
        };
        assert_eq!((names("."), names("d")), ("d one two".into(), "one open".into()), "{target:?}");
        // Other capitals are another name, also where they lead to the same file.
        assert_eq!(p.run(target, &["d/open", "one", "One"], b"", &dir.0).text(), "0\n", "{target:?}");
        assert_eq!(names("."), "One d two", "{target:?}");
    }
}

/// The second run is from the cache, with the key that the first one made and with one of the environment.
#[test]
fn what_is_remembered() {
    let dir = outside::Dir::new("cached");
    let (main, cache) = (dir.path("main.vow"), dir.path("cache"));
    std::fs::write(&main, "fn twice(n: i64) -> i64 { n + n }\nproc main() { print(twice(4)); }\n").expect("write");
    // The key is outside of the program.
    let state = outside::Dir::new("cached-state");
    let vow = |key: Option<&str>, args: &[&str]| {
        let mut c = std::process::Command::new(env!("CARGO_BIN_EXE_vow"));
        c.args(args).current_dir(&dir.0).env(vow_cli::CACHE_DIR_VAR, &cache).env_remove(vow_cache::KEY_VAR);
        c.env_remove("XDG_STATE_HOME").env("HOME", &state.0).env("LOCALAPPDATA", &state.0);
        let out = c.envs(key.map(|k| (vow_cache::KEY_VAR, k))).output().expect("run");
        let (said, wrong) = (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned());
        assert!(out.status.success() && wrong.is_empty(), "{args:?}: {said}{wrong}");
        said
    };
    let again = [(); 2].map(|()| vow(None, &["check", "main.vow"]));
    assert!(again[0].contains(" 0 reused") && again[1].contains(" 0 re-checked"), "{again:?}");
    let key = Some("a key for this test, of more than 32");
    let entries = |name: &str| std::fs::read_dir(cache.join(name)).map_or(0, Iterator::count);
    let first = vow(key, &["check", "main.vow"]);
    let second = vow(key, &["check", "main.vow"]);
    assert!(first.contains(" 0 reused") && !second.contains(" 0 reused") && second.contains(" 0 re-checked"), "{first}{second}");
    assert_eq!([(); 2].map(|_| vow(key, &["run", "main.vow"])), ["8"; 2]);
    assert!(entries("runs-1") > 0 && entries("code-2") > 0);
    // Another key finds nothing.
    assert_eq!(vow(Some("another key, also of more than 32"), &["check", "main.vow"]), first);
    // A program that was built is there again, also when something else is in its place by now.
    let build = ["build", "main.vow", "-o", "built.exe"];
    vow(key, &build);
    let built = std::fs::read(dir.path("built.exe")).expect("built");
    std::fs::write(dir.path("built.exe"), "another").expect("write");
    vow(key, &build);
    assert!(std::fs::read(dir.path("built.exe")).expect("built") == built);
}

/// A path as the system has it becomes one with `/` on Windows. Elsewhere a `\` is a character of a name.
#[test]
fn paths_of_the_system() {
    let given =
        ["src\\a.vow", "\\\\?\\C:\\a\\b", "\\\\server\\share\\a", "\\\\?\\UNC\\m\\s\\a", "\\\\?\\Volume{1}\\a", "C:\\", "a/b\\..", ""];
    let want = ["src/a.vow", "C:/a/b", "\\\\server/share/a", "\\\\m/s/a", "\\\\?/Volume{1}/a", "C:/", "a/b/..", ""];
    let want = if cfg!(windows) { want } else { given };
    let p = outside::source(
        "from_system.vow",
        r#"import "std/env.vow";
import "std/fs.vow";
proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  loop (l: text.List = args) -> Unit {
    match l {
      nil => break(Unit.unit),
      cons(a, rest) => {
        print_line(fs.from_system(a));
        continue(rest)
      },
    }
  }
  0
}
"#,
    );
    let dir = outside::Dir::new("from-system");
    for target in [Target::Native, Target::Plain] {
        assert_eq!(p.run(target, &given, b"", &dir.0).text().lines().collect::<Vec<_>>(), want, "{target:?}");
    }
}

/// WebAssembly has neither other programs nor terminals: `io.unsupported()`, and never that a file is missing. It asks for no secret, since nobody knows
/// whether it would be seen.
#[test]
fn other_programs_and_terminals_in_a_module() {
    let module = program("crates/cli/tests/outside/unsupported.vow").build(Target::Wasm);
    let ran = run(std::process::Command::new("node").arg(root().join("crates/cli/tests/program.mjs")).arg(module), b"s3cret\n");
    let want = "cmd: 38\n/bin/echo: 38\nerror(38)\npty: 38\nsend: 38\nid: 0\nterminal: false, unknown\nopen: 38\nnot asked\n";
    assert_eq!((ran.text(), ran.status), (want, Some(0)), "{}", String::from_utf8_lossy(&ran.stderr));
}

#[cfg(windows)]
mod here {
    use super::outside::*;
    use std::io::Write;
    use std::path::Path;
    use std::process::{Command, Stdio};

    fn files(input: &str, dir: &std::path::Path) -> [String; 2] {
        let p = program("crates/cli/tests/outside/files.vow");
        [Target::Native, Target::Plain].map(|t| {
            let ran = p.run::<&str>(t, &[], input.as_bytes(), dir);
            assert_eq!(ran.status, Some(0), "{}", String::from_utf8_lossy(&ran.stderr));
            ran.text().to_string()
        })
    }

    /// Names that Windows would take for something else are files, as on every system, or are refused.
    #[test]
    fn names_of_files() {
        let dir = Dir::new("names");
        let long = "a".repeat(200);
        // The operation, its arguments, and what comes of it.
        let steps = [
            ("write %c3%bc%f0%9f%98%80 x", "ok"),
            ("read %c3%bc%f0%9f%98%80", "ok x"),
            ("write a%2etxt secret", "ok"),
            ("read a%2etxt", "ok secret"),
            ("read %2f%2f%2f%3f%2fa%2etxt", "22"),
            // Not UTF-8.
            ("write %ff x", "84"),
            ("mkdirs LONG%2fLONG%2fLONG", "ok"),
            ("write LONG%2fLONG%2fLONG%2ff deep", "ok"),
            ("read LONG%2f%2e%2fLONG%2f%2e%2e%2fLONG%2fLONG%2ff", "ok deep"),
            ("rename LONG%2fLONG%2fLONG%2ff f", "ok"),
            ("read f", "ok deep"),
            // The other separator works, too.
            ("read LONG%5c%2e%2e%5cf", "ok deep"),
            ("mkdir f", "17"),
            ("rmdir LONG", "39"),
            ("remove LONG", "21"),
            ("rmdir f", "20"),
        ];
        let mut input: String = steps.iter().map(|(s, _)| s.replace("LONG", &long) + "\n").collect();
        let mut want: String = steps.iter().map(|(_, w)| format!("{w}\n")).collect();
        let all = |name: &str| -> String { name.bytes().map(|b| format!("%{b:02x}")).collect() };
        // Names that lead somewhere else.
        let odd = [
            "a.txt.",
            "a.txt ",
            "a.txt::$DATA",
            "a.txt:b",
            "...",
            "x./a.txt",
            "nul",
            "NUL",
            "nul.txt",
            "x/Con",
            "aux .c",
            "com1",
            "LPT9.x",
            "com²",
            "conin$",
            "conout$",
            r"\\.\C:\a.txt",
            r"\\?\GLOBALROOT\a",
            r"\\.\pipe\a",
            "C:a.txt",
            r"\\?\C:",
        ];
        for name in odd.map(all) {
            for op in ["read", "write", "new", "mkdir", "remove", "stat"] {
                input += &format!("{op} {name} x\n");
                want += "22\n";
            }
        }
        // A drive is a directory that is there, and not the one of this drive in which the program is.
        for name in ["C:", "c:", "C:/", "C:/."].map(all) {
            input += &format!("mkdir {name} x\nwrite {name} x\nremove {name} x\n");
            want += "17\n21\n21\n";
        }
        for name in ["com", "com10", "nulls", "auxiliary.txt", ".a", "..a", "conin", "lpt"] {
            let name = all(name);
            input += &format!("write {name} same\nread {name}\n");
            want += "ok\nok same\n";
        }
        for got in files(&input, &dir.0) {
            assert_eq!(got, want);
            for e in std::fs::read_dir(&dir.0).expect("list") {
                // With the marker, or the path would be too long.
                let path = std::fs::canonicalize(e.expect("entry").path()).expect("the path");
                if path.is_dir() {
                    std::fs::remove_dir_all(path).expect("remove");
                } else {
                    std::fs::remove_file(path).expect("remove");
                }
            }
        }
    }

    /// Where a program runs, where links lead, and paths without links are what Rust's library says, with a `/` between the names.
    #[test]
    fn paths_without_links() {
        use std::os::windows::fs::{symlink_dir, symlink_file};
        let dir = Dir::new("paths");
        let ours = |p: &Path| {
            let p = p.to_str().expect("a text");
            let p = p.replace(r"\\?\UNC\", r"\\");
            let p = p.strip_prefix(r"\\?\").unwrap_or(&p);
            match p.strip_prefix(r"\\") {
                Some(rest) => format!(r"\\{}", rest.replace('\\', "/")),
                None => p.replace('\\', "/"),
            }
        };
        let here = std::fs::canonicalize(&dir.0).expect("a path");
        let here = std::path::PathBuf::from(ours(&here).replace('/', "\\"));
        std::fs::create_dir_all(here.join(r"a\b\c")).expect("directories");
        std::fs::create_dir_all(here.join(r"x\y")).expect("directories");
        std::fs::write(here.join(r"a\b\f"), "").expect("a file");
        symlink_dir(r"..\..\x\y", here.join(r"a\b\far")).expect("a link");
        symlink_dir(r"..\..\a\b\far", here.join(r"x\y\back")).expect("a link");
        symlink_dir(r"..\a\\b\", here.join(r"x\slash")).expect("a link");
        symlink_dir(here.join(r"a\b\..\b\c"), here.join(r"x\root")).expect("a link");
        symlink_dir(r"a\b", here.join("link")).expect("a link");
        symlink_dir(r"far\..\c", here.join(r"a\b\through")).expect("a link");
        symlink_file(r"b\f", here.join(r"a\file")).expect("a link");
        symlink_file("nowhere", here.join(r"x\none")).expect("a link");
        symlink_dir("round", here.join(r"x\round")).expect("a link");
        let made = Command::new("cmd").args(["/c", "mklink", "/J", r"x\junction", r"a\b"]).current_dir(&here).output().expect("start");
        assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
        let (full, marked) = (here.join(r"link\far"), format!(r"\\?\{}", here.join("link").display()));
        let names = [
            ".",
            "..",
            "",
            "/",
            "\\",
            "C:",
            r"C:\",
            "C:/.",
            "a/b/f",
            r"a\b\f",
            "a/b/f/",
            "a/b/f/..",
            r"a\b\far",
            "a/b/far/..",
            "a/b/far/back",
            "link",
            "link/",
            "link/..",
            r"link\c",
            r"x\slash\c",
            "x/root",
            "x/root/..",
            "x/junction/far",
            "x/junction",
            "a/file",
            "x/none",
            "x/round",
            "a/b/through",
            "missing",
            "missing/..",
            r"a\b\c\..\..\..\x",
            r"..\..\..\..\..\..\..\..\..\..\..\..\..",
            full.to_str().expect("a text"),
            &marked,
            r"\\localhost\C$\Windows",
        ];
        let p = program("crates/cli/tests/outside/paths.vow");
        for run_in in [here.clone(), here.join("x")] {
            for target in [Target::Native, Target::Plain] {
                let ran = run(p.command(target).args(names).current_dir(&run_in).env("PWD", "/"), b"");
                assert_eq!(ran.status, Some(0), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
                let got: Vec<&str> = ran.text().lines().collect();
                assert_eq!((got.len(), got[0]), (1 + 2 * names.len(), &ours(&run_in)[..]), "{target:?}");
                for (name, got) in names.iter().zip(got[1..].chunks(2)) {
                    // `C:` alone is the directory that was used last on that disk for Windows, and the disk here.
                    let full = if *name == "C:" { r"C:\".into() } else { run_in.join(name) };
                    // Windows takes `f/..` for nothing, whatever `f` is.
                    let gone = name.is_empty() || name.strip_suffix("/..").is_some_and(|front| !run_in.join(front).is_dir());
                    let place = format!("{name:?} in {}, {target:?}: {got:?}", run_in.display());
                    match std::fs::canonicalize(&full) {
                        Ok(p) if !gone => assert_eq!(got[0], ours(&p), "{place}"),
                        _ => assert!(got[0].starts_with("error "), "{place}"),
                    }
                    match std::fs::read_link(&full) {
                        Ok(p) if !gone && !name.ends_with('/') => assert_eq!(got[1], ours(&p), "{place}"),
                        _ => assert!(got[1].starts_with("error "), "{place}"),
                    }
                }
            }
        }
    }

    /// Links to a disk by its number, whose text is no path of a program. Where they lead is known, or it is an error: a link is never a directory of
    /// the path, or a program that asks whether a place is in a directory gets a wrong answer.
    #[test]
    fn links_by_number() {
        use std::os::windows::fs::{symlink_dir, symlink_file};
        let dir = Dir::new("by-number");
        let here = std::fs::canonicalize(&dir.0).expect("a path");
        let here = here.to_str().expect("a text").strip_prefix(r"\\?\").expect("a disk").to_string();
        let (disk, below) = here.split_at(2);
        let volume = Command::new("mountvol").args([format!("{disk}\\").as_str(), "/L"]).output().expect("mountvol");
        let volume = String::from_utf8_lossy(&volume.stdout).trim().trim_end_matches('\\').to_string();
        assert!(volume.starts_with(r"\\?\Volume{"), "{volume}");
        let here = std::path::PathBuf::from(&here);
        for d in [r"root\in", r"out\deep"] {
            std::fs::create_dir_all(here.join(d)).expect("directories");
        }
        std::fs::write(here.join(r"out\s.txt"), "secret").expect("a file");
        let junction = |name: &str, to: &str| {
            let made = Command::new("cmd").args(["/c", "mklink", "/J", name, to]).current_dir(here.join("root")).output().expect("start");
            assert!(made.status.success(), "{name}: {}", String::from_utf8_lossy(&made.stderr));
        };
        let out = format!(r"{volume}{below}\out");
        let global = format!(r"\\?\GLOBALROOT\GLOBAL??\{disk}{below}\out");
        junction("jv", &out);
        junction("jd", &format!(r"{volume}\"));
        junction("ji", &format!(r"{volume}{below}\root\in"));
        symlink_dir(&out, here.join(r"root\sv")).expect("a link");
        symlink_dir(&global, here.join(r"root\sg")).expect("a link");
        symlink_dir("jv", here.join(r"root\twice")).expect("a link");
        symlink_dir(format!(r"{volume}{below}\gone"), here.join(r"root\none")).expect("a link");
        symlink_file(format!(r"{out}\s.txt"), here.join(r"root\file")).expect("a link");
        // A name that programs cannot have, and which is a link itself.
        let dot = format!(r"\\?\{}\root\dot.", here.display());
        symlink_dir(here.join("out"), &dot).expect("a link");
        symlink_dir(&dot, here.join(r"root\todot")).expect("a link");

        let ours = |p: &Path| p.to_str().expect("a text").trim_start_matches(r"\\?\").replace('\\', "/");
        let names = ["jv", "jv/deep", "jv/s.txt", "jd", "ji", "sv", "sv/deep", "sg", "sg/s.txt", "twice/deep", "file", "in"];
        let paths = program("crates/cli/tests/outside/paths.vow");
        for target in [Target::Native, Target::Plain] {
            let ran = run(paths.command(target).args(names).current_dir(here.join("root")), b"");
            assert_eq!(ran.status, Some(0), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
            let got: Vec<&str> = ran.text().lines().skip(1).collect();
            for (name, got) in names.iter().zip(got.chunks(2)) {
                let full = here.join("root").join(name);
                let real = ours(&std::fs::canonicalize(&full).expect("a path"));
                assert_eq!(got[0], real, "{name}, {target:?}");
                let link = full.symlink_metadata().expect("metadata").is_symlink();
                assert_eq!(got[1], if link { real.as_str() } else { "error 22" }, "{name}, {target:?}");
            }
            let ran = run(paths.command(target).args(["none", "todot", "todot/s.txt"]).current_dir(here.join("root")), b"");
            let got: Vec<&str> = ran.text().lines().skip(1).collect();
            assert_eq!([got[0], got[1], got[2], got[4]], ["error 2", "error 2", "error 95", "error 95"], "{target:?}: {got:?}");

            // Asks where it is, and writes there if it is in the directory.
            let ask = ["in", "ji", "jv", "jv/deep", "jd", "sv", "sg/deep", "twice", "todot", "none"];
            let guard = program("crates/cli/tests/outside/guard.vow");
            let ran = run(guard.command(target).arg("root").args(ask).current_dir(&here), b"");
            assert_eq!(ran.status, Some(0), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
            let got: Vec<&str> = ran.text().lines().collect();
            let o = "outside";
            assert_eq!(got, ["wrote", "wrote", o, o, o, o, o, o, "error 95", "error 2"], "{target:?}");
            assert!(!here.join(r"out\new.txt").exists() && !here.join(r"out\deep\new.txt").exists(), "{target:?}");
            std::fs::remove_file(here.join(r"root\in\new.txt")).expect("the file inside");
        }
        // They are links, and the directories behind them stay.
        std::fs::remove_dir(&dot).expect("remove");
        for name in ["jv", "jd", "ji", "sv", "sg", "twice", "none", "todot"] {
            std::fs::remove_dir(here.join("root").join(name)).expect("remove");
        }
        assert!(here.join(r"out\s.txt").exists());
    }

    /// A file that another program has open, and one that is read-only, can be replaced and removed.
    #[test]
    fn files_that_are_in_use() {
        let dir = Dir::new("in-use");
        let read_only = |name: &str| {
            std::fs::write(dir.path(name), "old").expect("write");
            let mut p = std::fs::metadata(dir.path(name)).expect("metadata").permissions();
            p.set_readonly(true);
            std::fs::set_permissions(dir.path(name), p).expect("read-only");
        };
        for _ in 0..1 {
            std::fs::write(dir.path("open"), "old").expect("write");
            let open = std::fs::File::open(dir.path("open")).expect("open");
            read_only("fixed");
            let input = "write new 1\nrename new open\nread open\nwrite fixed x\nwrite new 2\nrename new fixed\nread fixed\nremove open\nremove fixed\nlist %2e\n";
            let ran = program("crates/cli/tests/outside/files.vow").run::<&str>(Target::Native, &[], input.as_bytes(), &dir.0);
            assert_eq!(ran.text(), "ok\nok\nok 1\n13\nok\nok\nok 2\nok\nok\nok \n");
            drop(open);
        }
    }

    #[test]
    fn arguments_and_environment() {
        let dir = Dir::new("arguments");
        let args = ["", "a b", "\"", "a\"b", "\\", "a\\", "a b\\", "\\\"", "a\\\\\"b c\\\\", "ü😀", "*", "%PATH%", "^&|<>"];
        for target in [Target::Native, Target::Plain] {
            let mut c = program("crates/cli/tests/outside/environment.vow").command(target);
            c.args(args).env("Vow_Test", "dä=x").current_dir(&dir.0);
            let ran = run(&mut c, b"");
            let printed = ran.text();
            let mut lines = printed.lines();
            for a in args {
                assert_eq!(lines.next(), Some(a), "{target:?}: {printed}");
            }
            assert_eq!(lines.next(), Some("dä=x"), "{target:?}: {printed}");
        }
    }

    /// A variable is found by its own name and in capitals. `client.with_env` asks for `http_proxy`, and `HTTP_PROXY`
    /// is no answer to that: in a CGI program it is a header of the client.
    #[test]
    fn the_names_of_variables() {
        let p = program("crates/cli/tests/outside/variables.vow");
        let dir = Dir::new("variables");
        for target in [Target::Native, Target::Plain] {
            let mut c = p.command(target);
            c.args(["vow_small", "VOW_SMALL", "Vow_Small", "vow_large", "VOW_LARGE"]);
            c.env("vow_small", "a").env("VOW_LARGE", "b").current_dir(&dir.0);
            assert_eq!(run(&mut c, b"").text(), "a\na\nmissing\nmissing\nb\n", "{target:?}");
        }
    }

    /// The size of a link is the length of the path in it, as on Linux. `du -b` counts it.
    #[test]
    fn the_size_of_a_link() {
        use std::os::windows::fs::{symlink_dir, symlink_file};
        let p = program("crates/cli/tests/outside/links.vow");
        for target in [Target::Native, Target::Plain] {
            let dir = Dir::new("sizes");
            let sub = dir.path("sub");
            std::fs::create_dir(&sub).expect("directory");
            symlink_file("a", dir.path("short")).expect("a link");
            symlink_file("sub\\ü\\gone", dir.path("dead")).expect("a link");
            symlink_dir(&sub, dir.path("whole")).expect("a link");
            let junction = dir.path("junction");
            let made = Command::new("cmd").args(["/c", "mklink", "/J"]).args([&junction, &sub]).output().expect("mklink");
            assert!(made.status.success(), "{made:?}");
            let path = sub.to_str().expect("a text").replace('\\', "/");
            let ran = p.run(target, &["short", "dead", "whole", "junction"], b"", &dir.0);
            let want: String = ["a", "sub/ü/gone", path.as_str(), path.as_str()].map(|to| format!("{to} {}\n", to.len())).concat();
            assert_eq!((ran.text(), ran.status), (&want[..], Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
        }
    }

    /// Of the permissions of a file there is the one of its owner to write to it, which is the attribute "read-only". It can be changed through a
    /// handle that only reads, and the file keeps its times and its other attributes.
    #[test]
    fn the_mode_and_the_owner_of_an_open_file() {
        let p = program("crates/cli/tests/outside/modes.vow");
        let modes = [0o600, 0o644, 0o7777, 0o200, 0o444, 0o577, 0].map(|m: u32| m.to_string());
        let want = "ok 420 ok 420\n".repeat(4) + &"ok 292 ok 292\n".repeat(3) + &"22\n".repeat(6) + "1\n";
        let set = source(
            "chmod.vow",
            r#"import "std/fs.vow";

proc c.set(ref h: io.Handle, mode: i64) -> i64 {
  match fs.set_mode(h, mode) {
    ok => match fs.metadata_of_handle(h) {
      ok(_, _, mode, _) => mode,
      error(code) => 0 - code,
    },
    error(code) => 0 - code,
  }
}

proc main() -> i64 {
  let path = "file";
  let r = fs.open(path);
  Str.drop(path);
  match r {
    ok(h) => {
      let first = c.set(h, 292);
      let last = c.set(h, 438);
      io.close(h);
      std.print_line($"{first} {last}");
      0
    },
    error(code) => code,
  }
}
"#,
        );
        for target in [Target::Native, Target::Plain] {
            let dir = Dir::new("modes");
            let ran = p.run(target, &modes, b"", &dir.0);
            assert_eq!((ran.text(), ran.status), (&want[..], Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
            for (mode, read_only) in modes.iter().zip([false, false, false, false, true, true, true]) {
                let found = std::fs::metadata(dir.path(&format!("file{mode}"))).expect("metadata");
                assert_eq!(found.permissions().readonly(), read_only, "{target:?}: {mode}");
            }
            use std::os::windows::fs::MetadataExt;
            let file = dir.path("file");
            std::fs::write(&file, "a").expect("write");
            assert!(Command::new("attrib").arg("+h").arg(&file).status().expect("attrib").success());
            let before = std::fs::metadata(&file).expect("metadata");
            let ran = set.run::<&str>(target, &[], b"", &dir.0);
            assert_eq!((ran.text(), ran.status), ("292 420\n", Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
            let after = std::fs::metadata(&file).expect("metadata");
            let kept = |m: &std::fs::Metadata| (m.file_attributes(), m.last_write_time(), m.creation_time());
            assert_eq!((kept(&after), before.file_attributes() & 2), (kept(&before), 2), "{target:?}");
        }
    }

    /// What ends a program ends it with the number that Windows has for it, and says so.
    #[test]
    fn a_stack_that_is_full() {
        let p = source("deep.vow", "proc deep(n: i64) -> i64 { let x = deep(n + 1); i64.xor(x + n, 5) }\nproc main() -> i64 { deep(0) }\n");
        let dir = Dir::new("deep");
        for target in [Target::Native, Target::Plain] {
            let ran = p.run::<&str>(target, &[], b"", &dir.0);
            assert_eq!(ran.status.map(|s| s as u32), Some(0xC000_00FD), "{target:?}");
            assert_eq!(String::from_utf8_lossy(&ran.stderr), "stack overflow: the recursion is too deep\n", "{target:?}");
        }
    }

    /// `vow run` gives the program its streams, its arguments and its status, and leaves no file behind.
    #[test]
    fn vow_run() {
        let dir = Dir::new("run");
        let temp = dir.path("temp");
        std::fs::create_dir(&temp).expect("directory");
        let wc = root().join("examples/wc.vow");
        let mut child = Command::new(env!("CARGO_BIN_EXE_vow"))
            .args(["run", "--no-recheck"])
            .arg(&wc)
            .current_dir(&dir.0)
            .env("TEMP", &temp)
            .env("TMP", &temp)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("start");
        child.stdin.take().expect("stdin").write_all(b"one two\n").expect("write");
        let out = child.wait_with_output().expect("wait");
        assert_eq!((out.status.code(), &out.stdout[..]), (Some(0), &b"1 2 8\n"[..]));
        assert_eq!(std::fs::read_dir(&temp).expect("list").count(), 0);
    }

    /// A name may have half of a character, which has no UTF-8. Each such name has a text of its own that leads to its file.
    #[test]
    fn names_that_are_no_text() {
        use std::ffi::OsString;
        use std::os::windows::ffi::OsStringExt;
        let dir = Dir::new("halves");
        let half = |u: u16| OsString::from_wide(&[0x61, u, 0x62]);
        std::fs::write(dir.0.join(half(0xD800)), "one").expect("write");
        std::fs::write(dir.0.join(half(0xDFFF)), "two").expect("write");
        let input = "list %2e\nread a%ed%a0%80b\nread a%ed%bf%bfb\nread a%ed%a0%81b\nrename a%ed%a0%80b %ed%b0%80\nlist %2e\n\
                     write %ed%a0%bd%ed%b8%80 x\nwrite %ed%a0 x\nremove %ed%b0%80\nremove a%ed%bf%bfb\nlist %2e\n";
        let want = "ok a%ed%a0%80b,a%ed%bf%bfb,\nok one\nok two\n2\nok\nok a%ed%bf%bfb,%ed%b0%80,\n84\n84\nok\nok\nok \n";
        let ran = program("crates/cli/tests/outside/files.vow").run::<&str>(Target::Native, &[], input.as_bytes(), &dir.0);
        assert_eq!(ran.text(), want);
        // As an argument it is the same text.
        let ran =
            run(program("crates/cli/tests/outside/environment.vow").command(Target::Native).arg(half(0xD800)).current_dir(&dir.0), b"");
        assert_eq!(ran.stdout.split(|b| *b == b'\n').next(), Some(&b"a\xed\xa0\x80b"[..]));
    }

    /// A new file is new. A link in its place is an error, and what it leads to is not made.
    #[test]
    fn a_new_file_goes_through_no_link() {
        use std::os::windows::fs::{symlink_dir, symlink_file};
        let dir = Dir::new("planted");
        symlink_file("target", dir.path("nowhere")).expect("a link");
        symlink_dir("targets", dir.path("nowhere_too")).expect("a link");
        let input = "new nowhere x\nnew nowhere%5ftoo x\nmkdir nowhere%5ftoo\nlist %2e\nwrite nowhere y\nread target\n";
        let want = "17\n17\n17\nok nowhere,nowhere%5ftoo,\nok\nok y\n";
        let ran = program("crates/cli/tests/outside/files.vow").run::<&str>(Target::Native, &[], input.as_bytes(), &dir.0);
        assert_eq!(ran.text(), want);
    }

    /// A console, a program in it, and somebody who types.
    #[allow(non_snake_case)]
    mod console {
        use std::ffi::c_void;
        use std::fs::File;
        use std::io::{Read, Write};
        use std::mem::size_of;
        use std::os::windows::ffi::OsStrExt;
        use std::os::windows::io::{FromRawHandle, OwnedHandle, RawHandle};
        use std::path::Path;
        use std::ptr::{null, null_mut};
        use std::sync::{Arc, Mutex};
        use std::time::{Duration, Instant};

        #[repr(C)]
        struct Startup {
            cb: u32,
            names: [*mut u16; 3],
            numbers: [u32; 7],
            flags: u32,
            show: u16,
            more: u16,
            reserved: *mut u8,
            standard: [RawHandle; 3],
            attributes: *mut c_void,
        }

        #[repr(C)]
        struct Started {
            process: RawHandle,
            thread: RawHandle,
            numbers: [u32; 2],
        }

        #[link(name = "kernel32")]
        extern "system" {
            fn CreatePipe(read: *mut RawHandle, write: *mut RawHandle, security: *const c_void, size: u32) -> i32;
            fn CreatePseudoConsole(size: u32, input: RawHandle, output: RawHandle, flags: u32, console: *mut RawHandle) -> i32;
            fn ClosePseudoConsole(console: RawHandle);
            fn ResizePseudoConsole(console: RawHandle, size: u32) -> i32;
            fn InitializeProcThreadAttributeList(list: *mut c_void, count: u32, flags: u32, size: *mut usize) -> i32;
            fn UpdateProcThreadAttribute(
                list: *mut c_void,
                flags: u32,
                attribute: usize,
                value: *const c_void,
                size: usize,
                before: *mut c_void,
                got: *mut usize,
            ) -> i32;
            fn CreateProcessW(
                program: *const u16,
                line: *mut u16,
                process: *const c_void,
                thread: *const c_void,
                inherit: i32,
                flags: u32,
                environment: *const c_void,
                directory: *const u16,
                startup: *const Startup,
                started: *mut Started,
            ) -> i32;
            fn WaitForSingleObject(handle: RawHandle, milliseconds: u32) -> u32;
            fn GetExitCodeProcess(process: RawHandle, status: *mut u32) -> i32;
            fn TerminateProcess(process: RawHandle, status: u32) -> i32;
        }

        pub struct Console {
            console: RawHandle,
            process: RawHandle,
            input: File,
            shown: Arc<Mutex<Vec<u8>>>,
            _open: [OwnedHandle; 2],
        }

        fn good(ok: bool) {
            assert!(ok, "{}", std::io::Error::last_os_error());
        }

        impl Console {
            pub fn start(program: &Path, argument: &str) -> Console {
                // SAFETY: every pointer is to a variable here that lives until the call is over, and has the layout that the function
                // documents: `CreatePipe` and `CreatePseudoConsole` write handles, the list of attributes has the size that Windows asks for
                // and stays until the process is there, and the texts end with a 0. Each handle has one owner, which closes it.
                unsafe {
                    let (mut theirs, mut input, mut output, mut write) = (null_mut(), null_mut(), null_mut(), null_mut());
                    good(CreatePipe(&mut theirs, &mut input, null(), 0) != 0);
                    good(CreatePipe(&mut output, &mut write, null(), 0) != 0);
                    let _open = [OwnedHandle::from_raw_handle(theirs), OwnedHandle::from_raw_handle(write)];
                    let (input, mut output) = (File::from_raw_handle(input), File::from_raw_handle(output));
                    let mut console = null_mut();
                    // 100 columns and 50 rows.
                    let made = CreatePseudoConsole(50 << 16 | 100, theirs, write, 0, &mut console);
                    assert_eq!(made, 0, "{made:x}");
                    let mut size = 0;
                    InitializeProcThreadAttributeList(null_mut(), 1, 0, &mut size);
                    let mut list = vec![0usize; size.div_ceil(size_of::<usize>())];
                    let attributes = list.as_mut_ptr().cast();
                    good(InitializeProcThreadAttributeList(attributes, 1, 0, &mut size) != 0);
                    // PROC_THREAD_ATTRIBUTE_PSEUDOCONSOLE: the value is the handle itself.
                    let set =
                        UpdateProcThreadAttribute(attributes, 0, 0x0002_0016, console, size_of::<RawHandle>(), null_mut(), null_mut());
                    good(set != 0);
                    // With handles that are none the program does not get those of this test.
                    let startup = Startup {
                        cb: size_of::<Startup>() as u32,
                        names: [null_mut(); 3],
                        numbers: [0; 7],
                        flags: 0x100,
                        show: 0,
                        more: 0,
                        reserved: null_mut(),
                        standard: [usize::MAX as RawHandle; 3],
                        attributes,
                    };
                    let mut started = Started { process: null_mut(), thread: null_mut(), numbers: [0; 2] };
                    let name: Vec<u16> = program.as_os_str().encode_wide().chain([0]).collect();
                    let mut line: Vec<u16> = format!("console {argument}\0").encode_utf16().collect();
                    let (startup, info) = (&startup, &mut started);
                    let ok = CreateProcessW(
                        name.as_ptr(),
                        line.as_mut_ptr(),
                        null(),
                        null(),
                        0,
                        0x0008_0000, // EXTENDED_STARTUPINFO_PRESENT
                        null(),
                        null(),
                        startup,
                        info,
                    );
                    good(ok != 0);
                    drop(OwnedHandle::from_raw_handle(started.thread));
                    let shown = Arc::new(Mutex::new(Vec::new()));
                    let to = shown.clone();
                    std::thread::spawn(move || {
                        let mut piece = [0; 4096];
                        while let Ok(n @ 1..) = output.read(&mut piece) {
                            to.lock().expect("no panic").extend(&piece[..n]);
                        }
                    });
                    Console { console, process: started.process, input, shown, _open }
                }
            }

            pub fn text(&self) -> String {
                String::from_utf8_lossy(&self.shown.lock().expect("no panic")).into_owned()
            }

            pub fn types(&mut self, keys: &str) {
                self.input.write_all(keys.as_bytes()).expect("the console takes it");
            }

            pub fn resize(&self, columns: u32, rows: u32) {
                // SAFETY: the console is open until `self` is gone.
                assert_eq!(unsafe { ResizePseudoConsole(self.console, rows << 16 | columns) }, 0);
            }

            pub fn shows(&self, what: &str) {
                self.shows_after("", what);
            }

            /// Waits until `what` is to be seen somewhere behind `before`.
            pub fn shows_after(&self, before: &str, what: &str) {
                let start = Instant::now();
                while !self.text().split_once(before).is_some_and(|(_, text)| text.contains(what)) {
                    assert!(start.elapsed() < Duration::from_secs(60), "{what:?} does not come: {:?}", self.text());
                    std::thread::sleep(Duration::from_millis(10));
                }
            }

            pub fn status(&self) -> u32 {
                let mut status = 0;
                // SAFETY: the handle is open until `self` is gone, and `status` has room for the result.
                unsafe {
                    assert_eq!(WaitForSingleObject(self.process, 60_000), 0, "it does not end: {:?}", self.text());
                    good(GetExitCodeProcess(self.process, &mut status) != 0);
                }
                status
            }
        }

        impl Drop for Console {
            fn drop(&mut self) {
                // SAFETY: both are open, and nobody uses them after this.
                unsafe {
                    TerminateProcess(self.process, 1);
                    ClosePseudoConsole(self.console);
                    drop(OwnedHandle::from_raw_handle(self.process));
                }
            }
        }
    }

    fn console(argument: &str) -> console::Console {
        console::Console::start(&program("crates/cli/tests/outside/console.vow").build(Target::Native), argument)
    }

    /// While a program waits for a line, Ctrl-C ends it, and the input is not complete.
    #[test]
    fn ctrl_c_at_a_console() {
        let mut c = console("lines");
        c.shows("begins");
        c.types("łone\r");
        c.shows("line [łone]");
        c.types("half\x03");
        assert_eq!(c.status(), 0xC000_013A, "{:?}", c.text());
        assert!(!c.text().contains("the end") && !c.text().contains("error"), "{:?}", c.text());
        // Ctrl-Z is the end.
        let mut c = console("lines");
        c.shows("begins");
        c.types("two\r\x1a\r");
        c.shows("the end");
        assert_eq!(c.status(), 0, "{:?}", c.text());
    }

    /// One that listens for Ctrl-C reads on.
    #[test]
    fn ctrl_c_for_a_program_that_listens() {
        let mut c = console("signals");
        c.shows("listens");
        c.types("one\r");
        c.shows("line [one]");
        // The console shows what is typed when somebody reads. Before that Ctrl-C does not take it away, and it begins the next line.
        c.types("half");
        c.shows_after("line [one]", "f");
        c.types("\x03");
        std::thread::sleep(std::time::Duration::from_millis(500));
        assert!(!c.text().contains("the end"), "{:?}", c.text());
        c.types("two\r");
        c.shows("line [two]");
        c.types("\x1a\r");
        c.shows("a signal came");
        assert_eq!(c.status(), 0, "{:?}", c.text());
    }

    /// A console can be read when a line is complete, and as long as something of it is left.
    #[test]
    fn a_console_that_is_ready() {
        let mut c = console("ready");
        c.types("a");
        c.shows("a letter: error 11");
        c.types("b\r");
        c.shows("a line: ready");
        c.shows("piece of 3");
        c.shows("nothing: error 11");
        c.types(&("x".repeat(1500) + "\r"));
        c.shows("a long line: ready");
        c.shows("piece of 1501");
        // Longer than what one call of the system gives. An older Windows has no more of it.
        c.types(&("x".repeat(5000) + "\r"));
        c.shows("a longer line: ready");
        c.shows("piece of 409");
        if c.text().contains("piece of 4096") {
            c.shows("the rest: ready");
            c.shows("piece of 905");
        } else {
            c.shows("the rest: error 11");
            c.types("z\r");
            c.shows("piece of 2");
        }
        c.shows("nothing more: error 11");
        assert_eq!(c.status(), 0, "{:?}", c.text());
    }

    /// `started.vow` with its own path, in `dir`: what it prints, and it is done within a minute.
    fn started(target: Target, dir: &Dir, what: &str, more: &[&str], variables: &[(&str, &str)]) -> Ran {
        let p = program("crates/cli/tests/outside/started.vow");
        let mut c = p.command(target);
        let exe = p.build(target);
        c.arg(what).arg(exe).args(more).envs(variables.iter().copied()).current_dir(&dir.0);
        let ran = run(&mut c, b"");
        assert_eq!(ran.status, Some(0), "{target:?} {what}: {}\n{}", ran.lossy(), String::from_utf8_lossy(&ran.stderr));
        ran
    }

    /// `ARG` as `args[i]`, for each of these, and no other output.
    fn heard(args: &[&[u8]]) -> Vec<u8> {
        args.iter().flat_map(|a| [b"exited(0) [[", *a, b"]] []\n"].concat()).collect()
    }

    /// What a program gets is what was passed: quotation marks, spaces, `\` and halves of characters.
    #[test]
    fn programs_get_their_arguments() {
        let dir = Dir::new("several args");
        let args: [&[u8]; 12] = [
            b"plain",
            b"",
            b"a b\tc",
            b"\"",
            b"a\\",
            b"a b\\",
            b"a b\\\\",
            b"\\\\\"\\\"x y\\",
            b"a\nb",
            b"%PATH% ^&|<>()! * ? 'x'",
            "ü😀".as_bytes(),
            b"\xed\xa0\x80",
        ];
        // No text of Windows stands for the last two.
        let want = [&heard(&args)[..], b"error 84\nerror 22\n"].concat();
        for target in [Target::Native, Target::Plain] {
            let ran = started(target, &dir, "several", &[], &[]);
            assert_eq!(ran.lossy(), String::from_utf8_lossy(&want), "{target:?}");
            assert!(ran.stdout == want, "{target:?}");
        }
    }

    /// `cmd.exe` reads the arguments of a batch file, which hands them on here. None of them is an order, and those that would be are refused.
    #[test]
    fn batch_files_get_their_arguments_or_do_not_start() {
        let dir = Dir::new("batch");
        let place = dir.path("a & b (c)^!");
        std::fs::create_dir(&place).expect("directory");
        let p = program("crates/cli/tests/outside/started.vow");
        let fine: [&[u8]; 7] = [b"plain", b"", b"a b", b"a&echo x", b"a|b>c<d^e(f)!g!,h;i=j", b"C:\\dir\\", "ü".as_bytes()];
        let mut want: Vec<u8> = fine.iter().flat_map(|a| [b"exited(0) [[", *a, b"]\n[end]] []\n"].concat()).collect();
        want.extend(b"error 22\n".repeat(5));
        for target in [Target::Native, Target::Plain] {
            let exe = p.build(target);
            for name in ["x.bat", "y z.CMD", "&calc.bat"] {
                let file = place.join(name);
                std::fs::write(&file, format!("@\"{}\" myargs x %*\r\n", exe.display())).expect("write");
                let mut c = p.command(target);
                c.arg("batches").arg(&file).env("EXTRA", "x\"&echo wrong").current_dir(&dir.0);
                let ran = run(&mut c, b"");
                assert_eq!(ran.lossy(), String::from_utf8_lossy(&want), "{target:?} {name}: {}", String::from_utf8_lossy(&ran.stderr));
            }
            // Names that Windows may take for one of a batch file, or that `cmd` reads itself.
            std::fs::write(dir.path("odd.bat"), "@echo wrong %*\r\n").expect("write");
            std::fs::write(dir.path("100%.bat"), "@echo wrong %*\r\n").expect("write");
            std::fs::write(dir.path("%PATH%.cmd"), "@echo wrong %*\r\n").expect("write");
            std::fs::write(dir.path("bat"), "@echo wrong %*\r\n").expect("write");
            let odd = [
                "./odd.bat.",
                "./odd.bat ",
                "./odd.bat. .",
                "./odd.bat::$DATA",
                "./odd.bat:x",
                "./odd.bat/",
                "./odd.bat/.",
                "./odd.bat\\",
                "./odd.bat\t",
                "./100%.bat",
                "./%PATH%.cmd",
                "./bat",
                "./odd.bat\" x",
                "\\\\?\\C:\\odd.bat",
            ];
            let ran = started(target, &dir, "odd", &odd, &[]);
            let said = ran.lossy();
            assert_eq!((said.lines().count(), said.contains("exited")), (2 * odd.len(), false), "{target:?}: {said}");
            assert!(!said.contains("wrong") && said.lines().all(|l| l.starts_with("error ")), "{target:?}: {said}");
            // Without its ending it is the batch file, too, for which an order is a text or an error.
            let ran = started(target, &dir, "odd", &["./odd", "./ODD"], &[]);
            assert_eq!(ran.text(), "error 22\nexited(0) [wrong \"x&echo wrong\" end] []\n".repeat(2), "{target:?}");
        }
    }

    /// The number with which a program ends, the exceptions that end it, and why one does not start.
    #[test]
    fn how_programs_end() {
        let dir = Dir::new("ends");
        let numbers = "exited(0)\nexited(3)\nexited(3010)\nexited(16777215)\nexited(255)\nexited(255)\nkilled(11)\n";
        // Missing, a directory, no program, and names that are none.
        let reasons = [2, 2, 13, 8, 2, 2, 2, 20, 22].map(|n| format!("error({n})\n")).concat();
        for target in [Target::Native, Target::Plain] {
            let ran = started(target, &dir, "ends", &[], &[]);
            assert_eq!(ran.text(), format!("{numbers}{reasons}"), "{target:?}");
            assert_eq!(String::from_utf8_lossy(&ran.stderr), "stack overflow: the recursion is too deep\n", "{target:?}");
        }
    }

    /// Names of variables in any capitals are one, and a program has what it is given and `SystemRoot`. A program is found in `PATH` with its ending.
    #[test]
    fn variables_of_programs() {
        let dir = Dir::new("their variables");
        let tools = dir.path("some;tools");
        std::fs::create_dir(&tools).expect("directory");
        std::fs::write(tools.join("vow_tool.cmd"), "@echo found %1\r\n").expect("write");
        // One without an ending is no program for Windows.
        std::fs::write(tools.join("vow_tool"), "no program").expect("write");
        let path = format!("\"{}\";{}", tools.display(), std::env::var("PATH").expect("PATH"));
        let root = std::env::var("SystemRoot").expect("SystemRoot");
        // Windows on ARM64 adds this one itself.
        let own = if cfg!(target_arch = "aarch64") { "PROCESSOR_ARCHITECTURE=ARM64;" } else { "" };
        for target in [Target::Native, Target::Plain] {
            let ran = started(target, &dir, "variables", &[], &[("VOW_SET", "yes"), ("PATH", &path)]);
            let want = format!(
                "exited(0) [new ü] []\nexited(0) [yes] []\nexited(0) [missing] []\nexited(0) [ONLY=this one;{own}SystemRoot={root};SYSTEMROOT={root}] []\n\
                 exited(0) [C:/Windows] []\nexited(0) [found x] []\n"
            );
            assert_eq!(ran.text(), want, "{target:?}");
        }
    }

    /// Two million bytes there and back, a program that does not read them, a line that is too long, and three in a row.
    #[test]
    fn much_through_pipes() {
        let dir = Dir::new("much");
        for target in [Target::Native, Target::Plain] {
            let ran = started(target, &dir, "much", &[], &[]);
            assert_eq!(ran.text(), "exited(0) true true\nexited(0)\nerror 7\nexited(0) [[through three]] []\n", "{target:?}");
        }
    }

    /// Waiting with a limit, ending one program and a whole group, and asking one that listens. Halting is not there (38).
    #[test]
    fn programs_are_stopped() {
        let dir = Dir::new("stops");
        for target in [Target::Native, Target::Plain] {
            let ran = started(target, &dir, "stops", &[], &[]);
            let want =
                "killed(15)\nstill runs\n0\n38\nkilled(15)\n0\n0\nkilled(9) []\n3\n0\nexited(0) asked\n0\nkilled(15)\ntrue\n0\n3\n3\n22\n";
            assert_eq!(ran.text(), want, "{target:?}");
        }
    }

    /// A group is asked to end by a Ctrl-Break, which reaches only programs with a console. One without is ended, and one that is just starting, too.
    #[test]
    fn a_group_that_hears_nothing_is_ended() {
        let dir = Dir::new("asks");
        for target in [Target::Native, Target::Plain] {
            let exe = program("crates/cli/tests/outside/started.vow").build(target);
            // The same program as one for windows: the system then gives it no console.
            let mut bytes = std::fs::read(&exe).expect("read");
            let pe = u32::from_le_bytes(bytes[0x3C..0x40].try_into().expect("4 bytes")) as usize;
            assert_eq!(bytes[pe + 24 + 68], 3, "a program for the console");
            bytes[pe + 24 + 68] = 2;
            let deaf = dir.path("deaf.exe");
            std::fs::write(&deaf, bytes).expect("write");
            for child in [&exe, &deaf] {
                let mut c = program("crates/cli/tests/outside/started.vow").command(target);
                let ran = run(c.arg("asks").arg(child).current_dir(&dir.0), b"");
                assert_eq!((ran.lossy(), ran.status), ("0 killed(15)\n".repeat(12), Some(0)), "{target:?} {}", child.display());
            }
        }
    }

    /// A program has the files that it was given and no others, and one that is open for appending stays so.
    #[test]
    fn files_of_programs() {
        for target in [Target::Native, Target::Plain] {
            let dir = Dir::new("their files");
            std::fs::write(dir.path("file.txt"), "first").expect("write");
            assert_eq!(started(target, &dir, "files", &[], &[]).text(), "exited(0)\nexited(0)\n", "{target:?}");
            assert_eq!(std::fs::read_to_string(dir.path("file.txt")).expect("read"), "first second third", "{target:?}");
        }
    }

    /// 200 programs one after the other, and 9000 that do not start, leave nothing behind.
    #[test]
    fn many_programs() {
        let dir = Dir::new("many");
        assert_eq!(started(Target::Native, &dir, "many", &[], &[]).text(), "200 9000\n");
    }

    /// `std/term.vow` at a console: every key by its name, characters of all kinds, and the size.
    #[test]
    fn keys_at_a_console() {
        let mut c = console::Console::start(&program("crates/cli/tests/outside/held.vow").build(Target::Native), "");
        c.shows("size 100x50");
        for (typed, shown) in [
            ("a", "key(\"a\", \"a\")"),
            ("\x03", "key(\"Ctrl+c\", \"\")"),
            // Nothing stops the program, and its screen stays.
            ("\x1a", "back 100x50"),
            ("\r", "key(\"Enter\", \"\")"),
            ("\t", "key(\"Tab\", \"\")"),
            ("\x7f", "key(\"Backspace\", \"\")"),
            ("\x1b[A", "key(\"ArrowUp\", \"\")"),
            ("\x1b[15~", "key(\"F5\", \"\")"),
            ("\x1b[1;5C", "key(\"Ctrl+ArrowRight\", \"\")"),
            ("é", "key(\"é\", \"é\")"),
            ("日", "key(\"日\", \"日\")"),
            ("😀", "key(\"😀\", \"😀\")"),
        ] {
            c.types(typed);
            c.shows(shown);
        }
        c.resize(90, 30);
        c.shows("size(90, 30)");
        assert_eq!(c.text().matches("\x1b[?1049l").count(), 0, "{:?}", c.text());
        c.types("q");
        assert_eq!(c.status(), 0, "{:?}", c.text());
    }

    /// However a program ends that has held the console, a line can be typed and corrected at it afterwards. Not after `TerminateProcess`, as no
    /// part of the program runs then.
    #[test]
    fn a_console_is_what_it_was() {
        // A program that calls C ends with `exit` of C.
        let dir = Dir::new("held");
        std::fs::write(dir.path("vow.pkg"), "package t\nversion 0.1.0\nffi\n").expect("write");
        let text = std::fs::read_to_string(root().join("crates/cli/tests/outside/held.vow")).expect("read");
        let main = "proc main() -> i64 {\n";
        assert_eq!(text.matches(main).count(), 1);
        let with_c = format!("extern \"C\" proc t.abs(n: c.int) -> c.int = \"c\" \"abs\";\n\n{main}  t.abs(0);\n");
        std::fs::write(dir.path("held.vow"), text.replace(main, &with_c)).expect("write");
        let calls_c = [("c.exe", &[][..]), ("c-plain.exe", &["--no-opt"])].map(|(name, options)| {
            let mut c = std::process::Command::new(env!("CARGO_BIN_EXE_vow"));
            let out = run(c.arg("build").arg(dir.path("held.vow")).args(options).arg("-o").arg(dir.path(name)), b"");
            assert_eq!(out.status, Some(0), "{}", String::from_utf8_lossy(&out.stderr));
            dir.path(name)
        });
        let plain = [Target::Native, Target::Plain].map(|target| program("crates/cli/tests/outside/held.vow").build(target));
        for held in plain.into_iter().chain(calls_c) {
            let before = program("crates/cli/tests/outside/before.vow").build(Target::Native);
            let mut c = console::Console::start(&before, &format!("\"{}\" close end deep break", held.display()));
            // A program that ends itself with 9, one whose stack is full, and one that gets Ctrl-Break.
            let ways = [("close", "exited(0)"), ("end", "exited(9)"), ("deep", "killed(11)"), ("break", "killed(15)")];
            for (way, ends) in ways {
                if way != "break" {
                    // Each of them begins with this, and another screen.
                    let start = std::time::Instant::now();
                    while c.text().matches("size 100x50").count() < 1 + ways.iter().position(|w| w.0 == way).expect("a way") {
                        assert!(start.elapsed() < std::time::Duration::from_secs(60), "{way}: {:?}", c.text());
                        std::thread::sleep(std::time::Duration::from_millis(10));
                    }
                    c.types("q");
                }
                c.shows(&format!("{way}: {ends}"));
                c.types("one\x7f\x7f\x7ftwo\r");
                c.shows(&format!("{way} [two]"));
            }
            c.shows("at the end size(100, 50)");
            assert_eq!(c.status(), 0, "{:?}", c.text());
            assert_eq!(c.text().matches("\x1b[?1049h").count(), c.text().matches("\x1b[?1049l").count(), "{:?}", c.text());
        }
    }

    /// `std/pty.vow`: `drive.vow` gives `held.vow` a terminal, types into it, and sees what it shows.
    #[test]
    fn a_program_in_a_terminal() {
        let steps = [
            "+size 60x20",
            "Ctrl+c",
            "+key(\"Ctrl+c\", \"\")",
            "ArrowUp",
            "+key(\"ArrowUp\", \"\")",
            "=é日",
            "+key(\"日\", \"日\")",
            "%70x22",
            "+size(70, 22)",
            "q",
        ];
        for target in [Target::Native, Target::Plain] {
            let held = program("crates/cli/tests/outside/held.vow").build(target);
            let mut c = program("crates/cli/tests/outside/drive.vow").command(target);
            let ran = run(c.arg("60x20").args(steps).arg("--").arg(&held), b"");
            let want = "screen false, mouse false, cursor true, wraps true\nexited(0)\n";
            assert_eq!((&ran.lossy()[..], ran.status), (want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
        }
    }

    /// The window of a terminal goes away, a terminal that nobody uses ends, and the output of a program is there after its end.
    #[test]
    fn terminals_that_end() {
        let p = source(
            "terminals.vow",
            r#"import "std/env.vow";
import "std/pty.vow";
proc main() -> i64 {
  let ok(l) = env.args() else { error(code) => code };
  let held = text.nth(l, 0, "");
  text.drop_list(l);
  match pty.start(process.command(held), 30, 10) {
    error(code) => print_line(code),
    ok(p) => {
      let p = pty.wait_text(p, "size", 60000000000);
      let pty(outside, child, screen, over) = p;
      vt.Screen.free(screen);
      io.close(outside);
      print_line(process.wait(child))
    }
  }
  match pty.open(80, 24) {
    error(code) => print_line(code),
    ok(outside, inside) => {
      print_line($"{term.size_of(outside)} {term.size_of(inside)} {term.is_terminal(inside)}");
      io.close(inside);
      let rest = process.all_of(option.Owned.some(outside));
      print_line(text.contains(rest, "x"));
      Str.drop(rest)
    }
  }
  for i in 0..20 {
    match pty.start(process.arg(process.arg(process.arg(process.command("cmd"), "/d"), "/c"), $"echo word{i}& exit {i}"), 40, 5) {
      error(code) => print_line(code),
      ok(p) => {
        let p = pty.wait_text(p, "never", 60000000000);
        let word = $"word{i}";
        let there = vt.has(p.screen, word);
        Str.drop(word);
        print_line($"{there} {pty.finish(p, 60000000000)}")
      }
    }
  }
  0
}
"#,
        );
        let held = program("crates/cli/tests/outside/held.vow").build(Target::Native);
        let ends: String = (0..20).map(|i| format!("true exited({i})\n")).collect();
        let ran = run(p.command(Target::Native).arg(held), b"");
        assert_eq!(
            ran.lossy(),
            format!("killed(1)\nsize(80, 24) size(80, 24) true\nfalse\n{ends}"),
            "{}",
            String::from_utf8_lossy(&ran.stderr)
        );
    }

    /// Windows does not tell a program that is just starting that its console is closed. It ends all the same, and closing does not wait for it.
    #[test]
    fn a_window_that_closes_at_once() {
        let p = source(
            "closed.vow",
            r#"import "std/env.vow";
import "std/pty.vow";
proc main() -> i64 {
  let ok(l) = env.args() else { error(code) => code };
  let exe = text.nth(l, 0, "");
  text.drop_list(l);
  for i in 0..10 {
    let ns = i * i * i * 1000000;
    let c = process.arg(process.arg(process.command(Str.clone(exe)), "mysleep"), "x");
    match pty.start(c, 80, 25) {
      error(code) => print_line(code),
      ok(p) => {
        let pty(outside, child, screen, over) = p;
        vt.Screen.free(screen);
        time.sleep(ns);
        let begin = time.monotonic();
        io.close(outside);
        let closed = time.monotonic();
        let end = process.wait(child);
        io.eprint_line($"after {ns} ns: closed in {closed - begin}, ended after {time.monotonic() - begin}");
        print_line($"{end} {closed - begin < 3000000000} {time.monotonic() - begin < 30000000000}")
      }
    }
  }
  Str.drop(exe);
  0
}
"#,
        );
        let exe = program("crates/cli/tests/outside/started.vow").build(Target::Native);
        let ran = run(p.command(Target::Native).arg(exe), b"");
        assert_eq!(ran.lossy(), "killed(1) true true\n".repeat(10), "{}", String::from_utf8_lossy(&ran.stderr));
    }

    /// Windows on ARM64 runs programs for x86-64 as well, and each kind starts the other. Windows on x86-64 refuses one for ARM64.
    #[test]
    fn programs_for_the_other_processor() {
        let dir = Dir::new("both processors");
        let own = program("crates/cli/tests/outside/started.vow").build(Target::Native);
        let of = if cfg!(target_arch = "aarch64") { vow_cli::Target::WindowsX86_64 } else { vow_cli::Target::WindowsArm64 };
        let other = dir.path("other.exe");
        std::fs::write(&other, super::built("crates/cli/tests/outside/started.vow", of, true)).expect("write");
        let start = |program: &std::path::Path, starts: &std::path::Path| {
            run(std::process::Command::new(program).arg("several").arg(starts).current_dir(&dir.0), b"").lossy()
        };
        if cfg!(target_arch = "x86_64") {
            let refused = std::process::Command::new(&other).output().expect_err("it does not start");
            // ERROR_EXE_MACHINE_TYPE_MISMATCH
            assert_eq!(refused.raw_os_error(), Some(216), "{refused}");
            assert_eq!(start(&own, &other), "error 8\n".repeat(12) + "error 84\nerror 22\n");
            return;
        }
        let want = start(&own, &own);
        assert!(want.starts_with("exited(0) [[plain]] []\n"), "{want}");
        for (program, starts) in [(&own, &other), (&other, &own), (&other, &other)] {
            assert_eq!(start(program, starts), want, "{} starts {}", program.display(), starts.display());
        }
    }

    /// The library gives a `builtin` only what is right, but a program can call it with all that its conditions allow: addresses of 0 to 1000
    /// bytes, numbers that no file has, half an entry. Nothing behind a buffer changes.
    #[test]
    fn operations_with_what_they_allow() {
        let p = program("crates/cli/tests/outside/allowed.vow");
        for target in [Target::Native, Target::Plain] {
            let dir = Dir::new("edges");
            let ran = p.run::<&str>(target, &[], b"", &dir.0);
            assert_eq!((ran.text(), ran.status), ("done\n", Some(0)), "{target:?}");
        }
    }

    /// 100,000 rounds of two threads that wake each other, as many of four that wait for one lock, 1,000 threads one after the other, and
    /// threads that open files at the same time.
    #[test]
    fn threads_that_meet_very_often() {
        let p = program("crates/cli/tests/outside/rounds.vow");
        for target in [Target::Native, Target::Plain] {
            for round in 0..3 {
                let dir = Dir::new("rounds");
                let ran = p.run(target, &[&dir.0], b"", &dir.0);
                assert_eq!(ran.text(), "100000\n100000\n499500\n600\n499999500000\n", "{target:?}, run {round}");
                assert_eq!(ran.status, Some(0));
            }
        }
    }

    /// Others that read bytes with a `write` lock get an error, and a part of one cannot be given back. A `read` lock can be split.
    #[test]
    fn locks_of_windows() {
        let p = program("crates/cli/tests/outside/locks.vow");
        for target in [Target::Native, Target::Plain] {
            let dir = Dir::new("windows locks");
            let ran = p.run::<&str>(target, &[], b"", &dir.0);
            assert_eq!(ran.text(), "0 0\nread 16\nwrite 16\nown 5\n38 38 38\n0\n0 0 11 0\n0\n0 11\n38\n0 0\n", "{target:?}");
            assert_eq!(ran.status, Some(0));
        }
    }
}
