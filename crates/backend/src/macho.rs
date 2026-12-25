//! Executables for macOS: Mach-O files as Apple's linker writes them, with the
//! signature the kernel insists on. For ARM64:
//!
//! ```text
//! __PAGEZERO    nothing may be at the first 4 GiB
//! __TEXT        the headers and the code; read and execute
//! __DATA_CONST  the pointers to the functions of libSystem. The loader writes them, and nobody after it
//! __DATA        the state of the runtime: zeros, which are not in the file
//! __LINKEDIT    what the loader reads (which functions, and where their pointers go), the
//!               symbols for tools, and the signature
//! ```
//!
//! The code finds everything relative to itself, so the loader may put the file anywhere.
//!
//! For x86-64 all addresses are fixed (`x86mac.rs`), and there are two more segments: `__RUNTIME`, zeros too, and
//! `__MEMORY`, the linear memory, which nobody may touch before the program has asked for it.
//!
//! The signature is an *ad hoc* one: it says what each page of the file has to be (its SHA-256), and
//! not who made it. The kernel compares a page with it when the page is first touched, and
//! ends the program when they differ: whoever changes the file has to sign it again
//! (`codesign -f -s -`). The flag "signed by the linker" tells `codesign` and `strip` that they may
//! replace it without being asked to.

use crate::a64rt::{round_up, POINTERS};
use crate::cabi::Imports;
use crate::{x86, x86c, x86mac, x86opt};
use vow_core::sha256::sha256;

/// Where the file is loaded, before the loader moves it.
const BASE: u64 = 1 << 32;
/// The size of a page of the processor and of the system.
const PAGE: u64 = 1 << 14;
/// Where the code starts in the file when it uses one library. In front of it are the headers, and some
/// room, which tools need to add a command.
const CODE: u64 = 0x480;
/// The pages of the signature.
const SIGNED: usize = 4096;

/// The oldest macOS for ARM64, and for x86-64 the oldest that a program here was made for: 11.0.
const OLDEST: u32 = 11 << 16;

/// The bytes of the command that loads this library.
fn load_size(library: &str) -> u64 {
    round_up(24 + library.len() as u64 + 1, 8)
}

/// Where the code starts in the file: the commands for further libraries are in front of it, too.
pub(crate) fn code_start(libraries: &[String]) -> u64 {
    CODE + round_up(libraries[1..].iter().map(|l| load_size(l)).sum(), 16)
}

/// The address of the code.
pub(crate) fn code_address(libraries: &[String]) -> u64 {
    BASE + code_start(libraries)
}

/// The address of the pointers behind `size` bytes of code; the state is [`POINTERS`] bytes further.
pub(crate) fn data_address(libraries: &[String], size: u64) -> u64 {
    BASE + round_up(code_start(libraries) + size, PAGE)
}

/// Bytes in the making.
#[derive(Default)]
struct Out(Vec<u8>);

impl Out {
    fn u16s(&mut self, k: &[u16]) {
        k.iter().for_each(|k| self.0.extend(k.to_le_bytes()));
    }

    fn u32s(&mut self, k: &[u32]) {
        k.iter().for_each(|k| self.0.extend(k.to_le_bytes()));
    }

    fn u64s(&mut self, k: &[u64]) {
        k.iter().for_each(|k| self.0.extend(k.to_le_bytes()));
    }

    /// 32 bits with the highest first, as the signature has them.
    fn big(&mut self, k: &[u32]) {
        k.iter().for_each(|k| self.0.extend(k.to_be_bytes()));
    }

    /// A name in a field of 16 bytes.
    fn name(&mut self, name: &str) {
        let end = self.0.len() + 16;
        self.0.extend(name.as_bytes());
        self.0.resize(end, 0);
    }

    /// Zeros up to a multiple of `to`.
    fn align(&mut self, to: usize) {
        self.0.resize(self.0.len().next_multiple_of(to), 0);
    }

    fn len(&self) -> u32 {
        self.0.len() as u32
    }
}

/// A segment: its name, address, size, place and size in the file, the most that its protection may become and
/// what it is, and its section, if it has one: name, address, size, place in the file, flags.
struct Segment {
    name: &'static str,
    at: [u64; 4],
    protection: [u32; 2],
    flags: u32,
    section: Option<(&'static str, [u64; 2], u32, u32)>,
}

const READ: u32 = 1;
const WRITE: u32 = 2;
const EXECUTE: u32 = 4;

/// What differs between the two processors: a file for ARM64 is found wherever the loader puts it, and its
/// segments follow each other. One for x86-64 has fixed addresses, those of `x86mac.rs`.
struct Plan {
    /// The numbers of the processor and of its kind, and the flags of the file.
    processor: [u32; 3],
    /// The address of the file, of the pointers and of `__LINKEDIT`, once the size of the segment of the code is known.
    base: u64,
    pointers: fn(u64) -> u64,
    linked: fn(u64, u64) -> u64,
    /// The zeros: address (from the end of the pointers for ARM64), size, name, name of the section, and whether they
    /// can be touched from the start.
    zeros: Vec<Zeros>,
}

struct Zeros {
    name: &'static str,
    at: u64,
    size: u64,
    usable: bool,
}

/// An executable of this code, which starts at its first byte, with a pointer to each function of
/// `imports` and `state` bytes of zeros behind them.
pub(crate) fn executable(code: &[u8], imports: &Imports, state: u64) -> Vec<u8> {
    // As the loader finds it: the sizes are those of the segments in front.
    let text = data_address(&imports.libraries, code.len() as u64);
    let state = Zeros { name: "__DATA", at: text + POINTERS, size: round_up(state, PAGE), usable: true };
    let plan = Plan {
        // ARM64, all of them. The flags: no undefined symbols, for the dynamic loader, names with their
        // library, position independent.
        processor: [0x0100_000C, 0, 0x20_0085],
        base: BASE,
        pointers: |end| end,
        linked: |end, zeros| end + POINTERS + zeros,
        zeros: vec![state],
    };
    file(code, imports, &plan)
}

/// The same for x86-64, with the zeros where `x86mac.rs` has them. `memory`: also the linear memory.
pub(crate) fn executable_x86_64(code: &[u8], imports: &Imports, memory: bool) -> Vec<u8> {
    let first = (x86c::POINTERS + x86c::ROOM) as u64;
    let state = (x86mac::STATE as u64 + x86mac::STATE_SIZE).next_multiple_of(PAGE);
    let heap = x86opt::HEAP as u64;
    let lowest = x86mac::LOWEST as u64;
    let mut zeros = vec![
        Zeros { name: "__DATA", at: first, size: state - first, usable: true },
        Zeros { name: "__RUNTIME", at: lowest, size: heap - lowest, usable: true },
    ];
    if memory {
        zeros.push(Zeros { name: "__MEMORY", at: heap, size: x86mac::SPACE, usable: false });
    }
    let plan = Plan {
        // x86-64, all of them. The flags are the same without "position independent".
        processor: [0x0100_0007, 3, 0x85],
        base: x86::BASE,
        pointers: |_| x86c::POINTERS as u64,
        linked: |_, _| x86c::POINTERS as u64 + (16 << 20),
        zeros,
    };
    file(code, imports, &plan)
}

fn file(code: &[u8], imports: &Imports, plan: &Plan) -> Vec<u8> {
    let Imports { libraries, functions } = imports;
    let base = plan.base;
    let start = code_start(libraries);
    let text = round_up(start + code.len() as u64, PAGE);
    let pointers = 8 * functions.len() as u64;
    assert!((1..=POINTERS / 8).contains(&(functions.len() as u64)));
    let linked = text + POINTERS;
    let table = (plan.pointers)(base + text);

    // What the loader and the tools read, by places from the start of `__LINKEDIT`.
    let mut link = Out::default();
    let fixups = chained_fixups(imports, table - base, 4 + plan.zeros.len() as u32);
    link.0.extend(&fixups.0);
    link.align(8);
    let symbols = link.len();
    let mut names = Out(b" \0".to_vec());
    for (library, f) in functions {
        link.u32s(&[names.len()]);
        link.0.extend([1, 0]); // from elsewhere, and in no section here
        link.u16s(&[(*library as u16 + 1) << 8]); // which library it is in
        link.u64s(&[0]);
        names.0.extend(f.as_bytes());
        names.0.push(0);
    }
    // Which symbol each pointer is for.
    let indirect = link.len();
    (0..functions.len() as u32).for_each(|i| link.u32s(&[i]));
    link.align(8);
    let strings = link.len();
    names.align(8);
    link.0.extend(&names.0);
    link.align(16);
    let place = |at: u32| linked as u32 + at;

    let signed = linked + u64::from(link.len());
    let signature_bytes = signature_size(signed as usize) as u32;
    let last = u64::from(link.len()) + u64::from(signature_bytes);

    let mut segments = vec![
        Segment { name: "__PAGEZERO", at: [0, base, 0, 0], protection: [0; 2], flags: 0, section: None },
        Segment {
            name: "__TEXT",
            at: [base, text, 0, text],
            protection: [READ | EXECUTE; 2],
            flags: 0,
            // Only instructions, some of them.
            section: Some(("__text", [base + start, code.len() as u64], start as u32, 0x8000_0400)),
        },
        Segment {
            name: "__DATA_CONST",
            at: [table, POINTERS, text, POINTERS],
            protection: [READ | WRITE; 2],
            flags: 0x10,                                                 // read-only after the loader has done its work
            section: Some(("__got", [table, pointers], text as u32, 6)), // pointers to symbols
        },
    ];
    segments.extend(plan.zeros.iter().map(|z| Segment {
        name: z.name,
        at: [z.at, z.size, 0, 0],
        protection: [READ | WRITE, if z.usable { READ | WRITE } else { 0 }],
        flags: 0,
        section: (z.name == "__DATA").then_some(("__bss", [z.at, z.size], 0, 1)), // zeros
    }));
    segments.push(Segment {
        name: "__LINKEDIT",
        at: [(plan.linked)(base + text, plan.zeros[0].size), round_up(last, PAGE), linked, last],
        protection: [READ; 2],
        flags: 0,
        section: None,
    });
    segments.sort_by_key(|s| s.at[0]);

    let mut commands = Out::default();
    let mut count = 0;
    let mut command = |kind: u32, body: &dyn Fn(&mut Out)| {
        let start = commands.0.len();
        commands.u32s(&[kind, 0]);
        body(&mut commands);
        commands.align(8);
        let size = (commands.0.len() - start) as u32;
        commands.0[start + 4..start + 8].copy_from_slice(&size.to_le_bytes());
        count += 1;
    };
    for s in &segments {
        // LC_SEGMENT_64
        command(0x19, &|c| {
            c.name(s.name);
            c.u64s(&s.at);
            c.u32s(&s.protection);
            c.u32s(&[u32::from(s.section.is_some()), s.flags]);
            if let Some((name, range, file, flags)) = &s.section {
                c.name(name);
                c.name(s.name);
                c.u64s(range);
                // Aligned to 16 bytes; no relocations. The pointers start with the first symbol.
                c.u32s(&[*file, 4, 0, 0, *flags, 0, 0, 0]);
            }
        });
    }
    command(0x8000_0034, &|c| c.u32s(&[place(0), fixups.len()])); // LC_DYLD_CHAINED_FIXUPS
    command(2, &|c| c.u32s(&[place(symbols), functions.len() as u32, place(strings), names.len()])); // LC_SYMTAB
                                                                                                     // LC_DYSYMTAB: no local symbols, none for others, and then those from elsewhere.
    command(0xB, &|c| {
        c.u32s(&[0, 0, 0, 0, 0, functions.len() as u32]);
        c.u32s(&[0; 6]);
        c.u32s(&[place(indirect), functions.len() as u32]);
        c.u32s(&[0; 4]);
    });
    // LC_LOAD_DYLINKER
    command(0xE, &|c| {
        c.u32s(&[12]);
        c.0.extend(b"/usr/lib/dyld\0");
    });
    // LC_UUID: the same for the same program, in the form of a UUID made from a hash.
    let mut id = sha256(code);
    id[6] = id[6] & 0x0F | 0x50;
    id[8] = id[8] & 0x3F | 0x80;
    command(0x1B, &|c| c.0.extend(&id[..16]));
    command(0x32, &|c| c.u32s(&[1, OLDEST, OLDEST, 0])); // LC_BUILD_VERSION, for macOS
    command(0x8000_0028, &|c| c.u64s(&[start, 0])); // LC_MAIN, with a stack of the usual size
                                                    // LC_LOAD_DYLIB: no particular version
    for l in libraries {
        command(0xC, &|c| {
            c.u32s(&[24, 2, 1 << 16, 1 << 16]);
            c.0.extend(l.as_bytes());
            c.0.push(0);
        });
    }
    command(0x1D, &|c| c.u32s(&[signed as u32, signature_bytes])); // LC_CODE_SIGNATURE

    let mut out = Out::default();
    // MH_MAGIC_64, the processor, an executable, the commands and the flags
    let [processor, kind, flags] = plan.processor;
    out.u32s(&[0xFEED_FACF, processor, kind, 2, count, commands.len(), flags, 0]);
    out.0.extend(&commands.0);
    assert!(out.0.len() as u64 + 64 <= start, "the headers have {} bytes", out.0.len());
    out.0.resize(start as usize, 0);
    out.0.extend(code);
    out.0.resize(text as usize, 0);
    // Each pointer says for now which import it is for, and how far the next one is (in units of 4 bytes).
    for i in 0..functions.len() as u64 {
        let next = if i + 1 < functions.len() as u64 { 2 } else { 0 };
        out.u64s(&[1 << 63 | next << 51 | i]);
    }
    out.0.resize(linked as usize, 0);
    out.0.extend(&link.0);
    sign(&mut out, text);
    out.0
}

/// Which functions the program needs, and where their pointers are (`struct
/// dyld_chained_fixups_header` and what belongs to it). `text` is how far behind the start of the file as loaded the
/// segment with the pointers is, the third of `segments`.
fn chained_fixups(imports: &Imports, text: u64, segments: u32) -> Out {
    let functions = &imports.functions;
    let starts = 32;
    let segment = (4 + 4 * segments).next_multiple_of(8); // from `starts`
    let listed = starts + segment + 24;
    let names = listed + 4 * functions.len() as u32;
    let mut out = Out::default();
    // The version; where the starts, the imports and their names are; how many; one word for each
    // import, and the names as they are.
    out.u32s(&[0, starts, listed, names, functions.len() as u32, 1, 0, 0]);
    // Only the third segment has any.
    out.u32s(&[segments, 0, 0, segment]);
    out.0.resize((starts + segment) as usize, 0);
    // Its size, that of a page, DYLD_CHAINED_PTR_64_OFFSET, the segment's place in the file as
    // loaded, no limit for what is no pointer, one page, whose first pointer is at 0.
    out.u32s(&[24]);
    out.u16s(&[PAGE as u16, 6]);
    out.u64s(&[text]);
    out.u32s(&[0]);
    out.u16s(&[1, 0]);
    let mut text = vec![0];
    for (library, f) in functions {
        // Which library it is in, where it has to be, and its name.
        out.u32s(&[(text.len() as u32) << 9 | (*library as u32 + 1)]);
        text.extend(f.as_bytes());
        text.push(0);
    }
    out.0.extend(text);
    out
}

/// What the signature calls the program.
const IDENTITY: &[u8] = b"vow-program\0";
const DIRECTORY: usize = 88;
const HASH: usize = 32;

/// Bytes of the signature of a file whose first `signed` bytes it covers.
fn signature_size(signed: usize) -> usize {
    20 + DIRECTORY + IDENTITY.len() + HASH * signed.div_ceil(SIGNED)
}

/// Appends the signature of everything so far. `text` is the size of the segment with the code.
fn sign(out: &mut Out, text: u64) {
    let signed = out.0.len();
    let size = signature_size(signed) as u32;
    let mut s = Out::default();
    // CSMAGIC_EMBEDDED_SIGNATURE, with one part: the directory of the code.
    s.big(&[0xFADE_0CC0, size, 1, 0, 20]);
    // CSMAGIC_CODEDIRECTORY, version 2.4; ad hoc, signed by the linker
    s.big(&[0xFADE_0C02, size - 20, 0x2_0400, 0x2_0002]);
    let hashes = DIRECTORY + IDENTITY.len();
    // Where the hashes and the name are, no other hashes, one for each page, up to where.
    s.big(&[hashes as u32, DIRECTORY as u32, 0, signed.div_ceil(SIGNED) as u32, signed as u32]);
    // 32 bytes each, of SHA-256, no platform, pages of 2^12 bytes
    s.0.extend([HASH as u8, 2, 0, SIGNED.trailing_zeros() as u8]);
    s.big(&[0, 0, 0, 0, 0, 0]);
    // The segment with the code, which is that of a main program.
    s.big(&[0, 0, 0, text as u32, 0, 1]);
    debug_assert_eq!(s.0.len(), 20 + DIRECTORY);
    s.0.extend(IDENTITY);
    for page in out.0.chunks(SIGNED) {
        s.0.extend(sha256(page));
    }
    debug_assert_eq!(s.len(), size);
    out.0.extend(s.0);
}
