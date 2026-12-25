//! Executables for Linux that use shared libraries. The system starts the loader of the C library
//! (`ld.so`), which loads the libraries, writes the address of each function to its pointer, and then
//! jumps to the program. Every pointer is there before the first instruction runs, or the loader
//! says which library or function is missing and the program does not start; nobody can write to the pointers
//! afterwards.
//!
//! ```text
//! code        the headers, the code and the tables that the loader reads
//! pointers    one for each function, and `.dynamic`, which says where the tables are
//! state       zeros behind them, which are not in the file
//! ```
//!
//! The symbols have no versions: the loader takes the first version that a library has of each, as it does for
//! every program without them. The programs are for the C library of GNU, whose loader has these names.
//!
//! A shared library has the same parts, but no loader of its own, no address, and a table by which others find its functions.

use crate::a64rt::round_up;
use crate::cabi::Imports;
use crate::library::Library;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Machine {
    X86_64,
    Arm64,
}

impl Machine {
    pub(crate) fn number(self) -> u16 {
        if self == Machine::X86_64 {
            62
        } else {
            183
        }
    }

    /// "Write the address of the symbol here": `R_X86_64_GLOB_DAT`, `R_AARCH64_GLOB_DAT`.
    fn relocation(self) -> u64 {
        if self == Machine::X86_64 {
            6
        } else {
            1025
        }
    }

    fn loader(self) -> &'static str {
        if self == Machine::X86_64 {
            "/lib64/ld-linux-x86-64.so.2"
        } else {
            "/lib/ld-linux-aarch64.so.1"
        }
    }

    /// The largest page of a kernel for it.
    fn page(self) -> u64 {
        if self == Machine::X86_64 {
            1 << 12
        } else {
            1 << 16
        }
    }
}

const HEADER: u64 = 64;
const SEGMENT: u64 = 56;
const SYMBOL: u64 = 24;
const RELOCATION: u64 = 24;

/// Zeros in memory: the address and the bytes.
pub(crate) type Zeros = (u64, u64);

/// Where the parts of an executable are.
pub(crate) struct Place<'a> {
    pub(crate) machine: Machine,
    /// The address of the first byte of the file.
    pub(crate) base: u64,
    /// The address of the pointers: a multiple of the largest page.
    pub(crate) pointers: u64,
    /// The room for the pointers and `.dynamic`, which nobody writes to once the program runs.
    pub(crate) room: u64,
    /// The bytes of zeros behind that.
    pub(crate) state: u64,
    /// Other zeros.
    pub(crate) zeros: &'a [Zeros],
}

/// Bytes of headers with `zeros` segments of zeros: the code starts behind them.
pub(crate) fn code_start(zeros: usize) -> u64 {
    round_up(HEADER + SEGMENT * (6 + zeros as u64), 16)
}

/// What a shared library is called, and its functions with their addresses.
type Offers<'a> = Option<(&'a str, &'a [(String, u64)])>;

/// The tables for the loader, which are behind the code: the bytes, and where each is in them.
struct Tables {
    bytes: Vec<u8>,
    symbols: u64,
    hash: u64,
    names: u64,
    names_size: u64,
    relocations: u64,
    relocations_size: u64,
    /// The places of the names of the libraries among the names, and of that of this one.
    libraries: Vec<u64>,
    own: Option<u64>,
}

/// The bytes of [`Tables`].
pub(crate) fn tables_size(machine: Machine, imports: &Imports) -> u64 {
    tables(machine, imports, 0, None).bytes.len() as u64
}

/// The same for a shared library.
pub(crate) fn library_tables(machine: Machine, imports: &Imports, library: &Library) -> u64 {
    let symbols: Vec<(String, u64)> = library.symbols.iter().map(|s| (s.clone(), 0)).collect();
    tables(machine, imports, 0, Some((&library.name, &symbols))).bytes.len() as u64
}

/// The hash of a name in the table of a file.
fn hash(name: &str) -> u32 {
    name.bytes().fold(0, |h: u32, b| {
        let h = (h << 4).wrapping_add(b.into());
        let high = h & 0xF000_0000;
        (h ^ high >> 24) & !high
    })
}

/// The bytes of `.dynamic`.
pub(crate) fn dynamic_size(imports: &Imports) -> u64 {
    16 * (14 + imports.libraries.len() as u64)
}

fn tables(machine: Machine, imports: &Imports, pointers: u64, offers: Offers) -> Tables {
    let mut names = vec![0];
    let mut name = |s: &str| {
        let at = names.len() as u64;
        names.extend(s.as_bytes());
        names.push(0);
        at
    };
    let libraries = imports.libraries.iter().map(|l| name(l)).collect();
    let own = offers.map(|(n, _)| name(n));
    let functions: Vec<u64> = imports.functions.iter().map(|(_, f)| name(f)).collect();
    let mut out: Vec<u8> = Vec::new();
    if offers.is_none() {
        out.extend(machine.loader().as_bytes());
        out.push(0);
    }
    let longs = |out: &mut Vec<u8>, k: &[u64]| k.iter().for_each(|k| out.extend(k.to_le_bytes()));
    out.resize(out.len().next_multiple_of(8), 0);
    let symbols = out.len() as u64;
    longs(&mut out, &[0; 3]);
    // Of any kind, global, from elsewhere.
    functions.iter().for_each(|f| longs(&mut out, &[f | 1 << 36, 0, 0]));
    let offered = offers.map_or(&[][..], |(_, s)| s);
    for (symbol, address) in offered {
        // A function, global, in the first section.
        longs(&mut out, &[name(symbol) | 0x12 << 32 | 1 << 48, *address, 0]);
    }
    // One list of the functions that others find here for each bucket: the first one, and behind each the next one.
    let hash_at = out.len() as u64;
    let count = 1 + functions.len() + offered.len();
    let mut first = vec![0; offered.len().max(1)];
    let mut next = vec![0; count];
    for (k, (symbol, _)) in offered.iter().enumerate() {
        let (k, bucket) = (1 + functions.len() + k, hash(symbol) as usize % first.len());
        next[k] = std::mem::replace(&mut first[bucket], k as u32);
    }
    for word in [&[first.len() as u32, count as u32][..], &first, &next].concat() {
        out.extend(word.to_le_bytes());
    }
    out.resize(out.len().next_multiple_of(8), 0);
    let relocations = out.len() as u64;
    for k in 0..functions.len() as u64 {
        longs(&mut out, &[pointers + 8 * k, (k + 1) << 32 | machine.relocation(), 0]);
    }
    let start = out.len() as u64;
    out.extend(&names);
    Tables {
        bytes: out,
        symbols,
        hash: hash_at,
        names: start,
        names_size: names.len() as u64,
        relocations,
        relocations_size: start - relocations,
        libraries,
        own,
    }
}

/// The executable of `code`, whose first instruction is where it starts, at `code_start` from the base.
pub(crate) fn executable(code: &[u8], imports: &Imports, place: &Place) -> Vec<u8> {
    file(code, imports, place, None)
}

/// A shared library called `name` with these functions. Its base is 0: the loader puts it anywhere.
pub(crate) fn library(code: &[u8], imports: &Imports, place: &Place, name: &str, symbols: &[(String, u64)]) -> Vec<u8> {
    file(code, imports, place, Some((name, symbols)))
}

fn file(code: &[u8], imports: &Imports, place: &Place, offers: Offers) -> Vec<u8> {
    let Place { machine, base, pointers, room, state, zeros } = *place;
    let start = code_start(zeros.len());
    let read = round_up(start + code.len() as u64, 8);
    let t = tables(machine, imports, pointers, offers);
    let size = read + t.bytes.len() as u64;
    let page = machine.page();
    let at = base + read;
    let functions = imports.functions.len() as u64;

    let dynamic_at = 8 * functions;
    let mut entries: Vec<[u64; 2]> = t.libraries.iter().map(|l| [1, *l]).collect(); // DT_NEEDED
    entries.extend(t.own.map(|n| [14, n])); // DT_SONAME
    entries.extend([
        [4, at + t.hash],
        [5, at + t.names],
        [6, at + t.symbols],
        [10, t.names_size],
        [11, SYMBOL],
        [7, at + t.relocations],
        [8, t.relocations_size],
        [9, RELOCATION],
        // Everything is looked up at the start.
        [30, 8],
        // A library stays when it is closed: its memory does, too.
        [0x6FFF_FFFB, if offers.is_some() { 9 } else { 1 }],
        // For debuggers: the loader writes here.
        [21, 0],
        [0, 0],
    ]);
    let dynamic_bytes = 16 * entries.len() as u64;
    let filled = dynamic_at + 16 * entries.len() as u64;
    assert!(filled <= room, "the pointers have {room} bytes and need {filled}");
    // The place in the file: as far into a page as in memory.
    let data = round_up(size, page) + pointers % page;

    let mut out: Vec<u8> = Vec::with_capacity((data + filled) as usize);
    out.extend([0x7F, b'E', b'L', b'F', 2, 1, 1, 0]); // 64 bits, little-endian, version 1, System V
    out.extend([0; 8]);
    let half = |out: &mut Vec<u8>, k: &[u16]| k.iter().for_each(|k| out.extend(k.to_le_bytes()));
    let word = |out: &mut Vec<u8>, k: &[u32]| k.iter().for_each(|k| out.extend(k.to_le_bytes()));
    let long = |out: &mut Vec<u8>, k: &[u64]| k.iter().for_each(|k| out.extend(k.to_le_bytes()));
    let (read_only, read_write, read_execute) = (4, 6, 5);
    // (type, flags, place in the file, address, bytes in the file, bytes, alignment)
    let loader = machine.loader().len() as u64 + 1;
    let dynamic = pointers + dynamic_at;
    // PT_INTERP, but not in a library.
    let interpreter = offers.is_none().then_some((3, read_only, read, at, loader, loader, 1));
    let mut segments = vec![
        (1, read_execute, 0, base, size, size, page),                // PT_LOAD
        (1, read_write, data, pointers, filled, room + state, page), // PT_LOAD
        (2, read_write, data + dynamic_at, dynamic, filled - dynamic_at, filled - dynamic_at, 8), // PT_DYNAMIC
        (0x6474_E551, read_write, 0, 0, 0, 0, 16),                   // PT_GNU_STACK
        (0x6474_E552, read_only, data, pointers, filled, room, 1),   // PT_GNU_RELRO
    ];
    segments.splice(0..0, interpreter);
    segments.extend(zeros.iter().map(|(at, bytes)| (1, read_write, 0, *at, 0, *bytes, page)));
    // The sections of a library are at the end of the file: the linker of C reads them.
    let sections = if offers.is_some() { round_up(data + filled, 8) } else { 0 };
    let count: [u16; 2] = if offers.is_some() { [10, 9] } else { [0, 0] };
    half(&mut out, &[if offers.is_some() { 3 } else { 2 }, machine.number()]); // ET_DYN, ET_EXEC
    word(&mut out, &[1]);
    long(&mut out, &[if offers.is_some() { 0 } else { base + start }, HEADER, sections]); // entry, segments, sections
    word(&mut out, &[0]);
    half(&mut out, &[HEADER as u16, SEGMENT as u16, segments.len() as u16, 64, count[0], count[1]]);
    for (kind, flags, offset, address, in_file, bytes, align) in segments {
        word(&mut out, &[kind, flags]);
        long(&mut out, &[offset, address, address, in_file, bytes, align]);
    }
    out.resize(start as usize, 0);
    out.extend(code);
    out.resize(read as usize, 0);
    out.extend(&t.bytes);
    out.resize((data + dynamic_at) as usize, 0);
    entries.iter().for_each(|e| long(&mut out, e));
    if offers.is_none() {
        return out;
    }
    let names = b"\0.text\0.dynsym\0.dynstr\0.hash\0.dynamic\0.shstrtab\0.rela.dyn\0.data.rel.ro\0.bss\0";
    let named = |name: &[u8]| names.windows(name.len()).position(|w| w == name).expect("it is one of them") as u32;
    out.resize(sections as usize, 0);
    let names_at = sections + 10 * 64;
    // `strip` writes the segments anew from the sections, so these name every byte that the loader maps.
    // (name, type, flags, address, place in the file, bytes, the names it uses, number of local symbols, alignment, bytes of an entry)
    for (name, kind, flags, address, offset, bytes, link, info, align, entry) in [
        (&b"\0"[..], 0, 0, 0, 0, 0, 0, 0, 0, 0),
        (b".text\0", 1, 6, base + start, start, code.len() as u64, 0, 0, 16, 0),
        (b".dynsym\0", 11, 2, at + t.symbols, read + t.symbols, t.hash - t.symbols, 3, 1, 8, SYMBOL),
        (b".dynstr\0", 3, 2, at + t.names, read + t.names, t.names_size, 0, 0, 1, 0),
        (b".hash\0", 5, 2, at + t.hash, read + t.hash, t.relocations - t.hash, 2, 0, 8, 4),
        (b".rela.dyn\0", 4, 2, at + t.relocations, read + t.relocations, t.relocations_size, 2, 0, 8, RELOCATION),
        (b".data.rel.ro\0", 1, 3, pointers, data, dynamic_at, 0, 0, 8, 0),
        (b".dynamic\0", 6, 3, dynamic, data + dynamic_at, dynamic_bytes, 3, 0, 8, 16),
        (b".bss\0", 8, 3, pointers + filled, data + filled, room + state - filled, 0, 0, 8, 0),
        (b".shstrtab\0", 3, 0, 0, names_at, names.len() as u64, 0, 0, 1, 0),
    ] {
        word(&mut out, &[named(name), kind]);
        long(&mut out, &[flags, address, offset, bytes]);
        word(&mut out, &[link, info]);
        long(&mut out, &[align, entry]);
    }
    out.extend(names);
    out
}
