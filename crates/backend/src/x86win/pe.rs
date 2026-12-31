//! The file of a program or of a shared library for Windows (PE32+).
//!
//! ```text
//! .text    the code
//! .rdata   the pointers to the functions of Windows, their names, and what Windows reads about the code: where functions
//!          have their return addresses, and which may be called through a pointer
//! .data    a random number that Windows writes, then the state of `system.rt`, all 0 at the start
//! .reloc   the four addresses in the file, which change with the place where Windows loads it
//! ```
//!
//! Nothing can be written and executed, the place is random in the whole address space, and libraries are looked for only
//! in the directory of the system.

use super::{Step, Unwind};
use crate::cabi::Imports;
use crate::ra::RBP;
use crate::BackendError;
use std::collections::HashMap;

/// Where the program would like to be.
pub(super) const BASE: u64 = 0x1_4000_0000;
/// The code, relative to that as all addresses in the file.
pub(super) const TEXT: u32 = 0x1000;
/// What `Asm::data_refs` has for the state, and for the pointer to what checks pointers.
pub(super) const STATE: u64 = 1 << 32;
pub(super) const CHECK: u64 = u64::MAX;

/// What Windows replaces by a random number before the program starts. A C compiler guards return addresses with it; nothing
/// here reads it, but Windows does not start a program that has a load configuration and no such number (`0xC000007B`).
const COOKIE: u64 = 0x2B99_2DDF_A232;
/// Where the state starts in `.data`, behind that number.
const BEHIND: u32 = 16;

const PAGE: u32 = 0x1000;
const FILE: u32 = 0x200;
const COMMITTED: u64 = 64 << 10;

pub(super) struct Program {
    pub(super) code: Vec<u8>,
    pub(super) refs: Vec<(usize, u64)>,
    pub(super) imports: Imports,
    /// Where in the code the functions start that may be called through a pointer.
    pub(super) targets: Vec<u64>,
    pub(super) unchecked: u64,
    pub(super) unwind: Unwinding,
    /// What Windows calls for an exception that gets to an [`Unwind::guard`].
    pub(super) guard: Option<u64>,
    pub(super) state: u64,
    /// The bytes of the stack of the first thread.
    pub(super) stack: u64,
    /// For a shared library.
    pub(super) library: Option<Dll>,
    /// Whether its libraries may be elsewhere than in the directory of the system.
    pub(super) anywhere: bool,
}

/// Where functions have their return addresses, in the form of each processor, whose code the file then has.
pub(super) enum Unwinding {
    X86_64(Vec<Unwind>),
    /// Where each piece starts and ends, and what `.xdata` says of it.
    Arm64(Vec<(u64, u64, Vec<u8>)>),
}

pub(super) struct Dll {
    /// The name of its file.
    pub(super) name: String,
    /// The functions by their names, and where they are in the code.
    pub(super) exports: Vec<(String, u64)>,
    /// What Windows calls when it loads and unloads the library.
    pub(super) main: u64,
}

fn half(out: &mut Vec<u8>, v: u16) {
    out.extend(v.to_le_bytes());
}

fn word(out: &mut Vec<u8>, v: u32) {
    out.extend(v.to_le_bytes());
}

fn long(out: &mut Vec<u8>, v: u64) {
    out.extend(v.to_le_bytes());
}

fn align(out: &mut Vec<u8>, to: usize) {
    out.resize(out.len().next_multiple_of(to), 0);
}

/// What `.rdata` holds.
struct Data {
    bytes: Vec<u8>,
    /// Where the pointer to each imported function is.
    pointers: Vec<u32>,
    /// Those of the header's directories that are in it, as (number, address, size).
    directories: Vec<(usize, u32, u32)>,
    /// Where it has a real address.
    addresses: Vec<u32>,
    /// The byte where the address of [`COOKIE`] belongs.
    cookie: usize,
}

/// `at` is where it will be, and `text(x)` where byte `x` of the code is. The cookie is at the start of `.data`, whose place
/// follows from the size of this: [`file_of`] writes the address at `Data::cookie`.
fn read_only(p: &Program, at: u32, text: impl Fn(u64) -> u32) -> Data {
    let mut out = Vec::new();
    let here = |out: &Vec<u8>| at + out.len() as u32;
    // The pointer that checks pointers.
    long(&mut out, BASE + u64::from(text(p.unchecked)));

    // The pointers, those of each library together with a 0 behind them.
    let mut pointers = vec![0; p.imports.functions.len()];
    let mut tables = Vec::new();
    let of = |l: usize| p.imports.functions.iter().enumerate().filter(move |(_, f)| f.0 == l);
    let first = here(&out);
    for l in 0..p.imports.libraries.len() {
        tables.push(here(&out));
        for (k, _) in of(l) {
            pointers[k] = here(&out);
            long(&mut out, 0);
        }
        long(&mut out, 0);
    }
    let mut directories = vec![(12, first, here(&out) - first)];

    // The names, first those of functions, each behind a number that says where to look first.
    let names = p.imports.functions.iter().map(|(_, name)| {
        align(&mut out, 2);
        let at = here(&out);
        half(&mut out, 0);
        out.extend(name.as_bytes());
        out.push(0);
        at
    });
    let names: Vec<u32> = names.collect();
    let libraries = p.imports.libraries.iter().map(|name| {
        let at = here(&out);
        out.extend(name.as_bytes());
        out.push(0);
        at
    });
    let libraries: Vec<u32> = libraries.collect();
    align(&mut out, 8);
    // Before the program is loaded the pointers are these.
    let mut lookups = Vec::new();
    for l in 0..libraries.len() {
        lookups.push(here(&out));
        for (k, _) in of(l) {
            let slot = (pointers[k] - at) as usize;
            out[slot..slot + 8].copy_from_slice(&u64::from(names[k]).to_le_bytes());
            long(&mut out, names[k].into());
        }
        long(&mut out, 0);
    }
    let imports = here(&out);
    for l in 0..libraries.len() {
        [lookups[l], 0, 0, libraries[l], tables[l]].iter().for_each(|v| word(&mut out, *v));
    }
    out.extend([0; 20]);
    directories.push((1, imports, here(&out) - imports));

    // The functions that may be called through a pointer.
    let mut targets: Vec<u32> = p.targets.iter().map(|t| text(*t)).collect();
    targets.sort_unstable();
    targets.dedup();
    let table = here(&out);
    targets.iter().for_each(|t| word(&mut out, *t));
    align(&mut out, 8);

    // The load configuration (`IMAGE_LOAD_CONFIG_DIRECTORY64`), of which most is 0.
    let config = here(&out);
    let mut fields = [0u8; 148];
    let mut set = |at: usize, v: &[u8]| fields[at..at + v.len()].copy_from_slice(v);
    set(0, &148u32.to_le_bytes());
    if !p.anywhere {
        set(78, &0x800u16.to_le_bytes()); // LOAD_LIBRARY_SEARCH_SYSTEM32 for the libraries above
    }
    set(112, &(BASE + u64::from(at)).to_le_bytes());
    set(128, &(BASE + u64::from(table)).to_le_bytes());
    set(136, &(targets.len() as u64).to_le_bytes());
    set(144, &0x500u32.to_le_bytes()); // it checks pointers, and has the table
    out.extend(fields);
    directories.push((10, config, 148));

    let (functions, size) = unwinding(&mut out, p, at);
    directories.push((3, functions, size));
    if let Some(l) = &p.library {
        directories.push(exports(&mut out, l, at, &text));
    }
    Data {
        bytes: out,
        pointers,
        directories,
        addresses: vec![at, config + 88, config + 112, config + 128],
        cookie: (config - at) as usize + 88,
    }
}

/// `IMAGE_EXPORT_DIRECTORY` with the functions in the order of their names, in which the loader looks for one.
fn exports(out: &mut Vec<u8>, l: &Dll, at: u32, text: impl Fn(u64) -> u32) -> (usize, u32, u32) {
    align(out, 4);
    let start = at + out.len() as u32;
    let mut sorted: Vec<&(String, u64)> = l.exports.iter().collect();
    sorted.sort();
    let count = sorted.len() as u32;
    let (functions, names) = (start + 40, start + 40 + 4 * count);
    let numbers = names + 4 * count;
    let mut name = numbers + 2 * count;
    [0, 0, 0, name, 1, count, count, functions, names, numbers].iter().for_each(|v| word(out, *v));
    sorted.iter().for_each(|(_, f)| word(out, text(*f)));
    name += l.name.len() as u32 + 1;
    for (n, _) in &sorted {
        word(out, name);
        name += n.len() as u32 + 1;
    }
    (0..count).for_each(|k| half(out, k as u16));
    [&l.name].into_iter().chain(sorted.iter().map(|(n, _)| n)).for_each(|n| out.extend(n.bytes().chain([0])));
    (0, start, name - start)
}

/// For each piece of code where it starts and ends and where `add` has put what its prologue did, in the order of the code, which starts at `text`.
/// `add` gets each text once, and whether its last four bytes say where [`Program::guard`] is.
pub(super) fn pieces(unwind: &[Unwind], guard: Option<u64>, text: u32, mut add: impl FnMut(&[u8], bool) -> u32) -> Vec<(u32, u32, u32)> {
    let mut known: HashMap<Vec<u8>, u32> = HashMap::new();
    let mut pieces: Vec<&Unwind> = unwind.iter().collect();
    pieces.sort_by_key(|u| u.start);
    let one = |u: &Unwind| {
        let guard = if u.guard { guard } else { None };
        let info = unwind_info(&u.steps, guard.map(|g| text + g as u32));
        let info = *known.entry(info).or_insert_with_key(|bytes| add(bytes, guard.is_some()));
        (text + u.start as u32, text + u.end as u32, info)
    };
    pieces.into_iter().map(one).collect()
}

/// The same for either processor. The table for ARM64 has no ends: they are in the texts.
pub(super) fn all_pieces(
    unwind: &Unwinding,
    guard: Option<u64>,
    text: u32,
    mut add: impl FnMut(&[u8], bool) -> u32,
) -> Vec<(u32, Option<u32>, u32)> {
    let all = match unwind {
        Unwinding::X86_64(unwind) => return pieces(unwind, guard, text, add).into_iter().map(|(a, b, info)| (a, Some(b), info)).collect(),
        Unwinding::Arm64(all) => all,
    };
    let mut known: HashMap<Vec<u8>, u32> = HashMap::new();
    let mut all: Vec<_> = all.iter().collect();
    all.sort_by_key(|e| e.0);
    // Bit 20 of the first word: the last one says what is called for an exception.
    let mut one = |(start, _, bytes): &'_ (u64, u64, Vec<u8>)| {
        let info = known.get(bytes).copied().unwrap_or_else(|| {
            let info = add(bytes, bytes[2] >> 4 & 1 == 1);
            known.insert(bytes.clone(), info);
            info
        });
        (text + *start as u32, None, info)
    };
    all.into_iter().map(&mut one).collect()
}

/// What the unwinder reads: for each piece of code what its prologue did, and a sorted table of the pieces.
fn unwinding(out: &mut Vec<u8>, p: &Program, at: u32) -> (u32, u32) {
    let mut table = Vec::new();
    align(out, 4);
    let all = all_pieces(&p.unwind, p.guard, TEXT, |bytes, _| {
        let here = at + out.len() as u32;
        out.extend(bytes);
        here
    });
    for (start, end, info) in all {
        [Some(start), end, Some(info)].iter().flatten().for_each(|v| word(&mut table, *v));
    }
    let start = at + out.len() as u32;
    out.extend(&table);
    (start, table.len() as u32)
}

/// `UNWIND_INFO`: the steps of a prologue, the last one first, and what is called when an exception or a `longjmp` gets there.
fn unwind_info(steps: &[(u8, Step)], guard: Option<u32>) -> Vec<u8> {
    let mut codes: Vec<u8> = Vec::new();
    // What does not fit into 16 bits has a form of its own, with all 32.
    let short = |n: i32, unit: i32| u16::try_from(n / unit).map_or((1, n.to_le_bytes().to_vec()), |n| (0, n.to_le_bytes().to_vec()));
    let mut frame = 0;
    for (at, step) in steps.iter().rev() {
        let (op, more) = match step {
            Step::Push(r) => (r << 4, Vec::new()),
            Step::Frame => {
                frame = RBP;
                (3, Vec::new())
            }
            Step::Lower(bytes) if *bytes <= 128 => (((*bytes / 8 - 1) as u8) << 4 | 2, Vec::new()),
            Step::Lower(bytes) => {
                let (long, n) = short(*bytes, 8);
                (long << 4 | 1, n)
            }
            Step::Float(r, at) => {
                let (long, n) = short(*at, 16);
                (r << 4 | (8 + long), n)
            }
        };
        codes.extend([*at, op]);
        codes.extend(more);
    }
    let count = (codes.len() / 2) as u8;
    let size = steps.iter().map(|s| s.0).max().unwrap_or(0);
    // Version 1; UNW_FLAG_EHANDLER and UNW_FLAG_UHANDLER.
    let mut out = vec![if guard.is_some() { 1 | 3 << 3 } else { 1 }, size, count, frame];
    out.extend(codes);
    align(&mut out, 4);
    guard.iter().for_each(|g| word(&mut out, *g));
    out
}

/// `.reloc`: Windows adds how far the program is from [`BASE`] to each of these.
fn relocations(addresses: &[u32]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut rest = addresses;
    while let Some(page) = rest.first().map(|a| a & !(PAGE - 1)) {
        let n = rest.iter().take_while(|a| **a & !(PAGE - 1) == page).count();
        word(&mut out, page);
        word(&mut out, (8 + 2 * n.next_multiple_of(2)) as u32);
        rest[..n].iter().for_each(|a| half(&mut out, 0xA << 12 | (a & (PAGE - 1)) as u16));
        align(&mut out, 4);
        rest = &rest[n..];
    }
    out
}

/// Has `adrp` at `here` and the `add` behind it give the address `to`.
fn far_address(code: &mut [u8], here: u32, to: u32) {
    let pages = (to >> 12).wrapping_sub(here >> 12);
    for (at, field, value) in [(0, 0x60FF_FFE0, (pages & 3) << 29 | (pages >> 2 & 0x7_FFFF) << 5), (4, 0x003F_FC00, (to & 0xFFF) << 10)] {
        let word = u32::from_le_bytes([code[at], code[at + 1], code[at + 2], code[at + 3]]);
        code[at..at + 4].copy_from_slice(&(word & !field | value).to_le_bytes());
    }
}

struct Section {
    name: &'static [u8; 8],
    at: u32,
    /// In the memory.
    size: u32,
    bytes: Vec<u8>,
    flags: u32,
}

/// The program, or the shared library.
pub(super) fn file_of(p: &Program) -> Result<Vec<u8>, BackendError> {
    let limit = || BackendError::limit("the program exceeds the code size limit");
    let size = |bytes: &[u8]| u32::try_from(bytes.len()).ok().filter(|n| *n < 1 << 30).ok_or_else(limit);
    let mut code = p.code.clone();
    let rdata_at = (TEXT + size(&code)?).next_multiple_of(PAGE);
    let mut rdata = read_only(p, rdata_at, |x| TEXT + x as u32);
    let data_at = (rdata_at + size(&rdata.bytes)?).next_multiple_of(PAGE);
    let state = BEHIND + u32::try_from(p.state).map_err(|_| limit())?;
    rdata.bytes[rdata.cookie..rdata.cookie + 8].copy_from_slice(&(BASE + u64::from(data_at)).to_le_bytes());
    for (at, to) in &p.refs {
        let to = match *to {
            CHECK => rdata_at,
            to if to >= STATE => data_at + BEHIND + (to - STATE) as u32,
            to => rdata.pointers[to as usize / 8],
        };
        let here = TEXT + *at as u32;
        match p.unwind {
            Unwinding::X86_64(_) => code[*at..*at + 4].copy_from_slice(&(to.wrapping_sub(here + 4)).to_le_bytes()),
            Unwinding::Arm64(_) => far_address(&mut code[*at..*at + 8], here, to),
        }
    }
    let reloc_at = (data_at + state).next_multiple_of(PAGE);
    let relocs = relocations(&rdata.addresses);
    let mut directories = [(0, 0); 16];
    rdata.directories.iter().for_each(|(k, at, size)| directories[*k] = (*at, *size));
    directories[5] = (reloc_at, relocs.len() as u32);
    let whole = |name, at, bytes: Vec<u8>, flags| Section { name, at, size: bytes.len() as u32, bytes, flags };
    let sections = [
        whole(b".text\0\0\0", TEXT, code, 0x6000_0020),           // code: read, execute
        whole(b".rdata\0\0", rdata_at, rdata.bytes, 0x4000_0040), // data: read
        Section { name: b".data\0\0\0", at: data_at, size: state, bytes: COOKIE.to_le_bytes().to_vec(), flags: 0xC000_0040 }, // data: read, write
        whole(b".reloc\0\0", reloc_at, relocs, 0x4200_0040), // data: read, and not needed later
    ];
    let machine = if matches!(p.unwind, Unwinding::Arm64(_)) { 0xAA64 } else { 0x8664 };
    Ok(file(machine, &sections, &directories, p.stack, p.library.as_ref().map(|l| TEXT + l.main as u32)))
}

/// `library`: this is one, and what Windows calls when it loads it.
fn file(machine: u16, sections: &[Section], directories: &[(u32, u32); 16], stack: u64, library: Option<u32>) -> Vec<u8> {
    let on_disk = |s: &Section| (s.bytes.len() as u32).next_multiple_of(FILE);
    let last = sections.last().expect("there are four");
    let mut out = b"MZ".to_vec();
    out.resize(60, 0);
    word(&mut out, 64); // where the real header is
    out.extend(b"PE\0\0");
    half(&mut out, machine);
    half(&mut out, sections.len() as u16);
    [0, 0, 0].iter().for_each(|v| word(&mut out, *v)); // no date, so that the same program is the same file; no symbols
    half(&mut out, 240);
    half(&mut out, if library.is_some() { 0x2022 } else { 0x22 }); // an executable or a library, which may be above 2 GiB

    half(&mut out, 0x20B);
    half(&mut out, 0);
    let initialised = sections[1..].iter().map(on_disk).sum();
    for v in [on_disk(&sections[0]), initialised, 0, library.unwrap_or(TEXT), TEXT] {
        word(&mut out, v); // the last but one: where the program starts
    }
    long(&mut out, BASE);
    word(&mut out, PAGE);
    word(&mut out, FILE);
    // Windows 10 is the first that has all of what `system.rt` calls.
    [10, 0, 0, 0, 10, 0].iter().for_each(|v| half(&mut out, *v));
    word(&mut out, 0);
    word(&mut out, (last.at + last.size).next_multiple_of(PAGE));
    word(&mut out, FILE); // the headers
    word(&mut out, 0);
    half(&mut out, 3); // a program for a terminal
                       // Anywhere in 64 bits, data is no code, pointers to functions are checked, and it knows of several sessions.
    half(&mut out, 0x20 | 0x40 | 0x100 | 0x4000 | 0x8000);
    [stack, COMMITTED, 1 << 20, 4096].iter().for_each(|v| long(&mut out, *v));
    word(&mut out, 0);
    word(&mut out, 16);
    for (at, size) in directories {
        word(&mut out, *at);
        word(&mut out, *size);
    }
    let mut offset = FILE;
    for s in sections {
        out.extend(s.name);
        let size = on_disk(s);
        [s.size, s.at, size, if size == 0 { 0 } else { offset }, 0, 0, 0, s.flags].iter().for_each(|v| word(&mut out, *v));
        offset += size;
    }
    for s in sections {
        align(&mut out, FILE as usize);
        out.extend(&s.bytes);
    }
    align(&mut out, FILE as usize);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What does not fit into 16 bits is written with 32, and the steps are in the order in which they are undone.
    #[test]
    fn the_steps_of_a_large_frame() {
        let small = unwind_info(&[(1, Step::Push(RBP)), (0, Step::Lower(4096)), (0, Step::Float(6, 32))], None);
        assert_eq!(small, [1, 1, 5, 0, 0, 0x68, 2, 0, 0, 0x01, 0, 2, 1, 0x50, 0, 0]);
        let large = unwind_info(&[(0, Step::Lower(0x90000)), (0, Step::Float(15, 0x110010))], None);
        assert_eq!(large, [1, 0, 6, 0, 0, 0xF9, 0x10, 0, 0x11, 0, 0, 0x11, 0, 0, 9, 0]);
    }
}
