//! Where the functions of an executable lie, for `vow profile`, `perf` and `gdb`.
//!
//! The emitters say it while they work ([`function`]); it costs nothing when nobody asked ([`emit`]). [`with_sections`] puts it at the
//! end of an ELF file, behind what the system loads, so the program itself is the same with and without.

use std::cell::RefCell;
use std::collections::HashSet;

use vow_ir::Program;

use crate::{on_big_stack, opt, BackendError, Options, Target};

/// A function in an executable. One with a second body for newer processors is there twice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Symbol {
    /// As in the IR: that of the declaration, or longer for what was made of it.
    pub name: String,
    pub address: u64,
    pub size: u64,
    /// On x86-64, how many bytes the function puts on the stack above its return address. For optimised code; other code has
    /// the chain of `rbp`.
    pub frame: u64,
}

/// Where something is declared.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub file: String,
    pub line: u32,
}

/// A function and its place in the code.
struct Written {
    name: String,
    start: usize,
    end: usize,
    frame: u64,
}

thread_local! {
    static WRITTEN: RefCell<Option<Vec<Written>>> = const { RefCell::new(None) };
    /// See [`apart`].
    static APART: RefCell<HashSet<String>> = RefCell::default();
}

/// To be called when an emitter starts: what another one wrote before it gave up does not count.
pub(crate) fn restart() {
    WRITTEN.with_borrow_mut(|w| w.iter_mut().for_each(Vec::clear));
}

/// The code of function `index` of `program` lies between these bytes of the code. The optimiser numbers the functions anew, so it
/// has to be the program that the emitter was given.
pub(crate) fn function(program: &Program, index: usize, start: usize, end: usize, frame: u64) {
    WRITTEN.with_borrow_mut(|w| {
        if let Some(w) = w {
            // The one behind the last makes the calls of `par let`, and is no function of the program.
            let name = program.funcs.get(index).map_or("rt.run".into(), |f| f.name.clone());
            w.push(Written { name, start, end, frame });
        }
    });
}

/// Which functions of `program` are to stay functions, and not to become parts of those that call them.
pub(crate) fn apart(program: &Program) -> Vec<bool> {
    APART.with_borrow(|a| {
        program.funcs.iter().map(|f| vow_ir::makes_room(&f.name) || f.name == vow_ir::IO_WAIT || a.contains(&f.name)).collect()
    })
}

/// The declaration that function `name` was made of: itself, `f` for the instance `f(I64)`, `f` for its loop `f.loop1`.
pub fn declaration<'a>(name: &'a str, known: impl Fn(&str) -> bool) -> Option<&'a str> {
    let up = |n: &&'a str| n.rsplit_once('.').map(|(n, _)| n);
    let general = name.split_once('(').map_or(name, |(n, _)| n);
    std::iter::successors(Some(name), up).chain(std::iter::successors(Some(general), up)).find(|n| known(n))
}

/// [`crate::emit_native`] for Linux, with the functions of the executable in the order of their addresses. Of the declarations in `own`
/// those that call others of them, or have a loop, stay functions of their own when the program is optimised, so that it can be seen
/// what they do; without any it is the same executable.
pub fn emit(program: &Program, options: &Options, target: Target, own: &HashSet<String>) -> Result<(Vec<u8>, Vec<Symbol>), BackendError> {
    if !matches!(target, Target::X86_64Linux | Target::Arm64Linux) {
        return Err(BackendError::unsupported("symbols are only for executables for Linux"));
    }
    let known = |n: &str| own.contains(n);
    let stays = |f: &&vow_ir::Func| {
        // A loop is a function of its own only until it has become a part of the one that it stands in.
        let whole = declaration(&f.name, known)
            .is_some_and(|n| f.name.len() == n.len() || f.name[n.len()..].starts_with('(') && f.name.ends_with(')'));
        let mut calls = Vec::new();
        opt::callees(&f.body, &mut calls);
        whole && calls.iter().any(|c| declaration(&program.funcs[*c as usize].name, known).is_some())
    };
    let stay = program.funcs.iter().filter(stays).map(|f| f.name.clone()).collect();
    on_big_stack(|| {
        WRITTEN.set(Some(Vec::new()));
        APART.set(stay);
        let bytes = crate::emit_native(program, options, target);
        APART.take();
        let written = WRITTEN.take().unwrap_or_default();
        let bytes = bytes?;
        // The code begins at the entry point.
        let code = word(&bytes, 24);
        let mut all: Vec<Symbol> = written
            .into_iter()
            .map(|w| Symbol { name: w.name, address: code + w.start as u64, size: (w.end - w.start) as u64, frame: w.frame })
            .collect();
        all.sort_by_key(|s| s.address);
        Ok((bytes, all))
    })
}

fn word(bytes: &[u8], at: usize) -> u64 {
    bytes[at..].first_chunk().map_or(0, |b| u64::from_le_bytes(*b))
}

/// The address of the first byte of an executable from here, and how many of its bytes are there, up to the end of the code: the segment
/// with the entry point. In a program that calls C others stand before it, and the tables of the loader are in it, too.
pub fn loaded(elf: &[u8]) -> (u64, u64) {
    let segments = (0..usize::from(elf[56])).map(|k| word(elf, 32) as usize + 56 * k);
    let mut all = segments.filter(|s| elf[*s] == 1).map(|s| (word(elf, s + 16), word(elf, s + 32)));
    all.find(|(from, size)| (*from..from + size).contains(&word(elf, 24))).expect("the entry point is in the file")
}

/// Numbers in the encoding of DWARF: seven bits in each byte.
fn uleb(out: &mut Vec<u8>, mut n: u64) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

fn sleb(out: &mut Vec<u8>, mut n: i64) {
    while !(-64..64).contains(&n) {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8 & 127);
}

fn text(out: &mut Vec<u8>, s: &str) {
    out.extend(s.bytes().filter(|b| *b != 0));
    out.push(0);
}

/// A unit of DWARF: its length and then `rest`.
fn unit(rest: &[u8]) -> Vec<u8> {
    let mut out = (rest.len() as u32).to_le_bytes().to_vec();
    out.extend(rest);
    out
}

/// The program for the table of lines (DWARF 4, section 6.2): the first instruction of each function belongs to the line of its declaration,
/// and so do those after it.
fn lines(symbols: &[Symbol], places: &[Option<Place>], files: &[&str]) -> Vec<u8> {
    let mut header = Vec::new();
    // The shortest instruction, operations in one, `is_stmt`, and special opcodes, of which none are used.
    header.extend([1, 1, 1, 0xFB, 14, 13]);
    header.extend([0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]);
    header.push(0);
    for f in files {
        text(&mut header, f);
        header.extend([0, 0, 0]);
    }
    header.push(0);
    let mut body = Vec::new();
    for (s, p) in symbols.iter().zip(places) {
        let Some(p) = p else { continue };
        let file = files.iter().position(|f| *f == p.file).map_or(1, |i| i as u64 + 1);
        body.extend([0, 9, 2]); // DW_LNE_set_address
        body.extend(s.address.to_le_bytes());
        body.push(4); // DW_LNS_set_file
        uleb(&mut body, file);
        body.push(3); // DW_LNS_advance_line, from 1
        sleb(&mut body, i64::from(p.line) - 1);
        body.push(1); // DW_LNS_copy
        body.push(2); // DW_LNS_advance_pc
        uleb(&mut body, s.size);
        body.extend([0, 1, 1]); // DW_LNE_end_sequence
    }
    let mut rest = vec![4, 0];
    rest.extend((header.len() as u32).to_le_bytes());
    rest.extend(header);
    rest.extend(body);
    unit(&rest)
}

/// What describes the program (DWARF 4, section 7.5): one unit, and in it each function with its place. The first value is what the
/// entries consist of.
fn info(symbols: &[Symbol], places: &[Option<Place>], files: &[&str]) -> [Vec<u8>; 2] {
    let mut kinds = Vec::new();
    // 1: DW_TAG_compile_unit, with children: producer, name, stmt_list, low_pc, high_pc.
    kinds.extend([1, 0x11, 1, 0x25, 0x08, 0x03, 0x08, 0x10, 0x17, 0x11, 0x01, 0x12, 0x07, 0, 0]);
    // 2: DW_TAG_subprogram: name, decl_file, decl_line, low_pc, high_pc.
    kinds.extend([2, 0x2E, 0, 0x03, 0x08, 0x3A, 0x0F, 0x3B, 0x0F, 0x11, 0x01, 0x12, 0x07, 0, 0]);
    kinds.push(0);
    let mut rest = vec![4, 0];
    rest.extend(0u32.to_le_bytes()); // where `kinds` begins
    rest.push(8);
    rest.push(1);
    text(&mut rest, "vow");
    text(&mut rest, files.first().unwrap_or(&""));
    rest.extend(0u32.to_le_bytes()); // where the lines begin
    let low = symbols.first().map_or(0, |s| s.address);
    let high = symbols.last().map_or(0, |s| s.address + s.size);
    rest.extend(low.to_le_bytes());
    rest.extend((high - low).to_le_bytes());
    for (s, p) in symbols.iter().zip(places) {
        let Some(p) = p else { continue };
        rest.push(2);
        text(&mut rest, &s.name);
        uleb(&mut rest, files.iter().position(|f| *f == p.file).map_or(1, |i| i as u64 + 1));
        uleb(&mut rest, u64::from(p.line));
        rest.extend(s.address.to_le_bytes());
        rest.extend(s.size.to_le_bytes());
    }
    rest.push(0);
    [kinds, unit(&rest)]
}

/// The ELF file `elf` with a table of its functions and, for those with a place, the line of the declaration.
pub fn with_sections(elf: &[u8], symbols: &[Symbol], places: &[Option<Place>]) -> Vec<u8> {
    let mut files: Vec<&str> = Vec::new();
    for p in places.iter().flatten() {
        if !files.contains(&p.file.as_str()) {
            files.push(&p.file);
        }
    }
    let code = word(elf, 24);
    let (base, size) = loaded(elf);
    let (mut names, mut table) = (vec![0u8], vec![0u8; 24]);
    for s in symbols {
        table.extend((names.len() as u32).to_le_bytes());
        table.extend([2, 0, 1, 0]); // STT_FUNC, local, in section 1
        table.extend(s.address.to_le_bytes());
        table.extend(s.size.to_le_bytes());
        text(&mut names, &s.name);
    }
    let [kinds, described] = info(symbols, places, &files);
    let table_of_lines = lines(symbols, places, &files);
    let locals = symbols.len() as u32 + 1;
    let mut out = elf.to_vec();
    // (name, type, flags, address, offset, size, link, info, alignment, size of an entry)
    type Section = (&'static str, u32, u64, u64, u64, u64, u32, u32, u64, u64);
    let mut sections: Vec<Section> =
        vec![("", 0, 0, 0, 0, 0, 0, 0, 0, 0), (".text", 1, 6, code, code - base, size - (code - base), 0, 0, 16, 0)];
    let mut put = |name, kind, bytes: &[u8], link, info, align: u64, entry| {
        out.resize(out.len().next_multiple_of(align as usize), 0);
        sections.push((name, kind, 0, 0, out.len() as u64, bytes.len() as u64, link, info, align, entry));
        out.extend(bytes);
    };
    put(".symtab", 2, &table, 3, locals, 8, 24);
    put(".strtab", 3, &names, 0, 0, 1, 0);
    put(".debug_abbrev", 1, &kinds, 0, 0, 1, 0);
    put(".debug_info", 1, &described, 0, 0, 1, 0);
    put(".debug_line", 1, &table_of_lines, 0, 0, 1, 0);
    let all = [".text", ".symtab", ".strtab", ".debug_abbrev", ".debug_info", ".debug_line", ".shstrtab"];
    let mut own = vec![0u8];
    let at: Vec<u32> = std::iter::once(0)
        .chain(all.iter().map(|n| {
            let at = own.len() as u32;
            text(&mut own, n);
            at
        }))
        .collect();
    put(".shstrtab", 3, &own, 0, 0, 1, 0);
    out.resize(out.len().next_multiple_of(8), 0);
    let headers = out.len() as u64;
    for ((_, kind, flags, address, offset, size, link, info, align, entry), name) in sections.iter().zip(&at) {
        out.extend(name.to_le_bytes());
        out.extend(kind.to_le_bytes());
        [flags, address, offset, size].iter().for_each(|w| out.extend(w.to_le_bytes()));
        out.extend(link.to_le_bytes());
        out.extend(info.to_le_bytes());
        [align, entry].iter().for_each(|w| out.extend(w.to_le_bytes()));
    }
    out[40..48].copy_from_slice(&headers.to_le_bytes());
    out[60..62].copy_from_slice(&(sections.len() as u16).to_le_bytes());
    out[62..64].copy_from_slice(&(sections.len() as u16 - 1).to_le_bytes());
    out
}
