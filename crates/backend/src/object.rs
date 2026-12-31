//! Object files with the code of a library, and archives of one (`library.rs`): ELF for x86-64 and ARM64, and Mach-O for
//! ARM64, as the linker of C takes them.
//!
//! There are three sections: the code, the table of pointers, and the zeros. The linker gets a list of the
//! instructions that refer to the last two, and of the pointers, each of which it fills with the address of a function.

use crate::elfdyn::Machine;
use crate::library::{Code, Data};

/// Little-endian numbers.
fn u16s(out: &mut Vec<u8>, k: &[u16]) {
    k.iter().for_each(|k| out.extend(k.to_le_bytes()));
}

fn u32s(out: &mut Vec<u8>, k: &[u32]) {
    k.iter().for_each(|k| out.extend(k.to_le_bytes()));
}

fn u64s(out: &mut Vec<u8>, k: &[u64]) {
    k.iter().for_each(|k| out.extend(k.to_le_bytes()));
}

fn align(out: &mut Vec<u8>, to: usize) {
    out.resize(out.len().next_multiple_of(to), 0);
}

/// Appends `name` and a zero; where it starts.
fn text(names: &mut Vec<u8>, name: &str) -> u32 {
    let at = names.len() as u32;
    names.extend(name.as_bytes());
    names.push(0);
    at
}

impl Code {
    /// The bytes of the table of pointers.
    fn table(&self) -> u64 {
        8 * self.imports.functions.len() as u64
    }
}

/// A section of a Mach-O file: name, segment, address, size, relocations, alignment as a power of two, flags.
type Part<'a> = (&'a str, &'a str, u64, u64, &'a [u8], u32, u32);

/// A section of an ELF file: name, type, flags, bytes, size, link, info, alignment, size of an entry.
struct Section {
    name: &'static str,
    kind: u32,
    flags: u64,
    bytes: Vec<u8>,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    entry: u64,
}

pub(crate) fn elf(machine: Machine, code: &Code) -> Vec<u8> {
    let arm = machine == Machine::Arm64;
    // The sections by their numbers.
    let (table, zeros, symbol_table, names_table) = (2, 3, 4, 5);
    let mut names = vec![0];
    let mut symbols = Vec::new();
    // { name, kind and binding, section, value, size }
    let mut symbol = |name: u32, info: u8, section: u16, value: u64| {
        u32s(&mut symbols, &[name]);
        symbols.extend([info, 0]);
        u16s(&mut symbols, &[section]);
        u64s(&mut symbols, &[value, 0]);
    };
    symbol(0, 0, 0, 0);
    // The sections themselves: local ones come first.
    for k in 1..=3 {
        symbol(0, 3, k, 0);
    }
    let local = 4;
    let first = local + code.symbols.len() as u64;
    for (name, at) in &code.symbols {
        symbol(text(&mut names, name), 0x12, 1, *at); // a function for everyone
    }
    for (_, name) in &code.imports.functions {
        symbol(text(&mut names, name), 0x10, 0, 0); // from elsewhere
    }

    let mut code_list = Vec::new();
    for r in &code.refs {
        let (section, to) = match r.to {
            Data::Table(at) => (table, at),
            Data::State(at) => (zeros, at),
        };
        if arm {
            // R_AARCH64_ADR_PREL_PG_HI21 and R_AARCH64_ADD_ABS_LO12_NC
            u64s(&mut code_list, &[r.at, section << 32 | 275, to, r.at + 4, section << 32 | 277, to]);
        } else {
            u64s(&mut code_list, &[r.at, section << 32 | 2, to.wrapping_sub(4)]);
            // R_X86_64_PC32
        }
    }
    let mut table_list = Vec::new();
    for k in 0..code.imports.functions.len() as u64 {
        // R_AARCH64_ABS64, R_X86_64_64
        u64s(&mut table_list, &[8 * k, (first + k) << 32 | if arm { 257 } else { 1 }, 0]);
    }

    let (alloc, write, execute, info) = (2, 1, 4, 0x40);
    let section = |name, kind, flags, bytes: Vec<u8>, align| {
        let size = bytes.len() as u64;
        Section { name, kind, flags, bytes, size, link: 0, info: 0, align, entry: 0 }
    };
    let list = |name, bytes, of| Section { link: symbol_table, info: of, entry: 24, ..section(name, 4, info, bytes, 8) };
    let mut sections = vec![
        section("", 0, 0, Vec::new(), 0),
        section(".text", 1, alloc | execute, code.bytes.clone(), code.align),
        // Read-only once the loader has filled it.
        section(".data.rel.ro", 1, alloc | write, vec![0; code.table() as usize], 8),
        Section { size: code.state, ..section(".bss", 8, alloc | write, Vec::new(), 64) },
        Section { link: names_table, info: local as u32, entry: 24, ..section(".symtab", 2, 0, symbols, 8) },
        section(".strtab", 3, 0, names, 1),
        list(".rela.text", code_list, 1),
        list(".rela.data.rel.ro", table_list, table as u32),
        // Without it the stack of the whole program could be executed.
        section(".note.GNU-stack", 1, 0, Vec::new(), 1),
    ];
    let mut section_names = Vec::new();
    let mut starts: Vec<u32> = sections.iter().map(|s| text(&mut section_names, s.name)).collect();
    starts.push(text(&mut section_names, ".shstrtab"));
    sections.push(section(".shstrtab", 3, 0, section_names, 1));

    let mut out = vec![0x7F, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let header = 64;
    let mut body: Vec<u8> = Vec::new();
    let mut heads = Vec::new();
    for (s, name) in sections.iter().zip(starts) {
        align(&mut body, s.align.clamp(1, 64) as usize);
        let place = if s.kind == 0 { 0 } else { header + body.len() as u64 };
        u32s(&mut heads, &[name, s.kind]);
        u64s(&mut heads, &[s.flags, 0, place, s.size]);
        u32s(&mut heads, &[s.link, s.info]);
        u64s(&mut heads, &[s.align, s.entry]);
        body.extend(&s.bytes);
    }
    align(&mut body, 8);
    u16s(&mut out, &[1, machine.number()]); // ET_REL
    u32s(&mut out, &[1]);
    u64s(&mut out, &[0, 0, header + body.len() as u64]);
    u32s(&mut out, &[0]);
    u16s(&mut out, &[header as u16, 0, 0, 64, sections.len() as u16, sections.len() as u16 - 1]);
    out.extend(body);
    out.extend(heads);
    out
}

/// A name in a field of 16 bytes.
fn field(out: &mut Vec<u8>, name: &str) {
    let end = out.len() + 16;
    out.extend(name.as_bytes());
    out.resize(end, 0);
}

pub(crate) fn macho(code: &Code) -> Vec<u8> {
    let (table, zeros) = (code.bytes.len().next_multiple_of(8) as u64, code.table());
    let zeros = (table + zeros).next_multiple_of(64);
    // The names of the data are for the linker alone, so they are not among those of the file.
    let mut names = vec![0];
    let mut symbols = Vec::new();
    // { name, kind, section, what it is, address }
    let mut symbol = |name: &str, kind: u8, section: u8, value: u64| {
        u32s(&mut symbols, &[text(&mut names, name)]);
        symbols.extend([kind, section, 0, 0]);
        u64s(&mut symbols, &[value]);
    };
    let (in_section, external) = (0xE, 1);
    symbol("l_vow_table", in_section, 2, table);
    symbol("l_vow_state", in_section, 3, zeros);
    let first = 2 + code.symbols.len() as u32;
    let mut sorted: Vec<&(String, u64)> = code.symbols.iter().collect();
    sorted.sort();
    sorted.iter().for_each(|(name, at)| symbol(name, in_section | external, 1, *at));
    let functions = &code.imports.functions;
    functions.iter().for_each(|(_, name)| symbol(name, external, 0, 0));
    align(&mut names, 8);

    // { place, symbol | counted from here | 4 or 8 bytes | external | kind }
    let mut code_list = Vec::new();
    for r in &code.refs {
        let (symbol, to) = match r.to {
            Data::Table(at) => (0, at),
            Data::State(at) => (1, at),
        };
        let word = |symbol: u32, counted: bool, external: bool, kind: u32| {
            symbol | u32::from(counted) << 24 | 2 << 25 | u32::from(external) << 27 | kind << 28
        };
        // ARM64_RELOC_PAGE21 and ARM64_RELOC_PAGEOFF12, each behind an ARM64_RELOC_ADDEND.
        for (at, counted, kind) in [(r.at, true, 3), (r.at + 4, false, 4)] {
            if to != 0 {
                u32s(&mut code_list, &[at as u32, word(to as u32, false, false, 10)]);
            }
            u32s(&mut code_list, &[at as u32, word(symbol, counted, true, kind)]);
        }
    }
    let mut table_list = Vec::new();
    for k in 0..functions.len() as u32 {
        u32s(&mut table_list, &[8 * k, (first + k) | 3 << 25 | 1 << 27]); // ARM64_RELOC_UNSIGNED
    }

    let sections: [Part; 3] = [
        ("__text", "__TEXT", 0, code.bytes.len() as u64, &code_list, code.align.trailing_zeros(), 0x8000_0400),
        ("__const", "__DATA", table, code.table(), &table_list, 3, 0),
        ("__bss", "__DATA", zeros, code.state, &[], 6, 1), // zeros
    ];
    let commands = 72 + 80 * sections.len() as u32 + 24 + 24 + 80;
    let start = (32 + commands).next_multiple_of(16);
    let in_file = table + code.table();
    let lists = (start + in_file as u32).next_multiple_of(8);
    let symbols_at = lists + (code_list.len() + table_list.len()) as u32;
    let names_at = symbols_at + symbols.len() as u32;

    let mut out = Vec::new();
    // MH_MAGIC_64, ARM64, all of them, an object, the commands, no flags
    u32s(&mut out, &[0xFEED_FACF, 0x0100_000C, 0, 1, 4, commands, 0, 0]);
    // LC_SEGMENT_64, one for all sections, without a name
    u32s(&mut out, &[0x19, 72 + 80 * sections.len() as u32]);
    field(&mut out, "");
    u64s(&mut out, &[0, zeros + code.state, start.into(), in_file]);
    u32s(&mut out, &[7, 7, sections.len() as u32, 0]);
    let mut list = lists;
    for (name, segment, at, size, relocations, align, flags) in sections {
        field(&mut out, name);
        field(&mut out, segment);
        u64s(&mut out, &[at, size]);
        let zeros = flags == 1;
        let count = relocations.len() as u32 / 8;
        u32s(&mut out, &[if zeros { 0 } else { start + at as u32 }, align]);
        u32s(&mut out, &[if count == 0 { 0 } else { list }, count, flags, 0, 0, 0]);
        list += relocations.len() as u32;
    }
    u32s(&mut out, &[0x32, 24, 1, 11 << 16, 11 << 16, 0]); // LC_BUILD_VERSION: macOS 11
    let count = first + functions.len() as u32;
    u32s(&mut out, &[2, 24, symbols_at, count, names_at, names.len() as u32]); // LC_SYMTAB
    u32s(&mut out, &[0xB, 80, 0, 2, 2, first - 2, first, functions.len() as u32]); // LC_DYSYMTAB
    out.extend([0; 48]);
    out.resize(start as usize, 0);
    out.extend(&code.bytes);
    out.resize(start as usize + table as usize, 0);
    out.resize(start as usize + in_file as usize, 0);
    out.resize(lists as usize, 0);
    out.extend(code_list);
    out.extend(table_list);
    out.extend(symbols);
    out.extend(names);
    out
}

/// An archive with the one file `object`, and the table by which a linker finds in it what is in `symbols`: that of GNU, or for `apple` that of BSD.
pub(crate) fn archive(object: &[u8], symbols: &[(String, u64)], apple: bool) -> Vec<u8> {
    // The name is behind the header where BSD has a long one, which also puts what follows at a multiple of 8.
    let long = |name: &str| (name.len() + 1 + 60 + 8).next_multiple_of(8) - 60 - 8;
    let member = |out: &mut Vec<u8>, name: &str, bytes: &[u8]| {
        let at = out.len();
        let padded = if apple {
            // Counted from the start of the file, which has 8 bytes in front of the first header.
            long(name) + (at + 8).wrapping_neg() % 8
        } else {
            0
        };
        let shown = if apple { format!("#1/{padded}") } else { name.to_string() };
        // name, time, user, group, mode, size
        out.extend(format!("{shown:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", 0, 0, 0, "100644", padded + bytes.len()).as_bytes());
        out.extend(name.as_bytes().iter().take(if apple { name.len() } else { 0 }));
        out.resize(at + 60 + padded, 0);
        out.extend(bytes);
        if !out.len().is_multiple_of(2) {
            out.push(b'\n');
        }
    };
    let mut names = Vec::new();
    let mut sorted: Vec<&str> = symbols.iter().map(|(n, _)| n.as_str()).collect();
    sorted.sort_unstable();
    let starts: Vec<u32> = sorted.iter().map(|n| text(&mut names, n)).collect();
    align(&mut names, 8);
    let table = |object_at: u32| {
        let mut out = Vec::new();
        if apple {
            u32s(&mut out, &[8 * starts.len() as u32]);
            starts.iter().for_each(|s| u32s(&mut out, &[*s, object_at]));
            u32s(&mut out, &[names.len() as u32]);
        } else {
            out.extend((starts.len() as u32).to_be_bytes());
            starts.iter().for_each(|_| out.extend(object_at.to_be_bytes()));
        }
        out.extend(&names);
        out
    };
    let made = |object_at: u32| {
        let mut out = b"!<arch>\n".to_vec();
        member(&mut out, if apple { "__.SYMDEF SORTED" } else { "/" }, &table(object_at));
        let at = out.len() as u32;
        member(&mut out, if apple { "vow.o" } else { "vow.o/" }, object);
        (at, out)
    };
    // The table has the same size wherever the object is.
    made(made(0).0).1
}
