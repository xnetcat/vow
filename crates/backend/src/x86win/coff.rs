//! Object files, static libraries and import libraries for the linkers of Windows (COFF).

use super::{foreign, pe};
use crate::cabi::Imports;
use crate::BackendError;

/// What depends on the processor: its number, and how a field gets the address of a symbol.
#[derive(Clone, Copy)]
struct Machine {
    number: u16,
    /// 64 bits of it.
    address: u16,
    /// 32 bits from the start of the file.
    in_file: u16,
    /// What instructions have: how far it is from the end of the field, or on ARM64 the pages in between for `adrp`, and for the `add`
    /// behind it the place in the page.
    code: &'static [u16],
}

const X86_64: Machine = Machine { number: 0x8664, address: 1, in_file: 3, code: &[4] };
const ARM64: Machine = Machine { number: 0xAA64, address: 14, in_file: 2, code: &[4, 6] };

fn machine(arm64: bool) -> Machine {
    if arm64 {
        ARM64
    } else {
        X86_64
    }
}

const CODE: u32 = 0x6000_0020;
const CONSTANT: u32 = 0x4000_0040;
const DATA: u32 = 0xC000_0040;
const ZEROS: u32 = 0xC000_0080;
/// Of a section with more fields than its header can count: the number is in front of them, as one more field.
const MANY: u32 = 0x0100_0000;
/// For the linker alone.
const NOTE: u32 = 0xA00;

/// The kinds of symbols.
const EXTERNAL: u8 = 2;
const STATIC: u8 = 3;
const SECTION: u8 = 104;

fn half(out: &mut Vec<u8>, v: u16) {
    out.extend(v.to_le_bytes());
}

fn word(out: &mut Vec<u8>, v: u32) {
    out.extend(v.to_le_bytes());
}

struct Section {
    name: &'static str,
    /// With the alignment, a power of 2.
    flags: u32,
    bytes: Vec<u8>,
    /// Of zeros, which are not in the file.
    size: u32,
    /// (where, the number of a symbol, how)
    fields: Vec<(u32, u32, u16)>,
}

impl Section {
    fn new(name: &'static str, flags: u32, align: u32, bytes: Vec<u8>) -> Section {
        Section { name, flags: flags | (align.trailing_zeros() + 1) << 20, bytes, size: 0, fields: Vec::new() }
    }
}

struct Object {
    machine: Machine,
    sections: Vec<Section>,
    symbols: Vec<u8>,
    count: u32,
    names: Vec<u8>,
}

impl Object {
    fn new(machine: Machine) -> Object {
        Object { machine, sections: Vec::new(), symbols: Vec::new(), count: 0, names: Vec::new() }
    }

    /// `name` in 8 bytes, or where it is among the long ones.
    fn name(&mut self, name: &str, slash: bool) -> [u8; 8] {
        let mut out = [0; 8];
        if name.len() <= 8 {
            out[..name.len()].copy_from_slice(name.as_bytes());
            return out;
        }
        let at = self.names.len() as u32 + 4;
        self.names.extend(name.as_bytes());
        self.names.push(0);
        if slash {
            let text = format!("/{at}");
            out[..text.len()].copy_from_slice(text.as_bytes());
        } else {
            out[4..].copy_from_slice(&at.to_le_bytes());
        }
        out
    }

    /// A symbol in the section with this number, which counts from 1; 0 for one of another file, -1 for a number.
    fn symbol(&mut self, name: &str, value: u32, section: i16, function: bool, kind: u8) -> u32 {
        let name = self.name(name, false);
        self.symbols.extend(name);
        word(&mut self.symbols, value);
        half(&mut self.symbols, section as u16);
        half(&mut self.symbols, if function { 0x20 } else { 0 });
        self.symbols.extend([kind, 0]);
        self.count += 1;
        self.count - 1
    }

    fn file(mut self) -> Vec<u8> {
        let mut out = Vec::new();
        half(&mut out, self.machine.number);
        half(&mut out, self.sections.len() as u16);
        word(&mut out, 0); // no date, so that the same program is the same file
        let sections = std::mem::take(&mut self.sections);
        let heads = 20 + 40 * sections.len() as u32;
        let many = |s: &Section| s.fields.len() >= 0xFFFF;
        let fields = |s: &Section| s.fields.len() as u32 + u32::from(many(s));
        let size: u32 = sections.iter().map(|s| s.bytes.len() as u32 + 10 * fields(s)).sum();
        word(&mut out, heads + size);
        word(&mut out, self.count);
        word(&mut out, 0);
        let mut at = heads;
        for s in &sections {
            let name = self.name(s.name, true);
            out.extend(name);
            let size = s.bytes.len() as u32;
            let place = |n: usize, at: u32| if n == 0 { 0 } else { at };
            [0, 0, size.max(s.size), place(s.bytes.len(), at), place(s.fields.len(), at + size), 0].iter().for_each(|v| word(&mut out, *v));
            half(&mut out, fields(s).min(0xFFFF) as u16);
            half(&mut out, 0);
            word(&mut out, s.flags | if many(s) { MANY } else { 0 });
            at += size + 10 * fields(s);
        }
        for s in &sections {
            out.extend(&s.bytes);
            let count = many(s).then(|| (fields(s), 0, 0));
            for (at, symbol, how) in count.iter().chain(&s.fields) {
                word(&mut out, *at);
                word(&mut out, *symbol);
                half(&mut out, *how);
            }
        }
        out.extend(&self.symbols);
        word(&mut out, self.names.len() as u32 + 4);
        out.extend(&self.names);
        out
    }
}

/// The object file of a library. The linker finds the functions of Windows in its own import libraries, and those of `functions` in what
/// the user of the library links.
pub(super) fn object(p: &pe::Program, functions: &Imports, exports: &[(String, u64)]) -> Result<Vec<u8>, BackendError> {
    let limit = || BackendError::limit("the library exceeds the code size limit");
    let arm64 = matches!(p.unwind, pe::Unwinding::Arm64(_));
    let Machine { address, in_file, code: in_code, .. } = machine(arm64);
    let mut o = Object::new(machine(arm64));
    let mut code = p.code.clone();
    // Its functions that others may call through a pointer are in a table (Control Flow Guard).
    o.symbol("@feat.00", 0x800, -1, false, STATIC);
    let sections = [".text", ".rdata", ".bss", ".xdata"].iter().zip(1..).map(|(n, k)| o.symbol(n, 0, k, false, STATIC)).collect::<Vec<_>>();
    let [text, constants, state, unwind] = sections[..] else { unreachable!("four of them") };
    exports.iter().for_each(|(name, at)| _ = o.symbol(name, *at as u32, 1, true, EXTERNAL));
    let targets: Vec<u32> = p.targets.iter().map(|at| o.symbol(&format!("vow${at:x}"), *at as u32, 1, true, STATIC)).collect();
    let system: Vec<u32> = p.imports.functions.iter().map(|(_, name)| o.symbol(&format!("__imp_{name}"), 0, 0, false, EXTERNAL)).collect();
    let of_c: Vec<u32> = functions.functions.iter().map(|(_, name)| o.symbol(name, 0, 0, true, EXTERNAL)).collect();

    // The pointers to the functions of C, and behind them the one to what checks pointers. Those here come from Windows itself.
    let check = 8 * of_c.len() as u64;
    let mut table = Section::new(".rdata", CONSTANT, 8, vec![0; check as usize]);
    table.fields = of_c.iter().zip(0..).map(|(s, k)| (8 * k, *s, address)).collect();
    table.bytes.extend(p.unchecked.to_le_bytes());
    table.fields.push((check as u32, text, address));

    let mut fields = Vec::new();
    // The two instructions of ARM64 have no room for a distance from a symbol. So each place that they refer to has a symbol of its own there.
    let mut places = std::collections::HashMap::new();
    for (at, to) in &p.refs {
        let (symbol, more) = match *to {
            pe::CHECK => (constants, check),
            to if to >= foreign::TABLE => (constants, to - foreign::TABLE),
            to if to >= pe::STATE => (state, to - pe::STATE),
            to => (system[to as usize / 8], 0),
        };
        let more = u32::try_from(more).map_err(|_| limit())?;
        if arm64 {
            let section = if symbol == state { 3 } else { 2 };
            let place = || o.symbol(&format!("vow${section}${more:x}"), more, section, false, STATIC);
            let symbol = if symbol == state || symbol == constants { *places.entry((symbol, more)).or_insert_with(place) } else { symbol };
            // What an instruction has in its field is added to the address: nothing here, `adrp` with bits in two places.
            for (k, bits) in [0x60FF_FFE0, 0x003F_FC00].into_iter().enumerate() {
                let word = u32::from_le_bytes(std::array::from_fn(|b| code[at + 4 * k + b]));
                code[at + 4 * k..at + 4 * k + 4].copy_from_slice(&(word & !bits).to_le_bytes());
                fields.push(((at + 4 * k) as u32, symbol, in_code[k]));
            }
            continue;
        }
        code[*at..at + 4].copy_from_slice(&more.to_le_bytes());
        fields.push((*at as u32, symbol, in_code[0]));
    }
    let mut zeros = Section::new(".bss", ZEROS, 16, Vec::new());
    zeros.size = u32::try_from(p.state).map_err(|_| limit())?;

    // What the unwinder reads: as in a program, with the places left to the linker.
    let (mut infos, mut pieces) = (Section::new(".xdata", CONSTANT, 4, Vec::new()), Section::new(".pdata", CONSTANT, 4, Vec::new()));
    let all = pe::all_pieces(&p.unwind, p.guard, 0, |bytes, guard| {
        let at = infos.bytes.len() as u32;
        infos.bytes.extend(bytes);
        if guard {
            infos.fields.push((infos.bytes.len() as u32 - 4, text, in_file));
        }
        at
    });
    for (start, end, info) in all {
        for (v, symbol) in [Some((start, text)), end.map(|e| (e, text)), Some((info, unwind))].into_iter().flatten() {
            pieces.fields.push((pieces.bytes.len() as u32, symbol, in_file));
            word(&mut pieces.bytes, v);
        }
    }
    let mut guard = Section::new(".gfids$y", CONSTANT, 4, Vec::new());
    targets.iter().for_each(|t| word(&mut guard.bytes, *t));

    // What the C library brings along anyway, `kernel32.lib`, is not here: the linker of GNU warns of each of these.
    let others = p.imports.libraries.iter().zip(0..).filter(|(l, k)| *l != "kernel32.dll" && p.imports.functions.iter().any(|f| f.0 == *k));
    let wishes: String = others.map(|(l, _)| format!(" /DEFAULTLIB:{}", l.replace(".dll", ".lib"))).collect();

    // `adrp` counts pages.
    let mut main = Section::new(".text", CODE, if arm64 { 4096 } else { 64 }, code);
    main.fields = fields;
    o.sections = vec![main, table, zeros, infos, pieces, guard];
    if !wishes.is_empty() {
        o.sections.push(Section::new(".drectve", NOTE, 1, wishes.into_bytes()));
    }
    Ok(o.file())
}

/// An archive of these files with both tables of the names in it: that which all linkers read, and the sorted one of Microsoft.
fn library(members: &[(&str, Vec<u8>, Vec<String>)]) -> Vec<u8> {
    let member = |out: &mut Vec<u8>, name: &str, bytes: &[u8]| {
        // name, time, user, group, mode, size
        out.extend(format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", 0, "", "", "0", bytes.len()).as_bytes());
        out.extend(bytes);
        if !out.len().is_multiple_of(2) {
            out.push(b'\n');
        }
    };
    // A name with more than 15 characters is in a table of its own, and only the number of its place in the header.
    let mut long = Vec::new();
    let names: Vec<String> = members
        .iter()
        .map(|(name, ..)| {
            if name.len() < 16 {
                return format!("{name}/");
            }
            let at = long.len();
            long.extend(name.as_bytes());
            long.push(0);
            format!("/{at}")
        })
        .collect();
    let all: Vec<(&String, usize)> = members.iter().enumerate().flat_map(|(k, m)| m.2.iter().map(move |n| (n, k))).collect();
    let mut sorted = all.clone();
    sorted.sort();
    let made = |places: &[u32]| {
        let mut out = b"!<arch>\n".to_vec();
        let mut first = (all.len() as u32).to_be_bytes().to_vec();
        all.iter().for_each(|(_, k)| first.extend(places[*k].to_be_bytes()));
        let mut second = Vec::new();
        word(&mut second, places.len() as u32);
        places.iter().for_each(|p| word(&mut second, *p));
        word(&mut second, sorted.len() as u32);
        sorted.iter().for_each(|(_, k)| half(&mut second, *k as u16 + 1));
        for (table, names) in [(&mut first, &all), (&mut second, &sorted)] {
            names.iter().for_each(|(n, _)| table.extend(n.bytes().chain([0])));
        }
        member(&mut out, "/", &first);
        member(&mut out, "/", &second);
        if !long.is_empty() {
            member(&mut out, "//", &long);
        }
        let mut found = Vec::new();
        for ((_, bytes, _), name) in members.iter().zip(&names) {
            found.push(out.len() as u32);
            member(&mut out, name, bytes);
        }
        (found, out)
    };
    // The tables have the same size wherever the files are.
    let places = made(&vec![0; members.len()]).0;
    made(&places).1
}

/// A static library with the one file `object`.
pub(super) fn archive(object: &[u8], symbols: &[(String, u64)]) -> Vec<u8> {
    library(&[("vow.obj", object.to_vec(), symbols.iter().map(|(n, _)| n.clone()).collect())])
}

/// What a program is linked with that uses the shared library with the file `dll`: its functions by their names, and three files with the table
/// that has the loader look for it.
///
/// # Errors
///
/// When there are more than 60000 functions.
pub fn import_library(dll: &str, symbols: &[String], target: crate::Target) -> Result<Vec<u8>, BackendError> {
    if symbols.len() > 60000 {
        return Err(BackendError::limit("the library has too many functions"));
    }
    let machine = machine(target.arm64());
    let in_file = machine.in_file;
    let stem = dll.strip_suffix(".dll").unwrap_or(dll);
    let (head, end, last) = (format!("__IMPORT_DESCRIPTOR_{stem}"), "__NULL_IMPORT_DESCRIPTOR", format!("\u{7f}{stem}_NULL_THUNK_DATA"));

    // The entry of the library: where its names are asked for, its own name, and where the addresses are to be.
    let mut o = Object::new(machine);
    o.symbol(&head, 0, 1, false, EXTERNAL);
    o.symbol(".idata$2", 0, 1, false, SECTION);
    let name = o.symbol(".idata$6", 0, 2, false, STATIC);
    let wanted = o.symbol(".idata$4", 0, 0, false, SECTION);
    let found = o.symbol(".idata$5", 0, 0, false, SECTION);
    o.symbol(end, 0, 0, false, EXTERNAL);
    o.symbol(&last, 0, 0, false, EXTERNAL);
    let mut entry = Section::new(".idata$2", DATA, 4, vec![0; 20]);
    entry.fields = vec![(12, name, in_file), (0, wanted, in_file), (16, found, in_file)];
    let mut text: Vec<u8> = dll.bytes().chain([0]).collect();
    text.resize(text.len().next_multiple_of(2), 0);
    o.sections = vec![entry, Section::new(".idata$6", DATA, 2, text)];
    let first = o.file();

    let mut o = Object::new(machine);
    o.symbol(end, 0, 1, false, EXTERNAL);
    o.sections = vec![Section::new(".idata$3", DATA, 4, vec![0; 20])];
    let second = o.file();

    let mut o = Object::new(machine);
    o.symbol(&last, 0, 1, false, EXTERNAL);
    o.sections = vec![Section::new(".idata$5", DATA, 8, vec![0; 8]), Section::new(".idata$4", DATA, 8, vec![0; 8])];
    let third = o.file();

    let mut members = vec![(dll, first, vec![head]), (dll, second, vec![end.to_string()]), (dll, third, vec![last])];
    let mut sorted: Vec<&String> = symbols.iter().collect();
    sorted.sort_unstable();
    for (hint, name) in sorted.into_iter().enumerate() {
        let mut out = Vec::new();
        [0, 0xFFFF, 0, machine.number, 0, 0].iter().for_each(|v| half(&mut out, *v));
        word(&mut out, (name.len() + dll.len() + 2) as u32);
        half(&mut out, hint as u16);
        half(&mut out, 1 << 2); // a function, by its name
        [name, dll].iter().for_each(|n| out.extend(n.bytes().chain([0])));
        members.push((dll, out, vec![name.clone(), format!("__imp_{name}")]));
    }
    Ok(library(&members))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Up to 65534 fields are counted in the header of a section. From there on their number, itself included, is in front of them.
    #[test]
    fn a_section_with_many_fields() {
        for n in [1, 0xFFFE, 0xFFFF, 70000] {
            let mut o = Object::new(X86_64);
            let a = o.symbol("a", 0, 1, false, STATIC);
            let mut section = Section::new(".rdata", CONSTANT, 8, vec![0; 16]);
            section.fields = vec![(8, a, X86_64.address); n];
            o.sections = vec![section];
            let file = o.file();
            let word = |at: usize| u32::from_le_bytes(file[at..at + 4].try_into().expect("4 bytes"));
            let (count, flags, first) = (u32::from(u16::from_le_bytes([file[52], file[53]])), word(56), word(44) as usize);
            let many = n >= 0xFFFF;
            assert_eq!((count, flags & MANY != 0), (if many { 0xFFFF } else { n as u32 }, many), "{n}");
            assert_eq!(word(first), if many { n as u32 + 1 } else { 8 }, "{n}");
            // The symbols are behind the last one.
            let end = first + 10 * (n + usize::from(many));
            assert_eq!((word(8) as usize, word(end - 10), word(end)), (end, 8, u32::from(b'a')), "{n}");
        }
    }
}
