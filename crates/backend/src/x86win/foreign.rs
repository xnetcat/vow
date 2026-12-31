//! Functions of C in a program for Windows: the table of pointers to them, which `bind_libraries` in `system.rt` fills before the program starts, and
//! those that the C library of Windows does not have.
//!
//! The table of a program is not one that the loader of Windows fills, as that of `system.rt` is. If a library or a function were missing, Windows would
//! show a window with a message, or on a machine where nobody looks end the program with a number and no message.

use super::{align, data, framed, load_state, routine, used};
use crate::cabi::Imports;
use crate::ra::{R8, R9, RAX, RBP, RBX, RCX, RDI, RDX, RSP};
use crate::x86::{Asm, Label};
use crate::x86c;
use crate::x86opt::{alu_imm, based, enc, mov_r_imm, mov_r_rm, mov_rm_r, Rm, LEA};
use crate::x86rt::{pop, push};

/// Where `Asm::data_refs` has the table: behind the state of `system.rt` ([`super::pe::STATE`]), whose size is known at the end.
pub(super) const TABLE: u64 = 2 << 32;

/// The functions that write and read by a format. In the headers of Windows they are made of one that gets the arguments as a pointer, so the library has
/// only that one. Each with it, the first of its parameters, `options`, and what the others are.
pub(super) const FORMATS: [(&str, &str, i64, From); 7] = [
    ("printf", "__stdio_common_vfprintf", 0, From::Standard(1)),
    ("fprintf", "__stdio_common_vfprintf", 0, From::File),
    // _CRT_INTERNAL_PRINTF_LEGACY_VSPRINTF_NULL_TERMINATION, and ..STANDARD_SNPRINTF_BEHAVIOR.
    ("sprintf", "__stdio_common_vsprintf", 1, From::Text),
    ("snprintf", "__stdio_common_vsprintf", 2, From::SizedText),
    ("scanf", "__stdio_common_vfscanf", 0, From::Standard(0)),
    ("fscanf", "__stdio_common_vfscanf", 0, From::File),
    ("sscanf", "__stdio_common_vsscanf", 0, From::Text),
];

/// What stands in front of the format.
#[derive(Clone, Copy)]
pub(super) enum From {
    /// Nothing: it is this standard file.
    Standard(i64),
    File,
    Text,
    /// And how many bytes it has.
    SizedText,
}

/// Other names of the headers that stand for another function: all with a `time_t` of 64 bits.
const NAMES: [(&str, &str); 6] = [
    ("time", "_time64"),
    ("difftime", "_difftime64"),
    ("mktime", "_mktime64"),
    ("gmtime", "_gmtime64"),
    ("localtime", "_localtime64"),
    ("ctime", "_ctime64"),
];

/// What `bind_libraries` in `system.rt` reads: every library that has functions here, each with their places in the table.
pub(crate) fn list_of(imports: &Imports) -> Vec<u8> {
    let mut out = Vec::new();
    for (l, library) in imports.libraries.iter().enumerate() {
        out.extend(library.bytes().chain([0]));
        for (k, (_, name)) in imports.functions.iter().enumerate().filter(|(_, (of, _))| *of == l) {
            out.extend((k as u16 + 1).to_le_bytes());
            out.extend(name.bytes().chain([0]));
        }
        out.extend([0; 2]);
    }
    out.push(0);
    out
}

/// Whether [`functions_of_c`] has the function of the C library.
pub(crate) fn is_made(name: &str) -> bool {
    FORMATS.iter().any(|f| f.0 == name)
}

/// The name in the library of a function that C calls `name`.
pub(crate) fn name_of_c(name: &str) -> &str {
    NAMES.iter().find(|n| n.0 == name).map_or(name, |n| n.1)
}

/// `call` of the function with the number `k` in the table.
pub(crate) fn call_pointer(asm: &mut Asm, k: usize) {
    data(asm, &[0xFF], 2, TABLE + 8 * k as u64);
}

/// The next code is what C may call at `label`.
pub(crate) fn called_by_c(asm: &mut Asm, label: Label) {
    align(asm);
    used(asm).entries.push(label);
}

/// `r15` = where the memory is, in code that C called.
pub(crate) fn load_memory(asm: &mut Asm) {
    load_state(asm, crate::ra::R15, "heap");
}

/// `rax` = the number of this thread.
pub(crate) fn this_thread(asm: &mut Asm) {
    asm.bytes(&[0x65, 0x48, 0x8B, 0x04, 0x25, 0x48, 0, 0, 0]); // mov rax, gs:[0x48]
}

/// Ends the program with the status in `rbx`, and with what C does then: its output is written. The stack pointer is a multiple of 16.
/// `holds`: the program may have a terminal, which is given back first, as `quit` in `system.rt` does.
pub(crate) fn exit_of_c(asm: &mut Asm, holds: bool) {
    alu_imm(asm, 5, Rm::R(RSP), 32);
    if holds {
        let leave = routine(asm, "leave_terminal");
        asm.call(leave);
        mov_r_rm(asm, RDI, Rm::R(RBX));
    }
    enc(asm, false, true, &[0x0F, 0xB6], RCX, Rm::R(RDI)); // movzx
    x86c::call_on_windows(asm, None, "exit");
}

/// The function at `start`, which is called before the program runs, once all that calls C is there; and the functions that the library does not have.
/// `calls`: C can call the program.
pub(crate) fn functions_of_c(asm: &mut Asm, start: Label, calls: bool) {
    let mut done = 0;
    while let Some((name, l)) = x86c::made(asm, done) {
        done += 1;
        by_format(asm, &name, l);
    }
    let begin = asm.code.len();
    let list = asm.label();
    asm.bind(start);
    push(asm, RBP);
    mov_r_rm(asm, RBP, Rm::R(RSP));
    alu_imm(asm, 5, Rm::R(RSP), 32);
    if !x86c::is_library(asm) {
        asm.address(RCX, list);
        data(asm, &[0x48, LEA], RDX, TABLE);
        let bind = routine(asm, "bind_libraries");
        asm.call(bind);
    }
    // The start of a library may have changed it.
    x86c::usual_mode(asm);
    x86c::keep_first_memory(asm);
    if calls {
        this_thread(asm);
        mov_rm_r(asm, Rm::Abs(crate::state::x86::FOREIGN_THREAD), RAX);
    }
    mov_r_rm(asm, RSP, Rm::R(RBP));
    pop(asm, RBP);
    asm.bytes(&[0xC3]);
    framed(asm, begin);
    asm.bind(list);
    let bytes = x86c::list_of_functions(asm);
    asm.bytes(&bytes);
}

/// One of [`FORMATS`]: a function with `...` whose arguments are in memory, which is what a `va_list` is on Windows.
fn by_format(asm: &mut Asm, name: &str, l: Label) {
    let (_, common, options, from) = FORMATS.into_iter().find(|f| f.0 == name).expect("one of these");
    align(asm);
    asm.bind(l);
    let start = asm.code.len();
    push(asm, RBP);
    mov_r_rm(asm, RBP, Rm::R(RSP));
    let argument = |k: i32| based(RBP, 16 + 8 * k);
    [RCX, RDX, R8, R9].iter().zip(0..).for_each(|(r, k)| mov_rm_r(asm, argument(k), *r));
    alu_imm(asm, 5, Rm::R(RSP), 48);
    // (options, file, format, 0, arguments), or (options, text, its size, format, 0, arguments)
    let format = match from {
        From::Standard(k) => {
            mov_r_imm(asm, RCX, k, false);
            x86c::call_on_windows(asm, None, "__acrt_iob_func");
            mov_r_rm(asm, RDX, Rm::R(RAX));
            0
        }
        From::File => {
            mov_r_rm(asm, RDX, argument(0));
            1
        }
        From::Text => {
            mov_r_rm(asm, RDX, argument(0));
            mov_r_imm(asm, R8, -1, false);
            1
        }
        From::SizedText => {
            mov_r_rm(asm, RDX, argument(0));
            mov_r_rm(asm, R8, argument(1));
            2
        }
    };
    enc(asm, true, false, &[LEA], RAX, argument(format + 1));
    if matches!(from, From::Standard(_) | From::File) {
        mov_r_rm(asm, R8, argument(format));
        mov_r_imm(asm, R9, 0, false);
        mov_rm_r(asm, based(RSP, 32), RAX);
    } else {
        mov_r_rm(asm, R9, argument(format));
        mov_rm_r(asm, based(RSP, 40), RAX);
        mov_r_imm(asm, RAX, 0, false);
        mov_rm_r(asm, based(RSP, 32), RAX);
    }
    mov_r_imm(asm, RCX, options, false);
    x86c::call_on_windows(asm, None, common);
    mov_r_rm(asm, RSP, Rm::R(RBP));
    pop(asm, RBP);
    asm.bytes(&[0xC3]);
    framed(asm, start);
}
