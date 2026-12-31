//! A library for C on Windows (`library.rs` says what that is, `docs/FFI.md` what C sees of it).
//!
//! The memory of a library needs no segment register here: every function that C calls loads `r15` from the data of the file and gives C its own back.
//! So two libraries in one process know nothing of each other. The lock is in `system.rt` (`enter_library`), as is what happens when a library is unloaded.

use super::{align, called_by_windows, coff, foreign, framed, load_state, pe, routine, used};
use crate::check::Uses;
use crate::library::{Kind, Library};
use crate::ra::{R15, RAX, RBP, RCX, RDX, RSP, XMM0};
use crate::x86::{Asm, Label};
use crate::x86c;
use crate::x86opt::{alu_imm, based, enc, mov_r_imm, mov_r_rm, mov_rm_r, Rm};
use crate::x86rt::{pop, push, Labels};
use crate::BackendError;

/// The function that sets the library up: `system.rt` calls it, and the emitters write what is in it.
pub(super) const SET_UP: &str = "set_up";

fn open(asm: &mut Asm, room: i32) -> usize {
    let start = asm.code.len();
    push(asm, RBP);
    mov_r_rm(asm, RBP, Rm::R(RSP));
    alu_imm(asm, 5, Rm::R(RSP), room);
    start
}

fn close(asm: &mut Asm, start: usize) {
    mov_r_rm(asm, RSP, Rm::R(RBP));
    pop(asm, RBP);
    asm.bytes(&[0xC3]);
    framed(asm, start);
}

/// `enter` and `leave`, which the code around each function for C calls, and the start of [`SET_UP`], which goes on until [`end_of_setup`]. `enter`
/// destroys what a function of C may; `leave` keeps `rax` and `xmm0`.
pub(crate) fn setup(asm: &mut Asm, uses: &Uses, io: &Labels, (enter, leave): (Label, Label)) {
    asm.bind(enter);
    let start = open(asm, 32);
    let l = routine(asm, "enter_library");
    asm.call(l);
    let good = asm.label();
    enc(asm, false, false, &[0x85], RAX, Rm::R(RAX)); // test
    asm.jcc(0x4, good);
    x86c::call_on_windows(asm, None, "_resetstkoflw");
    asm.bind(good);
    close(asm, start);

    asm.bind(leave);
    let start = open(asm, 48);
    mov_rm_r(asm, based(RSP, 32), RAX);
    mov_rm_r(asm, based(RSP, 40), XMM0);
    // A terminal that is held stays so: this is not the end of the program.
    if uses.prints() {
        let inner = asm.label();
        load_state(asm, RAX, "depth");
        alu_imm(asm, 7, Rm::R(RAX), 1);
        asm.jcc(0x5, inner);
        asm.call(io.raw_flush);
        asm.bind(inner);
    }
    let l = routine(asm, "leave_library");
    asm.call(l);
    mov_r_rm(asm, RAX, based(RSP, 32));
    mov_r_rm(asm, XMM0, based(RSP, 40));
    close(asm, start);

    called_by_windows(asm, "loaded");
    align(asm);
    let l = routine(asm, SET_UP);
    asm.bind(l);
    let start = open(asm, 32);
    used(asm).set_up = Some(start);
    let (most, least) = used(asm).memory;
    mov_r_imm(asm, RCX, most, false);
    mov_r_imm(asm, RDX, least, false);
    let l = routine(asm, "memory");
    asm.call(l);
    mov_r_rm(asm, R15, Rm::R(RAX));
    let l = routine(asm, "watch_stack");
    asm.call(l);
    // `loaded` is called for a DLL that Vow made. Where the library is a part of another file, the C library of that one says when it goes.
    if !x86c::is_shared(asm) {
        let l = called_by_windows(asm, "unwatch_stack");
        asm.address(RCX, l);
        x86c::call_on_windows(asm, None, "atexit");
    }
}

pub(crate) fn end_of_setup(asm: &mut Asm) {
    let start = used(asm).set_up.expect("the start of it");
    close(asm, start);
}

/// The file. `p.refs` has what is to be in the table of the functions of C as [`foreign::TABLE`] says.
pub(super) fn finish(
    mut p: pe::Program,
    functions: crate::cabi::Imports,
    exports: Vec<u64>,
    main: u64,
    library: &Library,
) -> Result<Vec<u8>, BackendError> {
    let symbols: Vec<(String, u64)> = library.symbols.iter().cloned().zip(exports).collect();
    if library.kind != Kind::Shared {
        let object = coff::object(&p, &functions, &symbols)?;
        return Ok(if library.kind == Kind::Archive { coff::archive(&object, &symbols) } else { object });
    }
    // The loader fills in all of them, and looks for the libraries in the order that the process has for its own: the user of a library decides that.
    let ucrt = crate::foreign::UCRT;
    p.anywhere = functions.libraries.iter().zip(0..).any(|(l, k)| l != ucrt && functions.functions.iter().any(|f| f.0 == k));
    let mut places = Vec::new();
    for (l, name) in &functions.functions {
        let file = &functions.libraries[*l];
        if file.contains(['/', '\\', ':']) {
            return Err(BackendError::unsupported(format!(
                "a library for Windows cannot say in which directory `{file}` is: `link` it by its name, and put it beside the program that uses the library"
            )));
        }
        places.push(p.imports.pointer(file, name) as u64);
    }
    for r in p.refs.iter_mut().filter(|r| (foreign::TABLE..pe::CHECK).contains(&r.1)) {
        r.1 = 8 * places[(r.1 - foreign::TABLE) as usize / 8];
    }
    p.library = Some(pe::Dll { name: library.name.clone(), exports: symbols, main });
    pe::file_of(&p)
}
