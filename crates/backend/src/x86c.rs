//! Between a program and C on x86-64, for both emitters: the stubs through which it calls functions of C, and the
//! code through which C calls functions of the program. What `a64c.rs` says holds here, too.
//!
//! `x86opt.rs` passes numbers in registers, and `x86.rs` all of them on the stack. The registers `rbx`, `rbp` and
//! `r12`-`r15` belong to the caller on both sides. In `x86.rs` five of them describe the memory, which
//! may grow while C calls the program: they are in the state around each call.
//!
//! The pointers to the functions and the state have fixed addresses, like everything on x86-64.
//!
//! A library is in a process where others may use these addresses: a program that is not PIE has its heap there. So all
//! memory of a library is where the kernel finds room, and an instruction reaches it through the segment register
//! `gs`, whose base is the distance from the fixed address to the real one: the instructions have one byte more and are
//! else the same. Nothing on Linux uses `gs`, but another library made by Vow does. So the code around each function
//! for C sets it, and gives back what was there. What gets a pointer (the kernel, C, the string
//! instructions) needs the sum, which [`moved`] makes.
//!
//! On Windows nothing has a fixed address, and `r15` leads to the memory and to the state in front of it (`x86win.rs`). C keeps that register, so a call
//! of C needs nothing for it, and what C calls loads it from the data of the file. `x86win.rs` looks up the functions of C before the
//! program starts, and has the table of pointers. The convention is another one (`cabi.rs`): C gives back `rdi`, `rsi` and `xmm6` to `xmm15` as they were,
//! which the code around a function for C does, too.

use crate::cabi::{image, only_numbers, plan, shape, Abi, Back, Given, Imports, Piece, Shape, To};
use crate::check::Uses;
use crate::elfdyn::{self, Machine, Zeros};
use crate::foreign::{self, class, message_of, results, NO_VALUE, OBJC};
use crate::library::{self, Code, Data, Kind, Library, Ref, DEPTH, FAST, GS, LOCK, OWNER, STARTED, STEP};
use crate::ra::{
    on_stack, Place, ARG_REGS, CALLEE_SAVED, FTEMP, R10, R11, R12, R13, R14, R15, R8, R9, RAX, RBP, RBX, RCX, RDI, RDX, RSI, RSP, X86, XMM0,
};
use crate::state::c as state;
use crate::x86::{self, Asm, Label, BASE};
use crate::x86opt::{alu_imm, based, emit_complain, enc, mov_r_imm, mov_r_rm, mov_rm_r, Code as _, Reach, Rm, COMMITTED, HEAP, LEA, SIZE};
use crate::x86rt::Labels;
use crate::x86win::Step;
use crate::{macho, object, x86mac, x86rt, x86win, BackendError, Target};
use vow_core::foreign::Message;
use vow_ir::foreign::{CNumber, CValue, Entry, Foreign as Import, Pass};
use vow_ir::Program;

/// The address of the pointers: above the largest program, and far enough below the state of the runtime.
pub(crate) const POINTERS: i32 = 0x1800_0000;
/// The room for them.
pub(crate) const ROOM: i32 = 1 << 14;
/// The state: the key under which the C library keeps what belongs to each thread, the registers of `x86.rs`, and the
/// selectors.
const STATE: i32 = state::PAGE;
const KEY: Rm = Rm::Abs(state::KEY);
const MEMORY: i32 = state::MEMORY;
const SELECTORS: i32 = state::SELECTORS;
/// The registers in which `x86.rs` has the memory.
pub(crate) const KEPT: [u8; 5] = [RBX, R12, R13, R14, R15];

/// The registers in which C gets integers and gives them.
const INTS: [u8; 6] = [RDI, RSI, RDX, RCX, R8, R9];
const WINDOWS_INTS: [u8; 4] = [RCX, RDX, R8, R9];
/// What a function on Windows gives back as it was, besides [`CALLEE_SAVED`]: these, and the floats from the first one on.
const WINDOWS_SAVED: [u8; 2] = [RDI, RSI];
const WINDOWS_FLOATS: std::ops::Range<u8> = XMM0 + 6..XMM0 + 16;
const BACK: [u8; 2] = [RAX, RDX];

/// What a program has that uses a shared library.
pub(crate) struct Foreign {
    pub(crate) imports: Imports,
    /// Whether the code is that of `x86.rs`.
    pub(crate) plain: bool,
    pub(crate) macos: bool,
    pub(crate) windows: bool,
    /// On Windows, functions of C that its C library does not have: `x86win.rs` has them.
    pub(crate) made: Vec<(String, Label)>,
    /// Whether the program is a library (`library.rs`): these say where the functions are that are called before and
    /// after each of its own, the code of each of its own, and the number of pointers, which is known at the end.
    library: Option<Lib>,
    /// Whether the program has threads: only on macOS.
    threads: bool,
    /// Fills in the state.
    pub(crate) start: Label,
    /// Ends the program on a thread that it did not start.
    stranger: Label,
    /// Where C gives a null pointer to a value that has to be there.
    null: Label,
    selectors: Vec<String>,
}

struct Lib {
    shared: bool,
    /// Where the code starts: in a file at a multiple of the size of a page.
    start: u64,
    enter: Label,
    leave: Label,
    functions: Vec<Label>,
    /// The place of the 32 bits in the code.
    count: usize,
}

impl Foreign {
    pub(crate) fn new(asm: &mut Asm, imports: Imports, plain: bool, macos: bool) -> Foreign {
        Foreign {
            imports,
            plain,
            macos,
            windows: asm.windows.is_some(),
            made: Vec::new(),
            library: None,
            threads: false,
            start: asm.label(),
            stranger: asm.label(),
            null: asm.label(),
            selectors: Vec::new(),
        }
    }

    /// In a library, the code of each of its functions.
    pub(crate) fn exports(&self) -> &[Label] {
        self.library.as_ref().map_or(&[], |l| &l.functions)
    }

    /// The bytes behind the pointers.
    pub(crate) fn state(&self) -> u64 {
        (SELECTORS - STATE) as u64 + 8 * self.selectors.len() as u64
    }

    /// Where the pointer to `name` (its name in the file) in this library is, or in that of the runtime.
    fn pointer(&mut self, library: Option<&str>, name: &str) -> Rm {
        let k = match library {
            Some(l) => self.imports.pointer(l, name),
            None => self.imports.pointer(&self.imports.libraries[0].clone(), name),
        };
        Rm::Abs(POINTERS + 8 * k as i32)
    }

    fn symbol(&self, name: &str) -> String {
        if self.macos {
            format!("_{name}")
        } else {
            name.into()
        }
    }

    fn selector(&mut self, name: &str) -> Rm {
        let k = self.selectors.iter().position(|s| s == name).unwrap_or_else(|| {
            self.selectors.push(name.into());
            self.selectors.len() - 1
        });
        Rm::Abs(SELECTORS + 8 * k as i32)
    }
}

fn used(asm: &mut Asm) -> &mut Foreign {
    asm.foreign.as_mut().expect("a program with a shared library")
}

/// `call [m]`
fn call_at(asm: &mut Asm, m: Rm) {
    enc(asm, false, false, &[0xFF], 2, m);
}

/// The convention of C.
fn abi(asm: &mut Asm) -> Abi {
    if used(asm).windows {
        Abi::Microsoft
    } else {
        Abi::SystemV
    }
}

/// Where what [`keep_memory`] keeps is.
fn memory_state(asm: &mut Asm) -> i32 {
    if used(asm).windows {
        crate::state::x86::FOREIGN_MEMORY
    } else {
        MEMORY
    }
}

/// Calls the function `name` of `library`, or of the C library, on Windows. The stack has the 32 bytes for it.
pub(crate) fn call_on_windows(asm: &mut Asm, library: Option<&str>, name: &str) {
    let f = used(asm);
    let library = library.map_or_else(|| f.imports.libraries[0].clone(), String::from);
    let of_c = library == f.imports.libraries[0];
    if of_c && x86win::is_made(name) {
        let known = f.made.iter().find(|(n, _)| n == name).map(|(_, l)| *l);
        let l = known.unwrap_or_else(|| {
            let l = asm.label();
            used(asm).made.push((name.into(), l));
            l
        });
        return asm.call(l);
    }
    let k = f.imports.pointer(&library, if of_c { x86win::name_of_c(name) } else { name });
    x86win::call_pointer(asm, k);
}

/// The function number `k` of those that `x86win.rs` has to have.
pub(crate) fn made(asm: &mut Asm, k: usize) -> Option<(String, Label)> {
    used(asm).made.get(k).cloned()
}

/// What `bind` in `system.rt` reads: every library that has functions here, each with their places in the table.
pub(crate) fn list_of_functions(asm: &mut Asm) -> Vec<u8> {
    let f = used(asm);
    let mut out = Vec::new();
    for (l, library) in f.imports.libraries.iter().enumerate() {
        out.extend(library.bytes().chain([0]));
        for (k, (_, name)) in f.imports.functions.iter().enumerate().filter(|(_, (of, _))| *of == l) {
            out.extend((k as u16 + 1).to_le_bytes());
            out.extend(name.bytes().chain([0]));
        }
        out.extend([0; 2]);
    }
    out.push(0);
    out
}

/// At the start, in a program of `x86.rs` that has threads or is a library: from now on the state has what it knows of the memory.
pub(crate) fn keep_first_memory(asm: &mut Asm) {
    let f = used(asm);
    if f.plain && (f.threads || f.library.is_some()) {
        let to = memory_state(asm);
        KEPT.iter().zip(0..).for_each(|(r, k)| mov_rm_r(asm, Rm::Abs(to + 8 * k), *r));
    }
}

/// Calls a function of the C library, by its name in C. The stack pointer is a multiple of 16. (Not on Windows.)
pub(crate) fn libc(asm: &mut Asm, name: &str) {
    let f = used(asm);
    let symbol = f.symbol(name);
    let at = f.pointer(None, &symbol);
    call_at(asm, at);
}

/// The same for one of libSystem, by its name in the file.
pub(crate) fn system(asm: &mut Asm, symbol: &str) {
    let at = used(asm).pointer(None, symbol);
    call_at(asm, at);
}

/// Before C runs, in code of `x86.rs`: what it knows of the memory, which may grow until C returns, goes to the state.
/// With threads the state of the runtime always has it, since any of them may make the memory larger.
fn keep_memory(asm: &mut Asm) {
    if !used(asm).threads {
        let to = memory_state(asm);
        KEPT.iter().zip(0..).for_each(|(r, k)| mov_rm_r(asm, Rm::Abs(to + 8 * k), *r));
    }
}

/// Takes it back.
fn take_memory(asm: &mut Asm) {
    let from = memory_state(asm);
    KEPT.iter().zip(0..).for_each(|(r, k)| mov_r_rm(asm, *r, Rm::Abs(from + 8 * k)));
    if used(asm).threads {
        mov_r_rm(asm, R12, COMMITTED);
        mov_r_rm(asm, R14, SIZE);
        lea(asm, R13, based(R14, -7));
    }
}

/// What moves a number between a register and memory: extends an integer to 64 bits, and leaves a float as it is.
fn load_as(asm: &mut Asm, n: CNumber, r: u8, from: Rm) {
    if n.float {
        if n.bytes == 4 {
            asm.bytes(&[0xF3]);
            return enc(asm, false, false, &[0x0F, 0x10], r, from); // movss
        }
        return mov_r_rm(asm, r, from);
    }
    match (n.bytes, n.signed) {
        (1, false) => enc(asm, false, true, &[0x0F, 0xB6], r, from),
        (1, true) => enc(asm, true, false, &[0x0F, 0xBE], r, from),
        (2, false) => enc(asm, false, false, &[0x0F, 0xB7], r, from),
        (2, true) => enc(asm, true, false, &[0x0F, 0xBF], r, from),
        (4, false) => enc(asm, false, false, &[0x8B], r, from),
        (4, true) => enc(asm, true, false, &[0x63], r, from),
        _ => mov_r_rm(asm, r, from),
    }
}

/// Writes the lowest `bytes` of `r`, which are the bits of a float in a register for these.
fn store_as(asm: &mut Asm, bytes: u8, r: u8, to: Rm) {
    if r >= XMM0 {
        if bytes == 4 {
            asm.bytes(&[0xF3]);
            return enc(asm, false, false, &[0x0F, 0x11], r, to); // movss
        }
        return mov_rm_r(asm, to, r);
    }
    match bytes {
        1 => enc(asm, false, true, &[0x88], r, to),
        2 => {
            asm.bytes(&[0x66]);
            enc(asm, false, false, &[0x89], r, to);
        }
        4 => enc(asm, false, false, &[0x89], r, to),
        _ => mov_rm_r(asm, to, r),
    }
}

/// How the program computes with floats: what `mxcsr` has at the start of a process. A proof takes `x *. y` for the same
/// value each time, so no code of the program runs with another direction of rounding, numbers near 0 that count as 0, or
/// exceptions that end the process. All that belongs to the host, and any function of C may change it.
const MODE: i32 = 0x1F80;
/// The bits of `mxcsr` that say so. The others tell what happened.
const CONTROL: i32 = 0xFFC0;

/// Goes to `usual` if the 4 bytes at `mode` have [`MODE`]. Destroys `r11`.
fn if_usual(asm: &mut Asm, mode: Rm, usual: Label) {
    enc(asm, false, false, &[0x8B], R11, mode);
    alu_imm(asm, 4, Rm::R(R11), CONTROL);
    alu_imm(asm, 7, Rm::R(R11), MODE);
    asm.jcc(0x4, usual);
}

/// `mxcsr` = the 4 bytes at `mode`
fn set_mode(asm: &mut Asm, mode: Rm) {
    enc(asm, false, false, &[0x0F, 0xAE], 2, mode); // ldmxcsr
}

/// Code of the program runs from here on, and code of C did before. What `mxcsr` was is in the 4 bytes at `was` then; the 4
/// at `room` are destroyed, and `r11`. Writing it takes longer than all else, so that is only done for another mode.
fn take_mode(asm: &mut Asm, was: Rm, room: Rm) {
    let usual = asm.label();
    enc(asm, false, false, &[0x0F, 0xAE], 3, was); // stmxcsr
    if_usual(asm, was, usual);
    enc(asm, false, false, &[0xC7], 0, room);
    asm.bytes(&MODE.to_le_bytes());
    set_mode(asm, room);
    asm.bind(usual);
}

/// The same where nobody needs the old one. On Windows the 8 bytes at the stack pointer are free.
pub(crate) fn usual_mode(asm: &mut Asm) {
    if asm.windows.is_some() {
        return take_mode(asm, sp(0), sp(4));
    }
    // Below the stack pointer, where neither a signal nor the kernel writes.
    take_mode(asm, based(RSP, -8), based(RSP, -8));
}

/// `d` = the float `s` with 32 bits, or the other way round.
fn narrow(asm: &mut Asm, d: u8, s: u8) {
    asm.bytes(&[0xF2]);
    enc(asm, false, false, &[0x0F, 0x5A], d, Rm::R(s)); // cvtsd2ss
}

fn widen(asm: &mut Asm, d: u8, s: u8) {
    asm.bytes(&[0xF3]);
    enc(asm, false, false, &[0x0F, 0x5A], d, Rm::R(s)); // cvtss2sd
}

/// `r` = 1 if it is not 0.
fn truth(asm: &mut Asm, r: u8) {
    enc(asm, true, false, &[0x85], r, Rm::R(r)); // test
    enc(asm, false, true, &[0x0F, 0x95], 0, Rm::R(r)); // setne
    enc(asm, false, true, &[0x0F, 0xB6], r, Rm::R(r)); // movzx
}

/// Writes the number in the register `r` of the program to memory: for a struct in the bytes that it has there, and
/// otherwise extended.
fn store_number(asm: &mut Asm, n: CNumber, structure: bool, r: u8, to: Rm) {
    if n.float && n.bytes == 4 {
        narrow(asm, FTEMP, r);
        return store_as(asm, 4, FTEMP, to);
    }
    store_as(asm, if structure { n.bytes } else { 8 }, r, to);
}

/// `r` = the number at `from`, as the program has it.
fn load_number(asm: &mut Asm, n: CNumber, r: u8, from: Rm) {
    load_as(asm, n, r, from);
    if n.float && n.bytes == 4 {
        widen(asm, r, r);
    } else if n.truth {
        truth(asm, r);
    }
}

fn lea(asm: &mut Asm, r: u8, m: Rm) {
    enc(asm, true, false, &[LEA], r, m);
}

fn zero(asm: &mut Asm, at: Rm) {
    enc(asm, true, false, &[0xC7], 0, at);
    asm.bytes(&[0; 4]);
}

/// Where the program has numbers of these kinds in a call.
fn places(plain: bool, kinds: impl IntoIterator<Item = crate::mir::Class>) -> Vec<Place> {
    if plain {
        kinds.into_iter().zip(0..).map(|(_, i)| Place::Stack(i)).collect()
    } else {
        X86.places(kinds)
    }
}

/// An argument of a function of C.
#[derive(Clone, Copy)]
enum Arg<'a> {
    Pass(&'a Pass),
    /// The class that gets a message.
    Class(&'a str),
    Selector(&'a str),
}

/// The registers for integers, in the order of C.
fn ints(abi: Abi) -> &'static [u8] {
    if abi == Abi::Microsoft {
        &WINDOWS_INTS
    } else {
        &INTS
    }
}

struct Stub<'a, 'b> {
    asm: &'a mut Asm,
    abi: Abi,
    plain: bool,
    /// The code for each function that C may call, which has to be written.
    entries: &'a mut Vec<(Label, &'b Entry)>,
}

/// `rsp + at`
fn sp(at: u32) -> Rm {
    based(RSP, at as i32)
}

fn reg(abi: Abi, to: To) -> Option<u8> {
    match to {
        To::Int(r) => Some(ints(abi)[r as usize]),
        To::Float(r) => Some(XMM0 + r),
        To::Stack(_) => None,
    }
}

impl<'b> Stub<'_, 'b> {
    /// `r` = what a parameter without a number of the program is.
    fn fixed(&mut self, r: u8, arg: Arg<'b>, library: &str) {
        match arg {
            Arg::Class(name) => {
                let at = used(self.asm).pointer(Some(library), &format!("_OBJC_CLASS_$_{name}"));
                mov_r_rm(self.asm, r, at);
            }
            Arg::Selector(name) => {
                let at = used(self.asm).selector(name);
                mov_r_rm(self.asm, r, at);
            }
            Arg::Pass(Pass::Is(n)) => mov_r_imm(self.asm, r, *n, false),
            Arg::Pass(Pass::Function(e)) => {
                let l = self.entry(e);
                self.asm.address_of(r, l);
            }
            Arg::Pass(_) => unreachable!("it has a number"),
        }
    }

    /// The code through which C calls `e`.
    fn entry(&mut self, e: &'b Entry) -> Label {
        let known = self.entries.iter().find(|(_, k)| *k == e).map(|(l, _)| *l);
        known.unwrap_or_else(|| {
            let l = self.asm.label();
            self.entries.push((l, e));
            l
        })
    }

    /// Calls the function, whose pointer is at `target` if the program has it. `memory`: its result is a struct in memory.
    fn call(&mut self, import: &vow_ir::Import, target: Option<Rm>, message: bool, memory: bool, floats: Option<u8>) {
        if let Some(n) = floats {
            mov_r_imm(self.asm, RAX, n.into(), false);
        }
        let f = used(self.asm);
        let at = if let Some(at) = target {
            Some(at)
        } else if f.windows {
            None
        } else if message {
            Some(f.pointer(Some(OBJC), if memory { "_objc_msgSend_stret" } else { "_objc_msgSend" }))
        } else {
            let symbol = f.symbol(&import.name);
            Some(f.pointer(Some(&import.module), &symbol))
        };
        if self.plain {
            keep_memory(self.asm);
        }
        match at {
            Some(at) => call_at(self.asm, at),
            None => call_on_windows(self.asm, Some(&import.module), &import.name),
        }
        usual_mode(self.asm);
        if self.plain {
            take_memory(self.asm);
        }
    }

    /// `d` = the pointer for the address of the program in `r`.
    fn pointer(&mut self, d: u8, r: u8) {
        if self.plain {
            lea(self.asm, d, Rm::M { base: Some(r), index: Some((R15, 0)), disp: 0 });
        } else {
            lea(self.asm, d, based(r, HEAP));
            moved(self.asm, d);
        }
    }

    fn write(&mut self, import: &'b vow_ir::Import, c: &'b Import) {
        let start = self.asm.code.len();
        self.body(import, c);
        x86win::framed_for_c(self.asm, start);
    }

    fn body(&mut self, import: &'b vow_ir::Import, c: &'b Import) {
        let message = message_of(import);
        let mut args: Vec<Arg> = c.args.iter().map(Arg::Pass).collect();
        if let Some(Message { to_class, class, selector }) = message {
            if to_class {
                args.insert(0, Arg::Class(class));
            }
            args.insert(1, Arg::Selector(selector));
        }
        let shapes: Vec<Shape> = args.iter().map(|a| if let Arg::Pass(p) = a { shape(p) } else { Shape::Word }).collect();
        let plan = plan(self.abi, &shapes, c.ret.as_ref());
        args.retain(|a| !matches!(a, Arg::Pass(Pass::Rest | Pass::Target)));
        let from = places(self.plain, c.takes().map(class));
        let results = places(self.plain, results(c));
        let floats = (plan.variadic && self.abi == Abi::SystemV).then_some(plan.floats);
        // rbp has the stack pointer of the program, which need not be a multiple of 16.
        x86rt::push(self.asm, RBP);
        mov_r_rm(self.asm, RBP, Rm::R(RSP));
        let shadow = self.abi.shadow();
        // On Windows a float of a function with `...` is in two registers.
        let twice = plan.variadic && shadow != 0;
        if !self.plain && only_numbers(c) && plan.stack == shadow && on_stack(&from) == 0 && !twice {
            if shadow != 0 {
                alu_imm(self.asm, 5, Rm::R(RSP), shadow as i32);
            }
            alu_imm(self.asm, 4, Rm::R(RSP), -16);
            let given: Vec<To> =
                plan.given.iter().map(|g| if let Given::Pieces(p) = g { p[0].to } else { unreachable!("a number") }).collect();
            self.in_registers(import, &args, &given, &from);
            self.call(import, None, message.is_some(), false, floats);
            if let Some(v) = &c.ret {
                let n = v.numbers[0].1;
                let to = if n.float { XMM0 } else { ARG_REGS[0] };
                if !n.float {
                    load_as(self.asm, n, to, Rm::R(RAX));
                    if n.bytes == 8 {
                        mov_r_rm(self.asm, to, Rm::R(RAX));
                    }
                    if n.truth {
                        truth(self.asm, to);
                    }
                } else if n.bytes == 4 {
                    widen(self.asm, to, to);
                }
            }
            return self.leave();
        }

        // The images of the arguments and of the result, behind what C gets on the stack.
        let mut room = plan.stack.next_multiple_of(16);
        let unit = if self.abi == Abi::Microsoft { 16 } else { 8 };
        let mut take = |bytes: u32| {
            // Windows wants each copy of a struct at such a place.
            let at = room.next_multiple_of(unit);
            room = at + bytes;
            at
        };
        let value = |a: &Arg<'b>| match a {
            Arg::Pass(Pass::Value(v) | Pass::In(v) | Pass::Out(v) | Pass::InOut(v)) => Some(v),
            _ => None,
        };
        let images: Vec<u32> = args.iter().map(|a| take(value(a).map_or(8, image))).collect();
        let result = take(c.ret.as_ref().map_or(0, image));
        let target = (c.args.first() == Some(&Pass::Target)).then(|| sp(take(8)));
        let room = room.next_multiple_of(16);
        touch(self.asm, room as i32);
        alu_imm(self.asm, 5, Rm::R(RSP), room as i32);
        alu_imm(self.asm, 4, Rm::R(RSP), -16);
        // Above rbp are its old value and the return address.
        let above = |i: u32| based(RBP, 16 + 8 * i as i32);

        let mut next = from.iter();
        if let Some(at) = target {
            match next.next().expect("a place for each number") {
                Place::Reg(r) => mov_rm_r(self.asm, at, *r),
                Place::Stack(i) => {
                    mov_r_rm(self.asm, RAX, above(*i));
                    mov_rm_r(self.asm, at, RAX);
                }
            }
        }
        for (a, at) in args.iter().zip(&images) {
            let Arg::Pass(p) = a else { continue };
            let single = matches!(p, Pass::Value(v) if !v.structure) || **p == Pass::Address;
            if let (Some(v), false) = (value(a), single) {
                // What lies between the numbers is 0.
                (0..image(v)).step_by(8).for_each(|k| zero(self.asm, sp(at + k)));
            }
            for (offset, n) in p.takes() {
                let mut r = match next.next().expect("a place for each number") {
                    Place::Reg(r) => *r,
                    Place::Stack(i) => {
                        let r = if n.float { FTEMP } else { RAX };
                        mov_r_rm(self.asm, r, above(*i));
                        r
                    }
                };
                if **p == Pass::Address {
                    self.pointer(RAX, r);
                    r = RAX;
                }
                store_number(self.asm, *n, !single, r, sp(at + offset));
            }
        }

        for ((a, given), at) in args.iter().zip(&plan.given).zip(&images) {
            let pieces = match given {
                Given::Pieces(pieces) => pieces,
                Given::Copy(to) => {
                    let r = reg(self.abi, *to).unwrap_or(RAX);
                    lea(self.asm, r, sp(*at));
                    if let To::Stack(k) = to {
                        mov_rm_r(self.asm, sp(*k), RAX);
                    }
                    continue;
                }
            };
            if matches!(a, Arg::Pass(Pass::Value(_) | Pass::Address)) {
                pieces.iter().for_each(|p| self.pass(p, *at));
                continue;
            }
            let r = reg(self.abi, pieces[0].to).unwrap_or(RAX);
            match a {
                Arg::Pass(Pass::In(_) | Pass::Out(_) | Pass::InOut(_)) => lea(self.asm, r, sp(*at)),
                a => self.fixed(r, *a, &import.module),
            }
            if let To::Stack(k) = pieces[0].to {
                mov_rm_r(self.asm, sp(k), RAX);
            }
        }
        if plan.back == Back::Memory {
            lea(self.asm, ints(self.abi)[0], sp(result));
        }
        self.call(import, target, message.is_some(), plan.back == Back::Memory, floats);

        if let Back::Pieces(pieces) = &plan.back {
            for p in pieces {
                match p.to {
                    To::Int(r) => mov_rm_r(self.asm, sp(result + p.at), BACK[r as usize]),
                    To::Float(r) => store_as(self.asm, p.bytes, XMM0 + r, sp(result + p.at)),
                    To::Stack(_) => unreachable!("a result is in registers"),
                }
            }
        }
        // Every number that comes back, with its place in the frame.
        let ret = c.ret.iter().flat_map(|v| v.numbers.iter().map(|(at, n)| (result + at, *n)));
        let outs = args.iter().zip(&images).filter_map(|(a, at)| if let Arg::Pass(p) = a { Some((p, at)) } else { None });
        let outs = outs.flat_map(|(p, at)| p.gives().iter().map(move |(k, n)| (at + k, *n)));
        let gives: Vec<(u32, CNumber)> = ret.chain(outs).collect();
        let (tag, to) = results.split_at(results.len() - gives.len());
        let skip = on_stack(&from) as u32;
        for ((from, n), to) in gives.iter().zip(to) {
            match to {
                Place::Reg(r) => load_number(self.asm, *n, *r, sp(*from)),
                Place::Stack(i) => {
                    let r = if n.float { FTEMP } else { RAX };
                    load_number(self.asm, *n, r, sp(*from));
                    mov_rm_r(self.asm, above(skip + i), r);
                }
            }
        }
        match tag {
            [Place::Reg(r)] => mov_r_imm(self.asm, *r, 0, false),
            [Place::Stack(i)] => zero(self.asm, above(skip + i)),
            _ => {}
        }
        self.leave();
    }

    fn leave(&mut self) {
        mov_r_rm(self.asm, RSP, Rm::R(RBP));
        x86rt::pop(self.asm, RBP);
        self.asm.bytes(&[0xC3]);
    }

    /// Puts a part of the image at `rsp + at` where C has it.
    fn pass(&mut self, p: &Piece, at: u32) {
        let from = sp(at + p.at);
        match (p.to, reg(self.abi, p.to)) {
            (To::Float(_), Some(r)) => load_as(self.asm, CNumber { bytes: p.bytes, ..CNumber::DOUBLE }, r, from),
            (_, Some(r)) => mov_r_rm(self.asm, r, from),
            (To::Stack(k), _) => {
                // What is above a smaller number does not matter: the images have 8 bytes.
                mov_r_rm(self.asm, RAX, from);
                mov_rm_r(self.asm, sp(k), RAX);
            }
            _ => unreachable!("a place that is no register"),
        }
    }

    /// Puts the arguments, which are numbers in registers on both sides, where C has them. No two of these moves
    /// are in each other's way in both directions: C has an integer in the register that the
    /// program has it in, or in one further on in the order of C. The same holds for floats, which on System V stay where they are.
    fn in_registers(&mut self, import: &vow_ir::Import, args: &[Arg<'b>], given: &[To], from: &[Place]) {
        let mut from = from.iter();
        let mut moves: Vec<(u8, u8, bool)> = Vec::new();
        let mut floats: Vec<(u8, u8, u8)> = Vec::new();
        for (a, to) in args.iter().zip(given) {
            let to = reg(self.abi, *to).expect("nothing is on the stack");
            let (n, address) = match a {
                Arg::Pass(Pass::Value(v)) => (v.numbers[0].1, false),
                Arg::Pass(Pass::Address) => (CNumber::WORD, true),
                _ => continue,
            };
            let Some(Place::Reg(r)) = from.next() else { unreachable!("a register for each number") };
            if !n.float {
                moves.push((to, *r, address));
            } else {
                floats.push((to, *r, n.bytes));
            }
        }
        for (to, r, bytes) in floats.into_iter().rev() {
            if bytes == 4 {
                narrow(self.asm, to, r);
            } else if to != r {
                mov_r_rm(self.asm, to, Rm::R(r));
            }
        }
        while !moves.is_empty() {
            let free = moves.iter().position(|(to, r, _)| !moves.iter().any(|m| m.1 == *to && m.1 != *r));
            let (to, r, address) = moves.remove(free.expect("there is no circle of moves"));
            if address {
                self.pointer(to, r);
            } else {
                mov_r_rm(self.asm, to, Rm::R(r));
            }
        }
        for (a, to) in args.iter().zip(given) {
            if !matches!(a, Arg::Pass(Pass::Value(_) | Pass::Address)) {
                self.fixed(reg(self.abi, *to).expect("nothing is on the stack"), *a, &import.module);
            }
        }
    }
}

/// The pointer of C in `r` becomes an address of the program ([`Pass::Memory`]), in a library.
fn memory_address(asm: &mut Asm, plain: bool, r: u8) {
    let null = asm.label();
    enc(asm, true, false, &[0x85], r, Rm::R(r)); // test
    asm.jcc(0x4, null);
    if plain || asm.reach() == Reach::R15 {
        enc(asm, true, false, &[0x2B], r, Rm::R(R15)); // sub
    } else {
        own(asm, 0x2B, r, OWN + GS);
        alu_imm(asm, 5, Rm::R(r), HEAP);
    }
    asm.bind(null);
}

/// Puts the numbers that the function has just given, in the places `gives`, into the struct `v` at `rsp + at`. Those on the
/// stack are behind its `given` arguments there.
fn take_struct(asm: &mut Asm, v: &CValue, gives: &[Place], given: u32, at: u32) {
    // What lies between the numbers is 0: C sees nothing else of the program.
    (0..image(v)).step_by(8).for_each(|k| zero(asm, sp(at + k)));
    let numbers = || v.numbers.iter().zip(&gives[gives.len() - v.numbers.len()..]);
    // First those in registers, since the others need one.
    for ((k, n), place) in numbers() {
        if let Place::Reg(r) = place {
            store_number(asm, *n, true, *r, sp(at + k));
        }
    }
    for ((k, n), place) in numbers() {
        if let Place::Stack(i) = place {
            let r = if n.float { FTEMP } else { RAX };
            mov_r_rm(asm, r, sp(8 * (given + i)));
            store_number(asm, *n, true, r, sp(at + k));
        }
    }
}

/// Gives the struct `v` at `rsp + at` to C, just before the function returns. `wanted`: where the address is at which C wants it.
fn give_struct(asm: &mut Asm, v: &CValue, back: &Back, at: u32, wanted: Option<u32>) {
    if let Back::Pieces(pieces) = back {
        for p in pieces {
            match p.to {
                To::Int(r) => mov_r_rm(asm, BACK[r as usize], sp(at + p.at)),
                To::Float(r) => load_as(asm, CNumber { bytes: p.bytes, ..CNumber::DOUBLE }, XMM0 + r, sp(at + p.at)),
                To::Stack(_) => unreachable!("a result is in registers"),
            }
        }
        return;
    }
    mov_r_rm(asm, RAX, sp(wanted.expect("the place for the result")));
    // Not one byte more than it has.
    let mut done = 0;
    while done < v.size {
        let bytes = [8, 4, 2, 1].into_iter().find(|b| u32::from(*b) <= v.size - done).unwrap_or(1);
        load_as(asm, CNumber { bytes, signed: false, ..CNumber::WORD }, RCX, sp(at + done));
        store_as(asm, bytes, RCX, based(RAX, done as i32));
        done += u32::from(bytes);
    }
}

/// What C calls for a function of the program, whose code is at `to`.
fn entry(asm: &mut Asm, e: &Entry, to: Label) {
    let (plain, abi, start) = (used(asm).plain, abi(asm), asm.code.len());
    let shapes: Vec<Shape> = e.args.iter().map(shape).collect();
    let plan = plan(abi, &shapes, e.ret.as_ref());
    let kinds: Vec<_> = e.args.iter().flat_map(|a| a.takes().iter().map(|(_, n)| class(*n))).collect();
    let places = places(plain, kinds);
    let given = on_stack(&places) as u32;
    let structure = e.ret.as_ref().filter(|v| v.structure);
    let gives = self::places(plain, foreign::given(structure.iter().flat_map(|v| v.numbers.iter().map(|(_, n)| *n))));
    // Where `gs` is kept in a library, and behind it the mode of C.
    let kept = (8 * (given + 1.max(on_stack(&gives) as u32))).next_multiple_of(16);
    let mode = kept + 8;
    let mut room = kept + 16;
    let images: Vec<u32> = e
        .args
        .iter()
        .map(|a| {
            let bytes = if let Pass::Value(v) = a { image(v) } else { 8 };
            room += bytes;
            room - bytes
        })
        .collect();
    // A struct that the function gives, and behind it where C wants it, if that is in memory.
    let result = room;
    room += structure.map_or(0, |v| image(v) + 8);
    let wanted = structure.filter(|_| plan.back == Back::Memory).map(|v| result + image(v));
    let windows = abi == Abi::Microsoft;
    // Unwind data says only multiples of 16.
    let floats = if windows { room.next_multiple_of(16) } else { room };
    room = floats + if windows { 16 * WINDOWS_FLOATS.len() as u32 } else { 0 };
    let mut steps = Vec::new();
    x86rt::push(asm, RBP);
    steps.push((1, Step::Push(RBP)));
    mov_r_rm(asm, RBP, Rm::R(RSP));
    let more = if windows { &WINDOWS_SAVED[..] } else { &[] };
    let saved = CALLEE_SAVED.iter().filter(|r| **r != RBP).chain(more);
    for r in saved.clone() {
        x86rt::push(asm, *r);
        steps.push(((asm.code.len() - start) as u8, Step::Push(*r)));
    }
    let mut start = start;
    if windows {
        // C may look for its callers through this function, and finds all that it keeps by `rsp`, which stays where it is from here on.
        let above = 8 * (steps.len() as u32 + 1);
        room = (room + above).next_multiple_of(16) - above;
        touch(asm, room as i32);
        alu_imm(asm, 5, Rm::R(RSP), room as i32);
        start = x86win::framed_for_c_as(asm, start, &steps);
        steps.push((0, Step::Lower(room as i32)));
        // movups
        WINDOWS_FLOATS.zip(0..).for_each(|(r, k)| enc(asm, false, false, &[0x0F, 0x11], r, sp(floats + 16 * k)));
        steps.iter_mut().for_each(|s| s.0 = 0);
        start = x86win::framed_for_c_as(asm, start, &steps);
        steps.extend(WINDOWS_FLOATS.zip(0..).map(|(r, k)| (0, Step::Float(r - XMM0, (floats + 16 * k) as i32))));
    } else {
        touch(asm, room as i32);
        alu_imm(asm, 5, Rm::R(RSP), room as i32);
        alu_imm(asm, 4, Rm::R(RSP), -16);
    }

    // What C gave goes to the frame, since the next call destroys the registers.
    if let Some(at) = wanted {
        mov_rm_r(asm, sp(at), ints(abi)[0]);
    }
    for (given, at) in plan.given.iter().zip(&images) {
        let pointer = |to: &To| vec![Piece { at: 0, bytes: 8, to: *to }];
        for p in &(match given {
            Given::Pieces(pieces) => pieces.clone(),
            // The pointer to the struct.
            Given::Copy(to) => pointer(to),
        }) {
            let r = reg(abi, p.to).unwrap_or(RAX);
            if let To::Stack(k) = p.to {
                mov_r_rm(asm, RAX, based(RBP, 16 + k as i32));
            }
            store_as(asm, if r >= XMM0 { p.bytes } else { 8 }, r, sp(at + p.at));
        }
    }
    take_mode(asm, sp(mode), sp(mode + 4));
    let (stranger, null) = (used(asm).stranger, used(asm).null);
    let library = used(asm).library.as_ref().map(|l| (l.enter, l.leave));
    if let Some((enter, _)) = library {
        asm.call(enter);
        mov_rm_r(asm, sp(kept), RAX);
        if windows {
            x86win::load_memory(asm);
        }
    } else if windows {
        x86win::load_memory(asm);
        if used(asm).threads {
            x86win::load_block(asm, RAX);
            enc(asm, true, false, &[0x85], RAX, Rm::R(RAX)); // test
            asm.jcc(0x4, stranger);
        } else {
            x86win::this_thread(asm);
            enc(asm, true, false, &[0x3B], RAX, Rm::Abs(crate::state::x86::FOREIGN_THREAD)); // cmp
            asm.jcc(0x5, stranger);
        }
    } else if used(asm).macos {
        x86mac::if_stranger(asm, stranger);
    } else {
        mov_r_rm(asm, RDI, KEY);
        libc(asm, "pthread_getspecific");
        enc(asm, true, false, &[0x85], RAX, Rm::R(RAX)); // test
        asm.jcc(0x4, stranger);
    }
    if plain {
        take_memory(asm);
    }

    let mut place = places.iter();
    for ((a, at), given) in e.args.iter().zip(&images).zip(&plan.given) {
        if let Pass::In(_) = a {
            mov_r_rm(asm, R11, sp(*at));
            enc(asm, true, false, &[0x85], R11, Rm::R(R11)); // test
            asm.jcc(0x4, null);
        }
        for (offset, n) in a.takes() {
            let to = place.next().expect("a place for each number");
            let r = match to {
                Place::Reg(r) => *r,
                Place::Stack(_) if n.float => FTEMP,
                Place::Stack(_) => RAX,
            };
            let from = if matches!(a, Pass::In(_)) || matches!(given, Given::Copy(_)) {
                mov_r_rm(asm, R11, sp(*at));
                based(R11, *offset as i32)
            } else {
                sp(at + offset)
            };
            load_number(asm, *n, r, from);
            if *a == Pass::Memory {
                memory_address(asm, plain, r);
            }
            if let Place::Stack(i) = to {
                mov_rm_r(asm, sp(8 * i), r);
            }
        }
    }
    asm.call(to);
    if let Some(v) = structure {
        take_struct(asm, v, &gives, given, result);
    } else if let Some(v) = &e.ret {
        let n = v.numbers[0].1;
        let (from, to) = if n.float { (XMM0, XMM0) } else { (ARG_REGS[0], RAX) };
        mov_r_rm(asm, to, if plain { sp(8 * given) } else { Rm::R(from) });
        if n.float && n.bytes == 4 {
            narrow(asm, to, to);
        }
    }
    if plain {
        keep_memory(asm);
    }
    if let Some((_, leave)) = library {
        mov_r_rm(asm, RSI, sp(kept));
        asm.call(leave);
    }
    let usual = asm.label();
    if_usual(asm, sp(mode), usual);
    set_mode(asm, sp(mode));
    asm.bind(usual);
    if let Some(v) = structure {
        give_struct(asm, v, &plan.back, result, wanted);
    }
    if windows {
        WINDOWS_FLOATS.zip(0..).for_each(|(r, k)| enc(asm, false, false, &[0x0F, 0x10], r, sp(floats + 16 * k)));
    }
    if windows {
        alu_imm(asm, 0, Rm::R(RSP), room as i32);
    } else {
        lea(asm, RSP, based(RBP, -8 * saved.clone().count() as i32));
    }
    saved.rev().for_each(|r| x86rt::pop(asm, *r));
    x86rt::pop(asm, RBP);
    asm.bytes(&[0xC3]);
    x86win::framed_for_c_as(asm, start, &steps);
}

/// The entry point of an executable for Linux that uses the C library, which wants to call the program itself:
/// what follows is its `main`.
pub(crate) fn enter(asm: &mut Asm) {
    let main = asm.label();
    // __libc_start_main(main, argc, argv, nothing before, nothing after, what the loader has for the end, the stack)
    mov_r_rm(asm, R9, Rm::R(RDX));
    mov_r_rm(asm, RSI, based(RSP, 0));
    lea(asm, RDX, based(RSP, 8));
    x86rt::push(asm, RAX);
    x86rt::push(asm, RSP);
    asm.address(RDI, main);
    mov_r_imm(asm, RCX, 0, false);
    mov_r_imm(asm, R8, 0, false);
    mov_r_imm(asm, RBP, 0, false);
    libc(asm, "__libc_start_main");
    asm.bytes(&[0x0F, 0x0B]); // ud2
    asm.bind(main);
    // The code behind expects what the kernel gives: a stack pointer that is a multiple of 16.
    alu_imm(asm, 5, Rm::R(RSP), 8);
}

/// Before the first instruction of a program that calls C, or of any for macOS.
pub(crate) fn start(asm: &mut Asm, program: &Program, (plain, macos): (bool, bool), library: Option<&Library>) {
    let windows = asm.windows.is_some();
    let mut imports = foreign::imports(match (macos, windows) {
        (true, _) => Target::X86_64Macos,
        (_, true) => Target::X86_64Windows,
        _ => Target::X86_64Linux,
    });
    if macos {
        // Where the code starts depends on the libraries.
        for i in program.imports.iter().filter(|i| i.c.is_some()) {
            imports.library(&i.module);
            if message_of(i).is_some() {
                imports.library(OBJC);
            }
        }
    }
    let mut f = Foreign::new(asm, imports, plain, macos);
    if let Some(l) = library {
        let start = if l.kind == Kind::Shared { elfdyn::code_start(0) } else { 0 };
        f.library =
            Some(Lib { shared: l.kind == Kind::Shared, start, enter: asm.label(), leave: asm.label(), functions: Vec::new(), count: 0 });
    }
    asm.foreign = Some(f);
    if !macos && !windows && library.is_none() {
        enter(asm);
    }
}

/// Before the program runs, and after everything else is ready.
pub(crate) fn call_start(asm: &mut Asm, threads: bool) {
    let f = used(asm);
    f.threads = threads;
    let start = f.start;
    asm.call(start);
}

/// Where the code of a program with a shared library starts. `more`: there is another segment.
pub(crate) fn code_address(asm: &Asm, more: bool) -> u64 {
    match &asm.foreign {
        Some(f) if f.macos => BASE + macho::code_start(&f.imports.libraries),
        Some(Foreign { library: Some(l), .. }) => l.start,
        _ => linux_code_address(more),
    }
}

fn linux_code_address(more: bool) -> u64 {
    BASE + elfdyn::code_start(1 + usize::from(more))
}

/// Far above the memory: the system lets the C library take its own memory behind the last segment.
const BEHIND: Zeros = (3 << 40, 4096);

/// The executable. `segment` is that of the runtime on Linux; `memory`: the program has the linear memory.
/// The first thread needs `stack` bytes, if that is known: else 0. (Only the files of macOS say it.)
pub(crate) fn finish(mut asm: Asm, segment: Option<Zeros>, memory: bool, stack: u64) -> Result<Vec<u8>, BackendError> {
    let f = asm.foreign.take().expect("a program with a shared library");
    let (imports, state) = (&f.imports, f.state());
    if f.macos {
        let start = macho::code_start(&imports.libraries);
        let code = asm.finish()?;
        if imports.functions.len() as u64 > ROOM as u64 / 8 || imports.libraries.len() > 200 {
            return Err(BackendError::limit(format!("the program uses more than {} functions of C", ROOM / 8)));
        }
        if BASE + start + code.len() as u64 > POINTERS as u64 || state > 1 << 20 {
            return Err(BackendError::limit("the program exceeds the code size limit"));
        }
        return Ok(macho::executable_x86_64(&code, imports, memory, stack));
    }
    if 8 * imports.functions.len() as u64 + elfdyn::dynamic_size(imports) > ROOM as u64 || imports.libraries.len() > 200 {
        return Err(BackendError::limit(format!("the program uses more than {} functions of C", ROOM / 8)));
    }
    let code = asm.finish()?;
    let machine = Machine::X86_64;
    let end = linux_code_address(true) + code.len() as u64 + elfdyn::tables_size(machine, imports) + 4096;
    if end > POINTERS as u64 || state > 1 << 20 {
        return Err(BackendError::limit("the program exceeds the code size limit"));
    }
    let zeros: Vec<Zeros> = segment.into_iter().chain([BEHIND]).collect();
    let place = elfdyn::Place { machine, base: BASE, pointers: POINTERS as u64, room: ROOM as u64, state, zeros: &zeros };
    Ok(elfdyn::executable(&code, imports, &place))
}

/// The stubs of the imports `called`, whose labels are in `labels` from `first` on, the functions that C calls, and what
/// both need.
pub(crate) fn code(asm: &mut Asm, program: &Program, called: &[usize], labels: &[Label], first: usize, quit: Label) {
    let (plain, abi) = (used(asm).plain, abi(asm));
    let mut entries = Vec::new();
    for k in called {
        let import = &program.imports[*k];
        let Some(c) = &import.c else { continue };
        asm.bind(labels[first + k]);
        if library::is_list(import) {
            asm.bytes(&[0xC3]);
            let functions = c.args.iter().filter_map(|a| if let Pass::Function(e) = a { Some(e) } else { None });
            let made = functions.map(|e| Stub { asm: &mut *asm, abi, plain, entries: &mut entries }.entry(e)).collect();
            used(asm).library.as_mut().expect("a program that is a library").functions = made;
            continue;
        }
        Stub { asm, abi, plain, entries: &mut entries }.write(import, c);
    }
    // In a library every thread is welcome.
    let any = !entries.is_empty() && used(asm).library.is_none();
    let null = entries.iter().any(|(_, e)| e.args.iter().any(|a| matches!(a, Pass::In(_))));
    for (label, e) in entries {
        if asm.windows.is_some() {
            x86win::called_by_c(asm, label);
        }
        asm.bind(label);
        entry(asm, e, labels[e.func.0 as usize]);
    }
    // `rsp` is a multiple of 16 where this is called.
    let start = used(asm).start;
    if asm.windows.is_some() {
        x86win::functions_of_c(asm, start, any);
        ends(asm, null, any, quit);
        return;
    }
    asm.bind(start);
    // The start of a shared library may have changed it.
    usual_mode(asm);
    alu_imm(asm, 5, Rm::R(RSP), 8);
    keep_first_memory(asm);
    if any && used(asm).macos {
        // With threads each one has its block there.
        if !used(asm).threads {
            x86mac::mark_thread(asm);
        }
    } else if any {
        mov_r_imm(asm, RDI, STATE.into(), false);
        mov_r_imm(asm, RSI, 0, false);
        libc(asm, "pthread_key_create");
        let made = asm.label();
        enc(asm, false, false, &[0x85], RAX, Rm::R(RAX)); // test eax, eax
        asm.jcc(0x4, made);
        emit_complain(asm, b"the C library has no room for a key for each thread\n");
        mov_r_imm(asm, RDI, 134, false);
        x86rt::emit_exit(asm);
        asm.bind(made);
        mov_r_rm(asm, RDI, KEY);
        mov_r_imm(asm, RSI, 1, false);
        libc(asm, "pthread_setspecific");
    }
    let selectors = used(asm).selectors.clone();
    let texts: Vec<Label> = selectors.iter().map(|_| asm.label()).collect();
    for (k, text) in texts.iter().enumerate() {
        asm.address(RDI, *text);
        let register = used(asm).pointer(Some(OBJC), "_sel_registerName");
        call_at(asm, register);
        mov_rm_r(asm, Rm::Abs(SELECTORS + 8 * k as i32), RAX);
    }
    alu_imm(asm, 0, Rm::R(RSP), 8);
    asm.bytes(&[0xC3]);
    for (text, name) in texts.iter().zip(&selectors) {
        asm.bind(*text);
        asm.bytes(name.as_bytes());
        asm.bytes(&[0]);
    }
    ends(asm, null, any, quit);
}

/// What ends the program: C gives a null pointer where a value has to be, if it can (`null`), or calls a proc on a thread of its own, if there is any.
fn ends(asm: &mut Asm, null: bool, any: bool, quit: Label) {
    let (stranger, no_value) = (used(asm).stranger, used(asm).null);
    asm.bind(no_value);
    if null {
        emit_complain(asm, NO_VALUE);
        mov_r_imm(asm, RDI, 133, false);
        asm.jmp(quit);
    }
    asm.bind(stranger);
    if any {
        emit_complain(asm, b"C called a proc of the program on a thread that the program did not start\n");
        mov_r_imm(asm, RDI, 133, false);
        x86rt::emit_exit(asm);
    }
}

// ---------------------------------------------------------------------------------------
// Libraries (`library.rs`)

/// What touches a frame of so many bytes that is about to be made, in steps that no guard page of a stack fits
/// between. Destroys the flags.
pub(crate) fn touches(frame: i32) -> Vec<u8> {
    let steps = (1..).map(|k| k * STEP as i32).take_while(|at| *at <= frame);
    // or qword [rsp - at], 0
    steps.flat_map(|at| [&[0x48, 0x83, 0x8C, 0x24][..], &(-at).to_le_bytes(), &[0]].concat()).collect()
}

/// The same in the code of a library or a program for Windows, and nothing in that of another program.
pub(crate) fn touch(asm: &mut Asm, frame: i32) {
    if asm.reach() != Reach::Fixed {
        asm.bytes(&touches(frame));
    }
}

/// An instruction with the operands `r` (or more of the opcode) and byte `at` of the
/// data of the library: its table of pointers, and behind [`ROOM`] its state.
fn own(asm: &mut Asm, op: u8, r: u8, at: u64) {
    asm.bytes(&[0x48 | (r >> 3) << 2, op, (r & 7) << 3 | 5]);
    asm.data_refs.push((asm.code.len(), at));
    asm.bytes(&[0; 4]);
}

const LOAD: u8 = 0x8B;
const STORE: u8 = 0x89;
/// Where the state is that `library.rs` describes.
const OWN: u64 = ROOM as u64;

/// Calls a function of the C library through the table of the file, which is there before the memory is.
fn libc_at_once(asm: &mut Asm, name: &str) {
    let f = used(asm);
    let k = f.imports.pointer(&f.imports.libraries[0].clone(), name);
    own(asm, 0xFF, 2, 8 * k as u64);
}

/// `rax` = what is different for each thread.
fn this_thread(asm: &mut Asm) {
    asm.bytes(&[0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0]); // mov rax, fs:[0]
}

/// Whether the program is a library.
pub(crate) fn is_library(asm: &Asm) -> bool {
    asm.foreign.as_ref().is_some_and(|f| f.library.is_some())
}

/// Whether it is a shared one, a file of its own.
pub(crate) fn is_shared(asm: &Asm) -> bool {
    asm.foreign.as_ref().and_then(|f| f.library.as_ref()).is_some_and(|l| l.shared)
}

/// In a library and on Windows: the address in `r` becomes the real one. Destroys the flags.
pub(crate) fn moved(asm: &mut Asm, r: u8) {
    if asm.reach() == Reach::R15 {
        lea(asm, r, Rm::M { base: Some(R15), index: Some((r, 0)), disp: -HEAP });
    } else if is_library(asm) {
        own(asm, 0x03, r, OWN + GS); // add
    }
}

/// The memory of the state and of the pointers: everything below that of the program.
const LOW: i32 = HEAP - POINTERS;
/// The bytes in front of [`HEAP`] with the state of `x86rt.rs`.
const RUNTIME: i32 = 1 << 17;

const ARCH_PRCTL: i64 = 158;

/// What sets `gs` or, if not, reads it: with an instruction, or from the kernel where that does not allow it.
fn gs(asm: &mut Asm, set: bool) {
    let (slow, done) = (asm.label(), asm.label());
    own(asm, LOAD, RAX, OWN + FAST);
    enc(asm, true, false, &[0x85], RAX, Rm::R(RAX)); // test
    asm.jcc(0x4, slow);
    if set {
        asm.bytes(&[0xF3, 0x48, 0x0F, 0xAE, 0xDE]); // wrgsbase rsi
    } else {
        asm.bytes(&[0xF3, 0x48, 0x0F, 0xAE, 0xC8]); // rdgsbase rax
    }
    asm.jmp(done);
    asm.bind(slow);
    if set {
        mov_r_imm(asm, RDI, 0x1001, false); // ARCH_SET_GS
    } else {
        x86rt::push(asm, RAX);
        mov_r_rm(asm, RSI, Rm::R(RSP));
        mov_r_imm(asm, RDI, 0x1004, false); // ARCH_GET_GS
    }
    mov_r_imm(asm, RAX, ARCH_PRCTL, false);
    asm.bytes(&[0x0F, 0x05]); // syscall
    if !set {
        x86rt::pop(asm, RAX);
    }
    asm.bind(done);
}

/// `enter` and `leave` of a library, and the start of the function that sets it up, which goes on behind this until
/// [`end_of_setup`]. `enter` gives in `rax` what `gs` was, and `leave` gets it in `rsi`. They destroy what a function of
/// C may; `leave` keeps `rax` and `xmm0`. `heap`: the initial size of the memory of the program, if that is to be behind
/// the state. Then `rbx` is the size that is reserved, at the end of this.
pub(crate) fn setup(asm: &mut Asm, uses: &Uses, io: &Labels, heap: Option<i64>) {
    let (enter, leave) = used(asm).library.as_ref().map(|l| (l.enter, l.leave)).expect("a library");
    if asm.windows.is_some() {
        return x86win::setup(asm, uses, io, (enter, leave));
    }
    let (again, setup) = (asm.label(), asm.label());
    asm.bind(enter);
    alu_imm(asm, 5, Rm::R(RSP), 8);
    this_thread(asm);
    // Only this thread writes its own number there.
    own(asm, 0x3B, RAX, OWN + OWNER); // cmp
    asm.jcc(0x4, again);
    own(asm, LEA, RDI, OWN + LOCK);
    libc_at_once(asm, "pthread_mutex_lock");
    this_thread(asm);
    own(asm, STORE, RAX, OWN + OWNER);
    own(asm, LOAD, RAX, OWN + STARTED);
    enc(asm, true, false, &[0x85], RAX, Rm::R(RAX)); // test
    asm.jcc(0x5, again);
    asm.call(setup);
    mov_r_imm(asm, RAX, 1, false);
    own(asm, STORE, RAX, OWN + STARTED);
    asm.bind(again);
    own(asm, LOAD, RAX, OWN + DEPTH);
    alu_imm(asm, 0, Rm::R(RAX), 1);
    own(asm, STORE, RAX, OWN + DEPTH);
    // Also on a level further in: C may have called another library in between.
    gs(asm, false);
    mov_rm_r(asm, sp(0), RAX);
    own(asm, LOAD, RSI, OWN + GS);
    gs(asm, true);
    x86rt::pop(asm, RAX);
    asm.bytes(&[0xC3]);

    let (inner, done) = (asm.label(), asm.label());
    asm.bind(leave);
    alu_imm(asm, 5, Rm::R(RSP), 24);
    mov_rm_r(asm, sp(0), RAX);
    mov_rm_r(asm, sp(8), XMM0);
    mov_rm_r(asm, sp(16), RSI);
    own(asm, LOAD, RAX, OWN + DEPTH);
    alu_imm(asm, 5, Rm::R(RAX), 1);
    asm.jcc(0x5, inner);
    // A terminal that is held stays so: this is not the end of the program.
    if uses.prints() {
        asm.call(io.raw_flush);
    }
    mov_r_rm(asm, RSI, sp(16));
    gs(asm, true);
    mov_r_imm(asm, RAX, 0, false);
    own(asm, STORE, RAX, OWN + DEPTH);
    own(asm, STORE, RAX, OWN + OWNER);
    own(asm, LEA, RDI, OWN + LOCK);
    libc_at_once(asm, "pthread_mutex_unlock");
    asm.jmp(done);
    asm.bind(inner);
    own(asm, STORE, RAX, OWN + DEPTH);
    gs(asm, true);
    asm.bind(done);
    mov_r_rm(asm, RAX, sp(0));
    mov_r_rm(asm, XMM0, sp(8));
    alu_imm(asm, 0, Rm::R(RSP), 24);
    asm.bytes(&[0xC3]);

    asm.bind(setup);
    CALLEE_SAVED.iter().for_each(|r| x86rt::push(asm, *r));
    alu_imm(asm, 5, Rm::R(RSP), 8);
    mov_r_imm(asm, RDI, 26, false); // AT_HWCAP2
    libc_at_once(asm, "getauxval");
    alu_imm(asm, 4, Rm::R(RAX), 2); // HWCAP2_FSGSBASE
    own(asm, STORE, RAX, OWN + FAST);
    gs(asm, false);
    mov_rm_r(asm, sp(0), RAX);

    let (attempt, got, whole, failed) = (asm.label(), asm.label(), asm.label(), asm.label());
    mov_r_imm(asm, RBX, if heap.is_some() { x86::RESERVE as i64 } else { 0 }, false);
    asm.bind(attempt);
    // Where the kernel finds room.
    mov_r_imm(asm, RDI, 0, false);
    lea(asm, RSI, based(RBX, LOW));
    mov_r_imm(asm, RDX, 0, false); // PROT_NONE
    mov_r_imm(asm, R10, 0x4022, false); // MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE
    mov_r_imm(asm, R8, -1, false);
    mov_r_imm(asm, R9, 0, false);
    mov_r_imm(asm, RAX, 9, false); // mmap
    asm.bytes(&[0x0F, 0x05]); // syscall
    alu_imm(asm, 7, Rm::R(RAX), -4096);
    asm.jcc(0x6, got); // unsigned: not an error code
    if let Some(initial) = heap {
        asm.bytes(&[0x48, 0xD1, 0xEB]); // shr rbx, 1
        alu_imm(asm, 7, Rm::R(RBX), initial as i32);
        asm.jcc(0x3, attempt); // jae
    }
    asm.bind(failed);
    emit_complain(asm, b"out of memory\n");
    mov_r_imm(asm, RDI, 134, false);
    x86rt::emit_exit(asm);
    asm.bind(got);
    mov_r_rm(asm, RBP, Rm::R(RAX));
    if let Some(initial) = heap {
        // Limited: give half back, so the stack and the kernel keep room.
        mov_r_imm(asm, RCX, x86::RESERVE as i64, false);
        enc(asm, true, false, &[0x3B], RBX, Rm::R(RCX)); // cmp
        asm.jcc(0x4, whole);
        alu_imm(asm, 7, Rm::R(RBX), 2 * initial as i32);
        asm.jcc(0x2, whole);
        asm.bytes(&[0x48, 0xD1, 0xEB]); // shr rbx, 1
        lea(asm, RDI, Rm::M { base: Some(RBP), index: Some((RBX, 0)), disp: LOW });
        mov_r_rm(asm, RSI, Rm::R(RBX));
        mov_r_imm(asm, RAX, 11, false); // munmap
        asm.bytes(&[0x0F, 0x05]); // syscall
    }
    asm.bind(whole);
    // The two parts that are used, both small, may be read and written.
    for (at, size) in [(0, ROOM + 4096), (LOW - RUNTIME, RUNTIME)] {
        lea(asm, RDI, based(RBP, at));
        mov_r_imm(asm, RSI, size.into(), false);
        mov_r_imm(asm, RDX, 3, false); // PROT_READ | PROT_WRITE
        mov_r_imm(asm, RAX, 10, false); // mprotect
        asm.bytes(&[0x0F, 0x05]); // syscall
        enc(asm, true, false, &[0x85], RAX, Rm::R(RAX)); // test
        asm.jcc(0x5, failed);
    }
    lea(asm, RSI, based(RBP, -POINTERS));
    own(asm, STORE, RSI, OWN + GS);
    gs(asm, true);
    own(asm, LEA, RSI, 0);
    mov_r_rm(asm, RDI, Rm::R(RBP));
    asm.bytes(&[0xB9]); // mov ecx, the number of pointers
    let count = asm.code.len();
    used(asm).library.as_mut().expect("a library").count = count;
    asm.bytes(&[0; 4]);
    asm.bytes(&[0xF3, 0x48, 0xA5]); // rep movsq
}

/// The end of the function that sets a library up.
pub(crate) fn end_of_setup(asm: &mut Asm) {
    if asm.windows.is_some() {
        return x86win::end_of_setup(asm);
    }
    // `enter` reads it again.
    mov_r_rm(asm, RSI, sp(0));
    gs(asm, true);
    alu_imm(asm, 0, Rm::R(RSP), 8);
    CALLEE_SAVED.iter().rev().for_each(|r| x86rt::pop(asm, *r));
    asm.bytes(&[0xC3]);
}

pub(crate) fn finish_library(mut asm: Asm, library: &Library) -> Result<Vec<u8>, BackendError> {
    let mut f = asm.foreign.take().expect("a program with a shared library");
    let lib = f.library.take().expect("a library");
    let imports = f.imports;
    let shared = library.kind == Kind::Shared;
    if 8 * imports.functions.len() as u64 + elfdyn::dynamic_size(&imports) > ROOM as u64 || imports.libraries.len() > 200 {
        return Err(BackendError::limit(format!("the library uses more than {} functions of C", ROOM / 8)));
    }
    let start = lib.start;
    let place = |l: &Label| asm.place(*l).map(|at| start + at).ok_or_else(|| BackendError::new("a function without code"));
    let places = lib.functions.iter().map(place).collect::<Result<Vec<u64>, _>>()?;
    let symbols: Vec<(String, u64)> = library.symbols.iter().cloned().zip(places).collect();
    let refs = std::mem::take(&mut asm.data_refs);
    let mut code = asm.finish()?;
    let size = code.len() as u64;
    let mut write = |at: usize, v: i64| {
        let v = i32::try_from(v).map_err(|_| BackendError::limit("the library exceeds the code size limit"))?;
        code[at..at + 4].copy_from_slice(&v.to_le_bytes());
        Ok::<(), BackendError>(())
    };
    write(lib.count, imports.functions.len() as i64)?;
    if shared {
        let machine = Machine::X86_64;
        let end = start + size + elfdyn::library_tables(machine, &imports, library) + 8;
        let pointers = end.next_multiple_of(1 << 12);
        for (at, to) in &refs {
            write(*at, (pointers + to) as i64 - (start as i64 + *at as i64 + 4))?;
        }
        let place = elfdyn::Place { machine, base: 0, pointers, room: ROOM as u64, state: library::STATE, zeros: &[] };
        return Ok(elfdyn::library(&code, &imports, &place, &library.name, &symbols));
    }
    let refs = refs.iter().map(|(at, to)| Ref { at: *at as u64, to: Data::of(*to, ROOM as u64) }).collect();
    let code = Code { bytes: code, align: library::ALIGN, symbols, refs, imports, state: library::STATE };
    let object = object::elf(Machine::X86_64, &code);
    Ok(if library.kind == Kind::Archive { object::archive(&object, &code.symbols, false) } else { object })
}
