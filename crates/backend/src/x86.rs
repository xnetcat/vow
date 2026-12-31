//! x86-64 Linux emitter: machine code and a static ELF executable around it.
//!
//! # Frames
//!
//! Every function keeps `rsp` fixed after its prologue (`push rbp; mov rbp, rsp;
//! sub rsp, 8 * frame`), with `frame` even so that `rsp` is 16-byte aligned at every
//! `call`. All values live in 8-byte stack slots:
//!
//! ```text
//!   rbp + 16 + 8 * (P + j)   return slot j        (in the caller's outgoing area)
//!   rbp + 16 + 8 * i         parameter slot i     (in the caller's outgoing area)
//!   rbp + 8                  return address
//!   rbp                      saved rbp
//!   rbp - 8 * (1 + s)        local slot s         (non-parameter IR locals, in order)
//!   rbp - 8 * (1 + L + t)    temporary slot t
//!   rsp + 8 * k              outgoing slot k      (arguments, then results, of a call)
//! ```
//!
//! # Calling convention
//!
//! The caller stores the argument slots at `rsp + 8 * i` (`i < P`), executes `call`, and
//! finds the `R` result slots at `rsp + 8 * (P + j)`. No register carries a value across
//! a call or across expressions, so there are no callee-saved registers to preserve;
//! `rax`, `rcx`, `rdx`, `rsi` and `rdi` are scratch. `rbx` and `r12`-`r15` belong to the
//! linear memory (below) and nothing else touches them.
//!
//! # Expressions
//!
//! `expr(e, d)` computes `e` into temporaries `d..d + slots(e)` and may overwrite any
//! temporary at or above `d`, but none below. Temporaries are allocated by that depth,
//! like a stack whose size is known at compile time.
//!
//! A self tail call computes its arguments into temporaries, copies them over the
//! parameter slots, and jumps to just after the prologue.
//!
//! # Linear memory
//!
//! Only a program that uses a memory operation has one; others contain none of the code
//! below and make no extra system call. At start-up `_start` reserves one contiguous range
//! of address space with `mmap(PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE)`:
//! 1 TiB, or if the kernel refuses (for example under `RLIMIT_AS`), the largest power of
//! two that it grants, halved once more so that the stack keeps room to grow. Reserving
//! costs no memory. It then commits the initial memory with `mprotect(READ |
//! WRITE)`. The memory never moves, and five registers hold its state for the whole run:
//!
//! ```text
//!   r15  base address          r14  logical size (what MemSize returns)
//!   r13  logical size - 7      r12  committed bytes (a multiple of 64 KiB)
//!   rbx  reserved bytes (a power of two, at least 64 KiB)
//! ```
//!
//! A load or store is a bounds check and one instruction: `cmp addr, r13` (8 bytes) or
//! `cmp addr, r14` (1 byte) as unsigned, so negative and huge addresses fail too, then
//! `mov [r15 + addr]`. A failed check executes `ud2` (`SIGILL`); the IR promises it never
//! happens. `MemGrow(n)` (the `grow` routine) adds `n` to the logical size; when that
//! passes the committed bytes it commits up to the next 64 KiB boundary with `mprotect`.
//! `n < 0`, growth past the reservation, or a failing `mprotect` (the kernel's commit
//! limit) yields -1 and changes nothing. Committed pages past the logical
//! size are never written, so new bytes are zero. Limits: at most 1 TiB, and under
//! overcommit a growth the kernel grants may still meet the OOM killer when touched.
//!
//! In a program with threads (`x86par.rs`) every thread has these registers. The two sizes
//! are in memory, too, and are read again from there after everything that may have waited
//! for another thread; `grow` changes them with a lock held.
//!
//! # Runtime
//!
//! `_start` has the kernel call a handler when the stack is full (`x86opt.rs`), sets up the
//! memory (if any), calls `main` and passes its result to
//! `exit_group`, as `Abort(code)` does with `code`. `print_i64` formats a value in a 32-byte
//! stack buffer; `print_bytes` checks its range against the logical size (failing with
//! `ud2`). Output and the operations of the outside world are in `x86rt.rs`, shared with
//! `x86opt.rs`. `Fill64` calls `fill`, which
//! checks the range once and fails with `ud2`, too.
//!
//! # Floats
//!
//! An `F64` is a slot holding its bits. Operations load their operands into `xmm0` and
//! `xmm1` (and use `xmm2`), with the instructions every x86-64 processor has (SSE2).

use crate::check::{Uses, Validated};
use crate::float;
use crate::layout::Layout;
use crate::ra::RSP;
use crate::resources::Resources;
use crate::stack::{Frames, Native, Nested};
use crate::x86opt::{
    alu_imm, based, emit_complain, emit_fault_handler, emit_handle_faults, emit_main_stack, mov_r_imm, mov_r_rm, mov_rm_r, Rm,
};
use crate::x86par::{self, Around, Records, Routine, Threads};
use crate::x86rt::{self, Labels, Place};
use crate::{x86bsd, x86c, x86mac, x86win, BackendError, Library};
use vow_ir::{Expr, Func, FuncId, ParCall, PrimOp, Program, Ty, CONSTANTS};

/// The address space reserved for the linear memory when the kernel allows it.
pub(crate) const RESERVE: u64 = 1 << 40;
/// The granularity of committing memory.
pub(crate) const COMMIT_CHUNK: i32 = 65536;

#[derive(Clone, Copy)]
pub(crate) struct Label(usize);

impl Label {
    /// The label `n` places after this one, of those made together by [`Asm::labels`].
    pub(crate) fn after(self, n: usize) -> Label {
        Label(self.0 + n)
    }
}

/// A tiny assembler: raw bytes plus 32-bit relative references to labels.
#[derive(Default)]
pub(crate) struct Asm {
    pub(crate) code: Vec<u8>,
    labels: Vec<Option<usize>>,
    /// (position of a rel32 field, its target)
    fixups: Vec<(usize, Label)>,
    /// Only in a program that uses a shared library.
    pub(crate) foreign: Option<x86c::Foreign>,
    /// Only in a program for macOS.
    pub(crate) mac: Option<x86mac::Mac>,
    /// Only in a program for Windows.
    pub(crate) windows: Option<x86win::Windows>,
    /// Only in a program for FreeBSD.
    pub(crate) bsd: Option<x86bsd::Bsd>,
    /// In a library: each distance to its data, by its place in the code, and which byte of the data it is.
    pub(crate) data_refs: Vec<(usize, u64)>,
    /// [`crate::library::is_lent_memory`].
    pub(crate) anywhere: bool,
    /// What looks at the code once everything has its address.
    pub(crate) watch: Option<Watch>,
}

/// Gets how many bytes are in front of each label that has a place, and the code.
pub(crate) type Watch = Box<dyn FnOnce(&dyn Fn(Label) -> Option<u64>, &[u8]) -> Result<(), BackendError>>;

const RAX: u8 = 0;
const RCX: u8 = 1;
const RSI: u8 = 6;
const RDX: u8 = 2;
const RDI: u8 = 7;

/// Condition codes (the low nibble of `Jcc`/`SETcc`).
const CC_B: u8 = 0x2;
const CC_AE: u8 = 0x3;
const CC_E: u8 = 0x4;
const CC_BE: u8 = 0x6;
const CC_A: u8 = 0x7;
const CC_S: u8 = 0x8;
const CC_NE: u8 = 0x5;
const CC_NS: u8 = 0x9;
const CC_L: u8 = 0xC;
const CC_LE: u8 = 0xE;
const CC_O: u8 = 0x0;
const CC_NO: u8 = 0x1;
const CC_NP: u8 = 0xB;

/// A memory operand: a base register and a 32-bit displacement.
#[derive(Clone, Copy)]
enum Mem {
    Rbp(i32),
    Rsp(i32),
}

impl Asm {
    pub(crate) fn bytes(&mut self, b: &[u8]) {
        // Windows would take the numbers of Linux for calls of its own, which are others in every version.
        assert!(self.windows.is_none() || b != [0x0F, 0x05], "a `syscall` in a program for Windows");
        // The numbers of Linux are other calls on FreeBSD: see `x86bsd::enter_kernel`.
        assert!(self.bsd.is_none() || b != [0x0F, 0x05], "a `syscall` of Linux in a program for FreeBSD");
        self.code.extend_from_slice(b);
    }

    pub(crate) fn label(&mut self) -> Label {
        self.labels.push(None);
        Label(self.labels.len() - 1)
    }

    pub(crate) fn label_count(&self) -> usize {
        self.labels.len()
    }

    /// `n > 0` labels; the first is returned.
    pub(crate) fn labels(&mut self, n: usize) -> Label {
        let first = Label(self.labels.len());
        self.labels.resize(first.0 + n, None);
        first
    }

    pub(crate) fn bind(&mut self, l: Label) {
        self.labels[l.0] = Some(self.code.len());
    }

    /// Where a label is, once it is bound.
    pub(crate) fn place(&self, l: Label) -> Option<u64> {
        self.labels[l.0].map(|at| at as u64)
    }

    fn rel32(&mut self, l: Label) {
        self.fixups.push((self.code.len(), l));
        self.bytes(&[0; 4]);
    }

    pub(crate) fn jmp(&mut self, l: Label) {
        self.bytes(&[0xE9]);
        self.rel32(l);
    }

    pub(crate) fn jcc(&mut self, cc: u8, l: Label) {
        self.bytes(&[0x0F, 0x80 | cc]);
        self.rel32(l);
    }

    /// Jumps to `fault` if an address was found outside of the memory, unless it may be there.
    pub(crate) fn outside(&mut self, cc: u8, fault: Label) {
        if !self.anywhere {
            self.jcc(cc, fault);
        }
    }

    pub(crate) fn call(&mut self, l: Label) {
        self.bytes(&[0xE8]);
        self.rel32(l);
    }

    /// `lea reg, [rip + l]` for one of the first eight registers.
    pub(crate) fn address(&mut self, reg: u8, l: Label) {
        self.bytes(&[0x48, 0x8D, reg << 3 | 5]);
        self.rel32(l);
    }

    /// The same for any of the sixteen.
    pub(crate) fn address_of(&mut self, reg: u8, l: Label) {
        self.bytes(&[0x48 | (reg >> 3) << 2, 0x8D, (reg & 7) << 3 | 5]);
        self.rel32(l);
    }

    /// ModRM (+ SIB) + disp32 for `reg` and memory operand `m`.
    fn modrm_mem(&mut self, reg: u8, m: Mem) {
        match m {
            Mem::Rbp(d) => {
                self.bytes(&[0x80 | (reg << 3) | 5]);
                self.bytes(&d.to_le_bytes());
            }
            Mem::Rsp(d) => {
                self.bytes(&[0x80 | (reg << 3) | 4, 0x24]);
                self.bytes(&d.to_le_bytes());
            }
        }
    }

    /// `mov reg, qword [m]`
    fn load(&mut self, reg: u8, m: Mem) {
        self.bytes(&[0x48, 0x8B]);
        self.modrm_mem(reg, m);
    }

    /// `mov qword [m], reg`
    fn store(&mut self, m: Mem, reg: u8) {
        self.bytes(&[0x48, 0x89]);
        self.modrm_mem(reg, m);
    }

    /// `mov rax, v`
    fn mov_rax_imm(&mut self, v: i64) {
        match i32::try_from(v) {
            Ok(small) => {
                // mov rax, simm32
                self.bytes(&[0x48, 0xC7, 0xC0]);
                self.bytes(&small.to_le_bytes());
            }
            Err(_) => {
                // movabs rax, imm64
                self.bytes(&[0x48, 0xB8]);
                self.bytes(&v.to_le_bytes());
            }
        }
    }

    fn copy(&mut self, to: Mem, from: Mem) {
        self.load(RAX, from);
        self.store(to, RAX);
    }

    pub(crate) fn finish(mut self) -> Result<Vec<u8>, BackendError> {
        for &(pos, label) in &self.fixups {
            let target = self.labels[label.0].ok_or_else(|| BackendError::new("internal error: unbound label"))?;
            let rel = i32::try_from(target as i64 - (pos as i64 + 4))
                .map_err(|_| BackendError::new("code too large for 32-bit relative jumps"))?;
            self.code[pos..pos + 4].copy_from_slice(&rel.to_le_bytes());
        }
        if let Some(watch) = self.watch.take() {
            watch(&|l| self.place(l), &self.code)?;
        }
        Ok(self.code)
    }
}

/// A displacement `8 * slots + offset`, which must fit in 32 bits.
fn disp(slots: i64, offset: i64) -> Result<i32, BackendError> {
    slots
        .checked_mul(8)
        .and_then(|b| b.checked_add(offset))
        .and_then(|b| i32::try_from(b).ok())
        .ok_or_else(|| BackendError::limit("stack frame too large (implementation limit)"))
}

/// Labels of the runtime routines.
#[derive(Clone, Copy)]
struct Runtime {
    /// Output and the outside world (`x86rt.rs`).
    io: Labels,
    grow: Label,
    fill: Label,
    /// `ud2`: a memory access out of bounds.
    fault: Label,
    /// Ends the program as out of memory, in a program with a memory.
    no_memory: Option<Label>,
    /// Ends the program with the message at `rdi`: a sum did not fit.
    overflow: Label,
    /// Only in a program with threads.
    threads: Option<Threads>,
}

/// The system that a program is for, and how it is made if that is not Linux.
#[derive(Clone, Copy)]
pub(crate) enum System {
    Linux,
    Mac(x86mac::Settings),
    Windows(x86win::Settings),
    FreeBsd(x86bsd::Settings),
}

impl System {
    pub(crate) fn mac(self) -> Option<x86mac::Settings> {
        if let System::Mac(s) = self {
            Some(s)
        } else {
            None
        }
    }
}

/// The executable, or the library.
pub(crate) fn emit(
    program: &Program,
    validated: &Validated,
    system: System,
    library: Option<&Library>,
    nested: &Nested,
) -> Result<Native, BackendError> {
    crate::symbols::restart();
    let mac = system.mac();
    let layout = &validated.layout;
    let uses = validated.uses;
    let mut asm = Asm { anywhere: crate::library::is_lent_memory(program), ..Asm::default() };
    if let System::Windows(settings) = system {
        x86win::start(&mut asm, &uses, settings, program.initial_memory(), library.is_some());
    }
    if let System::FreeBsd(settings) = system {
        x86bsd::start(&mut asm, &uses, settings);
    }
    let mut func_labels: Vec<Label> = program.funcs.iter().map(|_| asm.label()).collect();
    if program.calls_c() {
        func_labels.extend(program.imports.iter().map(|_| asm.label()));
    }
    if program.calls_c() || mac.is_some() {
        x86c::start(&mut asm, program, (true, mac.is_some()), library);
    }
    if let Some(settings) = mac {
        x86mac::start(&mut asm, &uses, settings);
    }
    let mut records = Records::new(program, layout);
    if mac.is_some() {
        records.handler = crate::a64rt::HANDLER_STACK as i32;
    }
    let threads = (uses.threads() || uses.sync).then(|| Threads::new(&mut asm));
    let abort_134 = asm.label();
    let rt = Runtime {
        io: Labels::new(&mut asm, threads.is_some()),
        grow: asm.label(),
        fill: asm.label(),
        fault: asm.label(),
        no_memory: uses.memory.then_some(abort_134),
        overflow: asm.label(),
        threads,
    };
    let threads = threads.as_ref();
    let around = Around { uses: &uses, io: &rt.io, place: Place::Registers, fault: rt.fault, handler: true, records: &records };
    let (on_fault, end_of_handler) = (asm.label(), asm.label());
    let mut data = Vec::new();

    if library.is_some() {
        x86c::setup(&mut asm, &uses, &rt.io, None);
    } else {
        emit_handle_faults(&mut asm, on_fault, end_of_handler, threads.is_some());
        if nested.main > 0 {
            emit_main_stack(&mut asm, nested.main);
        }
        x86rt::emit_ignore_sigpipe(&mut asm, &uses);
    }
    if uses.memory {
        if mac.is_some() {
            x86mac::memory_setup(&mut asm, Place::Registers, abort_134, program.initial_memory());
        } else if asm.windows.is_some() {
            x86win::memory_setup(&mut asm, Place::Registers, program.initial_memory());
        } else if asm.bsd.is_some() {
            x86bsd::memory_setup(&mut asm, Place::Registers, abort_134, program.initial_memory());
        } else {
            emit_memory_setup(&mut asm, abort_134, program.initial_memory());
        }
        // lea rdi, [r15 + at]
        data = emit_data(&mut asm, program, |asm, at| {
            asm.bytes(&[0x49, 0x8D, 0xBF]);
            asm.bytes(&(at as i32).to_le_bytes());
        });
    }
    x86rt::emit_draw_secret(&mut asm, &uses);
    if uses.crypt() {
        crate::crypt::x86::emit_detect(&mut asm);
    }
    if let Some(t) = threads {
        x86par::emit_start(&mut asm, t, &around);
    }
    if uses.foreign {
        x86c::call_start(&mut asm, threads.is_some());
    }
    if library.is_some() {
        x86c::end_of_setup(&mut asm);
    } else {
        // _start: the stack is 16-byte aligned on entry. Reserve main's result slot plus 8
        // bytes of padding, call main (P = 0, R = 1), and exit with its result.
        asm.bytes(&[0x48, 0x83, 0xEC, 0x10]); // sub rsp, 16
        asm.call(func_labels[program.main.0 as usize]);
        asm.bytes(&[0x48, 0x8B, 0x3C, 0x24]); // mov rdi, [rsp]
        x86rt::emit_quit(&mut asm, &uses, &rt.io);
    }

    x86rt::emit_runtime(&mut asm, &uses, &rt.io, Place::Registers, rt.fault, threads);
    if let Some(t) = threads {
        x86par::emit_runtime(&mut asm, t, &around);
    }
    if library.is_none() {
        emit_fault_handler(&mut asm, on_fault, end_of_handler, &uses, &rt.io, threads);
    }
    if uses.memory {
        asm.bind(abort_134);
        x86rt::emit_call_flush_alone(&mut asm, &uses, &rt.io, threads);
        emit_complain(&mut asm, b"out of memory\n");
        asm.bytes(&[0xBF, 0x86, 0x00, 0x00, 0x00]); // mov edi, 134
        x86rt::emit_exit(&mut asm);
        asm.bind(rt.fault);
        x86rt::emit_call_flush(&mut asm, &uses, &rt.io, threads);
        x86rt::emit_stop(&mut asm);
    }
    if uses.stops {
        asm.bind(rt.overflow);
        x86rt::emit_overflow(&mut asm, &uses, &rt.io, Place::Registers, threads);
    }
    if uses.grow {
        let grow = threads.map_or(rt.grow, |t| x86par::emit_grow(&mut asm, t, &around, rt.grow));
        asm.bind(grow);
        emit_grow(&mut asm);
    }
    if uses.fill {
        asm.bind(rt.fill);
        let size = |asm: &mut Asm| asm.bytes(&[0x4C, 0x89, 0xF0]); // mov rax, r14
        let base = |asm: &mut Asm| asm.bytes(&[0x4C, 0x01, 0xFF]); // add rdi, r15
        emit_fill(&mut asm, rt.fault, size, base);
    }

    let mut frames = Frames::new(program, usize::MAX);
    for (index, func) in program.funcs.iter().enumerate() {
        asm.bind(func_labels[index]);
        let start = asm.code.len();
        let mut gen = FuncGen::new(program, layout, &mut asm, &func_labels, rt, uses, &records, FuncId(index as u32), func);
        let frame = gen
            .generate(&validated.resources[index])
            .map_err(|e| BackendError { kind: e.kind, message: format!("function {} ({}): {}", index, func.name, e.message) })?;
        frames.add_plain(index, frame, program);
        crate::symbols::function(program, index, start, asm.code.len(), 0);
    }

    if let (Some(t), false) = (threads, records.targets.is_empty()) {
        let frame = emit_run(&mut asm, t.run, program, layout, &records, &func_labels)?;
        frames.add_run(frame, &records.targets);
    }

    if program.calls_c() {
        let all: Vec<usize> = (0..program.imports.len()).collect();
        x86c::code(&mut asm, program, &all, &func_labels, program.funcs.len(), rt.io.quit);
    }
    if mac.is_some() {
        x86mac::routines(&mut asm, &uses, &records, threads.map(|t| (t, &around)));
    }
    if asm.windows.is_some() {
        x86win::routines(&mut asm, &uses, &rt.io, threads.map(|t| (t, &around)));
    }
    if asm.bsd.is_some() {
        x86bsd::routines(&mut asm);
    }
    if asm.bsd.is_some() {
        emit_data_bytes(&mut asm, program, &data, 0);
        let need = nested.need(&frames, program, x86bsd::needs(&asm));
        crate::x86opt::emit_thread_stack(&mut asm, &need, threads);
        let segment = x86bsd::segment(&asm);
        return Ok((x86bsd::executable(&asm.finish()?, segment), need));
    }
    let segment = x86rt::segment(&uses, uses.crypt() || uses.secret != 0 || threads.is_some());
    let origin = if asm.foreign.is_some() { x86c::code_address(&asm, segment.is_some()) } else { code_address(segment.is_some()) };
    emit_data_bytes(&mut asm, program, &data, origin);
    let need = nested.need(&frames, program, crate::x86opt::routines(&asm, library.is_some()));
    crate::x86opt::emit_thread_stack(&mut asm, &need, threads);
    if asm.windows.is_some() {
        return Ok((x86win::finish(asm, &need, library)?, need));
    }
    if let Some(library) = library {
        return Ok((x86c::finish_library(asm, library)?, need));
    }
    if asm.foreign.is_some() {
        return Ok((x86c::finish(asm, segment, uses.memory, need.for_main())?, need));
    }
    let code = asm.finish()?;
    Ok((elf_with_bss(&code, segment), need))
}

/// `mmap(0, rbx, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0)` into
/// `rax`.
fn emit_reserve(asm: &mut Asm) {
    asm.bytes(&[0x31, 0xFF]); // xor edi, edi
    asm.bytes(&[0x48, 0x89, 0xDE]); // mov rsi, rbx
    asm.bytes(&[0x31, 0xD2]); // xor edx, edx  (PROT_NONE)
    asm.bytes(&[0x41, 0xBA, 0x22, 0x40, 0x00, 0x00]); // mov r10d, 0x4022
    asm.bytes(&[0x49, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]); // mov r8, -1
    asm.bytes(&[0x45, 0x31, 0xC9]); // xor r9d, r9d
    asm.bytes(&[0xB8, 0x09, 0x00, 0x00, 0x00]); // mov eax, 9 (mmap)
    asm.bytes(&[0x0F, 0x05]); // syscall
}

/// Reserves and commits the initial memory and sets up `rbx` and `r12`-`r15`.
fn emit_memory_setup(asm: &mut Asm, abort_134: Label, initial: i64) {
    let initial = (initial as i32).to_le_bytes();
    let (attempt, got, done) = (asm.label(), asm.label(), asm.label());
    asm.bytes(&[0x48, 0xBB]); // mov rbx, RESERVE
    asm.bytes(&RESERVE.to_le_bytes());
    asm.bind(attempt);
    emit_reserve(asm);
    asm.bytes(&[0x48, 0x3D, 0x00, 0xF0, 0xFF, 0xFF]); // cmp rax, -4096
    asm.jcc(CC_BE, got); // unsigned: not an error code
    asm.bytes(&[0x48, 0xD1, 0xEB]); // shr rbx, 1
    asm.bytes(&[0x48, 0x81, 0xFB]); // cmp rbx, initial
    asm.bytes(&initial);
    asm.jcc(CC_B, abort_134);
    asm.jmp(attempt);
    asm.bind(got);
    // Limited: give half back, so the stack and the kernel keep room.
    asm.bytes(&[0x48, 0xB9]); // mov rcx, RESERVE
    asm.bytes(&RESERVE.to_le_bytes());
    asm.bytes(&[0x48, 0x39, 0xCB]); // cmp rbx, rcx
    asm.jcc(CC_E, done);
    asm.bytes(&[0x48, 0x81, 0xFB]); // cmp rbx, 2 * initial
    asm.bytes(&(2 * i32::from_le_bytes(initial)).to_le_bytes());
    asm.jcc(CC_B, done);
    asm.bytes(&[0x48, 0x89, 0xC7]); // mov rdi, rax
    asm.bytes(&[0x48, 0x89, 0xDE]); // mov rsi, rbx
    asm.bytes(&[0xB8, 0x0B, 0x00, 0x00, 0x00]); // mov eax, 11 (munmap)
    asm.bytes(&[0x0F, 0x05]); // syscall
    asm.bytes(&[0x48, 0xD1, 0xEB]); // shr rbx, 1
    emit_reserve(asm);
    asm.bytes(&[0x48, 0x3D, 0x00, 0xF0, 0xFF, 0xFF]); // cmp rax, -4096
    asm.jcc(CC_A, abort_134);
    asm.bind(done);
    asm.bytes(&[0x49, 0x89, 0xC7]); // mov r15, rax
    asm.bytes(&[0x4C, 0x89, 0xFF]); // mov rdi, r15
    asm.bytes(&[0xBE]); // mov esi, initial
    asm.bytes(&initial);
    asm.bytes(&[0xBA, 0x03, 0x00, 0x00, 0x00]); // mov edx, 3 (PROT_READ | PROT_WRITE)
    asm.bytes(&[0xB8, 0x0A, 0x00, 0x00, 0x00]); // mov eax, 10 (mprotect)
    asm.bytes(&[0x0F, 0x05]); // syscall
    asm.bytes(&[0x48, 0x85, 0xC0]); // test rax, rax
    asm.jcc(CC_NE, abort_134);
    asm.bytes(&[0x41, 0xBC]); // mov r12d, initial
    asm.bytes(&initial);
    asm.bytes(&[0x41, 0xBE]); // mov r14d, initial
    asm.bytes(&initial);
    asm.bytes(&[0x4D, 0x8D, 0x6E, 0xF9]); // lea r13, [r14 - 7]
}

/// The size of a page of memory and of the file. On an ARM64 Mac, which runs such programs too, pages have 16 KiB.
fn page(asm: &Asm) -> u64 {
    if x86mac::is_mac(asm) {
        1 << 14
    } else {
        1 << 12
    }
}

/// Puts the program's data into the memory; [`emit_data_bytes`] puts it at the labels in the
/// result, one for each piece. The constants (`Program::constants`) are not copied: they are mapped from
/// the file already, and that mapping becomes the one of their place in the memory. Nobody can write to it, as to the code that it is
/// a part of. `to(asm, at)` sets `rdi` to the place of the address `at`. Clobbers what a call may.
pub(crate) fn emit_data(asm: &mut Asm, program: &Program, to: impl Fn(&mut Asm, i64)) -> Vec<Label> {
    let mut labels = Vec::new();
    for (at, bytes) in &program.data {
        let label = asm.label();
        labels.push(label);
        asm.address(6, label); // rsi
        to(asm, *at);
        if *at == CONSTANTS && program.constants().is_some() {
            map_constants(asm, bytes.len());
        } else {
            copy(asm, bytes.len());
        }
    }
    labels
}

fn copy(asm: &mut Asm, bytes: usize) {
    asm.bytes(&[0xB9]); // mov ecx, length
    asm.bytes(&(bytes as u32).to_le_bytes());
    asm.bytes(&[0xF3, 0xA4]); // rep movsb
}

/// Whether the system, Windows or FreeBSD, cannot make a page of the file one of the memory as well.
fn copies_constants(asm: &Asm) -> bool {
    asm.windows.is_some() || asm.bsd.is_some()
}

/// Makes the pages with these `bytes` at `rsi` those at `rdi`, which are new and can be written to.
fn map_constants(asm: &mut Asm, bytes: usize) {
    let len = ((bytes as u64).next_multiple_of(page(asm)) as u32).to_le_bytes();
    let done = asm.label();
    if copies_constants(asm) {
        // There is no call that does it. What is copied can be protected.
        asm.bytes(&[0x57]); // push rdi
        copy(asm, bytes);
        asm.bytes(&[0x5F]); // pop rdi
        asm.bytes(&[0xBE]); // mov esi, len
        asm.bytes(&len);
        return if asm.bsd.is_some() { x86bsd::protect(asm) } else { x86win::protect(asm) };
    }
    if x86mac::is_mac(asm) {
        asm.bytes(&[0x57, 0x56]); // push rdi; push rsi
        x86mac::remap(asm, u32::from_le_bytes(len));
        asm.bytes(&[0x5E, 0x5F]); // pop rsi; pop rdi
        asm.bytes(&[0x85, 0xC0]); // test eax, eax
        asm.jcc(CC_E, done);
        x86mac::renew(asm, u32::from_le_bytes(len));
        asm.bytes(&[0x57]); // push rdi
        copy(asm, bytes);
        asm.bytes(&[0x5F]); // pop rdi
        x86mac::protect(asm, u32::from_le_bytes(len));
        return asm.bind(done);
    }
    // A library leaves a copy of the mapping behind, which has the same pages: the host could get other memory in the hole, and `dlclose` would
    // take that away. That needs Linux 5.13.
    let flags = if x86c::is_library(asm) { 7 } else { 3 }; // MREMAP_MAYMOVE | MREMAP_FIXED | MREMAP_DONTUNMAP
    let flags = if planted!(Refused) { 0x40 } else { flags };
    asm.bytes(&[0x49, 0x89, 0xF8]); // mov r8, rdi
    asm.bytes(&[0x48, 0x89, 0xF7]); // mov rdi, rsi
    asm.bytes(&[0xBE]); // mov esi, len
    asm.bytes(&len);
    asm.bytes(&[0x89, 0xF2]); // mov edx, esi
    asm.bytes(&[0x41, 0xBA, flags, 0x00, 0x00, 0x00]); // mov r10d, flags
    asm.bytes(&[0xB8, 0x19, 0x00, 0x00, 0x00]); // mov eax, 25 (mremap)
    asm.bytes(&[0x0F, 0x05]); // syscall
    asm.bytes(&[0x4C, 0x39, 0xC0]); // cmp rax, r8
    asm.jcc(CC_E, done);
    // Refused, as a sandbox or an old kernel may: a copy does as well. The place may be without pages now.
    asm.bytes(&[0x57, 0x41, 0x50]); // push rdi; push r8
    asm.bytes(&[0x4C, 0x89, 0xC7]); // mov rdi, r8
    asm.bytes(&[0xBA, 0x03, 0x00, 0x00, 0x00]); // mov edx, 3 (PROT_READ | PROT_WRITE)
    asm.bytes(&[0x41, 0xBA, 0x32, 0x00, 0x00, 0x00]); // mov r10d, MAP_PRIVATE | MAP_FIXED | MAP_ANONYMOUS
    asm.bytes(&[0x49, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]); // mov r8, -1
    asm.bytes(&[0x45, 0x31, 0xC9]); // xor r9d, r9d
    asm.bytes(&[0xB8, 0x09, 0x00, 0x00, 0x00]); // mov eax, 9 (mmap)
    asm.bytes(&[0x0F, 0x05]); // syscall
    asm.bytes(&[0x5F, 0x5E, 0x57]); // pop rdi; pop rsi; push rdi
    copy(asm, bytes);
    asm.bytes(&[0x5F]); // pop rdi
    asm.bytes(&[0xBE]); // mov esi, len
    asm.bytes(&len);
    asm.bytes(&[0xBA, 0x01, 0x00, 0x00, 0x00]); // mov edx, 1 (PROT_READ)
    asm.bytes(&[0xB8, 0x0A, 0x00, 0x00, 0x00]); // mov eax, 10 (mprotect)
    asm.bytes(&[0x0F, 0x05]); // syscall
    asm.bind(done);
}

/// The program's data after all code: each piece at its label, and the constants in pages of their own. The code starts at the address
/// `origin`, or as far into a page.
pub(crate) fn emit_data_bytes(asm: &mut Asm, program: &Program, labels: &[Label], origin: u64) {
    for ((at, bytes), label) in program.data.iter().zip(labels) {
        let whole = *at == CONSTANTS && program.constants().is_some() && !copies_constants(asm);
        let fill = |asm: &mut Asm| {
            let here = origin + asm.code.len() as u64;
            asm.bytes(&vec![0; (here.next_multiple_of(page(asm)) - here) as usize]);
        };
        if whole {
            fill(asm);
        }
        asm.bind(*label);
        asm.bytes(bytes);
        if whole {
            fill(asm);
        }
    }
}

/// `print_i64(rdi)`: gives the decimal value of `rdi` and `\n` to `out(rsi = bytes, rdx = how
/// many)`.
pub(crate) fn emit_print_i64(asm: &mut Asm, out: Label) {
    let pos = asm.label();
    let digits = asm.label();
    let no_sign = asm.label();

    asm.bytes(&[0x55]); // push rbp
    asm.bytes(&[0x48, 0x89, 0xE5]); // mov rbp, rsp
    asm.bytes(&[0x48, 0x83, 0xEC, 0x20]); // sub rsp, 32  (buffer [rbp-32, rbp))
    asm.bytes(&[0x48, 0x8D, 0x75, 0xFF]); // lea rsi, [rbp-1]
    asm.bytes(&[0xC6, 0x06, 0x0A]); // mov byte [rsi], '\n'
    asm.bytes(&[0x48, 0x89, 0xF8]); // mov rax, rdi
    asm.bytes(&[0x48, 0x85, 0xC0]); // test rax, rax
    asm.jcc(CC_NS, pos);
    // The magnitude as an unsigned number; for MIN, `neg` leaves 2^63, which is right.
    asm.bytes(&[0x48, 0xF7, 0xD8]); // neg rax
    asm.bind(pos);
    asm.bytes(&[0xB9, 0x0A, 0x00, 0x00, 0x00]); // mov ecx, 10
    asm.bind(digits);
    asm.bytes(&[0x31, 0xD2]); // xor edx, edx
    asm.bytes(&[0x48, 0xF7, 0xF1]); // div rcx  (unsigned)
    asm.bytes(&[0x80, 0xC2, 0x30]); // add dl, '0'
    asm.bytes(&[0x48, 0xFF, 0xCE]); // dec rsi
    asm.bytes(&[0x88, 0x16]); // mov [rsi], dl
    asm.bytes(&[0x48, 0x85, 0xC0]); // test rax, rax
    asm.jcc(CC_NE, digits);
    asm.bytes(&[0x48, 0x85, 0xFF]); // test rdi, rdi
    asm.jcc(CC_NS, no_sign);
    asm.bytes(&[0x48, 0xFF, 0xCE]); // dec rsi
    asm.bytes(&[0xC6, 0x06, 0x2D]); // mov byte [rsi], '-'
    asm.bind(no_sign);
    asm.bytes(&[0x48, 0x89, 0xEA]); // mov rdx, rbp
    asm.bytes(&[0x48, 0x29, 0xF2]); // sub rdx, rsi  (length)
    asm.call(out);
    asm.bytes(&[0x48, 0x89, 0xEC]); // mov rsp, rbp
    asm.bytes(&[0x5D]); // pop rbp
    asm.bytes(&[0xC3]); // ret
}

/// `fill(rdi = addr, rsi = words, rdx = value)`: checks the range against the size in
/// `size`, then stores the value in every word. `base` turns the address into a pointer.
/// Clobbers only `rax`, `rcx`, `rsi`, `rdi` and `xmm0`.
///
/// `rep stosq` takes tens of cycles to start: below [`REP_WORDS`] a loop of four words is
/// faster (measured on Zen).
pub(crate) fn emit_fill(asm: &mut Asm, fault: Label, load_size: impl FnOnce(&mut Asm), base: impl FnOnce(&mut Asm)) {
    let (rep, rest, four, one, done) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.bytes(&[0x48, 0x85, 0xF6]); // test rsi, rsi
    asm.jcc(CC_LE, done);
    load_size(asm); // mov rax, size
    asm.bytes(&[0x48, 0x29, 0xF8]); // sub rax, rdi
    asm.outside(CC_B, fault); // addr > size (unsigned: negative too)
    asm.bytes(&[0x48, 0xC1, 0xE8, 0x03]); // shr rax, 3  (whole words from addr on)
    asm.bytes(&[0x48, 0x39, 0xC6]); // cmp rsi, rax
    asm.outside(CC_A, fault);
    base(asm); // rdi = the address of the first word
    asm.bytes(&[0x48, 0x81, 0xFE]); // cmp rsi, REP_WORDS
    asm.bytes(&REP_WORDS.to_le_bytes());
    asm.jcc(CC_AE, rep);
    asm.bytes(&[0x48, 0x83, 0xEE, 0x04]); // sub rsi, 4
    asm.jcc(CC_B, rest);
    asm.bytes(&[0x66, 0x48, 0x0F, 0x6E, 0xC2]); // movq xmm0, rdx
    asm.bytes(&[0x66, 0x0F, 0x6C, 0xC0]); // punpcklqdq xmm0, xmm0
    asm.bind(four);
    asm.bytes(&[0x0F, 0x11, 0x07]); // movups [rdi], xmm0
    asm.bytes(&[0x0F, 0x11, 0x47, 0x10]); // movups [rdi + 16], xmm0
    asm.bytes(&[0x48, 0x83, 0xC7, 0x20]); // add rdi, 32
    asm.bytes(&[0x48, 0x83, 0xEE, 0x04]); // sub rsi, 4
    asm.jcc(CC_AE, four);
    asm.bind(rest);
    asm.bytes(&[0x48, 0x83, 0xC6, 0x04]); // add rsi, 4  (the 0 to 3 words left)
    asm.jcc(CC_E, done);
    asm.bind(one);
    asm.bytes(&[0x48, 0x89, 0x54, 0xF7, 0xF8]); // mov [rdi + rsi * 8 - 8], rdx
    asm.bytes(&[0x48, 0x83, 0xEE, 0x01]); // sub rsi, 1
    asm.jcc(CC_NE, one);
    asm.bind(done);
    asm.bytes(&[0xC3]); // ret
    asm.bind(rep);
    asm.bytes(&[0x48, 0x89, 0xF1]); // mov rcx, rsi
    asm.bytes(&[0x48, 0x89, 0xD0]); // mov rax, rdx
    asm.bytes(&[0xF3, 0x48, 0xAB]); // rep stosq  (the direction flag is clear at the start, and stays so)
    asm.bytes(&[0xC3]); // ret
}

/// `grow(rdi = n) -> rax`: the old logical size; see the module documentation.
fn emit_grow(asm: &mut Asm) {
    let (done, set_size, refused) = (asm.label(), asm.label(), asm.label());
    asm.bytes(&[0x4C, 0x89, 0xF0]); // mov rax, r14
    asm.bytes(&[0x48, 0x85, 0xFF]); // test rdi, rdi
    asm.jcc(CC_E, done);
    asm.jcc(CC_S, refused);
    asm.bytes(&[0x48, 0x89, 0xD9]); // mov rcx, rbx
    asm.bytes(&[0x4C, 0x29, 0xF1]); // sub rcx, r14  (room left)
    asm.bytes(&[0x48, 0x39, 0xCF]); // cmp rdi, rcx
    asm.jcc(CC_A, refused);
    asm.bytes(&[0x49, 0x8D, 0x0C, 0x3E]); // lea rcx, [r14 + rdi]  (new size)
    asm.bytes(&[0x4C, 0x39, 0xE1]); // cmp rcx, r12
    asm.jcc(CC_BE, set_size); // already committed
    asm.bytes(&[0x49, 0x89, 0xC8]); // mov r8, rcx
    asm.bytes(&[0x48, 0x8D, 0xB1]); // lea rsi, [rcx + COMMIT_CHUNK - 1]
    asm.bytes(&(COMMIT_CHUNK - 1).to_le_bytes());
    asm.bytes(&[0x48, 0x81, 0xE6]); // and rsi, -COMMIT_CHUNK
    asm.bytes(&(-COMMIT_CHUNK).to_le_bytes());
    asm.bytes(&[0x49, 0x89, 0xF1]); // mov r9, rsi  (new committed size)
    asm.bytes(&[0x4C, 0x29, 0xE6]); // sub rsi, r12  (length to commit)
    asm.bytes(&[0x4B, 0x8D, 0x3C, 0x27]); // lea rdi, [r15 + r12]
    asm.bytes(&[0xBA, 0x03, 0x00, 0x00, 0x00]); // mov edx, 3 (PROT_READ | PROT_WRITE)
    asm.bytes(&[0xB8, 0x0A, 0x00, 0x00, 0x00]); // mov eax, 10 (mprotect)
    x86mac::kernel(asm, 10); // (preserves r8, r9)
    asm.bytes(&[0x48, 0x85, 0xC0]); // test rax, rax
    asm.jcc(CC_NE, refused);
    asm.bytes(&[0x4D, 0x89, 0xCC]); // mov r12, r9
    asm.bytes(&[0x4C, 0x89, 0xC1]); // mov rcx, r8
    asm.bind(set_size);
    asm.bytes(&[0x4C, 0x89, 0xF0]); // mov rax, r14
    asm.bytes(&[0x49, 0x89, 0xCE]); // mov r14, rcx
    asm.bytes(&[0x4C, 0x8D, 0x69, 0xF9]); // lea r13, [rcx - 7]
    asm.bind(done);
    asm.bytes(&[0xC3]); // ret
    asm.bind(refused);
    asm.bytes(&[0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF]); // mov rax, -1
    asm.bytes(&[0xC3]); // ret
}

/// `run(edi = which, rsi = record)`: makes the call in a record and writes its results there. Returns the size of its
/// largest frame.
fn emit_run(
    asm: &mut Asm,
    run: Label,
    program: &Program,
    layout: &Layout,
    records: &Records,
    func_labels: &[Label],
) -> Result<u64, BackendError> {
    let mut most = 0;
    asm.bind(run);
    let labels: Vec<Label> = records.targets.iter().map(|_| asm.label()).collect();
    for (i, l) in labels.iter().enumerate() {
        alu_imm(asm, 7, Rm::R(RDI), i as i32);
        asm.jcc(CC_E, *l);
    }
    asm.bytes(&[0x0F, 0x0B]);
    for (func, l) in records.targets.iter().zip(labels) {
        let f = &program.funcs[func.0 as usize];
        let params: u32 = f.locals[..f.params as usize].iter().map(|t| layout.slots(*t)).sum();
        let results = layout.slots(f.ret);
        let value = |i: u32| based(RSI, x86par::VALUES + 8 * i as i32);
        // The record, above the arguments and the results.
        let slots = i64::from(params) + i64::from(results);
        let frame = disp(slots + 1 + (slots & 1), 8)?;
        most = most.max(frame as u64 + 8);
        asm.bind(l);
        alu_imm(asm, 5, Rm::R(RSP), frame);
        asm.store(Mem::Rsp(disp(slots, 0)?), RSI);
        for i in 0..params {
            mov_r_rm(asm, RAX, value(i));
            asm.store(Mem::Rsp(disp(i64::from(i), 0)?), RAX);
        }
        asm.call(func_labels[func.0 as usize]);
        asm.load(RSI, Mem::Rsp(disp(slots, 0)?));
        for j in 0..results {
            asm.load(RAX, Mem::Rsp(disp(i64::from(params + j), 0)?));
            mov_rm_r(asm, value(j), RAX);
        }
        alu_imm(asm, 0, Rm::R(RSP), frame);
        asm.bytes(&[0xC3]); // ret
    }
    Ok(most)
}

/// Where an IR local's slots live.
#[derive(Clone, Copy)]
enum Home {
    /// Parameter slots starting at this index (above `rbp`).
    Param(u32),
    /// Local slots starting at this index (below `rbp`).
    Frame(u32),
}

struct FuncGen<'a> {
    program: &'a Program,
    layout: &'a Layout,
    asm: &'a mut Asm,
    func_labels: &'a [Label],
    rt: Runtime,
    uses: Uses,
    records: &'a Records,
    fid: FuncId,
    func: &'a Func,
    homes: Vec<Home>,
    param_slots: u32,
    /// Slots of non-parameter locals (`L`).
    local_slots: u32,
    /// High-water marks of temporaries and of the outgoing area.
    temps_used: u32,
    out_used: u32,
    /// Just after the prologue: the target of self tail calls.
    entry: Label,
}

impl<'a> FuncGen<'a> {
    #[allow(clippy::too_many_arguments)] // every one is a field
    fn new(
        program: &'a Program,
        layout: &'a Layout,
        asm: &'a mut Asm,
        func_labels: &'a [Label],
        rt: Runtime,
        uses: Uses,
        records: &'a Records,
        fid: FuncId,
        func: &'a Func,
    ) -> Self {
        let mut homes = Vec::with_capacity(func.locals.len());
        let (mut param_slots, mut local_slots) = (0u32, 0u32);
        for (i, ty) in func.locals.iter().enumerate() {
            let n = layout.slots(*ty);
            if i < func.params as usize {
                homes.push(Home::Param(param_slots));
                param_slots += n;
            } else {
                homes.push(Home::Frame(local_slots));
                local_slots += n;
            }
        }
        let entry = asm.label();
        FuncGen {
            program,
            layout,
            asm,
            func_labels,
            rt,
            uses,
            records,
            fid,
            func,
            homes,
            param_slots,
            local_slots,
            temps_used: 0,
            out_used: 0,
            entry,
        }
    }

    /// The function's code. The frame is sized from `bounds`, which `validate` measured;
    /// using more than it would be a bug in `resources`, reported as an internal error. Returns its bytes, with the
    /// return address.
    fn generate(&mut self, bounds: &Resources) -> Result<u64, BackendError> {
        let start = self.asm.code.len();
        let mut frame = u64::from(self.local_slots) + bounds.temps + bounds.out;
        frame += frame % 2;
        let frame_bytes = disp(i64::try_from(frame).unwrap_or(i64::MAX), 0)?;
        self.asm.bytes(&[0x55]); // push rbp
        self.asm.bytes(&[0x48, 0x89, 0xE5]); // mov rbp, rsp
        x86c::touch(self.asm, frame_bytes);
        self.asm.bytes(&[0x48, 0x81, 0xEC]); // sub rsp, imm32
        self.asm.bytes(&frame_bytes.to_le_bytes());
        self.asm.bind(self.entry);

        self.expr(&self.func.body, 0, true)?;
        let ret = self.layout.slots(self.func.ret);
        for j in 0..ret {
            let to = self.param(self.param_slots + j)?;
            let from = self.temp(j)?;
            self.asm.copy(to, from);
        }
        self.asm.bytes(&[0x48, 0x89, 0xEC]); // mov rsp, rbp
        self.asm.bytes(&[0x5D]); // pop rbp
        self.asm.bytes(&[0xC3]); // ret
        x86win::framed(self.asm, start);

        let bytes = (self.asm.code.len() - start) as u64;
        if u64::from(self.temps_used) > bounds.temps || u64::from(self.out_used) > bounds.out || bytes > bounds.x86_bytes {
            return Err(BackendError::new(format!(
                "internal error: x86 function exceeds its measured bounds \
                 (temps {} > {}, outgoing {} > {} or bytes {} > {})",
                self.temps_used, bounds.temps, self.out_used, bounds.out, bytes, bounds.x86_bytes
            )));
        }
        Ok(frame_bytes as u64 + 16)
    }

    fn param(&self, slot: u32) -> Result<Mem, BackendError> {
        Ok(Mem::Rbp(disp(i64::from(slot), 16)?))
    }

    fn temp(&mut self, t: u32) -> Result<Mem, BackendError> {
        self.temps_used = self.temps_used.max(t + 1);
        Ok(Mem::Rbp(disp(-1 - i64::from(self.local_slots) - i64::from(t), 0)?))
    }

    fn out(&mut self, k: u32) -> Result<Mem, BackendError> {
        self.out_used = self.out_used.max(k + 1);
        Ok(Mem::Rsp(disp(i64::from(k), 0)?))
    }

    /// Slot `s` of IR local `l`.
    fn local(&self, l: usize, s: u32) -> Result<Mem, BackendError> {
        match self.homes[l] {
            Home::Param(base) => self.param(base + s),
            Home::Frame(base) => Ok(Mem::Rbp(disp(-1 - i64::from(base + s), 0)?)),
        }
    }

    fn slots_of_local(&self, l: usize) -> u32 {
        self.layout.slots(self.func.locals[l])
    }

    /// Computes `e` into temporaries `d..`. `tail`: `e` is in tail position.
    fn expr(&mut self, mut e: &'a Expr, d: u32, tail: bool) -> Result<(), BackendError> {
        loop {
            match e {
                Expr::Let { local, val, body } => {
                    self.expr(val, d, false)?;
                    let l = local.0 as usize;
                    for s in 0..self.slots_of_local(l) {
                        let (to, from) = (self.local(l, s)?, self.temp(d + s)?);
                        self.asm.copy(to, from);
                    }
                    e = body;
                }
                Expr::Par { calls, body } => {
                    self.par(calls, d)?;
                    e = body;
                }
                _ => break,
            }
        }
        match e {
            Expr::Let { .. } | Expr::Par { .. } => unreachable!("consumed above"),
            Expr::Local(l) => {
                let l = l.0 as usize;
                for s in 0..self.slots_of_local(l) {
                    let (to, from) = (self.temp(d + s)?, self.local(l, s)?);
                    self.asm.copy(to, from);
                }
            }
            Expr::Int(n) => self.constant(*n, d)?,
            Expr::Bool(b) => self.constant(i64::from(*b), d)?,
            Expr::Unit => {}
            Expr::F64(bits) => self.constant(*bits as i64, d)?,
            Expr::Call { func, args } => self.call(*func, args, d, tail)?,
            Expr::CallImport { import, args } => {
                let k = import.0 as usize;
                let import = &self.program.imports[k];
                if import.c.is_none() {
                    return Err(BackendError::new("internal error: a host import reached the x86 emitter"));
                }
                let to = self.func_labels[self.program.funcs.len() + k];
                self.call_label(to, &import.params, import.ret, args, d)?;
            }
            Expr::Spawn { func, args } => {
                let callee = &self.program.funcs[func.0 as usize];
                let mut next = d;
                for (arg, ty) in args.iter().zip(&callee.locals) {
                    self.expr(arg, next, false)?;
                    next += self.layout.slots(*ty);
                }
                self.routine(Routine::Fresh);
                self.asm.bytes(&[0x48, 0x89, 0xC1]); // mov rcx, rax
                self.fill_record(0, *func, d, next - d)?;
                self.asm.bytes(&[0x48, 0x89, 0xCF]); // mov rdi, rcx
                self.routine(Routine::Start);
            }
            Expr::Prim { op, args } => self.prim(*op, args, d)?,
            Expr::Ctor { ty, ctor, args } => {
                self.constant(i64::from(*ctor), d)?;
                let fields = &self.program.types[ty.0 as usize].ctors[*ctor as usize].fields;
                let mut next = d + 1;
                for (arg, field) in args.iter().zip(fields) {
                    self.expr(arg, next, false)?;
                    next += self.layout.slots(*field);
                }
                let end = d + self.layout.slots(Ty::Data(*ty));
                if next < end {
                    self.asm.bytes(&[0x31, 0xC0]); // xor eax, eax
                    for t in next..end {
                        let m = self.temp(t)?;
                        self.asm.store(m, RAX);
                    }
                }
            }
            Expr::If { cond, then, els, .. } => {
                let (otherwise, end) = (self.asm.label(), self.asm.label());
                self.expr(cond, d, false)?;
                let c = self.temp(d)?;
                self.asm.load(RAX, c);
                self.asm.bytes(&[0x48, 0x85, 0xC0]); // test rax, rax
                self.asm.jcc(CC_E, otherwise);
                self.expr(then, d, tail)?;
                self.asm.jmp(end);
                self.asm.bind(otherwise);
                self.expr(els, d, tail)?;
                self.asm.bind(end);
            }
            Expr::Match { scrut, ty, arms, .. } => {
                // The scrutinee goes to temporaries `d..`; each arm first copies its fields
                // into its binders and then computes its result over them, at `d`.
                self.expr(scrut, d, false)?;
                let end = self.asm.label();
                let last = arms.len() - 1;
                for (c, arm) in arms.iter().enumerate() {
                    let next = self.asm.label();
                    if c < last {
                        let tag = self.temp(d)?;
                        self.asm.load(RAX, tag);
                        self.asm.bytes(&[0x48, 0x3D]); // cmp rax, imm32
                        self.asm.bytes(&(c as u32).to_le_bytes());
                        self.asm.jcc(CC_NE, next);
                    }
                    let fields = &self.program.types[ty.0 as usize].ctors[c].fields;
                    for (j, (binder, field)) in arm.binders.iter().zip(fields).enumerate() {
                        let from = d + self.layout.field_offset(*ty, c as u32, j);
                        for s in 0..self.layout.slots(*field) {
                            let (to, from) = (self.local(binder.0 as usize, s)?, self.temp(from + s)?);
                            self.asm.copy(to, from);
                        }
                    }
                    self.expr(&arm.body, d, tail)?;
                    if c < last {
                        self.asm.jmp(end);
                        self.asm.bind(next);
                    }
                }
                self.asm.bind(end);
            }
        }
        Ok(())
    }

    fn routine(&mut self, r: Routine) {
        self.asm.call(self.rt.threads.expect("a program with threads").label(r));
    }

    /// Writes the call of `func` with the `params` slots from temporary `d` on to the record at
    /// `rcx + at`.
    fn fill_record(&mut self, at: i32, func: FuncId, d: u32, params: u32) -> Result<(), BackendError> {
        self.asm.mov_rax_imm(self.records.code(func));
        mov_rm_r(self.asm, based(RCX, at + x86par::CODE), RAX);
        self.asm.mov_rax_imm(0);
        mov_rm_r(self.asm, based(RCX, at + x86par::THIEF), RAX);
        for i in 0..params {
            let from = self.temp(d + i)?;
            self.asm.load(RAX, from);
            mov_rm_r(self.asm, based(RCX, at + x86par::VALUES + 8 * i as i32), RAX);
        }
        Ok(())
    }

    /// Calls `func` with the `params` slots from temporary `d` on; the result goes to local `to`.
    fn call_into(&mut self, func: FuncId, d: u32, params: u32, to: usize) -> Result<(), BackendError> {
        for i in 0..params {
            let (to, from) = (self.out(i)?, self.temp(d + i)?);
            self.asm.copy(to, from);
        }
        let results = self.slots_of_local(to);
        if results > 0 {
            self.out(params + results - 1)?;
        }
        self.asm.call(self.func_labels[func.0 as usize]);
        for j in 0..results {
            let (to, from) = (self.local(to, j)?, self.out(params + j)?);
            self.asm.copy(to, from);
        }
        Ok(())
    }

    /// A `Par`; see `mir.rs`, which makes the same steps.
    fn par(&mut self, calls: &'a [ParCall], d: u32) -> Result<(), BackendError> {
        let mut next = d;
        let mut args = Vec::new();
        for c in calls {
            let start = next;
            for (arg, ty) in c.args.iter().zip(&self.program.funcs[c.func.0 as usize].locals) {
                self.expr(arg, next, false)?;
                next += self.layout.slots(*ty);
            }
            args.push((start, next - start));
        }
        let record = self.temp(next)?;
        let others = calls.len() as i64 - 1;
        let at = |i: usize| (calls.len() - 1 - i) as i32 * self.records.size;
        let at: Vec<i32> = (0..calls.len()).map(at).collect();
        let (full, done) = (self.asm.label(), self.asm.label());
        let count = |asm: &mut Asm| mov_r_imm(asm, RDI, others, false);
        count(self.asm);
        self.routine(Routine::Open);
        self.asm.store(record, RAX);
        self.asm.bytes(&[0x48, 0x85, 0xC0]); // test rax, rax
        self.asm.jcc(CC_E, full);
        self.asm.bytes(&[0x48, 0x89, 0xC1]); // mov rcx, rax
        for (i, c) in calls.iter().enumerate().skip(1) {
            self.fill_record(at[i], c.func, args[i].0, args[i].1)?;
        }
        count(self.asm);
        self.routine(Routine::Push);
        self.call_into(calls[0].func, args[0].0, args[0].1, calls[0].local.0 as usize)?;
        for (i, c) in calls.iter().enumerate().skip(1) {
            let to = c.local.0 as usize;
            let (there, next) = (self.asm.label(), self.asm.label());
            self.routine(Routine::Pop);
            self.asm.bytes(&[0x48, 0x85, 0xC0]); // test rax, rax
            self.asm.jcc(CC_E, there);
            self.call_into(c.func, args[i].0, args[i].1, to)?;
            self.asm.jmp(next);
            self.asm.bind(there);
            self.asm.load(RDI, record);
            alu_imm(self.asm, 0, Rm::R(RDI), at[i]);
            self.routine(Routine::Await);
            self.asm.load(RCX, record);
            for j in 0..self.slots_of_local(to) {
                mov_r_rm(self.asm, RAX, based(RCX, at[i] + x86par::VALUES + 8 * j as i32));
                let to = self.local(to, j)?;
                self.asm.store(to, RAX);
            }
            self.asm.bind(next);
        }
        self.asm.jmp(done);
        self.asm.bind(full);
        for (i, c) in calls.iter().enumerate() {
            self.call_into(c.func, args[i].0, args[i].1, c.local.0 as usize)?;
        }
        self.asm.bind(done);
        Ok(())
    }

    fn constant(&mut self, v: i64, d: u32) -> Result<(), BackendError> {
        self.asm.mov_rax_imm(v);
        let m = self.temp(d)?;
        self.asm.store(m, RAX);
        Ok(())
    }

    fn call(&mut self, func: FuncId, args: &'a [Expr], d: u32, tail: bool) -> Result<(), BackendError> {
        let callee = &self.program.funcs[func.0 as usize];
        let mut next = d;
        for (arg, ty) in args.iter().zip(&callee.locals) {
            self.expr(arg, next, false)?;
            next += self.layout.slots(*ty);
        }
        let params = next - d;
        if tail && func == self.fid {
            for i in 0..params {
                let (to, from) = (self.param(i)?, self.temp(d + i)?);
                self.asm.copy(to, from);
            }
            self.asm.jmp(self.entry);
            return Ok(());
        }
        self.call_with(self.func_labels[func.0 as usize], params, callee.ret, d)
    }

    /// Calls the code at `to`, which is not a function of the program.
    fn call_label(&mut self, to: Label, types: &[Ty], ret: Ty, args: &'a [Expr], d: u32) -> Result<(), BackendError> {
        let mut next = d;
        for (arg, ty) in args.iter().zip(types) {
            self.expr(arg, next, false)?;
            next += self.layout.slots(*ty);
        }
        self.call_with(to, next - d, ret, d)
    }

    /// Calls the code at `to` with the `params` temporaries from `d` on, where the result goes, too.
    fn call_with(&mut self, to: Label, params: u32, ret: Ty, d: u32) -> Result<(), BackendError> {
        for i in 0..params {
            let (to, from) = (self.out(i)?, self.temp(d + i)?);
            self.asm.copy(to, from);
        }
        let results = self.layout.slots(ret);
        if results > 0 {
            self.out(params + results - 1)?;
        }
        self.asm.call(to);
        for j in 0..results {
            let (to, from) = (self.temp(d + j)?, self.out(params + j)?);
            self.asm.copy(to, from);
        }
        Ok(())
    }

    fn prim(&mut self, op: PrimOp, args: &'a [Expr], d: u32) -> Result<(), BackendError> {
        for (i, arg) in args.iter().enumerate() {
            self.expr(arg, d + i as u32, false)?;
        }
        let a = self.temp(d)?;
        match op {
            PrimOp::Lock | PrimOp::Unlock | PrimOp::Wait | PrimOp::Wake | PrimOp::SetOwn => {
                self.asm.load(RDI, a);
                if args.len() > 1 {
                    let b = self.temp(d + 1)?;
                    self.asm.load(RSI, b);
                }
                if args.len() > 2 {
                    let c = self.temp(d + 2)?;
                    self.asm.load(RDX, c);
                }
                self.routine(match op {
                    PrimOp::Lock => Routine::Lock,
                    PrimOp::Unlock => Routine::Unlock,
                    PrimOp::Wait => Routine::Wait,
                    PrimOp::Wake => Routine::Wake,
                    _ => Routine::SetOwn,
                });
                return Ok(());
            }
            PrimOp::Secret(k) => {
                mov_r_rm(self.asm, RAX, x86rt::secret(k));
                self.asm.store(a, RAX);
                return Ok(());
            }
            PrimOp::Own => {
                let mac = x86mac::is_mac(self.asm);
                x86par::load_block(self.asm, mac, RAX, x86par::OWN);
                self.asm.store(a, RAX);
                return Ok(());
            }
            PrimOp::Sys(op) => {
                for (i, r) in x86rt::SYS_REGS.iter().enumerate().take(args.len()) {
                    let Mem::Rbp(disp) = self.temp(d + i as u32)? else { unreachable!("temporaries are below rbp") };
                    mov_r_rm(self.asm, *r, based(crate::ra::RBP, disp));
                }
                self.asm.call(self.rt.io.sys(op));
                self.asm.store(a, RAX);
                return Ok(());
            }
            PrimOp::PrintI64 | PrimOp::MemGrow => {
                self.asm.load(RDI, a);
                self.asm.call(if op == PrimOp::PrintI64 { self.rt.io.print_i64 } else { self.rt.grow });
                if op == PrimOp::MemGrow {
                    self.asm.store(a, RAX);
                }
                return Ok(());
            }
            PrimOp::Abort => {
                if let (Some(no_memory), [Expr::Int(134)]) = (self.rt.no_memory, args) {
                    self.asm.jmp(no_memory);
                    return Ok(());
                }
                self.asm.load(RDI, a);
                x86rt::emit_quit(self.asm, &self.uses, &self.rt.io);
                return Ok(());
            }
            PrimOp::MemSize => {
                self.asm.bytes(&[0x4C, 0x89]); // mov [a], r14
                self.asm.modrm_mem(6, a);
                return Ok(());
            }
            PrimOp::Load64 | PrimOp::LoadLen | PrimOp::Load8 | PrimOp::FLoad | PrimOp::LoadWord => {
                self.asm.load(RAX, a);
                if op != PrimOp::Load8 {
                    self.asm.bytes(&[0x4C, 0x39, 0xE8]); // cmp rax, r13
                    self.asm.outside(CC_AE, self.rt.fault);
                    self.asm.bytes(&[0x49, 0x8B, 0x04, 0x07]); // mov rax, [r15 + rax]
                } else {
                    self.asm.bytes(&[0x4C, 0x39, 0xF0]); // cmp rax, r14
                    self.asm.outside(CC_AE, self.rt.fault);
                    self.asm.bytes(&[0x41, 0x0F, 0xB6, 0x04, 0x07]); // movzx eax, byte [r15 + rax]
                }
                self.asm.store(a, RAX);
                return Ok(());
            }
            PrimOp::Load8S | PrimOp::Load16 | PrimOp::Load16U | PrimOp::Load32 | PrimOp::Load32U | PrimOp::FLoad32 => {
                self.asm.load(RAX, a);
                self.check_narrow(match op {
                    PrimOp::Load8S => 1,
                    PrimOp::Load16 | PrimOp::Load16U => 2,
                    _ => 4,
                });
                match op {
                    PrimOp::Load16 => self.asm.bytes(&[0x49, 0x0F, 0xBF, 0x04, 0x07]), // movsx rax, word [r15 + rax]
                    PrimOp::Load32 => self.asm.bytes(&[0x49, 0x63, 0x04, 0x07]),       // movsxd rax, dword [r15 + rax]
                    PrimOp::Load8S => self.asm.bytes(&[0x49, 0x0F, 0xBE, 0x04, 0x07]), // movsx rax, byte [r15 + rax]
                    PrimOp::Load16U => self.asm.bytes(&[0x41, 0x0F, 0xB7, 0x04, 0x07]), // movzx eax, word [r15 + rax]
                    PrimOp::Load32U => self.asm.bytes(&[0x41, 0x8B, 0x04, 0x07]),      // mov eax, [r15 + rax]
                    _ => {
                        self.asm.bytes(&[0xF3, 0x41, 0x0F, 0x5A, 0x04, 0x07]); // cvtss2sd xmm0, [r15 + rax]
                        self.asm.bytes(&[0x66, 0x48, 0x0F, 0x7E, 0xC0]); // movq rax, xmm0
                    }
                }
                self.asm.store(a, RAX);
                return Ok(());
            }
            PrimOp::Ctz => {
                self.asm.load(RAX, a);
                self.asm.bytes(&[0xB9, 64, 0, 0, 0]); // mov ecx, 64
                self.asm.bytes(&[0x48, 0x0F, 0xBC, 0xC0]); // bsf rax, rax: the zero flag is set for 0
                self.asm.bytes(&[0x48, 0x0F, 0x44, 0xC1]); // cmovz rax, rcx
                self.asm.store(a, RAX);
                return Ok(());
            }
            PrimOp::FSqrt
            | PrimOp::FAbs
            | PrimOp::FNeg
            | PrimOp::FFloor
            | PrimOp::FCeil
            | PrimOp::FTrunc
            | PrimOp::FNearest
            | PrimOp::FRound32
            | PrimOp::FFromI64
            | PrimOp::FToI64
            | PrimOp::FFromBits
            | PrimOp::FToBits => {
                self.float_unary(op, a);
                return Ok(());
            }
            _ => {}
        }
        let b = self.temp(d + 1)?;
        if op == PrimOp::PrintBytes {
            self.asm.load(RDI, a);
            self.asm.load(RSI, b);
            self.asm.call(self.rt.io.print_bytes);
            return Ok(());
        }
        if op == PrimOp::Fill64 {
            let c = self.temp(d + 2)?;
            self.asm.load(RDI, a);
            self.asm.load(RSI, b);
            self.asm.load(RDX, c);
            self.asm.call(self.rt.fill);
            return Ok(());
        }
        if let PrimOp::FAdd
        | PrimOp::FSub
        | PrimOp::FMul
        | PrimOp::FDiv
        | PrimOp::FMin
        | PrimOp::FMax
        | PrimOp::FEq
        | PrimOp::FLt
        | PrimOp::FLe = op
        {
            self.float_binary(op, a, b);
            return Ok(());
        }
        self.asm.load(RAX, a);
        self.asm.load(RCX, b);
        match op {
            PrimOp::Store64 | PrimOp::FStore | PrimOp::StoreWord => {
                self.asm.bytes(&[0x4C, 0x39, 0xE8]); // cmp rax, r13
                self.asm.outside(CC_AE, self.rt.fault);
                self.asm.bytes(&[0x49, 0x89, 0x0C, 0x07]); // mov [r15 + rax], rcx
                return Ok(());
            }
            PrimOp::Store8 => {
                self.asm.bytes(&[0x4C, 0x39, 0xF0]); // cmp rax, r14
                self.asm.outside(CC_AE, self.rt.fault);
                self.asm.bytes(&[0x41, 0x88, 0x0C, 0x07]); // mov [r15 + rax], cl
                return Ok(());
            }
            PrimOp::Store16 | PrimOp::Store32 | PrimOp::FStore32 => {
                self.check_narrow(if op == PrimOp::Store16 { 2 } else { 4 });
                match op {
                    PrimOp::Store16 => self.asm.bytes(&[0x66, 0x41, 0x89, 0x0C, 0x07]), // mov [r15 + rax], cx
                    PrimOp::Store32 => self.asm.bytes(&[0x41, 0x89, 0x0C, 0x07]),       // mov [r15 + rax], ecx
                    _ => {
                        self.asm.bytes(&[0x66, 0x48, 0x0F, 0x6E, 0xC1]); // movq xmm0, rcx
                        self.asm.bytes(&[0xF2, 0x0F, 0x5A, 0xC0]); // cvtsd2ss xmm0, xmm0
                        self.asm.bytes(&[0xF3, 0x41, 0x0F, 0x11, 0x04, 0x07]); // movss [r15 + rax], xmm0
                    }
                }
                return Ok(());
            }
            PrimOp::Add => self.asm.bytes(&[0x48, 0x01, 0xC8]),       // add rax, rcx
            PrimOp::Sub => self.asm.bytes(&[0x48, 0x29, 0xC8]),       // sub rax, rcx
            PrimOp::Mul => self.asm.bytes(&[0x48, 0x0F, 0xAF, 0xC1]), // imul rax, rcx
            PrimOp::AddOrStop | PrimOp::SubOrStop | PrimOp::MulOrStop => {
                self.asm.bytes(match op {
                    PrimOp::AddOrStop => &[0x48, 0x01, 0xC8],
                    PrimOp::SubOrStop => &[0x48, 0x29, 0xC8],
                    _ => &[0x48, 0x0F, 0xAF, 0xC1],
                });
                let text = self.temp(d + 2)?;
                self.asm.load(RDI, text);
                self.asm.jcc(CC_O, self.rt.overflow);
            }
            PrimOp::Div | PrimOp::Rem => {
                // `idiv` faults on MIN / -1, so divisor -1 is handled apart:
                // a / -1 = -a (wrapping) and a % -1 = 0.
                let (general, done) = (self.asm.label(), self.asm.label());
                self.asm.bytes(&[0x48, 0x83, 0xF9, 0xFF]); // cmp rcx, -1
                self.asm.jcc(CC_NE, general);
                if op == PrimOp::Div {
                    self.asm.bytes(&[0x48, 0xF7, 0xD8]); // neg rax
                } else {
                    self.asm.bytes(&[0x31, 0xC0]); // xor eax, eax
                }
                self.asm.jmp(done);
                self.asm.bind(general);
                self.asm.bytes(&[0x48, 0x99]); // cqo
                self.asm.bytes(&[0x48, 0xF7, 0xF9]); // idiv rcx
                if op == PrimOp::Rem {
                    self.asm.bytes(&[0x48, 0x89, 0xD0]); // mov rax, rdx
                }
                self.asm.bind(done);
            }
            PrimOp::MulHigh => {
                self.asm.bytes(&[0x48, 0xF7, 0xE1]); // mul rcx (rdx:rax)
                self.asm.bytes(&[0x48, 0x89, 0xD0]); // mov rax, rdx
            }
            PrimOp::DivWide => {
                self.asm.bytes(&[0x48, 0x89, 0xC2]); // mov rdx, rax
                self.asm.bytes(&[0x48, 0x89, 0xC8]); // mov rax, rcx
                let by = self.temp(d + 2)?;
                self.asm.load(RCX, by);
                self.asm.bytes(&[0x48, 0xF7, 0xF1]); // div rcx (rdx:rax)
            }
            PrimOp::And => self.asm.bytes(&[0x48, 0x21, 0xC8]), // and rax, rcx
            PrimOp::Or => self.asm.bytes(&[0x48, 0x09, 0xC8]),  // or rax, rcx
            PrimOp::Xor => self.asm.bytes(&[0x48, 0x31, 0xC8]), // xor rax, rcx
            // 64-bit shifts take `cl` modulo 64, as the IR does.
            PrimOp::Shl => self.asm.bytes(&[0x48, 0xD3, 0xE0]),  // shl rax, cl
            PrimOp::ShrU => self.asm.bytes(&[0x48, 0xD3, 0xE8]), // shr rax, cl
            PrimOp::ShrS => self.asm.bytes(&[0x48, 0xD3, 0xF8]), // sar rax, cl
            PrimOp::Eq | PrimOp::Lt | PrimOp::Le => {
                let cc = match op {
                    PrimOp::Eq => CC_E,
                    PrimOp::Lt => CC_L,
                    _ => CC_LE,
                };
                self.asm.bytes(&[0x48, 0x39, 0xC8]); // cmp rax, rcx
                self.asm.bytes(&[0x0F, 0x90 | cc, 0xC0]); // setcc al
                self.asm.bytes(&[0x0F, 0xB6, 0xC0]); // movzx eax, al
            }
            PrimOp::PrintI64
            | PrimOp::MemGrow
            | PrimOp::Abort
            | PrimOp::MemSize
            | PrimOp::Load64
            | PrimOp::LoadLen
            | PrimOp::Load8
            | PrimOp::Fill64
            | PrimOp::Sys(_)
            | PrimOp::PrintBytes
            | PrimOp::FAdd
            | PrimOp::FSub
            | PrimOp::FMul
            | PrimOp::FDiv
            | PrimOp::FMin
            | PrimOp::FMax
            | PrimOp::FSqrt
            | PrimOp::FAbs
            | PrimOp::FNeg
            | PrimOp::FFloor
            | PrimOp::FCeil
            | PrimOp::FTrunc
            | PrimOp::FNearest
            | PrimOp::FRound32
            | PrimOp::FEq
            | PrimOp::FLt
            | PrimOp::FLe
            | PrimOp::FFromI64
            | PrimOp::FToI64
            | PrimOp::FFromBits
            | PrimOp::FToBits
            | PrimOp::FLoad
            | PrimOp::Lock
            | PrimOp::Unlock
            | PrimOp::Wait
            | PrimOp::Wake
            | PrimOp::Own
            | PrimOp::Secret(_)
            | PrimOp::SetOwn
            | PrimOp::Load16
            | PrimOp::Load32
            | PrimOp::Load8S
            | PrimOp::Load16U
            | PrimOp::Load32U
            | PrimOp::FLoad32
            | PrimOp::LoadWord
            | PrimOp::Ctz => unreachable!("handled above"),
            PrimOp::Simd(_) => unreachable!("replaced by `simd/scalar.rs`"),
        }
        self.asm.store(a, RAX);
        Ok(())
    }

    /// Stops the program unless the `width` bytes at the address in `rax` lie in the memory.
    fn check_narrow(&mut self, width: u8) {
        self.asm.bytes(&[0x4C, 0x39, 0xF0]); // cmp rax, r14
        self.asm.outside(CC_AE, self.rt.fault);
        self.asm.bytes(&[0x48, 0x8D, 0x50, width - 1]); // lea rdx, [rax + width - 1]
        self.asm.bytes(&[0x4C, 0x39, 0xF2]); // cmp rdx, r14
        self.asm.outside(CC_AE, self.rt.fault);
    }

    /// `op xmm<reg>, qword [m]` for the scalar double instruction `F2 0F op`.
    fn sd_mem(&mut self, op: u8, reg: u8, m: Mem) {
        self.asm.bytes(&[0xF2, 0x0F, op]);
        self.asm.modrm_mem(reg, m);
    }

    /// `[a] = [a] op [b]` for a float operation or comparison.
    fn float_binary(&mut self, op: PrimOp, a: Mem, b: Mem) {
        match op {
            PrimOp::FEq | PrimOp::FLt | PrimOp::FLe => {
                // `ucomisd` sets ZF, PF and CF when a side is NaN, so "above" conditions are
                // false for NaN: `a < b` is `b` above `a`.
                self.sd_mem(0x10, 0, b); // movsd xmm0, [b]
                self.asm.bytes(&[0x66, 0x0F, 0x2E]); // ucomisd xmm0, [a]
                self.asm.modrm_mem(0, a);
                match op {
                    PrimOp::FLt => self.asm.bytes(&[0x0F, 0x90 | CC_A, 0xC0]),  // seta al
                    PrimOp::FLe => self.asm.bytes(&[0x0F, 0x90 | CC_AE, 0xC0]), // setae al
                    _ => {
                        self.asm.bytes(&[0x0F, 0x90 | CC_E, 0xC0]); // sete al
                        self.asm.bytes(&[0x0F, 0x90 | CC_NP, 0xC1]); // setnp cl
                        self.asm.bytes(&[0x20, 0xC8]); // and al, cl
                    }
                }
                self.asm.bytes(&[0x0F, 0xB6, 0xC0]); // movzx eax, al
                self.asm.store(a, RAX);
                return;
            }
            PrimOp::FMin => {
                self.sd_mem(0x10, 0, a); // movsd xmm0, [a]
                self.sd_mem(0x10, 1, b); // movsd xmm1, [b]
                self.asm.bytes(&[0x0F, 0x28, 0xD0]); // movaps xmm2, xmm0
                                                     // `minsd x, y` is `x < y ? x : y`: the second operand for a NaN or two zeros.
                                                     // Both orders together hold any NaN and any -0.0.
                self.asm.bytes(&[0xF2, 0x0F, 0x5D, 0xC1]); // minsd xmm0, xmm1
                self.asm.bytes(&[0xF2, 0x0F, 0x5D, 0xCA]); // minsd xmm1, xmm2
                self.asm.bytes(&[0x0F, 0x56, 0xC1]); // orps xmm0, xmm1
            }
            PrimOp::FMax => {
                self.sd_mem(0x10, 0, a); // movsd xmm0, [a]
                self.sd_mem(0x10, 1, b); // movsd xmm1, [b]
                self.asm.bytes(&[0x0F, 0x28, 0xD0]); // movaps xmm2, xmm0
                                                     // With t and u the two orders: they are equal bits, or zeros of different
                                                     // signs, or one is NaN. `d = u ^ t`; `(t | d) - d` is t; -0.0 - -0.0, which
                                                     // is 0.0; or NaN.
                self.asm.bytes(&[0xF2, 0x0F, 0x5F, 0xC1]); // maxsd xmm0, xmm1
                self.asm.bytes(&[0xF2, 0x0F, 0x5F, 0xCA]); // maxsd xmm1, xmm2
                self.asm.bytes(&[0x0F, 0x57, 0xC8]); // xorps xmm1, xmm0
                self.asm.bytes(&[0x0F, 0x56, 0xC1]); // orps xmm0, xmm1
                self.asm.bytes(&[0xF2, 0x0F, 0x5C, 0xC1]); // subsd xmm0, xmm1
            }
            _ => {
                self.sd_mem(0x10, 0, a); // movsd xmm0, [a]
                let opcode = match op {
                    PrimOp::FAdd => 0x58,
                    PrimOp::FMul => 0x59,
                    PrimOp::FSub => 0x5C,
                    _ => 0x5E,
                };
                self.sd_mem(opcode, 0, b);
            }
        }
        self.sd_mem(0x11, 0, a); // movsd [a], xmm0
    }

    /// `[a] = op [a]` for an operation of one operand to or from a float.
    fn float_unary(&mut self, op: PrimOp, a: Mem) {
        // 1.0 and 2^52.
        const ONE: i64 = 0x3FF0_0000_0000_0000;
        const TWO_52: i64 = 0x4330_0000_0000_0000;
        let done = self.asm.label();
        match op {
            // The bits are the value.
            PrimOp::FFromBits => {}
            PrimOp::FAbs | PrimOp::FNeg => {
                self.asm.load(RAX, a);
                let digit = if op == PrimOp::FAbs { 0xF0 } else { 0xF8 };
                self.asm.bytes(&[0x48, 0x0F, 0xBA, digit, 63]); // btr or btc rax, 63
                self.asm.store(a, RAX);
            }
            PrimOp::FSqrt => {
                self.sd_mem(0x51, 0, a); // sqrtsd xmm0, [a]
                self.sd_mem(0x11, 0, a);
            }
            PrimOp::FFromI64 => {
                self.asm.bytes(&[0xF2, 0x48, 0x0F, 0x2A]); // cvtsi2sd xmm0, qword [a]
                self.asm.modrm_mem(0, a);
                self.sd_mem(0x11, 0, a);
            }
            PrimOp::FToBits => {
                self.sd_mem(0x10, 0, a);
                self.asm.bytes(&[0x66, 0x0F, 0x2E, 0xC0]); // ucomisd xmm0, xmm0
                self.asm.jcc(CC_NP, done);
                self.asm.mov_rax_imm(float::NAN as i64);
                self.asm.store(a, RAX);
            }
            PrimOp::FToI64 => {
                self.sd_mem(0x10, 0, a);
                // MIN also stands for "out of range or NaN"; only it overflows when 1 is
                // subtracted.
                self.asm.bytes(&[0xF2, 0x48, 0x0F, 0x2C, 0xC0]); // cvttsd2si rax, xmm0
                self.asm.bytes(&[0x48, 0x83, 0xF8, 0x01]); // cmp rax, 1
                self.asm.jcc(CC_NO, done);
                let not_nan = self.asm.label();
                self.asm.bytes(&[0x0F, 0x57, 0xC9]); // xorps xmm1, xmm1
                self.asm.bytes(&[0x66, 0x0F, 0x2E, 0xC1]); // ucomisd xmm0, xmm1
                self.asm.jcc(CC_NP, not_nan);
                self.asm.bytes(&[0x31, 0xC0]); // xor eax, eax
                self.asm.jmp(done);
                self.asm.bind(not_nan);
                self.asm.jcc(CC_BE, done);
                self.asm.mov_rax_imm(i64::MAX);
                self.asm.bind(done);
                self.asm.store(a, RAX);
                return;
            }
            PrimOp::FRound32 => {
                self.sd_mem(0x10, 0, a);
                self.asm.bytes(&[0xF2, 0x0F, 0x5A, 0xC0]); // cvtsd2ss xmm0, xmm0
                self.asm.bytes(&[0xF3, 0x0F, 0x5A, 0xC0]); // cvtss2sd xmm0, xmm0
                self.asm.bytes(&[0x66, 0x48, 0x0F, 0x7E, 0xC0]); // movq rax, xmm0
                self.asm.store(a, RAX);
            }
            PrimOp::FNearest => {
                // For |x| < 2^52, adding and subtracting 2^52 rounds |x| to an integer, ties
                // to even; every other x is integral, infinite or NaN and stays.
                self.asm.load(RAX, a);
                self.asm.bytes(&[0x48, 0x89, 0xC1]); // mov rcx, rax
                self.asm.bytes(&[0x48, 0x0F, 0xBA, 0xF0, 63]); // btr rax, 63 (|x|)
                self.asm.bytes(&[0x48, 0x31, 0xC1]); // xor rcx, rax (the sign)
                self.asm.bytes(&[0x66, 0x48, 0x0F, 0x6E, 0xC0]); // movq xmm0, rax
                self.asm.mov_rax_imm(TWO_52);
                self.asm.bytes(&[0x66, 0x48, 0x0F, 0x6E, 0xC8]); // movq xmm1, rax
                self.asm.bytes(&[0x66, 0x0F, 0x2E, 0xC8]); // ucomisd xmm1, xmm0
                self.asm.jcc(CC_BE, done);
                self.asm.bytes(&[0xF2, 0x0F, 0x58, 0xC1]); // addsd xmm0, xmm1
                self.asm.bytes(&[0xF2, 0x0F, 0x5C, 0xC1]); // subsd xmm0, xmm1
                self.asm.bytes(&[0x66, 0x48, 0x0F, 0x7E, 0xC0]); // movq rax, xmm0
                self.asm.bytes(&[0x48, 0x09, 0xC8]); // or rax, rcx
                self.asm.store(a, RAX);
            }
            _ => {
                // Floor, ceil and trunc, through i64: a value it does not hold is integral,
                // infinite or NaN and stays. The sign is put back for a result of zero.
                self.sd_mem(0x10, 0, a);
                self.asm.bytes(&[0xF2, 0x48, 0x0F, 0x2C, 0xC0]); // cvttsd2si rax, xmm0
                self.asm.bytes(&[0x48, 0x83, 0xF8, 0x01]); // cmp rax, 1
                self.asm.jcc(CC_O, done);
                self.asm.bytes(&[0xF2, 0x48, 0x0F, 0x2A, 0xC8]); // cvtsi2sd xmm1, rax
                if op != PrimOp::FTrunc {
                    // The truncated value is off by one exactly when it is above x (floor) or
                    // below it (ceil).
                    let up = op == PrimOp::FCeil;
                    self.asm.mov_rax_imm(ONE);
                    self.asm.bytes(&[0x66, 0x48, 0x0F, 0x6E, 0xD8]); // movq xmm3, rax
                    if up {
                        self.asm.bytes(&[0x0F, 0x28, 0xD1]); // movaps xmm2, xmm1
                        self.asm.bytes(&[0xF2, 0x0F, 0xC2, 0xD0, 1]); // cmpltsd xmm2, xmm0
                    } else {
                        self.asm.bytes(&[0x0F, 0x28, 0xD0]); // movaps xmm2, xmm0
                        self.asm.bytes(&[0xF2, 0x0F, 0xC2, 0xD1, 1]); // cmpltsd xmm2, xmm1
                    }
                    self.asm.bytes(&[0x0F, 0x54, 0xD3]); // andps xmm2, xmm3
                    let opcode = if up { 0x58 } else { 0x5C };
                    self.asm.bytes(&[0xF2, 0x0F, opcode, 0xCA]); // addsd or subsd xmm1, xmm2
                }
                self.asm.bytes(&[0x66, 0x48, 0x0F, 0x7E, 0xC0]); // movq rax, xmm0
                self.asm.bytes(&[0x48, 0xC1, 0xE8, 63]); // shr rax, 63
                self.asm.bytes(&[0x48, 0xC1, 0xE0, 63]); // shl rax, 63
                self.asm.bytes(&[0x66, 0x48, 0x0F, 0x7E, 0xC9]); // movq rcx, xmm1
                self.asm.bytes(&[0x48, 0x09, 0xC8]); // or rax, rcx
                self.asm.store(a, RAX);
            }
        }
        self.asm.bind(done);
    }
}

/// `Fill64` uses `rep stosq` from this many words on.
const REP_WORDS: i32 = 128;

/// Virtual address of the file's first byte.
pub(crate) const BASE: u64 = 0x40_0000;
const EHDR_SIZE: u64 = 64;
const PHDR_SIZE: u64 = 56;
const PHDRS: u64 = 2;

/// The address of the first byte of code in [`elf_with_bss`]'s output.
pub(crate) fn code_address(bss: bool) -> u64 {
    BASE + EHDR_SIZE + PHDR_SIZE * (PHDRS + u64::from(bss))
}

/// Wraps `code` (entry point at offset 0) in an ELF64 executable: one read+execute
/// `PT_LOAD` segment mapping the whole file, and a `PT_GNU_STACK` entry asking for a
/// non-executable stack. No sections, interpreter or dynamic section. If `bss` is
/// `(address, bytes)`, a third, read+write `PT_LOAD` segment of zero bytes there with nothing
/// in the file.
pub(crate) fn elf_with_bss(code: &[u8], bss: Option<(u64, u64)>) -> Vec<u8> {
    let phdrs = PHDRS + u64::from(bss.is_some());
    let code_offset = EHDR_SIZE + PHDR_SIZE * phdrs;
    let file_size = code_offset + code.len() as u64;
    let mut out = Vec::with_capacity(file_size as usize);
    let u16le = |out: &mut Vec<u8>, v: u16| out.extend_from_slice(&v.to_le_bytes());
    let u32le = |out: &mut Vec<u8>, v: u32| out.extend_from_slice(&v.to_le_bytes());
    let u64le = |out: &mut Vec<u8>, v: u64| out.extend_from_slice(&v.to_le_bytes());

    // ELF header
    out.extend_from_slice(&[0x7F, b'E', b'L', b'F', 2, 1, 1, 0]); // 64-bit, LE, v1, SysV
    out.extend_from_slice(&[0; 8]);
    u16le(&mut out, 2); // ET_EXEC
    u16le(&mut out, 0x3E); // EM_X86_64
    u32le(&mut out, 1); // EV_CURRENT
    u64le(&mut out, BASE + code_offset); // e_entry
    u64le(&mut out, EHDR_SIZE); // e_phoff
    u64le(&mut out, 0); // e_shoff
    u32le(&mut out, 0); // e_flags
    u16le(&mut out, EHDR_SIZE as u16);
    u16le(&mut out, PHDR_SIZE as u16);
    u16le(&mut out, phdrs as u16);
    u16le(&mut out, 64); // e_shentsize
    u16le(&mut out, 0); // e_shnum
    u16le(&mut out, 0); // e_shstrndx

    // PT_LOAD, R+X, the whole file
    u32le(&mut out, 1);
    u32le(&mut out, 5);
    u64le(&mut out, 0); // p_offset
    u64le(&mut out, BASE); // p_vaddr
    u64le(&mut out, BASE); // p_paddr
    u64le(&mut out, file_size);
    u64le(&mut out, file_size);
    u64le(&mut out, 0x1000);

    // PT_GNU_STACK, R+W
    u32le(&mut out, 0x6474_E551);
    u32le(&mut out, 6);
    for _ in 0..5 {
        u64le(&mut out, 0);
    }
    u64le(&mut out, 16);

    if let Some((addr, bytes)) = bss {
        // PT_LOAD, R+W, zero-filled, nothing from the file
        u32le(&mut out, 1);
        u32le(&mut out, 6);
        u64le(&mut out, 0); // p_offset
        u64le(&mut out, addr);
        u64le(&mut out, addr);
        u64le(&mut out, 0); // p_filesz
        u64le(&mut out, bytes);
        u64le(&mut out, 0x1000);
    }

    out.extend_from_slice(code);
    out
}
