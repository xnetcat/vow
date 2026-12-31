//! What the ARM64 emitter puts around a program: the start, the linear memory, standard output,
//! which is held back in a buffer, the operations of the IR's `SYS_TABLE`, and the ends of
//! a program. It does what `x86rt.rs` and `x86opt.rs` do on x86-64, whose documentation says
//! why; only how differs.
//!
//! # Three systems
//!
//! On Linux the runtime makes system calls. ARM64 has fewer of them than x86-64 (`openat` and no
//! `open`), a shorter `struct stat`, and four flags of `open` with other values. On macOS only
//! the functions of libSystem are a stable interface, so there the runtime calls these
//! ([`Runtime::sys`] gives both the same form), and `a64mac.rs` turns what they take and give into what
//! the table describes: numbers, flags and layouts of x86-64 Linux, which the standard
//! library knows on every target. On Windows it calls the functions of `system.rt` (`x86win/arm64.rs`), which do the same there.
//!
//! # State
//!
//! A segment of zeros has the state of the runtime ([`HELD`] and what follows), the
//! output buffer and the stack of the signal handler. On macOS the pointers to the functions of
//! libSystem are in a segment in front of it, which nobody can write once the program runs.
//!
//! # Registers
//!
//! The routines take operands in `x0`-`x5`, return in `x0`, and destroy only what a call may
//! destroy (`a64low::LOST`) and the emitter's registers. `sp` is a multiple of 16
//! wherever something is called.

use crate::a64::{
    self, access, access_at, addsub_imm, load, mov, pair, store, Asm, Cc, Else, Label, Logic, Mem, Shift, Step, LR, SP, V0, ZR,
};
use crate::a64low::MEMORY;
use crate::a64opt::{Way, COMMITTED, RESERVED, SECRET, SIZE, SIZE_7};
use crate::cabi::Imports;
use crate::check::Uses;
use crate::elfdyn::{self, Machine};
use crate::library::{Code, Data, Kind, Library, Ref, ALIGN};
use crate::stack::StackUse;
use crate::state::arm::FRONT;
use crate::x86par::Records;
use crate::x86win::arm64::{self, Windows};
use crate::{a64c, a64mac, a64par, a64proc, crypt, elf, foreign, large, macho, object, BackendError, Target};
use vow_ir::{Extent, Program, Row, SysArg, SysOp, CONSTANTS, SECRET_WORDS, SYS_TABLE};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Os {
    Linux,
    Mac,
    Windows,
}

/// The memory grows by multiples of this, which is a multiple of the size of a page.
const CHUNK: i64 = 1 << 16;
/// The most bytes reserved for it.
const RESERVE: i64 = 1 << 40;

/// The state, by its place in the segment. How many bytes are held back:
pub(crate) const HELD: u64 = 0;
/// 0: not known yet; [`HOLD`] or [`DIRECT`].
const MODE: i64 = 8;
const HOLD: u64 = 1;
const DIRECT: u64 = 2;
/// The arguments and the environment of `main` on macOS.
pub(crate) const ARGUMENTS: u64 = 16;
pub(crate) const ENVIRONMENT: u64 = 24;
/// The files that `a64mac.rs` makes up.
pub(crate) const MADE_UP: u64 = 256;
/// Where the buffer starts, and its size.
const BYTES: u64 = 4096;
const BUFFER: i64 = 1 << 16;
/// The stack of the signal handler: macOS takes none below 32 KiB, and on Linux what the kernel
/// saves there takes 9 KiB with the largest vector registers.
pub(crate) const HANDLER_STACK: i64 = 1 << 16;
/// The segment for pointers to functions, which is in front of the state on macOS.
pub(crate) const POINTERS: u64 = 1 << 14;

/// How far from the stack pointer an access is taken to be one to the stack.
const NEAR_STACK: i64 = 64 << 10;

pub(crate) const EINTR: u64 = 4;
const EAGAIN: u64 = 11;
const EPIPE: u64 = 32;

const SIGFPE: i64 = 8;
const SIGBUS: i64 = 10;
const SIGSEGV: i64 = 11;
const SIGPIPE: i64 = 13;

/// A system call on Linux, by its number, and a function of libSystem.
#[derive(Clone, Copy)]
pub(crate) enum Call {
    Both(i64, &'static str),
}

const WRITE: Call = Call::Both(64, "_write");
const EXIT: Call = Call::Both(94, "__exit");
/// The same after the C library has done what it does at the end of a program, such as writing out what its files
/// hold back. For programs that call it.
const EXIT_OF_C: &str = "exit";
const MMAP: Call = Call::Both(222, "_mmap");
const MUNMAP: Call = Call::Both(215, "_munmap");
const MPROTECT: Call = Call::Both(226, "_mprotect");

/// Labels of the routines here.
#[derive(Clone, Copy)]
pub(crate) struct Labels {
    pub(crate) print_i64: Label,
    pub(crate) print_bytes: Label,
    pub(crate) grow: Label,
    pub(crate) fill: Label,
    /// Ends the program with the status in `x0`, after it wrote out what is held back.
    pub(crate) abort: Label,
    /// Ends it for lack of memory.
    no_memory: Label,
    /// Ends the program with the message at `x0`: a sum did not fit.
    pub(crate) overflow: Label,
    /// The same, for the program's own end with status 134, if it has the linear memory.
    pub(crate) ends_134: Option<Label>,
    /// Ends it after an access outside of the memory, and after a division by zero.
    pub(crate) fault: Label,
    pub(crate) no_divisor: Label,
    /// Writes out what is held back.
    pub(crate) flush: Label,
    /// Appends `x2 > 0` bytes at `x1` to the output.
    pub(crate) out: Label,
    /// These two and `grow` without the locks that a program with threads needs; without threads they are the
    /// same.
    pub(crate) raw_flush: Label,
    pub(crate) raw_out: Label,
    pub(crate) raw_grow: Label,
    /// In a program that uses threads or what synchronises them.
    pub(crate) threads: Option<a64par::Threads>,
    /// On macOS: minus the number that Linux has for the error the last function reported.
    pub(crate) error: Label,
    /// Lets go of the terminal, in a program that may hold it.
    pub(crate) release: Label,
    /// The first of the operations, one label per row of the table.
    sys: Label,
}

impl Labels {
    pub(crate) fn sys(&self, op: SysOp) -> Label {
        self.sys.after(op as usize)
    }
}

pub(crate) struct Runtime {
    pub(crate) way: Way,
    pub(crate) uses: Uses,
    checks: bool,
    /// [`crate::library::is_lent_memory`].
    pub(crate) anywhere: bool,
    pub(crate) labels: Labels,
    pub(crate) shared: a64mac::Shared,
    /// The functions of libraries used so far, in the order of their pointers: of libSystem, and those that the
    /// program calls.
    pub(crate) imports: Imports,
    /// What a program that calls C has besides.
    pub(crate) foreign: a64c::Foreign,
    /// Where the bytes are that the stack of each thread but the first needs, or 0 (`stack.rs`). In a program with threads.
    pub(crate) thread_stack: Label,
    /// On Windows.
    pub(crate) windows: Option<Windows>,
}

/// `x` rounded up to a multiple of `to`, a power of two.
pub(crate) fn round_up(x: u64, to: u64) -> u64 {
    (x + to - 1) & !(to - 1)
}

/// Puts `r` and `s` at `sp + at`.
pub(crate) fn keep(asm: &mut Asm, r: u8, s: u8, at: i64) {
    asm.put(pair(false, r, s, SP, at, Step::None));
}

/// Takes them back.
pub(crate) fn back(asm: &mut Asm, r: u8, s: u8, at: i64) {
    asm.put(pair(true, r, s, SP, at, Step::None));
}

impl Runtime {
    pub(crate) fn new(asm: &mut Asm, way: Way, uses: &Uses, checks: bool, records: &Records) -> Runtime {
        let [print_i64, print_bytes, grow, fill, abort, no_memory, overflow, fault, no_divisor, flush, out, error, release] =
            std::array::from_fn(|_| asm.label());
        let sys = asm.labels(SYS_TABLE.len());
        let ends_134 = uses.memory.then_some(no_memory);
        let threads = (uses.threads() || uses.sync).then(|| a64par::Threads::new(asm, records));
        let [raw_flush, raw_out, raw_grow] = if threads.is_some() { std::array::from_fn(|_| asm.label()) } else { [flush, out, grow] };
        let labels = Labels {
            print_i64,
            print_bytes,
            grow,
            fill,
            abort,
            no_memory,
            overflow,
            ends_134,
            fault,
            no_divisor,
            flush,
            out,
            raw_flush,
            raw_out,
            raw_grow,
            threads,
            error,
            release,
            sys,
        };
        let imports = match way.os {
            Os::Linux => foreign::imports(Target::Arm64Linux),
            Os::Mac => foreign::imports(Target::Arm64Macos),
            Os::Windows => arm64::no_functions(),
        };
        let windows = (way.os == Os::Windows).then(|| Windows::new(asm, uses, way.most_memory, way.library));
        let (shared, foreign, thread_stack) = (a64mac::Shared::new(asm), a64c::Foreign::new(asm), asm.label());
        Runtime { way, uses: *uses, checks, anywhere: false, labels, shared, imports, foreign, thread_stack, windows }
    }

    /// The code for threads.
    ///
    /// # Panics
    ///
    /// If the program has none.
    pub(crate) fn threads(&self) -> a64par::Threads {
        self.labels.threads.expect("a program with threads")
    }

    pub(crate) fn has_threads(&self) -> bool {
        self.labels.threads.is_some()
    }

    pub(crate) fn linux(&self) -> bool {
        self.way.os == Os::Linux
    }

    pub(crate) fn mac(&self) -> bool {
        self.way.os == Os::Mac
    }

    pub(crate) fn windows(&self) -> bool {
        self.way.os == Os::Windows
    }

    /// Whether no library is loaded with the program.
    pub(crate) fn is_static(&self) -> bool {
        self.linux() && !self.uses.foreign
    }

    /// Whether the program has the linear memory; the secret is in front of it.
    fn memory(&self) -> bool {
        self.uses.memory || self.uses.secret != 0
    }

    /// `d` = the address of this place of the state.
    pub(crate) fn state(&self, asm: &mut Asm, d: u8, at: u64) {
        asm.data(d, at + if self.is_static() { 0 } else { POINTERS });
    }

    /// Calls a function of libSystem. What it returns is in `x0`; `x0`-`x17` are destroyed, and
    /// `v0`-`v7` and `v16`-`v31`.
    pub(crate) fn function(&mut self, asm: &mut Asm, name: &'static str) {
        self.pointer(asm, a64::X16, None, name);
        asm.put(a64::blr(a64::X16));
    }

    /// The same for one of the C library, by its name in C.
    pub(crate) fn libc(&mut self, asm: &mut Asm, name: &str) {
        if self.windows() {
            arm64::function_of_c(self, asm, None, name);
            return asm.put(a64::blr(a64::X16));
        }
        self.pointer(asm, a64::X16, None, &self.symbol(name));
        asm.put(a64::blr(a64::X16));
    }

    /// The name in a file of what C calls `name`.
    pub(crate) fn symbol(&self, name: &str) -> String {
        if self.linux() {
            name.into()
        } else {
            format!("_{name}")
        }
    }

    /// `d` = the address of `name` (its name in the file) in this library, or in that of the runtime.
    pub(crate) fn pointer(&mut self, asm: &mut Asm, d: u8, library: Option<&str>, name: &str) {
        let k = match library {
            Some(l) => self.imports.pointer(l, name),
            None => self.imports.pointer(&self.imports.libraries[0].clone(), name),
        };
        asm.data(d, 8 * k as u64);
        asm.put(load(Mem::X, d, d, 0));
    }

    /// The same for one that returns an `int`, and -1 for an error: `x0` is minus the number of
    /// the error then.
    pub(crate) fn checked(&mut self, asm: &mut Asm, name: &'static str) {
        self.function(asm, name);
        asm.put(a64::extract(true, 0, 0, 0, 32)); // sxtw x0, w0
        self.or_error(asm);
    }

    /// Whether the program is a library, whose signals are those of its host.
    pub(crate) fn is_library(&self) -> bool {
        self.way.library
    }

    /// `Way::memory`
    pub(crate) fn memory_at(&self) -> Option<(i64, i64)> {
        self.way.memory
    }

    /// Turns -1 in `x0` into minus the number of the error.
    pub(crate) fn or_error(&mut self, asm: &mut Asm) {
        let fine = asm.label();
        asm.jump_bit(false, 0, 63, fine);
        asm.call(self.labels.error);
        asm.bind(fine);
    }

    /// `svc` with this number.
    pub(crate) fn svc(&self, asm: &mut Asm, number: i64) {
        asm.mov_imm(8, number);
        asm.put(a64::SVC);
    }

    /// One operation with the operands in `x0`-`x5`. `x0` is its result, or minus the number
    /// of the error. Treat it as a call: `x0`-`x17` are destroyed.
    fn sys(&mut self, asm: &mut Asm, call: Call) {
        let Call::Both(number, name) = call;
        if self.linux() {
            return self.svc(asm, number);
        }
        if self.windows() {
            let name = match name {
                "_write" => "say",
                "_mmap" => "map",
                "_mprotect" => "commit",
                "__exit" => "quit",
                _ => unreachable!("{name} has no counterpart on Windows"),
            };
            return arm64::call(self, asm, name);
        }
        self.function(asm, name);
        // `mprotect` and `munmap` return an `int`, the others 64 bits; each is -1 for an error.
        if matches!(name, "_mprotect" | "_munmap") {
            asm.put(a64::extract(true, 0, 0, 0, 32));
        }
        asm.put(addsub_imm(false, true, ZR, 0, 1)); // cmn x0, #1
        let fine = asm.label();
        asm.jump_if(Cc::Ne, fine);
        asm.call(self.labels.error);
        asm.bind(fine);
    }

    /// Ends the program with the status in `x0`.
    pub(crate) fn exit(&mut self, asm: &mut Asm) {
        if self.uses.foreign && !self.way.library {
            // What a host does at its end can wait for a thread that waits for the lock, which this one has.
            if self.windows() {
                asm.put(a64::extract(false, 0, 0, 0, 8));
                if self.uses.holds() {
                    // As `quit` in `system.rt` does. Nothing of the program needs `x19` any more.
                    asm.put(a64::mov(19, 0));
                    arm64::call(self, asm, "leave_terminal");
                    asm.put(a64::mov(0, 19));
                }
            }
            self.libc(asm, EXIT_OF_C);
        } else {
            self.leave(asm);
        }
        asm.put(a64::UDF);
    }

    /// Ends this process with the status in `x0`, and does nothing else: what C has to do at its end is for the
    /// process that this one was made from.
    pub(crate) fn leave(&mut self, asm: &mut Asm) {
        let Call::Both(number, name) = EXIT;
        if self.linux() {
            self.svc(asm, number);
        } else if self.windows() {
            self.sys(asm, EXIT);
        } else {
            self.function(asm, name);
        }
    }

    /// Writes the message to standard error.
    pub(crate) fn complain(&mut self, asm: &mut Asm, message: &[u8]) {
        let (text, after) = (asm.label(), asm.label());
        asm.mov_imm(0, 2);
        asm.address(1, text);
        asm.mov_imm(2, message.len() as i64);
        self.sys(asm, WRITE);
        asm.jump(after);
        asm.bind(text);
        asm.bytes(message);
        asm.bind(after);
    }

    /// Writes the `x2` bytes at `x1` to standard error.
    pub(crate) fn write_error(&mut self, asm: &mut Asm) {
        asm.mov_imm(0, 2);
        self.sys(asm, WRITE);
    }

    /// Writes out what is held back and lets go of the terminal, where the program ends. With threads no other one can add to it or end
    /// the program from here on, the latter `always` or only if there is output.
    pub(crate) fn flush_last(&self, asm: &mut Asm, always: bool) {
        if self.has_threads() && (always || self.uses.prints()) {
            a64par::last_output(self, asm);
        }
        if self.uses.prints() {
            asm.call(self.labels.raw_flush);
        }
        if self.uses.holds() {
            asm.call(self.labels.release);
        }
    }

    /// `mmap` of `x1` bytes, private and not accounted for, with this protection. `x0` is the address; for an
    /// error the flags say "higher or same".
    pub(crate) fn map(&mut self, asm: &mut Asm, protection: i64) {
        asm.mov_imm(0, 0);
        asm.mov_imm(2, protection);
        asm.mov_imm(3, if self.linux() { 0x4022 } else { 0x1042 });
        asm.mov_imm(4, -1);
        asm.mov_imm(5, 0);
        self.sys(asm, MMAP);
        asm.put(addsub_imm(false, true, ZR, 0, 4095)); // cmn x0, #4095
    }

    /// New pages, to read and write, in place of the `x1` bytes at `x0`, on macOS. `x0` is 0, or negative for an error.
    pub(crate) fn map_again(&mut self, asm: &mut Asm) {
        asm.mov_imm(2, 3); // PROT_READ | PROT_WRITE
        asm.mov_imm(3, 0x1052); // MAP_NORESERVE | MAP_ANON | MAP_FIXED | MAP_PRIVATE
        asm.mov_imm(4, -1);
        asm.mov_imm(5, 0);
        self.sys(asm, MMAP);
        // The address is positive.
        asm.put(a64::logic(Logic::And, false, 0, 0, 0, Shift::Asr, 63));
    }

    /// `mprotect`. On Windows: nobody can write to these pages from here on.
    pub(crate) fn protect(&mut self, asm: &mut Asm) {
        if self.windows() {
            return arm64::call(self, asm, "protect");
        }
        self.sys(asm, MPROTECT);
    }

    // -----------------------------------------------------------------------------------
    // The start

    /// The entry point: sets everything up, calls `main` and ends with its result. `stack`: the bytes that `main` needs, if the
    /// system may give it less.
    pub(crate) fn start(&mut self, asm: &mut Asm, program: &Program, main: Label, stack: u64) {
        let (handler, data) = (asm.label(), asm.label());
        if self.way.library {
            self.start_library(asm, program, data);
            return self.routines(asm, program, handler, data);
        }
        if self.windows() {
            return self.start_on_windows(asm, program, main, handler, data);
        }
        if self.uses.crypt() && self.linux() {
            crypt::a64::detect(self, asm);
        }
        if self.linux() && self.uses.foreign {
            a64c::enter(self, asm);
        }
        if !self.linux() {
            // main(argc, argv, envp, apple)
            self.state(asm, 9, ARGUMENTS);
            asm.put(pair(false, 1, 2, 9, 0, Step::None));
            if self.way.deletes_itself {
                a64mac::delete_itself(self, asm);
            }
        }
        if self.uses.crypt() && !self.linux() {
            crypt::a64::detect(self, asm);
        }
        asm.put(mov(29, ZR));
        self.handle_faults(asm, handler);
        if self.linux() && self.has_threads() {
            // What it reads is on the stack that the kernel made: before there may be another one.
            a64par::single_instructions(self, asm);
        }
        if stack > 0 {
            self.own_stack(asm, stack);
        }
        if self.uses.prints() || [SysOp::Write, SysOp::Sendto].iter().any(|op| self.uses.has_sys(*op)) {
            // A write to a closed pipe or connection is an error, not the end.
            asm.mov_imm(9, 1); // SIG_IGN
            self.on_signal(asm, SIGPIPE, 0);
        }
        if self.memory() {
            self.reserve(asm, program.initial_memory());
        }
        self.put_data(asm, data, program);
        if self.uses.secret != 0 {
            self.draw_secret(asm);
        }
        if self.has_threads() {
            if !self.memory() {
                asm.put(mov(MEMORY, ZR));
            }
            a64par::start(self, asm);
        }
        if self.uses.foreign {
            asm.call(self.foreign.start);
        }
        asm.call(main);
        asm.jump(self.labels.abort);
        self.routines(asm, program, handler, data);
    }

    fn start_on_windows(&mut self, asm: &mut Asm, program: &Program, main: Label, handler: Label, data: Label) {
        let pieces = arm64::start(self, asm, program.initial_memory());
        if self.uses.crypt() {
            crypt::a64::detect(self, asm);
        }
        if self.has_threads() {
            a64par::single_instructions(self, asm);
        }
        self.put_data(asm, data, program);
        if self.uses.secret != 0 {
            self.draw_secret(asm);
        }
        if self.has_threads() {
            a64par::start(self, asm);
        }
        if self.uses.foreign {
            asm.call(self.foreign.start);
        }
        asm.call(main);
        asm.jump(self.labels.abort);
        arm64::end_of_start(self, asm, pieces);
        self.routines(asm, program, handler, data);
    }

    /// `enter` and `leave` (`library.rs`) and the function that they call once. It gives back all registers that
    /// belong to the caller. Signals are left to the program that uses the library.
    fn start_library(&mut self, asm: &mut Asm, program: &Program, data: Label) {
        if self.windows() {
            let pieces = arm64::start_library(self, asm, program.initial_memory());
            self.put_data(asm, data, program);
            if self.uses.secret != 0 {
                self.draw_secret(asm);
            }
            if self.uses.crypt() {
                crypt::a64::detect(self, asm);
            }
            asm.call(self.foreign.start);
            return arm64::end_of_library_start(self, asm, pieces);
        }
        let setup = asm.label();
        a64c::guard(self, asm, setup);
        asm.bind(setup);
        asm.put(pair(false, 19, LR, SP, -48, Step::Before));
        keep(asm, 20, 21, 16);
        keep(asm, MEMORY, 29, 32);
        asm.put(mov(29, ZR));
        if !self.linux() {
            // Those of the program that uses the library.
            for (function, strings) in [("_NSGetArgv", ARGUMENTS), ("_NSGetEnviron", ENVIRONMENT)] {
                self.libc(asm, function);
                asm.put(load(Mem::X, 10, 0, 0));
                self.state(asm, 9, strings);
                asm.put(store(Mem::X, 10, 9, 0));
            }
        }
        if self.memory() {
            self.reserve(asm, program.initial_memory());
        }
        self.put_data(asm, data, program);
        if self.uses.secret != 0 {
            self.draw_secret(asm);
        }
        if self.uses.crypt() {
            crypt::a64::detect(self, asm);
        }
        asm.call(self.foreign.start);
        back(asm, 20, 21, 16);
        back(asm, MEMORY, 29, 32);
        asm.put(pair(true, 19, LR, SP, 48, Step::After));
        asm.put(a64::RET);
    }

    /// The code that a program calls, and its data.
    fn routines(&mut self, asm: &mut Asm, program: &Program, handler: Label, data: Label) {
        self.end(asm);
        // On Windows it is in `system.rt`.
        if !self.way.library && !self.windows() {
            self.fault_handler(asm, handler);
        }
        self.output(asm);
        if self.uses.grow {
            asm.bind(self.labels.raw_grow);
            self.grow(asm);
        }
        if self.uses.fill {
            asm.bind(self.labels.fill);
            self.fill(asm);
        }
        let uses = self.uses;
        for row in SYS_TABLE.iter().filter(|r| uses.has_sys(r.op)) {
            asm.bind(self.labels.sys(row.op));
            self.operation(asm, row);
        }
        if uses.holds() {
            asm.bind(self.labels.release);
            if self.windows() {
                let l = arm64::bridged(self, "sys_release");
                asm.jump(l);
            } else {
                a64proc::emit_release(self, asm);
            }
        }
        if self.has_threads() {
            a64par::routines(self, asm);
        }
        if self.mac() {
            a64mac::shared(self, asm);
        }
        let copied = &program.data[..program.data.len() - usize::from(program.constants().is_some())];
        if !copied.is_empty() {
            asm.bind(data);
            for (at, bytes) in copied {
                asm.bytes(&at.to_le_bytes());
                asm.bytes(&(bytes.len() as u64).to_le_bytes());
                asm.bytes(bytes);
                asm.bytes(&vec![0; bytes.len().wrapping_neg() / 4 % 2 * 4]);
            }
        }
    }

    /// Has the system call the function in `x9` on a signal, with the flags in the table of
    /// its own. `x9` may be `SIG_IGN`.
    fn on_signal(&mut self, asm: &mut Asm, signal: i64, flags: i64) {
        asm.add_imm(SP, SP, -32);
        if self.linux() {
            // { handler, flags, restorer, no signals }: without a restorer the kernel has its own.
            asm.mov_imm(10, flags);
            keep(asm, 9, 10, 0);
            keep(asm, ZR, ZR, 16);
        } else {
            // { handler, no signals (32 bits), flags (32 bits) }
            asm.mov_imm(10, flags << 32);
            keep(asm, 9, 10, 0);
        }
        asm.mov_imm(0, signal);
        asm.put(addsub_imm(false, false, 1, SP, 0));
        asm.mov_imm(2, 0);
        if self.linux() {
            asm.mov_imm(3, 8);
            self.svc(asm, 134); // rt_sigaction
        } else {
            self.function(asm, "_sigaction");
        }
        asm.add_imm(SP, SP, 32);
    }

    /// Goes on with a stack of `size` bytes of its own for `main` if the system may give less, as `x86opt::emit_main_stack` does.
    /// Nothing after it finds what the kernel put on the stack.
    fn own_stack(&mut self, asm: &mut Asm, size: u64) {
        let stay = asm.label();
        asm.mov_imm(20, size as i64);
        asm.add_imm(SP, SP, -16);
        asm.mov_imm(0, 3); // RLIMIT_STACK
        asm.add_imm(1, SP, 0);
        self.svc(asm, 163); // getrlimit
        asm.put(load(Mem::X, 9, SP, 0));
        asm.add_imm(SP, SP, 16);
        asm.put(a64::extract(false, 9, 9, 1, 63)); // half of it
        asm.put(a64::cmp(20, 9));
        asm.jump_if(Cc::Ls, stay);
        asm.add_imm(1, 20, a64par::GUARD);
        self.map(asm, 0); // PROT_NONE
        asm.jump_if(Cc::Hs, stay);
        asm.add_imm(21, 0, a64par::GUARD);
        asm.put(mov(0, 21));
        asm.put(mov(1, 20));
        asm.mov_imm(2, 3); // PROT_READ | PROT_WRITE
        self.protect(asm);
        asm.jump_not_zero(0, stay);
        asm.put(a64::add(9, 21, 20));
        asm.add_imm(SP, 9, 0);
        asm.bind(stay);
    }

    /// Has the system call `handler`, on a stack of its own, for the first access to an
    /// address that is not there.
    fn handle_faults(&mut self, asm: &mut Asm, handler: Label) {
        self.state(asm, 9, self.handler_stack());
        self.signal_stack(asm);
        asm.address(9, handler);
        // A thread that finds the same while another one is about to end the program must find the handler, too.
        let once = !self.has_threads();
        if self.linux() {
            // SA_SIGINFO | SA_ONSTACK | SA_RESETHAND
            self.on_signal(asm, SIGSEGV, 0x0800_0004 | i64::from(once) << 31);
        } else {
            let flags = 0x41 | i64::from(once) << 2;
            self.on_signal(asm, SIGSEGV, flags);
            // A page that is there but may not be touched.
            asm.address(9, handler);
            self.on_signal(asm, SIGBUS, flags);
        }
    }

    /// Signals of this thread are handled on the [`HANDLER_STACK`] bytes at `x9`.
    pub(crate) fn signal_stack(&mut self, asm: &mut Asm) {
        asm.add_imm(SP, SP, -32);
        asm.mov_imm(10, HANDLER_STACK);
        if self.linux() {
            // { start, no flags, size }
            keep(asm, 9, ZR, 0);
            keep(asm, 10, ZR, 16);
        } else {
            // { start, size, no flags }
            keep(asm, 9, 10, 0);
            keep(asm, ZR, ZR, 16);
        }
        asm.put(addsub_imm(false, false, 0, SP, 0));
        asm.mov_imm(1, 0);
        if self.linux() {
            self.svc(asm, 132); // sigaltstack
        } else {
            self.function(asm, "_sigaltstack");
        }
        asm.add_imm(SP, SP, 32);
    }

    /// `handler(x0 = signal, x1 = siginfo_t *, x2 = ucontext_t *)`: writes out what is held
    /// back, and says so if the stack is full. Then the signal comes once more, no longer handled, and ends the program as it would
    /// have at first: on both systems it is `SIGSEGV`. (The access alone would not do: one that somebody sent has none.)
    fn fault_handler(&mut self, asm: &mut Asm, handler: Label) {
        let threads = self.has_threads();
        asm.bind(handler);
        asm.put(pair(false, 19, LR, SP, -32, Step::Before));
        keep(asm, MEMORY, 29, 16);
        if self.linux() {
            asm.put(load(Mem::X, 9, 1, 16)); // si_addr
            asm.put(load(Mem::X, 10, 2, 432)); // uc_mcontext.sp
            if threads {
                asm.put(pair(true, MEMORY, 29, 2, 408, Step::None));
            }
        } else {
            asm.put(load(Mem::X, 9, 1, 24)); // si_addr
            asm.put(load(Mem::X, 2, 2, 48)); // uc_mcontext
            asm.put(load(Mem::X, 10, 2, 264)); // __ss.__sp
            if threads {
                asm.put(pair(true, MEMORY, 29, 2, 240, Step::None));
            }
        }
        asm.put(a64::sub(19, 9, 10));
        self.flush_last(asm, true);
        let other = asm.label();
        asm.add_imm(19, 19, NEAR_STACK);
        asm.put(a64::cmp_imm(19, 2 * NEAR_STACK as u64));
        asm.jump_if(Cc::Hi, other);
        self.complain(asm, b"stack overflow: the recursion is too deep\n");
        asm.bind(other);
        if threads || !self.linux() {
            asm.mov_imm(9, 0); // SIG_DFL
                               // macOS reads the function first and then, later, on which stack and with which arguments to call it. If another
                               // thread has just overflowed its stack, too, that has to say what it did: without a stack it is `SIGILL`.
            self.on_signal(asm, SIGSEGV, if self.linux() { 0 } else { 0x41 });
        }
        // It waits until the handler returns. For `SIGBUS` it is the right name, too.
        if self.linux() {
            self.svc(asm, 172); // getpid
            asm.mov_imm(1, SIGSEGV);
            self.svc(asm, 129); // kill
        } else {
            asm.mov_imm(0, SIGSEGV);
            self.function(asm, "_raise");
        }
        back(asm, MEMORY, 29, 16);
        asm.put(pair(true, 19, LR, SP, 32, Step::After));
        asm.put(a64::RET);
    }

    /// Reserves the memory, makes the first `initial` bytes usable and fills in what is in
    /// front of it. `x28` is its address from here on.
    fn reserve(&mut self, asm: &mut Asm, initial: i64) {
        let (attempt, got) = (asm.label(), asm.label());
        let no_memory = self.labels.no_memory;
        let most = self.way.most_memory.map(|m| (m.min(RESERVE as u64) as i64) & -CHUNK);
        let map = |me: &mut Self, asm: &mut Asm| {
            asm.add_imm(1, 19, FRONT);
            me.map(asm, 0); // PROT_NONE
        };
        match most {
            Some(most) => asm.mov_imm(19, most),
            None if self.linux() => asm.mov_imm(19, RESERVE),
            None => a64mac::physical_memory(self, asm, 19, CHUNK),
        }
        asm.mov_imm(20, initial);
        asm.put(a64::cmp(19, 20));
        asm.jump_if(Cc::Lo, no_memory);
        asm.bind(attempt);
        map(self, asm);
        asm.jump_if(Cc::Lo, got);
        asm.put(a64::shift_imm(Shift::Lsr, 19, 19, 1));
        asm.put(a64::cmp(19, 20));
        asm.jump_if(Cc::Lo, no_memory);
        asm.jump(attempt);
        asm.bind(got);
        if self.linux() && most.is_none() {
            // Limited: give half back, so the stack and the kernel keep room.
            let done = asm.label();
            asm.mov_imm(9, RESERVE);
            asm.put(a64::cmp(19, 9));
            asm.jump_if(Cc::Eq, done);
            asm.put(a64::addsub(true, true, ZR, 19, 20, Shift::Lsl, 1));
            asm.jump_if(Cc::Lo, done);
            asm.add_imm(1, 19, FRONT);
            self.sys(asm, MUNMAP);
            asm.put(a64::shift_imm(Shift::Lsr, 19, 19, 1));
            map(self, asm);
            asm.jump_if(Cc::Hs, no_memory);
            asm.bind(done);
        }
        asm.add_imm(MEMORY, 0, FRONT);
        if self.linux() {
            // A wish the kernel may ignore: huge pages for the parts that are large enough.
            asm.put(mov(0, MEMORY));
            asm.put(mov(1, 19));
            asm.mov_imm(2, 14); // MADV_HUGEPAGE
            self.svc(asm, 233); // madvise
        }
        asm.add_imm(0, MEMORY, -FRONT);
        asm.add_imm(1, 20, FRONT);
        asm.mov_imm(2, 3); // PROT_READ | PROT_WRITE
        self.sys(asm, MPROTECT);
        asm.jump_not_zero(0, no_memory);
        asm.put(store(Mem::X, 19, MEMORY, RESERVED));
        asm.put(store(Mem::X, 20, MEMORY, COMMITTED));
        self.set_size(asm, 20);
    }

    /// The size of the memory is `size` from here on. Destroys `x10`.
    pub(crate) fn set_size(&self, asm: &mut Asm, size: u8) {
        asm.put(store(Mem::X, size, MEMORY, SIZE));
        asm.add_imm(10, size, -7);
        asm.put(store(Mem::X, 10, MEMORY, SIZE_7));
    }

    /// Puts the program's data into the memory. `data`: where the code has the pieces that are copied (see [`Runtime::routines`]).
    fn put_data(&mut self, asm: &mut Asm, data: Label, program: &Program) {
        let constants = program.constants();
        let pieces = program.data.len() - usize::from(constants.is_some());
        if pieces > 0 {
            copy_pieces(asm, data, &program.data[..pieces]);
        }
        if let Some(bytes) = constants {
            let from = asm.label();
            // On Linux the kernel may have any of these sizes, and what is moved is gone where it was: the tables of a file that uses
            // libraries are behind the code.
            let page = match self.way.os {
                Os::Linux => 1 << 16,
                Os::Mac => 1 << 14,
                Os::Windows => 1 << 12,
            };
            asm.pages(from, page, bytes, self.linux() && self.uses.foreign);
            self.map_constants(asm, from, bytes.len() as u64, page);
        }
    }

    /// The pages with the `bytes` at `from`, which are a part of the code, become those of their place in the memory. Nobody can write to
    /// them. If the system refuses, they are copied and protected.
    fn map_constants(&mut self, asm: &mut Asm, from: Label, bytes: u64, page: u64) {
        let (copy, word, done) = (asm.label(), asm.label(), asm.label());
        let size = bytes.next_multiple_of(page) as i64;
        asm.address(20, from);
        asm.add_imm(21, MEMORY, CONSTANTS);
        if self.linux() {
            // mremap(from, bytes, bytes, MREMAP_MAYMOVE | MREMAP_FIXED, to). A library leaves its own mapping behind (MREMAP_DONTUNMAP, from
            // Linux 5.13 on): the host could get other memory in the hole.
            asm.put(mov(0, 20));
            asm.mov_imm(1, bytes as i64);
            asm.mov_imm(2, bytes as i64);
            let flags = if self.way.library { 7 } else { 3 };
            asm.mov_imm(3, if planted!(Refused) { 0x40 } else { flags });
            asm.put(mov(4, 21));
            self.svc(asm, 216);
            asm.put(a64::cmp(0, 21));
            asm.jump_if(Cc::Eq, done);
        } else if self.mac() {
            // A library may have been put together by a linker that knows nothing of pages.
            asm.mov_imm(9, page as i64 - 1);
            asm.put(a64::logic(Logic::And, false, 9, 20, 9, Shift::Lsl, 0));
            asm.jump_not_zero(9, copy);
            // mach_vm_remap(this process, &to, size, 0, fixed and in place of what is there, this process, from, no copy, &now, &most, a copy
            // for a child)
            asm.add_imm(SP, SP, -48);
            asm.put(store(Mem::X, 21, SP, 24));
            self.function(asm, "_mach_task_self");
            asm.put(mov(5, 0));
            asm.add_imm(1, SP, 24);
            asm.mov_imm(2, size);
            asm.mov_imm(3, 0);
            asm.mov_imm(4, 0x4000);
            asm.put(mov(6, 20));
            asm.mov_imm(7, 0);
            asm.add_imm(9, SP, 32);
            asm.add_imm(10, SP, 40);
            asm.put(pair(false, 9, 10, SP, 0, Step::None));
            asm.mov_imm(9, if planted!(Refused) { 99 } else { 1 });
            asm.put(store(Mem::X, 9, SP, 16));
            self.function(asm, "_mach_vm_remap");
            asm.add_imm(SP, SP, 48);
            asm.put(a64::extract(true, 0, 0, 0, 32)); // sxtw x0, w0
            asm.jump_zero(0, done);
        }
        asm.bind(copy);
        if !self.windows() {
            // The place may be without pages now.
            asm.put(mov(0, 21));
            asm.mov_imm(1, size);
            asm.mov_imm(2, 3); // PROT_READ | PROT_WRITE
            asm.mov_imm(3, if self.linux() { 0x32 } else { 0x1012 }); // MAP_FIXED | MAP_ANONYMOUS | MAP_PRIVATE
            asm.mov_imm(4, -1);
            asm.mov_imm(5, 0);
            self.sys(asm, MMAP);
        }
        // Whole words: behind the last byte there are zeros up to the end of the page.
        asm.mov_imm(12, bytes.next_multiple_of(8) as i64);
        asm.bind(word);
        asm.add_imm(12, 12, -8);
        asm.put(a64::add(13, 20, 12));
        asm.put(load(Mem::X, 13, 13, 0));
        asm.put(a64::add(14, 21, 12));
        asm.put(store(Mem::X, 13, 14, 0));
        asm.jump_not_zero(12, word);
        asm.put(mov(0, 21));
        asm.mov_imm(1, size);
        asm.mov_imm(2, 1); // PROT_READ
        self.protect(asm);
        asm.bind(done);
    }

    /// Draws the secret. It is not written again.
    fn draw_secret(&mut self, asm: &mut Asm) {
        let bytes = 8 * i64::from(SECRET_WORDS);
        let (again, drawn) = (asm.label(), asm.label());
        asm.bind(again);
        asm.add_imm(0, MEMORY, SECRET);
        asm.mov_imm(1, bytes);
        if self.linux() {
            // getrandom(.., .., 0): all of so few bytes, or an error.
            asm.mov_imm(2, 0);
            self.svc(asm, 278);
            asm.put(a64::cmp_imm(0, bytes as u64));
        } else if self.windows() {
            asm.mov_imm(2, 0);
            arm64::call(self, asm, "sys_getrandom");
            asm.put(a64::cmp_imm(0, bytes as u64));
        } else {
            self.checked(asm, "_getentropy");
            asm.put(a64::cmp_imm(0, 0));
        }
        asm.jump_if(Cc::Eq, drawn);
        asm.put(addsub_imm(false, true, ZR, 0, EINTR));
        asm.jump_if(Cc::Eq, again);
        // Going on with numbers that others know would be a silent loss of what they are for.
        self.complain(asm, b"the system gives no random numbers\n");
        asm.mov_imm(0, 134);
        self.exit(asm);
        asm.bind(drawn);
    }

    // -----------------------------------------------------------------------------------
    // The ends

    fn end(&mut self, asm: &mut Asm) {
        asm.bind(self.labels.abort);
        if self.uses.prints() || self.uses.holds() {
            asm.put(mov(19, 0)); // nothing runs after this
            self.flush_last(asm, false);
            asm.put(mov(0, 19));
        }
        self.exit(asm);
        if self.memory() {
            asm.bind(self.labels.no_memory);
            self.flush_last(asm, true); // only one thread says it
            self.complain(asm, b"out of memory\n");
            asm.mov_imm(0, 134);
            self.exit(asm);
            if self.uses.stops {
                asm.bind(self.labels.overflow);
                asm.put(mov(19, 0)); // nothing runs after this
                self.flush_last(asm, false);
                asm.put(a64::add(1, MEMORY, 19));
                asm.put(load(Mem::X, 2, 1, 0));
                asm.put(a64::addsub_imm(false, false, 1, 1, 16));
                asm.mov_imm(0, 2);
                self.sys(asm, WRITE);
                asm.mov_imm(0, 134);
                self.exit(asm);
            }
            asm.bind(self.labels.fault);
            self.flush_last(asm, false);
            if self.windows() && self.is_library() {
                // As `emit_stop` of `x86rt.rs`: nobody is asked before the process ends.
                asm.mov_imm(0, 7);
                asm.put(a64::FAST_FAIL);
            } else {
                asm.put(a64::UDF);
            }
        }
        if self.checks {
            asm.bind(self.labels.no_divisor);
            self.flush_last(asm, false);
            if self.linux() {
                self.svc(asm, 172); // getpid
                asm.mov_imm(1, SIGFPE);
                self.svc(asm, 129); // kill
            } else if self.windows() {
                arm64::call(self, asm, "divided");
            } else {
                asm.mov_imm(0, SIGFPE);
                self.function(asm, "_raise");
            }
            asm.put(a64::UDF);
        }
    }

    // -----------------------------------------------------------------------------------
    // Memory

    /// `grow(x0 = n) -> x0`: the old size, or -1 where there is no more memory.
    fn grow(&mut self, asm: &mut Asm) {
        let (done, set_size, refused, not_changed, commit) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
        asm.put(load(Mem::X, 9, MEMORY, SIZE));
        asm.jump_zero(0, done);
        asm.jump_bit(true, 0, 63, refused);
        asm.put(load(Mem::X, 10, MEMORY, RESERVED));
        asm.put(a64::sub(10, 10, 9)); // room left
        asm.put(a64::cmp(0, 10));
        asm.jump_if(Cc::Hi, refused);
        asm.put(a64::add(11, 9, 0)); // new size
        asm.put(load(Mem::X, 12, MEMORY, COMMITTED));
        asm.put(a64::cmp(11, 12));
        asm.jump_if(Cc::Ls, set_size);
        // How much more than needed: a part of the size, so that this happens seldom. Pages nobody touches cost nothing.
        asm.put(a64::shift_imm(Shift::Lsr, 13, 11, large::AHEAD_SHIFT));
        asm.mov_imm(10, large::MOST_AHEAD.into());
        asm.put(a64::cmp(13, 10));
        asm.put(a64::select(Else::Same, 13, 13, 10, Cc::Lo));
        asm.bind(commit);
        asm.put(a64::add(13, 13, 11));
        asm.add_imm(13, 13, CHUNK - 1);
        asm.put(a64::logic_imm(Logic::And, 13, 13, -CHUNK as u64));
        asm.put(load(Mem::X, 10, MEMORY, RESERVED));
        asm.put(a64::cmp(13, 10));
        asm.put(a64::select(Else::Same, 13, 13, 10, Cc::Lo));
        asm.put(load(Mem::X, 12, MEMORY, COMMITTED));
        asm.put(pair(false, 9, 11, SP, -32, Step::Before));
        keep(asm, 13, LR, 16);
        asm.put(a64::add(0, MEMORY, 12));
        asm.put(a64::sub(1, 13, 12));
        asm.mov_imm(2, 3); // PROT_READ | PROT_WRITE
        self.sys(asm, MPROTECT);
        asm.jump_not_zero(0, not_changed);
        if self.linux() {
            // A call of the system leaves the other registers as they were.
            large::look_arm(asm);
        }
        back(asm, 13, LR, 16);
        asm.put(pair(true, 9, 11, SP, 32, Step::After));
        asm.put(store(Mem::X, 13, MEMORY, COMMITTED));
        asm.bind(set_size);
        self.set_size(asm, 11);
        asm.bind(done);
        asm.put(mov(0, 9));
        asm.put(a64::RET);
        asm.bind(not_changed);
        back(asm, 13, LR, 16);
        asm.put(pair(true, 9, 11, SP, 32, Step::After));
        // A system that counts what is promised may still have what is needed.
        asm.add_imm(10, 11, CHUNK);
        asm.put(a64::cmp(13, 10));
        asm.jump_if(Cc::Lo, refused);
        asm.mov_imm(13, 0);
        asm.jump(commit);
        asm.bind(refused);
        asm.mov_imm(0, -1);
        asm.put(a64::RET);
    }

    /// `fill(x0 = address, x1 = words, x2 = value)`
    fn fill(&self, asm: &mut Asm) {
        let (four, rest, one, done) = (asm.label(), asm.label(), asm.label(), asm.label());
        asm.put(a64::cmp_imm(1, 0));
        asm.jump_if(Cc::Le, done);
        asm.put(load(Mem::X, 9, MEMORY, SIZE));
        asm.put(a64::addsub(true, true, 9, 9, 0, Shift::Lsl, 0));
        self.outside(asm, Cc::Lo); // the address is over the size (or negative)
        asm.put(a64::addsub(true, true, ZR, 1, 9, Shift::Lsr, 3)); // against the whole words from there on
        self.outside(asm, Cc::Hi);
        asm.put(a64::add(0, 0, MEMORY));
        asm.put(addsub_imm(true, true, 1, 1, 4));
        asm.jump_if(Cc::Lo, rest);
        asm.align(16);
        asm.bind(four);
        asm.put(pair(false, 2, 2, 0, 0, Step::None));
        asm.put(pair(false, 2, 2, 0, 16, Step::None));
        asm.add_imm(0, 0, 32);
        asm.put(addsub_imm(true, true, 1, 1, 4));
        asm.jump_if(Cc::Hs, four);
        asm.bind(rest);
        asm.put(addsub_imm(false, true, 1, 1, 4)); // the 0 to 3 words left
        asm.jump_if(Cc::Eq, done);
        asm.bind(one);
        asm.add_imm(1, 1, -1);
        asm.put(access_at(false, Mem::X, 2, 0, 1, true));
        asm.jump_not_zero(1, one);
        asm.bind(done);
        asm.put(a64::RET);
    }

    /// Ends the program if an address was found outside of the memory, unless it may be there.
    fn outside(&self, asm: &mut Asm, cc: Cc) {
        if !self.anywhere {
            asm.jump_if(cc, self.labels.fault);
        }
    }

    /// Checks that the bytes at the address in `reg` lie inside the memory; `x9` says how many.
    /// Destroys `x10`.
    pub(crate) fn check(&self, asm: &mut Asm, reg: u8) {
        asm.put(load(Mem::X, 10, MEMORY, SIZE));
        asm.put(a64::addsub(true, true, 10, 10, 9, Shift::Lsl, 0));
        self.outside(asm, Cc::Lo); // more than there is (unsigned: a negative count, too)
        asm.put(a64::cmp(reg, 10));
        self.outside(asm, Cc::Hi);
    }

    // -----------------------------------------------------------------------------------
    // Standard output

    fn output(&mut self, asm: &mut Asm) {
        if !self.uses.prints() {
            return;
        }
        self.buffer(asm);
        if self.uses.print_i64 {
            asm.bind(self.labels.print_i64);
            self.print_i64(asm);
        }
        if self.uses.print_bytes {
            asm.bind(self.labels.print_bytes);
            // print_bytes(x0 = address, x1 = length)
            let empty = asm.label();
            asm.put(mov(9, 1));
            self.check(asm, 0);
            asm.jump_zero(1, empty);
            asm.put(mov(2, 1));
            asm.put(a64::add(1, 0, MEMORY));
            asm.jump(self.labels.out);
            asm.bind(empty);
            asm.put(a64::RET);
        }
    }

    /// `flush` and `out`.
    fn buffer(&mut self, asm: &mut Asm) {
        // write_all(x1 = bytes, x2 = how many > 0)
        let (write_all, again, wait, gone, nothing) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
        asm.bind(self.labels.raw_flush);
        self.state(asm, 9, HELD);
        asm.put(load(Mem::X, 2, 9, 0));
        asm.jump_zero(2, nothing);
        asm.put(store(Mem::X, ZR, 9, 0));
        asm.add_imm(1, 9, BYTES as i64);

        asm.bind(write_all);
        asm.put(pair(false, 19, 20, SP, -32, Step::Before));
        asm.put(store(Mem::X, LR, SP, 16));
        asm.put(mov(19, 1));
        asm.put(mov(20, 2));
        asm.bind(again);
        asm.mov_imm(0, 1);
        asm.put(mov(1, 19));
        asm.put(mov(2, 20));
        self.sys(asm, WRITE);
        let error = asm.label();
        asm.put(a64::cmp_imm(0, 0));
        asm.jump_if(Cc::Le, error); // an error, or no progress
        asm.put(a64::add(19, 19, 0));
        asm.put(a64::addsub(true, true, 20, 20, 0, Shift::Lsl, 0));
        asm.jump_if(Cc::Ne, again); // the rest of a short write
        asm.put(load(Mem::X, LR, SP, 16));
        asm.put(pair(true, 19, 20, SP, 32, Step::After));
        asm.bind(nothing);
        asm.put(a64::RET);

        asm.bind(error);
        for (number, to) in [(EINTR, again), (EAGAIN, wait), (EPIPE, gone)] {
            asm.put(addsub_imm(false, true, ZR, 0, number)); // cmn x0, #number
            asm.jump_if(Cc::Eq, to);
        }
        self.complain(asm, b"cannot write to standard output\n");
        asm.bind(gone);
        if self.uses.holds() {
            asm.call(self.labels.release);
        }
        asm.mov_imm(0, 1);
        self.exit(asm);

        // poll(&{ fd 1, POLLOUT }, 1, for ever)
        asm.bind(wait);
        asm.mov_imm(9, 0x4_0000_0001);
        asm.put(store(Mem::X, 9, SP, 24));
        asm.add_imm(0, SP, 24);
        asm.mov_imm(1, 1);
        if self.linux() {
            asm.mov_imm(2, 0);
            asm.mov_imm(3, 0);
            self.svc(asm, 73); // ppoll
        } else if self.windows() {
            arm64::call(self, asm, "pause");
        } else {
            asm.mov_imm(2, -1);
            self.function(asm, "_poll");
        }
        asm.jump(again);

        // out(x1 = bytes, x2 = how many > 0)
        let (full, ask, copy, words, small, last, eight, one) =
            (asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
        asm.bind(self.labels.raw_out);
        self.state(asm, 9, HELD);
        asm.put(load(Mem::X, 10, 9, MODE));
        asm.put(a64::cmp_imm(10, HOLD));
        asm.jump_if(Cc::Ne, ask);
        asm.bind(copy);
        asm.put(load(Mem::X, 3, 9, 0));
        asm.put(a64::add(4, 3, 2)); // the new number held back
        asm.put(a64::cmp_imm(4, BUFFER as u64));
        asm.jump_if(Cc::Hi, full);
        asm.add_imm(5, 9, BYTES as i64);
        asm.put(a64::add(5, 5, 3));
        // From x1 to x5. No byte outside the source is read: the end of the memory may be the end
        // of what is there.
        asm.put(addsub_imm(true, true, 6, 2, 16));
        asm.jump_if(Cc::Lo, small);
        asm.put(access_at(true, Mem::Q, V0 + 1, 1, 6, false)); // the last 16 bytes
        asm.put(a64::add(7, 5, 6));
        asm.bind(words);
        asm.put(load(Mem::Q, V0, 1, 0));
        asm.put(store(Mem::Q, V0, 5, 0));
        asm.add_imm(1, 1, 16);
        asm.add_imm(5, 5, 16);
        asm.put(a64::cmp(5, 7));
        asm.jump_if(Cc::Lo, words);
        asm.put(store(Mem::Q, V0 + 1, 7, 0)); // some of them again
        asm.bind(last);
        asm.put(store(Mem::X, 4, 9, 0));
        asm.put(a64::RET);
        asm.bind(small);
        asm.put(addsub_imm(true, true, 6, 2, 8));
        asm.jump_if(Cc::Hs, eight);
        asm.bind(one);
        asm.add_imm(2, 2, -1);
        asm.put(access_at(true, Mem::B, 6, 1, 2, false));
        asm.put(access_at(false, Mem::B, 6, 5, 2, false));
        asm.jump_not_zero(2, one);
        asm.jump(last);
        asm.bind(eight);
        asm.put(load(Mem::X, 7, 1, 0));
        asm.put(access_at(true, Mem::X, 8, 1, 6, false)); // the last 8 bytes
        asm.put(store(Mem::X, 7, 5, 0));
        asm.put(access_at(false, Mem::X, 8, 5, 6, false));
        asm.jump(last);

        asm.bind(full);
        asm.put(pair(false, 1, 2, SP, -32, Step::Before));
        asm.put(store(Mem::X, LR, SP, 16));
        asm.call(self.labels.raw_flush);
        asm.put(load(Mem::X, LR, SP, 16));
        asm.put(pair(true, 1, 2, SP, 32, Step::After));
        asm.put(a64::cmp_imm(2, BUFFER as u64));
        asm.jump_if(Cc::Hs, write_all);
        self.state(asm, 9, HELD);
        asm.jump(copy);

        asm.bind(ask);
        asm.put(a64::cmp_imm(10, DIRECT));
        asm.jump_if(Cc::Eq, write_all);
        asm.put(pair(false, 1, 2, SP, -96, Step::Before));
        asm.put(store(Mem::X, LR, SP, 16));
        asm.mov_imm(0, 1);
        if self.linux() {
            // ioctl(1, TCGETS, a struct termios of 36 bytes) works on terminals only.
            asm.mov_imm(1, 0x5401);
            asm.add_imm(2, SP, 32);
            self.svc(asm, 29);
            asm.put(a64::cmp_imm(0, 0));
        } else if self.windows() {
            arm64::call(self, asm, "terminal");
            asm.put(a64::cmp_imm(0, 0));
        } else {
            self.function(asm, "_isatty");
            asm.put(a64::extract(false, 0, 0, 0, 32));
            asm.put(a64::cmp_imm(0, 1));
        }
        asm.put(a64::cset(10, Cc::Eq));
        asm.add_imm(10, 10, HOLD as i64); // `HOLD`, or `DIRECT` for a terminal
        self.state(asm, 9, HELD);
        asm.put(store(Mem::X, 10, 9, MODE));
        asm.put(load(Mem::X, LR, SP, 16));
        asm.put(pair(true, 1, 2, SP, 96, Step::After));
        asm.jump(self.labels.raw_out);
    }

    /// `print_i64(x0)`: its decimal digits and `\n`.
    fn print_i64(&self, asm: &mut Asm) {
        let (digits, positive) = (asm.label(), asm.label());
        asm.add_imm(SP, SP, -48);
        asm.put(store(Mem::X, LR, SP, 32));
        asm.add_imm(1, SP, 31);
        asm.mov_imm(9, i64::from(b'\n'));
        asm.put(store(Mem::B, 9, 1, 0));
        // The magnitude as a number without a sign; the smallest number is its own.
        asm.put(a64::cmp_imm(0, 0));
        asm.put(a64::select(Else::Neg, 9, 0, 0, Cc::Ge));
        asm.mov_imm(10, 10);
        asm.bind(digits);
        asm.put(a64::udiv(11, 9, 10));
        asm.put(a64::madd(true, 12, 11, 10, 9));
        asm.add_imm(12, 12, i64::from(b'0'));
        asm.add_imm(1, 1, -1);
        asm.put(store(Mem::B, 12, 1, 0));
        asm.put(mov(9, 11));
        asm.jump_not_zero(9, digits);
        asm.jump_bit(false, 0, 63, positive);
        asm.mov_imm(12, i64::from(b'-'));
        asm.add_imm(1, 1, -1);
        asm.put(store(Mem::B, 12, 1, 0));
        asm.bind(positive);
        asm.add_imm(2, SP, 32);
        asm.put(a64::sub(2, 2, 1));
        asm.call(self.labels.out);
        asm.put(load(Mem::X, LR, SP, 32));
        asm.add_imm(SP, SP, 48);
        asm.put(a64::RET);
    }

    // -----------------------------------------------------------------------------------
    // The outside world

    /// One operation: operands in `x0`-`x5`, result in `x0`.
    fn operation(&mut self, asm: &mut Asm, row: &'static Row) {
        let n = row.args.len();
        asm.put(pair(false, LR, ZR, SP, -16, Step::Before));
        if self.has_threads() {
            // The functions of libSystem take locks.
            a64par::probe(self, asm);
        }
        if !row.quiet && self.uses.prints() {
            let nothing = asm.label();
            if !self.has_threads() {
                self.state(asm, 9, HELD);
                asm.put(load(Mem::X, 9, 9, 0));
                asm.jump_zero(9, nothing);
            }
            asm.add_imm(SP, SP, -48);
            (0..n.div_ceil(2) as u8).for_each(|k| keep(asm, 2 * k, 2 * k + 1, 16 * i64::from(k)));
            asm.call(self.labels.flush);
            (0..n.div_ceil(2) as u8).for_each(|k| back(asm, 2 * k, 2 * k + 1, 16 * i64::from(k)));
            asm.add_imm(SP, SP, 48);
            asm.bind(nothing);
        }
        let extent = |a: &SysArg| match a {
            SysArg::Reads(e) | SysArg::Writes(e) | SysArg::Updates(e) => Some(*e),
            // At least the first byte. The zero byte at the end is the caller's promise; the
            // system stops at the end of what is there, and only reads.
            SysArg::Text => Some(Extent::Bytes(1)),
            SysArg::Int | SysArg::Short | SysArg::Is(_) => None,
        };
        // A count that lies in memory is read once its own four bytes are known to be there.
        for in_memory in [false, true] {
            for (i, a) in row.args.iter().enumerate() {
                match extent(a) {
                    Some(Extent::Bytes(k)) if !in_memory => asm.mov_imm(9, k),
                    Some(Extent::Operand(j)) if !in_memory => asm.put(mov(9, j)),
                    Some(Extent::At(j)) if in_memory => asm.put(access_at(true, Mem::W, 9, MEMORY, j, false)),
                    _ => continue,
                }
                self.check(asm, i as u8);
            }
        }
        for (i, _) in row.args.iter().enumerate().filter(|(_, a)| extent(a).is_some()) {
            asm.put(a64::add(i as u8, i as u8, MEMORY));
        }
        let (long, done) = (asm.label(), asm.label());
        let short = || row.args.iter().enumerate().filter(|(_, a)| **a == SysArg::Short);
        for (i, _) in short() {
            asm.put(a64::extract(true, 9, i as u8, 0, 32)); // sxtw
            asm.put(a64::cmp(9, i as u8));
            asm.jump_if(Cc::Ne, long);
        }
        if crypt::is(row.op) {
            crypt::a64::operation(self, asm, row.op);
        } else if self.linux() {
            self.linux_operation(asm, row.op);
        } else if self.windows() {
            arm64::operation(self, asm, row);
        } else {
            a64mac::operation(self, asm, row.op);
        }
        if short().count() > 0 {
            asm.jump(done);
            asm.bind(long);
            asm.mov_imm(0, -22); // EINVAL
            asm.bind(done);
        }
        asm.put(pair(true, LR, ZR, SP, 16, Step::After));
        asm.put(a64::RET);
    }

    fn linux_operation(&mut self, asm: &mut Asm, op: SysOp) {
        /// The directory that relative paths start from: the current one.
        const AT_FDCWD: i64 = -100;
        // Moves the operands up behind that.
        let at_current = |asm: &mut Asm, operands: u8| {
            (0..operands).rev().for_each(|r| asm.put(mov(r + 1, r)));
            asm.mov_imm(0, AT_FDCWD);
        };
        match op {
            SysOp::Read => self.svc(asm, 63),
            SysOp::Write => self.svc(asm, 64),
            SysOp::Open | SysOp::OpenAt => {
                if op == SysOp::Open {
                    at_current(asm, 3);
                }
                // O_DIRECT, O_LARGEFILE | O_DIRECTORY, O_NOFOLLOW: bits 14, 15 | 16, 17 on
                // x86-64, and the other way round here.
                asm.put(a64::logic(Logic::Eor, false, 9, 2, 2, Shift::Lsr, 2));
                asm.put(a64::logic_imm(Logic::And, 9, 9, 0xC000));
                asm.put(a64::logic(Logic::Eor, false, 2, 2, 9, Shift::Lsl, 0));
                asm.put(a64::logic(Logic::Eor, false, 2, 2, 9, Shift::Lsl, 2));
                self.svc(asm, 56); // openat
            }
            SysOp::Close => self.svc(asm, 57),
            SysOp::Stat | SysOp::Lstat => {
                asm.put(store(Mem::X, 1, SP, 8));
                at_current(asm, 2);
                asm.mov_imm(3, if op == SysOp::Lstat { 0x100 } else { 0 }); // AT_SYMLINK_NOFOLLOW
                self.svc(asm, 79); // newfstatat
                self.linux_stat(asm);
            }
            SysOp::StatAt => {
                asm.put(store(Mem::X, 2, SP, 8));
                self.svc(asm, 79);
                self.linux_stat(asm);
            }
            SysOp::MkdirAt => self.svc(asm, 34),
            SysOp::ReadlinkAt => self.svc(asm, 78),
            SysOp::UnlinkAt => self.svc(asm, 35),
            SysOp::RenameAt => self.svc(asm, 276),
            SysOp::Fstat => {
                asm.put(store(Mem::X, 1, SP, 8));
                self.svc(asm, 80);
                self.linux_stat(asm);
            }
            SysOp::Lseek => self.svc(asm, 62),
            SysOp::Dup => self.svc(asm, 25),
            SysOp::Fsync => self.svc(asm, 82),
            SysOp::Fchmod => self.svc(asm, 52),
            SysOp::Fchown => self.svc(asm, 55),
            SysOp::Getxattr => self.svc(asm, 10),
            SysOp::Setxattr => self.svc(asm, 7),
            SysOp::Listxattr => self.svc(asm, 13),
            SysOp::Removexattr => self.svc(asm, 16),
            SysOp::CopyAccess => asm.mov_imm(0, -38), // ENOSYS
            SysOp::Rename => {
                asm.put(mov(3, 1));
                asm.put(mov(1, 0));
                asm.mov_imm(0, AT_FDCWD);
                asm.mov_imm(2, AT_FDCWD);
                self.svc(asm, 38); // renameat
            }
            SysOp::Mkdir => {
                at_current(asm, 2);
                self.svc(asm, 34); // mkdirat
            }
            SysOp::Rmdir | SysOp::Unlink => {
                at_current(asm, 1);
                asm.mov_imm(2, if op == SysOp::Rmdir { 0x200 } else { 0 }); // AT_REMOVEDIR
                self.svc(asm, 35); // unlinkat
            }
            SysOp::Getdents => self.svc(asm, 61),
            SysOp::ClockGettime => self.svc(asm, 113),
            SysOp::Sleep => self.svc(asm, 115),
            SysOp::Getrandom => self.svc(asm, 278),
            SysOp::Socket => self.svc(asm, 198),
            SysOp::Connect => self.svc(asm, 203),
            SysOp::Accept => self.svc(asm, 242),
            SysOp::Sendto => self.svc(asm, 206),
            SysOp::Recvfrom => self.svc(asm, 207),
            SysOp::Shutdown => self.svc(asm, 210),
            SysOp::Bind => self.svc(asm, 200),
            SysOp::Listen => self.svc(asm, 201),
            SysOp::Getsockname => self.svc(asm, 204),
            SysOp::Getpeername => self.svc(asm, 205),
            SysOp::Setsockopt => self.svc(asm, 208),
            SysOp::Getsockopt => self.svc(asm, 209),
            SysOp::Poll => {
                // ppoll(x0, x1, struct timespec, no signals)
                asm.mov_imm(9, 1000);
                asm.put(a64::udiv(10, 2, 9));
                asm.put(a64::madd(true, 11, 10, 9, 2));
                asm.mov_imm(9, 1_000_000);
                asm.put(a64::madd(false, 11, 11, 9, ZR));
                asm.put(pair(false, 10, 11, SP, -16, Step::Before));
                asm.add_imm(3, SP, 0);
                asm.put(a64::cmp_imm(2, 0));
                asm.put(a64::select(a64::Else::Same, 2, ZR, 3, a64::Cc::Lt));
                asm.mov_imm(3, 0);
                self.svc(asm, 73);
                asm.add_imm(SP, SP, 16);
            }
            SysOp::Pipe => self.svc(asm, 59),
            SysOp::Nonblock => self.svc(asm, 29),
            SysOp::Sigmask => self.svc(asm, 135),
            SysOp::Sigwait => self.svc(asm, 137),
            SysOp::Watch => {
                // The size of the entries becomes their number.
                asm.put(a64::extract(false, 1, 1, 3, 61));
                self.svc(asm, 73);
            }
            SysOp::Processor | SysOp::Cipher | SysOp::Multiply | SysOp::Digest | SysOp::Digest1 | SysOp::Digest512 | SysOp::Fold => {
                unreachable!("instructions, of `crypt.rs`")
            }
            SysOp::Discard => self.svc(asm, 233),
            SysOp::Truncate => self.svc(asm, 46),
            SysOp::Lock | SysOp::FindLock | SysOp::Flags => self.svc(asm, 25),
            SysOp::Wait => self.svc(asm, 260),
            SysOp::Kill => self.svc(asm, 129),
            SysOp::Getpid => self.svc(asm, 172),
            SysOp::Spawn | SysOp::Screen | SysOp::Pty | SysOp::Hold | SysOp::Release => self.several(asm, op),
            SysOp::Getcwd => self.svc(asm, 17),
            SysOp::Readlink => {
                at_current(asm, 3);
                self.svc(asm, 78); // readlinkat
            }
        }
    }

    /// The operations that are more than one call of the system (`a64proc.rs`).
    pub(crate) fn several(&mut self, asm: &mut Asm, op: SysOp) {
        let release = self.labels.release;
        match op {
            SysOp::Spawn => a64proc::emit_spawn(self, asm),
            SysOp::Screen => a64proc::emit_screen(self, asm),
            SysOp::Pty => a64proc::emit_pty(self, asm),
            SysOp::Hold => a64proc::emit_hold(self, asm, release),
            _ => asm.call(release),
        }
    }

    /// Turns the `struct stat` of ARM64, whose address is at `sp + 8`, into that of x86-64, unless
    /// `x0` is an error. Only bytes 16 to 64 and what is behind byte 120 differ.
    fn linux_stat(&self, asm: &mut Asm) {
        let failed = asm.label();
        asm.jump_not_zero(0, failed);
        asm.put(load(Mem::X, 1, SP, 8));
        asm.put(load(Mem::W, 9, 1, 16)); // mode
        asm.put(load(Mem::W, 10, 1, 20)); // nlink
        asm.put(load(Mem::X, 11, 1, 24)); // uid, gid
        asm.put(load(Mem::X, 12, 1, 32)); // rdev
        asm.put(load(Mem::W, 13, 1, 56)); // blksize
        asm.put(store(Mem::X, 10, 1, 16));
        asm.put(store(Mem::W, 9, 1, 24));
        asm.put(access(false, Mem::X, 11, 1, 28));
        asm.put(store(Mem::W, ZR, 1, 36));
        asm.put(store(Mem::X, 12, 1, 40));
        asm.put(store(Mem::X, 13, 1, 56));
        asm.put(pair(false, ZR, ZR, 1, 120, Step::None));
        asm.put(store(Mem::X, ZR, 1, 136));
        asm.bind(failed);
    }

    // -----------------------------------------------------------------------------------
    // The file

    fn handler_stack(&self) -> u64 {
        BYTES + if self.uses.prints() { BUFFER as u64 } else { 0 }
    }

    /// Where the state of `system.rt` is, on Windows, where no handler needs a stack.
    pub(crate) fn system_state(&self) -> u64 {
        self.handler_stack()
    }

    /// Where the state of `a64c.rs` is, behind everything else.
    pub(crate) fn foreign_state(&self) -> u64 {
        self.handler_stack() + self.windows.as_ref().map_or(HANDLER_STACK as u64, |w| w.state)
    }

    /// The whole executable: `asm` has all code. `Err`: this is more than `most` bytes.
    /// With how much stack its threads need, for the code that makes the stacks.
    pub(crate) fn finish(self, mut asm: Asm, most: u64, library: Option<&Library>, need: &StackUse) -> Result<Vec<u8>, BackendError> {
        if self.has_threads() {
            asm.bind(self.thread_stack);
            asm.bytes(&need.for_the_code());
        }
        let state = self.foreign_state() + self.foreign.state();
        if 8 * self.imports.functions.len() as u64 + elfdyn::dynamic_size(&self.imports) > POINTERS || self.imports.libraries.len() > 200 {
            return Err(BackendError::limit(format!("the program uses more than {} functions of C", POINTERS / 8)));
        }
        if self.windows() {
            return arm64::finish(self, asm, most, need, state, library);
        }
        if let Some(library) = library {
            return self.finish_library(asm, most, state, library);
        }
        let libraries = &self.imports.libraries;
        match self.way.os {
            Os::Linux if self.uses.foreign => {
                let machine = Machine::Arm64;
                let start = elf::BASE + elfdyn::code_start(0);
                let tables = elfdyn::tables_size(machine, &self.imports) + 8;
                let pointers = |size: u64| round_up(start + size + tables, 1 << 16);
                let mut at = 0;
                let data = |size| {
                    at = pointers(size);
                    at
                };
                let code = asm.finish_with(start, most, data, &[])?.code;
                let place = elfdyn::Place { machine, base: elf::BASE, pointers: at, room: POINTERS, state, zeros: &[] };
                Ok(elfdyn::executable(&code, &self.imports, &place))
            }
            Os::Linux => {
                let code = asm.finish_with(elf::CODE, most, elf::state_address, &[])?.code;
                Ok(elf::executable(&code, state))
            }
            Os::Mac => {
                let code = asm.finish_with(macho::code_address(libraries), most, |size| macho::data_address(libraries, size), &[])?.code;
                Ok(macho::executable(&code, &self.imports, state, need.for_main()))
            }
            Os::Windows => unreachable!("it is done"),
        }
    }

    fn finish_library(self, asm: Asm, most: u64, state: u64, library: &Library) -> Result<Vec<u8>, BackendError> {
        let labels = &self.foreign.functions;
        let names = library.symbols.iter().map(|s| self.symbol(s));
        let shared = library.kind == Kind::Shared;
        let machine = Machine::Arm64;
        if shared {
            let mut at = 0;
            let origin = if self.linux() { elfdyn::code_start(0) } else { macho::library_code(&self.imports.libraries, &library.name) };
            let data = |size: u64| {
                at = if self.linux() {
                    round_up(origin + size + elfdyn::library_tables(machine, &self.imports, library) + 8, 1 << 16)
                } else {
                    macho::library_data(&self.imports.libraries, &library.name, size)
                };
                at
            };
            let made = asm.finish_with(origin, most, data, labels)?;
            let symbols: Vec<(String, u64)> = names.zip(made.labels.iter().map(|l| origin + l)).collect();
            if !self.linux() {
                return Ok(macho::library(&made.code, &self.imports, state, &library.name, &symbols));
            }
            let place = elfdyn::Place { machine, base: 0, pointers: at, room: POINTERS, state, zeros: &[] };
            return Ok(elfdyn::library(&made.code, &self.imports, &place, &library.name, &symbols));
        }
        let align = asm.page().unwrap_or(0).max(ALIGN);
        let mut made = asm.finish_with(0, most, |_| 0, labels)?;
        for (at, _) in &made.refs {
            // The linker writes the distances.
            let at = *at as usize;
            for (at, field) in [(at, 0x60FF_FFE0), (at + 4, 0x003F_FC00)] {
                let word = u32::from_le_bytes(made.code[at..at + 4].try_into().expect("four bytes")) & !field;
                made.code[at..at + 4].copy_from_slice(&word.to_le_bytes());
            }
        }
        let symbols: Vec<(String, u64)> = names.zip(made.labels).collect();
        let refs = made.refs.iter().map(|(at, to)| Ref { at: *at, to: Data::of(*to, POINTERS) }).collect();
        let mac = !self.linux();
        let code = Code { bytes: made.code, align, symbols, refs, imports: self.imports, state };
        let object = if mac { object::macho(&code) } else { object::elf(machine, &code) };
        Ok(if library.kind == Kind::Archive { object::archive(&object, &code.symbols, mac) } else { object })
    }
}

/// Copies the `pieces` at `data` into the memory: for each its address there, its length, and
/// its bytes, with zeros up to a multiple of 8.
fn copy_pieces(asm: &mut Asm, data: Label, pieces: &[(i64, Vec<u8>)]) {
    let (piece, two, words, word, next) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.address(9, data);
    asm.mov_imm(10, pieces.len() as i64);
    asm.bind(piece);
    asm.put(pair(true, 11, 12, 9, 16, Step::After));
    asm.put(a64::add(11, 11, MEMORY));
    // x12 bytes are left. Two words at once if that is worth its code, a word, then single bytes: nothing behind the piece changes.
    let (bytes, byte) = (asm.label(), asm.label());
    if pieces.iter().any(|(_, bytes)| bytes.len() >= 256) {
        asm.put(addsub_imm(true, true, 12, 12, 16));
        asm.jump_if(Cc::Lo, words);
        asm.bind(two);
        asm.put(pair(true, 13, 14, 9, 16, Step::After));
        asm.put(pair(false, 13, 14, 11, 16, Step::After));
        asm.put(addsub_imm(true, true, 12, 12, 16));
        asm.jump_if(Cc::Hs, two);
        asm.bind(words);
        asm.add_imm(12, 12, 16);
    }
    asm.bind(word);
    asm.put(a64::cmp_imm(12, 8));
    asm.jump_if(Cc::Lo, bytes);
    asm.put(load(Mem::X, 13, 9, 0));
    asm.put(store(Mem::X, 13, 11, 0));
    asm.add_imm(9, 9, 8);
    asm.add_imm(11, 11, 8);
    asm.add_imm(12, 12, -8);
    asm.jump(word);
    asm.bind(bytes);
    asm.jump_zero(12, next);
    asm.put(load(Mem::X, 13, 9, 0));
    asm.add_imm(9, 9, 8);
    asm.bind(byte);
    asm.put(store(Mem::B, 13, 11, 0));
    asm.put(a64::shift_imm(Shift::Lsr, 13, 13, 8));
    asm.add_imm(11, 11, 1);
    asm.add_imm(12, 12, -1);
    asm.jump_not_zero(12, byte);
    asm.bind(next);
    asm.add_imm(10, 10, -1);
    asm.jump_not_zero(10, piece);
}
