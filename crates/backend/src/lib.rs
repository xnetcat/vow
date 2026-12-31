//! Code generators for Vow's first-order IR (`vow-ir`).
//!
//! The entry points share one contract, the module documentation of `vow-ir`:
//!
//! - [`validate`] checks every invariant the IR documents (plus this backend's
//!   implementation limits), and [`validate_for`] adds what one target cannot do (Linux
//!   has no host imports). The others call `validate_for` first, so they never see an
//!   invalid program and never panic.
//! - [`interpret`] and [`Interpreter`] are the reference semantics. Tests compare both
//!   emitters against them.
//! - [`emit_wasm`] produces a WebAssembly binary module.
//! - [`emit_native`] produces an executable: a static ELF file for x86-64 Linux
//!   ([`emit_elf_x86_64`]) or ARM64 Linux, or a signed Mach-O file for ARM64 macOS.
//!
//! # Value layout (all targets)
//!
//! Every type is flattened into a fixed number of 64-bit slots (see [`layout`]):
//! `I64`, `F64` and `Bool` take one slot (`Bool` is 0 or 1), `Unit` takes none, and `Data(t)` takes
//! one tag slot (the constructor number) followed by enough slots for its widest
//! constructor. A constructor's fields are laid out in order after the tag, each flattened
//! recursively, and unused trailing slots are zero. Types are acyclic, so this is finite.
//!
//! Values live on the machine stack (in Wasm, in locals and on the operand stack). The
//! only other storage is the IR's linear memory, which exists only in programs that use
//! a memory operation; see `wasm.rs`, `x86.rs` and `a64opt.rs` for how each target provides it.
//!
//! # Growth that fails
//!
//! `MemGrow(n)` with `n == 0` yields the size and changes nothing. With `n < 0`, or when
//! the target cannot provide `n` more bytes, it yields -1 and changes nothing. The
//! point at which memory runs out depends on the target: the interpreter's maximum is
//! configurable ([`Interpreter::set_max_memory`], 1 GiB by default), Wasm stops at
//! [`limits::MAX_WASM_MEMORY`] or the engine's limit, Linux at what the kernel grants, and macOS,
//! whose kernel grants everything, at the memory of the machine.
//!
//! # The outside world
//!
//! `PrimOp::Sys` performs one operation of the table in `vow-ir`: a system call on Linux
//! (`x86rt.rs` and `a64rt.rs`, which also hold back printed output and write it out in time), calls
//! of functions of libSystem on macOS (`a64mac.rs`), a call of the import `vow.sys` in Wasm, and an action on a [`World`] in memory in the interpreter.
//!
//! # Optimisation
//!
//! With `Options { optimize: false }` the plain emitters `wasm.rs` and `x86.rs` translate the
//! program as it is. With `optimize: true` it takes these steps:
//!
//! 1. The IR-to-IR passes in `opt.rs`: constant folding and propagation, copy propagation,
//!    known-branch resolution, removal of unused terminating effect-free bindings, sinking of
//!    calls out of `If`, bounded inlining, removal of unreachable functions, run to a fixed
//!    point with a round bound. The result is validated again, and a failure is an internal
//!    error in every build. A program too large for the budgets of `opt.rs` skips this step.
//! 2. The middle end (`middle.rs`), which is the same for all targets: each function becomes a
//!    graph of blocks in SSA form (`mir.rs`), which the passes of `mopt.rs` improve. What
//!    differs between the targets are options of the passes (`mopt::Traits`).
//! 3. An emitter for each target: `x86opt.rs` and `a64opt.rs`, which allocate registers (`ra.rs`),
//!    and `wasmopt.rs`, which makes structured control flow and uses the operand stack.
//!
//! ARM64 has no plain emitter of its own: `a64opt.rs` translates the graph as step 2 finds it.
//!
//! Where a function is over one of the limits of steps 2 and 3, the plain emitter takes the
//! whole program (for Wasm the one from step 1, if that fits). Semantics never change: output
//! bytes, results, aborts, termination and effect order are the same in both modes, and so is
//! the interface of a Wasm module.

/// Whether a mistake of this kind ([`faults::Fault`]) is to be made here: never but in the tests that count them.
macro_rules! planted {
    ($kind:ident) => {{
        #[cfg(debug_assertions)]
        let planted = crate::faults::here(crate::faults::Fault::$kind);
        #[cfg(not(debug_assertions))]
        let planted = false;
        planted
    }};
}

/// The same for a mistake of a pass ([`faults::Slip`]).
macro_rules! slip {
    ($kind:ident) => {{
        #[cfg(debug_assertions)]
        let planted = crate::faults::here(crate::faults::Fault::Pass(crate::faults::Slip::$kind));
        #[cfg(not(debug_assertions))]
        let planted = false;
        planted
    }};
}

mod a64;
mod a64c;
mod a64low;
mod a64mac;
mod a64opt;
mod a64par;
mod a64proc;
mod a64rt;
mod a64twins;
pub mod abi;
mod cabi;
mod chain;
mod check;
mod crypt;
mod elf;
mod elfdyn;
#[cfg(debug_assertions)]
#[doc(hidden)]
pub mod faults;
mod float;
mod foreign;
mod freq;
mod heapwatch;
mod interp;
mod large;
mod layout;
mod lengths;
mod library;
mod macho;
mod middle;
mod mir;
mod mopt;
mod near;
mod object;
mod opt;
mod overflow;
mod par;
mod passes;
mod ra;
mod range;
mod recent;
mod resources;
mod same;
pub mod schedule;
mod simd;
mod single;
mod slp;
mod split;
pub mod stack;
mod state;
mod strength;
pub mod symbols;
mod thin;
mod threads;
mod told;
mod unroll;
mod vector;
mod wasm;
mod wasmopt;
mod wasmpar;
mod wide;
mod world;
mod x86;
mod x86bsd;
mod x86c;
mod x86mac;
mod x86opt;
mod x86par;
mod x86proc;
mod x86rt;
mod x86win;

use stack::{Native, Nested};
use std::fmt;
use vow_ir::Program;

pub use stack::StackUse;
pub use vow_core::workers::Workers;

pub use interp::{interpret, Exit, HostCall, Interpreter, Run, ValidProgram, DEFAULT_MAX_MEMORY, DEFAULT_SECRET};
pub use library::{lent_memory, Kind, Library};
pub use world::{Connection, Event, World};
pub use x86win::import_library;

/// Why a program was rejected or could not be run or compiled.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BackendError {
    pub kind: ErrorKind,
    pub message: String,
}

/// What kind of failure a [`BackendError`] is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// The program breaks an IR invariant: a bug in whatever produced it.
    Invalid,
    /// The program is valid but exceeds one of the [`limits`].
    Limit,
    /// The program is valid but uses something the chosen target does not provide
    /// (host imports on Linux).
    Unsupported,
    /// The interpreter ran out of fuel, nested too deep, accessed memory out of bounds,
    /// or was asked for something the program does not offer.
    Runtime,
    /// The validator (`vow-validate`) found that the machine code does not do what the program says: a mistake of
    /// this backend, or of the validator.
    Miscompiled,
}

impl BackendError {
    pub(crate) fn new(message: impl Into<String>) -> BackendError {
        BackendError { kind: ErrorKind::Invalid, message: message.into() }
    }

    /// A program over an implementation limit.
    pub(crate) fn limit(message: impl Into<String>) -> BackendError {
        BackendError { kind: ErrorKind::Limit, message: message.into() }
    }

    pub(crate) fn unsupported(message: impl Into<String>) -> BackendError {
        BackendError { kind: ErrorKind::Unsupported, message: message.into() }
    }

    pub(crate) fn runtime(message: impl Into<String>) -> BackendError {
        BackendError { kind: ErrorKind::Runtime, message: message.into() }
    }
}

impl fmt::Display for BackendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for BackendError {}

/// Implementation limits. Programs beyond them are rejected by [`validate`].
pub mod limits {
    /// The most 64-bit slots one value of a data type may flatten to. WebAssembly engines
    /// limit a function to 1000 parameters and 1000 results, and values cross calls
    /// flattened.
    pub const MAX_VALUE_SLOTS: u64 = 1000;
    /// The most slots a function's parameters may flatten to, together. Also the most
    /// parameters a host import may take.
    pub const MAX_PARAM_SLOTS: u64 = 1000;
    /// The most 64-bit slots one function's stack frame may take: on x86, its non-parameter
    /// locals, temporaries and outgoing call area; in Wasm, its locals (parameters and
    /// scratch included). 64 KiB keeps a frame far inside the smallest default stack (about
    /// 1 MiB for WebAssembly in V8): 16 nested near-limit frames run under Node 22 (tested),
    /// 32 do not. Deeper chains of large frames can exhaust it, as deep recursion can.
    pub const MAX_FRAME_SLOTS: u64 = 8192;
    /// The most bytes of Wasm code one function may need. V8 and SpiderMonkey reject
    /// function bodies over 7,654,321 bytes.
    pub const MAX_WASM_FUNCTION_BYTES: u64 = 7_000_000;
    /// The most bytes of code a whole program may need on either target (in Wasm,
    /// import and export names included), its data included; and the end of the data in
    /// the memory at most.
    pub const MAX_PROGRAM_BYTES: u64 = 256 << 20;
    /// The deepest nesting of expressions, where the body of a `Let` does not count as
    /// nested (so long `let` chains are fine). Keeps every recursive pass within the stack.
    pub const MAX_NESTING: usize = 1000;
    /// The most host imports and the most exports a program may have. Engines accept
    /// 100,000 of each.
    pub const MAX_IMPORTS: usize = 10_000;
    pub const MAX_EXPORTS: usize = 10_000;
    /// The largest the linear memory can grow to in WebAssembly: 65,535 pages of 64 KiB.
    /// One page short of the 32-bit address space, so that the address `0xFFFF_FFFF`,
    /// which every out-of-range `I64` address is mapped to, is never inside the memory.
    pub const MAX_WASM_MEMORY: i64 = 65535 * 65536;
}

/// A compilation target, for [`validate_for`] and [`emit_native`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Wasm,
    X86_64Linux,
    Arm64Linux,
    Arm64Macos,
    X86_64Macos,
    X86_64Windows,
    Arm64Windows,
    X86_64FreeBsd,
}

impl Target {
    /// Those that are programs for a machine.
    pub const NATIVE: [Target; 7] = [
        Target::X86_64Linux,
        Target::Arm64Linux,
        Target::Arm64Macos,
        Target::X86_64Macos,
        Target::X86_64Windows,
        Target::Arm64Windows,
        Target::X86_64FreeBsd,
    ];

    /// The one whose programs run where this code runs, if there is one.
    pub fn host() -> Option<Target> {
        match (std::env::consts::OS, std::env::consts::ARCH) {
            ("linux", "x86_64") => Some(Target::X86_64Linux),
            ("linux", "aarch64") => Some(Target::Arm64Linux),
            ("macos", "aarch64") => Some(Target::Arm64Macos),
            ("macos", "x86_64") => Some(Target::X86_64Macos),
            ("windows", "x86_64") => Some(Target::X86_64Windows),
            ("windows", "aarch64") => Some(Target::Arm64Windows),
            ("freebsd", "x86_64") => Some(Target::X86_64FreeBsd),
            _ => None,
        }
    }

    /// Whether it is ARM64.
    pub fn arm64(self) -> bool {
        matches!(self, Target::Arm64Linux | Target::Arm64Macos | Target::Arm64Windows)
    }

    /// The name of a target in messages.
    fn name(self) -> &'static str {
        match self {
            Target::Wasm => "WebAssembly",
            Target::X86_64Linux => "x86-64 Linux",
            Target::Arm64Linux => "ARM64 Linux",
            Target::Arm64Macos => "ARM64 macOS",
            Target::X86_64Macos => "x86-64 macOS",
            Target::X86_64Windows => "x86-64 Windows",
            Target::Arm64Windows => "ARM64 Windows",
            Target::X86_64FreeBsd => "x86-64 FreeBSD",
        }
    }

    pub(crate) fn windows(self) -> bool {
        matches!(self, Target::X86_64Windows | Target::Arm64Windows)
    }

    pub(crate) fn macos(self) -> bool {
        matches!(self, Target::Arm64Macos | Target::X86_64Macos)
    }
}

/// What `vow-validate` has compared in a program.
pub type Counts = std::sync::Mutex<Compared>;
pub use vow_validate::Report as Compared;

/// Options for the emitters.
#[derive(Clone, Debug)]
pub struct Options {
    /// Run the IR optimiser (`opt.rs`) before either emitter, and on x86-64 use the
    /// register-allocating code generator (`x86opt.rs`). `false` gives the straightforward
    /// code of `wasm.rs` and `x86.rs` exactly, and on ARM64 that of `a64opt.rs` for the program
    /// as it is.
    pub optimize: bool,
    /// Compare every address with the size of the memory before a load or store in
    /// optimised x86-64 code, and stop with `SIGILL` when it lies outside. A program that
    /// `vow` accepted carries a proof that no access is out of range, so the check can
    /// only fire when the producer broke its promise (for one, by relying on a false
    /// axiom). Without checks such an access is undefined: it can corrupt the program's
    /// own memory or end it with `SIGSEGV`.
    ///
    /// In Wasm the engine compares addresses with the size of the memory, but they have only
    /// 32 bits. With checks, optimised code traps for one that does not fit; without, it is cut
    /// to 32 bits, so such an access may reach other data of the program, but nothing else.
    ///
    /// Has no effect with `optimize: false`: that code always checks. A library to which C lends memory ([`lent_memory`]) has no
    /// checks, whatever this says.
    pub bounds_checks: bool,
    /// The vector instructions that optimised code may use. None with `bounds_checks`, as a
    /// vector loop makes one access of many.
    pub vectors: Vectors,
    /// The most bytes the linear memory of a program for ARM64, macOS or Windows may grow to, for one that has to
    /// be kept from taking all there is: macOS cannot limit the memory of a process. `None`: as
    /// many as the system gives. (On x86-64 Linux `setrlimit` limits it.)
    pub most_memory: Option<u64>,
    /// A program for macOS deletes its own file when it starts: `vow run` wants to leave none, and
    /// a file that is gone cannot be started there. For the other targets this does nothing.
    pub deletes_itself: bool,
    /// In WebAssembly, `Par` runs its calls at the same time also in a program that starts no other
    /// threads. The module then shares its memory, and its host has to start threads for it
    /// (`wasmpar.rs`), so nobody gets one who did not ask for it. (A program with `Spawn` or an
    /// operation that synchronises needs such a host in any case.)
    pub threads: bool,
    /// Has `vow-validate` compare the finished machine code with the graph of each function, in optimised x86-64 code
    /// and in all ARM64 code. A difference is an error ([`ErrorKind::Miscompiled`]).
    pub validate: bool,
    /// Where to put what it has compared: nothing, if the program is one that it does not look at.
    pub counts: Option<&'static Counts>,
    /// How many calls of each function may be active at the same time on one stack, at most, by `FuncId`: as far as
    /// the producer knows it. 0, or no entry: it does not know. Only functions that call each other in a circle
    /// need one ([`stack`]). A number that is too small is no danger: the program may end as one does that
    /// overflows its stack.
    pub nested: Vec<u64>,
    /// In WebAssembly, the program counts what it does, and calls the import `vow.tick` now and then, which can
    /// end it (`wasmopt/turns.rs`): nothing else can, on the thread where it runs. Always so in a module with threads.
    pub stoppable: bool,
    /// In WebAssembly, the smallest module instead of the fastest: no copies of loops, no loops in vector
    /// instructions, and few functions inlined.
    pub small: bool,
    /// The program is a library for C, whose functions are those that its import [`vow_ir::foreign::LIBRARY`] gets, and the
    /// result is this kind of file. Not for macOS on Intel, whose programs need addresses that a library cannot have.
    pub library: Option<Library>,
    /// How many threads the compiler uses. The program is the same with any number.
    pub workers: Workers,
}

/// Which vector instructions there are.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Vectors {
    /// None: for WebAssembly engines without `simd128`.
    Off,
    /// Those of every machine: SSE2 on x86-64, NEON on ARM64, `simd128` in WebAssembly.
    Base,
    /// On x86-64 also AVX2 where the program finds that the processor has it.
    #[default]
    Auto,
    /// On x86-64 AVX2 wherever it pays, without a second body for other processors: on one that has
    /// no AVX2 the program says so and ends. Elsewhere like `Auto`.
    Avx2,
    /// Only the loops that ARM64 has for general registers (`vector/words.rs`), also where vectors
    /// are better or none of it pays. For tests.
    Words,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            optimize: true,
            bounds_checks: false,
            vectors: Vectors::Auto,
            most_memory: None,
            deletes_itself: false,
            threads: false,
            validate: true,
            counts: None,
            nested: Vec::new(),
            stoppable: false,
            small: false,
            library: None,
            workers: Workers::default(),
        }
    }
}

impl Options {
    /// At the start of each emitter: what an earlier program left in [`Options::counts`] is not of this one.
    fn nothing_compared(&self) {
        if let Some(mut counts) = self.counts.and_then(|c| c.lock().ok()) {
            *counts = Compared::NOTHING;
        }
    }
}

/// The stack of a thread of the interpreted program, as large as that of the entry points.
const STACK_BYTES: usize = vow_core::stack::STACK_SIZE;

/// Runs `f` with a large stack: on this thread if it has one (`vow_core::stack`, so that a
/// compiler that made one needs no second), else on a new one. The passes recurse once per
/// nested expression (at most `MAX_NESTING`) and the interpreter once per nested expression
/// or call (at most `interp::MAX_EVAL_DEPTH`).
fn on_big_stack<T: Send>(f: impl FnOnce() -> Result<T, BackendError> + Send) -> Result<T, BackendError> {
    vow_core::stack::with_big_stack(|| std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_or_else(|_| Err(panicked())))
}

/// What a part of the work that did not end well is, on this thread or another.
pub(crate) fn panicked() -> BackendError {
    BackendError::new("internal error: the backend panicked")
}

/// Checks the IR invariants documented in vow-ir (types of every expression, locals
/// assigned once, arm counts, acyclic types, main's signature, import and export
/// signatures) and the implementation limits in [`limits`]. Target independent: if it
/// accepts a program, [`emit_wasm`] succeeds on it, and so does [`emit_native`]
/// unless the program has imports, or this backend makes a mistake (see [`validate_for`] for both).
pub fn validate(program: &Program) -> Result<(), BackendError> {
    on_big_stack(|| check::validate(program).map(|_| ()))
}

/// The functions of a program that keeps all rules but the limits, which are over one of them
/// by themselves: too large a frame, too many parameters, too deep, too much code.
pub fn over_limit(program: &Program) -> Vec<vow_ir::FuncId> {
    on_big_stack(|| Ok(check::over_limit(program))).unwrap_or_default()
}

/// The type of the result of `op`.
pub fn prim_result(op: vow_ir::PrimOp) -> vow_ir::Ty {
    check::prim_signature(op).1
}

/// [`validate`], plus what `target` cannot do: a program with any import is rejected for the
/// native ones with [`ErrorKind::Unsupported`], and one that starts threads for those that have
/// none. If this accepts a program, the emitter for `target` succeeds on it, unless this backend makes a mistake that
/// `vow-validate` finds in the machine code ([`Options::validate`], [`ErrorKind::Miscompiled`]).
pub fn validate_for(program: &Program, target: Target) -> Result<(), BackendError> {
    on_big_stack(|| check::validate_for(program, target, Workers::default()).map(|_| ()))
}

/// A WebAssembly binary module. It imports the builtin host functions it uses from
/// module `vow` (`print_i64: (i64) -> ()`, `print_bytes: (i32, i32) -> ()`, `abort:
/// (i64) -> ()`) and the program's imports, and exports `main: () -> i64`, the program's
/// exports, and `memory` when the program uses memory. See `wasm.rs`. A program that needs
/// threads imports its memory and a few more things; see `wasmpar.rs`.
pub fn emit_wasm(program: &Program, options: &Options) -> Result<Vec<u8>, BackendError> {
    options.nothing_compared();
    on_big_stack(|| {
        let mut validated = check::validate_for(program, Target::Wasm, options.workers)?;
        let bare = validated.uses.crypt().then(|| crypt::without(program, keeps_vectors(options)));
        let program = bare.as_ref().unwrap_or(program);
        if bare.is_some() {
            validated = check::validate_for(program, Target::Wasm, options.workers)?;
        }
        let plain = vectors_go_first(program, &validated, options);
        let program = plain.as_ref().unwrap_or(program);
        if plain.is_some() {
            validated = check::validate_for(program, Target::Wasm, options.workers)?;
        }
        let threads = options.threads || validated.uses.spawn || validated.uses.sync;
        let changed = if threads { par::worth_it(program) } else { par::in_order(program) };
        let program = changed.as_ref().unwrap_or(program);
        if changed.is_some() {
            validated = check::validate_for(program, Target::Wasm, options.workers)?;
        }
        let in_halves = wide::in_halves(program);
        let program = in_halves.as_ref().unwrap_or(program);
        if in_halves.is_some() {
            validated = check::validate_for(program, Target::Wasm, options.workers)?;
        }
        let threads = validated.uses.threads() || validated.uses.sync;
        if threads {
            check::names_for_threads(program)?;
        }
        validated.uses.turns = options.stoppable || threads;
        if options.optimize {
            match optimizing_wasm(program, &validated, options, plain_wasm) {
                // As on x86-64: the plain emitter's bounds were checked by `validate`.
                Err(e) if e.kind == ErrorKind::Limit => {}
                other => return other,
            }
        }
        without_vectors(program, &validated, Target::Wasm, plain_wasm)
    })
}

/// The plain emitter, which knows nothing of sums that stop the program: it gets the tests as other operations.
/// The module keeps what `validated` says of its interface, as whether the host can end it.
fn plain_wasm(program: &Program, validated: &check::Validated) -> Result<Vec<u8>, BackendError> {
    match overflow::by_tests(program) {
        Some(p) => {
            let mut v = check::validate_for(&p, Target::Wasm, Workers::default())?;
            v.uses = v.uses.union(validated.uses);
            wasm::emit(&p, &v)
        }
        None => wasm::emit(program, validated),
    }
}

/// What the optimising emitter makes of `program`, with `instead` in its place if the optimised
/// IR is over one of its limits.
fn optimizing_wasm(
    program: &Program,
    validated: &check::Validated,
    options: &Options,
    instead: impl FnOnce(&Program, &check::Validated) -> Result<Vec<u8>, BackendError>,
) -> Result<Vec<u8>, BackendError> {
    let Some((optimized, mut v, _)) = optimized(program, validated, Target::Wasm, options.small, options.workers)? else {
        return wasmopt::emit(program, validated, options);
    };
    // The module keeps the interface of the program as written: the builtin imports and the
    // memory export do not depend on what the optimiser removed.
    v.uses = v.uses.union(validated.uses);
    match wasmopt::emit(&optimized, &v, options) {
        Err(e) if e.kind == ErrorKind::Limit => without_vectors(&optimized, &v, Target::Wasm, instead).map_err(|_| e),
        other => other,
    }
}

/// `emit_wasm`, but an error ([`ErrorKind::Limit`]) where it would fall back on the plain
/// emitter. For tests: a program that is not optimised is slow, not wrong.
#[doc(hidden)]
pub fn optimized_wasm(program: &Program, bounds_checks: bool) -> Result<Vec<u8>, BackendError> {
    optimized_wasm_with(program, &Options { bounds_checks, ..Options::default() })
}

/// The same with other options.
#[doc(hidden)]
pub fn optimized_wasm_with(program: &Program, options: &Options) -> Result<Vec<u8>, BackendError> {
    on_big_stack(|| {
        let in_halves = wide::in_halves(program);
        let program = in_halves.as_ref().unwrap_or(program);
        let mut validated = check::validate_for(program, Target::Wasm, options.workers)?;
        validated.uses.turns = options.stoppable;
        optimizing_wasm(program, &validated, options, |_, _| Err(BackendError::limit("no other emitter")))
    })
}

/// An executable for this machine and system, a file that needs no other tool to be made or
/// run; see [`emit_elf_x86_64`], and `a64opt.rs` for ARM64. Its exit status is `main`'s result
/// (or the code given to `Abort`). Every host can make them for every target.
///
/// # Panics
///
/// If `target` is [`Target::Wasm`].
pub fn emit_native(program: &Program, options: &Options, target: Target) -> Result<Vec<u8>, BackendError> {
    emit_native_and_stack(program, options, target).map(|(bytes, _)| bytes)
}

/// Makes `file`, an executable that was emitted for `target`, whole again after its data was written over. `None`: it is none.
pub fn data_changed(file: &mut [u8], target: Target) -> Option<()> {
    match target {
        Target::Arm64Macos | Target::X86_64Macos => macho::sign_again(file),
        _ => Some(()),
    }
}

/// [`emit_native`], and how much stack the program needs.
pub fn emit_native_and_stack(program: &Program, options: &Options, target: Target) -> Result<(Vec<u8>, StackUse), BackendError> {
    match target {
        Target::Wasm => panic!("a module is no executable"),
        Target::X86_64Linux => emit_x86_64(program, options, target),
        Target::Arm64Linux => emit_arm64(program, options, a64rt::Os::Linux, a64::Reach::FULL),
        Target::Arm64Macos => emit_arm64(program, options, a64rt::Os::Mac, a64::Reach::FULL),
        Target::Arm64Windows => emit_arm64(program, options, a64rt::Os::Windows, a64::Reach::FULL),
        Target::X86_64Macos | Target::X86_64Windows | Target::X86_64FreeBsd => emit_x86_64(program, options, target),
    }
}

/// [`emit_native`] for ARM64, with branches and addresses that reach as far as `reach` says.
fn emit_arm64(program: &Program, options: &Options, os: a64rt::Os, reach: a64::Reach) -> Result<Native, BackendError> {
    options.nothing_compared();
    let target = match os {
        a64rt::Os::Linux => Target::Arm64Linux,
        a64rt::Os::Mac => Target::Arm64Macos,
        a64rt::Os::Windows => Target::Arm64Windows,
    };
    let way = a64opt::Way {
        os,
        reach,
        most_memory: options.most_memory,
        deletes_itself: options.deletes_itself,
        library: options.library.is_some(),
        validate: options.validate,
        counts: options.counts,
        workers: options.workers,
        memory: None,
        shuffle: keeps_vectors(options),
    };
    let arm = |origin: Vec<u32>, emit: &dyn Fn(&Nested) -> Result<Native, BackendError>| match os {
        a64rt::Os::Linux => nested(origin, options).emit(emit),
        // The file says how much `main` needs.
        a64rt::Os::Mac | a64rt::Os::Windows => emit(&nested(origin, options)),
    };
    on_big_stack(|| {
        // A library has no threads.
        let in_order = if options.library.is_some() { par::in_order(program) } else { None };
        let program = in_order.as_ref().unwrap_or(program);
        let mut validated = check::validate_for(program, target, options.workers)?;
        let plain = vectors_go_first(program, &validated, options);
        let program = plain.as_ref().unwrap_or(program);
        if plain.is_some() {
            validated = check::validate_for(program, target, options.workers)?;
        }
        let worth_it = par::worth_it(program);
        let program = worth_it.as_ref().unwrap_or(program);
        if worth_it.is_some() {
            validated = check::validate_for(program, target, options.workers)?;
        }
        foreign::library(program, &validated.uses, target, options)?;
        if options.optimize {
            let result = match optimized(program, &validated, target, false, options.workers)? {
                Some((optimized, v, origin)) => arm(origin, &|n| a64opt::emit(&optimized, &v, options, way, n)),
                None => arm(as_given(program), &|n| a64opt::emit(program, &validated, options, way, n)),
            };
            match result {
                // Over a limit of the optimising passes. Without them there is none.
                Err(e) if e.kind == ErrorKind::Limit => {}
                other => return other,
            }
        }
        let library = options.library.as_ref();
        without_vectors(program, &validated, target, |p, v| arm(as_given(p), &|n| a64opt::emit_plain(p, v, way, library, n)))
    })
}

/// [`emit_native`] for ARM64 where no short form of a branch or an address reaches further than
/// a few instructions, so that small programs have the forms that otherwise only programs over the
/// real limits need. For tests.
#[doc(hidden)]
pub fn emit_arm64_with_long_branches(program: &Program, options: &Options, target: Target) -> Result<Vec<u8>, BackendError> {
    let os = match target {
        Target::Arm64Macos => a64rt::Os::Mac,
        Target::Arm64Windows => a64rt::Os::Windows,
        _ => a64rt::Os::Linux,
    };
    emit_arm64(program, options, os, a64::Reach::NEAR).map(|(bytes, _)| bytes)
}

/// A static x86-64 Linux ELF executable whose exit status is `main`'s result (or the
/// code given to `Abort`). Rejects programs with imports ([`ErrorKind::Unsupported`]).
pub fn emit_elf_x86_64(program: &Program, options: &Options) -> Result<Vec<u8>, BackendError> {
    emit_x86_64(program, options, Target::X86_64Linux).map(|(bytes, _)| bytes)
}

/// [`emit_native_and_stack`] for x86-64.
fn emit_x86_64(program: &Program, options: &Options, target: Target) -> Result<Native, BackendError> {
    options.nothing_compared();
    let system = match target {
        Target::X86_64Macos => x86::System::Mac(x86mac::Settings::new(options)),
        Target::X86_64Windows => x86::System::Windows(x86win::Settings::new(options)),
        Target::X86_64FreeBsd => x86::System::FreeBsd(x86bsd::Settings::new(options)),
        _ => x86::System::Linux,
    };
    let intel = |origin: Vec<u32>, emit: &dyn Fn(&Nested) -> Result<Native, BackendError>| match system {
        x86::System::Linux | x86::System::FreeBsd(_) => nested(origin, options).emit(emit),
        // The file says how much `main` needs.
        _ => emit(&nested(origin, options)),
    };
    on_big_stack(|| {
        // A library has no threads.
        let in_order = if options.library.is_some() { par::in_order(program) } else { None };
        let program = in_order.as_ref().unwrap_or(program);
        let mut validated = check::validate_for(program, target, options.workers)?;
        let plain = vectors_go_first(program, &validated, options);
        let program = plain.as_ref().unwrap_or(program);
        if plain.is_some() {
            validated = check::validate_for(program, target, options.workers)?;
        }
        let worth_it = par::worth_it(program);
        let program = worth_it.as_ref().unwrap_or(program);
        if worth_it.is_some() {
            validated = check::validate_for(program, target, options.workers)?;
        }
        let divides = wide::by_instruction(program);
        let program = divides.as_ref().unwrap_or(program);
        if divides.is_some() {
            validated = check::validate_for(program, target, options.workers)?;
        }
        foreign::library(program, &validated.uses, target, options)?;
        if options.optimize {
            let result = match optimized(program, &validated, target, false, options.workers)? {
                Some((optimized, v, origin)) => intel(origin, &|n| x86opt::emit(&optimized, &v, options, system, n)),
                None => intel(as_given(program), &|n| x86opt::emit(program, &validated, options, system, n)),
            };
            match result {
                // Over one of the optimising emitter's own limits: the plain emitter's
                // bounds were checked by `validate`, so it succeeds.
                Err(e) if e.kind == ErrorKind::Limit => {}
                other => return other,
            }
        }
        let library = options.library.as_ref();
        without_vectors(program, &validated, target, |p, v| intel(as_given(p), &|n| x86::emit(p, v, system, library, n)))
    })
}

/// `options.nested` for a program whose functions had the numbers `origin` when they were given.
fn nested(origin: Vec<u32>, options: &Options) -> Nested<'_> {
    Nested { origin, by: &options.nested, main: 0 }
}

/// For a program whose functions are the ones that were given. Those that the backend added behind them have no number in `Options::nested`.
fn as_given(program: &Program) -> Vec<u32> {
    (0..program.funcs.len() as u32).collect()
}

/// Whether an operation on vectors that is written in the program becomes instructions on vectors, and no loop.
fn keeps_vectors(options: &Options) -> bool {
    options.optimize && !options.bounds_checks && matches!(options.vectors, Vectors::Base | Vectors::Auto | Vectors::Avx2)
}

/// `program` without the operations on vectors that are written in it, where its code must not have any: when it is
/// not optimised, without vectors, and with a check of every access. `None`: it stays as it is.
fn vectors_go_first(program: &Program, validated: &check::Validated, options: &Options) -> Option<Program> {
    if validated.uses.simd && !keeps_vectors(options) {
        simd::scalar::scalar(program)
    } else {
        None
    }
}

/// What `emit`, which knows no vectors, makes of `program`.
fn without_vectors<T>(
    program: &Program,
    validated: &check::Validated,
    target: Target,
    emit: impl FnOnce(&Program, &check::Validated) -> Result<T, BackendError>,
) -> Result<T, BackendError> {
    match if validated.uses.simd { simd::scalar::scalar(program) } else { None } {
        Some(plain) => {
            let mut v = check::validate_for(&plain, target, Workers::default())?;
            v.uses.turns = validated.uses.turns;
            emit(&plain, &v)
        }
        None => emit(program, validated),
    }
}

/// The optimised program and its validation, or `None` when the optimiser leaves the
/// program alone (too large) or its result is over a limit (inlining can grow frames and
/// code); the caller then uses `program` itself. An invalid result is an optimiser bug and
/// always an internal error: an optimiser that produced one invalid program cannot be
/// trusted on the next, so it is never hidden behind the unoptimised path.
/// The numbers are those that its functions had in `program`.
fn optimized(
    program: &Program,
    validated: &check::Validated,
    target: Target,
    small: bool,
    workers: Workers,
) -> Result<Option<(Program, check::Validated, Vec<u32>)>, BackendError> {
    let small = match target {
        Target::Wasm if small => opt::INLINE_SMALLEST,
        Target::Wasm => opt::INLINE_SMALL_WASM,
        _ => opt::INLINE_SMALL,
    };
    let Some((optimized, origin)) = opt::optimize(program, &validated.layout, small, workers)? else { return Ok(None) };
    match check::validate_for(&optimized, target, workers) {
        Ok(v) => Ok(Some((optimized, v, origin))),
        Err(e) if e.kind == ErrorKind::Limit => Ok(None),
        Err(e) => Err(BackendError::new(format!("internal error: the optimiser produced an invalid program: {}", e))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_ir::{Expr, Func, FuncId, LocalId, PrimOp, Ty};

    /// `n` additions of the size of the memory to itself, in a tree of little depth.
    fn sum(n: usize) -> Program {
        fn tree(n: usize) -> Expr {
            match n {
                0 => Expr::Local(LocalId(0)),
                _ => Expr::Prim { op: PrimOp::Add, args: vec![tree((n - 1) / 2), tree(n - 1 - (n - 1) / 2)] },
            }
        }
        let size = Expr::Prim { op: PrimOp::MemSize, args: vec![] };
        let body = Expr::Let { local: LocalId(0), val: Box::new(size), body: Box::new(tree(n)) };
        let main = Func { name: "main".into(), params: 0, locals: vec![Ty::I64], ret: Ty::I64, body };
        Program { types: vec![], funcs: vec![main], main: FuncId(0), imports: vec![], exports: vec![], data: vec![] }
    }

    #[test]
    fn a_function_too_large_for_the_optimising_emitters_is_made_by_the_plain_ones() {
        let options = Options::default();
        let small = sum(mir::MAX_INSTS / 2);
        assert!(optimized_wasm(&small, false).unwrap() == emit_wasm(&small, &options).unwrap());
        // Over the limits of `opt.rs`, too, so the program is the one that was given.
        let large = sum(50_000);
        let e = optimized_wasm(&large, false).unwrap_err();
        assert_eq!((e.kind, e.message.contains("function too large")), (ErrorKind::Limit, true), "{}", e.message);
        let plain = Options { optimize: false, ..options.clone() };
        assert!(emit_wasm(&large, &options).unwrap() == emit_wasm(&large, &plain).unwrap());
        assert!(emit_elf_x86_64(&large, &options).unwrap() == emit_elf_x86_64(&large, &plain).unwrap());
        // `vow build --counts` says whether the machine code was compared, and the plain emitter's is not.
        static COUNTS: Counts = Counts::new(Compared::NOTHING);
        let counting = Options { counts: Some(&COUNTS), ..options.clone() };
        let compared = || COUNTS.lock().unwrap().functions;
        emit_elf_x86_64(&large, &counting).unwrap();
        assert_eq!(compared(), 0);
        // Nor does a program that is not compared leave the numbers of the one before it.
        let unchecked = Options { validate: false, ..counting.clone() };
        let emit = |options: &Options, target| emit_native(&small, options, target).unwrap();
        let not_compared: [&dyn Fn() -> Vec<u8>; 4] = [
            &|| emit_elf_x86_64(&large, &counting).unwrap(),
            &|| emit_wasm(&small, &counting).unwrap(),
            &|| emit(&unchecked, Target::X86_64Linux),
            &|| emit(&unchecked, Target::Arm64Linux),
        ];
        for other in not_compared {
            emit(&counting, Target::X86_64Linux);
            assert_eq!(compared(), 1);
            other();
            assert_eq!(compared(), 0);
        }
    }
}
