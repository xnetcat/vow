//! Windows on ARM64.
//!
//! The code that `a64opt.rs` makes for a program is the same as on Linux and macOS, and so is most of the runtime (`a64rt.rs`,
//! `a64par.rs`). `system.rt` is the same text as for x86-64, in a translation of its own (`arm64/lang.rs`). Its
//! functions take their operands in `x0`-`x7`, where the runtime has those of a system call, so the runtime calls
//! them directly ([`call`]). An error is minus the number that Linux has for it.
//!
//! `x28` holds the address of the memory and `x29` that of the thread's block, as on the other systems; `x18` belongs to Windows and is in
//! no instruction of a program, but for the one that reads the end of the stack in a library (`stack_end` in `arm64/lang.rs`). Nothing has
//! a fixed address, and no code needs one: it is reached from the program counter.
//!
//! The end of the stack is a page of 4 KiB that nobody may touch, which moves down when it is touched. So a frame of more than half a
//! page touches the stack in steps (`Gen::make_room` in `a64opt.rs`), and so do the functions of `system.rt`.

use super::lang::{Has, Module};
use super::{first_stack, library, pe, text, BESIDE, OWN, PROBE, SYSTEM};
use crate::a64::{addsub_imm, blr, load, mov, pair, store, Asm, Label, Mem, Step, LR, SP, X16, ZR};
use crate::a64low::MEMORY;
use crate::a64opt::{COMMITTED, RESERVED};
use crate::a64par::{self, BLOCK, TASK};
use crate::a64rt::{Runtime, POINTERS};
use crate::cabi::Imports;
use crate::check::Uses;
use crate::library::{Kind, Library};
use crate::stack::{self, StackUse};
use crate::BackendError;
use std::collections::{BTreeMap, BTreeSet};
use vow_ir::Row;

mod foreign;
mod lang;
#[cfg(test)]
pub(super) mod machine;
pub(crate) mod unwind;

pub(crate) use foreign::{
    bind, close_for_c, end_of_library_start, function_of_c, functions_of_c, of_the_thread, open_for_c, start_library, OfC,
};
use unwind::{Pieces, Unwind};

/// `Asm::data` has for the pointer to what checks pointers the last place of those for imported functions.
const CHECK: u64 = POINTERS - 8;

/// And from here on for the pointers to the functions of C: behind every state, and near enough for an `adrp`.
const TABLE: u64 = 1 << 30;

/// What a program for Windows has besides.
pub(crate) struct Windows {
    /// `system.rt`; taken out while it is translated.
    module: Option<Module>,
    /// Its functions and [`OWN`], and the label of the first; the others follow.
    names: Vec<String>,
    first: Label,
    asked: BTreeSet<usize>,
    /// Those that Windows calls through a pointer.
    called: BTreeSet<usize>,
    pub(crate) unwind: Vec<Unwind>,
    /// Those that the runtime calls.
    bridged: BTreeSet<String>,
    /// The bytes that each function of `system.rt` takes on the stack, and which others it calls.
    frames: super::lang::Frames,
    /// The bytes of its state.
    pub(crate) state: u64,
    /// The most bytes that the memory may have.
    most: i64,
    /// A `ret`, for the time before Windows has something to check a pointer with.
    unchecked: Label,
}

impl Windows {
    pub(crate) fn new(asm: &mut Asm, uses: &Uses, most_memory: Option<u64>, library: bool) -> Windows {
        let module = Module::read(text(), Has { arm64: true, ..Has::of(uses, library) });
        let names: Vec<String> = module.names().into_iter().chain(OWN.map(String::from)).collect();
        let (first, unchecked, state) = (asm.labels(names.len()), asm.label(), module.state_size);
        let most = if uses.memory { most_memory.unwrap_or(crate::x86::RESERVE).min(crate::x86::RESERVE) as i64 & !0xFFFF } else { 0 };
        let (asked, called, bridged) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
        let (module, unwind, frames) = (Some(module), Vec::new(), BTreeMap::new());
        Windows { module, names, first, asked, called, unwind, bridged, frames, state, most, unchecked }
    }

    fn number(&self, name: &str) -> usize {
        self.names.iter().position(|n| n == name).unwrap_or_else(|| panic!("system.rt has no function {name}"))
    }
}

pub(crate) fn no_functions() -> Imports {
    Imports { libraries: Vec::new(), functions: Vec::new() }
}

fn used(rt: &mut Runtime) -> &mut Windows {
    rt.windows.as_mut().expect("a program for Windows")
}

/// The function `name` of `system.rt` or of [`OWN`].
fn routine(rt: &mut Runtime, name: &str) -> Label {
    let w = used(rt);
    let k = w.number(name);
    w.asked.insert(k);
    w.first.after(k)
}

/// The same for one whose address Windows gets.
fn called_by_windows(rt: &mut Runtime, name: &str) -> Label {
    let l = routine(rt, name);
    let w = used(rt);
    let k = w.number(name);
    w.called.insert(k);
    l
}

/// The same for the runtime, which calls it with the operands in `x0`-`x7`.
pub(crate) fn bridged(rt: &mut Runtime, name: &str) -> Label {
    used(rt).bridged.insert(name.into());
    routine(rt, name)
}

/// Calls a function of `system.rt`. It destroys what a call may.
pub(crate) fn call(rt: &mut Runtime, asm: &mut Asm, name: &str) {
    let l = bridged(rt, name);
    asm.call(l);
}

/// The same where no function of the program is running, so that [`needs`] does not count it.
fn call_outside(rt: &mut Runtime, asm: &mut Asm, name: &str) {
    let l = routine(rt, name);
    asm.call(l);
}

/// Calls a function of Windows.
fn call_windows(rt: &mut Runtime, asm: &mut Asm, library: &str, name: &str) {
    rt.pointer(asm, X16, Some(library), name);
    asm.put(blr(X16));
}

/// Has Windows end the program if the address in `x15` is not one of a function that may be called. Keeps that and `x0`-`x8`.
fn check_target(rt: &Runtime, asm: &mut Asm) {
    let _ = rt;
    asm.data(X16, CHECK);
    asm.put(load(Mem::X, X16, X16, 0));
    asm.put(blr(X16));
}

/// `r` = one of the numbers that `system.rt` keeps for the code here.
fn load_state(rt: &Runtime, asm: &mut Asm, r: u8, name: &str) {
    let at = rt.windows.as_ref().and_then(|w| w.module.as_ref()).expect("not translated yet").state(name);
    rt.state(asm, r, rt.system_state() + at);
    asm.put(load(Mem::X, r, r, 0));
}

// ---------------------------------------------------------------------------------------
// The start

/// `stp x29, lr, [sp, -16]!`: the code from here on is a function, until [`close`].
fn open(asm: &mut Asm) -> Pieces {
    let mut pieces = Pieces::new(vec![unwind::frame_record(16, true)], false);
    pieces.begin(asm, true);
    asm.put(pair(false, BLOCK, LR, SP, -16, Step::Before));
    pieces
}

fn close(rt: &mut Runtime, asm: &mut Asm, pieces: Pieces) {
    used(rt).unwind.extend(pieces.done(asm));
}

/// The entry point up to where the memory is there, with `initial` bytes that can be used.
pub(crate) fn start(rt: &mut Runtime, asm: &mut Asm, initial: i64) -> Pieces {
    let pieces = open(asm);
    let (most, least) = (used(rt).most, if rt.uses.memory { initial } else { 0 });
    asm.mov_imm(0, most);
    asm.mov_imm(1, least);
    call_outside(rt, asm, "start");
    asm.put(mov(MEMORY, 0));
    asm.put(mov(BLOCK, ZR));
    memory_setup(rt, asm, initial);
    pieces
}

/// Behind the code that calls `main`.
pub(crate) fn end_of_start(rt: &mut Runtime, asm: &mut Asm, pieces: Pieces) {
    close(rt, asm, pieces);
}

/// The memory is there. This fills in what the code has about it.
fn memory_setup(rt: &mut Runtime, asm: &mut Asm, initial: i64) {
    if !rt.uses.memory {
        return;
    }
    load_state(rt, asm, 9, "room");
    asm.put(store(Mem::X, 9, MEMORY, RESERVED));
    asm.mov_imm(9, initial);
    asm.put(store(Mem::X, 9, MEMORY, COMMITTED));
    rt.set_size(asm, 9);
}

/// `x11` = what the processor has, as `AT_HWCAP` says it on Linux.
pub(crate) fn features(rt: &mut Runtime, asm: &mut Asm) {
    call_outside(rt, asm, "features");
    asm.put(mov(11, 0));
}

/// Fails here, before a lock is taken, if the stack is nearly full. Destroys `x16`.
pub(crate) fn probe(asm: &mut Asm) {
    for k in 0..PROBE / 4096 {
        asm.put(addsub_imm(true, false, X16, if k == 0 { SP } else { X16 }, 4096));
        asm.put(load(Mem::X, ZR, X16, 0));
    }
}

/// One operation of the table, its operands checked and turned into pointers.
pub(crate) fn operation(rt: &mut Runtime, asm: &mut Asm, row: &Row) {
    call(rt, asm, &format!("sys_{:?}", row.op).to_lowercase());
}

// ---------------------------------------------------------------------------------------
// Threads

/// `launch` of `a64par.rs`: starts a thread on the block at `x0` for the record at `x1`, or for the pool. `x0` is 0 if that worked.
pub(crate) fn launch_thread(rt: &mut Runtime, asm: &mut Asm) {
    asm.put(pair(false, 1, MEMORY, 0, TASK, Step::None));
    asm.address(1, rt.thread_stack);
    asm.put(load(Mem::X, 1, 1, 0));
    asm.mov_imm(2, BESIDE as i64);
    call(rt, asm, "launch");
}

/// `child(block)`: what a new thread does first. `x28` and `x29` are its own then. It ends with [`exit_thread`].
pub(crate) fn child(rt: &mut Runtime, asm: &mut Asm) -> Pieces {
    let l = routine(rt, "child");
    align(asm);
    asm.bind(l);
    let pieces = open(asm);
    asm.put(mov(BLOCK, 0));
    call_outside(rt, asm, "begin_thread");
    pieces
}

pub(crate) fn exit_thread(rt: &mut Runtime, asm: &mut Asm) {
    asm.mov_imm(0, 0);
    call_windows(rt, asm, "kernel32.dll", "ExitThread");
}

/// `flush_held()`: writes out what the program printed, and has every other thread that wants to print or to end the
/// program wait for ever. Any thread may call it, and nothing of the program is in a register then.
fn flush_held(rt: &mut Runtime, asm: &mut Asm) {
    let mut pieces = open(asm);
    if rt.has_threads() {
        // Also when there is nothing to write: a second thread waits here.
        a64par::last_output(rt, asm);
    }
    if rt.uses.prints() {
        asm.call(rt.labels.raw_flush);
    }
    asm.put(pair(true, BLOCK, LR, SP, 16, Step::After));
    asm.put(crate::a64::RET);
    pieces.end(asm, Some(vec![unwind::frame_record(16, true)]));
    close(rt, asm, pieces);
}

// ---------------------------------------------------------------------------------------
// The end

/// Windows marks the functions that may be called through a pointer in steps of 16 bytes.
fn align(asm: &mut Asm) {
    asm.align(16);
}

/// Everything that the code so far asks for.
pub(crate) fn routines(rt: &mut Runtime, asm: &mut Asm) {
    let mut done = BTreeSet::new();
    loop {
        let w = used(rt);
        let Some(k) = w.asked.difference(&done).next().copied() else { break };
        done.insert(k);
        let (l, name) = (w.first.after(k), w.names[k].clone());
        if name == library::SET_UP || name == "child" {
            // `a64rt.rs` and `a64par.rs` have written it.
            continue;
        }
        align(asm);
        asm.bind(l);
        if name == "flush_held" {
            flush_held(rt, asm);
        } else {
            let module = used(rt).module.take().expect("one at a time");
            lang::translate(rt, asm, &module, &name);
            used(rt).module = Some(module);
        }
    }
    align(asm);
    let l = used(rt).unchecked;
    asm.bind(l);
    asm.put(crate::a64::RET);
}

/// What the runtime takes below a function of the program that calls it, once [`routines`] has made it: `needs` of `x86win.rs`.
pub(crate) fn needs(rt: &Runtime) -> u64 {
    let w = rt.windows.as_ref().expect("a program for Windows");
    let mut known = BTreeMap::new();
    let own = w.bridged.iter().map(|name| super::lang::deepest(&w.frames, name, &mut known)).max().unwrap_or(0);
    stack::PUSHED + (own + SYSTEM).max(PROBE as u64)
}

/// The executable, as `finish` in `x86win.rs`. `state`: the bytes that the runtime has for itself, those of `system.rt` among them.
/// Or the `library`.
pub(crate) fn finish(
    mut rt: Runtime,
    asm: Asm,
    most: u64,
    need: &StackUse,
    mut state: u64,
    library: Option<&Library>,
) -> Result<Vec<u8>, BackendError> {
    let w = rt.windows.take().expect("a program for Windows");
    let of_c = std::mem::take(&mut rt.foreign.of_c);
    let functions = of_c.functions.unwrap_or_else(no_functions);
    let exports = rt.foreign.functions;
    let called: Vec<Label> = w.called.iter().map(|k| w.first.after(*k)).chain(of_c.entries).collect();
    let loaded = library.map(|_| w.first.after(w.number("loaded")));
    let guard = w.names.iter().position(|n| n == "uncaught").filter(|k| w.called.contains(k)).map(|k| w.first.after(k));
    let mut labels = vec![w.unchecked];
    labels.extend(&called);
    labels.extend(guard);
    labels.extend(&exports);
    labels.extend(loaded);
    labels.extend(w.unwind.iter().flat_map(Unwind::labels));
    let made = asm.finish_with(pe::BASE + u64::from(pe::TEXT), most, |_| pe::BASE, &labels)?;
    let mut places = made.labels.into_iter();
    let mut next = || places.next().expect("one for each label");
    let unchecked = next();
    let targets: Vec<u64> = called.iter().map(|_| next()).chain([0]).collect();
    let guard = guard.map(|_| next());
    let exports: Vec<u64> = exports.iter().map(|_| next()).collect();
    let loaded = loaded.map(|_| next());
    // In an object file the linker knows where the code will be.
    let text = if library.is_some_and(|l| l.kind != Kind::Shared) { 0 } else { pe::TEXT };
    let handler = guard.map(|g| text + g as u32);
    let unwind = w.unwind.iter().flat_map(|u| u.entries([next(), next(), next()], handler)).collect();
    let refs = made.refs.iter().map(|(at, to)| {
        let to = match *to {
            CHECK => pe::CHECK,
            // The pointers to the functions of C are behind the state, or the linker has a table of them.
            to if to >= TABLE && library.is_none() => to - TABLE + pe::STATE + state,
            to if to >= TABLE => to - TABLE + super::foreign::TABLE,
            to if to >= POINTERS => to - POINTERS + pe::STATE,
            to => to,
        };
        (*at as usize, to)
    });
    let refs = refs.collect();
    if library.is_none() {
        state += 8 * functions.functions.len() as u64;
    }
    let program = pe::Program {
        code: made.code,
        refs,
        imports: rt.imports,
        targets,
        unchecked,
        unwind: pe::Unwinding::Arm64(unwind),
        guard,
        state,
        stack: first_stack(need.for_main()),
        library: None,
        anywhere: false,
    };
    match (library, loaded) {
        (Some(library), Some(loaded)) => super::library::finish(program, functions, exports, loaded, library),
        _ => pe::file_of(&program),
    }
}
