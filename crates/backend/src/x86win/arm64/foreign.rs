//! What `a64c.rs` needs for calls between a program and C on Windows on ARM64: the table of pointers to functions of C, frames with
//! unwind data, and a library that starts and stops. `x86win/foreign.rs` and `x86win/library.rs` have the same for x86-64, and say why.

use super::super::foreign::{is_made, list_of, name_of_c, From, FORMATS};
use super::super::library;
use super::unwind::{self, Pieces};
use super::TABLE;
use super::{align, call_outside, call_windows, called_by_windows, close, load_state, memory_setup, open, routine, used};
use crate::a64::{self, addsub_imm, cmp_imm, load, mov, pair, store, Asm, Cc, Label, Mem, Step, LR, SP, V0, X16, ZR};
use crate::a64low::MEMORY;
use crate::a64par::BLOCK;
use crate::a64rt::Runtime;
use crate::cabi::Imports;
use crate::library::STEP;

/// The functions of C in a program for Windows.
#[derive(Default)]
pub(crate) struct OfC {
    /// Those in the table, in its order. The first library is the one of C.
    pub(super) functions: Option<Imports>,
    /// Those that the C library does not have.
    made: Vec<(String, Label)>,
    /// The code that C calls.
    pub(crate) entries: Vec<Label>,
    /// The program is a library in a file of its own.
    pub(crate) shared: bool,
}

/// `x16` = the function `name` of `library`, or of the C library.
pub(crate) fn function_of_c(rt: &mut Runtime, asm: &mut Asm, library: Option<&str>, name: &str) {
    let f = &mut rt.foreign.of_c;
    let imports = f.functions.get_or_insert_with(|| crate::foreign::imports(crate::Target::Arm64Windows));
    let of_c = library.is_none_or(|l| l == imports.libraries[0]);
    if of_c && is_made(name) {
        let l = f.made.iter().find(|(n, _)| n == name).map(|(_, l)| *l).unwrap_or_else(|| {
            let l = asm.label();
            f.made.push((name.into(), l));
            l
        });
        return asm.address(X16, l);
    }
    let library = library.map_or_else(|| imports.libraries[0].clone(), String::from);
    let k = imports.pointer(&library, if of_c { name_of_c(name) } else { name });
    asm.data(X16, TABLE + 8 * k as u64);
    asm.put(load(Mem::X, X16, X16, 0));
}

/// One of the functions of Windows that keep a value for each thread.
pub(crate) fn of_the_thread(rt: &mut Runtime, asm: &mut Asm, name: &str) {
    call_windows(rt, asm, "kernel32.dll", name);
}

/// Fills the table. The list is written by [`functions_of_c`], which knows all of it.
pub(crate) fn bind(rt: &mut Runtime, asm: &mut Asm) {
    asm.address(0, rt.foreign.list);
    asm.data(1, TABLE);
    call_outside(rt, asm, "bind_libraries");
}

/// The functions that the C library does not have, and the list for `bind_libraries`.
pub(crate) fn functions_of_c(rt: &mut Runtime, asm: &mut Asm) {
    let mut done = 0;
    while let Some((name, l)) = rt.foreign.of_c.made.get(done).cloned() {
        done += 1;
        by_format(rt, asm, &name, l);
    }
    asm.bind(rt.foreign.list);
    if !rt.is_library() {
        let bytes = rt.foreign.of_c.functions.as_ref().map_or_else(|| vec![0], list_of);
        asm.bytes(&bytes);
    }
}

/// What the instructions of [`open_for_c`] do, and the same undone.
fn steps(frame: i64, entry: bool) -> [Vec<unwind::Code>; 2] {
    let mut saves = vec![unwind::frame_record(16, true)];
    if entry {
        saves.push(unwind::saved(27, true, 16, true));
    }
    let below = frame - 16 * saves.len() as i64;
    let touched = vec![unwind::NOTHING.to_vec(); 2 * (below / STEP) as usize];
    let undone = unwind::raised(below as u64).into_iter().chain(saves.iter().rev().cloned()).collect();
    [[saves, touched, unwind::lowered(below as u64)].concat(), undone]
}

/// A frame of so many bytes, with `x29` and the return address at its end, and for an `entry` `x27` and `x28` in front of them. An exception
/// of C that gets here ends the program.
pub(crate) fn open_for_c(rt: &mut Runtime, asm: &mut Asm, frame: i64, entry: bool) -> Pieces {
    called_by_windows(rt, "uncaught");
    let mut pieces = Pieces::new(steps(frame, entry)[0].clone(), true);
    pieces.begin(asm, true);
    asm.put(pair(false, BLOCK, LR, SP, -16, Step::Before));
    if entry {
        asm.put(pair(false, 27, MEMORY, SP, -16, Step::Before));
    }
    let below = frame - if entry { 32 } else { 16 };
    for k in 0..below / STEP {
        asm.put(addsub_imm(true, false, X16, if k == 0 { SP } else { X16 }, STEP as u64));
        asm.put(load(Mem::X, ZR, X16, 0));
    }
    asm.add_imm(SP, SP, -below);
    pieces
}

/// Undoes it, and returns. Destroys `x16`.
pub(crate) fn close_for_c(rt: &mut Runtime, asm: &mut Asm, frame: i64, entry: bool, mut pieces: Pieces) {
    asm.add_imm(SP, SP, frame - if entry { 32 } else { 16 });
    if entry {
        asm.put(pair(true, 27, MEMORY, SP, 16, Step::After));
    }
    asm.put(pair(true, BLOCK, LR, SP, 16, Step::After));
    asm.put(a64::RET);
    pieces.end(asm, Some(steps(frame, entry)[1].clone()));
    close(rt, asm, pieces);
}

/// `ldp x29, lr, [sp], 16; ret`, the end of what [`open`] began.
fn finish(rt: &mut Runtime, asm: &mut Asm, mut pieces: Pieces) {
    asm.put(pair(true, BLOCK, LR, SP, 16, Step::After));
    asm.put(a64::RET);
    pieces.end(asm, Some(vec![unwind::frame_record(16, true)]));
    close(rt, asm, pieces);
}

/// One of [`FORMATS`]: a function with `...` whose arguments are in memory, which is what a `va_list` is on Windows.
fn by_format(rt: &mut Runtime, asm: &mut Asm, name: &str, l: Label) {
    let (_, common, options, from) = FORMATS.into_iter().find(|f| f.0 == name).expect("one of these");
    align(asm);
    asm.bind(l);
    // x29 and the return address, and eight registers right below what the caller has on the stack.
    let mut pieces = Pieces::new(vec![unwind::frame_record(80, true)], false);
    pieces.begin(asm, true);
    asm.put(pair(false, BLOCK, LR, SP, -80, Step::Before));
    (0..4).for_each(|k| asm.put(pair(false, 2 * k, 2 * k + 1, SP, 16 + 16 * i64::from(k), Step::None)));
    let argument = |asm: &mut Asm, r: u8, k: i64| asm.put(load(Mem::X, r, SP, 16 + 8 * k));
    // (options, file, format, 0, arguments), or (options, text, its size, format, 0, arguments)
    let format = match from {
        From::Standard(k) => {
            asm.mov_imm(0, k);
            rt.libc(asm, "__acrt_iob_func");
            asm.put(mov(1, 0));
            0
        }
        From::File => {
            argument(asm, 1, 0);
            1
        }
        From::Text => {
            argument(asm, 1, 0);
            asm.mov_imm(2, -1);
            1
        }
        From::SizedText => {
            argument(asm, 1, 0);
            argument(asm, 2, 1);
            2
        }
    };
    let to = if matches!(from, From::Standard(_) | From::File) { 2 } else { 3 };
    argument(asm, to, format);
    asm.mov_imm(to + 1, 0);
    asm.add_imm(to + 2, SP, 16 + 8 * (format + 1));
    asm.mov_imm(0, options);
    rt.libc(asm, common);
    asm.put(pair(true, BLOCK, LR, SP, 80, Step::After));
    asm.put(a64::RET);
    pieces.end(asm, Some(vec![unwind::frame_record(80, true)]));
    close(rt, asm, pieces);
}

/// `enter` and `leave`, which the code around each function for C calls, and the start of [`library::SET_UP`], which goes on until
/// [`end_of_library_start`]. `enter` destroys what a function of C may; `leave` keeps `x0` and `v0`.
pub(crate) fn start_library(rt: &mut Runtime, asm: &mut Asm, initial: i64) -> Pieces {
    let (enter, leave) = rt.foreign.around();
    align(asm);
    asm.bind(enter);
    let pieces = open(asm);
    call_outside(rt, asm, "enter_library");
    let good = asm.label();
    asm.jump_zero(0, good);
    rt.libc(asm, "_resetstkoflw");
    asm.bind(good);
    finish(rt, asm, pieces);

    asm.bind(leave);
    let mut pieces = Pieces::new(vec![unwind::frame_record(32, true)], false);
    pieces.begin(asm, true);
    asm.put(pair(false, BLOCK, LR, SP, -32, Step::Before));
    asm.put(store(Mem::X, 0, SP, 16));
    asm.put(store(Mem::D, V0, SP, 24));
    // A terminal that is held stays so: this is not the end of the program.
    if rt.uses.prints() {
        let inner = asm.label();
        load_state(rt, asm, 9, "depth");
        asm.put(cmp_imm(9, 1));
        asm.jump_if(Cc::Ne, inner);
        asm.call(rt.labels.raw_flush);
        asm.bind(inner);
    }
    call_outside(rt, asm, "leave_library");
    asm.put(load(Mem::X, 0, SP, 16));
    asm.put(load(Mem::D, V0, SP, 24));
    asm.put(pair(true, BLOCK, LR, SP, 32, Step::After));
    asm.put(a64::RET);
    pieces.end(asm, Some(vec![unwind::frame_record(32, true)]));
    close(rt, asm, pieces);

    called_by_windows(rt, "loaded");
    align(asm);
    let l = routine(rt, library::SET_UP);
    asm.bind(l);
    let mut pieces = Pieces::new(set_up_steps(), false);
    pieces.begin(asm, true);
    asm.put(pair(false, BLOCK, LR, SP, -16, Step::Before));
    KEPT.iter().for_each(|r| asm.put(pair(false, *r, r + 1, SP, -16, Step::Before)));
    asm.mov_imm(0, used(rt).most);
    asm.mov_imm(1, if rt.uses.memory { initial } else { 0 });
    call_outside(rt, asm, "memory");
    asm.put(mov(MEMORY, 0));
    asm.put(mov(BLOCK, ZR));
    memory_setup(rt, asm, initial);
    call_outside(rt, asm, "watch_stack");
    // `loaded` is called for a DLL that Vow made. Where the library is a part of another file, the C library of that one says when it goes.
    if !rt.foreign.of_c.shared {
        let l = called_by_windows(rt, "unwatch_stack");
        asm.address(0, l);
        rt.libc(asm, "atexit");
    }
    pieces
}

/// What the code that sets the library up uses of the registers of C, in pairs.
const KEPT: [u8; 3] = [19, 21, 27];

fn set_up_steps() -> Vec<unwind::Code> {
    [unwind::frame_record(16, true)].into_iter().chain(KEPT.map(|r| unwind::saved(r, true, 16, true))).collect()
}

pub(crate) fn end_of_library_start(rt: &mut Runtime, asm: &mut Asm, mut pieces: Pieces) {
    KEPT.iter().rev().for_each(|r| asm.put(pair(true, *r, r + 1, SP, 16, Step::After)));
    asm.put(pair(true, BLOCK, LR, SP, 16, Step::After));
    asm.put(a64::RET);
    pieces.end(asm, Some(set_up_steps().into_iter().rev().collect()));
    close(rt, asm, pieces);
}
