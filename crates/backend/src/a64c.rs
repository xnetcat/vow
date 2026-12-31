//! Between a program and C on ARM64: the stubs through which it calls functions of C, and the code
//! through which C calls functions of the program. `cabi.rs` says where C has what.
//!
//! `x19`-`x29` and the lower halves of `v8`-`v15` belong to the caller on both sides, so a call of C
//! leaves the program what it has there: the address of the memory in `x28`, and the block of the
//! thread in `x29`. When C calls, they have something else, and the program gets its own from
//! the state of the runtime and from what the C library keeps for each thread. A thread that the program did not
//! start has nothing there, and a function of the program that is called on one ends it.
//!
//! There are no unwind tables: an exception that nobody catches before it gets to code of the program
//! ends it, as the C++ runtime then calls `terminate`.

use crate::a64::{self, addsub_imm, load, mov, pair, store, Asm, Cc, Else, Label, Mem, Step, F1, LR, SP, V0, X16, X17, ZR};
use crate::a64low::{ARM64, FTEMP, MEMORY};
use crate::a64par::BLOCK;
use crate::a64rt::Runtime;
use crate::cabi::{image, only_numbers, plan, shape, Abi, Back, Given, Piece, Plan, Shape, To};
use crate::foreign::{self, class, message_of, results, NO_VALUE, OBJC};
use crate::library::{self, DEPTH, LOCK, OWNER, STARTED};
use crate::ra::{on_stack, Place};
use crate::x86win::arm64::{self, unwind::Pieces};
use vow_core::foreign::Message;
use vow_ir::foreign::{CNumber, CValue, Entry, Foreign as Import, Pass};
use vow_ir::Program;

/// The state, from `Runtime::foreign_state` on: the address of the memory, the key under which the C library keeps
/// the block of each thread, what `library.rs` describes, and the selectors.
const BASE: u64 = 0;
const KEY: u64 = 8;
const LIBRARY: u64 = 16;
const SELECTORS: u64 = LIBRARY + library::STATE;

pub(crate) struct Foreign {
    /// Fills in the state.
    pub(crate) start: Label,
    /// Has the C library keep the block of this thread.
    pub(crate) thread: Label,
    /// Ends the program on a thread that it did not start.
    stranger: Label,
    /// Where C gives a null pointer to a value that has to be there.
    null: Label,
    /// In a library, before and after a function of it that C calls.
    enter: Label,
    leave: Label,
    /// On Windows: the functions of C, for `bind_libraries` in `system.rt`.
    pub(crate) list: Label,
    /// The code of each function of a library that C may call, in their order.
    pub(crate) functions: Vec<Label>,
    selectors: Vec<String>,
    /// On Windows, what `x86win/arm64/foreign.rs` has besides.
    pub(crate) of_c: arm64::OfC,
}

impl Foreign {
    pub(crate) fn new(asm: &mut Asm) -> Foreign {
        let [start, thread, stranger, null, enter, leave, list] = std::array::from_fn(|_| asm.label());
        Foreign {
            start,
            thread,
            stranger,
            null,
            enter,
            leave,
            list,
            functions: Vec::new(),
            selectors: Vec::new(),
            of_c: arm64::OfC::default(),
        }
    }

    /// `enter` and `leave`.
    pub(crate) fn around(&self) -> (Label, Label) {
        (self.enter, self.leave)
    }

    /// The bytes of the state.
    pub(crate) fn state(&self) -> u64 {
        SELECTORS + 8 * self.selectors.len() as u64
    }

    fn selector(&mut self, name: &str) -> u64 {
        let k = self.selectors.iter().position(|s| s == name).unwrap_or_else(|| {
            self.selectors.push(name.into());
            self.selectors.len() - 1
        });
        SELECTORS + 8 * k as u64
    }
}

fn abi(rt: &Runtime) -> Abi {
    if rt.linux() {
        Abi::Arm64
    } else if rt.windows() {
        Abi::WindowsArm64
    } else {
        Abi::AppleArm64
    }
}

/// The bytes of a frame with `room` below what [`open`] saves; `entry`: C calls this.
fn frame(rt: &Runtime, room: u32, entry: bool) -> i64 {
    i64::from(match (rt.windows(), entry) {
        (true, false) => room.next_multiple_of(16) + 16,
        // With the word for the mode, at -40.
        (true, true) => (room + 16).next_multiple_of(16) + 32,
        (false, false) => (room + 8).next_multiple_of(16),
        (false, true) => (room + 32).next_multiple_of(16),
    })
}

/// Makes a frame, with the return address at its end. For an entry the registers of the program are in front of that.
fn open(rt: &mut Runtime, asm: &mut Asm, frame: i64, entry: bool) -> Option<Pieces> {
    if rt.windows() {
        return Some(arm64::open_for_c(rt, asm, frame, entry));
    }
    asm.add_imm(SP, SP, -frame);
    at_sp(asm, false, Mem::X, LR, frame - 8);
    if entry {
        at_sp(asm, false, Mem::X, BLOCK, frame - 16);
        at_sp(asm, false, Mem::X, MEMORY, frame - 24);
    }
    None
}

/// Undoes it, and returns.
fn close(rt: &mut Runtime, asm: &mut Asm, frame: i64, entry: bool, pieces: Option<Pieces>) {
    if let Some(pieces) = pieces {
        return arm64::close_for_c(rt, asm, frame, entry, pieces);
    }
    if entry {
        at_sp(asm, true, Mem::X, MEMORY, frame - 24);
        at_sp(asm, true, Mem::X, BLOCK, frame - 16);
    }
    at_sp(asm, true, Mem::X, LR, frame - 8);
    asm.add_imm(SP, SP, frame);
    asm.put(a64::RET);
}

/// A load or store at `sp + at`. Destroys `x17` if that is far away.
fn at_sp(asm: &mut Asm, loads: bool, m: Mem, r: u8, at: i64) {
    near(asm, loads, m, r, SP, at);
}

/// The same at `n + at`.
fn near(asm: &mut Asm, loads: bool, m: Mem, r: u8, n: u8, at: i64) {
    if a64::offset(m, at) {
        return asm.put(a64::access(loads, m, r, n, at));
    }
    asm.add_imm(X17, n, at);
    asm.put(a64::access(loads, m, r, X17, 0));
}

/// What moves `bytes` as they are.
fn bits(bytes: u8, float: bool) -> Mem {
    match (bytes, float) {
        (1, _) => Mem::B,
        (2, _) => Mem::H,
        (4, false) => Mem::W,
        (4, true) => Mem::S,
        (_, false) => Mem::X,
        (_, true) => Mem::D,
    }
}

/// Writes the number in the register `r` of the program to `sp + at`, for a struct in the bytes that it has
/// there and otherwise extended. Destroys `v31`.
fn store_number(asm: &mut Asm, n: CNumber, structure: bool, r: u8, at: i64) {
    if n.float && n.bytes == 4 {
        asm.put(a64::float1(F1::Narrow, FTEMP, r));
        return at_sp(asm, false, Mem::S, FTEMP, at);
    }
    at_sp(asm, false, bits(if structure { n.bytes } else { 8 }, n.float), r, at);
}

/// `r` = the number at `n + at`, as the program has it.
fn load_number(asm: &mut Asm, n: CNumber, r: u8, from: u8, at: i64) {
    let signed = n.signed && !n.float;
    let m = match (n.bytes, signed) {
        (2, true) => Mem::Sh,
        (4, true) => Mem::Sw,
        _ => bits(n.bytes, n.float),
    };
    near(asm, true, m, r, from, at);
    match (n.bytes, signed) {
        (4, _) if n.float => asm.put(a64::widen(r, r)),
        (1, true) => asm.put(a64::extract(true, r, r, 0, 8)),
        (1, false) if n.truth => {
            asm.put(a64::cmp_imm(r, 0));
            asm.put(a64::cset(r, Cc::Ne));
        }
        _ => {}
    }
}

/// `r` = the number of C that a register has in its lower bytes, as the program has it.
fn extend(asm: &mut Asm, n: CNumber, r: u8) {
    if n.float {
        if n.bytes == 4 {
            asm.put(a64::widen(r, r));
        }
    } else if n.bytes < 8 {
        asm.put(a64::extract(n.signed, r, r, 0, 8 * n.bytes));
        if n.truth {
            asm.put(a64::cmp_imm(r, 0));
            asm.put(a64::cset(r, Cc::Ne));
        }
    }
}

/// `r` = `fpcr`, which is 0 where code of the program runs: see `MODE` in `x86c.rs`.
fn mode(asm: &mut Asm, r: u8) {
    asm.put(0xD53B_4400 | u32::from(r)); // mrs r, fpcr
}

/// `fpcr` = `r`
fn set_mode(asm: &mut Asm, r: u8) {
    asm.put(0xD51B_4400 | u32::from(r)); // msr fpcr, r
}

/// Code of the program runs from here on, and code of C did before. Destroys `x9`, which is what the mode was then.
fn usual_mode(asm: &mut Asm) {
    let usual = asm.label();
    mode(asm, 9);
    asm.jump_zero(9, usual);
    set_mode(asm, ZR);
    asm.bind(usual);
}

/// An argument of a function of C.
#[derive(Clone, Copy)]
enum Arg<'a> {
    Pass(&'a Pass),
    /// The class that gets a message.
    Class(&'a str),
    Selector(&'a str),
}

struct Stub<'a, 'b> {
    rt: &'a mut Runtime,
    asm: &'a mut Asm,
    /// The code for each function that C may call, which has to be written.
    entries: &'a mut Vec<(Label, &'b Entry)>,
}

impl<'b> Stub<'_, 'b> {
    /// `r` = what a parameter without a number of the program is.
    fn fixed(&mut self, r: u8, arg: Arg<'b>, library: &str) {
        match arg {
            Arg::Class(name) => {
                let symbol = format!("_OBJC_CLASS_$_{name}");
                self.rt.pointer(self.asm, r, Some(library), &symbol);
            }
            Arg::Selector(name) => {
                let at = self.rt.foreign_state() + self.rt.foreign.selector(name);
                self.rt.state(self.asm, r, at);
                self.asm.put(load(Mem::X, r, r, 0));
            }
            Arg::Pass(Pass::Is(n)) => self.asm.mov_imm(r, *n),
            Arg::Pass(Pass::Function(e)) => {
                let l = self.entry(e);
                self.asm.address(r, l);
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

    /// `x16` = the function.
    fn function(&mut self, library: &str, name: &str, message: bool) {
        if self.rt.windows() {
            return arm64::function_of_c(self.rt, self.asm, Some(library), name);
        }
        if message {
            return self.rt.pointer(self.asm, X16, Some(OBJC), "_objc_msgSend");
        }
        let symbol = self.rt.symbol(name);
        self.rt.pointer(self.asm, X16, Some(library), &symbol);
    }

    fn write(&mut self, import: &'b vow_ir::Import, c: &'b Import) {
        let message = message_of(import);
        let mut args: Vec<Arg> = c.args.iter().map(Arg::Pass).collect();
        if let Some(Message { to_class, class, selector }) = message {
            if to_class {
                args.insert(0, Arg::Class(class));
            }
            args.insert(1, Arg::Selector(selector));
        }
        let shapes: Vec<Shape> = args.iter().map(|a| if let Arg::Pass(p) = a { shape(p) } else { Shape::Word }).collect();
        let plan = plan(abi(self.rt), &shapes, c.ret.as_ref());
        args.retain(|a| !matches!(a, Arg::Pass(Pass::Rest | Pass::Target)));
        let places = ARM64.places(c.takes().map(class));
        let results = ARM64.places(results(c));
        if only_numbers(c) && plan.stack == 0 && on_stack(&places) == 0 {
            return self.in_registers(import, c, &args, &plan, &places, message.is_some());
        }

        // The images of the arguments and of the result, from `sp` up, behind what C gets on the stack.
        let mut room = plan.stack.next_multiple_of(16);
        let mut take = |bytes: u32| {
            room += bytes;
            i64::from(room - bytes)
        };
        let value = |a: &Arg<'b>| match a {
            Arg::Pass(Pass::Value(v) | Pass::In(v) | Pass::Out(v) | Pass::InOut(v)) => Some(v),
            _ => None,
        };
        let images: Vec<i64> = args.iter().map(|a| take(value(a).map_or(8, image))).collect();
        let result = take(c.ret.as_ref().map_or(0, image));
        // The pointer to the function, if the program has it.
        let target = (c.args.first() == Some(&Pass::Target)).then(|| take(8));
        let frame = frame(self.rt, room, false);
        let pieces = open(self.rt, self.asm, frame, false);
        let words = plan.variadic && self.rt.windows();
        let asm = &mut *self.asm;

        // The numbers go to their images while they are still in their registers.
        let mut from = places.iter();
        let mut next = |asm: &mut Asm, float: bool| match from.next() {
            Some(Place::Reg(r)) => *r,
            Some(Place::Stack(i)) => {
                let r = if float { FTEMP } else { X16 };
                at_sp(asm, true, bits(8, float), r, frame + 8 * i64::from(*i));
                r
            }
            None => unreachable!("a place for each number"),
        };
        if let Some(at) = target {
            let r = next(asm, false);
            at_sp(asm, false, Mem::X, r, at);
        }
        for (a, at) in args.iter().zip(&images) {
            let Arg::Pass(p) = a else { continue };
            if let (Some(v), true) = (value(a), !matches!(p, Pass::Value(v) if !v.structure)) {
                // What lies between the numbers is 0.
                (0..image(v)).step_by(8).for_each(|k| at_sp(asm, false, Mem::X, ZR, at + i64::from(k)));
            }
            for (offset, n) in p.takes() {
                let mut r = next(asm, n.float);
                if **p == Pass::Address {
                    asm.put(a64::add(X16, r, MEMORY));
                    r = X16;
                }
                let structure = !matches!(p, Pass::Value(v) if !v.structure);
                if words && !structure && n.float && n.bytes == 4 {
                    // It goes on in a register that is twice as wide.
                    at_sp(asm, false, Mem::X, ZR, *at);
                }
                store_number(asm, *n, structure && **p != Pass::Address, r, at + i64::from(*offset));
            }
        }

        for ((a, given), at) in args.iter().zip(&plan.given).zip(&images) {
            let single = match given {
                Given::Copy(to) => Some(*to),
                Given::Pieces(p) if !matches!(a, Arg::Pass(Pass::Value(_) | Pass::Address)) => Some(p[0].to),
                Given::Pieces(pieces) => {
                    pieces.iter().for_each(|p| self.pass(p, *at));
                    None
                }
            };
            let Some(to) = single else { continue };
            let r = if let To::Int(r) = to { r } else { X16 };
            match a {
                Arg::Pass(Pass::Value(_) | Pass::In(_) | Pass::Out(_) | Pass::InOut(_)) => self.asm.add_imm(r, SP, *at),
                a => self.fixed(r, *a, &import.module),
            }
            if let To::Stack(k) = to {
                at_sp(self.asm, false, Mem::X, X16, k.into());
            }
        }
        if plan.back == Back::Memory {
            self.asm.add_imm(8, SP, result);
        }
        match target {
            Some(at) => at_sp(self.asm, true, Mem::X, X16, at),
            None => self.function(&import.module, &import.name, message.is_some()),
        }
        let asm = &mut *self.asm;
        asm.put(a64::blr(X16));
        usual_mode(asm);

        if let Back::Pieces(pieces) = &plan.back {
            for p in pieces {
                match p.to {
                    To::Int(r) => at_sp(asm, false, Mem::X, r, result + i64::from(p.at)),
                    To::Float(r) => at_sp(asm, false, bits(p.bytes, true), V0 + r, result + i64::from(p.at)),
                    To::Stack(_) => unreachable!("a result is in registers"),
                }
            }
        }
        // Every number that comes back, with its place in the frame.
        let ret = c.ret.iter().flat_map(|v| v.numbers.iter().map(|(at, n)| (result + i64::from(*at), *n)));
        let outs = args.iter().zip(&images).filter_map(|(a, at)| if let Arg::Pass(p) = a { Some((p, at)) } else { None });
        let outs = outs.flat_map(|(p, at)| p.gives().iter().map(move |(k, n)| (at + i64::from(*k), *n)));
        let gives: Vec<(i64, CNumber)> = ret.chain(outs).collect();
        let (tag, to) = results.split_at(results.len() - gives.len());
        let above = frame + 8 * on_stack(&places) as i64;
        for ((from, n), to) in gives.iter().zip(to) {
            match to {
                Place::Reg(r) => load_number(asm, *n, *r, SP, *from),
                Place::Stack(i) => {
                    let r = if n.float { FTEMP } else { X16 };
                    load_number(asm, *n, r, SP, *from);
                    at_sp(asm, false, bits(8, n.float), r, above + 8 * i64::from(*i));
                }
            }
        }
        if !tag.is_empty() {
            asm.mov_imm(0, 0);
        }
        close(self.rt, self.asm, frame, false, pieces);
    }

    /// Puts a part of the image at `sp + at` where C has it.
    fn pass(&mut self, p: &Piece, at: i64) {
        let at = at + i64::from(p.at);
        match p.to {
            To::Int(r) => at_sp(self.asm, true, Mem::X, r, at),
            To::Float(r) => at_sp(self.asm, true, bits(p.bytes, true), V0 + r, at),
            To::Stack(k) => {
                at_sp(self.asm, true, bits(p.bytes, false), X16, at);
                at_sp(self.asm, false, bits(p.bytes, false), X16, k.into());
            }
        }
    }

    /// The stub of a function whose arguments are numbers in registers on both sides. An integer of the program is
    /// never in a higher register than C has it in, since C gets all of them in the same order and
    /// some that the program does not know, or floats in between: so moving them from the last to the first loses none.
    #[allow(clippy::too_many_arguments)]
    fn in_registers(&mut self, import: &'b vow_ir::Import, c: &'b Import, args: &[Arg<'b>], plan: &Plan, places: &[Place], message: bool) {
        let mut from = places.iter().rev();
        for (a, given) in args.iter().zip(&plan.given).rev() {
            let Given::Pieces(p) = given else { unreachable!("no copies of numbers") };
            let number = match a {
                Arg::Pass(Pass::Value(v)) => Some(v.numbers[0].1),
                Arg::Pass(Pass::Address) => Some(CNumber::WORD),
                _ => None,
            };
            let to = match p[0].to {
                To::Int(r) => r,
                To::Float(r) => V0 + r,
                To::Stack(_) => unreachable!("nothing is on the stack"),
            };
            let Some(n) = number else {
                self.fixed(to, *a, &import.module);
                continue;
            };
            let Some(Place::Reg(r)) = from.next() else { unreachable!("a register for each number") };
            if n.float && !a64::is_float(to) {
                let from = if n.bytes == 4 { FTEMP } else { *r };
                if n.bytes == 4 {
                    self.asm.put(a64::float1(F1::Narrow, FTEMP, *r));
                }
                self.asm.put(a64::to_bits(to, from));
                continue;
            }
            debug_assert!(*r <= to);
            if n.float {
                debug_assert_eq!(*r, to);
                if n.bytes == 4 {
                    self.asm.put(a64::float1(F1::Narrow, to, to));
                }
            } else if matches!(a, Arg::Pass(Pass::Address)) {
                self.asm.put(a64::add(to, *r, MEMORY));
            } else if *r != to {
                self.asm.put(mov(to, *r));
            }
        }
        self.function(&import.module, &import.name, message);
        let pieces = self.rt.windows().then(|| arm64::open_for_c(self.rt, self.asm, 16, false));
        if pieces.is_none() {
            self.asm.put(pair(false, LR, ZR, SP, -16, Step::Before));
        }
        self.asm.put(a64::blr(X16));
        usual_mode(self.asm);
        if let Some(v) = &c.ret {
            let n = v.numbers[0].1;
            extend(self.asm, n, if n.float { V0 } else { 0 });
        }
        if let Some(pieces) = pieces {
            return arm64::close_for_c(self.rt, self.asm, 16, false, pieces);
        }
        self.asm.put(pair(true, LR, X17, SP, 16, Step::After));
        self.asm.put(a64::RET);
    }
}

/// The entry point of an executable for Linux that uses the C library, which wants to call the program itself:
/// what follows is its `main`.
pub(crate) fn enter(rt: &mut Runtime, asm: &mut Asm) {
    let main = asm.label();
    // __libc_start_main(main, argc, argv, nothing before, nothing after, what the loader has for the end, the stack)
    asm.put(mov(5, 0));
    asm.put(load(Mem::X, 1, SP, 0));
    asm.add_imm(2, SP, 8);
    asm.address(0, main);
    asm.mov_imm(3, 0);
    asm.mov_imm(4, 0);
    asm.add_imm(6, SP, 0);
    asm.mov_imm(BLOCK, 0);
    asm.mov_imm(LR, 0);
    rt.libc(asm, "__libc_start_main");
    asm.put(a64::UDF);
    asm.bind(main);
}

/// Puts the numbers that the function has just given, in the places `gives`, into the struct `v` at `sp + at`. Those on the
/// stack are behind its `given` arguments there.
fn take_struct(asm: &mut Asm, v: &CValue, gives: &[Place], given: i64, at: i64) {
    // What lies between the numbers is 0: C sees nothing else of the program.
    (0..image(v)).step_by(8).for_each(|k| at_sp(asm, false, Mem::X, ZR, at + i64::from(k)));
    let numbers = || v.numbers.iter().zip(&gives[gives.len() - v.numbers.len()..]);
    for ((k, n), place) in numbers() {
        let r = match place {
            Place::Reg(r) => *r,
            Place::Stack(i) => {
                let r = if n.float { FTEMP } else { X16 };
                at_sp(asm, true, bits(8, n.float), r, 8 * (given + i64::from(*i)));
                r
            }
        };
        store_number(asm, *n, true, r, at + i64::from(*k));
    }
}

/// Gives the struct `v` at `sp + at` to C, just before the function returns. `wanted`: where the address is at which C wants it.
fn give_struct(asm: &mut Asm, v: &CValue, back: &Back, at: i64, wanted: Option<i64>) {
    if let Back::Pieces(pieces) = back {
        for p in pieces {
            match p.to {
                To::Int(r) => at_sp(asm, true, Mem::X, r, at + i64::from(p.at)),
                To::Float(r) => at_sp(asm, true, bits(p.bytes, true), V0 + r, at + i64::from(p.at)),
                To::Stack(_) => unreachable!("a result is in registers"),
            }
        }
        return;
    }
    at_sp(asm, true, Mem::X, 9, wanted.expect("the place for the result"));
    // Not one byte more than it has.
    let mut done = 0;
    while done < v.size {
        let bytes = [8, 4, 2, 1].into_iter().find(|b| u32::from(*b) <= v.size - done).unwrap_or(1);
        at_sp(asm, true, bits(bytes, false), X16, at + i64::from(done));
        near(asm, false, bits(bytes, false), X16, 9, done.into());
        done += u32::from(bytes);
    }
}

/// What C calls for a function of the program, whose code is at `to`.
fn entry(rt: &mut Runtime, asm: &mut Asm, e: &Entry, to: Label) {
    let shapes: Vec<Shape> = e.args.iter().map(shape).collect();
    let plan = plan(abi(rt), &shapes, e.ret.as_ref());
    let kinds: Vec<_> = e.args.iter().flat_map(|a| a.takes().iter().map(|(_, n)| class(*n))).collect();
    let places = ARM64.places(kinds);
    let given = on_stack(&places) as i64;
    let structure = e.ret.as_ref().filter(|v| v.structure);
    let gives = ARM64.places(foreign::given(structure.iter().flat_map(|v| v.numbers.iter().map(|(_, n)| *n))));
    let mut room = (8 * (on_stack(&places) + on_stack(&gives)) as u32).next_multiple_of(16);
    let by_value = |a: &Pass| if let Pass::Value(v) = a { image(v) } else { 8 };
    let images: Vec<i64> = e
        .args
        .iter()
        .zip(&plan.given)
        .map(|(a, g)| {
            let bytes = if matches!(g, Given::Copy(_)) { 8 } else { by_value(a) };
            room += bytes;
            i64::from(room - bytes)
        })
        .collect();
    // A struct that the function gives, and behind it where C wants it, if that is in memory.
    let result = i64::from(room);
    room += structure.map_or(0, |v| image(v) + 8);
    let wanted = structure.filter(|_| plan.back == Back::Memory).map(|v| result + i64::from(image(v)));
    let frame = frame(rt, room, true);
    let pieces = open(rt, asm, frame, true);
    let mode_at = frame - if rt.windows() { 40 } else { 32 };
    if let Some(at) = wanted {
        at_sp(asm, false, Mem::X, 8, at);
    }

    // What C gave goes to the frame, since the next call destroys the registers.
    for (given, at) in plan.given.iter().zip(&images) {
        let pointer;
        let pieces = match given {
            Given::Pieces(p) => p,
            Given::Copy(to) => {
                pointer = vec![Piece { at: 0, bytes: 8, to: *to }];
                &pointer
            }
        };
        for p in pieces {
            let at = at + i64::from(p.at);
            match p.to {
                To::Int(r) => at_sp(asm, false, Mem::X, r, at),
                To::Float(r) => at_sp(asm, false, bits(p.bytes, true), V0 + r, at),
                To::Stack(k) => {
                    at_sp(asm, true, bits(p.bytes, false), X16, frame + i64::from(k));
                    at_sp(asm, false, bits(p.bytes, false), X16, at);
                }
            }
        }
    }
    let state = rt.foreign_state();
    usual_mode(asm);
    at_sp(asm, false, Mem::X, 9, mode_at);
    if rt.way.library {
        asm.call(rt.foreign.enter);
        asm.mov_imm(BLOCK, 0);
    } else {
        rt.state(asm, 9, state + KEY);
        asm.put(load(Mem::X, 0, 9, 0));
        if rt.windows() {
            arm64::of_the_thread(rt, asm, "TlsGetValue");
        } else {
            rt.libc(asm, "pthread_getspecific");
        }
        asm.jump_zero(0, rt.foreign.stranger);
        // 1 stands for the 0 of a program without threads.
        asm.put(a64::cmp_imm(0, 1));
        asm.put(a64::select(Else::Same, BLOCK, ZR, 0, Cc::Eq));
    }
    rt.state(asm, 9, state + BASE);
    asm.put(load(Mem::X, MEMORY, 9, 0));

    let mut place = places.iter();
    for ((a, given), at) in e.args.iter().zip(&plan.given).zip(&images) {
        let behind = matches!(a, Pass::In(_)) || matches!(given, Given::Copy(_));
        if let Pass::In(_) = a {
            at_sp(asm, true, Mem::X, X17, *at);
            asm.jump_zero(X17, rt.foreign.null);
        }
        for (offset, n) in a.takes() {
            let to = place.next().expect("a place for each number");
            let r = match to {
                Place::Reg(r) => *r,
                Place::Stack(_) => {
                    if n.float {
                        FTEMP
                    } else {
                        X16
                    }
                }
            };
            if behind {
                at_sp(asm, true, Mem::X, X17, *at);
                load_number(asm, *n, r, X17, i64::from(*offset));
            } else {
                load_number(asm, *n, r, SP, at + i64::from(*offset));
            }
            if *a == Pass::Memory {
                let null = asm.label();
                asm.jump_zero(r, null);
                asm.put(a64::sub(r, r, MEMORY));
                asm.bind(null);
            }
            if let Place::Stack(i) = to {
                at_sp(asm, false, bits(8, n.float), r, 8 * i64::from(*i));
            }
        }
    }
    asm.call(to);
    if let Some(v) = structure {
        take_struct(asm, v, &gives, given, result);
    } else if let Some(CValue { numbers, .. }) = &e.ret {
        if numbers[0].1.float && numbers[0].1.bytes == 4 {
            asm.put(a64::float1(F1::Narrow, V0, V0));
        }
    }
    if rt.way.library {
        asm.call(rt.foreign.leave);
    }
    let usual = asm.label();
    at_sp(asm, true, Mem::X, 9, mode_at);
    asm.jump_zero(9, usual);
    set_mode(asm, 9);
    asm.bind(usual);
    if let Some(v) = structure {
        give_struct(asm, v, &plan.back, result, wanted);
    }
    close(rt, asm, frame, true, pieces);
}

/// `x9` = what is different for each thread.
fn this_thread(rt: &Runtime, asm: &mut Asm) {
    // tpidr_el0, or tpidrro_el0, in which macOS has it
    asm.put(if rt.linux() { 0xD53B_D049 } else { 0xD53B_D069 });
}

/// `enter` and `leave` of a library (`library.rs`), and what sets it up. All three destroy what a function of C may;
/// `leave` keeps `x0` and `v0`.
pub(crate) fn guard(rt: &mut Runtime, asm: &mut Asm, setup: Label) {
    let state = rt.foreign_state() + LIBRARY;
    let (lock, unlock) =
        if rt.linux() { ("pthread_mutex_lock", "pthread_mutex_unlock") } else { ("os_unfair_lock_lock", "os_unfair_lock_unlock") };
    let (again, ready) = (asm.label(), asm.label());
    asm.bind(rt.foreign.enter);
    asm.put(pair(false, 19, LR, SP, -16, Step::Before));
    rt.state(asm, 19, state);
    this_thread(rt, asm);
    // Only this thread writes its own number there.
    asm.put(load(Mem::X, 10, 19, OWNER as i64));
    asm.put(a64::cmp(9, 10));
    asm.jump_if(Cc::Eq, again);
    asm.add_imm(0, 19, LOCK as i64);
    rt.libc(asm, lock);
    this_thread(rt, asm);
    asm.put(store(Mem::X, 9, 19, OWNER as i64));
    asm.put(load(Mem::X, 9, 19, STARTED as i64));
    asm.jump_not_zero(9, ready);
    asm.call(setup);
    asm.mov_imm(9, 1);
    asm.put(store(Mem::X, 9, 19, STARTED as i64));
    asm.bind(ready);
    asm.bind(again);
    asm.put(load(Mem::X, 9, 19, DEPTH as i64));
    asm.add_imm(9, 9, 1);
    asm.put(store(Mem::X, 9, 19, DEPTH as i64));
    asm.put(pair(true, 19, LR, SP, 16, Step::After));
    asm.put(a64::RET);

    let inner = asm.label();
    asm.bind(rt.foreign.leave);
    asm.put(pair(false, 19, LR, SP, -32, Step::Before));
    at_sp(asm, false, Mem::X, 0, 16);
    at_sp(asm, false, Mem::D, V0, 24);
    rt.state(asm, 19, state);
    asm.put(load(Mem::X, 9, 19, DEPTH as i64));
    asm.put(a64::cmp_imm(9, 1));
    asm.jump_if(Cc::Ne, inner);
    if rt.uses.prints() {
        asm.call(rt.labels.raw_flush);
    }
    asm.put(store(Mem::X, ZR, 19, DEPTH as i64));
    asm.put(store(Mem::X, ZR, 19, OWNER as i64));
    asm.add_imm(0, 19, LOCK as i64);
    rt.libc(asm, unlock);
    let done = asm.label();
    asm.jump(done);
    asm.bind(inner);
    asm.add_imm(9, 9, -1);
    asm.put(store(Mem::X, 9, 19, DEPTH as i64));
    asm.bind(done);
    at_sp(asm, true, Mem::X, 0, 16);
    at_sp(asm, true, Mem::D, V0, 24);
    asm.put(pair(true, 19, LR, SP, 32, Step::After));
    asm.put(a64::RET);
}

/// The stubs of the imports `called`, whose labels are in `labels` from `first` on, the functions that C calls, and what
/// both need.
pub(crate) fn code(rt: &mut Runtime, asm: &mut Asm, program: &Program, called: &[usize], labels: &[Label], first: usize) {
    let mut entries = Vec::new();
    for k in called {
        let import = &program.imports[*k];
        let Some(c) = &import.c else { continue };
        asm.align(16);
        asm.bind(labels[first + k]);
        if library::is_list(import) {
            asm.put(a64::RET);
            let functions = c.args.iter().filter_map(|a| if let Pass::Function(e) = a { Some(e) } else { None });
            let made = functions.map(|e| Stub { rt: &mut *rt, asm: &mut *asm, entries: &mut entries }.entry(e)).collect();
            rt.foreign.functions = made;
            continue;
        }
        Stub { rt, asm, entries: &mut entries }.write(import, c);
    }
    // In a library every thread is welcome.
    let any = !entries.is_empty() && !rt.way.library;
    let null = entries.iter().any(|(_, e)| e.args.iter().any(|a| matches!(a, Pass::In(_))));
    for (label, e) in entries {
        asm.align(16);
        asm.bind(label);
        if rt.windows() {
            rt.foreign.of_c.entries.push(label);
        }
        entry(rt, asm, e, labels[e.func.0 as usize]);
    }
    let state = rt.foreign_state();
    asm.align(16);
    asm.bind(rt.foreign.start);
    asm.put(pair(false, 19, LR, SP, -16, Step::Before));
    if rt.windows() && !rt.way.library {
        arm64::bind(rt, asm);
    }
    // The start of a shared library may have changed it.
    usual_mode(asm);
    if any || rt.way.library {
        rt.state(asm, 9, state + BASE);
        asm.put(store(Mem::X, MEMORY, 9, 0));
    }
    if any {
        rt.state(asm, 0, state + KEY);
        let made = asm.label();
        if rt.windows() {
            asm.put(mov(19, 0));
            arm64::of_the_thread(rt, asm, "TlsAlloc");
            asm.put(store(Mem::W, 0, 19, 0));
            asm.put(a64::extract(true, 0, 0, 0, 32));
            asm.put(addsub_imm(false, true, ZR, 0, 1)); // cmn x0, #1
            asm.jump_if(Cc::Ne, made);
        } else {
            asm.mov_imm(1, 0);
            rt.libc(asm, "pthread_key_create");
            asm.jump_zero(0, made);
        }
        rt.complain(asm, b"the C library has no room for a key for each thread\n");
        asm.mov_imm(0, 134);
        rt.exit(asm);
        asm.bind(made);
        asm.call(rt.foreign.thread);
    }
    let texts: Vec<Label> = rt.foreign.selectors.iter().map(|_| asm.label()).collect();
    for (k, text) in texts.iter().enumerate() {
        asm.address(0, *text);
        rt.pointer(asm, X16, Some(OBJC), "_sel_registerName");
        asm.put(a64::blr(X16));
        rt.state(asm, 9, state + SELECTORS + 8 * k as u64);
        asm.put(store(Mem::X, 0, 9, 0));
    }
    asm.put(pair(true, 19, LR, SP, 16, Step::After));
    asm.put(a64::RET);
    for (text, name) in texts.iter().zip(&rt.foreign.selectors) {
        asm.bind(*text);
        let mut bytes = name.clone().into_bytes();
        bytes.resize((bytes.len() + 1).next_multiple_of(4), 0);
        asm.bytes(&bytes);
    }

    asm.bind(rt.foreign.thread);
    usual_mode(asm);
    if any {
        asm.put(pair(false, 19, LR, SP, -16, Step::Before));
        rt.state(asm, 9, state + KEY);
        asm.put(load(Mem::X, 0, 9, 0));
        asm.put(a64::cmp_imm(BLOCK, 0));
        asm.put(a64::select(Else::Inc, 1, BLOCK, ZR, Cc::Ne));
        if rt.windows() {
            arm64::of_the_thread(rt, asm, "TlsSetValue");
        } else {
            rt.libc(asm, "pthread_setspecific");
        }
        asm.put(pair(true, 19, LR, SP, 16, Step::After));
    }
    asm.put(a64::RET);
    if rt.windows() {
        arm64::functions_of_c(rt, asm);
    }
    asm.bind(rt.foreign.null);
    if null {
        rt.complain(asm, NO_VALUE);
        asm.mov_imm(0, 133);
        asm.jump(rt.labels.abort);
    }
    asm.bind(rt.foreign.stranger);
    if any {
        rt.complain(asm, b"C called a proc of the program on a thread that the program did not start\n");
        asm.mov_imm(0, 133);
        rt.exit(asm);
    }
}
