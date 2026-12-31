//! The translation of `system.rt` to ARM64. `x86win/lang.rs` has the language, and that to x86-64, which this follows step by step.
//!
//! A function has the calling convention of Windows: operands in `x0`-`x7` and then in words of 8 bytes at `sp`, the result in
//! `x0`. `x29` is where its frame ends, with that of the caller and the return address above. A variable has its place in the
//! frame, reached from `sp`; an expression leaves its value in `x0`, and the second operand of an operation is in `x1`.
//! `x16` and `x17` are for what comes between two of these, and `x18` belongs to Windows.
//!
//! A processor for ARM64 may do any two accesses to different places in another order than the text has them. In `system.rt`
//! three things keep an order: the functions of Windows, `swap` and `cas`, which have a barrier on both sides, and an access that is
//! `shared`, which acquires or releases. `docs/internals/windows.md` says of each `state` what keeps it right.

use super::unwind::{self, Pieces};
use super::{called_by_windows, routine, used, OWN};
use crate::a64::{
    self, access, addsub_imm, load, load_acquire, load_exclusive, mov, pair, store_exclusive, store_release, Asm, Cc, Label, Logic, Mem,
    Order, Shift, Step, LR, SP, X16, X17, ZR,
};
use crate::a64par::BLOCK;
use crate::a64rt::Runtime;
use crate::library;
use crate::x86win::lang::{Expr, Function, Module, Statement, Width};

/// `dmb ish`: everything before it happens before everything behind it, for all threads.
const BARRIER: u32 = 0xD503_3BBF;
/// Where the function begins that Windows checks (`x15`, which its own code uses, too).
const CHECKED: u8 = 15;
/// How many arguments are in registers.
const PASSED: usize = 8;

/// Appends the code of the function `name`, whose label is bound.
pub(super) fn translate(rt: &mut Runtime, asm: &mut Asm, module: &Module, name: &str) {
    let f = module.functions.get(name).unwrap_or_else(|| panic!("system.rt has no function {name}"));
    // The size of the frame is known behind the code that uses it, so it is written twice, first into nothing. Labels that this makes are
    // its own, but not what it asks for.
    let mut nowhere = Asm::new(a64::Reach::FULL);
    nowhere.labels(asm.label_count());
    let described = used(rt).unwind.len();
    let frame = Writer::new(module, rt, &mut nowhere, f, name, 0).function();
    // Windows is told only of the code that stays.
    used(rt).unwind.truncate(described);
    let again = Writer::new(module, rt, asm, f, name, frame).function();
    assert_eq!(frame, again);
    // The two words above it, too.
    used(rt).frames.entry(name.into()).or_default().0 = frame as u64 + 16;
}

#[derive(Clone, Copy)]
enum Place {
    Word(i64),
    Bytes(i64),
}

/// The translation of one function.
struct Writer<'a, 'b> {
    module: &'a Module,
    rt: &'b mut Runtime,
    asm: &'b mut Asm,
    function: &'a Function,
    name: &'a str,
    /// The names that can be seen, the innermost last.
    names: Vec<(&'a str, Place)>,
    /// The bytes of the frame below `x29` in use, and the most that were.
    used: i64,
    most: i64,
    /// The bytes that calls need for arguments, at `sp`.
    out: i64,
    /// The size of the frame, if it is known.
    frame: i64,
    /// Where `continue` and `break` go.
    loops: Vec<(Label, Label)>,
    texts: Vec<(Label, &'a [u8])>,
    end: Label,
}

impl<'a, 'b> Writer<'a, 'b> {
    fn new(module: &'a Module, rt: &'b mut Runtime, asm: &'b mut Asm, function: &'a Function, name: &'a str, frame: i64) -> Writer<'a, 'b> {
        let end = asm.label();
        let (names, loops, texts) = (Vec::new(), Vec::new(), Vec::new());
        Writer { module, rt, asm, function, name, names, used: 0, most: 0, out: 0, frame, loops, texts, end }
    }

    fn fail(&self, what: &str) -> ! {
        panic!("system.rt:{}: in {}: {what}", self.function.line, self.name)
    }

    /// The whole function. Returns the size of its frame.
    fn function(mut self) -> i64 {
        let steps = self.frame / library::STEP;
        let mut prologue = vec![unwind::frame_record(16, true), unwind::FRAME.to_vec()];
        prologue.extend(vec![unwind::NOTHING.to_vec(); 2 * steps as usize]);
        prologue.extend(unwind::lowered(self.frame as u64));
        let mut pieces = Pieces::new(prologue, false);
        pieces.begin(self.asm, true);
        self.asm.put(pair(false, BLOCK, LR, SP, -16, Step::Before));
        self.asm.add_imm(BLOCK, SP, 0);
        // Reads a word every so many bytes on the way down, so that the end of the stack is not stepped over.
        for k in 0..steps {
            self.asm.put(addsub_imm(true, false, X16, if k == 0 { SP } else { X16 }, library::STEP as u64));
            self.asm.put(load(Mem::X, ZR, X16, 0));
        }
        self.asm.add_imm(SP, SP, -self.frame);

        for (i, p) in self.function.params.iter().enumerate() {
            let at = self.room(8, 8);
            let r = if i < PASSED {
                i as u8
            } else {
                // Above the two words at x29.
                self.asm.put(load(Mem::X, X17, BLOCK, 16 + 8 * (i - PASSED) as i64));
                X17
            };
            self.local(false, r, at);
            self.names.push((p, Place::Word(at)));
        }
        self.block(&self.function.body);
        self.asm.mov_imm(0, 0);
        self.asm.bind(self.end);
        self.asm.add_imm(SP, BLOCK, 0);
        self.asm.put(pair(true, BLOCK, LR, SP, 16, Step::After));
        self.asm.put(a64::RET);
        pieces.end(self.asm, Some(vec![unwind::FRAME.to_vec(), unwind::frame_record(16, true)]));
        used(self.rt).unwind.extend(pieces.done(self.asm));
        for (l, text) in std::mem::take(&mut self.texts) {
            self.asm.bind(l);
            self.asm.bytes(text);
        }
        (self.most + self.out + 15) & -16
    }

    /// `size` bytes of the frame, by their distance below `x29`.
    fn room(&mut self, size: i64, align: i64) -> i64 {
        self.used = (self.used + size + align - 1) & -align;
        self.most = self.most.max(self.used);
        self.used
    }

    /// Loads or stores the word `at` below the end of the frame. Destroys `x16` if that is far from `sp`.
    fn local(&mut self, loads: bool, r: u8, at: i64) {
        let up = (self.frame - at).max(0);
        if a64::offset(Mem::X, up) {
            return self.asm.put(access(loads, Mem::X, r, SP, up));
        }
        self.asm.add_imm(X16, SP, up);
        self.asm.put(access(loads, Mem::X, r, X16, 0));
    }

    fn block(&mut self, body: &'a [Statement]) {
        let (names, used) = (self.names.len(), self.used);
        for s in body {
            self.statement(s);
        }
        self.names.truncate(names);
        self.used = used;
    }

    fn place(&self, name: &str) -> Option<Place> {
        self.names.iter().rev().find(|(n, _)| *n == name).map(|(_, p)| *p)
    }

    fn statement(&mut self, s: &'a Statement) {
        match s {
            Statement::Let(name, e) => {
                self.expr(e);
                let at = self.room(8, 8);
                self.local(false, 0, at);
                self.names.push((name, Place::Word(at)));
            }
            Statement::Bytes(name, size) => {
                let at = self.room(*size, 16);
                self.names.push((name, Place::Bytes(at)));
            }
            Statement::Set(name, e) => {
                let Some(Place::Word(at)) = self.place(name) else { self.fail(&format!("{name} is no variable")) };
                self.expr(e);
                self.local(false, 0, at);
            }
            Statement::Store(w, p, e) => {
                self.two(p, e);
                // The address is in x0 and the value in x1.
                let m = match w {
                    Width::U8 => Mem::B,
                    Width::U16 => Mem::H,
                    Width::U32 | Width::I32 => Mem::W,
                    Width::U64 => Mem::X,
                };
                self.asm.put(access(false, m, 1, 0, 0));
            }
            Statement::Publish(w, p, e) => {
                self.two(p, e);
                let wide = self.whole(*w);
                self.asm.put(store_release(wide, 1, 0));
            }
            Statement::If(Expr::Number(0), _, other) => self.block(other),
            Statement::If(cond, then, other) => {
                let (no, end) = (self.asm.label(), self.asm.label());
                self.unless(cond, no);
                self.block(then);
                if !other.is_empty() {
                    self.asm.jump(end);
                }
                self.asm.bind(no);
                self.block(other);
                self.asm.bind(end);
            }
            Statement::While(cond, body) => {
                let (top, end) = (self.asm.label(), self.asm.label());
                self.asm.bind(top);
                self.unless(cond, end);
                self.loops.push((top, end));
                self.block(body);
                self.loops.pop();
                self.asm.jump(top);
                self.asm.bind(end);
            }
            Statement::Break | Statement::Continue => {
                let Some((top, end)) = self.loops.last().copied() else { self.fail("no loop is around it") };
                self.asm.jump(if matches!(s, Statement::Break) { end } else { top });
            }
            Statement::Return(e) => {
                match e {
                    Some(e) => self.expr(e),
                    None => self.asm.mov_imm(0, 0),
                }
                self.asm.jump(self.end);
            }
            Statement::Do(e) => self.expr(e),
        }
    }

    /// Whether an access that others see in its order has 64 bits. There is none here for less than 32.
    fn whole(&self, w: Width) -> bool {
        match w {
            Width::U64 => true,
            Width::U32 | Width::I32 => false,
            Width::U8 | Width::U16 => self.fail("`shared` is for words of 32 and 64 bits"),
        }
    }

    /// Goes to `no` if `cond` is 0.
    fn unless(&mut self, cond: &'a Expr, no: Label) {
        match cond {
            Expr::Binary("&&", a, b) => {
                self.unless(a, no);
                self.unless(b, no);
            }
            Expr::Not(a) => {
                self.expr(a);
                self.asm.jump_not_zero(0, no);
            }
            _ => {
                if let Some(cc) = self.compare(cond) {
                    return self.asm.jump_if(cc.negate(), no);
                }
                self.expr(cond);
                self.asm.jump_zero(0, no);
            }
        }
    }

    /// If `e` is a comparison: sets the flags, and says under which condition it holds.
    fn compare(&mut self, e: &'a Expr) -> Option<Cc> {
        let (cc, a, b) = match e {
            Expr::Binary(op, a, b) => {
                let cc = match *op {
                    "==" => Cc::Eq,
                    "!=" => Cc::Ne,
                    "<" => Cc::Lt,
                    ">=" => Cc::Ge,
                    "<=" => Cc::Le,
                    ">" => Cc::Gt,
                    _ => return None,
                };
                (cc, &**a, &**b)
            }
            Expr::Call(name, args) if name == "below" => (Cc::Lo, &args[0], &args[1]),
            _ => return None,
        };
        self.two(a, b);
        self.asm.put(a64::cmp(0, 1));
        Some(cc)
    }

    /// `x0` = the first, `x1` = the second.
    fn two(&mut self, a: &'a Expr, b: &'a Expr) {
        if self.simple(b, None) {
            self.expr(a);
            self.simple(b, Some(1));
            return;
        }
        let used = self.used;
        self.expr(a);
        let at = self.room(8, 8);
        self.local(false, 0, at);
        self.expr(b);
        self.asm.put(mov(1, 0));
        self.local(true, 0, at);
        self.used = used;
    }

    /// Whether `e` gets into a register without another one but `x16`, and does it if `to` says which.
    fn simple(&mut self, e: &'a Expr, to: Option<u8>) -> bool {
        match e {
            Expr::Number(n) => {
                if let Some(r) = to {
                    self.asm.mov_imm(r, *n);
                }
            }
            Expr::Name(name) => match (self.place(name), to) {
                (Some(_), None) => {}
                (Some(Place::Word(at)), Some(r)) => self.local(true, r, at),
                (Some(Place::Bytes(at)), Some(r)) => {
                    let up = (self.frame - at).max(0);
                    self.asm.add_imm(r, SP, up)
                }
                (None, _) => {
                    let Some(at) = self.module.state_of(name) else { self.fail(&format!("{name} is not known")) };
                    if let Some(r) = to {
                        let at = self.rt.system_state() + at;
                        self.rt.state(self.asm, r, at);
                    }
                }
            },
            _ => return false,
        }
        true
    }

    fn expr(&mut self, e: &'a Expr) {
        if self.simple(e, Some(0)) {
            return;
        }
        if let Some(cc) = self.compare(e) {
            return self.asm.put(a64::cset(0, cc));
        }
        match e {
            Expr::Number(_) | Expr::Name(_) => unreachable!("it is simple"),
            Expr::Text(t) => {
                let l = self.asm.label();
                self.texts.push((l, t));
                self.asm.address(0, l);
            }
            Expr::Function(name) => {
                let l = called_by_windows(self.rt, name);
                self.asm.address(0, l);
            }
            Expr::Load(w, p) => {
                self.expr(p);
                let m = match w {
                    Width::U8 => Mem::B,
                    Width::U16 => Mem::H,
                    Width::U32 => Mem::W,
                    Width::I32 => Mem::Sw,
                    Width::U64 => Mem::X,
                };
                self.asm.put(load(m, 0, 0, 0));
            }
            Expr::Shared(w, p) => {
                self.expr(p);
                let wide = self.whole(*w);
                self.asm.put(load_acquire(wide, 0, 0));
                self.extend(*w);
            }
            Expr::Not(a) => {
                self.expr(a);
                self.asm.put(a64::cmp_imm(0, 0));
                self.asm.put(a64::cset(0, Cc::Eq));
            }
            Expr::Binary("&&" | "||", ..) => {
                let (no, end) = (self.asm.label(), self.asm.label());
                self.truth(e, no);
                self.asm.mov_imm(0, 1);
                self.asm.jump(end);
                self.asm.bind(no);
                self.asm.mov_imm(0, 0);
                self.asm.bind(end);
            }
            Expr::Binary(op, a, b) => {
                self.two(a, b);
                let logic = |op| a64::logic(op, false, 0, 0, 1, Shift::Lsl, 0);
                let word = match *op {
                    "+" => a64::add(0, 0, 1),
                    "-" => a64::sub(0, 0, 1),
                    "&" => logic(Logic::And),
                    "|" => logic(Logic::Orr),
                    "^" => logic(Logic::Eor),
                    "*" => a64::madd(false, 0, 0, 1, ZR),
                    "<<" => a64::shift_by(Shift::Lsl, 0, 0, 1),
                    ">>" => a64::shift_by(Shift::Lsr, 0, 0, 1),
                    "/" => a64::udiv(0, 0, 1),
                    "%" => {
                        self.asm.put(a64::udiv(X17, 0, 1));
                        a64::madd(true, 0, X17, 1, 0)
                    }
                    other => self.fail(other),
                };
                self.asm.put(word);
            }
            Expr::Call(name, args) => self.call(name, args),
        }
    }

    /// Goes on if `e`, made of `&&` and `||`, holds, and to `no` if not.
    fn truth(&mut self, e: &'a Expr, no: Label) {
        match e {
            Expr::Binary("&&", a, b) => {
                self.truth(a, no);
                self.truth(b, no);
            }
            Expr::Binary("||", a, b) => {
                let (other, yes) = (self.asm.label(), self.asm.label());
                self.truth(a, other);
                self.asm.jump(yes);
                self.asm.bind(other);
                self.truth(b, no);
                self.asm.bind(yes);
            }
            _ => self.unless(e, no),
        }
    }

    /// `x0` = what counts of it.
    fn extend(&mut self, w: Width) {
        let (signed, bits) = match w {
            Width::U8 => (false, 8),
            Width::U16 => (false, 16),
            Width::U32 => (false, 32),
            Width::I32 => (true, 32),
            Width::U64 => return,
        };
        self.asm.put(a64::extract(signed, 0, 0, 0, bits));
    }

    fn call(&mut self, name: &'a str, args: &'a [Expr]) {
        let before = self.used;
        if name == "invoke" {
            let [f, args @ ..] = args else { self.fail("invoke what?") };
            self.expr(f);
            let at = self.room(8, 8);
            self.local(false, 0, at);
            self.asm.put(mov(CHECKED, 0));
            super::check_target(self.rt, self.asm);
            self.pass(args);
            self.local(true, X17, at);
            self.asm.put(a64::blr(X17));
            self.used = before;
            return;
        }
        self.pass(args);
        let count = |w: &Self, n: usize| {
            if args.len() != n {
                w.fail(&format!("{name} has {n} arguments"));
            }
        };
        match name {
            // Where the part of the stack ends that is in use: ldr x0, [x18, #0x10]
            "stack_end" => {
                count(self, 0);
                self.asm.put(load(Mem::X, 0, 18, 0x10));
            }
            // x2 = what is there, x3 = whether it was written
            "swap" => {
                count(self, 2);
                self.asm.put(BARRIER);
                self.asm.put(load_exclusive(false, Order::Both, 2, 0));
                self.asm.put(store_exclusive(false, Order::Both, 3, 1, 0));
                self.asm.put(a64::again(3, 2));
                self.asm.put(BARRIER);
                self.asm.put(mov(0, 2));
            }
            "cas" => {
                count(self, 3);
                let other = self.asm.label();
                self.asm.put(a64::extract(false, 1, 1, 0, 32));
                self.asm.put(BARRIER);
                self.asm.put(load_exclusive(false, Order::Both, 3, 0));
                self.asm.put(a64::cmp(3, 1));
                self.asm.jump_if(Cc::Ne, other);
                self.asm.put(store_exclusive(false, Order::Both, 4, 2, 0));
                self.asm.put(a64::again(4, 4));
                self.asm.bind(other);
                self.asm.put(BARRIER);
                self.asm.put(mov(0, 3));
            }
            _ => {
                if let Some(f) = self.module.foreign.get(name) {
                    count(self, f.params);
                    super::call_windows(self.rt, self.asm, &f.library, name);
                    return self.extend(f.result);
                }
                match self.module.functions.get(name) {
                    Some(f) => count(self, f.params.len()),
                    None if OWN.contains(&name) => {}
                    None => self.fail(&format!("{name} is not known")),
                }
                used(self.rt).frames.entry(self.name.into()).or_default().1.insert(name.into());
                let l = routine(self.rt, name);
                self.asm.call(l);
            }
        }
    }

    /// Puts the arguments of a call where its function wants them.
    fn pass(&mut self, args: &'a [Expr]) {
        let used = self.used;
        let mut places = Vec::new();
        for a in args {
            if self.simple(a, None) {
                places.push(None);
                continue;
            }
            self.expr(a);
            let at = self.room(8, 8);
            self.local(false, 0, at);
            places.push(Some(at));
        }
        for (i, (a, at)) in args.iter().zip(&places).enumerate() {
            let r = if i < PASSED { i as u8 } else { X17 };
            match at {
                Some(at) => self.local(true, r, *at),
                None => {
                    self.simple(a, Some(r));
                }
            }
            if let Some(k) = i.checked_sub(PASSED) {
                let at = 8 * k as i64;
                self.asm.put(access(false, Mem::X, X17, SP, at));
                self.out = self.out.max(at + 8);
            }
        }
        self.used = used;
    }
}
