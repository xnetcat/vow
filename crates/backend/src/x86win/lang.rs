//! The language of `system.rt`, in which the runtime for Windows is written, and that for FreeBSD (`x86bsd/system.rt`), and its translation to
//! x86-64. That to ARM64 is in `arm64/lang.rs`.
//!
//! What a program asks of the system takes some hundred calls of the Windows API, with structs, buffers and
//! errors between them. In a list of instructions nobody would find a mistake in that, so it is a text in a
//! small language, which every build of a program for Windows translates: only the functions
//! that the program reaches.
//!
//! ```text
//! dll kernel32 { u32 WriteFile(file, from, count, written, overlapped); }
//! const EBADF = 9;
//! state seen[8];                         zeros that all threads share, by their address
//! fn write(number, from, count) {
//!     let written[8];                    bytes in the frame, by their address
//!     let file = u64[files + 8 * number];
//!     if file == 0 { return -EBADF; }
//!     if !WriteFile(file, from, count, written, 0) { return failure(); }
//!     return u32[written];
//! }
//! ```
//!
//! - Every value has 64 bits. `/`, `%`, `>>` and `below(a, b)` take them without a sign, `<`, `<=`, `>` and `>=` with one.
//! - `u8[p]`, `u16[p]`, `u32[p]`, `i32[p]` and `u64[p]` are what is in memory at the address `p`.
//! - `a && b` and `a || b` compute `b` only if `a` does not decide. They are 0 or 1, as `!a` is.
//! - `"text"` is the address of these bytes and a zero, `L"text"` that of UTF-16. `&name` is the address of a function.
//! - `u32` in front of a function of Windows says that only the low half of its result counts; `i32` that it has a sign;
//!   `u64` that all of it does.
//! - `swap(p, v)` and `cas(p, old, new)` change 32 bits at once and give what was there. What stands before one of them in the text happens before
//!   it for every thread, and what stands behind it after it.
//! - `shared` in front of a `u32[p]` or `u64[p]` is for what another thread may use at the same time without a lock: who reads what was written
//!   so also sees what was written before that. On x86-64 every access is like that.
//! - `kernel { 3 read(file, to, count); }` has system calls in place of functions, with their numbers, which stay the same on FreeBSD. Such a call is where it
//!   stands: `vfork` could not be in a function. If it fails it gives `failed(number)`, a function of the text.
//! - `invoke(f, a, ..)` calls the function at the address `f`, which Windows checks first (Control Flow Guard).
//! - `if` with a condition that is known to be 0 leaves nothing behind. `SOCKETS`, `LOCKS`, `TERMINAL`, `TERMINALS`, `LIBRARY` and `ARM64` are such
//!   constants: what the program has or is ([`Has`]).
//! - A function without a `return` gives 0. A constant is above its first use; functions are in any order.
//!
//! Functions here have the calling convention of Windows, so Windows can call them, too. The translation is the plainest there
//! is: every variable is in the frame, and an expression leaves its value in `rax`. It costs nothing that one would
//! notice beside a system call.

use super::{Step, Unwind};
use crate::check::Uses;
use crate::ra::{R10, R8, R9, RAX, RBP, RCX, RDI, RDX, RSI, RSP};
use crate::x86::{Asm, Label};
use crate::x86bsd;
use crate::x86c::touches;
use crate::x86opt::{alu_imm, based, enc, mov_r_imm, mov_r_rm, mov_rm_r, Rm, LEA};
use crate::x86rt::{pop, push};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use vow_ir::SysOp;

/// The bytes that each function takes on the stack, with the return address, and which others it calls.
pub(crate) type Frames = BTreeMap<String, (u64, BTreeSet<String>)>;

/// How much stack the function `name` takes with all that it calls. `known`: nothing at first.
pub(crate) fn deepest(frames: &Frames, name: &str, known: &mut BTreeMap<String, Option<u64>>) -> u64 {
    match known.get(name) {
        Some(Some(bytes)) => return *bytes,
        Some(None) => panic!("{name} of system.rt calls itself"),
        None => known.insert(name.into(), None),
    };
    let (frame, calls) = frames.get(name).unwrap_or_else(|| panic!("{name} is not in system.rt, or has no code"));
    let bytes = frame + calls.iter().map(|c| deepest(frames, c, known)).max().unwrap_or(0);
    known.insert(name.into(), Some(bytes));
    bytes
}

// What is another thing on each of the two systems.

fn frames(asm: &mut Asm) -> &mut Frames {
    if asm.bsd.is_some() {
        x86bsd::frames(asm)
    } else {
        &mut super::used(asm).frames
    }
}

fn routine(asm: &mut Asm, name: &str) -> Label {
    if asm.bsd.is_some() {
        x86bsd::routine(asm, name)
    } else {
        super::routine(asm, name)
    }
}

/// `r` = the address of a byte of the state.
fn state_at(asm: &mut Asm, r: u8, at: u64) {
    if asm.bsd.is_some() {
        x86bsd::state_at(asm, r, at);
    } else {
        super::state_at(asm, r, at);
    }
}

/// Whether `name` is something that the text uses and that is written in Rust.
fn is_own(asm: &Asm, name: &str) -> bool {
    if asm.bsd.is_some() {
        x86bsd::OWN.contains(&name)
    } else {
        super::OWN.contains(&name)
    }
}

/// The system call with this number, whose operands are where a function has them, as [`Writer::pass`] put them.
fn call_kernel(asm: &mut Asm, number: i64, params: usize) {
    let to = [RDI, RSI, RDX, R10, R8, R9];
    let from = [Rm::R(RCX), Rm::R(RDX), Rm::R(R8), Rm::R(R9), based(RSP, 32), based(RSP, 40)];
    to.into_iter().zip(from).take(params).for_each(|(r, m)| mov_r_rm(asm, r, m));
    mov_r_imm(asm, RAX, number, false);
    x86bsd::enter_kernel(asm);
    // The carry says that it failed, and `rax` has the number of the error.
    let fine = asm.label();
    asm.jcc(CC_AE, fine);
    mov_r_rm(asm, RCX, Rm::R(RAX));
    let failed = routine(asm, "failed");
    asm.call(failed);
    asm.bind(fine);
}

#[derive(Clone, Debug, PartialEq)]
enum Token {
    Name(String),
    Number(i64),
    Text(Vec<u8>),
    Sign(&'static str),
}

/// Longer ones first.
const SIGNS: [&str; 32] = [
    "&&", "||", "==", "!=", "<=", ">=", "<<", ">>", "+", "-", "*", "/", "%", "&", "|", "^", "~", "!", "<", ">", "=", "(", ")", "[", "]",
    "{", "}", ",", ";", ":", ".", "?",
];

fn tokens(text: &str) -> Vec<(Token, usize)> {
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let mut rest = line;
        loop {
            rest = rest.trim_start();
            if rest.is_empty() || rest.starts_with("//") {
                break;
            }
            let wide = rest.starts_with("L\"");
            let c = rest.as_bytes()[0];
            let word = rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '_').unwrap_or(rest.len());
            let (token, used) = if wide || c == b'"' {
                let start = 1 + usize::from(wide);
                let end = start + rest[start..].find('"').unwrap_or_else(|| panic!("line {}: a text without an end", n + 1));
                let text = rest[start..end].replace("\\n", "\n").replace("\\\\", "\\");
                let units = text.encode_utf16().chain([0]).flat_map(u16::to_le_bytes).collect();
                (Token::Text(if wide { units } else { [text.as_bytes(), &[0]].concat() }), end + 1)
            } else if rest.starts_with("'\\n'") {
                (Token::Number(b'\n'.into()), 4)
            } else if c == b'\'' {
                assert!(rest.as_bytes()[2] == b'\'', "line {}: one character", n + 1);
                (Token::Number(rest.as_bytes()[1].into()), 3)
            } else if c.is_ascii_digit() {
                let digits = rest[..word].replace('_', "");
                let value = match digits.strip_prefix("0x") {
                    Some(hex) => u64::from_str_radix(hex, 16).map(|v| v as i64).ok(),
                    None => digits.parse().ok(),
                };
                (Token::Number(value.unwrap_or_else(|| panic!("line {}: {digits}", n + 1))), word)
            } else if word > 0 {
                (Token::Name(rest[..word].into()), word)
            } else {
                let sign = SIGNS.iter().find(|s| rest.starts_with(**s)).unwrap_or_else(|| panic!("line {}: {rest}", n + 1));
                (Token::Sign(sign), sign.len())
            };
            out.push((token, n + 1));
            rest = &rest[used..];
        }
    }
    out
}

/// What of a word counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Width {
    U8,
    U16,
    U32,
    I32,
    U64,
}

impl Width {
    fn named(name: &str) -> Option<Width> {
        Some(match name {
            "u8" => Width::U8,
            "u16" => Width::U16,
            "u32" => Width::U32,
            "i32" => Width::I32,
            "u64" => Width::U64,
            _ => return None,
        })
    }
}

#[derive(Clone, Debug)]
pub(super) enum Expr {
    Number(i64),
    Name(String),
    Text(Vec<u8>),
    /// The address of a function.
    Function(String),
    Load(Width, Box<Expr>),
    /// The same for what other threads use without a lock.
    Shared(Width, Box<Expr>),
    Not(Box<Expr>),
    Binary(&'static str, Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
}

#[derive(Clone, Debug)]
pub(super) enum Statement {
    Let(String, Expr),
    Bytes(String, i64),
    Set(String, Expr),
    Store(Width, Expr, Expr),
    Publish(Width, Expr, Expr),
    If(Expr, Vec<Statement>, Vec<Statement>),
    While(Expr, Vec<Statement>),
    Break,
    Continue,
    Return(Option<Expr>),
    Do(Expr),
}

pub(super) struct Function {
    pub(super) params: Vec<String>,
    pub(super) body: Vec<Statement>,
    pub(super) line: usize,
}

/// A function of a library of Windows, or a system call of FreeBSD.
pub(super) struct Foreign {
    pub(super) library: String,
    number: Option<i64>,
    pub(super) result: Width,
    pub(super) params: usize,
}

/// `system.rt`, read.
pub(crate) struct Module {
    constants: HashMap<String, i64>,
    /// Where each piece of the state is.
    state: HashMap<String, u64>,
    pub(crate) state_size: u64,
    pub(super) foreign: HashMap<String, Foreign>,
    pub(super) functions: HashMap<String, Function>,
    #[cfg(test)]
    translated: std::cell::OnceCell<super::arm64::machine::Code>,
}

struct Parser {
    tokens: Vec<(Token, usize)>,
    at: usize,
    module: Module,
}

/// How tightly each operator binds.
const LEVELS: [&[&str]; 9] = [&["||"], &["&&"], &["==", "!="], &["<", "<=", ">", ">="], &["|"], &["^"], &["&"], &["<<", ">>"], &["+", "-"]];

impl Parser {
    fn line(&self) -> usize {
        self.tokens[self.at.min(self.tokens.len() - 1)].1
    }

    fn fail(&self, what: &str) -> ! {
        panic!("system.rt:{}: {what}, not {:?}", self.line(), self.tokens.get(self.at).map(|t| &t.0))
    }

    fn is(&mut self, sign: &str) -> bool {
        let here = matches!(self.tokens.get(self.at), Some((Token::Sign(s), _)) if *s == sign);
        self.at += usize::from(here);
        here
    }

    fn want(&mut self, sign: &str) {
        if !self.is(sign) {
            self.fail(sign);
        }
    }

    fn word(&mut self, word: &str) -> bool {
        let here = matches!(self.tokens.get(self.at), Some((Token::Name(n), _)) if n == word);
        self.at += usize::from(here);
        here
    }

    fn name(&mut self) -> String {
        let Some((Token::Name(n), _)) = self.tokens.get(self.at) else { self.fail("a name") };
        self.at += 1;
        n.clone()
    }

    fn width(&mut self) -> Option<Width> {
        let Some((Token::Name(n), _)) = self.tokens.get(self.at) else { return None };
        let w = Width::named(n)?;
        self.at += 1;
        Some(w)
    }

    fn list(&mut self) -> Vec<String> {
        self.want("(");
        let mut names = Vec::new();
        while !self.is(")") {
            names.push(self.name());
            if !self.is(",") {
                self.want(")");
                break;
            }
        }
        names
    }

    /// The name of something new. A second one would take the place of the first from there on, and what is above keeps the first.
    fn new_name(&mut self) -> String {
        let line = self.line();
        let name = self.name();
        let m = &self.module;
        let known = m.constants.contains_key(&name)
            || m.state.contains_key(&name)
            || m.functions.contains_key(&name)
            || m.foreign.contains_key(&name);
        assert!(!known, "system.rt:{line}: {name} is there twice");
        name
    }

    fn items(&mut self) {
        while self.at < self.tokens.len() {
            let line = self.line();
            if self.word("dll") {
                let library = self.name();
                self.want("{");
                while !self.is("}") {
                    let result = self.width().unwrap_or_else(|| self.fail("what counts of the result"));
                    let name = self.new_name();
                    let params = self.list().len();
                    self.want(";");
                    self.module.foreign.insert(name, Foreign { library: format!("{library}.dll"), number: None, result, params });
                }
            } else if self.word("kernel") {
                self.want("{");
                while !self.is("}") {
                    let number = Some(self.constant());
                    let name = self.new_name();
                    let params = self.list().len();
                    self.want(";");
                    self.module.foreign.insert(name, Foreign { library: String::new(), number, result: Width::U64, params });
                }
            } else if self.word("const") {
                let name = self.new_name();
                self.want("=");
                let value = self.constant();
                self.want(";");
                self.module.constants.insert(name, value);
            } else if self.word("state") {
                let name = self.new_name();
                self.want("[");
                let size = self.constant();
                self.want("]");
                self.want(";");
                let at = self.module.state_size;
                self.module.state.insert(name, at);
                self.module.state_size = (at + size as u64).next_multiple_of(16);
            } else if self.word("fn") {
                let name = self.new_name();
                let params = self.list();
                let body = self.block();
                self.module.functions.insert(name, Function { params, body, line });
            } else {
                self.fail("`dll`, `kernel`, `const`, `state` or `fn`");
            }
        }
    }

    fn constant(&mut self) -> i64 {
        match self.expr(0) {
            Expr::Number(n) => n,
            other => panic!("system.rt:{}: {other:?} is no constant", self.line()),
        }
    }

    fn block(&mut self) -> Vec<Statement> {
        self.want("{");
        let mut out = Vec::new();
        while !self.is("}") {
            out.push(self.statement());
        }
        out
    }

    fn statement(&mut self) -> Statement {
        if self.word("if") {
            let cond = self.expr(0);
            let then = self.block();
            let other = if !self.word("else") {
                Vec::new()
            } else if matches!(self.tokens.get(self.at), Some((Token::Name(n), _)) if n == "if") {
                vec![self.statement()]
            } else {
                self.block()
            };
            return Statement::If(cond, then, other);
        }
        if self.word("while") {
            let cond = self.expr(0);
            return Statement::While(cond, self.block());
        }
        let s = if self.word("let") {
            let name = self.name();
            if self.is("[") {
                let size = self.constant();
                self.want("]");
                Statement::Bytes(name, size)
            } else {
                self.want("=");
                Statement::Let(name, self.expr(0))
            }
        } else if self.word("break") {
            Statement::Break
        } else if self.word("continue") {
            Statement::Continue
        } else if self.word("return") {
            let empty = matches!(self.tokens.get(self.at), Some((Token::Sign(";"), _)));
            Statement::Return(if empty { None } else { Some(self.expr(0)) })
        } else {
            let to = self.expr(0);
            match (self.is("="), to) {
                (true, Expr::Name(n)) => Statement::Set(n, self.expr(0)),
                (true, Expr::Load(w, p)) => Statement::Store(w, *p, self.expr(0)),
                (true, Expr::Shared(w, p)) => Statement::Publish(w, *p, self.expr(0)),
                (false, e @ Expr::Call(..)) => Statement::Do(e),
                _ => self.fail("a statement"),
            }
        };
        self.want(";");
        s
    }

    fn expr(&mut self, level: usize) -> Expr {
        if level == LEVELS.len() {
            return self.product();
        }
        let mut a = self.expr(level + 1);
        while let Some(op) = LEVELS[level].iter().find(|op| self.is(op)) {
            let b = self.expr(level + 1);
            a = binary(op, a, b);
        }
        a
    }

    fn product(&mut self) -> Expr {
        let mut a = self.unary();
        while let Some(op) = ["*", "/", "%"].into_iter().find(|op| self.is(op)) {
            let b = self.unary();
            a = binary(op, a, b);
        }
        a
    }

    fn unary(&mut self) -> Expr {
        if self.is("-") {
            let a = self.unary();
            return binary("-", Expr::Number(0), a);
        }
        if self.is("~") {
            let a = self.unary();
            return binary("^", a, Expr::Number(-1));
        }
        if self.is("!") {
            return match self.unary() {
                Expr::Number(n) => Expr::Number((n == 0).into()),
                a => Expr::Not(Box::new(a)),
            };
        }
        if self.is("&") {
            return Expr::Function(self.name());
        }
        if self.is("(") {
            let a = self.expr(0);
            self.want(")");
            return a;
        }
        let shared = self.word("shared");
        if let Some(w) = self.width() {
            self.want("[");
            let p = Box::new(self.expr(0));
            self.want("]");
            return if shared { Expr::Shared(w, p) } else { Expr::Load(w, p) };
        }
        if shared {
            self.fail("`u32[..]` or `u64[..]`");
        }
        match self.tokens.get(self.at).cloned() {
            Some((Token::Number(n), _)) => {
                self.at += 1;
                Expr::Number(n)
            }
            Some((Token::Text(t), _)) => {
                self.at += 1;
                Expr::Text(t)
            }
            _ => {
                let name = self.name();
                if !self.is("(") {
                    return self.module.constants.get(&name).map_or(Expr::Name(name), |n| Expr::Number(*n));
                }
                let mut args = Vec::new();
                while !self.is(")") {
                    args.push(self.expr(0));
                    if !self.is(",") {
                        self.want(")");
                        break;
                    }
                }
                Expr::Call(name, args)
            }
        }
    }
}

/// `a op b`, computed here if both are known.
fn binary(op: &'static str, a: Expr, b: Expr) -> Expr {
    if let ("&&", Expr::Number(0)) = (op, &a) {
        return a;
    }
    if let (Expr::Number(x), Expr::Number(y)) = (&a, &b) {
        let (x, y) = (*x, *y);
        let value = match op {
            "+" => x.wrapping_add(y),
            "-" => x.wrapping_sub(y),
            "*" => x.wrapping_mul(y),
            "&" => x & y,
            "|" => x | y,
            "^" => x ^ y,
            "<<" => x << y,
            ">>" => ((x as u64) >> y) as i64,
            "/" => (x as u64 / y as u64) as i64,
            _ => return Expr::Binary(op, Box::new(a), Box::new(b)),
        };
        return Expr::Number(value);
    }
    Expr::Binary(op, Box::new(a), Box::new(b))
}

/// What a program uses that functions for every program have to know.
#[derive(Clone, Copy)]
pub(crate) struct Has {
    pub sockets: bool,
    pub locks: bool,
    /// Whether it may hold the console that it has.
    pub terminal: bool,
    /// Whether it makes some for others.
    pub terminals: bool,
    /// The code is one of a library in the process of somebody else.
    pub library: bool,
    /// It is for ARM64.
    pub arm64: bool,
}

impl Has {
    /// For a program for x86-64 that uses these things, or a library.
    pub(super) fn of(uses: &Uses, library: bool) -> Has {
        Has {
            sockets: uses.has_sys(SysOp::Socket) || uses.has_sys(SysOp::Pipe),
            locks: uses.has_sys(SysOp::Lock),
            terminal: uses.holds(),
            terminals: uses.has_sys(SysOp::Pty),
            library,
            arm64: false,
        }
    }
}

#[cfg(test)]
impl Module {
    /// All of it for ARM64.
    pub(super) fn translated(&self) -> &super::arm64::machine::Code {
        self.translated.get_or_init(|| super::arm64::machine::Code::of(self))
    }
}

#[cfg(test)]
impl Has {
    pub(crate) const ALL: Has = Has { sockets: true, locks: true, terminal: true, terminals: true, library: false, arm64: false };
    pub(crate) const NOTHING: Has = Has { sockets: false, locks: false, terminal: false, terminals: false, library: false, arm64: false };
}

impl Module {
    /// # Panics
    ///
    /// If `text` is not in the language: it is a part of the compiler, and a test reads all of it.
    pub(crate) fn read(text: &str, has: Has) -> Module {
        let module = Module {
            constants: HashMap::from([
                ("SOCKETS".into(), has.sockets.into()),
                ("LOCKS".into(), has.locks.into()),
                ("TERMINAL".into(), has.terminal.into()),
                ("TERMINALS".into(), has.terminals.into()),
                ("LIBRARY".into(), has.library.into()),
                ("ARM64".into(), has.arm64.into()),
            ]),
            state: HashMap::new(),
            state_size: 0,
            foreign: HashMap::new(),
            functions: HashMap::new(),
            #[cfg(test)]
            translated: std::cell::OnceCell::new(),
        };
        let mut parser = Parser { tokens: tokens(text), at: 0, module };
        parser.items();
        parser.module
    }

    pub(crate) fn state(&self, name: &str) -> u64 {
        self.state_of(name).unwrap_or_else(|| panic!("system.rt has no state {name}"))
    }

    pub(super) fn state_of(&self, name: &str) -> Option<u64> {
        self.state.get(name).copied()
    }

    /// The functions, in the order of their names.
    pub(crate) fn names(&self) -> Vec<String> {
        let mut names: Vec<String> = self.functions.keys().cloned().collect();
        names.sort();
        names
    }

    /// Appends the code of the function `name`, whose label is bound.
    pub(crate) fn translate(&self, asm: &mut Asm, name: &str) {
        let f = self.functions.get(name).unwrap_or_else(|| panic!("system.rt has no function {name}"));
        // The size of the frame is known behind the code that uses it, so it is written twice, first into nothing.
        // Labels and references that this makes are its own, but not what it asks for.
        let mut nowhere = Asm::default();
        nowhere.labels(asm.label_count());
        (nowhere.windows, nowhere.bsd) = (asm.windows.take(), asm.bsd.take());
        let (frame, _) = Writer::new(self, &mut nowhere, f, name).function();
        (asm.windows, asm.bsd) = (nowhere.windows.take(), nowhere.bsd.take());
        let start = asm.code.len();
        push(asm, RBP);
        let pushed = (asm.code.len() - start) as u8;
        mov_r_rm(asm, RBP, Rm::R(RSP));
        let framed = (asm.code.len() - start) as u8;
        asm.bytes(&touches(frame));
        alu_imm(asm, 5, Rm::R(RSP), frame);
        let (again, end) = Writer::new(self, asm, f, name).function();
        assert_eq!(frame, again);
        // What is pushed, too.
        frames(asm).entry(name.into()).or_default().0 = frame as u64 + 16;
        if asm.bsd.is_some() {
            // Nothing there reads how the stack is unwound.
            return;
        }
        super::used(asm).unwind.push(Unwind { start, end, steps: vec![(pushed, Step::Push(RBP)), (framed, Step::Frame)], guard: false });
    }
}

#[derive(Clone, Copy)]
enum Place {
    Word(i32),
    Bytes(i32),
}

/// The translation of one function.
struct Writer<'a, 'b> {
    module: &'a Module,
    asm: &'b mut Asm,
    function: &'a Function,
    name: &'a str,
    /// The names that can be seen, the innermost last.
    names: Vec<(&'a str, Place)>,
    /// The bytes of the frame below `rbp` in use, and the most that were.
    used: i32,
    most: i32,
    /// The bytes that calls need for arguments, at `rsp`.
    out: i32,
    /// Where `continue` and `break` go.
    loops: Vec<(Label, Label)>,
    texts: Vec<(Label, &'a [u8])>,
    end: Label,
}

const CC_B: u8 = 0x2;
const CC_AE: u8 = 0x3;
const CC_E: u8 = 0x4;
const CC_NE: u8 = 0x5;
const PASSED: [u8; 4] = [RCX, RDX, R8, R9];

impl<'a, 'b> Writer<'a, 'b> {
    fn new(module: &'a Module, asm: &'b mut Asm, function: &'a Function, name: &'a str) -> Writer<'a, 'b> {
        let end = asm.label();
        let (names, loops, texts) = (Vec::new(), Vec::new(), Vec::new());
        Writer { module, asm, function, name, names, used: 0, most: 0, out: 32, loops, texts, end }
    }

    fn fail(&self, what: &str) -> ! {
        panic!("system.rt:{}: in {}: {what}", self.function.line, self.name)
    }

    /// The function behind its prologue. Returns the size of its frame, and where its instructions end.
    fn function(mut self) -> (i32, usize) {
        for (i, p) in (0..).zip(&self.function.params) {
            let at = self.room(8, 8);
            let to = based(RBP, at);
            match PASSED.get(i as usize) {
                Some(r) => mov_rm_r(self.asm, to, *r),
                None => {
                    // Above rbp are its old value and the return address.
                    mov_r_rm(self.asm, RAX, based(RBP, 16 + 8 * i));
                    mov_rm_r(self.asm, to, RAX);
                }
            }
            self.names.push((p, Place::Word(at)));
        }
        self.block(&self.function.body);
        mov_r_imm(self.asm, RAX, 0, false);
        self.asm.bind(self.end);
        // As the unwinder knows the end of a function.
        let frame = (self.most + self.out + 15) & -16;
        alu_imm(self.asm, 0, Rm::R(RSP), frame);
        pop(self.asm, RBP);
        self.asm.bytes(&[0xC3]);
        let end = self.asm.code.len();
        for (l, text) in std::mem::take(&mut self.texts) {
            while !self.asm.code.len().is_multiple_of(2) {
                self.asm.bytes(&[0xCC]);
            }
            self.asm.bind(l);
            self.asm.bytes(text);
        }
        (frame, end)
    }

    /// `size` bytes of the frame, by their distance from `rbp`.
    fn room(&mut self, size: i32, align: i32) -> i32 {
        self.used = (self.used + size + align - 1) & -align;
        self.most = self.most.max(self.used);
        -self.used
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
                mov_rm_r(self.asm, based(RBP, at), RAX);
                self.names.push((name, Place::Word(at)));
            }
            Statement::Bytes(name, size) => {
                let at = self.room(*size as i32, 16);
                self.names.push((name, Place::Bytes(at)));
            }
            Statement::Set(name, e) => {
                let Some(Place::Word(at)) = self.place(name) else { self.fail(&format!("{name} is no variable")) };
                self.expr(e);
                mov_rm_r(self.asm, based(RBP, at), RAX);
            }
            Statement::Store(w, p, e) | Statement::Publish(w, p, e) => {
                self.two(p, e);
                // The address is in rax and the value in rcx.
                let to = based(RAX, 0);
                match w {
                    Width::U8 => enc(self.asm, false, true, &[0x88], RCX, to),
                    Width::U16 => {
                        self.asm.bytes(&[0x66]);
                        enc(self.asm, false, false, &[0x89], RCX, to);
                    }
                    Width::U32 | Width::I32 => enc(self.asm, false, false, &[0x89], RCX, to),
                    Width::U64 => mov_rm_r(self.asm, to, RCX),
                }
            }
            Statement::If(Expr::Number(0), _, other) => self.block(other),
            Statement::If(cond, then, other) => {
                let (no, end) = (self.asm.label(), self.asm.label());
                self.unless(cond, no);
                self.block(then);
                if !other.is_empty() {
                    self.asm.jmp(end);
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
                self.asm.jmp(top);
                self.asm.bind(end);
            }
            Statement::Break | Statement::Continue => {
                let Some((top, end)) = self.loops.last().copied() else { self.fail("no loop is around it") };
                self.asm.jmp(if matches!(s, Statement::Break) { end } else { top });
            }
            Statement::Return(e) => {
                match e {
                    Some(e) => self.expr(e),
                    None => mov_r_imm(self.asm, RAX, 0, false),
                }
                self.asm.jmp(self.end);
            }
            Statement::Do(e) => self.expr(e),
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
                self.test();
                self.asm.jcc(CC_NE, no);
            }
            _ => {
                if let Some(cc) = self.compare(cond) {
                    // The other condition.
                    return self.asm.jcc(cc ^ 1, no);
                }
                self.expr(cond);
                self.test();
                self.asm.jcc(CC_E, no);
            }
        }
    }

    fn test(&mut self) {
        enc(self.asm, true, false, &[0x85], RAX, Rm::R(RAX));
    }

    /// If `e` is a comparison: sets the flags, and says under which condition it holds.
    fn compare(&mut self, e: &'a Expr) -> Option<u8> {
        let (cc, a, b) = match e {
            Expr::Binary(op, a, b) => {
                let cc = match *op {
                    "==" => CC_E,
                    "!=" => CC_NE,
                    "<" => 0xC,
                    ">=" => 0xD,
                    "<=" => 0xE,
                    ">" => 0xF,
                    _ => return None,
                };
                (cc, &**a, &**b)
            }
            Expr::Call(name, args) if name == "below" => (CC_B, &args[0], &args[1]),
            _ => return None,
        };
        self.two(a, b);
        enc(self.asm, true, false, &[0x3B], RAX, Rm::R(RCX));
        Some(cc)
    }

    /// `rax` = the first, `rcx` = the second.
    fn two(&mut self, a: &'a Expr, b: &'a Expr) {
        if self.simple(b, None) {
            self.expr(a);
            self.simple(b, Some(RCX));
            return;
        }
        let used = self.used;
        self.expr(a);
        let at = self.room(8, 8);
        mov_rm_r(self.asm, based(RBP, at), RAX);
        self.expr(b);
        mov_r_rm(self.asm, RCX, Rm::R(RAX));
        mov_r_rm(self.asm, RAX, based(RBP, at));
        self.used = used;
    }

    /// Whether one instruction puts `e` into a register, and does it if `to` says which.
    fn simple(&mut self, e: &'a Expr, to: Option<u8>) -> bool {
        match e {
            Expr::Number(n) => {
                if let Some(r) = to {
                    mov_r_imm(self.asm, r, *n, false);
                }
            }
            Expr::Name(name) => match (self.place(name), to) {
                (Some(_), None) => {}
                (Some(Place::Word(at)), Some(r)) => mov_r_rm(self.asm, r, based(RBP, at)),
                (Some(Place::Bytes(at)), Some(r)) => enc(self.asm, true, false, &[LEA], r, based(RBP, at)),
                (None, _) => {
                    let Some(at) = self.module.state.get(name) else { self.fail(&format!("{name} is not known")) };
                    if let Some(r) = to {
                        state_at(self.asm, r, *at);
                    }
                }
            },
            _ => return false,
        }
        true
    }

    fn expr(&mut self, e: &'a Expr) {
        if self.simple(e, Some(RAX)) {
            return;
        }
        if let Some(cc) = self.compare(e) {
            enc(self.asm, false, true, &[0x0F, 0x90 | cc], 0, Rm::R(RAX)); // setcc
            return enc(self.asm, false, false, &[0x0F, 0xB6], RAX, Rm::R(RAX)); // movzx
        }
        match e {
            Expr::Number(_) | Expr::Name(_) => unreachable!("it is simple"),
            Expr::Text(t) => {
                let l = self.asm.label();
                self.texts.push((l, t));
                self.asm.address_of(RAX, l);
            }
            Expr::Function(name) => {
                let l = if self.asm.bsd.is_some() { routine(self.asm, name) } else { super::called_by_windows(self.asm, name) };
                self.asm.address_of(RAX, l);
            }
            Expr::Load(w, p) | Expr::Shared(w, p) => {
                self.expr(p);
                self.extend(*w, based(RAX, 0));
            }
            Expr::Not(a) => {
                self.expr(a);
                self.test();
                enc(self.asm, false, true, &[0x0F, 0x94], 0, Rm::R(RAX)); // sete
                enc(self.asm, false, false, &[0x0F, 0xB6], RAX, Rm::R(RAX));
            }
            Expr::Binary("&&" | "||", ..) => {
                let (no, end) = (self.asm.label(), self.asm.label());
                self.truth(e, no);
                mov_r_imm(self.asm, RAX, 1, false);
                self.asm.jmp(end);
                self.asm.bind(no);
                mov_r_imm(self.asm, RAX, 0, false);
                self.asm.bind(end);
            }
            Expr::Binary(op, a, b) => {
                self.two(a, b);
                let (rax, rcx) = (RAX, Rm::R(RCX));
                match *op {
                    "+" => enc(self.asm, true, false, &[0x03], rax, rcx),
                    "-" => enc(self.asm, true, false, &[0x2B], rax, rcx),
                    "&" => enc(self.asm, true, false, &[0x23], rax, rcx),
                    "|" => enc(self.asm, true, false, &[0x0B], rax, rcx),
                    "^" => enc(self.asm, true, false, &[0x33], rax, rcx),
                    "*" => enc(self.asm, true, false, &[0x0F, 0xAF], rax, rcx),
                    "<<" => enc(self.asm, true, false, &[0xD3], 4, Rm::R(RAX)),
                    ">>" => enc(self.asm, true, false, &[0xD3], 5, Rm::R(RAX)),
                    "/" | "%" => {
                        mov_r_imm(self.asm, RDX, 0, false);
                        enc(self.asm, true, false, &[0xF7], 6, rcx); // div
                        if *op == "%" {
                            mov_r_rm(self.asm, RAX, Rm::R(RDX));
                        }
                    }
                    other => self.fail(other),
                }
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
                self.asm.jmp(yes);
                self.asm.bind(other);
                self.truth(b, no);
                self.asm.bind(yes);
            }
            _ => self.unless(e, no),
        }
    }

    /// `rax` = what counts of `from`.
    fn extend(&mut self, w: Width, from: Rm) {
        match w {
            Width::U8 => enc(self.asm, false, true, &[0x0F, 0xB6], RAX, from),
            Width::U16 => enc(self.asm, false, false, &[0x0F, 0xB7], RAX, from),
            Width::U32 => enc(self.asm, false, false, &[0x8B], RAX, from),
            Width::I32 => enc(self.asm, true, false, &[0x63], RAX, from),
            Width::U64 => enc(self.asm, true, false, &[0x8B], RAX, from),
        }
    }

    fn call(&mut self, name: &'a str, args: &'a [Expr]) {
        let used = self.used;
        if name == "invoke" {
            let [f, args @ ..] = args else { self.fail("invoke what?") };
            self.expr(f);
            let at = self.room(8, 8);
            mov_rm_r(self.asm, based(RBP, at), RAX);
            mov_r_rm(self.asm, RCX, Rm::R(RAX));
            super::check_target(self.asm);
            self.pass(args);
            enc(self.asm, false, false, &[0xFF], 2, based(RBP, at));
            self.used = used;
            return;
        }
        self.pass(args);
        let count = |w: &Self, n: usize| {
            if args.len() != n {
                w.fail(&format!("{name} has {n} arguments"));
            }
        };
        match name {
            // Where the part of the stack ends that is in use: mov rax, gs:[0x10]
            "stack_end" => {
                count(self, 0);
                self.asm.bytes(&[0x65, 0x48, 0x8B, 0x04, 0x25, 0x10, 0, 0, 0]);
            }
            "swap" => {
                count(self, 2);
                enc(self.asm, false, false, &[0x87], RDX, based(RCX, 0)); // xchg [rcx], edx
                enc(self.asm, false, false, &[0x8B], RAX, Rm::R(RDX));
            }
            "cas" => {
                count(self, 3);
                enc(self.asm, false, false, &[0x8B], RAX, Rm::R(RDX));
                self.asm.bytes(&[0xF0]);
                enc(self.asm, false, false, &[0x0F, 0xB1], R8, based(RCX, 0)); // lock cmpxchg [rcx], r8d
            }
            _ => {
                if let Some(f) = self.module.foreign.get(name) {
                    count(self, f.params);
                    if let Some(number) = f.number {
                        frames(self.asm).entry(self.name.into()).or_default().1.insert("failed".into());
                        return call_kernel(self.asm, number, f.params);
                    }
                    super::call_windows(self.asm, &f.library, name);
                    return self.extend(f.result, Rm::R(RAX));
                }
                match self.module.functions.get(name) {
                    Some(f) => count(self, f.params.len()),
                    None if is_own(self.asm, name) => {}
                    None => self.fail(&format!("{name} is not known")),
                }
                frames(self.asm).entry(self.name.into()).or_default().1.insert(name.into());
                let l = routine(self.asm, name);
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
            mov_rm_r(self.asm, based(RBP, at), RAX);
            places.push(Some(at));
        }
        // Those on the stack first, since they go through rax.
        for (i, (a, at)) in args.iter().zip(&places).enumerate().rev() {
            let r = PASSED.get(i).copied().unwrap_or(RAX);
            match at {
                Some(at) => mov_r_rm(self.asm, r, based(RBP, *at)),
                None => {
                    self.simple(a, Some(r));
                }
            }
            if i >= 4 {
                mov_rm_r(self.asm, based(RSP, 8 * i as i32), RAX);
                self.out = self.out.max(8 * i as i32 + 8);
            }
        }
        self.used = used;
    }
}
