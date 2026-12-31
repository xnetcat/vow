//! A WebAssembly machine for modules with threads (`wasmpar.rs`) that finds data races.
//!
//! A test that runs a module in an engine cannot see that an instruction should have been atomic:
//! on x86-64 an ordinary store is nearly as good, and the thread that would see the
//! difference on another processor sees none here. This machine goes by the rule of the memory
//! model instead. Two accesses to the same byte by two threads, one of which writes and not both
//! of which are atomic, need an order: the first *happens before* the second when a chain of steps
//! leads from it to the other, each the order in one thread or an atomic read that saw an
//! atomic write. Without one it is a race, and the machine stops. A program without races behaves
//! as if the instructions of all threads happened one after the other, and that is how they run here,
//! in an order that a seed chooses.
//!
//! More is refused than the rule says: an atomic access of another size than the last write, and an
//! access to memory that another thread asked for without an order after that. Starting a thread and
//! waking one give no order, since hosts promise none.
//!
//! As in some engines, a thread does not hear that another one has made the memory larger: what it knows is the size at the
//! start until it executes a `memory.grow` itself, and an access beyond that ends the run as a race does. The word by which
//! the runtime notices orders nothing here, so that no race can hide behind it.
//!
//! [`Module::atomics`] and [`Module::weaken`] are for the test of the tests: they make an atomic
//! instruction an ordinary one, or leave a notification out.

#![allow(dead_code)]

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;

/// An instruction: the opcode, with the prefix as its high byte, and what follows it.
#[derive(Clone, Copy, Debug)]
struct Ins {
    op: u16,
    a: u32,
    b: u64,
}

const ATOMIC: u16 = 0xFE00;
/// An atomic instruction that was made an ordinary one.
const WEAK: u16 = 0xFB00;
const SIMD: u16 = 0xFD00;
const BULK: u16 = 0xFC00;
const NOP: u16 = 0x01;
/// The word of `wasmpar.rs` that counts how often the memory became larger.
const GROWN: usize = 16;

#[derive(Clone)]
struct Function {
    params: usize,
    results: usize,
    locals: usize,
    code: Vec<Ins>,
}

#[derive(Clone)]
pub struct Module {
    types: Vec<(usize, usize)>,
    /// Imported functions, `module.name` with the numbers of their parameters and results.
    imports: Vec<(String, usize, usize)>,
    /// Imported globals, then the others with their values.
    imported_globals: Vec<String>,
    globals: Vec<u128>,
    functions: Vec<Function>,
    exports: HashMap<String, u32>,
    start: Option<u32>,
    data: Vec<Vec<u8>>,
    pub base: usize,
    initial: usize,
    tables: Vec<Vec<u32>>,
    /// The constants of vector instructions, and the lanes that they choose.
    vectors: Vec<u128>,
}

struct Reader<'a> {
    b: &'a [u8],
    i: usize,
}

impl Reader<'_> {
    fn byte(&mut self) -> u8 {
        self.i += 1;
        self.b[self.i - 1]
    }

    fn uleb(&mut self) -> u64 {
        let (mut x, mut shift) = (0, 0);
        loop {
            let b = self.byte();
            x |= u64::from(b & 127) << shift;
            shift += 7;
            if b < 128 {
                return x;
            }
        }
    }

    fn sleb(&mut self) -> i64 {
        let (mut x, mut shift) = (0i64, 0);
        loop {
            let b = self.byte();
            x |= i64::from(b & 127) << shift;
            shift += 7;
            if b < 128 {
                return if shift < 64 && b & 64 != 0 { x | -1 << shift } else { x };
            }
        }
    }

    fn bytes(&mut self) -> &[u8] {
        let n = self.uleb() as usize;
        self.i += n;
        &self.b[self.i - n..self.i]
    }

    fn name(&mut self) -> String {
        String::from_utf8(self.bytes().to_vec()).expect("a name")
    }
}

impl Module {
    pub fn new(wasm: &[u8]) -> Module {
        let mut m = Module {
            types: vec![],
            imports: vec![],
            imported_globals: vec![],
            globals: vec![],
            functions: vec![],
            exports: HashMap::new(),
            start: None,
            data: vec![],
            base: usize::MAX,
            initial: 0,
            tables: vec![],
            vectors: vec![],
        };
        let mut types = Vec::new();
        let mut r = Reader { b: wasm, i: 8 };
        while r.i < wasm.len() {
            let id = r.byte();
            let mut s = Reader { b: r.bytes(), i: 0 };
            let s = &mut s;
            match id {
                0 => {
                    if s.name() == "vow.threads" {
                        let text = String::from_utf8(s.b[s.i..].to_vec()).expect("text");
                        let number = |key: &str| {
                            let rest = &text[text.find(key).expect("the key") + key.len() + 2..];
                            rest[..rest.find([',', '}']).unwrap()].parse::<usize>().expect("a number")
                        };
                        (m.base, m.initial) = (number("base"), number("initial"));
                    }
                }
                1 => {
                    for _ in 0..s.uleb() {
                        assert_eq!(s.byte(), 0x60);
                        m.types.push((s.bytes().len(), s.bytes().len()));
                    }
                }
                2 => {
                    for _ in 0..s.uleb() {
                        let name = format!("{}.{}", s.name(), s.name());
                        match s.byte() {
                            0 => {
                                let (params, results) = m.types[s.uleb() as usize];
                                m.imports.push((name, params, results));
                            }
                            2 => {
                                assert_eq!(s.byte(), 3, "a shared memory");
                                s.uleb();
                                s.uleb();
                            }
                            3 => {
                                s.byte();
                                s.byte();
                                m.imported_globals.push(name);
                            }
                            kind => panic!("an import of kind {kind}"),
                        }
                    }
                }
                3 => types = (0..s.uleb()).map(|_| s.uleb() as usize).collect(),
                6 => {
                    for _ in 0..s.uleb() {
                        s.byte();
                        s.byte();
                        let value = match s.byte() {
                            0x41 => s.sleb() as u32 as u128,
                            0x42 => s.sleb() as u64 as u128,
                            op @ (0x43 | 0x44) => (0..if op == 0x43 { 4 } else { 8 }).fold(0, |x, i| x | u128::from(s.byte()) << (8 * i)),
                            0xFD => {
                                assert_eq!(s.byte(), 0x0C);
                                (0..16).fold(0, |x, i| x | u128::from(s.byte()) << (8 * i))
                            }
                            op => panic!("a global with {op:#x}"),
                        };
                        assert_eq!(s.byte(), 0x0B);
                        m.globals.push(value);
                    }
                }
                7 => {
                    for _ in 0..s.uleb() {
                        let (name, kind, index) = (s.name(), s.byte(), s.uleb());
                        if kind == 0 {
                            m.exports.insert(name, index as u32);
                        }
                    }
                }
                8 => m.start = Some(s.uleb() as u32),
                10 => {
                    assert_eq!(s.uleb() as usize, types.len(), "a body for each function");
                    for ty in &types {
                        let mut body = Reader { b: s.bytes(), i: 0 };
                        let f = m.function(&mut body, *ty);
                        m.functions.push(f);
                    }
                }
                11 => {
                    for _ in 0..s.uleb() {
                        assert_eq!(s.byte(), 1, "passive data");
                        let bytes = s.bytes().to_vec();
                        m.data.push(bytes);
                    }
                }
                12 => {}
                id => panic!("a section with number {id}"),
            }
        }
        assert!(m.base != usize::MAX, "a module with threads");
        m
    }

    fn function(&mut self, r: &mut Reader, ty: usize) -> Function {
        let (params, results) = self.types[ty];
        let mut locals = params;
        for _ in 0..r.uleb() {
            locals += r.uleb() as usize;
            r.byte();
        }
        let mut code = Vec::new();
        // The blocks around the next instruction: where they begin, and their `else`.
        let mut open: Vec<usize> = vec![];
        while r.i < r.b.len() {
            let mut op = u16::from(r.byte());
            if op >= 0xFC {
                op = op << 8 | r.uleb() as u16;
            }
            let (mut a, mut b) = (0, 0);
            match op {
                0x02..=0x04 => {
                    // How many parameters and results: `a`. The end, or for an `if` the `else`: `b`.
                    let ty = r.sleb();
                    let (p, q) = match ty {
                        -64 => (0, 0),
                        ty if ty < 0 => (0, 1),
                        ty => self.types[ty as usize],
                    };
                    a = (p as u32) << 16 | q as u32;
                    open.push(code.len());
                }
                0x05 => {
                    let at = code.len();
                    let top: &mut Ins = &mut code[*open.last().unwrap()];
                    top.b |= at as u64 + 1;
                    open.push(at);
                }
                0x0B => {
                    // An `if` keeps in `b` its `else` and above that its end.
                    if let Some(mut top) = open.pop() {
                        if code[top].op == 0x05 {
                            code[top].b = code.len() as u64;
                            top = open.pop().unwrap();
                        }
                        code[top].b |= (code.len() as u64) << 32;
                    }
                }
                0x0C | 0x0D | 0x10 | 0x20..=0x24 => a = r.uleb() as u32,
                0x0E => {
                    let n = r.uleb();
                    self.tables.push((0..=n).map(|_| r.uleb() as u32).collect());
                    a = self.tables.len() as u32 - 1;
                }
                0x28..=0x3E => (a, b) = (r.uleb() as u32, r.uleb()),
                0x3F | 0x40 => a = r.uleb() as u32,
                0x41 => b = r.sleb() as u32 as u64,
                0x42 => b = r.sleb() as u64,
                0x43 => b = (0..4).fold(0, |x, i| x | u64::from(r.byte()) << (8 * i)),
                0x44 => b = (0..8).fold(0, |x, i| x | u64::from(r.byte()) << (8 * i)),
                0xFC08 => (a, b) = (r.uleb() as u32, r.uleb()),
                0xFC09 | 0xFC0B => a = r.uleb() as u32,
                op if op & 0xFF00 == ATOMIC => (a, b) = (r.uleb() as u32, r.uleb()),
                0xFD0C | 0xFD0D => {
                    a = self.vectors.len() as u32;
                    self.vectors.push((0..16).fold(0, |x, i| x | u128::from(r.byte()) << (8 * i)));
                }
                // The lane that an instruction says: `a`.
                0xFD15..=0xFD22 => a = r.byte().into(),
                0xFD00..=0xFD0B | 0xFD5C | 0xFD5D => (_, b) = (r.uleb(), r.uleb()),
                0xFD54..=0xFD5B => (_, b, a) = (r.uleb(), r.uleb(), r.byte().into()),
                _ => {}
            }
            code.push(Ins { op, a, b });
        }
        assert!(open.is_empty() && code.last().unwrap().op == 0x0B);
        Function { params, results, locals, code }
    }

    /// Where the atomic instructions are: the number of the function, not counting imports, the
    /// place, and the opcode after the prefix.
    pub fn atomics(&self) -> Vec<(usize, usize, u8)> {
        let of = |(f, x): (usize, &Function)| -> Vec<(usize, usize, u8)> {
            let all = x.code.iter().enumerate().filter(|(_, i)| i.op & 0xFF00 == ATOMIC);
            all.map(|(at, i)| (f, at, i.op as u8)).collect()
        };
        self.functions.iter().enumerate().flat_map(of).collect()
    }

    /// Moves an access up by so many bytes.
    pub fn shift(&mut self, (function, at): (usize, usize), by: u64) {
        self.functions[function].code[at].b += by;
    }

    /// The first of the functions for threads: the start function is the seventh of them.
    pub fn runtime(&self) -> usize {
        self.start.expect("a start function") as usize - self.imports.len() - 6
    }

    /// The function that makes the memory larger, if the program can: the only one outside of the runtime with `memory.grow`.
    pub fn grower(&self) -> Option<usize> {
        let mut all = (0..self.runtime()).filter(|f| self.functions[*f].code.iter().any(|i| i.op == 0x40));
        let first = all.next();
        assert!(all.next().is_none(), "two functions make the memory larger");
        first
    }

    /// How many there are: more in a module that starts threads, and more again with a pool. One is not counted,
    /// which `refreshes` is about.
    fn parts(&self) -> usize {
        if !self.imports.iter().any(|i| i.0 == "wasi.thread-spawn") {
            7
        } else if self.imported_globals.iter().any(|g| g == "vow.processors") {
            21
        } else {
            13
        }
    }

    /// Makes an atomic access an ordinary one, and a notification or a wait nothing at all.
    pub fn weaken(&mut self, (function, at, _): (usize, usize, u8)) {
        let i = &mut self.functions[function].code[at];
        assert_eq!(i.op & 0xFF00, ATOMIC);
        i.op = WEAK | i.op & 0xFF;
    }

    /// Makes a call to a function that has no result and at most one parameter nothing: a lock that is not
    /// taken.
    pub fn leave_out(&mut self, (function, at): (usize, usize)) {
        let i = self.functions[function].code[at];
        assert_eq!(i.op, 0x10);
        let f = &self.functions[i.a as usize - self.imports.len()];
        assert!(f.params < 2 && f.results == 0);
        self.functions[function].code[at] = Ins { op: if f.params == 1 { 0x1A } else { NOP }, a: 0, b: 0 };
    }

    /// Whether the function returns -1 right after this call: memory that could not be had.
    pub fn refuses_after(&self, (function, at): (usize, usize)) -> bool {
        matches!(self.functions[function].code[at + 1..], [Ins { op: 0x42, b: u64::MAX, .. }, Ins { op: 0x0F, .. }, ..])
    }

    /// Where the size that a thread knows may be brought up to date, in the runtime and in what the host calls: calls
    /// of the last function of the runtime, which only a program whose memory grows has.
    pub fn refreshes(&self) -> [Vec<(usize, usize)>; 2] {
        let last = self.runtime() + self.parts();
        self.calls(last).into_iter().partition::<Vec<_>, _>(|(f, _)| *f < last).into()
    }

    /// Lets the runtime look only a few times before it sleeps, and make the memory no larger than the program asks for,
    /// which leaves the program what it is. So the ways that begin with sleep, or with memory that is new to a thread, are
    /// reached in short runs, too.
    pub fn hurry(&mut self) {
        let (first, n) = (self.runtime(), self.parts());
        let mut found = 0;
        for i in self.functions[first..first + n].iter_mut().flat_map(|f| &mut f.code) {
            if matches!((i.op, i.b), (0x41, 100 | 200) | (0x42, 400)) {
                (i.b, found) = (3, found + 1);
            }
        }
        assert!(found >= if n == 21 { 4 } else { 3 }, "the numbers of `wasmpar.rs` are others");
        // The steps are in the function that is the only one to grow the memory by more than nothing.
        for f in self.functions[..first].iter_mut().filter(|f| f.code.iter().any(|i| i.op == 0x40)) {
            let steps: Vec<&mut Ins> = f.code.iter_mut().filter(|i| i.op == 0x41 && matches!(i.b, 16 | 1024)).collect();
            assert_eq!(steps.len(), 4, "the steps of `wasmpar.rs` are others");
            steps.into_iter().for_each(|i| i.b = 1);
        }
    }

    /// Where a function (not counting imports) is called.
    pub fn calls(&self, callee: usize) -> Vec<(usize, usize)> {
        let callee = (callee + self.imports.len()) as u32;
        let of = |(f, x): (usize, &Function)| -> Vec<(usize, usize)> {
            x.code.iter().enumerate().filter(|(_, i)| i.op == 0x10 && i.a == callee).map(|(at, _)| (f, at)).collect()
        };
        self.functions.iter().enumerate().flat_map(of).collect()
    }
}

/// How a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    /// The last call returned this.
    Returned(i64),
    Abort(i64),
    Trap(String),
    /// Two accesses without an order, or something else that the memory model does not allow.
    Race(String),
    /// Every thread waits.
    Deadlock,
    /// `Host::steps` instructions were not enough.
    TooLong,
}

/// What the host gives the module.
#[derive(Clone, Debug)]
pub struct Host {
    pub seed: u64,
    /// Whether the thread of `main` may sleep.
    pub sleeps: bool,
    pub processors: u32,
    /// How many threads there may be besides that of `main`.
    pub threads: usize,
    /// How many pages the program's memory may have.
    pub pages: usize,
    pub steps: u64,
    /// Whether now and then a thread wakes for no reason, as a host may wake them when it ends the program.
    pub wakes: bool,
}

impl Default for Host {
    fn default() -> Host {
        Host { seed: 0, sleeps: true, processors: 4, threads: 64, pages: 64, steps: 50_000_000, wakes: false }
    }
}

#[derive(Clone, Copy)]
struct Label {
    /// Where a branch goes.
    to: usize,
    height: usize,
    arity: usize,
    again: bool,
}

struct Frame {
    function: usize,
    pc: usize,
    /// Where the locals and the labels begin.
    locals: usize,
    labels: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Runs,
    /// At an address, for some time or for ever.
    Waits {
        at: usize,
        timed: bool,
    },
    /// Returned.
    Done,
}

struct Thread {
    state: State,
    frames: Vec<Frame>,
    /// A number of 64 bits or less is in the low bits, with zeros above.
    stack: Vec<u128>,
    labels: Vec<Label>,
    globals: Vec<u128>,
    /// How much of each thread happened before what this one does next.
    clock: Vec<u32>,
    /// What to call after the start function.
    entry: Option<(u32, Vec<u64>)>,
    sleeps: bool,
    /// Where it said that it is about to sleep.
    about: Option<u64>,
    /// The host called it, and gets the result.
    returns: bool,
    /// The size of the memory that it knows, in pages.
    sees: usize,
}

/// What is known of a word of 32 bits that was used atomically.
#[derive(Clone, Default)]
struct Atom {
    size: usize,
    /// The clock of the thread that wrote it last, when it did.
    released: Vec<u32>,
    /// By thread, when it last read and wrote it.
    read: Vec<u32>,
    written: Vec<u32>,
}

/// A thread and its time, in one word; 0 is none.
fn epoch(t: usize, time: u32) -> u32 {
    assert!(time < 1 << 22, "too long a run");
    (t as u32 + 1) << 22 | time
}

const MANY: u32 = u32::MAX;

/// A number for each byte or word of the memory, 0 at the start, in blocks that are made when something is put there. Tests make tens of thousands of
/// machines, and what is kept takes nine times as much as the memory: FreeBSD would clear all of that for each.
struct Marks(Vec<Option<Box<[u32; Marks::BLOCK]>>>);

impl Marks {
    const BLOCK: usize = 1024;

    fn new(n: usize) -> Marks {
        Marks(vec![None; n.div_ceil(Marks::BLOCK)])
    }
}

impl std::ops::Index<usize> for Marks {
    type Output = u32;
    fn index(&self, i: usize) -> &u32 {
        self.0[i / Marks::BLOCK].as_ref().map_or(&0, |b| &b[i % Marks::BLOCK])
    }
}

impl std::ops::IndexMut<usize> for Marks {
    fn index_mut(&mut self, i: usize) -> &mut u32 {
        &mut self.0[i / Marks::BLOCK].get_or_insert_with(|| Box::new([0; Marks::BLOCK]))[i % Marks::BLOCK]
    }
}

pub struct Machine<'m> {
    module: &'m Module,
    host: Host,
    random: u64,
    memory: Vec<u8>,
    pages: usize,
    /// By byte: the last ordinary write, and the last ordinary read, or [`MANY`].
    written: Marks,
    read: Marks,
    readers: HashMap<usize, Vec<u32>>,
    /// By word of 32 bits: which of the atoms.
    atom: Marks,
    atoms: Vec<Atom>,
    /// By page: who asked for it.
    grown: Vec<u32>,
    threads: Vec<Thread>,
    pub output: Vec<u8>,
    pub started: usize,
    /// Functions whose ordinary loads need no order: whatever they get does no harm.
    pub careless: Vec<usize>,
    /// The address of a lock whose word a program for a system may ask for with `LoadWord`. That reads 8 bytes, and a lock has 4 here, where no program asks.
    pub asked_lock: Option<usize>,
    /// The vector instructions that accessed memory.
    pub vectors: BTreeSet<(usize, usize)>,
    /// This one runs rarely.
    slow: usize,
    /// One in this many atomic instructions lets another thread run.
    switches: u64,
}

fn get(clock: &[u32], t: usize) -> u32 {
    clock.get(t).copied().unwrap_or(0)
}

fn join(clock: &mut Vec<u32>, other: &[u32]) {
    if clock.len() < other.len() {
        clock.resize(other.len(), 0);
    }
    clock.iter_mut().zip(other).for_each(|(a, b)| *a = (*a).max(*b));
}

fn at_most(clock: &[u32], other: &[u32]) -> Option<usize> {
    clock.iter().enumerate().position(|(t, x)| *x > get(other, t))
}

type Step<T> = Result<T, End>;

fn trap<T>(what: &str) -> Step<T> {
    Err(End::Trap(what.to_string()))
}

impl<'m> Machine<'m> {
    pub fn new(module: &'m Module, host: Host) -> Machine<'m> {
        const PAGE: usize = 65536;
        let most = module.base / PAGE + host.pages;
        assert!(most >= module.initial);
        let bytes = most * PAGE;
        let mut m = Machine {
            module,
            random: host.seed,
            memory: vec![0; bytes],
            pages: module.initial,
            written: Marks::new(bytes),
            read: Marks::new(bytes),
            readers: HashMap::new(),
            atom: Marks::new(bytes / 4),
            atoms: vec![Atom::default()],
            grown: vec![0; most],
            threads: vec![],
            output: vec![],
            started: 0,
            careless: vec![],
            asked_lock: None,
            slow: 0,
            vectors: BTreeSet::new(),
            switches: 1,
            host,
        };
        m.slow = m.next(8) as usize;
        m.switches = [1, 2, 4, 16, 64][m.next(5) as usize];
        m
    }

    fn next(&mut self, n: u64) -> u64 {
        self.random = self.random.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.random;
        z = (z ^ z >> 30).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ z >> 27).wrapping_mul(0x94D0_49BB_1331_11EB);
        (z ^ z >> 31) % n
    }

    /// The program's memory.
    pub fn memory(&self) -> &[u8] {
        &self.memory[self.module.base..self.pages * 65536]
    }

    /// The lock with which the memory is made larger.
    pub fn grow_lock(&self) -> u64 {
        self.load(64, 4)
    }

    /// The word at an address of the program.
    pub fn word(&self, at: i64) -> i64 {
        self.load(self.module.base + at as usize, 8) as i64
    }

    /// Calls `main`.
    pub fn main(&mut self) -> End {
        if self.threads.is_empty() {
            return self.call("main", &[]);
        }
        self.run().unwrap_or_else(|end| end)
    }

    /// Calls an export in the first thread.
    pub fn call(&mut self, name: &str, args: &[i64]) -> End {
        let entry = (self.module.exports[name], args.iter().map(|a| *a as u64).collect::<Vec<_>>());
        if self.threads.is_empty() {
            self.instance(entry, self.host.sleeps, true);
        } else {
            let t = &mut self.threads[0];
            assert!(t.state == State::Done);
            t.stack.clear();
            (t.entry, t.state) = (Some(entry), State::Runs);
        }
        self.run().unwrap_or_else(|end| end)
    }

    /// Lets another thread of the host call an export while the first one makes its first call.
    pub fn also(&mut self, name: &str, args: &[i64]) {
        if self.threads.is_empty() {
            self.instance((self.module.exports["main"], vec![]), self.host.sleeps, true);
        }
        self.instance((self.module.exports[name], args.iter().map(|a| *a as u64).collect()), true, true);
    }

    /// Calls an export in a thread of the host's own between two calls in the first one, and tells that one the result.
    pub fn call_other(&mut self, name: &str, args: &[i64]) -> End {
        assert!(self.threads[0].state == State::Done);
        self.instance((self.module.exports[name], args.iter().map(|a| *a as u64).collect()), true, true);
        let t = self.threads.len() - 1;
        match self.run() {
            Err(End::Deadlock) if self.threads[t].state == State::Done => {
                let clock = self.threads[t].clock.clone();
                join(&mut self.threads[0].clock, &clock);
                End::Returned(self.threads[t].stack.pop().unwrap_or(0) as i64)
            }
            end => end.unwrap_or_else(|end| end),
        }
    }

    fn instance(&mut self, entry: (u32, Vec<u64>), sleeps: bool, returns: bool) {
        let imported = self.module.imported_globals.iter().map(|name| match name.as_str() {
            "vow.sleeps" => sleeps as u128,
            "vow.processors" => self.host.processors.into(),
            "vow.secret0" => u128::from(vow_backend::DEFAULT_SECRET[0] as u64),
            "vow.secret1" => u128::from(vow_backend::DEFAULT_SECRET[1] as u64),
            name => panic!("no global {name} here"),
        });
        let globals = imported.chain(self.module.globals.iter().copied()).collect();
        let n = self.threads.len();
        let mut clock = vec![0; n + 1];
        clock[n] = 1;
        let mut t = Thread {
            state: State::Runs,
            frames: vec![],
            stack: vec![],
            labels: vec![],
            globals,
            clock,
            entry: Some(entry),
            sleeps,
            about: None,
            returns,
            sees: self.module.initial,
        };
        if let Some(f) = self.module.start {
            enter(self.module, &mut t, f as usize - self.module.imports.len());
        }
        self.threads.push(t);
    }

    fn run(&mut self) -> Step<End> {
        let mut left = self.host.steps;
        loop {
            // Those that can go on, and with them those whose time may be up.
            let runs: Vec<usize> = (0..self.threads.len()).filter(|t| self.threads[*t].state == State::Runs).collect();
            let timed: Vec<usize> =
                (0..self.threads.len()).filter(|t| matches!(self.threads[*t].state, State::Waits { timed: true, .. })).collect();
            let from = if runs.is_empty() || !timed.is_empty() && self.next(64) == 0 { &timed } else { &runs };
            if from.is_empty() {
                return Err(End::Deadlock);
            }
            if self.host.wakes && self.next(64) == 0 {
                let waits: Vec<usize> = (0..self.threads.len()).filter(|t| matches!(self.threads[*t].state, State::Waits { .. })).collect();
                if !waits.is_empty() {
                    let t = waits[self.next(waits.len() as u64) as usize];
                    self.threads[t].stack.push(0);
                    self.threads[t].state = State::Runs;
                    continue;
                }
            }
            let mut t = from[self.next(from.len() as u64) as usize];
            if t == self.slow && self.next(32) != 0 {
                t = from[self.next(from.len() as u64) as usize];
            }
            if self.threads[t].state != State::Runs {
                self.threads[t].stack.push(2); // timed out
                self.threads[t].state = State::Runs;
            }
            let slice = 1 + self.next(5000);
            for _ in 0..slice {
                if left == 0 {
                    return Err(End::TooLong);
                }
                left -= 1;
                if self.threads[t].frames.is_empty() {
                    match self.threads[t].entry.take() {
                        Some((f, args)) => {
                            let x = &mut self.threads[t];
                            x.stack.extend(args.into_iter().map(u128::from));
                            enter(self.module, x, f as usize - self.module.imports.len());
                        }
                        None if t == 0 => {
                            self.threads[0].state = State::Done;
                            return Ok(End::Returned(self.threads[0].stack.pop().unwrap_or(0) as i64));
                        }
                        None if self.threads[t].returns => {
                            self.threads[t].state = State::Done;
                            break;
                        }
                        None => return trap("a thread returned"),
                    }
                }
                let atomic = self.step(t).map_err(|e| self.place(t, e))?;
                if self.threads[t].state != State::Runs || atomic && self.next(self.switches) == 0 {
                    break;
                }
            }
        }
    }

    /// Says in the message of `end` where thread `t` is.
    fn place(&self, t: usize, end: End) -> End {
        let mut at = String::new();
        for f in self.threads[t].frames.iter().rev().take(4) {
            let _ = write!(at, " {}:{}", f.function, f.pc - 1);
        }
        match end {
            End::Trap(e) => End::Trap(format!("{e}, thread {t} at{at}")),
            End::Race(e) => End::Race(format!("{e}, thread {t} at{at}")),
            other => other,
        }
    }

    // ----- Memory -----

    /// The address of `n` bytes, which must be there and which thread `t` must know to be there.
    fn range(&self, t: usize, at: u64, n: u64) -> Step<usize> {
        if at + n > self.pages as u64 * 65536 {
            return trap("out of bounds memory access");
        }
        if at + n > self.threads[t].sees as u64 * 65536 {
            return Err(End::Race(format!("an access at {} beyond the size that is known here", at as i64 - self.module.base as i64)));
        }
        Ok(at as usize)
    }

    fn is_before(&self, e: u32, t: usize) -> bool {
        e == 0 || (e & ((1 << 22) - 1)) <= get(&self.threads[t].clock, (e >> 22) as usize - 1)
    }

    fn race<T>(&self, what: &str, at: usize, other: u32) -> Step<T> {
        let at = at as i64 - self.module.base as i64;
        Err(End::Race(format!("{what} at {at} without an order after thread {}", (other >> 22) as i64 - 1)))
    }

    fn there(&self, t: usize, at: usize, n: usize) -> Step<()> {
        for page in at / 65536..(at + n).div_ceil(65536) {
            if !self.is_before(self.grown[page], t) {
                return self.race("an access to new memory", at, self.grown[page]);
            }
        }
        Ok(())
    }

    /// An ordinary access of thread `t`.
    fn plain(&mut self, t: usize, at: usize, n: usize, writes: bool) -> Step<()> {
        self.there(t, at, n)?;
        if !writes && self.threads[t].frames.last().is_some_and(|f| self.careless.contains(&f.function)) {
            return Ok(());
        }
        let now = epoch(t, self.threads[t].clock[t]);
        for b in at..at + n {
            if !self.is_before(self.written[b], t) {
                return self.race(if writes { "a write" } else { "a read" }, b, self.written[b]);
            }
            if writes {
                if self.read[b] == MANY {
                    let clock = &self.threads[t].clock;
                    if let Some(u) = at_most(&self.readers[&b], clock) {
                        return self.race("a write", b, epoch(u, 0));
                    }
                } else if !self.is_before(self.read[b], t) {
                    return self.race("a write", b, self.read[b]);
                }
                (self.written[b], self.read[b]) = (now, 0);
            } else if self.read[b] == MANY {
                let readers = self.readers.get_mut(&b).unwrap();
                if readers.len() <= t {
                    readers.resize(t + 1, 0);
                }
                readers[t] = self.threads[t].clock[t];
            } else if self.is_before(self.read[b], t) {
                self.read[b] = now;
            } else {
                let mut readers = vec![0; self.threads.len()];
                let e = self.read[b];
                readers[(e >> 22) as usize - 1] = e & ((1 << 22) - 1);
                readers[t] = self.threads[t].clock[t];
                self.readers.insert(b, readers);
                self.read[b] = MANY;
            }
        }
        for w in at / 4..(at + n).div_ceil(4) {
            let atom = &self.atoms[self.atom[w] as usize];
            let clock = &self.threads[t].clock;
            let other = at_most(&atom.written, clock).or_else(|| if writes { at_most(&atom.read, clock) } else { None });
            if let Some(u) = other {
                return self.race(if writes { "a write" } else { "a read" }, 4 * w, epoch(u, 0));
            }
        }
        Ok(())
    }

    /// An atomic access of thread `t`: a read, a write, or both.
    fn atomic(&mut self, t: usize, at: usize, n: usize, reads: bool, writes: bool) -> Step<()> {
        let n = if self.asked_lock.map(|a| a + self.module.base) == Some(at) && !writes { 4 } else { n };
        self.there(t, at, n)?;
        for b in at..at + n {
            if !self.is_before(self.written[b], t) {
                return self.race("an atomic access", b, self.written[b]);
            }
            if writes {
                let other = match self.read[b] {
                    MANY => at_most(&self.readers[&b], &self.threads[t].clock).map(|u| epoch(u, 0)),
                    e => (!self.is_before(e, t)).then_some(e),
                };
                if let Some(e) = other {
                    return self.race("an atomic write", b, e);
                }
            }
        }
        for w in at / 4..(at + n) / 4 {
            if self.atom[w] == 0 {
                self.atom[w] = self.atoms.len() as u32;
                self.atoms.push(Atom::default());
            }
            let atom = &mut self.atoms[self.atom[w] as usize];
            let clock = &mut self.threads[t].clock;
            if atom.size != n {
                let other = at_most(&atom.written, clock).or_else(|| at_most(&atom.read, clock));
                if let Some(u) = other {
                    return self.race("an atomic access of another size", at, epoch(u, 0));
                }
                *atom = Atom { size: n, ..Atom::default() };
            }
            let mark = |times: &mut Vec<u32>| {
                if times.len() <= t {
                    times.resize(t + 1, 0);
                }
                times[t] = clock[t];
            };
            if reads {
                mark(&mut atom.read);
            }
            if writes {
                mark(&mut atom.written);
            }
            if reads && at != GROWN {
                join(clock, &atom.released);
            }
            if writes {
                atom.released.clone_from(clock);
            }
        }
        if writes {
            self.threads[t].clock[t] += 1;
        }
        Ok(())
    }

    fn load(&self, at: usize, n: usize) -> u64 {
        (0..n).fold(0, |x, i| x | u64::from(self.memory[at + i]) << (8 * i))
    }

    fn store(&mut self, at: usize, n: usize, x: u64) {
        self.memory[at..at + n].copy_from_slice(&x.to_le_bytes()[..n]);
    }

    // ----- Instructions -----

    /// The next instruction of thread `t`: whether it was one that synchronises.
    fn step(&mut self, t: usize) -> Step<bool> {
        let module = self.module;
        let x = &mut self.threads[t];
        let frame = x.frames.last_mut().unwrap();
        let i = module.functions[frame.function].code[frame.pc];
        frame.pc += 1;
        let locals = frame.locals;
        macro_rules! pop {
            () => {
                x.stack.pop().unwrap() as u64
            };
        }
        macro_rules! push {
            ($e:expr) => {{
                let e: u64 = $e;
                x.stack.push(e.into())
            }};
        }
        macro_rules! two {
            ($t:ty, $f:expr) => {{
                let (b, a) = (pop!() as $t, pop!() as $t);
                push!($f(a, b) as u64)
            }};
        }
        macro_rules! floats {
            ($f:expr) => {{
                let (b, a) = (f64::from_bits(pop!()), f64::from_bits(pop!()));
                push!($f(a, b))
            }};
        }
        macro_rules! float {
            ($f:expr) => {{
                let a = f64::from_bits(pop!());
                push!($f(a).to_bits())
            }};
        }
        match i.op {
            0x00 => return trap("unreachable"),
            NOP => {}
            0x02..=0x04 => {
                let (params, results, end) = ((i.a >> 16) as usize, (i.a & 0xFFFF) as usize, (i.b >> 32) as usize);
                let taken = i.op != 0x04 || pop!() as u32 != 0;
                let height = x.stack.len() - params;
                let again = i.op == 0x03;
                x.labels.push(Label {
                    to: if again { frame.pc } else { end + 1 },
                    height,
                    arity: if again { params } else { results },
                    again,
                });
                if !taken {
                    let other = (i.b & u64::from(u32::MAX)) as usize;
                    frame.pc = if other == 0 { end } else { other };
                }
            }
            0x05 => frame.pc = i.b as usize,
            0x0B => {
                if x.labels.len() > frame.labels {
                    x.labels.pop();
                } else {
                    leave(module, x);
                }
            }
            0x0C => branch(module, x, i.a as usize),
            0x0D => {
                if pop!() as u32 != 0 {
                    branch(module, x, i.a as usize);
                }
            }
            0x0E => {
                let table = &module.tables[i.a as usize];
                let k = (pop!() as u32 as usize).min(table.len() - 1);
                branch(module, x, table[k] as usize);
            }
            0x0F => leave(module, x),
            0x10 => {
                let f = i.a as usize;
                if f < module.imports.len() {
                    return self.host_call(t, f);
                }
                if x.frames.len() > 20_000 {
                    return trap("call stack exhausted");
                }
                enter(module, x, f - module.imports.len());
            }
            0x1A => {
                pop!();
            }
            0x1B => {
                let (c, b, a) = (pop!(), x.stack.pop().unwrap(), x.stack.pop().unwrap());
                x.stack.push(if c as u32 != 0 { a } else { b })
            }
            0x20 => x.stack.push(x.stack[locals + i.a as usize]),
            0x21 => x.stack[locals + i.a as usize] = x.stack.pop().unwrap(),
            0x22 => x.stack[locals + i.a as usize] = *x.stack.last().unwrap(),
            0x23 => x.stack.push(x.globals[i.a as usize]),
            0x24 => x.globals[i.a as usize] = x.stack.pop().unwrap(),
            0x28..=0x35 => {
                let n = match i.op {
                    0x28 | 0x2A | 0x34 | 0x35 => 4,
                    0x29 | 0x2B => 8,
                    0x2C | 0x2D | 0x30 | 0x31 => 1,
                    _ => 2,
                };
                let at = u64::from(pop!() as u32) + i.b;
                let at = self.range(t, at, n as u64)?;
                self.plain(t, at, n, false)?;
                let v = self.load(at, n);
                let v = match i.op {
                    0x2C => v as i8 as u32 as u64,
                    0x2E => v as i16 as u32 as u64,
                    0x30 => v as i8 as u64,
                    0x32 => v as i16 as u64,
                    0x34 => v as i32 as u64,
                    _ => v,
                };
                self.threads[t].stack.push(v.into());
            }
            0x36..=0x3E => {
                let n = match i.op {
                    0x36 | 0x38 | 0x3E => 4,
                    0x37 | 0x39 => 8,
                    0x3A | 0x3C => 1,
                    _ => 2,
                };
                let (v, at) = (pop!(), u64::from(pop!() as u32) + i.b);
                let at = self.range(t, at, n as u64)?;
                self.plain(t, at, n, true)?;
                self.store(at, n, v);
            }
            // An engine may know better here than where it checks an access.
            0x3F => {
                let sees = x.sees;
                let n = if self.next(2) == 0 { sees } else { self.pages };
                self.threads[t].stack.push(n as u128);
            }
            0x40 => {
                let n = pop!() as u32 as usize;
                if self.pages + n > self.grown.len() {
                    push!(u64::from(u32::MAX));
                } else {
                    push!(self.pages as u64);
                    let now = epoch(t, x.clock[t]);
                    self.grown[self.pages..self.pages + n].fill(now);
                    self.pages += n;
                    x.sees = self.pages;
                }
            }
            0x41..=0x44 => push!(i.b),
            0x45 => push!((pop!() as u32 == 0) as u64),
            0x46 => two!(u32, |a, b| a == b),
            0x47 => two!(u32, |a, b| a != b),
            0x48 => two!(i32, |a, b| a < b),
            0x49 => two!(u32, |a, b| a < b),
            0x4A => two!(i32, |a, b| a > b),
            0x4B => two!(u32, |a, b| a > b),
            0x4C => two!(i32, |a, b| a <= b),
            0x4D => two!(u32, |a, b| a <= b),
            0x4E => two!(i32, |a, b| a >= b),
            0x4F => two!(u32, |a, b| a >= b),
            0x50 => push!((pop!() == 0) as u64),
            0x51 => two!(u64, |a, b| a == b),
            0x52 => two!(u64, |a, b| a != b),
            0x53 => two!(i64, |a, b| a < b),
            0x54 => two!(u64, |a, b| a < b),
            0x55 => two!(i64, |a, b| a > b),
            0x56 => two!(u64, |a, b| a > b),
            0x57 => two!(i64, |a, b| a <= b),
            0x58 => two!(u64, |a, b| a <= b),
            0x59 => two!(i64, |a, b| a >= b),
            0x5A => two!(u64, |a, b| a >= b),
            0x61 => floats!(|a, b| (a == b) as u64),
            0x62 => floats!(|a, b| (a != b) as u64),
            0x63 => floats!(|a, b| (a < b) as u64),
            0x64 => floats!(|a, b| (a > b) as u64),
            0x65 => floats!(|a, b| (a <= b) as u64),
            0x66 => floats!(|a, b| (a >= b) as u64),
            0x67 => push!((pop!() as u32).leading_zeros() as u64),
            0x68 => push!((pop!() as u32).trailing_zeros() as u64),
            0x69 => push!((pop!() as u32).count_ones() as u64),
            0x6A => two!(u32, |a: u32, b| a.wrapping_add(b)),
            0x6B => two!(u32, |a: u32, b| a.wrapping_sub(b)),
            0x6C => two!(u32, |a: u32, b| a.wrapping_mul(b)),
            0x6E | 0x70 => {
                let (b, a) = (pop!() as u32, pop!() as u32);
                if b == 0 {
                    return trap("divide by zero");
                }
                push!(u64::from(if i.op == 0x6E { a / b } else { a % b }))
            }
            0x71 => two!(u32, |a, b| a & b),
            0x72 => two!(u32, |a, b| a | b),
            0x73 => two!(u32, |a, b| a ^ b),
            0x74 => two!(u32, |a: u32, b| a.wrapping_shl(b)),
            0x75 => push!({
                let b = pop!() as u32;
                (pop!() as i32).wrapping_shr(b) as u32 as u64
            }),
            0x76 => two!(u32, |a: u32, b| a.wrapping_shr(b)),
            0x79 => push!(u64::from(pop!().leading_zeros())),
            0x7A => push!(u64::from(pop!().trailing_zeros())),
            0x7B => push!(u64::from(pop!().count_ones())),
            0x7C => two!(u64, |a: u64, b| a.wrapping_add(b)),
            0x7D => two!(u64, |a: u64, b| a.wrapping_sub(b)),
            0x7E => two!(u64, |a: u64, b| a.wrapping_mul(b)),
            0x7F | 0x81 => {
                let (b, a) = (pop!() as i64, pop!() as i64);
                match (b, i.op) {
                    (0, _) => return trap("divide by zero"),
                    (-1, 0x7F) if a == i64::MIN => return trap("integer overflow"),
                    (_, 0x7F) => push!((a / b) as u64),
                    _ => push!(a.wrapping_rem(b) as u64),
                }
            }
            0x80 | 0x82 => {
                let (b, a) = (pop!(), pop!());
                if b == 0 {
                    return trap("divide by zero");
                }
                push!(if i.op == 0x80 { a / b } else { a % b })
            }
            0x83 => two!(u64, |a, b| a & b),
            0x84 => two!(u64, |a, b| a | b),
            0x85 => two!(u64, |a, b| a ^ b),
            0x86 => two!(u64, |a: u64, b| a.wrapping_shl(b as u32)),
            0x87 => two!(i64, |a: i64, b| a.wrapping_shr(b as u32)),
            0x88 => two!(u64, |a: u64, b| a.wrapping_shr(b as u32)),
            0x89 => two!(u64, |a: u64, b| a.rotate_left(b as u32 & 63)),
            0x8A => two!(u64, |a: u64, b| a.rotate_right(b as u32 & 63)),
            0x99 => push!(pop!() & !(1 << 63)),
            0x9A => push!(pop!() ^ 1 << 63),
            0x9B => float!(f64::ceil),
            0x9C => float!(f64::floor),
            0x9D => float!(f64::trunc),
            0x9E => float!(f64::round_ties_even),
            0x9F => float!(f64::sqrt),
            0xA0 => floats!(|a: f64, b: f64| (a + b).to_bits()),
            0xA1 => floats!(|a: f64, b: f64| (a - b).to_bits()),
            0xA2 => floats!(|a: f64, b: f64| (a * b).to_bits()),
            0xA3 => floats!(|a: f64, b: f64| (a / b).to_bits()),
            0xA4 | 0xA5 => floats!(|a: f64, b: f64| {
                let less = i.op == 0xA4;
                if a.is_nan() || b.is_nan() {
                    f64::NAN.to_bits()
                } else if a == b {
                    if less {
                        a.to_bits() | b.to_bits()
                    } else {
                        a.to_bits() & b.to_bits()
                    }
                } else if (a < b) == less {
                    a.to_bits()
                } else {
                    b.to_bits()
                }
            }),
            0xA7 => push!(pop!() as u32 as u64),
            0xAC => push!(pop!() as i32 as u64),
            0xAD => push!(pop!() as u32 as u64),
            0xB6 => push!((f64::from_bits(pop!()) as f32).to_bits() as u64),
            0xB9 => push!((pop!() as i64 as f64).to_bits()),
            0xBB => push!((f32::from_bits(pop!() as u32) as f64).to_bits()),
            0xBD | 0xBF => {}
            0xC2 => push!(pop!() as i8 as u64),
            0xC3 => push!(pop!() as i16 as u64),
            0xC4 => push!(pop!() as i32 as u64),
            op if op == BULK | 6 => push!((f64::from_bits(pop!()) as i64) as u64),
            op if op == BULK | 8 => {
                let (n, from, to) = (pop!() as u32 as usize, pop!() as u32 as usize, u64::from(pop!() as u32));
                let to = self.range(t, to, n as u64)?;
                self.plain(t, to, n, true)?;
                self.memory[to..to + n].copy_from_slice(&module.data[i.a as usize][from..from + n]);
            }
            op if op == BULK | 9 => {}
            op if op == BULK | 11 => {
                let (n, v, to) = (pop!() as u32 as usize, pop!() as u8, u64::from(pop!() as u32));
                let to = self.range(t, to, n as u64)?;
                self.plain(t, to, n, true)?;
                self.memory[to..to + n].fill(v);
            }
            op if op & 0xFF00 == ATOMIC || op & 0xFF00 == WEAK => return self.atomic_step(t, i),
            op if op & 0xFF00 == SIMD => self.vector_step(t, i)?,
            op => panic!("no instruction {op:#x} here"),
        }
        Ok(false)
    }

    fn atomic_step(&mut self, t: usize, i: Ins) -> Step<bool> {
        let weak = i.op & 0xFF00 == WEAK;
        let x = &mut self.threads[t];
        let mut pop = || x.stack.pop().unwrap() as u64;
        let op = i.op & 0xFF;
        let n = if matches!(op, 0x02 | 0x11 | 0x18 | 0x1F | 0x42 | 0x49) { 8 } else { 4 };
        let (mut a, mut b, mut time) = (0, 0, 0);
        match op {
            0x10 | 0x11 => {}
            0x48 | 0x49 => (b, a) = (pop(), pop()),
            0x01 | 0x02 => (time, a) = (pop() as i64, pop()),
            _ => a = pop(),
        }
        let at = u64::from(pop() as u32) + i.b;
        if !at.is_multiple_of(n) {
            return trap("unaligned atomic");
        }
        let at = self.range(t, at, n)?;
        let n = n as usize;
        let old = self.load(at, n);
        let cut = |v: u64| if n == 4 { v as u32 as u64 } else { v };
        // What is written, and what is left on the stack.
        let (write, result) = match op {
            0x00 => {
                let mut woken = 0;
                while !weak && woken < a as u32 as u64 {
                    let here: Vec<usize> = (0..self.threads.len())
                        .filter(|u| matches!(self.threads[*u].state, State::Waits { at: other, .. } if other == at))
                        .collect();
                    if here.is_empty() {
                        break;
                    }
                    let u = here[self.next(here.len() as u64) as usize];
                    self.threads[u].stack.push(0);
                    self.threads[u].state = State::Runs;
                    woken += 1;
                }
                self.threads[t].stack.push(woken.into());
                return Ok(true);
            }
            0x01 | 0x02 => {
                if !self.threads[t].sleeps {
                    return trap("Atomics.wait cannot be called in this context");
                }
                assert_eq!(self.threads[t].about.take(), Some(at as u64), "`vow.sleeping` comes before");
                if !weak {
                    self.atomic(t, at, n, true, false)?;
                }
                if weak || old != cut(a) {
                    self.threads[t].stack.push(1);
                } else {
                    self.threads[t].state = State::Waits { at, timed: time >= 0 };
                }
                return Ok(true);
            }
            0x10 | 0x11 => (None, Some(old)),
            0x17 | 0x18 => (Some(a), None),
            0x1E | 0x1F => (Some(old.wrapping_add(a)), Some(old)),
            0x41 | 0x42 => (Some(a), Some(old)),
            0x48 | 0x49 => ((old == cut(a)).then_some(b), Some(old)),
            op => panic!("no atomic instruction {op:#x} here"),
        };
        if weak {
            if result.is_some() {
                self.plain(t, at, n, false)?;
            }
            if write.is_some() {
                self.plain(t, at, n, true)?;
            }
        } else {
            self.atomic(t, at, n, result.is_some(), write.is_some())?;
        }
        if let Some(v) = write {
            self.store(at, n, v);
        }
        self.threads[t].stack.extend(result.map(u128::from));
        Ok(true)
    }

    /// An instruction of `simd128`: those that `vector/wasm.rs` and `wasmopt.rs` write.
    fn vector_step(&mut self, t: usize, i: Ins) -> Step<()> {
        let op = i.op & 0xFF;
        // How many bytes it reads or writes.
        let bytes = match op {
            0x00 | 0x0B => 16,
            0x01..=0x06 | 0x5D => 8,
            0x5C => 4,
            0x54..=0x5B => 1 << (op & 3),
            _ => 0,
        };
        if bytes > 0 {
            let stores = matches!(op, 0x0B | 0x58..=0x5B);
            let x = &mut self.threads[t];
            let frame = x.frames.last().unwrap();
            self.vectors.insert((frame.function, frame.pc - 1));
            // A load of one lane keeps the others.
            let v = if stores || matches!(op, 0x54..=0x57) { x.stack.pop().unwrap() } else { 0 };
            let at = u64::from(x.stack.pop().unwrap() as u32) + i.b;
            let at = self.range(t, at, bytes as u64)?;
            self.plain(t, at, bytes, stores)?;
            let lane = 8 * bytes as u32 * i.a;
            if stores {
                self.memory[at..at + bytes].copy_from_slice(&(v >> lane).to_le_bytes()[..bytes]);
                return Ok(());
            }
            let loaded = (0..bytes).fold(0, |x, k| x | u128::from(self.memory[at + k]) << (8 * k));
            self.threads[t].stack.push(match op {
                0x01..=0x06 => extend(loaded, 8 << ((op - 1) / 2), op & 1 == 1),
                0x54..=0x57 => v & !(low(8 * bytes as u32) << lane) | loaded << lane,
                _ => loaded,
            });
            return Ok(());
        }
        let vectors = &self.module.vectors;
        let stack = &mut self.threads[t].stack;
        let mut pop = || stack.pop().unwrap();
        // The width of the lanes of the instructions that come for each of them: 8, 16, 32 or 64.
        let w = 8 << (op.wrapping_sub(0x60) / 0x20 % 4);
        let result = match op {
            0x0C => vectors[i.a as usize],
            0x0D => {
                let (b, a) = (pop(), pop());
                let from = |k: u8| if k < 16 { a >> (8 * k) } else { b >> (8 * (k - 16)) };
                lanes(8, |k| from((vectors[i.a as usize] >> (8 * k)) as u8) as u64)
            }
            0x0E => {
                let (at, a) = (pop(), pop());
                each(8, at, 0, |k, _, _| if k < 16 { lane(a, 8, k as u32) } else { 0 })
            }
            0x0F..=0x12 => {
                let x = pop() as u64;
                lanes(8 << (op - 0x0F), |_| x)
            }
            0x14 => {
                let x = pop() as u64;
                lanes(64, |_| x)
            }
            0x1E | 0x22 => {
                let (x, v) = (pop(), pop());
                v & !(low(64) << (64 * i.a)) | (x & low(64)) << (64 * i.a)
            }
            0x15 | 0x16 | 0x18 | 0x19 | 0x1B | 0x1D | 0x21 => {
                let w = [8, 8, 0, 16, 16, 0, 32, 0, 64, 0, 0, 0, 64][op as usize - 0x15];
                let x = lane(pop(), w, i.a);
                u128::from(if matches!(op, 0x15 | 0x18) { signed(x, w) as u32 as u64 } else { x })
            }
            0x23 | 0x2D | 0x37 | 0xD6 => {
                let (b, a) = (pop(), pop());
                each(width_of(op, [0x23, 0x2D, 0x37, 0xD6]), a, b, |a, b, _| all_ones(a == b))
            }
            0x27 | 0x31 | 0x3B | 0xD9 => {
                let (b, a) = (pop(), pop());
                each(width_of(op, [0x27, 0x31, 0x3B, 0xD9]), a, b, |a, b, w| all_ones(signed(a, w) > signed(b, w)))
            }
            0x26 => {
                let (b, a) = (pop(), pop());
                each(8, a, b, |a, b, _| all_ones(a < b))
            }
            0x2F | 0x39 | 0xD8 => {
                let (b, a) = (pop(), pop());
                let w = if op == 0x2F {
                    16
                } else if op == 0x39 {
                    32
                } else {
                    64
                };
                each(w, a, b, |a, b, w| all_ones(signed(a, w) < signed(b, w)))
            }
            0x41 | 0x43 | 0x45 | 0x47 | 0x49 | 0x4B => {
                let (b, a) = (pop(), pop());
                let is = |a: f64, b: f64| match op % 6 {
                    5 => a == b,
                    1 => a < b,
                    _ => a <= b,
                };
                each(if op < 0x47 { 32 } else { 64 }, a, b, |a, b, w| all_ones(is(float(a, w), float(b, w))))
            }
            0x4E => pop() & pop(),
            0x4F => !pop() & pop(),
            0x50 => pop() | pop(),
            0x51 => pop() ^ pop(),
            0x52 => {
                let (c, b, a) = (pop(), pop(), pop());
                a & c | b & !c
            }
            0x53 => u128::from(pop() != 0),
            // Between binary32 and binary64, and from integers.
            0x5E => pair(pop(), 64, 32, |x| u64::from((f64::from_bits(x) as f32).to_bits())),
            0x5F => pair(pop(), 32, 64, |x| f64::from(f32::from_bits(x as u32)).to_bits()),
            0xF8 => each(32, pop(), 0, |x, _, _| f32::from_bits(x as u32) as i32 as u32 as u64),
            0xFC => pair(pop(), 64, 32, |x| u64::from(f64::from_bits(x) as i32 as u32)),
            0xFE => pair(pop(), 32, 64, |x| f64::from(x as i32).to_bits()),
            0xFA => each(32, pop(), 0, |x, _, _| u64::from((x as i32 as f32).to_bits())),
            0x67..=0x6A | 0x74 | 0x75 | 0x7A | 0x94 => {
                let w = if op < 0x6B { 32 } else { 64 };
                each(w, pop(), 0, |x, _, _| {
                    let x = float(x, w);
                    let y = match op {
                        0x67 | 0x74 => x.ceil(),
                        0x68 | 0x75 => x.floor(),
                        0x69 | 0x7A => x.trunc(),
                        _ => x.round_ties_even(),
                    };
                    bits(y, w)
                })
            }
            0xE0 => each(32, pop(), 0, |x, _, _| x & 0x7FFF_FFFF),
            0xE1 => each(32, pop(), 0, |x, _, _| x ^ 0x8000_0000),
            0xEC => each(64, pop(), 0, |x, _, _| x & !(1 << 63)),
            0xED => each(64, pop(), 0, |x, _, _| x ^ 1 << 63),
            0xE3 | 0xEF => {
                let w = if op == 0xE3 { 32 } else { 64 };
                each(w, pop(), 0, |x, _, _| {
                    if w == 32 {
                        f32::from_bits(x as u32).sqrt().to_bits().into()
                    } else {
                        f64::from_bits(x).sqrt().to_bits()
                    }
                })
            }
            0xE4..=0xE9 | 0xF0..=0xF5 => {
                let (b, a) = (pop(), pop());
                let (w, what) = if op < 0xF0 { (32, op - 0xE4) } else { (64, op - 0xF0) };
                each(w, a, b, |a, b, w| {
                    if what >= 4 {
                        return best(a, b, w, what == 4);
                    }
                    if w == 64 {
                        let (a, b) = (f64::from_bits(a), f64::from_bits(b));
                        [a + b, a - b, a * b, a / b][what as usize].to_bits()
                    } else {
                        let (a, b) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
                        [a + b, a - b, a * b, a / b][what as usize].to_bits().into()
                    }
                })
            }
            0x64 | 0x84 | 0xA4 | 0xC4 => {
                let x = pop();
                (0..128 / w).fold(0, |bits, k| bits | (x >> (w * (k + 1) - 1) & 1) << k)
            }
            0x65 | 0x66 | 0x85 | 0x86 => {
                let (b, a) = (pop(), pop());
                let (from, to) = (2 * w, w);
                let (least, most) = if op & 1 == 1 { (-(1 << (to - 1)), (1 << (to - 1)) - 1) } else { (0, (1 << to) - 1) };
                let n = 128 / from;
                lanes(to, |k| signed(if k < n { lane(a, from, k) } else { lane(b, from, k - n) }, from).clamp(least, most) as u64)
            }
            // The products of two lanes that are half as wide.
            0xBE | 0xBF => {
                let (b, a, high) = (pop(), pop(), u32::from(op == 0xBF) * 4);
                lanes(32, |k| lane(a, 16, high + k) * lane(b, 16, high + k))
            }
            0xBA => {
                let (b, a) = (pop(), pop());
                let product = |k| signed(lane(a, 16, k), 16).wrapping_mul(signed(lane(b, 16, k), 16));
                lanes(32, |k| product(2 * k).wrapping_add(product(2 * k + 1)) as u64)
            }
            0x7D | 0x7F => {
                let (x, from) = (pop(), if op == 0x7D { 8 } else { 16 });
                lanes(2 * from, |k| lane(x, from, 2 * k) + lane(x, from, 2 * k + 1))
            }
            0x95 | 0xB5 | 0xD5 => {
                let (b, a) = (pop(), pop());
                each(w, a, b, |a, b, _| a.wrapping_mul(b))
            }
            0x6F | 0x70 | 0x72 | 0x73 | 0x8F | 0x90 | 0x92 | 0x93 => {
                let (b, a) = (pop(), pop());
                let (plus, sign) = (op & 0x1F < 0x12, matches!(op & 0x1F, 0x0F | 0x12));
                each(w, a, b, |a, b, w| {
                    let (a, b) = if sign { (signed(a, w), signed(b, w)) } else { (a as i64, b as i64) };
                    let (least, most) = if sign { (-(1 << (w - 1)), (1 << (w - 1)) - 1) } else { (0, (1 << w) - 1) };
                    (if plus { a + b } else { a - b }).clamp(least, most) as u64
                })
            }
            // The rest is the same in each group of 32 codes.
            0x60.. => match (op - 0x60) % 0x20 {
                0x00 => each(w, pop(), 0, |x, _, w| signed(x, w).wrapping_abs() as u64),
                0x01 => each(w, pop(), 0, |x, _, _| x.wrapping_neg()),
                k @ 0x07..=0x0A => {
                    let x = pop();
                    extend(if k & 1 == 0 { x >> 64 } else { x }, w / 2, k < 0x09)
                }
                k @ 0x0B..=0x0D => {
                    let (by, x) = (pop() as u32 % w, pop());
                    each(w, x, 0, |x, _, w| match k {
                        0x0B => x << by,
                        0x0C => (signed(x, w) >> by) as u64,
                        _ => x >> by,
                    })
                }
                k @ (0x0E | 0x11) => {
                    let (b, a) = (pop(), pop());
                    each(w, a, b, |a, b, _| if k == 0x0E { a.wrapping_add(b) } else { a.wrapping_sub(b) })
                }
                k @ 0x16..=0x19 if w < 64 => {
                    let (b, a) = (pop(), pop());
                    each(w, a, b, |a, b, w| {
                        let less = if k % 2 == 0 { signed(a, w) < signed(b, w) } else { a < b };
                        if less == (k < 0x18) {
                            a
                        } else {
                            b
                        }
                    })
                }
                _ => panic!("no vector instruction {op:#x} here"),
            },
            _ => panic!("no vector instruction {op:#x} here"),
        };
        self.threads[t].stack.push(result);
        Ok(())
    }

    /// Whether the call synchronises.
    fn host_call(&mut self, t: usize, f: usize) -> Step<bool> {
        let (name, params, _) = &self.module.imports[f];
        let x = &mut self.threads[t];
        let args: Vec<u64> = x.stack.split_off(x.stack.len() - params).into_iter().map(|a| a as u64).collect();
        match name.as_str() {
            "vow.print_i64" => {
                let _ = writeln!(Out(&mut self.output), "{}", args[0] as i64);
            }
            "vow.print_bytes" => self.print(t, args[0] as u32 as u64, args[1] as u32 as u64)?,
            "vow.abort" => return Err(End::Abort(args[0] as i64)),
            "vow.cannot" => match args[0] {
                0 => return Ok(true),
                1 => return trap("would sleep"),
                _ => return trap("no thread"),
            },
            "vow.tick" => {}
            "vow.sleeping" => self.threads[t].about = Some(args[0] as u32 as u64),
            "vow.sys" if args[0] == 1 && args[1] == 1 => {
                self.print(t, args[2], args[3])?;
                self.threads[t].stack.push(args[3].into());
            }
            // `clock_gettime`: a clock that stands still.
            "vow.sys" if args[0] == 228 => {
                self.threads[t].sees = self.pages;
                let at = self.range(t, args[2] + self.module.base as u64, 16)?;
                self.plain(t, at, 16, true)?;
                self.memory[at..at + 16].fill(0);
                self.threads[t].stack.push(0);
            }
            // `SysOp::Discard`, which only programs for Linux and macOS have: for the others it is a write.
            "vow.sys" if args[0] == 28 => {
                self.threads[t].sees = self.pages;
                let at = self.range(t, args[1] + self.module.base as u64, args[2])?;
                self.plain(t, at, args[2] as usize, true)?;
                self.memory[at..at + args[2] as usize].fill(0xDB);
                self.threads[t].stack.push(0);
            }
            "wasi.thread-spawn" => {
                if self.started == self.host.threads {
                    self.threads[t].stack.push(u32::MAX.into());
                } else {
                    self.started += 1;
                    let id = self.threads.len() as u64;
                    self.instance((self.module.exports["wasi_thread_start"], vec![id, args[0]]), true, false);
                    self.threads[t].stack.push(id.into());
                }
                return Ok(true);
            }
            name => panic!("no function {name} here"),
        }
        Ok(false)
    }

    fn print(&mut self, t: usize, at: u64, n: u64) -> Step<()> {
        // The host sees to it that it knows the size.
        self.threads[t].sees = self.pages;
        let at = self.range(t, at + self.module.base as u64, n)?;
        self.plain(t, at, n as usize, false)?;
        self.output.extend_from_slice(&self.memory[at..at + n as usize]);
        Ok(())
    }
}

/// The lowest `w` bits.
fn low(w: u32) -> u128 {
    (1 << w) - 1
}

/// The lane of `w` bits with number `k`.
fn lane(x: u128, w: u32, k: u32) -> u64 {
    (x >> (w * k) & low(w)) as u64
}

/// A vector of what `f` gives for the number of each lane, of which it keeps `w` bits.
fn lanes(w: u32, f: impl Fn(u32) -> u64) -> u128 {
    (0..128 / w).fold(0, |x, k| x | (u128::from(f(k)) & low(w)) << (w * k))
}

/// The same for the lanes of two vectors, and their width.
fn each(w: u32, a: u128, b: u128, f: impl Fn(u64, u64, u32) -> u64) -> u128 {
    lanes(w, |k| f(lane(a, w, k), lane(b, w, k), w))
}

/// What `f` gives for the two lowest lanes of `from` bits, in the two lowest of `to` bits.
fn pair(x: u128, from: u32, to: u32, f: impl Fn(u64) -> u64) -> u128 {
    (0..2).fold(0, |y, k| y | u128::from(f(lane(x, from, k))) << (to * k))
}

/// The lanes of `w` bits in the lower half, twice as wide.
fn extend(x: u128, w: u32, sign: bool) -> u128 {
    lanes(2 * w, |k| if sign { signed(lane(x, w, k), w) as u64 } else { lane(x, w, k) })
}

fn signed(x: u64, w: u32) -> i64 {
    (x << (64 - w)) as i64 >> (64 - w)
}

fn all_ones(yes: bool) -> u64 {
    if yes {
        u64::MAX
    } else {
        0
    }
}

fn width_of(op: u16, all: [u16; 4]) -> u32 {
    8 << all.iter().position(|x| *x == op).unwrap()
}

/// A number of `w` bits, 32 or 64, of which every one of 32 is one of 64.
fn float(x: u64, w: u32) -> f64 {
    if w == 64 {
        f64::from_bits(x)
    } else {
        f32::from_bits(x as u32).into()
    }
}

fn bits(x: f64, w: u32) -> u64 {
    if w == 64 {
        x.to_bits()
    } else {
        (x as f32).to_bits().into()
    }
}

/// `fNN.min` or `fNN.max`.
fn best(a: u64, b: u64, w: u32, less: bool) -> u64 {
    let (x, y) = (float(a, w), float(b, w));
    if x.is_nan() || y.is_nan() {
        bits(f64::NAN, w)
    } else if x == y {
        // They differ only in the sign of a zero.
        if less {
            a | b
        } else {
            a & b
        }
    } else if (x < y) == less {
        a
    } else {
        b
    }
}

struct Out<'a>(&'a mut Vec<u8>);

impl Write for Out<'_> {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.0.extend_from_slice(s.as_bytes());
        Ok(())
    }
}

/// Calls a function whose arguments are on the stack.
fn enter(module: &Module, t: &mut Thread, f: usize) {
    let function = &module.functions[f];
    let locals = t.stack.len() - function.params;
    t.stack.resize(locals + function.locals, 0);
    t.frames.push(Frame { function: f, pc: 0, locals, labels: t.labels.len() });
}

fn leave(module: &Module, t: &mut Thread) {
    let f = t.frames.pop().unwrap();
    let results = module.functions[f.function].results;
    let from = t.stack.len() - results;
    t.stack.copy_within(from.., f.locals);
    t.stack.truncate(f.locals + results);
    t.labels.truncate(f.labels);
}

fn branch(module: &Module, t: &mut Thread, depth: usize) {
    let frame = t.frames.last_mut().unwrap();
    let open = t.labels.len() - frame.labels;
    if depth == open {
        return leave(module, t);
    }
    let k = t.labels.len() - 1 - depth;
    let l = t.labels[k];
    let from = t.stack.len() - l.arity;
    t.stack.copy_within(from.., l.height);
    t.stack.truncate(l.height + l.arity);
    t.labels.truncate(if l.again { k + 1 } else { k });
    frame.pc = l.to;
}
