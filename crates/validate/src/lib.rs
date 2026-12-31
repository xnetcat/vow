//! Checks what the native code generators of `vow-backend` made of a program: every function, in every build that
//! asks for it. It shares no code with them, not even tables, and finds out for itself what they decided.
//!
//! # What is checked
//!
//! [`check`] gets the finished machine code and, for each function, the graph it was made from ([`Function`]) with a
//! list that says which bytes are for which instruction and where these find their operands ([`Point`]). It reads the
//! bytes (`x86.rs`, `arm64.rs`), follows what each register and each word of the stack holds (`machine.rs`,
//! `follow.rs`), and refuses the program unless
//!
//! - each instruction finds each operand where the list says, on every way through the function: no value was
//!   overwritten, spilled to a place that another one has, moved in the wrong order or lost in a call;
//! - it reads no other register and no other word of the stack than those of its operands, and writes the register
//!   that the list says for its result;
//! - each result is written on every way through the code of its instruction, and made of all operands (`origin.rs`);
//!   the same holds for what a store and a branch look at, and constants have to be in the code. An operand that
//!   may be missing is in [`Inst::loose`];
//! - the kinds of steps that the instruction is for are among those that made the result ([`Inst::steps`], [`work`]), and
//!   where it only moves words, each word of the result is the right one ([`Inst::words`]);
//! - for some numbers as operands, its code leaves what the instruction means ([`meaning`]): it runs on a model of the
//!   processor (`trial.rs`), along all jumps, and so does a branch by a comparison of floats;
//! - it reads and writes the memory of the program where the graph does, and as much ([`Access`]), and extends a number of
//!   fewer than 64 bits as the graph says; an address that is only computed is that of the graph, too;
//! - a word of the runtime is read from the place where the runtime has it ([`Runtime`]), and an address that is compared
//!   with the size of the memory ends the program if it is not below;
//! - a jump, a choice or a result by a comparison of two integers of 64 bits asks what the graph asks ([`Test`]),
//!   and if it is between two constants, takes the side that is right for them;
//! - a sum that ends the program if its result does not fit does so, with its message ([`Inst::stops`]);
//! - a function that is there twice asks for the processor, and goes to the second one only if it has what that needs;
//! - each jump goes to a block that follows in the graph, and each entry of a jump table to the right one; a jump by a table
//!   is by the entry of the number, and only for numbers that have one;
//! - a call passes its arguments and takes its results where the called function has them, and that is the function
//!   of the graph, or the routine that has the number;
//! - a function returns with the stack pointer and the return address it began with, gives back the registers that
//!   belong to its caller, and writes nothing to the caller's part of the stack but its results.
//!
//! What a call destroys is not taken from the code generator. It is what is left of the registers when the bytes of
//! the called function have been followed to each of its ends.
//!
//! # What is not
//!
//! - What the bytes of an instruction compute for all numbers. The trial is with a few of them, chosen for the operation.
//! - What the code of a loop in vector instructions computes, which has no graph.
//! - That there are no other numbers than those with an edge, where the graph says so ([`End::Switch`]).
//! - That an address is within the memory of the program.
//! - What the runtime does (allocation, output, threads). Its convention for calls is taken for granted.
//!
//! The model of memory is that of the compiler: a program's loads and stores do not touch the stack.

mod arm64;
mod follow;
mod list;
mod machine;
pub mod meaning;
mod origin;
pub mod passes;
mod question;
mod routine;
#[cfg(test)]
mod tests;
mod trial;
pub mod work;
mod x86;

pub use list::List;
pub use machine::Reg;
use meaning::{Asks, Meaning};
use std::collections::HashMap;
use vow_core::workers::Workers;
use work::Works;

/// The number of a value in [`Function::words`].
pub type Value = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arch {
    X86_64,
    Arm64,
}

/// A function as it is before registers are allocated: a graph of blocks in which each value has one definition.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    /// How many words of 64 bits each value has: 1, 2 or 4.
    pub words: Vec<u8>,
    pub params: Vec<Value>,
    pub blocks: Vec<Block>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub params: Vec<Value>,
    pub insts: Vec<Inst>,
    pub end: End,
}

/// An operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arg {
    Value(Value),
    Const(u64),
}

impl Default for Arg {
    fn default() -> Arg {
        Arg::Const(0)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inst {
    pub does: Does,
    pub args: List<Arg>,
    pub results: List<Value>,
    /// The first two operands are compared, and the outcome decides something: the code may use a comparison of them
    /// that was there before.
    pub compares: bool,
    /// The operands that the code may leave out, one bit each: the result does not depend on them, or they are a 0 that
    /// stands for nothing.
    pub loose: u32,
    /// The bits of the second operand that count, if it says how far to shift.
    pub count: Option<u64>,
    /// The word of the first operand that the result is made of, if it is only one: 0 or 1.
    pub word: Option<u8>,
    /// The result is this operand, so there may be no code if it goes where that is.
    pub same: Option<u8>,
    /// For several instructions with one code, which read or write words next to each other: where the word of this one
    /// is, in bytes from something that is the same for all of them.
    pub beside: i64,
    /// What it asks of them, between integers. With two operands the result is 1 if it holds, else 0. With four it is the
    /// third one if it holds, else the fourth one.
    pub test: Option<Test>,
    pub memory: Memory,
    /// The result is this, as the condition that decides it is known before the program runs.
    pub is: Option<Arg>,
    /// The program ends here if the result of the sum is not an integer of 64 bits.
    pub stops: Option<Stop>,
    /// The kinds of steps that have to be among those to the result, or to what is stored, on every way to it. Each entry is a
    /// choice of one of several. At most [`STEPS`] with those of [`Stop::steps`].
    pub steps: &'static [Works],
    /// The words of the result are these of the operands: which operand, and which word of it.
    pub words: &'static [(u8, u8)],
    /// What it computes: the code runs for some operands.
    pub meaning: Meaning,
    /// What a call may do to what is no value.
    pub touches: Touches,
}

/// What a call may do besides giving results.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Touches {
    /// Write to the memory.
    pub memory: bool,
    /// Change its size.
    pub size: bool,
}

impl Touches {
    /// What two may do together.
    pub fn and(self, other: Touches) -> Touches {
        Touches { memory: self.memory | other.memory, size: self.size | other.size }
    }
}

/// The most entries in [`Inst::steps`] and [`Stop::steps`].
pub const STEPS: usize = 8;

/// How the program ends if a sum does not fit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stop {
    /// The address of the message in the memory of the program.
    pub text: u64,
    /// The code finds it out by a comparison of two words, which are different then, and not by the flag for an overflow:
    /// a product on ARM64.
    pub differs: bool,
    /// As [`Inst::steps`], for what decides whether the program ends.
    pub steps: &'static [Works],
}

/// A question about two integers `a` and `b`: `a is b`, or with `and`, `(a & b) is 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Test {
    pub and: bool,
    pub is: Is,
    /// The result is not the last operand if it does not hold, but something made of it.
    pub made: bool,
}

/// How two integers compare. The last four take them as numbers without a sign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Is {
    Same,
    Different,
    Less,
    LessOrSame,
    More,
    MoreOrSame,
    Below,
    BelowOrSame,
    Above,
    AboveOrSame,
}

impl Is {
    /// The opposite.
    fn not(self) -> Is {
        match self {
            Is::Same => Is::Different,
            Is::Different => Is::Same,
            Is::Less => Is::MoreOrSame,
            Is::LessOrSame => Is::More,
            Is::More => Is::LessOrSame,
            Is::MoreOrSame => Is::Less,
            Is::Below => Is::AboveOrSame,
            Is::BelowOrSame => Is::Above,
            Is::Above => Is::BelowOrSame,
            Is::AboveOrSame => Is::Below,
        }
    }

    /// The same question with the numbers exchanged.
    fn turned(self) -> Is {
        match self {
            Is::Less => Is::More,
            Is::LessOrSame => Is::MoreOrSame,
            Is::More => Is::Less,
            Is::MoreOrSame => Is::LessOrSame,
            Is::Below => Is::Above,
            Is::BelowOrSame => Is::AboveOrSame,
            Is::Above => Is::Below,
            Is::AboveOrSame => Is::BelowOrSame,
            same => same,
        }
    }
}

/// What an instruction does in memory besides its own function's part of the stack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Memory {
    Nothing,
    /// The result is this word, which belongs to the runtime.
    Runtime(Word),
    /// The program ends if the operand is not below this word, as a number without a sign.
    Below(Word),
    Access(Box<Access>),
    /// It touches none, but the result is the address that the access has, without what [`Image::memory`] adds.
    Address(Box<Access>),
}

/// A word that belongs to the runtime.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word {
    /// How many bytes the memory has, and 7 fewer, which is the end for the address of a word.
    Size,
    Size7,
    /// What the thread knows itself by.
    Own,
}

/// Where the words of the runtime are.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Runtime {
    pub size: Vec<Hop>,
    pub size_7: Vec<Hop>,
    pub own: Vec<Hop>,
    /// The byte that says whether the processor has what the code of a function for some processors only needs.
    pub processor: Vec<Hop>,
}

impl Runtime {
    fn of(&self, word: Word) -> &[Hop] {
        match word {
            Word::Size => &self.size,
            Word::Size7 => &self.size_7,
            Word::Own => &self.own,
        }
    }
}

/// One load on the way to a word of the runtime. The last one reads the word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hop {
    pub from: From,
    pub disp: i64,
    pub bytes: u16,
    pub segment: Option<Segment>,
}

/// To what the address of a [`Hop`] is relative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum From {
    Nothing,
    /// One of the registers that never change.
    Reg(Reg),
    /// What the load before this one has read.
    Last,
}

/// A segment of x86-64 that belongs to the thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Segment {
    Fs,
    Gs,
}

/// How a number in memory becomes a value of 64 bits, or a value such a number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Extend {
    /// It has as many bits.
    Whole,
    /// Zeros above it, or copies of its highest bit.
    Zero,
    Sign,
    /// It is a float of 32 bits.
    Single,
}

/// One load or store in the memory of the program, at `base + (index << shift) + disp` relative to [`Image::memory`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Access {
    pub base: Arg,
    pub index: Arg,
    pub shift: u8,
    pub disp: i64,
    pub bytes: u16,
    pub extend: Extend,
    pub load: bool,
    pub store: bool,
    /// The value that a store writes as it is, or the lowest bytes of which, if it is one of that kind.
    pub value: Option<Arg>,
    /// Other threads may use the word meanwhile: it is read or written where the graph says so, and as often.
    pub shared: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Does {
    /// The result is the operand. No code is for it but moves, which are followed.
    Copy,
    /// The result is this constant, of one word or two.
    Const([u64; 2]),
    /// The result is this word of the process's secret.
    Secret(u8),
    /// The result is what this register holds from the start of the program on. No code is for it.
    Held(Reg),
    /// Calls the function of this number.
    Call(u32),
    /// Calls the routine of this number, which is not one of the functions.
    Routine(u32),
    /// Computes the results from the operands and from memory.
    Compute,
    /// The same, but something else may depend on it: it is there even if nothing needs its results.
    Effect,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    pub to: u32,
    pub args: Vec<Arg>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    Jump(Edge),
    /// Goes to the first one if a condition on the operands holds. `known`: whether it does, if it depends on constants only.
    /// Then the code may have this way only.
    Branch {
        args: Vec<Arg>,
        edges: [Edge; 2],
        known: Option<bool>,
        /// The condition, if it is one between integers.
        test: Option<Test>,
        /// The same, if it is one between floats.
        real: Option<Asks>,
    },
    /// Goes to the edge of this number, and for a number without an edge, without a sign, to the last one. `exact`: there are
    /// no such numbers, which is what the program says, and the code need not ask.
    Switch {
        arg: Arg,
        edges: Vec<Edge>,
        exact: bool,
    },
    Ret(Vec<Arg>),
    /// Returns what the function of this number does.
    Tail(u32, Vec<Arg>),
    /// Ends the program.
    Exit(Arg),
}

/// Where the code has a value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Place {
    Reg(Reg),
    /// On the stack, so many bytes above the stack pointer.
    Stack(i64),
    /// It is a constant, of one word or two.
    Const([u64; 2]),
    Secret(u8),
    /// It has none, as nothing needs it.
    #[default]
    Nowhere,
}

/// The code of one instruction of the graph, or of several in a row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Point {
    pub block: u32,
    /// The number of the first instruction in the block; that of the end is one more than the last one's.
    pub first: u32,
    pub count: u32,
    /// The addresses of its first byte and behind its last one. For the end of a block the second one is behind all
    /// code of the block.
    pub from: u64,
    pub to: u64,
    /// The places of the operands at the first address, and of the results at the last one, of all instructions
    /// one after the other. For a `Ret` and a `Tail` there are none: their places are those of the function.
    pub args: List<Place>,
    pub results: List<Place>,
}

/// A function and its code. A function that has code for several kinds of processors is there once for each.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Compiled {
    /// The number that calls have.
    pub number: u32,
    pub source: Function,
    pub start: u64,
    /// Where it finds its arguments when it starts, relative to the stack pointer then.
    pub params: Vec<Place>,
    /// Where its results are when it returns, relative to the same. `None`: it has no `Ret`.
    pub results: Option<Vec<Place>>,
    /// The address of each block; `None` for one that only jumps on and has no code.
    pub blocks: Vec<Option<u64>>,
    /// In the order of the graph's instructions within each block.
    pub points: Vec<Point>,
}

/// Code that the graph calls and that is not of the program: between it and a function of C, or a routine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stub {
    /// The number under which [`Does::Call`] and [`End::Tail`], or [`Does::Routine`], have it.
    pub number: u32,
    pub name: String,
    pub start: u64,
    /// Where it finds its arguments and leaves its results, as in [`Compiled`].
    pub params: Vec<Place>,
    pub results: Vec<Place>,
}

/// A program for a processor.
#[derive(Clone, Debug)]
pub struct Image<'a> {
    pub arch: Arch,
    /// The address of the first byte of `code`.
    pub origin: u64,
    pub code: &'a [u8],
    /// In the order they were generated.
    pub functions: Vec<Compiled>,
    /// Routines that are called but never return.
    pub ends: Vec<u64>,
    /// Those among them that end the program as [`End::Exit`] says, with the status that they stand for. `None`: it is in the
    /// register where the system takes it.
    pub exits: Vec<(u64, Option<u64>)>,
    /// The routines of the runtime and the loops in vector instructions that the graph calls.
    pub routines: Vec<Stub>,
    /// Routines without calls that the code generator made for this program: they are followed, too.
    pub leaves: Vec<u64>,
    /// The code between the program and C. It is of the runtime, and is not followed.
    pub stubs: Vec<Stub>,
    /// The routine that ends the program because a sum does not fit, with the register in which it finds the message.
    pub overflow: Option<(u64, Reg)>,
    /// The registers that hold the same all the time, and that no value says it is in: the address of the memory and what
    /// belongs to the thread.
    pub always: Vec<Reg>,
    /// How many bytes below the stack pointer nobody but the program writes.
    pub below: i64,
    /// Where the words of the secret are: relative to a register, or absolute.
    pub secret: (Option<Reg>, i64),
    pub secret_words: u8,
    /// What the code adds to the addresses in the memory of the program, if no value of the graph has that in it: what one
    /// of the registers holds that never change ([`Image::always`]), and a constant.
    pub memory: (Option<Reg>, i64),
    /// The memory is relative to the segment register `gs`, as in a library for x86-64.
    pub gs: bool,
    pub runtime: Runtime,
}

/// What was checked.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Report {
    pub functions: usize,
    pub instructions: usize,
    /// Of the machine.
    pub steps: usize,
    /// The operands that are constants: those that are in the code as they are, and those that are not, as the code
    /// computes with something else.
    pub constants: usize,
    pub unseen: usize,
    /// The most words that were told apart at one time, on which the memory depends that this takes.
    pub tokens: usize,
    /// The conditions between integers that were compared with the graph.
    pub conditions: usize,
    /// What was compared of the passes before that. Whoever calls [`passes::settle`] puts it there.
    pub passes: passes::Compared,
}

impl Report {
    /// That of no program.
    pub const NOTHING: Report = Report {
        functions: 0,
        instructions: 0,
        steps: 0,
        constants: 0,
        unseen: 0,
        tokens: 0,
        conditions: 0,
        passes: passes::Compared::NOTHING,
    };
}

/// Why the code is not that of the graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fault {
    pub function: String,
    /// The number of the block, and of the instruction in it.
    pub at: Option<(u32, u32)>,
    pub address: u64,
    pub message: String,
}

impl std::fmt::Display for Fault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "in `{}`", self.function)?;
        if let Some((b, i)) = self.at {
            write!(f, ", block {b}, instruction {i}")?;
        }
        write!(f, ", at {:#x}: {}", self.address, self.message)
    }
}

/// Follows all code of the program.
pub fn check(image: &Image) -> Result<Report, Fault> {
    check_with(image, Workers::default())
}

/// [`check`] on several threads, with the same answer.
pub fn check_with(image: &Image, workers: Workers) -> Result<Report, Fault> {
    let mut kept: HashMap<u64, machine::Kept> = HashMap::new();
    for at in &image.leaves {
        let k = routine::follow(image, *at).map_err(|(address, message)| Fault {
            function: "a loop in vector instructions".into(),
            at: None,
            address,
            message,
        })?;
        kept.insert(*at, k);
    }
    follow::program(image, kept, workers)
}
