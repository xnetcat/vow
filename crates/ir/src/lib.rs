//! The backend's input: a first-order, monomorphic, proof-free program.
//!
//! Lowering produces this from checked core terms after erasing everything ghost. Both
//! backends (`vow-backend`) must give a program the same observable behaviour: the same
//! lines printed and the same result from `main`.
//!
//! # Semantics
//!
//! - Evaluation is strict. Arguments and constructor fields are evaluated left to right.
//! - `i64` arithmetic wraps. Comparisons are signed.
//! - `Div` and `Rem` truncate toward zero. The divisor is never zero (the source program
//!   proved it), so a backend need not check. `Div(MIN, -1)` is `MIN` and `Rem(MIN, -1)`
//!   is `0`; a backend must produce these and must not trap.
//! - `PrintI64` writes the decimal value and `\n` to standard output and yields `Unit`.
//! - Data types are acyclic: a type's fields only mention types with a smaller `TypeId`.
//!   Values are plain values with no identity; a backend chooses the layout.
//! - A call in tail position to the enclosing function must not grow the stack. Programs
//!   express loops this way and may iterate billions of times.
//! - A `Local` may be read only inside the scope of its binder: the body of its `Let`,
//!   the body of its `MatchArm`, or anywhere in the function for a parameter.
//! - `main` takes no parameters and returns `I64`.
//!
//! # Floating point
//!
//! `F64` is IEEE 754 binary64, rounding to nearest, ties to even; subnormal numbers are
//! kept. A constant `F64(bits)` holds the value's bits.
//!
//! - All NaNs are one value. A backend may keep any NaN bits in registers and memory, as
//!   long as nothing a program computes depends on them: `FToBits` gives
//!   `0x7ff8000000000000` for every NaN, and a NaN given to the host (an argument of an
//!   import, the result of an export) has these bits. An `F64` constant that is a NaN has
//!   these bits too. `FStore` of a NaN writes the bits of some NaN: `FLoad` gives a NaN
//!   again, and which bits a `Load64` there gives is not specified, so a producer must not
//!   let the program's result depend on them.
//! - `FAdd` to `FDiv` and `FSqrt` are correctly rounded. `FNeg` and `FAbs` change only the
//!   sign.
//! - `FMin` and `FMax` give NaN when either operand is NaN, and take `-0.0` to be less than
//!   `0.0` (as WebAssembly).
//! - `FFloor`, `FCeil`, `FTrunc` and `FNearest` (ties to even) give an integral value with
//!   the sign of the operand, so `FCeil(-0.5)` is `-0.0`. They keep infinities.
//! - `FRound32` gives what `FLoad32` reads after an `FStore32` of the operand.
//! - `FEq`, `FLt` and `FLe` compare numbers: false when either side is NaN, and `0.0`
//!   equals `-0.0`.
//! - `FFromI64` rounds to the nearest, ties to even. `FToI64` truncates toward zero, gives
//!   the nearest `I64` when the value is outside its range, and 0 for NaN.
//!
//! # Sums that do not fit
//!
//! `AddOrStop(a, b, text)` is `Add(a, b)` if the exact sum is an `I64`; `SubOrStop` and `MulOrStop` are alike. If it is
//! not, the program ends as `Abort(134)` does, after what `text` says went to standard error. `text` is an `Int`, not negative and
//! below 2^31, the address of a message: the eight bytes there are its length, not 0, and it starts 16 bytes after them. It is
//! there when the program starts (`Program::data`), and nothing changes it. In WebAssembly the host gets
//! `abort(134 + 256 * text)` and reads the message from the memory; the interpreter ends with the same number.
//!
//! # Vectors
//!
//! `Simd` works on 16 or 32 bytes at once. `simd.rs` says what each operation means in terms of the numbers in
//! the lanes, which is the same on every target. A vector does not cross the host interface, and is no
//! constant: `Splat` and `Load` make one. NaNs are as above: the bits of one in a lane are not
//! specified, and no operation shows them.
//!
//! # Memory
//!
//! A program has one linear memory of bytes, addressed by `I64` offsets from zero. It
//! starts as [`Program::initial_memory`] bytes, which are 0 except where `Program::data` says
//! otherwise. `MemSize` gives its current size. `MemGrow(n)`
//! with `n > 0` extends it by exactly `n` zero bytes and yields the previous size, which
//! is the address of the first new byte; `MemGrow(0)` yields the size and changes
//! nothing; if `n < 0` or the memory cannot grow, it yields -1 and changes nothing. `Load64` and `Store64` read and write eight bytes, little endian;
//! `Load8` yields a byte zero-extended and `Store8` stores the low eight bits. `FLoad` and
//! `FStore` do as `Load64` and `Store64` with the bits of an `F64`. `Load16` and `Load32` yield two
//! or four bytes sign-extended, as `Load8S` does one, `Load16U` and `Load32U` zero-extended; `Store16` and `Store32` store the low 16 or 32 bits. `FLoad32` yields
//! the binary32 number in four bytes, which every `F64` can hold, and `FStore32` rounds to the
//! nearest one, ties to even: to an infinity from half a unit above the largest one on, and to
//! zeros and subnormal numbers as IEEE 754 says. A NaN stays one, with bits that are not specified.
//! `Fill64(addr, words, value)` stores `value` in `words` consecutive words of eight bytes,
//! the first at `addr`; with `words <= 0` it does nothing, whatever `addr` is. The source
//! program guarantees every access lies inside the memory, so a backend need not check;
//! the reference interpreter does check and reports an error. Programs that use no memory
//! operation have no memory.
//!
//! `PrintBytes(addr, len)` writes `len` bytes from memory to standard output with no
//! newline. `Abort(code)` ends the program at once: nothing after it runs, and the result
//! is `code` (the process exit status on Linux, low eight bits).
//!
//! # The outside world
//!
//! `Sys(op)` reads and writes files and sockets, tells the time and so on (`sys.rs`): the
//! table [`SYS_TABLE`] says for each operation which operands are addresses and what happens
//! to the memory behind them. A program that uses one has a memory. Output from `PrintI64`
//! and `PrintBytes` may be held back, but not beyond the end of the program, however it
//! ends, nor beyond the start of a `Sys` that could wait or observe it ([`Row::quiet`]).
//! When standard output cannot be written, a Linux program ends with status 1, whatever
//! `main` returns.
//!
//! # Threads
//!
//! `Par` and `Spawn` make calls that run at the same time as others, on one memory. The
//! producer guarantees that no two threads access the same byte at the same time unless both
//! only read it, or all of them do it with `LoadWord`, `StoreWord` and `Wait` at the same address,
//! a multiple of 8. A `LoadWord` then gives a value that the word had before or after, whole, and
//! nothing else follows from which it is. (With `Load64` it could be half of each: a processor
//! or an engine may take two steps for it.) Each `LoadWord` is a read of its own, made where the program has it: a loop that does nothing
//! but evaluate one sees in the end what another thread wrote. A backend may leave one out only if its value is not used, and
//! a `StoreWord` never.
//! What orders two accesses is: the start of a `Par` before its calls, and its calls before
//! what follows it; a `Spawn` before the thread it starts; and an `Unlock` before the next
//! `Lock` at that address that returns. So a backend may treat loads and
//! stores between these as those of a single thread, and the memory after a `Par` is that of
//! making its calls one after the other. A backend may do just that.
//!
//! - `Lock(addr)` takes the word at `addr`, which is 0 when the lock is free and in use
//!   by the backend otherwise. The thread that took it gives it back. 2 says that another thread may sleep until then, and any other
//!   value nothing about that; a thread may ask with `LoadWord`, but not in a program for WebAssembly, where a lock has only 4 bytes. The address of this word, and of the one
//!   that `Wait` and `Wake` have, is a multiple of 8.
//! - `Wait(addr, seen, ns)` returns when it finds that the word at `addr` is not `seen`, when
//!   a `Wake` at `addr` chose it, and when `ns` nanoseconds are over unless `ns` is negative; and it may return at any other time. No `Wake` is lost: when a thread changes
//!   the word and then calls `Wake`, every thread that saw the old value is in one of the
//!   first two cases. `seen` is compared in its low 32 bits at least. The word is changed with `StoreWord`,
//!   also under a lock, because a `Wait` looks at it without one.
//! - Each thread has one word of its own, `Own`, which is 0 when it starts. The calls of a
//!   `Par` run on threads that ran other calls before, so the word is what those left.
//! - Growing the memory is safe from any thread. Another one accesses the new part only after something that orders
//!   the two, as above, or in an export that got the address as an argument, never because of what a `LoadWord` or an
//!   import gave: an engine for WebAssembly may have to be asked for the new size first. What one `PrintI64` or `PrintBytes` writes
//!   stays in one piece.
//! - The program ends when `main` returns or any thread executes `Abort`, whatever the others
//!   do. When all wait for each other it does not end.
//!
//! In WebAssembly a program with a `Spawn` or one of the six operations above becomes a module that
//! shares its memory between instances, one for each thread (`wasmpar.rs` of `vow-backend`); one
//! that has only `Par`s makes their calls in order unless it is asked for threads. There
//! `Lock` and `Unlock` need a multiple of 4 as the address and `Wait` and `Wake` one of 8, and the
//! thread that a host does not let sleep must not reach a `Wait` that would.
//!
//! # The secret
//!
//! `Secret(k)` with `k < SECRET_WORDS` is a number that is drawn at random before the program starts
//! and is the same whenever and in whichever thread it is evaluated, until the program ends.
//! So a backend may compute it anywhere, once or often or not at all, but knows nothing about its
//! value: folding it to a number would put the secret into the file. Each word is drawn on
//! its own, from the system's source for keys (`getrandom`, or the host in WebAssembly, below); without one the program
//! does not start. The reference interpreter takes fixed numbers unless it is given others.
//! They are there for hash functions (`std/table/key.vow`), and what a program does must not depend on them but in time:
//! that is up to the producer.
//!
//! # Host interface
//!
//! `imports` are functions provided by the host, called with `CallImport`. Their
//! parameters are `I64`, `F64` or `Bool` and their result is `I64`, `F64`, `Bool` or
//! `Unit`. In WebAssembly each becomes an import with the given module and name, every
//! parameter a Wasm `i64` (`Bool` as 0 or 1) or an `f64` for an `F64`, and the result an
//! `i64`, an `f64` or nothing. A program with any
//! import cannot be compiled for Linux. `exports` are functions the host may call, with
//! parameters of type `I64`, `F64` or `Bool` and a result of type `I64`, `F64`, `Bool` or `Unit`; in
//! WebAssembly each is exported under its name next to `main`, and on Linux they are
//! ignored. A `Bool` from the host is normalised on entry: any non-zero value a host passes
//! for a `Bool` parameter of an export, or returns as the `Bool` result of an import,
//! counts as true. A `Bool` given to the host is always 0 or 1. A WebAssembly module with a memory exports
//! it as `memory`, so no export may have that name. The builtin host
//! functions are imported from module `vow` only when the program uses them:
//! `print_i64 (i64)`, `print_bytes (i32 addr, i32 len)`, whose arguments the host reads as
//! unsigned, `abort (i64)`, whose low eight bits are the status and whose others the address of a message or 0, and `sys (number, a0, .., a5) -> result`, all `i64`, for every
//! `Sys` operation; addresses are offsets into the exported memory. A `Secret(k)` is the immutable global
//! `vow.secret0`, .., of type `i64`: the host gives each a random value of 64 bits for each instance.
//! - `vow_backend::validate` enforces these invariants and the size limits in
//!   `vow_backend::limits`. A program it accepts compiles on both targets.

pub mod foreign;
mod simd;
mod sys;

pub use simd::{Lanes, Simd, SimdOp};
pub use sys::processor;
pub use sys::{
    hold, spawn, Extent, Row, SysArg, SysOp, DISCARD, FIRST_HANDLE, GET_FLAGS, GET_LOCK, HOLD_TEXT, LINK_ITSELF, LOCK_BYTES, MAX_SYS_ARGS,
    NONBLOCK, POLL_BYTES, ROUND_KEYS, SET_LOCK, SPAWN_WORDS, STAT_BYTES, SYS_TABLE, TIMESPEC_BYTES,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TypeId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FuncId(pub u32);

/// Indexes `Func::locals`. Parameters are locals `0..params`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LocalId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    I64,
    Bool,
    /// Carries no information.
    Unit,
    Data(TypeId),
    /// IEEE 754 binary64.
    F64,
    /// A vector of 16 bytes, and one of 32 (`simd.rs`).
    V128,
    V256,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Program {
    /// Indexed by `TypeId`.
    pub types: Vec<TypeDef>,
    /// Indexed by `FuncId`.
    pub funcs: Vec<Func>,
    pub main: FuncId,
    /// Host functions, indexed by `ImportId`.
    pub imports: Vec<Import>,
    /// Functions the host may call, besides `main`. Names are distinct and not `main`.
    pub exports: Vec<Export>,
    /// What the memory holds at the start where it is not 0: bytes at an address, in
    /// ascending order and without overlap.
    pub data: Vec<(i64, Vec<u8>)>,
}

/// The size in bytes of the linear memory when a program starts, unless its data needs more.
pub const INITIAL_MEMORY: i64 = 65536;

/// Where the constants begin that have pages for themselves ([`Program::constants`]). No system has larger pages.
pub const CONSTANTS: i64 = INITIAL_MEMORY;

impl Program {
    /// The message of a program that ended itself with one, which is at this address ([`PrimOp::AddOrStop`]).
    pub fn message(&self, at: i64) -> String {
        let word = |b: &[u8]| Some(i64::from_le_bytes(b.get(..8)?.try_into().ok()?));
        let found = self.data.iter().find_map(|(start, bytes)| {
            let rest = bytes.get(usize::try_from(at.checked_sub(*start)?).ok()?..)?;
            rest.get(16..)?.get(..usize::try_from(word(rest)?).ok()?)
        });
        String::from_utf8_lossy(found.unwrap_or(b"a number does not fit")).trim_end().to_string()
    }

    /// The messages of the program ([`PrimOp::AddOrStop`]), each once: which piece of the data it is in, and where in that. It is two
    /// words, its length and how many bytes there is room for, and those bytes. They are all that says at which place in its text the
    /// program ends itself: nothing else of a program depends on them.
    pub fn messages(&self) -> Vec<(usize, std::ops::Range<usize>)> {
        let mut at = std::collections::BTreeSet::new();
        for f in &self.funcs {
            f.body.each(&mut |e| {
                if let Expr::Prim { op: PrimOp::AddOrStop | PrimOp::SubOrStop | PrimOp::MulOrStop, args } = e {
                    at.extend(args.get(2).and_then(|a| if let Expr::Int(at) = a { Some(*at) } else { None }));
                }
            });
        }
        let place = |at: i64| {
            let piece = self.data.partition_point(|(from, _)| *from <= at).checked_sub(1)?;
            let (from, bytes) = &self.data[piece];
            let start = usize::try_from(at - from).ok()?;
            let word = |k: usize| usize::try_from(i64::from_le_bytes(*bytes.get(start + 8 * k..)?.first_chunk()?)).ok();
            let (length, room) = (word(0)?, word(1)?);
            let end = (start + 16).checked_add(room).filter(|end| length <= room && *end <= bytes.len())?;
            Some((piece, start..end))
        };
        at.into_iter().filter_map(place).collect()
    }

    /// The functions that are called from outside, besides `main`: the exports, and those that a function
    /// of C gets.
    pub fn entries(&self) -> impl Iterator<Item = FuncId> + '_ {
        let given = self.imports.iter().filter_map(|i| i.c.as_ref()).flat_map(|c| c.entries());
        self.exports.iter().map(|e| e.func).chain(given.map(|e| e.func))
    }

    /// Whether it calls C.
    pub fn calls_c(&self) -> bool {
        self.imports.iter().any(|i| i.c.is_some())
    }

    /// The data that nothing writes to: the last piece, if it begins at [`CONSTANTS`]. Nothing uses the addresses between it and the
    /// piece before, and none behind it up to the next multiple of [`INITIAL_MEMORY`]. So these pages can be those of the file.
    pub fn constants(&self) -> Option<&[u8]> {
        self.data.last().filter(|(at, bytes)| *at == CONSTANTS && !bytes.is_empty()).map(|(_, bytes)| bytes.as_slice())
    }

    /// The size in bytes of the linear memory when the program starts: a multiple of
    /// `INITIAL_MEMORY`, and the least one that holds the data.
    pub fn initial_memory(&self) -> i64 {
        let end = self.data.last().map_or(0, |(at, bytes)| at + bytes.len() as i64);
        INITIAL_MEMORY * ((end.max(1) - 1) / INITIAL_MEMORY + 1)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ImportId(pub u32);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Import {
    pub module: String,
    pub name: String,
    /// `I64`, `F64` or `Bool` only.
    pub params: Vec<Ty>,
    /// `I64`, `F64`, `Bool` or `Unit`; of a function of C also a type with one constructor that has
    /// what it gives.
    pub ret: Ty,
    /// For a function of C: `module` is the library, as the program names it.
    pub c: Option<Box<foreign::Foreign>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Export {
    pub name: String,
    pub func: FuncId,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeDef {
    pub name: String,
    /// At least one constructor. Types with none never reach the backend.
    pub ctors: Vec<CtorDef>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CtorDef {
    pub name: String,
    pub fields: Vec<Ty>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Func {
    pub name: String,
    /// The number of parameters; their types are `locals[0..params]`.
    pub params: u32,
    /// The type of every local in the function, parameters first.
    pub locals: Vec<Ty>,
    pub ret: Ty,
    pub body: Expr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PrimOp {
    /// `(I64, I64) -> I64`
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    /// `(I64, I64) -> I64`, bit by bit
    And,
    Or,
    Xor,
    /// `(x: I64, count: I64) -> I64`. The count is taken modulo 64 (its low six bits), so
    /// every count is defined, as on both targets.
    Shl,
    /// As `Shl`, filling with zeros from the left (logical).
    ShrU,
    /// As `Shl`, filling with copies of the sign bit (arithmetic).
    ShrS,
    /// `(I64, I64) -> Bool`
    Eq,
    Lt,
    Le,
    /// `(I64) -> Unit`
    PrintI64,
    /// `(addr: I64) -> I64`
    Load64,
    /// `(addr: I64, value: I64) -> Unit`
    Store64,
    /// `(addr: I64) -> I64`, zero-extended
    Load8,
    /// `(addr: I64, value: I64) -> Unit`, stores the low eight bits
    Store8,
    /// `(addr: I64, words: I64, value: I64) -> Unit`, stores `value` in each of the words
    Fill64,
    /// `() -> I64`, the current size of the memory in bytes
    MemSize,
    /// `(bytes: I64) -> I64`, the previous size
    MemGrow,
    /// `(addr: I64, len: I64) -> Unit`
    PrintBytes,
    /// `(code: I64) -> Unit`, does not return
    Abort,
    /// `(F64, F64) -> F64`
    FAdd,
    FSub,
    FMul,
    FDiv,
    FMin,
    FMax,
    /// `(F64) -> F64`
    FSqrt,
    FAbs,
    FNeg,
    FFloor,
    FCeil,
    FTrunc,
    /// `(F64) -> F64`, to the nearest integral value, ties to even
    FNearest,
    /// `(F64) -> F64`, to the nearest binary32 number, ties to even
    FRound32,
    /// `(F64, F64) -> Bool`
    FEq,
    FLt,
    FLe,
    /// `(I64) -> F64`, the nearest value
    FFromI64,
    /// `(F64) -> I64`, truncating and saturating; 0 for NaN
    FToI64,
    /// `(bits: I64) -> F64`
    FFromBits,
    /// `(F64) -> I64`, the bits; `0x7ff8000000000000` for every NaN
    FToBits,
    /// `(addr: I64) -> F64`
    FLoad,
    /// `(addr: I64, value: F64) -> Unit`
    FStore,
    /// `(I64, ..) -> I64`: one operation of the outside world, with an operand for each entry
    /// of its row in [`SYS_TABLE`]. See the documentation of `sys.rs`.
    Sys(SysOp),
    /// `(addr: I64) -> Unit`: waits until the lock at `addr` is free, and takes it
    Lock,
    /// `(addr: I64) -> Unit`: gives the lock at `addr` back
    Unlock,
    /// `(addr: I64, seen: I64, ns: I64) -> Unit`: sleeps while the word at `addr` is `seen`, but no
    /// longer than `ns` nanoseconds if that is not negative
    Wait,
    /// `(addr: I64, count: I64) -> Unit`: wakes at most `count` threads that sleep at `addr`
    Wake,
    /// `() -> I64`, the word that belongs to this thread; 0 at its start
    Own,
    /// `(value: I64) -> Unit`, sets that word
    SetOwn,
    /// `(addr: I64) -> I64`, sign-extended
    Load16,
    Load32,
    /// The same of a byte
    Load8S,
    /// `(addr: I64) -> I64`, two or four bytes zero-extended
    Load16U,
    Load32U,
    /// `(addr: I64, value: I64) -> Unit`, stores the low 16 or 32 bits
    Store16,
    Store32,
    /// `(addr: I64) -> F64`, a binary32 number
    FLoad32,
    /// `(addr: I64, value: F64) -> Unit`, rounds to binary32
    FStore32,
    /// `() -> I64`: this word of the process's secret, below [`SECRET_WORDS`]
    Secret(u8),
    /// `(I64, I64) -> I64`: the high 64 bits of the 128-bit product of the two numbers without
    /// sign
    MulHigh,
    /// `(high: I64, low: I64, d: I64) -> I64`: `(high * 2^64 + low) / d` without the fraction, all without sign. `high < d`, so it is below 2^64.
    /// Only x86-64 has it, and only the backend makes one.
    DivWide,
    /// `(addr: I64) -> I64`: as `Load64`, of a word at a multiple of 8 that another thread may
    /// be writing with `StoreWord`
    LoadWord,
    /// `(addr: I64, value: I64) -> Unit`: as `Store64`, of a word at a multiple of 8 that
    /// other threads may be reading with `LoadWord`
    StoreWord,
    /// `(addr: I64) -> I64`: as `Load64`, of a word that holds how many elements or bytes are in the block there: a
    /// number from 0 to [`MAX_LEN`]. The producer promises that, and the interpreter looks. The code generators use it to
    /// tell which sums of lengths fit.
    LoadLen,
    /// `(I64) -> I64`: how many zeros are below the lowest bit that is set; 64 for 0
    Ctz,
    /// `(I64, I64, text: I64) -> I64`: as `Add`, `Sub` and `Mul` if the exact result is an `I64`. If it is not, the
    /// program ends and says why; see "Sums that do not fit" above.
    AddOrStop,
    SubOrStop,
    MulOrStop,
    /// An operation on vectors, with the types of [`Simd::signature`]. See the documentation of
    /// `simd.rs`.
    Simd(Simd),
}

/// The most elements that a block of memory holds, each of a byte or more: no program gets a larger block than that.
pub const MAX_LEN: i64 = 1 << 40;

/// The function that makes room in a text that is full, and the beginning of the names of those that do it for vectors.
pub const STR_GROW: &str = "rt.str_grow";
pub const VEC_GROW: &str = "Vec.grow";

/// Whether the function of this name makes room in a container that is full. A program calls it seldom and from loops that fill
/// one, so the code generators leave it a function: as a part of the loop it would take the registers of what runs in every turn.
pub fn makes_room(name: &str) -> bool {
    name == STR_GROW || name.strip_prefix(VEC_GROW).is_some_and(|n| n.is_empty() || n.starts_with('.'))
}

/// The function that waits after a signal for what is left of a time limit. It runs seldom, too, and stays a function for the same reason.
pub const IO_WAIT: &str = "Io.wait";

/// How many words the secret of a process has.
pub const SECRET_WORDS: u8 = 5;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    Local(LocalId),
    Int(i64),
    Bool(bool),
    Unit,
    /// Evaluates `val`, stores it in `local`, then evaluates `body`. Each `LocalId` is
    /// assigned by exactly one `Let` or `MatchArm` binder, or is a parameter.
    Let {
        local: LocalId,
        val: Box<Expr>,
        body: Box<Expr>,
    },
    Call {
        func: FuncId,
        args: Vec<Expr>,
    },
    /// Calls a host function.
    CallImport {
        import: ImportId,
        args: Vec<Expr>,
    },
    Prim {
        op: PrimOp,
        args: Vec<Expr>,
    },
    /// Builds a value of `ty` with constructor number `ctor`.
    Ctor {
        ty: TypeId,
        ctor: u32,
        args: Vec<Expr>,
    },
    /// `cond` has type `Bool`; both branches have type `result`.
    If {
        cond: Box<Expr>,
        then: Box<Expr>,
        els: Box<Expr>,
        result: Ty,
    },
    /// `scrut` has type `Data(ty)`. `arms[i]` handles constructor `i`; there is one arm
    /// per constructor. Every arm body has type `result`.
    Match {
        scrut: Box<Expr>,
        ty: TypeId,
        arms: Vec<MatchArm>,
        result: Ty,
    },
    /// An `F64` constant by its bits. A NaN has the bits `0x7ff8000000000000`.
    F64(u64),
    /// Evaluates the arguments of all `calls`, in order, then makes the calls, at the same
    /// time or in any order, waits for all of them, stores their results, and evaluates
    /// `body`. A result is in scope only in `body`.
    Par {
        calls: Vec<ParCall>,
        body: Box<Expr>,
    },
    /// Evaluates the arguments, starts a thread that calls `func`, which returns `Unit`, and
    /// goes on: `Unit`.
    Spawn {
        func: FuncId,
        args: Vec<Expr>,
    },
}

impl Expr {
    /// Calls `f` for this expression and every one in it.
    pub fn each<'e>(&'e self, f: &mut dyn FnMut(&'e Expr)) {
        f(self);
        match self {
            Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
            Expr::Let { val, body, .. } => [val, body].into_iter().for_each(|e| e.each(f)),
            Expr::Call { args, .. }
            | Expr::Spawn { args, .. }
            | Expr::Prim { args, .. }
            | Expr::CallImport { args, .. }
            | Expr::Ctor { args, .. } => args.iter().for_each(|e| e.each(f)),
            Expr::If { cond, then, els, .. } => [cond, then, els].into_iter().for_each(|e| e.each(f)),
            Expr::Match { scrut, arms, .. } => {
                scrut.each(f);
                arms.iter().for_each(|a| a.body.each(f));
            }
            Expr::Par { calls, body } => {
                calls.iter().flat_map(|c| &c.args).for_each(|e| e.each(f));
                body.each(f);
            }
        }
    }
}

/// One call of a [`Expr::Par`] and the local that gets its result, assigned like that of a
/// `Let`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ParCall {
    pub local: LocalId,
    pub func: FuncId,
    pub args: Vec<Expr>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MatchArm {
    /// One local per field of the constructor, in order.
    pub binders: Vec<LocalId>,
    pub body: Expr,
}
