//! The runtime library: an allocator, byte helpers, strings, and the per-type helpers
//! that move flattened values in and out of memory. Every function is an ordinary IR
//! [`Func`] built here, and only the ones a program uses are added to it (see
//! [`FnTable`]), so a program that allocates nothing has no memory.
//!
//! # Memory map
//!
//! Every slot is an `i64`, little endian, at a fixed address, and 0 at first:
//!
//! | Address | Content |
//! |---|---|
//! | 0 | unused: no block or pointer is ever 0 |
//! | [`HEAP_TOP`] (8) | the end of the bump region; 0 until the first allocation when there are no static strings, then at least [`HEAP_START`] |
//! | [`LIVE_BLOCKS`] (16) | the number of blocks allocated and not freed; static strings do not count |
//! | [`LIVE_BYTES`] (24) | their total size in bytes, headers included |
//! | [`HIGH_GROUP`] (32) | the address of a group counter above which every counter is 0 |
//! | [`FREE_BYTES`] (40) | the total size of the free blocks |
//! | [`USED_END`] (48) | the highest heap top that has been lowered since; memory from the higher of this and the top on is untouched, and so still 0 |
//! | [`EMPTY_STR`] (64, 72) | the empty string: a string block of length and capacity 0 that is never allocated, written or freed |
//! | [`GROUP_BASE`] (80) + 8 g | how many size classes of group g have a free block, for g in 0..39; group g is the classes 8 g to 8 g + 7 |
//! | [`CLASS_BASE`] (392) + 8 c | the first free block of size class c, or 0, for c in 0..312 |
//! | [`QUICK_BASE`] (2888) + s / 2 | the contents of the first block in the quick list for blocks of s bytes, or 0, for s below 1024 |
//! | [`back::FREED`] (3400) .. | seven words for giving memory back to the system |
//! | [`ROOM`] (3456) .. | 192 bytes for what a [`rest`] asks the system and what it answers |
//! | [`HEAP_START`] (3648) .. | blocks, one after another up to the heap top |
//!
//! # Blocks
//!
//! A block starts with an 8-byte header; the address handed out is the one after it. A
//! block's size is a multiple of 16, at least [`MIN_BLOCK`] (32), header included; a
//! request for `n` bytes takes `max(32, round_up(n + 8, 16))` bytes, and sometimes 16 more.
//! With `s` the size, the header is
//!
//! - `s` when the block is in use and so is the one before it (or it is the first),
//! - `s + PREV_FREE` when the block is in use and the one before it is free,
//! - `s + FREE` when the block is free.
//!
//! A free block of size `s` at `b` also holds, at `b + 8`, the next free block of its
//! class or 0; at `b + 16`, the address of the word that points to `b` (the class's slot,
//! or offset 8 of the previous free block of the class); and at `b + s - 8`, `s` again, so
//! that the block after it can find its start.
//!
//! Two invariants hold between operations: **no two adjacent blocks are both free**, and
//! **the last block before the heap top is in use** (so an empty heap ends at
//! [`HEAP_START`], or after the static strings). `rt.release` keeps them by merging a block with a free neighbour on
//! either side, and by lowering the top when the result ends there.
//!
//! # Static strings
//!
//! A string literal that is only borrowed (a `ref` argument) is not built at run time. It is
//! a block like any other, in use and never freed, that is there when the program starts:
//! the blocks of all these literals, each different one once, are the first ones after
//! [`HEAP_START`], and [`HEAP_TOP`] starts after them ([`FnTable::data`]). So every invariant
//! above holds from the start. [`LIVE_BLOCKS`] and [`LIVE_BYTES`] do not count them: both are 0
//! again when a program has freed what it allocated, and `rt.more`, which computes what the
//! quick lists hold, knows how much they take. A program without such literals starts with
//! memory that is all zero.
//!
//! The first [`NEAR`] bytes of these blocks and of those of constants (`constant.rs`) are copied into the memory when a program starts. In a
//! native program the others lie from [`CONSTANTS`] on, in pages that are those of the file and that nobody can write to, and the
//! heap begins behind them.
//!
//! # Quick lists
//!
//! `rt.free` does not make a block below [`SMALL_LIMIT`] free: it puts it in front of the
//! quick list for its exact size, still marked as in use, with the link to the next in its
//! first word. `rt.alloc` takes the first block of the list for its size. Both are a few
//! instructions that the optimiser copies to the place of the call, and need no neighbour.
//!
//! `rt.flush` releases every block of the quick lists. It runs when a request would raise
//! the heap top although the quick lists hold something (for a small request: more than
//! [`QUICK_LIMIT`] bytes); the request is then tried again. Besides looking at the 62 lists,
//! it takes time for each block it releases, which one `rt.free` put there since the flush
//! before; so all operations together take time proportional to their number.
//!
//! # Size classes
//!
//! Sizes below [`SMALL_LIMIT`] (1024) have one class each, `c = s / 16`. From there each
//! doubling is divided into eight classes, so the sizes of a class differ by less than an
//! eighth: class `64 + 8 k + j` holds `(8 + j) 128 2^k <= s < (9 + j) 128 2^k`, and the last
//! class everything above. The lists are last in, first out.
//!
//! An allocation that no quick list serves takes, in this order: a block of its own class
//! (for a large size, the first that fits among the first [`FIT_TRIES`]), the first block of
//! the next class that has one (which always fits), or new bytes at the heap top. A free
//! block that is larger by at least 32 bytes is split: the request gets the *end* of it, so
//! that what remains stays in place, in its list if its class is the same. Apart from the
//! flushes, both operations take a number of steps bounded by a constant (at most
//! [`FIT_TRIES`] blocks and 60 table words are examined; finding the class takes one step
//! per doubling above 1024 bytes).
//!
//! # Heap size
//!
//! The top rises, for a block of `r` bytes, only when every free block is smaller than
//! `r`, or in the class of `r` and so smaller than `9/8 r`; and when the quick lists are
//! empty, or `r` is small and they hold at most [`QUICK_LIMIT`] bytes. Every free block is
//! followed by a block that is live or in a quick list. Therefore, if a program never has
//! more than `B` live blocks taking `M` bytes in total, and no block is larger than `R`
//! bytes, the heap never takes more than `M + 9/8 B R` bytes, or 540 KB more than that
//! (`QUICK_LIMIT` and one small free block for each of the at most `QUICK_LIMIT / 32` blocks
//! in the quick lists), for however long it runs. (For ordinary programs it stays within a
//! small multiple of `M`; that is measured, not proved.)
//!
//! A string or a vector that grows is copied to a new block, unless it is the last block and
//! the new one would raise the top: then `rt.extend` makes it longer where it is, and the top
//! rises by the difference. It looks for a free block first, like any other request. Raising
//! the top although one fits would let a program that repeats it grow without bound. The
//! argument above holds for this way to raise the top, too: afterwards the block is one of
//! `r` bytes like one that was just allocated there, every free block is smaller than `r`,
//! and the quick lists are empty.
//!
//! The memory itself grows by at least [`GROW_MIN`] bytes at a time and never shrinks, but the system gets back the pages inside of
//! large free blocks ([`back`]). A
//! block over [`MAX_REQUEST`] bytes, or a failed growth, ends the program with status 134
//! (`Abort(134)`).
//!
//! # New arrays and buffers
//!
//! `Array.new` and `Bytes.new` fill with `Fill64`. When the fill is 0, they leave out the part
//! of the block that is untouched (see [`USED_END`]): nothing but the header of a block is
//! ever written there before the program gets it.
//!
//! # Value layouts
//!
//! - A value in memory takes [`Types::bytes`] bytes: an `I64` and an `F64` (its bits) 8, a `Bool` (0 or 1) one, `Unit`
//!   none, and `Data(t)` what its [`Layout`](crate::types::Layout) says: the number of the constructor at the start, then the
//!   fields of the constructor, where numbers take 1, 2, 4 or 8 bytes by their declaration (see `small.rs`). A type with
//!   one constructor has no such number, so a record takes the space of its fields. (Only in
//!   memory: in the backend every `Data` value has a tag.)
//! - `Array(T, n)`: a pointer to a block `[n][element 0]...[element n-1]`, with no gap between the elements.
//! - `Str`: a pointer to a block `[len][cap][bytes...]`, where `cap >= len` is the number
//!   of bytes the block can hold. The bytes start at offset 16. The empty string may also be
//!   the address [`EMPTY_STR`], which `Str.drop` does not free.
//! - `Bytes(n)`: a string block of length `n`, so that `Bytes.to_str` and `Str.to_bytes`
//!   change nothing at run time.
//! - `I32s(n)`, `I16s(n)`, `F32s(n)`: a pointer to a block `[n][elements...]` with elements of
//!   4, 2 and 4 bytes; see `narrow.rs`.
//! - `vec.Vec(T)`: a pointer to a block `[len][cap][elements...]`; see the module `vec`.
//! - A recursive field of a linear data type: a pointer to a block holding one flattened
//!   value of the type.
//!
//! The space for the bytes of a string and for the elements of an array is a multiple of 8
//! (a block is a multiple of 16, less 8 for its header and 8 or 16 for the words before
//! them), so filling packed bytes a word at a time stays inside the block ([`round_up8`]).
//! Strings are copied and compared by words, too. What lies after the last byte is
//! unspecified: it may be copied, but no result depends on it.
//!
//! # Threads
//!
//! All this is for a program with one thread. In a program with `par let` or `spawn` the
//! module [`shared`] stands between it and the program.

mod arc;
pub(crate) mod back;
mod chan;
mod limit;
mod record;
mod rest;
pub(crate) mod shared;
mod task;
mod vec;

pub(crate) use vec::vec_stride;

use std::collections::{HashMap, HashSet};

use crate::types::{Cell, Place, Types};
use vow_ir::{Expr, Func, FuncId, Lanes, LocalId, MatchArm, PrimOp, Simd, SimdOp, Ty, TypeId, CONSTANTS, INITIAL_MEMORY};

use crate::narrow::Narrow;

pub const HEAP_TOP: i64 = 8;
pub const LIVE_BLOCKS: i64 = 16;
pub const LIVE_BYTES: i64 = 24;
pub const HIGH_GROUP: i64 = 32;
pub const FREE_BYTES: i64 = 40;
pub const USED_END: i64 = 48;
pub const EMPTY_STR: i64 = 64;
pub const GROUP_BASE: i64 = 80;
pub const CLASS_BASE: i64 = GROUP_BASE + CLASSES;
pub const QUICK_BASE: i64 = CLASS_BASE + 8 * CLASSES;
/// With one thread, the room of a [`rest`]. (With several every one has its own.)
pub const ROOM: i64 = 3456;
pub const HEAP_START: i64 = ROOM + rest::ROOM_BYTES;
/// So many bytes of constants are copied when a native program starts. Below that a copy takes less time than the system call that maps pages, and
/// the file has no padding in front of them.
const NEAR: usize = 16 << 10;
/// The number of size classes: 64 exact ones (the first two unused) and 8 for each of the
/// doublings from 2^10 to 2^40.
pub const CLASSES: i64 = 64 + 8 * 31;
/// Blocks of fewer bytes, header included, have a size class per size.
pub const SMALL_LIMIT: i64 = 1024;
/// The smallest block, header included: a free block holds four words.
pub const MIN_BLOCK: i64 = 32;
/// The flag in the header of a block in use whose predecessor is free.
pub const PREV_FREE: i64 = 1;
/// The flag in the header of a free block.
pub const FREE: i64 = 2;
/// The most bytes that may stay in the quick lists when a small request raises the top.
pub const QUICK_LIMIT: i64 = 16384;
/// How many free blocks of its own class a large request examines.
pub const FIT_TRIES: i64 = 8;
/// The memory grows by at least this many bytes at a time.
pub const GROW_MIN: i64 = 1 << 20;
/// The largest block: anything bigger is out of memory on every target.
pub const MAX_REQUEST: i64 = vow_ir::MAX_LEN;
/// The offset of the bytes in a string block.
pub const STR_BYTES: i64 = 16;
/// `Array.new` tests whether an element is all zero if it has at most this many words.
const MAX_TESTED: i64 = 16;
/// `Array.new` stores fewer elements than this one after the other.
const FEW: i64 = 16;
/// A byte times this is the word whose eight bytes are that byte.
const EVERY_BYTE: i64 = 0x0101_0101_0101_0101;
/// The exit status when memory runs out.
pub const OOM_STATUS: i64 = 134;

// ----- Expression builders -----

pub(crate) fn int(n: i64) -> Expr {
    Expr::Int(n)
}

pub(crate) fn loc(l: LocalId) -> Expr {
    Expr::Local(l)
}

pub(crate) fn prim(op: PrimOp, args: Vec<Expr>) -> Expr {
    Expr::Prim { op, args }
}

pub(crate) fn add(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Add, vec![a, b])
}

pub(crate) fn sub(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Sub, vec![a, b])
}

pub(crate) fn mul(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Mul, vec![a, b])
}

/// Division by a non-zero constant.
pub(crate) fn div(a: Expr, b: i64) -> Expr {
    debug_assert!(b != 0);
    prim(PrimOp::Div, vec![a, int(b)])
}

pub(crate) fn rem(a: Expr, b: i64) -> Expr {
    debug_assert!(b != 0);
    prim(PrimOp::Rem, vec![a, int(b)])
}

pub(crate) fn eq(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Eq, vec![a, b])
}

pub(crate) fn lt(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Lt, vec![a, b])
}

pub(crate) fn le(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Le, vec![a, b])
}

pub(crate) fn load(a: Expr) -> Expr {
    prim(PrimOp::Load64, vec![a])
}

/// The length of the text or vector `a`.
pub(crate) fn len_of(a: Expr) -> Expr {
    prim(PrimOp::LoadLen, vec![a])
}

pub(crate) fn store(a: Expr, v: Expr) -> Expr {
    prim(PrimOp::Store64, vec![a, v])
}

pub(crate) fn load8(a: Expr) -> Expr {
    prim(PrimOp::Load8, vec![a])
}

pub(crate) fn store8(a: Expr, v: Expr) -> Expr {
    prim(PrimOp::Store8, vec![a, v])
}

pub(crate) fn call(func: FuncId, args: Vec<Expr>) -> Expr {
    Expr::Call { func, args }
}

pub(crate) fn if_(cond: Expr, then: Expr, els: Expr, result: Ty) -> Expr {
    Expr::If { cond: Box::new(cond), then: Box::new(then), els: Box::new(els), result }
}

pub(crate) fn and(a: Expr, b: i64) -> Expr {
    prim(PrimOp::And, vec![a, int(b)])
}

/// The size of a block, from its header.
fn size_of(header: Expr) -> Expr {
    and(header, -16)
}

/// `then` if a header has the flag `PREV_FREE` or `FREE`, else `els`.
fn if_flag(header: Expr, flag: i64, then: Expr, els: Expr) -> Expr {
    ne0(and(header, flag), then, els, Ty::I64)
}

/// The counter of the group that the class with the list at `slot` is in.
fn group_of(slot: Expr) -> Expr {
    let group = prim(PrimOp::ShrU, vec![sub(slot, int(CLASS_BASE)), int(6)]);
    add(int(GROUP_BASE), mul(group, int(8)))
}

/// The size of the block for a request of `n` bytes. A sum of non-negative numbers that
/// wrapped round gives a negative size, which `rt.alloc` refuses.
fn block_size(fb: &mut Fb, n: Expr) -> Expr {
    let size = and(add(n, int(23)), -16);
    fb.let_(Ty::I64, size, |_, size| if_(eq(size.clone(), int(16)), int(MIN_BLOCK), size, Ty::I64))
}

/// The size of the block of a string that can hold `cap >= 0` bytes: at least [`MIN_BLOCK`].
fn str_block(cap: i64) -> i64 {
    (cap + STR_BYTES + 23) & -16
}

/// The same for a capacity that the program computes.
fn str_size(cap: Expr) -> Expr {
    and(add(cap, int(STR_BYTES + 23)), -16)
}

/// Whether the memory reaches up to `end`, an expression without effects, after asking for at least `least` bytes if it does not.
fn reach(fb: &mut Fb, end: Expr, least: i64) -> Expr {
    fb.let_(Ty::I64, prim(PrimOp::MemSize, vec![]), |fb, size| {
        let need = sub(end.clone(), size.clone());
        let rounded = mul(div(add(need, int(65535)), 65536), int(65536));
        let amount = max(fb, rounded, int(least));
        let grown = le(int(0), prim(PrimOp::MemGrow, vec![amount]));
        if_(lt(size, end), grown, Expr::Bool(true), Ty::Bool)
    })
}

/// Moves the heap top up to `end`, an expression without effects, and gets the memory for it, or ends the program.
fn raise_top(fb: &mut Fb, end: Expr) -> Expr {
    let there = reach(fb, end.clone(), GROW_MIN);
    let fail = oom(fb, Ty::Unit);
    if_(there, store(int(HEAP_TOP), end), fail, Ty::Unit)
}

/// Adds `n` to the counter at the address `at`.
fn count(at: i64, n: Expr) -> Expr {
    store(int(at), add(load(int(at)), n))
}

/// The address from which on the memory has never been part of a block, so that it is still 0
/// as it was when the program got it. Taken before an allocation, it tells which part of the
/// new block that is true for.
fn untouched(fb: &mut Fb) -> Expr {
    max(fb, load(int(HEAP_TOP)), load(int(USED_END)))
}

/// The number of words that `n` bytes take.
fn words(n: Expr) -> Expr {
    prim(PrimOp::ShrU, vec![add(n, int(7)), int(3)])
}

/// The quick list of the blocks of `size < SMALL_LIMIT` bytes.
fn quick_slot(size: Expr) -> Expr {
    add(int(QUICK_BASE), prim(PrimOp::ShrU, vec![size, int(1)]))
}

/// Takes the first block of the quick list for `total < SMALL_LIMIT`; `slow` when it is empty.
fn pop_quick(fb: &mut Fb, slow: FuncId, total: Expr) -> Expr {
    fb.let_(Ty::I64, quick_slot(total.clone()), |fb, slot| {
        fb.let_(Ty::I64, load(slot.clone()), |fb, p| {
            let next = store(slot, load(p.clone()));
            let counts = vec![next, count(LIVE_BLOCKS, int(1)), count(LIVE_BYTES, total.clone())];
            let hit = fb.seqs(counts, p.clone());
            ne0(p, hit, call(slow, vec![total]), Ty::I64)
        })
    })
}

pub(crate) fn ne0(a: Expr, then: Expr, els: Expr, ty: Ty) -> Expr {
    if_(eq(a, int(0)), els, then, ty)
}

/// The number of bytes `n` up to a multiple of 8.
fn round_up8(n: Expr) -> Expr {
    prim(PrimOp::And, vec![add(n, int(7)), int(-8)])
}

fn max(fb: &mut Fb, a: Expr, b: Expr) -> Expr {
    fb.let_(Ty::I64, a, |fb, a| fb.let_(Ty::I64, b, |_, b| if_(lt(a.clone(), b.clone()), b, a, Ty::I64)))
}

/// Ends the program as out of memory; `then` gives the branch the type `ty`.
fn oom(fb: &mut Fb, ty: Ty) -> Expr {
    let dummy = match ty {
        Ty::I64 => int(0),
        Ty::Bool => Expr::Bool(false),
        Ty::F64 => Expr::F64(0),
        _ => Expr::Unit,
    };
    fb.seq(prim(PrimOp::Abort, vec![int(OOM_STATUS)]), dummy)
}

/// Puts the block of `size < SMALL_LIMIT` bytes with the contents at `p` in its quick list.
fn push_quick(fb: &mut Fb, p: Expr, size: Expr) -> Expr {
    fb.let_(Ty::I64, quick_slot(size), |fb, slot| fb.seq(store(p.clone(), load(slot.clone())), store(slot, p)))
}

/// A block of `size` bytes is no longer live.
fn uncount(size: Expr) -> Vec<Expr> {
    vec![count(LIVE_BLOCKS, int(-1)), count(LIVE_BYTES, sub(int(0), size))]
}

/// A function under construction: its locals, parameters first.
pub(crate) struct Fb {
    pub locals: Vec<Ty>,
    params: u32,
}

impl Fb {
    pub(crate) fn new(params: &[Ty]) -> Fb {
        Fb { locals: params.to_vec(), params: params.len() as u32 }
    }

    pub(crate) fn p(&self, i: u32) -> Expr {
        loc(LocalId(i))
    }

    pub(crate) fn fresh(&mut self, ty: Ty) -> LocalId {
        self.locals.push(ty);
        LocalId(self.locals.len() as u32 - 1)
    }

    /// `let x: ty = val; body(x)`.
    pub(crate) fn let_(&mut self, ty: Ty, val: Expr, body: impl FnOnce(&mut Fb, Expr) -> Expr) -> Expr {
        let l = self.fresh(ty);
        let b = body(self, loc(l));
        Expr::Let { local: l, val: Box::new(val), body: Box::new(b) }
    }

    /// Evaluates `first` (of type `Unit`) and then `then`.
    pub(crate) fn seq(&mut self, first: Expr, then: Expr) -> Expr {
        let l = self.fresh(Ty::Unit);
        Expr::Let { local: l, val: Box::new(first), body: Box::new(then) }
    }

    /// Evaluates every expression of `firsts` (each of type `Unit`) in order, then `then`.
    pub(crate) fn seqs(&mut self, firsts: Vec<Expr>, then: Expr) -> Expr {
        firsts.into_iter().rev().fold(then, |acc, e| self.seq(e, acc))
    }

    pub(crate) fn finish(self, name: &str, ret: Ty, body: Expr) -> Func {
        Func { name: name.into(), params: self.params, locals: self.locals, ret, body }
    }
}

/// The size of a block for `bytes` bytes.
pub(crate) fn block_of(bytes: i64) -> i64 {
    ((bytes + 23) & -16).max(MIN_BLOCK)
}

/// The size of the block of a boxed value of `ty`.
fn box_block(types: &Types, ty: Ty) -> i64 {
    block_of(types.bytes(ty))
}

/// The functions of a program: those lowered from source and those of the runtime,
/// which are created on first use.
#[derive(Default)]
pub(crate) struct FnTable {
    pub funcs: Vec<Option<Func>>,
    memo: HashMap<String, FuncId>,
    /// The blocks of the static strings, from [`FnTable::heap_start`] on, and the address of each.
    statics: Vec<u8>,
    /// Those that lie from [`CONSTANTS`] on, once there are [`NEAR`] bytes of the others, and whether any may.
    constants: Vec<u8>,
    pub apart: bool,
    static_strs: HashMap<Vec<u8>, i64>,
    /// The texts of the program that are paths with a meaning of their own for WASI 0.2 (`wasi/two.rs`).
    pub said: std::collections::HashSet<Vec<u8>>,
    /// The program has threads: allocate as [`shared`] says.
    pub threaded: bool,
    /// A host of WASI 0.2 runs the program, which knows the names of machines.
    pub host_of_two: bool,
    /// [`FnTable::resolver`], once something calls it.
    pub resolver: Option<FuncId>,
    /// It gives memory back to the system in pieces of this size, a power of two, or 0: it does not ([`back`]).
    pub gives_back: i64,
    /// Nobody is there who could read what a failure says: a component has no standard error.
    pub silent: bool,
    /// Where the list of the arrays starts that C has lent to a library, if one can (`cross.rs`).
    pub lent_by_c: Option<i64>,
    /// The functions of [`FnTable::box_fn`].
    boxes: HashMap<FuncId, TypeId>,
    /// The types of the values that are written to memory or read from it, without those of their fields. There is no other way into
    /// memory than [`FnTable::store_val`], and none out of it than [`FnTable::load_val`].
    pub in_memory: HashSet<TypeId>,
}

impl FnTable {
    pub(crate) fn reserve(&mut self) -> FuncId {
        self.funcs.push(None);
        FuncId(u32::try_from(self.funcs.len() - 1).unwrap_or(u32::MAX))
    }

    pub(crate) fn define(&mut self, id: FuncId, f: Func) {
        self.funcs[id.0 as usize] = Some(f);
    }

    /// The functions that [`FnTable::memo`] made.
    pub(crate) fn runtime(&self) -> HashSet<FuncId> {
        self.memo.values().copied().collect()
    }

    /// The function that [`FnTable::memo`] made for `key`, if something needs it.
    pub(crate) fn made(&self, key: &str) -> Option<FuncId> {
        self.memo.get(key).copied()
    }

    /// The runtime function named `key`, built by `build` (given its own id, for self
    /// tail calls) the first time it is needed.
    pub(crate) fn memo(&mut self, key: &str, build: impl FnOnce(&mut FnTable, FuncId) -> Func) -> FuncId {
        if let Some(id) = self.memo.get(key) {
            return *id;
        }
        let id = self.reserve();
        self.memo.insert(key.to_string(), id);
        let f = build(self, id);
        self.define(id, f);
        id
    }

    /// The functions of the allocator that call each other, with how often each is active at once at most.
    ///
    /// - [`FnTable::more`] tries again, once, after it has given back what kept it from raising the heap top. In a program with threads
    ///   it does so once more where there is no more memory, and the lock is held meanwhile.
    /// - `rt.slice` begins again without a region when what is left of it is too small. That gets a new one, which is not.
    pub(crate) fn tries(&self) -> impl Iterator<Item = (FuncId, u64)> + '_ {
        let tries = ["rt.take", "rt.search", "rt.more"].map(|k| (k, 3));
        let regions = ["rt.slice", "rt.cut", "rt.refill"].map(|k| (k, 2));
        tries.into_iter().chain(regions).filter_map(|(k, n)| self.memo.get(k).map(|id| (*id, n)))
    }

    // ----- Allocator -----

    /// `rt.alloc(total: I64) -> I64`: the address of the contents (unspecified) of a new
    /// block of `total` bytes, a size from [`block_size`]. The common case, a quick list with
    /// a block, is small enough to be inlined.
    pub(crate) fn alloc(&mut self) -> FuncId {
        self.memo("rt.alloc", |t, _| {
            let slow = t.alloc_slow();
            let mut fb = Fb::new(&[Ty::I64]);
            let total = fb.p(0);
            let quick = t.pop_small(&mut fb, slow, total.clone());
            let small = if_(lt(total.clone(), int(SMALL_LIMIT)), quick, call(slow, vec![total.clone()]), Ty::I64);
            // A size that wrapped round is negative.
            let body = if_(lt(total.clone(), int(MIN_BLOCK)), call(slow, vec![total]), small, Ty::I64);
            fb.finish("rt.alloc", Ty::I64, body)
        })
    }

    /// The call `rt.alloc(total)` for a size known at compile time, `total` being one that
    /// [`block_size`] gives.
    pub(crate) fn alloc_known(&mut self, total: i64) -> Expr {
        debug_assert!(total >= MIN_BLOCK && total % 16 == 0);
        if total >= SMALL_LIMIT {
            return call(self.alloc_slow(), vec![int(total)]);
        }
        let name = format!("rt.alloc.{total}");
        let f = self.memo(&name.clone(), |t, _| {
            let slow = t.alloc_slow();
            let mut fb = Fb::new(&[]);
            let body = t.pop_small(&mut fb, slow, int(total));
            fb.finish(&name, Ty::I64, body)
        });
        call(f, vec![])
    }

    /// The first block of the list for `total < SMALL_LIMIT`, if it has one.
    fn pop_small(&mut self, fb: &mut Fb, slow: FuncId, total: Expr) -> Expr {
        if self.threaded {
            let refill = self.refill();
            return shared::pop(fb, refill, total);
        }
        pop_quick(fb, slow, total)
    }

    /// Puts the block of `size < SMALL_LIMIT` bytes with the contents at `p`, which was live,
    /// in the list for its size.
    fn push_small(&mut self, fb: &mut Fb, p: Expr, size: Expr) -> Expr {
        if self.threaded {
            let spill = self.spill();
            return shared::push(fb, spill, p, size);
        }
        let quick = push_quick(fb, p, size.clone());
        fb.seqs(uncount(size), quick)
    }

    /// `body(p, from)` for the new block `p` that `alloc` gives, which is untouched from the
    /// address `from` on.
    fn new_block(&mut self, fb: &mut Fb, alloc: Expr, body: impl FnOnce(&mut FnTable, &mut Fb, Expr, Expr) -> Expr) -> Expr {
        if self.threaded {
            return fb.let_(Ty::I64, alloc, |fb, p| {
                let from = shared::untouched_after(fb, p.clone());
                fb.let_(Ty::I64, from, |fb, from| body(self, fb, p, from))
            });
        }
        let from = untouched(fb);
        fb.let_(Ty::I64, from, |fb, from| fb.let_(Ty::I64, alloc, |fb, p| body(self, fb, p, from)))
    }

    /// A load of a word that another thread may be writing, if there are any ([`shared`] says
    /// which these are).
    fn load_word(&self, at: Expr) -> Expr {
        prim(if self.threaded { PrimOp::LoadWord } else { PrimOp::Load64 }, vec![at])
    }

    /// A store to a word that another thread may be reading without a lock, if there are any.
    fn store_word(&self, at: Expr, value: Expr) -> Expr {
        prim(if self.threaded { PrimOp::StoreWord } else { PrimOp::Store64 }, vec![at, value])
    }

    /// Where the first block of the heap lies.
    fn heap_start(&self) -> i64 {
        if self.threaded {
            shared::SHARED_HEAP_START
        } else {
            HEAP_START
        }
    }

    /// `rt.alloc_slow(total) -> I64`: `rt.alloc` when no quick list can serve it.
    fn alloc_slow(&mut self) -> FuncId {
        self.memo("rt.alloc_slow", |t, _| {
            let take = t.take();
            let mut fb = Fb::new(&[Ty::I64]);
            let total = fb.p(0);
            let ok = if_(le(int(MIN_BLOCK), total.clone()), le(total.clone(), int(MAX_REQUEST)), Expr::Bool(false), Ty::Bool);
            let main = if t.threaded {
                let small = call(t.refill(), vec![total.clone()]);
                if_(lt(total.clone(), int(SMALL_LIMIT)), small, call(t.large(), vec![total]), Ty::I64)
            } else {
                fb.let_(Ty::I64, call(take, vec![total]), |fb, block| {
                    let size = size_of(load(block.clone()));
                    fb.seqs(vec![count(LIVE_BLOCKS, int(1)), count(LIVE_BYTES, size)], add(block, int(8)))
                })
            };
            let fail = oom(&mut fb, Ty::I64);
            let body = if_(ok, main, fail, Ty::I64);
            fb.finish("rt.alloc_slow", Ty::I64, body)
        })
    }

    /// `rt.take(total) -> block`: a block of at least `total` bytes, marked in use, from the
    /// free lists or the heap top.
    fn take(&mut self) -> FuncId {
        self.memo("rt.take", |t, _| {
            let (slot_of, fit, carve, search, more) = (t.class_slot(), t.first_fit(), t.carve(), t.search(), t.more());
            let mut fb = Fb::new(&[Ty::I64]);
            let total = fb.p(0);
            let listed = fb.let_(Ty::I64, call(slot_of, vec![total.clone()]), |fb, slot| {
                // Every block of a small class has the same size.
                let head = load(slot.clone());
                let own =
                    if_(lt(total.clone(), int(SMALL_LIMIT)), head.clone(), call(fit, vec![head, total.clone(), int(FIT_TRIES)]), Ty::I64);
                fb.let_(Ty::I64, own, |_, own| {
                    let found = call(carve, vec![own.clone(), total.clone(), slot.clone()]);
                    ne0(own, found, call(search, vec![total.clone(), slot]), Ty::I64)
                })
            });
            // No free block can fit when all of them together are too small.
            let none = lt(load(int(FREE_BYTES)), total.clone());
            let body = if_(none, call(more, vec![total]), listed, Ty::I64);
            fb.finish("rt.take", Ty::I64, body)
        })
    }

    /// `rt.more(total) -> block`: `rt.take` when no free list has a block that fits. The
    /// quick lists are given back first if they hold more than may be left unmerged.
    fn more(&mut self) -> FuncId {
        if self.threaded {
            return self.more_shared();
        }
        self.memo("rt.more", |t, _| t.more_from(HEAP_START))
    }

    /// `rt.more` when the first block that is not a static string is at `start`.
    fn more_from(&mut self, start: i64) -> Func {
        let (bump, flush, take) = (self.bump(), self.flush(), self.take());
        let mut fb = Fb::new(&[Ty::I64]);
        let total = fb.p(0);
        // What is neither live nor free (negative before the first allocation).
        let quick = sub(sub(sub(load(int(HEAP_TOP)), int(start)), load(int(LIVE_BYTES))), load(int(FREE_BYTES)));
        let limit = if_(lt(total.clone(), int(SMALL_LIMIT)), int(QUICK_LIMIT), int(0), Ty::I64);
        let again = fb.seq(call(flush, vec![int(QUICK_BASE + MIN_BLOCK / 2)]), call(take, vec![total.clone()]));
        let body = if_(lt(limit, quick), again, call(bump, vec![total]), Ty::I64);
        fb.finish("rt.more", Ty::I64, body)
    }

    /// `rt.flush(slot) -> Unit`: gives the blocks of the quick lists from `slot` on to the
    /// free lists.
    fn flush(&mut self) -> FuncId {
        self.memo("rt.flush", |t, me| {
            let release = t.release();
            let mut fb = Fb::new(&[Ty::I64]);
            let slot = fb.p(0);
            let list = fb.let_(Ty::I64, load(slot.clone()), |fb, p| {
                let first = fb.seqs(
                    vec![store(slot.clone(), load(p.clone())), call(release, vec![sub(p.clone(), int(8))])],
                    call(me, vec![slot.clone()]),
                );
                ne0(p, first, call(me, vec![add(slot.clone(), int(8))]), Ty::Unit)
            });
            let body = if_(lt(slot, int(QUICK_BASE + SMALL_LIMIT / 2)), list, Expr::Unit, Ty::Unit);
            fb.finish("rt.flush", Ty::Unit, body)
        })
    }

    /// `rt.class_slot(size) -> slot`: the address of the size class of `size`.
    fn class_slot(&mut self) -> FuncId {
        self.memo("rt.class_slot", |t, _| {
            let large = t.large_slot();
            let fb = Fb::new(&[Ty::I64]);
            let size = fb.p(0);
            let small = add(int(CLASS_BASE), div(size.clone(), 2));
            // The search for the doubling starts at the last of 2^10, 2^18 and 2^26 that is
            // not above the size: at most eight steps for anything below 16 GiB.
            let first = CLASS_BASE + 8 * (SMALL_LIMIT / 16);
            let from = |k: i64| call(large, vec![size.clone(), int((SMALL_LIMIT / 8) << k), int(first + 64 * k)]);
            let below = |limit: i64, then: Expr, els: Expr| if_(lt(size.clone(), int(limit)), then, els, Ty::I64);
            let body = below(SMALL_LIMIT, small, below(SMALL_LIMIT << 8, from(0), below(SMALL_LIMIT << 16, from(8), from(16))));
            fb.finish("rt.class_slot", Ty::I64, body)
        })
    }

    /// `rt.large_slot(size, step, slot)`: the class of a `size >= 8 step`, where `slot` is
    /// the first of the eight classes, `step` bytes wide each, that start at `8 step`.
    fn large_slot(&mut self) -> FuncId {
        self.memo("rt.large_slot", |_, me| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (size, step, slot) = (fb.p(0), fb.p(1), fb.p(2));
            // The one of `n` classes from `slot` that holds the size at `offset` from its
            // start, by halving: a division by `step` would cost more than all the rest.
            fn pick(fb: &mut Fb, n: i64, offset: Expr, step: &Expr, slot: Expr) -> Expr {
                if n == 1 {
                    return slot;
                }
                let half = mul(step.clone(), int(n / 2));
                let low = lt(offset.clone(), half.clone());
                fb.let_(Ty::I64, if_(low.clone(), slot.clone(), add(slot, int(4 * n)), Ty::I64), |fb, slot| {
                    let rest = if_(low, offset.clone(), sub(offset, half), Ty::I64);
                    fb.let_(Ty::I64, rest, |fb, offset| pick(fb, n / 2, offset, step, slot))
                })
            }
            let offset = sub(size.clone(), mul(step.clone(), int(8)));
            let here = fb.let_(Ty::I64, offset, |fb, offset| pick(fb, 8, offset, &step, slot.clone()));
            let next = call(me, vec![size.clone(), mul(step.clone(), int(2)), add(slot, int(64))]);
            let last = int(CLASS_BASE + 8 * (CLASSES - 1));
            let beyond = if_(eq(step.clone(), int(MAX_REQUEST / 8)), last, next, Ty::I64);
            let body = if_(lt(size, mul(step, int(16))), here, beyond, Ty::I64);
            fb.finish("rt.large_slot", Ty::I64, body)
        })
    }

    /// `rt.first_fit(b, total, tries) -> block`: the first block of at least `total` bytes
    /// among the first `tries` of the free list from `b`, or 0.
    fn first_fit(&mut self) -> FuncId {
        self.memo("rt.first_fit", |_, me| {
            let fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (b, total, tries) = (fb.p(0), fb.p(1), fb.p(2));
            let next = call(me, vec![load(add(b.clone(), int(8))), total.clone(), sub(tries.clone(), int(1))]);
            // The header of a free block is its size plus 2, which is no multiple of 16.
            let look = if_(le(total, load(b.clone())), b.clone(), next, Ty::I64);
            let body = ne0(b, if_(eq(tries, int(0)), int(0), look, Ty::I64), int(0), Ty::I64);
            fb.finish("rt.first_fit", Ty::I64, body)
        })
    }

    /// `rt.scan(a, end) -> address`: the first word in `a .. end` that is not 0, or 0.
    fn scan(&mut self) -> FuncId {
        self.memo("rt.scan", |_, me| {
            let fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (a, end) = (fb.p(0), fb.p(1));
            let look = ne0(load(a.clone()), a.clone(), call(me, vec![add(a.clone(), int(8)), end.clone()]), Ty::I64);
            let body = if_(lt(a, end), look, int(0), Ty::I64);
            fb.finish("rt.scan", Ty::I64, body)
        })
    }

    /// `rt.search(total, slot) -> block`: a block of `total` bytes from the classes above
    /// that of `slot` (the class of `total`), or from `rt.more` when they are empty.
    fn search(&mut self) -> FuncId {
        self.memo("rt.search", |t, _| {
            let (scan, carve, more) = (t.scan(), t.carve(), t.more());
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (total, slot) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, group_of(slot.clone()), |fb, counter| {
                let from = |s: Expr| call(carve, vec![load(s.clone()), total.clone(), s]);
                // The first class of the group with the counter at `g`.
                let first = |g: Expr| add(int(CLASS_BASE), mul(sub(g, int(GROUP_BASE)), int(8)));
                let same = call(scan, vec![add(slot, int(8)), add(first(counter.clone()), int(64))]);
                // No class above in this group: the next group with a free block. When
                // there is none, this group is the highest that can have one.
                let next = call(scan, vec![add(counter.clone(), int(8)), add(load(int(HIGH_GROUP)), int(8))]);
                let above = fb.let_(Ty::I64, next, |fb, g| {
                    let lower =
                        if_(lt(counter.clone(), load(int(HIGH_GROUP))), store(int(HIGH_GROUP), counter.clone()), Expr::Unit, Ty::Unit);
                    let fresh = fb.seq(lower, call(more, vec![total.clone()]));
                    let there = fb.let_(Ty::I64, first(g.clone()), |fb, first| {
                        let s = call(scan, vec![first.clone(), add(first, int(64))]);
                        fb.let_(Ty::I64, s, |_, s| from(s))
                    });
                    ne0(g, there, fresh, Ty::I64)
                });
                let same = ne0(load(counter), same, int(0), Ty::I64);
                fb.let_(Ty::I64, same, |_, s| ne0(s.clone(), from(s), above, Ty::I64))
            });
            fb.finish("rt.search", Ty::I64, body)
        })
    }

    /// `rt.carve(b, total, slot) -> block`: takes `total` bytes from the end of the free
    /// block `b`, which is in the class `slot`, or all of it when little would remain.
    fn carve(&mut self) -> FuncId {
        self.memo("rt.carve", |t, _| {
            let (unlink, insert, slot_of) = (t.unlink(), t.insert(), t.class_slot());
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (b, total, slot) = (fb.p(0), fb.p(1), fb.p(2));
            let body = fb.let_(Ty::I64, size_of(load(b.clone())), |fb, size| {
                let after = fb.let_(Ty::I64, add(b.clone(), size.clone()), |_, end| {
                    // The block after `b` (there is one) no longer follows a free one.
                    t.store_word(end.clone(), sub(load(end), int(PREV_FREE)))
                });
                let take = fb.let_(Ty::I64, sub(size.clone(), total.clone()), |fb, rest| {
                    let whole = fb.seqs(vec![call(unlink, vec![b.clone()]), store(b.clone(), size)], b.clone());
                    let resize = fb.seqs(
                        vec![
                            store(b.clone(), add(rest.clone(), int(FREE))),
                            store(add(b.clone(), sub(rest.clone(), int(8))), rest.clone()),
                        ],
                        count(FREE_BYTES, sub(int(0), total.clone())),
                    );
                    let relink = fb.seq(call(unlink, vec![b.clone()]), call(insert, vec![b.clone(), rest.clone()]));
                    let shrink = if_(eq(call(slot_of, vec![rest.clone()]), slot), resize, relink, Ty::Unit);
                    let part = fb.let_(Ty::I64, add(b.clone(), rest.clone()), |fb, a| {
                        fb.seqs(vec![store(a.clone(), add(total, int(PREV_FREE))), shrink], a)
                    });
                    if_(lt(rest, int(MIN_BLOCK)), whole, part, Ty::I64)
                });
                fb.seq(after, take)
            });
            fb.finish("rt.carve", Ty::I64, body)
        })
    }

    /// `rt.unlink(b) -> Unit`: takes the free block `b` out of its list. Its header still
    /// has its size.
    fn unlink(&mut self) -> FuncId {
        self.memo("rt.unlink", |t, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let b = fb.p(0);
            let less = count(FREE_BYTES, sub(int(0), size_of(load(b.clone()))));
            let body = fb.let_(Ty::I64, load(add(b.clone(), int(8))), |fb, next| {
                fb.let_(Ty::I64, load(add(b, int(16))), |fb, link| {
                    let back = store(add(next.clone(), int(16)), link.clone());
                    // The last block of a class: the group has one class less.
                    let fewer = fb.let_(Ty::I64, group_of(link.clone()), |_, g| store(g.clone(), sub(load(g), int(1))));
                    let emptied = if_(lt(link.clone(), int(t.heap_start())), fewer, Expr::Unit, Ty::Unit);
                    fb.seq(store(link, next.clone()), ne0(next, back, emptied, Ty::Unit))
                })
            });
            let mut steps = vec![less];
            steps.extend(t.threaded.then(|| t.count_use()));
            let body = fb.seqs(steps, body);
            fb.finish("rt.unlink", Ty::Unit, body)
        })
    }

    /// `rt.insert(b, size) -> Unit`: makes the `size` bytes at `b` a free block, first in
    /// the list of its class.
    fn insert(&mut self) -> FuncId {
        self.memo("rt.insert", |t, _| {
            let slot_of = t.class_slot();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (b, size) = (fb.p(0), fb.p(1));
            let link = fb.let_(Ty::I64, call(slot_of, vec![size.clone()]), |fb, slot| {
                fb.let_(Ty::I64, load(slot.clone()), |fb, next| {
                    let back = store(add(next.clone(), int(16)), add(b.clone(), int(8)));
                    let one_more = fb.let_(Ty::I64, group_of(slot.clone()), |fb, g| {
                        let high = store(int(HIGH_GROUP), g.clone());
                        fb.seq(
                            store(g.clone(), add(load(g.clone()), int(1))),
                            if_(lt(load(int(HIGH_GROUP)), g), high, Expr::Unit, Ty::Unit),
                        )
                    });
                    let set_next = store(add(b.clone(), int(8)), next.clone());
                    let set_link = store(add(b.clone(), int(16)), slot.clone());
                    let first = store(slot, b.clone());
                    fb.seqs(vec![set_next, set_link, first], ne0(next, back, one_more, Ty::Unit))
                })
            });
            let header = store(b.clone(), add(size.clone(), int(FREE)));
            let footer = store(add(b, sub(size.clone(), int(8))), size.clone());
            let mut steps = vec![header, footer, count(FREE_BYTES, size)];
            steps.extend(t.threaded.then(|| t.count_use()));
            let body = fb.seqs(steps, link);
            fb.finish("rt.insert", Ty::Unit, body)
        })
    }

    /// `rt.bump(total) -> block`: a new block of `total` bytes at the heap top, with its
    /// header written, growing the memory when needed. The block before it is in use.
    fn bump(&mut self) -> FuncId {
        self.memo("rt.bump", |t, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let total = fb.p(0);
            let top0 = load(int(HEAP_TOP));
            let body = fb.let_(Ty::I64, top0, |fb, top0| {
                let top = if_(eq(top0.clone(), int(0)), int(t.heap_start()), top0, Ty::I64);
                fb.let_(Ty::I64, top, |fb, top| {
                    fb.let_(Ty::I64, add(top.clone(), total.clone()), |fb, end| {
                        let raise = raise_top(fb, end);
                        let header = store(top.clone(), total.clone());
                        fb.seqs(vec![raise, header], top)
                    })
                })
            });
            fb.finish("rt.bump", Ty::I64, body)
        })
    }

    /// `rt.extend(p, total) -> Bool`: makes the block with the contents at `p`, which is in
    /// use, `total` bytes long where it is, or changes nothing and says so. It does that when
    /// a new block of that size would raise the heap top anyway: when no free block can hold
    /// it, also not after the quick lists are given back; and when this block is the last, so
    /// that the top rises by the difference only. Blocks of the quick lists' sizes are left
    /// to them. The caller has checked nothing: any `p` with a word before it and any `total`
    /// will do.
    fn extend(&mut self) -> FuncId {
        self.memo("rt.extend", |t, _| {
            let flush = t.flush();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (b, total) = (sub(fb.p(0), int(8)), fb.p(1));
            let no = || Expr::Bool(false);
            let and = |a: Expr, b: Expr| if_(a, b, no(), Ty::Bool);
            let size = size_of(load(b.clone()));
            let body = fb.let_(Ty::I64, size, |fb, size| {
                let end = add(b.clone(), size.clone());
                let large = le(int(SMALL_LIMIT), size.clone());
                let more = and(lt(size.clone(), total.clone()), le(total.clone(), int(MAX_REQUEST)));
                let last = and(large, and(eq(end, load(int(HEAP_TOP))), more));
                let none = || lt(load(int(FREE_BYTES)), total.clone());
                let by = sub(total.clone(), size);
                let raise = raise_top(fb, add(b.clone(), total.clone()));
                // The block before this one may have become free just now, so the flags are
                // read again.
                let longer = store(b.clone(), add(load(b), by.clone()));
                let stretch = fb.seqs(vec![raise, longer, count(LIVE_BYTES, by)], Expr::Bool(true));
                let given_back = fb.seq(call(flush, vec![int(QUICK_BASE + MIN_BLOCK / 2)]), if_(none(), stretch, no(), Ty::Bool));
                if_(last, if_(none(), given_back, no(), Ty::Bool), no(), Ty::Bool)
            });
            fb.finish("rt.extend", Ty::Bool, body)
        })
    }

    /// `p`, after storing `cap` as its capacity, when the block with the contents at `p` could
    /// be made `total` bytes long where it is, else `moved`. With threads that is not tried:
    /// the heap top is theirs together. `p`, `total` and `cap` are expressions without effects.
    fn extended(&mut self, fb: &mut Fb, p: Expr, total: Expr, cap: Expr, moved: Expr) -> Expr {
        if self.threaded {
            return moved;
        }
        let here = fb.seq(store(add(p.clone(), int(8)), cap), p.clone());
        if_(call(self.extend(), vec![p, total]), here, moved, Ty::I64)
    }

    /// `rt.free(p: I64) -> Unit`: gives back a block returned by `rt.alloc`: a small one to
    /// its quick list, where the next request of its size finds it.
    pub(crate) fn free(&mut self) -> FuncId {
        self.memo("rt.free", |t, _| {
            let release = t.release();
            let mut fb = Fb::new(&[Ty::I64]);
            let p = fb.p(0);
            let body = fb.let_(Ty::I64, size_of(t.load_word(sub(p.clone(), int(8)))), |fb, size| {
                if t.threaded {
                    let small = t.push_small(fb, p.clone(), size.clone());
                    let large = call(t.free_large(), vec![p, size.clone()]);
                    return if_(lt(size, int(SMALL_LIMIT)), small, large, Ty::Unit);
                }
                let quick = push_quick(fb, p.clone(), size.clone());
                let large = call(release, vec![sub(p, int(8))]);
                let give = if_(lt(size.clone(), int(SMALL_LIMIT)), quick, large, Ty::Unit);
                fb.seqs(uncount(size), give)
            });
            fb.finish("rt.free", Ty::Unit, body)
        })
    }

    /// The function `rt.free` for a block that was allocated with the size `total`.
    fn free_known(&mut self, total: i64) -> FuncId {
        // The block may be 16 bytes larger.
        if total + 16 >= SMALL_LIMIT {
            return self.free();
        }
        self.memo("rt.free_small", |t, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let p = fb.p(0);
            let body = fb.let_(Ty::I64, size_of(t.load_word(sub(p.clone(), int(8)))), |fb, size| t.push_small(fb, p, size));
            fb.finish("rt.free_small", Ty::Unit, body)
        })
    }

    /// `rt.release(block) -> Unit`: makes a block that was in use a free one, merged with a
    /// free block on either side, or lowers the heap top.
    fn release(&mut self) -> FuncId {
        self.memo("rt.release", |t, _| {
            let (unlink, insert) = (t.unlink(), t.insert());
            let mut fb = Fb::new(&[Ty::I64]);
            let block = fb.p(0);
            let body = fb.let_(Ty::I64, load(block.clone()), |fb, header| {
                // The free block before this one, if any, is taken in.
                let before = sub(block.clone(), load(sub(block.clone(), int(8))));
                let before = fb.let_(Ty::I64, before, |fb, b| fb.seq(call(unlink, vec![b.clone()]), b));
                let start = if_flag(header.clone(), PREV_FREE, before, block.clone());
                fb.let_(Ty::I64, start, |fb, start| {
                    fb.let_(Ty::I64, add(block.clone(), size_of(header)), |fb, end| {
                        let next = fb.let_(Ty::I64, load(end.clone()), |fb, next| {
                            let stop = add(end.clone(), size_of(next.clone()));
                            let take = fb.seq(call(unlink, vec![end.clone()]), stop);
                            let mark = fb.seq(t.store_word(end.clone(), add(next.clone(), int(PREV_FREE))), end.clone());
                            if_flag(next, FREE, take, mark)
                        });
                        let list = fb.let_(Ty::I64, next, |_, stop| call(insert, vec![start.clone(), sub(stop, start.clone())]));
                        let at_top = eq(end.clone(), load(int(HEAP_TOP)));
                        let used = max(fb, load(int(USED_END)), end);
                        let lower = fb.seq(store(int(USED_END), used), store(int(HEAP_TOP), start.clone()));
                        if_(at_top, lower, list, Ty::Unit)
                    })
                })
            });
            let freed = size_of(load(block.clone()));
            let body = if t.gives_back != 0 {
                fb.let_(Ty::I64, freed, |fb, freed| {
                    let count = t.count_free(freed);
                    fb.seq(body, count)
                })
            } else {
                body
            };
            fb.finish("rt.release", Ty::Unit, body)
        })
    }

    // ----- Bytes -----

    /// `rt.copy(dst, src, end) -> Unit`: copies the words at `src`, `src + 8`, .. below `end`
    /// to `dst`. The ranges do not overlap.
    pub(crate) fn copy(&mut self) -> FuncId {
        self.memo("rt.copy", |_, me| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (d, s, end) = (fb.p(0), fb.p(1), fb.p(2));
            let step = fb.seq(store(d.clone(), load(s.clone())), call(me, vec![add(d, int(8)), add(s.clone(), int(8)), end.clone()]));
            let body = if_(lt(s, end), step, Expr::Unit, Ty::Unit);
            fb.finish("rt.copy", Ty::Unit, body)
        })
    }

    /// Copies the `len` bytes of the string `s` to `dst`, and up to 7 more: there must be
    /// room for `round_up8(len)` bytes. `s` and `len` are expressions without effects.
    fn copy_str(&mut self, dst: Expr, s: Expr, len: Expr) -> Expr {
        let from = add(s, int(STR_BYTES));
        call(self.copy(), vec![dst, from.clone(), add(from, round_up8(len))])
    }

    /// `rt.fill(a, words, w, untouched) -> Unit`: makes every one of the `words` words from
    /// `a` equal to `w`. Those from the address `untouched` on are known to be 0 ([`untouched`]).
    fn fill(&mut self) -> FuncId {
        self.memo("rt.fill", |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64, Ty::I64]);
            let (a, words, w, untouched) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
            // Negative when no word needs a store.
            let used = prim(PrimOp::ShrS, vec![sub(untouched, a.clone()), int(3)]);
            let fewer = fb.let_(Ty::I64, used, |_, used| if_(lt(used.clone(), words.clone()), used, words.clone(), Ty::I64));
            let words = if_(eq(w.clone(), int(0)), fewer, words, Ty::I64);
            let body = prim(PrimOp::Fill64, vec![a, words, w]);
            fb.finish("rt.fill", Ty::Unit, body)
        })
    }

    /// `rt.mem_eq(a, b, len) -> Bool` for the bytes of two strings, which can be read up to
    /// a multiple of 8.
    fn mem_eq(&mut self) -> FuncId {
        self.memo("rt.mem_eq", |_, me| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (a, b, n) = (fb.p(0), fb.p(1), fb.p(2));
            let differ = prim(PrimOp::Xor, vec![load(a.clone()), load(b.clone())]);
            let next = call(me, vec![add(a, int(8)), add(b, int(8)), sub(n.clone(), int(8))]);
            // The last word, of 1 to 8 bytes: the bytes after the end are the high ones, and
            // the shift by 64 - 8 n (taken modulo 64) drops them.
            let last = |d: Expr| eq(prim(PrimOp::Shl, vec![d, sub(int(0), mul(n.clone(), int(8)))]), int(0));
            let some = fb.let_(Ty::I64, differ, |_, d| {
                let whole = if_(eq(d.clone(), int(0)), next, Expr::Bool(false), Ty::Bool);
                if_(lt(int(8), n.clone()), whole, last(d), Ty::Bool)
            });
            let body = if_(lt(int(0), n.clone()), some, Expr::Bool(true), Ty::Bool);
            fb.finish("rt.mem_eq", Ty::Bool, body)
        })
    }

    // ----- Strings -----

    /// `rt.str_with_cap(cap) -> Str`: an empty string that can hold at least `cap` bytes,
    /// in a block of its own even when `cap` is 0.
    pub(crate) fn str_with_cap(&mut self) -> FuncId {
        self.memo("rt.str_with_cap", |t, _| {
            let alloc = t.alloc();
            let mut fb = Fb::new(&[Ty::I64]);
            let cap = fb.p(0);
            let size = str_size(cap);
            let body = fb.let_(Ty::I64, size, |fb, size| {
                fb.let_(Ty::I64, call(alloc, vec![size.clone()]), |fb, s| {
                    let len = store(s.clone(), int(0));
                    let cap = store(add(s.clone(), int(8)), sub(size, int(STR_BYTES + 8)));
                    fb.seqs(vec![len, cap], s)
                })
            });
            fb.finish("rt.str_with_cap", Ty::I64, body)
        })
    }

    /// `rt.host_str_new(len) -> Str`: a string of `len` unspecified bytes, for the host to
    /// write. A negative length is out of memory, like one that is too large.
    pub(crate) fn host_str_new(&mut self) -> FuncId {
        self.memo("rt.host_str_new", |t, _| {
            let with_cap = t.str_with_cap();
            let mut fb = Fb::new(&[Ty::I64]);
            let len = fb.p(0);
            let fail = oom(&mut fb, Ty::I64);
            let ok = if_(le(int(0), len.clone()), le(len.clone(), int(MAX_REQUEST - 64)), Expr::Bool(false), Ty::Bool);
            let make = fb.let_(Ty::I64, call(with_cap, vec![len.clone()]), |fb, s| fb.seq(store(s.clone(), len), s));
            let body = if_(ok, make, fail, Ty::I64);
            fb.finish("vow.str_new", Ty::I64, body)
        })
    }

    /// A new string holding `bytes` (at least one), in the local `s`; `seq(e, then)` evaluates `e` first.
    pub(crate) fn str_literal(&mut self, bytes: &[u8], s: LocalId, mut seq: impl FnMut(Expr, Expr) -> Expr) -> Expr {
        self.note(bytes);
        let len = bytes.len() as i64;
        let size = str_block(len);
        let at = |off: usize| add(loc(s), int(off as i64));
        let mut stores = vec![store(loc(s), int(len)), store(at(8), int(size - STR_BYTES - 8))];
        for (k, chunk) in bytes.chunks(8).enumerate() {
            // The block has room for whole words.
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            stores.push(store(at(STR_BYTES as usize + 8 * k), int(i64::from_le_bytes(word))));
        }
        let body = stores.into_iter().rev().fold(loc(s), |acc, e| seq(e, acc));
        Expr::Let { local: s, val: Box::new(self.alloc_known(size)), body: Box::new(body) }
    }

    /// `rt.resolver(name, len)`: a handle for the addresses of a machine, or minus an error. What it does is put in later (`wasi/two.rs`).
    pub(crate) fn resolver(&mut self) -> FuncId {
        if let Some(id) = self.resolver {
            return id;
        }
        let id = self.reserve();
        self.define(id, Fb::new(&[Ty::I64; 2]).finish("rt.resolver", Ty::I64, int(-1)));
        self.resolver = Some(id);
        id
    }

    /// Whether there is a static string at `at` that is this path with the zero behind it.
    pub(crate) fn is_path(&self, at: i64, path: &str) -> bool {
        self.static_strs.get(&[path.as_bytes(), b"\0"].concat()) == Some(&at)
    }

    fn note(&mut self, text: &[u8]) {
        let text = text.strip_suffix(b"\0").unwrap_or(text);
        if crate::wasi::two::is_known_path(text) {
            self.said.insert(text.to_vec());
        }
    }

    /// The address of a static string holding `bytes`: a block that is there when the
    /// program starts (see [`FnTable::data`]). It is only ever borrowed.
    pub(crate) fn static_str(&mut self, bytes: &[u8]) -> Expr {
        self.static_str_for(bytes, bytes.len())
    }

    /// [`FnTable::static_str`] in a block that has room for `room` bytes, not fewer than there are.
    pub(crate) fn static_str_for(&mut self, bytes: &[u8], room: usize) -> Expr {
        if bytes.is_empty() {
            return int(EMPTY_STR);
        }
        self.note(bytes);
        if let Some(at) = self.static_strs.get(bytes) {
            return int(*at);
        }
        let size = (str_block(room as i64) + 31) & !31;
        let at = self.static_block(&[&(bytes.len() as i64).to_le_bytes(), &(size - STR_BYTES - 8).to_le_bytes(), bytes].concat());
        self.static_strs.insert(bytes.to_vec(), at);
        int(at)
    }

    /// The address of a static block with the content `bytes`, behind a word with its size as on
    /// the heap.
    pub(crate) fn static_block(&mut self, bytes: &[u8]) -> i64 {
        // A multiple of 32 bytes, so that blocks of that size on the heap still lie in one
        // cache line each.
        let size = (8 + bytes.len()).next_multiple_of(32);
        let (first, blocks) = if self.apart && self.statics.len() + size > NEAR {
            (CONSTANTS, &mut self.constants)
        } else {
            (self.heap_start(), &mut self.statics)
        };
        let start = blocks.len();
        blocks.extend_from_slice(&(size as i64).to_le_bytes());
        blocks.extend_from_slice(bytes);
        blocks.resize(start + size, 0);
        first + start as i64 + 8
    }

    /// What the memory holds when the program starts: nothing, or the static strings and the
    /// heap top after them. Called when everything is lowered and so all of them are known.
    pub(crate) fn data(&mut self) -> Vec<(i64, Vec<u8>)> {
        if self.statics.is_empty() && self.constants.is_empty() {
            return Vec::new();
        }
        let start = match self.constants.len() as i64 {
            0 => self.heap_start() + self.statics.len() as i64,
            n => (CONSTANTS + n + INITIAL_MEMORY - 1) & -INITIAL_MEMORY,
        };
        if let (Some(id), false) = (self.memo.get("rt.more").copied(), self.threaded) {
            let more = self.more_from(start);
            self.define(id, more);
        }
        let mut data = vec![(HEAP_TOP, start.to_le_bytes().to_vec())];
        let (near, far) = (std::mem::take(&mut self.statics), std::mem::take(&mut self.constants));
        data.extend([(self.heap_start(), near), (CONSTANTS, far)].into_iter().filter(|(_, bytes)| !bytes.is_empty()));
        data
    }

    /// `rt.str_grow(s, need) -> Str`: `s` with room for `need` bytes and at least twice as many
    /// as before, in its block if that can be made longer, or in a new one.
    fn str_grow(&mut self) -> FuncId {
        self.memo(vow_ir::STR_GROW, |t, _| {
            let (with_cap, drop) = (t.str_with_cap(), t.str_drop());
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (s, need) = (fb.p(0), fb.p(1));
            let cap = max(&mut fb, need, mul(load(add(s.clone(), int(8))), int(2)));
            let body = fb.let_(Ty::I64, cap, |fb, cap| {
                fb.let_(Ty::I64, str_size(cap.clone()), |fb, size| {
                    let moved = fb.let_(Ty::I64, call(with_cap, vec![cap]), |fb, new| {
                        fb.let_(Ty::I64, load(s.clone()), |fb, len| {
                            let copy = t.copy_str(add(new.clone(), int(STR_BYTES)), s.clone(), len.clone());
                            fb.seqs(vec![store(new.clone(), len), copy, call(drop, vec![s.clone()])], new)
                        })
                    });
                    t.extended(fb, s, size.clone(), sub(size, int(STR_BYTES + 8)), moved)
                })
            });
            fb.finish(vow_ir::STR_GROW, Ty::I64, body)
        })
    }

    /// `s` if it has room for `need` bytes, else `rt.str_grow(s, need)`. Both are expressions
    /// without effects.
    pub(crate) fn str_reserve(&mut self, s: Expr, need: Expr) -> Expr {
        let room = le(need.clone(), load(add(s.clone(), int(8))));
        if_(room, s.clone(), call(self.str_grow(), vec![s, need]), Ty::I64)
    }

    /// `Str.drop(s)` and `Bytes.drop(b)`: the empty string is not a block.
    pub(crate) fn str_drop(&mut self) -> FuncId {
        self.memo("rt.str_drop", |t, _| {
            let free = t.free();
            let fb = Fb::new(&[Ty::I64]);
            let s = fb.p(0);
            let body = if_(eq(s.clone(), int(EMPTY_STR)), Expr::Unit, call(free, vec![s]), Ty::Unit);
            fb.finish("Str.drop", Ty::Unit, body)
        })
    }

    /// `Bytes.new(n, fill) -> Bytes`: `0 <= n` and `0 <= fill < 256` are proved by the
    /// caller.
    pub(crate) fn bytes_new(&mut self) -> FuncId {
        self.memo("Bytes.new", |t, _| {
            let (with_cap, fill) = (t.str_with_cap(), t.fill());
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (n, v) = (fb.p(0), fb.p(1));
            let body = t.new_block(&mut fb, call(with_cap, vec![n.clone()]), |_, fb, b, untouched| {
                let len = store(b.clone(), n.clone());
                let start = add(b.clone(), int(STR_BYTES));
                let fill = call(fill, vec![start, words(n), mul(v, int(EVERY_BYTE)), untouched]);
                fb.seqs(vec![len, fill], b)
            });
            fb.finish("Bytes.new", Ty::I64, body)
        })
    }

    /// `Str.push(s, b) -> Str`.
    pub(crate) fn str_push(&mut self) -> FuncId {
        self.memo("rt.str_push", |t, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (s, b) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, len_of(s.clone()), |fb, len| {
                fb.let_(Ty::I64, add(len.clone(), int(1)), |fb, new_len| {
                    fb.let_(Ty::I64, t.str_reserve(s, new_len.clone()), |fb, s| {
                        let put = store8(add(add(s.clone(), int(STR_BYTES)), len), b);
                        fb.seqs(vec![put, store(s.clone(), new_len)], s)
                    })
                })
            });
            fb.finish("Str.push", Ty::I64, body)
        })
    }

    /// `Str.concat(a, ref b) -> Str`.
    pub(crate) fn str_concat(&mut self) -> FuncId {
        self.memo("rt.str_concat", |t, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (a, b) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, len_of(a.clone()), |fb, la| {
                fb.let_(Ty::I64, len_of(b.clone()), |fb, lb| {
                    // Room for the whole words of `b`.
                    fb.let_(Ty::I64, add(la.clone(), round_up8(lb.clone())), |fb, need| {
                        fb.let_(Ty::I64, t.str_reserve(a, need), |fb, s| {
                            let copy = t.copy_str(add(add(s.clone(), int(STR_BYTES)), la.clone()), b, lb.clone());
                            fb.seqs(vec![copy, store(s.clone(), add(la, lb))], s)
                        })
                    })
                })
            });
            fb.finish("Str.concat", Ty::I64, body)
        })
    }

    /// `Str.eq(ref a, ref b) -> Bool`.
    pub(crate) fn str_eq(&mut self) -> FuncId {
        self.memo("rt.str_eq", |t, _| {
            let mem_eq = t.mem_eq();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (a, b) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, load(a.clone()), |_, la| {
                let bytes = call(mem_eq, vec![add(a, int(STR_BYTES)), add(b.clone(), int(STR_BYTES)), la.clone()]);
                if_(eq(la, load(b)), bytes, Expr::Bool(false), Ty::Bool)
            });
            fb.finish("Str.eq", Ty::Bool, body)
        })
    }

    /// `Str.clone(ref s) -> Str`.
    pub(crate) fn str_clone(&mut self) -> FuncId {
        self.memo("rt.str_clone", |t, _| {
            let with_cap = t.str_with_cap();
            let mut fb = Fb::new(&[Ty::I64]);
            let s = fb.p(0);
            let body = fb.let_(Ty::I64, load(s.clone()), |fb, len| {
                let copy = fb.let_(Ty::I64, call(with_cap, vec![len.clone()]), |fb, new| {
                    let copy = t.copy_str(add(new.clone(), int(STR_BYTES)), s, len.clone());
                    fb.seqs(vec![copy, store(new.clone(), len.clone())], new)
                });
                ne0(len, copy, int(EMPTY_STR), Ty::I64)
            });
            fb.finish("Str.clone", Ty::I64, body)
        })
    }

    /// `Str.from_i64(n) -> Str`. Works on `-|n|` so that the minimum value needs no
    /// special case.
    pub(crate) fn str_from_i64(&mut self) -> FuncId {
        let count = self.memo("rt.count_digits", |_, me| {
            // (m <= 0, p = -10^c, 1 <= c <= 18) -> the number of digits of m, at least c. It
            // compares with powers of ten, which takes a third of the time of dividing.
            let fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (m, p, c) = (fb.p(0), fb.p(1), fb.p(2));
            let next = call(me, vec![m.clone(), mul(p.clone(), int(10)), add(c.clone(), int(1))]);
            // The next power does not fit an `i64`, nor do numbers with 20 digits.
            let more = if_(lt(c.clone(), int(18)), next, int(19), Ty::I64);
            fb.finish("rt.count_digits", Ty::I64, if_(le(m, p), more, c, Ty::I64))
        });
        let write = self.memo("rt.write_digits", |_, me| {
            // (addr of the last digit, m <= 0) -> Unit
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (a, m) = (fb.p(0), fb.p(1));
            let digit = store8(a.clone(), sub(int(48), rem(m.clone(), 10)));
            let rest =
                fb.let_(Ty::I64, div(m, 10), |_, q| if_(eq(q.clone(), int(0)), Expr::Unit, call(me, vec![sub(a, int(1)), q]), Ty::Unit));
            let body = fb.seq(digit, rest);
            fb.finish("rt.write_digits", Ty::Unit, body)
        });
        self.memo("rt.str_from_i64", |t, _| {
            let with_cap = t.str_with_cap();
            let mut fb = Fb::new(&[Ty::I64]);
            let n = fb.p(0);
            let body = fb.let_(Ty::Bool, lt(n.clone(), int(0)), |fb, neg| {
                let m = if_(neg.clone(), n.clone(), sub(int(0), n), Ty::I64);
                fb.let_(Ty::I64, m, |fb, m| {
                    fb.let_(Ty::I64, call(count, vec![m.clone(), int(-10), int(1)]), |fb, digits| {
                        let len = if_(neg.clone(), add(digits.clone(), int(1)), digits, Ty::I64);
                        fb.let_(Ty::I64, len, |fb, len| {
                            fb.let_(Ty::I64, call(with_cap, vec![len.clone()]), |fb, t| {
                                let set = store(t.clone(), len.clone());
                                let minus = if_(neg, store8(add(t.clone(), int(STR_BYTES)), int(45)), Expr::Unit, Ty::Unit);
                                let last = sub(add(add(t.clone(), int(STR_BYTES)), len), int(1));
                                let digits = call(write, vec![last, m]);
                                fb.seqs(vec![set, minus, digits], t)
                            })
                        })
                    })
                })
            });
            fb.finish("Str.from_i64", Ty::I64, body)
        })
    }

    // ----- Flattened values in memory -----

    /// Stores the value `v` (an expression without effects, such as a local) of type
    /// `ty` at `addr`.
    pub(crate) fn store_val(&mut self, types: &Types, ty: Ty, addr: Expr, v: Expr) -> Expr {
        match ty {
            Ty::I64 | Ty::Bool => self.store_cell(types, ty, Cell::natural(ty), addr, v),
            Ty::F64 => prim(PrimOp::FStore, vec![addr, v]),
            Ty::Unit => Expr::Unit,
            Ty::Data(t) => {
                self.in_memory.insert(t);
                let f = self.store_fn(types, t, None);
                call(f, vec![addr, v])
            }
            Ty::V128 | Ty::V256 => prim(PrimOp::Simd(Simd { op: SimdOp::Store, lanes: Lanes::I64, wide: ty == Ty::V256 }), vec![addr, v]),
        }
    }

    /// Loads a value of type `ty` from `addr`.
    pub(crate) fn load_val(&mut self, types: &Types, ty: Ty, addr: Expr) -> Expr {
        match ty {
            Ty::I64 | Ty::Bool => self.load_cell(types, ty, Cell::natural(ty), addr),
            Ty::F64 => prim(PrimOp::FLoad, vec![addr]),
            Ty::Unit => Expr::Unit,
            Ty::Data(t) => {
                self.in_memory.insert(t);
                let f = self.load_fn(types, t, None);
                call(f, vec![addr])
            }
            Ty::V128 | Ty::V256 => prim(PrimOp::Simd(Simd { op: SimdOp::Load, lanes: Lanes::I64, wide: ty == Ty::V256 }), vec![addr]),
        }
    }

    /// Stores `v`, a value whose only part is a number, a truth value or the number of a constructor, as `cell` says.
    fn store_cell(&mut self, types: &Types, ty: Ty, cell: Cell, addr: Expr, v: Expr) -> Expr {
        match ty {
            Ty::Bool => prim(cell.store(), vec![addr, if_(v, int(1), int(0), Ty::I64)]),
            Ty::Data(t) => {
                self.in_memory.insert(t);
                let f = self.store_fn(types, t, (types.cell(ty) != Some(cell)).then_some(cell));
                call(f, vec![addr, v])
            }
            Ty::F64 if cell == Cell::Word => prim(PrimOp::FStore, vec![addr, v]),
            _ => prim(cell.store(), vec![addr, v]),
        }
    }

    /// Loads one.
    fn load_cell(&mut self, types: &Types, ty: Ty, cell: Cell, addr: Expr) -> Expr {
        match ty {
            Ty::Bool => if_(eq(prim(cell.load(), vec![addr]), int(0)), Expr::Bool(false), Expr::Bool(true), Ty::Bool),
            Ty::Data(t) => {
                self.in_memory.insert(t);
                let f = self.load_fn(types, t, (types.cell(ty) != Some(cell)).then_some(cell));
                call(f, vec![addr])
            }
            Ty::F64 if cell == Cell::Word => prim(PrimOp::FLoad, vec![addr]),
            _ => prim(cell.load(), vec![addr]),
        }
    }

    /// Stores the field `v` of the type `ty`, which is at `place` in the value at `addr`.
    pub(crate) fn store_field(&mut self, types: &Types, ty: Ty, addr: Expr, place: Place, v: Expr) -> Expr {
        let at = add(addr, int(place.at));
        match place.cell {
            Some(cell) => self.store_cell(types, ty, cell, at, v),
            None => self.store_val(types, ty, at, v),
        }
    }

    fn load_field(&mut self, types: &Types, ty: Ty, addr: Expr, place: Place) -> Expr {
        let at = add(addr, int(place.at));
        match place.cell {
            Some(cell) => self.load_cell(types, ty, cell, at),
            None => self.load_val(types, ty, at),
        }
    }

    /// `store.T(addr, v: T) -> Unit`. `cell`: how the only part of `v` is stored, if not as in a value on its own.
    fn store_fn(&mut self, types: &Types, tid: TypeId, cell: Option<Cell>) -> FuncId {
        let name = format!("rt.store.{}{}", tid.0, cell.map_or(String::new(), |c| format!(".{c:?}")));
        self.memo(&name.clone(), |t, _| {
            let ty = Ty::Data(tid);
            let mut fb = Fb::new(&[Ty::I64, ty]);
            let (addr, v) = (fb.p(0), fb.p(1));
            let mut arms = Vec::new();
            let layout = types.layout(tid);
            for (k, c) in types[tid.0 as usize].ctors.iter().enumerate() {
                let binders: Vec<LocalId> = c.fields.iter().map(|f| fb.fresh(*f)).collect();
                let mut stores = Vec::new();
                if let Some(tag) = layout.tag {
                    stores.push(prim(cell.unwrap_or(tag).store(), vec![addr.clone(), int(k as i64)]));
                }
                for ((f, b), place) in c.fields.iter().zip(&binders).zip(&layout.fields[k]) {
                    let place = Place { cell: place.cell.map(|own| cell.unwrap_or(own)), ..*place };
                    stores.push(t.store_field(types, *f, addr.clone(), place, loc(*b)));
                }
                let body = fb.seqs(stores, Expr::Unit);
                arms.push(MatchArm { binders, body });
            }
            let body = Expr::Match { scrut: Box::new(v), ty: tid, arms, result: Ty::Unit };
            fb.finish(&name, Ty::Unit, body)
        })
    }

    /// `load.T(addr) -> T`. `cell` as in [`FnTable::store_fn`].
    fn load_fn(&mut self, types: &Types, tid: TypeId, cell: Option<Cell>) -> FuncId {
        let name = format!("rt.load.{}{}", tid.0, cell.map_or(String::new(), |c| format!(".{c:?}")));
        self.memo(&name.clone(), |t, _| {
            let ty = Ty::Data(tid);
            let mut fb = Fb::new(&[Ty::I64]);
            let addr = fb.p(0);
            let ctors = &types[tid.0 as usize].ctors;
            let layout = types.layout(tid);
            let build = |t: &mut FnTable, k: usize| {
                let mut args = Vec::new();
                for (f, place) in ctors[k].fields.iter().zip(&layout.fields[k]) {
                    let place = Place { cell: place.cell.map(|own| cell.unwrap_or(own)), ..*place };
                    args.push(t.load_field(types, *f, addr.clone(), place));
                }
                Expr::Ctor { ty: tid, ctor: k as u32, args }
            };
            let Some(tagged) = layout.tag else {
                let body = build(t, 0);
                return fb.finish(&name, ty, body);
            };
            let tag = fb.fresh(Ty::I64);
            let last = ctors.len().saturating_sub(1);
            // Pieces of up to 16 constructors, each a chain of comparisons, under a tree of them: thousands
            // of constructors in one chain would nest deeper than the backends allow.
            let mut pieces = Vec::new();
            for from in (0..=last).step_by(16) {
                let end = last.min(from + 15);
                let mut chain = build(t, end);
                for k in (from..end).rev() {
                    let this = build(t, k);
                    chain = if_(eq(loc(tag), int(k as i64)), this, chain, ty);
                }
                pieces.push((from, chain));
            }
            while pieces.len() > 1 {
                let mut half = Vec::new();
                let mut rest = pieces.into_iter();
                while let Some((from, below)) = rest.next() {
                    half.push(match rest.next() {
                        Some((middle, above)) => (from, if_(lt(loc(tag), int(middle as i64)), below, above, ty)),
                        None => (from, below),
                    });
                }
                pieces = half;
            }
            let chain = pieces.remove(0).1;
            let body =
                Expr::Let { local: tag, val: Box::new(prim(cell.unwrap_or(tagged).load(), vec![addr.clone()])), body: Box::new(chain) };
            fb.finish(&name, ty, body)
        })
    }

    /// `box.T(v: T) -> I64`: a new block holding `v`.
    pub(crate) fn box_fn(&mut self, types: &Types, tid: TypeId) -> FuncId {
        let name = format!("rt.box.{}", tid.0);
        let id = self.memo(&name.clone(), |t, _| {
            let ty = Ty::Data(tid);
            let mut fb = Fb::new(&[ty]);
            let v = fb.p(0);
            let body = fb.let_(Ty::I64, t.empty_box(types, tid), |fb, p| {
                let st = t.store_val(types, ty, p.clone(), v);
                fb.seq(st, p)
            });
            fb.finish(&name, Ty::I64, body)
        });
        self.boxes.insert(id, tid);
        id
    }

    /// The type of what `f` puts into a new block, if it is one of [`FnTable::box_fn`].
    pub(crate) fn boxes(&self, f: FuncId) -> Option<TypeId> {
        self.boxes.get(&f).copied()
    }

    /// A new block for a value of the type `tid`, with nothing in it yet.
    pub(crate) fn empty_box(&mut self, types: &Types, tid: TypeId) -> Expr {
        self.in_memory.insert(tid);
        self.alloc_known(box_block(types, Ty::Data(tid)))
    }

    /// Stores the number of the constructor `ctor` of a value of the type `tid` at `addr`, if values of it have one there.
    pub(crate) fn store_tag(&self, types: &Types, tid: TypeId, ctor: u32, addr: Expr) -> Option<Expr> {
        types.layout(tid).tag.map(|tag| prim(tag.store(), vec![addr, int(i64::from(ctor))]))
    }

    /// `unbox.T(p) -> T`: reads the value in the block `p` and frees the block.
    pub(crate) fn unbox_fn(&mut self, types: &Types, tid: TypeId) -> FuncId {
        let name = format!("rt.unbox.{}", tid.0);
        self.memo(&name.clone(), |t, _| {
            let ty = Ty::Data(tid);
            let free = t.free_known(box_block(types, ty));
            let mut fb = Fb::new(&[Ty::I64]);
            let p = fb.p(0);
            let ld = t.load_val(types, ty, p.clone());
            let body = fb.let_(ty, ld, |fb, v| fb.seq(call(free, vec![p]), v));
            fb.finish(&name, ty, body)
        })
    }

    /// `peek.T(p) -> T`: reads the value in the block `p` (a borrow).
    pub(crate) fn peek_fn(&mut self, types: &Types, tid: TypeId) -> FuncId {
        self.in_memory.insert(tid);
        self.load_fn(types, tid, None)
    }

    /// A function that gives a value of any type because it never returns: for what cannot
    /// happen. If it does, the program ends as if memory had run out.
    pub(crate) fn never(&mut self, ty: Ty) -> FuncId {
        let name = format!("rt.never.{ty:?}");
        self.memo(&name.clone(), |_, own| {
            let mut fb = Fb::new(&[]);
            let body = fb.seq(prim(PrimOp::Abort, vec![int(OOM_STATUS)]), call(own, Vec::new()));
            fb.finish(&name, ty, body)
        })
    }

    // ----- Arrays -----

    /// `Array.new.T(n, fill: T) -> Array`: `n >= 0` is proved by the caller.
    pub(crate) fn array_new(&mut self, types: &Types, elem: Ty, elem_name: &str) -> FuncId {
        let name = format!("Array.new({elem_name})");
        let stride = types.bytes(elem);
        self.memo(&name.clone(), |t, _| {
            let alloc = t.alloc();
            let mut fb = Fb::new(&[Ty::I64, elem]);
            let (n, v) = (fb.p(0), fb.p(1));
            let size = block_size(&mut fb, add(int(8), mul(n.clone(), int(stride))));
            let make = t.new_block(&mut fb, call(alloc, vec![size]), |t, fb, p, untouched| {
                let len = store(p.clone(), n.clone());
                let start = add(p.clone(), int(8));
                let fill = match elem {
                    Ty::I64 => call(t.fill(), vec![start, n.clone(), v, untouched]),
                    Ty::F64 => {
                        let bits = prim(PrimOp::FToBits, vec![v]);
                        call(t.fill(), vec![start, n.clone(), bits, untouched])
                    }
                    Ty::Bool => {
                        let word = if_(v, int(EVERY_BYTE), int(0), Ty::I64);
                        call(t.fill(), vec![start, words(n.clone()), word, untouched])
                    }
                    _ => t.fill_values(fb, types, elem, elem_name, start, n.clone(), v, untouched),
                };
                fb.seqs(vec![len, fill], p)
            });
            let body = if stride == 0 {
                make
            } else {
                let fail = oom(&mut fb, Ty::I64);
                if_(le(n, int(MAX_REQUEST / stride)), make, fail, Ty::I64)
            };
            fb.finish(&name, Ty::I64, body)
        })
    }

    /// `I32s.new(n, fill)` and the like: `n >= 0`, and that `fill` fits, is proved by the caller.
    pub(crate) fn narrow_new(&mut self, kind: Narrow) -> FuncId {
        let name = format!("{}.new", kind.name());
        self.memo(&name.clone(), |t, _| {
            let (alloc, fill) = (t.alloc(), t.fill());
            let mut fb = Fb::new(&[Ty::I64, kind.ty()]);
            let (n, v) = (fb.p(0), fb.p(1));
            let size = block_size(&mut fb, add(int(8), mul(n.clone(), int(kind.bytes()))));
            // A word made of copies of the element with these low bits.
            let word = |bits: Expr| match kind {
                Narrow::I16 => mul(and(bits, 0xFFFF), int(0x0001_0001_0001_0001)),
                _ => mul(and(bits, 0xFFFF_FFFF), int(0x0000_0001_0000_0001)),
            };
            let make = t.new_block(&mut fb, call(alloc, vec![size]), |_, fb, p, untouched| {
                let all = |word: Expr| {
                    let count = words(mul(n.clone(), int(kind.bytes())));
                    vec![store(p.clone(), n.clone()), call(fill, vec![add(p.clone(), int(8)), count, word, untouched])]
                };
                if kind != Narrow::F32 {
                    return fb.seqs(all(word(v)), p.clone());
                }
                // The word for the length, which every block has, shows the bits.
                let bits = fb.let_(Ty::I64, prim(PrimOp::Load32, vec![p.clone()]), |fb, bits| fb.seqs(all(word(bits)), p.clone()));
                fb.seqs(vec![prim(PrimOp::FStore32, vec![p.clone(), v])], bits)
            });
            let fail = oom(&mut fb, Ty::I64);
            let body = if_(le(n.clone(), int(MAX_REQUEST / kind.bytes())), make, fail, Ty::I64);
            fb.finish(&name, Ty::I64, body)
        })
    }

    /// Stores `v`, of a data type, in the `n` elements from `start`. Many elements of less than 8 bytes that fill words are stored by
    /// the word. When all bytes of a larger one are 0, so are those of the others.
    #[allow(clippy::too_many_arguments)]
    fn fill_values(
        &mut self,
        fb: &mut Fb,
        types: &Types,
        elem: Ty,
        elem_name: &str,
        start: Expr,
        n: Expr,
        v: Expr,
        untouched: Expr,
    ) -> Expr {
        let bytes = types.bytes(elem);
        let k = (bytes + 7) / 8;
        let one_by_one = call(self.array_fill(types, elem, elem_name), vec![start.clone(), n.clone(), v.clone()]);
        if !(1..=MAX_TESTED).contains(&k) {
            return one_by_one;
        }
        // What makes a word of copies of an element with zeros above it.
        let copies = match bytes {
            1 => Some(EVERY_BYTE),
            2 => Some(0x0001_0001_0001_0001),
            4 => Some(0x0000_0001_0000_0001),
            _ => None,
        };
        // The bytes a constructor does not use, and those behind a value, are unspecified: 0 here. The bits of a
        // NaN are, too, but not that some are 1. The block ends with a whole word.
        let word = |i: i64| add(start.clone(), int(8 * i));
        let mut first: Vec<Expr> = (0..k).map(|i| store(word(i), int(0))).collect();
        let mut any = (0..k).map(|i| load(word(i))).reduce(|a, b| prim(PrimOp::Or, vec![a, b])).unwrap_or(int(0));
        // A number as a whole word, which is read again at once: what is known about it stays known.
        first.push(if types.cell(elem).is_some_and(|c| c != Cell::F32) {
            any = if bytes < 8 { prim(PrimOp::And, vec![any, int((1 << (8 * bytes)) - 1)]) } else { any };
            self.store_cell(types, elem, Cell::Word, start.clone(), v)
        } else {
            self.store_val(types, elem, start.clone(), v)
        });
        let fill = self.fill();
        let all = fb.let_(Ty::I64, any, |_, any| {
            let words = |w: Expr| call(fill, vec![start.clone(), words(mul(n.clone(), int(bytes))), w, untouched.clone()]);
            let other = match copies {
                // Of a few elements the compiler often knows all.
                Some(m) => if_(lt(n.clone(), int(FEW)), one_by_one, words(mul(any.clone(), int(m))), Ty::Unit),
                None => one_by_one,
            };
            ne0(any, other, words(int(0)), Ty::Unit)
        });
        let some = fb.seqs(first, all);
        if_(lt(int(0), n), some, Expr::Unit, Ty::Unit)
    }

    /// `(addr, k, v) -> Unit`: stores `v` in the `k` elements from `addr`, for elements that
    /// `rt.fill` does not handle.
    fn array_fill(&mut self, types: &Types, elem: Ty, elem_name: &str) -> FuncId {
        let name = format!("Array.fill({elem_name})");
        let stride = types.bytes(elem);
        self.memo(&name.clone(), |t, me| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, elem]);
            let (a, k, v) = (fb.p(0), fb.p(1), fb.p(2));
            let body = if stride == 0 {
                Expr::Unit
            } else {
                let st = t.store_val(types, elem, a.clone(), v.clone());
                let next = call(me, vec![add(a, int(stride)), sub(k.clone(), int(1)), v]);
                let step = fb.seq(st, next);
                if_(lt(int(0), k), step, Expr::Unit, Ty::Unit)
            };
            fb.finish(&name, Ty::Unit, body)
        })
    }
}

#[cfg(test)]
mod tests {
    //! The allocator on its own in the reference interpreter, against a model. After every
    //! operation the whole heap is walked and every invariant of the module comment is
    //! checked. Short scripts call `alloc` and `free` one by one ([`Sim`]); long random ones
    //! run inside one program that asks the host for each operation ([`random_run`]).

    use super::*;
    use std::collections::{BTreeMap, HashSet};
    use vow_backend::{Exit, Interpreter};
    use vow_ir::{Export, Import, ImportId, Program};

    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }

        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    const STOP: i64 = i64::MIN;
    const REST: i64 = i64::MIN + 1;

    /// Exports `alloc(n, w)`, which first makes the contents of the new block 0 with
    /// `rt.fill`, as a new array of zeros does, and gives them to the host's `zeroed(p, words)`;
    /// then it fills every word the block can hold with `w`, as strings may. Exports `free(p)`
    /// and `flush()`, too. `main` performs the operations the host gives: it calls
    /// `next(result of the last operation)`, which answers `n >= 0` to allocate `n` bytes
    /// filled with `word()`, `-p` to free `p`, `REST` for what a rest does ([`rest`]), or `STOP`. And it exports `extend(p, n, w)`, which
    /// makes the block at `p` one for `n` bytes with `rt.extend`, fills it with `w` and
    /// answers 1, or 0 when it stays as it is.
    fn program() -> Program {
        let mut t = FnTable { gives_back: 256, ..FnTable::default() };
        let main = t.reserve();
        let (alloc, free, fill, flush, extend) = (t.alloc(), t.free(), t.fill(), t.flush(), t.extend());
        let rest = t.rest_at_once();
        let import = |k: u32, args: Vec<Expr>| Expr::CallImport { import: ImportId(k), args };
        let filled = t.memo("filled", |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (n, w) = (fb.p(0), fb.p(1));
            let (from, size) = (untouched(&mut fb), block_size(&mut fb, n));
            let body = fb.let_(Ty::I64, from, |fb, from| {
                fb.let_(Ty::I64, call(alloc, vec![size]), |fb, p| {
                    let words = div(sub(size_of(load(sub(p.clone(), int(8)))), int(8)), 8);
                    let zeros = call(fill, vec![p.clone(), words.clone(), int(0), from.clone()]);
                    let seen = import(2, vec![p.clone(), words.clone()]);
                    let marks = call(fill, vec![p.clone(), words, w, from]);
                    fb.seqs(vec![zeros, seen, marks], p)
                })
            });
            fb.finish("filled", Ty::I64, body)
        });
        let run = t.memo("run", |_, me| {
            let mut fb = Fb::new(&[Ty::I64]);
            let last = fb.p(0);
            let body = fb.let_(Ty::I64, import(0, vec![last]), |fb, op| {
                let give = call(me, vec![call(filled, vec![op.clone(), import(1, vec![])])]);
                let take = fb.seq(call(free, vec![sub(int(0), op.clone())]), call(me, vec![int(0)]));
                let pause = fb.seq(call(rest, vec![]), call(me, vec![int(0)]));
                let take = if_(eq(op.clone(), int(REST)), pause, take, Ty::I64);
                let act = if_(le(int(0), op.clone()), give, take, Ty::I64);
                if_(eq(op, int(STOP)), int(0), act, Ty::I64)
            });
            fb.finish("run", Ty::I64, body)
        });
        let flush_all =
            t.memo("flush_all", |_, _| Fb::new(&[]).finish("flush_all", Ty::Unit, call(flush, vec![int(QUICK_BASE + MIN_BLOCK / 2)])));
        let longer = t.memo("longer", |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (p, n, w) = (fb.p(0), fb.p(1), fb.p(2));
            let size = block_size(&mut fb, n);
            let words = div(sub(size_of(load(sub(p.clone(), int(8)))), int(8)), 8);
            let marks = fb.seq(call(fill, vec![p.clone(), words, w, int(i64::MAX)]), int(1));
            let body = if_(call(extend, vec![p, size]), marks, int(0), Ty::I64);
            fb.finish("longer", Ty::I64, body)
        });
        t.define(main, Fb::new(&[]).finish("main", Ty::I64, call(run, vec![int(0)])));
        let import = |name: &str, params: usize, ret: Ty| Import {
            module: "t".into(),
            name: name.into(),
            params: vec![Ty::I64; params],
            ret,
            c: None,
        };
        let imports = vec![import("next", 1, Ty::I64), import("word", 0, Ty::I64), import("zeroed", 2, Ty::Unit)];
        let exports = [("alloc", filled), ("free", free), ("flush", flush_all), ("extend", longer), ("rest", rest)]
            .map(|(name, func)| Export { name: name.into(), func })
            .to_vec();
        let funcs = t.funcs.into_iter().map(|f| f.expect("defined")).collect();
        Program { types: vec![], funcs, main, imports, exports, data: vec![] }
    }

    /// The host's `zeroed(p, words)`.
    fn assert_zeroed(mem: &[u8], args: &[i64]) {
        let bytes = &mem[args[0] as usize..(args[0] + 8 * args[1]) as usize];
        assert!(bytes.iter().all(|b| *b == 0), "{} words at {} are not all 0", args[1], args[0]);
    }

    fn word(mem: &[u8], at: i64) -> i64 {
        i64::from_le_bytes(mem[at as usize..at as usize + 8].try_into().unwrap())
    }

    /// The size of the block in use at `b`.
    fn header_size(mem: &[u8], b: i64) -> i64 {
        word(mem, b) & -16
    }

    /// The sizes of the free blocks.
    fn free_blocks(mem: &[u8]) -> Vec<i64> {
        let (mut b, mut sizes) = (HEAP_START, vec![]);
        while b < word(mem, HEAP_TOP) {
            if word(mem, b) & FREE != 0 {
                sizes.push(header_size(mem, b));
            }
            b += header_size(mem, b);
        }
        sizes
    }

    /// The size class of a block, as the module comment defines it.
    fn class_of(size: i64) -> i64 {
        if size < SMALL_LIMIT {
            return size / 16;
        }
        let k = i64::from(size.ilog2()) - 10;
        (64 + 8 * k + (size >> (k + 7)) - 8).min(CLASSES - 1)
    }

    fn size_for(n: i64) -> i64 {
        ((n + 8 + 15) / 16 * 16).max(MIN_BLOCK)
    }

    struct Block {
        addr: i64,
        len: i64,
        byte: u8,
    }

    /// What the program should have in memory.
    #[derive(Default)]
    struct Model {
        live: Vec<Block>,
        ops: u64,
        /// The most live bytes, live blocks, largest block and highest heap end so far.
        peak_live: i64,
        peak_blocks: i64,
        largest: i64,
        peak_heap: i64,
        /// The heap top at the last check.
        top: i64,
    }

    impl Model {
        /// The word the next block is filled with: its bytes are equal, and not 0.
        fn fill(&self) -> i64 {
            i64::from_le_bytes([(self.ops % 251) as u8 + 1; 8])
        }

        /// The program allocated `n` bytes at `addr` and filled the block.
        fn allocated(&mut self, mem: &[u8], n: i64, addr: i64) {
            let len = header_size(mem, addr - 8) - 8;
            assert!(len >= n, "asked for {n}, got {len}");
            assert!(len + 8 <= size_for(n) + 16, "asked for {n}, got {len}");
            self.live.push(Block { addr, len, byte: self.fill() as u8 });
            self.largest = self.largest.max(len + 8);
            self.ops += 1;
            self.check(mem);
        }

        /// Forgets a live block that the program is about to free. Its bytes are intact.
        fn take(&mut self, mem: &[u8], i: usize) -> i64 {
            let b = self.live.swap_remove(i % self.live.len());
            let bytes = &mem[b.addr as usize..(b.addr + b.len) as usize];
            assert!(bytes.iter().all(|x| *x == b.byte), "the block at {} was overwritten", b.addr);
            self.ops += 1;
            b.addr
        }

        /// Walks the heap and the free lists and checks every invariant.
        fn check(&mut self, mem: &[u8]) {
            let top = match word(mem, HEAP_TOP) {
                0 => HEAP_START,
                t => t,
            };
            assert!(top >= HEAP_START && top % 16 == 0 && top <= mem.len() as i64);
            // The quick lists: blocks that nobody holds, marked in use, each in the list of its
            // size.
            let live: BTreeMap<i64, i64> = self.live.iter().map(|b| (b.addr - 8, b.len + 8)).collect();
            assert_eq!(live.len(), self.live.len(), "an address was handed out twice");
            let mut quick = HashSet::new();
            for units in 0..SMALL_LIMIT / 16 {
                let mut p = word(mem, QUICK_BASE + 8 * units);
                while p != 0 {
                    assert!(quick.insert(p - 8), "{p} is twice in a quick list");
                    assert!(!live.contains_key(&(p - 8)), "a live block is in a quick list");
                    assert_eq!(header_size(mem, p - 8), 16 * units, "in the quick list");
                    p = word(mem, p);
                }
            }
            // Block by block: they tile the heap; no two adjacent ones are free, the last is
            // in use, and headers tell whether the previous block is free.
            let (mut b, mut prev_free, mut seen, mut free) = (HEAP_START, false, 0, BTreeMap::new());
            let mut quick_bytes = 0;
            while b < top {
                let (h, size) = (word(mem, b), header_size(mem, b));
                if h & FREE != 0 {
                    assert_eq!(h, size + FREE, "header of the free block at {b}");
                    assert!(!prev_free, "two adjacent free blocks at {b}");
                    assert!(!live.contains_key(&b) && !quick.contains(&b), "a block in use is marked free");
                    assert_eq!(word(mem, b + size - 8), size, "footer of the free block at {b}");
                    free.insert(b, size);
                } else {
                    assert_eq!(h, size + if prev_free { PREV_FREE } else { 0 }, "header of the block at {b}");
                    if quick.contains(&b) {
                        quick_bytes += size;
                    } else {
                        assert_eq!(live.get(&b), Some(&size), "a block in use at {b} that nobody holds");
                    }
                    seen += 1;
                }
                assert!(size >= MIN_BLOCK && size % 16 == 0, "size {size} at {b}");
                prev_free = h & FREE != 0;
                b += size;
            }
            assert_eq!(b, top, "the blocks end at the heap top");
            assert!(!prev_free, "the block before the top is free");
            assert_eq!(seen, live.len() + quick.len());
            // What was never handed out is 0. All of it is looked at now and then.
            let untouched = top.max(word(mem, USED_END)) as usize;
            let end = if self.ops.is_multiple_of(512) { mem.len() } else { mem.len().min(untouched + 4096) };
            assert!(mem[untouched..end].iter().all(|b| *b == 0), "memory after {untouched} was written");
            // The lists hold exactly the free blocks, each in its class.
            let mut listed = HashSet::new();
            let mut nonempty = vec![0; (CLASSES / 8) as usize];
            for c in 0..CLASSES {
                let mut link = CLASS_BASE + 8 * c;
                let mut b = word(mem, link);
                nonempty[(c / 8) as usize] += i64::from(b != 0);
                while b != 0 {
                    assert!(listed.insert(b), "{b} is listed twice");
                    let size = *free.get(&b).unwrap_or_else(|| panic!("{b} is listed but not free"));
                    assert_eq!(class_of(size), c, "size {size}");
                    assert_eq!(word(mem, b + 16), link, "back link of {b}");
                    link = b + 8;
                    b = word(mem, link);
                }
            }
            assert_eq!(listed.len(), free.len(), "a free block is in no list");
            for (g, n) in nonempty.iter().enumerate() {
                let at = GROUP_BASE + 8 * g as i64;
                assert_eq!(word(mem, at), *n, "counter of group {g}");
                assert!(*n == 0 || at <= word(mem, HIGH_GROUP), "group {g} is above HIGH_GROUP");
            }
            // The counters.
            let bytes: i64 = live.values().sum();
            assert_eq!((word(mem, LIVE_BLOCKS), word(mem, LIVE_BYTES)), (live.len() as i64, bytes));
            assert_eq!(word(mem, FREE_BYTES), free.values().sum::<i64>());
            assert_eq!(&mem[EMPTY_STR as usize..EMPTY_STR as usize + 16], &[0; 16], "the empty string");
            // The heap bound of the module comment.
            self.peak_live = self.peak_live.max(bytes);
            self.peak_blocks = self.peak_blocks.max(live.len() as i64);
            self.peak_heap = self.peak_heap.max(top - HEAP_START);
            let bound = self.peak_live + self.peak_blocks * self.largest * 9 / 8 + QUICK_LIMIT * SMALL_LIMIT / 32 + QUICK_LIMIT;
            assert!(self.peak_heap <= bound, "heap {} over the bound {bound}", self.peak_heap);
            // The top rises for a small request only while the quick lists are short.
            if top > self.top && !self.live.is_empty() && self.live[self.live.len() - 1].len + 8 < SMALL_LIMIT {
                assert!(quick_bytes <= QUICK_LIMIT, "the top rose with {quick_bytes} bytes in the quick lists");
            }
            self.top = top;
            if seen == 0 {
                assert_eq!(top, HEAP_START, "an empty heap has no blocks");
            }
        }
    }

    /// Calls `alloc` and `free` one by one.
    struct Sim<'p> {
        it: Interpreter<'p, 'p>,
        m: Model,
    }

    impl<'p> Sim<'p> {
        fn new(p: &'p Program) -> Sim<'p> {
            let mut it = Interpreter::new(p).expect("valid program");
            it.set_host(|call| {
                assert_eq!(call.name, "zeroed");
                assert_zeroed(call.memory, call.args);
                Ok(0)
            });
            Sim { it, m: Model::default() }
        }

        fn word(&self, at: i64) -> i64 {
            word(self.it.memory(), at)
        }

        fn alloc(&mut self, n: i64) -> i64 {
            let exit = self.it.call_export("alloc", &[n, self.m.fill()]).expect("alloc runs");
            let Exit::Return(a) = exit else { panic!("aborted") };
            self.m.allocated(self.it.memory(), n, a);
            a
        }

        fn free(&mut self, i: usize) {
            let a = self.m.take(self.it.memory(), i);
            self.it.call_export("free", &[a]).expect("free runs");
            self.m.check(self.it.memory());
        }

        /// Makes live block `i` one for `n` bytes where it is; whether that was done.
        fn extend(&mut self, i: usize, n: i64) -> bool {
            let b = &self.m.live[i];
            let (addr, size, top) = (b.addr, b.len + 8, self.word(HEAP_TOP));
            let exit = self.it.call_export("extend", &[addr, n, self.m.fill()]).expect("extend runs");
            let Exit::Return(done) = exit else { panic!("aborted") };
            let largest = free_blocks(self.it.memory()).into_iter().max().unwrap_or(0);
            if done == 1 {
                assert!(size >= SMALL_LIMIT && size < size_for(n) && addr - 8 + size == top, "block of {size} bytes for {n}");
                assert!(largest < size_for(n), "a free block of {largest} bytes would have done for {n}");
                let byte = self.m.fill() as u8;
                let len = header_size(self.it.memory(), addr - 8) - 8;
                assert_eq!(len + 8, size_for(n));
                self.m.live[i] = Block { addr, len, byte };
                self.m.largest = self.m.largest.max(len + 8);
            } else if size >= SMALL_LIMIT && (size + 1..=MAX_REQUEST).contains(&size_for(n)) && addr - 8 + size == top {
                assert!(self.word(FREE_BYTES) >= size_for(n), "nothing stood in the way");
            }
            self.m.ops += 1;
            self.m.check(self.it.memory());
            done == 1
        }

        /// Gives the quick lists back to the free lists.
        fn flush(&mut self) {
            self.it.call_export("flush", &[]).expect("flush runs");
            self.m.check(self.it.memory());
            assert!((0..SMALL_LIMIT / 16).all(|c| self.word(QUICK_BASE + 8 * c) == 0));
        }

        /// The heap end when nothing is left in the quick lists.
        fn flushed_top(&mut self) -> i64 {
            self.flush();
            self.word(HEAP_TOP)
        }

        /// Frees the live block at `a`.
        fn free_at(&mut self, a: i64) {
            self.free(self.m.live.iter().position(|b| b.addr == a).expect("a live block"));
        }

        /// Frees everything; there is no trace of it in the heap.
        fn free_all(&mut self) {
            while !self.m.live.is_empty() {
                self.free(self.m.live.len() - 1);
            }
            assert_eq!(self.flushed_top(), HEAP_START);
        }
    }

    /// `len` operations with about `target` live blocks of sizes drawn by `size`, then
    /// frees everything. Returns the peak heap over the peak live bytes, in percent.
    fn random_run(p: &Program, rng: &mut Rng, len: usize, target: u64, size: impl Fn(&mut Rng) -> i64 + Send) -> i64 {
        let mut m = Model::default();
        let mut it = Interpreter::new(p).expect("valid program");
        let (mut k, mut last) = (0, None);
        let model = &mut m;
        it.set_host(move |call| {
            let mem = &*call.memory;
            match call.name {
                "word" => return Ok(model.fill()),
                "zeroed" => {
                    assert_zeroed(mem, call.args);
                    return Ok(0);
                }
                _ => {}
            }
            match last {
                Some(n) if n >= 0 => model.allocated(mem, n, call.args[0]),
                _ => model.check(mem),
            }
            k += 1;
            // The number of live blocks wanders around the target, with a dip every 1000.
            let want = if k % 1000 < 100 { target / 4 } else { target };
            let live = model.live.len() as u64;
            let op = if k <= len && rng.below(100) == 0 {
                model.ops += 1;
                REST
            } else if k > len {
                if live == 0 {
                    return Ok(STOP);
                }
                -model.take(mem, rng.below(live) as usize)
            } else if live > 0 && rng.below(want + live + 1) < live {
                // Mostly any block, sometimes the newest or the oldest.
                let i = match rng.below(4) {
                    0 => live - 1,
                    1 => 0,
                    _ => rng.below(live),
                };
                -model.take(mem, i as usize)
            } else {
                size(rng)
            };
            last = Some(op);
            Ok(op)
        });
        assert_eq!(it.run_main().expect("runs"), Exit::Return(0));
        drop(it);
        assert!(m.live.is_empty() && m.ops >= len as u64);
        100 * m.peak_heap / m.peak_live
    }

    #[test]
    fn random_sequences_keep_every_invariant() {
        let p = program();
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        type Dist = (&'static str, u64, fn(&mut Rng) -> i64);
        let dists: [Dist; 7] = [
            ("small", 120, |r| r.below(300) as i64),
            ("tiny", 200, |r| r.below(60) as i64),
            ("around the small limit", 60, |r| 950 + r.below(150) as i64),
            ("mixed", 60, |r| if r.below(5) == 0 { 1000 + r.below(8000) as i64 } else { r.below(200) as i64 }),
            // The old design: remainders of large blocks piled up in one list.
            ("up to 48 KB", 6, |r| 8 + 8 * r.below(6000) as i64),
            ("powers of two and their neighbours", 30, |r| (1i64 << r.below(15)) + r.below(33) as i64 - 16),
            ("growing", 25, |r| 16 + (r.next() % (1 << (4 + r.below(10)))) as i64),
        ];
        for (name, target, size) in dists {
            let ratio = random_run(&p, &mut rng, 8_000, target, |r| size(r).max(0));
            // Measured: at most 113%.
            assert!(ratio <= 150, "{name}: the heap was {ratio}% of the peak live bytes");
        }
    }

    #[test]
    fn a_rest_gives_back_all_that_is_free() {
        let p = program();
        let mut sim = Sim::new(&p);
        let mut rng = Rng(5);
        for round in 0..6 {
            let kept: Vec<i64> = (0..400)
                .map(|k| (k, sim.alloc(rng.below(if k % 7 == 0 { 3000 } else { 200 }) as i64)))
                .filter(|(k, _)| k % 60 == round)
                .map(|(_, a)| a)
                .collect();
            while let Some(i) = sim.m.live.iter().position(|b| !kept.contains(&b.addr)) {
                sim.free(i);
            }
            sim.it.call_export("rest", &[]).expect("rest runs");
            sim.m.check(sim.it.memory());
            let quick = (0..SMALL_LIMIT / 16).filter(|c| sim.word(QUICK_BASE + 8 * c) != 0).count();
            assert_eq!(quick, 0, "quick lists with a block");
            // The interpreter fills with 0xDB what is given back.
            let (mem, top) = (sim.it.memory(), sim.word(HEAP_TOP));
            let (mut b, mut pages) = (HEAP_START, 0);
            while b < top {
                let size = header_size(mem, b);
                if word(mem, b) & FREE != 0 {
                    let (from, to) = ((b + 24 + 255) & -256, (b + size - 8) & -256);
                    if from < to && size >= back::LEAST {
                        assert!(mem[from as usize..to as usize].iter().all(|x| *x == 0xDB), "{size} bytes at {b} in round {round}");
                        pages += (to - from) / 256;
                    }
                }
                b += size;
            }
            assert!(pages > 20 || round == 0, "{pages} pages in round {round}");
            assert_eq!(sim.word(back::CLEAN), sim.word(USED_END).max(top) - sim.word(LIVE_BYTES));
        }
        sim.free_all();
    }

    #[test]
    fn long_random_sequence_has_a_bounded_heap() {
        // The heap does not grow with the length of the run: the same distribution twenty times
        // as long needs no more than a little extra.
        let p = program();
        let size = |r: &mut Rng| (if r.below(3) == 0 { r.below(12_000) } else { r.below(400) }) as i64;
        let short = random_run(&p, &mut Rng(77), 2_000, 12, size);
        let long = random_run(&p, &mut Rng(77), 40_000, 12, size);
        // Measured: 115% and 117%.
        assert!(short <= 150 && long <= 150, "{short}% and {long}% of the peak live bytes");
    }

    #[test]
    fn a_hostile_order_fragments_the_heap_within_the_bound() {
        // Rounds of a size that no hole left by the earlier rounds can hold, keeping every
        // second block: the pattern that is worst for an allocator that cannot move blocks.
        // `check` asserts the bound of the module comment after every operation.
        let p = program();
        let mut sim = Sim::new(&p);
        let budget = 16_000;
        for round in 0..8 {
            let size = 32i64 << round;
            let mut fresh = Vec::new();
            while sim.m.live.iter().map(|b| b.len + 8).sum::<i64>() + size <= budget {
                fresh.push(sim.alloc(size - 8));
            }
            fresh.iter().step_by(2).for_each(|a| sim.free_at(*a));
        }
        assert!(sim.m.peak_live <= budget);
        // Measured: about twice the peak live bytes.
        assert!(sim.m.peak_heap <= 3 * sim.m.peak_live, "{} for {}", sim.m.peak_heap, sim.m.peak_live);
        sim.free_all();
    }

    /// Blocks that grow, as strings and vectors do, among others that come and go: every
    /// invariant holds after each step, no block loses a byte (`take`), and the heap stays
    /// within its bound.
    #[test]
    fn blocks_grow_where_they_are_only_at_the_end() {
        let p = program();
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        let mut done = [0; 2];
        for target in [2, 5, 20] {
            let mut sim = Sim::new(&p);
            for _ in 0..1500 {
                let live = sim.m.live.len() as u64;
                match rng.below(8) {
                    0..=3 if live > 0 => {
                        // Mostly the one nearest to the end; to twice its size, to a little
                        // more, or to less.
                        let last = (0..live as usize).max_by_key(|i| sim.m.live[*i].addr).expect("one");
                        let i = if rng.below(3) > 0 { last } else { rng.below(live) as usize };
                        let len = sim.m.live[i].len;
                        let n = match rng.below(4) {
                            0 => len + 1 + rng.below(40) as i64,
                            1 => len - rng.below(9) as i64,
                            _ => 2 * len,
                        };
                        if n < 60_000 {
                            done[usize::from(sim.extend(i, n))] += 1;
                        }
                    }
                    4 if live > 0 => sim.free(rng.below(live) as usize),
                    _ if live >= target => sim.free(rng.below(live) as usize),
                    k => {
                        let n = if k == 5 { rng.below(200) } else { 900 + rng.below(3000) };
                        sim.alloc(n as i64);
                    }
                }
            }
            sim.free_all();
        }
        assert!(done.iter().all(|n| *n > 100), "refused and done: {done:?}");
    }

    /// Where the top goes, and what is used before it rises.
    #[test]
    fn a_block_at_the_end_grows_by_the_difference() {
        let p = program();
        let mut sim = Sim::new(&p);
        let at = |sim: &Sim, a: i64| sim.m.live.iter().position(|b| b.addr == a).expect("a live block");
        let hole = sim.alloc(10_000);
        let small = sim.alloc(40);
        let end = sim.alloc(2_000);
        let top = sim.word(HEAP_TOP);
        sim.free_at(hole);
        assert!(!sim.extend(at(&sim, end), 4_000), "the hole has room for it");
        assert!(sim.extend(at(&sim, end), 20_000));
        assert_eq!(sim.word(HEAP_TOP), top + size_for(20_000) - size_for(2_000));
        // Quick lists are given back before the top rises; here that makes room enough.
        let many: Vec<i64> = (0..50).map(|_| sim.alloc(1_000)).collect();
        let end = sim.alloc(2_000);
        many.iter().for_each(|a| sim.free_at(*a));
        assert!(!sim.extend(at(&sim, end), 45_000), "fifty freed neighbours have room for it");
        assert!(!sim.extend(at(&sim, small), 100), "a small block");
        assert!(!sim.extend(at(&sim, end), 1_500), "shorter");
        assert!(!sim.extend(at(&sim, end), MAX_REQUEST), "too large");
        assert!(sim.extend(at(&sim, end), 60_000), "no hole has room for this");
        sim.free_all();
    }

    #[test]
    fn neighbours_are_merged_in_every_order() {
        // Four blocks between two that stay: freed in each of the 24 orders, they become one
        // free block, which one allocation of the whole size then takes. Large blocks are
        // merged as they are freed, small ones when their quick lists are flushed.
        let p = program();
        for sizes in [[1024, 1100, 3000, 5000], [24, 900, 1000, 100], [24, 1024, 24, 3000]] {
            for order in 0..24usize {
                let mut sim = Sim::new(&p);
                sim.alloc(40);
                let mut mid: Vec<i64> = sizes.iter().map(|n| sim.alloc(*n)).collect();
                sim.alloc(40);
                let total: i64 = sizes.iter().map(|n| size_for(*n)).sum();
                let (start, top) = (mid[0], sim.word(HEAP_TOP));
                let mut code = order;
                for left in (1..=4).rev() {
                    let a = mid.remove(code % left);
                    code /= left;
                    sim.free_at(a);
                }
                if sizes[0] < 1000 {
                    sim.flush();
                }
                assert_eq!(sim.word(start - 8), total + FREE, "order {order} of {sizes:?}");
                assert_eq!(sim.alloc(total - 8), start, "order {order} of {sizes:?}");
                assert_eq!(sim.word(HEAP_TOP), top);
                sim.free_all();
            }
        }
    }

    #[test]
    fn quick_lists_are_given_back_before_the_heap_grows() {
        let p = program();
        // Small blocks side by side, all freed: a large request takes their memory.
        let mut sim = Sim::new(&p);
        let small: Vec<i64> = (0..60).map(|k| sim.alloc(100 + k)).collect();
        sim.alloc(8);
        let top = sim.word(HEAP_TOP);
        small.iter().for_each(|a| sim.free_at(*a));
        assert_eq!(sim.word(FREE_BYTES), 0, "they are in the quick lists");
        sim.alloc(5000);
        assert_eq!(sim.word(HEAP_TOP), top, "a large request flushes the quick lists");
        sim.free_all();
        // A small request does so only when they hold more than `QUICK_LIMIT` bytes.
        for (count, flushed) in [(QUICK_LIMIT / 32, false), (QUICK_LIMIT / 32 + 1, true)] {
            let mut sim = Sim::new(&p);
            let small: Vec<i64> = (0..count).map(|_| sim.alloc(24)).collect();
            sim.alloc(8);
            let top = sim.word(HEAP_TOP);
            small.iter().for_each(|a| sim.free_at(*a));
            sim.alloc(200);
            assert_eq!(sim.word(HEAP_TOP) == top, flushed, "{count} blocks of 32 bytes");
            sim.free_all();
        }
    }

    #[test]
    fn patterns_that_grew_other_allocators_do_not_grow_this_one() {
        let p = program();
        // A block at the top that grows by moving, under pins that come and go: a heap that
        // extended the last block in place grew by its size every round.
        let mut sim = Sim::new(&p);
        let mut heap = 0;
        for round in 0..60 {
            let mut s = sim.alloc(100);
            let pin = sim.alloc(8);
            sim.free_at(s);
            s = sim.alloc(90);
            sim.free_at(pin);
            for n in [200, 400, 800, 1600, 3200, 6400] {
                let next = sim.alloc(n + round % 7);
                sim.free_at(s);
                s = next;
            }
            sim.free_at(s);
            if round == 10 {
                heap = sim.m.peak_heap;
            }
        }
        assert_eq!(sim.m.peak_heap, heap, "the heap grew after ten rounds");
        sim.free_all();
        // Every small size in turn, a few live at a time: each quick list is used, and what
        // they hold does not add up.
        let mut sim = Sim::new(&p);
        for round in 0..4 {
            for k in 0..64 {
                sim.alloc(16 * ((k * 37 + round) % 63) + 1);
                if sim.m.live.len() > 8 {
                    sim.free((k % 5) as usize);
                }
            }
        }
        assert!(sim.m.peak_heap <= sim.m.peak_live + 2 * QUICK_LIMIT + 2048, "{}", sim.m.peak_heap);
        sim.free_all();
    }

    #[test]
    fn freed_memory_is_reused() {
        let p = program();
        let mut sim = Sim::new(&p);
        // A freed block is taken again by a request of its size, small or large.
        for n in [0, 24, 500, 1016, 1017, 70_000] {
            let a = sim.alloc(n);
            sim.alloc(8);
            sim.free_at(a);
            assert_eq!(sim.alloc(n), a, "size {n}");
        }
        // A large one serves many smaller requests; the heap does not grow.
        let i = sim.m.live.iter().position(|b| b.len >= 70_000).unwrap();
        sim.free(i);
        let top = sim.word(HEAP_TOP);
        for k in 0..20 {
            sim.alloc(if k % 2 == 0 { 2000 } else { 40 });
        }
        assert_eq!(sim.word(HEAP_TOP), top);
        sim.free_all();
    }

    #[test]
    fn a_large_request_examines_a_few_blocks_of_its_class() {
        // Nine free blocks of one class that are too small stand before the one that fits:
        // the request is not served by it (only `FIT_TRIES` are examined), but by the top.
        let p = program();
        let mut sim = Sim::new(&p);
        let sizes: Vec<i64> = std::iter::once(8 * 1024 + 900).chain((0..10).map(|k| 8 * 1024 + 16 * k)).collect();
        let addrs: Vec<i64> = sizes
            .iter()
            .map(|n| {
                let a = sim.alloc(*n);
                sim.alloc(8);
                a
            })
            .collect();
        for a in &addrs {
            sim.free_at(*a);
        }
        let top = sim.word(HEAP_TOP);
        // Within the tries: the last one freed fits, and its end is taken.
        let a = sim.alloc(8 * 1024 + 16 * 5);
        assert!(addrs[10] <= a && a < addrs[10] + 8 * 1024, "{a}");
        assert_eq!(sim.word(HEAP_TOP), top);
        // Beyond them: the heap grows by one block.
        sim.alloc(8 * 1024 + 800);
        assert_eq!(sim.word(HEAP_TOP), top + size_for(8 * 1024 + 800));
        sim.free_all();
    }

    #[test]
    fn edge_sizes() {
        let p = program();
        let mut sim = Sim::new(&p);
        for n in [0, 1, 7, 8, 9, 15, 16, 17, 24, 25, 1015, 1016, 1017, 1032, 4096, 1 << 20, (1 << 20) + 1, 0] {
            sim.alloc(n);
        }
        for i in [3, 10, 0, 7, 2] {
            sim.free(i);
            sim.alloc(8);
            sim.alloc(1017);
        }
        sim.free_all();
    }

    #[test]
    fn blocks_of_every_small_size_are_used_again_at_once() {
        let p = program();
        let mut sim = Sim::new(&p);
        for n in (0..1100).step_by(8).flat_map(|n| [n, n + 1]) {
            let a = sim.alloc(n);
            assert_eq!(header_size(sim.it.memory(), a - 8), size_for(n), "size {n}");
            sim.alloc(8);
            sim.free_at(a);
            // The first of its quick list, if it is small enough for one.
            let quick = size_for(n) < SMALL_LIMIT && sim.word(QUICK_BASE + size_for(n) / 2) == a;
            assert_eq!(quick, size_for(n) < SMALL_LIMIT, "size {n}");
            assert_eq!(sim.alloc(n), a, "size {n}");
            if n % 16 == 9 {
                (0..3).for_each(|_| sim.free(0));
            }
        }
        sim.free_all();
    }

    #[test]
    fn classes_of_every_size() {
        // `rt.class_slot` against its definition, around every boundary and beyond the last.
        let mut t = FnTable { gives_back: 256, ..FnTable::default() };
        let main = t.reserve();
        t.define(main, Fb::new(&[]).finish("main", Ty::I64, int(0)));
        let func = t.class_slot();
        let funcs = t.funcs.into_iter().map(|f| f.unwrap()).collect();
        let exports = vec![Export { name: "slot".into(), func }];
        let p = Program { types: vec![], funcs, main, imports: vec![], exports, data: vec![] };
        let mut it = Interpreter::new(&p).unwrap();
        let mut check = |size: i64| {
            let slot = CLASS_BASE + 8 * class_of(size);
            assert_eq!(it.call_export("slot", &[size]).unwrap(), Exit::Return(slot), "size {size}");
            assert!((CLASS_BASE..HEAP_START).contains(&slot));
        };
        (2..80).for_each(|k| check(16 * k));
        for k in 10..46 {
            for j in 8..16 {
                let edge = (j << k) >> 3;
                check(edge);
                check(edge - 16);
                check(edge + 16);
            }
        }
        assert_eq!((class_of(1008), class_of(1024), class_of(1 << 40)), (63, 64, 304));
    }

    #[test]
    fn huge_and_negative_requests_are_out_of_memory() {
        let p = program();
        // A sum of two lengths that wrapped round is far below 0.
        for n in [MAX_REQUEST, MAX_REQUEST + 1, i64::MAX, i64::MIN, i64::MIN + (1 << 41), -1000] {
            let mut it = Interpreter::new(&p).unwrap();
            assert_eq!(it.call_export("alloc", &[n, 0]).unwrap(), Exit::Abort(OOM_STATUS), "request {n}");
        }
    }
}
