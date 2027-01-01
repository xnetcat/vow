//! Optimisation of the control-flow graphs in `mir.rs`, before code generation.
//!
//! Both targets run the same passes; what depends on the instructions a target has is an
//! option ([`Traits`]).
//!
//! Order of work for a program (see [`crate::middle`]): each function is built and
//! simplified, callees first, and calls are inlined into it ([`Inliner`]); then the
//! functions still reachable go through [`finish`], which moves code out of loops and
//! picks machine-level forms.
//!
//! [`simplify`] repeats these to a fixed point:
//! - [`drop_params`]: block parameters that always hold one value (a loop variable that
//!   never changes becomes loop invariant this way);
//! - [`number_values`]: constant folding, identities, common subexpressions among
//!   dominating instructions, comparisons decided by a dominating branch, loads repeated or
//!   following a store of the same address with nothing in between that could write there,
//!   and stores of what is there already;
//! - [`clean_blocks`], [`thread`]: merging of blocks, and jumps past tests whose outcome is
//!   known;
//! - [`merge_args`]: one computation behind a join instead of the same one before it;
//! - [`switches`]: chains of comparisons with small constants become jump tables;
//! - [`convert_branches`]: conditional moves for small branches;
//! - [`remove_dead`].
//!
//! [`finish`]:
//! - `unroll.rs`: loops with few turns, whose number is known, are written out;
//! - [`rotate`]: a loop tested at the top gets a copy of its test in front of it, so that
//!   the loop itself tests at the bottom and its body is known to run once entered;
//! - [`spread_dispatch`]: an interpreter's jump table is copied to the end of each case;
//! - [`hoist`]: values that do not change in a loop move in front of it. Loads move only
//!   from the block every iteration starts with, and only if nothing in the loop writes
//!   memory: elsewhere the address may be valid only under a condition;
//! - [`lower`]: division by constants becomes multiplication and shifts (fewer of them where
//!   `range.rs` finds the dividend not negative, or below some limit), addresses are
//!   split into what changes in the innermost loop and what does not, and
//!   multiplications by some constants become shifts and additions;
//! - `slp.rs`: two numbers in one register, where the target has some for that;
//! - [`legalize`], [`combine`], [`fold_memory`]: operands the instructions have forms for;
//! - [`sink`], [`sink_updates`]: values move to where they are needed, so that paths without
//!   the need skip them and fewer registers are busy;
//! - [`split_frame`]: functions that return early on some path save registers only on the
//!   others.
//!
//! Effects keep their order; nothing that could trap, or loop, is moved or removed; a load
//! is never moved across a write that might overlap it. Two writes or a read and a write
//! are known to be apart only when they have the same base and index and their
//! displacements do not overlap.

use crate::a64low;
use crate::float;
use crate::mir::{
    min_max, verify, Addr, BinOp, Block, Cc, Cfg, Class, Classes, Cond, ConvOp, Edge, Elem, FBinOp, FUnOp, Fun, Inst, Lists, Map, Op, RtFn,
    Term, WideOp, B, NONE, V,
};
use crate::passes::{self, Was};
use crate::range::{dividends, fits, Range, ALL};
use crate::simd::lanewise::{self, Has, Known as Folded};
use crate::unroll;
use std::rc::Rc;
use std::sync::Arc;

/// What the passes have to know about the target.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Traits<'a> {
    /// Each access has a check of its own in front of it, and stays behind it.
    pub(crate) bounds_checks: bool,
    /// There is an instruction for the high half of a product. Without it, a division by a
    /// constant that needs one stays a division.
    pub(crate) mul_high: bool,
    /// Instructions have the operand forms of x86: 32-bit immediates, sums with a scaled
    /// term, operands in memory.
    pub(crate) x86_forms: bool,
    /// They have those of ARM64 (`a64low.rs`).
    pub(crate) arm64_forms: bool,
    /// A jump may lead anywhere. Without it the graph has to stay reducible (every loop is
    /// entered at one block), which copies of a dispatch would break.
    pub(crate) free_jumps: bool,
    /// The function has a frame to set up, and a call in tail position reuses it if its
    /// arguments and results fit this many registers.
    pub(crate) frame: Option<usize>,
    /// Size counts more than speed: no copies of loops.
    pub(crate) small: bool,
    /// Equal functions become one (`same.rs`).
    pub(crate) merge: bool,
    /// Functions of at most this many instructions are inlined at every call.
    pub(crate) inline_small: usize,
    /// Functions of at most this many instructions are inlined at calls that are likely to run
    /// often: inside a loop or a recursive function.
    pub(crate) inline_in_loop: usize,
    /// There are registers for two numbers, and instructions for them (`slp.rs`).
    pub(crate) pairs: bool,
    /// The instructions for vectors that a program writes itself.
    pub(crate) has: Has,
    /// The validator compares what comes out with what goes in (`passes.rs`).
    pub(crate) told: bool,
    /// Which passes are left out for a function that the validator could not follow (`passes.rs`): none, those that copy or replace whole loops
    /// and blocks, or those that move instructions, too.
    pub(crate) fewer: u8,
    /// See [`passes::with_promises`].
    pub(crate) untold: passes::Untold<'a>,
}

impl Traits<'static> {
    pub(crate) const fn x86(bounds_checks: bool, registers: usize) -> Traits<'static> {
        Traits {
            bounds_checks,
            mul_high: true,
            x86_forms: true,
            arm64_forms: false,
            free_jumps: true,
            frame: Some(registers),
            small: false,
            merge: false,
            inline_small: INLINE_SMALL,
            inline_in_loop: 160,
            pairs: false,
            has: Has::Sse2,
            told: false,
            fewer: 0,
            untold: passes::Untold::These(&[]),
        }
    }

    /// The same choices as on x86-64, with 8 registers of each kind for arguments and results.
    pub(crate) const fn arm64(bounds_checks: bool) -> Traits<'static> {
        Traits { x86_forms: false, arm64_forms: true, has: Has::Neon, ..Traits::x86(bounds_checks, 8) }
    }

    /// For the smallest module (`Options::small`). A call is about as long as four instructions.
    pub(crate) const fn wasm_small() -> Traits<'static> {
        Traits { small: true, inline_small: 4, inline_in_loop: 4, ..Traits::wasm() }
    }

    /// The engine checks accesses, picks instructions and lays out frames. Code is downloaded
    /// and compiled before it runs, so less of it is copied: with 160 as above the modules of
    /// `bench/apps` are half as large again and no faster.
    pub(crate) const fn wasm() -> Traits<'static> {
        Traits {
            bounds_checks: false,
            mul_high: false,
            x86_forms: false,
            arm64_forms: false,
            free_jumps: false,
            frame: None,
            small: false,
            merge: true,
            inline_small: INLINE_SMALL,
            inline_in_loop: 60,
            pairs: false,
            has: Has::Wasm,
            told: false,
            fewer: 0,
            untold: passes::Untold::These(&[]),
        }
    }
}

/// What a call to a function may do.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Effects {
    /// Writes to memory (or may; growing the memory does not change what a load yields).
    pub(crate) writes: bool,
    /// Changes the size of the memory.
    pub(crate) grows: bool,
}

pub(crate) const ANY_EFFECT: Effects = Effects { writes: true, grows: true };

/// The effects of `i`, given those of the functions.
pub(crate) fn effects(i: &Inst, funcs: &[Effects]) -> Effects {
    match i {
        Inst::Store { .. } | Inst::StoreAs { .. } | Inst::StoreShared { .. } | Inst::Update { .. } => {
            Effects { writes: true, grows: false }
        }
        Inst::Vector { kernel, .. } => Effects { writes: kernel.writes, grows: false },
        Inst::Call { func, .. } => funcs[*func as usize],
        Inst::Rt { f: RtFn::Grow, .. } => Effects { writes: false, grows: true },
        Inst::Rt { f: RtFn::Fill, .. } => Effects { writes: true, grows: false },
        // The host has the memory too, and may call the program's exports.
        Inst::Rt { f: RtFn::Host(_), .. } => ANY_EFFECT,
        Inst::Rt { f: RtFn::Sys(op), .. } => Effects { writes: op.row().writes(), grows: false },
        // Another thread may have written what this one reads next, or waits for what this one wrote.
        Inst::Rt { f: RtFn::Thread(r), .. } => Effects { writes: r.synchronises(), grows: r.synchronises() },
        _ => Effects { writes: false, grows: false },
    }
}

/// The effects of calling a function with body `f`.
pub(crate) fn summarize(f: &Fun, funcs: &[Effects]) -> Effects {
    let mut all = Effects { writes: false, grows: false };
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        let e = effects(i, funcs);
        all.writes |= e.writes;
        all.grows |= e.grows;
    }
    all
}

/// Instructions [`check`] looks at for one program.
const MAX_CHECKED: usize = 400_000;

thread_local! {
    static UNCHECKED: std::cell::Cell<usize> = const { std::cell::Cell::new(MAX_CHECKED) };
}

/// Builds with debug assertions verify the graph after every pass, for the first
/// [`MAX_CHECKED`] instructions of a program: enough for every test program, and large
/// programs still compile in reasonable time.
pub(crate) fn check(f: &Fun, what: &str) {
    #[cfg(test)]
    tests::watch(f, what);
    if cfg!(debug_assertions) {
        let left = UNCHECKED.get().checked_sub(f.size());
        if let Some(left) = left {
            UNCHECKED.set(left);
            verify(f, what);
        }
    }
}

/// To be called at the start of each program.
pub(crate) fn start_checks() {
    UNCHECKED.set(MAX_CHECKED);
}

/// The edge a `Switch` with `n` edges takes for `v`.
fn switch_edge(v: i64, n: usize) -> usize {
    (v as u64).min(n as u64 - 1) as usize
}

fn edge_at(t: &Term, i: usize) -> &Edge {
    match (t, i) {
        (Term::Jmp(e), 0) => e,
        (Term::Br { t, .. }, 0) => t,
        (Term::Br { f, .. }, 1) => f,
        (Term::Switch { edges, .. }, i) => &edges[i],
        _ => unreachable!("edge number out of range"),
    }
}

fn edge_mut(t: &mut Term, i: usize) -> &mut Edge {
    t.edges_mut().nth(i).expect("edge number in range")
}

/// The instruction that defines each vreg, where a pass wants to know.
struct Defs {
    at: Vec<u32>,
    insts: Vec<Inst>,
}

impl Defs {
    fn new(nv: V) -> Defs {
        Defs { at: vec![NONE; nv as usize], insts: Vec::with_capacity(nv as usize) }
    }

    fn fresh(&mut self) -> V {
        self.at.push(NONE);
        self.at.len() as V - 1
    }

    fn get(&self, v: V) -> Option<&Inst> {
        self.insts.get(self.at[v as usize] as usize)
    }

    fn set(&mut self, v: V, i: &Inst) {
        self.at[v as usize] = self.insts.len() as u32;
        self.insts.push(i.clone());
    }
}

/// Replacements of vregs by operands, followed transitively.
pub(crate) struct Rep(Vec<Op>);

impl Rep {
    pub(crate) fn new(n: V) -> Rep {
        Rep((0..n).map(Op::V).collect())
    }

    fn get(&mut self, op: Op) -> Op {
        let Op::V(v) = op else { return op };
        let mut root = self.0[v as usize];
        while let Op::V(w) = root {
            let next = self.0[w as usize];
            if next == root {
                break;
            }
            root = next;
        }
        // Path compression.
        let mut at = v;
        while let Op::V(w) = self.0[at as usize] {
            if w == at || self.0[at as usize] == root {
                break;
            }
            self.0[at as usize] = root;
            at = w;
        }
        root
    }

    pub(crate) fn set(&mut self, v: V, op: Op) {
        self.0[v as usize] = op;
    }

    pub(crate) fn apply(&mut self, f: &mut Fun) {
        for b in &mut f.blocks {
            for i in &mut b.insts {
                i.ops_mut(|o| *o = self.get(*o));
            }
            b.term.ops_mut(|o| *o = self.get(*o));
        }
    }
}

/// Empties the blocks control never reaches, so that passes may ignore them.
fn clear_unreachable(f: &mut Fun, cfg: &Cfg) {
    for (b, block) in f.blocks.iter_mut().enumerate() {
        if !cfg.reachable(b as B) && !(block.insts.is_empty() && matches!(block.term, Term::Exit(Op::I(0)))) {
            *block = Block { params: vec![], insts: vec![], term: Term::Exit(Op::I(0)), rare: false, was: Was::Nothing };
        }
    }
}

/// Drops unreachable blocks and renumbers the rest in reverse postorder.
pub(crate) fn compact(f: &mut Fun) {
    let cfg = Cfg::new(f);
    let mut old: Vec<Option<Block>> = std::mem::take(&mut f.blocks).into_iter().map(Some).collect();
    f.blocks = cfg.rpo.iter().map(|b| old[*b as usize].take().expect("each block is listed once")).collect();
    for b in &mut f.blocks {
        for e in b.term.edges_mut() {
            e.to = cfg.index[e.to as usize];
        }
    }
}

/// Numbers the values that are left from 0 on, in the order they had. Every pass leaves the
/// numbers of what it removed unused, and [`splice`] adds as many numbers as the callee has:
/// without this they double at every level of small functions that call each other twice.
pub(crate) fn renumber(f: &mut Fun) {
    let mut used = vec![false; f.nv as usize];
    let mut mark = |v: V| used[v as usize] = true;
    f.params.iter().for_each(|p| mark(*p));
    for b in &f.blocks {
        b.params.iter().for_each(|p| mark(*p));
        for i in &b.insts {
            i.defs(&mut mark);
            i.uses(&mut mark);
        }
        b.term.uses(&mut mark);
    }
    let mut new = vec![V::MAX; f.nv as usize];
    let mut classes = Classes::default();
    let mut nv = 0;
    for v in (0..f.nv).filter(|v| used[*v as usize]) {
        new[v as usize] = nv;
        classes.set(nv, f.class(v));
        nv += 1;
    }
    let to = |v: &mut V| *v = new[*v as usize];
    let op = |o: &mut Op| {
        if let Op::V(v) = o {
            to(v);
        }
    };
    f.params.iter_mut().for_each(to);
    for b in &mut f.blocks {
        b.params.iter_mut().for_each(to);
        for i in &mut b.insts {
            i.ops_mut(op);
            i.defs_mut(to);
        }
        b.term.ops_mut(op);
    }
    f.nv = nv;
    f.classes = classes;
    check(f, "renumber");
}

// ---------------------------------------------------------------------------------------
// Simplification

const ROUNDS: usize = 5;

pub(crate) fn simplify(f: &mut Fun, funcs: &[Effects]) {
    simplify_as(f, funcs, false, ROUNDS)
}

/// The most of what [`simplify`] does, before inlining changes the function anyway.
pub(crate) fn tidy(f: &mut Fun, funcs: &[Effects]) {
    simplify_as(f, funcs, false, 1)
}

/// `late`: without changing how sums are written. Copies of code at the end of a loop use
/// the loop variables' next values, which should not be rewritten to the current ones.
fn simplify_as(f: &mut Fun, funcs: &[Effects], late: bool, rounds: usize) {
    for _ in 0..rounds {
        let mut changed = drop_params(f);
        check(f, "drop_params");
        changed |= number_values(f, funcs, late);
        check(f, "number_values");
        changed |= clean_blocks(f);
        check(f, "clean_blocks");
        changed |= thread(f);
        check(f, "thread");
        changed |= merge_args(f);
        check(f, "merge_args");
        switches(f);
        check(f, "switches");
        changed |= ranges(f);
        check(f, "ranges");
        changed |= convert_branches(f);
        check(f, "convert_branches");
        remove_dead(f);
        check(f, "remove_dead");
        if !changed {
            break;
        }
    }
    compact(f);
}

/// Replaces block parameters whose incoming values are all one value (or the parameter
/// itself) by that value.
fn drop_params(f: &mut Fun) -> bool {
    let cfg = Cfg::new(f);
    clear_unreachable(f, &cfg);
    let mut rep = Rep::new(f.nv);
    // (predecessor, edge number) of every edge into a block.
    let incoming = incoming(f, &cfg.rpo);
    let mut dropped = vec![false; f.nv as usize];
    let mut any = false;
    loop {
        let mut changed = false;
        for &b in &cfg.rpo {
            for k in 0..f.blocks[b as usize].params.len() {
                let p = f.blocks[b as usize].params[k];
                if dropped[p as usize] {
                    continue;
                }
                let mut one = None;
                let mut same = true;
                for &(q, i) in &incoming[b as usize] {
                    let a = rep.get(edge_at(&f.blocks[q as usize].term, i).args[k]);
                    if a == Op::V(p) || one == Some(a) {
                        continue;
                    }
                    if one.is_some() {
                        same = false;
                        break;
                    }
                    one = Some(a);
                }
                if let (true, Some(a)) = (same, one) {
                    rep.set(p, a);
                    dropped[p as usize] = true;
                    changed = true;
                }
            }
        }
        any |= changed;
        if !changed {
            break;
        }
    }
    if any {
        remove_params(f, &dropped);
        rep.apply(f);
    }
    any
}

/// For each block, the edges into it from `blocks`: the block and the number of the edge.
fn incoming(f: &Fun, blocks: &[B]) -> Lists<(B, usize)> {
    Lists::group(f.blocks.len(), || {
        blocks.iter().flat_map(|&b| f.blocks[b as usize].term.edges().enumerate().map(move |(i, e)| (e.to, (b, i))))
    })
}

/// Removes the marked parameters and the arguments passed for them.
fn remove_params(f: &mut Fun, dropped: &[bool]) {
    let params: Vec<Vec<V>> = f.blocks.iter_mut().map(|b| std::mem::take(&mut b.params)).collect();
    for b in &mut f.blocks {
        for e in b.term.edges_mut() {
            let mut p = params[e.to as usize].iter();
            e.args.retain(|_| !p.next().is_some_and(|p| dropped[*p as usize]));
        }
    }
    for (b, mut p) in f.blocks.iter_mut().zip(params) {
        p.retain(|p| !dropped[*p as usize]);
        b.params = p;
    }
}

/// `c` in the one form used as a key: constants on the right and `<`, `>=` against them,
/// `<`, `<=` between vregs. `None` if the constant cannot be adjusted.
fn canonical(mut c: Cond) -> Cond {
    if c.cc.float() {
        return canonical_float(c);
    }
    if matches!(c.a, Op::I(_)) {
        std::mem::swap(&mut c.a, &mut c.b);
        c.cc = c.cc.swap();
    }
    if c.test {
        if let (Op::V(x), Op::V(y)) = (c.a, c.b) {
            if x > y {
                std::mem::swap(&mut c.a, &mut c.b);
            }
        }
        return c;
    }
    match (c.cc, c.b) {
        (Cc::Le, Op::I(k)) if k < i64::MAX => Cond::cmp(Cc::L, c.a, Op::I(if slip!(Next) { k } else { k + 1 })),
        (Cc::G, Op::I(k)) if k < i64::MAX => Cond::cmp(Cc::Ge, c.a, Op::I(k + 1)),
        (Cc::G | Cc::Ge, Op::V(_)) => Cond::cmp(c.cc.swap(), c.b, c.a),
        (Cc::E | Cc::Ne, Op::V(y)) => match c.a {
            Op::V(x) if x > y => Cond::cmp(c.cc, c.b, c.a),
            _ => c,
        },
        _ => c,
    }
}

/// The same for a comparison of floats.
fn canonical_float(mut c: Cond) -> Cond {
    if c.a == c.b {
        // Only a NaN is not equal to itself.
        c.cc = match c.cc {
            Cc::FLe => Cc::FEq,
            Cc::FNle => Cc::FNe,
            cc => cc,
        };
    }
    if matches!(c.cc, Cc::FEq | Cc::FNe) && swap_floats(c.a, c.b) {
        std::mem::swap(&mut c.a, &mut c.b);
    }
    c
}

/// Whether the operands of a symmetric operation on floats are to be exchanged: constants go
/// to the right, vregs are in order.
fn swap_floats(a: Op, b: Op) -> bool {
    match (a, b) {
        (Op::V(x), Op::V(y)) => x > y,
        (a, b) => matches!(a, Op::F(_)) && matches!(b, Op::V(_)),
    }
}

/// A load that is still valid at some point.
#[derive(Clone, Copy)]
struct Known {
    addr: Addr,
    elem: Elem,
    val: Op,
}

/// Whether accesses at `a` and `b` cannot overlap.
pub(crate) fn apart(a: &Addr, a_elem: Elem, b: &Addr, b_elem: Elem) -> bool {
    a.base == b.base && a.index == b.index && a.shift == b.shift && {
        let d = b.disp.wrapping_sub(a.disp);
        // Far enough apart in both directions, modulo 2^64.
        d >= a_elem.bytes() || d <= -b_elem.bytes() && d != i64::MIN || slip!(Apart)
    }
}

const MAX_KNOWN: usize = 48;

struct Numberer<'a> {
    rep: Rep,
    /// The defining instruction of each vreg seen so far, if it is pure or a load.
    def: Defs,
    /// The entry of `values` for the hash of a key. Two keys with one hash (which only
    /// depends on the program) cost a repetition that is not noticed, nothing else.
    table: Map<u64, u32>,
    /// The keys that hold in the blocks being visited, outermost first, with their hashes,
    /// values, and what `table` had before.
    values: Vec<(Inst, u64, Op, Option<u32>)>,
    funcs: &'a [Effects],
    /// The memory state: a number that changes at every write, and one for its size.
    writes: u32,
    sizes: u32,
    next: u32,
    known: Rc<Vec<Known>>,
    size: Option<Op>,
    changed: bool,
    /// The simplified block so far.
    out: Vec<Inst>,
    /// Addresses have their final form: sums stay as they are.
    late: bool,
    classes: Classes,
}

/// Key instructions have this as their result.
const KEY: V = NONE;

fn key(i: &Inst) -> Inst {
    let mut k = i.clone();
    k.defs_mut(|d| *d = KEY);
    if let Inst::Fits { text, .. } = &mut k {
        *text = 0;
    }
    if let Inst::Bin { op, a, b, .. } | Inst::Fits { op, a, b, .. } = &mut k {
        if op.commutes() {
            if let (Op::V(x), Op::V(y)) = (*a, *b) {
                if x > y {
                    std::mem::swap(a, b);
                }
            }
        }
    }
    if let Inst::Set { cond, .. } = &mut k {
        *cond = canonical(*cond);
    }
    if let Inst::Lanes { op, args: [Op::V(x), Op::V(y), _], .. } = &mut k {
        if op.commutes() && x > y {
            std::mem::swap(x, y);
        }
    }
    if let Inst::FBin { op, a, b, .. } = &mut k {
        if op.commutes() && swap_floats(*a, *b) {
            std::mem::swap(a, b);
        }
    }
    k
}

/// Whether the operands alone say that the result of [`Inst::Fits`] fits.
fn surely_fits(op: BinOp, a: Op, b: Op) -> bool {
    match (op, a, b) {
        (_, Op::I(x), Op::I(y)) => fits(op, Range { lo: x, hi: x }, Range { lo: y, hi: y }),
        (BinOp::Add, _, Op::I(0)) | (BinOp::Add, Op::I(0), _) | (BinOp::Sub, _, Op::I(0)) => true,
        (BinOp::Mul, _, Op::I(0 | 1)) | (BinOp::Mul, Op::I(0 | 1), _) => true,
        (BinOp::Sub, a, b) => a == b,
        _ => false,
    }
}

/// The outcome of simplifying one instruction.
enum Simple {
    /// The result is this operand.
    Is(Op),
    Inst(Inst),
}

impl Numberer<'_> {
    fn def(&self, op: Op) -> Option<&Inst> {
        match op {
            Op::V(v) => self.def.get(v),
            Op::I(_) | Op::F(_) => None,
        }
    }

    fn insert(&mut self, k: Inst, v: Op) {
        let hash = std::hash::BuildHasher::hash_one(self.table.hasher(), &k);
        let old = self.table.insert(hash, self.values.len() as u32);
        self.values.push((k, hash, v, old));
    }

    fn find(&self, k: &Inst) -> Option<Op> {
        let hash = std::hash::BuildHasher::hash_one(self.table.hasher(), k);
        let (known, _, v, _) = &self.values[*self.table.get(&hash)? as usize];
        (known == k).then_some(*v)
    }

    /// Whether `c` holds, if a constant or a dominating branch tells.
    fn decided(&self, c: Cond) -> Option<bool> {
        if let Some(b) = c.known() {
            return Some(b);
        }
        if c.cc.float() {
            if c.a == c.b && matches!(c.cc, Cc::FLt | Cc::FNlt) {
                return Some(c.cc == Cc::FNlt);
            }
            if c.a == c.b && self.number(c.a, 4) {
                return Some(matches!(c.cc, Cc::FEq | Cc::FLe));
            }
        } else if c.a == c.b && !c.test {
            return Some(c.cc.eval(0, 0));
        }
        match self.find(&Inst::Set { dst: KEY, cond: canonical(c) }) {
            Some(Op::I(k)) => Some((k != 0) != slip!(Decided)),
            _ => None,
        }
    }

    /// Records what the outcome of `c` says about later comparisons.
    fn assume(&mut self, c: Cond, holds: bool) {
        let c = if holds { c } else { c.negate() };
        let fact = |s: &mut Self, c: Cond, v: bool| {
            let k = Inst::Set { dst: KEY, cond: canonical(c) };
            s.insert(k, Op::I(i64::from(v)));
        };
        fact(self, c, true);
        fact(self, c.negate(), false);
        if c.test {
            return;
        }
        // What `ranges` has made of `lo <= x && x < hi`.
        if let (Cc::UL, Op::I(width)) = (c.cc, c.b) {
            if let Some(&Inst::Bin { op: BinOp::Add, a: x, b: Op::I(k), .. }) = self.def(c.a) {
                if let (Some(lo), Some(hi)) = (k.checked_neg(), width.checked_sub(k)) {
                    for (cc, bound) in [(Cc::Ge, lo), (Cc::L, hi)] {
                        fact(self, Cond::cmp(cc, x, Op::I(bound)), true);
                        fact(self, Cond::cmp(cc.negate(), x, Op::I(bound)), false);
                    }
                }
            }
            return;
        }
        // The other orders of the same two operands that follow.
        let (a, b) = (c.a, c.b);
        let implied: &[(Cc, bool)] = match c.cc {
            Cc::L => &[(Cc::Le, true), (Cc::E, false)],
            Cc::G => &[(Cc::Ge, true), (Cc::E, false)],
            Cc::E => &[(Cc::Le, true), (Cc::Ge, true)],
            _ => &[],
        };
        for &(cc, v) in implied {
            fact(self, Cond::cmp(cc, a, b), v);
            fact(self, Cond::cmp(cc.negate(), a, b), !v);
        }
        // Floats that compare are not NaNs. Equal ones are not the same: 0.0 and -0.0.
        let implied = match c.cc {
            Cc::FLt => vec![(Cc::FLe, a, b, true), (Cc::FEq, a, b, false), (Cc::FLt, b, a, false), (Cc::FLe, b, a, false)],
            Cc::FEq => vec![(Cc::FLe, a, b, true), (Cc::FLe, b, a, true), (Cc::FLt, a, b, false), (Cc::FLt, b, a, false)],
            Cc::FLe => vec![(Cc::FLt, b, a, false)],
            _ => return,
        };
        for (cc, a, b, v) in implied.into_iter().chain([(Cc::FEq, a, a, true), (Cc::FEq, b, b, true)]) {
            fact(self, Cond::cmp(cc, a, b), v);
            fact(self, Cond::cmp(cc.negate(), a, b), !v);
        }
    }

    /// Whether the float `op` is known not to be a NaN, from how it was computed.
    fn number(&self, op: Op, fuel: u32) -> bool {
        match op {
            Op::F(x) => x != float::NAN,
            _ => match self.def(op) {
                Some(Inst::Conv { op: ConvOp::FromInt, .. }) => true,
                Some(Inst::FConst { bits, .. }) => *bits != float::NAN,
                Some(Inst::FUn {
                    op: FUnOp::Abs | FUnOp::Neg | FUnOp::Floor | FUnOp::Ceil | FUnOp::Trunc | FUnOp::Nearest | FUnOp::Narrow,
                    a,
                    ..
                }) => fuel > 0 && self.number(*a, fuel - 1),
                _ => false,
            },
        }
    }

    /// An upper bound of `op` as an unsigned number.
    fn bound(&self, op: Op) -> u64 {
        match op {
            Op::I(k) => k as u64,
            Op::F(_) => u64::MAX,
            Op::V(_) => match self.def(op) {
                Some(Inst::Load { wide: false, .. }) => 255,
                Some(Inst::LoadAs { elem, .. }) if elem.range().0 == 0 => elem.range().1 as u64,
                Some(Inst::Set { .. }) => 1,
                Some(Inst::Bin { op: BinOp::And, a, b, .. }) => match (*a, *b) {
                    (_, Op::I(k)) | (Op::I(k), _) => k as u64,
                    _ => u64::MAX,
                },
                Some(Inst::Bin { op: BinOp::ShrU, b: Op::I(k), .. }) => u64::MAX >> (k & 63),
                _ => u64::MAX,
            },
        }
    }

    /// A value with the same low `bits` bits as `op`, before it was masked or its sign repeated.
    fn low_bits(&self, mut op: Op, bits: i64) -> Op {
        while let Some(&Inst::Bin { op: outer, a, b: Op::I(k), .. }) = self.def(op) {
            let mask = (1i64 << bits) - 1;
            op = match (outer, self.def(a)) {
                (BinOp::And, _) if k & mask == mask => a,
                (BinOp::ShrS | BinOp::ShrU, Some(&Inst::Bin { op: BinOp::Shl, a: x, b: Op::I(j), .. }))
                    if j == k && (0..=64 - bits).contains(&k) =>
                {
                    x
                }
                _ => break,
            };
        }
        op
    }

    /// Whether `op` is 0 or 1.
    fn truth(&self, op: Op, fuel: u32) -> bool {
        match (self.def(op), op) {
            (_, Op::I(k)) => k & 1 == k,
            (Some(Inst::Bin { op: BinOp::And | BinOp::Or | BinOp::Xor, a, b, .. }), _) if fuel > 0 => {
                self.truth(*a, fuel - 1) && self.truth(*b, fuel - 1)
            }
            _ => self.bound(op) <= 1,
        }
    }

    /// The outcome of `c` where `x` is `k`, if that decides it.
    fn decided_at(&self, c: Cond, x: Op, k: i64, fuel: u32) -> Option<bool> {
        let (a, b) = (self.value_at(c.a, x, k, fuel)?, self.value_at(c.b, x, k, fuel)?);
        Cond { a: Op::I(a), b: Op::I(b), ..c }.known()
    }

    fn value_at(&self, op: Op, x: Op, k: i64, fuel: u32) -> Option<i64> {
        match op {
            _ if op == x => Some(k),
            Op::I(j) => Some(j),
            _ if fuel == 0 => None,
            _ => match self.def(op)? {
                Inst::Bin { op, a, b, .. } => Some(op.eval(self.value_at(*a, x, k, fuel - 1)?, self.value_at(*b, x, k, fuel - 1)?)),
                Inst::Set { cond, .. } => self.decided_at(*cond, x, k, fuel - 1).map(i64::from),
                _ => None,
            },
        }
    }

    /// A choice between two values one of which is a choice itself, made simpler.
    fn nested_select(&mut self, dst: V, c: Cond, t: Op, f: Op) -> Option<Inst> {
        // As `v != 0`, if the condition only tests a value.
        let tested = |c: Cond, t: Op, f: Op| match c {
            Cond { test: false, cc: Cc::Ne, a, b: Op::I(0) } => Some((a, t, f)),
            Cond { test: false, cc: Cc::E, a, b: Op::I(0) } => Some((a, f, t)),
            _ => None,
        };
        for (inner, other, on) in [(t, f, true), (f, t, false)] {
            let Some(&Inst::Select { cond, t: x, f: y, .. }) = self.def(inner) else { continue };
            // `x == k` alone decides if `c` then leads to it.
            let (hit, miss) = if cond.cc == Cc::E { (x, y) } else { (y, x) };
            if let (Cc::E | Cc::Ne, Op::I(k), false) = (cond.cc, cond.b, cond.test) {
                if miss == other && hit != other && self.decided_at(c, cond.a, k, 4) == Some(on) {
                    return Some(Inst::Select { dst, cond, t: x, f: y });
                }
            }
            if let (Some((a, t, f)), Some((b, x, y))) = (tested(c, t, f), tested(cond, x, y)) {
                // `a ? t : (b ? t : y)`, `a ? (b ? x : f) : f`
                if f == inner && x == t {
                    let either = self.value(BinOp::Or, a, b);
                    return Some(Inst::Select { dst, cond: Cond::cmp(Cc::Ne, either, Op::I(0)), t, f: y });
                }
                if t == inner && y == f && self.truth(a, 3) && self.truth(b, 3) {
                    return Some(Inst::Select { dst, cond: Cond { test: true, cc: Cc::Ne, a, b }, t: x, f });
                }
            }
        }
        None
    }

    fn cond(&self, mut c: Cond) -> Cond {
        for _ in 0..8 {
            if matches!(c.a, Op::I(_)) && !matches!(c.b, Op::I(_)) {
                std::mem::swap(&mut c.a, &mut c.b);
                c.cc = c.cc.swap();
            }
            let Op::I(k) = c.b else { return c };
            let zero_test = matches!(c.cc, Cc::E | Cc::Ne) && k == 0 && !c.test;
            c = match self.def(c.a) {
                // `(x cc y) != 0`
                Some(Inst::Set { cond, .. }) if zero_test => {
                    if c.cc == Cc::Ne {
                        *cond
                    } else {
                        cond.negate()
                    }
                }
                Some(Inst::Bin { op: BinOp::And, a, b, .. }) if zero_test => Cond { test: true, cc: c.cc, a: *a, b: *b },
                // A truth value turned round.
                Some(Inst::Bin { op: BinOp::Xor, a, b: Op::I(1), .. }) if zero_test && self.truth(*a, 3) => {
                    Cond::cmp(c.cc.negate(), *a, Op::I(0))
                }
                // `x % 2^k == 0` is a test of the low bits, for negative `x` too.
                Some(Inst::Div { rem: true, a, b: Op::I(d), .. }) if zero_test && d.unsigned_abs().is_power_of_two() => {
                    return Cond { test: true, cc: c.cc, a: *a, b: Op::I((d.unsigned_abs() - 1) as i64) };
                }
                Some(Inst::Bin { op: BinOp::Add, a, b: Op::I(j), .. }) if matches!(c.cc, Cc::E | Cc::Ne) && !c.test => {
                    Cond::cmp(c.cc, *a, Op::I(k.wrapping_sub(*j)))
                }
                Some(Inst::Bin { op: BinOp::Sub, a, b, .. }) if zero_test => return Cond::cmp(c.cc, *a, *b),
                _ => return c,
            };
        }
        c
    }

    /// Whether the last instruction tests that `op` of `a` and `b` fits. Such a sum stays as it is: the
    /// machines compute it with the test ([`join_checks`]), and in another form it would be there twice.
    fn tested(&self, op: BinOp, a: Op, b: Op) -> bool {
        match self.out.last() {
            Some(Inst::Fits { op: o, a: x, b: y, .. }) => *o == op && ((*x, *y) == (a, b) || op.commutes() && (*y, *x) == (a, b)),
            _ => false,
        }
    }

    fn bin(&mut self, op: BinOp, dst: V, mut a: Op, mut b: Op) -> Simple {
        use BinOp::*;
        if let (Op::I(x), Op::I(y)) = (a, b) {
            return Simple::Is(Op::I(op.eval(x, y)));
        }
        if op.commutes() && matches!(a, Op::I(_)) {
            std::mem::swap(&mut a, &mut b);
        }
        let mk = |op, a, b| Simple::Inst(Inst::Bin { op, dst, a, b });
        if let Op::I(k) = b {
            match (op, k) {
                (Add | Sub | Or | Xor, 0) | (Mul, 1) | (And, -1) => return Simple::Is(a),
                (Mul | And, 0) => return Simple::Is(Op::I(0)),
                (Or, -1) => return Simple::Is(Op::I(-1)),
                (Shl | ShrU | ShrS, k) if k & 63 == 0 => return Simple::Is(a),
                (Sub, k) => return self.bin(Add, dst, a, Op::I(k.wrapping_neg())),
                _ if self.tested(op, a, b) => return mk(op, a, b),
                (Mul, k) if (k as u64).is_power_of_two() && !self.tested(op, a, b) => {
                    return self.bin(Shl, dst, a, Op::I(i64::from(k.trailing_zeros())))
                }
                (And, k) if k >= 0 && (k as u64).wrapping_add(1).is_power_of_two() && self.bound(a) <= k as u64 => return Simple::Is(a),
                (Shl | ShrU | ShrS, k) if !(0..64).contains(&k) => return self.bin(op, dst, a, Op::I(k & 63)),
                _ => {}
            }
            // (x op c1) op c2
            if let Some(&Inst::Bin { op: inner, a: x, b: Op::I(j), .. }) = self.def(a) {
                let x = &x;
                match (op, inner) {
                    (Add, Add) => return self.bin(Add, dst, *x, Op::I(j.wrapping_add(k))),
                    (Mul, Mul) => return self.bin(Mul, dst, *x, Op::I(j.wrapping_mul(k))),
                    (And, And) => return self.bin(And, dst, *x, Op::I(j & k)),
                    (Shl, Shl) | (ShrU, ShrU) if j + k < 64 => return self.bin(op, dst, *x, Op::I(j + k)),
                    (Mul, Shl) => return self.bin(Mul, dst, *x, Op::I(k.wrapping_shl(j as u32))),
                    (Shl, Mul) => return self.bin(Mul, dst, *x, Op::I(j.wrapping_shl(k as u32))),
                    // (x + j) * k = x * k + j * k
                    (Shl | Mul, Add) if !self.late => {
                        let scaled = self.value(op, *x, Op::I(k));
                        return self.bin(Add, dst, scaled, Op::I(op.eval(j, k)));
                    }
                    _ => {}
                }
            }
            return mk(op, a, b);
        }
        if a == b {
            match op {
                Sub | Xor => return Simple::Is(Op::I(0)),
                And | Or => return Simple::Is(a),
                Add => return self.bin(Shl, dst, a, Op::I(1)),
                _ => {}
            }
        }
        if self.tested(op, a, b) {
            return mk(op, a, b);
        }
        // Constants outward, so that sums that differ only in them share the rest:
        // (x + c) + y, x + (y + c), (x + c) - y, x - (y + c)
        if matches!(op, Add | Sub) && !self.late {
            if let Some(&Inst::Bin { op: Add, a: x, b: Op::I(c), .. }) = self.def(a) {
                let sum = self.value(op, x, b);
                return self.bin(Add, dst, sum, Op::I(c));
            }
            if let Some(&Inst::Bin { op: Add, a: y, b: Op::I(c), .. }) = self.def(b) {
                let sum = self.value(op, a, y);
                return self.bin(Add, dst, sum, Op::I(if op == Add { c } else { c.wrapping_neg() }));
            }
        }
        match op {
            Shl | ShrU | ShrS if a == Op::I(0) => return Simple::Is(a),
            // x + (0 - y), x - (0 - y)
            Add | Sub => {
                if let Some(&Inst::Bin { op: Sub, a: Op::I(0), b: y, .. }) = self.def(b) {
                    return self.bin(if op == Add { Sub } else { Add }, dst, a, y);
                }
                if let (Add, Some(&Inst::Bin { op: Sub, a: Op::I(0), b: y, .. })) = (op, self.def(a)) {
                    return self.bin(Sub, dst, b, y);
                }
                // (x - y) + y, (x + y) - y, x - (x + c)
                match (op, self.def(a)) {
                    (Add, Some(Inst::Bin { op: Sub, a: x, b: y, .. })) if *y == b => return Simple::Is(*x),
                    (Sub, Some(Inst::Bin { op: Add, a: x, b: y, .. })) if *y == b => return Simple::Is(*x),
                    (Sub, Some(Inst::Bin { op: Add, a: x, b: y, .. })) if *x == b => return Simple::Is(*y),
                    _ => {}
                }
                if let (Sub, Some(Inst::Bin { op: Add, a: x, b: Op::I(k), .. })) = (op, self.def(b)) {
                    if *x == a {
                        return Simple::Is(Op::I(k.wrapping_neg()));
                    }
                }
            }
            _ => {}
        }
        mk(op, a, b)
    }

    /// Only what gives the same result for every operand, zeros and NaNs included: `x + 0.0`
    /// is not `x` (for `-0.0`), and nothing is regrouped.
    fn float_bin(&self, op: FBinOp, dst: V, mut a: Op, mut b: Op) -> Simple {
        use FBinOp::*;
        if let (Op::F(x), Op::F(y)) = (a, b) {
            return Simple::Is(Op::F(op.eval(x, y)));
        }
        if op.commutes() && matches!(a, Op::F(_)) {
            std::mem::swap(&mut a, &mut b);
        }
        let mk = |op, a, b| Simple::Inst(Inst::FBin { op, dst, a, b });
        let neg = |a| Simple::Inst(Inst::FUn { op: FUnOp::Neg, dst, a });
        let bits = f64::to_bits;
        if let Op::F(k) = b {
            let x = f64::from_bits(k);
            match op {
                Mul | Div if x == 1.0 => return Simple::Is(a),
                Mul | Div if x == -1.0 => return neg(a),
                Mul if x == 2.0 => return mk(Add, a, a),
                Add if k == bits(-0.0) => return Simple::Is(a),
                Sub if k == bits(0.0) => return Simple::Is(a),
                // A power of two whose reciprocal is one, too.
                Div if k << 12 == 0 && x.is_normal() && (1.0 / x).is_normal() => return mk(Mul, a, Op::F(bits(1.0 / x))),
                _ => {}
            }
        }
        if (op, a) == (Sub, Op::F(bits(-0.0))) {
            return neg(b);
        }
        // With a constant that is neither a zero nor a NaN one comparison decides.
        if let (Min | Max, Op::F(k)) = (op, b) {
            if k != float::NAN && k << 1 != 0 {
                let cond = if op == Min { Cond::cmp(Cc::FLt, b, a) } else { Cond::cmp(Cc::FLt, a, b) };
                return Simple::Inst(Inst::Select { dst, cond, t: b, f: a });
            }
        }
        let negated = |o: Op| match self.def(o) {
            Some(Inst::FUn { op: FUnOp::Neg, a, .. }) => Some(*a),
            _ => None,
        };
        match (op, negated(a), negated(b)) {
            (Mul | Div, Some(x), Some(y)) => mk(op, x, y),
            (Add, _, Some(y)) => mk(Sub, a, y),
            (Sub, _, Some(y)) => mk(Add, a, y),
            (Add, Some(x), _) if matches!(b, Op::V(_)) => mk(Sub, b, x),
            (Min | Max, ..) if a == b => Simple::Is(a),
            _ => mk(op, a, b),
        }
    }

    fn float_un(&self, op: FUnOp, dst: V, a: Op) -> Simple {
        use FUnOp::*;
        if let Op::F(x) = a {
            return Simple::Is(Op::F(op.eval(x)));
        }
        let rounds = |op: FUnOp| matches!(op, Floor | Ceil | Trunc | Nearest);
        match (op, self.def(a)) {
            (Neg, Some(Inst::FUn { op: Neg, a: x, .. })) => Simple::Is(*x),
            (Abs, Some(Inst::FUn { op: Abs, .. })) => Simple::Is(a),
            (Abs, Some(Inst::FUn { op: Neg, a: x, .. })) => Simple::Inst(Inst::FUn { op, dst, a: *x }),
            (_, Some(Inst::FUn { op: inner, .. })) if rounds(op) && rounds(*inner) => Simple::Is(a),
            (_, Some(Inst::Conv { op: ConvOp::FromInt, .. })) if rounds(op) => Simple::Is(a),
            (Narrow, Some(Inst::FUn { op: Narrow, .. } | Inst::LoadAs { elem: Elem::F32, .. })) => Simple::Is(a),
            _ => Simple::Inst(Inst::FUn { op, dst, a }),
        }
    }

    fn convert(&self, op: ConvOp, dst: V, a: Op) -> Simple {
        if let Some(k) = op.eval(a) {
            return Simple::Is(k);
        }
        match (op, self.def(a)) {
            (ConvOp::FromBits, Some(Inst::Conv { op: ConvOp::ToBits, a: x, .. })) => Simple::Is(*x),
            (ConvOp::ToBits, Some(Inst::Conv { op: ConvOp::FromBits, a: x, .. })) => Simple::Is(*x),
            _ => Simple::Inst(Inst::Conv { op, dst, a }),
        }
    }

    /// The value of `a op b`, computed here if it is not known yet.
    fn value(&mut self, op: BinOp, a: Op, b: Op) -> Op {
        let dst = self.def.fresh();
        self.rep.0.push(Op::V(dst));
        match self.bin(op, dst, a, b) {
            Simple::Is(op) => op,
            Simple::Inst(i) => self.place(i).unwrap_or(Op::V(dst)),
        }
    }

    /// Adds a pure instruction unless an equal one dominates; then returns its result.
    fn place(&mut self, i: Inst) -> Option<Op> {
        let k = key(&i);
        if let Some(op) = self.find(&k) {
            return Some(op);
        }
        let dst = i.dst().expect("pure instructions have a result");
        self.insert(k, Op::V(dst));
        self.def.set(dst, &i);
        self.out.push(i);
        None
    }

    /// Simplifies an instruction whose operands are already replaced.
    fn simple(&mut self, i: &Inst) -> Simple {
        match *i {
            Inst::Bin { op, dst, a, b } => self.bin(op, dst, a, b),
            // As in `bin`: constants second, and no differences with them.
            Inst::Fits { op, a: a @ Op::I(_), b: b @ Op::V(_), text } if op.commutes() => Simple::Inst(Inst::Fits { op, a: b, b: a, text }),
            Inst::Fits { op: BinOp::Sub, a, b: Op::I(k), text } if k != i64::MIN => {
                Simple::Inst(Inst::Fits { op: BinOp::Add, a, b: Op::I(-k), text })
            }
            Inst::Div { rem, dst, a, b: Op::I(d) } if d != 0 => match (a, d) {
                (Op::I(x), d) => Simple::Is(Op::I(if rem { x.wrapping_rem(d) } else { x.wrapping_div(d) })),
                (_, 1) if !rem => Simple::Is(a),
                (_, 1 | -1) if rem => Simple::Is(Op::I(0)),
                // Wrapping negation, which is also what `MIN / -1` must give.
                (_, -1) => Simple::Inst(Inst::Bin { op: BinOp::Sub, dst, a: Op::I(0), b: a }),
                _ => Simple::Inst(i.clone()),
            },
            Inst::MulHi { a: Op::I(x), k, .. } => Simple::Is(Op::I(((i128::from(x) * i128::from(k)) >> 64) as i64)),
            Inst::MulHigh { a: Op::I(x), b: Op::I(y), .. } => Simple::Is(Op::I(crate::wide::mul_high(x, y))),
            Inst::MulHigh { a: Op::I(0 | 1), .. } | Inst::MulHigh { b: Op::I(0 | 1), .. } => Simple::Is(Op::I(0)),
            Inst::Ctz { a: Op::I(x), .. } => Simple::Is(Op::I(i64::from(x.trailing_zeros()))),
            Inst::Ctz { dst, a, zero: true } => match self.decided(Cond::cmp(Cc::E, a, Op::I(0))) {
                Some(true) => Simple::Is(Op::I(64)),
                Some(false) => Simple::Inst(Inst::Ctz { dst, a, zero: false }),
                None => Simple::Inst(i.clone()),
            },
            Inst::Copy { src, .. } => Simple::Is(src),
            Inst::Set { dst, cond } => {
                let c = self.cond(cond);
                match self.decided(c) {
                    Some(b) => Simple::Is(Op::I(i64::from(b))),
                    None => {
                        // A truth value tested again.
                        if let (Cc::E | Cc::Ne, Op::I(0), false) = (c.cc, c.b, c.test) {
                            if self.truth(c.a, 3) {
                                return match c.cc {
                                    Cc::Ne => Simple::Is(c.a),
                                    _ => self.bin(BinOp::Xor, dst, c.a, Op::I(1)),
                                };
                            }
                        }
                        Simple::Inst(Inst::Set { dst, cond: c })
                    }
                }
            }
            Inst::Select { dst, cond, t, f } => {
                let c = self.cond(cond);
                if let (None, Some(i)) = (self.decided(c), self.nested_select(dst, c, t, f)) {
                    return self.simple(&i);
                }
                match (self.decided(c), t, f) {
                    (Some(b), ..) => Simple::Is(if b { t } else { f }),
                    _ if t == f => Simple::Is(t),
                    (_, Op::I(1), Op::I(0)) => Simple::Inst(Inst::Set { dst, cond: c }),
                    (_, Op::I(0), Op::I(1)) => Simple::Inst(Inst::Set { dst, cond: c.negate() }),
                    _ if c.cc.float() && min_max(c, t, f).is_some() => match min_max(c, t, f) {
                        Some((op, Op::F(x), Op::F(y))) => Simple::Is(Op::F(op.eval(x, y))),
                        _ => Simple::Inst(Inst::Select { dst, cond: c, t, f }),
                    },
                    // `if x { t } else { 0 }`, both 0 or 1.
                    (_, t @ Op::V(_), Op::I(0)) if self.truth(t, 2) => match c {
                        Cond { test: false, cc: cc @ (Cc::Ne | Cc::E), a: x @ Op::V(_), b: Op::I(0) } if self.truth(x, 2) => {
                            let x = if cc == Cc::Ne { x } else { self.value(BinOp::Xor, x, Op::I(1)) };
                            self.bin(BinOp::And, dst, x, t)
                        }
                        _ => Simple::Inst(Inst::Select { dst, cond: c, t, f }),
                    },
                    // Only the second value may be a constant in the machine instruction.
                    (_, Op::I(_), Op::V(_)) => Simple::Inst(Inst::Select { dst, cond: c.negate(), t: f, f: t }),
                    _ => Simple::Inst(Inst::Select { dst, cond: c, t, f }),
                }
            }
            Inst::Lea { addr, dst } => match addr {
                Addr { base, index: Op::I(0), disp, .. } => self.bin(BinOp::Add, dst, base, Op::I(disp)),
                Addr { base: Op::I(0), index, shift, disp: 0 } => self.bin(BinOp::Shl, dst, index, Op::I(i64::from(shift))),
                Addr { base, index, shift: 0, disp: 0 } => self.bin(BinOp::Add, dst, base, index),
                _ => Simple::Inst(i.clone()),
            },
            Inst::Load { wide, dst, addr } => Simple::Inst(Inst::Load { wide, dst, addr: self.plain_addr(addr) }),
            Inst::LoadAs { elem, dst, addr } => Simple::Inst(Inst::LoadAs { elem, dst, addr: self.plain_addr(addr) }),
            Inst::LoadShared { dst, addr } => Simple::Inst(Inst::LoadShared { dst, addr: self.plain_addr(addr) }),
            Inst::StoreShared { addr, val } => Simple::Inst(Inst::StoreShared { addr: self.plain_addr(addr), val }),
            Inst::StoreAs { elem, addr, val } => {
                // The store rounds.
                let val = match self.def(val) {
                    Some(Inst::FUn { op: FUnOp::Narrow, a, .. }) if elem == Elem::F32 => *a,
                    _ if elem == Elem::F32 => val,
                    _ => self.low_bits(val, 8 * elem.bytes()),
                };
                Simple::Inst(Inst::StoreAs { elem, addr: self.plain_addr(addr), val })
            }
            Inst::Store { wide, addr, val } => {
                // Only the low byte is stored.
                let val = match self.def(val) {
                    Some(Inst::Bin { op: BinOp::And, a, b: Op::I(m), .. }) if !wide && m & 255 == 255 => *a,
                    _ => val,
                };
                Simple::Inst(Inst::Store { wide, addr: self.plain_addr(addr), val })
            }
            Inst::FBin { op, dst, a, b } => self.float_bin(op, dst, a, b),
            Inst::Wide { .. } | Inst::Lanes { .. } => match lanewise::simplify(&|o| self.def(o), i) {
                Some(Folded::Is(op)) => Simple::Is(op),
                Some(Folded::Inst(i)) => Simple::Inst(i),
                None => Simple::Inst(i.clone()),
            },
            Inst::FUn { op, dst, a } => self.float_un(op, dst, a),
            Inst::Conv { op, dst, a } => self.convert(op, dst, a),
            _ => Simple::Inst(i.clone()),
        }
    }

    /// Folds `x + c` in the base of an address.
    fn plain_addr(&self, mut a: Addr) -> Addr {
        for _ in 0..4 {
            match self.def(a.base) {
                Some(Inst::Bin { op: BinOp::Add, a: x, b: Op::I(k), .. }) => {
                    a.base = *x;
                    a.disp = a.disp.wrapping_add(*k);
                }
                _ => break,
            }
        }
        a.normal()
    }

    fn new_state(&mut self) -> u32 {
        self.next += 1;
        self.next
    }

    /// What a load of `elem` at `addr` into `dst` would give, if that is known.
    fn loaded(&self, elem: Elem, addr: &Addr, dst: V) -> Option<Op> {
        let class = self.classes.get(dst);
        let elem = elem.plain();
        let is = |k: &Known| k.elem == elem || k.elem.same_bytes(elem) && self.fits(elem, k.val);
        let same = |k: &&Known| k.addr == *addr && self.classes.of(k.val) == class && is(k);
        self.known.iter().rev().find(same).map(|k| k.val)
    }

    /// Forgets what a store of `elem` at `addr` may have changed.
    fn wrote(&mut self, elem: Elem, addr: &Addr) {
        if !slip!(Forward) {
            Rc::make_mut(&mut self.known).retain(|k| apart(&k.addr, k.elem, addr, elem));
        }
        self.writes = self.new_state();
    }

    fn remember(&mut self, k: Known) {
        let known = Rc::make_mut(&mut self.known);
        if known.len() >= MAX_KNOWN {
            known.remove(0);
        }
        known.push(k);
    }

    /// Whether a load of `elem` gives `val` where as many bytes of it were stored.
    fn fits(&self, elem: Elem, val: Op) -> bool {
        let (lo, hi) = elem.range();
        match (val, self.def(val)) {
            (Op::I(k), _) => (lo..=hi).contains(&k),
            (_, Some(Inst::LoadAs { elem: from, .. })) if lo <= from.range().0 && from.range().1 <= hi => true,
            _ => self.bound(val) <= hi as u64,
        }
    }

    /// `val` was stored at `addr` in as many bytes as each of `elems` has: with the first one that it fits.
    fn keeps(&mut self, elems: [Elem; 2], addr: &Addr, val: Op) {
        if let Some(elem) = elems.into_iter().find(|e| self.fits(*e, val)) {
            self.remember(Known { addr: *addr, elem, val });
        }
    }

    /// Processes one block; what it leaves in `insts` is simplified.
    fn block(&mut self, block: &mut Block) {
        let mut insts = std::mem::take(&mut block.insts);
        self.out.reserve(insts.len());
        for mut inst in insts.drain(..) {
            inst.ops_mut(|o| *o = self.rep.get(*o));
            let inst = match self.simple(&inst) {
                Simple::Is(op) => {
                    self.rep.set(inst.dst().expect("only values simplify to an operand"), op);
                    self.changed = true;
                    continue;
                }
                Simple::Inst(new) => {
                    self.changed |= new != inst;
                    new
                }
            };
            if inst.pure() {
                let dst = inst.dst().expect("pure instructions have a result");
                if let Some(op) = self.place(inst) {
                    self.rep.set(dst, op);
                    self.changed = true;
                }
                continue;
            }
            let replacement = match &inst {
                Inst::Load { wide, addr, dst } => self.loaded(Elem::of(*wide), addr, *dst),
                Inst::LoadAs { elem, addr, dst } => self.loaded(*elem, addr, *dst),
                Inst::MemSize { .. } => self.size,
                Inst::Fits { op, a, b, .. } if surely_fits(*op, *a, *b) => Some(Op::I(0)),
                // Divisors are never zero, so an equal division before this one is as good.
                Inst::Check { .. } | Inst::Fits { .. } | Inst::Div { .. } | Inst::DivWide { .. } => self.find(&key(&inst)),
                _ => None,
            };
            if let Some(op) = replacement {
                if let Some(dst) = inst.dst() {
                    self.rep.set(dst, op);
                }
                self.changed = true;
                continue;
            }
            // Writing back what is there: a record of which one field changes is stored whole.
            let written = match &inst {
                Inst::Store { wide, addr, val } => Some((*addr, Elem::of(*wide), *val)),
                Inst::StoreAs { elem, addr, val } => Some((*addr, *elem, *val)),
                _ => None,
            };
            if let Some((addr, elem, val)) = written {
                if self.known.iter().any(|k| k.addr == addr && k.elem.same_bytes(elem) && k.val == val) {
                    self.changed = true;
                    continue;
                }
            }
            match &inst {
                Inst::Load { wide, addr, dst } => {
                    self.remember(Known { addr: *addr, elem: Elem::of(*wide), val: Op::V(*dst) });
                }
                Inst::LoadAs { elem, addr, dst } => {
                    self.remember(Known { addr: *addr, elem: elem.plain(), val: Op::V(*dst) });
                }
                Inst::MemSize { dst } => self.size = Some(Op::V(*dst)),
                // Read again each time.
                Inst::Own { .. } | Inst::LoadShared { .. } => {}
                Inst::StoreShared { addr, .. } => self.wrote(Elem::Word, addr),
                Inst::Store { wide, addr, val } => {
                    self.wrote(Elem::of(*wide), addr);
                    if *wide {
                        self.remember(Known { addr: *addr, elem: Elem::Word, val: *val });
                    } else {
                        self.keeps([Elem::U8, Elem::I8], addr, *val);
                    }
                }
                Inst::StoreAs { elem, addr, val } => {
                    self.wrote(*elem, addr);
                    match elem {
                        Elem::I16 | Elem::U16 => self.keeps([Elem::I16, Elem::U16], addr, *val),
                        Elem::I32 | Elem::U32 => self.keeps([Elem::I32, Elem::U32], addr, *val),
                        // A float was rounded.
                        _ => {}
                    }
                }
                Inst::Check { .. } | Inst::Fits { .. } => self.insert(key(&inst), Op::I(0)),
                Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. } => {
                    let e = effects(&inst, self.funcs);
                    if e.writes && !slip!(Called) {
                        self.known = Rc::default();
                        self.writes = self.new_state();
                    }
                    if e.grows {
                        self.size = None;
                        self.sizes = self.new_state();
                    }
                }
                _ => {
                    let dst = inst.dst().expect("the rest are values");
                    self.insert(key(&inst), Op::V(dst));
                }
            }
            if let Some(d) = inst.dst() {
                self.def.set(d, &inst);
            }
            self.out.push(inst);
        }
        block.insts = std::mem::replace(&mut self.out, insts);
        block.term.ops_mut(|o| *o = self.rep.get(*o));
        let new = match &block.term {
            Term::Br { cond, t, f } => {
                let c = self.cond(*cond);
                if t == f {
                    Some(Term::Jmp(t.clone()))
                } else {
                    match self.decided(c) {
                        Some(b) => Some(Term::Jmp(if b { t } else { f }.clone())),
                        None if c != *cond => Some(Term::Br { cond: c, t: t.clone(), f: f.clone() }),
                        None => None,
                    }
                }
            }
            Term::Switch { v, edges, exact } => match (v, edges.len()) {
                (Op::I(k), _) => Some(Term::Jmp(edges[switch_edge(*k, edges.len())].clone())),
                (_, 1) => Some(Term::Jmp(edges[0].clone())),
                (_, 2) if *exact => Some(Term::Br { cond: Cond::cmp(Cc::E, *v, Op::I(0)), t: edges[0].clone(), f: edges[1].clone() }),
                _ if edges.iter().all(|e| e == &edges[0]) => Some(Term::Jmp(edges[0].clone())),
                _ => None,
            },
            _ => None,
        };
        if let Some(t) = new {
            self.changed = true;
            block.term = t;
        }
    }
}

/// What is known about memory at the end of a block.
#[derive(Clone)]
struct Exit {
    writes: u32,
    sizes: u32,
    known: Rc<Vec<Known>>,
    size: Option<Op>,
}

/// Folding, identities, common subexpressions and repeated loads, in one walk over the
/// dominator tree.
fn number_values(f: &mut Fun, funcs: &[Effects], late: bool) -> bool {
    let cfg = Cfg::new(f);
    clear_unreachable(f, &cfg);
    // Whether anything in a loop writes memory or changes its size.
    let mut loop_effects = vec![Effects { writes: false, grows: false }; cfg.loops.len()];
    for (l, e) in cfg.loops.iter().zip(&mut loop_effects) {
        for i in l.blocks.iter().flat_map(|b| &f.blocks[*b as usize].insts) {
            let x = effects(i, funcs);
            e.writes |= x.writes;
            e.grows |= x.grows;
        }
    }
    let n = f.blocks.len();
    let children = cfg.children(n);
    let mut nb = Numberer {
        rep: Rep::new(f.nv),
        def: Defs::new(f.nv),
        table: Map::default(),
        values: Vec::new(),
        funcs,
        writes: 0,
        sizes: 0,
        next: 0,
        known: Rc::default(),
        size: None,
        changed: false,
        out: Vec::new(),
        late,
        classes: f.classes.clone(),
    };
    let mut exits: Vec<Option<Exit>> = vec![None; n];
    // (block, next child, length of `values` when the block was entered)
    let mut stack: Vec<(B, usize, usize)> = vec![(0, 0, 0)];
    while let Some(&(b, child, mark)) = stack.last() {
        if child == 0 {
            // The memory state on entry: that of the immediate dominator if every path from
            // there leaves it alone. Forward predecessors come before `b` in this walk.
            let preds = &cfg.preds[b as usize];
            let idom = cfg.idom[b as usize];
            let is_header = cfg.loop_of[b as usize] != NONE && cfg.loops[cfg.loop_of[b as usize] as usize].header == b;
            let own = if is_header { loop_effects[cfg.loop_of[b as usize] as usize] } else { Effects { writes: false, grows: false } };
            if b != 0 {
                let from = exits[idom as usize].clone().expect("a dominator is visited first");
                let same = |get: fn(&Exit) -> u32| {
                    let kept = |p: &B| exits[*p as usize].as_ref().is_some_and(|e| get(e) == get(&from));
                    preds.iter().filter(|p| !cfg.dominates(b, **p)).all(kept)
                };
                let (writes, sizes) = (!own.writes && same(|e| e.writes), !own.grows && same(|e| e.sizes));
                if writes {
                    nb.writes = from.writes;
                    nb.known = from.known;
                } else {
                    nb.writes = nb.new_state();
                    nb.known = Rc::default();
                }
                if sizes {
                    nb.sizes = from.sizes;
                    nb.size = from.size;
                } else {
                    nb.sizes = nb.new_state();
                    nb.size = None;
                }
                if let [p] = preds[..] {
                    match &f.blocks[p as usize].term {
                        Term::Br { cond, t, f: e } if t.to != e.to => nb.assume(*cond, t.to == b),
                        Term::Switch { v, edges, exact } => {
                            let k = edges.iter().position(|e| e.to == b).expect("a successor");
                            if *exact || k + 1 < edges.len() {
                                nb.assume(Cond::cmp(Cc::E, *v, Op::I(k as i64)), true);
                            }
                        }
                        _ => {}
                    }
                }
            }
            let mut block = std::mem::replace(
                &mut f.blocks[b as usize],
                Block { params: vec![], insts: vec![], term: Term::Exit(Op::I(0)), rare: false, was: Was::Nothing },
            );
            nb.block(&mut block);
            f.blocks[b as usize] = block;
            exits[b as usize] = Some(Exit { writes: nb.writes, sizes: nb.sizes, known: nb.known.clone(), size: nb.size });
        }
        match children[b as usize].get(child) {
            Some(&c) => {
                stack.last_mut().expect("non-empty").1 += 1;
                stack.push((c, 0, nb.values.len()));
            }
            None => {
                while nb.values.len() > mark {
                    let (_, hash, _, old) = nb.values.pop().expect("longer than the mark");
                    match old {
                        Some(i) => nb.table.insert(hash, i),
                        None => nb.table.remove(&hash),
                    };
                }
                stack.pop();
            }
        }
    }
    f.nv = nb.def.at.len() as V;
    nb.rep.apply(f);
    nb.changed
}

/// Removes values nothing needs. Block parameters count only if something uses them, so a
/// loop variable that only feeds itself goes too.
fn remove_dead(f: &mut Fun) {
    #[derive(Clone, Copy)]
    enum Def {
        None,
        Param(B, u32),
        Inst(B, u32),
    }
    let mut def = vec![Def::None; f.nv as usize];
    let all: Vec<B> = (0..f.blocks.len() as B).collect();
    let incoming = incoming(f, &all);
    for (b, block) in f.blocks.iter().enumerate() {
        let b = b as B;
        block.params.iter().enumerate().for_each(|(k, p)| def[*p as usize] = Def::Param(b, k as u32));
        block.insts.iter().enumerate().for_each(|(k, i)| i.defs(|v| def[v as usize] = Def::Inst(b, k as u32)));
    }
    let mut live = vec![false; f.nv as usize];
    let mut work: Vec<V> = Vec::new();
    let mut mark = |v: V, work: &mut Vec<V>| {
        if !std::mem::replace(&mut live[v as usize], true) {
            work.push(v);
        }
    };
    for block in &f.blocks {
        block.insts.iter().filter(|i| i.effect()).for_each(|i| i.uses(|v| mark(v, &mut work)));
        block.term.own_ops(|o, _| {
            if let Op::V(v) = o {
                mark(v, &mut work)
            }
        });
    }
    while let Some(v) = work.pop() {
        match def[v as usize] {
            Def::None => {}
            Def::Inst(b, k) => f.blocks[b as usize].insts[k as usize].uses(|u| mark(u, &mut work)),
            Def::Param(b, k) => {
                for &(p, e) in &incoming[b as usize] {
                    if let Op::V(u) = edge_at(&f.blocks[p as usize].term, e).args[k as usize] {
                        mark(u, &mut work);
                    }
                }
            }
        }
    }
    let dropped: Vec<bool> = live.iter().map(|l| !l).collect();
    remove_params(f, &dropped);
    for b in &mut f.blocks {
        b.insts.retain(|i| i.effect() || i.dst().is_some_and(|d| live[d as usize]));
    }
}

/// Merges blocks with their only successor, skips empty blocks, and copies returns into
/// the blocks that jump to them.
pub(crate) fn clean_blocks(f: &mut Fun) -> bool {
    let cfg = Cfg::new(f);
    clear_unreachable(f, &cfg);
    let mut rep = Rep::new(f.nv);
    let mut changed = false;
    let mut npreds: Vec<usize> = (0..f.blocks.len()).map(|b| cfg.preds[b].len()).collect();
    for &b in &cfg.rpo {
        while let Term::Jmp(e) = &f.blocks[b as usize].term {
            let t = e.to;
            if t == b {
                break;
            }
            let target = &f.blocks[t as usize];
            if npreds[t as usize] == 1 {
                // The target's only predecessor: one block.
                let Term::Jmp(e) = std::mem::replace(&mut f.blocks[b as usize].term, Term::Exit(Op::I(0))) else { unreachable!() };
                let target = std::mem::replace(
                    &mut f.blocks[t as usize],
                    Block { params: vec![], insts: vec![], term: Term::Exit(Op::I(0)), rare: false, was: Was::Nothing },
                );
                for (p, a) in target.params.iter().zip(e.args) {
                    rep.set(*p, a);
                }
                npreds[t as usize] = 0;
                f.blocks[b as usize].insts.extend(target.insts);
                f.blocks[b as usize].term = target.term;
                changed = true;
                continue;
            }
            if target.insts.is_empty() {
                if let Term::Ret(vals) = &target.term {
                    let vals = subst(vals, &target.params, &e.args);
                    npreds[t as usize] -= 1;
                    f.blocks[b as usize].term = Term::Ret(vals);
                    changed = true;
                }
            }
            break;
        }
    }
    rep.apply(f);
    // Empty blocks that only jump on: their predecessors go straight to the target, unless
    // something but the arguments they pass on uses their parameters.
    check(f, "merging blocks");
    let used = count_uses(f);
    let forward: Vec<Option<(Vec<V>, Edge)>> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(b, block)| match &block.term {
            Term::Jmp(e) if b != 0 && block.insts.is_empty() && e.to != b as B => {
                let only_here =
                    block.params.iter().all(|p| used[*p as usize] as usize == e.args.iter().filter(|a| **a == Op::V(*p)).count());
                only_here.then(|| (block.params.clone(), e.clone()))
            }
            _ => None,
        })
        .collect();
    for b in 0..f.blocks.len() {
        for e in f.blocks[b].term.edges_mut() {
            // Bounded: a cycle of empty blocks is an endless loop and stays one.
            for _ in 0..8 {
                let Some((params, on)) = &forward[e.to as usize] else { break };
                *e = Edge { to: on.to, args: subst(&on.args, params, &e.args) };
                changed = true;
            }
        }
    }
    changed
}

/// `ops` with each of `params` replaced by the argument passed for it.
fn subst(ops: &[Op], params: &[V], args: &[Op]) -> Vec<Op> {
    ops.iter().map(|o| subst1(*o, params, args)).collect()
}

fn subst1(o: Op, params: &[V], args: &[Op]) -> Op {
    match o {
        Op::V(v) => params.iter().position(|p| *p == v).map_or(o, |i| args[i]),
        k => k,
    }
}

/// Rewrites uses after some blocks got a second definition of a value (see [`repair`]).
struct Repair<'a> {
    f: &'a mut Fun,
    cfg: Arc<Cfg>,
    /// The value being looked at, and what it is.
    value: V,
    class: Class,
    at_start: Map<B, Op>,
    at_end: Map<B, Op>,
    /// Blocks with a new parameter that their predecessors do not pass yet.
    pending: Vec<B>,
}

impl Repair<'_> {
    fn end(&mut self, b: B) -> Op {
        match self.at_end.get(&b) {
            Some(op) => *op,
            None => self.start(b),
        }
    }

    fn start(&mut self, b: B) -> Op {
        let (mut path, mut at) = (Vec::new(), b);
        let op = loop {
            if let Some(op) = self.at_start.get(&at) {
                break *op;
            }
            path.push(at);
            if let [p] = self.cfg.preds[at as usize][..] {
                if let Some(op) = self.at_end.get(&p) {
                    break *op;
                }
                at = p;
                continue;
            }
            // Several paths meet: a parameter.
            let p = self.f.fresh_of(self.class);
            self.f.is_like(p, self.value);
            self.f.blocks[at as usize].params.push(p);
            self.pending.push(at);
            break Op::V(p);
        };
        self.at_start.extend(path.into_iter().map(|b| (b, op)));
        op
    }

    /// Passes the new parameters.
    fn settle(&mut self) {
        while let Some(b) = self.pending.pop() {
            let mut preds = self.cfg.preds[b as usize].to_vec();
            preds.sort_unstable();
            preds.dedup();
            for q in preds {
                let op = self.end(q);
                for e in self.f.blocks[q as usize].term.edges_mut() {
                    if e.to == b {
                        e.args.push(op);
                    }
                }
            }
        }
    }
}

/// After some blocks got a second definition of values: rewrites every use to the
/// definition that reaches it, adding block parameters where several do. `values` lists,
/// for each value, the block that defines it and the other blocks at whose end it is equal
/// to some other operand.
pub(crate) fn repair(f: &mut Fun, values: Vec<Redefined>) {
    let cfg = Cfg::new(f);
    let mut wanted: Vec<u32> = vec![NONE; f.nv as usize];
    for (i, (v, _, _)) in values.iter().enumerate() {
        wanted[*v as usize] = i as u32;
    }
    // Blocks that use each value.
    let mut uses: Vec<Vec<B>> = vec![Vec::new(); values.len()];
    for &b in &cfg.rpo {
        let mut note = |v: V| {
            let i = wanted[v as usize];
            if i != NONE && uses[i as usize].last() != Some(&b) {
                uses[i as usize].push(b);
            }
        };
        f.blocks[b as usize].insts.iter().for_each(|i| i.uses(&mut note));
        f.blocks[b as usize].term.uses(&mut note);
    }
    let mut r = Repair { f, cfg, value: NONE, class: Class::Int, at_start: Map::default(), at_end: Map::default(), pending: Vec::new() };
    for ((v, home, others), uses) in values.into_iter().zip(uses) {
        (r.value, r.class) = (v, r.f.class(v));
        r.at_start.clear();
        r.at_end.clear();
        r.at_end.insert(home, Op::V(v));
        r.at_end.extend(others);
        for u in uses {
            if u == home {
                continue;
            }
            let op = r.start(u);
            if op == Op::V(v) {
                continue;
            }
            let fix = |o: &mut Op| {
                if *o == Op::V(v) {
                    *o = op;
                }
            };
            let block = &mut r.f.blocks[u as usize];
            block.insts.iter_mut().for_each(|i| i.ops_mut(fix));
            block.term.ops_mut(fix);
        }
        r.settle();
    }
}

/// The most branches threaded in one call of [`thread`].
const MAX_THREADED: usize = 64;
/// Threading a branch and rotating a loop look at the whole function; this bounds the
/// instructions looked at in one pass.
const MAX_VISITED: usize = 2_000_000;

/// Jump threading: a predecessor of an empty block that branches on one of its parameters
/// goes straight to the target when it passes a constant for it.
fn thread(f: &mut Fun) -> bool {
    let mut changed = false;
    let mut budget = MAX_THREADED.min(MAX_VISITED / f.size());
    let cfg = Cfg::new(f);
    clear_unreachable(f, &cfg);
    let mut is_header = vec![false; f.blocks.len()];
    cfg.loops.iter().for_each(|l| is_header[l.header as usize] = true);
    for &j in &cfg.rpo[1..] {
        let block = &f.blocks[j as usize];
        if budget == 0 || is_header[j as usize] || !block.insts.is_empty() || block.params.is_empty() {
            continue;
        }
        let tests_param = match &block.term {
            Term::Br { cond, .. } => [cond.a, cond.b].iter().any(|o| matches!(o, Op::V(v) if block.params.contains(v))),
            Term::Switch { v: Op::V(v), .. } => block.params.contains(v),
            _ => false,
        };
        if !tests_param {
            continue;
        }
        let block = block.clone();
        let mut preds = cfg.preds[j as usize].to_vec();
        preds.sort_unstable();
        preds.dedup();
        let mut copies: Vec<(B, Vec<Op>)> = Vec::new();
        for p in preds {
            for i in 0..f.blocks[p as usize].term.edges().count() {
                let e = edge_at(&f.blocks[p as usize].term, i);
                // A block that threading has cut off keeps its edges as they were, without
                // the arguments `repair` added since.
                if e.to != j || budget == 0 || e.args.len() != block.params.len() {
                    continue;
                }
                let args = e.args.clone();
                let Some(target) = known_edge(&block.term, &block.params, &args) else { continue };
                let to = Edge { to: target.to, args: subst(&target.args, &block.params, &args) };
                let next = to.to;
                let copy = f.add_block(vec![], vec![], Term::Jmp(to));
                f.is_before(copy, next);
                *edge_mut(&mut f.blocks[p as usize].term, i) = Edge { to: copy, args: vec![] };
                copies.push((copy, args));
                budget -= 1;
            }
        }
        if copies.is_empty() {
            continue;
        }
        changed = true;
        let values =
            block.params.iter().enumerate().map(|(k, v)| (*v, j, copies.iter().map(|(c, args)| (*c, args[k])).collect())).collect();
        repair(f, values);
    }
    changed
}

/// A block parameter for which every predecessor passes the same expression of values that
/// are known here is computed here instead.
fn merge_args(f: &mut Fun) -> bool {
    let cfg = Cfg::new(f);
    clear_unreachable(f, &cfg);
    let mut def: Vec<Option<(B, u32)>> = vec![None; f.nv as usize];
    for (b, block) in f.blocks.iter().enumerate() {
        for (k, i) in block.insts.iter().enumerate() {
            if let (true, Some(d)) = (i.pure(), i.dst()) {
                def[d as usize] = Some((b as B, k as u32));
            }
        }
    }
    let home = crate::mir::def_blocks(f);
    let mut changed = false;
    for &j in &cfg.rpo {
        let preds = &cfg.preds[j as usize];
        if preds.len() < 2 {
            continue;
        }
        let mut k = 0;
        while k < f.blocks[j as usize].params.len() {
            let mut common: Option<Inst> = None;
            let mut same = true;
            for e in preds.iter().flat_map(|p| f.blocks[*p as usize].term.edges()).filter(|e| e.to == j) {
                let i = match e.args[k] {
                    Op::V(v) => def[v as usize].map(|(b, n)| key(&f.blocks[b as usize].insts[n as usize])),
                    Op::I(_) | Op::F(_) => None,
                };
                same &= i.is_some() && (common.as_ref().is_none_or(|c| Some(c) == i.as_ref()) || slip!(Merge));
                if !same {
                    break;
                }
                common = i;
            }
            let Some(mut i) = common.filter(|i| same && speculation_cost(i).is_some_and(|c| c <= 2)) else {
                k += 1;
                continue;
            };
            let mut known = true;
            i.uses(|v| known &= home[v as usize] != j && cfg.dominates(home[v as usize], j));
            if !known {
                k += 1;
                continue;
            }
            let p = f.blocks[j as usize].params.remove(k);
            let left = f.blocks[j as usize].params.len();
            for q in preds {
                for e in f.blocks[*q as usize].term.edges_mut() {
                    // An edge is seen once for each time its block is listed.
                    if e.to == j && e.args.len() > left {
                        e.args.remove(k);
                    }
                }
            }
            i.defs_mut(|d| *d = p);
            // Later instructions of `j` keep their places in `def`: only blocks after this
            // one in the order are asked about, and `j` itself through its own back edges.
            for i in &f.blocks[j as usize].insts {
                if let Some(Some((_, n))) = i.dst().map(|d| &mut def[d as usize]) {
                    *n += 1;
                }
            }
            def[p as usize] = Some((j, 0));
            f.blocks[j as usize].insts.insert(0, i);
            changed = true;
        }
    }
    changed
}

/// The fewest cases for a jump table.
const MIN_CASES: usize = 4;

/// Turns chains of comparisons of one value with small constants into a `Switch`.
fn switches(f: &mut Fun) {
    /// What a test compares: a value, or one and a mask.
    #[derive(Clone, Copy, PartialEq)]
    enum Of {
        Value(Op),
        Masked(Op, i64),
    }
    // The edge taken if it is the constant, the constant, and the edge otherwise.
    fn case(t: &Term) -> Option<(Of, i64, &Edge, &Edge)> {
        match t {
            Term::Br { cond: Cond { test: false, cc: Cc::E, a, b: Op::I(k) }, t, f } => Some((Of::Value(*a), *k, t, f)),
            Term::Br { cond: Cond { test: false, cc: Cc::Ne, a, b: Op::I(k) }, t, f } => Some((Of::Value(*a), *k, f, t)),
            Term::Br { cond: Cond { test: true, cc: Cc::E, a, b: Op::I(m) }, t, f } => Some((Of::Masked(*a, *m), 0, t, f)),
            Term::Br { cond: Cond { test: true, cc: Cc::Ne, a, b: Op::I(m) }, t, f } => Some((Of::Masked(*a, *m), 0, f, t)),
            _ => None,
        }
    }
    // Whether `v & m == 0` is a test of a value that other tests compare: where `v & m` is defined.
    let mut masked: Map<V, (Op, i64)> = Map::default();
    if f.blocks.iter().any(|b| matches!(case(&b.term), Some((Of::Masked(..), ..)))) {
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            if let Inst::Bin { op: BinOp::And, dst, a, b: Op::I(m) } = i {
                masked.insert(*dst, (*a, *m));
            }
        }
    }
    let same = |x: Of, y: Of| match (x, y) {
        (Of::Value(Op::V(v)), Of::Masked(a, m)) | (Of::Masked(a, m), Of::Value(Op::V(v))) => masked.get(&v) == Some(&(a, m)),
        _ => x == y,
    };
    for b in 0..f.blocks.len() {
        let Some((mut v, k, to, mut rest)) = case(&f.blocks[b].term) else { continue };
        let mut cases = vec![(k, to.clone())];
        while cases.len() < 256 && rest.args.is_empty() {
            let next = &f.blocks[rest.to as usize];
            let Some((w, k, to, other)) = case(&next.term) else { break };
            if !same(v, w) || !next.insts.is_empty() || !next.params.is_empty() {
                break;
            }
            if let Of::Value(_) = w {
                v = w;
            }
            cases.push((k, to.clone()));
            rest = other;
        }
        let max = cases.iter().map(|c| c.0 as u64).max().unwrap_or(0) as usize;
        let Of::Value(v) = v else { continue };
        if cases.len() < MIN_CASES || max > 2 * cases.len() + 4 {
            continue;
        }
        let mut edges = vec![rest.clone(); max + 2];
        // The first test of a value decides.
        for (k, to) in cases.into_iter().rev() {
            edges[k as usize] = to;
        }
        if slip!(Table) {
            edges.rotate_left(1);
        }
        f.blocks[b].term = Term::Switch { v, edges, exact: slip!(Exact) };
    }
}

/// Two branches that ask whether a value lies between two constants become one, which compares
/// without sign: `lo <= x && x < hi` is `x - lo < hi - lo`.
fn ranges(f: &mut Fun) -> bool {
    let cfg = Cfg::new(f);
    clear_unreachable(f, &cfg);
    let mut changed = false;
    for &b in &cfg.rpo {
        let Term::Br { cond, t, f: e } = &f.blocks[b as usize].term else { continue };
        let found = [(t, e, *cond), (e, t, cond.negate())].into_iter().find_map(|(next, other, first)| {
            let block = &f.blocks[next.to as usize];
            let Term::Br { cond, t, f: e } = &block.term else { return None };
            if next.to == b || cfg.preds[next.to as usize].len() != 1 || !block.params.is_empty() || !block.insts.is_empty() {
                return None;
            }
            let (inside, second) = if e == other {
                (t, *cond)
            } else if t == other {
                (e, cond.negate())
            } else {
                return None;
            };
            let (x, lo, width) = range_of(first, second)?;
            Some((x, lo, width, next.to, inside.clone(), other.clone()))
        });
        let Some((x, lo, width, next, inside, other)) = found else { continue };
        let sum = f.fresh();
        let block = &mut f.blocks[b as usize];
        block.insts.push(Inst::Bin { op: BinOp::Add, dst: sum, a: x, b: Op::I(-lo) });
        block.term =
            Term::Br { cond: Cond::cmp(if slip!(Unsigned) { Cc::L } else { Cc::UL }, Op::V(sum), Op::I(width)), t: inside, f: other };
        f.blocks[next as usize].term = Term::Exit(Op::I(0));
        changed = true;
    }
    changed
}

/// `(x, lo, width)` if both conditions hold just for the `width` numbers from `lo` on. The
/// constants fit in an instruction.
fn range_of(first: Cond, second: Cond) -> Option<(Op, i64, i64)> {
    let bound = |c: Cond| match canonical(c) {
        Cond { test: false, cc: cc @ (Cc::L | Cc::Ge), a: a @ Op::V(_), b: Op::I(k) } => Some((a, cc, k)),
        _ => None,
    };
    let (first, second) = (bound(first)?, bound(second)?);
    let ((x, _, lo), (y, _, hi)) = match (first.1, second.1) {
        (Cc::Ge, Cc::L) => (first, second),
        (Cc::L, Cc::Ge) => (second, first),
        _ => return None,
    };
    let small = |k: i64| i32::try_from(k).is_ok() && k != i64::from(i32::MIN);
    let width = hi.checked_sub(lo)?;
    (x == y && width > 0 && small(lo) && small(width)).then_some((x, lo, width))
}

/// What it costs to compute `i` when its result may not be needed, or `None` if that is
/// not allowed.
fn speculation_cost(i: &Inst) -> Option<u32> {
    if !i.pure() {
        return None;
    }
    Some(match i {
        Inst::Bin { op: BinOp::Mul, .. } => 2,
        Inst::Div { b: Op::I(d), .. } if d.unsigned_abs().is_power_of_two() => 3,
        Inst::Div { .. } | Inst::MulHi { .. } | Inst::MulHigh { .. } => 6,
        Inst::Select { .. } | Inst::Set { .. } => 2,
        Inst::Const { .. } | Inst::Copy { .. } => 0,
        Inst::FBin { op: FBinOp::Div, .. } | Inst::FUn { op: FUnOp::Sqrt, .. } => 12,
        Inst::FBin { .. } | Inst::Conv { .. } => 3,
        Inst::FUn { op, .. } if !matches!(op, FUnOp::Abs | FUnOp::Neg | FUnOp::Narrow) => 6,
        Inst::FUn { op: FUnOp::Narrow, .. } => 2,
        Inst::Lanes { op, .. } => op.cost(),
        _ => 1,
    })
}

/// The most work done for a branch not taken, and the most values chosen at once, when a
/// branch becomes conditional moves.
const MAX_SPECULATED: u32 = 6;
const MAX_SELECTS: usize = 3;

/// Whether `b` ends in a jump table, or only tests something before a block that does.
fn leads_to_table(f: &Fun, b: B) -> bool {
    let table = |t: &Term| matches!(t, Term::Switch { edges, .. } if edges.len() >= MIN_CASES);
    match &f.blocks[b as usize].term {
        Term::Br { t, f: e, .. } => [t, e].iter().any(|e| table(&f.blocks[e.to as usize].term)),
        t => table(t),
    }
}

/// Whether the load is inside the memory whenever control reaches the end of `b`: there
/// are accesses before it, relative to the same registers, at or below and at or above it.
/// (Displacements are small next to the address space, so nothing wraps in between.)
fn safe_load(f: &Fun, cfg: &Cfg, b: B, addr: &Addr, elem: Elem) -> bool {
    let (mut below, mut above) = (false, false);
    let mut at = b;
    for _ in 0..8 {
        for i in &f.blocks[at as usize].insts {
            if let Some((a, e)) = i.access() {
                if (a.base, a.index, a.shift) == (addr.base, addr.index, addr.shift) && disp_ok(a.disp) && disp_ok(addr.disp) {
                    below |= a.disp <= addr.disp;
                    above |= a.disp + e.bytes() >= addr.disp + elem.bytes();
                }
            }
        }
        if below && above {
            return true;
        }
        if at == 0 {
            break;
        }
        at = cfg.idom[at as usize];
    }
    false
}

/// Whether each result of an instruction is used outside of the block that defines it.
fn escaping(f: &Fun) -> Vec<bool> {
    let mut home = vec![NONE; f.nv as usize];
    for (b, block) in f.blocks.iter().enumerate() {
        block.insts.iter().for_each(|i| i.defs(|v| home[v as usize] = b as B));
    }
    let mut out = vec![false; f.nv as usize];
    for (b, block) in f.blocks.iter().enumerate() {
        let mut used = |v: V| out[v as usize] |= home[v as usize] != b as B;
        block.insts.iter().for_each(|i| i.uses(&mut used));
        block.term.uses(&mut used);
    }
    out
}

/// The instructions of block `s`, to be computed whether `cond` holds, which leads to it, or not. A sum that
/// has to fit adds 0 if it does not, which always fits. `args` are the values that leave the block, and
/// `others` those in their places on the other way: a sum whose first part stands there is what both need in that place, and goes
/// into `same` with that part. Another place can get the same sum and something else on the other way.
fn gate(f: &mut Fun, s: B, cond: Cond, args: &[Op], others: &[Op], same: &mut Vec<(Op, Op)>) -> Vec<Inst> {
    let mut insts = f.blocks[s as usize].insts.clone();
    let mut out: Vec<Inst> = Vec::with_capacity(insts.len() + 2);
    for k in 0..insts.len() {
        if let Inst::Fits { op, a, b, text } = insts[k] {
            let sum = |i: &Inst| matches!(i, Inst::Bin { op: o, a: x, b: y, .. } if (*o, *x, *y) == (op, a, b));
            let at = (k + 1..insts.len()).find(|j| sum(&insts[*j]));
            let dst = at.and_then(|j| insts[j].dst());
            // Whether the sum has to be this one of its parts somewhere if the side is not taken.
            let kept = |x: Op| dst.is_some_and(|d| args.iter().zip(others).any(|(a, o)| (*a, *o) == (Op::V(d), x)));
            let (stays, added) = if op == BinOp::Add && !kept(a) && kept(b) { (b, a) } else { (a, b) };
            let is_same = kept(stays);
            let asked = added;
            let g = f.fresh();
            let added = match added {
                Op::I(1) => Inst::Set { dst: g, cond },
                Op::I(n) => {
                    let c = f.fresh();
                    out.push(Inst::Const { dst: c, val: n });
                    Inst::Select { dst: g, cond, t: Op::V(c), f: Op::I(0) }
                }
                added => Inst::Select { dst: g, cond, t: added, f: Op::I(0) },
            };
            out.push(added);
            out.push(Inst::Fits { op, a: stays, b: if slip!(Ungated) { asked } else { Op::V(g) }, text });
            if let (Some(at), Some(dst)) = (at, dst) {
                insts[at] = Inst::Bin { op, dst, a: stays, b: Op::V(g) };
                if is_same {
                    same.push((Op::V(dst), stays));
                }
            }
        } else {
            out.push(insts[k].clone());
        }
    }
    out
}

/// Turns a branch whose sides only compute a few values into conditional moves. A side that
/// other branches lead to as well is copied, unless a block after it uses its values, which
/// then would not have one definition.
fn convert_branches(f: &mut Fun) -> bool {
    let cfg = Cfg::new(f);
    clear_unreachable(f, &cfg);
    let mut changed = false;
    let escapes = escaping(f);
    let mut is_header = vec![false; f.blocks.len()];
    cfg.loops.iter().for_each(|l| is_header[l.header as usize] = true);
    // Predecessors. After a change there can be fewer than this, which makes `side` cautious.
    let mut preds: Vec<usize> = (0..f.blocks.len()).map(|b| cfg.preds[b].len()).collect();
    // A side: where it ends up, with which arguments, and the block it goes through.
    let side = |f: &Fun, preds: &[usize], b: B, e: &Edge| -> (Edge, Option<B>, u32) {
        let x = &f.blocks[e.to as usize];
        // A jump past the header of a loop would be a second way into it.
        let alone = preds[e.to as usize] == 1;
        let copied = !is_header[e.to as usize];
        let own = |i: &Inst| {
            let mut own = true;
            i.defs(|v| own &= !escapes.get(v as usize).copied().unwrap_or(true));
            own
        };
        if x.params.is_empty() && (alone || copied && x.insts.iter().all(own)) {
            if let Term::Jmp(on) = &x.term {
                let cost = x.insts.iter().try_fold(0, |sum, i| {
                    let c = match i {
                        Inst::Load { addr, wide, .. } if safe_load(f, &cfg, b, addr, Elem::of(*wide)) => Some(2),
                        Inst::LoadAs { addr, elem, .. } if safe_load(f, &cfg, b, addr, *elem) => Some(2),
                        // It becomes one that always holds if the side is not taken ([`gate`]), and part of the sum.
                        Inst::Fits { op: BinOp::Add | BinOp::Sub, .. } => Some(0),
                        _ => speculation_cost(i),
                    };
                    c.map(|c| sum + c)
                });
                if let Some(c) = cost {
                    if c <= MAX_SPECULATED {
                        return (on.clone(), Some(e.to), c);
                    }
                }
            }
        }
        (e.clone(), None, 0)
    };
    // Inner branches first. In the first round those that only decide a part of a condition
    // wait for the branch that it begins with.
    for whole in [true, false] {
        for &b in cfg.rpo.iter().rev() {
            let Term::Br { cond, t, f: e } = &f.blocks[b as usize].term else { continue };
            let mut cond = *cond;
            let mut direct = (t.clone(), e.clone());
            let mut tree = None;
            if whole {
                let first =
                    |b: B| preds[b as usize] == 1 && conditions(f, &preds, cfg.preds[b as usize][0]).is_some_and(|t| t.inner.contains(&b));
                if first(b) {
                    continue;
                }
                tree = conditions(f, &preds, b);
                if let Some(t) = &tree {
                    direct = (t.t.clone(), t.f.clone());
                    // Only a value that is known later; no pair of floats is chosen by it.
                    cond = Cond::cmp(Cc::Ne, Op::I(0), Op::I(1));
                }
            }
            let (through_t, through_e) = (side(f, &preds, b, &direct.0), side(f, &preds, b, &direct.1));
            let plain = |e: &Edge| (e.clone(), None, 0);
            let pick = if through_t.0.to == through_e.0.to {
                Some((through_t, through_e))
            } else if through_t.0.to == direct.1.to {
                Some((through_t, plain(&direct.1)))
            } else if direct.0.to == through_e.0.to {
                Some((plain(&direct.0), through_e))
            } else {
                None
            };
            let Some((mut x, mut y)) = pick else { continue };
            // In front of a jump table the branch is worth keeping: the processor predicts the
            // table's target by the branches before it.
            if leads_to_table(f, x.0.to) {
                continue;
            }
            let differ = x.0.args.iter().zip(&y.0.args).filter(|(a, b)| a != b).count();
            // Registers for floats have no conditional move.
            let float = |a: &Op, b: &Op| a != b && f.class_of(*a) != Class::Int && min_max(cond, *a, *b).is_none();
            if x.0.args.iter().zip(&y.0.args).any(|(a, b)| float(a, b)) {
                continue;
            }
            if differ > MAX_SELECTS || x.2 + y.2 > MAX_SPECULATED || (x.1 == y.1 && (x.1.is_some() || differ == 0)) {
                continue;
            }
            let mut insts = Vec::new();
            let mut copies: Vec<(B, Vec<Inst>)> = Vec::new();
            if let Some(t) = tree {
                for i in t.inner {
                    insts.append(&mut f.blocks[i as usize].insts);
                    f.blocks[i as usize].term = Term::Exit(Op::I(0));
                }
                let v = t.when.value(f, &mut insts);
                cond = Cond::cmp(Cc::Ne, v, Op::I(0));
            }
            // Sums, each with what it is where its side is not taken.
            let mut same: Vec<(Op, Op)> = Vec::new();
            for (s, args, others, cond) in [(x.1, &x.0.args, &y.0.args, cond), (y.1, &y.0.args, &x.0.args, cond.negate())] {
                let Some(s) = s else { continue };
                if !f.blocks[s as usize].insts.iter().any(|i| matches!(i, Inst::Fits { .. })) {
                    continue;
                }
                let gated = gate(f, s, cond, args, others, &mut same);
                if preds[s as usize] == 1 {
                    f.blocks[s as usize].insts = gated;
                } else {
                    // The block stays for the others that lead to it.
                    copies.push((s, gated));
                }
            }
            for (edge, s) in [(&mut x.0, x.1), (&mut y.0, y.1)] {
                let Some(s) = s else { continue };
                if preds[s as usize] == 1 {
                    insts.append(&mut f.blocks[s as usize].insts);
                    f.blocks[s as usize].term = Term::Exit(Op::I(0));
                    continue;
                }
                preds[edge.to as usize] += 1;
                let mut names: Vec<(V, V)> = Vec::new();
                let rename = |names: &[(V, V)], o: &mut Op| {
                    if let Op::V(v) = o {
                        if let Some((_, new)) = names.iter().find(|(old, _)| old == v) {
                            *v = *new;
                        }
                    }
                };
                let copy = copies.iter().find(|c| c.0 == s).map(|c| c.1.clone());
                for mut i in copy.unwrap_or_else(|| f.blocks[s as usize].insts.clone()) {
                    i.ops_mut(|o| rename(&names, o));
                    i.defs_mut(|v| {
                        let new = f.fresh_like(*v);
                        names.push((*v, new));
                        *v = new;
                    });
                    insts.push(i);
                }
                edge.args.iter_mut().chain(same.iter_mut().map(|(sum, _)| sum)).for_each(|o| rename(&names, o));
            }
            let mut args = Vec::with_capacity(x.0.args.len());
            for (a, b) in x.0.args.iter().zip(&y.0.args) {
                if a == b || same.contains(&(*a, *b)) {
                    args.push(*a);
                    continue;
                }
                if same.contains(&(*b, *a)) {
                    args.push(*b);
                    continue;
                }
                let dst = f.fresh_of(f.class_of(*a));
                let select = match (*a, *b) {
                    (Op::I(j), Op::I(k)) if (j, k) == (1, 0) => Inst::Set { dst, cond },
                    (Op::I(j), Op::I(k)) if (j, k) == (0, 1) => Inst::Set { dst, cond: cond.negate() },
                    (Op::I(j), Op::I(_)) => {
                        let c = f.fresh();
                        insts.push(Inst::Const { dst: c, val: j });
                        Inst::Select { dst, cond, t: Op::V(c), f: *b }
                    }
                    (Op::I(_), Op::V(_)) => Inst::Select { dst, cond: cond.negate(), t: *b, f: *a },
                    _ if slip!(Convert) => Inst::Select { dst, cond, t: *b, f: *a },
                    _ => Inst::Select { dst, cond, t: *a, f: *b },
                };
                insts.push(select);
                args.push(Op::V(dst));
            }
            let block = &mut f.blocks[b as usize];
            block.insts.extend(insts);
            block.term = Term::Jmp(Edge { to: x.0.to, args });
            changed = true;
        }
    }
    changed
}

/// What the branches of several blocks decide together.
enum When {
    One(Cond),
    Both(Box<When>, Box<When>),
    Either(Box<When>, Box<When>),
}

impl When {
    fn negate(self) -> When {
        match self {
            When::One(c) => When::One(c.negate()),
            When::Both(a, b) => When::Either(Box::new(a.negate()), Box::new(b.negate())),
            When::Either(a, b) => When::Both(Box::new(a.negate()), Box::new(b.negate())),
        }
    }

    /// 1 or 0, computed at the end of `insts`.
    fn value(self, f: &mut Fun, insts: &mut Vec<Inst>) -> Op {
        let (op, a, b) = match self {
            When::One(cond) => {
                let dst = f.fresh();
                insts.push(Inst::Set { dst, cond });
                return Op::V(dst);
            }
            When::Both(a, b) => (BinOp::And, a, b),
            When::Either(a, b) => (BinOp::Or, a, b),
        };
        let (a, b) = (a.value(f, insts), b.value(f, insts));
        let dst = f.fresh();
        insts.push(Inst::Bin { op, dst, a, b });
        Op::V(dst)
    }
}

/// Branches that follow each other and lead to two places, such as those of `a || (b && c)`:
/// `when` leads to `t`, everything else to `f`. `inner` are the blocks but the first one, in
/// order, each reached from one of them only.
struct Conditions {
    when: When,
    t: Edge,
    f: Edge,
    inner: Vec<B>,
}

/// The most branches that become one condition, and the most work done for one that would not
/// have been looked at.
const MAX_CONDITIONS: usize = 4;
const MAX_CONDITION_COST: u32 = 2;

/// The conditions that begin with the branch of `b`, if there is more than one. `preds` are the
/// numbers of predecessors.
fn conditions(f: &Fun, preds: &[usize], b: B) -> Option<Conditions> {
    fn from(f: &Fun, preds: &[usize], b: B, left: &mut usize) -> Option<Conditions> {
        let Term::Br { cond, t, f: e } = &f.blocks[b as usize].term else { return None };
        if *left == 0 {
            return None;
        }
        *left -= 1;
        let mut all = Conditions { when: When::One(*cond), t: t.clone(), f: e.clone(), inner: vec![] };
        for on in [false, true] {
            let (next, other) = if on { (&all.t, &all.f) } else { (&all.f, &all.t) };
            let block = &f.blocks[next.to as usize];
            let cost = block.insts.iter().try_fold(0, |sum, i| Some(sum + speculation_cost(i)?));
            if preds[next.to as usize] != 1 || !block.params.is_empty() || next.to == b || cost.is_none_or(|c| c > MAX_CONDITION_COST) {
                continue;
            }
            let Some(more) = from(f, preds, next.to, left) else { continue };
            // `when` of the two leads to `other`.
            let (when, rest) = if more.t == *other {
                (more.when, more.f)
            } else if more.f == *other {
                (more.when.negate(), more.t)
            } else {
                continue;
            };
            let inner = std::iter::once(next.to).chain(more.inner);
            let first = std::mem::replace(&mut all.when, When::One(*cond));
            if on {
                all.when = When::Both(Box::new(first), Box::new(when.negate()));
                all.t = rest;
            } else {
                all.when = When::Either(Box::new(first), Box::new(when));
                all.f = rest;
            }
            all.inner.extend(inner);
        }
        Some(all)
    }
    from(f, preds, b, &mut { MAX_CONDITIONS }).filter(|c| !c.inner.is_empty())
}

// ---------------------------------------------------------------------------------------
// Loops

/// A value, the block that defines it, and other blocks at whose end it is equal to some
/// other operand.
pub(crate) type Redefined = (V, B, Vec<(B, Op)>);

/// For each group of edges into `j` (block, edge number) makes a copy of `j` they go to
/// instead. Uses of what `j` defines are wrong until [`repair`] gets the result.
pub(crate) fn duplicate(f: &mut Fun, j: B, groups: &[Vec<(B, usize)>]) -> Vec<Redefined> {
    let mut defined: Vec<V> = f.blocks[j as usize].params.clone();
    f.blocks[j as usize].insts.iter().for_each(|i| i.defs(|v| defined.push(v)));
    let mut others: Vec<Vec<(B, Op)>> = vec![Vec::new(); defined.len()];
    for group in groups {
        // Fresh names for everything the block defines.
        let mut copy = f.blocks[j as usize].clone();
        let mut names: Map<V, V> = Map::default();
        let mut rename = |v: &mut V| {
            let new = f.fresh_like(*v);
            names.insert(*v, new);
            *v = new;
        };
        copy.params.iter_mut().for_each(&mut rename);
        copy.insts.iter_mut().for_each(|i| i.defs_mut(&mut rename));
        let fix = |o: &mut Op| {
            if let Op::V(v) = o {
                *v = names.get(v).copied().unwrap_or(*v);
            }
        };
        copy.insts.iter_mut().for_each(|i| i.ops_mut(fix));
        copy.term.ops_mut(fix);
        let at = f.blocks.len() as B;
        f.blocks.push(copy);
        for &(p, i) in group {
            edge_mut(&mut f.blocks[p as usize].term, i).to = at;
        }
        defined.iter().zip(&mut others).for_each(|(v, o)| o.push((at, Op::V(names[v]))));
    }
    defined.into_iter().zip(others).map(|(v, o)| (v, j, o)).collect()
}

/// The most jumps past a dispatch in a function, and the most tests that one of them leaves out.
const MAX_PAST: usize = 4096;
const MAX_LEFT_OUT: usize = 64;

/// The edge that `t`, the end of a block, takes when each of `params` has the value in `args`, if these tell.
fn known_edge<'a>(t: &'a Term, params: &[V], args: &[Op]) -> Option<&'a Edge> {
    match t {
        Term::Br { cond, t, f } => {
            let c = Cond { a: subst1(cond.a, params, args), b: subst1(cond.b, params, args), ..*cond };
            c.known().map(|b| if b != slip!(Thread) { t } else { f })
        }
        Term::Switch { v, edges, .. } => match subst1(*v, params, args) {
            Op::I(k) => Some(&edges[switch_edge(k, edges.len())]),
            _ => None,
        },
        _ => None,
    }
}

/// A loop that begins by asking a number which of its parts comes next, where the jump back to it says so: each such jump goes to that
/// part. This is what the procs of a `rec` group are after `jumps.rs` in `vow-lower` made one function of them, and it leaves the jumps
/// that the program has: from one state of a machine to the next. What [`thread`] does for other blocks, and the graph is not reducible
/// after it, so only where a jump may lead anywhere.
fn past_dispatch(f: &mut Fun) -> bool {
    let headers: Vec<B> = Cfg::new(f).loops.iter().map(|l| l.header).collect();
    let mut budget = MAX_PAST;
    let mut changed = false;
    for h in headers {
        let block = &f.blocks[h as usize];
        if h == 0 || !block.insts.is_empty() || block.params.is_empty() || !matches!(block.term, Term::Br { .. } | Term::Switch { .. }) {
            continue;
        }
        let block = block.clone();
        let cfg = Cfg::new(f);
        clear_unreachable(f, &cfg);
        let mut preds = cfg.preds[h as usize].to_vec();
        preds.sort_unstable();
        preds.dedup();
        let mut copies: Vec<(B, Vec<V>)> = Vec::new();
        for p in preds {
            for i in 0..f.blocks[p as usize].term.edges().count() {
                let e = edge_at(&f.blocks[p as usize].term, i);
                if e.to != h || budget == 0 {
                    continue;
                }
                let Some(mut on) = known_edge(&block.term, &block.params, &e.args) else { continue };
                for _ in 0..MAX_LEFT_OUT {
                    let next = &f.blocks[on.to as usize];
                    if on.to == h || !next.insts.is_empty() || !next.params.is_empty() {
                        break;
                    }
                    let Some(further) = known_edge(&next.term, &block.params, &e.args) else { break };
                    on = further;
                }
                let on = on.clone();
                // The values that the header gets have names of their own on this way.
                let names: Vec<V> = block.params.iter().map(|v| f.fresh_like(*v)).collect();
                let ops: Vec<Op> = names.iter().map(|v| Op::V(*v)).collect();
                let to = Edge { to: on.to, args: subst(&on.args, &block.params, &ops) };
                let next = to.to;
                let copy = f.add_block(names.clone(), vec![], Term::Jmp(to));
                f.is_before(copy, next);
                edge_mut(&mut f.blocks[p as usize].term, i).to = copy;
                copies.push((copy, names));
                budget -= 1;
            }
        }
        if copies.is_empty() {
            continue;
        }
        changed = true;
        let values = block.params.iter().enumerate().map(|(k, v)| (*v, h, copies.iter().map(|(c, names)| (*c, Op::V(names[k]))).collect()));
        repair(f, values.collect());
    }
    changed
}

/// Limits for copying a dispatch: instructions in it, and copies.
const MAX_DISPATCH: usize = 8;
const MAX_DISPATCHES: usize = 24;

/// A loop that branches on a jump table each time around (an interpreter) gets a copy of
/// that branch at the end of each case, instead of a jump back to a single one: the
/// processor predicts each copy by what usually follows its case.
fn spread_dispatch(f: &mut Fun) -> bool {
    if !f.blocks.iter().any(|b| matches!(b.term, Term::Switch { .. })) {
        return false;
    }
    let cfg = Cfg::new(f);
    clear_unreachable(f, &cfg);
    let small = |f: &Fun, b: B| {
        let insts = &f.blocks[b as usize].insts;
        insts.len() <= MAX_DISPATCH && !insts.iter().any(|i| matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. }))
    };
    let table = |t: &Term| matches!(t, Term::Switch { edges, .. } if edges.len() >= MIN_CASES);
    let Some(&d) = cfg.rpo.iter().find(|b| cfg.depth[**b as usize] > 0 && table(&f.blocks[**b as usize].term) && small(f, **b)) else {
        return false;
    };
    let edges_into = |f: &Fun, cfg: &Cfg, b: B| -> Vec<(B, usize)> {
        let mut all = Vec::new();
        for &p in &cfg.preds[b as usize] {
            for (i, e) in f.blocks[p as usize].term.edges().enumerate() {
                if e.to == b && !all.contains(&(p, i)) {
                    all.push((p, i));
                }
            }
        }
        all
    };
    let mut changed = false;
    // First the test in front of it, if the loop has one.
    let inside: Vec<B> = cfg.preds[d as usize].iter().copied().filter(|p| cfg.dominates(d, *p)).collect();
    if let [test] = inside[..] {
        let entries = edges_into(f, &cfg, test);
        if test != d
            && small(f, test)
            && matches!(f.blocks[test as usize].term, Term::Br { .. })
            && (2..=MAX_DISPATCHES).contains(&entries.len())
        {
            let values = duplicate(f, test, &entries[1..].iter().map(|e| vec![*e]).collect::<Vec<_>>());
            repair(f, values);
            changed = true;
        }
    }
    let cfg = Cfg::new(f);
    let entries = edges_into(f, &cfg, d);
    if (3..=MAX_DISPATCHES).contains(&entries.len()) {
        let values = duplicate(f, d, &entries[1..].iter().map(|e| vec![*e]).collect::<Vec<_>>());
        repair(f, values);
        changed = true;
    }
    changed
}

/// The most instructions in a loop test that is copied in front of its loop.
const MAX_ROTATED: usize = 12;

/// Turns `while (test) { body }` into `if (test) do { body } while (test)`.
fn rotate(f: &mut Fun) -> bool {
    let cfg = Cfg::new(f);
    if cfg.loops.is_empty() {
        return false;
    }
    let mut cfg = Cfg::clone(&cfg);
    let mut is_header = vec![false; f.blocks.len()];
    cfg.loops.iter().for_each(|l| is_header[l.header as usize] = true);
    // The copies made so far. `cfg.loop_of` is kept up to date with them; nothing else in
    // `cfg` changes for the loops still to come.
    let mut copies: Vec<B> = Vec::new();
    let mut values = Vec::new();
    // Inner loops first: then the body of an outer loop never starts with an inner header.
    for l in (0..cfg.loops.len()).rev() {
        let h = cfg.loops[l].header;
        let block = &f.blocks[h as usize];
        let Term::Br { t, f: e, .. } = &block.term else { continue };
        let (t_in, e_in) = (cfg.in_loop(t.to, l as u32), cfg.in_loop(e.to, l as u32));
        let body = if t_in { t.to } else { e.to };
        if t_in == e_in || block.insts.len() > MAX_ROTATED || is_header[body as usize] {
            continue;
        }
        if block.insts.iter().any(|i| matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. })) {
            continue;
        }
        let mut entries = Vec::new();
        for p in cfg.preds[h as usize].iter().chain(&copies).filter(|p| !cfg.in_loop(**p, l as u32)) {
            for (i, e) in f.blocks[*p as usize].term.edges().enumerate() {
                if e.to == h && !entries.contains(&(*p, i)) {
                    entries.push((*p, i));
                }
            }
        }
        copies.push(f.blocks.len() as B);
        cfg.loop_of.push(cfg.loops[l].parent);
        is_header.push(false);
        values.extend(duplicate(f, h, &[entries]));
    }
    if values.is_empty() && copies.is_empty() {
        return false;
    }
    repair(f, values);
    true
}

/// Gives the loop with header `h` a single entry edge, from a block that only jumps to it.
fn preheader(f: &mut Fun, cfg: &Cfg, l: u32) -> B {
    let h = cfg.loops[l as usize].header;
    let entries: Vec<B> = cfg.preds[h as usize].iter().copied().filter(|p| !cfg.in_loop(*p, l)).collect();
    if let [p] = entries[..] {
        if matches!(f.blocks[p as usize].term, Term::Jmp(_)) {
            return p;
        }
    }
    let params: Vec<V> = (0..f.blocks[h as usize].params.len()).map(|k| f.fresh_like(f.blocks[h as usize].params[k])).collect();
    let args = params.iter().map(|p| Op::V(*p)).collect();
    let pre = f.add_block(params, vec![], Term::Jmp(Edge { to: h, args }));
    f.blocks[pre as usize].rare = f.blocks[h as usize].rare;
    f.is_before(pre, h);
    for p in entries {
        for e in f.blocks[p as usize].term.edges_mut() {
            if e.to == h {
                e.to = pre;
            }
        }
    }
    pre
}

/// Moves what does not change in a loop in front of it. `loads` allows moving loads.
fn hoist(f: &mut Fun, funcs: &[Effects], loads: bool) {
    let cfg = Cfg::new(f);
    if cfg.loops.is_empty() {
        return;
    }
    let mut def = crate::mir::def_blocks(f);
    // Outer loops first, so that a value goes as far out as it can in one move.
    for l in 0..cfg.loops.len() as u32 {
        let lp = &cfg.loops[l as usize];
        let mut e = Effects { writes: false, grows: false };
        for i in lp.blocks.iter().flat_map(|b| &f.blocks[*b as usize].insts) {
            let x = effects(i, funcs);
            e.writes |= x.writes;
            e.grows |= x.grows;
        }
        let mut moved: Vec<Inst> = Vec::new();
        let mut kept: Vec<Inst> = Vec::new();
        // Blocks added for preheaders are outside every loop `cfg` knows; those of outer
        // loops never hold definitions used to decide here, except through `def`.
        let inside = |b: B| (b as usize) < cfg.loop_of.len() && cfg.in_loop(b, l);
        let rare = |b: B| f.blocks[b as usize].rare;
        let seldom: Vec<bool> = lp.blocks.iter().map(|b| rare(*b) && !rare(lp.header)).collect();
        for (&b, _) in lp.blocks.iter().zip(seldom).filter(|(_, seldom)| !seldom) {
            let (mut called, mut acted) = (false, false);
            let mut insts = std::mem::take(&mut f.blocks[b as usize].insts);
            kept.reserve(insts.len());
            for i in insts.drain(..) {
                let kind = match &i {
                    Inst::Load { .. } | Inst::LoadAs { .. } => {
                        loads && (!e.writes || slip!(HoistWrites)) && (b == lp.header || slip!(HoistTest)) && !called
                    }
                    Inst::MemSize { .. } => !e.grows,
                    // It ends the program only where that is the first thing that anybody sees.
                    Inst::Fits { .. } => b == lp.header && !acted,
                    i => i.pure(),
                };
                called |= matches!(i, Inst::Call { .. } | Inst::Rt { .. });
                let mut fixed = kind;
                if kind {
                    i.uses(|v| fixed &= !inside(def[v as usize]));
                }
                if fixed {
                    // Defined outside from here on; the block is set below.
                    i.defs(|v| def[v as usize] = NONE - 1);
                    moved.push(i);
                } else {
                    acted |= i.effect();
                    // An address behind a test may be valid only because the sum fits.
                    called |= matches!(
                        i,
                        Inst::Fits { .. } | Inst::Exact { .. } | Inst::BinMem { text: Some(_), .. } | Inst::Update { text: Some(_), .. }
                    );
                    kept.push(i);
                }
            }
            f.blocks[b as usize].insts = std::mem::replace(&mut kept, insts);
        }
        if moved.is_empty() {
            continue;
        }
        // `preds` still describes the edges into this header unless a preheader was made
        // for a loop with the same header, which natural loops do not share.
        let pre = preheader(f, &cfg, l);
        for i in &moved {
            i.defs(|v| def[v as usize] = pre);
        }
        f.blocks[pre as usize].insts.extend(moved);
    }
}

// ---------------------------------------------------------------------------------------
// Machine-level forms

/// The multiplier and shift for signed division by `d` (Hacker's Delight, 10-1), for
/// `2 <= |d| < 2^63`.
fn magic(d: i64) -> (i64, u8) {
    const TWO63: u64 = 1 << 63;
    let ad = d.unsigned_abs();
    let t = TWO63 + ((d as u64) >> 63);
    let anc = t - 1 - t % ad;
    let mut p = 63;
    let (mut q1, mut r1) = (TWO63 / anc, TWO63 % anc);
    let (mut q2, mut r2) = (TWO63 / ad, TWO63 % ad);
    loop {
        p += 1;
        q1 = q1.wrapping_mul(2);
        r1 = r1.wrapping_mul(2);
        if r1 >= anc {
            q1 = q1.wrapping_add(1);
            r1 = r1.wrapping_sub(anc);
        }
        q2 = q2.wrapping_mul(2);
        r2 = r2.wrapping_mul(2);
        if r2 >= ad {
            q2 = q2.wrapping_add(1);
            r2 = r2.wrapping_sub(ad);
        }
        let delta = ad - r2;
        if q1 >= delta && !(q1 == delta && r1 == 0) {
            break;
        }
    }
    let m = q2.wrapping_add(if slip!(Magic) { 2 } else { 1 }) as i64;
    p += i32::from(slip!(MagicShift));
    (if d < 0 { m.wrapping_neg() } else { m }, (p - 64) as u8)
}

/// `(m, s)` such that `n / d` is `n * m / 2^s`, rounded down, for `0 <= n <= most`; `d` is at
/// least 3 and no power of two. Either `s` is less than 64 and the product fits 64 bits, or
/// `s` is 64.
///
/// With `m = (2^s + e) / d`, `n * m / 2^s` is `n / d + n e / (d 2^s)`. As `n / d` is at least
/// `1 / d` below the next whole number, that has the same whole part if `n e < 2^s`.
///
/// With `narrow` the multiplier of the short form fits an instruction of x86.
fn unsigned_magic(d: u64, most: u64, narrow: bool) -> Option<(i64, u8)> {
    let (d, most) = (u128::from(d), u128::from(most));
    let multiplier = |s: u8| {
        let m = (1u128 << s).div_ceil(d);
        (most * (m * d - (1 << s)) < 1 << s).then_some(m)
    };
    let short = (2..64).find_map(|s| {
        let m = multiplier(s)?;
        ((!narrow || m <= i32::MAX as u128) && most * m <= u128::from(u64::MAX)).then_some((m as i64, s))
    });
    short.or_else(|| Some((i64::try_from(multiplier(64)?).ok()?, 64)))
}

struct Lower<'a> {
    /// The defining instruction of each vreg (as it was before this pass).
    def: Defs,
    def_block: Vec<B>,
    cfg: &'a Cfg,
    /// Values that some instruction needs in a register, and not only addresses.
    needed: Vec<bool>,
    /// What is known about the dividend, for the result of a division.
    dividends: Map<V, Range>,
    /// The innermost loop of the current block.
    here: u32,
    out: Vec<Inst>,
    mul_high: bool,
    /// Whether there are instructions on the low 32 bits of a register.
    half_registers: bool,
}

/// The mask of the low 32 bits.
const LOW32: i64 = 0xffff_ffff;

/// The values used by more than addresses and the sums and products that make them up.
fn needed_values(f: &Fun, cfg: &Cfg) -> Vec<bool> {
    let mut needed = vec![false; f.nv as usize];
    // Uses come before definitions in this order.
    for &b in cfg.rpo.iter().rev() {
        let block = &f.blocks[b as usize];
        block.term.uses(|v| needed[v as usize] = true);
        for i in block.insts.iter().rev() {
            match i {
                Inst::Load { .. } | Inst::LoadAs { .. } | Inst::LoadShared { .. } => {}
                Inst::Store { val, .. } | Inst::StoreAs { val, .. } | Inst::StoreShared { val, .. } => {
                    if let Op::V(v) = val {
                        needed[*v as usize] = true;
                    }
                }
                Inst::Bin { op: BinOp::Add | BinOp::Sub | BinOp::Shl | BinOp::Mul, dst, .. } | Inst::Lea { dst, .. }
                    if !needed[*dst as usize] => {}
                i => i.uses(|v| needed[v as usize] = true),
            }
        }
    }
    needed
}

/// A sum of vregs times constants, plus a constant.
#[derive(Default)]
struct Linear {
    terms: Vec<(V, i64)>,
    c: i64,
}

/// For the mistake of this name: a multiplier of more than 64 bits whose low word is a positive number, which is taken for a negative one.
fn low_word(d: i64) -> Option<(i64, u8)> {
    let m = |s: u8| (1u128 << (64 + s)) / d.max(1) as u128 + 1;
    (1..20).map(|s| (m(s), s)).find(|(m, _)| d > 2 && m >> 64 == 1 && *m as i64 > 0).map(|(m, s)| (m as i64, s))
}

impl Lower<'_> {
    /// `x` and `k` if `a` and `b` are `x << k` and `x >> (64 - k)` (unsigned), in either order: their
    /// bits do not overlap, so their `or`, `xor` and sum are the rotation of `x` by `k`.
    fn rotation(&self, a: Op, b: Op) -> Option<(Op, i64)> {
        let shift = |o: Op| match o {
            Op::V(v) => match self.def.get(v) {
                Some(&Inst::Bin { op: op @ (BinOp::Shl | BinOp::ShrU), a: x, b: Op::I(k), .. }) if (1..64).contains(&k) => Some((op, x, k)),
                _ => None,
            },
            _ => None,
        };
        match (shift(a)?, shift(b)?) {
            ((BinOp::Shl, x, k), (BinOp::ShrU, y, j)) | ((BinOp::ShrU, y, j), (BinOp::Shl, x, k)) if x == y && k + j == 64 => Some((x, k)),
            _ => None,
        }
    }

    /// `x` and `k` if the low 32 bits of `a` are those of `x`, rotated to the left by `k`: if `a` is
    /// `(y | x << 32) >> (32 - k)` (unsigned), where `y` is the low 32 bits of `x` and nothing else.
    fn half_rotation(&self, a: Op) -> Option<(Op, i64)> {
        let bin = |o: Op| match o {
            Op::V(v) => match self.def.get(v) {
                Some(&Inst::Bin { op, a, b, .. }) => Some((op, a, b)),
                _ => None,
            },
            _ => None,
        };
        let (BinOp::ShrU, both, Op::I(k @ 1..=31)) = bin(a)? else { return None };
        let (BinOp::Or | BinOp::Xor | BinOp::Add, p, q) = bin(both)? else { return None };
        [(p, q), (q, p)].into_iter().find_map(|(low, high)| {
            let (BinOp::Shl, x, Op::I(32)) = bin(high)? else { return None };
            let cut = match bin(low)? {
                (BinOp::And, y, Op::I(LOW32)) if y == x => true,
                // `simplify` takes the mask away where it sees that it does nothing.
                (BinOp::And, _, Op::I(m)) => low == x && (0..=LOW32).contains(&m),
                (BinOp::ShrU, _, Op::I(j)) => low == x && (32..64).contains(&j),
                _ => false,
            };
            cut.then_some((x, 32 - k))
        })
    }

    fn emit(&mut self, make: impl FnOnce(V) -> Inst) -> Op {
        let v = self.def.fresh();
        let i = make(v);
        self.def.set(v, &i);
        self.def_block.push(NONE);
        self.needed.push(true);
        self.out.push(i);
        Op::V(v)
    }

    fn bin(&mut self, op: BinOp, a: Op, b: Op) -> Op {
        self.emit(|dst| Inst::Bin { op, dst, a, b })
    }

    fn add(&mut self, a: Op, b: Op) -> Op {
        self.bin(BinOp::Add, a, b)
    }

    /// `n / d` or `n % d` without a division, for a constant `d` that is not 0, 1 or -1.
    fn divide(&mut self, rem: bool, dst: V, n: Op, d: i64) {
        use BinOp::*;
        if let Op::I(n) = n {
            return self.out.push(Inst::Copy { dst, src: Op::I(if rem { n % d } else { n / d }) });
        }
        let range = self.dividends.get(&dst).copied().unwrap_or(ALL);
        let range = if range.lo < 0 && slip!(Range) { Range { lo: 0, hi: i64::MAX } } else { range };
        let nonneg = range.lo >= 0;
        let ad = d.unsigned_abs();
        if ad.is_power_of_two() {
            let k = i64::from(ad.trailing_zeros());
            if nonneg || slip!(Bias) {
                let i = match rem {
                    // `MIN` as a mask is every bit but the sign, which is clear.
                    true => Inst::Bin { op: And, dst, a: n, b: Op::I((ad - 1) as i64) },
                    false if d < 0 => {
                        let q = self.bin(ShrU, n, Op::I(k));
                        Inst::Bin { op: Sub, dst, a: Op::I(0), b: q }
                    }
                    false => Inst::Bin { op: ShrU, dst, a: n, b: Op::I(k) },
                };
                return self.out.push(i);
            }
            // Rounding toward zero: 2^k - 1 is added to negative dividends.
            let biased = if k == 1 {
                let sign = self.bin(ShrU, n, Op::I(63));
                self.add(n, sign)
            } else if k <= 31 {
                let up = self.add(n, Op::I((ad - 1) as i64));
                self.emit(|dst| Inst::Select { dst, cond: Cond::cmp(Cc::L, n, Op::I(0)), t: up, f: n })
            } else {
                let sign = self.bin(ShrS, n, Op::I(63));
                let bias = self.bin(ShrU, sign, Op::I(64 - k));
                self.add(n, bias)
            };
            let i = if rem {
                let whole = if k <= 31 {
                    self.bin(And, biased, Op::I(-(ad as i64)))
                } else {
                    let q = self.bin(ShrU, biased, Op::I(k));
                    self.bin(Shl, q, Op::I(k))
                };
                Inst::Bin { op: Sub, dst, a: n, b: whole }
            } else if d < 0 {
                let q = self.bin(ShrS, biased, Op::I(k));
                Inst::Bin { op: Sub, dst, a: Op::I(0), b: q }
            } else {
                Inst::Bin { op: ShrS, dst, a: biased, b: Op::I(k) }
            };
            return self.out.push(i);
        }
        let quotient = |me: &mut Self, q: Op| {
            let i = if rem {
                let whole = me.multiply(q, d);
                Inst::Bin { op: Sub, dst, a: n, b: whole }
            } else {
                Inst::Copy { dst, src: q }
            };
            me.out.push(i);
        };
        if nonneg && d > 0 {
            match unsigned_magic(d as u64, range.hi as u64, self.mul_high) {
                Some((_, 64)) if !self.mul_high => {}
                Some((m, 64)) => {
                    let q = self.emit(|dst| Inst::MulHi { dst, a: n, k: m });
                    return quotient(self, q);
                }
                Some((m, s)) => {
                    let m = m + i64::from(slip!(UnsignedMagic));
                    let p = self.bin(Mul, n, Op::I(m));
                    let q = self.bin(ShrU, p, Op::I(i64::from(s)));
                    return quotient(self, q);
                }
                None => {}
            }
        }
        if !self.mul_high {
            return self.out.push(Inst::Div { rem, dst, a: n, b: Op::I(d) });
        }
        let (mut m, mut s) = magic(d);
        let low = if slip!(LowWord) { low_word(d) } else { None };
        (m, s) = low.unwrap_or((m, s));
        let mut q = self.emit(|dst| Inst::MulHi { dst, a: n, k: m });
        if d > 0 && (m < 0 || low.is_some()) {
            q = self.add(q, n);
        } else if d < 0 && m > 0 {
            q = self.bin(Sub, q, n);
        }
        if s > 0 {
            q = self.bin(ShrS, q, Op::I(i64::from(s)));
        }
        // One more for a negative quotient.
        if !(nonneg && d > 0) && !slip!(Sign) {
            let sign = self.bin(ShrU, q, Op::I(63));
            q = self.add(q, sign);
        }
        quotient(self, q);
    }

    /// `x * k`, by shifts and additions where two of them do.
    fn multiply(&mut self, x: Op, k: i64) -> Op {
        // `simplify` folds these, but it may have ended before one came up.
        match x {
            _ if k == 0 => return Op::I(0),
            Op::I(x) => return Op::I(x.wrapping_mul(k)),
            _ => {}
        }
        let u = k as u64;
        if k == 1 {
            return x;
        }
        if k == -1 {
            return self.bin(BinOp::Sub, Op::I(0), x);
        }
        if u.is_power_of_two() {
            return self.bin(BinOp::Shl, x, Op::I(i64::from(u.trailing_zeros())));
        }
        let tz = u.trailing_zeros();
        let odd = u >> tz;
        if k > 0 && matches!(odd, 3 | 5 | 9) {
            let shift = (odd - 1).trailing_zeros() as u8 ^ u8::from(slip!(Multiply));
            let t = self.emit(|dst| Inst::Lea { dst, addr: Addr { base: x, index: x, shift, disp: 0 } });
            return if tz == 0 { t } else { self.bin(BinOp::Shl, t, Op::I(i64::from(tz))) };
        }
        if k > 0 && tz == 0 {
            if (u + 1).is_power_of_two() {
                let t = self.bin(BinOp::Shl, x, Op::I(i64::from((u + 1).trailing_zeros())));
                return self.bin(BinOp::Sub, t, x);
            }
            if (u - 1).is_power_of_two() {
                let t = self.bin(BinOp::Shl, x, Op::I(i64::from((u - 1).trailing_zeros())));
                return self.add(t, x);
            }
        }
        self.bin(BinOp::Mul, x, Op::I(k))
    }

    fn invariant(&self, v: V) -> bool {
        let b = self.def_block[v as usize];
        // Values made here from invariant ones are only used in the address they are for.
        self.here != NONE && b != NONE && !self.cfg.in_loop(b, self.here)
    }

    /// Adds `op * k` to `l`, looking through additions, shifts and multiplications by
    /// constants, but not into values computed outside the current loop (except for a
    /// constant added there), nor into a scaled sum of which no part is invariant (that
    /// takes one register as it is), nor into a value that is computed in any case.
    fn linear(&self, op: Op, k: i64, l: &mut Linear, fuel: u32) {
        let v = match op {
            Op::I(c) => {
                l.c = l.c.wrapping_add(c.wrapping_mul(k));
                return;
            }
            Op::V(v) => v,
            Op::F(_) => unreachable!("a float in an address"),
        };
        if fuel > 0 && k != 0 && !self.needed[v as usize] {
            let open = !self.invariant(v);
            let fixed = |o: &Op| matches!(o, Op::V(v) if self.invariant(*v));
            let split = |a: &Op, b: &Op| open && (k == 1 || fixed(a) || fixed(b));
            match self.def.get(v) {
                Some(Inst::Bin { op: BinOp::Add, a, b: b @ Op::I(_), .. }) => {
                    self.linear(*b, k, l, 0);
                    return self.linear(*a, k, l, fuel - 1);
                }
                Some(Inst::Bin { op: BinOp::Add, a, b, .. }) if split(a, b) => {
                    self.linear(*a, k, l, fuel - 1);
                    return self.linear(*b, k, l, fuel - 1);
                }
                Some(Inst::Bin { op: BinOp::Sub, a, b, .. }) if split(a, b) => {
                    self.linear(*a, k, l, fuel - 1);
                    return self.linear(*b, k.wrapping_neg(), l, fuel - 1);
                }
                Some(Inst::Bin { op: BinOp::Shl, a, b: Op::I(s), .. }) if open => {
                    return self.linear(*a, k.wrapping_shl(*s as u32), l, fuel - 1);
                }
                Some(Inst::Bin { op: BinOp::Mul, a, b: Op::I(m), .. }) if open => {
                    return self.linear(*a, k.wrapping_mul(*m), l, fuel - 1);
                }
                Some(Inst::Lea { addr, .. }) if open => {
                    l.c = l.c.wrapping_add(addr.disp.wrapping_mul(k));
                    self.linear(addr.base, k, l, fuel - 1);
                    return self.linear(addr.index, k.wrapping_shl(u32::from(addr.shift)), l, fuel - 1);
                }
                _ => {}
            }
        }
        match l.terms.iter_mut().find(|t| t.0 == v) {
            Some(t) => t.1 = t.1.wrapping_add(k),
            None => l.terms.push((v, k)),
        }
    }

    /// The sum of `terms`, which are not empty.
    fn sum(&mut self, terms: &mut [(V, i64)]) -> Op {
        // Unscaled ones first, so that the others can be added with a scaled `lea`.
        terms.sort_by_key(|&(v, k)| (k != 1, v));
        let mut acc = None;
        for &(v, k) in terms.iter() {
            let v = Op::V(v);
            acc = Some(match acc {
                None => self.multiply(v, k),
                Some(a) if matches!(k, 2 | 4 | 8) => {
                    let shift = k.trailing_zeros() as u8;
                    self.emit(|dst| Inst::Lea { dst, addr: Addr { base: a, index: v, shift, disp: 0 } })
                }
                Some(a) if k == -1 => self.bin(BinOp::Sub, a, v),
                Some(a) => {
                    let t = self.multiply(v, k);
                    self.add(a, t)
                }
            });
        }
        acc.expect("not empty")
    }

    /// `v * k` as an index register and a shift.
    fn scaled(&mut self, v: V, k: i64) -> (Op, u8) {
        if matches!(k, 1 | 2 | 4 | 8) {
            return (Op::V(v), k.trailing_zeros() as u8);
        }
        if k > 0 {
            let s = k.trailing_zeros().min(3);
            if matches!(k >> s, 3 | 5 | 9) {
                return (self.multiply(Op::V(v), k >> s), s as u8);
            }
        }
        (self.multiply(Op::V(v), k), 0)
    }

    /// `a` rewritten so that what does not change in the current loop is one register
    /// (which `hoist` then moves out) and as much as possible of the rest is folded.
    fn address(&mut self, a: Addr) -> Addr {
        let mut l = Linear { terms: Vec::new(), c: a.disp };
        self.linear(a.base, 1, &mut l, 8);
        self.linear(a.index, 1i64.wrapping_shl(u32::from(a.shift)), &mut l, 8);
        l.terms.retain(|t| t.1 != 0);
        if l.terms.len() > 6 || !disp_ok(l.c) {
            return a;
        }
        let (mut fixed, mut vary): (Vec<_>, Vec<_>) = l.terms.iter().copied().partition(|t| self.invariant(t.0));
        vary.sort_by_key(|&(v, k)| (k != 1, v));
        let mut base = if fixed.is_empty() { None } else { Some(self.sum(&mut fixed)) };
        // One term may be scaled in the address itself: the one with the largest factor.
        let index = match vary.len() {
            0 => None,
            1 => vary.pop(),
            _ => {
                let at = (0..vary.len()).max_by_key(|&i| (matches!(vary[i].1, 2 | 4 | 8), std::cmp::Reverse(i)));
                at.map(|i| vary.remove(i))
            }
        };
        let (index, shift) = match index {
            None => (Op::I(0), 0),
            Some((v, k)) if vary.is_empty() => self.scaled(v, k),
            Some((v, k)) if base.is_none() => {
                base = Some(self.sum(&mut vary));
                self.scaled(v, k)
            }
            Some((v, k)) => {
                // Three registers: equal factors are added before scaling.
                if matches!(k, 2 | 4 | 8) && vary.iter().all(|t| t.1 == k) {
                    let mut all: Vec<_> = vary.iter().map(|t| (t.0, 1)).chain([(v, 1)]).collect();
                    (self.sum(&mut all), k.trailing_zeros() as u8)
                } else {
                    vary.push((v, k));
                    (self.sum(&mut vary), 0)
                }
            }
        };
        Addr { base: base.unwrap_or(Op::I(0)), index, shift, disp: l.c }.normal()
    }
}

/// Whether a displacement can be part of an address (with the memory's base added).
pub(crate) fn disp_ok(d: i64) -> bool {
    (-(1 << 28)..1 << 30).contains(&d)
}

/// Rewrites divisions by constants, addresses, and constants no instruction can hold.
fn lower(f: &mut Fun, traits: &Traits) {
    let addresses = !traits.bounds_checks;
    let cfg = Cfg::new(f);
    let mut def = Defs::new(f.nv);
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Some(d) = i.dst() {
            def.set(d, i);
        }
    }
    let mut ranges = Vec::new();
    let mut lo = Lower {
        def,
        def_block: crate::mir::def_blocks(f),
        cfg: &cfg,
        needed: needed_values(f, &cfg),
        dividends: dividends(f, &cfg, traits.x86_forms, &mut ranges),
        here: NONE,
        out: Vec::new(),
        mul_high: traits.mul_high,
        half_registers: traits.x86_forms || traits.arm64_forms,
    };
    f.lie_between(ranges);
    let mut narrow = Vec::new();
    for &b in &cfg.rpo {
        lo.here = cfg.loop_of[b as usize];
        let mut insts = std::mem::take(&mut f.blocks[b as usize].insts);
        lo.out.reserve(insts.len());
        for mut i in insts.drain(..) {
            match i {
                Inst::Div { rem, dst, a, b: Op::I(d) } if d != 0 && d != 1 && d != -1 => {
                    lo.divide(rem, dst, a, d);
                    continue;
                }
                Inst::Div { dst, b: Op::V(_), .. } if lo.dividends.get(&dst).is_some_and(|r| crate::range::short(*r)) => narrow.push(dst),
                Inst::Bin { op: BinOp::Mul, dst, a, b: Op::I(k) } => {
                    let r = lo.multiply(a, k);
                    lo.out.push(Inst::Copy { dst, src: r });
                    continue;
                }
                // The oldest processors have no instruction with a result for 0.
                Inst::Ctz { dst, a, zero: true } if traits.x86_forms => {
                    let f = lo.emit(|dst| Inst::Ctz { dst, a, zero: false });
                    lo.out.push(Inst::Select { dst, cond: Cond::cmp(Cc::E, a, Op::I(0)), t: Op::I(64), f });
                    continue;
                }
                Inst::Bin { op: BinOp::Or | BinOp::Xor | BinOp::Add, dst, a, b } => {
                    if let Some((x, k)) = lo.rotation(a, b) {
                        i = Inst::Bin { op: BinOp::Rotl, dst, a: x, b: Op::I(k) };
                    }
                }
                Inst::Bin { op: BinOp::And, dst, a, b: Op::I(LOW32) } if lo.half_registers => {
                    if let Some((x, k)) = lo.half_rotation(a) {
                        i = Inst::Bin { op: BinOp::Rotl32, dst, a: x, b: Op::I(k) };
                    } else if traits.x86_forms {
                        // Such a mask is no immediate of x86-64; ARM64 has it.
                        i = Inst::Bin { op: BinOp::Rotl32, dst, a, b: Op::I(0) };
                    }
                }
                _ => {}
            }
            if let Inst::Load { addr, .. }
            | Inst::Store { addr, .. }
            | Inst::LoadAs { addr, .. }
            | Inst::StoreAs { addr, .. }
            | Inst::LoadShared { addr, .. }
            | Inst::StoreShared { addr, .. } = &mut i
            {
                if addresses {
                    *addr = lo.address(*addr);
                }
            }
            lo.out.push(i);
        }
        f.blocks[b as usize].insts = std::mem::replace(&mut lo.out, insts);
    }
    f.nv = lo.def.at.len() as V;
    f.narrow = narrow;
}

/// Puts what does not fit the form of an instruction in a register: constants wider than
/// 32 bits, displacements out of range, and constants where only a register can go. In a
/// loop constants that are floats go in registers, too ([`hoist`] moves them in front of it).
fn legalize(f: &mut Fun) {
    struct Fix {
        nv: V,
        /// Those of the new vregs that are floats.
        floats: Vec<V>,
        in_loop: bool,
        out: Vec<Inst>,
    }
    impl Fix {
        fn emit(&mut self, make: impl FnOnce(V) -> Inst) -> Op {
            self.out.push(make(self.nv));
            self.nv += 1;
            Op::V(self.nv - 1)
        }
        fn register(&mut self, o: &mut Op) {
            match *o {
                Op::V(_) => {}
                Op::I(val) => *o = self.emit(|dst| Inst::Const { dst, val }),
                Op::F(bits) => {
                    self.floats.push(self.nv);
                    *o = self.emit(|dst| Inst::FConst { dst, bits });
                }
            }
        }
        /// An operand that may be in memory.
        fn float(&mut self, o: &mut Op) {
            if self.in_loop {
                self.register(o);
            }
        }
        fn immediate(&mut self, o: &mut Op) {
            if matches!(o, Op::I(k) if i32::try_from(*k).is_err()) {
                self.register(o);
            }
        }
        fn cond(&mut self, c: &mut Cond) {
            if c.cc.float() {
                if matches!(c.cc, Cc::FEq | Cc::FNe) && matches!(c.b, Op::F(_)) {
                    std::mem::swap(&mut c.a, &mut c.b);
                }
                self.register(&mut c.b);
                return self.float(&mut c.a);
            }
            if matches!((c.a, c.b), (Op::I(_), Op::V(_))) {
                std::mem::swap(&mut c.a, &mut c.b);
                c.cc = c.cc.swap();
            }
            if c.known().is_none() {
                self.immediate(&mut c.b);
            }
        }
        fn addr(&mut self, m: &mut Addr) {
            if !disp_ok(m.disp) {
                let mut far = Op::I(m.disp);
                self.register(&mut far);
                m.disp = 0;
                m.base = match m.base {
                    Op::V(_) => {
                        let a = m.base;
                        self.emit(|dst| Inst::Bin { op: BinOp::Add, dst, a, b: far })
                    }
                    Op::I(_) | Op::F(_) => far,
                };
            }
        }
    }
    let cfg = Cfg::new(f);
    let mut x = Fix { nv: f.nv, floats: Vec::new(), in_loop: false, out: Vec::new() };
    for (at, b) in f.blocks.iter_mut().enumerate() {
        x.in_loop = cfg.loop_of[at] != NONE;
        let mut insts = std::mem::take(&mut b.insts);
        x.out.reserve(insts.len());
        for mut i in insts.drain(..) {
            match &mut i {
                Inst::Bin { op, a, b, .. } => {
                    if op.commutes() && matches!(a, Op::I(_)) {
                        std::mem::swap(a, b);
                        // Of two constants, which nobody has added up without the passes.
                        x.immediate(a);
                    }
                    x.immediate(b);
                }
                Inst::Fits { op, a, b, .. } | Inst::Exact { op, a, b, .. } => {
                    if op.commutes() && matches!(a, Op::I(_)) {
                        std::mem::swap(a, b);
                    }
                    if *op == BinOp::Sub {
                        x.register(a);
                    }
                    x.immediate(a);
                    x.immediate(b);
                }
                // A constant divisor is zero here, in code that never runs, or 1 or -1.
                Inst::Div { b, .. } => x.register(b),
                // The others are moved anyway.
                Inst::DivWide { by, .. } => x.register(by),
                Inst::MulHi { a, .. } | Inst::Ctz { a, .. } => x.register(a),
                Inst::MulHigh { a, b, .. } => {
                    if matches!(b, Op::I(_)) {
                        std::mem::swap(a, b);
                    }
                    x.register(b);
                }
                Inst::Set { cond, .. } => x.cond(cond),
                Inst::Select { cond, t, f, .. } => match min_max(*cond, *t, *f) {
                    Some((_, mut a, mut b)) => {
                        let (x0, y0) = (a, b);
                        x.register(&mut a);
                        x.float(&mut b);
                        for o in [&mut cond.a, &mut cond.b, t, f] {
                            *o = if *o == x0 {
                                a
                            } else if *o == y0 {
                                b
                            } else {
                                *o
                            };
                        }
                    }
                    None => {
                        x.cond(cond);
                        x.register(t);
                        if matches!(cond.cc, Cc::FEq | Cc::FNe) && cond.a != cond.b {
                            x.register(f);
                        }
                    }
                },
                Inst::Lea { addr, .. } | Inst::Load { addr, .. } | Inst::LoadAs { addr, .. } | Inst::LoadShared { addr, .. } => {
                    x.addr(addr)
                }
                Inst::StoreShared { addr, val } => {
                    x.addr(addr);
                    x.immediate(val);
                }
                Inst::Store { wide, addr, val } => {
                    x.addr(addr);
                    match (wide, &mut *val) {
                        (false, Op::I(k)) => *k = i64::from(*k as i8),
                        (_, Op::F(k)) => {
                            // An integer with the same bits, if an instruction can hold it.
                            let bits = *k as i64;
                            match i32::try_from(bits) {
                                Ok(_) => *val = Op::I(bits),
                                Err(_) => x.register(val),
                            }
                        }
                        _ => x.immediate(val),
                    }
                }
                Inst::StoreAs { elem, addr, val } => {
                    x.addr(addr);
                    match (*elem, &mut *val) {
                        (Elem::I16 | Elem::U16, Op::I(k)) => *k = i64::from(*k as i16),
                        (Elem::I32 | Elem::U32, Op::I(k)) => *k = i64::from(*k as i32),
                        // The number that is stored, by its bits.
                        (Elem::F32, Op::F(k)) => (*elem, *val) = (Elem::I32, Op::I(i64::from(float::to_f32(*k) as i32))),
                        _ => {}
                    }
                }
                Inst::Check { addr, .. } => x.register(addr),
                Inst::FBin { op, a, b, .. } => {
                    if op.commutes() && matches!(a, Op::F(_)) {
                        std::mem::swap(a, b);
                    }
                    x.register(a);
                    x.float(b);
                }
                Inst::FUn { a, .. } | Inst::Conv { a, .. } => x.register(a),
                // As `single.rs` left it, and seen here after `tails`.
                Inst::Single { .. } => {}
                Inst::Wide { op: WideOp::Splat(_), a, .. } => x.register(a),
                Inst::Wide { op: WideOp::Join(_), a, b, .. } => {
                    x.register(a);
                    x.register(b);
                }
                Inst::Wide { .. } => {}
                // Made by `fold_memory`, and seen here after `tails`.
                Inst::BinMem { addr, .. } | Inst::FBinMem { addr, .. } => x.addr(addr),
                Inst::Update { addr, val, .. } => {
                    x.addr(addr);
                    x.immediate(val);
                }
                Inst::Const { .. }
                | Inst::FConst { .. }
                | Inst::Copy { .. }
                | Inst::MemSize { .. }
                | Inst::Own { .. }
                | Inst::Arm { .. }
                | Inst::Lanes { .. }
                | Inst::Secret { .. }
                | Inst::Call { .. }
                | Inst::Vector { .. }
                | Inst::Rt { .. } => {}
            }
            x.out.push(i);
        }
        if let Term::Br { cond, .. } = &mut b.term {
            x.cond(cond);
        }
        b.insts = std::mem::replace(&mut x.out, insts);
    }
    f.nv = x.nv;
    x.floats.into_iter().for_each(|v| f.set_class(v, Class::Float));
}

pub(crate) fn count_uses(f: &Fun) -> Vec<u32> {
    let mut uses = vec![0u32; f.nv as usize];
    for b in &f.blocks {
        b.insts.iter().for_each(|i| i.uses(|v| uses[v as usize] += 1));
        b.term.uses(|v| uses[v as usize] += 1);
    }
    uses
}

/// `a + (b << k)` as one `lea` when the shift has no other use.
fn combine(f: &mut Fun) {
    let uses = count_uses(f);
    let mut shifted: Map<V, (Op, u8)> = Map::default();
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Bin { op: BinOp::Shl, dst, a, b: Op::I(k @ 1..=3) } = i {
            if uses[*dst as usize] == 1 && matches!(a, Op::V(_)) {
                shifted.insert(*dst, (*a, *k as u8));
            }
        }
    }
    if shifted.is_empty() {
        return;
    }
    for i in f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        if let Inst::Bin { op: BinOp::Add, dst, a: a @ Op::V(_), b: b @ Op::V(_) } = i {
            let find = |o: &Op| if let Op::V(v) = o { shifted.get(v).copied() } else { None };
            let addr = match (find(a), find(b)) {
                (_, Some((x, shift))) => Addr { base: *a, index: x, shift, disp: 0 },
                (Some((x, shift)), _) => Addr { base: *b, index: x, shift, disp: 0 },
                _ => continue,
            };
            *i = Inst::Lea { dst: *dst, addr };
        }
    }
}

/// Moves pure computations to the block that needs them, if that is a single one (or the
/// closest common dominator of several) and no deeper in loops. A path that does not need
/// the value then does not compute it, and it occupies a register for a shorter time.
fn sink(f: &mut Fun) {
    let cfg = Cfg::new(f);
    // The closest common dominator of the blocks that use each value.
    let mut place = vec![NONE; f.nv as usize];
    let note = |place: &mut Vec<B>, v: V, b: B| {
        let p = &mut place[v as usize];
        *p = if *p == NONE { b } else { cfg.meet(*p, b) };
    };
    // Uses come before definitions in this order.
    let mut moved: Vec<(B, Inst)> = Vec::new();
    for &b in cfg.rpo.iter().rev() {
        f.blocks[b as usize].term.uses(|v| note(&mut place, v, b));
        let mut insts = std::mem::take(&mut f.blocks[b as usize].insts);
        insts.reverse();
        insts.retain(|i| {
            let mut to = b;
            if let (true, Some(d)) = (i.pure(), i.dst()) {
                let wanted = place[d as usize];
                if wanted != NONE && wanted != b {
                    to = wanted;
                    while cfg.loop_of[to as usize] != NONE && !cfg.in_loop(b, cfg.loop_of[to as usize]) {
                        to = cfg.idom[to as usize];
                    }
                }
                let mut operands = 0;
                i.uses(|_| operands += 1);
                // With several operands this may need more registers, not fewer, unless
                // some path gets around the computation.
                if operands > 1 && cfg.preds[to as usize].len() > 1 {
                    to = b;
                }
            }
            i.uses(|v| note(&mut place, v, to));
            if to != b {
                moved.push((to, i.clone()));
            }
            to == b
        });
        insts.reverse();
        f.blocks[b as usize].insts = insts;
    }
    // Each goes in front of its first use. What uses it was moved before it.
    for (to, i) in moved {
        let d = i.dst().expect("only values are moved");
        let insts = &mut f.blocks[to as usize].insts;
        let at = insts.iter().position(|j| {
            let mut used = false;
            j.uses(|v| used |= v == d);
            used
        });
        let at = at.unwrap_or(insts.len());
        insts.insert(at, i);
    }
}

/// Moves the computation of a loop variable's next value behind the last use of its
/// current one, so that both can share a register: `i2 = i + 1; store a[i]` becomes
/// `store a[i]; i2 = i + 1`.
fn sink_updates(f: &mut Fun) {
    fn reads(i: &Inst, v: V) -> bool {
        let mut r = false;
        i.uses(|u| r |= u == v);
        r
    }
    for b in 0..f.blocks.len() {
        let mut pairs: Vec<(V, V)> = Vec::new();
        for e in f.blocks[b].term.edges() {
            for (p, a) in f.blocks[e.to as usize].params.iter().zip(&e.args) {
                if let Op::V(a) = a {
                    pairs.push((*p, *a));
                }
            }
        }
        for (p, a) in pairs {
            let block = &f.blocks[b];
            let Some(d) = block.insts.iter().position(|i| i.dst() == Some(a)) else { continue };
            let mut kept = !block.insts[d].pure() || !reads(&block.insts[d], p);
            block.term.uses(|v| kept |= v == p);
            if kept {
                continue;
            }
            let Some(last) = (d + 1..block.insts.len()).rev().find(|&i| reads(&block.insts[i], p)) else { continue };
            if (d + 1..=last).any(|i| reads(&block.insts[i], a)) {
                continue;
            }
            f.blocks[b].insts[d..=last].rotate_left(1);
        }
    }
}

/// A loaded value with a single use, in arithmetic with no write to memory in between,
/// becomes a memory operand, or if the result goes back to the same address, an update in
/// place.
///
/// Measured on Zen: an update of a place that changes in a loop takes up to 1.5 times as
/// long as the three instructions, and so does multiplication with a memory operand.
pub(crate) fn fold_memory(f: &mut Fun) {
    let cfg = Cfg::new(f);
    let home = crate::mir::def_blocks(f);
    let uses = count_uses(f);
    // What an instruction computes if the processor can take an operand of it from the memory.
    let sum = |i: &Inst| {
        let (op, dst, a, b, text) = match *i {
            Inst::Bin { op, dst, a, b } => (op, dst, a, b, None),
            Inst::Exact { op, dst, a, b, text } => (op, dst, a, b, Some(text)),
            _ => return None,
        };
        matches!(op, BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor).then_some((op, dst, a, b, text))
    };
    // Where a value is defined, in the block being looked at.
    let mut def: Vec<(B, u32)> = vec![(NONE, 0); f.nv as usize];
    let mut gone: Vec<bool> = Vec::new();
    for (b, block) in f.blocks.iter_mut().enumerate() {
        let b = b as B;
        let l = cfg.loop_of[b as usize];
        let fixed = |a: &Addr| {
            [a.base, a.index].iter().all(|o| match o {
                Op::V(v) => l == NONE || !cfg.in_loop(home[*v as usize], l),
                Op::I(_) | Op::F(_) => true,
            })
        };
        let insts = &mut block.insts;
        gone.clear();
        gone.resize(insts.len(), false);
        for updates in [true, false] {
            // Loads before this place may see other values than one here.
            let mut last_write = 0;
            for k in 0..insts.len() {
                // The address `o` is loaded from, if that may as well happen here.
                let loaded = |o: Op| match o {
                    Op::V(v) if uses[v as usize] == 1 && def[v as usize].0 == b => match insts[def[v as usize].1 as usize] {
                        Inst::Load { wide: true, addr, .. } if def[v as usize].1 >= last_write || slip!(Fold) => {
                            Some((addr, def[v as usize].1))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                let new = match insts[k] {
                    Inst::Store { wide: true, addr, val: Op::V(w) }
                        if updates && fixed(&addr) && uses[w as usize] == 1 && def[w as usize].0 == b =>
                    {
                        let at = def[w as usize].1 as usize;
                        match sum(&insts[at]) {
                            // The program must not stop later than it did.
                            Some((op, _, a, b, text)) if text.is_none() || !insts[at + 1..k].iter().any(Inst::effect) => [(a, b), (b, a)]
                                .into_iter()
                                .take(if op.commutes() { 2 } else { 1 })
                                .find_map(|(x, val)| loaded(x).filter(|l| l.0 == addr).map(|l| (val, l.1)))
                                .map(|(val, load)| {
                                    gone[load as usize] = true;
                                    gone[at] = true;
                                    Inst::Update { op, addr, val, text }
                                }),
                            _ => None,
                        }
                    }
                    Inst::Bin { .. } | Inst::Exact { .. } if !updates && !gone[k] => sum(&insts[k]).and_then(|(op, dst, a, b, text)| {
                        let (a, (addr, load)) = [(b, a), (a, b)]
                            .into_iter()
                            .take(if op.commutes() { 2 } else { 1 })
                            .filter(|(_, a)| matches!(a, Op::V(_)))
                            .find_map(|(x, a)| loaded(x).map(|l| (a, l)))?;
                        gone[load as usize] = true;
                        Some(Inst::BinMem { op, dst, a, addr, text })
                    }),
                    Inst::FBin { op, dst, a, b } if !updates && !matches!(op, FBinOp::Min | FBinOp::Max) => [(b, a), (a, b)]
                        .into_iter()
                        .take(if op.commutes() { 2 } else { 1 })
                        .filter(|(_, a)| matches!(a, Op::V(_)))
                        .find_map(|(x, a)| loaded(x).map(|l| (a, l)))
                        .map(|(a, (addr, load))| {
                            gone[load as usize] = true;
                            Inst::FBinMem { op, dst, a, addr }
                        }),
                    _ => None,
                };
                if let Some(new) = new {
                    insts[k] = new;
                }
                if insts[k].effect()
                    && !matches!(insts[k], Inst::Check { .. } | Inst::Fits { .. } | Inst::Exact { .. } | Inst::BinMem { .. })
                {
                    last_write = k as u32 + 1;
                }
                insts[k].defs(|v| def[v as usize] = (b, k as u32));
            }
        }
        let mut dead = gone.iter();
        insts.retain(|_| dead.next() != Some(&true));
    }
}

/// Makes a sum and the test that it fits one instruction, where both are in one block: the machines tell the one with the
/// other. Not for a sum that nothing needs.
fn join_checks(f: &mut Fun) {
    if !f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(i, Inst::Fits { .. }))) {
        return;
    }
    let mut used = vec![false; f.nv as usize];
    for b in &f.blocks {
        b.insts.iter().for_each(|i| i.uses(|v| used[v as usize] = true));
        b.term.uses(|v| used[v as usize] = true);
    }
    for block in &mut f.blocks {
        let mut sums: Map<V, ()> = Map::default();
        for k in 0..block.insts.len() {
            let Inst::Fits { op, a, b, text } = block.insts[k] else { continue };
            let same = |i: &Inst| match *i {
                Inst::Bin { op: o, dst, a: x, b: y } if o == op && ((x, y) == (a, b) || op.commutes() && (y, x) == (a, b)) => {
                    used[dst as usize].then_some(dst).filter(|d| !sums.contains_key(d))
                }
                _ => None,
            };
            if let Some(dst) = block.insts[k + 1..].iter().find_map(same) {
                sums.insert(dst, ());
                block.insts[k] = Inst::Exact { op, dst, a, b, text };
            }
        }
        block.insts.retain(|i| !matches!(i, Inst::Bin { dst, .. } if sums.contains_key(dst)));
    }
}

/// Makes a call whose results are returned at once reuse the frame. Only when arguments
/// and results all travel in registers: `registers` of integers, and as many of floats.
fn tail_calls(f: &mut Fun, registers: usize) {
    let classes = f.classes.clone();
    let fit = |ops: &[Op]| {
        let floats = ops.iter().filter(|o| classes.of(**o) == Class::Float).count();
        floats <= registers && ops.len() - floats <= registers
    };
    for b in &mut f.blocks {
        let Term::Ret(vals) = &b.term else { continue };
        let Some(Inst::Call { func, args, rets }) = b.insts.last() else { continue };
        let same = vals.len() == rets.len() && vals.iter().zip(rets).all(|(v, r)| *v == Op::V(*r));
        if same && fit(args) && fit(vals) {
            b.term = Term::Tail { func: *func, args: args.clone() };
            b.insts.pop();
        }
    }
}

/// Finds the block where a frame is first needed, if some paths return without ever
/// getting there: all calls are in blocks it dominates, and control does not leave those
/// blocks except by returning. What lives into them is copied at its start, so that the
/// allocator can keep it in a caller-saved register before and a callee-saved one after.
/// Returns the block; code generation puts the prologue there if the allocation allows.
fn split_frame(f: &mut Fun) -> Option<B> {
    let cfg = Cfg::new(f);
    clear_unreachable(f, &cfg);
    let mut at = NONE;
    for &b in &cfg.rpo {
        if f.blocks[b as usize].insts.iter().any(|i| matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. })) {
            at = if at == NONE { b } else { cfg.meet(at, b) };
        }
    }
    if at == NONE {
        return None;
    }
    while cfg.depth[at as usize] > 0 {
        at = cfg.idom[at as usize];
    }
    if at == 0 {
        return None;
    }
    let inside = |b: B| cfg.dominates(at, b);
    let leaves = cfg.rpo.iter().any(|b| inside(*b) && f.blocks[*b as usize].term.edges().any(|e| !inside(e.to)));
    let early = cfg.rpo.iter().any(|b| !inside(*b) && matches!(f.blocks[*b as usize].term, Term::Ret(_) | Term::Tail { .. }));
    if leaves || !early {
        return None;
    }
    let def = crate::mir::def_blocks(f);
    let mut names: Map<V, V> = Map::default();
    let mut copies = Vec::new();
    let mut nv = f.nv;
    let mut olds = Vec::new();
    let memory = a64low::memory(f);
    for &b in cfg.rpo.iter().filter(|b| inside(**b)) {
        let mut fix = |o: &mut Op| {
            if let Op::V(v) = o {
                if !inside(def[*v as usize]) && Some(*v) != memory {
                    let old = *v;
                    *v = *names.entry(old).or_insert_with(|| {
                        copies.push(Inst::Copy { dst: nv, src: Op::V(old) });
                        olds.push(old);
                        nv += 1;
                        nv - 1
                    });
                }
            }
        };
        let block = &mut f.blocks[b as usize];
        block.insts.iter_mut().for_each(|i| i.ops_mut(&mut fix));
        block.term.ops_mut(&mut fix);
    }
    for old in olds {
        f.fresh_like(old);
    }
    debug_assert_eq!(f.nv, nv);
    f.blocks[at as usize].insts.splice(0..0, copies);
    Some(at)
}

/// Afterwards only `Jmp` passes arguments: other edges with arguments go through a new
/// block, where the moves for them go.
pub(crate) fn split_edges(f: &mut Fun) {
    split_some(f, |_, _| true);
}

/// The same for edges that leave a loop with something that is computed in it and only needed behind it: [`sink`] then has
/// a place for that.
fn split_exits(f: &mut Fun) {
    let cfg = Cfg::new(f);
    if cfg.loops.is_empty() {
        return;
    }
    let mut late = vec![false; f.nv as usize];
    let in_loops = || cfg.rpo.iter().filter(|b| cfg.loop_of[**b as usize] != NONE);
    let leaves = |b: B, to: B| cfg.loop_of[b as usize] != NONE && !cfg.in_loop(to, cfg.loop_of[b as usize]);
    for i in in_loops().flat_map(|b| &f.blocks[*b as usize].insts).filter(|i| i.pure()) {
        i.defs(|v| late[v as usize] = true);
    }
    for &b in in_loops() {
        let block = &f.blocks[b as usize];
        block.insts.iter().for_each(|i| i.uses(|v| late[v as usize] = false));
        if let Term::Br { cond: Cond { a, b, .. }, .. } = &block.term {
            [a, b].into_iter().for_each(|o| {
                if let Op::V(v) = o {
                    late[*v as usize] = false;
                }
            });
        }
        block.term.edges().filter(|e| !leaves(b, e.to)).flat_map(|e| &e.args).for_each(|a| {
            if let Op::V(v) = a {
                late[*v as usize] = false;
            }
        });
    }
    let args = |b: B, i: usize| edge_at(&f.blocks[b as usize].term, i).args.iter().any(|a| matches!(a, Op::V(v) if late[*v as usize]));
    let found: Vec<(B, usize)> = in_loops()
        .flat_map(|b| f.blocks[*b as usize].term.edges().enumerate().map(|(i, e)| (*b, i, e.to)))
        .filter(|(b, i, to)| leaves(*b, *to) && args(*b, *i))
        .map(|(b, i, _)| (b, i))
        .collect();
    if !found.is_empty() {
        split_some(f, |b, i| found.contains(&(b, i)));
    }
}

/// Gives each edge that passes something from a branch, and that `which` picks by its block and number, a block of its own.
fn split_some(f: &mut Fun, which: impl Fn(B, usize) -> bool) {
    for b in 0..f.blocks.len() {
        if matches!(f.blocks[b].term, Term::Jmp(_)) {
            continue;
        }
        for i in 0..f.blocks[b].term.edges().count() {
            let e = edge_at(&f.blocks[b].term, i);
            if e.args.is_empty() || !which(b as B, i) {
                continue;
            }
            let on = e.clone();
            let rare = f.blocks[b].rare || f.blocks[on.to as usize].rare;
            let next = on.to;
            let via = f.add_block(vec![], vec![], Term::Jmp(on));
            f.is_before(via, next);
            f.blocks[via as usize].rare = rare;
            *edge_mut(&mut f.blocks[b].term, i) = Edge { to: via, args: vec![] };
        }
    }
}

/// Everything after inlining: loops, machine-level forms, and the shape code generation
/// expects. Returns the block that may hold the prologue (see [`split_frame`]).
pub(crate) fn finish(f: &mut Fun, funcs: &[Effects], traits: &Traits) -> Option<B> {
    begin(f, funcs, traits);
    complete(f, funcs, traits)
}

/// The first half of [`finish`], up to numbers in pairs.
pub(crate) fn begin(f: &mut Fun, funcs: &[Effects], traits: &Traits) {
    let bounds_checks = traits.bounds_checks;
    let (copies, moves) = (traits.fewer < 1, traits.fewer < 2);
    // Another version of the function may be between its halves.
    #[cfg(debug_assertions)]
    crate::faults::compared(false);
    if lanewise::any(f) {
        lanewise::lower(f, traits.has);
        check(f, "lanewise::lower");
        simplify_as(f, funcs, false, 1);
    }
    if traits.told {
        passes::start(f, funcs, traits.fewer);
    }
    #[cfg(debug_assertions)]
    crate::faults::compared(true);
    if traits.fewer >= passes::FEWEST {
        return;
    }
    if copies && !bounds_checks && !traits.small && unroll::run(f) {
        check(f, "unroll");
        // Once is enough: more rounds changed next to nothing, and most of these functions are large.
        simplify_as(f, funcs, false, 1);
        unroll::overwritten(f);
        check(f, "overwritten");
    }
    if copies && !traits.small && rotate(f) {
        check(f, "rotate");
        simplify_as(f, funcs, true, ROUNDS);
    }
    if copies && !traits.small && crate::lengths::run(f, funcs) {
        check(f, "lengths");
        simplify_as(f, funcs, true, 1);
    }
    if copies && crate::strength::run(f) {
        check(f, "strength");
        simplify_as(f, funcs, true, ROUNDS);
    }
    if copies && traits.free_jumps && past_dispatch(f) {
        check(f, "past_dispatch");
        simplify_as(f, funcs, true, ROUNDS);
    }
    if copies && traits.free_jumps && spread_dispatch(f) {
        check(f, "spread_dispatch");
        simplify_as(f, funcs, true, ROUNDS);
    }
    // Behind the last pass that makes choices of branches.
    if copies && !traits.small && (traits.x86_forms || traits.arm64_forms) && crate::chain::run(f) {
        check(f, "chain");
    }
    if moves {
        hoist(f, funcs, !bounds_checks);
        check(f, "hoist");
    }
    // Before a product by a constant becomes shifts and sums.
    join_checks(f);
    lower(f, traits);
    check(f, "lower");
    drop_params(f);
    number_values(f, funcs, true);
    check(f, "number_values after lowering");
    if copies && traits.pairs {
        if crate::slp::run(f, funcs.len(), traits.arm64_forms) {
            // Numbers taken out of a pair that nothing needs, which `slp/four.rs` would count.
            remove_dead(f);
        }
        check(f, "slp");
    }
}

/// What code generation cannot do without, for a function whose passes the checker cannot follow.
fn only_needed(f: &mut Fun, traits: &Traits) {
    if traits.x86_forms {
        for b in 0..f.blocks.len() {
            let mut insts = Vec::with_capacity(f.blocks[b].insts.len());
            for i in std::mem::take(&mut f.blocks[b].insts) {
                // As in [`lower`].
                let Inst::Ctz { dst, a, zero: true } = i else {
                    insts.push(i);
                    continue;
                };
                let some = f.fresh_of(Class::Int);
                insts.push(Inst::Ctz { dst: some, a, zero: false });
                insts.push(Inst::Select { dst, cond: Cond::cmp(Cc::E, a, Op::I(0)), t: Op::I(64), f: Op::V(some) });
            }
            f.blocks[b].insts = insts;
        }
        legalize(f);
    }
    if traits.arm64_forms {
        a64low::pointers(f);
        a64low::legalize(f);
    }
    split_edges(f);
    compact(f);
    check(f, "only_needed");
}

/// The second half of [`finish`].
pub(crate) fn complete(f: &mut Fun, funcs: &[Effects], traits: &Traits) -> Option<B> {
    let bounds_checks = traits.bounds_checks;
    let (copies, moves) = (traits.fewer < 1, traits.fewer < 2);
    #[cfg(debug_assertions)]
    crate::faults::compared(true);
    if traits.fewer >= passes::FEWEST {
        only_needed(f, traits);
        #[cfg(debug_assertions)]
        crate::faults::left(f);
        return None;
    }
    if traits.x86_forms {
        legalize(f);
    }
    if traits.arm64_forms {
        a64low::pointers(f);
        a64low::legalize(f);
        check(f, "pointers");
        // Accesses to one object share a pointer.
        number_values(f, funcs, true);
    }
    if moves && !Cfg::new(f).loops.is_empty() {
        hoist(f, funcs, !bounds_checks);
        check(f, "second hoist");
        clean_blocks(f);
        // Equal constants from several blocks have met in front of the loop.
        number_values(f, funcs, true);
    }
    if traits.x86_forms {
        combine(f);
    }
    if traits.arm64_forms {
        a64low::combine(f);
    }
    remove_dead(f);
    check(f, "combine");
    if traits.x86_forms {
        // Merging blocks may have put constants where they do not fit.
        legalize(f);
    }
    if traits.arm64_forms {
        a64low::legalize(f);
    }
    if copies && (traits.x86_forms || traits.arm64_forms) && crate::single::run(f) {
        // A number that is written and also used is rounded for each of these.
        number_values(f, funcs, true);
        remove_dead(f);
        check(f, "single");
        if traits.pairs && crate::slp::short::run(f, traits.arm64_forms) {
            remove_dead(f);
            check(f, "four floats");
        }
    }
    if moves {
        split_exits(f);
        sink(f);
        check(f, "sink");
        sink_updates(f);
        check(f, "sink_updates");
    }
    if traits.x86_forms {
        fold_memory(f);
        check(f, "fold_memory");
        if copies && crate::x86opt::tails::run(f) {
            // It merges blocks, too, and a choice between two constants cannot be an instruction.
            legalize(f);
            check(f, "tails");
        }
    }
    join_checks(f);
    check(f, "join_checks");
    if let Some(registers) = traits.frame {
        tail_calls(f, registers);
    }
    split_edges(f);
    compact(f);
    let frame = traits.frame.and_then(|_| split_frame(f));
    check(f, "finish");
    #[cfg(debug_assertions)]
    crate::faults::left(f);
    frame
}

// ---------------------------------------------------------------------------------------
// Inlining

/// Functions of at most this many instructions are inlined at every call.
pub(crate) const INLINE_SMALL: usize = 40;
/// The limit for a function called from one place.
const INLINE_ONCE: usize = 3_000;
/// A caller stops growing at this size.
const MAX_CALLER: usize = 8_000;

pub(crate) struct Inliner {
    /// Simplified functions, `None` if not built yet or in a call cycle.
    pub(crate) bodies: Vec<Option<Fun>>,
    pub(crate) sizes: Vec<usize>,
    /// Call sites left in the program.
    pub(crate) calls: Vec<usize>,
    pub(crate) recursive: Vec<bool>,
    /// Functions that stay as they are (`symbols::apart`).
    pub(crate) apart: Vec<bool>,
    /// Instructions the program may still grow by: through functions of at most
    /// `INLINE_SMALL`, and through larger ones.
    pub(crate) budget: [usize; 2],
    /// See [`Traits`].
    pub(crate) small: usize,
    pub(crate) in_loop: usize,
    /// Functions called from outside, whose code stays even if every call is inlined.
    pub(crate) roots: Vec<bool>,
}

impl Inliner {
    /// Inlines calls in `f`; returns whether it did.
    pub(crate) fn inline(&mut self, f: &mut Fun, caller: usize) -> bool {
        let cfg = Cfg::new(f);
        let mut work: Vec<(B, u32)> = cfg.rpo.iter().rev().map(|b| (*b, cfg.depth[*b as usize])).collect();
        let mut size = f.size();
        let mut changed = false;
        // Whoever comes first leaves half of it to the others.
        let mut left = self.budget.map(|b| b / 2);
        while let Some((b, depth)) = work.pop() {
            for i in 0..f.blocks[b as usize].insts.len() {
                let Inst::Call { func, .. } = &f.blocks[b as usize].insts[i] else { continue };
                let g = *func as usize;
                let n = self.sizes[g];
                let once = self.calls[g] == 1 && !self.roots[g];
                let limit = if depth > 0 || self.recursive[caller] { self.in_loop } else { self.small };
                let tier = usize::from(n > INLINE_SMALL);
                let wanted = (once && n <= INLINE_ONCE) || (n <= limit && n <= left[tier]);
                if self.recursive[g] || self.apart[g] || !wanted || size + n > MAX_CALLER {
                    continue;
                }
                let Some(callee) = &self.bodies[g] else { continue };
                if !once {
                    left[tier] -= n;
                    self.budget[tier] -= n;
                    for inst in callee.blocks.iter().flat_map(|b| &b.insts) {
                        if let Inst::Call { func, .. } = inst {
                            self.calls[*func as usize] += 1;
                        }
                    }
                }
                self.calls[g] -= 1;
                size += n;
                let rest = splice(f, b, i, callee);
                changed = true;
                work.push((rest, depth));
                break;
            }
        }
        changed
    }
}

/// Replaces the call at instruction `i` of block `b` by the body of `callee`; returns the
/// block that continues after it.
pub(crate) fn splice(f: &mut Fun, b: B, i: usize, callee: &Fun) -> B {
    let mut tail = f.blocks[b as usize].insts.split_off(i);
    let Inst::Call { args, rets, .. } = tail.remove(0) else { unreachable!("the caller found a call here") };
    let first = f.blocks.len() as B;
    let after = first + callee.blocks.len() as B;
    let old = std::mem::replace(&mut f.blocks[b as usize].term, Term::Jmp(Edge { to: first, args: vec![] }));
    let base = f.nv;
    (0..callee.nv).for_each(|v| {
        f.fresh_of(callee.class(v));
    });
    let param = |v: V| callee.params.iter().position(|p| *p == v);
    let mut map: Vec<Op> = (0..callee.nv).map(|v| Op::V(base + v)).collect();
    for v in &callee.params {
        map[*v as usize] = args[param(*v).expect("a parameter")];
    }
    let fix = |o: &mut Op| {
        if let Op::V(v) = o {
            *o = map[*v as usize];
        }
    };
    for block in &callee.blocks {
        let mut block = block.clone();
        block.params.iter_mut().for_each(|p| *p += base);
        for inst in &mut block.insts {
            inst.ops_mut(fix);
            inst.defs_mut(|d| *d += base);
        }
        block.term.ops_mut(fix);
        for e in block.term.edges_mut() {
            e.to += first;
        }
        if let Term::Ret(vals) = &mut block.term {
            block.term = Term::Jmp(Edge { to: after, args: std::mem::take(vals) });
        }
        f.blocks.push(block);
    }
    f.add_block(rets, tail, old)
}

#[cfg(test)]
mod tests {
    use super::*;

    type Watcher = Box<dyn FnMut(&Fun, &str)>;

    thread_local! {
        static WATCHER: std::cell::RefCell<Option<Watcher>> = const { std::cell::RefCell::new(None) };
    }

    /// Shows the graph after each pass to the test that asked for it.
    pub(super) fn watch(f: &Fun, what: &str) {
        WATCHER.with_borrow_mut(|w| w.iter_mut().for_each(|w| w(f, what)));
    }

    /// All passes on `f` for each target with instructions for such words, and `look` after each pass.
    fn after_each_pass(f: &Fun, look: fn(&Fun, &str)) {
        for traits in [Traits::x86(false, 6), Traits::x86(true, 6), Traits::arm64(false), Traits::arm64(true)] {
            let mut f = f.clone();
            verify(&f, "the program");
            look(&f, "the program");
            WATCHER.set(Some(Box::new(look)));
            simplify(&mut f, &[]);
            finish(&mut f, &[], &traits);
            WATCHER.set(None);
            look(&f, "all passes");
        }
    }

    /// Whether some way around a loop has no instruction that `is` holds for.
    fn a_round_without(f: &Fun, is: fn(&Inst) -> bool) -> bool {
        fn goes_round(f: &Fun, b: B, is: fn(&Inst) -> bool, seen: &mut [u8]) -> bool {
            match seen[b as usize] {
                1 => return true,
                2 => return false,
                _ => seen[b as usize] = 1,
            }
            let block = &f.blocks[b as usize];
            let round = !block.insts.iter().any(is) && block.term.edges().any(|e| goes_round(f, e.to, is, seen));
            seen[b as usize] = 2;
            round
        }
        Cfg::new(f).rpo.iter().any(|b| goes_round(f, *b, is, &mut vec![0; f.blocks.len()]))
    }

    /// The least and the most instructions that `is` holds for on a way from the block `b` to an end; without loops.
    fn on_a_way(f: &Fun, b: B, is: fn(&Inst) -> bool) -> (usize, usize) {
        let block = &f.blocks[b as usize];
        let here = block.insts.iter().filter(|i| is(i)).count();
        let ways: Vec<_> = block.term.edges().map(|e| on_a_way(f, e.to, is)).collect();
        let least = ways.iter().map(|w| w.0).min().unwrap_or(0);
        (here + least, here + ways.iter().map(|w| w.1).max().unwrap_or(0))
    }

    fn asks(i: &Inst) -> bool {
        matches!(i, Inst::LoadShared { .. })
    }

    /// What `f`, one block, gives back for `x`.
    fn value_of(f: &Fun, x: i64) -> i64 {
        let mut known = std::collections::HashMap::from([(f.params[0], x)]);
        for i in &f.blocks[0].insts {
            let of = |o: &Op| match o {
                Op::I(k) => *k,
                Op::V(v) => known[v],
                Op::F(_) => panic!("a float in {i:?}"),
            };
            let (dst, v) = match i {
                Inst::Copy { dst, src } => (dst, of(src)),
                Inst::Bin { op, dst, a, b } => (dst, op.eval(of(a), of(b))),
                Inst::MulHi { dst, a, k } => (dst, ((i128::from(of(a)) * i128::from(*k)) >> 64) as i64),
                Inst::Div { rem, dst, a, b } => (dst, if *rem { of(a).wrapping_rem(of(b)) } else { of(a).wrapping_div(of(b)) }),
                Inst::Select { dst, cond, t, f } => {
                    assert!(!cond.test && !cond.cc.float());
                    (dst, if cond.cc.eval(of(&cond.a), of(&cond.b)) { of(t) } else { of(f) })
                }
                Inst::Lea { dst, addr } => {
                    assert_eq!(*addr, addr.normal(), "a register for a constant");
                    (dst, of(&addr.base).wrapping_add(of(&addr.index) << addr.shift).wrapping_add(addr.disp))
                }
                i => panic!("not expected: {i:?}"),
            };
            known.insert(*dst, v);
        }
        let Term::Ret(r) = &f.blocks[0].term else { panic!("{f:?}") };
        match r[0] {
            Op::I(k) => k,
            Op::V(v) => known[&v],
            Op::F(_) => panic!("{f:?}"),
        }
    }

    /// Products, quotients and remainders with each kind of constant, also of two constants and with 0, which are mostly gone before.
    #[test]
    fn a_product_or_quotient_with_a_constant_is_what_it_was() {
        let near = |k: i64| [k.wrapping_sub(1), k, k.wrapping_add(1)];
        let mut ks: Vec<i64> =
            (0..64).flat_map(|n| near(1 << n)).chain([6, 7, 10, 11, 20, 24, 36, 72, 100, 1000, 3 << 40, 9 << 60]).collect();
        ks.extend(ks.clone().into_iter().map(i64::wrapping_neg));
        let xs = [0, 1, -1, 7, -240, 1 << 31, -(1 << 31) - 1, 0x5555_5555_5555_5555, i64::MAX, i64::MIN, i64::MIN + 1];
        for traits in [Traits::x86(false, 6), Traits::arm64(false), Traits::wasm()] {
            for &k in &ks {
                for fixed in [None, Some(0), Some(-240), Some(i64::MIN)] {
                    for what in 0..if k == 0 { 1 } else { 3 } {
                        let mut f = Fun::default();
                        let [x, dst] = [(); 2].map(|()| f.fresh());
                        f.params = vec![x];
                        let (a, b) = (fixed.map_or(Op::V(x), Op::I), Op::I(k));
                        let i = if what == 0 { Inst::Bin { op: BinOp::Mul, dst, a, b } } else { Inst::Div { rem: what == 2, dst, a, b } };
                        f.add_block(vec![], vec![i], Term::Ret(vec![Op::V(dst)]));
                        let before = xs.map(|x| value_of(&f, x));
                        lower(&mut f, &traits);
                        assert_eq!(xs.map(|x| value_of(&f, x)), before, "{a:?} {k} {what}: {f:?}");
                    }
                }
            }
        }
    }

    /// `loop (n = 0) { if flag { break(n) } else { continue(n + same) } }`, which writes nothing: it asks for the flag in every round,
    /// whatever the passes do, though a load of a word that is not shared moves in front of it.
    #[test]
    fn a_loop_goes_on_asking_a_word_that_threads_share() {
        let mut f = Fun::default();
        let [p, n, flag, same, up, out] = [(); 6].map(|()| f.fresh());
        f.params = vec![p];
        let to = |to: B, args: Vec<Op>| Edge { to, args };
        let at = |disp: i64| Addr { disp, ..Addr::of(Op::V(p)) };
        f.add_block(vec![], vec![], Term::Jmp(to(1, vec![Op::I(0)])));
        let body = vec![Inst::Load { wide: true, dst: same, addr: at(32) }, Inst::LoadShared { dst: flag, addr: at(8) }];
        let stopped = Cond::cmp(Cc::Ne, Op::V(flag), Op::I(0));
        f.add_block(vec![n], body, Term::Br { cond: stopped, t: to(3, vec![Op::V(n)]), f: to(2, vec![]) });
        let sum = Inst::Bin { op: BinOp::Add, dst: up, a: Op::V(n), b: Op::V(same) };
        f.add_block(vec![], vec![sum], Term::Jmp(to(1, vec![Op::V(up)])));
        f.add_block(vec![out], vec![], Term::Ret(vec![Op::V(out)]));
        after_each_pass(&f, |f, what| {
            assert!(!Cfg::new(f).loops.is_empty() && !a_round_without(f, asks), "after {what}: {f:?}");
            if what == "second hoist" {
                assert!(a_round_without(f, |i| matches!(i, Inst::Load { .. })), "the other load stays in the loop: {f:?}");
            }
        });
    }

    /// The address `p + 8 * n` may be one only if the sum in front of the load fits, although neither changes in the loop.
    #[test]
    fn a_load_stays_behind_the_test_of_a_sum() {
        let mut f = Fun::default();
        let [p, n, i, sum, got, up] = [(); 6].map(|()| f.fresh());
        f.params = vec![p, n];
        let to = |to: B, args: Vec<Op>| Edge { to, args };
        f.add_block(vec![], vec![], Term::Jmp(to(1, vec![Op::I(0)])));
        // The first test changes with `i`, so both stay in the loop.
        let test = |a: V, b: i64| Inst::Fits { op: BinOp::Add, a: Op::V(a), b: Op::I(b), text: 0 };
        let add = |dst: V, a: V, b: i64| Inst::Bin { op: BinOp::Add, dst, a: Op::V(a), b: Op::I(b) };
        let load = Inst::Load { wide: true, dst: got, addr: Addr { index: Op::V(sum), shift: 3, ..Addr::of(Op::V(p)) } };
        let body = vec![test(i, 7), add(up, i, 7), test(n, 1), add(sum, n, 1), load];
        let more = Cond::cmp(Cc::L, Op::V(i), Op::V(got));
        f.add_block(vec![i], body, Term::Br { cond: more, t: to(2, vec![]), f: to(3, vec![]) });
        f.add_block(vec![], vec![], Term::Jmp(to(1, vec![Op::V(up)])));
        f.add_block(vec![], vec![], Term::Ret(vec![Op::V(got)]));
        after_each_pass(&f, |f, what| {
            let mut tested = false;
            for i in f.blocks[..].iter().flat_map(|b| &b.insts) {
                tested |= matches!(i, Inst::Exact { a: Op::V(a), .. } | Inst::Fits { a: Op::V(a), .. } if *a == 1);
                assert!(tested || !matches!(i, Inst::Load { .. } | Inst::LoadAs { .. }), "after {what}: {f:?}");
            }
        });
    }

    /// Two reads of such a word are two, also behind a write of it, and every write of it stays: the same one twice, too.
    #[test]
    fn each_access_to_a_word_that_threads_share_stays() {
        let mut f = Fun::default();
        let [p, a, b, c, d, x, y, z] = [(); 8].map(|()| f.fresh());
        f.params = vec![p];
        let at = Addr { disp: 8, ..Addr::of(Op::V(p)) };
        let ask = |dst: V| Inst::LoadShared { dst, addr: at };
        let tell = |k: i64| Inst::StoreShared { addr: at, val: Op::I(k) };
        let bin = |op: BinOp, dst: V, a: V, b: V| Inst::Bin { op, dst, a: Op::V(a), b: Op::V(b) };
        let last = Inst::Load { wide: true, dst: d, addr: at };
        let body = vec![ask(a), ask(b), tell(1), ask(c), tell(1), tell(1), tell(2), last];
        let sums = [bin(BinOp::Sub, x, a, b), bin(BinOp::Mul, y, x, c), bin(BinOp::Xor, z, y, d)];
        f.add_block(vec![], body.into_iter().chain(sums).collect(), Term::Ret(vec![Op::V(z)]));
        after_each_pass(&f, |f, what| {
            let tells = |i: &Inst| matches!(i, Inst::StoreShared { .. });
            assert_eq!((on_a_way(f, 0, asks), on_a_way(f, 0, tells)), ((3, 3), (4, 4)), "after {what}: {f:?}");
        });
    }

    /// `if other { shared } else { plain }`, both at one address, which is therefore known to be there: the word is asked on the
    /// one side only, and what the other load found is not taken for it.
    #[test]
    fn a_word_that_threads_share_is_asked_where_the_program_says() {
        let mut f = Fun::default();
        let [p, other, plain, shared, out] = [(); 5].map(|()| f.fresh());
        f.params = vec![p, other];
        let to = |to: B, args: Vec<Op>| Edge { to, args };
        let at = Addr { disp: 8, ..Addr::of(Op::V(p)) };
        let chosen = Cond::cmp(Cc::Ne, Op::V(other), Op::I(0));
        let first = Inst::Load { wide: true, dst: plain, addr: at };
        f.add_block(vec![], vec![first], Term::Br { cond: chosen, t: to(1, vec![]), f: to(2, vec![Op::V(plain)]) });
        f.add_block(vec![], vec![Inst::LoadShared { dst: shared, addr: at }], Term::Jmp(to(2, vec![Op::V(shared)])));
        f.add_block(vec![out], vec![], Term::Ret(vec![Op::V(out)]));
        after_each_pass(&f, |f, what| assert_eq!(on_a_way(f, 0, asks), (0, 1), "after {what}: {f:?}"));
    }

    /// Next to every multiple of `d` that can go wrong first: the smallest, the largest and
    /// some between.
    #[test]
    fn unsigned_multipliers_divide() {
        let divisors = (3..300).chain([714_025, 1_000_003, 1_000_000_007, (1 << 31) - 1, (1 << 40) + 1, i64::MAX as u64]);
        let (mut short, mut long, mut none) = (0, 0, 0);
        for d in divisors.filter(|d| !d.is_power_of_two()) {
            for k in 1..64 {
                for most in [(1u64 << k) - 1, 1 << (k - 1), (1 << (k - 1)) + d.min(1 << 40)].map(|m| m.min(i64::MAX as u64)) {
                    let Some((m, s)) = unsigned_magic(d, most, true) else {
                        none += 1;
                        continue;
                    };
                    assert!(m > 0 && if s < 64 { m <= i64::from(i32::MAX) } else { s == 64 });
                    if s < 64 {
                        short += 1
                    } else {
                        long += 1
                    }
                    let q = most / d;
                    for j in [0, 1, 2, q / 3, q / 2, q.saturating_sub(1), q, q + 1] {
                        for n in [(j.saturating_mul(d)).saturating_sub(1), j.saturating_mul(d), most] {
                            if n <= most {
                                let p = u128::from(n) * m as u128;
                                assert!(s == 64 || p <= u128::from(u64::MAX), "{n} * {m} does not fit");
                                assert_eq!((p >> s) as u64, n / d, "{n} / {d} with at most {most}: {m}, {s}");
                            }
                        }
                    }
                }
            }
        }
        assert!(short > 1000 && long > 1000 && none > 100, "{short} {long} {none}");
    }

    /// `loop i, x { y = i * 7; z = y ^ 3; if i < n { continue(i + 1) } else { break(z) } }`, entered from two places: `y` and
    /// `z` are only needed behind the loop, once.
    #[test]
    fn what_is_only_needed_behind_a_loop_is_computed_there() {
        let mut f = Fun::default();
        let [n, i, y, z, up, out] = [(); 6].map(|()| f.fresh());
        f.params = vec![n];
        let to = |to: B, args: Vec<Op>| Edge { to, args };
        let zero = Cond::cmp(Cc::L, Op::V(n), Op::I(0));
        f.add_block(vec![], vec![], Term::Br { cond: zero, t: to(2, vec![Op::I(5)]), f: to(1, vec![Op::I(0)]) });
        let body = vec![
            Inst::Bin { op: BinOp::Mul, dst: y, a: Op::V(i), b: Op::I(7) },
            Inst::Bin { op: BinOp::Xor, dst: z, a: Op::V(y), b: Op::I(3) },
            Inst::Bin { op: BinOp::Add, dst: up, a: Op::V(i), b: Op::I(1) },
        ];
        let more = Cond::cmp(Cc::L, Op::V(i), Op::V(n));
        f.add_block(vec![i], body, Term::Br { cond: more, t: to(1, vec![Op::V(up)]), f: to(2, vec![Op::V(z)]) });
        f.add_block(vec![out], vec![], Term::Exit(Op::V(out)));
        split_exits(&mut f);
        verify(&f, "split_exits");
        assert_eq!(f.blocks.len(), 4, "one edge got a block");
        sink(&mut f);
        verify(&f, "sink");
        assert_eq!((f.blocks[1].insts.len(), f.blocks[3].insts.len()), (1, 2));
        split_exits(&mut f);
        assert_eq!(f.blocks.len(), 4);
    }

    /// Five states, of which each says which one comes next, found by number in a tree of tests: every jump that knows it goes there, and
    /// the tests are left for the call from outside and for the one jump that does not.
    #[test]
    fn a_jump_that_knows_its_state_goes_there() {
        let mut f = Fun::default();
        let [first, k, n] = [(); 3].map(|()| f.fresh());
        f.params = vec![first];
        let to = |to: B, args: Vec<Op>| Edge { to, args };
        let test = |mid: i64, t: B, e: B| Term::Br { cond: Cond::cmp(Cc::L, Op::V(k), Op::I(mid)), t: to(t, vec![]), f: to(e, vec![]) };
        // 1 is the dispatch, 2 to 4 are tests, 5 to 9 the states, 10 the end.
        f.add_block(vec![], vec![], Term::Jmp(to(1, vec![Op::V(first), Op::I(9)])));
        f.add_block(vec![k, n], vec![], test(2, 2, 3));
        f.add_block(vec![], vec![], test(1, 5, 6));
        f.add_block(vec![], vec![], test(3, 7, 4));
        f.add_block(vec![], vec![], test(4, 8, 9));
        for state in 0..5 {
            let less = f.fresh();
            let next = if state == 3 { Op::V(n) } else { Op::I((state * 2 + 1) % 5) };
            let done = Cond::cmp(Cc::L, Op::V(n), Op::I(state));
            let sub = Inst::Bin { op: BinOp::Sub, dst: less, a: Op::V(n), b: Op::I(1) };
            f.add_block(vec![], vec![sub], Term::Br { cond: done, t: to(10, vec![]), f: to(1, vec![next, Op::V(less)]) });
        }
        f.add_block(vec![], vec![], Term::Exit(Op::V(n)));
        verify(&f, "the program");
        assert!(past_dispatch(&mut f));
        verify(&f, "past_dispatch");
        let after = |b: usize| {
            let Term::Br { f: e, .. } = &f.blocks[b].term else { panic!("a test") };
            match &f.blocks[e.to as usize].term {
                Term::Jmp(e) => e.to,
                _ => e.to,
            }
        };
        assert_eq!([5, 6, 7, 8, 9].map(after), [6, 8, 5, 1, 9]);
    }

    /// Tests of `w & 7` one after the other, some of them as a test of the bits of `w` against 0.
    fn tests_of(cases: &[(bool, i64)], mask: i64) -> Fun {
        let mut f = Fun::default();
        let (w, tag) = (f.fresh(), f.fresh());
        f.params = vec![w];
        let to = |to: usize| Edge { to: to as B, args: Vec::new() };
        let n = cases.len();
        for (k, &(bits, is)) in cases.iter().enumerate() {
            let and = Inst::Bin { op: BinOp::And, dst: tag, a: Op::V(w), b: Op::I(7) };
            let cond =
                if bits { Cond { test: true, cc: Cc::E, a: Op::V(w), b: Op::I(mask) } } else { Cond::cmp(Cc::E, Op::V(tag), Op::I(is)) };
            f.add_block(Vec::new(), if k == 0 { vec![and] } else { Vec::new() }, Term::Br { cond, t: to(n + 1 + k), f: to(k + 1) });
        }
        for k in 0..=n {
            f.add_block(Vec::new(), Vec::new(), Term::Ret(vec![Op::I(k as i64)]));
        }
        f
    }

    #[test]
    fn a_test_of_bits_is_a_case_of_their_value() {
        let first = [(true, 0), (false, 1), (false, 2), (false, 3)];
        let middle = [(false, 3), (true, 0), (false, 2), (false, 1)];
        let last = [(false, 3), (false, 1), (false, 2), (true, 0)];
        for cases in [first, middle, last] {
            let mut f = tests_of(&cases, 7);
            switches(&mut f);
            let Term::Switch { v, edges, exact } = &f.blocks[0].term else { panic!("{cases:?}: {:?}", f.blocks[0].term) };
            assert_eq!((*v, *exact), (Op::V(1), false));
            // The block that each number goes to, and that of all others.
            let to: Vec<usize> = edges.iter().map(|e| e.to as usize).collect();
            let want = |x: i64| cases.iter().position(|c| c.1 == x).map_or(cases.len(), |k| cases.len() + 1 + k);
            assert_eq!(to, [0, 1, 2, 3, 4].map(want), "{cases:?}");
            // Other bits decide nothing about the value; too few tests are left.
            let mut other = tests_of(&cases, 3);
            switches(&mut other);
            assert!(other.blocks.iter().all(|b| !matches!(b.term, Term::Switch { .. })), "{cases:?}");
        }
    }
}
