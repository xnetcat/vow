//! Loops in vector instructions.
//!
//! [`run`] looks at the innermost loops of each function after inlining. Where the turns of a
//! loop do not depend on one another it puts a vector loop in front of the scalar one, which
//! stays as it is and does the turns that are left:
//!
//! ```text
//! enough turns? --no--------------------------------+
//!   yes                                             |
//! arrays apart? --no--------------------------------+
//!   yes                                             |
//! done, reductions.. = Inst::Vector                 |
//!   |                                               |
//!   +--> counters + done * step, reductions --> the scalar loop
//! ```
//!
//! `docs/internals/vectors.md` has the argument why the results are the same. In short: the vector loop
//! does the first `done` turns, all of which the scalar loop would do, with the same operations
//! on the same operands; and an access of a later turn comes before one of an earlier turn only
//! where the tests in front show that they do not touch the same byte.
//!
//! The vector loop is one instruction, [`Inst::Vector`], described by a [`Kernel`]: one
//! straight-line loop for each kind of vector ([`Version`]), with registers of its own. All of its
//! operands and results are integers: addresses, the number of turns, values that go into every
//! lane, reductions (floats as their bits). So the rest of the pipeline treats it like a call.
//!
//! - `first.rs`: the first turns of a search, which stay scalar.
//! - `graph.rs`: the loop's body as an expression graph.
//! - `lower.rs`: from that to vector instructions; `quotient.rs`: divisions of integers.
//! - `x86.rs`, `arm.rs` with `words.rs`, `wasm.rs`: registers and encodings.

pub(crate) mod arm;
mod first;
mod graph;
mod lower;
mod quotient;
pub(crate) mod wasm;
mod words;
pub(crate) mod x86;

use crate::middle::{each_of, Module};
use crate::mir::{BinOp, Block, Cc, Cfg, Class, Cond, ConvOp, Edge, FBinOp, FUnOp, Fun, Inst, Map, Op, Term, B, NONE, V};
use crate::mopt::disp_ok;
use crate::range::{self, Range, ALL};
use crate::{BackendError, Vectors, Workers};
use first::First;
use graph::{add_value, Body, Linear, ReduceOp, Sym, Update, DIVISION, FALSE, QUOTIENT, TRUE};
use lower::Place;
use std::sync::Arc;

/// A kind of vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Isa {
    Sse2,
    Avx2,
    /// `simd128`
    Wasm,
    /// ARM64
    Neon,
    /// Two general registers of ARM64: only for lanes of 64 bits, where NEON is of no use.
    Words,
}

impl Isa {
    fn bytes(self) -> u32 {
        if self == Isa::Avx2 {
            32
        } else {
            16
        }
    }

    /// Whether there is an instruction for this minimum or maximum.
    fn has(self, op: Vop) -> bool {
        match op {
            Vop::Best { lane: Lane::W8, .. } => self == Isa::Words,
            Vop::Best { lane, signed, .. } if self == Isa::Sse2 => {
                (lane, signed) == (Lane::W1, false) || (lane, signed) == (Lane::W2, true)
            }
            _ => true,
        }
    }
}

/// The width of the numbers in a vector, in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Lane {
    W1,
    W2,
    W4,
    W8,
}

impl Lane {
    fn of(bytes: u8) -> Lane {
        match bytes {
            1 => Lane::W1,
            2 => Lane::W2,
            4 => Lane::W4,
            _ => Lane::W8,
        }
    }

    fn bytes(self) -> u8 {
        1 << self as u8
    }
}

/// A vector register of a version, before the machine's are given out.
type Reg = u32;
const NO: Reg = Reg::MAX;

/// `pointer + stride * turns done + disp`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Mem {
    ptr: u32,
    disp: i32,
}

/// An operation on whole registers. Those that are not in all [`Isa`]s say so.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Vop {
    Copy,
    /// Constant `k` of the version.
    Const(u16),
    /// Value `k` of the kernel in every lane.
    Splat(Lane, u16),
    /// What reduction `k` of the kernel is so far, in every lane; of 64 bits except on ARM64.
    SoFar(Lane, u16),
    /// The last lane of `a`, then all lanes of `b` but the last (ARM64).
    Previous(Lane),
    /// This many bytes; the rest of the register is 0.
    Load(u8),
    /// As many binary32 numbers as fit once they are binary64 (x86).
    LoadF32,
    /// As many lanes as fit once they are wider (not SSE2).
    LoadExtend {
        from: Lane,
        to: Lane,
        signed: bool,
    },
    /// `a` with one lane from memory.
    LoadLane(Lane, u8),
    /// The first so many bytes of `a`.
    Store(u8),
    Add(Lane),
    Sub(Lane),
    Mul16,
    Mul32,
    /// (Wasm, `Words`)
    Mul64,
    /// `a * b + c`, numbers of 64 bits (`Words`, see `words::join`).
    MulAdd,
    /// The products, of 64 bits, of the even lanes of 32 bits (x86).
    MulU32,
    /// (AVX2)
    MulS32,
    /// The upper halves of the products of unsigned lanes of 16 bits.
    MulHigh16,
    /// The products of signed lanes of 16 bits, and the sum of each two of them.
    MulPairs,
    /// The sum of each eight differences of bytes (x86).
    Sad,
    /// The sum of each four bytes (Wasm).
    SumBytes,
    And,
    Or,
    Xor,
    /// `!a & b`
    AndNot,
    Shl(Lane, u8),
    ShrU(Lane, u8),
    ShrS(Lane, u8),
    /// `Shl`, `ShrU` or `ShrS` of each lane by its own number, which is below 64: one that no bit is left of gives 0, or the sign (AVX2).
    /// On ARM64 the lowest byte of `b` counts, and there is only `Shl` and `ShrS`, which go to the right by a negative number.
    By(BinOp, Lane),
    /// The same with one number for all lanes, the integer in the lower half of `b` (SSE2), or in its lowest lane (Wasm, below the
    /// bits of a lane).
    All(BinOp, Lane),
    Eq(Lane),
    /// Signed.
    Greater(Lane),
    Best {
        lane: Lane,
        signed: bool,
        max: bool,
    },
    /// The lanes of the low or the high halves of `a` and `b` in turn (x86).
    UnpackLow(Lane),
    UnpackHigh(Lane),
    /// The lanes of `a`, then those of `b`, each half as wide and signed: a number that does not
    /// fit becomes the nearest that does. AVX2 does this in each half of the registers.
    PackS(Lane),
    /// The same with unsigned results of signed lanes.
    PackU(Lane),
    /// The lanes of one half, twice as wide (not SSE2).
    Extend {
        from: Lane,
        signed: bool,
        high: bool,
    },
    /// The upper half (AVX2).
    Upper,
    /// `a` in the lower and `b` in the upper half (AVX2).
    Join,
    /// The four lanes of 64 bits in another order (AVX2).
    Permute(u8),
    /// The lanes of 32 bits of each 16 bytes in another order (x86).
    Shuf32(u8),
    /// Two lanes of 32 bits of `a`, then two of `b` (x86).
    ShufPs(u8),
    /// The lanes of 16 bits of the low or the high 8 bytes in another order (SSE2).
    ShufLow16(u8),
    ShufHigh16(u8),
    /// The bytes of `a` that `b` says (AVX2).
    ShufBytes,
    /// The two lanes of 64 bits the other way round.
    Swap,
    /// The lanes in the opposite order (Wasm, ARM64).
    Reverse(Lane),
    /// The low halves of the lanes of 64 bits of `a`, then those of `b` (Wasm).
    EvenWords,
    /// The even lanes of `a`, then those of `b` (ARM64).
    Even(Lane),
    /// The products of the lanes in the low or the high halves, twice as wide (ARM64).
    MulLong {
        from: Lane,
        signed: bool,
        high: bool,
    },
    /// The upper halves of the products of unsigned lanes of 32 bits (ARM64).
    MulHigh32,
    /// `a + b * c`, or with `sub` `a - b * c`, integers of up to 32 bits (ARM64, see `arm::join`).
    MulAddTo {
        sub: bool,
        lane: Lane,
    },
    /// The same with the products of one half of the lanes, twice as wide.
    MulAddLong {
        sub: bool,
        half: Half,
    },
    /// `a >= b` (ARM64).
    NotLess {
        lane: Lane,
        signed: bool,
    },
    /// The sums of each two lanes, twice as wide (ARM64).
    Pairs {
        from: Lane,
        signed: bool,
    },
    /// `a` and in addition the same of `b` (ARM64).
    AddPairs {
        from: Lane,
        signed: bool,
    },
    /// Without a sign (ARM64).
    GreaterU(Lane),
    /// (ARM64)
    FAbs(Lane),
    FNeg(Lane),
    /// Signed numbers of 64 bits to binary64 (ARM64).
    FromI64,
    /// From the high half: binary32 to binary64 (ARM64).
    FromF32High,
    /// The low half of `a`, and in the high half `b` as binary32 (ARM64).
    ToF32High,
    /// `a` plus or minus one half of the lanes of `b`, made twice as wide (ARM64, see `arm::join`).
    AddWide {
        sub: bool,
        half: Half,
    },
    /// The same where that half of `a` is made wider, too.
    AddLong {
        sub: bool,
        half: Half,
    },
    /// One half of the lanes, twice as wide and moved up.
    ShlLong(Half, u8),
    /// The lower halves of the lanes, moved down, in the low half; in the high half with `a` below.
    ShrNarrow(Lane, u8),
    ShrNarrowHigh(Lane, u8),
    /// The same with half of `1 << k` added first (ARM64).
    RoundNarrow {
        lane: Lane,
        k: u8,
        high: bool,
    },
    /// Down by so many bytes, zeros from above.
    ShrBytes(u8),
    /// `b` where `c` is all ones, else `a` (not SSE2).
    Blend,
    /// Floats have lanes of 32 or 64 bits.
    FAdd(Lane),
    FSub(Lane),
    FMul(Lane),
    FDiv(Lane),
    /// The same for the lowest lanes. What is in the others does not matter, and neither does it for the operands.
    First(FBinOp, Lane),
    /// On x86 the instruction, which is no `FMin`: see `Lower::float_bin`.
    FMin(Lane),
    FMax(Lane),
    FSqrt(Lane),
    FEq(Lane),
    FLt(Lane),
    FLe(Lane),
    /// To the nearest whole number, down, up, or towards 0 (not SSE2).
    Round(Lane, u8),
    /// Signed numbers of 32 bits to floats; to binary64 those in the low half.
    FromI32(Lane),
    /// Floats to signed integers of 32 bits, towards 0; from binary64 in the low half, and zeros above.
    ToI32(Lane),
    /// The same from binary64 to 64 bits (ARM64).
    ToI64,
    /// From the low half: binary32 to binary64.
    FromF32,
    /// To binary32, in the low half.
    ToF32,
    /// Ends the vector loop if any lane of `a` is all ones. `exact`: the turns in front of the
    /// first such lane are done, and `before` ones in front of those. Otherwise only whole
    /// rounds of the loop are.
    Leave {
        lane: Lane,
        exact: bool,
        before: u32,
    },
    /// Ends the vector loop, with whole rounds done, if `a & b` has any bit (AVX2 and Wasm).
    LeaveAny,
    /// Puts the lowest lane of `a` together with what the reduction is so far. For floats, which
    /// began with that, and for `ReduceOp::Last` it is the result.
    Out(Out),
}

/// The lanes of one half of a register, to be made twice as wide.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Half {
    from: Lane,
    signed: bool,
    high: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Out {
    /// Which of the kernel's.
    reduction: u16,
    op: ReduceOp,
    lane: Lane,
    signed: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Vi {
    op: Vop,
    dst: Reg,
    a: Reg,
    b: Reg,
    c: Reg,
    mem: Option<Mem>,
}

impl std::fmt::Debug for Vi {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        if self.dst != NO {
            write!(f, "v{} = ", self.dst)?;
        }
        write!(f, "{:?}", self.op)?;
        for r in [self.a, self.b, self.c].iter().filter(|r| **r != NO) {
            write!(f, " v{}", r)?;
        }
        self.mem.map_or(Ok(()), |m| write!(f, " [p{} {:+}]", m.ptr, m.disp))
    }
}

/// What a value of the kernel is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Value {
    /// From outside the loop, integer or float.
    Inv(V),
    /// Parameter `k` of the loop's header at the start of the version.
    Start(u32),
}

/// The vector loop for one [`Isa`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Version {
    isa: Isa,
    /// Turns of the scalar loop that one round does.
    turns: u32,
    /// In front of the loop.
    setup: Vec<Vi>,
    body: Vec<Vi>,
    /// Behind it.
    finish: Vec<Vi>,
    /// Between the two, and in the loop after every so many rounds, if that is not 0: puts what [`Near`](lower::Near) sums
    /// have collected into the wide ones. Then, in the loop, `clear` makes them 0. (ARM64)
    flush: Vec<Vi>,
    clear: Vec<Vi>,
    rounds: u32,
    regs: Reg,
    /// Only with AVX2 more than the first 16 bytes count.
    consts: Vec<[u64; 4]>,
    /// Registers set in `setup` and changed in `body`, always in place.
    carried: Vec<Reg>,
}

/// A vector loop. Its operands are the number of turns there are, a pointer for each of
/// `ptrs`, the `values`, and what each of the `reductions` is so far. Its results are the number
/// of turns done, and the reductions.
#[derive(Debug, PartialEq, Eq, Hash)]
pub(crate) struct Kernel {
    /// Used one after the other, each for as many turns as it can do.
    versions: Vec<Version>,
    /// How far each pointer moves in a turn.
    ptrs: Vec<i64>,
    /// How much each value grows in a turn.
    values: Vec<i64>,
    reductions: Vec<ReduceOp>,
    pub(crate) writes: bool,
}

impl Kernel {
    /// One that does nothing, to put into a graph.
    #[cfg(test)]
    pub(crate) fn nothing() -> Kernel {
        Kernel { versions: Vec::new(), ptrs: Vec::new(), values: Vec::new(), reductions: Vec::new(), writes: false }
    }

    pub(crate) fn args(&self) -> usize {
        1 + self.ptrs.len() + self.values.len() + self.reductions.len()
    }

    pub(crate) fn rets(&self) -> usize {
        1 + self.reductions.len()
    }

    /// Whether it needs to know if the processor has AVX2.
    fn wide(&self) -> bool {
        self.versions.iter().any(|v| v.isa == Isa::Avx2)
    }
}

/// The kinds of vectors that x86 code may use.
pub(crate) fn x86_isas(v: Vectors) -> &'static [Isa] {
    match v {
        Vectors::Auto | Vectors::Avx2 => &[Isa::Avx2, Isa::Sse2],
        Vectors::Base => &[Isa::Sse2],
        Vectors::Off | Vectors::Words => &[],
    }
}

/// The kinds of vectors that ARM64 code may use: every processor has them.
pub(crate) fn arm64_isas(v: Vectors) -> &'static [Isa] {
    match v {
        Vectors::Off => &[],
        Vectors::Words => &[Isa::Words],
        _ => &[Isa::Neon, Isa::Words],
    }
}

/// The most operands of a kernel: x86 has no more registers for them.
pub(crate) const MAX_ARGS: usize = crate::ra::VECTOR_ARGS.len();
/// The most tests at run time whether two arrays are apart.
const MAX_TESTS: usize = 8;

/// Puts vector loops into the functions of `m`. Returns whether any needs to know if the
/// processor has AVX2. No kernel has more than `most` operands.
pub(crate) fn run(m: &mut Module, isas: &[Isa], most: usize, workers: Workers) -> Result<bool, BackendError> {
    let mut wide = false;
    if isas.is_empty() {
        return Ok(false);
    }
    for (i, f, its) in each_of(m, workers, |f, _| loops(f, isas, most))? {
        m.funs[i] = Some(f);
        wide |= its;
    }
    Ok(wide)
}

/// Whether a look at the loop shows that it cannot qualify.
fn hopeless(f: &Fun, blocks: &[B]) -> bool {
    let mut memory = false;
    let vector = |v: &V| f.class(*v).vector();
    for i in blocks.iter().flat_map(|b| &f.blocks[*b as usize].insts) {
        memory |= i.access().is_some();
        // It is in vectors already.
        let mut wide = false;
        i.defs(|v| wide |= vector(&v));
        i.uses(|v| wide |= vector(&v));
        if wide {
            return true;
        }
        // Also a word that threads share.
        if !i.pure() && i.access().is_none() && !matches!(i, Inst::Div { .. }) {
            return true;
        }
    }
    // Without memory there is only a sum over a counter, which nobody waits for.
    !memory || blocks.iter().any(|b| f.blocks[*b as usize].params.iter().any(vector))
}

/// The most searches in one function that become vector loops: after each the function is looked at
/// again.
const MAX_SEARCHES: usize = 32;

fn loops(f: &mut Fun, isas: &[Isa], most: usize) -> bool {
    let mut wide = false;
    // Headers of loops that were looked at.
    let mut done: Vec<B> = Vec::new();
    for _ in 0..MAX_SEARCHES {
        if !some_loops(f, isas, most, &mut done, &mut wide) {
            break;
        }
    }
    wide
}

/// Goes through the loops that are not in `done`, up to the first one that is copied. Returns
/// whether there was one, so that there may be others left.
fn some_loops(f: &mut Fun, isas: &[Isa], most: usize, done: &mut Vec<B>, wide: &mut bool) -> bool {
    let cfg = Cfg::new(f);
    if cfg.loops.is_empty() {
        return false;
    }
    let mut innermost = vec![true; cfg.loops.len()];
    for l in cfg.loops.iter().filter(|l| l.parent != NONE) {
        innermost[l.parent as usize] = false;
    }
    let mut at = None;
    for (l, lp) in cfg.loops.iter().enumerate() {
        if !innermost[l] || done.contains(&lp.header) || hopeless(f, &lp.blocks) {
            continue;
        }
        done.push(lp.header);
        // The loops still to come stay as they are, so what is known of them stays right.
        let at = at.get_or_insert_with(|| {
            let mut defs: Vec<Option<(B, usize)>> = vec![None; f.nv as usize];
            for (b, block) in f.blocks.iter().enumerate() {
                for (k, i) in block.insts.iter().enumerate() {
                    i.defs(|v| defs[v as usize] = Some((b as B, k)));
                }
            }
            (graph::intervals(f, &cfg), defs)
        });
        let defs = |f: &Fun, v: V| {
            let (b, k) = at.1.get(v as usize).copied()??;
            f.blocks[b as usize].insts.get(k).cloned()
        };
        let made = {
            let now: &Fun = f;
            plan(now, &cfg, l as u32, &at.0, &|v| defs(now, v), (isas, most))
        };
        if let Some(made) = made {
            *wide |= made.kernel.wide();
            if let Some(copies) = made.apply(f, &cfg, l as u32) {
                done.extend(copies);
                return true;
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------------------
// In front of the loop

/// The instructions in front of the vector loop: blocks that each end with a test, on whose
/// failure the scalar loop does everything.
struct Front {
    blocks: Vec<(Vec<Inst>, Cond)>,
    insts: Vec<Inst>,
    nv: V,
    floats: Vec<V>,
}

impl Front {
    fn fresh(&mut self) -> V {
        self.nv += 1;
        self.nv - 1
    }

    fn bin(&mut self, op: BinOp, a: Op, b: Op) -> Op {
        match (op, a, b) {
            (_, Op::I(x), Op::I(y)) => return Op::I(op.eval(x, y)),
            (BinOp::Add | BinOp::Sub | BinOp::Shl | BinOp::ShrS | BinOp::Or, _, Op::I(0)) | (BinOp::Mul, _, Op::I(1)) => return a,
            (BinOp::Add | BinOp::Or, Op::I(0), _) | (BinOp::Mul, Op::I(1), _) => return b,
            (BinOp::Mul, _, Op::I(0)) => return Op::I(0),
            (BinOp::Mul, _, Op::I(k)) if k > 0 && (k as u64).is_power_of_two() => {
                return self.bin(BinOp::Shl, a, Op::I(k.trailing_zeros().into()));
            }
            // Constants are second in instructions.
            (BinOp::Add | BinOp::Mul | BinOp::Or, Op::I(_), _) => return self.bin(op, b, a),
            _ => {}
        }
        let dst = self.fresh();
        self.insts.push(Inst::Bin { op, dst, a, b });
        Op::V(dst)
    }

    /// The sum of `terms`, all of them from outside the loop, and `c`.
    fn sum(&mut self, terms: &[(Sym, i64)], c: i64) -> Op {
        let mut all: Option<Op> = None;
        // A term to subtract comes behind one to start with.
        let mut terms: Vec<_> = terms.iter().collect();
        terms.sort_by_key(|t| t.1 == -1);
        for (s, k) in terms {
            let Sym::Inv(v) = s else { unreachable!("a parameter in front of its loop") };
            all = Some(match all {
                Some(a) if *k == -1 => self.bin(BinOp::Sub, a, Op::V(*v)),
                _ => {
                    let x = self.bin(BinOp::Mul, Op::V(*v), Op::I(*k));
                    all.map_or(x, |a| self.bin(BinOp::Add, a, x))
                }
            });
        }
        all.map_or(Op::I(c), |a| self.bin(BinOp::Add, a, Op::I(c)))
    }

    /// Goes on only if `c` holds; `None` if it never does.
    /// A constant in a register, for those that an instruction has no room for.
    fn constant(&mut self, val: i64) -> Op {
        let dst = self.fresh();
        self.insts.push(Inst::Const { dst, val });
        Op::V(dst)
    }

    fn test(&mut self, c: Cond) -> Option<()> {
        match c.known() {
            Some(true) => {}
            Some(false) => return None,
            None => self.blocks.push((std::mem::take(&mut self.insts), c)),
        }
        Some(())
    }
}

/// A vector loop that is worth it, and how to put it in front of loop `l`.
struct Made {
    front: Front,
    kernel: Arc<Kernel>,
    args: Vec<Op>,
    updates: Vec<Update>,
    /// The parameters of the header at the start; `None`: not one edge leads into the loop, and
    /// they are the parameters of the first block.
    single: bool,
    entry: Vec<Op>,
    /// The turns that come before it, if the loop has a second exit.
    first: Option<First>,
    /// The first blocks of `front`, which are there for every number of turns; 0 if it is known to
    /// be large enough.
    often: usize,
}

/// The accesses whose addresses differ by constants and move alike.
struct Group {
    terms: Vec<(Sym, i64)>,
    stride: i64,
    /// Numbers of accesses, and the constant part of their addresses.
    at: Vec<(usize, i64)>,
    store: bool,
}

/// The edges into the header of loop `l` from outside: how many, and the operands of the last.
fn entries(f: &Fun, cfg: &Cfg, l: u32) -> (usize, Vec<Op>) {
    let h = cfg.loops[l as usize].header;
    let mut from: Vec<B> = cfg.preds[h as usize].iter().copied().filter(|p| !cfg.in_loop(*p, l)).collect();
    from.dedup();
    from.sort_unstable();
    from.dedup();
    let edges: Vec<&Edge> = from.iter().flat_map(|p| f.blocks[*p as usize].term.edges()).filter(|e| e.to == h).collect();
    (edges.len(), edges.last().map_or(Vec::new(), |e| e.args.clone()))
}

fn plan(
    f: &Fun,
    cfg: &Cfg,
    l: u32,
    (at, tested): &(Vec<Range>, Map<V, Range>),
    defs: &dyn Fn(V) -> Option<Inst>,
    (isas, operands): (&[Isa], usize),
) -> Option<Made> {
    let mut body = graph::read(f, cfg, l, at, tested, defs)?;
    let header = &f.blocks[cfg.loops[l as usize].header as usize];
    let mut front = Front { blocks: Vec::new(), insts: Vec::new(), nv: body.nv, floats: std::mem::take(&mut body.floats) };
    let (edges, args) = entries(f, cfg, l);
    // Behind other turns the counters have no value that is known here.
    let search = body.exit != FALSE;
    let single = edges == 1 && !search;
    let entry: Vec<Op> = if single {
        args
    } else {
        header
            .params
            .iter()
            .map(|p| {
                let v = front.fresh();
                if f.class(*p) == Class::Float {
                    front.floats.push(v);
                }
                Op::V(v)
            })
            .collect()
    };
    let known = |o: Op| match o {
        Op::I(k) => Range { lo: k, hi: k },
        // A new parameter holds what one of the header may hold.
        Op::V(_) if !single && entry.contains(&o) => {
            entry.iter().position(|e| *e == o).and_then(|k| at.get(header.params[k] as usize).copied()).unwrap_or(ALL)
        }
        Op::V(v) => at.get(v as usize).copied().unwrap_or(ALL),
        Op::F(_) => ALL,
    };
    let steps: Vec<i64> = body.updates.iter().map(|u| if let Update::Step(s) = u { *s } else { 0 }).collect();
    let invariant = body.front.clone();
    // An address or a counter at the start of the loop, and how it moves in a turn.
    let start = |at: &Linear| {
        let mut first = Linear { terms: Vec::new(), c: at.c };
        let mut stride = 0i64;
        for (s, k) in &at.terms {
            match s {
                Sym::Inv(_) => first.add(*s, *k),
                Sym::Param(p) => {
                    stride = stride.wrapping_add(k.wrapping_mul(steps[*p as usize]));
                    match entry[*p as usize] {
                        Op::I(c) => first.c = first.c.wrapping_add(c.wrapping_mul(*k)),
                        Op::V(v) => add_value(v, *k, &mut first, &invariant, defs, 12),
                        Op::F(_) => unreachable!("a float in a sum of integers"),
                    }
                }
            }
        }
        (first, stride)
    };

    // Accesses in groups, one pointer for each.
    let mut groups: Vec<Group> = Vec::new();
    let mut of = Vec::new();
    for (k, a) in body.accesses.iter().enumerate() {
        let (first, stride) = start(&a.at);
        let g = groups.iter().position(|g| g.terms == first.terms && g.stride == stride).unwrap_or_else(|| {
            groups.push(Group { terms: first.terms, stride, at: Vec::new(), store: false });
            groups.len() - 1
        });
        groups[g].at.push((k, first.c));
        groups[g].store |= a.store;
        of.push(g);
    }
    // What is added to the pointer because no instruction can hold it.
    let bases: Vec<i64> = groups
        .iter()
        .map(|g| {
            let far = g.at.iter().any(|(_, c)| !disp_ok(c.wrapping_mul(2)));
            if far {
                g.at.iter().map(|a| a.1).min().unwrap_or(0)
            } else {
                0
            }
        })
        .collect();
    let mut places = vec![Place { ptr: 0, disp: 0, stride: 0 }; body.accesses.len()];
    for (g, group) in groups.iter().enumerate() {
        for (k, c) in &group.at {
            places[*k] = Place { ptr: g as u32, disp: c.wrapping_sub(bases[g]), stride: group.stride };
        }
    }

    // The most turns at once for which accesses of one group do not get in each other's way.
    let mut cap = u32::MAX;
    for g in groups.iter().filter(|g| g.store) {
        for (i, (a, ca)) in g.at.iter().enumerate() {
            for (b, cb) in &g.at[i + 1..] {
                let (a, b) = (&body.accesses[*a], &body.accesses[*b]);
                if a.store || b.store {
                    let d = i128::from(cb.wrapping_sub(*ca));
                    let (za, zb) = (i128::from(a.elem.bytes()), i128::from(b.elem.bytes()));
                    let clash = (1..256u32).find(|t| {
                        let far = i128::from(g.stride) * i128::from(*t);
                        d > far - zb && d < far + za
                    });
                    cap = cap.min(clash.unwrap_or(u32::MAX));
                }
            }
        }
    }

    // How many turns there are.
    let c = &body.count;
    let (first, _) = start(&c.start);
    let mut before = first.terms.iter().fold(Range { lo: first.c, hi: first.c }, |r, (s, k)| {
        let Sym::Inv(v) = s else { unreachable!("no parameters") };
        range::bin(BinOp::Add, r, range::bin(BinOp::Mul, known(Op::V(*v)), Range { lo: *k, hi: *k }))
    });
    // The sum may be taken apart so far that nothing is known of the parts.
    if let [(Sym::Param(p), 1)] = c.start.terms[..] {
        let whole = range::bin(BinOp::Add, known(entry[p as usize]), Range { lo: c.start.c, hi: c.start.c });
        before = Range { lo: before.lo.max(whole.lo), hi: before.hi.min(whole.hi) };
    }
    let limit = known(c.limit);
    let up = matches!(c.cc, Cc::L | Cc::Le) || c.cc == Cc::Ne && c.step > 0;
    let step = c.step.unsigned_abs();
    let (small, large) = if up { (before, limit) } else { (limit, before) };
    let most = (i128::from(large.hi) - i128::from(small.lo)).max(0) as u128 / u128::from(step) + 1;
    let wraps = i64::try_from(i128::from(large.hi) - i128::from(small.lo)).is_err()
        || i64::try_from(i128::from(large.lo) - i128::from(small.hi)).is_err();

    // The vector loops.
    let widths = lower::plan(&body)?;
    let limits = quotient::limits(&body, &widths, &body.late)?;
    let mut values = Vec::new();
    // The best loop for each kind of vector, and the plain one for what that leaves.
    let mut found: Vec<(Option<Version>, Version)> = Vec::new();
    let reduces = body.updates.iter().any(|u| !matches!(u, Update::Step(_)));
    // Only tests want no other kind, and then every loop that there can be.
    let always = isas == [Isa::Words];
    let fits = |v: &Version| v.turns <= cap && u128::from(v.turns) <= most;
    for isa in isas {
        if *isa == Isa::Words && (!found.is_empty() || !widths.whole()) {
            continue;
        }
        let Some(one) = lower::lower(&body, &widths, &limits, &places, *isa, 1, &mut values) else { continue };
        if !fits(&one) || !always && saving(&body, &one).is_none() || on_arm(*isa) && !arm::fits(&one) {
            continue;
        }
        let copies: u32 = match weight(&one) {
            _ if search => 1,
            // One addition waits for the other in every copy.
            _ if body.updates.iter().any(|u| matches!(u, Update::Chain(_))) => 1,
            // Half as wide as the registers of AVX2, and twice as many.
            0..=10 if *isa == Isa::Neon => 4,
            0..=20 if on_arm(*isa) => 2,
            0..=6 if reduces => 4,
            7..=12 if reduces => 2,
            0..=5 => 2,
            _ => 1,
        };
        // The narrower loop of x86 only takes what the wide one leaves.
        let copies = if found.is_empty() { copies } else { 1 };
        let more = [4, 2].into_iter().filter(|c| *c <= copies).find_map(|c| {
            lower::lower(&body, &widths, &limits, &places, *isa, c, &mut values)
                .filter(|v| fits(v) && 2 * u128::from(v.turns) <= most && (!on_arm(*isa) || arm::fits(v)))
        });
        found.push((more, one));
    }
    let mut versions = Vec::new();
    let kinds = found.len();
    for (k, (more, one)) in found.into_iter().enumerate() {
        let left = k + 1 == kinds;
        match more {
            Some(more) => {
                versions.push(more);
                if left {
                    versions.push(one);
                }
            }
            None => versions.push(one),
        }
    }
    only_used(&mut versions, &mut values);
    let last = versions.last()?;
    let rounds = u128::from(last.turns);
    // What is done once has to be worth it, too: the tests, the call, and what is around the loop.
    let gain = saving(&body, last).unwrap_or(f64::from(body.cost) - f64::from(weight(last)) / f64::from(last.turns));
    let pairs = groups.iter().enumerate().map(|(k, a)| groups[k + 1..].iter().filter(|b| a.store || b.store).count()).sum::<usize>();
    let setup = (last.setup.len() + last.flush.len() + last.finish.len() + 12 + 2 * groups.len() + 5 * pairs) as f64;
    let mut least = ((setup / gain).ceil() as i64).max(last.turns.into());
    if !limits.each.is_empty() {
        // The first number may be one that ends the vector loop at once. Then what it has cost has to be little beside the scalar loop.
        least = least.max((16.0 * setup / f64::from(body.cost)).ceil() as i64);
    }
    let shifts = |v: &Version| v.body.iter().any(|i| matches!(i.op, Vop::By(..) | Vop::All(..)));
    if shifts(last) {
        // Bytes that become one word are up to seven turns. One round and what is left over took longer than the scalar loop for them.
        least = least.max(2 * i64::from(last.turns));
    }
    if rounds > most || least as u128 > most {
        return None;
    }
    let turns = versions.iter().map(|v| v.turns).max()?;

    // Now the instructions, the test for the number of turns first.
    let x0 = front.sum(&first.terms, first.c);
    let (small, large) = if up { (x0, c.limit) } else { (c.limit, x0) };
    let body_front = std::mem::take(&mut body.front);
    let needed = [c.limit, x0].into_iter().chain(first.terms.iter().map(|t| if let Sym::Inv(v) = t.0 { Op::V(v) } else { Op::I(0) }));
    let mut early = Vec::new();
    for o in needed {
        if let Op::V(v) = o {
            early.push(v);
        }
    }
    // The limit may be one of the values computed in front.
    let mut take = vec![false; body_front.len()];
    for k in (0..body_front.len()).rev() {
        if body_front[k].dst().is_some_and(|d| early.contains(&d)) {
            if body_front[k].access().is_some() && k >= body.always {
                // The test of the scalar loop comes first.
                return None;
            }
            take[k] = true;
            body_front[k].uses(|v| early.push(v));
        }
    }
    let mut moved: Vec<Inst> = Vec::new();
    let mut later: Vec<Inst> = Vec::new();
    for (i, early) in body_front.into_iter().zip(take) {
        if early {
            moved.push(i)
        } else {
            later.push(i)
        }
    }
    let moving = body.accesses.iter().any(|a| a.store) && moved.iter().any(|i| i.access().is_some());
    let first = search.then(|| First { count: body.count.clone(), least, insts: moved.clone(), moving });
    moved.append(&mut front.insts);
    front.insts = moved;
    if wraps && c.cc != Cc::Ne {
        front.test(Cond::cmp(c.cc, x0, c.limit))?;
    }
    let far = front.bin(BinOp::Sub, large, small);
    let closed = matches!(c.cc, Cc::Le | Cc::Ge);
    // `least` turns or more, which can be seen without a division.
    let stride = i64::try_from(step).ok()?;
    let enough = Op::I((least - 1).checked_mul(stride)?);
    front.test(Cond::cmp(if closed { Cc::Ge } else { Cc::G }, far, enough))?;
    for (u, o) in body.updates.iter().zip(&entry) {
        if matches!(u, Update::Chain(c) if c.test) {
            let dst = front.fresh();
            front.floats.push(dst);
            front.insts.push(Inst::FUn { op: FUnOp::Narrow, dst, a: *o });
            front.test(Cond::cmp(Cc::FEq, Op::V(dst), *o))?;
        }
    }
    let often = front.blocks.len();
    // The turns behind the first one, and that. `far` is not 0 here, and may be so large that
    // nothing can be added to it.
    let count = if step == 1 && !closed {
        far
    } else {
        let far = if closed { far } else { front.bin(BinOp::Sub, far, Op::I(1)) };
        let others = match far {
            Op::I(k) => Op::I(k / stride),
            _ if step.is_power_of_two() => front.bin(BinOp::ShrS, far, Op::I(step.trailing_zeros().into())),
            _ => {
                let dst = front.fresh();
                front.insts.push(Inst::Div { rem: false, dst, a: far, b: Op::I(stride) });
                Op::V(dst)
            }
        };
        front.bin(BinOp::Add, others, Op::I(1))
    };
    front.insts.extend(later);
    // Such a value may be one of those that the loop computes in every turn.
    for (v, r) in &limits.once {
        let least = front.constant(r.lo);
        let x = front.bin(BinOp::Sub, Op::V(*v), least);
        let count = front.constant(r.hi - r.lo + 1);
        front.test(Cond::cmp(Cc::UL, x, count))?;
    }

    let ptrs: Vec<Op> = groups.iter().zip(&bases).map(|(g, b)| front.sum(&g.terms, *b)).collect();
    in_memory(&body, &groups, &bases, &ptrs, count, &mut front)?;
    apart(&body, &groups, &bases, &ptrs, count, turns, &start, &mut front)?;

    // The operands.
    let mut args = vec![count];
    args.extend(&ptrs);
    let bits = |front: &mut Front, o: Op, float: bool| match o {
        Op::F(x) => Op::I(x as i64),
        _ if float => {
            let dst = front.fresh();
            front.insts.push(Inst::Conv { op: ConvOp::ToBits, dst, a: o });
            Op::V(dst)
        }
        _ => o,
    };
    let mut growth = Vec::new();
    for v in &values {
        let (o, step) = match v {
            Value::Inv(v) => (Op::V(*v), 0),
            Value::Start(k) => (entry[*k as usize], steps[*k as usize]),
        };
        let float = matches!(o, Op::V(v) if front.floats.contains(&v) || v < f.nv && f.class(v) == Class::Float);
        args.push(bits(&mut front, o, float));
        growth.push(step);
    }
    let mut reductions = Vec::new();
    for (u, o) in body.updates.iter().zip(&entry) {
        let op = match u {
            Update::Step(_) => continue,
            Update::Reduce(r) => r.op,
            Update::Last(_) => ReduceOp::Last,
            Update::Chain(_) => ReduceOp::Chain,
        };
        args.push(bits(&mut front, *o, op.float()));
        reductions.push(op);
    }
    let kernel = Kernel {
        versions,
        ptrs: groups.iter().map(|g| g.stride).collect(),
        values: growth,
        reductions,
        writes: body.accesses.iter().any(|a| a.store),
    };
    if kernel.args() > operands {
        return None;
    }
    Some(Made { front, kernel: Arc::new(kernel), args, updates: body.updates, single, entry, first, often })
}

/// Leaves out the values that no version puts into a register.
fn only_used(versions: &mut [Version], values: &mut Vec<Value>) {
    let mut to = vec![None; values.len()];
    let mut kept = Vec::new();
    for i in versions.iter_mut().flat_map(|v| &mut v.setup) {
        if let Vop::Splat(_, k) = &mut i.op {
            *k = *to[*k as usize].get_or_insert_with(|| {
                kept.push(values[*k as usize]);
                kept.len() as u16 - 1
            });
        }
    }
    *values = kept;
}

/// Whether `arm.rs` writes the code.
fn on_arm(isa: Isa) -> bool {
    matches!(isa, Isa::Neon | Isa::Words)
}

/// What one round of a version costs, in instructions.
fn weight(v: &Version) -> u32 {
    let own = |i: &Vi| match i.op {
        Vop::Copy | Vop::Const(_) => 0,
        op if v.isa == Isa::Words => words::cost(op),
        // `movmskpd`, a test and a jump.
        Vop::Leave { .. } => 3,
        Vop::LeaveAny => 2,
        Vop::MulHigh16 | Vop::MulHigh32 if v.isa == Isa::Neon => 3,
        // The address is one more.
        Vop::LoadLane(..) | Vop::Reverse(_) if v.isa == Isa::Neon => 2,
        Vop::FDiv(_) | Vop::FSqrt(_) => DIVISION * v.isa.bytes() / 16,
        _ => 1,
    };
    v.body.iter().map(own).sum::<u32>() + 2
}

/// The instructions that a version saves in a turn, if it is a quarter faster than the scalar loop, at a guess.
fn saving(body: &Body, v: &Version) -> Option<f64> {
    let turns = f64::from(v.turns);
    if let Some((scalar, vector)) = in_order(body, v) {
        return (scalar > 1.25 * vector).then_some((scalar - vector) * PER_CYCLE);
    }
    // ARM64 divides integers faster than most others do.
    let cost = body.cost - if on_arm(v.isa) { body.quotients * (QUOTIENT - 6) } else { 0 };
    (5 * weight(v) < 4 * cost * v.turns).then(|| f64::from(cost) - f64::from(weight(v)) / turns)
}

/// Instructions in a cycle, where nothing waits.
const PER_CYCLE: f64 = 3.0;

/// The cycles of a turn of the scalar loop and of the version, if floats go one after the other into a variable ([`Update::Chain`]).
///
/// Each step waits for the one before, in both loops. So a sum of numbers that are just there, or of products, gains nothing: the
/// other work of the turn has to take longer than these steps, or be a division, for which there is one unit that takes them
/// one after the other. The numbers are those of processors of the last ten years, towards the ones that gain less.
fn in_order(body: &Body, v: &Version) -> Option<(f64, f64)> {
    let arm = on_arm(v.isa);
    // Cycles of a step, and how long a division keeps its unit busy, of one number and of a register of 16 bytes.
    let (step, division) = if arm { (3.0, 2.0) } else { (3.5, 4.5) };
    // Processors for ARM64 begin more at once.
    let per_cycle = if arm { 5.0 } else { PER_CYCLE };
    let (mut sure, mut all, mut any) = (0f64, 0f64, false);
    let mut same = true;
    for u in &body.updates {
        let Update::Chain(c) = u else { continue };
        let time = |always: bool| {
            let each = c.links.iter().filter(|l| l.always || !always);
            each.map(|l| if l.op == FBinOp::Div { 4.0 * step } else { step }).sum::<f64>()
        };
        any = true;
        same &= c.links.iter().all(|l| l.always);
        sure = sure.max(time(true));
        all = all.max(time(false));
    }
    if !any {
        return None;
    }
    let divisions = v.body.iter().filter(|i| matches!(i.op, Vop::FDiv(_) | Vop::FSqrt(_))).count() as f64;
    let registers = f64::from(v.isa.bytes() / 16);
    let plain = f64::from(weight(v)) - divisions * f64::from(DIVISION) * registers;
    let vector = (plain / per_cycle).max(divisions * registers * division) / f64::from(v.turns);
    // The scalar loop may have few turns that take a step under a condition, and what goes into it: only its instructions
    // count then. (It rounds to binary32 as a part of the operation, but not in WebAssembly.)
    let rounded = if v.isa == Isa::Wasm { 0 } else { body.roundings };
    let plain = f64::from((body.cost - body.divisions * DIVISION).saturating_sub(rounded)) / per_cycle;
    let scalar = if same { plain.max(f64::from(body.divisions) * division) } else { plain };
    Some((scalar.max(sure), vector.max(all)))
}

/// Tests that what the vector loop may read though the scalar loop does not lies in the memory.
fn in_memory(body: &Body, groups: &[Group], bases: &[i64], ptrs: &[Op], count: Op, front: &mut Front) -> Option<()> {
    let mut size = None;
    let mut all: Option<Op> = None;
    let mut and = |front: &mut Front, x: Op| all = Some(all.map_or(x, |a| front.bin(BinOp::Or, a, x)));
    for (g, group) in groups.iter().enumerate() {
        let z = |k: usize| body.accesses[k].elem.bytes();
        let ends = |f: &dyn Fn(usize) -> bool| {
            let at = || group.at.iter().filter(|(k, _)| f(*k));
            Some((at().map(|a| a.1).min()?, at().map(|a| a.1 + z(a.0)).max()?))
        };
        // Between two bytes that the scalar loop touches in the same turn all are there.
        let sure = ends(&|k| body.exit == FALSE && body.accesses[k].when == TRUE);
        let open = |k: usize| {
            let c = group.at.iter().find(|a| a.0 == k).map_or(0, |a| a.1);
            sure.is_none_or(|(lo, hi)| c < lo || c + z(k) > hi)
        };
        let Some((lo, hi)) = ends(&open) else { continue };
        let m = match size {
            Some(m) => m,
            None => {
                let dst = front.fresh();
                front.insts.push(Inst::MemSize { dst });
                // No more turns than bytes in the memory, so that no product overflows.
                let left = front.bin(BinOp::Sub, Op::V(dst), count);
                and(front, left);
                *size.insert(Op::V(dst))
            }
        };
        let first = front.bin(BinOp::Add, ptrs[g], Op::I(lo - bases[g]));
        and(front, first);
        // The memory's size less the first address is at least the rest.
        // A memory has less than 2^47 bytes, so `way` is below 2^63.
        let s = group.stride;
        if !(-(1 << 15)..=1 << 15).contains(&s) {
            return None;
        }
        let over = front.bin(BinOp::Sub, m, first);
        and(front, over);
        let way = front.bin(BinOp::Mul, count, Op::I(s.abs()));
        if s >= 0 {
            // `count - 1` steps and one access.
            let left = front.bin(BinOp::Sub, over, way);
            let left = front.bin(BinOp::Sub, left, Op::I((hi - lo - s).max(0)));
            and(front, left);
        } else {
            let left = front.bin(BinOp::Sub, over, Op::I(hi - lo));
            and(front, left);
            let low = front.bin(BinOp::Sub, first, way);
            and(front, low);
        }
    }
    match all {
        Some(x) => front.test(Cond::cmp(Cc::Ge, x, Op::I(0))),
        None => Some(()),
    }
}

/// Tests that accesses of different groups do not touch the same bytes in different turns.
#[allow(clippy::too_many_arguments)]
fn apart(
    body: &Body,
    groups: &[Group],
    bases: &[i64],
    ptrs: &[Op],
    count: Op,
    turns: u32,
    start: &dyn Fn(&Linear) -> (Linear, i64),
    front: &mut Front,
) -> Option<()> {
    let mut tests = 0;
    let z = |k: usize| body.accesses[k].elem.bytes();
    // The first and the last byte, and one more, that a group touches in all turns.
    let mut spans: Vec<Option<(Op, Op)>> = vec![None; groups.len()];
    let mut span = |front: &mut Front, g: usize| {
        *spans[g].get_or_insert_with(|| {
            let group = &groups[g];
            let lo = group.at.iter().map(|a| a.1).min().unwrap_or(0).wrapping_sub(bases[g]);
            let hi = group.at.iter().map(|a| a.1 + z(a.0)).max().unwrap_or(0).wrapping_sub(bases[g]);
            let way = front.bin(BinOp::Mul, count, Op::I(group.stride));
            let end = front.bin(BinOp::Add, ptrs[g], way);
            let (low, high) = if group.stride < 0 { (end, ptrs[g]) } else { (ptrs[g], end) };
            (front.bin(BinOp::Add, low, Op::I(lo)), front.bin(BinOp::Add, high, Op::I(hi)))
        })
    };
    let disjoint = |front: &mut Front, x: (Op, Op), y: (Op, Op)| {
        // Both ends are addresses in the memory or just behind it: the scalar loop has the same.
        // `x.1 <= y.0 || y.1 <= x.0`, as the sign of a product of differences would overflow.
        let below = front.fresh();
        front.insts.push(Inst::Set { dst: below, cond: Cond::cmp(Cc::Le, x.1, y.0) });
        let above = front.fresh();
        front.insts.push(Inst::Set { dst: above, cond: Cond::cmp(Cc::Le, y.1, x.0) });
        let either = front.bin(BinOp::Or, Op::V(below), Op::V(above));
        front.test(Cond::cmp(Cc::Ne, either, Op::I(0)))
    };
    for (p, a) in groups.iter().enumerate() {
        for (q, b) in groups.iter().enumerate().skip(p + 1).filter(|(_, b)| a.store || b.store) {
            tests += 1;
            if a.stride != b.stride || a.stride == 0 {
                let (x, y) = (span(front, p), span(front, q));
                disjoint(front, x, y)?;
                continue;
            }
            // The distances from `p` to `q` at which an access of an earlier turn that comes
            // later in the turn meets one of a later turn, all of them between two numbers.
            let ends = [i128::from(a.stride), i128::from(a.stride) * i128::from(turns - 1)];
            let (near, far) = (ends[0].min(ends[1]), ends[0].max(ends[1]));
            let mut bad: Option<(i128, i128)> = None;
            for (i, ci) in &a.at {
                for (j, cj) in &b.at {
                    if !body.accesses[*i].store && !body.accesses[*j].store {
                        continue;
                    }
                    let (ci, cj) = (i128::from(ci.wrapping_sub(bases[p])), i128::from(cj.wrapping_sub(bases[q])));
                    let range = if i < j {
                        let d = cj - ci;
                        (near - i128::from(z(*j)) - d, far + i128::from(z(*i)) - d)
                    } else {
                        let d = ci - cj;
                        (d - far - i128::from(z(*j)), d - near + i128::from(z(*i)))
                    };
                    bad = Some(bad.map_or(range, |b| (b.0.min(range.0), b.1.max(range.1))));
                }
            }
            let Some((lo, hi)) = bad else { continue };
            let width = i64::try_from(hi - lo - 1).ok().filter(|w| *w < 1 << 30)? as u64;
            let d = front.bin(BinOp::Sub, ptrs[q], ptrs[p]);
            let d = front.bin(BinOp::Sub, d, Op::I(i64::try_from(lo + 1).ok()?));
            // The bad distances are now 0 to `width - 1`.
            let round = width.next_power_of_two();
            if round - width < 8 {
                front.test(Cond { test: true, cc: Cc::Ne, a: d, b: Op::I(-(round as i64)) })?;
            } else {
                // Two small arrays with nothing in between are often not much further apart. Below 0
                // if `d` is, or if it is `width` or more.
                let rest = front.bin(BinOp::Sub, Op::I(width as i64 - 1), d);
                let either = front.bin(BinOp::Or, rest, d);
                front.test(Cond::cmp(Cc::L, either, Op::I(0)))?;
            }
        }
        // What is read once in front of the loop is not written in it.
        for (at, elem) in body.fixed.iter().filter(|_| a.store) {
            tests += 1;
            let (first, _) = start(at);
            let lo = front.sum(&first.terms, first.c);
            let hi = front.bin(BinOp::Add, lo, Op::I(elem.bytes()));
            let y = span(front, p);
            disjoint(front, (lo, hi), y)?;
        }
    }
    (tests <= MAX_TESTS).then_some(())
}

impl Made {
    /// Returns the headers of the copies of the loop that do the first turns, if there are any.
    fn apply(self, f: &mut Fun, cfg: &Cfg, l: u32) -> Option<Vec<B>> {
        let Made { mut front, kernel, args, updates, single, entry, first, often } = self;
        let h = cfg.loops[l as usize].header;
        // The new values of the header's parameters.
        let done = front.fresh();
        let mut rets = vec![done];
        let mut insts = Vec::new();
        let mut next = Vec::new();
        for (u, o) in updates.iter().zip(&entry) {
            next.push(match u {
                Update::Step(s) => {
                    let way = with(&mut front, &mut insts, |f| f.bin(BinOp::Mul, Op::V(done), Op::I(*s)));
                    with(&mut front, &mut insts, |f| f.bin(BinOp::Add, *o, way))
                }
                Update::Last(_) => {
                    rets.push(front.fresh());
                    Op::V(front.nv - 1)
                }
                Update::Reduce(_) | Update::Chain(_) => {
                    let ret = front.fresh();
                    rets.push(ret);
                    let mut x = Op::V(ret);
                    let wrap = if let Update::Reduce(r) = u { r.wrap } else { None };
                    if matches!(u, Update::Chain(_)) || matches!(u, Update::Reduce(r) if r.op.float()) {
                        let dst = front.fresh();
                        front.floats.push(dst);
                        insts.push(Inst::Conv { op: ConvOp::FromBits, dst, a: x });
                        x = Op::V(dst);
                    }
                    if let Some(w) = wrap {
                        x = with(&mut front, &mut insts, |f| {
                            if w.signed {
                                let up = Op::I(64 - i64::from(w.bits));
                                let high = f.bin(BinOp::Shl, x, up);
                                f.bin(BinOp::ShrS, high, up)
                            } else {
                                f.bin(BinOp::And, x, Op::I((1 << w.bits) - 1))
                            }
                        });
                        // The number before the first turn need not be one that fits. If the kernel
                        // does no turn, this cuts it off all the same, which does no harm: a search
                        // has done a scalar turn before, any other loop does one now.
                    }
                    x
                }
            });
        }
        let mut last = std::mem::take(&mut front.insts);
        last.push(Inst::Vector { kernel, args, rets });
        last.append(&mut insts);

        f.nv = f.nv.max(front.nv);
        front.floats.iter().for_each(|v| f.set_class(*v, Class::Float));
        let old = f.blocks[h as usize].params.clone();
        let params: Vec<V> = old.iter().map(|p| f.fresh_like(*p)).collect();
        let to = Edge { to: h, args: params.iter().map(|p| Op::V(*p)).collect() };
        let join = f.add_block(params, vec![], Term::Jmp(to));
        let mut at = f.add_block(vec![], last, Term::Jmp(Edge { to: join, args: next }));
        f.blocks[at as usize].rare = often > 0;
        for (k, (insts, cond)) in front.blocks.into_iter().enumerate().rev() {
            let no = Edge { to: join, args: entry.clone() };
            at = f.add_block(vec![], insts, Term::Br { cond, t: Edge { to: at, args: vec![] }, f: no });
            // Short loops are not to be slower for it.
            f.blocks[at as usize].rare = often > 0 && k >= often;
        }
        if !single {
            f.blocks[at as usize].params = entry.iter().map(|o| if let Op::V(v) = o { *v } else { unreachable!("a parameter") }).collect();
        }
        if first.is_some() {
            f.blocks[join as usize..].iter_mut().for_each(|b| b.rare = true);
        }
        let first = first.map(|x| x.apply(f, cfg, l, at));
        let at = first.as_ref().map_or(at, |x| x.enter);
        for p in cfg.preds[h as usize].iter().filter(|p| !cfg.in_loop(**p, l)) {
            let Block { term, .. } = &mut f.blocks[*p as usize];
            for e in term.edges_mut().filter(|e| e.to == h) {
                e.to = at;
                if single {
                    e.args.clear();
                }
            }
        }
        first.map(|x| x.finish(f))
    }
}

/// `g` with its instructions behind `insts` and not those of `front`.
fn with(front: &mut Front, insts: &mut Vec<Inst>, g: impl FnOnce(&mut Front) -> Op) -> Op {
    std::mem::swap(&mut front.insts, insts);
    let x = g(front);
    std::mem::swap(&mut front.insts, insts);
    x
}
