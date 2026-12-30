//! Optimising Wasm emitter (`Options { optimize: true }`), next to the straightforward one in
//! `wasm.rs`, which stays the reference and the fallback. The module around the functions is
//! the same (`wasm::assemble`).
//!
//! # Pipeline
//!
//! The functions go through the same middle end as for x86-64 (`middle.rs`, `mopt.rs`), with
//! the options of [`Traits::wasm`]. Then, function by function:
//! 1. [`shape`] finds structured control flow for the graph;
//! 2. [`Select`] picks Wasm instructions ([`Node`]) for the instructions of each block, still
//!    on values;
//! 3. [`stack`] puts as many values as it can on the operand stack;
//! 4. [`locals`] gives the others locals;
//! 5. [`encode`] writes the bytes.
//!
//! # Value types
//!
//! A value of the graph is an `i64` or, if its class is `Float`, an `f64`. Conditions, addresses
//! and the halves of values of which no more is needed are `i32`. Each value has its type
//! ([`Vt`]), and only values of the same type share locals. The pairs of `slp.rs` are `v128`.
//! To add another one:
//! - a member of `Vt` and of `Vt::ALL`, and `Vt::zero` with a new kind of [`Arg`] for constants;
//! - `Vt::of` for the class that such values of the graph have;
//! - their instructions in `Select::inst`, as [`Code::Prefixed`] (0xFD is that of vectors) or
//!   another member of `Code`, which `stack.rs` turns into instructions, with the [`Order`]
//!   that says what they may swap places with; those with an effect in `mopt::effects`, too.
//!
//! Locals, calls and results of functions, and the globals in which `resume.rs` saves values
//! then work for it as they do for the others. The host interface takes no such values.
//!
//! # Floats
//!
//! What a program sees of a NaN is one fixed pattern of bits, while Wasm leaves the bits of a
//! result open. So NaNs are left alone in locals and are made canonical where their bits
//! can be seen; `mir.rs` puts the instructions for that in. A condition that a comparison does
//! *not* hold is not the opposite comparison, as neither holds for a NaN ([`Select::cond`]).
//!
//! # Addresses
//!
//! The engine traps for an address that is not in the memory, but takes only 32 bits of it.
//! With `Options::bounds_checks` an access outside the 32-bit range traps, too, as in
//! `wasm.rs`, and never touches the byte that is left when the address is cut; see
//! [`Select::address`]. Without, addresses are cut: `vow` has a proof that they are in range.
//!
//! # Limits
//!
//! Functions over `mir::MAX_INSTS` instructions, `MAX_FRAME_SLOTS` locals or
//! `MAX_WASM_FUNCTION_BYTES` bytes, and control flow nested too deep, are reported as
//! `ErrorKind::Limit`; the caller then falls back to `wasm.rs`.

mod address;
mod lanes;
mod locals;
mod resume;
mod shape;
mod stack;
pub(crate) mod turns;

use crate::check::Validated;
use crate::limits::{MAX_FRAME_SLOTS, MAX_PROGRAM_BYTES, MAX_WASM_FUNCTION_BYTES, MAX_WASM_MEMORY};
use crate::middle::{call_sites, each_of, middle};
use crate::mir::{
    min_max, Addr, BinOp, Cc, Cfg, Class, Cond, ConvOp, Edge, Elem, FBinOp, FUnOp, Fun, Inst, Map, Op, RtFn, Term, WideOp, B, NONE, V,
};
use crate::mopt::{self, Traits};
use crate::range::{Range, Walk, ALL};
use crate::vector::{self, wasm::Kernels, Isa};
use crate::wasm::{self, op, sleb, uleb, Indices, Shared};
use crate::wasmpar::{self, atomic};
use crate::x86par::{Records, Routine};
use crate::{BackendError, Options, Vectors};
use address::{Addresses, Known, Part, Step, NOWHERE};
use shape::{End, Item};
use stack::{Ins, Uses};
use turns::Turns;
use vow_ir::{Program, MAX_SYS_ARGS};

/// A value type; the number is its encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Vt {
    I32 = op::I32,
    I64 = op::I64,
    F64 = op::F64,
    /// A pair.
    V128 = 0x7B,
}

impl Vt {
    /// Every value type there is.
    const ALL: [Vt; 4] = [Vt::I64, Vt::I32, Vt::F64, Vt::V128];

    /// The type of a value of the graph.
    fn of(class: Class) -> Vt {
        match class {
            Class::Int => Vt::I64,
            Class::Float => Vt::F64,
            Class::Pair => Vt::V128,
            Class::Quad => unreachable!("`simd::lanewise::lower` makes halves"),
        }
    }

    fn zero(self) -> Arg {
        match self {
            Vt::I32 => Arg::I32(0),
            Vt::I64 => Arg::I64(0),
            Vt::F64 => Arg::F64(0),
            Vt::V128 => unreachable!("no function returns a pair"),
        }
    }
}

/// An operand: a value, or a constant of the type the instruction takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Arg {
    V(u32),
    I32(i32),
    I64(i64),
    /// By its bits.
    F64(u64),
}

impl Arg {
    fn value(self) -> Option<u32> {
        match self {
            Arg::V(v) => Some(v),
            _ => None,
        }
    }
}

/// What a [`Node`] does with its operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Code {
    /// An instruction of one byte.
    Num(u8),
    /// Two of them, the second with the result of the first.
    Both(u8, u8),
    /// An instruction with this first byte, for those that came later, and this number.
    Prefixed(u8, u32),
    /// A load or store at the first operand plus the offset. With numbers of 32 bits also the
    /// conversion from or to 64.
    Mem {
        op: u8,
        offset: u32,
    },
    /// A vector instruction with this number.
    Simd(u32, Imm),
    /// The same for an atomic access of a word.
    Atomic {
        op: u8,
        offset: u32,
    },
    /// The size of the memory in a module with threads.
    SharedSize,
    Call(u32),
    GlobalGet(u32),
    GlobalSet(u32),
    /// Stops the program if the operand is not 0.
    TrapIf,
    /// Each operand to the result with its number, all at once.
    Move,
    /// Saves its operands for when the function is entered again, and says that its results
    /// are back (`resume.rs`).
    Save,
    Restored,
    /// Leaves its operands on the stack for the end of the block.
    End,
}

/// What stands behind the number of a vector instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Imm {
    None,
    /// The offset of a load or store of 16 bytes.
    Offset(u32),
    Lane(u8),
    /// The lanes of 64 bits that a shuffle takes, from the four of both operands.
    Lanes(u8, u8),
    Const(u64, u64),
}

/// What a node may swap places with (see `stack.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Order {
    /// Depends on its operands only.
    Pure,
    /// Reads the memory or its size.
    Read,
    /// Writes, or is seen outside, or may not return.
    Effect,
    /// A test that programs without errors pass. Reads that come before it may be done behind it.
    Check,
}

/// A Wasm instruction on values.
#[derive(Clone, Debug)]
struct Node {
    code: Code,
    order: Order,
    args: Vec<Arg>,
    dsts: Vec<u32>,
}

pub(crate) fn emit(program: &Program, validated: &Validated, options: &Options) -> Result<Vec<u8>, BackendError> {
    mopt::start_checks();
    let vectors = options.vectors != Vectors::Off && !options.bounds_checks;
    let traits = Traits { pairs: vectors, ..if options.small { Traits::wasm_small() } else { Traits::wasm() } };
    let mut roots = vec![program.main.0];
    roots.extend(program.exports.iter().map(|e| e.func.0));
    let records = Records::for_wasm(program, &validated.layout);
    let mut module = middle(program, validated, &records, &traits, &roots, options.workers)?;
    if !records.targets.is_empty() {
        // `run`. A thread of its own is as rare as the one of `main`.
        roots.push(program.funcs.len() as u32);
    }
    if vectors && !options.small {
        vector::run(&mut module, &[Isa::Wasm], vector::MAX_ARGS, options.workers)?;
    }
    let order = module.order.clone();
    // The smallest module only has ways out of the loops that `main` runs: an export is called again soon.
    let rare = rare(&module.funs, &order, if options.small { &roots[..1] } else { &roots });
    let layout = &validated.layout;
    let slots = |ty| (0..layout.slots(ty)).map(|s| Vt::of(layout.class(ty, s))).collect();
    let mut results: Vec<Vec<Vt>> = program.funcs.iter().map(|f| slots(f.ret)).collect();
    results.push(Vec::new()); // `run`
    for f in module.funs.iter().flatten() {
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            if let Inst::Call { func, rets, .. } = i {
                results[*func as usize] = types(f, rets.iter().map(|r| Op::V(*r)));
            }
        }
    }
    let mut turns = validated.uses.turns.then(|| Turns::new(&module.funs, options.small));
    for (i, f, _) in each_of(&mut module, options.workers, |f, effects| mopt::finish(f, effects, &traits))? {
        module.funs[i] = Some(f);
    }
    let (mut total, mut kernels) = (0, Kernels::default());
    wasm::assemble(program, validated, &records, &order, |i, shared, idx| {
        let mut f = module.funs[i].take().expect("reached functions are kept");
        if let Some(t) = &mut turns {
            t.count(&mut f, i);
        }
        let vectors =
            f.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| if let Inst::Vector { kernel, .. } = i { Some(kernel) } else { None });
        vectors.for_each(|k| kernels.add(k, idx.extra, idx.base(), shared));
        let cfg = Cfg::new(&f);
        let returned = f.blocks.iter().find_map(|b| match &b.term {
            Term::Ret(vals) => Some(types(&f, vals.iter().copied())),
            _ => None,
        });
        // For a function that never returns, what its callers expect.
        let results = returned.unwrap_or_else(|| std::mem::take(&mut results[i]));
        let ty = shared.types.index_of(codes(&types(&f, f.params.iter().map(|p| Op::V(*p)))), codes(&results));
        shared.retyped.push((i, ty));
        let code = if rare[i] && !cfg.loops.is_empty() {
            // `main` is called once, and a turn of its loops may take long. Others are more
            // likely to be called again, and then with loops that make few turns.
            let again = Again { results: &results, start: if i == program.main.0 as usize { 2 } else { 16 } };
            let code = function(&f, &cfg, Some(again), options, shared, idx, &kernels)?;
            total += code.len() as u64;
            let body = idx.extra + shared.extra.len() as u32;
            shared.extra.push((ty, code));
            resume::again(body, f.params.len() as u32, &results, shared)
        } else {
            function(&f, &cfg, None, options, shared, idx, &kernels)?
        };
        total += code.len() as u64;
        if total + kernels.size > MAX_PROGRAM_BYTES {
            return Err(BackendError::limit("the optimised program exceeds the code size limit"));
        }
        Ok(code)
    })
}

/// The value types of operands of `f`.
fn types(f: &Fun, ops: impl Iterator<Item = Op>) -> Vec<Vt> {
    ops.map(|o| Vt::of(f.class_of(o))).collect()
}

fn codes(types: &[Vt]) -> Vec<u8> {
    types.iter().map(|t| *t as u8).collect()
}

/// Which functions run about once: those called from outside, or from one place that is in no
/// loop of such a function. `order` has functions before their callers.
fn rare(funs: &[Option<Fun>], order: &[usize], roots: &[u32]) -> Vec<bool> {
    let mut calls = vec![0; funs.len()];
    let mut root = vec![false; funs.len()];
    roots.iter().for_each(|f| root[*f as usize] = true);
    funs.iter().flatten().for_each(|f| call_sites(f, |g| calls[g as usize] += 1));
    let mut rare = vec![false; funs.len()];
    for &i in order.iter().rev() {
        rare[i] |= root[i] && calls[i] == 0;
        if !rare[i] {
            continue;
        }
        let f = funs[i].as_ref().expect("reached functions are kept");
        let cfg = Cfg::new(f);
        for (_, block) in f.blocks.iter().enumerate().filter(|(b, _)| cfg.depth[*b] == 0) {
            for x in &block.insts {
                if let Inst::Call { func, .. } = x {
                    let g = *func as usize;
                    rare[g] |= calls[g] == 1 && !root[g];
                }
            }
        }
    }
    rare
}

/// How a function is left and entered again.
struct Again<'a> {
    /// The types of its results.
    results: &'a [Vt],
    /// About the turns of its loops before it is left for the first time.
    start: i32,
}

/// How the blocks of `f` end.
fn ends(f: &Fun) -> Vec<End> {
    f.blocks
        .iter()
        .map(|b| match &b.term {
            Term::Jmp(e) => End::Jump(e.to),
            Term::Br { t, f, .. } => End::Branch(t.to, f.to),
            Term::Switch { edges, .. } => End::Table(edges.iter().map(|e| e.to).collect()),
            Term::Ret(_) | Term::Tail { .. } => End::Return,
            Term::Exit(_) => End::Stop,
        })
        .collect()
}

/// The code of a function, with its locals and length but without the length of the whole.
/// With `again` its loops can be left and entered again (`resume.rs`).
fn function(
    f: &Fun,
    cfg: &Cfg,
    again: Option<Again>,
    options: &Options,
    shared: &mut Shared,
    idx: &Indices,
    kernels: &Kernels,
) -> Result<Vec<u8>, BackendError> {
    let ends = ends(f);
    // `x != 0` is longer than `x == 0`.
    let long = |b: B| match &f.blocks[b as usize].term {
        Term::Br { cond, .. } => match cond.cc {
            Cc::Ne => !cond.test && cond.b == Op::I(0),
            Cc::FNlt | Cc::FNle => true,
            _ => false,
        },
        _ => false,
    };
    let plan = again.as_ref().and_then(|_| resume::Plan::new(f, cfg, &ends));
    let (nodes, ty, items, plan) = match plan {
        None => {
            let shape = shape::shape(cfg, &ends, long)?;
            let (nodes, ty) = select(f, cfg, options, idx, kernels, |b| shape.negate[b as usize]);
            (nodes, ty, shape.items, None)
        }
        Some(p) => {
            let again = again.expect("asked for");
            let shape = shape::shape(&p.cfg, &p.ends, |b| p.original(b).is_some_and(long))?;
            let (nodes, mut ty) = select(f, cfg, options, idx, kernels, |b| shape.negate[p.home(b) as usize]);
            let nodes = p.fill(nodes, &mut ty, &f.params, again.results, again.start, &shape.negate, shared);
            (nodes, ty, shape.items, Some(p))
        }
    };
    let cfg = plan.as_ref().map_or(cfg, |p| &p.cfg);
    let uses = count(&nodes, ty.len());
    let (mut def, mut left) = (vec![u32::MAX; ty.len()], vec![0; ty.len()]);
    let mut code: Vec<Vec<Ins>> = nodes.iter().map(|n| stack::code(n, &uses, &mut def, &mut left)).collect();
    if let Some(p) = &plan {
        // Behind the operand of the jump, whose local may be needed for something else.
        code[p.pick() as usize].push(Ins::Restore);
    }
    let locals = locals::assign(cfg, &code, &f.params, &ty, plan.is_some());
    if locals.count as u64 > MAX_FRAME_SLOTS {
        return Err(BackendError::limit("too many locals for the optimising Wasm emitter"));
    }
    // The global of each local that is saved.
    let mut saved = vec![NONE; locals.count];
    let mut taken = Vt::ALL.map(|t| (t, resume::reserved(t)));
    for i in code.iter().flatten() {
        if let Ins::Save(v) = i {
            let global = &mut saved[locals.of[*v as usize] as usize];
            if *global == NONE {
                let n = taken.iter_mut().find(|n| n.0 == ty[*v as usize]).expect("all types are listed");
                *global = shared.global(n.0 as u8, n.1);
                n.1 += 1;
            }
        }
    }
    let body = encode(items, &code, &locals.groups, &Names { local: &locals.of, saved: &saved }, shared);
    if body.len() as u64 > MAX_WASM_FUNCTION_BYTES {
        return Err(BackendError::limit("function too large for the optimising Wasm emitter"));
    }
    Ok(body)
}

/// Counts the uses of each value, and drops what computes a value nothing needs. Reads stay:
/// what follows them may rely on their address being in range.
fn count(nodes: &[Vec<Node>], values: usize) -> Uses {
    let mut total = vec![0u32; values];
    for n in nodes.iter().flatten() {
        n.args.iter().filter_map(|a| a.value()).for_each(|v| total[v as usize] += 1);
    }
    Uses { total }
}

// ---------------------------------------------------------------------------------------
// Instructions

/// The largest address there is, and more.
const LAST: i64 = MAX_WASM_MEMORY - 1;
/// Addresses this far below 0 are cut to ones above [`LAST`], which are never in the memory.
const GUARD: i64 = (1 << 32) - MAX_WASM_MEMORY;

struct Select<'a> {
    walk: Option<Walk<'a>>,
    addresses: Addresses<'a>,
    /// Addresses are tested where nothing shows that they have 32 bits.
    tests: bool,
    idx: &'a Indices,
    kernels: &'a Kernels,
    ty: Vec<Vt>,
    /// What a value of the graph stands for, if not for itself: a copy or a constant.
    same: Vec<Option<Op>>,
    /// An `i32` that is equal to the value, for a truth value.
    truth: Vec<Option<u32>>,
    /// What a value is the negative of, if it is made that way.
    negative: Map<V, Arg>,
    /// The instructions of the blocks that are done.
    nodes: Vec<Vec<Node>>,
    /// Those of the block at hand.
    out: Vec<Node>,
}

/// The instructions of each block, and the type of each value. Values keep the numbers they
/// have in `f`; new ones follow.
fn select(
    f: &Fun,
    cfg: &Cfg,
    options: &Options,
    idx: &Indices,
    kernels: &Kernels,
    negate: impl Fn(B) -> bool,
) -> (Vec<Vec<Node>>, Vec<Vt>) {
    let mut s = Select {
        walk: Walk::new(f, cfg, LAST),
        addresses: Addresses::new(f, cfg),
        tests: options.bounds_checks,
        idx,
        kernels,
        ty: (0..f.nv).map(|v| Vt::of(f.class(v))).collect(),
        same: vec![None; f.nv as usize],
        truth: vec![None; f.nv as usize],
        negative: Map::default(),
        nodes: vec![Vec::new(); f.blocks.len()],
        out: Vec::new(),
    };
    let children = cfg.children(f.blocks.len());
    // Down the dominator tree, so that definitions come before uses: (block, next child, what
    // `close` needs).
    let mut path: Vec<(B, usize, (usize, usize))> = vec![(0, 0, (0, 0))];
    while let Some(&mut (b, ref mut child, ref mut mark)) = path.last_mut() {
        if *child == 0 {
            *mark = (s.walk.as_mut().map_or(0, |w| w.open(b)), s.addresses.open());
            s.enter(b);
            let block = &f.blocks[b as usize];
            for i in &block.insts {
                s.inst(i);
                if let Some(w) = &mut s.walk {
                    w.step(i);
                }
            }
            s.end(&block.term, f, negate(b));
            s.nodes[b as usize] = std::mem::take(&mut s.out);
        }
        match children[b as usize].get(*child) {
            Some(&c) => {
                *child += 1;
                path.push((c, 0, (0, 0)));
            }
            None => {
                if let Some(w) = &mut s.walk {
                    w.close(mark.0);
                }
                s.addresses.close(mark.1);
                path.pop();
            }
        }
    }
    drop_unused(&mut s.nodes, s.ty.len());
    (s.nodes, s.ty)
}

/// Drops pure instructions whose values nothing needs.
fn drop_unused(nodes: &mut [Vec<Node>], values: usize) {
    let mut uses = count(nodes, values).total;
    let mut dead: Vec<Vec<bool>> = nodes.iter().map(|b| vec![false; b.len()]).collect();
    // A value is computed from ones that were made before it, most often in the same block.
    let mut again = true;
    while std::mem::take(&mut again) {
        for (block, dead) in nodes.iter().zip(&mut dead) {
            for (n, dead) in block.iter().zip(dead).rev() {
                if !*dead && n.order == Order::Pure && n.code != Code::End && n.dsts.iter().all(|d| uses[*d as usize] == 0) {
                    *dead = true;
                    n.args.iter().filter_map(|a| a.value()).for_each(|v| {
                        uses[v as usize] -= 1;
                        again |= uses[v as usize] == 0;
                    });
                }
            }
        }
    }
    for (block, dead) in nodes.iter_mut().zip(dead) {
        let mut dead = dead.into_iter();
        block.retain(|_| dead.next() != Some(true));
    }
}

fn opcode(o: BinOp) -> u8 {
    match o {
        BinOp::Add => op::I64_ADD,
        BinOp::Sub => op::I64_SUB,
        BinOp::Mul => op::I64_MUL,
        BinOp::And => op::I64_AND,
        BinOp::Or => op::I64_OR,
        BinOp::Xor => op::I64_XOR,
        BinOp::Shl => op::I64_SHL,
        BinOp::ShrU => op::I64_SHR_U,
        BinOp::ShrS => op::I64_SHR_S,
        BinOp::Rotl => op::I64_ROTL,
        BinOp::Rotl32 => unreachable!("not made for Wasm"),
    }
}

fn root(same: &[Option<Op>], mut o: Op) -> Op {
    while let Op::V(v) = o {
        match same[v as usize] {
            Some(s) => o = s,
            None => break,
        }
    }
    o
}

impl Select<'_> {
    fn fresh(&mut self, ty: Vt) -> u32 {
        self.ty.push(ty);
        self.ty.len() as u32 - 1
    }

    fn put(&mut self, code: Code, order: Order, args: Vec<Arg>, dsts: Vec<u32>) {
        self.out.push(Node { code, order, args, dsts });
    }

    /// A pure instruction with a new result.
    fn num(&mut self, ty: Vt, o: u8, args: &[Arg]) -> Arg {
        let dst = self.fresh(ty);
        self.put(Code::Num(o), Order::Pure, args.to_vec(), vec![dst]);
        Arg::V(dst)
    }

    /// What `o` stands for.
    fn root(&self, o: Op) -> Op {
        root(&self.same, o)
    }

    /// All of `o`: an `i64` or an `f64`.
    fn wide(&self, o: Op) -> Arg {
        match self.root(o) {
            Op::V(v) => Arg::V(v),
            Op::I(k) => Arg::I64(k),
            Op::F(k) => Arg::F64(k),
        }
    }

    /// The low 32 bits of `o`.
    fn low(&mut self, o: Op) -> Arg {
        match self.root(o) {
            Op::I(k) => Arg::I32(k as i32),
            Op::V(v) => match self.truth[v as usize] {
                Some(t) => Arg::V(t),
                None => self.num(Vt::I32, op::I32_WRAP_I64, &[Arg::V(v)]),
            },
            Op::F(_) => unreachable!("a float where an integer belongs"),
        }
    }

    fn range(&self, o: Op) -> Range {
        self.walk.as_ref().map_or(ALL, |w| w.at(o))
    }

    /// Whether `o` is an unsigned 32-bit number.
    fn short(&self, o: Op) -> bool {
        let r = self.range(o);
        r.lo >= 0 && r.hi <= i64::from(u32::MAX)
    }

    /// An `i32` that is 0 if and only if `c` does not hold; 1 otherwise if `exact`.
    fn cond(&mut self, c: Cond, exact: bool) -> Arg {
        if let Some(b) = c.known() {
            return Arg::I32(i32::from(b));
        }
        let (mut a, mut b, mut cc) = (c.a, c.b, c.cc);
        if cc.float() {
            // `a >= b` is not the opposite of `a < b`: with a NaN neither holds.
            let (o, opposite) = match cc {
                Cc::FEq => (op::F64_EQ, false),
                Cc::FNe => (op::F64_NE, false),
                Cc::FLt => (op::F64_LT, false),
                Cc::FNlt => (op::F64_LT, true),
                Cc::FLe => (op::F64_LE, false),
                Cc::FNle => (op::F64_LE, true),
                _ => unreachable!("the others compare integers"),
            };
            let holds = self.num(Vt::I32, o, &[self.wide(a), self.wide(b)]);
            return if opposite { self.num(Vt::I32, op::I32_EQZ, &[holds]) } else { holds };
        }
        if matches!(self.root(a), Op::I(_)) {
            std::mem::swap(&mut a, &mut b);
            cc = cc.swap();
        }
        // The value that is compared with 0, if that is what `c` does.
        let tested = if c.test {
            if self.short(a) || self.short(b) {
                let args = [self.low(a), self.low(b)];
                let both = self.num(Vt::I32, op::I32_AND, &args);
                Some(both)
            } else {
                let both = self.num(Vt::I64, op::I64_AND, &[self.wide(a), self.wide(b)]);
                if cc == Cc::E {
                    return self.num(Vt::I32, op::I64_EQZ, &[both]);
                }
                return self.num(Vt::I32, op::I64_NE, &[both, Arg::I64(0)]);
            }
        } else if matches!(cc, Cc::E | Cc::Ne) && self.root(b) == Op::I(0) && self.short(a) {
            Some(self.low(a))
        } else {
            None
        };
        if let Some(x) = tested {
            let is_truth = !c.test && self.range(a).hi <= 1;
            return match cc {
                Cc::E => self.num(Vt::I32, op::I32_EQZ, &[x]),
                _ if !exact || is_truth => x,
                _ => {
                    let zero = self.num(Vt::I32, op::I32_EQZ, &[x]);
                    self.num(Vt::I32, op::I32_EQZ, &[zero])
                }
            };
        }
        let (x, y) = (self.wide(a), self.wide(b));
        if cc == Cc::E && y == Arg::I64(0) {
            return self.num(Vt::I32, op::I64_EQZ, &[x]);
        }
        let o = match cc {
            Cc::E => op::I64_EQ,
            Cc::Ne => op::I64_NE,
            Cc::L => op::I64_LT_S,
            Cc::Ge => op::I64_GE_S,
            Cc::Le => op::I64_LE_S,
            Cc::G => op::I64_GT_S,
            Cc::UL => op::I64_LT_U,
            Cc::UGe => op::I64_GE_U,
            Cc::ULe => op::I64_LE_U,
            Cc::UG => op::I64_GT_U,
            _ => unreachable!("the others compare floats"),
        };
        self.num(Vt::I32, o, &[x, y])
    }

    /// Starts block `b`: where it is the header of a loop, addresses in the loop are tested
    /// in front of it.
    fn enter(&mut self, b: B) {
        let (same, walk) = (&self.same, &self.walk);
        let at = |o: Op| walk.as_ref().map_or(ALL, |w| w.at(root(same, o)));
        let Some((front, firsts)) = self.addresses.enter(b, |o| root(same, o), at) else { return };
        if !self.tests {
            return;
        }
        for a in firsts {
            let mut made: Vec<Arg> = Vec::new();
            for s in &a.steps {
                let x = match *s {
                    Step::Take(o) => self.wide(o),
                    Step::Make(op, x, y) => self.num(Vt::I64, opcode(op), &[made[x], made[y]]),
                };
                made.push(x);
            }
            let (base, index) = (made[a.base], made[a.index]);
            let address = self.sum(base, index, a.sum.2, a.disp);
            let over = self.num(Vt::I32, op::I64_GT_U, &[address, Arg::I64(LAST)]);
            let low = self.num(Vt::I32, op::I32_WRAP_I64, &[address]);
            let away = self.num(Vt::I32, op::I32_SUB, &[Arg::I32(NOWHERE as i32), low]);
            let mut by = self.num(Vt::I32, op::SELECT, &[away, Arg::I32(0), over]);
            if a.part != Part::More {
                let part = self.num(Vt::I32, op::I32_WRAP_I64, &[if a.part == Part::Base { base } else { index }]);
                by = self.num(Vt::I32, op::I32_ADD, &[part, by]);
            }
            if a.disp != 0 {
                by = self.num(Vt::I32, op::I32_ADD, &[by, Arg::I32(a.disp as i32)]);
            }
            self.addresses.carry(&a, by.value().expect("a result"));
        }
        // Before what ends the block.
        let new = std::mem::take(&mut self.out);
        let nodes = &mut self.nodes[front as usize];
        let end = nodes.len() - usize::from(matches!(nodes.last(), Some(Node { code: Code::Move | Code::End, .. })));
        nodes.splice(end..end, new);
    }

    /// `base + (index << shift) + disp` in 64 bits.
    fn sum(&mut self, base: Arg, index: Arg, shift: u8, disp: i64) -> Arg {
        let mut sum = base;
        if index != Arg::I64(0) {
            let index = if shift == 0 { index } else { self.num(Vt::I64, op::I64_SHL, &[index, Arg::I64(i64::from(shift))]) };
            sum = if sum == Arg::I64(0) { index } else { self.plus(sum, index) };
        }
        if disp == 0 {
            sum
        } else {
            self.num(Vt::I64, op::I64_ADD, &[sum, Arg::I64(disp)])
        }
    }

    fn plus(&mut self, a: Arg, b: Arg) -> Arg {
        match b.value().and_then(|v| self.negative.get(&v)) {
            Some(&x) => self.num(Vt::I64, op::I64_SUB, &[a, x]),
            None => self.num(Vt::I64, op::I64_ADD, &[a, b]),
        }
    }

    /// The operand and the offset for an access at `a`.
    ///
    /// The address is computed with 32-bit instructions, which gives the right one whenever it
    /// is in range. With `tests`, where the intervals of its parts, or what `address.rs` knows, do not show
    /// that it is, the address is computed in 64 bits and tested. A few addresses outside the
    /// range need no test: those less than [`GUARD`] below 0 are cut to ones that are never in
    /// the memory.
    ///
    /// The displacement becomes the offset of the instruction, to which the engine adds it
    /// without wrapping round, if what it is added to is known not to be negative.
    fn address(&mut self, a: &Addr) -> (Arg, u32) {
        let key = (self.root(a.base), self.root(a.index), a.shift);
        let disp = i128::from(a.disp);
        let (mut lo, mut hi) = self.walk.as_ref().map_or((i128::MIN, i128::MAX), |w| w.address(a));
        // Modulo 2^64 the address may be anything then.
        if lo < i128::from(i64::MIN) || hi > i128::from(i64::MAX) {
            (lo, hi) = (i64::MIN.into(), i64::MAX.into());
        }
        let near = address::near(a.disp);
        let before = self.addresses.known(&key).filter(|_| near);
        if let Some(k) = before {
            (lo, hi) = (lo.max(i128::from(k.lo) + disp), hi.min(i128::from(k.hi) + disp));
        }
        let known = !self.tests || lo >= -i128::from(GUARD) && hi < 1 << 32;
        if let (Op::I(b), Op::I(i)) = (key.0, key.1) {
            let at = b.wrapping_add(i << a.shift).wrapping_add(a.disp);
            return (Arg::I32(if (0..=LAST).contains(&at) { at as i32 } else { -1 }), 0);
        }
        let apart = a.disp >= 0 && lo - disp >= 0;
        let (at, offset) = if let Some((v, d, _)) =
            before.and_then(|k| k.anchor).filter(|n| known && (0..=i64::from(u32::MAX)).contains(&(a.disp - n.1)))
        {
            (Arg::V(v), a.disp - d)
        } else if let (false, true, Some((part, by))) = (known, near, self.addresses.carried(&key, a.disp)) {
            let mut sum = Arg::V(by);
            if part != Part::Base && key.0 != Op::I(0) {
                let base = self.low(key.0);
                sum = self.num(Vt::I32, op::I32_ADD, &[sum, base]);
            }
            if part != Part::Index && key.1 != Op::I(0) {
                let index = self.low(key.1);
                let index = if a.shift == 0 { index } else { self.num(Vt::I32, op::I32_SHL, &[index, Arg::I32(i32::from(a.shift))]) };
                sum = self.num(Vt::I32, op::I32_ADD, &[sum, index]);
            }
            // `by` has the displacement in it.
            (sum, 0)
        } else {
            let (base, index) = (self.wide(key.0), self.wide(key.1));
            let apart = apart && known;
            let sum = self.sum(base, index, a.shift, if apart { 0 } else { a.disp });
            let at = self.num(Vt::I32, op::I32_WRAP_I64, &[sum]);
            if !known {
                let again = self.num(Vt::I64, op::I64_EXTEND_I32_U, &[at]);
                let over = self.num(Vt::I32, op::I64_NE, &[again, sum]);
                self.put(Code::TrapIf, Order::Check, vec![over], vec![]);
            }
            (at, if apart { a.disp } else { 0 })
        };
        if !near {
            return (at, offset as u32);
        }
        // What is known behind the access.
        let old = before.unwrap_or(Known { lo: i64::MIN, hi: i64::MAX, anchor: None });
        let mut anchor = at.value().map(|v| (v, a.disp - offset, self.addresses.stretch()));
        if let (Some(o), Some(n)) = (old.anchor, anchor) {
            if o.1 <= n.1 {
                anchor = Some(o);
            }
        }
        self.addresses.learn(key, Known { lo: old.lo.max(-a.disp), hi: old.hi.min(LAST - a.disp), anchor });
        (at, offset as u32)
    }

    /// `o` as an `i32` address for the host: the last one there is for one out of range.
    fn host_address(&mut self, o: Op) -> Arg {
        if !self.tests || self.short(o) {
            return self.low(o);
        }
        let x = self.wide(o);
        let last = Arg::I64(i64::from(u32::MAX));
        let over = self.num(Vt::I32, op::I64_GT_U, &[x, last]);
        let y = self.num(Vt::I64, op::SELECT, &[last, x, over]);
        self.num(Vt::I32, op::I32_WRAP_I64, &[y])
    }

    /// A load or store at `at + offset` of the program's memory. An offset with more than 32 bits
    /// becomes the largest one, with which no address is in the memory.
    fn access(&mut self, op: u8, offset: u32, args: Vec<Arg>, dst: Option<V>) {
        let offset = offset.saturating_add(self.idx.base());
        let order = if dst.is_some() { Order::Read } else { Order::Effect };
        self.put(Code::Mem { op, offset }, order, args, dst.into_iter().collect());
    }

    /// What `x86par.rs` calls a routine: a call, or an instruction.
    fn thread(&mut self, r: Routine, args: &[Op], ret: Option<V>) {
        match r {
            Routine::Get | Routine::Put => {
                // Records are not in the memory of the program, and their addresses are right.
                let at = self.low(args[0]);
                let Op::I(offset) = self.root(args[1]) else { unreachable!("the offset is a constant") };
                let offset = offset as u32;
                match args.get(2) {
                    None => self.put(Code::Mem { op: op::I64_LOAD, offset }, Order::Read, vec![at], ret.into_iter().collect()),
                    Some(v) => {
                        let v = self.wide(*v);
                        self.put(Code::Mem { op: op::I64_STORE, offset }, Order::Effect, vec![at, v], vec![]);
                    }
                }
            }
            // Where nothing starts a thread, there is no other that could write the word.
            Routine::LoadWord | Routine::StoreWord => {
                let (at, offset) = self.address(&Addr::of(args[0]));
                let mut all = vec![at];
                all.extend(args.get(1).map(|v| self.wide(*v)));
                let load = r == Routine::LoadWord;
                if self.idx.threads.is_none() {
                    return self.access(if load { op::I64_LOAD } else { op::I64_STORE }, offset, all, ret);
                }
                let offset = offset.saturating_add(self.idx.base());
                let op = if load { atomic::I64_LOAD } else { atomic::I64_STORE };
                self.put(Code::Atomic { op, offset }, Order::Effect, all, ret.into_iter().collect());
            }
            Routine::SetOwn => {
                let v = self.wide(args[0]);
                self.put(Code::GlobalSet(self.idx.threads().own), Order::Effect, vec![v], vec![]);
            }
            _ => {
                let args = args.iter().map(|a| self.wide(*a)).collect();
                self.put(Code::Call(self.idx.threads().routine(r)), Order::Effect, args, ret.into_iter().collect());
                self.addresses.call();
            }
        }
    }

    fn inst(&mut self, i: &Inst) {
        match i {
            Inst::Bin { op, dst, a, b } => {
                let (a, b) = (self.wide(*a), self.wide(*b));
                let (o, b) = match (op, b.value().and_then(|v| self.negative.get(&v))) {
                    (BinOp::Add, Some(&x)) => (BinOp::Sub, x),
                    _ => (*op, b),
                };
                if o == BinOp::Sub && a == Arg::I64(0) {
                    self.negative.insert(*dst, b);
                }
                self.put(Code::Num(opcode(o)), Order::Pure, vec![a, b], vec![*dst]);
            }
            Inst::Div { rem, dst, a, b } => self.divide(*rem, *dst, *a, *b),
            Inst::Lea { dst, addr } => {
                let (base, index) = (self.wide(addr.base), self.wide(addr.index));
                let sum = self.sum(base, index, addr.shift, 0);
                match sum {
                    Arg::V(v) if addr.disp == 0 && v as usize >= self.same.len() => {
                        // The sum itself, under its own name.
                        self.out.last_mut().expect("just made").dsts[0] = *dst;
                    }
                    _ => self.put(Code::Num(op::I64_ADD), Order::Pure, vec![sum, Arg::I64(addr.disp)], vec![*dst]),
                }
            }
            Inst::Set { dst, cond } => {
                let c = self.cond(*cond, true);
                match c {
                    Arg::V(t) => self.truth[*dst as usize] = Some(t),
                    Arg::I32(k) => {
                        self.same[*dst as usize] = Some(Op::I(i64::from(k)));
                        return;
                    }
                    _ => unreachable!("conditions are 32 bits wide"),
                }
                self.put(Code::Num(op::I64_EXTEND_I32_U), Order::Pure, vec![c], vec![*dst]);
            }
            Inst::Select { dst, cond, t, f } => {
                if let Some((o, a, b)) = self.min_max(*cond, *t, *f) {
                    return self.put(Code::Num(o), Order::Pure, vec![a, b], vec![*dst]);
                }
                let (t, f) = (self.wide(*t), self.wide(*f));
                let c = self.cond(*cond, false);
                self.put(Code::Num(op::SELECT), Order::Pure, vec![t, f, c], vec![*dst]);
            }
            Inst::Const { dst, val } => self.same[*dst as usize] = Some(Op::I(*val)),
            Inst::Copy { dst, src } => self.same[*dst as usize] = Some(*src),
            Inst::Ctz { dst, a, .. } => self.put(Code::Num(op::I64_CTZ), Order::Pure, vec![self.wide(*a)], vec![*dst]),
            Inst::Load { wide, dst, addr } => {
                let (at, offset) = self.address(addr);
                let op = match (wide, self.ty[*dst as usize]) {
                    (true, Vt::F64) => op::F64_LOAD,
                    (true, _) => op::I64_LOAD,
                    (false, _) => op::I64_LOAD8_U,
                };
                self.access(op, offset, vec![at], Some(*dst));
            }
            Inst::Store { wide, addr, val } => {
                let (at, offset) = self.address(addr);
                let short = matches!(self.root(*val), Op::I(_)) || matches!(self.root(*val), Op::V(v) if self.truth[v as usize].is_some());
                let float = match self.root(*val) {
                    Op::V(v) => self.ty[v as usize] == Vt::F64,
                    o => matches!(o, Op::F(_)),
                };
                let (op, val) = match (wide, short) {
                    (true, _) if float => (op::F64_STORE, self.wide(*val)),
                    (true, _) => (op::I64_STORE, self.wide(*val)),
                    (false, false) => (op::I64_STORE8, self.wide(*val)),
                    (false, true) => (
                        op::I32_STORE8,
                        match self.low(*val) {
                            Arg::I32(k) => Arg::I32(i32::from(k as i8)),
                            v => v,
                        },
                    ),
                };
                self.access(op, offset, vec![at, val], None);
            }
            Inst::LoadAs { elem: Elem::Pair, dst, addr } => {
                let (at, offset) = self.address(addr);
                let offset = offset.saturating_add(self.idx.base());
                self.put(Code::Simd(0x00, Imm::Offset(offset)), Order::Read, vec![at], vec![*dst]);
            }
            Inst::StoreAs { elem: Elem::Pair, addr, val } => {
                let (at, offset) = self.address(addr);
                let val = self.wide(*val);
                let offset = offset.saturating_add(self.idx.base());
                self.put(Code::Simd(0x0B, Imm::Offset(offset)), Order::Effect, vec![at, val], vec![]);
            }
            Inst::LoadAs { elem, dst, addr } => {
                let (at, offset) = self.address(addr);
                let op = match elem {
                    Elem::I16 => op::I64_LOAD16_S,
                    Elem::I32 => op::I64_LOAD32_S,
                    Elem::I8 => op::I64_LOAD8_S,
                    Elem::U16 => op::I64_LOAD16_U,
                    Elem::U32 => op::I64_LOAD32_U,
                    Elem::F32 => op::F32_LOAD,
                    Elem::U8 | Elem::Word | Elem::Pair | Elem::Quad | Elem::Length | Elem::Single => {
                        unreachable!("an `Inst::Load` or a pair")
                    }
                };
                self.access(op, offset, vec![at], Some(*dst));
            }
            Inst::StoreAs { elem, addr, val } => {
                let (at, offset) = self.address(addr);
                let op = match elem {
                    Elem::I8 => op::I64_STORE8,
                    Elem::I16 | Elem::U16 => op::I64_STORE16,
                    Elem::I32 | Elem::U32 => op::I64_STORE32,
                    Elem::F32 => op::F32_STORE,
                    Elem::U8 | Elem::Word | Elem::Pair | Elem::Quad | Elem::Length | Elem::Single => {
                        unreachable!("an `Inst::Store` or a pair")
                    }
                };
                let val = self.wide(*val);
                self.access(op, offset, vec![at, val], None);
            }
            Inst::Vector { kernel, args, rets } => {
                let args = args.iter().map(|a| self.wide(*a)).collect();
                self.put(Code::Call(self.kernels.function(kernel)), Order::Effect, args, rets.clone());
                self.addresses.call();
            }
            Inst::MemSize { dst } if self.idx.threads.is_some() => self.put(Code::SharedSize, Order::Read, vec![], vec![*dst]),
            Inst::MemSize { dst } => self.put(Code::GlobalGet(self.idx.size), Order::Read, vec![], vec![*dst]),
            Inst::Secret { dst, word } => self.put(Code::GlobalGet(self.idx.secret(*word)), Order::Pure, vec![], vec![*dst]),
            Inst::Own { dst } => self.put(Code::GlobalGet(self.idx.threads().own), Order::Read, vec![], vec![*dst]),
            Inst::Arm { .. } => unreachable!("only made for ARM64"),
            Inst::Single { .. } => unreachable!("only made for x86-64 and ARM64"),
            Inst::LoadShared { .. } | Inst::StoreShared { .. } => unreachable!("a `Routine` here"),
            Inst::Call { func, args, rets } => {
                let args = args.iter().map(|a| self.wide(*a)).collect();
                self.put(Code::Call(self.idx.funcs[*func as usize]), Order::Effect, args, rets.clone());
                self.addresses.call();
            }
            Inst::Rt { f: RtFn::Thread(r), args, ret } => self.thread(*r, args, *ret),
            Inst::Rt { f: RtFn::Fuel, args, ret } => {
                let left = self.idx.turns();
                let (before, after) = (self.fresh(Vt::I64), ret.expect("what is left"));
                self.put(Code::GlobalGet(left.fuel), Order::Read, vec![], vec![before]);
                self.put(Code::Num(op::I64_SUB), Order::Pure, vec![Arg::V(before), self.wide(args[0])], vec![after]);
                self.put(Code::GlobalSet(left.fuel), Order::Effect, vec![Arg::V(after)], vec![]);
            }
            Inst::Rt { f, args, ret } => {
                let args = match f {
                    RtFn::PrintBytes => args.iter().map(|a| self.host_address(*a)).collect(),
                    RtFn::Sys(op) => {
                        let mut all = vec![Arg::I64(op.row().number)];
                        all.extend(args.iter().map(|a| self.wide(*a)));
                        all.resize(1 + MAX_SYS_ARGS, Arg::I64(0));
                        all
                    }
                    _ => args.iter().map(|a| self.wide(*a)).collect(),
                };
                let f = match f {
                    RtFn::Print => self.idx.print_i64,
                    RtFn::PrintBytes => self.idx.print_bytes,
                    RtFn::Grow => self.idx.grow,
                    RtFn::Fill => self.idx.fill,
                    RtFn::Host(i) => self.idx.hosts[*i as usize],
                    RtFn::Sys(_) => self.idx.sys,
                    RtFn::Turn => self.idx.turns().function,
                    RtFn::Thread(_) | RtFn::Fuel => unreachable!("handled above"),
                };
                self.put(Code::Call(f), Order::Effect, args, ret.iter().copied().collect());
                self.addresses.call();
            }
            Inst::FBin { op, dst, a, b } => {
                let o = match op {
                    FBinOp::Add => op::F64_ADD,
                    FBinOp::Sub => op::F64_SUB,
                    FBinOp::Mul => op::F64_MUL,
                    FBinOp::Div => op::F64_DIV,
                    FBinOp::Min => op::F64_MIN,
                    FBinOp::Max => op::F64_MAX,
                };
                self.put(Code::Num(o), Order::Pure, vec![self.wide(*a), self.wide(*b)], vec![*dst]);
            }
            Inst::FUn { op: FUnOp::Narrow, dst, a } => {
                let code = Code::Both(op::F32_DEMOTE_F64, op::F64_PROMOTE_F32);
                self.put(code, Order::Pure, vec![self.wide(*a)], vec![*dst]);
            }
            Inst::FUn { op, dst, a } => {
                let o = match op {
                    FUnOp::Sqrt => op::F64_SQRT,
                    FUnOp::Abs => op::F64_ABS,
                    FUnOp::Neg => op::F64_NEG,
                    FUnOp::Floor => op::F64_FLOOR,
                    FUnOp::Ceil => op::F64_CEIL,
                    FUnOp::Trunc => op::F64_TRUNC,
                    FUnOp::Nearest => op::F64_NEAREST,
                    FUnOp::Narrow => unreachable!("two instructions"),
                };
                self.put(Code::Num(o), Order::Pure, vec![self.wide(*a)], vec![*dst]);
            }
            Inst::Conv { op, dst, a } => {
                let code = match op {
                    ConvOp::FromInt => Code::Num(op::F64_CONVERT_I64_S),
                    ConvOp::ToInt => Code::Prefixed(op::I64_TRUNC_SAT_F64_S[0], u32::from(op::I64_TRUNC_SAT_F64_S[1])),
                    // `mir.rs` makes the bits of a NaN canonical where they can be seen.
                    ConvOp::ToBits => Code::Num(op::I64_REINTERPRET_F64),
                    ConvOp::FromBits => Code::Num(op::F64_REINTERPRET_I64),
                };
                self.put(code, Order::Pure, vec![self.wide(*a)], vec![*dst]);
            }
            Inst::FConst { dst, bits } => self.same[*dst as usize] = Some(Op::F(*bits)),
            Inst::Wide { op, dst, a, b } => self.pair(*op, *dst, *a, *b),
            Inst::Lanes { op, dst, args } => self.lanes(*op, *dst, *args),
            Inst::MulHi { .. }
            | Inst::DivWide { .. }
            | Inst::MulHigh { .. }
            | Inst::BinMem { .. }
            | Inst::Update { .. }
            | Inst::Check { .. }
            | Inst::Fits { .. }
            | Inst::Exact { .. }
            | Inst::FBinMem { .. } => {
                unreachable!("not made for Wasm")
            }
        }
    }

    /// `dst = op(a, b)` for pairs.
    fn pair(&mut self, op: WideOp, dst: V, a: Op, b: Op) {
        let put = |s: &mut Self, code: u32, imm: Imm, args: Vec<Arg>| s.put(Code::Simd(code, imm), Order::Pure, args, vec![dst]);
        let code = match op {
            WideOp::Float(op) => match op {
                FBinOp::Add => 0xF0,
                FBinOp::Sub => 0xF1,
                FBinOp::Mul => 0xF2,
                FBinOp::Div => 0xF3,
                FBinOp::Min => 0xF4,
                FBinOp::Max => 0xF5,
            },
            WideOp::Int(op) => match op {
                BinOp::Add => 0xCE,
                BinOp::Sub => 0xD1,
                BinOp::And => 0x4E,
                BinOp::Or => 0x50,
                BinOp::Xor => 0x51,
                _ => unreachable!("not made for pairs"),
            },
            WideOp::Unary(op) => {
                let code = match op {
                    FUnOp::Sqrt => 0xEF,
                    FUnOp::Abs => 0xEC,
                    FUnOp::Neg => 0xED,
                    _ => unreachable!("not made for pairs"),
                };
                let a = self.wide(a);
                return put(self, code, Imm::None, vec![a]);
            }
            WideOp::Shift(op, by) => {
                let a = self.wide(a);
                return put(self, if op == BinOp::Shl { 0xCB } else { 0xCD }, Imm::None, vec![a, Arg::I32(by.into())]);
            }
            WideOp::Const(x, y) => return put(self, 0x0C, Imm::Const(x, y), vec![]),
            WideOp::Splat(c) => {
                let a = self.wide(a);
                return put(self, if c == Class::Int { 0x12 } else { 0x14 }, Imm::None, vec![a]);
            }
            WideOp::Join(c) => {
                let (splat, replace) = if c == Class::Int { (0x12, 0x1E) } else { (0x14, 0x22) };
                let (a, b) = (self.wide(a), self.wide(b));
                let both = self.ty.len() as u32;
                self.ty.push(Vt::V128);
                self.put(Code::Simd(splat, Imm::None), Order::Pure, vec![a], vec![both]);
                return self.put(Code::Simd(replace, Imm::Lane(1)), Order::Pure, vec![Arg::V(both), b], vec![dst]);
            }
            WideOp::Lane(c, k) => {
                let a = self.wide(a);
                return put(self, if c == Class::Int { 0x1D } else { 0x21 }, Imm::Lane(k), vec![a]);
            }
            WideOp::Shuffle(x, y) => {
                let (a, b) = (self.wide(a), self.wide(b));
                return put(self, 0x0D, Imm::Lanes(x, 2 + y), vec![a, b]);
            }
        };
        let (a, b) = (self.wide(a), self.wide(b));
        put(self, code, Imm::None, vec![a, b]);
    }

    /// A choice that `f64.min` or `f64.max` makes, too: `mopt.rs` turns those of a constant that
    /// is no zero and no NaN into a comparison. A NaN has to come from the other operand,
    /// which is therefore the second one here.
    fn min_max(&self, cond: Cond, t: Op, f: Op) -> Option<(u8, Arg, Arg)> {
        let (op, a, b) = min_max(cond, t, f)?;
        let Op::F(k) = self.root(a) else { return None };
        let x = f64::from_bits(k);
        (!x.is_nan() && x != 0.0).then(|| (if op == FBinOp::Min { op::F64_MIN } else { op::F64_MAX }, self.wide(b), Arg::F64(k)))
    }

    /// `i64.div_s` traps for `MIN / -1`, which is `MIN` in Vow; `i64.rem_s` gives 0, as in Vow.
    fn divide(&mut self, rem: bool, dst: V, a: Op, b: Op) {
        let (x, mut y) = (self.wide(a), self.wide(b));
        let by = self.range(b);
        let traps = !rem && by.lo <= -1 && by.hi >= -1 && self.range(a).lo == i64::MIN;
        if !traps {
            let o = if rem { op::I64_REM_S } else { op::I64_DIV_S };
            return self.put(Code::Num(o), Order::Pure, vec![x, y], vec![dst]);
        }
        // `b == -1 ? 0 - a : a / (b == -1 ? 1 : b)`
        let one = self.num(Vt::I32, op::I64_EQ, &[y, Arg::I64(-1)]);
        y = self.num(Vt::I64, op::SELECT, &[Arg::I64(1), y, one]);
        let negated = self.num(Vt::I64, op::I64_SUB, &[Arg::I64(0), x]);
        let quotient = self.num(Vt::I64, op::I64_DIV_S, &[x, y]);
        self.put(Code::Num(op::SELECT), Order::Pure, vec![negated, quotient, one], vec![dst]);
    }

    /// The operands of the end of a block, or the moves to the parameters of the next one.
    fn end(&mut self, t: &Term, f: &Fun, negate: bool) {
        let args = match t {
            Term::Jmp(e) => return self.moves(e, f),
            Term::Br { cond, .. } => vec![self.cond(if negate { cond.negate() } else { *cond }, false)],
            Term::Switch { v, edges, exact } => {
                let last = edges.len() as i64 - 1;
                let v = if *exact || self.short(*v) {
                    self.low(*v)
                } else {
                    let x = self.wide(*v);
                    let inside = self.num(Vt::I32, op::I64_LT_U, &[x, Arg::I64(last)]);
                    let y = self.num(Vt::I64, op::SELECT, &[x, Arg::I64(last), inside]);
                    self.num(Vt::I32, op::I32_WRAP_I64, &[y])
                };
                vec![v]
            }
            Term::Ret(vals) => vals.iter().map(|v| self.wide(*v)).collect(),
            Term::Exit(v) => {
                let v = self.wide(*v);
                return self.put(Code::Call(self.idx.abort), Order::Effect, vec![v], vec![]);
            }
            Term::Tail { .. } => unreachable!("not made for Wasm"),
        };
        self.put(Code::End, Order::Pure, args, vec![]);
    }

    fn moves(&mut self, e: &Edge, f: &Fun) {
        let params = &f.blocks[e.to as usize].params;
        let (mut args, mut dsts) = (Vec::new(), Vec::new());
        for (p, a) in params.iter().zip(&e.args) {
            let a = self.wide(*a);
            // A variable the loop does not change on this path.
            if a != Arg::V(*p) {
                args.push(a);
                dsts.push(*p);
            }
        }
        if !dsts.is_empty() {
            self.put(Code::Move, Order::Effect, args, dsts);
        }
    }
}

// ---------------------------------------------------------------------------------------
// Encoding

/// Where values are.
struct Names<'a> {
    /// The local of each value.
    local: &'a [u32],
    /// The global of each local that is saved, `NONE` for the others.
    saved: &'a [u32],
}

/// The bytes of a function, with these numbers of locals of each type.
fn encode(items: Vec<Item>, code: &[Vec<Ins>], groups: &[(u32, Vt)], names: &Names, shared: &mut Shared) -> Vec<u8> {
    let mut out = Vec::new();
    uleb(&mut out, groups.len() as u64);
    for (n, t) in groups {
        uleb(&mut out, u64::from(*n));
        out.push(*t as u8);
    }
    // What is open, innermost last: the block branches to it are for.
    let mut open: Vec<Option<B>> = Vec::new();
    let depth = |open: &[Option<B>], b: B| {
        let at = open.iter().rposition(|o| *o == Some(b)).expect("a branch leaves something that is open");
        (open.len() - 1 - at) as u64
    };
    let last = items.len() - 1;
    // Whether the end of the code is known not to be reached.
    let mut left = false;
    let mut next = 0;
    while let Some(item) = items.get(next) {
        let k = next;
        next += 1;
        left = false;
        match item {
            Item::Code(b) => instructions(&code[*b as usize], names, &mut out),
            Item::Block(b) | Item::Loop(b) => {
                out.push(if matches!(item, Item::Loop(_)) { op::LOOP } else { op::BLOCK });
                shared.types.block_type(&mut out, &[]);
                open.push(Some(*b));
            }
            Item::If => {
                if let [Item::Code(b), Item::Br(to), Item::End, ..] = items[next..] {
                    // The code are the moves to the parameters of a block, which may be none.
                    let start = out.len();
                    instructions(&code[b as usize], names, &mut out);
                    if out.len() == start {
                        out.push(op::BR_IF);
                        uleb(&mut out, depth(&open, to));
                        next += 3;
                        continue;
                    }
                    out.truncate(start);
                }
                out.push(op::IF);
                shared.types.block_type(&mut out, &[]);
                open.push(None);
            }
            // Where nothing follows, the `else` is not needed either.
            Item::Else => {
                let start = out.len();
                out.push(op::ELSE);
                let rest = items[k + 1..].iter().map_while(|i| match i {
                    Item::Code(b) => Some(*b),
                    _ => None,
                });
                let n = rest.map(|b| instructions(&code[b as usize], names, &mut out)).count();
                let nothing = out.len() == start + 1 && items[k + 1 + n] == Item::End;
                out.truncate(if nothing { start } else { start + 1 });
            }
            Item::End => {
                out.push(op::END);
                open.pop();
            }
            Item::Br(b) => {
                out.push(op::BR);
                uleb(&mut out, depth(&open, *b));
                left = true;
            }
            Item::BrIf(b) => {
                out.push(op::BR_IF);
                uleb(&mut out, depth(&open, *b));
            }
            Item::Table(to) => {
                out.push(op::BR_TABLE);
                // The last one is the default.
                uleb(&mut out, to.len() as u64 - 1);
                to.iter().for_each(|b| uleb(&mut out, depth(&open, *b)));
                left = true;
            }
            Item::Return => {
                left = true;
                // The end of the function returns, too.
                if k != last || !open.is_empty() {
                    out.push(op::RETURN);
                }
            }
            Item::Stop => {
                out.push(op::UNREACHABLE);
                left = true;
            }
        }
    }
    // Behind an `end` the results would be missing.
    if !left {
        out.push(op::UNREACHABLE);
    }
    out.push(op::END);
    out
}

fn instructions(code: &[Ins], names: &Names, out: &mut Vec<u8>) {
    let name = |v: u32| names.local[v as usize];
    let with = |out: &mut Vec<u8>, o: u8, n: u32| {
        out.push(o);
        uleb(out, u64::from(n));
    };
    let mut k = 0;
    while k < code.len() {
        match code[k] {
            Ins::MoveGet { from, to } | Ins::MoveSet { from, to } if name(from) == name(to) => {}
            Ins::Get(v) | Ins::MoveGet { from: v, .. } => with(out, op::LOCAL_GET, name(v)),
            Ins::Set(v) | Ins::MoveSet { to: v, .. } => match code.get(k + 1) {
                Some(Ins::Get(w)) if name(*w) == name(v) => {
                    with(out, op::LOCAL_TEE, name(v));
                    k += 1;
                }
                _ => with(out, op::LOCAL_SET, name(v)),
            },
            Ins::Tee(v) => match code.get(k + 1) {
                Some(Ins::Set(w)) if name(*w) == name(v) => {
                    with(out, op::LOCAL_SET, name(v));
                    k += 1;
                }
                _ => with(out, op::LOCAL_TEE, name(v)),
            },
            Ins::Drop => out.push(op::DROP),
            Ins::I32(n) => {
                out.push(op::I32_CONST);
                sleb(out, i64::from(n));
            }
            Ins::I64(n) => {
                out.push(op::I64_CONST);
                sleb(out, n);
            }
            Ins::F64(bits) => {
                out.push(op::F64_CONST);
                out.extend_from_slice(&bits.to_le_bytes());
            }
            Ins::Num(o) => out.push(o),
            Ins::Prefixed(o, n) => with(out, o, n),
            Ins::Mem(o, offset) => {
                // Aligned to 1, which is always true.
                out.extend_from_slice(&[o, 0]);
                uleb(out, u64::from(offset));
            }
            Ins::Simd(n, imm) => {
                with(out, 0xFD, n);
                match imm {
                    Imm::None => {}
                    Imm::Offset(offset) => {
                        out.push(0);
                        uleb(out, u64::from(offset));
                    }
                    Imm::Lane(k) => out.push(k),
                    Imm::Lanes(x, y) => out.extend((8 * x..8 * x + 8).chain(8 * y..8 * y + 8)),
                    Imm::Const(x, y) => [x, y].iter().for_each(|k| out.extend_from_slice(&k.to_le_bytes())),
                }
            }
            Ins::Atomic(o, offset) => {
                out.extend_from_slice(&[atomic::PREFIX, o, atomic::align(o)]);
                uleb(out, u64::from(offset));
            }
            Ins::SharedSize => out.extend_from_slice(&wasmpar::memory_size()),
            Ins::Call(f) => with(out, op::CALL, f),
            Ins::GlobalGet(g) => with(out, op::GLOBAL_GET, g),
            Ins::GlobalSet(g) => with(out, op::GLOBAL_SET, g),
            Ins::Save(v) => {
                let l = name(v);
                with(out, op::LOCAL_GET, l);
                with(out, op::GLOBAL_SET, names.saved[l as usize]);
            }
            Ins::Restore => (0..).zip(names.saved).filter(|(_, g)| **g != NONE).for_each(|(l, g)| {
                with(out, op::GLOBAL_GET, *g);
                with(out, op::LOCAL_SET, l);
            }),
            Ins::Restored(_) => {}
            Ins::TrapIf => out.extend_from_slice(&[op::IF, op::BLOCK_EMPTY, op::UNREACHABLE, op::END]),
        }
        k += 1;
    }
}
