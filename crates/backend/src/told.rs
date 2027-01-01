//! What the validator (`vow-validate`) is told of a function: its graph as it was before values got registers and
//! other names, and which bytes are for which instruction, with the places in which the emitter looked for its
//! operands. That is all it takes from here. Everything else it reads from the finished code.
//!
//! The emitters keep a [`Told`] while they write a function if the program is to be checked. `L` is a label of
//! theirs.

use crate::a64::{Else, Shift};
use crate::a64low::{ArmOp, MEMORY};
use crate::layout::Layout;
use crate::mir::{Addr, BinOp, Cc, Cfg, Class, Elem, Fun, Inst, Op, RtFn, Term, WideOp, B, V};
use crate::passes::Compared;
use crate::ra::{self, Machine};
use crate::vector::Kernel;
use crate::x86par::Routine;
use crate::{BackendError, Counts, ErrorKind, Workers};
use vow_ir::{Program, Ty, SYS_TABLE};
use vow_validate::{
    Access, Arg, Block, Compiled, Does, Edge, End, Extend, From, Function, Hop, Is, List, Memory, Place, Point, Stop, Stub, Test, Touches,
    Value, Word,
};

mod meaning;
mod steps;

/// The bytes at the start of a function's own part of the stack that a call puts there.
const PUSHED_X86: i64 = 8;

fn arg(o: Op) -> Arg {
    match o {
        Op::V(v) => Arg::Value(v),
        Op::I(k) => Arg::Const(k as u64),
        Op::F(k) => Arg::Const(k),
    }
}

fn args<'a>(ops: impl IntoIterator<Item = &'a Op>) -> Vec<Arg> {
    ops.into_iter().map(|o| arg(*o)).collect()
}

/// Whether the code of `i` is nothing but moves: the validator follows those without help.
pub(crate) fn only_moves(i: &Inst) -> bool {
    matches!(does(i, &|_| 0), Does::Copy | Does::Const(_) | Does::Secret(_) | Does::Held(_))
}

/// `loops`: the number of a loop in vector instructions.
fn does(i: &Inst, loops: &dyn Fn(&Kernel) -> u32) -> Does {
    match i {
        Inst::Copy { .. } => Does::Copy,
        Inst::Const { val, .. } => Does::Const([*val as u64, 0]),
        Inst::FConst { bits, .. } => Does::Const([*bits, 0]),
        Inst::Wide { op: WideOp::Const(x, y), .. } => Does::Const([*x, *y]),
        Inst::Secret { word, .. } => Does::Secret(*word),
        Inst::Arm { op: ArmOp::Memory, .. } => Does::Held(MEMORY),
        Inst::Call { func, .. } => Does::Call(*func),
        Inst::Rt { f, .. } => Does::Routine(number(*f)),
        Inst::Vector { kernel, .. } => Does::Routine(LOOPS + loops(kernel)),
        i if i.effect() => Does::Effect,
        _ => Does::Compute,
    }
}

/// The numbers that the validator has for the routines: those of the runtime, and behind them the loops in vector
/// instructions.
const THREADS: u32 = 4;
const SYSTEM: u32 = THREADS + Routine::NATIVE.len() as u32;
const LOOPS: u32 = SYSTEM + SYS_TABLE.len() as u32;

fn number(f: RtFn) -> u32 {
    match f {
        RtFn::Print => 0,
        RtFn::Grow => 1,
        RtFn::PrintBytes => 2,
        RtFn::Fill => 3,
        RtFn::Thread(r) => THREADS + r as u32,
        RtFn::Sys(op) => SYSTEM + op as u32,
        RtFn::Host(_) | RtFn::Fuel | RtFn::Turn => unreachable!("only made for Wasm"),
    }
}

/// The routines of the runtime, whose labels `label` gives, with the registers in which they find their operands and the
/// one for the result: what the runtime says of them, and not what a call does.
pub(crate) fn routines<L>(label: impl Fn(RtFn) -> Option<L>, args: &[u8], result: u8) -> Vec<(L, Stub)> {
    let some = [(RtFn::Print, 1, false), (RtFn::Grow, 1, true), (RtFn::PrintBytes, 2, false), (RtFn::Fill, 3, false)];
    let threads = Routine::NATIVE.iter().map(|r| (RtFn::Thread(*r), r.takes(), r.gives()));
    let system = SYS_TABLE.iter().map(|r| (RtFn::Sys(r.op), r.args.len(), true));
    let one = |(f, takes, gives): (RtFn, usize, bool)| {
        let results = if gives { vec![Place::Reg(result)] } else { Vec::new() };
        let params = args[..takes].iter().map(|r| Place::Reg(*r)).collect();
        Some((label(f)?, Stub { number: number(f), name: format!("{f:?}"), start: 0, params, results }))
    };
    some.into_iter().chain(threads).chain(system).filter_map(one).collect()
}

/// The same for the loops in vector instructions, in the order of their numbers, each with the registers of its operands
/// and results.
pub(crate) fn loops<L>(all: impl IntoIterator<Item = (L, Vec<u8>, Vec<u8>)>) -> Vec<(L, Stub)> {
    let places = |all: Vec<u8>| all.into_iter().map(Place::Reg).collect();
    let one = |((l, params, results), k)| {
        (
            l,
            Stub {
                number: LOOPS + k,
                name: "a loop in vector instructions".into(),
                start: 0,
                params: places(params),
                results: places(results),
            },
        )
    };
    all.into_iter().zip(0..).map(one).collect()
}

/// What `one` makes of the operands of `i`, in the order in which their places are told.
pub(crate) fn operands<T: Copy + Default>(i: &Inst, mut one: impl FnMut(Op) -> T) -> List<T> {
    let mut all = List::default();
    if !only_moves(i) || matches!(i, Inst::Copy { .. }) {
        i.operands(|o, _, _| all.push(one(o)));
    }
    all
}

/// The question that a condition asks, if it is one about integers.
fn test(and: bool, cc: Cc) -> Option<Test> {
    let is = match cc {
        Cc::E => Is::Same,
        Cc::Ne => Is::Different,
        Cc::L => Is::Less,
        Cc::Le => Is::LessOrSame,
        Cc::G => Is::More,
        Cc::Ge => Is::MoreOrSame,
        Cc::UL => Is::Below,
        Cc::ULe => Is::BelowOrSame,
        Cc::UG => Is::Above,
        Cc::UGe => Is::AboveOrSame,
        Cc::FEq | Cc::FNe | Cc::FLt | Cc::FNlt | Cc::FLe | Cc::FNle => return None,
    };
    Some(Test { and, is, made: false })
}

fn condition(i: &Inst) -> Option<Test> {
    match i {
        Inst::Set { cond, .. } | Inst::Select { cond, .. } => test(cond.test, cond.cc),
        Inst::Arm { op: ArmOp::Choose { test: and, cc, other }, .. } => {
            test(*and, *cc).map(|t| Test { made: !matches!(other, Else::Same), ..t })
        }
        _ => None,
    }
}

/// `a` without any access there.
fn address(a: &Addr) -> Access {
    let (base, index) = (arg(a.base), arg(a.index));
    Access {
        base,
        index,
        shift: a.shift,
        disp: a.disp,
        bytes: 0,
        extend: Extend::Whole,
        load: false,
        store: false,
        value: None,
        shared: false,
    }
}

/// The result of `i`, if the condition that decides it is known.
fn is(i: &Inst, known: Known) -> Option<Arg> {
    match i {
        Inst::Set { cond, .. } => known(*cond).map(|holds| Arg::Const(holds.into())),
        // Of two floats the lower or higher one may be computed, whether it is known or not.
        Inst::Select { cond, t, f, .. } if !cond.cc.float() => known(*cond).map(|holds| arg(if holds { *t } else { *f })),
        _ => None,
    }
}

/// A word of the runtime that one load of 8 bytes reads.
pub(crate) fn word(from: From, disp: i64) -> Vec<Hop> {
    vec![Hop { from, disp, bytes: 8, segment: None }]
}

fn memory(i: &Inst) -> Memory {
    let at = |a: &Addr, elem: Elem, load, store: Option<Op>| {
        // A binary32 number is made of the value first.
        let value = store.filter(|_| elem != Elem::F32).map(arg);
        let bytes = elem.bytes() as u16;
        let extend = match elem {
            Elem::U8 | Elem::U16 | Elem::U32 => Extend::Zero,
            Elem::I8 | Elem::I16 | Elem::I32 => Extend::Sign,
            Elem::F32 => Extend::Single,
            // What is stored is there already.
            Elem::Single if load => Extend::Single,
            Elem::Word | Elem::Length | Elem::Pair | Elem::Quad | Elem::Single => Extend::Whole,
        };
        Memory::Access(Box::new(Access { bytes, extend, load, store: store.is_some(), value, ..address(a) }))
    };
    match i {
        Inst::Load { .. } | Inst::LoadAs { .. } => i.access().map_or(Memory::Nothing, |(a, elem)| at(a, elem, true, None)),
        Inst::Store { val, .. } | Inst::StoreAs { val, .. } => {
            i.access().map_or(Memory::Nothing, |(a, elem)| at(a, elem, false, Some(*val)))
        }
        Inst::BinMem { addr, .. } | Inst::FBinMem { addr, .. } => at(addr, Elem::Word, true, None),
        Inst::LoadShared { .. } | Inst::StoreShared { .. } => {
            let (addr, val) = match i {
                Inst::StoreShared { addr, val } => (addr, Some(*val)),
                Inst::LoadShared { addr, .. } => (addr, None),
                _ => unreachable!("it is one of the two"),
            };
            match at(addr, Elem::Word, val.is_none(), val) {
                Memory::Access(a) => Memory::Access(Box::new(Access { shared: true, ..*a })),
                other => other,
            }
        }
        Inst::Update { addr, .. } => match at(addr, Elem::Word, true, None) {
            Memory::Access(a) => Memory::Access(Box::new(Access { store: true, ..*a })),
            other => other,
        },
        Inst::Check { wide, .. } => Memory::Below(if *wide { Word::Size7 } else { Word::Size }),
        Inst::MemSize { .. } => Memory::Runtime(Word::Size),
        Inst::Own { .. } => Memory::Runtime(Word::Own),
        Inst::Lea { addr, .. } => Memory::Address(Box::new(address(addr))),
        Inst::Arm { op: ArmOp::Shifted { op: BinOp::Add, not: false, shift: Shift::Lsl, by }, args: [base, index, ..], .. } => {
            Memory::Address(Box::new(address(&Addr { base: *base, index: *index, shift: *by, disp: 0 })))
        }
        _ => Memory::Nothing,
    }
}

fn edge(e: &crate::mir::Edge) -> Edge {
    Edge { to: e.to, args: args(&e.args) }
}

fn end(t: &Term, known: Known) -> End {
    match t {
        Term::Jmp(e) => End::Jump(edge(e)),
        Term::Br { cond, t, f } => End::Branch {
            args: args([&cond.a, &cond.b]),
            edges: [edge(t), edge(f)],
            known: known(*cond),
            test: test(cond.test, cond.cc),
            real: meaning::real_test(cond.cc),
        },
        Term::Switch { v, edges, exact } => End::Switch { arg: arg(*v), edges: edges.iter().map(edge).collect(), exact: *exact },
        Term::Ret(vals) => End::Ret(args(vals)),
        Term::Tail { func, args: a } => End::Tail(*func, args(a)),
        Term::Exit(v) => End::Exit(arg(*v)),
    }
}

/// The outcome of a comparison, if it depends on constants only.
type Known = fn(crate::mir::Cond) -> Option<bool>;

/// The operands that the code of `i` may leave out, one bit each, in the order of [`operands`].
fn loose(i: &Inst, known: Known) -> u32 {
    let zeros = |ops: &[Op]| (0..).zip(ops).filter(|(_, o)| **o == Op::I(0)).fold(0, |m, (k, _)| m | 1 << k);
    // An absent part of an address is 0.
    let address = |a: &crate::mir::Addr| zeros(&[a.base, a.index]);
    match i {
        Inst::Lea { addr, .. } | Inst::Load { addr, .. } | Inst::LoadAs { addr, .. } => address(addr),
        Inst::Store { addr, .. } | Inst::StoreAs { addr, .. } | Inst::Update { addr, .. } => address(addr),
        Inst::LoadShared { addr, .. } | Inst::StoreShared { addr, .. } => address(addr),
        Inst::BinMem { addr, .. } | Inst::FBinMem { addr, .. } => address(addr) << 1,
        // So is an operand that the operation does not have.
        Inst::Arm { args, .. } => zeros(args),
        // Or the compiler has computed it, or it is the same for all values.
        Inst::Lanes { args: [Op::I(_), Op::I(_), Op::I(_)], .. } => 0b111,
        Inst::Lanes { args: [a, b, _], .. } if a == b => 0b111,
        Inst::Lanes { args, .. } => zeros(args),
        Inst::Wide { op, a, b, .. } => zeros(&[*a, *b]) & if op.two() { 0 } else { 2 },
        // The result is 0.
        Inst::Bin { op: BinOp::And | BinOp::Mul, b: Op::I(0), .. } => 0b11,
        Inst::Bin { b: Op::I(0), .. } => 0b10,
        Inst::Bin { op: BinOp::Add | BinOp::Or | BinOp::Xor, a: Op::I(0), .. } => 0b01,
        Inst::Select { cond, .. } => match known(*cond) {
            Some(first) => 0b1111 & !(1 << if first { 2 } else { 3 }),
            None => 0,
        },
        Inst::Set { cond, .. } if known(*cond).is_some() => 0b11,
        // The compiler has computed it.
        Inst::Bin { a: Op::I(_), b: Op::I(_), .. } => 0b11,
        _ => 0,
    }
}

/// The operand that the result is, if it is one.
fn same(i: &Inst, known: Known) -> Option<u8> {
    use BinOp::*;
    match i {
        Inst::Bin { op: Add | Sub | Or | Xor | Shl | ShrU | ShrS | Rotl, b: Op::I(0), .. } => Some(0),
        Inst::Bin { op: Add | Or | Xor, a: Op::I(0), .. } => Some(1),
        Inst::Select { cond, .. } => known(*cond).map(|first| if first { 2 } else { 3 }),
        // The upper half of the register means nothing then.
        Inst::Wide { op: WideOp::Lane(_, 0), .. } => Some(0),
        _ => None,
    }
}

/// The bits of the second operand that count, if it says how far to shift.
fn count(i: &Inst) -> Option<u64> {
    match i {
        Inst::Bin { op: BinOp::Rotl32, .. } => Some(31),
        Inst::Bin { op, .. } if op.is_shift() => Some(63),
        _ => None,
    }
}

/// How the program ends if the result of `i` does not fit, if it does.
fn stops(i: &Inst, arm64: bool) -> Option<Stop> {
    let (op, text) = match i {
        Inst::Fits { op, text, .. } | Inst::Exact { op, text, .. } => (op, *text),
        Inst::BinMem { op, text, .. } | Inst::Update { op, text, .. } => (op, (*text)?),
        _ => return None,
    };
    Some(Stop { text: text as u64, differs: arm64 && *op == BinOp::Mul, steps: steps::of_stop(i, arm64) })
}

/// The graph of `f`. `zero`: a division by zero ends the program. Blocks that nothing reaches are there without what is in them.
pub(crate) fn function(
    f: &Fun,
    cfg: &Cfg,
    m: &Machine,
    name: String,
    zero: bool,
    loops: &dyn Fn(&Kernel) -> u32,
    touches: &dyn Fn(&Inst) -> Touches,
) -> Function {
    let words = |v: V| match f.class(v) {
        Class::Int | Class::Float => 1,
        Class::Pair => 2,
        Class::Quad => 4,
    };
    let known = if m.arm64 { crate::a64low::known } else { crate::mir::Cond::known };
    let mut blocks: Vec<Block> =
        f.blocks.iter().map(|_| Block { params: Vec::new(), insts: Vec::new(), end: End::Exit(Arg::Const(0)) }).collect();
    for &b in &cfg.rpo {
        let from = &f.blocks[b as usize];
        let insts = from.insts.iter().map(|i| {
            let mut results: List<Value> = List::default();
            i.defs(|v| results.push(v));
            let compares = matches!(i, Inst::Set { .. } | Inst::Select { .. } | Inst::Arm { op: ArmOp::Choose { .. }, .. });
            let beside = i.address().map_or(0, |addr| addr.disp);
            vow_validate::Inst {
                does: does(i, loops),
                args: operands(i, arg),
                results,
                compares,
                loose: loose(i, known),
                count: count(i),
                word: if let Inst::Wide { op: WideOp::Lane(_, k), .. } = i { Some(*k) } else { None },
                same: same(i, known),
                beside,
                test: condition(i),
                memory: memory(i),
                is: is(i, known),
                stops: stops(i, m.arm64),
                steps: steps::of(i, matches!(i, Inst::Set { cond, .. } | Inst::Select { cond, .. } if known(*cond).is_some()), m.arm64),
                words: steps::words(i),
                meaning: meaning::of(i, condition(i), zero, !m.arm64 && i.dst().is_some_and(|v| f.narrow.contains(&v))),
                touches: touches(i),
            }
        });
        blocks[b as usize] = Block { params: from.params.clone(), insts: insts.collect(), end: end(&from.term, known) };
    }
    Function { name, words: (0..f.nv).map(words).collect(), params: f.params.clone(), blocks }
}

struct Part<L> {
    block: B,
    first: u32,
    count: u32,
    from: L,
    to: L,
    args: List<Place>,
    results: List<Place>,
}

/// What is known of a function while its code is written.
pub(crate) struct Told<L> {
    source: Function,
    parts: Vec<Part<L>>,
    /// The first name that only the allocator knows.
    names: V,
    block: B,
    next: u32,
    params: Vec<Place>,
    results: Option<Vec<Place>>,
}

impl<L: Copy> Told<L> {
    /// `f` as it goes to the allocator.
    /// `zero`: a division by zero ends the program. Otherwise it is proven that there is none.
    pub(crate) fn new(f: &Fun, cfg: &Cfg, m: &Machine, name: String, zero: bool, loops: &dyn Fn(&Kernel) -> u32) -> Told<L> {
        let params = m.v_places(f, &f.params);
        let skip = ra::on_stack(&params);
        let results = cfg.rpo.iter().find_map(|b| match &f.blocks[*b as usize].term {
            Term::Ret(vals) => Some(places(m, m.op_places(f, vals), skip)),
            _ => None,
        });
        Told {
            source: function(f, cfg, m, name, zero, loops, &|_| Touches { memory: true, size: true }),
            // At most one for each instruction and for each end of a block.
            parts: Vec::with_capacity(cfg.rpo.iter().map(|b| f.blocks[*b as usize].insts.len() + 1).sum()),
            names: f.nv,
            block: 0,
            next: 0,
            params: places(m, params, 0),
            results,
        }
    }

    pub(crate) fn begin(&mut self, b: B) {
        (self.block, self.next) = (b, 0);
    }

    /// `i` is moves only.
    pub(crate) fn moves(&mut self, i: &Inst) {
        // A copy that only gives another name is not in the graph.
        if !matches!(i, Inst::Copy { dst, .. } if *dst >= self.names) {
            self.next += 1;
        }
    }

    /// The next `count` instructions, or the end of the block, are between the labels.
    pub(crate) fn code(&mut self, count: u32, (from, to): (L, L), args: List<Place>, results: List<Place>) {
        self.parts.push(Part { block: self.block, first: self.next, count, from, to, args, results });
        self.next += count;
    }

    /// `at` gives the address of a label, `block` that of a block that has code.
    pub(crate) fn finish(self, number: u32, start: u64, at: impl Fn(L) -> u64, block: impl Fn(B) -> Option<u64>) -> Compiled {
        let point = |p: Part<L>| Point {
            block: p.block,
            first: p.first,
            count: p.count,
            from: at(p.from),
            to: at(p.to),
            args: p.args,
            results: p.results,
        };
        Compiled {
            number,
            start,
            params: self.params,
            results: self.results,
            blocks: (0..self.source.blocks.len() as B).map(block).collect(),
            points: self.parts.into_iter().map(point).collect(),
            source: self.source,
        }
    }
}

/// The address of each block of `label` that has code: those in the order of the code that stand for themselves.
pub(crate) fn with_code(order: &[B], label: &[B]) -> Vec<bool> {
    let mut has = vec![false; label.len()];
    order.iter().filter(|b| label[**b as usize] == **b).for_each(|b| has[*b as usize] = true);
    has
}

/// `ps` as places above the stack pointer at the start of a function, behind `skip` others on the stack.
fn places(m: &Machine, ps: Vec<ra::Place>, skip: usize) -> Vec<Place> {
    let pushed = if m.arm64 { 0 } else { PUSHED_X86 };
    let one = |p| match p {
        ra::Place::Reg(r) => Place::Reg(r),
        ra::Place::Stack(k) => Place::Stack(pushed + 8 * (skip as i64 + i64::from(k))),
    };
    ps.into_iter().map(one).collect()
}

/// The code in front of each function of C, whose labels are `labels` from number `first` on.
pub(crate) fn stubs<L: Copy>(program: &Program, layout: &Layout, m: &Machine, first: usize, labels: &[L]) -> Vec<(L, Stub)> {
    let one = |((import, l), number): ((&vow_ir::Import, &L), u32)| {
        let classes = |ty: Ty| (0..layout.slots(ty)).map(move |s| layout.class(ty, s));
        let params = m.places(import.params.iter().flat_map(|t| classes(*t)));
        let behind = ra::on_stack(&params);
        let results = places(m, m.places(classes(import.ret)), behind);
        (*l, Stub { number, name: import.name.clone(), start: 0, params: places(m, params, 0), results })
    };
    program.imports.iter().zip(labels).zip(first as u32..).map(one).collect()
}

/// Those that are there, with the address that `at` gives.
pub(crate) fn placed<L>(stubs: Vec<(L, Stub)>, at: impl Fn(L) -> Option<u64>) -> Vec<Stub> {
    stubs.into_iter().filter_map(|(l, s)| Some(Stub { start: at(l)?, ..s })).collect()
}

/// Has the validator look at the program with so many threads, and puts into `counts` what it has compared.
/// `passes` is what was compared before that.
pub(crate) fn check(
    (counts, workers): (Option<&Counts>, Workers),
    image: &vow_validate::Image,
    passes: Compared,
) -> Result<(), BackendError> {
    match vow_validate::check_with(image, workers) {
        Ok(report) => {
            let report = vow_validate::Report { passes, ..report };
            if let Some(mut counts) = counts.and_then(|c| c.lock().ok()) {
                *counts = report;
            }
            Ok(())
        }
        Err(fault) => Err(BackendError { kind: ErrorKind::Miscompiled, message: fault.to_string() }),
    }
}
