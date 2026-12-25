//! What the validator (`vow-validate`) is told of a function: its graph as it was before values got registers and
//! other names, and which bytes are for which instruction, with the places in which the emitter looked for its
//! operands. That is all it takes from here. Everything else it reads from the finished code.
//!
//! The emitters keep a [`Told`] while they write a function if the program is to be checked. `L` is a label of
//! theirs.

use crate::a64::Else;
use crate::a64low::{ArmOp, MEMORY};
use crate::layout::Layout;
use crate::mir::{Addr, Cc, Cfg, Class, Elem, Fun, Inst, Op, Term, WideOp, B, V};
use crate::ra::{self, Machine};
use crate::{BackendError, ErrorKind};
use vow_ir::{Program, Ty};
use vow_validate::{Access, Arg, Block, Compiled, Does, Edge, End, Function, Is, Memory, Place, Point, Stub, Test, Value};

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
    matches!(does(i), Does::Copy | Does::Const(_) | Does::Secret(_) | Does::Held(_))
}

fn does(i: &Inst) -> Does {
    match i {
        Inst::Copy { .. } => Does::Copy,
        Inst::Const { val, .. } => Does::Const([*val as u64, 0]),
        Inst::FConst { bits, .. } => Does::Const([*bits, 0]),
        Inst::Wide { op: WideOp::Const(x, y), .. } => Does::Const([*x, *y]),
        Inst::Secret { word, .. } => Does::Secret(*word),
        Inst::Arm { op: ArmOp::Memory, .. } => Does::Held(MEMORY),
        Inst::Call { func, .. } => Does::Call(*func),
        Inst::Rt { .. } | Inst::Vector { .. } => Does::Routine,
        i if i.effect() => Does::Effect,
        _ => Does::Compute,
    }
}

/// What `one` makes of the operands of `i`, in the order in which their places are told.
pub(crate) fn operands<T>(i: &Inst, mut one: impl FnMut(Op) -> T) -> Vec<T> {
    let mut all = Vec::with_capacity(3);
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

fn memory(i: &Inst) -> Memory {
    let at = |a: &Addr, elem: Elem, load, store: Option<Op>| {
        // A binary32 number is made of the value first, and of a smaller integer only the lowest bytes are written.
        let value = store.filter(|_| elem.bytes() >= 8).map(arg);
        let (base, index, bytes) = (arg(a.base), arg(a.index), elem.bytes() as u16);
        Memory::Access(Box::new(Access { base, index, shift: a.shift, disp: a.disp, bytes, load, store: store.is_some(), value }))
    };
    match i {
        Inst::Load { .. } | Inst::LoadAs { .. } => i.access().map_or(Memory::Nothing, |(a, elem)| at(a, elem, true, None)),
        Inst::Store { val, .. } | Inst::StoreAs { val, .. } => {
            i.access().map_or(Memory::Nothing, |(a, elem)| at(a, elem, false, Some(*val)))
        }
        Inst::BinMem { addr, .. } | Inst::FBinMem { addr, .. } => at(addr, Elem::Word, true, None),
        Inst::Update { addr, .. } => match at(addr, Elem::Word, true, None) {
            Memory::Access(a) => Memory::Access(Box::new(Access { store: true, ..*a })),
            other => other,
        },
        Inst::Check { .. } | Inst::MemSize { .. } | Inst::Own { .. } => Memory::Runtime,
        _ => Memory::Nothing,
    }
}

fn edge(e: &crate::mir::Edge) -> Edge {
    Edge { to: e.to, args: args(&e.args) }
}

fn end(t: &Term, known: impl Fn(crate::mir::Cond) -> bool) -> End {
    match t {
        Term::Jmp(e) => End::Jump(edge(e)),
        Term::Br { cond, t, f } => {
            End::Branch { args: args([&cond.a, &cond.b]), edges: [edge(t), edge(f)], known: known(*cond), test: test(cond.test, cond.cc) }
        }
        Term::Switch { v, edges, .. } => End::Switch { arg: arg(*v), edges: edges.iter().map(edge).collect() },
        Term::Ret(vals) => End::Ret(args(vals)),
        Term::Tail { func, args: a } => End::Tail(*func, args(a)),
        Term::Exit(v) => End::Exit(arg(*v)),
    }
}

/// The graph of `f`. Blocks that nothing reaches are there without what is in them.
fn function(f: &Fun, cfg: &Cfg, m: &Machine, name: String) -> Function {
    let words = |v: V| match f.class(v) {
        Class::Int | Class::Float => 1,
        Class::Pair => 2,
        Class::Quad => 4,
    };
    let known = |c| if m.arm64 { crate::a64low::known(c) } else { crate::mir::Cond::known(c) }.is_some();
    let mut blocks: Vec<Block> =
        f.blocks.iter().map(|_| Block { params: Vec::new(), insts: Vec::new(), end: End::Exit(Arg::Const(0)) }).collect();
    for &b in &cfg.rpo {
        let from = &f.blocks[b as usize];
        let insts = from.insts.iter().map(|i| {
            let mut results: Vec<Value> = Vec::new();
            i.defs(|v| results.push(v));
            let compares = matches!(i, Inst::Set { .. } | Inst::Select { .. } | Inst::Arm { op: ArmOp::Choose { .. }, .. });
            vow_validate::Inst { does: does(i), args: operands(i, arg), results, compares, test: condition(i), memory: memory(i) }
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
    args: Vec<Place>,
    results: Vec<Place>,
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
    pub(crate) fn new(f: &Fun, cfg: &Cfg, m: &Machine, name: String) -> Told<L> {
        let params = m.v_places(f, &f.params);
        let skip = ra::on_stack(&params);
        let results = cfg.rpo.iter().find_map(|b| match &f.blocks[*b as usize].term {
            Term::Ret(vals) => Some(places(m, m.op_places(f, vals), skip)),
            _ => None,
        });
        Told { source: function(f, cfg, m, name), parts: Vec::new(), names: f.nv, block: 0, next: 0, params: places(m, params, 0), results }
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
    pub(crate) fn code(&mut self, count: u32, (from, to): (L, L), args: Vec<Place>, results: Vec<Place>) {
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

/// Has the validator look at the program.
pub(crate) fn check(image: &vow_validate::Image) -> Result<(), BackendError> {
    match vow_validate::check(image) {
        Ok(_) => Ok(()),
        Err(fault) => Err(BackendError { kind: ErrorKind::Miscompiled, message: fault.to_string() }),
    }
}
