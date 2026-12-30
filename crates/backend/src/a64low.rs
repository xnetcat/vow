//! What ARM64 needs of a function between the passes both processors share (`mopt.rs`) and
//! its emitter (`a64opt.rs`): the forms of its instructions, and what the register
//! allocator has to know about them.
//!
//! An instruction of ARM64 has three operands, all in registers, or a small immediate in
//! place of the last one, and only loads and stores touch memory. So there are three passes,
//! which `mopt::finish` calls:
//!
//! 1. [`pointers`]. In the graph an address is an offset into the memory. A load or store
//!    adds to one register either a constant or another register, scaled by the size of what
//!    it moves, but not both, and the address of the memory is one of these. So offsets become
//!    pointers: `P = memory + base`, which is shared by all accesses to one object, and moves
//!    out of the loops in which `base` does not change. From then on every address in the
//!    graph is absolute.
//! 2. [`legalize`]. Constants that an instruction cannot hold go to registers.
//! 3. [`combine`]. An operation whose result only one other uses becomes a part of it: a
//!    shifted operand, a product in a sum, a field of bits, a choice between a value and one
//!    more.
//!
//! What the instructions made here do is [`ArmOp`]; [`operands`], [`clobbers`], [`hints`] and
//! [`home`] tell the allocator. Products and sums of floats are never joined: `fmadd` rounds
//! once where the program rounds twice.

use crate::a64::{self, Else, Mem, Shift};
use crate::float;
use crate::mir::{self, Addr, BinOp, Cc, Cfg, Class, Cond, Elem, Fun, Inst, Map, Op, Term, Until, WideOp, B, NONE, V};
use crate::mopt::count_uses;
use crate::ra::{Hint, Machine, Place, Set};
use crate::vector::arm;

/// What an [`Inst::Arm`] does with its operands `a`, `b`, `c`, `d` (those not named are the
/// constant 0). All are integers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ArmOp {
    /// The address of the linear memory. It is always in the register [`MEMORY`].
    Memory,
    /// `a + b`, for a pointer: a sum that is no longer an offset, so nothing takes it apart.
    Pointer,
    /// `c + a * b`
    MulAdd,
    /// `c - a * b`
    MulSub,
    /// The upper half of the product of `a` and `b`, which have a sign.
    MulHigh,
    /// `a op (b shift by)`; with `not`, for `And`, `Or` and `Xor`, of the inverted last operand.
    Shifted { op: BinOp, not: bool, shift: Shift, by: u8 },
    /// `width` bits of `a` from bit `from` on, with zeros or copies of the last one above.
    Extract { signed: bool, from: u8, width: u8 },
    /// The lowest `width` bits of `a`, `to` bits further up, with zeros below, and above as before.
    Insert { signed: bool, to: u8, width: u8 },
    /// `c` if `a cc b` (or with `test`, `(a & b) cc 0`), else what `other` says about `d`.
    Choose { test: bool, cc: Cc, other: Else },
}

/// The registers of the emitter that no value gets: the address of the memory, and one for
/// floats between two instructions.
pub(crate) const MEMORY: u8 = 28;
pub(crate) const FTEMP: u8 = a64::V0 + 31;

const fn floats<const N: usize>(parts: [(u8, u8); 3]) -> [u8; N] {
    let mut out = [0; N];
    let (mut n, mut k) = (0, 0);
    while k < 3 {
        let mut r = parts[k].0;
        while r <= parts[k].1 {
            out[n] = a64::V0 + r;
            n += 1;
            r += 1;
        }
        k += 1;
    }
    out
}

static INT_ARGS: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
/// First those a call may destroy.
static INTS: [u8; 25] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27];
static FLOATS: [u8; 31] = floats([(0, 7), (16, 30), (8, 15)]);
static FLOAT_ARGS: [u8; 8] = floats([(0, 7), (1, 0), (1, 0)]);

/// The registers that a function gives back as it got them, but of these the upper halves.
pub(crate) const CALLEE_SAVED: Set = 0x1FF << 19 | HALVES;
const HALVES: Set = 0xFF << (a64::V0 + 8);
/// What a call may destroy of the registers that hold values: these, and the upper halves of [`HALVES`].
pub(crate) const LOST: Set = 0xFFFF | 0xFF << a64::V0 | 0x7FFF << (a64::V0 + 16) | HALVES;

/// Registers as in the procedure call standard, where the first eight integers and the first
/// eight floats have registers, except that results travel like arguments.
pub(crate) static ARM64: Machine = Machine {
    ints: &INTS,
    floats: &FLOATS,
    int_args: &INT_ARGS,
    float_args: &FLOAT_ARGS,
    arm64: true,
    lost: LOST & !HALVES,
    halves: HALVES,
};

// ---------------------------------------------------------------------------------------
// For the allocator

/// The registers that `i` destroys besides that of its result.
pub(crate) fn clobbers(i: &Inst, calls: &dyn Fn(&Inst) -> Set) -> (Set, Until) {
    match i {
        Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. } => (calls(i), Until::Clobber),
        _ => (0, Until::Start),
    }
}

/// The operands of `i`. All are read before the result is written, and only moves take one
/// from the stack; to take one number out of a pair there is a move, too.
pub(crate) fn operands(i: &Inst, mut f: impl FnMut(Op, Until, bool)) {
    let moves = matches!(
        i,
        Inst::Copy { .. } | Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. } | Inst::Wide { op: WideOp::Lane(..), .. }
    );
    i.operands(|o, _, _| f(o, Until::Start, moves));
}

/// The register that always holds the result of `i`, if there is one.
pub(crate) fn home(i: &Inst) -> Option<u8> {
    matches!(i, Inst::Arm { op: ArmOp::Memory, .. }).then_some(MEMORY)
}

/// The registers that would save a move.
pub(crate) fn hints(f: &Fun, i: &Inst, m: &Machine, mut hint: impl FnMut(Op, Hint)) {
    let mut at = |o: Op, p: Place| {
        if let Place::Reg(r) = p {
            hint(o, Hint::Reg(r));
        }
    };
    match i {
        Inst::Copy { dst, src: Op::V(x) } => hint(Op::V(*dst), Hint::Same(*x)),
        // The lower number is where a float is.
        Inst::Wide { op: WideOp::Lane(Class::Float, 0), dst, a: a @ Op::V(x), .. } => {
            hint(*a, Hint::Same(*dst));
            hint(Op::V(*dst), Hint::Same(*x));
        }
        Inst::Call { args, rets, .. } => {
            args.iter().zip(m.op_places(f, args)).for_each(|(a, p)| at(*a, p));
            rets.iter().zip(m.v_places(f, rets)).for_each(|(v, p)| at(Op::V(*v), p));
        }
        Inst::Rt { args, ret, .. } => {
            args.iter().zip(0..).for_each(|(a, r)| at(*a, Place::Reg(r)));
            ret.iter().for_each(|v| at(Op::V(*v), Place::Reg(0)));
        }
        Inst::Vector { args, rets, .. } => {
            args.iter().zip(0..).for_each(|(a, r)| at(*a, Place::Reg(r)));
            rets.iter().zip(arm::results(args.len(), rets.len())).for_each(|(v, r)| at(Op::V(*v), Place::Reg(r)));
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------------------
// Pointers

/// What a load or store of this kind moves.
pub(crate) fn mem(elem: Elem, class: Class, load: bool) -> Mem {
    match (elem, class) {
        (Elem::U8, _) => Mem::B,
        (Elem::I8, _) => {
            if load {
                Mem::Sb
            } else {
                Mem::B
            }
        }
        (Elem::U16, _) => Mem::H,
        (Elem::U32, _) => Mem::W,
        (Elem::I16, _) => {
            if load {
                Mem::Sh
            } else {
                Mem::H
            }
        }
        (Elem::I32, _) => {
            if load {
                Mem::Sw
            } else {
                Mem::W
            }
        }
        (Elem::F32 | Elem::Single, _) => Mem::S,
        (Elem::Word | Elem::Length, Class::Int) => Mem::X,
        (Elem::Word, Class::Float) => Mem::D,
        // At any address: this needs no multiple of 16.
        (Elem::Pair, _) => Mem::Q,
        (Elem::Quad, _) => unreachable!("`simd::lanewise::lower` makes halves"),
        (Elem::Word, Class::Pair | Class::Quad) | (Elem::Length, _) => unreachable!("one number, and a length is an integer"),
    }
}

/// How an [`Inst::LoadShared`] and an [`Inst::StoreShared`] are done: every `ldr` and `str` of 64 bits at a multiple
/// of 8 is whole, and more is not needed.
pub(crate) const SHARED: Mem = Mem::X;

/// What is the same in accesses to the parts of one object.
type Object = (Op, Op, u8);

/// The block that defines each value, or for one that `hoist` will move out of loops, a block that
/// is outside those.
fn homes(f: &Fun, cfg: &Cfg) -> Vec<B> {
    let mut home = mir::def_blocks(f);
    for &b in &cfg.rpo {
        for i in f.blocks[b as usize].insts.iter().filter(|i| i.pure()) {
            let (mut l, mut at) = (cfg.loop_of[b as usize], b);
            while l != NONE {
                let mut fixed = true;
                i.uses(|v| fixed &= !cfg.in_loop(home[v as usize], l));
                if !fixed {
                    break;
                }
                l = cfg.loops[l as usize].parent;
                at = if l == NONE { 0 } else { cfg.loops[l as usize].header };
            }
            i.defs(|v| home[v as usize] = at);
        }
    }
    home
}

/// Turns the offsets in the addresses of all loads and stores into pointers. Runs once.
pub(crate) fn pointers(f: &mut Fun) {
    // The different constants added to each object, up to three.
    let mut parts: Map<Object, Vec<i64>> = Map::default();
    for a in f.blocks.iter().flat_map(|b| &b.insts).filter_map(Inst::address) {
        let seen = parts.entry((a.base, a.index, a.shift)).or_default();
        if seen.len() < 3 && !seen.contains(&a.disp) {
            seen.push(a.disp);
        }
    }
    if parts.is_empty() {
        return;
    }
    let cfg = Cfg::new(f);
    let home = homes(f, &cfg);
    let memory = f.fresh();
    let mut nv = f.nv;
    let mut out: Vec<Inst> = Vec::new();
    for &b in &cfg.rpo {
        let l = cfg.loop_of[b as usize];
        let fixed = |o: Op| l != NONE && !matches!(o, Op::V(v) if cfg.in_loop(home[v as usize], l));
        let insts = std::mem::take(&mut f.blocks[b as usize].insts);
        for mut i in insts {
            let store_class = |val: &Op| f.classes.of(*val);
            let (addr, m) = match &mut i {
                Inst::Load { wide, addr, dst } => (addr, mem(Elem::of(*wide), f.classes.get(*dst), true)),
                Inst::LoadAs { elem, addr, .. } => (addr, mem(*elem, Class::Int, true)),
                Inst::Store { wide, addr, val } => (addr, mem(Elem::of(*wide), store_class(val), false)),
                Inst::StoreAs { elem, addr, .. } => (addr, mem(*elem, Class::Int, false)),
                Inst::LoadShared { addr, .. } | Inst::StoreShared { addr, .. } => (addr, SHARED),
                _ => {
                    out.push(i);
                    continue;
                }
            };
            let mut make = |op: ArmOp, a: Op, b: Op| {
                out.push(Inst::Arm { op, dst: nv, args: [a, b, Op::I(0), Op::I(0)] });
                nv += 1;
                Op::V(nv - 1)
            };
            let Addr { base, index, shift, disp } = *addr;
            let count = parts[&(base, index, shift)].len();
            let none = Op::I(0);
            // The address of the object, for what is not read through the memory's own.
            let start = |make: &mut dyn FnMut(ArmOp, Op, Op) -> Op| match base {
                Op::V(_) => make(ArmOp::Pointer, Op::V(memory), base),
                _ => Op::V(memory),
            };
            let at = |base: Op, index: Op, shift: u8, disp: i64| Addr { base, index, shift, disp };
            *addr = match index {
                Op::V(_) => {
                    let scaled = shift == 0 || shift == m.scale();
                    if scaled && (disp == 0 || fixed(base) && count <= 2) {
                        let p = start(&mut make);
                        let p = if disp == 0 { p } else { make(ArmOp::Pointer, p, Op::I(disp)) };
                        at(p, index, shift, 0)
                    } else {
                        let p = start(&mut make);
                        let sum = ArmOp::Shifted { op: BinOp::Add, not: false, shift: Shift::Lsl, by: shift };
                        let p = make(sum, p, index);
                        if a64::offset(m, disp) {
                            at(p, none, 0, disp)
                        } else {
                            at(make(ArmOp::Pointer, p, Op::I(disp)), none, 0, 0)
                        }
                    }
                }
                // One access to it, or several to the same part.
                _ if disp == 0 && count == 1 && base != none => at(Op::V(memory), base, 0, 0),
                _ => {
                    let p = start(&mut make);
                    if a64::offset(m, disp) {
                        at(p, none, 0, disp)
                    } else {
                        at(make(ArmOp::Pointer, p, Op::I(disp)), none, 0, 0)
                    }
                }
            };
            out.push(i);
        }
        f.blocks[b as usize].insts = std::mem::take(&mut out);
    }
    f.nv = nv;
    f.blocks[0].insts.insert(0, Inst::Arm { op: ArmOp::Memory, dst: memory, args: [Op::I(0); 4] });
}

// ---------------------------------------------------------------------------------------
// Constants

/// Whether `add`, `sub`, `cmp` or `cmn` can hold `k`.
fn sum_holds(k: i64) -> bool {
    a64::add_imm(k.unsigned_abs()).is_some()
}

/// Whether `and`, `orr` or `eor` can hold `k`. 0 is the zero register.
fn logic_holds(k: i64) -> bool {
    k == 0 || a64::bitmask(k as u64).is_some()
}

/// The outcome of a comparison, if its operands tell: of constants, and of a test of no bits at
/// all (`x % 1 == 0`), which must not become a comparison with 0. No number without a sign is below 0.
pub(crate) fn known(c: Cond) -> Option<bool> {
    match c.cc {
        cc if c.test && (c.a == Op::I(0) || c.b == Op::I(0)) => Some(cc.eval(0, 0)),
        Cc::UL if c.test => Some(false),
        Cc::UGe if c.test => Some(true),
        _ => c.known(),
    }
}

struct Fix {
    nv: V,
    /// Those of the new vregs that are floats.
    floats: Vec<V>,
    out: Vec<Inst>,
}

impl Fix {
    fn emit(&mut self, make: impl FnOnce(V) -> Inst) -> Op {
        self.out.push(make(self.nv));
        self.nv += 1;
        Op::V(self.nv - 1)
    }

    /// Any constant but the integer 0, which has a register of its own.
    fn register(&mut self, o: &mut Op) {
        match *o {
            Op::V(_) | Op::I(0) => {}
            Op::I(val) => *o = self.emit(|dst| Inst::Const { dst, val }),
            Op::F(bits) => {
                self.floats.push(self.nv);
                *o = self.emit(|dst| Inst::FConst { dst, bits });
            }
        }
    }

    fn unless(&mut self, o: &mut Op, holds: fn(i64) -> bool) {
        if !matches!(o, Op::I(k) if holds(*k)) {
            self.register(o);
        }
    }

    fn cond(&mut self, c: &mut Cond) {
        if known(*c).is_some() {
            return;
        }
        if c.cc.float() {
            let zero = |o: Op| matches!(o, Op::F(k) if k << 1 == 0);
            if matches!(c.cc, Cc::FEq | Cc::FNe) && zero(c.a) {
                std::mem::swap(&mut c.a, &mut c.b);
            }
            self.register(&mut c.a);
            if !zero(c.b) {
                self.register(&mut c.b);
            }
            return;
        }
        if matches!(c.a, Op::I(_)) {
            std::mem::swap(&mut c.a, &mut c.b);
            // What a test compares with 0 is the same in both orders.
            if !c.test {
                c.cc = c.cc.swap();
            }
        }
        self.unless(&mut c.b, if c.test { logic_holds } else { sum_holds });
    }

    /// What is stored: a float constant as an integer, where that is quicker to make.
    fn stored(&mut self, o: &mut Op) {
        if let Op::F(bits) = *o {
            if a64::fmov_imm(bits).is_none() && a64::constant(0, bits).len() <= 2 {
                *o = Op::I(bits as i64);
            }
        }
        self.register(o);
    }
}

/// What a choice does whose condition only compares constants: the instruction has no form
/// for that.
fn decided(i: &Inst) -> Option<Inst> {
    let Inst::Arm { op: ArmOp::Choose { test, cc, other }, dst, args: [a, b, c, d] } = *i else { return None };
    let holds = known(Cond { test, cc, a, b })?;
    Some(match (holds, other) {
        (true, _) => Inst::Copy { dst, src: c },
        (false, Else::Same) => Inst::Copy { dst, src: d },
        (false, Else::Inc) => Inst::Bin { op: BinOp::Add, dst, a: d, b: Op::I(1) },
        (false, Else::Inv) => Inst::Bin { op: BinOp::Xor, dst, a: d, b: Op::I(-1) },
        (false, Else::Neg) => Inst::Bin { op: BinOp::Sub, dst, a: Op::I(0), b: d },
    })
}

/// The value that is the address of the memory, if the function has it. It costs nothing to keep.
pub(crate) fn memory(f: &Fun) -> Option<V> {
    f.blocks.iter().flat_map(|b| &b.insts).find(|i| home(i).is_some()).and_then(Inst::dst)
}

/// Puts constants in registers where an instruction cannot hold them, and takes apart what
/// ARM64 has no instruction for. A constant in a loop then moves out of it (`hoist`).
pub(crate) fn legalize(f: &mut Fun) {
    let mut x = Fix { nv: f.nv, floats: Vec::new(), out: Vec::new() };
    for b in f.blocks.iter_mut() {
        let mut insts = std::mem::take(&mut b.insts);
        x.out.reserve(insts.len());
        for mut i in insts.drain(..) {
            if let Some(plain) = decided(&i) {
                i = plain;
            }
            match &mut i {
                Inst::Bin { op, a, b, .. } => {
                    if op.commutes() && matches!(a, Op::I(_)) {
                        std::mem::swap(a, b);
                    }
                    x.register(a);
                    match op {
                        BinOp::Add | BinOp::Sub => x.unless(b, sum_holds),
                        BinOp::And | BinOp::Or => x.unless(b, logic_holds),
                        // All bits: `mvn`.
                        BinOp::Xor => x.unless(b, |k| k == -1 || logic_holds(k)),
                        BinOp::Mul => x.register(b),
                        BinOp::Shl | BinOp::ShrU | BinOp::ShrS | BinOp::Rotl | BinOp::Rotl32 => {}
                    }
                }
                Inst::Fits { op, a, b, .. } | Inst::Exact { op, a, b, .. } => {
                    if op.commutes() && matches!(a, Op::I(_)) {
                        std::mem::swap(a, b);
                    }
                    x.register(a);
                    match op {
                        BinOp::Mul => x.register(b),
                        _ => x.unless(b, sum_holds),
                    }
                }
                Inst::Div { a, b, .. } | Inst::MulHigh { a, b, .. } => {
                    x.register(a);
                    x.register(b);
                }
                Inst::Ctz { a, .. } => x.register(a),
                Inst::MulHi { dst, a, k } => {
                    let (mut a, mut k) = (*a, Op::I(*k));
                    x.register(&mut a);
                    x.register(&mut k);
                    i = Inst::Arm { op: ArmOp::MulHigh, dst: *dst, args: [a, k, Op::I(0), Op::I(0)] };
                }
                Inst::Set { cond, .. } => x.cond(cond),
                // The smaller or the larger of two floats: what is compared is what is chosen, so
                // both are in the same registers.
                Inst::Select { cond, dst, t, f: e } if f.classes.get(*dst) == Class::Float => {
                    let (a, b) = (cond.a, cond.b);
                    x.register(&mut cond.a);
                    x.register(&mut cond.b);
                    if a == b {
                        cond.b = cond.a;
                    }
                    for o in [t, e] {
                        *o = if *o == a { cond.a } else { cond.b };
                    }
                }
                Inst::Select { cond, t, f, .. } => {
                    x.cond(cond);
                    // One of them can be made from 0 by the instruction itself.
                    let made = |o: &Op| matches!(o, Op::I(-1..=1));
                    if !made(f) || matches!(t, Op::I(k) if *k != 0) && matches!(f, Op::I(k) if *k != 0) {
                        x.register(f);
                    }
                    if !made(t) {
                        x.register(t);
                    }
                }
                Inst::Lea { dst, addr } => {
                    let Addr { base, index, shift, mut disp } = *addr;
                    let (mut a, mut b) = (base, index);
                    x.register(&mut a);
                    x.register(&mut b);
                    let op = ArmOp::Shifted { op: BinOp::Add, not: false, shift: Shift::Lsl, by: shift };
                    let args = [a, b, Op::I(0), Op::I(0)];
                    i = if disp == 0 {
                        Inst::Arm { op, dst: *dst, args }
                    } else {
                        let sum = x.emit(|dst| Inst::Arm { op, dst, args });
                        let mut k = Op::I(std::mem::take(&mut disp));
                        x.unless(&mut k, sum_holds);
                        Inst::Bin { op: BinOp::Add, dst: *dst, a: sum, b: k }
                    };
                }
                Inst::Load { .. } | Inst::LoadAs { .. } | Inst::LoadShared { .. } => {}
                Inst::StoreShared { val, .. } => x.stored(val),
                Inst::Store { wide, val, .. } => {
                    if let (false, Op::I(k)) = (&wide, &mut *val) {
                        *k &= 255;
                    }
                    x.stored(val);
                }
                Inst::StoreAs { elem, val, .. } => {
                    match (*elem, &mut *val) {
                        (Elem::I16 | Elem::U16, Op::I(k)) => *k = i64::from(*k as i16),
                        (Elem::I32 | Elem::U32, Op::I(k)) => *k = i64::from(*k as i32),
                        // The number that is stored, by its bits.
                        (Elem::F32, Op::F(k)) => (*elem, *val) = (Elem::I32, Op::I(i64::from(float::to_f32(*k) as i32))),
                        _ => {}
                    }
                    x.register(val);
                }
                Inst::Check { addr, .. } => x.register(addr),
                Inst::FBin { a, b, .. } => {
                    x.register(a);
                    x.register(b);
                }
                Inst::FUn { a, .. } | Inst::Conv { a, .. } => x.register(a),
                Inst::Single { op, a, b, .. } => {
                    x.register(a);
                    if op.two() {
                        x.register(b);
                    }
                }
                Inst::Arm { op, args, .. } => match op {
                    ArmOp::Pointer => x.unless(&mut args[1], sum_holds),
                    ArmOp::Choose { test, cc, .. } => {
                        let mut c = Cond { test: *test, cc: *cc, a: args[0], b: args[1] };
                        x.cond(&mut c);
                        (*cc, args[0], args[1]) = (c.cc, c.a, c.b);
                        x.register(&mut args[2]);
                        x.register(&mut args[3]);
                    }
                    _ => args.iter_mut().for_each(|a| x.register(a)),
                },
                Inst::BinMem { .. } | Inst::DivWide { .. } | Inst::FBinMem { .. } | Inst::Update { .. } => {
                    unreachable!("only made for x86-64")
                }
                // Numbers that are put together; pairs are never constants here, and what is not there is 0.
                Inst::Wide { a, b, .. } => {
                    x.register(a);
                    x.register(b);
                }
                Inst::Const { .. }
                | Inst::FConst { .. }
                | Inst::Copy { .. }
                | Inst::MemSize { .. }
                | Inst::Own { .. }
                | Inst::Secret { .. }
                | Inst::Lanes { .. }
                | Inst::Call { .. }
                | Inst::Rt { .. }
                | Inst::Vector { .. } => {}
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

// ---------------------------------------------------------------------------------------
// Joined operations

/// Joins operations with the only one that uses their result, in the same loop.
pub(crate) fn combine(f: &mut Fun) {
    let cfg = Cfg::new(f);
    chosen_sums(f, &cfg);
    let uses = count_uses(f);
    // The operations that may become a part of another one, and the loop each is in.
    let mut parts: Map<V, (Inst, u32)> = Map::default();
    for &b in &cfg.rpo {
        for i in &f.blocks[b as usize].insts {
            if let (Inst::Bin { dst, .. } | Inst::Set { dst, .. }, true) = (i, i.dst().is_some_and(|d| uses[d as usize] == 1)) {
                parts.insert(*dst, (i.clone(), cfg.loop_of[b as usize]));
            }
        }
    }
    if parts.is_empty() {
        return;
    }
    // Definitions come before uses in this order, so a part is final when it is looked at.
    for &b in &cfg.rpo {
        let l = cfg.loop_of[b as usize];
        for i in &mut f.blocks[b as usize].insts {
            if let Some(new) = joined(i, &|o| part(&parts, o, l)) {
                if let Some(p) = new.dst().and_then(|d| parts.get_mut(&d)) {
                    // Too much of it has changed for the ones below.
                    p.0 = Inst::MemSize { dst: 0 };
                }
                *i = new;
            }
        }
    }
}

/// `if c { x + y } else { x }` for a variable `x` of a loop becomes `x + if c { y } else { 0 }`. That is as many instructions, but
/// one instead of two from each round to the next.
fn chosen_sums(f: &mut Fun, cfg: &Cfg) {
    let uses = count_uses(f);
    for (b, &l) in cfg.loop_of.iter().enumerate() {
        if l == NONE {
            continue;
        }
        let header = cfg.loops[l as usize].header;
        // What the next round gets for the variable `x`.
        let next = |x: V, new: V| {
            let k = f.blocks[header as usize].params.iter().position(|p| *p == x);
            k.is_some_and(|k| f.blocks[b].term.edges().any(|e| e.to == header && e.args[k] == Op::V(new)))
        };
        let mut found = Vec::new();
        for (at, i) in f.blocks[b].insts.iter().enumerate() {
            let Inst::Select { dst, cond, t, f: e } = *i else { continue };
            if cond.cc.float() || known(cond).is_some() {
                continue;
            }
            for (sum, keep, holds) in [(t, e, true), (e, t, false)] {
                let (Op::V(s), Op::V(x)) = (sum, keep) else { continue };
                let made = f.blocks[b].insts[..at].iter().find(|i| i.dst() == Some(s));
                let Some(&Inst::Bin { op: op @ (BinOp::Add | BinOp::Sub), a, b: c, .. }) = made else { continue };
                let y = if a == keep { c } else { a };
                if uses[s as usize] == 1 && matches!(y, Op::V(_)) && (a == keep || op == BinOp::Add && c == keep) && next(x, dst) {
                    let (t, f) = if holds { (y, Op::I(0)) } else { (Op::I(0), y) };
                    found.push((at, Inst::Select { dst: NONE, cond, t, f }, Inst::Bin { op, dst, a: keep, b: Op::I(0) }));
                    break;
                }
            }
        }
        for (at, mut select, mut sum) in found.into_iter().rev() {
            let new = f.nv;
            f.nv += 1;
            if let (Inst::Select { dst, .. }, Inst::Bin { b, .. }) = (&mut select, &mut sum) {
                (*dst, *b) = (new, Op::V(new));
            }
            f.blocks[b].insts.splice(at..=at, [select, sum]);
        }
    }
}

/// The operation that gives `o`, if nothing else uses it and it is in the loop `l`.
fn part(parts: &Map<V, (Inst, u32)>, o: Op, l: u32) -> Option<&Inst> {
    match o {
        Op::V(v) => parts.get(&v).filter(|p| p.1 == l).map(|p| &p.0),
        _ => None,
    }
}

/// `o` as another value shifted by a constant.
fn shifted(i: Option<&Inst>) -> Option<(Op, Shift, u8)> {
    let Some(&Inst::Bin { op, a: a @ Op::V(_), b: Op::I(k), .. }) = i else { return None };
    let by = (k & 63) as u8;
    match op {
        BinOp::Shl => Some((a, Shift::Lsl, by)),
        BinOp::ShrU => Some((a, Shift::Lsr, by)),
        BinOp::ShrS => Some((a, Shift::Asr, by)),
        BinOp::Rotl => Some((a, Shift::Ror, (64 - by) % 64)),
        _ => None,
    }
}

/// The number of ones in `k`, if they are its lowest bits.
fn low_mask(k: i64) -> Option<u8> {
    let k = k as u64;
    (k != 0 && k & k.wrapping_add(1) == 0).then_some(k.count_ones() as u8)
}

/// One instruction that does what `i` and the operation behind one of its operands do.
fn joined<'a>(i: &Inst, part: &impl Fn(Op) -> Option<&'a Inst>) -> Option<Inst> {
    let zero = Op::I(0);
    let arm = |op: ArmOp, dst: V, args: [Op; 4]| Some(Inst::Arm { op, dst, args });
    // What only inverts all bits of another value.
    let inverted = |o: Op| match part(o) {
        Some(&Inst::Bin { op: BinOp::Xor, a: a @ Op::V(_), b: Op::I(-1), .. }) => Some(a),
        _ => None,
    };
    match *i {
        Inst::Bin { op: op @ (BinOp::Add | BinOp::Sub), dst, a, b } => {
            let orders = [(a, b), (b, a)];
            for (x, y) in orders.into_iter().take(if op == BinOp::Add { 2 } else { 1 }) {
                match part(y) {
                    Some(&Inst::Bin { op: BinOp::Mul, a: m, b: n, .. }) => {
                        return arm(if op == BinOp::Add { ArmOp::MulAdd } else { ArmOp::MulSub }, dst, [m, n, x, zero]);
                    }
                    // One more if the condition holds.
                    Some(&Inst::Set { cond, .. })
                        if op == BinOp::Add && !cond.cc.float() && known(cond).is_none() && matches!(x, Op::V(_)) =>
                    {
                        return arm(ArmOp::Choose { test: cond.test, cc: cond.cc.negate(), other: Else::Inc }, dst, [cond.a, cond.b, x, x]);
                    }
                    p => {
                        if let (Some((y, shift, by)), true) = (shifted(p).filter(|s| s.1 != Shift::Ror), !matches!(x, Op::I(k) if k != 0)) {
                            return arm(ArmOp::Shifted { op, not: false, shift, by }, dst, [x, y, zero, zero]);
                        }
                    }
                }
            }
            None
        }
        Inst::Bin { op: BinOp::And, dst, a, b: Op::I(mask) } => {
            let width = low_mask(mask)?;
            let (x, shift, from) = shifted(part(a))?;
            // The bits that a shift with a sign copies are not in the field.
            (matches!(shift, Shift::Lsr | Shift::Asr) && from + width <= 64).then_some(Inst::Arm {
                op: ArmOp::Extract { signed: false, from, width },
                dst,
                args: [x, zero, zero, zero],
            })
        }
        Inst::Bin { op: op @ (BinOp::And | BinOp::Or | BinOp::Xor), dst, a, b: b @ Op::V(_) } => {
            for (x, y) in [(a, b), (b, a)] {
                if let Some(y) = inverted(y) {
                    return arm(ArmOp::Shifted { op, not: true, shift: Shift::Lsl, by: 0 }, dst, [x, y, zero, zero]);
                }
                if let Some((y, shift, by)) = shifted(part(y)) {
                    return arm(ArmOp::Shifted { op, not: false, shift, by }, dst, [x, y, zero, zero]);
                }
            }
            None
        }
        Inst::Bin { op: BinOp::Shl, dst, a, b: Op::I(k) } => {
            let to = (k & 63) as u8;
            let Some(&Inst::Bin { op: BinOp::And, a: x @ Op::V(_), b: Op::I(mask), .. }) = part(a) else { return None };
            let width = low_mask(mask)?.min(64 - to);
            arm(ArmOp::Insert { signed: false, to, width }, dst, [x, zero, zero, zero])
        }
        Inst::Bin { op: op @ (BinOp::ShrU | BinOp::ShrS), dst, a, b: Op::I(k) } => {
            let down = (k & 63) as u8;
            let (x, Shift::Lsl, up) = shifted(part(a))? else { return None };
            let signed = op == BinOp::ShrS;
            let op = if down >= up {
                ArmOp::Extract { signed, from: down - up, width: 64 - down }
            } else {
                ArmOp::Insert { signed, to: up - down, width: 64 - up }
            };
            arm(op, dst, [x, zero, zero, zero])
        }
        Inst::Select { dst, cond, t, f } if !cond.cc.float() && known(cond).is_none() => {
            let other = |o: Op| match part(o) {
                Some(&Inst::Bin { op: BinOp::Add, a: x @ Op::V(_), b: Op::I(1), .. }) => Some((x, Else::Inc)),
                Some(&Inst::Bin { op: BinOp::Sub, a: Op::I(0), b: x @ Op::V(_), .. }) => Some((x, Else::Neg)),
                Some(&Inst::Bin { op: BinOp::Xor, a: x @ Op::V(_), b: Op::I(-1), .. }) => Some((x, Else::Inv)),
                _ => None,
            };
            let plain = |o: Op| matches!(o, Op::V(_) | Op::I(0));
            let choose =
                |cc: Cc, other: Else, keep: Op, x: Op| arm(ArmOp::Choose { test: cond.test, cc, other }, dst, [cond.a, cond.b, keep, x]);
            match (other(t), other(f)) {
                (_, Some((x, o))) if plain(t) => choose(cond.cc, o, t, x),
                (Some((x, o)), _) if plain(f) => choose(cond.cc.negate(), o, f, x),
                _ => None,
            }
        }
        _ => None,
    }
}

#[cfg(test)]
#[path = "a64low/tests.rs"]
mod tests;
