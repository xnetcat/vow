//! Mistakes on purpose, for the tests that count how many of them the validator finds: `tests/random.rs` here, and
//! `tests/validate.rs` of the `vow` command. The allocator or an emitter does one thing wrong, at one place of a program.
//! They are in builds with debug assertions only, and there only when a test asks for one.

use crate::a64::Shift;
use crate::a64low::ArmOp;
use crate::mir::{BinOp, Cc, Class, Cond, FBinOp, Fun, Inst, Op, Term, V};
use crate::ra::{Alloc, Loc, Machine, Set};
use crate::simd::lanewise::Act;
use crate::single::SingleOp;
use crate::{ErrorKind, Options, Target};
use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};
use vow_ir::{Program, SimdOp};
use vow_validate::passes::Difference;

mod passes;
pub(crate) use passes::{left, quiet};
pub use passes::{Slip, RARE, REVIEW, SLIPS};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// A value is in another register than the allocator chose.
    Register,
    /// In another word of the stack.
    Slot,
    /// It is taken for another constant.
    Constant,
    /// A register that a call destroys is not saved around it.
    Save,
    /// It is read again from another place.
    SavePlace,
    /// A value on the stack is read into another register than the instruction needs.
    Brief,
    /// What a call of the function destroys lacks a register.
    Destroyed,
    /// It is asked of the function before values got other names. That matters so seldom that a test in `x86opt.rs` has a
    /// function for it.
    Names,
    /// A register of the caller is used and not saved.
    Kept,
    /// Of moves at the same time one is missing.
    Move,
    /// They are done one after the other.
    Order,
    /// Two of the values change places.
    Edge,
    /// The copy to the other name of a value is missing.
    Split,
    /// A word is read from the place next to it on the stack.
    Load,
    /// A load or store in the memory of the program is 8 bytes further.
    Address,
    /// Its index is scaled in another way.
    Scale,
    /// A condition between integers is another one: `<=` for `<`, `!=` for `==`.
    Condition,
    /// An instruction has no code.
    Nothing,
    /// It reads its first operand twice, and not the second one.
    Operand,
    /// A constant operand is another one.
    Immediate,
    /// Of two words that one instruction loads or stores each goes to the place of the other. Only on ARM64.
    Pair,
    /// The first two operands of a routine of the runtime change places, and the emitter says that they belong there.
    Args,
    /// A sum that does not fit goes on.
    Unstopped,
    /// It ends the program with another message.
    Message,
    /// A function gives back less of the stack than it took.
    Frame,
    /// The flags are taken for those of a comparison with the same second operand, which has another first one.
    Stale,
    /// The code in front of a jump table lets a number without an entry through, asks nothing, or takes the number for one with a
    /// sign.
    Bound,
    Unbounded,
    Signed,
    /// The jump is by another entry of the table.
    Entry,
    /// A number of fewer than 64 bits is loaded with a sign instead of without, or the other way round.
    Extend,
    /// The last step of a result is missing, or the one in front of a division or a store.
    Step,
    /// A condition that is known goes to the wrong side.
    Side,
    /// Another word of the runtime is read.
    Word,
    /// The end of the memory is taken for a part of it.
    Limit,
    /// An address that is only computed is 8 bytes further.
    Reach,
    /// The last instruction of the machine in the code of one is missing, though those before it have read all operands: the
    /// multiplication of `x * x` behind the move, or the count behind the turned bits.
    Last,
    /// Two bytes of a word that a condition gave are taken, of which only one is written. On x86-64.
    Part,
    /// A field that has to be 0 is not, so that no processor has the instruction. On x86-64.
    Field,
    /// The two operands of a difference, a quotient, a rest or a shift change places.
    Swap,
    /// The two operands of a comparison of floats do.
    Real,
    /// It has another answer for numbers that are not comparable, and only for them.
    Nan,
    /// An instruction of ARM64 that does two things shifts by one more, or the other way, or takes other bits.
    Amount,
    /// The lanes of a vector come from the other half, or from the other operand.
    Lanes,
    /// The last instruction of the machine in the code of one is there twice.
    Twice,
    /// One of several is missing, whichever it is.
    Missing,
    /// A jump within the code of an instruction, or of the slow part of it, is missing.
    Jump,
    /// The code for AVX2 runs where the processor does not have it, or its test has no jump behind it.
    Unable,
    Unasked,
    /// An operation on floats of 32 bits is the one on 64.
    Width,
    /// A mistake of a pass of the optimiser.
    Pass(Slip),
    /// No mistake: the validator says of every function with more passes than this level of [`crate::mopt::Traits::fewer`] leaves that it
    /// cannot follow them.
    Fewer(u8),
    /// No mistake: it takes too long for the validator to compare any function with what it was before its passes.
    Endless,
    /// No mistake of the compiler: the system refuses to map the pages of the constants, because the program asks for something that
    /// there is not. It has to run as always.
    Refused,
}

/// Those that are made in programs.
pub const ALL: [Fault; 49] = [
    Fault::Register,
    Fault::Slot,
    Fault::Constant,
    Fault::Save,
    Fault::SavePlace,
    Fault::Brief,
    Fault::Destroyed,
    Fault::Kept,
    Fault::Move,
    Fault::Order,
    Fault::Edge,
    Fault::Split,
    Fault::Load,
    Fault::Address,
    Fault::Scale,
    Fault::Condition,
    Fault::Nothing,
    Fault::Operand,
    Fault::Immediate,
    Fault::Pair,
    Fault::Args,
    Fault::Unstopped,
    Fault::Message,
    Fault::Frame,
    Fault::Stale,
    Fault::Bound,
    Fault::Unbounded,
    Fault::Signed,
    Fault::Entry,
    Fault::Extend,
    Fault::Step,
    Fault::Side,
    Fault::Word,
    Fault::Limit,
    Fault::Reach,
    Fault::Last,
    Fault::Part,
    Fault::Field,
    Fault::Swap,
    Fault::Real,
    Fault::Nan,
    Fault::Amount,
    Fault::Lanes,
    Fault::Twice,
    Fault::Missing,
    Fault::Jump,
    Fault::Unable,
    Fault::Unasked,
    Fault::Width,
];

thread_local! {
    /// The fault to make and how many places for it come before; how many there were.
    static PLAN: Cell<(Option<Fault>, usize, usize)> = const { Cell::new((None, 0, 0)) };
}

thread_local! {
    /// Whether the passes that are compared are running: one that runs before them, too, makes no mistake there.
    static COMPARED: Cell<bool> = const { Cell::new(false) };
}

/// From here on the passes are compared, or no longer.
pub(crate) fn compared(now: bool) {
    COMPARED.set(now);
}

/// The place that is all of them.
pub const EVERYWHERE: usize = usize::MAX - 1;

/// The program that `make` compiles has the fault at place `at`, if it has so many. Gives how many it has.
pub fn with<R: Send>(fault: Fault, at: usize, make: impl FnOnce() -> R + Send) -> (R, usize) {
    // The compiler stays on a thread with enough stack, and the plan belongs to that one.
    vow_core::stack::with_big_stack(|| {
        /// The compiler may panic, and the thread may go on.
        struct Back;
        impl Drop for Back {
            fn drop(&mut self) {
                PLAN.set((None, 0, 0));
                COMPARED.set(false);
            }
        }
        let _back = Back;
        PLAN.set((Some(fault), at, 0));
        let made = make();
        (made, PLAN.replace((None, 0, 0)).2)
    })
}

/// What `make` compiles once more has no fault of a pass, unless it is everywhere: those behind it keep their places. One in the machine
/// code was not made yet, as the passes are compared first.
pub(crate) fn once_more<R>(make: impl FnOnce() -> R) -> R {
    let plan = PLAN.get();
    if plan.1 == EVERYWHERE || !matches!(plan.0, Some(Fault::Pass(_))) {
        return make();
    }
    PLAN.set((None, 0, 0));
    let made = make();
    PLAN.set(plan);
    made
}

/// Whether this is the place.
pub(crate) fn here(fault: Fault) -> bool {
    let (plan, at, seen) = PLAN.get();
    if plan != Some(fault) || matches!(fault, Fault::Pass(slip) if !slip.is_early()) && !COMPARED.get() {
        return false;
    }
    PLAN.set((plan, at, seen + 1));
    at == seen || at == EVERYWHERE
}

/// Why what has these passes is not followed, whatever it is.
pub(crate) fn unfollowed(fewer: u8) -> Option<Difference> {
    match PLAN.get().0 {
        Some(Fault::Fewer(level)) if fewer < level => Some(Difference::new("a test wants fewer passes")),
        Some(Fault::Endless) => Some(Difference::unfinished("a test wants it to take too long")),
        _ => None,
    }
}

fn next(of: &[u8], r: u8) -> u8 {
    of.iter().position(|x| *x == r).map_or(r, |k| of[(k + 1) % of.len()])
}

fn other(m: &Machine, r: u8) -> u8 {
    if m.ints.contains(&r) {
        next(m.ints, r)
    } else {
        next(m.floats, r)
    }
}

/// The faults of an allocation, and of the names that go with it: the first one of those is `names`.
pub(crate) fn allocation(a: &mut Alloc, named: Option<&mut Fun>, names: V, m: &Machine) {
    if let Some(f) = named {
        split(f, names);
    }
    for l in &mut a.loc {
        match l {
            Loc::R(r) if here(Fault::Register) => *r = other(m, *r),
            Loc::S(s) if a.slots > 1 && *s < a.pair_slots && here(Fault::Slot) => *s = (*s + 1) % a.pair_slots,
            Loc::K(k) if here(Fault::Constant) => *k ^= 1,
            Loc::F(x) if here(Fault::Constant) => *x ^= 1 << 52,
            _ => {}
        }
        // The code that saves the caller's registers knows it: only the place is wrong.
        if let Loc::R(r) = &*l {
            a.used |= 1 << *r;
        }
    }
    a.saves.retain(|_| !here(Fault::Save));
    for s in &mut a.saves {
        match &mut s.at {
            Loc::S(k) if a.slots > 1 && *k < a.pair_slots && here(Fault::SavePlace) => *k = (*k + 1) % a.pair_slots,
            _ => {}
        }
    }
    for b in &mut a.brief {
        if here(Fault::Brief) {
            b.reg = other(m, b.reg);
            a.used |= 1 << b.reg;
        }
    }
}

/// The faults of the code of single instructions. `f` is the function without other names, if there are none.
pub(crate) fn code(named: &mut Option<Fun>, f: &Fun, arm64: bool) {
    if !matches!(PLAN.get().0, Some(Fault::Address | Fault::Scale | Fault::Condition)) {
        return;
    }
    for b in &mut named.get_or_insert_with(|| f.clone()).blocks {
        for i in &mut b.insts {
            // A byte has no other scale on ARM64: that bit of the instruction is a shift by 0 there.
            let scaled = !arm64 || i.access().is_some_and(|(_, elem)| elem.bytes() > 1);
            match i {
                Inst::Load { addr, .. }
                | Inst::Store { addr, .. }
                | Inst::LoadAs { addr, .. }
                | Inst::StoreAs { addr, .. }
                | Inst::BinMem { addr, .. }
                | Inst::FBinMem { addr, .. }
                | Inst::Update { addr, .. } => {
                    if here(Fault::Address) {
                        addr.disp += 8;
                    }
                    if scaled && matches!(addr.index, Op::V(_)) && here(Fault::Scale) {
                        addr.shift ^= 3;
                    }
                }
                Inst::Set { cond, .. } | Inst::Select { cond, .. } => condition(&mut cond.cc),
                Inst::Arm { op: ArmOp::Choose { cc, .. }, .. } => condition(cc),
                _ => {}
            }
        }
        if let Term::Br { cond, .. } = &mut b.term {
            condition(&mut cond.cc);
        }
    }
}

/// The comparison of floats that the emitter makes for `c`.
pub(crate) fn floats(mut c: Cond) -> Cond {
    let other = match c.cc {
        Cc::FLt => Cc::FNle,
        Cc::FNle => Cc::FLt,
        Cc::FLe => Cc::FNlt,
        Cc::FNlt => Cc::FLe,
        _ => return c,
    };
    if c.a != c.b && matches!((c.a, c.b), (Op::V(_), Op::V(_))) && here(Fault::Real) {
        std::mem::swap(&mut c.a, &mut c.b);
    }
    // `a < b` is `!(b <= a)` for all others.
    if matches!((c.a, c.b), (Op::V(_), Op::V(_))) && here(Fault::Nan) {
        (c.cc, c.a, c.b) = (other, c.b, c.a);
    }
    c
}

fn condition(cc: &mut Cc) {
    let other = match *cc {
        Cc::E => Cc::Ne,
        Cc::Ne => Cc::E,
        Cc::L => Cc::Le,
        Cc::Le => Cc::L,
        Cc::G => Cc::Ge,
        Cc::Ge => Cc::G,
        Cc::UL => Cc::ULe,
        Cc::ULe => Cc::UL,
        Cc::UG => Cc::UGe,
        Cc::UGe => Cc::UG,
        Cc::FEq | Cc::FNe | Cc::FLt | Cc::FNlt | Cc::FLe | Cc::FNle => return,
    };
    if here(Fault::Condition) {
        *cc = other;
    }
}

fn split(f: &mut Fun, names: V) {
    for i in f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        if let Inst::Copy { dst, src: src @ Op::V(_) } = i {
            let nothing = match f.classes.get(*dst) {
                Class::Int => Op::I(0),
                Class::Float => Op::F(0),
                Class::Pair | Class::Quad => continue,
            };
            if *dst >= names && here(Fault::Split) {
                *src = nothing;
            }
        }
    }
}

/// `i` as the emitter should take it for what it is; `None`: not at all.
pub(crate) fn instruction(i: &Inst) -> Option<Inst> {
    if crate::told::only_moves(i) || matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. }) {
        return Some(i.clone());
    }
    if here(Fault::Nothing) {
        return None;
    }
    let mut i = i.clone();
    if let Inst::Bin { a: Op::V(a), b, .. }
    | Inst::Set { cond: Cond { a: Op::V(a), b, .. }, .. }
    | Inst::Exact { a: Op::V(a), b, .. }
    | Inst::Fits { a: Op::V(a), b, .. }
    | Inst::MulHigh { a: Op::V(a), b, .. }
    | Inst::Div { a: Op::V(a), b, .. }
    | Inst::Single { a: Op::V(a), b, .. } = &mut i
    {
        match b {
            Op::V(x) if x != a && here(Fault::Operand) => *x = *a,
            Op::I(k) if *k != 0 && here(Fault::Immediate) => *k ^= 1,
            _ => {}
        }
    }
    match &mut i {
        Inst::Bin { op: BinOp::Sub | BinOp::Shl | BinOp::ShrU | BinOp::ShrS, a, b, .. }
        | Inst::Exact { op: BinOp::Sub, a, b, .. }
        | Inst::Fits { op: BinOp::Sub, a, b, .. }
        | Inst::Div { a, b, .. }
        | Inst::FBin { op: FBinOp::Sub | FBinOp::Div, a, b, .. }
        | Inst::Single { op: SingleOp::Bin(FBinOp::Sub | FBinOp::Div) | SingleOp::Pick(_), a, b, .. }
            if a != b && matches!((&*a, &*b), (Op::V(_), Op::V(_))) && here(Fault::Swap) =>
        {
            std::mem::swap(a, b);
        }
        Inst::DivWide { high, low, .. } if high != low && here(Fault::Swap) => std::mem::swap(high, low),
        Inst::DivWide { high, by, .. } if high != by && here(Fault::Operand) => *high = Op::I(0),
        Inst::Single { op: SingleOp::Bin(op), dst, a, b } if matches!((&*a, &*b), (Op::V(_), Op::V(_))) && here(Fault::Width) => {
            i = Inst::FBin { op: *op, dst: *dst, a: *a, b: *b };
        }
        Inst::Arm { op, .. } => match op {
            ArmOp::Shifted { by, .. } if here(Fault::Amount) => *by ^= 1,
            ArmOp::Shifted { shift, .. } if here(Fault::Amount) => {
                *shift = if *shift == Shift::Lsl { Shift::Lsr } else { Shift::Lsl };
            }
            ArmOp::Extract { from, width, .. } if here(Fault::Amount) => {
                if *from > 0 {
                    *from -= 1;
                } else {
                    *width -= 1;
                }
            }
            ArmOp::Insert { to, .. } if *to > 0 && here(Fault::Amount) => *to -= 1,
            _ => {}
        },
        Inst::Lanes { op, args, .. } => {
            let half = match op.act {
                Act::Ir(SimdOp::WidenLow) => Some(SimdOp::WidenHigh),
                Act::Ir(SimdOp::WidenHigh) => Some(SimdOp::WidenLow),
                Act::Ir(SimdOp::Low) => Some(SimdOp::High),
                Act::Ir(SimdOp::High) => Some(SimdOp::Low),
                _ => None,
            };
            if let Some(half) = half.filter(|_| here(Fault::Lanes)) {
                op.act = Act::Ir(half);
            } else if let ([a, b, ..], true) = (&mut args[..], ordered(op.act)) {
                if a != b && matches!((&*a, &*b), (Op::V(_), Op::V(_))) && here(Fault::Lanes) {
                    std::mem::swap(a, b);
                }
            }
        }
        _ => {}
    }
    Some(i)
}

/// Whether the first two operands have an order.
fn ordered(act: Act) -> bool {
    use SimdOp::{Div, Join, Le, Lt, Narrow, Shuffle, Sub, SubSat};
    match act {
        Act::Ir(op) => matches!(op, Sub | SubSat | Div | Lt | Le | Narrow | Join | Shuffle),
        Act::Blend | Act::AndNot | Act::Repeat | Act::Table | Act::Steps | Act::SumBoth => true,
        Act::Spread | Act::Sum => false,
    }
}

/// Whether the first step of the code of `i` reads all that it is made of: one value, once or twice. The last one of a conversion
/// is a jump for numbers that do not fit ([`Fault::Jump`]).
pub(crate) fn of_one_value(i: &Inst) -> bool {
    let all = crate::told::operands(i, Some);
    let one = all.iter().all(|o| matches!((o, all.first()), (Some(Op::V(a)), Some(Some(Op::V(b)))) if a == b));
    let computes =
        matches!(i, Inst::Bin { .. } | Inst::FBin { .. } | Inst::FUn { .. } | Inst::Ctz { .. } | Inst::Arm { .. } | Inst::Single { .. });
    computes && one && i.dst().is_some()
}

/// The address of the message for a sum that does not fit. `None`: nothing tests whether it does.
pub(crate) fn message(text: i64) -> Option<i64> {
    if here(Fault::Unstopped) {
        return None;
    }
    Some(if here(Fault::Message) { text + 1 } else { text })
}

/// The registers `all` for the operands of a routine, or with the first two exchanged.
pub(crate) fn args<const N: usize>(mut all: [u8; N], count: usize) -> [u8; N] {
    if count > 1 && here(Fault::Args) {
        all.swap(0, 1);
    }
    all
}

/// The faults of moves at the same time. `true`: they are to be done as they are here.
pub(crate) fn moves<T: Copy>(all: &mut Vec<(T, T)>) -> bool {
    for k in (0..all.len()).rev() {
        if here(Fault::Move) {
            all.remove(k);
        }
    }
    for k in 1..all.len() {
        if here(Fault::Edge) {
            let from = all[0].1;
            all[0].1 = all[k].1;
            all[k].1 = from;
        }
    }
    all.len() > 1 && here(Fault::Order)
}

/// `set` without one of its registers.
pub(crate) fn fewer(fault: Fault, set: Set) -> Set {
    (0..64).filter(|r| set >> r & 1 == 1).fold(0, |m, r| if here(fault) { m } else { m | 1 << r })
}

/// What a program printed, and its status. `None`: it was still running after some time.
pub type Ran = Option<(Vec<u8>, i32)>;

/// A program, and what it prints and its status if nothing is wrong.
pub struct Case {
    pub name: String,
    pub program: Program,
    /// [`Options::bounds_checks`]
    pub checks: bool,
    pub right: (Vec<u8>, i32),
}

/// What came of the faults in some programs.
pub struct Count {
    /// Those with which a program does something else, and how many of them the validator found.
    pub wrong: usize,
    pub found: usize,
    /// The kinds of which it found none, not even one that changes nothing in what the program does.
    pub never: Vec<Fault>,
    /// One line for each kind, and for each that was not found.
    pub report: String,
}

/// Makes faults of `all` kinds at a few places of each program, until `most` of the kind changed what a program does.
/// `run` starts an executable for `target`, and the programs come with what they do without a fault.
pub fn count(all: &[Fault], programs: &[Case], target: Target, most: usize, run: &(dyn Fn(&[u8]) -> Ran + Sync)) -> Count {
    let next = AtomicUsize::new(0);
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get()).min(all.len());
    let mut kinds: Vec<(usize, Count)> = std::thread::scope(|scope| {
        let work = || {
            let mut mine = Vec::new();
            loop {
                let k = next.fetch_add(1, Ordering::Relaxed);
                match all.get(k) {
                    Some(fault) => mine.push((k, count_of(*fault, programs, target, most, run))),
                    None => return mine,
                }
            }
        };
        let all: Vec<_> = (0..workers).map(|_| scope.spawn(work)).collect();
        all.into_iter().flat_map(|w| w.join().expect("a worker of the count")).collect()
    });
    kinds.sort_by_key(|k| k.0);
    kinds.into_iter().fold(Count { wrong: 0, found: 0, never: Vec::new(), report: String::new() }, |sum, (_, k)| Count {
        wrong: sum.wrong + k.wrong,
        found: sum.found + k.found,
        never: [sum.never, k.never].concat(),
        report: sum.report + &k.report,
    })
}

/// The same for one kind of them.
pub fn count_of(fault: Fault, programs: &[Case], target: Target, most: usize, run: &(dyn Fn(&[u8]) -> Ran + Sync)) -> Count {
    // For each program. Many places of a pass come to nothing.
    let pass = matches!(fault, Fault::Pass(_));
    let tried = if pass { most.max(16) } else { 4 };
    let emit = |p: &Program, bounds_checks, validate| {
        let options = Options { validate, bounds_checks, most_memory: Some(1 << 30), ..Options::default() };
        crate::emit_native(p, &options, target)
    };
    let (mut wrong, mut found, mut harmless, mut refused) = (0, 0, 0, 0);
    let mut missed = String::new();
    for Case { name, program: p, checks, right } in programs {
        let (whole, places) = with(fault, usize::MAX, || emit(p, *checks, false).expect("a program without a fault"));
        // The places are taken in another order for each program, evenly spread.
        let step = (places / tried).max(1);
        let first = name.bytes().fold(format!("{fault:?}").len(), |h, b| h.wrapping_mul(31).wrapping_add(b.into())) % step;
        for at in (first..places).step_by(step).take(tried) {
            // An emitter may stop, or panic, at what no allocator does.
            let made = std::panic::catch_unwind(|| with(fault, at, || emit(p, *checks, false)).0);
            let Ok(Ok(code)) = made else { continue };
            if code == whole {
                continue;
            }
            let same = run(&code).as_ref() == Some(right);
            // Of those of a pass there are many, and one that is seen says that the kind is.
            if pass && same && found + refused > 0 {
                harmless += 1;
                continue;
            }
            let seen = match with(fault, at, || emit(p, *checks, true)).0 {
                // A function with a mistake of a pass is made once more, without that pass.
                Ok(again) if pass => again != code && run(&again).as_ref() == Some(right),
                // With other passes there are fewer places, and this one is not among them.
                Ok(again) if again != code && run(&again).as_ref() == Some(right) => continue,
                Ok(_) => false,
                Err(e) => {
                    assert_eq!(e.kind, ErrorKind::Miscompiled, "{e}");
                    true
                }
            };
            if same {
                harmless += 1;
                refused += usize::from(seen);
                continue;
            }
            wrong += 1;
            found += usize::from(seen);
            if !seen {
                missed += &format!("  not found: {name}, {fault:?} {at} of {places}\n");
            }
            if pass && wrong >= most {
                break;
            }
        }
        if wrong >= most {
            break;
        }
    }
    let report = format!("{fault:?}: {found} of {wrong} found; {refused} of {harmless} that change nothing refused\n{missed}");
    let never = if found + refused == 0 { vec![fault] } else { Vec::new() };
    Count { wrong, found, never, report }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_compiler_that_panics_leaves_no_fault_behind() {
        vow_core::stack::with_big_stack(|| {
            let stops = || with(Fault::Load, EVERYWHERE, || assert!(!here(Fault::Load), "the fault"));
            assert!(std::panic::catch_unwind(stops).is_err());
            assert!(!here(Fault::Load));
        });
    }
}
