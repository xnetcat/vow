//! ARM64 machine code: the encoding of each instruction the backend uses, and an assembler
//! with labels.
//!
//! # Registers
//!
//! `x0`-`x30` have the numbers 0-30, and [`ZR`] (31) is the zero register or, where an
//! instruction says so, the stack pointer [`SP`]. `v0`-`v31` have the numbers 32-63, so one
//! number says which kind a register is of ([`is_float`]).
//!
//! # Ranges
//!
//! What an instruction cannot reach is known in two places only. A function that encodes an
//! immediate panics for one that does not fit, and there is a test to ask first ([`add_imm`],
//! [`bitmask`], [`offset`], [`fmov_imm`]). A reference to a label starts in its shortest form,
//! and [`Asm::finish`] replaces those that do not reach by longer ones until all do:
//!
//! | | short | longer | longest |
//! |---|---|---|---|
//! | `b`, `bl` | 128 MiB | | `adrp`, `add`, `br` or `blr` |
//! | `b.cond`, `cbz` | 1 MiB | the opposite one around a `b` | the opposite one around the above |
//! | `tbz` | 32 KiB | the same | the same |
//! | `adr` | 1 MiB | | `adrp`, `add` |
//! | `ldr` of a constant | 1 MiB | | `adrp`, `ldr` |
//!
//! The longer forms destroy `x16`, so no value is in it where a label is referred to.
//!
//! The tests compare every form with what `clang` makes of its text.

use crate::BackendError;

mod names;

pub(crate) mod neon;

/// The zero register, as the operand of most instructions.
pub(crate) const ZR: u8 = 31;
/// The stack pointer, as the operand of the others.
pub(crate) const SP: u8 = 31;
/// The return address.
pub(crate) const LR: u8 = 30;
/// The first of the 32 registers for floats.
pub(crate) const V0: u8 = 32;
/// Those that code may use between two instructions of the program. `X16` holds nothing
/// where a label is referred to.
pub(crate) const X16: u8 = 16;
pub(crate) const X17: u8 = 17;

pub(crate) fn is_float(r: u8) -> bool {
    r >= V0
}

fn x(r: u8) -> u32 {
    debug_assert!(r < 32, "v{} where a general register goes", r.wrapping_sub(32));
    u32::from(r & 31)
}

fn v(r: u8) -> u32 {
    debug_assert!((32..64).contains(&r), "x{} where a float register goes", r);
    u32::from(r & 31)
}

// ---------------------------------------------------------------------------------------
// Conditions

/// A condition: what the flags of a comparison `a ? b` have to say.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum Cc {
    Eq = 0,
    Ne = 1,
    /// Without sign: at least, and less.
    Hs = 2,
    Lo = 3,
    /// Negative, and not. After `fcmp`: less, and its opposite, which holds for a NaN.
    Mi = 4,
    Pl = 5,
    /// The exact result has a sign bit too many, and not.
    Vs = 6,
    Vc = 7,
    /// Without sign: greater, and at most. After `fcmp` `Ls` is at most, and `Hi` its
    /// opposite, which holds for a NaN.
    Hi = 8,
    Ls = 9,
    Ge = 10,
    Lt = 11,
    Gt = 12,
    Le = 13,
}

impl Cc {
    pub(crate) fn negate(self) -> Cc {
        match self {
            Cc::Eq => Cc::Ne,
            Cc::Ne => Cc::Eq,
            Cc::Vs => Cc::Vc,
            Cc::Vc => Cc::Vs,
            Cc::Hs => Cc::Lo,
            Cc::Lo => Cc::Hs,
            Cc::Mi => Cc::Pl,
            Cc::Pl => Cc::Mi,
            Cc::Hi => Cc::Ls,
            Cc::Ls => Cc::Hi,
            Cc::Ge => Cc::Lt,
            Cc::Lt => Cc::Ge,
            Cc::Gt => Cc::Le,
            Cc::Le => Cc::Gt,
        }
    }
}

// ---------------------------------------------------------------------------------------
// Integers

/// How the last operand is shifted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub(crate) enum Shift {
    Lsl = 0,
    Lsr = 1,
    Asr = 2,
    /// Not for sums.
    Ror = 3,
}

/// The parts of an immediate of `add` and `sub`: 12 bits, and whether they count 4096.
pub(crate) fn add_imm(k: u64) -> Option<(u32, bool)> {
    match k {
        0..=0xFFF => Some((k as u32, false)),
        _ if k & 0xFFF == 0 && k >> 24 == 0 => Some(((k >> 12) as u32, true)),
        _ => None,
    }
}

/// `add d, n, #k` or `sub`; with `flags` `adds` and `subs`. `n` may be `SP`, and `d`
/// without `flags`.
pub(crate) fn addsub_imm(sub: bool, flags: bool, d: u8, n: u8, k: u64) -> u32 {
    let (imm, high) = add_imm(k).expect("an immediate of 12 bits");
    0x9100_0000 | u32::from(sub) << 30 | u32::from(flags) << 29 | u32::from(high) << 22 | imm << 10 | x(n) << 5 | x(d)
}

/// `add d, n, m, shift #by` or `sub`, with `flags` `adds` and `subs`.
pub(crate) fn addsub(sub: bool, flags: bool, d: u8, n: u8, m: u8, shift: Shift, by: u8) -> u32 {
    assert!(by < 64 && shift != Shift::Ror);
    0x8B00_0000 | u32::from(sub) << 30 | u32::from(flags) << 29 | (shift as u32) << 22 | x(m) << 16 | u32::from(by) << 10 | x(n) << 5 | x(d)
}

/// `add d, n, m` or `sub` where `d` and `n` may be `SP`.
pub(crate) fn addsub_sp(sub: bool, d: u8, n: u8, m: u8) -> u32 {
    0x8B20_6000 | u32::from(sub) << 30 | x(m) << 16 | x(n) << 5 | x(d)
}

pub(crate) fn add(d: u8, n: u8, m: u8) -> u32 {
    addsub(false, false, d, n, m, Shift::Lsl, 0)
}

pub(crate) fn sub(d: u8, n: u8, m: u8) -> u32 {
    addsub(true, false, d, n, m, Shift::Lsl, 0)
}

/// `cmp n, m`
pub(crate) fn cmp(n: u8, m: u8) -> u32 {
    addsub(true, true, ZR, n, m, Shift::Lsl, 0)
}

/// `cmp n, #k`
pub(crate) fn cmp_imm(n: u8, k: u64) -> u32 {
    addsub_imm(true, true, ZR, n, k)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub(crate) enum Logic {
    And = 0,
    Orr = 1,
    Eor = 2,
    /// `and` that sets the flags.
    Ands = 3,
}

/// The fields `N`, `immr` and `imms` (one after the other, 13 bits) of a constant that the
/// logical instructions can hold: a run of ones, rotated, repeated in all parts of 2, 4, ...
/// or 64 bits. Not 0, and not all ones.
pub(crate) fn bitmask(k: u64) -> Option<u32> {
    if k == 0 || k == u64::MAX {
        return None;
    }
    let mut size = 64;
    while size > 2 {
        let half = size / 2;
        let low = (1u64 << half) - 1;
        if k & low != k >> half & low {
            break;
        }
        size = half;
    }
    let mask = u64::MAX >> (64 - size);
    let part = k & mask;
    let ones = part.count_ones();
    // Rotated to the right until the run starts at bit 0.
    let turned = |by: u32| if by == 0 { part } else { (part >> by | part << (size - by)) & mask };
    let start = (0..size).find(|by| turned(*by) == u64::MAX >> (64 - ones))?;
    let immr = (size - start) % size;
    let imms = !(size * 2 - 1) & 0x3F | (ones - 1);
    Some(u32::from(size == 64) << 12 | immr << 6 | imms)
}

/// `and d, n, #k` and so on; `d` may be `SP`, except for `ands`.
pub(crate) fn logic_imm(op: Logic, d: u8, n: u8, k: u64) -> u32 {
    let fields = bitmask(k).expect("a constant of the logical instructions");
    0x9200_0000 | (op as u32) << 29 | fields << 10 | x(n) << 5 | x(d)
}

/// `and d, n, m, shift #by` and so on; with `not` the last operand is inverted: `bic`,
/// `orn`, `eon`, `bics`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn logic(op: Logic, not: bool, d: u8, n: u8, m: u8, shift: Shift, by: u8) -> u32 {
    assert!(by < 64);
    0x8A00_0000 | (op as u32) << 29 | (shift as u32) << 22 | u32::from(not) << 21 | x(m) << 16 | u32::from(by) << 10 | x(n) << 5 | x(d)
}

/// `mov d, m`, of general registers that are not `SP`.
pub(crate) fn mov(d: u8, m: u8) -> u32 {
    logic(Logic::Orr, false, d, ZR, m, Shift::Lsl, 0)
}

/// `movz d, #k, lsl #16 * at`: the other bits are 0.
pub(crate) fn movz(d: u8, k: u16, at: u8) -> u32 {
    assert!(at < 4);
    0xD280_0000 | u32::from(at) << 21 | u32::from(k) << 5 | x(d)
}

/// `movn`: the opposite of all bits that `movz` gives.
pub(crate) fn movn(d: u8, k: u16, at: u8) -> u32 {
    assert!(at < 4);
    0x9280_0000 | u32::from(at) << 21 | u32::from(k) << 5 | x(d)
}

/// `movk`: the other bits stay.
pub(crate) fn movk(d: u8, k: u16, at: u8) -> u32 {
    assert!(at < 4);
    0xF280_0000 | u32::from(at) << 21 | u32::from(k) << 5 | x(d)
}

/// The shortest instructions that put `k` in `d`.
pub(crate) fn constant(d: u8, k: u64) -> Vec<u32> {
    let part = |k: u64, at: usize| (k >> (16 * at)) as u16;
    let zeros = (0..4).filter(|at| part(k, *at) == 0).count();
    let ones = (0..4).filter(|at| part(k, *at) == u16::MAX).count();
    let simple = 4 - zeros.max(ones).min(3);
    if simple > 1 && bitmask(k).is_some() {
        return vec![logic_imm(Logic::Orr, d, ZR, k)];
    }
    if simple > 2 {
        // A repeated pattern in which one part is different.
        for at in 0..4 {
            for other in (0..4).filter(|other| *other != at) {
                let near = k & !(0xFFFF << (16 * at)) | u64::from(part(k, other)) << (16 * at);
                if bitmask(near).is_some() {
                    return vec![logic_imm(Logic::Orr, d, ZR, near), movk(d, part(k, at), at as u8)];
                }
            }
        }
    }
    let (rest, first): (u16, fn(u8, u16, u8) -> u32) = if ones > zeros { (u16::MAX, movn) } else { (0, movz) };
    let mut out: Vec<u32> = Vec::with_capacity(simple);
    for at in (0..4).filter(|at| part(k, *at) != rest) {
        out.push(match out.is_empty() {
            true => first(d, part(k, at) ^ rest, at as u8),
            false => movk(d, part(k, at), at as u8),
        });
    }
    if out.is_empty() {
        out.push(first(d, 0, 0));
    }
    out
}

/// `madd d, n, m, a` (`a + n * m`), or with `sub` `msub` (`a - n * m`).
pub(crate) fn madd(sub: bool, d: u8, n: u8, m: u8, a: u8) -> u32 {
    0x9B00_0000 | x(m) << 16 | u32::from(sub) << 15 | x(a) << 10 | x(n) << 5 | x(d)
}

/// The upper half of the product of two numbers with a sign.
pub(crate) fn smulh(d: u8, n: u8, m: u8) -> u32 {
    0x9B40_7C00 | x(m) << 16 | x(n) << 5 | x(d)
}

/// The upper half of the product of two numbers without a sign.
pub(crate) fn umulh(d: u8, n: u8, m: u8) -> u32 {
    0x9BC0_7C00 | x(m) << 16 | x(n) << 5 | x(d)
}

/// The quotient, cut off toward zero. 0 for a divisor of 0; the smallest number for the
/// smallest number and -1.
pub(crate) fn sdiv(d: u8, n: u8, m: u8) -> u32 {
    0x9AC0_0C00 | x(m) << 16 | x(n) << 5 | x(d)
}

pub(crate) fn udiv(d: u8, n: u8, m: u8) -> u32 {
    0x9AC0_0800 | x(m) << 16 | x(n) << 5 | x(d)
}

/// `n` shifted by `m` modulo 64.
pub(crate) fn shift_by(shift: Shift, d: u8, n: u8, m: u8) -> u32 {
    0x9AC0_2000 | (shift as u32) << 10 | x(m) << 16 | x(n) << 5 | x(d)
}

/// `ubfm`, or with `signed` `sbfm`. See [`shift_imm`], [`extract`] and [`insert_zero`].
fn bitfield(signed: bool, d: u8, n: u8, immr: u8, imms: u8) -> u32 {
    assert!(immr < 64 && imms < 64);
    (if signed { 0x9340_0000 } else { 0xD340_0000 }) | u32::from(immr) << 16 | u32::from(imms) << 10 | x(n) << 5 | x(d)
}

/// `n` shifted by `by`, which is less than 64.
pub(crate) fn shift_imm(shift: Shift, d: u8, n: u8, by: u8) -> u32 {
    assert!(by < 64);
    match shift {
        Shift::Lsl => bitfield(false, d, n, (64 - by) % 64, 63 - by),
        Shift::Lsr => bitfield(false, d, n, by, 63),
        Shift::Asr => bitfield(true, d, n, by, 63),
        Shift::Ror => 0x93C0_0000 | x(n) << 16 | u32::from(by) << 10 | x(n) << 5 | x(d),
    }
}

/// The low 32 bits of `n` rotated to the right by `by`, which is less than 32; the high 32 bits
/// of `d` become 0.
pub(crate) fn rotate_half(d: u8, n: u8, by: u8) -> u32 {
    assert!(by < 32);
    0x1380_0000 | x(n) << 16 | u32::from(by) << 10 | x(n) << 5 | x(d)
}

/// `rbit d, n ; clz d, d`: how many zeros are below the lowest 1; 64 for 0.
pub(crate) fn zeros_below(d: u8, n: u8) -> [u32; 2] {
    [0xDAC0_0000 | x(n) << 5 | x(d), 0xDAC0_1000 | x(d) << 5 | x(d)]
}

/// `ubfx`, or with `signed` `sbfx`: the `width` bits of `n` from bit `from` on.
pub(crate) fn extract(signed: bool, d: u8, n: u8, from: u8, width: u8) -> u32 {
    assert!(width > 0 && from + width <= 64);
    bitfield(signed, d, n, from, from + width - 1)
}

/// `ubfiz`, or with `signed` `sbfiz`: the lowest `width` bits of `n`, shifted to the left by `to`.
pub(crate) fn insert_zero(signed: bool, d: u8, n: u8, to: u8, width: u8) -> u32 {
    assert!(width > 0 && to + width <= 64);
    bitfield(signed, d, n, (64 - to) % 64, width - 1)
}

/// What a conditional select does with its second operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Else {
    /// `csel`
    Same,
    /// `csinc`: 1 more.
    Inc,
    /// `csinv`: all bits inverted.
    Inv,
    /// `csneg`
    Neg,
}

/// `n` if `cc` holds, else what `other` says about `m`.
pub(crate) fn select(other: Else, d: u8, n: u8, m: u8, cc: Cc) -> u32 {
    let (invert, inc) = match other {
        Else::Same => (0, 0),
        Else::Inc => (0, 1),
        Else::Inv => (1, 0),
        Else::Neg => (1, 1),
    };
    0x9A80_0000 | invert << 30 | x(m) << 16 | (cc as u32) << 12 | inc << 10 | x(n) << 5 | x(d)
}

/// `cset d, cc`: 1 if it holds, else 0.
pub(crate) fn cset(d: u8, cc: Cc) -> u32 {
    select(Else::Inc, d, ZR, ZR, cc.negate())
}

// ---------------------------------------------------------------------------------------
// Memory

/// What a load or store moves. Loads fill the whole register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mem {
    /// A byte, two, or four, with zeros above.
    B,
    H,
    W,
    X,
    /// The same with copies of the sign above. Loads only.
    Sb,
    Sh,
    Sw,
    /// A float of 32 bits, of 64, and 16 bytes.
    S,
    D,
    Q,
}

impl Mem {
    /// The logarithm of the number of bytes.
    pub(crate) fn scale(self) -> u8 {
        match self {
            Mem::B | Mem::Sb => 0,
            Mem::H | Mem::Sh => 1,
            Mem::W | Mem::Sw | Mem::S => 2,
            Mem::X | Mem::D => 3,
            Mem::Q => 4,
        }
    }

    /// The fields size, V and opc of the instruction, and the register's number in it.
    fn fields(self, load: bool, t: u8) -> u32 {
        let l = u32::from(load);
        let (size, float, opc) = match self {
            Mem::B => (0, 0, l),
            Mem::H => (1, 0, l),
            Mem::W => (2, 0, l),
            Mem::X => (3, 0, l),
            Mem::Sb => (0, 0, 2),
            Mem::Sh => (1, 0, 2),
            Mem::Sw => (2, 0, 2),
            Mem::S => (2, 1, l),
            Mem::D => (3, 1, l),
            Mem::Q => (0, 1, 2 | l),
        };
        assert!(load || !matches!(self, Mem::Sb | Mem::Sh | Mem::Sw), "a store has no sign to extend");
        size << 30 | float << 26 | opc << 22 | if float == 1 { v(t) } else { x(t) }
    }
}

/// Whether an instruction can add `k` to its address.
pub(crate) fn offset(m: Mem, k: i64) -> bool {
    let s = m.scale();
    (0..4096 << s).contains(&k) && k & ((1 << s) - 1) == 0 || (-256..256).contains(&k)
}

/// A load or store at `n + k`; `n` may be `SP`.
pub(crate) fn access(load: bool, m: Mem, t: u8, n: u8, k: i64) -> u32 {
    let s = m.scale();
    let f = m.fields(load, t) | x(n) << 5;
    if (0..4096 << s).contains(&k) && k & ((1 << s) - 1) == 0 {
        0x3900_0000 | f | ((k >> s) as u32) << 10
    } else {
        assert!((-256..256).contains(&k), "an offset that does not fit");
        0x3800_0000 | f | (k as u32 & 0x1FF) << 12
    }
}

pub(crate) fn load(m: Mem, t: u8, n: u8, k: i64) -> u32 {
    access(true, m, t, n, k)
}

pub(crate) fn store(m: Mem, t: u8, n: u8, k: i64) -> u32 {
    access(false, m, t, n, k)
}

/// A load or store at `n + i`, or with `scaled` at `n + i * size`.
pub(crate) fn access_at(load: bool, m: Mem, t: u8, n: u8, i: u8, scaled: bool) -> u32 {
    0x3820_6800 | m.fields(load, t) | x(i) << 16 | u32::from(scaled) << 12 | x(n) << 5
}

/// Whether two words can be moved at once at an address with `k` added.
pub(crate) fn pair_offset(k: i64) -> bool {
    (-512..=504).contains(&k) && k & 7 == 0
}

/// How the address of a pair changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Step {
    None,
    /// `k` is added to the register first.
    Before,
    /// The access is at the register, to which `k` is added then.
    After,
}

/// `ldp t, u, [n, #k]` or `stp`: two words, both in general registers or both floats.
pub(crate) fn pair(load: bool, t: u8, u: u8, n: u8, k: i64, step: Step) -> u32 {
    assert!(pair_offset(k), "an offset that does not fit");
    let step = match step {
        Step::After => 1,
        Step::None => 2,
        Step::Before => 3,
    };
    let regs = if is_float(t) { 0x6C00_0000 | v(t) | v(u) << 10 } else { 0xA800_0000 | x(t) | x(u) << 10 };
    regs | step << 23 | u32::from(load) << 22 | ((k >> 3) as u32 & 0x7F) << 15 | x(n) << 5
}

// ---------------------------------------------------------------------------------------
// Memory that several threads use

/// What an access to a word that others access at the same time puts in order: nothing, itself
/// before what follows (a load that acquires), what came before it before itself (a store that releases),
/// or both.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Order {
    None,
    Acquire,
    Release,
    Both,
}

/// The size of these instructions, 64 or 32 bits, and two of their registers.
fn shared(wide: bool, t: u8, n: u8) -> u32 {
    0x8000_0000 | u32::from(wide) << 30 | x(n) << 5 | x(t)
}

/// `ldar t, [n]`
pub(crate) fn load_acquire(wide: bool, t: u8, n: u8) -> u32 {
    0x08DF_FC00 | shared(wide, t, n)
}

/// `stlr t, [n]`
pub(crate) fn store_release(wide: bool, t: u8, n: u8) -> u32 {
    0x089F_FC00 | shared(wide, t, n)
}

/// `ldxr t, [n]`, or `ldaxr`.
pub(crate) fn load_exclusive(wide: bool, order: Order, t: u8, n: u8) -> u32 {
    0x085F_7C00 | shared(wide, t, n) | u32::from(matches!(order, Order::Acquire | Order::Both)) << 15
}

/// `stxr s, t, [n]`, or `stlxr`: `s` is 0 if the word was stored.
pub(crate) fn store_exclusive(wide: bool, order: Order, s: u8, t: u8, n: u8) -> u32 {
    0x0800_7C00 | shared(wide, t, n) | u32::from(matches!(order, Order::Release | Order::Both)) << 15 | x(s) << 16
}

/// What this order adds to one of the instructions below.
fn single(order: Order, acquires: u32, releases: u32) -> u32 {
    match order {
        Order::None => 0,
        Order::Acquire => acquires,
        Order::Release => releases,
        Order::Both => acquires | releases,
    }
}

/// `swp by, old, [n]`, or with `add` `ldadd`: `old` = the word, which becomes `by`, or to which `by` is added. (ARMv8.1, as
/// `compare_swap`)
pub(crate) fn fetch(add: bool, wide: bool, order: Order, by: u8, old: u8, n: u8) -> u32 {
    // With no register for the old word there is no acquiring.
    assert!(old != ZR);
    0x3820_0000 | shared(wide, old, n) | if add { 0 } else { 0x8000 } | single(order, 1 << 23, 1 << 22) | x(by) << 16
}

/// `cas old, new, [n]`: the word becomes `new` if it was `old`, which becomes what the word was.
pub(crate) fn compare_swap(wide: bool, order: Order, old: u8, new: u8, n: u8) -> u32 {
    0x08A0_7C00 | shared(wide, new, n) | single(order, 1 << 22, 1 << 15) | x(old) << 16
}

/// `cbnz s`, `words` instructions back.
pub(crate) fn again(s: u8, words: i64) -> u32 {
    cbz(true, s, -words)
}

/// `isb`: a moment without doing anything, for a loop that waits.
pub(crate) const PAUSE: u32 = 0xD503_3FDF;

// ---------------------------------------------------------------------------------------
// Floats

/// An operation of two floats, by its number in the instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum F2 {
    Mul = 0,
    Div = 1,
    Add = 2,
    Sub = 3,
    /// A NaN if one is; -0 is less than 0.
    Max = 4,
    Min = 5,
}

pub(crate) fn float2(op: F2, d: u8, n: u8, m: u8) -> u32 {
    0x1E60_0800 | (op as u32) << 12 | v(m) << 16 | v(n) << 5 | v(d)
}

/// An operation of one float, by its number in the instruction. (0 would be a move, for which there is `neon::mov`.)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum F1 {
    Abs = 1,
    Neg = 2,
    Sqrt = 3,
    /// To 32 bits.
    Narrow = 4,
    /// To a whole number: the nearest, the even one of two; up; down; toward zero.
    Nearest = 8,
    Up = 9,
    Down = 10,
    Zero = 11,
}

pub(crate) fn float1(op: F1, d: u8, n: u8) -> u32 {
    0x1E60_4000 | (op as u32) << 15 | v(n) << 5 | v(d)
}

/// The same between numbers of 32 bits: an operation of two, of one but `Narrow`, a comparison or a choice.
pub(crate) fn short(word: u32) -> u32 {
    word & !(1 << 22)
}

/// `fcvt d, s`: from 32 bits.
pub(crate) fn widen(d: u8, n: u8) -> u32 {
    0x1E22_C000 | v(n) << 5 | v(d)
}

/// `scvtf d, x`
pub(crate) fn from_int(d: u8, n: u8) -> u32 {
    0x9E62_0000 | x(n) << 5 | v(d)
}

/// `fcvtzs x, d`: cut off, the nearest number there is, 0 for a NaN.
pub(crate) fn to_int(d: u8, n: u8) -> u32 {
    0x9E78_0000 | v(n) << 5 | x(d)
}

/// `fmov d, x`: the bits.
pub(crate) fn from_bits(d: u8, n: u8) -> u32 {
    0x9E67_0000 | x(n) << 5 | v(d)
}

/// `fmov x, d`
pub(crate) fn to_bits(d: u8, n: u8) -> u32 {
    0x9E66_0000 | v(n) << 5 | x(d)
}

/// The eight bits that stand for a float in `fmov d, #k`: a sign, an exponent from -3 to 4
/// and four bits of the fraction.
pub(crate) fn fmov_imm(bits: u64) -> Option<u8> {
    // The upper bit of the exponent is the opposite of the eight after it.
    let low = match bits >> 54 & 0x1FF {
        0x100 => 0,
        0x0FF => 0x40,
        _ => return None,
    };
    (bits << 16 == 0).then_some(((bits >> 63) as u8 * 0x80) | low | ((bits >> 48) as u8 & 0x3F))
}

/// `fmov d, #k` for the bits [`fmov_imm`] gives.
pub(crate) fn fmov(d: u8, k: u8) -> u32 {
    0x1E60_1000 | u32::from(k) << 13 | v(d)
}

/// `movi d, #0`
pub(crate) fn fzero(d: u8) -> u32 {
    0x2F00_E400 | v(d)
}

/// `fcmp n, m`: a NaN is unordered (C and V).
pub(crate) fn fcmp(n: u8, m: u8) -> u32 {
    0x1E60_2000 | v(m) << 16 | v(n) << 5
}

/// `fcmp n, #0.0`
pub(crate) fn fcmp_zero(n: u8) -> u32 {
    0x1E60_2008 | v(n) << 5
}

/// `n` if `cc` holds, else `m`.
pub(crate) fn fselect(d: u8, n: u8, m: u8, cc: Cc) -> u32 {
    0x1E60_0C00 | v(m) << 16 | (cc as u32) << 12 | v(n) << 5 | v(d)
}

// ---------------------------------------------------------------------------------------
// Jumps and the system

/// `br n`
pub(crate) fn br(n: u8) -> u32 {
    0xD61F_0000 | x(n) << 5
}

/// `blr n`
pub(crate) fn blr(n: u8) -> u32 {
    0xD63F_0000 | x(n) << 5
}

/// `ret`
pub(crate) const RET: u32 = 0xD65F_0000 | (LR as u32) << 5;
pub(crate) const NOP: u32 = 0xD503_201F;
/// Never an instruction: the program is ended by `SIGILL`.
pub(crate) const UDF: u32 = 0;
/// `brk #0xF003`, with which a program for Windows ends at once. `x0` says why.
pub(crate) const FAST_FAIL: u32 = 0xD43E_0060;

/// `svc #0`
pub(crate) const SVC: u32 = 0xD400_0001;

/// The field of `bits` bits for a distance in words, if it fits.
fn distance(words: i64, bits: u32) -> Option<u32> {
    (-(1i64 << (bits - 1))..1 << (bits - 1)).contains(&words).then_some((words as u32) & (u32::MAX >> (32 - bits)))
}

fn b(link: bool, words: i64) -> u32 {
    0x1400_0000 | u32::from(link) << 31 | distance(words, 26).expect("a jump in reach")
}

fn b_cond(cc: Cc, words: i64) -> u32 {
    0x5400_0000 | distance(words, 19).expect("a jump in reach") << 5 | cc as u32
}

/// `cbz r`, or with `nz` `cbnz r`.
fn cbz(nz: bool, r: u8, words: i64) -> u32 {
    0xB400_0000 | u32::from(nz) << 24 | distance(words, 19).expect("a jump in reach") << 5 | x(r)
}

/// `tbz r, #bit`, or with `nz` `tbnz`.
fn tbz(nz: bool, r: u8, bit: u8, words: i64) -> u32 {
    assert!(bit < 64);
    let bit = u32::from(bit);
    0x3600_0000 | (bit >> 5) << 31 | u32::from(nz) << 24 | (bit & 31) << 19 | distance(words, 14).expect("a jump in reach") << 5 | x(r)
}

/// `adr d` with a distance in bytes.
fn adr(d: u8, bytes: i64) -> u32 {
    assert!((-(1 << 20)..1 << 20).contains(&bytes));
    let k = bytes as u32;
    0x1000_0000 | (k & 3) << 29 | (k >> 2 & 0x7_FFFF) << 5 | x(d)
}

/// `adrp d` with a distance in pages of 4096 bytes.
fn adrp(d: u8, pages: i64) -> u32 {
    assert!((-(1 << 20)..1 << 20).contains(&pages), "within 4 GiB");
    let k = pages as u32;
    0x9000_0000 | (k & 3) << 29 | (k >> 2 & 0x7_FFFF) << 5 | x(d)
}

/// `ldr d, <label>`, of 64 bits or of 16 bytes, with a distance in words.
fn ldr_near(m: Mem, d: u8, words: i64) -> u32 {
    let k = distance(words, 19).expect("a constant in reach") << 5;
    match m {
        Mem::X => 0x5800_0000 | k | x(d),
        Mem::D => 0x5C00_0000 | k | v(d),
        Mem::Q => 0x9C00_0000 | k | v(d),
        _ => unreachable!("not in the pool"),
    }
}

// ---------------------------------------------------------------------------------------
// The assembler

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Label(u32);

impl Label {
    /// The label made `k` after this one by [`Asm::labels`].
    pub(crate) fn after(self, k: usize) -> Label {
        Label(self.0 + k as u32)
    }

    /// Its number among the labels of an [`Asm`].
    pub(crate) fn number(self) -> usize {
        self.0 as usize
    }
}

/// Something in the code that depends on where the rest is.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Item {
    Jump(Label),
    Call(Label),
    If(Cc, Label),
    /// Jumps if the register is 0, or with the flag if it is not.
    Zero(bool, u8, Label),
    /// The same for one bit.
    Bit(bool, u8, u8, Label),
    Address(u8, Label),
    /// The address of the byte of the data segment.
    Data(u8, u64),
    /// A constant of 64 bits or of 16 bytes at the label.
    Load(Mem, u8, Label),
    /// `nop` until the address is a multiple of so many words.
    Align(u32),
    /// The distance in bytes from the second label to the first, as a number of 32 bits.
    Distance(Label, Label),
}

/// How far the short forms reach, in bytes: to both sides, at the far side not quite.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Reach {
    pub(crate) jump: i64,
    pub(crate) branch: i64,
    pub(crate) bit: i64,
    pub(crate) address: i64,
}

impl Reach {
    /// What the instructions can do.
    pub(crate) const FULL: Reach = Reach { jump: 1 << 27, branch: 1 << 20, bit: 1 << 15, address: 1 << 20 };
    /// Far less, but not nothing, so that a program has short forms and long ones. For tests.
    pub(crate) const NEAR: Reach = Reach { jump: 256, branch: 64, bit: 32, address: 128 };
}

const UNBOUND: u32 = u32::MAX;

pub(crate) struct Asm {
    /// The code without the items.
    words: Vec<u32>,
    /// Each with the number of words before it, in order.
    items: Vec<(u32, Item)>,
    /// Where each label is: the number of words and of items before it.
    labels: Vec<(u32, u32)>,
    /// The constants of [`Asm::constant`], with their labels.
    pool: Vec<(u64, Label)>,
    pooled: std::collections::BTreeMap<u64, Label>,
    /// The same of [`Asm::constants`].
    pairs: Vec<([u64; 2], Label)>,
    paired: std::collections::BTreeMap<[u64; 2], Label>,
    reach: Reach,
    /// What looks at the code once everything has its address.
    pub(crate) watch: Option<Watch>,
    /// Which words are no code: the first, and how many.
    data: Vec<(u32, u32)>,
    /// What comes last, in pages of its own.
    last: Option<Last>,
    /// The code runs on stacks that others made, with a small guard page behind the end.
    pub(crate) on_any_stack: bool,
    /// This is the code of an instruction of the graph, for mistakes on purpose.
    #[cfg(debug_assertions)]
    pub(crate) within: bool,
}

/// The constants of a program ([`Asm::pages`]).
struct Last {
    label: Label,
    page: u64,
    bytes: Vec<u8>,
    /// Where they start, in words of the code, once that is known.
    start: u64,
}

/// What [`Asm::parts`] gives: a label by its number, an instruction, four bytes that are none, or an item.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Part {
    Bind(usize),
    Word(u32),
    Data(u32),
    Item(Item),
}

/// What [`Asm::finish_with`] gives.
pub(crate) struct Finished {
    pub(crate) code: Vec<u8>,
    /// Where each label is in it.
    pub(crate) labels: Vec<u64>,
    /// Each `adrp` with an `add` behind it that gives an address in the data segment, and which.
    pub(crate) refs: Vec<(u64, u64)>,
}

/// Gets the address of each label that has one, that of the code, and the code.
pub(crate) type Watch = Box<dyn FnOnce(&dyn Fn(Label) -> Option<u64>, u64, &[u8]) -> Result<(), BackendError>>;

impl Asm {
    pub(crate) fn new(reach: Reach) -> Asm {
        Asm {
            words: Vec::new(),
            items: Vec::new(),
            labels: Vec::new(),
            pool: Vec::new(),
            pooled: Default::default(),
            pairs: Vec::new(),
            paired: Default::default(),
            reach,
            watch: None,
            on_any_stack: false,
            #[cfg(debug_assertions)]
            within: false,
            data: Vec::new(),
            last: None,
        }
    }

    /// These `bytes` at `label`, behind all code and at a multiple of `page`. Nothing else is in their last page if they are `alone`.
    pub(crate) fn pages(&mut self, label: Label, page: u64, bytes: &[u8], alone: bool) {
        let mut bytes = bytes.to_vec();
        bytes.resize(bytes.len().next_multiple_of(if alone { page as usize } else { 4 }), 0);
        self.last = Some(Last { label, page, bytes, start: 0 });
    }

    /// Whether [`Asm::pages`] was asked for, and then for which pages.
    pub(crate) fn page(&self) -> Option<u64> {
        self.last.as_ref().map(|l| l.page)
    }

    pub(crate) fn label(&mut self) -> Label {
        self.labels(1)
    }

    /// `n` labels in a row ([`Label::after`]); the first.
    pub(crate) fn labels(&mut self, n: usize) -> Label {
        let first = self.labels.len() as u32;
        self.labels.resize(self.labels.len() + n, (UNBOUND, 0));
        Label(first)
    }

    pub(crate) fn bind(&mut self, l: Label) {
        debug_assert_eq!(self.labels[l.0 as usize].0, UNBOUND, "a label is in one place");
        self.labels[l.0 as usize] = (self.words.len() as u32, self.items.len() as u32);
    }

    /// About how many bytes there are so far.
    pub(crate) fn len(&self) -> u64 {
        4 * (self.words.len() + self.items.len()) as u64
    }

    pub(crate) fn put(&mut self, word: u32) {
        self.words.push(word);
    }

    pub(crate) fn puts(&mut self, words: impl IntoIterator<Item = u32>) {
        self.words.extend(words);
    }

    /// How many instructions there are that need no address.
    #[cfg(debug_assertions)]
    pub(crate) fn words(&self) -> usize {
        self.words.len()
    }

    /// The last one of them is `nop`, for a mistake on purpose.
    #[cfg(debug_assertions)]
    pub(crate) fn forget_last(&mut self) {
        self.words.last_mut().into_iter().for_each(|w| *w = 0xD503_201F);
    }

    /// The faults of the code from word `first` on, which is that of one instruction of the graph: one word is missing, or the last
    /// one is there twice.
    #[cfg(debug_assertions)]
    pub(crate) fn wrong_steps(&mut self, first: usize) {
        use crate::faults::{here, Fault};
        if self.words.len() > first + 1 {
            for k in first..self.words.len() {
                if here(Fault::Missing) {
                    self.words[k] = 0xD503_201F;
                }
            }
        }
        let behind = self.items.last().is_none_or(|(at, _)| (*at as usize) < self.words.len());
        if self.words.len() > first && behind && here(Fault::Twice) {
            self.words.extend_from_within(self.words.len() - 1..);
        }
    }

    /// Whether an instruction that jumps is to be missing.
    fn no_jump(&self) -> bool {
        #[cfg(debug_assertions)]
        let missing = self.within && crate::faults::here(crate::faults::Fault::Jump);
        #[cfg(not(debug_assertions))]
        let missing = false;
        missing
    }

    /// Bytes that are no code, with zeros up to a multiple of four.
    pub(crate) fn bytes(&mut self, bytes: &[u8]) {
        self.data.push((self.words.len() as u32, bytes.len().div_ceil(4) as u32));
        self.puts(bytes.chunks(4).map(|c| {
            let mut word = [0; 4];
            word[..c.len()].copy_from_slice(c);
            u32::from_le_bytes(word)
        }));
    }

    fn item(&mut self, i: Item) {
        self.items.push((self.words.len() as u32, i));
    }

    pub(crate) fn jump(&mut self, to: Label) {
        self.item(Item::Jump(to));
    }

    pub(crate) fn call(&mut self, to: Label) {
        self.item(Item::Call(to));
    }

    pub(crate) fn jump_if(&mut self, cc: Cc, to: Label) {
        if self.no_jump() {
            return;
        }
        self.item(Item::If(cc, to));
    }

    pub(crate) fn jump_zero(&mut self, r: u8, to: Label) {
        if self.no_jump() {
            return;
        }
        self.item(Item::Zero(false, r, to));
    }

    pub(crate) fn jump_not_zero(&mut self, r: u8, to: Label) {
        if self.no_jump() {
            return;
        }
        self.item(Item::Zero(true, r, to));
    }

    /// Jumps if the bit of `r` is `set`.
    pub(crate) fn jump_bit(&mut self, set: bool, r: u8, bit: u8, to: Label) {
        if self.no_jump() {
            return;
        }
        self.item(Item::Bit(set, r, bit, to));
    }

    /// `d` = the address of the label.
    pub(crate) fn address(&mut self, d: u8, of: Label) {
        self.item(Item::Address(d, of));
    }

    /// `d` = the address of byte `at` of the data segment.
    pub(crate) fn data(&mut self, d: u8, at: u64) {
        self.item(Item::Data(d, at));
    }

    /// `d` = the 64 bits, which are kept behind the code.
    pub(crate) fn constant(&mut self, d: u8, bits: u64) {
        let at = match self.pooled.get(&bits) {
            Some(at) => *at,
            None => {
                let at = self.label();
                self.pooled.insert(bits, at);
                self.pool.push((bits, at));
                at
            }
        };
        self.item(Item::Load(if is_float(d) { Mem::D } else { Mem::X }, d, at));
    }

    /// The register `d`, all 16 bytes, = the two numbers, the first one in the lower half. They are kept behind
    /// the code, too.
    pub(crate) fn constants(&mut self, d: u8, both: [u64; 2]) {
        let at = match self.paired.get(&both) {
            Some(at) => *at,
            None => {
                let at = self.label();
                self.paired.insert(both, at);
                self.pairs.push((both, at));
                at
            }
        };
        self.item(Item::Load(Mem::Q, d, at));
    }

    /// `nop` until the address is a multiple of `bytes`, a power of two.
    pub(crate) fn align(&mut self, bytes: u32) {
        self.item(Item::Align(bytes / 4));
    }

    /// The distance from one label to another, for a table of jumps.
    pub(crate) fn distance(&mut self, to: Label, from: Label) {
        self.item(Item::Distance(to, from));
    }

    /// `d` = the constant.
    pub(crate) fn mov_imm(&mut self, d: u8, k: i64) {
        self.puts(constant(d, k as u64));
    }

    /// `d = n + k`; both may be `SP`. A `k` that is no immediate is added in two steps, or
    /// passes through `x16`, which must not be `n`.
    pub(crate) fn add_imm(&mut self, d: u8, n: u8, k: i64) {
        let (sub, size) = (k < 0, k.unsigned_abs());
        if k == 0 && d == n {
            return;
        }
        if add_imm(size).is_some() {
            return self.put(addsub_imm(sub, false, d, n, size));
        }
        if size < 1 << 24 {
            self.put(addsub_imm(sub, false, d, n, size & !0xFFF));
            return self.put(addsub_imm(sub, false, d, d, size & 0xFFF));
        }
        debug_assert_ne!(n, X16);
        self.mov_imm(X16, k);
        self.put(addsub_sp(false, d, n, X16));
    }

    /// Everything so far in order, for a translation into other code (`x86mac/arm.rs`).
    pub(crate) fn parts(&self) -> Vec<Part> {
        let bound = self.labels.iter().enumerate().filter(|(_, at)| at.0 != UNBOUND);
        // At one place the labels in front of an item come before it, and those behind it after it.
        let mut parts: Vec<((u32, u32, u8), Part)> = bound.map(|(l, (w, i))| ((*w, *i, 0), Part::Bind(l))).collect();
        parts.extend((0..).zip(&self.items).map(|(k, (w, i))| ((*w, k, 1), Part::Item(*i))));
        let mut items = 0;
        let mut data = self.data.iter().peekable();
        for (at, word) in (0..).zip(&self.words) {
            while self.items.get(items as usize).is_some_and(|i| i.0 <= at) {
                items += 1;
            }
            while data.next_if(|(first, n)| first + n <= at).is_some() {}
            let raw = data.peek().is_some_and(|(first, _)| *first <= at);
            parts.push(((at, items, 2), if raw { Part::Data(*word) } else { Part::Word(*word) }));
        }
        parts.sort_by_key(|p| p.0);
        parts.into_iter().map(|p| p.1).collect()
    }

    /// How many labels there are.
    pub(crate) fn label_count(&self) -> usize {
        self.labels.len()
    }

    /// Where the constants go, for a distance that is checked.
    fn put_pool(&mut self) {
        if !self.pairs.is_empty() {
            self.align(16);
        }
        for (both, at) in std::mem::take(&mut self.pairs) {
            self.bind(at);
            self.puts(both.iter().flat_map(|bits| [*bits as u32, (bits >> 32) as u32]));
        }
        if !self.pool.is_empty() {
            self.align(8);
        }
        for (bits, at) in std::mem::take(&mut self.pool) {
            self.bind(at);
            self.puts([bits as u32, (bits >> 32) as u32]);
        }
    }

    /// The code, to be loaded at the address `origin`, with the constants behind it. `data`
    /// gives the address of the data segment, from the size of the code. `Err`: more than
    /// `most` bytes.
    #[cfg(test)]
    pub(crate) fn finish(self, origin: u64, most: u64, data: impl FnOnce(u64) -> u64) -> Result<Vec<u8>, BackendError> {
        self.finish_with(origin, most, data, &[]).map(|f| f.code)
    }

    /// The same, with the places of these labels, and of all that refers to the data segment.
    pub(crate) fn finish_with(
        mut self,
        origin: u64,
        most: u64,
        data: impl FnOnce(u64) -> u64,
        labels: &[Label],
    ) -> Result<Finished, BackendError> {
        self.leaves_the_system_alone(self.words.len())?;
        self.put_pool();
        let too_large = || BackendError::limit("the program exceeds the code size limit");
        if self.len() > most {
            return Err(too_large());
        }
        let n = self.items.len();
        let mut size: Vec<u8> = self.items.iter().map(|(_, i)| if matches!(i, Item::Data(..)) { 2 } else { 1 }).collect();
        // Where each item starts, in words; the last one is the end.
        let mut start = vec![0u64; n + 1];
        loop {
            let mut grown = 0;
            for (k, (at, i)) in self.items.iter().enumerate() {
                let here = u64::from(*at) + grown;
                start[k] = here;
                if let Item::Align(words) = i {
                    // Counted from the address, in a segment that starts at a page.
                    size[k] = (here.wrapping_neg() % u64::from(*words)) as u8;
                }
                grown += u64::from(size[k]);
            }
            start[n] = self.words.len() as u64 + grown;
            if let Some(last) = &mut self.last {
                last.start = ((origin + 4 * start[n]).next_multiple_of(last.page) - origin) / 4;
            }
            // Sizes only grow (those of paddings follow), so this ends.
            let mut stable = true;
            for (k, (_, i)) in self.items.iter().enumerate() {
                let needed = self.needed(i, k, size[k], &start);
                if needed > size[k] {
                    size[k] = needed;
                    stable = false;
                }
            }
            if stable {
                break;
            }
        }
        let bytes = self.last.as_ref().map_or(4 * start[n], |l| 4 * l.start + l.bytes.len() as u64);
        if bytes > most {
            return Err(too_large());
        }
        let data = data(bytes);
        let refers = |(k, (_, i)): (usize, &(u32, Item))| if let Item::Data(_, at) = i { Some((4 * start[k], *at)) } else { None };
        let refs = self.items.iter().enumerate().filter_map(refers).collect();
        let labels = labels.iter().map(|l| 4 * self.at(*l, &start)).collect();
        let mut out: Vec<u8> = Vec::with_capacity(bytes as usize);
        let mut from = 0;
        for (k, (at, i)) in self.items.iter().enumerate() {
            out.extend(self.words[from..*at as usize].iter().flat_map(|w| w.to_le_bytes()));
            from = *at as usize;
            debug_assert_eq!(out.len() as u64, 4 * start[k]);
            self.expand(i, size[k], start[k], &start, origin, data, &mut |w| out.extend(w.to_le_bytes()));
            debug_assert_eq!(out.len() as u64, 4 * (start[k] + u64::from(size[k])));
        }
        out.extend(self.words[from..].iter().flat_map(|w| w.to_le_bytes()));
        if let Some(last) = &self.last {
            out.resize(4 * last.start as usize, 0);
            out.extend(&last.bytes);
        }
        if let Some(watch) = self.watch.take() {
            let bound = |l: Label| self.labels[l.0 as usize].0 != UNBOUND;
            watch(&|l| bound(l).then(|| origin + 4 * self.at(l, &start)), origin, &out)?;
        }
        Ok(Finished { code: out, labels, refs })
    }

    /// Where a label is, in words.
    fn at(&self, l: Label, start: &[u64]) -> u64 {
        if let Some(last) = self.last.as_ref().filter(|last| last.label.0 == l.0) {
            return last.start;
        }
        let (words, items) = self.labels[l.0 as usize];
        assert_ne!(words, UNBOUND, "a label that is referred to has a place");
        // The item before which it stands starts where the words between them end.
        let items = items as usize;
        let next = self.items.get(items).map_or(self.words.len() as u64, |i| i.0.into());
        start[items] - (next - u64::from(words))
    }

    /// How many words item `k` needs, if it has `now`.
    fn needed(&self, i: &Item, k: usize, now: u8, start: &[u64]) -> u8 {
        let far = |to: Label, from: u64| 4 * (self.at(to, start) as i64 - from as i64);
        let here = start[k];
        let within = |d: i64, reach: i64| (-reach..reach).contains(&d);
        let r = self.reach;
        match *i {
            Item::Jump(to) | Item::Call(to) => {
                if now == 1 && within(far(to, here), r.jump) {
                    1
                } else {
                    3
                }
            }
            Item::If(_, to) | Item::Zero(_, _, to) | Item::Bit(_, _, _, to) => {
                let near = if matches!(i, Item::Bit(..)) { r.bit } else { r.branch };
                if now == 1 && within(far(to, here), near) {
                    1
                } else if now <= 2 && within(far(to, here + 1), r.jump) {
                    2
                } else {
                    4
                }
            }
            Item::Address(_, to) | Item::Load(_, _, to) => {
                if now == 1 && within(far(to, here), r.address) {
                    1
                } else {
                    2
                }
            }
            Item::Data(..) | Item::Distance(..) | Item::Align(_) => now,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn expand(&self, i: &Item, size: u8, here: u64, start: &[u64], origin: u64, data: u64, put: &mut impl FnMut(u32)) {
        let words = |to: Label, from: u64| self.at(to, start) as i64 - from as i64;
        // `adrp d` at the word `from`, and what is left to add.
        let page = |d: u8, to: u64, from: u64| (adrp(d, (to >> 12) as i64 - ((origin + 4 * from) >> 12) as i64), to & 0xFFF);
        let address = |to: Label| origin + 4 * self.at(to, start);
        let far_jump = |to: Label, from: u64, link: bool, put: &mut dyn FnMut(u32)| {
            let (first, low) = page(X16, address(to), from);
            put(first);
            put(addsub_imm(false, false, X16, X16, low));
            put(if link { blr(X16) } else { br(X16) });
        };
        match (*i, size) {
            (Item::Jump(to), 1) => put(b(false, words(to, here))),
            (Item::Call(to), 1) => put(b(true, words(to, here))),
            (Item::Jump(to), _) => far_jump(to, here, false, put),
            (Item::Call(to), _) => far_jump(to, here, true, put),
            (Item::If(cc, to), 1) => put(b_cond(cc, words(to, here))),
            (Item::Zero(nz, r, to), 1) => put(cbz(nz, r, words(to, here))),
            (Item::Bit(set, r, bit, to), 1) => put(tbz(set, r, bit, words(to, here))),
            (Item::If(_, to) | Item::Zero(_, _, to) | Item::Bit(_, _, _, to), _) => {
                let over = i64::from(size);
                put(match *i {
                    Item::If(cc, _) => b_cond(cc.negate(), over),
                    Item::Zero(nz, r, _) => cbz(!nz, r, over),
                    Item::Bit(set, r, bit, _) => tbz(!set, r, bit, over),
                    _ => unreachable!("one of these three"),
                });
                if size == 2 {
                    put(b(false, words(to, here + 1)));
                } else {
                    far_jump(to, here + 1, false, put);
                }
            }
            (Item::Address(d, to), 1) => put(adr(d, 4 * words(to, here))),
            (Item::Address(d, to), _) => {
                let (first, low) = page(d, address(to), here);
                put(first);
                put(addsub_imm(false, false, d, d, low));
            }
            (Item::Data(d, at), _) => {
                let (first, low) = page(d, data + at, here);
                put(first);
                put(addsub_imm(false, false, d, d, low));
            }
            (Item::Load(m, d, to), 1) => put(ldr_near(m, d, words(to, here))),
            (Item::Load(m, d, to), _) => {
                let (first, low) = page(X16, address(to), here);
                put(first);
                put(load(m, d, X16, low as i64));
            }
            (Item::Align(_), n) => (0..n).for_each(|_| put(NOP)),
            (Item::Distance(to, from), _) => {
                let bytes = 4 * (self.at(to, start) as i64 - self.at(from, start) as i64);
                put(i32::try_from(bytes).expect("a program below 2 GiB") as u32);
            }
        }
    }
}

#[cfg(test)]
#[path = "a64/tests.rs"]
mod tests;
