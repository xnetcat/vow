//! Instructions on whole vector registers, for `vector/arm.rs`: 16 bytes, in lanes of 1 to 8.
//!
//! The registers have the numbers of those for floats, [`V0`](super::V0) and up. Which bits of
//! an instruction are its number and which its operands is the same within a group ("three
//! registers", "two registers", ..), so each group has one function and a table.

use super::{v, x, SP};

/// The width of a lane, as the logarithm of its bytes: 0 to 3.
type Lane = u8;

/// All 16 bytes and not 8, or the upper half of the operands.
const Q: u32 = 1 << 30;
const U: u32 = 1 << 29;

fn size(l: Lane) -> u32 {
    assert!(l < 4);
    u32::from(l) << 22
}

/// An operation of two registers, lane by lane, on integers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum V3 {
    Add,
    Sub,
    /// Not for lanes of 8 bytes.
    Mul,
    /// All ones where it holds.
    Eq,
    /// With signs, and without.
    Greater,
    GreaterU,
    /// Not for lanes of 8 bytes.
    MaxS,
    MaxU,
    MinS,
    MinU,
    /// The nearest number that fits, with signs and without.
    AddSatS,
    AddSatU,
    SubSatS,
    SubSatU,
    /// To the left by the number in the lowest byte of the lane of `m`, or if it is negative to the right, which
    /// repeats the sign or not.
    ShiftS,
    ShiftU,
    /// The sums of each two neighbours: of `n`, then of `m`.
    Pairs,
    /// The product added to what is in `d`, or taken from it. Not for lanes of 8 bytes.
    MulAdd,
    MulSub,
    /// Not less, with signs and without.
    NotLess,
    NotLessU,
}

/// `d.T = n.T op m.T`
pub(crate) fn three(op: V3, l: Lane, d: u8, n: u8, m: u8) -> u32 {
    let (u, code) = match op {
        V3::Add => (0, 0b10000),
        V3::Sub => (U, 0b10000),
        V3::Mul => (0, 0b10011),
        V3::Eq => (U, 0b10001),
        V3::Greater => (0, 0b00110),
        V3::GreaterU => (U, 0b00110),
        V3::MaxS => (0, 0b01100),
        V3::MaxU => (U, 0b01100),
        V3::MinS => (0, 0b01101),
        V3::MinU => (U, 0b01101),
        V3::AddSatS => (0, 0b00001),
        V3::AddSatU => (U, 0b00001),
        V3::SubSatS => (0, 0b00101),
        V3::SubSatU => (U, 0b00101),
        V3::ShiftS => (0, 0b01000),
        V3::ShiftU => (U, 0b01000),
        V3::Pairs => (0, 0b10111),
        V3::MulAdd => (0, 0b10010),
        V3::MulSub => (U, 0b10010),
        V3::NotLess => (0, 0b00111),
        V3::NotLessU => (U, 0b00111),
    };
    assert!(l < 3 || !matches!(op, V3::Mul | V3::MulAdd | V3::MulSub | V3::MaxS | V3::MaxU | V3::MinS | V3::MinU), "no such lanes");
    0x0E20_0400 | Q | u | size(l) | code << 11 | v(m) << 16 | v(n) << 5 | v(d)
}

/// An operation on all bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Bits {
    And,
    /// `n & !m`
    Bic,
    Or,
    Xor,
    /// `d` says bit by bit: `n` where it is 1, else `m`.
    Bsl,
    /// `d` gets the bits of `n` where `m` is 1.
    Bit,
    /// `d` gets the bits of `n` where `m` is 0.
    Bif,
}

pub(crate) fn bits(op: Bits, d: u8, n: u8, m: u8) -> u32 {
    let (u, l) = match op {
        Bits::And => (0, 0),
        Bits::Bic => (0, 1),
        Bits::Or => (0, 2),
        Bits::Xor => (U, 0),
        Bits::Bsl => (U, 1),
        Bits::Bit => (U, 2),
        Bits::Bif => (U, 3),
    };
    0x0E20_1C00 | Q | u | size(l) | v(m) << 16 | v(n) << 5 | v(d)
}

/// `d = n`
pub(crate) fn mov(d: u8, n: u8) -> u32 {
    bits(Bits::Or, d, n, n)
}

/// An operation of two registers of floats.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum VF3 {
    Add,
    Sub,
    Mul,
    Div,
    /// As the ones for a single float: a NaN if one is, and -0 is less than 0.
    Max,
    Min,
    /// All ones where it holds; not for a NaN.
    Eq,
    Ge,
    Gt,
}

/// `d = n op m`, in two lanes of binary64 with `wide`, else in four of binary32.
pub(crate) fn float3(op: VF3, wide: bool, d: u8, n: u8, m: u8) -> u32 {
    let (u, a, code) = match op {
        VF3::Add => (0, 0, 0b11010),
        VF3::Sub => (0, 2, 0b11010),
        VF3::Mul => (U, 0, 0b11011),
        VF3::Div => (U, 0, 0b11111),
        VF3::Max => (0, 0, 0b11110),
        VF3::Min => (0, 2, 0b11110),
        VF3::Eq => (0, 0, 0b11100),
        VF3::Ge => (U, 0, 0b11100),
        VF3::Gt => (U, 2, 0b11100),
    };
    0x0E20_0400 | Q | u | size(a | u8::from(wide)) | code << 11 | v(m) << 16 | v(n) << 5 | v(d)
}

/// The products of the lanes in the lower halves, or with `high` in the upper ones, twice as wide.
pub(crate) fn mul_long(signed: bool, high: bool, from: Lane, d: u8, n: u8, m: u8) -> u32 {
    assert!(from < 3, "no such lanes");
    0x0E20_C000 | if high { Q } else { 0 } | if signed { 0 } else { U } | size(from) | v(m) << 16 | v(n) << 5 | v(d)
}

/// The same added to `d`, or with `sub` taken from it.
pub(crate) fn mul_add_long(sub: bool, signed: bool, high: bool, from: Lane, d: u8, n: u8, m: u8) -> u32 {
    assert!(from < 3, "no such lanes");
    let code = 0x0E20_8000 | u32::from(sub) << 13;
    code | if high { Q } else { 0 } | if signed { 0 } else { U } | size(from) | v(m) << 16 | v(n) << 5 | v(d)
}

/// An addition or subtraction of one half of the lanes of `m`, made twice as wide.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum VLong {
    /// `n` is the same half, made as wide.
    Add,
    Sub,
    /// `n` is as wide already.
    AddWide,
    SubWide,
}

pub(crate) fn add_long(op: VLong, signed: bool, high: bool, from: Lane, d: u8, n: u8, m: u8) -> u32 {
    assert!(from < 3, "no such lanes");
    let code = match op {
        VLong::Add => 0,
        VLong::AddWide => 1,
        VLong::Sub => 2,
        VLong::SubWide => 3,
    };
    0x0E20_0000 | if high { Q } else { 0 } | if signed { 0 } else { U } | size(from) | code << 12 | v(m) << 16 | v(n) << 5 | v(d)
}

/// An operation of one register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum V2 {
    /// The lanes of each 8 bytes in the opposite order.
    Rev64,
    /// The sums of each two lanes, twice as wide, and with `Acc` that added to what is in `d`.
    PairsS,
    PairsU,
    AccPairsS,
    AccPairsU,
}

pub(crate) fn two(op: V2, l: Lane, d: u8, n: u8) -> u32 {
    assert!(l < 3, "no such lanes");
    let (u, code) = match op {
        V2::Rev64 => (0, 0b00000),
        V2::PairsS => (0, 0b00010),
        V2::PairsU => (U, 0b00010),
        V2::AccPairsS => (0, 0b00110),
        V2::AccPairsU => (U, 0b00110),
    };
    0x0E20_0800 | Q | u | size(l) | code << 12 | v(n) << 5 | v(d)
}

/// An operation of one register of floats.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum VF2 {
    Abs,
    Neg,
    Sqrt,
    /// To a whole number: the nearest, the even one of two; down; up; toward zero.
    Nearest,
    Down,
    Up,
    Zero,
    /// From integers of the same width, with a sign.
    FromInt,
    /// To signed integers as wide, towards 0; one that does not fit becomes the nearest that does.
    ToInt,
}

pub(crate) fn float2(op: VF2, wide: bool, d: u8, n: u8) -> u32 {
    let (u, a, code) = match op {
        VF2::Abs => (0, 2, 0b01111),
        VF2::Neg => (U, 2, 0b01111),
        VF2::Sqrt => (U, 2, 0b11111),
        VF2::Nearest => (0, 0, 0b11000),
        VF2::Down => (0, 0, 0b11001),
        VF2::Up => (0, 2, 0b11000),
        VF2::Zero => (0, 2, 0b11001),
        VF2::FromInt => (0, 0, 0b11101),
        VF2::ToInt => (0, 2, 0b11011),
    };
    0x0E20_0800 | Q | u | size(a | u8::from(wide)) | code << 12 | v(n) << 5 | v(d)
}

/// `fcvtl d.2d, n.2s`, with `high` the two upper ones.
pub(crate) fn widen_float(high: bool, d: u8, n: u8) -> u32 {
    0x0E61_7800 | if high { Q } else { 0 } | v(n) << 5 | v(d)
}

/// `fcvtn d.2s, n.2d`: the rest of `d` is 0. With `high` to the two upper lanes: the others stay.
pub(crate) fn narrow_float(high: bool, d: u8, n: u8) -> u32 {
    0x0E61_6800 | if high { Q } else { 0 } | v(n) << 5 | v(d)
}

/// The number of a shift: the width of the lane in bits plus `k`.
fn shift(l: Lane, k: u32) -> u32 {
    ((8 << l) + k) << 16
}

/// `d = n << k`
pub(crate) fn shl(l: Lane, d: u8, n: u8, k: u8) -> u32 {
    assert!(l < 4 && k < 8 << l, "a shift that does not fit");
    0x0F00_5400 | Q | shift(l, k.into()) | v(n) << 5 | v(d)
}

/// `d = n >> k`, `k` not 0.
pub(crate) fn shr(signed: bool, l: Lane, d: u8, n: u8, k: u8) -> u32 {
    assert!(l < 4 && (1..=8 << l).contains(&k), "a shift that does not fit");
    0x0F00_0400 | Q | if signed { 0 } else { U } | shift(l, (8 << l) - u32::from(k)) | v(n) << 5 | v(d)
}

/// `shrn d.T, n.2T, #k`: the lower halves of the lanes of `n >> k`, in the lower half of `d`, or
/// with `high` in the upper one, and then the lower stays. `l` is the narrow lane. With `round`, `rshrn`: half of `1 << k` is
/// added first.
pub(crate) fn shr_narrow(round: bool, high: bool, l: Lane, d: u8, n: u8, k: u8) -> u32 {
    assert!(l < 3 && (1..=8 << l).contains(&k), "a shift that does not fit");
    0x0F00_8400 | u32::from(round) << 11 | if high { Q } else { 0 } | shift(l, (8 << l) - u32::from(k)) | v(n) << 5 | v(d)
}

/// `sshll` and `ushll`: the lanes of the lower half, or with `high` of the upper one, twice as wide
/// and `k` bits further up.
pub(crate) fn extend(signed: bool, high: bool, from: Lane, d: u8, n: u8, k: u8) -> u32 {
    assert!(from < 3 && k < 8 << from, "no such lanes");
    0x0F00_A400 | if high { Q } else { 0 } | if signed { 0 } else { U } | shift(from, k.into()) | v(n) << 5 | v(d)
}

/// `sqxtun` (to numbers without a sign) and `sqxtn`: the lanes of `n`, or the nearest numbers that fit half as
/// many bits, in the lower half of `d`, or with `high` in the upper one, and then the lower stays. `l` is the narrow lane.
pub(crate) fn narrow(signed: bool, high: bool, l: Lane, d: u8, n: u8) -> u32 {
    assert!(l < 3, "no such lanes");
    (if signed { 0x0E21_4800 } else { 0x2E21_2800 }) | if high { Q } else { 0 } | size(l) | v(n) << 5 | v(d)
}

/// `tbl d.16b, { n.16b }, m.16b`: byte `m[k]` of `n` in lane `k`, or 0 if it has none.
pub(crate) fn table(d: u8, n: u8, m: u8) -> u32 {
    0x0E00_0000 | Q | v(m) << 16 | v(n) << 5 | v(d)
}

/// How lanes are taken from two registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Pick {
    /// The even lanes of `n`, then those of `m`, or the odd ones.
    Even,
    Odd,
}

pub(crate) fn pick(p: Pick, l: Lane, d: u8, n: u8, m: u8) -> u32 {
    let code = match p {
        Pick::Even => 0b001,
        Pick::Odd => 0b101,
    };
    0x0E00_0800 | Q | size(l) | code << 12 | v(m) << 16 | v(n) << 5 | v(d)
}

/// `zip1 d.2s, n.2s, m.2s`: the lowest 32 bits of `n` and then those of `m`, and zeros above.
pub(crate) fn zip_low(d: u8, n: u8, m: u8) -> u32 {
    0x0E00_3800 | size(2) | v(m) << 16 | v(n) << 5 | v(d)
}

/// `ext d, n, m, #k`: 16 bytes of `n` and then `m`, from byte `k` on.
pub(crate) fn ext(d: u8, n: u8, m: u8, k: u8) -> u32 {
    assert!(k < 16);
    0x2E00_0000 | Q | u32::from(k) << 11 | v(m) << 16 | v(n) << 5 | v(d)
}

/// The field that says which lane, and how wide it is.
fn lane(l: Lane, k: u8) -> u32 {
    assert!(l < 4 && k < 16 >> l);
    u32::from((k << 1 | 1) << l) << 16
}

/// The low bits of the integer register `n` in every lane.
pub(crate) fn dup(l: Lane, d: u8, n: u8) -> u32 {
    0x0E00_0C00 | Q | lane(l, 0) | x(n) << 5 | v(d)
}

/// Lane `k` of `n` in every lane.
pub(crate) fn dup_lane(l: Lane, d: u8, n: u8, k: u8) -> u32 {
    0x0E00_0400 | Q | lane(l, k) | v(n) << 5 | v(d)
}

/// Lane `k` of `d` = the low bits of the integer register `n`.
pub(crate) fn ins(l: Lane, d: u8, k: u8, n: u8) -> u32 {
    0x0E00_1C00 | Q | lane(l, k) | x(n) << 5 | v(d)
}

/// Lane `k` of `d` = lane `j` of `n`. The other lanes stay.
pub(crate) fn ins_lane(l: Lane, d: u8, k: u8, n: u8, j: u8) -> u32 {
    0x2E00_0400 | Q | lane(l, k) | u32::from(j << l) << 11 | v(n) << 5 | v(d)
}

/// The float `d` = the upper one of the two in `n`; the rest of `d` is 0.
pub(crate) fn upper_float(d: u8, n: u8) -> u32 {
    0x5E00_0400 | lane(3, 1) | v(n) << 5 | v(d)
}

/// The integer register `d` = the upper 64 bits of `n`.
pub(crate) fn upper(d: u8, n: u8) -> u32 {
    0x0E00_3C00 | Q | lane(3, 1) | v(n) << 5 | x(d)
}

/// The integer register `d`, all of it, = the lowest lane of `n`.
pub(crate) fn first(signed: bool, l: Lane, d: u8, n: u8) -> u32 {
    // Four bytes or less without a sign go to the lower half, which clears the upper one.
    match (signed, l) {
        (_, 3) => super::to_bits(d, n),
        (true, _) => 0x0E00_2C00 | Q | lane(l, 0) | v(n) << 5 | x(d),
        (false, _) => 0x0E00_3C00 | lane(l, 0) | v(n) << 5 | x(d),
    }
}

/// `ld1 {t.T}[k], [n]`: one lane from memory; the others stay.
pub(crate) fn load_lane(l: Lane, t: u8, k: u8, n: u8) -> u32 {
    assert!(l < 4 && k < 16 >> l);
    // The number of the lane, and for the widest a 1 behind it, from Q through S to `size`.
    let at = u32::from(k << l | u8::from(l == 3));
    let code = [0b000, 0b010, 0b100, 0b100][l as usize];
    0x0D40_0000 | (at >> 3) << 30 | code << 13 | (at & 7) << 10 | x(n) << 5 | v(t)
}

/// `movi`, if there is one, for the register whose halves are both `k`.
pub(crate) fn constant(d: u8, k: u64) -> Option<u32> {
    let movi = |op: u32, mode: u32, imm: u64| {
        let imm = imm as u32;
        Some(0x0F00_0400 | Q | op << 29 | (imm >> 5) << 16 | mode << 12 | (imm & 31) << 5 | v(d))
    };
    let (byte, half, word) = (k & 0xFF, k & 0xFFFF, k & 0xFFFF_FFFF);
    if k == byte * 0x0101_0101_0101_0101 {
        return movi(0, 0b1110, byte);
    }
    // Lanes with one byte that is not 0, or for `mvni` not 255.
    for (op, half, word) in [(0, half, word), (1, !half & 0xFFFF, !word & 0xFFFF_FFFF)] {
        if k == (k & 0xFFFF) * 0x0001_0001_0001_0001 {
            for up in 0..2 {
                if half & !(0xFF << (8 * up)) == 0 {
                    return movi(op, 0b1000 | up << 1, half >> (8 * up));
                }
            }
        }
        if k == (k & 0xFFFF_FFFF) * 0x0000_0001_0000_0001 {
            for up in 0..4 {
                if word & !(0xFF << (8 * up)) == 0 {
                    return movi(op, up << 1, word >> (8 * up));
                }
            }
        }
    }
    // Each byte 0 or 255.
    let bytes = k.to_le_bytes();
    if bytes.iter().all(|b| matches!(b, 0 | 255)) {
        return movi(1, 0b1110, bytes.iter().enumerate().fold(0, |m, (i, b)| m | u64::from(b & 1) << i));
    }
    // A float: a sign, an exponent from -3 to 4 and four bits of the fraction.
    super::fmov_imm(k).map(|imm| movi(1, 0b1111, imm.into())).unwrap_or_else(|| {
        let bits = word as u32;
        let single = f64::from(f32::from_bits(bits)).to_bits();
        let same = k == word * 0x0000_0001_0000_0001;
        super::fmov_imm(single).filter(|_| same && bits << 13 == 0).and_then(|imm| movi(0, 0b1111, imm.into()))
    })
}

/// Whether a load or store of `1 << s` bytes can add `k` to its address.
pub(crate) fn offset(s: u8, k: i64) -> bool {
    (0..4096 << s).contains(&k) && k & ((1 << s) - 1) == 0 || (-256..256).contains(&k)
}

/// A load or store of the lowest `1 << s` bytes, 1 to 16, at `n + k`. A load clears the rest.
pub(crate) fn access(load: bool, s: u8, t: u8, n: u8, k: i64) -> u32 {
    assert!(s <= 4 && n != SP && offset(s, k), "an offset that does not fit");
    let f = u32::from(s & 3) << 30 | u32::from(s >> 2) << 23 | u32::from(load) << 22 | x(n) << 5 | v(t);
    if (0..4096 << s).contains(&k) && k & ((1 << s) - 1) == 0 {
        0x3D00_0000 | f | ((k >> s) as u32) << 10
    } else {
        0x3C00_0000 | f | (k as u32 & 0x1FF) << 12
    }
}

/// Whether [`pair`] can add `k`.
pub(crate) fn pair_offset(k: i64) -> bool {
    (-1024..=1008).contains(&k) && k & 15 == 0
}

/// `ldp t, u, [n, #k]` or `stp`: 32 bytes.
pub(crate) fn pair(load: bool, t: u8, u: u8, n: u8, k: i64) -> u32 {
    assert!(pair_offset(k) && (!load || t != u), "an offset that does not fit");
    0xAD00_0000 | u32::from(load) << 22 | ((k >> 4) as u32 & 0x7F) << 15 | v(u) << 10 | x(n) << 5 | v(t)
}
