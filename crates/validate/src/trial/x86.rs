//! A processor for x86-64, as far as the code of single instructions of the graph needs one. `x86.rs` has read the same bytes
//! before and refused what no processor knows, so nothing is said here about encodings that are wrong.

use super::lanes::{all, each, float, get, near, put, real, round, sign, signed};
use super::{Next, Room, NEVER};
use crate::meaning::Words;

const RAX: usize = 0;
const RCX: usize = 1;
const RDX: usize = 2;
const RSP: usize = 4;

/// None: the processor may leave anything there, or nobody knows what was there before.
#[derive(Clone, Copy, Debug, Default)]
struct Flags {
    carry: Option<bool>,
    zero: Option<bool>,
    sign: Option<bool>,
    over: Option<bool>,
    parity: Option<bool>,
}

pub(super) struct Processor {
    pub(super) ints: [u64; 16],
    pub(super) floats: [Words; 16],
    flags: Flags,
}

/// An operand: a register, or an address in memory.
#[derive(Clone, Copy)]
enum Rm {
    R(usize),
    M(u64),
}

#[derive(Clone, Copy, Default)]
struct Prefix {
    wide: bool,
    r: usize,
    x: usize,
    b: usize,
    rex: bool,
    operand: bool,
    rep: bool,
    repne: bool,
}

/// What a VEX prefix says, or for an instruction without one what stands for it.
#[derive(Clone, Copy)]
struct Vex {
    /// 0: none, 1: 66, 2: F3, 3: F2.
    pp: u8,
    map: u8,
    /// The first of two sources.
    v: Option<usize>,
    /// How many bytes it works on.
    bytes: usize,
}

struct Code<'a> {
    bytes: &'a [u8],
    at: usize,
    pc: u64,
    p: Prefix,
}

impl Code<'_> {
    fn u8(&mut self) -> Result<u8, String> {
        let b = *self.bytes.get(self.at).ok_or("the code ends within an instruction")?;
        self.at += 1;
        Ok(b)
    }

    /// A number of so many bytes, with its sign.
    fn number(&mut self, bytes: usize) -> Result<i64, String> {
        let mut n = 0;
        for k in 0..bytes {
            n |= u64::from(self.u8()?) << (8 * k);
        }
        Ok(sign(n, 8 * bytes))
    }

    fn here(&self) -> u64 {
        self.pc + self.at as u64
    }

    /// `after`: how many bytes of the instruction are behind the address.
    fn modrm(&mut self, ints: &[u64; 16], after: usize) -> Result<(usize, Rm), String> {
        let (m, p) = (self.u8()?, self.p);
        let (md, reg, rm) = (m >> 6, usize::from(m >> 3 & 7) | p.r, usize::from(m & 7));
        if md == 3 {
            return Ok((reg, Rm::R(rm | p.b)));
        }
        let mut at = 0u64;
        if rm == 4 {
            let sib = self.u8()?;
            let (index, base) = (usize::from(sib >> 3 & 7) | p.x, usize::from(sib & 7));
            if index != 4 {
                at = ints[index] << (sib >> 6);
            }
            at = at.wrapping_add_signed(if md == 0 && base == 5 { self.number(4)? } else { ints[base | p.b] as i64 });
        } else if md == 0 && rm == 5 {
            let d = self.number(4)?;
            return Ok((reg, Rm::M(self.here().wrapping_add_signed(d + after as i64))));
        } else {
            at = ints[rm | p.b];
        }
        let more = match md {
            1 => self.number(1)?,
            2 => self.number(4)?,
            _ => 0,
        };
        Ok((reg, Rm::M(at.wrapping_add_signed(more))))
    }
}

/// The lowest bits, as many as so many bytes have.
fn low(n: u64, bytes: usize) -> u64 {
    n & (u64::MAX >> (64 - 8 * bytes))
}

impl Flags {
    /// Of a result, without carry and overflow.
    fn of(r: u64, bytes: usize) -> Flags {
        let r = low(r, bytes);
        let parity = (r as u8).count_ones().is_multiple_of(2);
        Flags { zero: Some(r == 0), sign: Some(sign(r, 8 * bytes) < 0), parity: Some(parity), carry: Some(false), over: Some(false) }
    }

    fn sum(a: u64, b: u64, bytes: usize) -> (u64, Flags) {
        let (a, b) = (low(a, bytes), low(b, bytes));
        let r = low(a.wrapping_add(b), bytes);
        let over = sign((a ^ r) & (b ^ r), 8 * bytes) < 0;
        (r, Flags { carry: Some(r < a), over: Some(over), ..Flags::of(r, bytes) })
    }

    fn difference(a: u64, b: u64, bytes: usize) -> (u64, Flags) {
        let (a, b) = (low(a, bytes), low(b, bytes));
        let r = low(a.wrapping_sub(b), bytes);
        let over = sign((a ^ b) & (a ^ r), 8 * bytes) < 0;
        (r, Flags { carry: Some(a < b), over: Some(over), ..Flags::of(r, bytes) })
    }

    /// Of a product: only whether it fits is in them.
    fn product(lost: bool) -> Flags {
        Flags { carry: Some(lost), over: Some(lost), ..Flags::default() }
    }

    /// `ucomisd a, b`
    fn floats(a: f64, b: f64) -> Flags {
        let none = a.is_nan() || b.is_nan();
        Flags { zero: Some(none || a == b), carry: Some(none || a < b), parity: Some(none), sign: Some(false), over: Some(false) }
    }

    /// None if it goes by one of which nothing is known.
    fn hold(self, code: u8) -> Option<bool> {
        let Flags { carry, zero, sign, over, parity } = self;
        let less = sign.zip(over).map(|(sign, over)| sign != over);
        let or = |a: Option<bool>, b: Option<bool>| a.zip(b).map(|(a, b)| a || b);
        let yes = match code >> 1 & 7 {
            0 => over,
            1 => carry,
            2 => zero,
            3 => or(carry, zero),
            4 => sign,
            5 => parity,
            6 => less,
            _ => or(zero, less),
        };
        yes.map(|yes| yes != (code & 1 == 1))
    }
}

/// A float without its fraction as a whole number of 32 bits. The least number stands for what does not fit and for a NaN.
fn whole(a: f64) -> u64 {
    if (-2_147_483_648.0..2_147_483_648.0).contains(&a.trunc()) {
        a as i32 as u32 as u64
    } else {
        1 << 31
    }
}

impl Processor {
    pub(super) fn new() -> Processor {
        Processor { ints: [NEVER; 16], floats: [[NEVER; 4]; 16], flags: Flags::default() }
    }

    /// Nothing is known of the flags.
    pub(super) fn forget(&mut self) {
        self.flags = Flags::default();
    }

    /// The flags are those of a comparison of these numbers.
    pub(super) fn compared(&mut self, a: u64, b: u64) {
        self.flags = Flags::difference(a, b, 8).1;
    }

    pub(super) fn tested(&mut self, a: u64, b: u64) {
        self.flags = Flags::of(a & b, 8);
    }

    pub(super) fn compared_floats(&mut self, a: u64, b: u64) {
        self.flags = Flags::floats(f64::from_bits(a), f64::from_bits(b));
    }

    fn holds(&self, code: u8) -> Result<bool, String> {
        self.flags.hold(code).ok_or_else(|| "it goes by flags, and nothing has set them".into())
    }

    /// Which register the number of one byte is in, and how far up.
    fn byte(r: usize, rex: bool) -> (usize, u32) {
        if !rex && r >= 4 {
            (r - 4, 8)
        } else {
            (r, 0)
        }
    }

    fn read(&self, m: &Room, rm: Rm, bytes: usize, rex: bool) -> Result<u64, String> {
        match rm {
            Rm::R(r) if bytes == 1 => {
                let (r, up) = Processor::byte(r, rex);
                Ok(low(self.ints[r] >> up, 1))
            }
            Rm::R(r) => Ok(low(self.ints[r], bytes)),
            Rm::M(at) => m.read(at, bytes),
        }
    }

    fn write(&mut self, m: &mut Room, rm: Rm, bytes: usize, rex: bool, n: u64) -> Result<(), String> {
        match rm {
            Rm::R(r) if bytes == 1 => {
                let (r, up) = Processor::byte(r, rex);
                self.ints[r] = self.ints[r] & !(0xFF << up) | low(n, 1) << up;
            }
            Rm::R(r) if bytes == 2 => self.ints[r] = self.ints[r] & !0xFFFF | low(n, 2),
            Rm::R(r) => self.ints[r] = low(n, bytes),
            Rm::M(at) => m.write(at, bytes, n)?,
        }
        Ok(())
    }

    fn push(&mut self, m: &mut Room, n: u64) -> Result<(), String> {
        self.ints[RSP] -= 8;
        m.write(self.ints[RSP], 8, n)
    }

    /// add, or, adc, sbb, and, sub, xor, cmp: the result, if there is one.
    fn sum(&mut self, group: u8, a: u64, b: u64, bytes: usize) -> Result<Option<u64>, String> {
        let bits = |r: u64| (r, Flags::of(r, bytes));
        let (r, flags) = match group {
            0 => Flags::sum(a, b, bytes),
            1 => bits(a | b),
            4 => bits(a & b),
            5 | 7 => Flags::difference(a, b, bytes),
            6 => bits(a ^ b),
            _ => return Err("it computes with a carry, which this check does not follow".into()),
        };
        self.flags = flags;
        Ok((group != 7).then_some(r))
    }

    /// Does the instruction at `pc`, whose bytes are the first of `bytes`.
    pub(super) fn step(&mut self, m: &mut Room, bytes: &[u8], pc: u64) -> Result<Next, String> {
        let mut c = Code { bytes, at: 0, pc, p: Prefix::default() };
        let op = loop {
            match c.u8()? {
                0x66 => c.p.operand = true,
                0xF3 => c.p.rep = true,
                0xF2 => c.p.repne = true,
                // The segment of a library: that the memory is there has been looked at.
                0x65 | 0xF0 => {}
                b @ 0x40..=0x4F => {
                    let bit = |k: u8| usize::from(b >> k & 1) << 3;
                    (c.p.wide, c.p.r, c.p.x, c.p.b, c.p.rex) = (b & 8 != 0, bit(2), bit(1), bit(0), true);
                    break c.u8()?;
                }
                b => break b,
            }
        };
        let unknown = || format!("this check does not know what {:02x?} computes", &bytes[..bytes.len().min(10)]);
        let p = c.p;
        let whole = if p.wide {
            8
        } else if p.operand {
            2
        } else {
            4
        };
        let size = if op & 1 == 0 { 1 } else { whole };
        let next = |c: &Code| Ok(Next::At(c.here()));
        match op {
            0x00..=0x3F if op & 7 < 4 => {
                let (reg, rm) = c.modrm(&self.ints, 0)?;
                let (to, from) = if op & 2 == 0 { (rm, Rm::R(reg)) } else { (Rm::R(reg), rm) };
                let (a, b) = (self.read(m, to, size, p.rex)?, self.read(m, from, size, p.rex)?);
                if let Some(r) = self.sum(op >> 3, a, b, size)? {
                    self.write(m, to, size, p.rex, r)?;
                }
            }
            0x00..=0x3F if op & 7 < 6 => {
                let k = c.number(size.min(4))? as u64;
                if let Some(r) = self.sum(op >> 3, self.ints[RAX], k, size)? {
                    self.write(m, Rm::R(RAX), size, true, r)?;
                }
            }
            0x50..=0x57 => self.push(m, self.ints[usize::from(op & 7) | p.b])?,
            0x58..=0x5F => {
                let n = m.read(self.ints[RSP], 8)?;
                self.ints[RSP] += 8;
                self.ints[usize::from(op & 7) | p.b] = n;
            }
            0x63 => {
                let (reg, rm) = c.modrm(&self.ints, 0)?;
                let n = sign(self.read(m, rm, 4, true)?, 32) as u64;
                self.write(m, Rm::R(reg), whole, true, n)?;
            }
            0x69 | 0x6B => {
                let after = if op == 0x6B { 1 } else { whole.min(4) };
                let (reg, rm) = c.modrm(&self.ints, after)?;
                let k = c.number(after)?;
                let a = self.read(m, rm, whole, true)?;
                self.multiply(m, reg, a, k as u64, whole)?;
            }
            0x70..=0x7F | 0xEB => {
                let d = c.number(1)?;
                if op == 0xEB || self.holds(op)? {
                    return Ok(Next::At(c.here().wrapping_add_signed(d)));
                }
            }
            0x80 | 0x81 | 0x83 => {
                let after = if op == 0x81 { whole.min(4) } else { 1 };
                let (group, rm) = c.modrm(&self.ints, after)?;
                let k = c.number(after)? as u64;
                let a = self.read(m, rm, size, p.rex)?;
                if let Some(r) = self.sum(group as u8 & 7, a, k, size)? {
                    self.write(m, rm, size, p.rex, r)?;
                }
            }
            0x84 | 0x85 => {
                let (reg, rm) = c.modrm(&self.ints, 0)?;
                let r = self.read(m, rm, size, p.rex)? & self.read(m, Rm::R(reg), size, p.rex)?;
                self.flags = Flags::of(r, size);
            }
            0x86 | 0x87 => {
                let (reg, rm) = c.modrm(&self.ints, 0)?;
                let (a, b) = (self.read(m, rm, size, p.rex)?, self.read(m, Rm::R(reg), size, p.rex)?);
                self.write(m, rm, size, p.rex, b)?;
                self.write(m, Rm::R(reg), size, p.rex, a)?;
            }
            0x88..=0x8B => {
                let (reg, rm) = c.modrm(&self.ints, 0)?;
                let (to, from) = if op < 0x8A { (rm, Rm::R(reg)) } else { (Rm::R(reg), rm) };
                let n = self.read(m, from, size, p.rex)?;
                self.write(m, to, size, p.rex, n)?;
            }
            0x8D => {
                let (reg, Rm::M(at)) = c.modrm(&self.ints, 0)? else { return Err(unknown()) };
                self.write(m, Rm::R(reg), whole, true, at)?;
            }
            0x90 if p.b == 0 => {}
            0x98 => {
                let half = whole / 2;
                self.write(m, Rm::R(RAX), whole, true, sign(low(self.ints[RAX], half), 8 * half) as u64)?;
            }
            0x99 => {
                let n = sign(low(self.ints[RAX], whole), 8 * whole) >> 63;
                self.write(m, Rm::R(RDX), whole, true, n as u64)?;
            }
            0xA8 | 0xA9 => {
                let k = c.number(size.min(4))? as u64;
                self.flags = Flags::of(self.ints[RAX] & k, size);
            }
            0xB0..=0xBF => {
                let bytes = if op < 0xB8 { 1 } else { whole };
                let k = c.number(bytes)?;
                self.write(m, Rm::R(usize::from(op & 7) | p.b), bytes, p.rex, k as u64)?;
            }
            0xC0 | 0xC1 | 0xD0..=0xD3 => {
                let after = usize::from(op < 0xD0);
                let (group, rm) = c.modrm(&self.ints, after)?;
                let by = match op {
                    0xC0 | 0xC1 => c.number(1)? as u64,
                    0xD0 | 0xD1 => 1,
                    _ => self.ints[RCX],
                };
                let by = by as u32 & if size == 8 { 63 } else { 31 };
                let (a, bits) = (self.read(m, rm, size, p.rex)?, 8 * size as u32);
                let turned = |by: u32| if by == 0 { a } else { a << by | a >> (bits - by) };
                let r = match group & 7 {
                    0 => turned(by % bits),
                    1 => turned((bits - by % bits) % bits),
                    4 => a << by,
                    5 => a >> by,
                    7 => (sign(a, 8 * size) >> by) as u64,
                    _ => return Err(unknown()),
                };
                if by != 0 {
                    // Carry and overflow are of the bits that went out, and nothing asks for them. A turn leaves the others as they were.
                    let others = if group & 7 > 1 { Flags::of(r, size) } else { self.flags };
                    self.flags = Flags { carry: None, over: None, ..others };
                }
                self.write(m, rm, size, p.rex, r)?;
            }
            0xC6 | 0xC7 => {
                let after = size.min(4);
                let (_, rm) = c.modrm(&self.ints, after)?;
                let k = c.number(after)?;
                self.write(m, rm, size, p.rex, k as u64)?;
            }
            0xC4 | 0xC5 => {
                let first = c.u8()?;
                let not = |b: u8, k: u8| usize::from(b >> k & 1 ^ 1) << 3;
                c.p.r = not(first, 7);
                let (last, map) = if op == 0xC4 {
                    (c.p.x, c.p.b) = (not(first, 6), not(first, 5));
                    let last = c.u8()?;
                    c.p.wide = last >> 7 == 1;
                    (last, first & 31)
                } else {
                    (first, 1)
                };
                let v = usize::from(!(last >> 3) & 15);
                let op = c.u8()?;
                self.vector(m, &mut c, op, Vex { pp: last & 3, map, v: Some(v), bytes: if last & 4 == 0 { 16 } else { 32 } })?;
            }
            0xE9 => {
                let d = c.number(4)?;
                return Ok(Next::At(c.here().wrapping_add_signed(d)));
            }
            0xF6 | 0xF7 => {
                let group = c.bytes.get(c.at).ok_or("the code ends within an instruction")? >> 3 & 7;
                let after = if group == 0 { size.min(4) } else { 0 };
                let (_, rm) = c.modrm(&self.ints, after)?;
                let a = self.read(m, rm, size, p.rex)?;
                match group {
                    0 => {
                        let k = c.number(after)? as u64;
                        self.flags = Flags::of(a & k, size);
                    }
                    2 => self.write(m, rm, size, p.rex, !a)?,
                    3 => {
                        let (r, flags) = Flags::difference(0, a, size);
                        self.flags = flags;
                        self.write(m, rm, size, p.rex, r)?;
                    }
                    4 | 5 if size == 8 => {
                        let b = self.ints[RAX];
                        let r =
                            if group == 4 { u128::from(a) * u128::from(b) } else { (i128::from(a as i64) * i128::from(b as i64)) as u128 };
                        (self.ints[RAX], self.ints[RDX]) = (r as u64, (r >> 64) as u64);
                        let lost = if group == 4 { r >> 64 != 0 } else { i64::try_from(r as i128).is_err() };
                        self.flags = Flags::product(lost);
                    }
                    6 | 7 if size >= 4 => return self.divide(&c, group == 7, a, size),
                    _ => return Err(unknown()),
                }
            }
            0xFE | 0xFF => {
                let (group, rm) = c.modrm(&self.ints, 0)?;
                let a = self.read(m, rm, size, p.rex)?;
                match group & 7 {
                    0 | 1 => {
                        let (r, flags) = if group & 7 == 0 { Flags::sum(a, 1, size) } else { Flags::difference(a, 1, size) };
                        // These leave the carry as it was.
                        self.flags = Flags { carry: self.flags.carry, ..flags };
                        self.write(m, rm, size, p.rex, r)?;
                    }
                    6 if op == 0xFF => {
                        let n = self.read(m, rm, 8, true)?;
                        self.push(m, n)?;
                    }
                    _ => return Err(unknown()),
                }
            }
            0xCC => return Ok(Next::End),
            0x0F => {
                let op = c.u8()?;
                if op == 0x0B {
                    return Ok(Next::End);
                }
                if let 0x80..=0x8F = op {
                    let d = c.number(4)?;
                    return Ok(Next::At(c.here().wrapping_add_signed(if self.holds(op)? { d } else { 0 })));
                }
                self.two(m, &mut c, op, whole)?;
            }
            _ => return Err(unknown()),
        }
        next(&c)
    }

    fn multiply(&mut self, m: &mut Room, to: usize, a: u64, b: u64, bytes: usize) -> Result<(), String> {
        let exact = i128::from(sign(low(a, bytes), 8 * bytes)) * i128::from(sign(low(b, bytes), 8 * bytes));
        let r = low(exact as u64, bytes);
        let lost = i128::from(sign(r, 8 * bytes)) != exact;
        self.flags = Flags::product(lost);
        self.write(m, Rm::R(to), bytes, true, r)
    }

    fn divide(&mut self, c: &Code, signed: bool, by: u64, bytes: usize) -> Result<Next, String> {
        let bits = 8 * bytes as u32;
        let n = u128::from(low(self.ints[RDX], bytes)) << bits | u128::from(low(self.ints[RAX], bytes));
        // By 0, or with a quotient that does not fit, it stops the program.
        let (q, r) = if signed {
            let (n, by) = (if bytes == 8 { n as i128 } else { i128::from(n as i64) }, i128::from(sign(by, 8 * bytes)));
            match (n.checked_div(by), n.checked_rem(by)) {
                (Some(q), Some(r)) if i128::from(sign(q as u64, 8 * bytes)) == q => (q as u64, r as u64),
                _ => return Ok(Next::End),
            }
        } else {
            match (n.checked_div(by.into()), n.checked_rem(by.into())) {
                (Some(q), Some(r)) if q >> bits == 0 => (q as u64, r as u64),
                _ => return Ok(Next::End),
            }
        };
        (self.ints[RAX], self.ints[RDX]) = (low(q, bytes), low(r, bytes));
        self.flags = Flags::default();
        Ok(Next::At(c.here()))
    }

    /// The instructions behind `0F`.
    fn two(&mut self, m: &mut Room, c: &mut Code, op: u8, whole: usize) -> Result<(), String> {
        let p = c.p;
        match op {
            0x1F => {
                c.modrm(&self.ints, 0)?;
            }
            0x40..=0x4F => {
                let (reg, rm) = c.modrm(&self.ints, 0)?;
                let n = self.read(m, rm, whole, true)?;
                let n = if self.holds(op)? { n } else { self.ints[reg] };
                self.write(m, Rm::R(reg), whole, true, n)?;
            }
            0x90..=0x9F => {
                let (_, rm) = c.modrm(&self.ints, 0)?;
                let n = self.holds(op)?.into();
                self.write(m, rm, 1, p.rex, n)?;
            }
            0xAF => {
                let (reg, rm) = c.modrm(&self.ints, 0)?;
                let a = self.read(m, rm, whole, true)?;
                self.multiply(m, reg, a, self.ints[reg], whole)?;
            }
            0xBC => {
                let (reg, rm) = c.modrm(&self.ints, 0)?;
                let a = self.read(m, rm, whole, true)?;
                // Of 0 the older one of the two instructions leaves what was there.
                if a != 0 || p.rep {
                    self.write(m, Rm::R(reg), whole, true, a.trailing_zeros().min(8 * whole as u32).into())?;
                }
                self.flags = Flags::default();
            }
            0xB6 | 0xB7 | 0xBE | 0xBF => {
                let (reg, rm) = c.modrm(&self.ints, 0)?;
                let bytes = 1 + usize::from(op & 1);
                let n = self.read(m, rm, bytes, p.rex)?;
                self.write(m, Rm::R(reg), whole, true, if op < 0xB8 { n } else { sign(n, 8 * bytes) as u64 })?;
            }
            _ => {
                let pp = if p.rep {
                    2
                } else if p.repne {
                    3
                } else {
                    u8::from(p.operand)
                };
                self.vector(m, c, op, Vex { pp, map: 1, v: None, bytes: 16 })?;
            }
        }
        Ok(())
    }

    /// So many bytes of an operand that is a register for floats, or in memory.
    fn wide(&self, m: &Room, rm: Rm, bytes: usize) -> Result<Words, String> {
        match rm {
            Rm::R(r) => Ok(self.floats[r]),
            Rm::M(at) => m.words(at, bytes),
        }
    }

    /// The instructions on the registers for floats.
    fn vector(&mut self, m: &mut Room, c: &mut Code, op: u8, x: Vex) -> Result<(), String> {
        let unknown = || format!("this check does not know what the instruction {op:02x} of table {} computes", x.map);
        if (x.map, op) == (1, 0x77) {
            self.floats.iter_mut().for_each(|f| (f[2], f[3]) = (0, 0));
            return Ok(());
        }
        let after = usize::from(x.map == 3 || x.map == 1 && matches!(op, 0x70..=0x73 | 0xC2 | 0xC4..=0xC6));
        let (reg, rm) = c.modrm(&self.ints, after)?;
        let k = if after == 1 { c.u8()? } else { 0 };
        let (all_bytes, wide) = (x.bytes, c.p.wide);
        let first = self.floats[x.v.unwrap_or(reg)];
        // The width of a float that the prefix says, and whether it is about one number only.
        let (bits, one) = (if x.pp & 1 == 0 { 32 } else { 64 }, x.pp >= 2);
        let some = if one { bits / 8 } else { all_bytes };
        // What the instruction leaves of a register: all of it above 16 bytes without VEX.
        let old = self.floats[reg];
        let done = |s: &mut Processor, to: usize, mut r: Words| {
            if x.v.is_none() {
                (r[2], r[3]) = (s.floats[to][2], s.floats[to][3]);
            }
            s.floats[to] = r;
        };
        // One number, and what the first operand has above it.
        let lowest = |bits: usize, n: u64| {
            let mut r = first;
            put(&mut r, bits, 0, n);
            (r[2], r[3]) = (0, 0);
            r
        };
        let result = match (x.map, op) {
            (1, 0x10 | 0x28 | 0x6F) if !one || op == 0x6F => self.wide(m, rm, all_bytes)?,
            (1, 0x10) => match rm {
                Rm::R(r) => {
                    let mut to = old;
                    put(&mut to, bits, 0, get(&self.floats[r], bits, 0));
                    to
                }
                Rm::M(_) => self.wide(m, rm, some)?,
            },
            (1, 0x11 | 0x29 | 0x7F | 0xE7) if !one || op == 0x7F => {
                let mut from = old;
                if all_bytes == 16 {
                    (from[2], from[3]) = (0, 0);
                }
                match rm {
                    Rm::R(r) => done(self, r, from),
                    Rm::M(at) => m.put(at, all_bytes, &from)?,
                }
                return Ok(());
            }
            (1, 0x11 | 0x13 | 0x17 | 0xD6) => {
                let bytes = if (op, x.pp) == (0x11, 2) { 4 } else { 8 };
                let n = old[usize::from(op == 0x17)];
                match rm {
                    Rm::M(at) => m.write(at, bytes, n)?,
                    Rm::R(r) if op == 0xD6 => done(self, r, [n, 0, 0, 0]),
                    Rm::R(r) => put(&mut self.floats[r], 8 * bytes, 0, n),
                }
                return Ok(());
            }
            (1, 0x12) if x.pp == 3 => {
                let a = self.wide(m, rm, if all_bytes == 16 { 8 } else { 32 })?;
                each(64, all_bytes, |k| a[k & !1])
            }
            (1, 0x16) if x.pp == 1 => [first[0], self.wide(m, rm, 8)?[0], 0, 0],
            (1, 0x14 | 0x15 | 0x60..=0x62 | 0x68..=0x6A | 0x6C | 0x6D) => {
                let b = self.wide(m, rm, all_bytes)?;
                let (bits, high) = match op {
                    0x14 | 0x15 => (bits, op == 0x15),
                    0x6C | 0x6D => (64, op == 0x6D),
                    _ => (8 << (op & 3), op >= 0x68),
                };
                let half = 128 / bits;
                each(bits, all_bytes, |k| {
                    let from = k / half * half + k % half / 2 + if high { half / 2 } else { 0 };
                    get(if k % 2 == 0 { &first } else { &b }, bits, from)
                })
            }
            (1, 0x2A) => {
                let n = self.read(m, rm, if wide { 8 } else { 4 }, true)?;
                let n = if wide { n as i64 } else { sign(n, 32) };
                lowest(bits, if bits == 32 { (n as f32).to_bits().into() } else { (n as f64).to_bits() })
            }
            (1, 0x2C) => {
                let a = float(self.wide(m, rm, bits / 8)?[0] & (u64::MAX >> (64 - bits)), bits).trunc();
                // Of a number that does not fit it is the least one.
                let n = match wide {
                    true if (-9_223_372_036_854_775_808.0..9_223_372_036_854_775_808.0).contains(&a) => a as i64 as u64,
                    true => 1 << 63,
                    false if (-2_147_483_648.0..2_147_483_648.0).contains(&a) => a as i32 as u32 as u64,
                    false => 1 << 31,
                };
                self.ints[reg] = n;
                return Ok(());
            }
            (1, 0x2E | 0x2F) => {
                let bits = if x.pp == 1 { 64 } else { 32 };
                let b = self.wide(m, rm, bits / 8)?;
                self.flags = Flags::floats(float(get(&old, bits, 0), bits), float(get(&b, bits, 0), bits));
                return Ok(());
            }
            (2, 0x17) => {
                // Whether they have no bit in common, and whether the first one has all bits of the second.
                let b = self.wide(m, rm, all_bytes)?;
                let words = 0..all_bytes / 8;
                let none = |f: &dyn Fn(usize) -> u64| words.clone().all(|k| f(k) == 0);
                self.flags = Flags { zero: Some(none(&|k| old[k] & b[k])), carry: Some(none(&|k| !old[k] & b[k])), ..Flags::of(1, 1) };
                self.flags.parity = Some(false);
                return Ok(());
            }
            (1, 0x50 | 0xD7) => {
                let bits = if op == 0xD7 {
                    8
                } else if x.pp == 1 {
                    64
                } else {
                    32
                };
                let a = self.wide(m, rm, all_bytes)?;
                self.ints[reg] = (0..8 * all_bytes / bits).fold(0, |n, k| n | (get(&a, bits, k) >> (bits - 1)) << k);
                return Ok(());
            }
            (1, 0x51) => {
                let a = self.wide(m, rm, some)?;
                let root = |k: usize| real(bits, get(&a, bits, k), 0, |a, _| a.sqrt(), |a, _| a.sqrt());
                if one {
                    lowest(bits, root(0))
                } else {
                    each(bits, all_bytes, root)
                }
            }
            (1, 0x54..=0x57 | 0xDB | 0xDF | 0xEB | 0xEF) => {
                let b = self.wide(m, rm, all_bytes)?;
                each(64, all_bytes, |k| match op {
                    0x54 | 0xDB => first[k] & b[k],
                    0x55 | 0xDF => !first[k] & b[k],
                    0x56 | 0xEB => first[k] | b[k],
                    _ => first[k] ^ b[k],
                })
            }
            // From 8 on they are other comparisons, which say something else of NaN.
            (1, 0xC2) if k > 7 => return Err(unknown()),
            (1, 0x58 | 0x59 | 0x5C..=0x5F | 0xC2) => {
                let b = self.wide(m, rm, some)?;
                let of = |j: usize| {
                    let (p, q) = (get(&first, bits, j), get(&b, bits, j));
                    let (u, v) = (float(p, bits), float(q, bits));
                    match op {
                        0x58 => real(bits, p, q, |a, b| a + b, |a, b| a + b),
                        0x59 => real(bits, p, q, |a, b| a * b, |a, b| a * b),
                        0x5C => real(bits, p, q, |a, b| a - b, |a, b| a - b),
                        0x5E => real(bits, p, q, |a, b| a / b, |a, b| a / b),
                        // The second one, if they are equal or one is no number.
                        0x5D => {
                            if u < v {
                                p
                            } else {
                                q
                            }
                        }
                        0x5F => {
                            if u > v {
                                p
                            } else {
                                q
                            }
                        }
                        _ => {
                            let holds = match k & 3 {
                                0 => u == v,
                                1 => u < v,
                                2 => u <= v,
                                _ => u.is_nan() || v.is_nan(),
                            };
                            all(holds != (k & 4 != 0))
                        }
                    }
                };
                if one {
                    lowest(bits, of(0))
                } else {
                    each(bits, all_bytes, of)
                }
            }
            (1, 0x5A) => {
                // From the width that the prefix says to the other one.
                let to = 96 - bits;
                let a = self.wide(
                    m,
                    rm,
                    if one {
                        bits / 8
                    } else if bits == 32 {
                        all_bytes / 2
                    } else {
                        all_bytes
                    },
                )?;
                let of = |k: usize| {
                    let n = float(get(&a, bits, k), bits);
                    if to == 32 {
                        (n as f32).to_bits().into()
                    } else {
                        n.to_bits()
                    }
                };
                if one {
                    lowest(to, of(0))
                } else {
                    each(to, if to == 64 { all_bytes } else { all_bytes / 2 }, of)
                }
            }
            (1, 0x5B) if x.pp == 0 => {
                let a = self.wide(m, rm, all_bytes)?;
                each(32, all_bytes, |k| (signed(&a, 32, k) as f32).to_bits().into())
            }
            (1, 0xE6) if x.pp == 2 => {
                let a = self.wide(m, rm, all_bytes / 2)?;
                each(64, all_bytes, |k| (signed(&a, 32, k) as f64).to_bits())
            }
            // To whole numbers, without the fraction. What does not fit gives the least number.
            (1, 0x5B) if x.pp == 2 => {
                let a = self.wide(m, rm, all_bytes)?;
                each(32, all_bytes, |k| whole(float(get(&a, 32, k), 32)))
            }
            (1, 0xE6) if x.pp == 1 => {
                let a = self.wide(m, rm, all_bytes)?;
                each(32, all_bytes / 2, |k| whole(f64::from_bits(a[k])))
            }
            (1, 0x63 | 0x67 | 0x6B) => {
                let b = self.wide(m, rm, all_bytes)?;
                let from = if op == 0x6B { 32 } else { 16 };
                let (to, half) = (from / 2, 128 / from);
                each(to, all_bytes, |k| {
                    let (of, j) = (k / (2 * half), k % (2 * half));
                    let (v, j) = if j < half { (&first, j) } else { (&b, j - half) };
                    near(signed(v, from, of * half + j), to, op != 0x67)
                })
            }
            (1, 0x64..=0x66 | 0x74..=0x76) => {
                let (b, bits) = (self.wide(m, rm, all_bytes)?, 8 << (op & 3));
                each(bits, all_bytes, |k| {
                    let (p, q) = (signed(&first, bits, k), signed(&b, bits, k));
                    all(if op < 0x70 { p > q } else { p == q })
                })
            }
            (1, 0x6E) => {
                let n = self.read(m, rm, if wide { 8 } else { 4 }, true)?;
                [n, 0, 0, 0]
            }
            (1, 0x7E) if x.pp == 2 => [self.wide(m, rm, 8)?[0], 0, 0, 0],
            (1, 0x7E) => {
                let bytes = if wide { 8 } else { 4 };
                self.write(m, rm, bytes, true, old[0])?;
                return Ok(());
            }
            (1, 0x70) => {
                let a = self.wide(m, rm, all_bytes)?;
                let pick = |k: usize| usize::from(k as u8 & 3);
                let from = |j: usize| pick(usize::from(k >> (2 * j)));
                match x.pp {
                    1 => each(32, all_bytes, |j| get(&a, 32, j & !3 | from(j & 3))),
                    // The lower four of 16 bits in each half, or the upper four.
                    pp => {
                        let up = if pp == 2 { 4 } else { 0 };
                        each(16, all_bytes, |j| get(&a, 16, if j & 4 == up { j & !3 | from(j & 3) } else { j }))
                    }
                }
            }
            (1, 0x71..=0x73) => {
                let Rm::R(r) = rm else { return Err(unknown()) };
                let (a, bits, by) = (self.floats[r], 8 << (op & 3), usize::from(k));
                let r2 = match reg & 7 {
                    2 | 4 | 6 => shift(&a, bits, all_bytes, by as u64, [2, 4, 6].iter().position(|g| *g == reg & 7).unwrap_or(0)),
                    // All bytes of each half together.
                    group => each(8, all_bytes, |j| {
                        let (half, j) = (j & !15, j & 15);
                        let from = if group == 3 { j.checked_add(by) } else { j.checked_sub(by) };
                        from.filter(|j| *j < 16).map_or(0, |j| get(&a, 8, half | j))
                    }),
                };
                done(self, x.v.unwrap_or(r), r2);
                return Ok(());
            }
            (1, 0xD1..=0xD3 | 0xE1 | 0xE2 | 0xF1..=0xF3) => {
                let by = self.wide(m, rm, 16)?[0];
                shift(&first, 8 << (op & 3), all_bytes, by, usize::from((op >> 4) - 0xD))
            }
            (2, 0x45..=0x47) => {
                let (by, bits) = (self.wide(m, rm, all_bytes)?, if c.p.wide { 64 } else { 32 });
                each(bits, all_bytes, |k| {
                    let one = [get(&first, bits, k), 0, 0, 0];
                    shift(&one, bits, 8, get(&by, bits, k), usize::from(op - 0x45))[0]
                })
            }
            (1, 0xC4) => {
                let n = self.read(m, rm, if let Rm::R(_) = rm { 4 } else { 2 }, true)?;
                let mut r = first;
                put(&mut r, 16, usize::from(k & 7), n);
                (r[2], r[3]) = (0, 0);
                r
            }
            (1, 0xC6) => {
                let b = self.wide(m, rm, all_bytes)?;
                match bits {
                    _ if x.pp == 1 => each(64, all_bytes, |j| (if j & 1 == 0 { &first } else { &b })[j & !1 | usize::from(k >> j & 1)]),
                    _ => {
                        each(32, all_bytes, |j| get(if j & 3 < 2 { &first } else { &b }, 32, j & !3 | usize::from(k >> (2 * (j & 3)) & 3)))
                    }
                }
            }
            (1, 0xF4) | (2, 0x28) => {
                let b = self.wide(m, rm, all_bytes)?;
                each(64, all_bytes, |k| {
                    if x.map == 1 {
                        get(&first, 32, 2 * k) * get(&b, 32, 2 * k)
                    } else {
                        (signed(&first, 32, 2 * k) * signed(&b, 32, 2 * k)) as u64
                    }
                })
            }
            (1, 0xD4 | 0xD5 | 0xD8..=0xDA | 0xDC..=0xDE | 0xE4 | 0xE5 | 0xE8..=0xEA | 0xEC..=0xEE | 0xF8..=0xFE) => {
                let b = self.wide(m, rm, all_bytes)?;
                let bits = match op {
                    0xD4 => 64,
                    0xD5 | 0xE4 | 0xE5 | 0xEA | 0xEE => 16,
                    0xDA | 0xDE => 8,
                    _ => 8 << (op & 3),
                };
                each(bits, all_bytes, |k| {
                    let (p, q) = (get(&first, bits, k), get(&b, bits, k));
                    let (u, v) = (sign(p, bits), sign(q, bits));
                    match op {
                        0xD4 | 0xFC..=0xFE => p.wrapping_add(q),
                        0xF8..=0xFB => p.wrapping_sub(q),
                        0xD5 => p.wrapping_mul(q),
                        0xE4 => (p * q) >> 16,
                        0xE5 => ((u * v) >> 16) as u64,
                        0xD8 | 0xD9 => p.saturating_sub(q),
                        0xDC | 0xDD => near((p + q) as i64, bits, false),
                        0xE8 | 0xE9 => near(u - v, bits, true),
                        0xEC | 0xED => near(u + v, bits, true),
                        0xDA => p.min(q),
                        0xDE => p.max(q),
                        0xEA => u.min(v) as u64,
                        _ => u.max(v) as u64,
                    }
                })
            }
            (2, 0x00) => {
                let b = self.wide(m, rm, all_bytes)?;
                each(8, all_bytes, |j| {
                    let at = get(&b, 8, j) as usize;
                    if at > 127 {
                        0
                    } else {
                        get(&first, 8, j & !15 | at & 15)
                    }
                })
            }
            (2, 0x29 | 0x37) => {
                let b = self.wide(m, rm, all_bytes)?;
                each(64, all_bytes, |k| all(if op == 0x29 { first[k] == b[k] } else { first[k] as i64 > b[k] as i64 }))
            }
            (2, 0x38..=0x40) => {
                let b = self.wide(m, rm, all_bytes)?;
                let bits = [8, 32, 16, 32][usize::from(op & 3)];
                let bits = if op == 0x40 { 32 } else { bits };
                each(bits, all_bytes, |k| {
                    let (p, q) = (get(&first, bits, k), get(&b, bits, k));
                    let (u, v) = (sign(p, bits), sign(q, bits));
                    match op {
                        0x38 | 0x39 => u.min(v) as u64,
                        0x3A | 0x3B => p.min(q),
                        0x3C | 0x3D => u.max(v) as u64,
                        0x3E | 0x3F => p.max(q),
                        _ => p.wrapping_mul(q),
                    }
                })
            }
            (2, 0x20..=0x25 | 0x30..=0x35) => {
                let (from, to) = [(8, 16), (8, 32), (8, 64), (16, 32), (16, 64), (32, 64)][usize::from(op & 7)];
                let a = self.wide(m, rm, all_bytes * from / to)?;
                each(to, all_bytes, |k| if op < 0x30 { signed(&a, from, k) as u64 } else { get(&a, from, k) })
            }
            (2, 0x18 | 0x19 | 0x58 | 0x59 | 0x78 | 0x79) => {
                let bits = match op {
                    0x78 => 8,
                    0x79 => 16,
                    0x18 | 0x58 => 32,
                    _ => 64,
                };
                let a = self.wide(m, rm, bits / 8)?;
                each(bits, all_bytes, |_| get(&a, bits, 0))
            }
            (2, 0x1A | 0x5A) => {
                let a = self.wide(m, rm, 16)?;
                [a[0], a[1], a[0], a[1]]
            }
            (3, 0x00) => {
                let a = self.wide(m, rm, 32)?;
                each(64, 32, |j| a[usize::from(k >> (2 * j) & 3)])
            }
            // With this bit it rounds as the processor is set, and not as the number says.
            (3, 0x08..=0x0B) if k & 4 != 0 => return Err(unknown()),
            (3, 0x08 | 0x09) => {
                let (a, bits) = (self.wide(m, rm, all_bytes)?, if op == 8 { 32 } else { 64 });
                each(bits, all_bytes, |j| round(bits, get(&a, bits, j), k))
            }
            (3, 0x0A | 0x0B) => {
                let bits = if op == 0x0A { 32 } else { 64 };
                let a = self.wide(m, rm, bits / 8)?;
                lowest(bits, round(bits, get(&a, bits, 0), k))
            }
            (3, 0x20 | 0x22) => {
                let bits = if op == 0x20 {
                    8
                } else if wide {
                    64
                } else {
                    32
                };
                let n = self.read(m, rm, if op == 0x20 && matches!(rm, Rm::R(_)) { 4 } else { bits / 8 }, true)?;
                let mut r = first;
                put(&mut r, bits, usize::from(k) & (128 / bits - 1), n);
                (r[2], r[3]) = (0, 0);
                r
            }
            (3, 0x38) => {
                let b = self.wide(m, rm, 16)?;
                if k & 1 == 0 {
                    [b[0], b[1], first[2], first[3]]
                } else {
                    [first[0], first[1], b[0], b[1]]
                }
            }
            (3, 0x39) => {
                let half = 2 * usize::from(k & 1);
                let from = [old[half], old[half + 1], 0, 0];
                match rm {
                    Rm::R(r) => self.floats[r] = from,
                    Rm::M(at) => m.put(at, 16, &from)?,
                }
                return Ok(());
            }
            (3, 0x4C) => {
                let (b, mask) = (self.wide(m, rm, all_bytes)?, self.floats[usize::from(k >> 4)]);
                each(8, all_bytes, |j| get(if get(&mask, 8, j) > 127 { &b } else { &first }, 8, j))
            }
            _ => return Err(unknown()),
        };
        let mut result = result;
        if all_bytes == 16 {
            (result[2], result[3]) = (0, 0);
        }
        done(self, reg, result);
        Ok(())
    }
}

/// `kind`: to the right with zeros, with copies of the sign, or to the left.
fn shift(a: &Words, bits: usize, bytes: usize, by: u64, kind: usize) -> Words {
    each(bits, bytes, |k| match kind {
        1 => (signed(a, bits, k) >> by.min(bits as u64 - 1)) as u64,
        _ if by >= bits as u64 => 0,
        0 => get(a, bits, k) >> by,
        _ => get(a, bits, k) << by,
    })
}
