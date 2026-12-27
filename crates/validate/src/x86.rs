//! What an instruction of x86-64 does, from its bytes. Moves are followed exactly; of everything else the validator
//! gets to know what it reads and what it overwrites. Instructions that the compiler never makes are refused, so that
//! an error in this table shows.

use crate::machine::{Address, Flags, Flow, Item, Reg, Shape, Slot, SpChange, Step, SP};
use crate::{Extend, Is, Segment};

/// The first register for floats.
pub(crate) const XMM: Reg = 16;
const RAX: Reg = 0;
const RCX: Reg = 1;
const RDX: Reg = 2;
const RBX: Reg = 3;
const RSP: Reg = 4;
const RSI: Reg = 6;
const RDI: Reg = 7;
const R11: Reg = 11;

/// The operand that may be in memory.
#[derive(Clone, Copy, Debug)]
enum Rm {
    R(u8),
    M(Address),
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
    /// The address of the first byte.
    here: u64,
}

impl Reader<'_> {
    fn u8(&mut self) -> Result<u8, String> {
        let b = *self.bytes.get(self.at).ok_or("the code ends within an instruction")?;
        self.at += 1;
        Ok(b)
    }

    fn i8(&mut self) -> Result<i64, String> {
        Ok(i64::from(self.u8()? as i8))
    }

    fn i32(&mut self) -> Result<i64, String> {
        let mut four = [0; 4];
        for b in &mut four {
            *b = self.u8()?;
        }
        Ok(i64::from(i32::from_le_bytes(four)))
    }

    fn imm(&mut self, bytes: usize) -> Result<i64, String> {
        match bytes {
            1 => self.i8(),
            2 => Ok(i64::from(i16::from_le_bytes([self.u8()?, self.u8()?]))),
            8 => {
                let low = self.i32()? & 0xFFFF_FFFF;
                Ok(self.i32()? << 32 | low)
            }
            _ => self.i32(),
        }
    }

    /// The address so far behind what has been read.
    fn relative(&self, by: i64) -> u64 {
        (self.here + self.at as u64).wrapping_add_signed(by)
    }
}

/// The prefixes and the fields of `modrm` with the bits that extend them.
#[derive(Clone, Copy, Default)]
struct Bits {
    w: bool,
    r: u8,
    x: u8,
    b: u8,
    /// There is a REX prefix, so the byte registers 4 to 7 are the low bytes.
    rex: bool,
    operand: bool,
    rep: bool,
    repne: bool,
    /// Relative to a segment that belongs to the thread.
    segment: bool,
}

/// `modrm` with what follows. `after`: the bytes of the instruction behind that, for addresses relative to its end.
fn modrm(c: &mut Reader, p: Bits, after: usize) -> Result<(u8, Rm), String> {
    let m = c.u8()?;
    let (md, reg, rm) = (m >> 6, (m >> 3 & 7) | p.r << 3, m & 7);
    if md == 3 {
        return Ok((reg, Rm::R(rm | p.b << 3)));
    }
    let (mut base, mut index) = (Some(rm | p.b << 3), false);
    let mut address = Address { base: None, index: false, disp: 0 };
    if rm == 4 {
        let sib = c.u8()?;
        index = (sib >> 3 & 7) | p.x << 3 != 4;
        base = Some((sib & 7) | p.b << 3);
        if index {
            address.index = true;
        }
        if md == 0 && sib & 7 == 5 {
            address.disp = c.i32()?;
            base = None;
        }
    } else if md == 0 && rm == 5 {
        let d = c.i32()?;
        address.disp = c.relative(d + after as i64) as i64;
        return Ok((reg, Rm::M(address)));
    }
    address.disp += match md {
        1 => c.i8()?,
        2 => c.i32()?,
        _ => 0,
    };
    address.index = index || p.segment;
    address.base = base.map(|b| if b == RSP { SP } else { b });
    Ok((reg, Rm::M(address)))
}

/// The number of the index register in the `sib` byte, for what is read.
fn index_of(bytes: &[u8], at: usize, p: Bits) -> Option<Reg> {
    let m = *bytes.get(at)?;
    if m >> 6 == 3 || m & 7 != 4 {
        return None;
    }
    let i = (bytes.get(at + 1)? >> 3 & 7) | p.x << 3;
    (i != 4).then_some(i)
}

struct Decoder<'a, 's> {
    c: Reader<'a>,
    p: Bits,
    s: &'s mut Step,
}

impl Decoder<'_, '_> {
    fn modrm(&mut self, after: usize) -> Result<(u8, Rm), String> {
        if let Some(i) = index_of(self.c.bytes, self.c.at, self.p) {
            self.s.read(i);
            // The scale is in the upper bits of the byte behind this one.
            let shift = self.c.bytes[self.c.at + 1] >> 6;
            self.s.scaled = (!self.p.segment).then_some((i, shift));
            self.s.segment = None;
        }
        let (reg, rm) = modrm(&mut self.c, self.p, after)?;
        if let Rm::M(Address { base: Some(b), .. }) = rm {
            self.s.read(b);
        }
        Ok((reg, rm))
    }

    fn size(&self) -> u16 {
        match self.p {
            Bits { w: true, .. } => 8,
            Bits { operand: true, .. } => 2,
            _ => 4,
        }
    }

    /// Reads an operand of so many bytes.
    fn read(&mut self, rm: Rm, bytes: u16) {
        match rm {
            Rm::R(r) if bytes == 1 && !self.p.rex && r >= 4 => self.s.read(r - 4),
            Rm::R(RSP) => {}
            Rm::R(r) => self.s.read(r),
            Rm::M(a) => self.s.load = Some((a, bytes)),
        }
    }

    /// Writes one: 8 bytes, or what is left of the register is lost.
    fn write(&mut self, rm: Rm, bytes: u16, from: Item) -> Result<(), String> {
        match rm {
            Rm::R(RSP) if bytes != 1 || self.p.rex => match from {
                Item::Sum(SP, k) => self.s.sp = SpChange::Add(k),
                Item::Of(Slot::At(a)) => self.s.sp = SpChange::Load(a),
                _ => self.s.sp = SpChange::Unknown,
            },
            Rm::R(r) => {
                let r = if bytes == 1 && !self.p.rex && r >= 4 { r - 4 } else { r };
                if bytes < 4 {
                    self.s.shape = Shape::Low;
                }
                let whole = bytes == 8 || bytes == 4 && matches!(from, Item::Const(_));
                self.s.reg(r, if whole { from } else { Item::Unknown });
            }
            Rm::M(a) => {
                self.s.writes.push(crate::machine::Write { to: Slot::At(a), bytes, from });
            }
        }
        Ok(())
    }

    fn slot(rm: Rm) -> Item {
        match rm {
            Rm::R(RSP) => Item::Sum(SP, 0),
            Rm::R(r) => Item::Of(Slot::Reg(r, 0)),
            Rm::M(a) => Item::Of(Slot::At(a)),
        }
    }

    /// The instructions with one opcode byte.
    fn one(&mut self, op: u8) -> Result<(), String> {
        let bytes = if op & 1 == 0 { 1 } else { self.size() };
        match op {
            // add, or, adc, sbb, and, sub, xor, cmp
            0x00..=0x3F if op & 7 < 6 => {
                let (group, form) = (op >> 3, op & 7);
                if form >= 4 {
                    let k = self.c.imm(if form == 4 { 1 } else { self.size().min(4) as usize })?;
                    self.s.immediate = Some(k);
                    self.s.read(RAX);
                    self.s.against_zero = matches!(group, 1 | 4 | 6) && bytes == 8;
                    if group != 7 {
                        self.s.reg(RAX, Item::Unknown);
                    } else if bytes == 8 {
                        self.s.compared = Some((false, Item::Of(Slot::Reg(RAX, 0)), Item::Const(k as u64)));
                    }
                    return Ok(());
                }
                let (reg, rm) = self.modrm(0)?;
                let (to, from) = if form < 2 { (rm, Rm::R(reg)) } else { (Rm::R(reg), rm) };
                if let (6, Rm::R(x), Rm::R(y), true) = (group, to, from, form & 1 == 1) {
                    if x == y {
                        return self.write(to, bytes, Item::Const(0));
                    }
                }
                self.read(from, bytes);
                self.read(to, bytes);
                self.s.against_zero = matches!(group, 1 | 4 | 6) && bytes == 8;
                if let (0, Rm::R(x), Rm::R(y)) = (group, to, from) {
                    // A sum of two that are the same is a shift by 1.
                    self.s.immediate = (x == y).then_some(1);
                    if bytes == 8 && ![x, y].contains(&RSP) {
                        (self.s.sum, self.s.added) = (Some(Address { base: Some(x), index: true, disp: 0 }), Some((y, 0)));
                    }
                }
                if let (0, Rm::R(x), Rm::M(_), 8) = (group, to, from, bytes) {
                    self.s.onto = Some(x);
                }
                if group != 7 {
                    self.write(to, bytes, Item::Unknown)?;
                } else if bytes == 8 {
                    self.s.compared = Some((false, Self::slot(to), Self::slot(from)));
                }
                Ok(())
            }
            0x50..=0x57 => {
                let r = op & 7 | self.p.b << 3;
                self.s.read(r);
                self.push(Item::Of(Slot::Reg(r, 0)));
                Ok(())
            }
            0x58..=0x5F => {
                self.s.reg(op & 7 | self.p.b << 3, Item::Of(Slot::At(Address::based(SP, 0))));
                self.s.load = Some((Address::based(SP, 0), 8));
                self.s.sp = SpChange::Add(8);
                Ok(())
            }
            0x63 => {
                let (reg, rm) = self.modrm(0)?;
                self.read(rm, 4);
                self.s.extend = self.p.w.then_some(Extend::Sign);
                self.write(Rm::R(reg), 8, Item::Unknown)
            }
            0x69 | 0x6B => {
                let after = if op == 0x6B { 1 } else { self.size().min(4) as usize };
                let (reg, rm) = self.modrm(after)?;
                self.s.immediate = Some(self.c.imm(after)?);
                self.read(rm, self.size());
                self.write(Rm::R(reg), 8, Item::Unknown)
            }
            0x70..=0x7F => {
                let d = self.c.i8()?;
                self.s.not_zero = op == 0x75;
                self.s.over = over(op);
                self.s.flow = Flow::Branch(self.c.relative(d));
                Ok(())
            }
            0x80 | 0x81 | 0x83 => {
                let after = if op == 0x81 { self.size().min(4) as usize } else { 1 };
                let (group, rm) = self.modrm(after)?;
                let k = self.c.imm(after)?;
                self.s.immediate = Some(k);
                self.read(rm, bytes);
                self.s.against_zero = matches!(group & 7, 1 | 4 | 6) && bytes == 8;
                let from = match (group & 7, rm) {
                    (7, _) => {
                        self.s.compared = (bytes == 8).then(|| (false, Self::slot(rm), Item::Const(k as u64)));
                        return Ok(());
                    }
                    (4, Rm::R(RSP)) if bytes == 8 && k < 0 && (-k).count_ones() == 1 => {
                        self.s.sp = SpChange::Align(-k);
                        return Ok(());
                    }
                    (0 | 5, Rm::R(r)) if bytes == 8 => Item::Sum(if r == RSP { SP } else { r }, if group & 7 == 0 { k } else { -k }),
                    // `or` with 0 leaves what is there.
                    (1, Rm::M(_)) if k == 0 => Self::slot(rm),
                    _ => Item::Unknown,
                };
                self.write(rm, bytes, from)
            }
            0x84 | 0x85 => {
                let (reg, rm) = self.modrm(0)?;
                self.read(Rm::R(reg), bytes);
                self.read(rm, bytes);
                self.s.compared = (bytes == 8).then(|| (true, Self::slot(rm), Self::slot(Rm::R(reg))));
                self.s.zero = true;
                Ok(())
            }
            0x86 | 0x87 => {
                let (reg, rm) = self.modrm(0)?;
                self.read(Rm::R(reg), bytes);
                self.read(rm, bytes);
                let (x, y) = (Self::slot(Rm::R(reg)), Self::slot(rm));
                self.write(rm, bytes, x)?;
                self.write(Rm::R(reg), bytes, y)
            }
            0x88 | 0x89 => {
                let (reg, rm) = self.modrm(0)?;
                self.read(Rm::R(reg), bytes);
                self.write(rm, bytes, if bytes == 8 { Self::slot(Rm::R(reg)) } else { Item::Unknown })
            }
            0x8A | 0x8B => {
                let (reg, rm) = self.modrm(0)?;
                self.read(rm, bytes);
                self.s.extend = (bytes == 4).then_some(Extend::Zero);
                self.write(Rm::R(reg), bytes, if bytes == 8 { Self::slot(rm) } else { Item::Unknown })
            }
            0x8D => {
                let (reg, rm) = self.modrm(0)?;
                let Rm::M(a) = rm else { return Err("`lea` of a register".into()) };
                self.s.immediate = Some(a.disp);
                if self.p.w && !self.p.segment {
                    (self.s.sum, self.s.added) = (Some(a), self.s.scaled);
                }
                let from = match a.base {
                    _ if a.index || !self.p.w => Item::Unknown,
                    Some(b) => Item::Sum(b, a.disp),
                    None => Item::Const(a.disp as u64),
                };
                self.write(Rm::R(reg), 8, from)
            }
            0x8F => {
                // Its address is that after the stack pointer has moved.
                let (_, rm) = self.modrm(0)?;
                let rm = match rm {
                    Rm::M(a) if a.base == Some(SP) => Rm::M(a.plus(8)),
                    other => other,
                };
                self.s.load = Some((Address::based(SP, 0), 8));
                self.write(rm, 8, Item::Of(Slot::At(Address::based(SP, 0))))?;
                self.s.sp = SpChange::Add(8);
                Ok(())
            }
            0x90 => Ok(()),
            0x98 => {
                self.s.read(RAX);
                self.s.reg(RAX, Item::Unknown);
                Ok(())
            }
            0x99 => {
                self.s.widens = self.p.w;
                self.s.read(RAX);
                self.s.reg(RDX, Item::Unknown);
                Ok(())
            }
            // `rep movs`, `rep stos`: not on the stack of a function
            0xA4 | 0xA5 | 0xAA | 0xAB if self.p.rep => {
                let moves = op < 0xA8;
                for r in [RCX, RDI, if moves { RSI } else { RAX }] {
                    self.s.read(r);
                }
                for r in [RCX, RDI].into_iter().chain(moves.then_some(RSI)) {
                    self.s.reg(r, Item::Unknown);
                }
                Ok(())
            }
            0xA8 | 0xA9 => {
                self.s.immediate = Some(self.c.imm(if op == 0xA8 { 1 } else { self.size().min(4) as usize })?);
                self.s.read(RAX);
                Ok(())
            }
            0xB0..=0xBF => {
                let r = op & 7 | self.p.b << 3;
                let bytes = if op < 0xB8 { 1 } else { self.size() };
                let k = self.c.imm(bytes as usize)?;
                self.write(Rm::R(r), bytes, Item::Const(if bytes == 4 { k as u32 as u64 } else { k as u64 }))
            }
            0xC0 | 0xC1 | 0xD0..=0xD3 => {
                let after = usize::from(op < 0xD0);
                let (_, rm) = self.modrm(after)?;
                self.s.immediate = match op {
                    0xC0 | 0xC1 => Some(self.c.imm(1)?),
                    0xD0 | 0xD1 => Some(1),
                    _ => None,
                };
                if op >= 0xD2 {
                    self.s.read(RCX);
                }
                self.read(rm, bytes);
                self.write(rm, bytes, Item::Unknown)
            }
            0xC3 => {
                self.s.flow = Flow::Ret;
                Ok(())
            }
            0xC6 | 0xC7 => {
                let after = if op == 0xC6 { 1 } else { self.size().min(4) as usize };
                let (_, rm) = self.modrm(after)?;
                let k = self.c.imm(after)?;
                self.write(rm, bytes, Item::Const(if bytes == 4 { k as u32 as u64 } else { k as u64 }))
            }
            0xCC => {
                self.s.flow = Flow::Stop;
                Ok(())
            }
            0xE8 | 0xE9 => {
                let d = self.c.i32()?;
                let to = self.c.relative(d);
                self.s.flow = if op == 0xE8 { Flow::Call(to) } else { Flow::Jump(to) };
                Ok(())
            }
            0xEB => {
                let d = self.c.i8()?;
                self.s.flow = Flow::Jump(self.c.relative(d));
                Ok(())
            }
            0xF6 | 0xF7 => {
                // Only the test has an immediate, and only its number says so.
                let group = *self.c.bytes.get(self.c.at).ok_or("the code ends within an instruction")? >> 3 & 7;
                let after = match (group, op) {
                    (0 | 1, 0xF6) => 1,
                    (0 | 1, _) => self.size().min(4) as usize,
                    _ => 0,
                };
                let (_, rm) = self.modrm(after)?;
                self.s.immediate = if after > 0 { Some(self.c.imm(after)?) } else { None };
                self.read(rm, bytes);
                match group {
                    0 | 1 => {
                        let k = self.s.immediate.unwrap_or(0);
                        // The bits above those of a smaller operand count for nothing.
                        let mask = if bytes == 8 { k as u64 } else { k as u64 & ((1 << (8 * bytes)) - 1) };
                        let low = bytes > 1 || self.p.rex || matches!(rm, Rm::R(0..=3));
                        self.s.compared = (low && matches!(rm, Rm::R(_)) || bytes == 8).then(|| (true, Self::slot(rm), Item::Const(mask)));
                        Ok(())
                    }
                    2 | 3 => {
                        self.s.zero = group == 3;
                        self.write(rm, bytes, Item::Unknown)
                    }
                    _ => {
                        self.s.read(RAX);
                        if group >= 6 {
                            self.s.read(RDX);
                            // What is divided is there, and nothing divides a number by a part of itself.
                            if matches!(rm, Rm::R(RAX | RDX)) {
                                return Err("it divides by a register that holds what is divided".into());
                            }
                            self.s.divides = group == 7;
                        }
                        self.s.reg(RAX, Item::Unknown);
                        self.s.reg(RDX, Item::Unknown);
                        Ok(())
                    }
                }
            }
            0xFE | 0xFF => {
                let (group, rm) = self.modrm(0)?;
                match (group & 7, rm) {
                    (0 | 1, _) => {
                        self.s.immediate = Some(1);
                        self.read(rm, bytes);
                        self.write(rm, bytes, Item::Unknown)
                    }
                    (2, _) if op == 0xFF => {
                        self.read(rm, 8);
                        self.s.flow = Flow::CallTo(if let Rm::R(r) = rm { Some(r) } else { None });
                        Ok(())
                    }
                    (4, Rm::R(r)) if op == 0xFF => {
                        self.s.read(r);
                        self.s.flow = Flow::JumpTo(r);
                        Ok(())
                    }
                    // `jmp [index * 8 + table]`
                    (4, Rm::M(a)) if op == 0xFF && a.base.is_none() && a.index => {
                        let index = self.s.reads.trailing_zeros() as Reg;
                        self.s.flow = Flow::Table(a.disp as u64, index);
                        Ok(())
                    }
                    (6, _) if op == 0xFF => {
                        self.read(rm, 8);
                        self.push(Self::slot(rm));
                        Ok(())
                    }
                    _ => Err(self.unknown(op)),
                }
            }
            _ => Err(self.unknown(op)),
        }
    }

    fn push(&mut self, from: Item) {
        self.s.write(Slot::At(Address::based(SP, -8)), from);
        self.s.sp = SpChange::Add(-8);
    }

    fn unknown(&self, op: u8) -> String {
        format!("no instruction the validator knows: {op:02x} in {:02x?}", &self.c.bytes[..self.c.bytes.len().min(12)])
    }

    /// The instructions behind `0F`.
    fn two(&mut self) -> Result<(), String> {
        let op = self.c.u8()?;
        let size = self.size();
        match op {
            0x05 => {
                [RAX, RDI, RSI, RDX, 10, 8, 9].into_iter().for_each(|r| self.s.read(r));
                [RAX, RCX, R11].into_iter().for_each(|r| self.s.reg(r, Item::Unknown));
                Ok(())
            }
            0x0B => {
                self.s.flow = Flow::Stop;
                Ok(())
            }
            // `xgetbv`
            0x01 => {
                self.c.u8()?;
                [RAX, RDX].into_iter().for_each(|r| self.s.reg(r, Item::Unknown));
                Ok(())
            }
            0x1F => self.modrm(0).map(|_| ()),
            0x31 | 0xA2 => {
                let all: &[Reg] = if op == 0x31 { &[RAX, RDX] } else { &[RAX, RBX, RCX, RDX] };
                all.iter().for_each(|r| self.s.reg(*r, Item::Unknown));
                Ok(())
            }
            0x40..=0x4F => {
                let (reg, rm) = self.modrm(0)?;
                self.s.read(reg);
                self.read(rm, size);
                self.s.picks = (size == 8).then(|| (Self::slot(rm), Self::slot(Rm::R(reg))));
                self.write(Rm::R(reg), 8, Item::Unknown)
            }
            0x80..=0x8F => {
                let d = self.c.i32()?;
                self.s.not_zero = op == 0x85;
                self.s.over = over(op);
                self.s.flow = Flow::Branch(self.c.relative(d));
                Ok(())
            }
            0x90..=0x9F => {
                let (_, rm) = self.modrm(0)?;
                self.write(rm, 1, Item::Unknown)
            }
            // `bt`
            0xA3 => {
                let (reg, rm) = self.modrm(0)?;
                self.s.read(reg);
                self.read(rm, size);
                Ok(())
            }
            // `ldmxcsr` and `stmxcsr` for the control word of the floats, and `lfence`, `mfence` and `sfence`.
            0xAE => match self.modrm(0)? {
                _ if self.p.operand || self.p.rep || self.p.repne => Err(self.unknown(op)),
                (2, rm @ Rm::M(_)) => {
                    self.read(rm, 4);
                    Ok(())
                }
                (3, rm @ Rm::M(_)) => self.write(rm, 4, Item::Unknown),
                (5..=7, Rm::R(_)) => Ok(()),
                _ => Err(self.unknown(op)),
            },
            // `imul`, `bsf`, `bsr`, `tzcnt`
            0xAF | 0xBC | 0xBD => {
                let (reg, rm) = self.modrm(0)?;
                if op == 0xAF {
                    self.s.read(reg);
                }
                self.read(rm, size);
                self.write(Rm::R(reg), 8, Item::Unknown)
            }
            // `cmpxchg`, `xadd`
            0xB0 | 0xB1 | 0xC0 | 0xC1 => {
                let bytes = if op & 1 == 0 { 1 } else { size };
                let (reg, rm) = self.modrm(0)?;
                self.read(Rm::R(reg), bytes);
                self.read(rm, bytes);
                self.write(rm, bytes, Item::Unknown)?;
                if op < 0xC0 {
                    self.s.read(RAX);
                    self.s.reg(RAX, Item::Unknown);
                    return Ok(());
                }
                self.write(Rm::R(reg), bytes, Item::Unknown)
            }
            0xB6 | 0xB7 | 0xBE | 0xBF => {
                let (reg, rm) = self.modrm(0)?;
                self.read(rm, 1 + u16::from(op & 1));
                self.s.extend = match op {
                    0xB6 | 0xB7 => Some(Extend::Zero),
                    _ => self.p.w.then_some(Extend::Sign),
                };
                self.write(Rm::R(reg), 8, Item::Unknown)
            }
            _ => {
                let pp = match self.p {
                    Bits { rep: true, .. } => 2,
                    Bits { repne: true, .. } => 3,
                    Bits { operand: true, .. } => 1,
                    _ => 0,
                };
                self.vector(op, Vex { pp, map: 1, v: 0, wide: false, legacy: true })
            }
        }
    }

    /// Reads words of a register for floats, or of memory.
    fn wide_read(&mut self, rm: Rm, bytes: u16) {
        match rm {
            Rm::R(r) => self.s.read(XMM + r),
            Rm::M(a) => self.s.load = Some((a, bytes)),
        }
    }

    /// `d`, all its words, are what `from` says; with VEX the rest of the register is 0.
    fn wide_write(&mut self, d: u8, x: Vex, from: impl Fn(u8) -> Item) {
        for lane in 0..if x.wide { 4 } else { 2 } {
            self.s.write(Slot::Reg(XMM + d, lane), from(lane));
        }
        if !x.legacy && !x.wide {
            (2..4).for_each(|lane| self.s.write(Slot::Reg(XMM + d, lane), Item::Const(0)));
        }
    }

    /// The instructions on the registers for floats, with and without VEX.
    fn vector(&mut self, op: u8, x: Vex) -> Result<(), String> {
        let all: u16 = if x.wide { 32 } else { 16 };
        let of = |rm: Rm| {
            move |lane: u8| match rm {
                Rm::R(r) => Item::Of(Slot::Reg(XMM + r, lane)),
                Rm::M(a) => Item::Of(Slot::At(a.plus(8 * i64::from(lane)))),
            }
        };
        let one = |bytes: u16, pp: u8| match pp {
            2 => 4,
            3 => 8,
            _ => bytes,
        };
        if x.map == 3 {
            let (reg, rm) = self.modrm(1)?;
            let k = self.c.u8()?;
            // Out of a register: the operand that may be in memory is written.
            if matches!(op, 0x14..=0x17 | 0x19 | 0x39) {
                self.s.read(XMM + reg);
                match rm {
                    Rm::R(r) if matches!(op, 0x19 | 0x39) => self.wide_write(r, Vex { wide: false, ..x }, |_| Item::Unknown),
                    Rm::R(r) => self.s.reg(r, Item::Unknown),
                    Rm::M(a) => {
                        let bytes = if matches!(op, 0x19 | 0x39) { 16 } else { 8 };
                        self.s.writes.push(crate::machine::Write { to: Slot::At(a), bytes, from: Item::Unknown });
                    }
                }
                return Ok(());
            }
            self.wide_read(rm, all);
            // `vpermq`, `vpermpd` and the shuffles of one operand have no second one.
            if !matches!(op, 0x00 | 0x01 | 0x04 | 0x05 | 0x08 | 0x09) {
                self.s.read(XMM + x.v);
            }
            if matches!(op, 0x4A..=0x4C) {
                self.s.read(XMM + (k >> 4));
            }
            self.wide_write(reg, x, |_| Item::Unknown);
            return Ok(());
        }
        if x.map == 2 {
            let (reg, rm) = self.modrm(0)?;
            let bytes = match op {
                0x78 => 1,
                0x79 => 2,
                0x18 | 0x58 => 4,
                0x19 | 0x59 => 8,
                0x1A | 0x5A => 16,
                0x20 | 0x23 | 0x25 | 0x30 | 0x33 | 0x35 => all / 2,
                0x21 | 0x24 | 0x31 | 0x34 => all / 4,
                0x22 | 0x32 => all / 8,
                _ => all,
            };
            self.wide_read(rm, bytes);
            // Copies of one lane, and wider numbers from narrower ones.
            if !matches!(op, 0x18..=0x1E | 0x20..=0x25 | 0x30..=0x35 | 0x58..=0x5A | 0x78 | 0x79) {
                self.s.read(XMM + x.v);
            }
            self.wide_write(reg, x, |_| Item::Unknown);
            return Ok(());
        }
        if op == 0x77 {
            // `vzeroupper`
            if x.legacy || x.wide {
                return Err(self.unknown(op));
            }
            // Written by the caller of this: a step has room for a few words only.
            return Ok(());
        }
        let after = usize::from(matches!(op, 0x70..=0x73 | 0xC2 | 0xC4..=0xC6));
        let (reg, rm) = self.modrm(after)?;
        self.c.at += after;
        // `movss`, `cvtss2sd` and `cvtsd2ss`, and what else computes with one number of 32 bits.
        if matches!((op, x.pp), (0x10 | 0x5A, 2)) {
            self.s.extend = Some(Extend::Single);
        }
        if matches!((op, x.pp), (0x10 | 0x2A | 0x51..=0x59 | 0x5C..=0x5F, 2) | (0x5A, 3)) {
            self.s.shape = Shape::Single;
        }
        match op {
            // Moves of whole registers, and of one number: from memory that clears the rest.
            0x10 | 0x28 | 0x6F if !matches!(x.pp, 2 | 3) || op == 0x6F => {
                self.wide_read(rm, all);
                self.wide_write(reg, x, of(rm));
            }
            0x10 => {
                self.wide_read(rm, one(all, x.pp));
                let whole = x.pp == 3;
                match rm {
                    Rm::M(_) => self.wide_write(reg, x, |lane| {
                        if lane > 0 {
                            Item::Const(0)
                        } else if whole {
                            of(rm)(0)
                        } else {
                            Item::Unknown
                        }
                    }),
                    Rm::R(_) => self.s.write(Slot::Reg(XMM + reg, 0), if whole { of(rm)(0) } else { Item::Unknown }),
                }
            }
            0x11 | 0x29 | 0x2B | 0x7F | 0xE7 if !matches!(x.pp, 2 | 3) || op == 0x7F => {
                self.s.read(XMM + reg);
                match rm {
                    Rm::M(a) => {
                        for lane in 0..if x.wide { 4 } else { 2 } {
                            self.s.write(Slot::At(a.plus(8 * i64::from(lane))), of(Rm::R(reg))(lane));
                        }
                    }
                    Rm::R(r) => self.wide_write(r, x, of(Rm::R(reg))),
                }
            }
            0x11 | 0x13 | 0x17 | 0xD6 => {
                self.s.read(XMM + reg);
                let (bytes, lane) = if (op, x.pp) == (0x11, 2) { (4, 0) } else { (8, u8::from(op == 0x17)) };
                let from = if bytes == 8 { of(Rm::R(reg))(lane) } else { Item::Unknown };
                match (rm, op) {
                    (Rm::M(a), _) => self.s.writes.push(crate::machine::Write { to: Slot::At(a), bytes, from }),
                    (Rm::R(r), 0xD6) => self.wide_write(r, x, |lane| if lane == 0 { from } else { Item::Const(0) }),
                    (Rm::R(r), _) => self.s.write(Slot::Reg(XMM + r, 0), from),
                }
            }
            // From a general register or memory.
            0x6E | 0x2A => {
                self.read(rm, if self.p.w { 8 } else { 4 });
                if op == 0x2A {
                    self.wide_write(reg, x, |_| Item::Unknown);
                } else {
                    let from = if self.p.w { Self::slot(rm) } else { Item::Unknown };
                    self.wide_write(reg, x, |lane| if lane == 0 { from } else { Item::Const(0) });
                }
            }
            0x7E if x.pp == 2 => {
                self.wide_read(rm, 8);
                self.wide_write(reg, x, |lane| if lane == 0 { of(rm)(0) } else { Item::Const(0) });
            }
            0x7E => {
                self.s.read(XMM + reg);
                let bytes = if self.p.w { 8 } else { 4 };
                self.write(rm, bytes, if self.p.w { of(Rm::R(reg))(0) } else { Item::Unknown })?;
            }
            // To a general register.
            0x2C | 0x2D | 0x50 | 0xD7 | 0xC5 => {
                self.wide_read(rm, one(all, x.pp));
                self.s.reg(reg, Item::Unknown);
            }
            0x2E | 0x2F => {
                self.s.read(XMM + reg);
                self.wide_read(rm, if x.pp == 1 { 8 } else { 4 });
            }
            // Shifts by a constant: with VEX the result has a register of its own.
            0x71..=0x73 => {
                let Rm::R(r) = rm else { return Err(self.unknown(op)) };
                self.s.immediate = self.c.bytes.get(self.c.at - 1).map(|k| i64::from(*k));
                self.s.read(XMM + r);
                self.wide_write(if x.legacy { r } else { x.v }, x, |_| Item::Unknown);
            }
            0x57 | 0xEF => {
                let first = if x.legacy { reg } else { x.v };
                match rm {
                    Rm::R(r) if r == first => self.wide_write(reg, x, |_| Item::Const(0)),
                    Rm::R(r) => {
                        self.s.read(XMM + first);
                        self.s.read(XMM + r);
                        self.wide_write(reg, x, |lane| Item::Xor(Slot::Reg(XMM + first, lane), Slot::Reg(XMM + r, lane)));
                    }
                    Rm::M(_) => {
                        self.s.read(XMM + first);
                        self.wide_read(rm, all);
                        self.wide_write(reg, x, |_| Item::Unknown);
                    }
                }
            }
            0x12 | 0x14..=0x16 | 0x51..=0x6D | 0x70 | 0x74..=0x76 | 0x7C | 0x7D | 0xC2 | 0xC4 | 0xC6 | 0xD0..=0xFE => {
                // One operand: roots, conversions, copies and orders of lanes.
                let alone = matches!((op, x.pp), (0x51..=0x53, 0 | 1) | (0x5A, 0 | 1) | (0x5B | 0x70 | 0xE6, _) | (0x12 | 0x16, 2 | 3));
                let same = matches!(rm, Rm::R(r) if r == if x.legacy { reg } else { x.v }) && matches!(op, 0x74..=0x76);
                if same {
                    self.wide_write(reg, x, |_| Item::Const(u64::MAX));
                    return Ok(());
                }
                if op == 0xC4 {
                    self.read(rm, 2);
                } else {
                    let narrow = matches!(op, 0x12 | 0x16) || matches!(op, 0x51..=0x5F) && matches!(x.pp, 2 | 3) || op == 0x5A && x.pp == 0;
                    self.wide_read(rm, if narrow { one(8, x.pp).max(if op == 0x12 { 8 } else { 4 }) } else { all });
                }
                // What such an instruction leaves of its result counts as read, but for scalars that take one operand: they
                // compute the lowest number only, and what is above it is that of some register or other.
                if !alone && !(matches!(op, 0x51 | 0x5A) && matches!(x.pp, 2 | 3)) {
                    self.s.read(XMM + if x.legacy { reg } else { x.v });
                }
                self.wide_write(reg, x, |_| Item::Unknown);
            }
            _ => return Err(self.unknown(op)),
        }
        Ok(())
    }

    fn vex(&mut self, long: bool) -> Result<(), String> {
        let first = self.c.u8()?;
        let not = |b: u8, at: u8| (b >> at & 1) ^ 1;
        self.p.r = not(first, 7);
        self.p.rex = true;
        let (last, map) = if long {
            (self.p.x, self.p.b) = (not(first, 6), not(first, 5));
            let last = self.c.u8()?;
            self.p.w = last >> 7 == 1;
            (last, first & 31)
        } else {
            (first, 1)
        };
        let x = Vex { pp: last & 3, map, v: !(last >> 3) & 15, wide: last >> 2 & 1 == 1, legacy: false };
        let op = self.c.u8()?;
        if !(1..=3).contains(&map) {
            return Err(self.unknown(op));
        }
        self.vector(op, x)
    }
}

/// What the VEX prefix says, or for an instruction without one the prefixes that stand for it.
#[derive(Clone, Copy, Debug)]
struct Vex {
    /// 0: none, 1: 66, 2: F3, 3: F2.
    pp: u8,
    /// The table: 1: 0F, 2: 0F 38, 3: 0F 3A.
    map: u8,
    /// The first of two sources.
    v: u8,
    wide: bool,
    legacy: bool,
}

/// Whether the instruction clears the upper halves of all registers for floats (`vzeroupper`).
pub(crate) fn clears_upper(bytes: &[u8]) -> bool {
    bytes.starts_with(&[0xC5, 0xF8, 0x77])
}

/// What the last four bits of a conditional jump and its like ask of the flags.
fn outcome(op: u8) -> Option<Is> {
    Some(match op & 15 {
        2 => Is::Below,
        3 => Is::AboveOrSame,
        4 => Is::Same,
        5 => Is::Different,
        6 => Is::BelowOrSame,
        7 => Is::Above,
        12 => Is::Less,
        13 => Is::MoreOrSame,
        14 => Is::LessOrSame,
        15 => Is::More,
        _ => return None,
    })
}

/// What an instruction with one opcode byte does with the flags. `group`: the number in the byte behind that, which
/// says more for some.
fn flags_of_one(op: u8, group: u8) -> (Flags, bool) {
    // add, or, adc, sbb, and, sub, xor, cmp
    let sums = |group: u8| match group {
        2 | 3 => (Flags::Lose, true),
        0 | 5 => (Flags::Lose, false),
        _ => (Flags::Compare, false),
    };
    match op {
        0x00..=0x3F => sums(op >> 3),
        0x80 | 0x81 | 0x83 => sums(group),
        0x70..=0x7F => (Flags::Keep, true),
        0x84 | 0x85 | 0xA8 | 0xA9 => (Flags::Compare, false),
        0xF6 | 0xF7 if group < 2 => (Flags::Compare, false),
        0xF6 | 0xF7 if group == 2 => (Flags::Keep, false),
        0xFE | 0xFF if group > 1 => (Flags::Keep, false),
        0x69 | 0x6B | 0xC0 | 0xC1 | 0xD0..=0xD3 | 0xF6 | 0xF7 | 0xFE | 0xFF => (Flags::Lose, false),
        _ => (Flags::Keep, false),
    }
}

/// The same for those behind `0F`.
fn flags_of_two(op: u8) -> (Flags, bool) {
    match op {
        0x40..=0x4F | 0x80..=0x9F => (Flags::Keep, true),
        0x2E | 0x2F => (Flags::Compare, false),
        0x05 | 0x38 | 0x3A | 0xA2 | 0xA3 | 0xAF | 0xB0 | 0xB1 | 0xBA..=0xBD | 0xC0 | 0xC1 => (Flags::Lose, false),
        _ => (Flags::Keep, false),
    }
}

/// Whether a conditional jump asks for an overflow or, `false`, for none.
fn over(op: u8) -> Option<bool> {
    Some(op & 15).filter(|c| *c < 2).map(|c| c == 0)
}

/// Reads the instruction at the start of `bytes`, whose address is `here`. `gs`: addresses relative to that segment are
/// those in the memory of the program.
pub(crate) fn decode(bytes: &[u8], here: u64, gs: bool, s: &mut Step) -> Result<(), String> {
    s.clear();
    let mut d = Decoder { c: Reader { bytes, at: 0, here }, p: Bits::default(), s };
    let op = loop {
        match d.c.u8()? {
            0x66 => d.p.operand = true,
            0xF3 => d.p.rep = true,
            0xF2 => d.p.repne = true,
            0x65 if gs => d.s.gs = true,
            b @ (0x64 | 0x65) => {
                d.p.segment = true;
                d.s.segment = Some(if b == 0x64 { Segment::Fs } else { Segment::Gs });
            }
            0xF0 => {}
            b @ 0x40..=0x4F => {
                (d.p.w, d.p.r, d.p.x, d.p.b, d.p.rex) = (b & 8 != 0, b >> 2 & 1, b >> 1 & 1, b & 1, true);
                break d.c.u8()?;
            }
            b => break b,
        }
    };
    let from = d.c.at;
    match op {
        0x0F => d.two()?,
        0xC4 | 0xC5 => d.vex(op == 0xC4)?,
        _ => d.one(op)?,
    }
    let behind = |k: usize| bytes.get(from + k).copied().unwrap_or(0);
    (d.s.flags, d.s.tests) = match op {
        0x0F => flags_of_two(behind(0)),
        // The opcode is behind one byte more, or two.
        0xC4 | 0xC5 => (if matches!(behind(if op == 0xC4 { 2 } else { 1 }), 0x2E | 0x2F) { Flags::Compare } else { Flags::Keep }, false),
        _ => flags_of_one(op, behind(0) >> 3 & 7),
    };
    let code = match op {
        0x70..=0x7F => Some(op),
        0x0F if matches!(behind(0), 0x40..=0x4F | 0x80..=0x9F) => Some(behind(0)),
        _ => None,
    };
    d.s.when = code.and_then(outcome);
    // `setcc`
    if op == 0x0F && matches!(behind(0), 0x90..=0x9F) {
        d.s.picks = Some((Item::Const(1), Item::Const(0)));
    }
    let len = d.c.at as u64;
    s.len = len;
    Ok(())
}
