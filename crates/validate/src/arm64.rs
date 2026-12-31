//! What an instruction of ARM64 does, from its word. As in `x86.rs`: moves exactly, of everything else what it reads
//! and overwrites, and nothing that the compiler never makes.

use crate::machine::{Address, Flags, Flow, How, Item, Reg, Shape, Slot, SpChange, Step, Write, SP};
use crate::work::{self, Works};
use crate::{Extend, Is};

/// The first register for floats.
pub(crate) const V: Reg = 32;
/// The return address.
pub(crate) const LR: Reg = 30;

/// `n` bits of `w` from bit `at` on.
pub(crate) fn bits(w: u32, at: u32, n: u32) -> u32 {
    w >> at & ((1 << n) - 1)
}

/// The same with a sign.
pub(crate) fn offset(w: u32, at: u32, n: u32) -> i64 {
    i64::from((bits(w, at, n) << (32 - n)) as i32 >> (32 - n))
}

/// A general register as an operand: number 31 is 0.
fn general(r: u32) -> Item {
    if r == 31 {
        Item::Const(0)
    } else {
        Item::Of(Slot::Reg(r as Reg, 0))
    }
}

/// What a condition asks of the flags.
fn outcome(code: u32) -> Option<Is> {
    Some(match code {
        0 => Is::Same,
        1 => Is::Different,
        2 => Is::AboveOrSame,
        3 => Is::Below,
        8 => Is::Above,
        9 => Is::BelowOrSame,
        10 => Is::MoreOrSame,
        11 => Is::Less,
        12 => Is::More,
        13 => Is::LessOrSame,
        _ => return None,
    })
}

/// The constant of `and`, `orr` and `eor`.
pub(crate) fn bitmask(w: u32) -> Option<u64> {
    let (n, immr, imms) = (bits(w, 22, 1), bits(w, 16, 6), bits(w, 10, 6));
    let len = 31 - (n << 6 | !imms & 63).leading_zeros().min(31);
    let size = 1u32 << len;
    let (s, r) = (imms & (size - 1), immr & (size - 1));
    if len == 0 || s == size - 1 {
        return None;
    }
    let one = if s == 63 { u64::MAX } else { (1u64 << (s + 1)) - 1 };
    let whole = if size == 64 { u64::MAX } else { (1u64 << size) - 1 };
    let turned = if r == 0 { one } else { (one >> r | one << (size - r)) & whole };
    Some((0..64 / size).fold(0, |m, k| m | turned << (k * size)))
}

/// The number that 8 bits stand for in `fmov`.
pub(crate) fn constant(k: u32) -> u64 {
    let (sign, b, low) = (u64::from(k >> 7), k >> 6 & 1, u64::from(k & 0x3F));
    let exponent = if b == 1 { 0x0FF } else { 0x100 };
    sign << 63 | exponent << 54 | low << 48
}

/// The constant of `movi`, `mvni` and `fmov` of a vector, in each half.
pub(crate) fn modified(w: u32) -> Option<u64> {
    let (op, mode) = (bits(w, 29, 1), bits(w, 12, 4));
    let k = bits(w, 16, 3) << 5 | bits(w, 5, 5);
    let twice = |x: u32| u64::from(x) << 32 | u64::from(x);
    let x = match mode {
        // `orr` and `bic` have odd numbers here.
        0 | 2 | 4 | 6 => twice(k << (4 * mode)),
        8 | 10 => twice((k << (4 * (mode - 8))) * 0x0001_0001),
        12 | 13 => twice(if mode == 12 { k << 8 | 0xFF } else { k << 16 | 0xFFFF }),
        14 if op == 0 => return Some(u64::from(k) * 0x0101_0101_0101_0101),
        14 => return Some((0..8).filter(|i| k >> i & 1 == 1).fold(0, |m, i| m | 0xFF << (8 * i))),
        15 if op == 1 => return Some(constant(k)),
        15 => {
            let (sign, b, low) = (k >> 7, k >> 6 & 1, k & 0x3F);
            return Some(twice(sign << 31 | if b == 1 { 0x1F } else { 0x20 } << 25 | low << 19));
        }
        _ => return None,
    };
    Some(if op == 1 { !x } else { x })
}

struct Decoder<'s> {
    w: u32,
    here: u64,
    s: &'s mut Step,
}

impl Decoder<'_> {
    fn field(&self, at: u32) -> u32 {
        bits(self.w, at, 5)
    }

    fn read(&mut self, r: u32) {
        if r != 31 {
            self.s.read(r as Reg);
        } else {
            self.s.zero = true;
        }
    }

    fn read_v(&mut self, r: u32) {
        self.s.read(V + r as Reg);
    }

    fn write(&mut self, r: u32, from: Item) {
        if r != 31 {
            self.s.reg(r as Reg, from);
        }
    }

    /// A register for floats, whose upper half becomes 0 or something else.
    fn write_v(&mut self, r: u32, low: Item, high: Item) {
        self.s.write(Slot::Reg(V + r as Reg, 0), low);
        self.s.write(Slot::Reg(V + r as Reg, 1), high);
    }

    fn relative(&self, words: i64) -> u64 {
        self.here.wrapping_add_signed(4 * words)
    }

    fn base(&mut self, n: u32) -> Reg {
        if n == 31 {
            SP
        } else {
            self.read(n);
            n as Reg
        }
    }

    fn unknown(&self) -> String {
        format!("no instruction the validator knows: {:08x}", self.w)
    }

    /// The registers `d`, `n`, and their kind of `add` and `sub` with a constant.
    fn immediate(&mut self) -> Result<(), String> {
        let (w, d, n) = (self.w, self.field(0), self.field(5));
        let whole = w >> 31 == 1;
        match bits(w, 23, 6) {
            0x20 | 0x21 => {
                let k = offset(w, 5, 19) << 2 | i64::from(bits(w, 29, 2));
                let at = if whole { (self.here & !0xFFF).wrapping_add_signed(k << 12) } else { self.here.wrapping_add_signed(k) };
                self.write(d, Item::Const(at));
            }
            0x22 => {
                let k = i64::from(bits(w, 10, 12)) << (12 * bits(w, 22, 1));
                let k = if bits(w, 30, 1) == 1 { -k } else { k };
                self.s.immediate = Some(k);
                self.s.work = pick(bits(w, 30, 1) == 1, work::SUB, work::ADD) | word(whole);
                let base = self.base(n);
                let from = if whole { Item::Sum(base, k) } else { Item::Unknown };
                match (d, bits(w, 29, 1)) {
                    // Adding a constant compares with minus that, but for 0.
                    (31, 1) if whole && base != SP && (k != 0 || bits(w, 30, 1) == 1) => {
                        self.s.compared = Some((How::Whole, general(n), Item::Const(k.wrapping_neg() as u64)));
                    }
                    (31, 1) => {}
                    (31, _) => self.s.sp = if base == SP && whole { SpChange::Add(k) } else { SpChange::Unknown },
                    _ => self.write(d, from),
                }
            }
            0x24 => {
                if bitmask(w).is_none() || !whole && bits(w, 22, 1) == 1 {
                    return Err(self.unknown());
                }
                self.read(n);
                self.s.immediate = bitmask(w).map(|k| k as i64);
                let op = bits(w, 29, 2);
                self.s.work = [work::AND, work::OR, work::XOR, work::AND][op as usize] | word(whole);
                let from = if op == 1 && n == 31 && whole { bitmask(w).map_or(Item::Unknown, Item::Const) } else { Item::Unknown };
                match (d, op) {
                    (31, 3) => self.s.compared = bitmask(w).filter(|_| whole).map(|k| (How::Bits, general(n), Item::Const(k))),
                    (31, _) => self.s.sp = SpChange::Unknown,
                    _ => self.write(d, from),
                }
            }
            0x25 => {
                if !whole && bits(w, 21, 2) > 1 || bits(w, 29, 2) == 1 {
                    return Err(self.unknown());
                }
                let (k, at) = (bits(w, 5, 16) as u16, 16 * bits(w, 21, 2) as u8);
                let from = match bits(w, 29, 2) {
                    _ if !whole => Item::Unknown,
                    0 => Item::Const(!(u64::from(k) << at)),
                    2 => Item::Const(u64::from(k) << at),
                    3 => Item::Insert(d as Reg, k, at),
                    _ => return Err(self.unknown()),
                };
                if bits(w, 29, 2) == 3 {
                    self.read(d);
                }
                self.write(d, from);
            }
            0x26 => {
                let narrow = !whole && (bits(w, 21, 1) == 1 || bits(w, 15, 1) == 1);
                if bits(w, 29, 2) == 3 || bits(w, 22, 1) != w >> 31 || narrow {
                    return Err(self.unknown());
                }
                self.read(n);
                let (from, last) = (i64::from(bits(w, 16, 6)), i64::from(bits(w, 10, 6)));
                self.s.work = word(whole)
                    | match (bits(w, 29, 2), last) {
                        (1, _) => 0,
                        (0, _) if last == 31 + 32 * i64::from(whole) => work::SHR_S,
                        (_, _) if last == 31 + 32 * i64::from(whole) => work::SHR_U,
                        (_, _) if last + 1 == from => work::SHL,
                        (0, _) if last < from => work::UP_S,
                        (_, _) if last < from => work::UP_U,
                        (0, _) => work::SIGNS,
                        _ => work::ZEROS,
                    };
                // To the right, or to the left.
                self.s.immediate = Some(if last == 63 { from } else { 63 - last });
                if bits(w, 29, 2) == 1 {
                    self.read(d);
                }
                self.write(d, Item::Unknown);
            }
            0x27 => {
                if bits(w, 29, 2) != 0 || bits(w, 21, 1) == 1 || bits(w, 22, 1) != w >> 31 || !whole && bits(w, 15, 1) == 1 {
                    return Err(self.unknown());
                }
                self.read(n);
                self.read(self.field(16));
                // Bits of two registers, or of one that turns them to the right.
                let (width, by) = (32 << bits(w, 31, 1), i64::from(bits(w, 10, 6)));
                self.s.immediate = (n == self.field(16)).then_some(width - by);
                self.s.work = pick(n == self.field(16), work::ROT, 0) | word(whole);
                self.write(d, Item::Unknown);
            }
            _ => return Err(self.unknown()),
        }
        Ok(())
    }

    fn branch(&mut self) -> Result<(), String> {
        let w = self.w;
        self.s.flow = match w {
            _ if w & 0x7C00_0000 == 0x1400_0000 => {
                let to = self.relative(offset(w, 0, 26));
                if w >> 31 == 1 {
                    self.write(LR.into(), Item::Unknown);
                    Flow::Call(to)
                } else {
                    Flow::Jump(to)
                }
            }
            _ if w & 0xFF00_0010 == 0x5400_0000 => {
                self.s.when = outcome(bits(w, 0, 4));
                self.s.over = Some(bits(w, 0, 4)).filter(|code| code & !1 == 6).map(|code| code == 6);
                Flow::Branch(self.relative(offset(w, 5, 19)))
            }
            _ if w & 0x7E00_0000 == 0x3400_0000 => {
                self.read(self.field(0));
                self.s.compared = (w >> 31 == 1).then(|| (How::Whole, general(self.field(0)), Item::Const(0)));
                self.s.when = Some(if bits(w, 24, 1) == 0 { Is::Same } else { Is::Different });
                self.s.zero = true;
                Flow::Branch(self.relative(offset(w, 5, 19)))
            }
            _ if w & 0x7E00_0000 == 0x3600_0000 => {
                self.read(self.field(0));
                let bit = bits(w, 31, 1) << 5 | bits(w, 19, 5);
                self.s.immediate = Some(1 << bit);
                // The sign says whether it is less than 0.
                self.s.zero = bit == 63;
                self.s.compared = Some((How::Bits, general(self.field(0)), Item::Const(1 << bit)));
                self.s.when = Some(if bits(w, 24, 1) == 0 { Is::Same } else { Is::Different });
                Flow::Branch(self.relative(offset(w, 5, 14)))
            }
            _ if w & 0xFFFF_FC1F == 0xD61F_0000 => {
                self.read(self.field(5));
                Flow::JumpTo(self.field(5) as Reg)
            }
            _ if w & 0xFFFF_FC1F == 0xD63F_0000 => {
                self.read(self.field(5));
                self.write(LR.into(), Item::Unknown);
                Flow::CallTo(Some(self.field(5) as Reg))
            }
            0xD65F_03C0 => {
                self.read(LR.into());
                Flow::Ret
            }
            _ if w & 0xFFE0_001F == 0xD400_0001 => {
                (0..9).for_each(|r| self.read(r));
                // What a system call destroys on Linux and on macOS.
                [0, 1, 16, 17].into_iter().for_each(|r| self.write(r, Item::Unknown));
                Flow::Next
            }
            _ if w & 0xFFE0_001F == 0xD420_0000 => Flow::Stop,
            // Hints, and barriers: `clrex`, `dsb`, `dmb` and `isb`.
            _ if w & 0xFFFF_F01F == 0xD503_201F => Flow::Next,
            _ if w & 0xFFFF_F01F == 0xD503_301F && matches!(bits(w, 5, 3), 2 | 4..=6) => Flow::Next,
            _ if w & 0xFFF0_0000 == 0xD530_0000 => {
                self.write(self.field(0), Item::Unknown);
                Flow::Next
            }
            _ if w & 0xFFF0_0000 == 0xD510_0000 => {
                self.read(self.field(0));
                Flow::Next
            }
            _ => return Err(self.unknown()),
        };
        Ok(())
    }

    /// One register of a load or store.
    fn transfer(&mut self, load: bool, float: bool, t: u32, a: Address, bytes: u16, whole: bool) {
        let at = |k: i64| Slot::At(a.plus(k));
        if load {
            if float && bytes < 8 {
                self.s.shape = Shape::Single;
                self.s.extend = (bytes == 4).then_some(Extend::Single);
            }
            let from = if whole { Item::Of(at(0)) } else { Item::Unknown };
            match float {
                true => self.write_v(t, from, if bytes == 16 { Item::Of(at(8)) } else { Item::Const(0) }),
                false => self.write(t, from),
            }
            return;
        }
        let from = match float {
            true => {
                self.read_v(t);
                Item::Of(Slot::Reg(V + t as Reg, 0))
            }
            false => {
                self.read(t);
                general(t)
            }
        };
        // Of a part the lowest bytes of the word.
        self.s.writes.push(Write { to: at(0), bytes: bytes.min(8), from });
        if bytes == 16 {
            self.s.write(at(8), Item::Of(Slot::Reg(V + t as Reg, 1)));
        }
    }

    /// The register of the address becomes the sum, before the access or behind it.
    fn step(&mut self, base: Reg, by: i64) {
        if base == SP {
            self.s.sp = SpChange::Add(by);
        } else {
            self.s.reg(base, Item::Sum(base, by));
        }
    }

    fn memory(&mut self) -> Result<(), String> {
        let w = self.w;
        let (t, n, float) = (self.field(0), self.field(5), bits(w, 26, 1) == 1);
        // Relative to the instruction.
        if w & 0x3B00_0000 == 0x1800_0000 {
            let bytes = match (bits(w, 30, 2), float) {
                (1, _) => 8,
                (2, true) => 16,
                (0 | 2, _) => 4,
                _ => return Err(self.unknown()),
            };
            let at = Address { base: None, index: false, disp: self.relative(offset(w, 5, 19)) as i64 };
            // `ldrsw`, or `ldr` of the lower half.
            self.s.extend = Some(if bits(w, 30, 2) == 2 { Extend::Sign } else { Extend::Zero });
            self.transfer(true, float, t, at, bytes, bytes >= 8);
            self.s.load = Some((at, bytes));
            return Ok(());
        }
        // Two registers.
        if w & 0x3A00_0000 == 0x2800_0000 {
            let bytes: u16 = match (bits(w, 30, 2), float) {
                (0, _) => 4,
                (2, false) | (1, true) => 8,
                (2, true) => 16,
                _ => return Err(self.unknown()),
            };
            let (load, mode) = (bits(w, 22, 1) == 1, bits(w, 23, 2));
            let k = offset(w, 15, 7) * i64::from(bytes);
            // What the processor does then is not said anywhere: two results for one register, or an address that changes
            // while it is loaded or stored.
            let twice = load && t == self.field(10) || mode & 1 == 1 && !float && n != 31 && (n == t || n == self.field(10));
            if twice {
                return Err(self.unknown());
            }
            let base = self.base(n);
            let at = Address::based(base, if mode == 1 { 0 } else { k });
            self.transfer(load, float, t, at, bytes, bytes >= 8);
            self.transfer(load, float, self.field(10), at.plus(bytes.into()), bytes, bytes >= 8);
            if load {
                self.s.load = Some((at, 2 * bytes));
            }
            if mode & 1 == 1 {
                self.step(base, k);
            }
            return Ok(());
        }
        // One.
        if w & 0x3A00_0000 == 0x3800_0000 {
            let (size, opc) = (bits(w, 30, 2), bits(w, 22, 2));
            let atomic = bits(w, 24, 1) == 0 && bits(w, 21, 1) == 1 && bits(w, 10, 2) == 0;
            if atomic && !float {
                // `swp` is the only one of the second half that every processor with these has.
                if bits(w, 15, 1) == 1 && bits(w, 12, 3) != 0 {
                    return Err(self.unknown());
                }
                let by = self.field(16);
                let base = self.base(n);
                self.read(by);
                let at = Address::based(base, 0);
                self.s.load = Some((at, 1 << size));
                self.s.writes.push(Write { to: Slot::At(at), bytes: 1 << size, from: Item::Unknown });
                self.write(t, Item::Unknown);
                return Ok(());
            }
            // More than 8 bytes, or copies of a sign up to where there is no more room.
            if float && opc & 2 == 2 && size != 0 || !float && (size == 3 && opc > 1 || size == 2 && opc > 2) {
                return Err(self.unknown());
            }
            let wide = float && opc & 2 == 2;
            let scale = if wide { 4 } else { size };
            let bytes = 1u16 << scale;
            let load = if float { opc & 1 == 1 } else { opc != 0 };
            let whole = bytes >= 8 && (float || opc < 2);
            let base = self.base(n);
            let mut step = None;
            let at = if bits(w, 24, 1) == 1 {
                Address::based(base, i64::from(bits(w, 10, 12)) << scale)
            } else if bits(w, 21, 1) == 1 {
                if bits(w, 10, 2) != 2 || bits(w, 14, 1) == 0 {
                    return Err(self.unknown());
                }
                let index = self.field(16);
                self.read(index);
                // All 64 bits of it, shifted by the size or not at all.
                let shift = if bits(w, 12, 1) == 1 { scale as u8 } else { 0 };
                self.s.scaled = (bits(w, 13, 3) == 0b011 && index != 31).then_some((index as Reg, shift));
                Address { base: Some(base), index: true, disp: 0 }
            } else {
                let k = offset(w, 12, 9);
                match bits(w, 10, 2) {
                    0 => Address::based(base, k),
                    1 => {
                        step = Some(k);
                        Address::based(base, 0)
                    }
                    3 => {
                        step = Some(k);
                        Address::based(base, k)
                    }
                    _ => return Err(self.unknown()),
                }
            };
            if step.is_some() && !float && n == t && n != 31 {
                return Err(self.unknown());
            }
            self.s.extend = match opc {
                1 => Some(Extend::Zero),
                2 => Some(Extend::Sign),
                _ => None,
            };
            self.transfer(load, float, t, at, bytes, whole);
            if load {
                self.s.load = Some((at, bytes));
            }
            if let Some(k) = step {
                self.step(base, k);
            }
            return Ok(());
        }
        // With an order, exclusive, and `cas`.
        if w & 0x3F00_0000 == 0x0800_0000 {
            let (s, load, ordered, swap) = (self.field(16), bits(w, 22, 1) == 1, bits(w, 23, 1) == 1, bits(w, 21, 1) == 1);
            // The fields that an instruction has no use for are all ones.
            let alone = self.field(10) == 31 && (s == 31 || swap || !load && !ordered);
            // `ldar` and `stlr` have a bit more that others of the kind do without.
            let limited = ordered && !swap && bits(w, 15, 1) == 0;
            if !alone || limited || swap && !ordered || !ordered && !load && (s == t && s != 31 || s == n) {
                return Err(self.unknown());
            }
            let base = self.base(n);
            let (at, bytes) = (Address::based(base, 0), 1 << bits(w, 30, 2));
            let store = Write { to: Slot::At(at), bytes, from: Item::Unknown };
            if swap || load {
                self.s.load = Some((at, bytes));
                self.s.extend = Some(Extend::Zero);
            }
            if swap {
                self.read(s);
                self.read(t);
                self.s.writes.push(store);
                self.write(s, Item::Unknown);
            } else if load {
                self.write(t, Item::Unknown);
            } else {
                self.read(t);
                self.s.writes.push(store);
                if !ordered {
                    self.write(s, Item::Unknown);
                }
            }
            return Ok(());
        }
        // `ld1` of one lane, which leaves the others.
        if w & 0xBFFF_0000 == 0x0D40_0000 {
            let (code, s, size) = (bits(w, 13, 3), bits(w, 12, 1), bits(w, 10, 2));
            let bytes = match (code, size) {
                (0, _) => 1,
                (2, 0 | 2) => 2,
                (4, 0) => 4,
                (4, 1) if s == 0 => 8,
                _ => return Err(self.unknown()),
            };
            let base = self.base(n);
            self.s.load = Some((Address::based(base, 0), bytes));
            self.read_v(t);
            self.write_v(t, Item::Unknown, Item::Unknown);
            return Ok(());
        }
        Err(self.unknown())
    }

    /// Whether an instruction of [`Decoder::register`] is one that all processors have.
    fn has_register_form(&self) -> bool {
        let w = self.w;
        let whole = w >> 31 == 1;
        // How far the second operand is shifted.
        let shift = whole || bits(w, 15, 1) == 0;
        match bits(w, 21, 8) {
            _ if w & 0x1F00_0000 == 0x0A00_0000 => shift,
            _ if w & 0x1F00_0000 == 0x0B00_0000 => shift && bits(w, 22, 2) != 3,
            0xD0 => bits(w, 10, 6) == 0,
            0xD2 => bits(w, 29, 1) == 1 && bits(w, 10, 1) == 0 && bits(w, 4, 1) == 0,
            0xD4 => bits(w, 29, 1) == 0 && bits(w, 11, 1) == 0,
            // `rbit`, `rev16`, `rev32`, `rev`, `clz` and `cls`
            0xD6 if bits(w, 30, 1) == 1 => {
                bits(w, 29, 1) == 0 && bits(w, 16, 5) == 0 && bits(w, 10, 6) < 6 && (whole || bits(w, 10, 6) != 3)
            }
            // Quotients and shifts by a register.
            0xD6 => bits(w, 29, 1) == 0 && matches!(bits(w, 10, 6), 2 | 3 | 8..=11),
            // Products: with a third operand, of halves, and the upper half.
            _ if w & 0x1F00_0000 == 0x1B00_0000 => match (bits(w, 29, 2), bits(w, 21, 3)) {
                (0, 0) => true,
                (0, 1 | 5) => whole,
                (0, 2 | 6) => whole && bits(w, 10, 6) == 31,
                _ => false,
            },
            _ => true,
        }
    }

    /// What an instruction of [`Decoder::register`] computes.
    fn computes(&self) -> Works {
        let w = self.w;
        let shift = if bits(w, 10, 6) == 0 { 0 } else { [work::SHL, work::SHR_U, work::SHR_S, work::ROT][bits(w, 22, 2) as usize] };
        match bits(w, 21, 8) {
            _ if w & 0x1F00_0000 == 0x0A00_0000 => {
                let not = bits(w, 21, 1) == 1;
                shift
                    | match bits(w, 29, 2) {
                        0 | 3 => pick(not, work::AND_NOT, work::AND),
                        1 => pick(not, work::OR_NOT, work::OR),
                        _ => pick(not, work::XOR_NOT, work::XOR),
                    }
            }
            _ if w & 0x1F00_0000 == 0x0B00_0000 => shift | pick(bits(w, 30, 1) == 1, work::SUB, work::ADD),
            0xD4 => match (bits(w, 30, 1), bits(w, 10, 1)) {
                (0, 0) => work::CHOOSE,
                (0, _) => work::CHOOSE_INC,
                (_, 0) => work::CHOOSE_INV,
                _ => work::CHOOSE_NEG,
            },
            0xD6 if bits(w, 30, 1) == 1 => match bits(w, 10, 6) {
                0 => work::REVERSE,
                4 => work::CLZ,
                _ => 0,
            },
            0xD6 => match bits(w, 10, 6) {
                2 => work::DIV_U,
                3 => work::DIV,
                8 => work::SHL,
                9 => work::SHR_U,
                10 => work::SHR_S,
                11 => work::ROT,
                _ => 0,
            },
            _ if w & 0x1F00_0000 == 0x1B00_0000 => match (bits(w, 21, 3), bits(w, 15, 1)) {
                (0, 0) if self.field(10) == 31 => work::MUL,
                (0, 0) => work::MUL_ADD,
                (0, _) => work::MUL_SUB,
                (2, 0) => work::HIGH,
                (6, 0) => work::HIGH_U,
                _ => 0,
            },
            _ => 0,
        }
    }

    fn register(&mut self) -> Result<(), String> {
        let (w, d, n, m) = (self.w, self.field(0), self.field(5), self.field(16));
        let whole = w >> 31 == 1;
        // `add` and `sub` with the stack pointer.
        if w & 0x1F20_0000 == 0x0B20_0000 {
            let (less, flags) = (bits(w, 30, 1) == 1, bits(w, 29, 1) == 1);
            if bits(w, 22, 2) != 0 || bits(w, 10, 3) > 4 {
                return Err(self.unknown());
            }
            self.read(m);
            let base = self.base(n);
            let plain = whole && base == SP && bits(w, 10, 6) == 0b01_1000;
            self.s.work = pick(less, work::SUB, work::ADD) | word(whole);
            match d {
                31 if flags => {}
                31 => self.s.sp = if plain { SpChange::Reg(m as Reg, less) } else { SpChange::Unknown },
                _ => self.write(d, if plain { Item::SpAnd(m as Reg, less) } else { Item::Unknown }),
            }
            return Ok(());
        }
        if !self.has_register_form() {
            return Err(self.unknown());
        }
        self.read(n);
        self.s.work = self.computes() | word(whole);
        let mut from = Item::Unknown;
        // `cmp` and `tst` of two registers as they are.
        if whole && d == 31 && bits(w, 22, 2) == 0 && bits(w, 10, 6) == 0 && bits(w, 21, 1) == 0 {
            let how = match bits(w, 24, 7) {
                0x6B => Some(How::Whole),
                0x6A => Some(How::Bits),
                _ => None,
            };
            self.s.compared = how.map(|how| (how, general(n), general(m)));
        }
        match bits(w, 21, 8) {
            // Logic, with the plain `orr` of 0 that is a move; sums.
            _ if w & 0x1F00_0000 == 0x0A00_0000 => {
                self.read(m);
                if w & 0xFFE0_FFE0 == 0xAA00_03E0 {
                    from = general(m);
                    self.s.work = 0;
                }
                // The inverse: `eor` with all bits.
                if n == 31 && bits(w, 21, 1) == 1 {
                    self.s.immediate = Some(-1);
                }
            }
            _ if w & 0x1F00_0000 == 0x0B00_0000 => {
                self.read(m);
                // `add`, with the second one shifted to the left.
                if w & 0xFFE0_0000 == 0x8B00_0000 {
                    let some = |r: u32| (r != 31).then_some(r as Reg);
                    self.s.sum = Some(Address { base: some(n), index: m != 31, disp: 0 });
                    self.s.added = some(m).map(|m| (m, bits(w, 10, 6) as u8));
                }
            }
            // With carry, products and quotients.
            0xD0 => self.read(m),
            // Choices.
            0xD4 => {
                self.read(m);
                let when = outcome(bits(w, 12, 4));
                // `csinc` and `csinv` of 0
                if w & 0x1FE0_0000 == 0x1A80_0000 && m == 31 {
                    self.s.immediate = match (bits(w, 30, 1), bits(w, 10, 1)) {
                        (0, 1) => Some(1),
                        (1, 0) => Some(-1),
                        _ => None,
                    };
                }
                if whole {
                    // The other one as it is, with 1 more, with all bits inverted, or both.
                    let other = match (bits(w, 30, 1), bits(w, 10, 2)) {
                        (0, 0) => general(m),
                        (0, 1) if m == 31 => Item::Const(1),
                        (1, 0) if m == 31 => Item::Const(!0),
                        (1, 1) if m == 31 => Item::Const(0),
                        _ => Item::Unknown,
                    };
                    (self.s.when, self.s.picks) = (when, Some((general(n), other)));
                }
            }
            // `ccmp`: no result.
            0xD2 => {
                if bits(w, 11, 1) == 0 {
                    self.read(m);
                }
                return Ok(());
            }
            0xD6 => {
                if bits(w, 30, 1) == 0 {
                    self.read(m);
                }
            }
            _ if w & 0x1F00_0000 == 0x1B00_0000 => {
                self.read(m);
                self.read(self.field(10));
            }
            _ => return Err(self.unknown()),
        }
        self.write(d, from);
        Ok(())
    }

    /// Whether there is this shift of all lanes by a constant.
    fn has_shift(&self) -> bool {
        let w = self.w;
        let (high, all, one) = (bits(w, 19, 4), bits(w, 30, 1) == 1, bits(w, 29, 1) == 1);
        match bits(w, 11, 5) {
            // With as many lanes of the same width: 8 bytes only in a whole register.
            0 | 2 | 4 | 6 | 10 | 14 => high != 0 && (all || high < 8),
            8 | 12 if one => high != 0 && (all || high < 8),
            // To half the width, and to twice as much.
            16..=20 => (1..8).contains(&high),
            _ => false,
        }
    }

    /// Whether an instruction for vectors is one that all processors have, and the validator knows what it reads.
    fn has_vector_form(&self) -> bool {
        let w = self.w;
        let (all, one, size) = (bits(w, 30, 1) == 1, bits(w, 29, 1) == 1, bits(w, 22, 2));
        let (wide, upper) = (size & 1 == 1, size & 2 == 2);
        let code = bits(w, 12, 5);
        match (bits(w, 21, 1), bits(w, 10, 2)) {
            // One register: `rev64`, sums of pairs, narrower integers, and floats to and from another width.
            (1, 2) if bits(w, 17, 4) == 0 => match (code, one) {
                (0b00000, false) | (0b00010 | 0b00110 | 0b10100, _) | (0b10010, _) => size < 3,
                (0b10110 | 0b10111, false) => !upper,
                // Signs, roots, whole numbers, and floats from integers.
                (0b01111, _) | (0b11111, true) => upper && (all || !wide),
                (0b11000 | 0b11001, false) => all || !wide,
                (0b11101, _) => !upper && (all || !wide),
                // `fcvtzs`.
                (0b11011, false) => upper && (all || !wide),
                _ => false,
            },
            // Lanes twice as wide as those of an operand, or half as wide.
            (1, 0) => size < 3 && matches!(bits(w, 12, 4), 0..=8 | 10 | 12),
            // Two registers.
            (1, 1 | 3) => match bits(w, 11, 5) {
                3 => true,
                0 | 2 | 4 | 12..=15 | 18 | 20 | 21 => size < 3,
                19 => size < 3 && (!one || size == 0),
                1 | 5..=11 | 16 | 17 => all || size < 3,
                22 => size == 1 || size == 2,
                23 => !one && (all || size < 3),
                24 | 26 | 30 => all || !wide,
                25 => !one && (all || !wide),
                27 => !upper && (all || !wide),
                28 => (one || !upper) && (all || !wide),
                29 => one && (all || !wide),
                31 => (!one || !upper) && (all || !wide),
                _ => false,
            },
            // `ext`.
            (0, _) if one => size == 0 && bits(w, 15, 1) == 0 && bits(w, 10, 1) == 0 && (all || bits(w, 14, 1) == 0),
            // Lanes of two registers in another order.
            (0, 2) => !one && bits(w, 15, 1) == 0 && !matches!(bits(w, 12, 3), 0 | 4) && (all || size < 3),
            // `tbl` with one register.
            (0, 0) => size == 0 && bits(w, 12, 4) == 0,
            _ => false,
        }
    }

    /// Floats and vectors.
    fn float(&mut self) -> Result<(), String> {
        let (w, d, n, m) = (self.w, self.field(0), self.field(5), self.field(16));
        let v = |r: u32, lane: u8| Item::Of(Slot::Reg(V + r as Reg, lane));
        let zero = Item::Const(0);
        // One number.
        if w & 0x7F20_0000 == 0x1E20_0000 {
            let double = bits(w, 22, 2) == 1;
            // Numbers of 32 and of 64 bits: those of 16 are not in every processor.
            if bits(w, 22, 2) > 1 || w >> 31 == 1 && bits(w, 10, 6) != 0 {
                return Err(self.unknown());
            }
            if !double {
                self.s.shape = Shape::Single;
            }
            if bits(w, 10, 6) == 0 {
                let (mode, op, whole) = (bits(w, 19, 2), bits(w, 16, 3), w >> 31 == 1);
                if op > 5 && whole != double {
                    return Err(self.unknown());
                }
                // To a register for integers.
                if !matches!(op, 2 | 3 | 7) {
                    self.s.shape = Shape::Whole;
                }
                self.s.work = word(whole && double)
                    | match (mode, op) {
                        (0, 2) => work::FROM_INT,
                        (3, 0) => work::TO_INT,
                        _ => 0,
                    };
                match (mode, op) {
                    (0, 2 | 3) => {
                        self.read(n);
                        self.write_v(d, Item::Unknown, zero);
                    }
                    (0, 7) => {
                        self.read(n);
                        self.write_v(d, if whole { general(n) } else { Item::Unknown }, zero);
                    }
                    (0, 6) => {
                        self.read_v(n);
                        self.write(d, if whole { v(n, 0) } else { Item::Unknown });
                    }
                    (_, 0 | 1) | (0, 4 | 5) => {
                        self.read_v(n);
                        self.write(d, Item::Unknown);
                    }
                    _ => return Err(self.unknown()),
                }
                return Ok(());
            }
            if bits(w, 10, 5) == 0b10000 {
                // Copies, signs, roots, to the other width, and to whole numbers.
                match (bits(w, 15, 6), double) {
                    (0..=3 | 8..=12 | 14 | 15, _) => {}
                    (4, true) => self.s.shape = Shape::Single,
                    (5, false) => self.s.shape = Shape::Whole,
                    _ => return Err(self.unknown()),
                }
                self.s.work = word(double)
                    | match bits(w, 15, 6) {
                        1 => work::FABS,
                        2 => work::FNEG,
                        3 => work::SQRT,
                        4 => work::SINGLE,
                        5 => work::DOUBLE,
                        8 => work::NEAREST,
                        9 => work::UP,
                        10 => work::DOWN,
                        11 => work::CUT,
                        _ => 0,
                    };
                self.read_v(n);
                let same = double && bits(w, 15, 6) == 0;
                self.write_v(d, if same { v(n, 0) } else { Item::Unknown }, zero);
                return Ok(());
            }
            match (bits(w, 10, 4), bits(w, 10, 2)) {
                // A comparison with 0 has its bit in the lowest field.
                (0b1000, _) => {
                    if bits(w, 14, 2) != 0 || bits(w, 0, 3) != 0 || bits(w, 3, 1) == 1 && m != 0 {
                        return Err(self.unknown());
                    }
                    self.read_v(n);
                    self.s.zero = bits(w, 3, 1) == 1;
                    if self.s.zero {
                        // It is the same for minus 0.
                        self.s.immediate = Some(i64::MIN);
                    } else {
                        self.read_v(m);
                    }
                    let other = if self.s.zero { zero } else { v(m, 0) };
                    self.s.compared = double.then(|| (How::Real, v(n, 0), other));
                }
                (k, _) if k & 7 == 0b100 && n == 0 => {
                    let from = if double { Item::Const(constant(bits(w, 13, 8))) } else { Item::Unknown };
                    self.write_v(d, from, zero);
                }
                (_, two) if two == 3 || two == 2 && bits(w, 12, 4) < 9 => {
                    let all = [work::FMUL, work::FDIV, work::FADD, work::FSUB, work::FMAX, work::FMIN, 0, 0, 0];
                    self.s.work = word(double) | if two == 3 { work::CHOOSE } else { all[bits(w, 12, 4) as usize] };
                    self.read_v(n);
                    self.read_v(m);
                    self.write_v(d, Item::Unknown, zero);
                }
                _ => return Err(self.unknown()),
            }
            return Ok(());
        }
        // Lanes from and to registers.
        if w & 0x9FE0_8400 == 0x0E00_0400 {
            let (four, five) = (bits(w, 11, 4), bits(w, 16, 5));
            let (all, bytes) = (bits(w, 30, 1) == 1, 1 << five.trailing_zeros().min(4));
            let there = bytes < 16
                && match (bits(w, 29, 1), four) {
                    (1, _) | (0, 3) => all,
                    (_, 0 | 1) => all || bytes < 8,
                    (_, 5) => bytes < if all { 8 } else { 4 },
                    (_, 7) => all == (bytes == 8),
                    _ => false,
                };
            if !there {
                return Err(self.unknown());
            }
            self.s.work = match (bits(w, 29, 1), four) {
                (0, 5) => work::SIGNS | work::width(bytes),
                (0, 7) => work::ZEROS | work::width(bytes),
                _ => work::ORDER,
            };
            // The lane, if it is a whole word.
            let lane = (five & 15 == 8).then_some((five >> 4) as u8);
            let word = |r: u32| lane.map_or(Item::Unknown, |lane| v(r, lane));
            if bits(w, 29, 1) == 1 {
                self.read_v(d);
                self.read_v(n);
                match lane {
                    Some(lane) => self.s.write(Slot::Reg(V + d as Reg, lane), v(n, (four >> 3) as u8)),
                    None => self.write_v(d, Item::Unknown, Item::Unknown),
                }
                return Ok(());
            }
            match four {
                0 => {
                    self.read_v(n);
                    self.write_v(d, word(n), word(n));
                }
                1 => {
                    self.read(n);
                    let from = if lane.is_some() { general(n) } else { Item::Unknown };
                    self.write_v(d, from, from);
                }
                3 => {
                    self.read_v(d);
                    self.read(n);
                    match lane {
                        Some(lane) => self.s.write(Slot::Reg(V + d as Reg, lane), general(n)),
                        None => self.write_v(d, Item::Unknown, Item::Unknown),
                    }
                }
                5 | 7 => {
                    self.read_v(n);
                    self.write(d, if four == 7 { word(n) } else { Item::Unknown });
                }
                _ => return Err(self.unknown()),
            }
            return Ok(());
        }
        // One lane as a number of its own.
        if w & 0xFFE0_FC00 == 0x5E00_0400 {
            let five = bits(w, 16, 5);
            if five & 15 == 0 {
                return Err(self.unknown());
            }
            self.read_v(n);
            self.s.work = work::ORDER;
            self.s.shape = if five & 15 == 8 { Shape::Whole } else { Shape::Single };
            self.write_v(d, if five & 15 == 8 { v(n, (five >> 4) as u8) } else { Item::Unknown }, zero);
            return Ok(());
        }
        // A constant in all lanes.
        if w & 0x9FF8_0C00 == 0x0F00_0400 && (bits(w, 29, 1) == 0 || bits(w, 12, 4) < 15 || bits(w, 30, 1) == 1) {
            let k = modified(w).ok_or_else(|| self.unknown())?;
            let whole = bits(w, 30, 1) == 1;
            self.write_v(d, Item::Const(k), Item::Const(if whole { k } else { 0 }));
            return Ok(());
        }
        if w & 0x9F00_0000 == 0x0F00_0000 && bits(w, 10, 1) == 1 && bits(w, 23, 1) == 0 {
            // A shift by a constant. The one that makes numbers narrower may leave the lower half.
            if !self.has_shift() {
                return Err(self.unknown());
            }
            self.read_v(n);
            // The highest bit of the field is the width of a lane; to the left it is what is above that, to the right
            // what is missing to twice as much.
            let (field, left) = (bits(w, 16, 7), matches!(bits(w, 11, 5), 0b01010 | 0b10100));
            let width = 1 << (31 - field.max(1).leading_zeros());
            self.s.immediate = Some(i64::from(if left { field - width } else { 2 * width - field }));
            let (one, half) = (bits(w, 29, 1) == 1, pick(bits(w, 30, 1) == 1, work::UPPER, work::LOWER));
            self.s.work = work::width(width as u16 / 8)
                | match bits(w, 11, 5) {
                    0 => pick(one, work::SHR_U, work::SHR_S),
                    10 if !one => work::SHL,
                    20 => half | pick(one, work::ZEROS, work::SIGNS),
                    _ => 0,
                };
            if bits(w, 30, 1) == 1 && matches!(bits(w, 11, 5), 0b10000 | 0b10001) {
                self.read_v(d);
            }
            self.write_v(d, Item::Unknown, Item::Unknown);
            return Ok(());
        }
        let vector = w & 0x9F00_0000 == 0x0E00_0000;
        if !vector || !self.has_vector_form() {
            return Err(self.unknown());
        }
        // `orr` of a register with itself is a move.
        if w & 0xFFE0_FC00 == 0x4EA0_1C00 && n == m {
            self.read_v(n);
            self.write_v(d, v(n, 0), v(n, 1));
            return Ok(());
        }
        self.read_v(n);
        self.s.work = self.lanes();
        // Two registers, or all lanes of one: there is no `m`.
        let two = bits(w, 21, 1) == 1 && bits(w, 10, 2) == 2 && matches!(bits(w, 17, 4), 0 | 8);
        let into = match (two, bits(w, 10, 6)) {
            // `xtn2`, `sqxtun2`, `fcvtn2` and those that add to what is there
            (true, _) => bits(w, 30, 1) == 1 && matches!(bits(w, 12, 5), 0b10010 | 0b10100 | 0b10110) || bits(w, 12, 5) == 0b00110,
            // `mla`, `mls`, their long forms, and `bsl`, `bit`, `bif`
            (_, 0b100101) => true,
            (_, k) if k & 0b110011 == 0b100000 => bits(w, 21, 1) == 1,
            (_, 0b000111) => bits(w, 29, 1) == 1 && bits(w, 22, 2) != 0,
            _ => false,
        };
        if !two {
            self.read_v(m);
        }
        if into {
            self.read_v(d);
        }
        // Words in another order.
        let (low, high) = match (bits(w, 29, 1), bits(w, 10, 2), bits(w, 22, 2)) {
            // `ext` by 8 bytes.
            (1, 0 | 2, _) if bits(w, 21, 1) == 0 && bits(w, 30, 1) == 1 && bits(w, 11, 4) == 8 => (v(n, 1), v(m, 0)),
            // The even ones, or the lower ones.
            (0, 2, 3) if bits(w, 21, 1) == 0 && bits(w, 14, 1) == 0 => (v(n, 0), v(m, 0)),
            (0, 2, 3) if bits(w, 21, 1) == 0 => (v(n, 1), v(m, 1)),
            _ => (Item::Unknown, Item::Unknown),
        };
        self.write_v(d, low, high);
        Ok(())
    }

    /// What an instruction for whole vectors computes.
    fn lanes(&self) -> Works {
        let w = self.w;
        let (one, all, size) = (bits(w, 29, 1) == 1, bits(w, 30, 1) == 1, bits(w, 22, 2));
        let (upper, double) = (size & 2 == 2, word(size & 1 == 1));
        let lane = work::width(1 << size);
        let either = |x, y| pick(one, y, x);
        match (bits(w, 21, 1), bits(w, 10, 2)) {
            (1, 2) => match (bits(w, 12, 5), one, upper) {
                (0b10100, false, _) => work::NARROW | lane,
                (0b10010, true, _) => work::NARROW_U | lane,
                (0b10110, false, _) => work::SINGLE,
                (0b10111, false, _) => work::DOUBLE | pick(all, work::UPPER, work::LOWER),
                (0b01111, ..) => double | either(work::FABS, work::FNEG),
                (0b11111, true, _) => double | work::SQRT,
                (0b11000, false, _) => double | pick(upper, work::UP, work::NEAREST),
                (0b11001, false, _) => double | pick(upper, work::CUT, work::DOWN),
                (0b11101, false, _) => double | work::FROM_INT,
                (0b11011, false, _) => double | work::TO_INT,
                _ => 0,
            },
            (1, 0) => 0,
            (1, _) => match (bits(w, 11, 5), upper) {
                (3, _) => match (one, size) {
                    (false, 0) => work::AND,
                    (false, 1) => work::AND_NOT,
                    (false, 2) => work::OR,
                    (false, _) => work::OR_NOT,
                    (true, 0) => work::XOR,
                    (true, _) => work::BLEND,
                },
                (1, _) => lane | either(work::ADD_SAT, work::ADD_SAT_U),
                (5, _) => lane | either(work::SUB_SAT, work::SUB_SAT_U),
                (6, _) => lane | either(work::MORE, work::MORE_U),
                (8, _) => lane | either(work::SHIFT_S, work::SHIFT_U),
                (12, _) => lane | either(work::MAX, work::MAX_U),
                (13, _) => lane | either(work::MIN, work::MIN_U),
                (16, _) => lane | either(work::ADD, work::SUB),
                (17, _) if one => lane | work::EQ,
                (19, _) if !one => lane | work::MUL,
                (23, _) => lane | work::PAIRS,
                (26, _) if !one => double | pick(upper, work::FSUB, work::FADD),
                (27, _) if one => double | work::FMUL,
                (28, false) => double | either(work::FEQ, work::FLE),
                (28, true) if one => double | work::FLT,
                (30, _) if !one => double | pick(upper, work::FMIN, work::FMAX),
                (31, false) if one => double | work::FDIV,
                _ => 0,
            },
            (0, 0) if !one => work::TABLE,
            _ => work::ORDER,
        }
    }
}

fn pick(yes: bool, x: Works, y: Works) -> Works {
    if yes {
        x
    } else {
        y
    }
}

/// The width of a whole register, or of half of one.
fn word(whole: bool) -> Works {
    pick(whole, work::W64, work::W32)
}

/// Reads the instruction at the start of `bytes`, whose address is `here`.
pub(crate) fn decode(bytes: &[u8], here: u64, s: &mut Step) -> Result<(), String> {
    s.clear();
    let four = bytes.get(..4).ok_or("the code ends within an instruction")?;
    let w = u32::from_le_bytes(four.try_into().expect("four bytes"));
    let mut d = Decoder { w, here, s };
    match bits(w, 25, 4) {
        // Never an instruction: it ends the program.
        0 if w >> 16 == 0 => d.s.flow = Flow::Stop,
        8 | 9 => d.immediate()?,
        10 | 11 => d.branch()?,
        4 | 6 | 12 | 14 => d.memory()?,
        5 | 13 => d.register()?,
        7 | 15 => d.float()?,
        _ => return Err(d.unknown()),
    }
    d.s.len = 4;
    (d.s.flags, d.s.tests) = flags(w);
    Ok(())
}

/// What the instruction does with the flags, and whether it goes by them.
fn flags(w: u32) -> (Flags, bool) {
    let sets = bits(w, 29, 1) == 1;
    match bits(w, 21, 8) {
        // Sums with a constant or a register.
        _ if w & 0x1F00_0000 == 0x1100_0000 || w & 0x1F00_0000 == 0x0B00_0000 => (if sets { Flags::Compare } else { Flags::Keep }, false),
        // `ands`, `bics`
        _ if w & 0x1F80_0000 == 0x1200_0000 || w & 0x1F00_0000 == 0x0A00_0000 => {
            (if bits(w, 29, 2) == 3 { Flags::Compare } else { Flags::Keep }, false)
        }
        // `b.cond`
        _ if w >> 24 == 0x54 => (Flags::Keep, true),
        // A system call.
        _ if w >> 24 == 0xD4 => (Flags::Lose, false),
        // With carry, `ccmp`, and choices
        0xD0 | 0xD4 => (Flags::Keep, true),
        0xD2 => (Flags::Compare, true),
        // Floats: `fcmp`, `fcsel`
        _ if w & 0x7F20_FC00 == 0x1E20_2000 => (Flags::Compare, false),
        _ if w & 0x7F20_0C00 == 0x1E20_0C00 => (Flags::Keep, true),
        _ => (Flags::Keep, false),
    }
}
