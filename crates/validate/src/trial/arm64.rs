//! A processor for ARM64, as far as the code of single instructions of the graph needs one. As in `x86.rs`: `arm64.rs` has
//! read the same words before and refused what there is not.

use super::lanes::{all, each, float, get, near, put, real, round, sign, signed};
use super::{Next, Room, NEVER};
use crate::arm64::{bitmask, bits, constant, modified, offset};
use crate::meaning::Words;

#[derive(Clone, Copy, Debug)]
struct Flags {
    negative: bool,
    zero: bool,
    carry: bool,
    over: bool,
}

pub(super) struct Processor {
    /// Number 31 is the stack pointer. Where it means 0, nothing is read from here.
    pub(super) ints: [u64; 32],
    pub(super) floats: [Words; 32],
    flags: Option<Flags>,
}

/// The register that a field of the instruction names.
fn field(w: u32, at: u32) -> usize {
    bits(w, at, 5) as usize
}

fn low(n: u64, whole: bool) -> u64 {
    if whole {
        n
    } else {
        n as u32 as u64
    }
}

impl Flags {
    fn of(r: u64, whole: bool) -> Flags {
        Flags { negative: sign(r, if whole { 64 } else { 32 }) < 0, zero: low(r, whole) == 0, carry: false, over: false }
    }

    /// Of `a + b`, or of `a - b`.
    fn sum(a: u64, b: u64, less: bool, whole: bool) -> (u64, Flags) {
        let (a, b, top) = (low(a, whole), low(b, whole), if whole { 63 } else { 31 });
        let r = low(if less { a.wrapping_sub(b) } else { a.wrapping_add(b) }, whole);
        let over = if less { (a ^ b) & (a ^ r) } else { (a ^ r) & (b ^ r) } >> top & 1 == 1;
        (r, Flags { carry: if less { a >= b } else { r < a }, over, ..Flags::of(r, whole) })
    }

    fn floats(a: f64, b: f64) -> Flags {
        let none = a.is_nan() || b.is_nan();
        Flags { negative: a < b, zero: a == b, carry: none || a >= b, over: none }
    }

    fn hold(self, code: u32) -> bool {
        let Flags { negative, zero, carry, over } = self;
        let yes = match code >> 1 {
            0 => zero,
            1 => carry,
            2 => negative,
            3 => over,
            4 => carry && !zero,
            5 => negative == over,
            6 => negative == over && !zero,
            _ => return true,
        };
        yes != (code & 1 == 1)
    }
}

fn shifted(n: u64, kind: u32, by: u32, whole: bool) -> u64 {
    let (n, width) = (low(n, whole), if whole { 64 } else { 32 });
    let by = by % width;
    let r = match kind {
        0 => n << by,
        1 => n >> by,
        2 => (sign(n, width as usize) >> by) as u64,
        _ if by == 0 => n,
        _ => n >> by | n << (width - by),
    };
    low(r, whole)
}

impl Processor {
    pub(super) fn new() -> Processor {
        Processor { ints: [NEVER; 32], floats: [[NEVER; 4]; 32], flags: None }
    }

    /// Nothing is known of the flags.
    pub(super) fn forget(&mut self) {
        self.flags = None;
    }

    pub(super) fn compared(&mut self, a: u64, b: u64) {
        self.flags = Some(Flags::sum(a, b, true, true).1);
    }

    pub(super) fn tested(&mut self, a: u64, b: u64) {
        self.flags = Some(Flags::of(a & b, true));
    }

    pub(super) fn compared_floats(&mut self, a: u64, b: u64) {
        self.flags = Some(Flags::floats(f64::from_bits(a), f64::from_bits(b)));
    }

    fn holds(&self, code: u32) -> Result<bool, String> {
        Ok(self.flags.ok_or("it goes by flags, and nothing has set them")?.hold(code))
    }

    /// Number 31 is 0.
    fn read(&self, r: usize) -> u64 {
        if r == 31 {
            0
        } else {
            self.ints[r]
        }
    }

    fn write(&mut self, r: usize, n: u64) {
        if r != 31 {
            self.ints[r] = n;
        }
    }

    /// The result of an instruction that is known.
    fn gives(&mut self, r: usize, n: u64) -> Result<Option<()>, String> {
        self.write(r, n);
        Ok(Some(()))
    }

    pub(super) fn step(&mut self, m: &mut Room, code: &[u8], pc: u64) -> Result<Next, String> {
        let four = code.get(..4).and_then(|b| b.try_into().ok()).ok_or("the code ends within an instruction")?;
        let w = u32::from_le_bytes(four);
        let known = match bits(w, 25, 4) {
            0 if w >> 16 == 0 => return Ok(Next::End),
            8 | 9 => self.immediate(w, pc),
            10 | 11 => return self.branch(w, pc),
            4 | 6 | 12 | 14 => self.memory(m, w, pc)?,
            5 | 13 => self.register(w)?,
            _ => self.float(w)?,
        };
        match known {
            Some(()) => Ok(Next::At(pc + 4)),
            None => Err(format!("this check does not know what the instruction {w:08x} computes")),
        }
    }

    fn immediate(&mut self, w: u32, pc: u64) -> Option<()> {
        let (d, n, whole, op) = (field(w, 0), field(w, 5), w >> 31 == 1, bits(w, 29, 2));
        match bits(w, 23, 6) {
            0x20 | 0x21 => {
                let k = offset(w, 5, 19) << 2 | i64::from(op & 3);
                self.write(d, if whole { (pc & !0xFFF).wrapping_add_signed(k << 12) } else { pc.wrapping_add_signed(k) });
            }
            0x22 => {
                let k = u64::from(bits(w, 10, 12)) << (12 * bits(w, 22, 1));
                let (r, flags) = Flags::sum(self.ints[n], k, op & 2 == 2, whole);
                if op & 1 == 1 {
                    self.flags = Some(flags);
                    self.write(d, r);
                } else {
                    self.ints[d] = r;
                }
            }
            0x24 => {
                if d == 31 && op != 3 {
                    // Here that is the stack pointer.
                    return None;
                }
                let (a, k) = (self.read(n), bitmask(w)?);
                let r = low([a & k, a | k, a ^ k, a & k][op as usize], whole);
                if op == 3 {
                    self.flags = Some(Flags::of(r, whole));
                }
                self.write(d, r);
            }
            0x25 => {
                let (k, at) = (u64::from(bits(w, 5, 16)), 16 * bits(w, 21, 2));
                let r = match op {
                    0 => !(k << at),
                    2 => k << at,
                    _ => self.read(d) & !(0xFFFF << at) | k << at,
                };
                self.write(d, low(r, whole));
            }
            0x26 => {
                let (from, last, width) = (bits(w, 16, 6), bits(w, 10, 6), if whole { 64 } else { 32 });
                let a = low(self.read(n), whole);
                // Bits from one on, or the lowest ones further up.
                let (field, count, at) = if last >= from { (a >> from, last - from + 1, 0) } else { (a, last + 1, width - from) };
                let mask = u64::MAX >> (64 - count);
                let r = match op {
                    0 => (sign(field & mask, count as usize) << at) as u64,
                    1 => self.read(d) & !(mask << at) | (field & mask) << at,
                    _ => (field & mask) << at,
                };
                self.write(d, low(r, whole));
            }
            0x27 => {
                let (a, b, by) = (low(self.read(n), whole), low(self.read(field(w, 16)), whole), bits(w, 10, 6));
                let width = if whole { 64 } else { 32 };
                self.write(d, low(if by == 0 { b } else { b >> by | a << (width - by) }, whole));
            }
            _ => return None,
        }
        Some(())
    }

    fn branch(&mut self, w: u32, pc: u64) -> Result<Next, String> {
        let a = low(self.read(field(w, 0)), w >> 31 == 1);
        let not = bits(w, 24, 1) == 1;
        let (yes, by) = match w {
            _ if w & 0xFC00_0000 == 0x1400_0000 => (true, offset(w, 0, 26)),
            _ if w & 0xFF00_0010 == 0x5400_0000 => (self.holds(bits(w, 0, 4))?, offset(w, 5, 19)),
            _ if w & 0x7E00_0000 == 0x3400_0000 => ((a == 0) != not, offset(w, 5, 19)),
            _ if w & 0x7E00_0000 == 0x3600_0000 => {
                let bit = bits(w, 31, 1) << 5 | bits(w, 19, 5);
                ((self.read(field(w, 0)) >> bit & 1 == 0) != not, offset(w, 5, 14))
            }
            _ if w & 0xFFFF_FC1F == 0xD61F_0000 => return Ok(Next::At(self.read(field(w, 5)))),
            _ if w & 0xFFE0_001F == 0xD420_0000 => return Ok(Next::End),
            _ if w & 0xFFFF_F01F == 0xD503_201F => (false, 0),
            _ => return Err(format!("this check does not know what the instruction {w:08x} computes")),
        };
        Ok(Next::At(if yes { pc.wrapping_add_signed(4 * by) } else { pc + 4 }))
    }

    /// One register from or to memory. `extend`: with copies of the highest bit, in the whole register or its lower half.
    fn transfer(
        &mut self,
        m: &mut Room,
        (load, float): (bool, bool),
        t: usize,
        at: u64,
        bytes: usize,
        extend: Option<bool>,
    ) -> Result<(), String> {
        match (load, float) {
            (true, true) => self.floats[t] = m.words(at, bytes)?,
            (false, true) => {
                let from = self.floats[t];
                m.put(at, bytes, &from)?;
            }
            (true, false) => {
                let n = m.read(at, bytes)?;
                self.write(t, extend.map_or(n, |whole| low(sign(n, 8 * bytes) as u64, whole)));
            }
            (false, false) => m.write(at, bytes, self.read(t))?,
        }
        Ok(())
    }

    fn memory(&mut self, m: &mut Room, w: u32, pc: u64) -> Result<Option<()>, String> {
        let (t, n, float) = (field(w, 0), field(w, 5), bits(w, 26, 1) == 1);
        let size = bits(w, 30, 2);
        // Relative to the instruction.
        if w & 0x3B00_0000 == 0x1800_0000 {
            let at = pc.wrapping_add_signed(4 * offset(w, 5, 19));
            let (bytes, extend) = match (size, float) {
                (2, true) => (16, None),
                (1, _) => (8, None),
                (2, false) => (4, Some(true)),
                _ => (4, None),
            };
            self.transfer(m, (true, float), t, at, bytes, extend)?;
            return Ok(Some(()));
        }
        let base = self.ints[n];
        // Two registers.
        if w & 0x3A00_0000 == 0x2800_0000 {
            let bytes = match (size, float) {
                (0, _) => 4,
                (2, true) => 16,
                _ => 8,
            };
            let (load, mode, moved) = (bits(w, 22, 1) == 1, bits(w, 23, 2), base.wrapping_add_signed(offset(w, 15, 7) * bytes as i64));
            let at = if mode == 1 { base } else { moved };
            self.transfer(m, (load, float), t, at, bytes, None)?;
            self.transfer(m, (load, float), field(w, 10), at + bytes as u64, bytes, None)?;
            if mode & 1 == 1 {
                self.ints[n] = moved;
            }
            return Ok(Some(()));
        }
        if w & 0x3A00_0000 != 0x3800_0000 {
            return Ok(None);
        }
        let opc = bits(w, 22, 2);
        let scale = if float && opc & 2 == 2 { 4 } else { size };
        let load = if float { opc & 1 == 1 } else { opc != 0 };
        let extend = (!float && opc > 1).then_some(opc == 2);
        let mut moved = None;
        let at = if bits(w, 24, 1) == 1 {
            base.wrapping_add(u64::from(bits(w, 10, 12)) << scale)
        } else if bits(w, 21, 1) == 1 {
            if bits(w, 10, 2) != 2 || bits(w, 13, 3) != 0b011 {
                return Ok(None);
            }
            base.wrapping_add(self.read(field(w, 16)) << if bits(w, 12, 1) == 1 { scale } else { 0 })
        } else {
            let there = base.wrapping_add_signed(offset(w, 12, 9));
            let mode = bits(w, 10, 2);
            moved = (mode & 1 == 1).then_some(there);
            if mode == 1 {
                base
            } else {
                there
            }
        };
        self.transfer(m, (load, float), t, at, 1 << scale, extend)?;
        if let Some(at) = moved {
            self.ints[n] = at;
        }
        Ok(Some(()))
    }

    fn register(&mut self, w: u32) -> Result<Option<()>, String> {
        let (d, n, k, whole) = (field(w, 0), field(w, 5), field(w, 16), w >> 31 == 1);
        let (op, sets) = (bits(w, 29, 2), bits(w, 29, 1) == 1);
        let (a, b) = (low(self.read(n), whole), low(self.read(k), whole));
        let width = if whole { 64 } else { 32 };
        let r = match bits(w, 21, 8) {
            _ if w & 0x1F00_0000 == 0x0A00_0000 => {
                let b = shifted(b, bits(w, 22, 2), bits(w, 10, 6), whole);
                let b = if bits(w, 21, 1) == 1 { !b } else { b };
                let r = [a & b, a | b, a ^ b, a & b][op as usize];
                if op == 3 {
                    self.flags = Some(Flags::of(r, whole));
                }
                r
            }
            _ if w & 0x1F20_0000 == 0x0B20_0000 => {
                // With the stack pointer, and a part of the other one.
                let kind = bits(w, 13, 3);
                let part = 8 << (kind & 3);
                let b = self.read(k);
                let b = if kind & 4 == 4 { sign(b & (u64::MAX >> (64 - part)), part) as u64 } else { b & (u64::MAX >> (64 - part)) };
                let (r, flags) = Flags::sum(self.ints[n], b << bits(w, 10, 3), op & 2 == 2, whole);
                if sets {
                    self.flags = Some(flags);
                    self.write(d, r);
                } else {
                    self.ints[d] = r;
                }
                return Ok(Some(()));
            }
            _ if w & 0x1F00_0000 == 0x0B00_0000 => {
                let (r, flags) = Flags::sum(a, shifted(b, bits(w, 22, 2), bits(w, 10, 6), whole), op & 2 == 2, whole);
                if sets {
                    self.flags = Some(flags);
                }
                r
            }
            0xD4 => match (self.holds(bits(w, 12, 4))?, op & 2 == 2, bits(w, 10, 1) == 1) {
                (true, ..) => a,
                (_, false, false) => b,
                (_, false, true) => b.wrapping_add(1),
                (_, true, false) => !b,
                _ => b.wrapping_neg(),
            },
            0xD2 => {
                let b = if bits(w, 11, 1) == 1 { k as u64 } else { b };
                let code = bits(w, 0, 4);
                let of = |k: u32| code >> k & 1 == 1;
                self.flags = Some(match self.holds(bits(w, 12, 4))? {
                    true => Flags::sum(a, b, op & 2 == 2, whole).1,
                    false => Flags { negative: of(3), zero: of(2), carry: of(1), over: of(0) },
                });
                return Ok(Some(()));
            }
            0xD6 if op & 2 == 2 => match bits(w, 10, 6) {
                0 => a.reverse_bits() >> (64 - width),
                4 => u64::from(a.leading_zeros()) + width - 64,
                2 if !whole => (a as u32).swap_bytes().into(),
                3 => a.swap_bytes(),
                _ => return Ok(None),
            },
            0xD6 => {
                let (u, v) = (sign(a, width as usize), sign(b, width as usize));
                match bits(w, 10, 6) {
                    // By 0 it is 0.
                    2 => a.checked_div(b).unwrap_or(0),
                    3 if v == 0 => 0,
                    3 => u.wrapping_div(v) as u64,
                    code @ 8..=11 => shifted(a, code - 8, (b % width) as u32, whole),
                    _ => return Ok(None),
                }
            }
            _ if w & 0x1F00_0000 == 0x1B00_0000 => {
                let (c, less) = (self.read(field(w, 10)), bits(w, 15, 1) == 1);
                let product = match bits(w, 21, 3) {
                    0 => a.wrapping_mul(b),
                    1 => (sign(a & 0xFFFF_FFFF, 32) * sign(b & 0xFFFF_FFFF, 32)) as u64,
                    5 => (a & 0xFFFF_FFFF) * (b & 0xFFFF_FFFF),
                    2 => return self.gives(d, ((i128::from(a as i64) * i128::from(b as i64)) >> 64) as u64),
                    6 => return self.gives(d, ((u128::from(a) * u128::from(b)) >> 64) as u64),
                    _ => return Ok(None),
                };
                if less {
                    c.wrapping_sub(product)
                } else {
                    c.wrapping_add(product)
                }
            }
            _ => return Ok(None),
        };
        self.write(d, low(r, whole));
        Ok(Some(()))
    }

    /// Floats and vectors.
    fn float(&mut self, w: u32) -> Result<Option<()>, String> {
        let (d, n, k) = (field(w, 0), field(w, 5), field(w, 16));
        let (a, b) = (self.floats[n], self.floats[k]);
        let of = |x: u64| [x, 0, 0, 0];
        // One number.
        if w & 0x7F20_0000 == 0x1E20_0000 {
            let width = if bits(w, 22, 2) == 1 { 64 } else { 32 };
            let (x, y) = (get(&a, width, 0), get(&b, width, 0));
            let (u, v) = (float(x, width), float(y, width));
            let whole = w >> 31 == 1;
            let code = bits(w, 10, 6);
            let r = match (code, code & 3) {
                (0, _) => match (bits(w, 19, 2), bits(w, 16, 3)) {
                    (0, op @ (2 | 3)) => {
                        let i = low(self.read(n), whole);
                        let i = if op == 3 { i128::from(i) } else { i128::from(sign(i, if whole { 64 } else { 32 })) };
                        if width == 64 {
                            (i as f64).to_bits()
                        } else {
                            (i as f32).to_bits().into()
                        }
                    }
                    (0, 7) => low(self.read(n), whole),
                    (0, 6) => return self.gives(d, low(a[0], whole)),
                    // To the nearest integer that there is.
                    (3, 0) => return self.gives(d, if whole { u as i64 as u64 } else { u as i32 as u32 as u64 }),
                    _ => return Ok(None),
                },
                (16 | 48, _) => match bits(w, 15, 6) {
                    0 => x,
                    1 => x & !(1 << (width - 1)),
                    2 => x ^ 1 << (width - 1),
                    3 => real(width, x, 0, |a, _| a.sqrt(), |a, _| a.sqrt()),
                    4 => (u as f32).to_bits().into(),
                    5 => u.to_bits(),
                    8 => round(width, x, 0),
                    9 => round(width, x, 2),
                    10 => round(width, x, 1),
                    11 => round(width, x, 3),
                    _ => return Ok(None),
                },
                (_, 0) if code & 15 == 8 => {
                    self.flags = Some(Flags::floats(u, if bits(w, 3, 1) == 1 { 0.0 } else { v }));
                    return Ok(Some(()));
                }
                (_, 0) if code & 7 == 4 => match width {
                    64 => constant(bits(w, 13, 8)),
                    _ => (f64::from_bits(constant(bits(w, 13, 8))) as f32).to_bits().into(),
                },
                (_, 3) => {
                    if self.holds(bits(w, 12, 4))? {
                        x
                    } else {
                        y
                    }
                }
                (_, 2) if bits(w, 12, 4) < 6 => arithmetic(width, bits(w, 12, 4) as usize, x, y),
                _ => return Ok(None),
            };
            self.floats[d] = of(r);
            return Ok(Some(()));
        }
        let all_lanes = bits(w, 30, 1) == 1;
        let bytes = if all_lanes { 16 } else { 8 };
        // Lanes from and to registers.
        if w & 0x9FE0_8400 == 0x0E00_0400 {
            let (four, five) = (bits(w, 11, 4) as usize, bits(w, 16, 5) as usize);
            let size = five.trailing_zeros() as usize;
            let (width, lane) = (8 << size.min(3), five >> (size + 1));
            let r = match (bits(w, 29, 1), four) {
                (1, _) => {
                    let mut r = self.floats[d];
                    put(&mut r, width, lane, get(&a, width, four >> size));
                    r
                }
                (_, 0) => each(width, bytes, |_| get(&a, width, lane)),
                (_, 1) => each(width, bytes, |_| self.read(n)),
                (_, 3) => {
                    let mut r = self.floats[d];
                    put(&mut r, width, lane, self.read(n));
                    r
                }
                (_, 5) => return self.gives(d, low(signed(&a, width, lane) as u64, all_lanes)),
                (_, 7) => return self.gives(d, get(&a, width, lane)),
                _ => return Ok(None),
            };
            self.floats[d] = r;
            return Ok(Some(()));
        }
        // One lane as a number of its own.
        if w & 0xFFE0_FC00 == 0x5E00_0400 {
            let five = bits(w, 16, 5) as usize;
            let size = five.trailing_zeros() as usize;
            self.floats[d] = of(get(&a, 8 << size.min(3), five >> (size + 1)));
            return Ok(Some(()));
        }
        if w & 0x9FF8_0C00 == 0x0F00_0400 {
            let Some(k) = modified(w) else { return Ok(None) };
            self.floats[d] = [k, if all_lanes { k } else { 0 }, 0, 0];
            return Ok(Some(()));
        }
        let one = bits(w, 29, 1) == 1;
        // Shifts by a constant.
        if w & 0x9F00_0000 == 0x0F00_0000 && bits(w, 10, 1) == 1 && bits(w, 23, 1) == 0 {
            let number = bits(w, 16, 7) as usize;
            let width = 1usize << (31 - (number as u32).max(1).leading_zeros());
            let (left, right) = (number - width, 2 * width - number);
            self.floats[d] = match (bits(w, 11, 5), one) {
                (0, true) => each(width, bytes, |j| if right > 63 { 0 } else { get(&a, width, j) >> right }),
                (0, false) => each(width, bytes, |j| (signed(&a, width, j) >> right.min(63)) as u64),
                (10, false) => each(width, bytes, |j| get(&a, width, j) << left),
                (20, _) => {
                    let up = if all_lanes { 64 / width } else { 0 };
                    each(2 * width, 16, |j| if one { get(&a, width, up + j) } else { signed(&a, width, up + j) as u64 } << left)
                }
                _ => return Ok(None),
            };
            return Ok(Some(()));
        }
        if w & 0x9F00_0000 != 0x0E00_0000 {
            return Ok(None);
        }
        let old = self.floats[d];
        match self.lanes(w, &a, &b, &old, bytes) {
            Some(r) => self.floats[d] = r,
            None => return Ok(None),
        }
        Ok(Some(()))
    }

    /// The instructions for whole vectors.
    fn lanes(&self, w: u32, a: &Words, b: &Words, old: &Words, bytes: usize) -> Option<Words> {
        let (one, size, upper) = (bits(w, 29, 1) == 1, bits(w, 22, 2), bits(w, 23, 1) == 1);
        let width = 8usize << size;
        let double = if size & 1 == 1 { 64 } else { 32 };
        let n = 8 * bytes / width;
        // What goes to the lower half, or to the upper one, which leaves the other.
        let half = |r: Words| if bytes == 16 { [old[0], r[0], 0, 0] } else { [r[0], 0, 0, 0] };
        let up = |width: usize| if bytes == 16 { 64 / width } else { 0 };
        Some(match (bits(w, 21, 1), bits(w, 10, 2)) {
            (1, 2) if bits(w, 17, 4) == 0 => match (bits(w, 12, 5), one) {
                // Narrower ones: as they are, or the nearest ones.
                (0b10010, false) => half(each(width, 8, |j| get(a, 2 * width, j))),
                (0b10100, false) => half(each(width, 8, |j| near(signed(a, 2 * width, j), width, true))),
                (0b10010, true) => half(each(width, 8, |j| near(signed(a, 2 * width, j), width, false))),
                (0b10110, false) if size == 1 => half(each(32, 8, |j| (f64::from_bits(a[j]) as f32).to_bits().into())),
                (0b10111, false) if size == 1 => each(64, 16, |j| float(get(a, 32, up(32) + j), 32).to_bits()),
                (0b01111, false) => each(double, bytes, |j| get(a, double, j) & !(1 << (double - 1))),
                (0b01111, true) => each(double, bytes, |j| get(a, double, j) ^ 1 << (double - 1)),
                (0b11111, true) => each(double, bytes, |j| real(double, get(a, double, j), 0, |a, _| a.sqrt(), |a, _| a.sqrt())),
                (0b11000 | 0b11001, false) => {
                    let mode = [[0, 2], [1, 3]][bits(w, 12, 1) as usize][usize::from(upper)];
                    each(double, bytes, |j| round(double, get(a, double, j), mode))
                }
                // Without the fraction, and the nearest number that there is. `as` does the same.
                (0b11011, false) if upper => each(double, bytes, |j| match double {
                    32 => (f32::from_bits(get(a, 32, j) as u32) as i32) as u64,
                    _ => (f64::from_bits(a[j]) as i64) as u64,
                }),
                (0b11101, false) => each(double, bytes, |j| match double {
                    32 => (signed(a, 32, j) as f32).to_bits().into(),
                    _ => (a[j] as i64 as f64).to_bits(),
                }),
                _ => return None,
            },
            (1, 1 | 3) => {
                let of = |f: &dyn Fn(u64, u64) -> u64| each(width, bytes, |j| f(get(a, width, j), get(b, width, j)));
                let with = |f: &dyn Fn(i64, i64) -> i64| each(width, bytes, |j| f(signed(a, width, j), signed(b, width, j)) as u64);
                let whole = |f: &dyn Fn(u64, u64, u64) -> u64| each(64, bytes, |j| f(a[j], b[j], old[j]));
                let floats = |op: usize| each(double, bytes, |j| arithmetic(double, op, get(a, double, j), get(b, double, j)));
                let asks = |f: fn(f64, f64) -> bool| {
                    each(double, bytes, |j| all(f(float(get(a, double, j), double), float(get(b, double, j), double))))
                };
                match (bits(w, 11, 5), one) {
                    (3, _) => match (one, size) {
                        (false, 0) => whole(&|a, b, _| a & b),
                        (false, 1) => whole(&|a, b, _| a & !b),
                        (false, 2) => whole(&|a, b, _| a | b),
                        (false, _) => whole(&|a, b, _| a | !b),
                        (true, 0) => whole(&|a, b, _| a ^ b),
                        (true, 1) => whole(&|a, b, d| d & a | !d & b),
                        (true, 2) => whole(&|a, b, d| b & a | !b & d),
                        (true, _) => whole(&|a, b, d| !b & a | b & d),
                    },
                    (1, false) if width < 64 => with(&|a, b| near(a + b, width, true) as i64),
                    (1, true) if width < 64 => of(&|a, b| near((a + b) as i64, width, false)),
                    (5, false) if width < 64 => with(&|a, b| near(a - b, width, true) as i64),
                    (5, true) => of(&|a, b| a.saturating_sub(b)),
                    (6, false) => with(&|a, b| all(a > b) as i64),
                    (6, true) => of(&|a, b| all(a > b)),
                    (7, false) => with(&|a, b| all(a >= b) as i64),
                    (7, true) => of(&|a, b| all(a >= b)),
                    (8, _) => each(width, bytes, |j| {
                        // The lowest byte says how far, to the right if it is negative.
                        let (by, width) = (sign(get(b, width, j) & 0xFF, 8), width);
                        let (n, s) = (get(a, width, j), signed(a, width, j));
                        match by {
                            0.. if by < width as i64 => n << by,
                            0.. => 0,
                            _ if one && -by >= width as i64 => 0,
                            _ if one => n >> -by,
                            _ => (s >> (-by).min(63)) as u64,
                        }
                    }),
                    (12, false) => with(&|a, b| a.max(b)),
                    (12, true) => of(&|a, b| a.max(b)),
                    (13, false) => with(&|a, b| a.min(b)),
                    (13, true) => of(&|a, b| a.min(b)),
                    (16, false) => of(&|a, b| a.wrapping_add(b)),
                    (16, true) => of(&|a, b| a.wrapping_sub(b)),
                    (17, true) => of(&|a, b| all(a == b)),
                    (17, false) => of(&|a, b| all(a & b != 0)),
                    (19, false) => of(&|a, b| a.wrapping_mul(b)),
                    (23, false) => each(width, bytes, |j| {
                        let (v, j) = if j < n / 2 { (a, 2 * j) } else { (b, 2 * j - n) };
                        get(v, width, j).wrapping_add(get(v, width, j + 1))
                    }),
                    (26, false) => floats(if upper { 3 } else { 2 }),
                    (27, true) => floats(0),
                    (28, false) if !upper => asks(|a, b| a == b),
                    (28, true) => {
                        if upper {
                            asks(|a, b| a > b)
                        } else {
                            asks(|a, b| a >= b)
                        }
                    }
                    (30, false) => floats(if upper { 5 } else { 4 }),
                    (31, true) if !upper => floats(1),
                    _ => return None,
                }
            }
            // `ext`: bytes from the first one on, and then from the second one.
            (0, _) if one => {
                let from = bits(w, 11, 4) as usize;
                each(8, bytes, |j| if from + j < bytes { get(a, 8, from + j) } else { get(b, 8, from + j - bytes) })
            }
            (0, 2) => {
                let (kind, second) = (bits(w, 12, 2), bits(w, 14, 1) as usize);
                each(width, bytes, |j| match kind {
                    // The even or odd ones of both, neighbours in turn, or halves in turn.
                    1 => {
                        if j < n / 2 {
                            get(a, width, 2 * j + second)
                        } else {
                            get(b, width, 2 * j - n + second)
                        }
                    }
                    2 => get(if j % 2 == 0 { a } else { b }, width, j & !1 | second),
                    _ => get(if j % 2 == 0 { a } else { b }, width, j / 2 + second * n / 2),
                })
            }
            (0, 0) if size == 0 => each(8, bytes, |j| Some(get(b, 8, j) as usize).filter(|k| *k < 16).map_or(0, |k| get(a, 8, k))),
            _ => return None,
        })
    }
}

/// fmul, fdiv, fadd, fsub, fmax, fmin
fn arithmetic(width: usize, op: usize, x: u64, y: u64) -> u64 {
    let (u, v) = (float(x, width), float(y, width));
    let none = u.is_nan() || v.is_nan();
    match op {
        0 => real(width, x, y, |a, b| a * b, |a, b| a * b),
        1 => real(width, x, y, |a, b| a / b, |a, b| a / b),
        2 => real(width, x, y, |a, b| a + b, |a, b| a + b),
        3 => real(width, x, y, |a, b| a - b, |a, b| a - b),
        _ if none => {
            if width == 32 {
                f32::NAN.to_bits().into()
            } else {
                f64::NAN.to_bits()
            }
        }
        4 if u == v => x & y,
        4 => {
            if u > v {
                x
            } else {
                y
            }
        }
        _ if u == v => x | y,
        _ => {
            if u < v {
                x
            } else {
                y
            }
        }
    }
}
