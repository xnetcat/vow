//! What a word is made of: from which operands of an instruction of the graph the code of it got what is in a register, in
//! a word of the stack or in the flags. A result has to come from all operands, and so has what is stored, or where a
//! jump goes. So code that writes its result elsewhere, leaves an operand out, or takes something for an operand that has
//! been overwritten is found, though every register that it reads may be one of an operand.

use crate::machine::{Address, Flags, Flow, Item, Shape, Slot, Step, Write, LANES, SP};

/// Operands, one bit each.
pub(crate) type Set = u64;
/// Something that no operand is.
pub(crate) const ELSE: Set = 1 << 63;
/// A comparison that was there before.
pub(crate) const BEFORE: Set = 1 << 62;

/// A word of a register, by its number, or of the stack: its address, which may be negative, from [`STACK`] on.
type Cell = i64;
const STACK: Cell = 1 << 40;

fn on_stack(c: Cell) -> bool {
    c >= STACK / 2
}

fn cell(r: u8, lane: u8) -> Cell {
    (r as usize * LANES + lane as usize) as Cell
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Word {
    cell: Cell,
    from: Set,
    /// What it is, if it is a constant that the code has made.
    is: Option<u64>,
    shape: Shape,
    /// Which of its bytes the code has written on every way, one bit each. Kept for words of the stack.
    wrote: u8,
}

/// An operand that is a constant.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Known {
    pub(crate) is: u64,
    pub(crate) bit: Set,
    /// The code may compare with the next one below or above, and take `<=` for `<`.
    pub(crate) about: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Origins {
    /// Those of which something is known: operands, and what the code has made since.
    words: Vec<Word>,
    /// What has gone to words of the stack that an index says: any of them may have it.
    spread: Set,
    /// What the flags are of.
    pub(crate) flags: Set,
    /// The registers that the code has written, on some way and on every way.
    pub(crate) some: u64,
    pub(crate) every: u64,
    /// What went to the memory of the program, and whether anything did.
    pub(crate) stored: Set,
    pub(crate) stores: bool,
    /// By what it has jumped, if it has.
    pub(crate) went: Set,
    pub(crate) jumps: bool,
    /// On x86-64: `rdx` is the upper half of the number with a sign whose lower half is in `rax`.
    pub(crate) wide: bool,
}

impl Origins {
    /// Before the code of another instruction.
    pub(crate) fn clear(&mut self) {
        let mut words = std::mem::take(&mut self.words);
        words.clear();
        *self = Origins { words, ..Origins::default() };
    }

    /// This word of a register is of these operands.
    pub(crate) fn operand(&mut self, r: u8, lane: u8, from: Set) {
        self.add(cell(r, lane), from, 0);
    }

    pub(crate) fn on_stack(&mut self, at: i64, from: Set) {
        self.add(STACK + at, from, 0);
    }

    /// The flags are of these, from a comparison before the code.
    pub(crate) fn compared(&mut self, from: Set) {
        self.flags |= from;
    }

    fn add(&mut self, cell: Cell, from: Set, wrote: u8) {
        match self.words.iter_mut().find(|w| w.cell == cell) {
            Some(w) => (w.from, w.is, w.wrote) = (w.from | from, None, w.wrote | wrote),
            None => self.words.push(Word { cell, from, is: None, shape: Shape::Whole, wrote }),
        }
    }

    fn put(&mut self, cell: Cell, from: Set, is: Option<u64>, shape: Shape) {
        match self.words.iter_mut().find(|w| w.cell == cell) {
            Some(w) => (w.from, w.is, w.shape, w.wrote) = (from, is, shape, u8::MAX),
            None => self.words.push(Word { cell, from, is, shape, wrote: u8::MAX }),
        }
    }

    fn word(&self, cell: Cell) -> Option<&Word> {
        self.words.iter().find(|w| w.cell == cell)
    }

    /// What this word of a register is made of.
    pub(crate) fn of(&self, r: u8, lane: u8) -> Set {
        self.word(cell(r, lane)).map_or(ELSE, |w| w.from)
    }

    /// Whether this word of a register is a whole one: see [`Shape`].
    pub(crate) fn shape(&self, r: u8) -> Shape {
        self.word(cell(r, 0)).map_or(Shape::Whole, |w| w.shape)
    }

    /// All words of a register that are known, or [`ELSE`].
    fn register(&self, r: u8) -> Set {
        let words = self.words.iter().filter(|w| !on_stack(w.cell) && w.cell / LANES as Cell == r.into());
        words.map(|w| w.from).reduce(|x, y| x | y).unwrap_or(ELSE)
    }

    /// The words of the stack that these bytes are in.
    pub(crate) fn stack(&self, at: i64, bytes: u16) -> Set {
        let first = at & !7;
        let words = (first..at + i64::from(bytes)).step_by(8);
        let nothing = if self.spread == 0 { ELSE } else { self.spread };
        words.map(|at| self.word(STACK + at).map_or(nothing, |w| w.from | self.spread)).fold(0, |x, y| x | y)
    }

    /// Whether the code has put something into all words of the stack that these bytes are in.
    pub(crate) fn has_put(&self, at: i64, bytes: u16) -> bool {
        self.spread != 0 || (at & !7..at + i64::from(bytes)).step_by(8).all(|at| self.word(STACK + at).is_some())
    }

    /// Whether the code has written all of these bytes on every way.
    pub(crate) fn wrote(&self, at: i64, bytes: i64) -> bool {
        (at & !7..at + bytes).step_by(8).all(|at| self.word(STACK + at).is_some_and(|w| w.wrote == u8::MAX))
    }

    /// All words of the stack that are known.
    fn whole_stack(&self) -> Set {
        self.words.iter().filter(|w| on_stack(w.cell)).fold(self.spread, |x, w| x | w.from)
    }

    /// The constant that the code has made in a register.
    fn made(&self, r: u8) -> Option<u64> {
        self.word(cell(r, 0)).and_then(|w| w.is)
    }

    /// Does one instruction. `sp`: where the stack pointer is. `word`: the constant at an address in the code.
    pub(crate) fn step(&mut self, s: &Step, sp: i64, known: &[Known], word: impl Fn(Address) -> Option<u64>) {
        let near_to = |c: &Known, k: u64| c.about && (c.is.wrapping_add(1) == k || c.is.wrapping_sub(1) == k);
        let equal = |k: u64| known.iter().filter(|c| c.is == k || near_to(c, k)).fold(0, |x, c| x | c.bit);
        let near = |a: Address| (a.base == Some(SP) && !a.index).then_some(sp + a.disp);
        let mut from = (0..64).filter(|r| s.reads >> r & 1 == 1).fold(0, |x, r| x | self.register(r));
        if let Some((a, bytes)) = s.load {
            from |= match near(a) {
                Some(at) => self.stack(at, bytes),
                None if a.base == Some(SP) => self.whole_stack(),
                None => {
                    (0..i64::from(bytes)).step_by(8).filter_map(|k| word(Address { disp: a.disp + k, ..a })).fold(0, |x, k| x | equal(k))
                }
            };
        }
        if s.tests {
            from |= self.flags;
        }
        if let Some(k) = s.immediate {
            from |= equal(k as u64) | equal(k.wrapping_neg() as u64);
        }
        if let Some((_, by)) = s.scaled {
            from |= equal(by.into());
        }
        if s.zero {
            from |= equal(0);
        }
        let mut new: [(Set, Option<u64>, Shape); 8] = [(0, None, Shape::Whole); 8];
        for (n, w) in new.iter_mut().zip(&s.writes) {
            let is = match w.from {
                Item::Const(k) => Some(k),
                Item::Insert(r, k, at) => self.made(r).map(|x| x & !(0xFFFF << at) | u64::from(k) << at),
                Item::Sum(r, k) if r != SP => self.made(r).map(|x| x.wrapping_add_signed(k)),
                Item::Of(Slot::Reg(r, 0)) => self.made(r),
                Item::Of(Slot::At(a)) if near(a).is_none() => word(a),
                _ => None,
            };
            let set = match w.from {
                Item::Const(k) if w.bytes < 8 => {
                    let part = |k: u64| k & ((1 << (8 * w.bytes)) - 1);
                    known.iter().filter(|c| part(c.is) == part(k)).fold(0, |x, c| x | c.bit)
                }
                Item::Const(_) => 0,
                Item::Of(Slot::Reg(r, lane)) => self.of(r, lane),
                Item::Of(Slot::At(a)) => near(a).map_or(from, |at| self.stack(at, 8)),
                Item::Xor(Slot::Reg(a, x), Slot::Reg(b, y)) => self.of(a, x) | self.of(b, y),
                _ => from,
            };
            let shape = match w.from {
                Item::Of(Slot::Reg(r, 0)) => self.shape(r),
                Item::Of(Slot::At(a)) => near(a).and_then(|at| self.word(STACK + at)).map_or(Shape::Whole, |w| w.shape),
                Item::Unknown => match (s.shape, w.to) {
                    // The other bytes were 0 before.
                    (Shape::Low, Slot::Reg(r, 0)) if self.made(r) == Some(0) => Shape::Whole,
                    (shape, Slot::Reg(_, 0)) => shape,
                    _ => Shape::Whole,
                },
                _ => Shape::Whole,
            };
            *n = (set | is.map_or(0, equal), is, shape);
        }
        const RAX: u8 = 0;
        const RDX: u8 = 2;
        let halves = |w: &Write| matches!(w.to, Slot::Reg(RAX | RDX, 0));
        self.wide = s.widens || self.wide && !s.writes.iter().any(halves);
        for ((set, is, shape), Write { to, bytes, .. }) in new.into_iter().zip(&s.writes) {
            match *to {
                Slot::Reg(r, lane) => {
                    // What nobody knows, in a copy as before it, is not of the operand in the other words.
                    let unknown = lane > 0 && set == ELSE;
                    match unknown {
                        true => self.words.retain(|w| w.cell != cell(r, lane)),
                        false => self.put(cell(r, lane), set, is, shape),
                    }
                    self.some |= 1 << r;
                    self.every |= 1 << r;
                }
                Slot::At(a) => match near(a) {
                    Some(at) if *bytes == 8 => self.put(STACK + at, set, is, shape),
                    Some(at) => {
                        let part = ((1u16 << (*bytes).min(8)) - 1) << (at & 7);
                        self.add(STACK + (at & !7), set, part as u8);
                    }
                    None if a.base == Some(SP) => self.spread |= from | set,
                    None => {
                        self.stored |= from | set;
                        self.stores = true;
                    }
                },
            }
        }
        if s.flags != Flags::Keep {
            self.flags = from;
        }
        if !matches!(s.flow, Flow::Next | Flow::Jump(_) | Flow::Ret) {
            self.went |= from;
            self.jumps |= matches!(s.flow, Flow::Branch(_));
        }
    }

    /// Two ways meet here.
    pub(crate) fn meet(&mut self, other: &Origins) {
        self.words.retain_mut(|w| {
            let Some(o) = other.word(w.cell) else { return false };
            w.from |= o.from;
            w.is = w.is.filter(|_| w.is == o.is);
            w.shape = if w.shape == Shape::Whole { o.shape } else { w.shape };
            w.wrote &= o.wrote;
            true
        });
        self.spread |= other.spread;
        self.flags |= other.flags;
        self.some |= other.some;
        self.every &= other.every;
        self.stored |= other.stored;
        self.stores &= other.stores;
        self.went |= other.went;
        self.jumps |= other.jumps;
        self.wide &= other.wide;
    }
}
