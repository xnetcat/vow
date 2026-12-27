//! What a word is made of: from which operands of an instruction of the graph the code of it got what is in a register, in
//! a word of the stack or in the flags. A result has to come from all operands, and so has what is stored, or where a
//! jump goes. So code that writes its result elsewhere, leaves an operand out, or takes something for an operand that has
//! been overwritten is found, though every register that it reads may be one of an operand.
//!
//! And which steps there were on the way: a result needs those that the graph names ([`Inst::steps`](crate::Inst::steps)).

use crate::machine::{Address, Flags, Flow, Item, Shape, Slot, Step, Write, LANES, SP};
use crate::work::{self, Works};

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
    did: Did,
}

/// Which steps there were on every way to a word.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Did {
    /// Those of [`Wants`] that one of them was, one bit each.
    steps: u8,
    /// None: it is an operand, moved at most.
    none: bool,
}

/// The kinds of steps that an instruction has to have.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Wants {
    all: [Works; crate::STEPS],
    count: usize,
    /// Those that an operand without a step is as well.
    operand: u8,
}

impl Wants {
    pub(crate) fn new(all: impl IntoIterator<Item = Works>) -> Result<Wants, String> {
        let mut wants = Wants::default();
        for w in all {
            *wants.all.get_mut(wants.count).ok_or("it has more steps than this check knows")? = w;
            wants.operand |= u8::from(w & work::OPERAND != 0) << wants.count;
            wants.count += 1;
        }
        Ok(wants)
    }

    /// Those that a step of this kind is.
    fn by(&self, step: Works) -> u8 {
        if step == 0 {
            return 0;
        }
        (0..self.count).filter(|k| work::is(step, self.all[*k])).fold(0, |m, k| m | 1 << k)
    }

    /// The first one among those from `first` on that is not there.
    pub(crate) fn missing(&self, have: u8, first: usize, end: usize) -> Option<Works> {
        (first..end.min(self.count)).find(|k| have >> k & 1 == 0).map(|k| self.all[k])
    }

    fn all_of(&self, d: Did) -> u8 {
        d.steps | if d.none { self.operand } else { 0 }
    }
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
    /// What the flags are of, and by which steps.
    pub(crate) flags: Set,
    flags_by: u8,
    /// The registers that the code has written, on some way and on every way.
    pub(crate) some: u64,
    pub(crate) every: u64,
    /// What went to the memory of the program, and whether anything did.
    pub(crate) stored: Set,
    pub(crate) stored_by: u8,
    pub(crate) stores: bool,
    /// By what it has jumped, if it has.
    pub(crate) went: Set,
    pub(crate) went_by: u8,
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
        self.add(cell(r, lane), from, 0, Did { steps: 0, none: true });
    }

    pub(crate) fn on_stack(&mut self, at: i64, from: Set) {
        self.add(STACK + at, from, 0, Did { steps: 0, none: true });
    }

    /// The flags are of these, from a comparison before the code.
    pub(crate) fn compared(&mut self, from: Set) {
        self.flags |= from;
    }

    /// A part of the word, or another operand that is in the same place.
    fn add(&mut self, cell: Cell, from: Set, wrote: u8, did: Did) {
        match self.words.iter_mut().find(|w| w.cell == cell) {
            Some(w) => {
                let did = Did { steps: w.did.steps & did.steps, none: w.did.none && did.none };
                (w.from, w.is, w.wrote, w.did) = (w.from | from, None, w.wrote | wrote, did);
            }
            None => self.words.push(Word { cell, from, is: None, shape: Shape::Whole, wrote, did }),
        }
    }

    fn put(&mut self, new: Word) {
        match self.words.iter_mut().find(|w| w.cell == new.cell) {
            Some(w) => *w = new,
            None => self.words.push(new),
        }
    }

    fn word(&self, cell: Cell) -> Option<&Word> {
        self.words.iter().find(|w| w.cell == cell)
    }

    /// What this word of a register is made of.
    pub(crate) fn of(&self, r: u8, lane: u8) -> Set {
        self.word(cell(r, lane)).map_or(ELSE, |w| w.from)
    }

    /// The steps of [`Wants`] that this word of a register has behind it.
    pub(crate) fn by(&self, wants: &Wants, r: u8, lane: u8) -> u8 {
        self.word(cell(r, lane)).map_or(0, |w| wants.all_of(w.did))
    }

    /// The same for a word of the stack.
    pub(crate) fn stack_by(&self, wants: &Wants, at: i64) -> u8 {
        self.word(STACK + at).map_or(0, |w| wants.all_of(w.did))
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
    pub(crate) fn step(&mut self, s: &Step, sp: i64, known: &[Known], wants: &Wants, word: impl Fn(Address) -> Option<u64>) {
        let near_to = |c: &Known, k: u64| c.about && (c.is.wrapping_add(1) == k || c.is.wrapping_sub(1) == k);
        let equal = |k: u64| known.iter().filter(|c| c.is == k || near_to(c, k)).fold(0, |x, c| x | c.bit);
        let near = |a: Address| (a.base == Some(SP) && !a.index).then_some(sp + a.disp);
        let mut from = 0;
        // The steps behind anything that it reads, and it is one itself.
        let mut by = 0;
        let mut part = false;
        for r in (0..64).filter(|r| s.reads >> r & 1 == 1) {
            from |= self.register(r);
            let words = self.words.iter().filter(|w| !on_stack(w.cell) && w.cell / LANES as Cell == r.into());
            by |= words.fold(0, |m, w| m | w.did.steps);
            part |= self.shape(r) == Shape::Low;
        }
        if let Some((a, bytes)) = s.load {
            from |= match near(a) {
                Some(at) => {
                    let words = (at & !7..at + i64::from(bytes)).step_by(8).filter_map(|at| self.word(STACK + at));
                    by |= words.fold(0, |m, w| m | w.did.steps);
                    self.stack(at, bytes)
                }
                None if a.base == Some(SP) => self.whole_stack(),
                None => {
                    (0..i64::from(bytes)).step_by(8).filter_map(|k| word(Address { disp: a.disp + k, ..a })).fold(0, |x, k| x | equal(k))
                }
            };
        }
        if s.tests {
            from |= self.flags;
            by |= self.flags_by;
        }
        let own = wants.by(s.work);
        if let Some(k) = s.immediate {
            from |= equal(k as u64) | equal(k.wrapping_neg() as u64);
        }
        if let Some((_, by)) = s.scaled {
            from |= equal(by.into());
        }
        if s.zero {
            from |= equal(0);
        }
        let mut new: [(Set, Option<u64>, Shape, Did); 8] = [(0, None, Shape::Whole, Did::default()); 8];
        for (k, (n, w)) in new.iter_mut().zip(&s.writes).enumerate() {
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
                // A part of a word is no number until something clears the rest of it.
                Item::Unknown if part && s.shape == Shape::Whole && !work::is(s.work, work::ZEROS | work::SIGNS | work::W8) => Shape::Low,
                Item::Unknown => match (s.shape, w.to) {
                    // The other bytes were 0 before.
                    (Shape::Low, Slot::Reg(r, 0)) if self.made(r) == Some(0) => Shape::Whole,
                    (shape, Slot::Reg(_, 0)) => shape,
                    _ => Shape::Whole,
                },
                _ => Shape::Whole,
            };
            let own = match (w.to, s.apart) {
                (Slot::Reg(_, 1..), _) if s.lowest => 0,
                (_, Some(other)) if k == 1 => wants.by(other),
                _ => own,
            };
            let did = |c: Cell| self.word(c).map_or(Did::default(), |w| w.did);
            let did = match w.from {
                Item::Of(Slot::Reg(r, lane)) => did(cell(r, lane)),
                Item::Of(Slot::At(a)) => near(a).map_or(Did::default(), |at| did(STACK + at)),
                Item::Const(_) | Item::Insert(..) => Did { steps: wants.by(work::CONST), none: false },
                _ => Did { steps: by, none: false },
            };
            let did = Did { steps: did.steps | own, none: did.none && own == 0 };
            *n = (set | is.map_or(0, equal), is, shape, did);
        }
        const RAX: u8 = 0;
        const RDX: u8 = 2;
        let halves = |w: &Write| matches!(w.to, Slot::Reg(RAX | RDX, 0));
        self.wide = s.widens || self.wide && !s.writes.iter().any(halves);
        for ((set, is, shape, did), Write { to, bytes, .. }) in new.into_iter().zip(&s.writes) {
            match *to {
                Slot::Reg(r, lane) => {
                    // What nobody knows, in a copy as before it, is not of the operand in the other words.
                    let unknown = lane > 0 && set == ELSE;
                    match unknown {
                        true => self.words.retain(|w| w.cell != cell(r, lane)),
                        false => self.put(Word { cell: cell(r, lane), from: set, is, shape, wrote: u8::MAX, did }),
                    }
                    self.some |= 1 << r;
                    self.every |= 1 << r;
                }
                Slot::At(a) => match near(a) {
                    Some(at) if *bytes == 8 => self.put(Word { cell: STACK + at, from: set, is, shape, wrote: u8::MAX, did }),
                    Some(at) => {
                        let part = ((1u16 << (*bytes).min(8)) - 1) << (at & 7);
                        self.add(STACK + (at & !7), set, part as u8, did);
                    }
                    None if a.base == Some(SP) => self.spread |= from | set,
                    None => {
                        self.stored |= from | set;
                        let by = wants.all_of(did);
                        self.stored_by = if self.stores { self.stored_by & by } else { by };
                        self.stores = true;
                    }
                },
            }
        }
        if s.flags != Flags::Keep {
            (self.flags, self.flags_by) = (from, by | own);
        }
        if !matches!(s.flow, Flow::Next | Flow::Jump(_) | Flow::Ret) {
            self.went |= from;
            self.went_by |= by;
            self.jumps |= matches!(s.flow, Flow::Branch(_));
        }
    }

    /// Two ways meet here.
    pub(crate) fn meet(&mut self, other: &Origins, wants: &Wants) {
        self.words.retain_mut(|w| {
            let Some(o) = other.word(w.cell) else { return false };
            w.from |= o.from;
            w.is = w.is.filter(|_| w.is == o.is);
            w.shape = if w.shape == Shape::Whole { o.shape } else { w.shape };
            w.wrote &= o.wrote;
            if w.did != o.did {
                w.did = Did { steps: wants.all_of(w.did) & wants.all_of(o.did), none: false };
            }
            true
        });
        self.spread |= other.spread;
        self.flags |= other.flags;
        self.flags_by &= other.flags_by;
        self.some |= other.some;
        self.every &= other.every;
        self.stored |= other.stored;
        self.stored_by &= other.stored_by;
        self.stores &= other.stores;
        self.went |= other.went;
        self.went_by &= other.went_by;
        self.jumps |= other.jumps;
        self.wide &= other.wide;
    }
}
