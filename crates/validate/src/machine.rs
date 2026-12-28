//! What a machine instruction does, as far as the validator has to know: where words of 64 bits go. The decoders
//! (`x86.rs`, `arm64.rs`) say it as a [`Step`], and a [`State`] follows it.
//!
//! What a register or a place on the stack holds is a [`Token`]. Two places with the same token hold the same
//! word. A computation makes a new token, a move copies one.

use crate::origin::{Origins, Wants};
use crate::work::Works;
use crate::{Extend, Is, Segment};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// A register: those for integers from 0 on, then those for floats (x86-64: from 16, ARM64: from 32).
pub type Reg = u8;
/// The stack pointer, as the base of an address. It is no register otherwise.
pub(crate) const SP: Reg = 0xFF;
pub(crate) const REGS: usize = 64;
/// The most words a register has.
pub(crate) const LANES: usize = 4;

/// A memory operand. No base: an absolute address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Address {
    pub(crate) base: Option<Reg>,
    /// Something else is added, which nobody follows.
    pub(crate) index: bool,
    pub(crate) disp: i64,
}

impl Address {
    pub(crate) fn based(base: Reg, disp: i64) -> Address {
        Address { base: Some(base), index: false, disp }
    }

    pub(crate) fn plus(self, more: i64) -> Address {
        Address { disp: self.disp.wrapping_add(more), ..self }
    }
}

/// A place for one word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Slot {
    /// This word of a register: 0 is the lowest.
    Reg(Reg, u8),
    At(Address),
}

/// What is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Item {
    Unknown,
    Of(Slot),
    Const(u64),
    /// A register (or `SP`) and a constant.
    Sum(Reg, i64),
    /// The stack pointer and a register, or without it.
    SpAnd(Reg, bool),
    Xor(Slot, Slot),
    /// The register's word with these 16 bits at this place.
    Insert(Reg, u16, u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Write {
    pub(crate) to: Slot,
    /// 8, or fewer for a part of a word in memory. For memory that nobody follows any number.
    pub(crate) bytes: u16,
    pub(crate) from: Item,
}

/// How much of a word a register has that an instruction has written: whether something is still to be done before it is
/// the value of a result.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Shape {
    #[default]
    Whole,
    /// A float of 32 bits.
    Single,
    /// Only the lowest bytes are new.
    Low,
}

/// Where the next instruction is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Flow {
    Next,
    Jump(u64),
    /// There, or next.
    Branch(u64),
    Call(u64),
    /// A call of the address in a register, or in memory.
    CallTo(Option<Reg>),
    /// To an entry of the table of addresses there.
    Table(u64, Reg),
    /// To the address in the register.
    JumpTo(Reg),
    Ret,
    /// The program does not go on.
    Stop,
}

/// What becomes of the flags, by which jumps and choices go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Flags {
    Keep,
    /// They say how what the instruction reads compares, or its result with 0.
    Compare,
    /// They say something else.
    Lose,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SpChange {
    Add(i64),
    /// What is in the register, added or (`true`) taken away.
    Reg(Reg, bool),
    /// It goes down to a multiple of this.
    Align(i64),
    /// It is read from there.
    Load(Address),
    /// Something else.
    Unknown,
}

/// One instruction. All that is read is read before anything is written, and addresses are relative to the stack
/// pointer before it changes.
#[derive(Debug)]
pub(crate) struct Step {
    pub(crate) len: u64,
    pub(crate) writes: Vec<Write>,
    /// The registers that are read, one bit each.
    pub(crate) reads: u64,
    /// What is read from memory: where, and how many bytes.
    pub(crate) load: Option<(Address, u16)>,
    /// What becomes of a number of fewer than 8 bytes that it loads. `None`: something that no load of the graph does.
    pub(crate) extend: Option<Extend>,
    /// What it writes to a register is not a whole word yet: [`Shape`].
    pub(crate) shape: Shape,
    /// The address that it computes, or the sum of two registers in the same form, whose second one is in `added`.
    pub(crate) sum: Option<Address>,
    pub(crate) added: Option<(Reg, u8)>,
    /// The register to which it adds the 8 bytes that it loads.
    pub(crate) onto: Option<Reg>,
    /// It divides what is in `rdx` and `rax` as one number with a sign, or makes the upper half of that out of `rax`.
    pub(crate) divides: bool,
    pub(crate) widens: bool,
    /// The address in memory is relative to a segment of the thread, and nothing is added to it but the register that
    /// [`Address::base`] says.
    pub(crate) segment: Option<Segment>,
    pub(crate) sp: SpChange,
    pub(crate) flow: Flow,
    /// The register that is added to the address in memory, and by how many bits it is shifted. None although
    /// [`Address::index`] says that there is something: nobody knows what.
    pub(crate) scaled: Option<(Reg, u8)>,
    /// The address in memory is relative to the segment of a library.
    pub(crate) gs: bool,
    /// A [`Flow::Branch`] that is taken if what the instruction before computed is not 0.
    pub(crate) not_zero: bool,
    /// A [`Flow::Branch`] that is taken if there was an overflow, or (`false`) if there was none.
    pub(crate) over: Option<bool>,
    pub(crate) flags: Flags,
    /// It depends on what the flags were before.
    pub(crate) tests: bool,
    /// The two words that it compares, and how. The flags are about that
    /// afterwards. If it keeps them, it goes by the comparison itself.
    pub(crate) compared: Option<(How, Item, Item)>,
    /// The flags say afterwards how the first word that it writes compares with 0.
    pub(crate) against_zero: bool,
    /// The outcome of a comparison that makes it jump, or take the first one of `picks` and not the second one.
    pub(crate) when: Option<Is>,
    pub(crate) picks: Option<(Item, Item)>,
    /// The constant in the instruction itself, as far as it computes with it.
    pub(crate) immediate: Option<i64>,
    /// It computes with 0, or compares with it, without a constant that says so.
    pub(crate) zero: bool,
    /// What it computes, if that is something that the graph asks for: all that it writes, but for the second word if that
    /// is something else (`apart`), and with `lowest` only the lowest word of a register.
    pub(crate) work: Works,
    pub(crate) apart: Option<Works>,
    pub(crate) lowest: bool,
}

impl Default for Step {
    fn default() -> Step {
        Step {
            len: 0,
            writes: Vec::new(),
            reads: 0,
            load: None,
            extend: None,
            shape: Shape::Whole,
            sum: None,
            added: None,
            onto: None,
            divides: false,
            widens: false,
            segment: None,
            sp: SpChange::Add(0),
            flow: Flow::Next,
            scaled: None,
            gs: false,
            not_zero: false,
            over: None,
            flags: Flags::Keep,
            tests: false,
            compared: None,
            against_zero: false,
            when: None,
            picks: None,
            immediate: None,
            zero: false,
            work: 0,
            apart: None,
            lowest: false,
        }
    }
}

impl Step {
    pub(crate) fn clear(&mut self) {
        self.writes.clear();
        let writes = std::mem::take(&mut self.writes);
        *self = Step { writes, ..Step::default() };
    }

    /// The register that has a constant now if this makes one, alone or by adding to `last`, the one before. Jumps that go
    /// far on ARM64 make their address so.
    pub(crate) fn constant(&self, last: Option<(Reg, u64)>) -> Option<(Reg, u64)> {
        let [Write { to: Slot::Reg(r, 0), from, .. }] = &self.writes[..] else { return None };
        match (from, last) {
            (Item::Const(k), _) => Some((*r, *k)),
            (Item::Sum(x, more), Some((y, k))) if r == x && *x == y => Some((y, k.wrapping_add_signed(*more))),
            _ => None,
        }
    }

    /// The same if what is added to the address in memory is `k`.
    fn with_added(&self, k: i64) -> Step {
        let exact = |s| match s {
            Slot::At(a) if a.index => Slot::At(Address { index: false, ..a.plus(k) }),
            other => other,
        };
        let item = |i| if let Item::Of(s) = i { Item::Of(exact(s)) } else { i };
        let writes = self.writes.iter().map(|w| Write { to: exact(w.to), from: item(w.from), ..*w }).collect();
        Step { writes, scaled: None, ..*self }
    }

    /// The register that is added to the address in memory as it is.
    pub(crate) fn added(&self) -> Option<Reg> {
        self.scaled.filter(|x| x.1 == 0).map(|x| x.0)
    }

    pub(crate) fn write(&mut self, to: Slot, from: Item) {
        self.writes.push(Write { to, bytes: 8, from });
    }

    pub(crate) fn reg(&mut self, r: Reg, from: Item) {
        self.write(Slot::Reg(r, 0), from);
    }

    pub(crate) fn read(&mut self, r: Reg) {
        if r != SP {
            self.reads |= 1 << r;
        }
    }
}

pub(crate) type Token = u32;

/// What a comparison asks of two words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum How {
    /// How they compare as integers, with a sign and without.
    Whole,
    /// Whether any bit is 1 in both.
    Bits,
    /// How they compare as floats.
    Real,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Kind {
    /// The result of something.
    Fresh,
    /// What the word of the register was when the function began.
    Entry(u16),
    /// The address the function returns to, where the call has put it on the stack.
    Return,
    Const(u64),
    /// This word of the process's secret.
    Secret(u8),
    /// An address on the stack, relative to where the stack pointer was when the function began.
    Stack(i64),
    /// The lower or (`true`) the upper half of a word is this, the other one anything.
    Half(u32, bool),
    Xor(Token, Token),
}

/// For tables that are asked for each instruction, with keys that the compiler makes itself.
#[derive(Default)]
pub(crate) struct Mix(u64);

impl Hasher for Mix {
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|b| self.write_u64(u64::from(*b)));
    }

    fn write_u64(&mut self, k: u64) {
        let x = (self.0 ^ k).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        self.0 = x ^ x >> 32;
    }

    fn write_u32(&mut self, k: u32) {
        self.write_u64(u64::from(k));
    }

    fn write_u8(&mut self, k: u8) {
        self.write_u64(u64::from(k));
    }

    fn write_usize(&mut self, k: usize) {
        self.write_u64(k as u64);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

pub(crate) type Table<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

/// The token of what is not known at all. It is not even the same as itself.
pub(crate) const NOTHING: Token = 0;

/// All tokens of one way through a block.
pub(crate) struct Tokens {
    kinds: Vec<Kind>,
    known: Table<Kind, Token>,
    /// The same for [`Kind::Entry`], of which each function has many: by the number of the word, with the round it is from.
    entry: Vec<(u32, Token)>,
    /// How often everything was forgotten.
    round: u32,
}

impl Default for Tokens {
    fn default() -> Tokens {
        Tokens { kinds: vec![Kind::Fresh], known: Table::default(), entry: vec![(0, NOTHING); REGS * LANES], round: 1 }
    }
}

impl Tokens {
    /// Forgets all of them, but for [`NOTHING`].
    pub(crate) fn clear(&mut self) {
        self.kinds.truncate(1);
        self.known.clear();
        self.round += 1;
    }

    pub(crate) fn fresh(&mut self) -> Token {
        self.kinds.push(Kind::Fresh);
        self.kinds.len() as Token - 1
    }

    /// The first of `n` new ones.
    pub(crate) fn some(&mut self, n: usize) -> Token {
        let first = self.count();
        self.kinds.resize(first + n, Kind::Fresh);
        first as Token
    }

    pub(crate) fn count(&self) -> usize {
        self.kinds.len()
    }

    /// The token that is always the same for `k`.
    pub(crate) fn of(&mut self, k: Kind) -> Token {
        if let Kind::Entry(c) = k {
            let (round, t) = self.entry[c as usize];
            if round == self.round {
                return t;
            }
            self.kinds.push(k);
            let t = self.kinds.len() as Token - 1;
            self.entry[c as usize] = (self.round, t);
            return t;
        }
        if let Some(t) = self.known.get(&k) {
            return *t;
        }
        self.kinds.push(k);
        let t = self.kinds.len() as Token - 1;
        self.known.insert(k, t);
        t
    }

    pub(crate) fn kind(&self, t: Token) -> Kind {
        self.kinds[t as usize]
    }

    /// What it is, if that means the same on every way through the function.
    pub(crate) fn stable(&self, t: Token) -> Option<Kind> {
        Some(self.kind(t)).filter(|k| !matches!(k, Kind::Fresh | Kind::Xor(..)))
    }

    fn xor(&mut self, a: Token, b: Token) -> Token {
        if a == b {
            return self.of(Kind::Const(0));
        }
        for (x, y) in [(a, b), (b, a)] {
            match self.kind(x) {
                Kind::Xor(p, q) if p == y => return q,
                Kind::Xor(p, q) if q == y => return p,
                Kind::Const(0) => return y,
                _ => {}
            }
        }
        self.of(Kind::Xor(a.min(b), a.max(b)))
    }
}

/// What the validator knows of the program around a function.
pub(crate) struct Around<'a> {
    pub(crate) origin: u64,
    pub(crate) code: &'a [u8],
    /// Where the secret is: its first word, relative to a register that never changes or absolute.
    pub(crate) secret: (Option<Reg>, i64),
    pub(crate) secret_words: u8,
    /// How many bytes below the stack pointer nobody else writes.
    pub(crate) red_zone: i64,
    /// The bytes that a function may write above where the stack pointer was when it began: from, to.
    pub(crate) above: (i64, i64),
}

impl Around<'_> {
    /// The bytes at an address, if they are part of the program.
    pub(crate) fn bytes(&self, at: u64) -> &[u8] {
        at.checked_sub(self.origin).and_then(|k| self.code.get(usize::try_from(k).ok()?..)).unwrap_or(&[])
    }

    pub(crate) fn word(&self, at: u64) -> Option<u64> {
        Some(u64::from_le_bytes(self.bytes(at).get(..8)?.try_into().ok()?))
    }

    pub(crate) fn secret(&self, base: Option<Reg>, at: i64) -> Option<u8> {
        let k = at.wrapping_sub(self.secret.1);
        let word = base == self.secret.0 && k & 7 == 0 && (0..8 * i64::from(self.secret_words)).contains(&k);
        word.then_some((k / 8) as u8)
    }
}

/// The words of the stack of which something is known, in the order of their addresses, which are relative to the
/// stack pointer at the start of the function.
#[derive(Clone, Debug, Default)]
pub(crate) struct Stack(Vec<(i64, Token)>);

impl Stack {
    pub(crate) fn get(&self, at: i64) -> Option<Token> {
        self.0.binary_search_by_key(&at, |x| x.0).ok().map(|k| self.0[k].1)
    }

    pub(crate) fn insert(&mut self, at: i64, t: Token) {
        match self.0.binary_search_by_key(&at, |x| x.0) {
            Ok(k) => self.0[k].1 = t,
            Err(k) => self.0.insert(k, (at, t)),
        }
    }

    /// The words of which any byte is from `from` to `to`.
    fn remove(&mut self, from: i64, to: i64) {
        let place = |end: i64| self.0.partition_point(|x| x.0 < end);
        let gone = place(from - 7)..place(to);
        self.0.drain(gone);
    }

    pub(crate) fn iter(&self) -> std::slice::Iter<'_, (i64, Token)> {
        self.0.iter()
    }

    /// Only these are known now, which are in order.
    pub(crate) fn set(&mut self, all: impl Iterator<Item = (i64, Token)>) {
        self.0.clear();
        self.0.extend(all);
    }
}

/// What the registers and the stack hold.
#[derive(Clone, Debug)]
pub(crate) struct State {
    pub(crate) regs: Vec<Token>,
    pub(crate) stack: Stack,
    pub(crate) sp: i64,
    /// The words that the flags are about.
    pub(crate) flags: Vec<Token>,
    /// What they say, if it is how two words compare. A word that has several names has
    /// one of these with each: all of them are true.
    pub(crate) tests: Vec<(How, Token, Token)>,
    /// The address of a word of the runtime that the next instruction reads, and what it holds.
    pub(crate) word: Option<(Address, Token)>,
    /// What the words are made of since the code of an instruction began.
    pub(crate) made: Origins,
}

/// Where an address is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Where {
    /// On the stack, relative to where the stack pointer was when the function began.
    Stack(i64),
    /// On the stack, but nobody knows where: below this.
    Below(i64),
    /// In the memory of the program at this address.
    Fixed(u64),
    /// Elsewhere.
    Other,
}

impl Default for State {
    fn default() -> State {
        State {
            regs: vec![NOTHING; REGS * LANES],
            stack: Stack::default(),
            sp: 0,
            flags: Vec::new(),
            tests: Vec::new(),
            word: None,
            made: Origins::default(),
        }
    }
}

impl State {
    /// For another function.
    pub(crate) fn clear(&mut self) {
        self.regs.fill(NOTHING);
        self.stack.0.clear();
        self.sp = 0;
        self.flags.clear();
        self.tests.clear();
        self.word = None;
        self.made.clear();
    }

    /// Two ways meet here: only what both have is known. False if their stack pointers differ.
    pub(crate) fn meet(&mut self, other: &State, tokens: &mut Tokens) -> bool {
        for (a, b) in self.regs.iter_mut().zip(&other.regs) {
            if a != b {
                *a = tokens.fresh();
            }
        }
        self.stack.0.retain(|(at, t)| other.stack.get(*at) == Some(*t));
        if self.flags != other.flags {
            self.flags.clear();
        }
        self.tests.retain(|t| other.tests.contains(t));
        self.made.meet(&other.made, &Wants::default());
        self.sp == other.sp
    }

    pub(crate) fn reg(&self, r: Reg, lane: u8) -> Token {
        self.regs[r as usize * LANES + lane as usize]
    }

    pub(crate) fn set(&mut self, r: Reg, lane: u8, t: Token) {
        self.regs[r as usize * LANES + lane as usize] = t;
    }

    pub(crate) fn locate(&self, a: Address, tokens: &Tokens) -> Where {
        let base = match a.base {
            Some(SP) => Where::Stack(self.sp),
            Some(r) => match tokens.kind(self.reg(r, 0)) {
                Kind::Stack(at) => Where::Stack(at),
                Kind::Const(at) => Where::Fixed(at),
                _ => return Where::Other,
            },
            None => Where::Fixed(0),
        };
        match (base, a.index) {
            (Where::Stack(at), false) => Where::Stack(at + a.disp),
            (Where::Stack(at), true) => Where::Below(at + a.disp),
            (Where::Fixed(at), false) => Where::Fixed(at.wrapping_add_signed(a.disp)),
            _ => Where::Other,
        }
    }

    /// The word in memory at `a`, if it is known.
    pub(crate) fn load(&self, a: Address, tokens: &mut Tokens, around: &Around) -> Option<Token> {
        if let Some((_, t)) = self.word.filter(|w| w.0 == a) {
            return Some(t);
        }
        if !a.index {
            if let Some(k) = around.secret(a.base, a.disp) {
                let still = |r| tokens.kind(self.reg(r, 0)) == Kind::Entry(u16::from(r) * LANES as u16);
                if a.base.is_none_or(still) {
                    return Some(tokens.of(Kind::Secret(k)));
                }
            }
        }
        match self.locate(a, tokens) {
            Where::Stack(at) => self.stack.get(at),
            Where::Fixed(at) => around.word(at).map(|k| tokens.of(Kind::Const(k))),
            _ => None,
        }
    }

    pub(crate) fn slot(&self, s: Slot, tokens: &mut Tokens, around: &Around) -> Option<Token> {
        match s {
            Slot::Reg(r, lane) => Some(self.reg(r, lane)),
            Slot::At(a) => self.load(a, tokens, around),
        }
    }

    pub(crate) fn item(&self, i: Item, tokens: &mut Tokens, around: &Around) -> Option<Token> {
        let constant = |t: Token, tokens: &Tokens| match tokens.kind(t) {
            Kind::Const(k) => Some(k),
            _ => None,
        };
        let kind = match i {
            Item::Unknown => return None,
            Item::Of(s) => return self.slot(s, tokens, around),
            Item::Xor(a, b) => {
                let (a, b) = (self.slot(a, tokens, around)?, self.slot(b, tokens, around)?);
                return Some(tokens.xor(a, b));
            }
            Item::Const(k) => Kind::Const(k),
            Item::Sum(SP, k) => Kind::Stack(self.sp + k),
            Item::Sum(r, 0) => return Some(self.reg(r, 0)),
            Item::Sum(r, k) => match tokens.kind(self.reg(r, 0)) {
                Kind::Const(x) => Kind::Const(x.wrapping_add_signed(k)),
                Kind::Stack(at) => Kind::Stack(at + k),
                _ => return None,
            },
            Item::SpAnd(r, less) => {
                let k = constant(self.reg(r, 0), tokens)? as i64;
                Kind::Stack(self.sp.wrapping_add(if less { k.wrapping_neg() } else { k }))
            }
            Item::Insert(r, k, at) => {
                let x = constant(self.reg(r, 0), tokens)?;
                Kind::Const(x & !(0xFFFF << at) | u64::from(k) << at)
            }
        };
        Some(tokens.of(kind))
    }

    /// Nobody knows any longer what is in these bytes of the stack.
    pub(crate) fn forget(&mut self, from: i64, to: i64) {
        if from < to {
            self.stack.remove(from, to);
        }
    }

    /// Whether the function may write to this part of the stack.
    pub(crate) fn may_write(&self, at: i64, end: i64, around: &Around) -> Result<(), String> {
        if end > 0 && !(around.above.0 <= at && end <= around.above.1) {
            return Err(format!("it writes at {at} above its own part of the stack"));
        }
        if at < self.sp - around.red_zone {
            return Err(format!("it writes {} bytes below the end of the stack", self.sp - at));
        }
        Ok(())
    }

    fn store(&mut self, a: Address, bytes: u16, from: Item, t: Token, tokens: &mut Tokens, around: &Around) -> Result<(), String> {
        let at = match self.locate(a, tokens) {
            Where::Stack(at) => at,
            Where::Below(at) if at < self.sp => {
                self.forget(i64::MIN + 8, self.sp);
                return Ok(());
            }
            Where::Below(_) => return Err("it writes to the stack, and nobody knows where".into()),
            Where::Fixed(_) | Where::Other => return Ok(()),
        };
        let end = at + i64::from(bytes);
        // A library touches the pages of a large frame before it makes that, and changes nothing there.
        if from == Item::Of(Slot::At(a)) && end <= self.sp - around.red_zone {
            return Ok(());
        }
        self.may_write(at, end, around)?;
        // Half a word that joins the other half.
        if let (4, Item::Const(k), 0 | 4) = (bytes, from, at & 7) {
            let (word, upper) = (at & !7, at & 7 == 4);
            let other = self.stack.get(word).map(|t| tokens.kind(t));
            self.forget(at, end);
            let k = k as u32;
            let kind = match other {
                Some(Kind::Half(low, false)) if upper => Kind::Const(u64::from(k) << 32 | u64::from(low)),
                Some(Kind::Half(high, true)) if !upper => Kind::Const(u64::from(high) << 32 | u64::from(k)),
                _ => Kind::Half(k, upper),
            };
            let t = tokens.of(kind);
            self.stack.insert(word, t);
            return Ok(());
        }
        self.forget(at, end);
        if bytes == 8 {
            self.stack.insert(at, t);
        }
        Ok(())
    }

    /// What the instruction compares.
    pub(crate) fn compares(&self, s: &Step, tokens: &mut Tokens, around: &Around) -> Option<(How, Token, Token)> {
        let (how, a, b) = s.compared?;
        Some((how, self.item(a, tokens, around)?, self.item(b, tokens, around)?))
    }

    /// Does what `s` says, but for where it goes on.
    pub(crate) fn run(&mut self, s: &Step, tokens: &mut Tokens, around: &Around) -> Result<(), String> {
        // Few instructions write more than two words.
        let mut found = [0; 8];
        assert!(s.writes.len() <= found.len());
        if let Some(Kind::Const(k)) = s.added().map(|r| tokens.kind(self.reg(r, 0))) {
            return self.run(&s.with_added(k as i64), tokens, around);
        }
        for (t, w) in found.iter_mut().zip(&s.writes) {
            *t = self.item(w.from, tokens, around).unwrap_or_else(|| tokens.fresh());
        }
        if s.flags != Flags::Keep {
            let test = match s.against_zero {
                true => Some((How::Whole, found[0], tokens.of(Kind::Const(0)))),
                false => self.compares(s, tokens, around),
            };
            self.tests.clear();
            self.tests.extend(test);
        }
        match s.flags {
            Flags::Keep => {}
            Flags::Compare => {
                // One that goes on with an earlier comparison is about both.
                if !s.tests {
                    self.flags.clear();
                }
                for r in (0..REGS).filter(|r| s.reads >> r & 1 == 1) {
                    self.flags.push(self.regs[r * LANES]);
                }
                self.flags.extend(s.load.and_then(|(a, _)| self.load(a, tokens, around)));
                self.flags.extend(found.iter().take(s.writes.len()));
            }
            Flags::Lose => self.flags.clear(),
        }
        let sp = match s.sp {
            SpChange::Add(k) => k,
            SpChange::Reg(r, less) => match tokens.kind(self.reg(r, 0)) {
                Kind::Const(k) if less => (k as i64).wrapping_neg(),
                Kind::Const(k) => k as i64,
                _ => return Err("it moves the stack pointer, and nobody knows how far".into()),
            },
            SpChange::Align(_) | SpChange::Load(_) | SpChange::Unknown => {
                return Err("it changes the stack pointer in a way that nobody follows".into())
            }
        };
        for (w, t) in s.writes.iter().zip(found) {
            match w.to {
                Slot::Reg(r, lane) if (lane as usize) < LANES => self.set(r, lane, t),
                Slot::Reg(..) => {}
                Slot::At(a) if sp < 0 => {
                    // It makes the room that it writes to.
                    self.sp += sp;
                    let there = if a.base == Some(SP) { a.plus(-sp) } else { a };
                    let done = self.store(there, w.bytes, w.from, t, tokens, around);
                    self.sp -= sp;
                    done?;
                }
                Slot::At(a) => self.store(a, w.bytes, w.from, t, tokens, around)?,
            }
        }
        if sp != 0 {
            self.sp += sp;
            if sp > 0 {
                self.forget(i64::MIN + 8, self.sp - around.red_zone);
            }
        }
        Ok(())
    }
}

/// The words of registers that a call leaves as they are, one bit each, by the number `register * LANES + word`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Kept(pub(crate) [u64; REGS * LANES / 64]);

impl Kept {
    pub(crate) const NONE: Kept = Kept([0; 4]);
    pub(crate) const ALL: Kept = Kept([u64::MAX; 4]);

    pub(crate) fn has(&self, cell: usize) -> bool {
        self.0[cell / 64] >> (cell % 64) & 1 == 1
    }

    pub(crate) fn add(&mut self, cell: usize) {
        self.0[cell / 64] |= 1 << (cell % 64);
    }

    pub(crate) fn remove(&mut self, cell: usize) {
        self.0[cell / 64] &= !(1 << (cell % 64));
    }

    pub(crate) fn and(self, other: Kept) -> Kept {
        let mut both = self;
        both.0.iter_mut().zip(other.0).for_each(|(x, y)| *x &= y);
        both
    }

    /// What every function keeps, by the convention of the machine.
    pub(crate) fn convention(arch: crate::Arch) -> Kept {
        let mut kept = Kept::NONE;
        let (whole, half): (&[Reg], &[Reg]) = match arch {
            crate::Arch::X86_64 => (&[3, 5, 12, 13, 14, 15], &[]),
            crate::Arch::Arm64 => (&[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], &[40, 41, 42, 43, 44, 45, 46, 47]),
        };
        whole.iter().chain(half).for_each(|r| kept.add(*r as usize * LANES));
        kept
    }
}
