//! Runs the code of an instruction of the graph, for some values of its operands, and compares what it leaves with what the
//! instruction means (`meaning.rs`). What `follow.rs` knows of the code are the operands and the kinds of steps behind a result.
//! This finds what those do not say: the order of two operands, by how much something is shifted, a step too many, another question
//! about floats, or a jump that is missing.
//!
//! It is a trial and no proof: code that is wrong for other values only passes. The values (`tries.rs`) are chosen for the operation.

mod arm64;
mod lanes;
mod tries;
mod x86;

use crate::machine::{Around, How};
use crate::meaning::{Asks, Gives, Like, Meaning, Words};
use crate::{Arch, Image, Place};
use std::collections::HashSet;
use tries::Operands;

/// The operands of an instruction, and what it reads from memory behind them.
const MOST: usize = 5;
const MEMORY: usize = MOST - 1;

/// What is in a register that nothing has written.
const NEVER: u64 = 0xBAD0_BAD1_BAD2_BAD3;

/// Where the stack is, and how far from there an address is one of it.
const STACK: u64 = 0x5A5A_0000_0000;
const NEAR: u64 = 1 << 32;

/// More steps than the longest loop takes.
const STEPS: usize = 5000;

/// Where the next instruction is.
pub(super) enum Next {
    At(u64),
    /// The program ends.
    End,
}

/// The memory: the word of the instruction, the stack, the secret, and the program itself.
pub(super) struct Room<'a> {
    around: &'a Around<'a>,
    /// The address of the first word of the secret.
    secret: u64,
    stack: Vec<(u64, u64)>,
    /// The bytes that the instruction reads or writes, and where they are. No others in the memory of the program are touched.
    at: u64,
    bytes: usize,
    word: Words,
}

/// The words of the secret, which are only told apart.
fn secret(k: u64) -> u64 {
    tries::noise(1000 + k)
}

impl<'a> Room<'a> {
    fn new(w: World<'a>) -> Room<'a> {
        Room { around: w.around, secret: Trial::relative(w.image.secret), stack: Vec::new(), at: 0, bytes: 0, word: [0; 4] }
    }

    fn stack_word(&self, at: u64) -> u64 {
        self.stack.iter().find(|w| w.0 == at).map_or(NEVER, |w| w.1)
    }

    /// The whole word that begins at `at`, which is a multiple of 8 on the stack.
    fn aligned(&self, at: u64) -> Option<u64> {
        let secret_at = at.wrapping_sub(self.secret);
        if at.wrapping_sub(STACK - NEAR) < 2 * NEAR {
            Some(self.stack_word(at))
        } else if secret_at < 8 * u64::from(self.around.secret_words) {
            Some(secret(secret_at / 8))
        } else {
            None
        }
    }

    fn read(&self, at: u64, bytes: usize) -> Result<u64, String> {
        let mask = u64::MAX >> (64 - 8 * bytes);
        let inside = at.wrapping_sub(self.at);
        if self.bytes > 0 && inside < self.bytes as u64 && inside as usize + bytes <= self.bytes {
            let (k, by) = (inside as usize / 8, 8 * (inside % 8) as u32);
            let more = if by > 0 && k < 3 { self.word[k + 1] << (64 - by) } else { 0 };
            return Ok((self.word[k] >> by | more) & mask);
        }
        let (first, by) = (at & !7, 8 * (at & 7) as u32);
        if let Some(low) = self.aligned(first) {
            let high = if by as usize + 8 * bytes > 64 { self.aligned(first + 8).unwrap_or(NEVER) << (64 - by) } else { 0 };
            return Ok((low >> by | high) & mask);
        }
        let code = self.around.bytes(at).get(..bytes).ok_or("it reads memory that is not of the instruction")?;
        Ok(code.iter().rev().fold(0, |n, b| n << 8 | u64::from(*b)))
    }

    fn write(&mut self, at: u64, bytes: usize, n: u64) -> Result<(), String> {
        let inside = at.wrapping_sub(self.at);
        for k in 0..bytes as u64 {
            let byte = n >> (8 * k) & 0xFF;
            let set = |w: &mut u64, at: u64| *w = *w & !(0xFF << (8 * (at % 8))) | byte << (8 * (at % 8));
            if inside.wrapping_add(k) < self.bytes as u64 {
                set(&mut self.word[(inside + k) as usize / 8], inside + k);
                continue;
            }
            let at = at.wrapping_add(k);
            if at.wrapping_sub(STACK - NEAR) >= 2 * NEAR {
                return Err("it writes memory that is not of the instruction".into());
            }
            let word = at & !7;
            match self.stack.iter_mut().find(|w| w.0 == word) {
                Some(w) => set(&mut w.1, at),
                None => {
                    let mut new = NEVER;
                    set(&mut new, at);
                    self.stack.push((word, new));
                }
            }
        }
        Ok(())
    }

    fn words(&self, at: u64, bytes: usize) -> Result<Words, String> {
        let mut out = [0; 4];
        for (k, w) in out.iter_mut().enumerate().take(bytes.div_ceil(8)) {
            *w = self.read(at.wrapping_add(8 * k as u64), bytes.min(8))?;
        }
        Ok(out)
    }

    fn put(&mut self, at: u64, bytes: usize, words: &Words) -> Result<(), String> {
        (0..bytes.div_ceil(8)).try_for_each(|k| self.write(at.wrapping_add(8 * k as u64), bytes.min(8), words[k]))
    }
}

enum Processor {
    X86(Box<x86::Processor>),
    Arm(Box<arm64::Processor>),
}

impl Processor {
    fn step(&mut self, m: &mut Room, code: &[u8], pc: u64) -> Result<Next, String> {
        match self {
            Processor::X86(p) => p.step(m, code, pc),
            Processor::Arm(p) => p.step(m, code, pc),
        }
    }

    /// The words of a register, by its number in [`Place::Reg`].
    fn set(&mut self, r: u8, words: &Words, count: usize) {
        let (ints, floats): (&mut [u64], &mut [Words]) = match self {
            Processor::X86(p) => (&mut p.ints, &mut p.floats),
            Processor::Arm(p) => (&mut p.ints, &mut p.floats),
        };
        let r = usize::from(r);
        match r.checked_sub(ints.len()) {
            None => ints[r] = words[0],
            // What is above the value may be anything.
            Some(r) => floats[r] = std::array::from_fn(|k| if k < count { words[k] } else { NEVER }),
        }
    }

    fn get(&self, r: u8) -> Words {
        let (ints, floats): (&[u64], &[Words]) = match self {
            Processor::X86(p) => (&p.ints, &p.floats),
            Processor::Arm(p) => (&p.ints, &p.floats),
        };
        let r = usize::from(r);
        r.checked_sub(ints.len()).map_or_else(|| [ints[r], 0, 0, 0], |r| floats[r])
    }

    fn stack_at(&mut self, at: u64) {
        match self {
            Processor::X86(p) => p.ints[4] = at,
            Processor::Arm(p) => p.ints[31] = at,
        }
    }

    /// What the flags say from an earlier run.
    fn forget(&mut self) {
        match self {
            Processor::X86(p) => p.forget(),
            Processor::Arm(p) => p.forget(),
        }
    }

    fn compared(&mut self, how: How, a: u64, b: u64) {
        match (self, how) {
            (Processor::X86(p), How::Whole) => p.compared(a, b),
            (Processor::X86(p), How::Bits) => p.tested(a, b),
            (Processor::X86(p), How::Real) => p.compared_floats(a, b),
            (Processor::Arm(p), How::Whole) => p.compared(a, b),
            (Processor::Arm(p), How::Bits) => p.tested(a, b),
            (Processor::Arm(p), How::Real) => p.compared_floats(a, b),
        }
    }
}

/// An operand of the instruction, or of a comparison in front of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Which {
    Operand(u8),
    Const(u64),
}

/// What is known of the operands of an instruction.
#[derive(Debug, Default)]
pub(crate) struct Given {
    /// Where each is, how many words it has, and the first one that is the same.
    pub(crate) operands: Vec<(Place, u8, u8)>,
    /// What the flags say in front of the code: a comparison of these.
    pub(crate) flags: Option<(How, Which, Which)>,
}

/// The memory that an instruction reads or writes.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Touches {
    pub(crate) base: Which,
    pub(crate) index: Which,
    pub(crate) shift: u8,
    pub(crate) disp: i64,
    pub(crate) bytes: u16,
    pub(crate) load: bool,
    pub(crate) store: bool,
}

/// The program around the code.
#[derive(Clone, Copy)]
pub(crate) struct World<'a> {
    pub(crate) image: &'a Image<'a>,
    /// Where the program ends.
    pub(crate) ends: &'a HashSet<u64>,
    pub(crate) around: &'a Around<'a>,
}

/// An instruction of the graph and its code.
pub(crate) struct Tried<'a> {
    pub(crate) meaning: Meaning,
    /// The program ends if the result does not fit.
    pub(crate) stops: bool,
    pub(crate) given: &'a Given,
    pub(crate) touches: Option<Touches>,
    pub(crate) from: u64,
    pub(crate) to: u64,
    /// Where the result is, and how many words it has.
    pub(crate) result: Option<(Place, u8)>,
}

pub(crate) struct Trial {
    processor: Processor,
}

/// Which way the code went.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Way {
    To(u64),
    End,
}

impl Trial {
    pub(crate) fn new(image: &Image) -> Trial {
        let mut processor = match image.arch {
            Arch::X86_64 => Processor::X86(Box::new(x86::Processor::new())),
            Arch::Arm64 => Processor::Arm(Box::new(arm64::Processor::new())),
        };
        image.always.iter().for_each(|r| processor.set(*r, &[Trial::always(*r); 4], 1));
        Trial { processor }
    }

    /// What a register holds that never changes.
    fn always(r: u8) -> u64 {
        0x6B6B_0000_0000 + (u64::from(r) << 36)
    }

    fn relative((base, at): (Option<u8>, i64)) -> u64 {
        base.map_or(0, Trial::always).wrapping_add_signed(at)
    }

    /// The operands of `meaning` among those of the instruction.
    fn slots(meaning: Meaning, touches: Option<&Touches>) -> [u8; 4] {
        let memory = MEMORY as u8;
        match (meaning, touches) {
            (Meaning::LoadSingle | Meaning::LoadShort, _) => [0, 1, memory, memory],
            (Meaning::StoreSingle, _) | (_, None) => [0, 1, 2, 3],
            // The operand is behind the address.
            (_, Some(Touches { store: true, .. })) => [memory, 2, 2, 2],
            (_, Some(_)) => [0, memory, memory, memory],
        }
    }

    /// Runs the code from `from` on until it is at one of `to`.
    fn go(&mut self, room: &mut Room, w: World, from: u64, to: &[u64]) -> Result<Way, String> {
        let overflow = w.image.overflow.map(|(at, _)| at);
        let mut at = from;
        for k in 0..STEPS {
            if k > 0 || to.len() == 1 {
                if to.contains(&at) {
                    return Ok(Way::To(at));
                }
                if w.ends.contains(&at) || overflow == Some(at) {
                    return Ok(Way::End);
                }
            }
            match self.processor.step(room, room.around.bytes(at), at)? {
                Next::At(next) => at = next,
                Next::End => return Ok(Way::End),
            }
        }
        Err("its code does not come to an end".into())
    }

    /// Puts the operands where the code finds them.
    fn place(&mut self, room: &mut Room, given: &Given, v: &Operands) {
        room.stack.clear();
        self.processor.stack_at(STACK);
        for ((place, count, _), words) in given.operands.iter().zip(&v.all) {
            match *place {
                Place::Reg(r) => self.processor.set(r, words, (*count).into()),
                Place::Stack(at) => {
                    let at = STACK.wrapping_add_signed(at);
                    room.stack.extend((0..u64::from(*count)).zip(words).map(|(k, w)| (at + 8 * k, *w)));
                }
                Place::Const(_) | Place::Secret(_) | Place::Nowhere => {}
            }
        }
        self.processor.forget();
        if let Some((how, a, b)) = given.flags {
            self.processor.compared(how, Trial::value(a, v), Trial::value(b, v));
        }
    }

    fn value(which: Which, v: &Operands) -> u64 {
        match which {
            Which::Operand(k) => v.all[usize::from(k)][0],
            Which::Const(k) => k,
        }
    }

    fn operands(given: &Given, slots: [u8; 4]) -> Operands {
        let mut v = Operands { all: [[0; 4]; MOST], fixed: 0, same: std::array::from_fn(|k| k as u8), slots };
        for (k, (place, _, same)) in given.operands.iter().enumerate() {
            v.same[k] = *same;
            let is = match *place {
                Place::Const([x, y]) => [x, y, 0, 0],
                Place::Secret(k) => [secret(k.into()), 0, 0, 0],
                _ => continue,
            };
            v.fixed |= 1 << k;
            v.all[k] = is;
        }
        v
    }

    /// The code does what the instruction means.
    pub(crate) fn instruction(&mut self, w: World, tried: &Tried) -> Result<(), String> {
        let Tried { meaning, stops, given, touches, from, to, result } = tried;
        let (meaning, stops, touches) = (*meaning, *stops, touches.as_ref());
        if given.operands.len() >= MOST {
            return Err("it has more operands than this check tries".into());
        }
        let mut v = Trial::operands(given, Trial::slots(meaning, touches));
        let mut room = Room::new(w);
        let like = meaning.like();
        for round in 0.. {
            if !meaning.tries(round, stops, &mut v) {
                break;
            }
            let x = v.slots.map(|k| v.all[usize::from(k)]);
            let want = meaning.gives(&x, stops);
            if want == Gives::Anything {
                continue;
            }
            if let Some(t) = touches {
                let index = Trial::value(t.index, &v) << t.shift;
                let at = Trial::value(t.base, &v).wrapping_add(index).wrapping_add_signed(t.disp);
                room.at = at.wrapping_add(Trial::relative(w.image.memory));
                room.bytes = t.bytes.into();
                room.word = if t.load { v.all[MEMORY] } else { [NEVER; 4] };
            }
            self.place(&mut room, given, &v);
            let way = self.go(&mut room, w, *from, &[*to])?;
            let shown = || {
                let one = |k: &u8| format!("{:#x}", v.all[usize::from(*k)][0]);
                v.slots.iter().take(2).map(one).collect::<Vec<_>>().join(" and ")
            };
            let want = match (want, way) {
                (Gives::Value(want), Way::To(_)) => want,
                (Gives::End, Way::End) => continue,
                (Gives::End, _) => return Err(format!("for {} the program has to end, and goes on", shown())),
                (_, _) => return Err(format!("for {} the program ends", shown())),
            };
            let compare = |have: &Words, count: usize, like: Like| match (0..count).find(|k| !like.same(have[*k], want[*k])) {
                Some(k) => Err(format!("for {} its result is {:#x}, and the graph says {:#x}", shown(), have[k], want[k])),
                None => Ok(()),
            };
            if touches.is_some_and(|t| t.store) {
                let mask = u64::MAX >> (64 - 8 * room.bytes.min(8));
                compare(&[room.word[0] & mask, 0, 0, 0], 1, like)?;
            }
            match *result {
                Some((Place::Reg(r), count)) => compare(&self.processor.get(r), count.into(), like)?,
                Some((Place::Stack(at), count)) => {
                    compare(&room.words(STACK.wrapping_add_signed(at), 8 * usize::from(count))?, count.into(), like)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The code at the end of a block goes to the first of `to` if `asks` holds, and else to the second one.
    pub(crate) fn branch(&mut self, w: World, asks: Asks, given: &Given, from: u64, to: [u64; 2]) -> Result<(), String> {
        let meaning = Meaning::Ask(asks);
        let mut v = Trial::operands(given, [0, 1, 1, 1]);
        let mut room = Room::new(w);
        for round in 0.. {
            if !meaning.tries(round, false, &mut v) {
                break;
            }
            self.place(&mut room, given, &v);
            let (a, b) = (v.all[0][0], v.all[1][0]);
            let want = to[usize::from(!asks.holds(a, b))];
            if self.go(&mut room, w, from, &to)? != Way::To(want) {
                return Err(format!("for {a:#x} and {b:#x} it goes to another block than the graph"));
            }
        }
        Ok(())
    }
}
