//! What an instruction of a graph does, in terms: the values it gives, the memory it reads and writes, and what of it can be seen from
//! outside.

use super::terms::{low, Apart, LaneK, LaneOpK, Op, Terms, NONE, ONE, T, ZERO};
use crate::meaning::{Asks, Lane, LaneOp, Meaning, Other, Real, RealOne, Whole};
use crate::{Access, Arg, Does, Extend, Function, Inst, Is, List, Memory, Test, Word};

impl Default for T {
    fn default() -> T {
        NONE
    }
}

/// What can be seen from outside, or ends the program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum What {
    Call(u32),
    Routine(u32),
    /// A word that threads share is read, or written.
    ReadShared,
    WriteShared,
    /// The program ends if the first operand is 0; the second one is the message, or 0.
    Unless,
}

#[derive(Clone, Debug)]
pub(super) struct Event {
    pub(super) what: What,
    pub(super) args: List<T>,
}

/// What an instruction does, but for the event.
#[derive(Clone, Debug, Default)]
pub(super) struct Did {
    pub(super) event: Option<Event>,
    /// The address and the number of bytes that it reads.
    pub(super) reads: Option<(T, u8)>,
    /// The words that it writes.
    pub(super) writes: List<(T, u8, T)>,
    /// Those that are known. A result of an event is `NONE`.
    pub(super) results: List<T>,
    /// What has to hold where this is run, or else the machine stops the program: it does not divide by 0, and a quotient has 64 bits.
    pub(super) needs: Option<T>,
    /// These are both below 2^32.
    pub(super) small: Option<(T, T)>,
}

/// What a function finds where an instruction is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Around {
    pub(super) memory: T,
    /// How many bytes the memory has.
    pub(super) size: T,
    /// What the thread knows itself by.
    pub(super) own: T,
}

/// Values that are the same everywhere in a program.
#[derive(Clone, Copy, Debug)]
pub(super) struct Fixed {
    pub(super) secret: [T; 8],
    /// The address of the memory, where the graph has it in a register.
    pub(super) held: T,
}

pub(super) struct Sem<'a> {
    pub(super) t: &'a mut Terms,
    /// How many words each value has.
    pub(super) wide: &'a [u8],
    pub(super) fixed: &'a Fixed,
    pub(super) around: Around,
    pub(super) apart: &'a Apart<'a>,
}

type Result<X> = std::result::Result<X, String>;

impl Sem<'_> {
    /// `value`: the term of each value.
    pub(super) fn run(&mut self, f: &Function, i: &Inst, value: &[T]) -> Result<Did> {
        // All that an instruction says about itself. What is not looked at here or by who compares two of them, `told` finds out anew for what
        // the passes have left: it is for the check of the machine code.
        let Inst {
            does: _,
            args: _,
            results: _,
            memory: _,
            stops: _,
            meaning: _,
            touches: _,
            test: _,
            compares: _,
            loose: _,
            count: _,
            word: _,
            same: _,
            beside: _,
            is: _,
            steps: _,
            words: _,
        } = i;
        let mut args = [ZERO; 8];
        if i.args.len() > args.len() && !matches!(i.does, Does::Call(_) | Does::Routine(_)) {
            return Err(format!("there are {} operands", i.args.len()));
        }
        for (to, a) in args.iter_mut().zip(i.args.iter()) {
            *to = self.arg(*a, value)?;
        }
        let words = i.results.first().map_or(1, |v| f.words[*v as usize]);
        let mut did = Did::default();
        match i.does {
            Does::Copy => did.results.push(args[0]),
            Does::Const(k) => {
                let (a, b) = (self.t.constant(k[0]), self.t.constant(k[1]));
                did.results.push(if words == 1 { a } else { self.t.pair(a, b) });
            }
            Does::Secret(k) => match self.fixed.secret.get(usize::from(k)) {
                Some(t) => did.results.push(*t),
                None => return Err(format!("the secret has no word {k}")),
            },
            Does::Held(_) => did.results.push(self.fixed.held),
            Does::Call(_) | Does::Routine(_) => {
                let what = match i.does {
                    Does::Call(f) => What::Call(f),
                    Does::Routine(f) => What::Routine(f),
                    _ => unreachable!("it is one of the two"),
                };
                let mut all = List::default();
                for a in i.args.iter() {
                    all.push(self.arg(*a, value)?);
                }
                did.event = Some(Event { what, args: all });
                i.results.iter().for_each(|_| did.results.push(NONE));
            }
            Does::Compute | Does::Effect => self.compute(i, &args, words, value, &mut did)?,
        }
        Ok(did)
    }

    pub(super) fn arg(&mut self, a: Arg, value: &[T]) -> Result<T> {
        match a {
            Arg::Const(k) => Ok(self.t.constant(k)),
            Arg::Value(v) => match value[v as usize] {
                NONE => Err(format!("value {v} is not known here")),
                t => Ok(t),
            },
        }
    }

    /// Where an access is, relative to the memory.
    fn address(&mut self, a: &Access, value: &[T]) -> Result<T> {
        let (base, index) = (self.arg(a.base, value)?, self.arg(a.index, value)?);
        let at = self.t.add_times(base, index, 1 << a.shift);
        Ok(self.t.plus(at, a.disp as u64))
    }

    fn compute(&mut self, i: &Inst, args: &[T; 8], words: u8, value: &[T], did: &mut Did) -> Result<()> {
        let mut x = *args;
        let mut access = None;
        match &i.memory {
            Memory::Nothing => {}
            Memory::Runtime(Word::Own) => {
                did.results.push(self.around.own);
                return Ok(());
            }
            Memory::Runtime(Word::Size) => {
                did.results.push(self.around.size);
                return Ok(());
            }
            Memory::Runtime(Word::Size7) => {
                let size = self.t.plus(self.around.size, 7u64.wrapping_neg());
                did.results.push(size);
                return Ok(());
            }
            Memory::Below(word) => {
                let size = if *word == Word::Size { self.around.size } else { self.t.plus(self.around.size, 7u64.wrapping_neg()) };
                let below = self.t.less(args[0], size, false);
                did.event = Some(Event { what: What::Unless, args: [below, ZERO].into_iter().collect() });
                return Ok(());
            }
            Memory::Address(a) => {
                let at = self.address(a, value)?;
                did.results.push(at);
                return Ok(());
            }
            Memory::Access(a) => {
                let mut at = self.address(a, value)?;
                // The address of the memory is in it once, or it is relative to it.
                if self.t.sum_of(at).factor(self.fixed.held) == 1 {
                    at = self.t.sub(at, self.fixed.held);
                }
                if a.shared {
                    let mut all: List<T> = List::default();
                    all.push(at);
                    if a.store {
                        all.push(self.arg(a.value.ok_or("a store without a value")?, value)?);
                    }
                    did.event = Some(Event { what: if a.store { What::WriteShared } else { What::ReadShared }, args: all });
                    i.results.iter().for_each(|_| did.results.push(NONE));
                    return Ok(());
                }
                access = Some((&**a, at));
            }
        }
        let count = i.args.len();
        let mut stored = args[count.max(1) - 1];
        if let Some((a, at)) = access {
            let bytes = u8::try_from(a.bytes).map_err(|_| "it is too wide")?;
            if a.load {
                did.reads = Some((at, bytes));
                let word = self.load(at, bytes);
                let word = match a.extend {
                    Extend::Sign => self.t.signed(word, 8 * u32::from(bytes)),
                    _ => word,
                };
                if i.meaning == Meaning::Elsewhere {
                    did.results.push(word);
                    return Ok(());
                }
                // The word is one operand more: the first one if it is stored there again, else the last one.
                let operand = if a.store {
                    x[1] = x[count - 1];
                    x[0] = word;
                    true
                } else {
                    // A load has nothing but its address in front of it.
                    let first = if count > 2 { 1 } else { 0 };
                    x[first] = word;
                    false
                };
                if !a.store && count == 2 {
                    let of = match i.meaning {
                        Meaning::LoadSingle => self.t.long(word),
                        Meaning::LoadShort => word,
                        _ => return Err("a load that computes".into()),
                    };
                    did.results.push(of);
                    return Ok(());
                }
                let result = self.value(i, &x, words)?;
                if let Some(stop) = &i.stops {
                    did.event = Some(self.stop(i.meaning, x[0], x[1], stop.text)?);
                }
                if operand {
                    did.writes.push((at, bytes, result));
                } else {
                    did.results.push(result);
                }
                return Ok(());
            }
            if i.meaning == Meaning::StoreSingle {
                stored = self.t.short(stored);
            }
            self.write(at, bytes, stored, did);
            return Ok(());
        }
        if let Meaning::Divide { small, zero, rest: _ } = i.meaning {
            if self.t.is_constant(x[1]).is_none_or(|k| k == 0) {
                if zero {
                    let not = self.t.same(x[1], ZERO);
                    let holds = self.t.not(not);
                    did.event = Some(Event { what: What::Unless, args: [holds, ONE].into_iter().collect() });
                }
                let zero = self.t.same(x[1], ZERO);
                did.needs = Some(self.t.not(zero));
            }
            if small {
                did.small = Some((x[0], x[1]));
            }
        }
        if i.meaning == Meaning::DivideWide {
            did.needs = Some(self.t.less(x[0], x[2], false));
        }
        if let Some(stop) = &i.stops {
            did.event = Some(self.stop(i.meaning, x[0], x[1], stop.text)?);
        }
        if !i.results.is_empty() {
            let result = self.value(i, &x, words)?;
            did.results.push(result);
        }
        Ok(())
    }

    /// Of 16 and 32 bytes the words are read one by one.
    fn load(&mut self, at: T, bytes: u8) -> T {
        if bytes <= 8 {
            return self.t.load(self.around.memory, at, bytes, self.apart);
        }
        let half = bytes / 2;
        let next = self.t.plus(at, half.into());
        let (a, b) = (self.load(at, half), self.load(next, half));
        self.t.pair(a, b)
    }

    fn write(&mut self, at: T, bytes: u8, val: T, did: &mut Did) {
        // Two floats next to each other may as well be stored one by one.
        if let Some([a, b]) = if bytes == 8 { self.t.floats(val) } else { None } {
            let next = self.t.plus(at, 4);
            did.writes.push((at, 4, a));
            did.writes.push((next, 4, b));
            return;
        }
        if bytes <= 8 {
            did.writes.push((at, bytes, val));
            return;
        }
        let half = bytes / 2;
        let next = self.t.plus(at, half.into());
        let (a, b) = (self.t.word(val, 0), self.t.word(val, 1));
        self.write(at, half, a, did);
        self.write(next, half, b, did);
    }

    /// The program ends with the message at `text` if the sum does not fit.
    fn stop(&mut self, meaning: Meaning, a: T, b: T, text: u64) -> Result<Event> {
        let Meaning::Whole(op) = meaning else { return Err("only a sum may not fit".into()) };
        let (text, fits) = (self.t.constant(text), self.t.fits(op, a, b));
        Ok(Event { what: What::Unless, args: [fits, text].into_iter().collect() })
    }

    fn whole(&mut self, op: Whole, a: T, b: T) -> T {
        let t = &mut *self.t;
        match op {
            Whole::Add => t.add(a, b),
            Whole::Sub => t.sub(a, b),
            Whole::Mul => t.mul(a, b),
            Whole::And => t.and(a, b),
            Whole::Or => t.or(a, b),
            Whole::Xor => t.xor(a, b),
            Whole::Shl => t.shl(a, b),
            Whole::ShrU => t.shr_u(a, b),
            Whole::ShrS => t.shr_s(a, b),
            Whole::Rotate => t.rotate(a, b),
            Whole::Rotate32 => t.rotate32(a, b),
        }
    }

    pub(super) fn asks(&mut self, asks: Asks, a: T, b: T) -> T {
        match asks {
            Asks::Whole(test) => self.test(test, a, b),
            Asks::Real { is, not } => {
                let op = match is {
                    Is::Same => Op::Equal,
                    Is::Less => Op::LessF,
                    _ => Op::LessOrEqualF,
                };
                let holds = self.t.asks_float(op, a, b);
                if not {
                    self.t.not(holds)
                } else {
                    holds
                }
            }
        }
    }

    pub(super) fn test(&mut self, test: Test, a: T, b: T) -> T {
        let (a, b) = if test.and { (self.t.and(a, b), ZERO) } else { (a, b) };
        let t = &mut *self.t;
        let (holds, not) = match test.is {
            Is::Same => (t.same(a, b), false),
            Is::Different => (t.same(a, b), true),
            Is::Less => (t.less(a, b, true), false),
            Is::MoreOrSame => (t.less(a, b, true), true),
            Is::More => (t.less(b, a, true), false),
            Is::LessOrSame => (t.less(b, a, true), true),
            Is::Below => (t.less(a, b, false), false),
            Is::AboveOrSame => (t.less(a, b, false), true),
            Is::Above => (t.less(b, a, false), false),
            Is::BelowOrSame => (t.less(b, a, false), true),
        };
        if not {
            t.not(holds)
        } else {
            holds
        }
    }

    /// An operation of floats of 32 bits is that of 64 bits, rounded: with more than twice as many digits it makes no difference that this is
    /// done twice.
    fn short(&mut self, op: Real, a: T, b: T) -> T {
        let (a, b) = (self.t.long(a), self.t.long(b));
        let x = self.t.real(op, a, b);
        self.t.short(x)
    }

    fn short_one(&mut self, op: RealOne, a: T) -> T {
        let x = self.t.long(a);
        let x = self.t.one(op, x);
        self.t.short(x)
    }

    fn lanes(&mut self, x: &[T; 8], f: &mut dyn FnMut(&mut Self, T, T) -> T) -> T {
        let [a, b] = [0, 1].map(|k| {
            let (a, b) = (self.t.word(x[0], k), self.t.word(x[1], k));
            f(self, a, b)
        });
        self.t.pair(a, b)
    }

    /// How many words this operand has.
    fn words_of(&self, i: &Inst, arg: u8) -> u8 {
        match i.args.get(usize::from(arg)) {
            Some(Arg::Value(v)) => self.wide.get(*v as usize).copied().unwrap_or(1),
            _ => 1,
        }
    }

    /// The lowest word of this operand, which is `x`.
    fn lowest(&mut self, i: &Inst, arg: u8, x: T) -> T {
        match self.words_of(i, arg) {
            1 => x,
            2 => self.t.word(x, 0),
            _ => {
                let half = self.t.word(x, 0);
                self.t.word(half, 0)
            }
        }
    }

    /// The same with vectors of two words, or of two such ones.
    fn each_word(&mut self, a: T, b: T, wide: bool, f: &mut dyn FnMut(&mut Self, T, T) -> T) -> T {
        let [x, y] = [0, 1].map(|k| {
            let (a, b) = (self.t.word(a, k), self.t.word(b, k));
            if wide {
                self.each_word(a, b, false, f)
            } else {
                f(self, a, b)
            }
        });
        self.t.pair(x, y)
    }

    fn value(&mut self, i: &Inst, x: &[T; 8], words: u8) -> Result<T> {
        let [a, b, c, d, ..] = *x;
        Ok(match i.meaning {
            Meaning::Elsewhere => {
                // Only words move.
                let mut all = [ZERO; 4];
                if i.words.is_empty() || i.words.len() > 2 || words > 2 {
                    return Err(format!("nobody says what it means: {i:?}"));
                }
                for (to, (arg, word)) in all.iter_mut().zip(i.words) {
                    let from = x[usize::from(*arg)];
                    *to = if self.words_of(i, *arg) == 1 { from } else { self.t.word(from, *word) };
                }
                if words == 1 {
                    all[0]
                } else {
                    let second = if i.words.len() == 1 { ZERO } else { all[1] };
                    self.t.pair(all[0], second)
                }
            }
            Meaning::Same => a,
            Meaning::Whole(op) => self.whole(op, a, b),
            Meaning::Divide { rest, small: _, zero: _ } => {
                if rest {
                    self.t.rem(a, b)
                } else {
                    self.t.div(a, b)
                }
            }
            Meaning::DivideWide => self.t.op(Op::DivWide, [a, b, c]),
            Meaning::HighOf(k) => {
                let k = self.t.constant(k as u64);
                self.t.high(a, k, true)
            }
            Meaning::High { signed } => self.t.high(a, b, signed),
            Meaning::ZerosBelow { zero } => self.t.zeros(a, !zero),
            Meaning::Ask(asks) => self.asks(asks, a, b),
            Meaning::Choose(asks, other) => {
                let holds = self.asks(asks, a, b);
                let d = match other {
                    Other::Same => d,
                    Other::Inc => self.t.plus(d, 1),
                    Other::Inv => self.inverted(d),
                    Other::Neg => self.t.scale(d, u64::MAX),
                };
                self.t.choose(holds, c, d)
            }
            Meaning::Pick { more } => {
                let holds = if more { self.t.asks_float(Op::LessF, b, a) } else { self.t.asks_float(Op::LessF, a, b) };
                self.t.choose(holds, a, b)
            }
            Meaning::ShortPick { more } => {
                let (x, y) = (self.t.long(a), self.t.long(b));
                let holds = if more { self.t.asks_float(Op::LessF, y, x) } else { self.t.asks_float(Op::LessF, x, y) };
                self.t.choose(holds, a, b)
            }
            Meaning::Shifted { op, not, shift, by } => {
                let by = self.t.constant(by.into());
                let y = self.whole(shift, b, by);
                let y = if not { self.inverted(y) } else { y };
                self.whole(op, a, y)
            }
            Meaning::Product { less } => {
                let product = self.t.mul(a, b);
                self.t.add_times(c, product, if less { u64::MAX } else { 1 })
            }
            Meaning::Extract { signed, from, width } => {
                let x = self.t.shr_const(a, from.into());
                if signed {
                    self.t.signed(x, width.into())
                } else {
                    self.t.and_const(x, low(width.into()))
                }
            }
            Meaning::Insert { signed, to, width } => {
                let x = if signed { self.t.signed(a, width.into()) } else { self.t.and_const(a, low(width.into())) };
                self.t.scale(x, 1 << to)
            }
            Meaning::Real(op) => self.t.real(op, a, b),
            Meaning::RealOne(op) => self.t.one(op, a),
            Meaning::FromInt => self.t.float_of(a),
            Meaning::ToInt => self.t.int_of(a),
            Meaning::Short(op) => self.short(op, a, b),
            Meaning::ShortOne(op) => self.short_one(op, a),
            Meaning::Zip => self.t.two(a, b),
            Meaning::Shorten => self.t.short(a),
            Meaning::Lengthen => self.t.long(a),
            Meaning::PairWhole(op) => self.lanes(x, &mut |me, a, b| me.whole(op, a, b)),
            Meaning::PairShift(op, by) => self.lanes(x, &mut |me, a, _| {
                let by = me.t.constant(by.into());
                me.whole(op, a, by)
            }),
            Meaning::PairReal(op) => self.lanes(x, &mut |me, a, b| me.t.real(op, a, b)),
            Meaning::PairOne(op) => self.lanes(x, &mut |me, a, _| me.t.one(op, a)),
            // These move words, whatever is in them.
            Meaning::Lanes { op: LaneOp::Low, lane: _, wide: _ } => self.t.word(a, 0),
            Meaning::Lanes { op: LaneOp::High, lane: _, wide: _ } => self.t.word(a, 1),
            Meaning::Lanes { op: LaneOp::Join, lane: _, wide: _ } => self.t.pair(a, b),
            Meaning::Lanes { op: LaneOp::Splat, lane: Lane::F64 | Lane::I64, wide } => {
                let a = self.lowest(i, 0, a);
                let two = self.t.pair(a, a);
                if wide {
                    self.t.pair(two, two)
                } else {
                    two
                }
            }
            Meaning::Lanes { op: LaneOp::Repeat, wide: true, lane: _ } => {
                let (a, b) = (self.lowest(i, 0, a), self.lowest(i, 1, b));
                let two = self.t.pair(a, b);
                self.t.pair(two, two)
            }
            Meaning::Lanes { op, lane: Lane::F64, wide } if real_of(op).is_some() => {
                let op = real_of(op).expect("it was asked for");
                self.each_word(a, b, wide, &mut |me, a, b| match op {
                    Ok(op) => me.t.real(op, a, b),
                    Err(op) => me.t.one(op, a),
                })
            }
            Meaning::Lanes { op: LaneOp::Splat, lane: Lane::F32, wide: false } => {
                let a = self.lowest(i, 0, a);
                let a = self.t.short(a);
                let two = self.t.two(a, a);
                self.t.pair(two, two)
            }
            Meaning::Lanes { op, lane: Lane::F32, wide: false } if real_of(op).is_some() => {
                let op = real_of(op).expect("it was asked for");
                let [low, high] = [0, 1].map(|k| {
                    let (a, b) = (self.t.word(a, k), self.t.word(b, k));
                    let [low, high] = [0, 1].map(|k| {
                        let (a, b) = (self.t.half(a, k), self.t.half(b, k));
                        match op {
                            Ok(op) => self.short(op, a, b),
                            Err(op) => self.short_one(op, a),
                        }
                    });
                    self.t.two(low, high)
                });
                self.t.pair(low, high)
            }
            Meaning::Lanes { op, lane, wide } if whole_of(op).is_some_and(|(_, bits)| bits || lane == Lane::I64) => {
                let (op, _) = whole_of(op).expect("it was asked for");
                if matches!(op, Whole::Shl | Whole::ShrU | Whole::ShrS) {
                    let by = self.lowest(i, 1, b);
                    return Ok(self.each_word(a, a, wide, &mut |me, a, _| me.whole(op, a, by)));
                }
                self.each_word(a, b, wide, &mut |me, a, b| match (op, me.t.is_constant(b)) {
                    // `slp/four.rs` has no other instruction for these two of a float.
                    (Whole::And, Some(k)) if k == !SIGN => me.t.one(RealOne::Abs, a),
                    (Whole::Xor, Some(SIGN)) => me.t.one(RealOne::Neg, a),
                    _ => me.whole(op, a, b),
                })
            }
            Meaning::Lanes { op, lane, wide } => self.t.op(Op::Lanes(LaneOpK(op), LaneK(lane), wide), [a, b, c]),
            Meaning::LoadSingle | Meaning::StoreSingle | Meaning::LoadShort => return Err("a load or store without memory".into()),
        })
    }

    fn inverted(&mut self, x: T) -> T {
        let ones = self.t.constant(u64::MAX);
        self.t.sub(ones, x)
    }
}

/// The sign of a float.
const SIGN: u64 = 1 << 63;

/// What an operation on vectors does with each word, if its lanes are words, or whatever they are.
fn whole_of(op: LaneOp) -> Option<(Whole, bool)> {
    Some(match op {
        LaneOp::Add => (Whole::Add, false),
        LaneOp::Sub => (Whole::Sub, false),
        LaneOp::Shl => (Whole::Shl, false),
        LaneOp::ShrU => (Whole::ShrU, false),
        LaneOp::ShrS => (Whole::ShrS, false),
        LaneOp::And => (Whole::And, true),
        LaneOp::Or => (Whole::Or, true),
        LaneOp::Xor => (Whole::Xor, true),
        _ => return None,
    })
}

/// What an operation on vectors does with each float, if it does nothing else.
fn real_of(op: LaneOp) -> Option<std::result::Result<Real, RealOne>> {
    Some(match op {
        LaneOp::Add => Ok(Real::Add),
        LaneOp::Sub => Ok(Real::Sub),
        LaneOp::Mul => Ok(Real::Mul),
        LaneOp::Div => Ok(Real::Div),
        LaneOp::Min => Ok(Real::Min),
        LaneOp::Max => Ok(Real::Max),
        LaneOp::Root => Err(RealOne::Root),
        LaneOp::Neg => Err(RealOne::Neg),
        LaneOp::Abs => Err(RealOne::Abs),
        _ => return None,
    })
}
