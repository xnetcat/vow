//! What a routine without calls destroys: every register that an instruction in it writes, unless it has stored the
//! register before and reads it back. For the loops in vector instructions, whose code the compiler makes for each
//! program.
//!
//! Such a routine may make room on the stack, also at a multiple of the size of a vector. Then it keeps the stack
//! pointer of its caller there, and takes it from there at the end.

use crate::machine::{Flow, Item, Kept, Reg, Slot, SpChange, Step, Write, LANES, REGS, SP};
use crate::{arm64, x86, Arch, Image};
use std::collections::{BTreeMap, HashMap};

/// What is known at an address of the code. Places on the stack count from the stack pointer there.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Here {
    /// The stack pointer is so many bytes below where it was at the start, or at least so many if it is aligned.
    room: i64,
    aligned: bool,
    /// The register that has the stack pointer of the start, and where that is on the stack.
    copy: Option<Reg>,
    pointer: Option<i64>,
    /// The registers that may have an address on the stack, one bit each: nothing is stored there by them, as nobody knows
    /// where that is.
    near: u64,
    /// Words of registers that are as they were at the start.
    kept: Kept,
    /// Where such words are on the stack.
    stored: BTreeMap<i64, usize>,
    /// The register that the last instruction gave a constant, for jumps that go far on ARM64.
    constant: Option<(Reg, u64)>,
}

const NOT_FOLLOWED: &str = "it moves the stack pointer in a way that nobody follows";

impl Here {
    /// What is known if one or the other holds. `None`: the stack pointer is in different places.
    fn or(&self, other: &Here) -> Option<Here> {
        if (self.room, self.aligned) != (other.room, other.aligned) {
            return None;
        }
        Some(Here {
            room: self.room,
            aligned: self.aligned,
            copy: self.copy.filter(|_| self.copy == other.copy),
            pointer: self.pointer.filter(|_| self.pointer == other.pointer),
            near: self.near | other.near,
            kept: self.kept.and(other.kept),
            stored: self.stored.iter().filter(|(at, c)| other.stored.get(at) == Some(c)).map(|(at, c)| (*at, *c)).collect(),
            constant: self.constant.filter(|_| self.constant == other.constant),
        })
    }

    fn moved(&mut self, by: i64) {
        if by != 0 {
            self.room -= by;
            self.pointer = None;
            self.stored = self.stored.iter().map(|(at, c)| (at - by, *c)).collect();
        }
    }

    /// `down`: how far the stack pointer has just moved down, as addresses count from where it was.
    fn write(&mut self, w: &Write, s: &Step, down: i64, before: &Here) -> Result<(), String> {
        let word = |s: Slot| match s {
            Slot::Reg(r, lane) => Some(r as usize * LANES + lane as usize).filter(|c| before.kept.has(*c)),
            Slot::At(a) if a.base == Some(SP) && !a.index => before.stored.get(&a.disp).copied(),
            Slot::At(_) => None,
        };
        let from = if let Item::Of(s) = w.from { word(s) } else { None };
        match w.to {
            Slot::Reg(r, lane) => {
                let cell = r as usize * LANES + lane as usize;
                if from == Some(cell) {
                    self.kept.add(cell);
                } else {
                    self.kept.remove(cell);
                }
                if lane == 0 {
                    let near = match w.from {
                        Item::Of(Slot::At(a)) => a.base == Some(SP) && (a.index || before.pointer == Some(a.disp)),
                        Item::Sum(SP, _) | Item::SpAnd(..) => true,
                        Item::Const(_) => false,
                        _ => s.reads & before.near != 0 && s.load.is_none(),
                    };
                    self.near = self.near & !(1 << r) | u64::from(near) << r;
                    self.copy = self.copy.filter(|c| *c != r);
                    if w.from == Item::Sum(SP, 0) && before.room == 0 {
                        self.copy = Some(r);
                    }
                }
            }
            Slot::At(a) if a.base == Some(SP) => {
                let at = a.disp + down;
                let end = at + i64::from(w.bytes);
                if a.index || at < 0 || end > self.room {
                    return Err("it writes to the stack outside of its own part".into());
                }
                self.pointer = self.pointer.filter(|p| end <= *p || p + 8 <= at);
                self.stored.retain(|p, _| end <= *p || p + 8 <= at);
                if w.bytes == 8 {
                    if before.copy.is_some_and(|r| w.from == Item::Of(Slot::Reg(r, 0))) {
                        self.pointer = Some(at);
                    }
                    if let Some(c) = from {
                        self.stored.insert(at, c);
                    }
                }
            }
            Slot::At(a) => {
                let of = |r: Option<Reg>| r.is_some_and(|r| r < 64 && before.near >> r & 1 == 1);
                if of(a.base) || of(s.scaled.map(|x| x.0)) {
                    return Err("it writes to the stack by another register than the stack pointer".into());
                }
            }
        }
        Ok(())
    }

    fn step(&mut self, s: &Step) -> Result<(), String> {
        let by = if let SpChange::Add(k) = s.sp { k } else { 0 };
        if by != 0 && self.aligned || by > self.room {
            return Err(NOT_FOLLOWED.into());
        }
        let before = self.clone();
        // What an instruction writes that makes room is in the new part, and one that gives it back reads there.
        self.moved(by.min(0));
        for w in &s.writes {
            // The upper words that a machine has are gone if the lowest one is written alone.
            if let Slot::Reg(r, 0) = w.to {
                (1..LANES).for_each(|lane| self.kept.remove(r as usize * LANES + lane));
            }
        }
        for w in &s.writes {
            self.write(w, s, -by.min(0), &before)?;
        }
        self.moved(by.max(0));
        match s.sp {
            SpChange::Add(_) => {}
            SpChange::Align(_) => {
                self.aligned = true;
                self.pointer = None;
                self.stored.clear();
            }
            SpChange::Load(a) if a.base == Some(SP) && !a.index && self.pointer == Some(a.disp) => {
                (self.room, self.aligned, self.pointer) = (0, false, None);
                self.stored.clear();
            }
            _ => return Err(NOT_FOLLOWED.into()),
        }
        Ok(())
    }
}

/// The words of registers that the routine at `start` leaves as they are.
pub(crate) fn follow(image: &Image, start: u64) -> Result<Kept, (u64, String)> {
    let mut kept = Kept::ALL;
    let mut seen: HashMap<u64, Here> = HashMap::new();
    let (room, stored) = (0, BTreeMap::new());
    let first = Here { room, aligned: false, copy: None, pointer: None, near: 0, kept: Kept::ALL, stored, constant: None };
    let mut work = vec![(start, first)];
    let mut step = Step::default();
    while let Some((at, mut here)) = work.pop() {
        if let Some(old) = seen.get(&at) {
            // Where ways meet, only what holds on both is known.
            let both = old.or(&here).ok_or((at, "the stack pointer is in different places on two ways".into()))?;
            if both == *old {
                continue;
            }
            here = both;
        }
        seen.insert(at, here.clone());
        let bytes = at.checked_sub(image.origin).and_then(|k| image.code.get(k as usize..)).unwrap_or(&[]);
        let decoded = match image.arch {
            Arch::X86_64 => x86::decode(bytes, at, false, &mut step),
            Arch::Arm64 => arm64::decode(bytes, at, &mut step),
        };
        decoded.map_err(|m| (at, m))?;
        if step.flow == Flow::Ret {
            if here.room != 0 || here.aligned {
                return Err((at, "it returns with another stack pointer".into()));
            }
            if image.arch == Arch::Arm64 && !here.kept.has(arm64::LR as usize * LANES) {
                return Err((at, "it returns to something else than its caller".into()));
            }
            kept = kept.and(here.kept);
            continue;
        }
        here.step(&step).map_err(|m| (at, m))?;
        if image.arch == Arch::X86_64 && x86::clears_upper(bytes) {
            (16..REGS).for_each(|r| (2..LANES).for_each(|lane| here.kept.remove(r * LANES + lane)));
        }
        let before = here.constant;
        here.constant = step.constant(before);
        let next = at + step.len;
        match step.flow {
            Flow::JumpTo(r) if before.is_some_and(|(x, _)| x == r) => work.extend(before.map(|(_, to)| (to, here))),
            Flow::Next => work.push((next, here)),
            Flow::Jump(to) => work.push((to, here)),
            Flow::Branch(to) => work.extend([(to, here.clone()), (next, here)]),
            Flow::Stop => {}
            other => return Err((at, format!("a routine that should call nothing has {other:?}"))),
        }
    }
    Ok(kept)
}
