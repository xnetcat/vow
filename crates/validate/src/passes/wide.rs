//! How many words the operands and the results of an instruction have.

use crate::meaning::{LaneOp, Meaning};
use crate::{Arg, Does, Function, Inst, Memory};

/// Whether each result has as many words as the instruction makes, and each operand as many as it takes. A term says what a value is and not how
/// many words it has: as long as this holds for both graphs, two values that are the same term have as many.
pub(super) fn fits(f: &Function, i: &Inst) -> bool {
    let of = |a: &Arg| if let Arg::Value(v) = a { f.words.get(*v as usize).copied().unwrap_or(0) } else { 1 };
    let arg = |k: usize| i.args.get(k).map_or(0, of);
    let result = i.results.first().map(|v| f.words.get(*v as usize).copied().unwrap_or(0));
    let gives = |n: u8| i.results.len() <= 1 && result.is_none_or(|w| w == n);
    let take = |n: u8| i.args.iter().all(|a| of(a) == n);
    match i.does {
        // Those of both graphs are compared with each other.
        Does::Call(_) | Does::Routine(_) => return true,
        Does::Copy => return gives(arg(0)),
        Does::Const(_) => return gives(1) || gives(2),
        Does::Secret(_) | Does::Held(_) => return gives(1),
        Does::Compute | Does::Effect => {}
    }
    match &i.memory {
        Memory::Nothing => {}
        Memory::Runtime(_) => return gives(1),
        Memory::Address(a) => return of(&a.base) == 1 && of(&a.index) == 1 && gives(1),
        Memory::Below(_) => return i.results.is_empty(),
        Memory::Access(a) => {
            let moved = u8::try_from(a.bytes / 8).map_or(0, |n| n.max(1));
            return of(&a.base) == 1
                && of(&a.index) == 1
                && match (a.load, a.store) {
                    (true, false) if i.meaning == Meaning::Elsewhere => gives(moved),
                    // What it stores comes last. A number that is made a binary32 one before that is not in `value`.
                    (false, true) => i.args.last().is_some_and(|v| of(v) == moved) && i.results.is_empty(),
                    // What computes with a word of the memory has nothing but words.
                    _ => take(1) && gives(1),
                };
        }
    }
    match i.meaning {
        // The words that it moves.
        Meaning::Elsewhere => {
            // Of four words a term has the two halves and not each word.
            let there = i.words.iter().all(|(k, word)| *word < arg(usize::from(*k)) && arg(usize::from(*k)) <= 2);
            there && (gives(1) && i.words.len() <= 1 || gives(2))
        }
        Meaning::Same => gives(arg(0)),
        Meaning::Choose(..) => arg(0) == 1 && arg(1) == 1 && arg(2) == arg(3) && gives(arg(2)),
        Meaning::PairWhole(_) | Meaning::PairReal(_) => arg(0) == 2 && arg(1) == 2 && gives(2),
        Meaning::PairShift(..) | Meaning::PairOne(_) => arg(0) == 2 && gives(2),
        Meaning::Lanes { op, wide, lane: _ } => {
            let all = if wide { 4 } else { 2 };
            let vectors = || i.args.iter().all(|a| matches!(a, Arg::Const(_)) || of(a) == all);
            match op {
                // Of these it takes the lowest word.
                LaneOp::Splat | LaneOp::Repeat => gives(all),
                LaneOp::Shl | LaneOp::ShrU | LaneOp::ShrS => arg(0) == all && gives(all),
                LaneOp::Low | LaneOp::High => arg(0) == 4 && gives(2),
                LaneOp::Join => arg(0) == 2 && arg(1) == 2 && gives(4),
                LaneOp::Bits | LaneOp::Total | LaneOp::TotalOfBoth => vectors() && gives(1),
                _ => vectors() && gives(all),
            }
        }
        _ => take(1) && gives(1),
    }
}
