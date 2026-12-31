//! Which general registers an instruction names. No program may name `x18`: Windows and macOS keep it for themselves.

use super::{Asm, Item, V0};
use crate::BackendError;

/// The register of the system.
const OF_THE_SYSTEM: u8 = 18;
/// `ldr x0, [x18, #0x10]`: where the stack of the thread ends (`stack_end` in `x86win/arm64/lang.rs`).
const STACK_END: u32 = 0xF940_0A40;

/// A bit for each of `x0` to `x30` that the instruction reads, writes or has in an address. Knows the instructions of `a64.rs`.
pub(crate) fn names(w: u32) -> u32 {
    let field = |at: u32| (1 << (w >> at & 31)) & (u32::MAX >> 1);
    let bit = |at: u32| w >> at & 1 == 1;
    let (t, n, m, a) = (field(0), field(5), field(16), field(10));
    let if_set = |yes: bool, r: u32| if yes { r } else { 0 };
    let vector = bit(26);
    match w >> 25 & 15 {
        // One operand is in the instruction.
        0b1000 | 0b1001 => match w >> 23 & 7 {
            0 | 1 | 5 => t,
            7 => t | n | m,
            _ => t | n,
        },
        // Jumps, and what is about the system
        0b1010 | 0b1011 => match w >> 24 {
            0xD6 => n,
            0x34..=0x37 | 0xB4..=0xB7 | 0xD5 => t,
            _ => 0,
        },
        // Loads and stores
        0b0100 | 0b0110 | 0b1100 | 0b1110 => {
            let value = if_set(!vector, t);
            match w >> 28 & 3 {
                0 if vector => n | if_set(bit(23), m),
                0 => t | n | m | a,
                1 => value,
                2 => value | n | if_set(!vector, a),
                _ => value | n | if_set(!bit(24) && bit(21) && matches!(w >> 10 & 3, 0 | 2), m),
            }
        }
        // Registers only
        0b0101 | 0b1101 => match (w >> 24 & 31, w >> 21 & 7) {
            (0b11011, _) => t | n | m | a,
            (0b11010, 0b110) if bit(30) => t | n,
            (0b11010, 0b010) => n | if_set(!bit(11), m),
            _ => t | n | m,
        },
        // Floats and vectors: those that move to or from general registers
        0b0111 | 0b1111 => {
            if w & 0x5F20_FC00 == 0x1E20_0000 {
                return if matches!(w >> 16 & 7, 2 | 3 | 7) { n } else { t };
            }
            match (w & 0xBFE0_8400 == 0x0E00_0400, w >> 11 & 15) {
                (true, 1) => n,
                (true, 5 | 7) => t,
                _ if w & 0xFFE0_FC00 == 0x4E00_1C00 => n,
                _ => 0,
            }
        }
        _ => 0,
    }
}

impl Asm {
    /// `Err` if an instruction among the first `words` names the register of the system.
    pub(super) fn leaves_the_system_alone(&self, words: usize) -> Result<(), BackendError> {
        let is = |r: u8| r == OF_THE_SYSTEM;
        let item = |i: &Item| match *i {
            Item::Zero(_, r, _) | Item::Bit(_, r, _, _) | Item::Address(r, _) | Item::Data(r, _) => is(r),
            Item::Load(_, r, _) => r < V0 && is(r),
            Item::Jump(_) | Item::Call(_) | Item::If(..) | Item::Align(_) | Item::Distance(..) => false,
        };
        let mut data = self.data.iter().peekable();
        let mut wrong = self.items.iter().any(|(_, i)| item(i));
        for (at, w) in (0..).zip(&self.words[..words]) {
            while data.next_if(|(first, n)| first + n <= at).is_some() {}
            let code = data.peek().is_none_or(|(first, _)| *first > at);
            wrong |= code && names(*w) >> OF_THE_SYSTEM & 1 == 1 && *w != STACK_END;
        }
        if wrong {
            return Err(BackendError::new("an instruction names x18, which belongs to the system"));
        }
        Ok(())
    }
}
