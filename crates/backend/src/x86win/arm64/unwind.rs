//! What Windows reads about the code of a program for ARM64: where each function has its return address and the registers of
//! its caller (`.pdata` and `.xdata`).
//!
//! The codes say what each instruction of a prologue did, the last one first, one code for one instruction. So Windows can
//! count how much of a prologue has run, and how much of an epilogue, which has the same codes or some of its own.
//! A function with several epilogues becomes several pieces, each with one epilogue at its end. All but the first begin
//! behind the prologue, which `end_c` in front of its codes says.

use crate::a64::{is_float, Asm, Label, LR, V0};

/// The most bytes that one entry can speak of are 1 MiB. A piece that is longer becomes several, and none is shorter than an epilogue.
const LONGEST: u64 = 1 << 19;

const END: u8 = 0xE4;
/// The end of the codes for what is in this piece. Those behind it are of the function, whose prologue has run.
const END_HERE: u8 = 0xE5;
/// An instruction that changes nothing of this.
pub(crate) const NOTHING: [u8; 1] = [0xE3];
/// `mov x29, sp`
pub(crate) const FRAME: [u8; 1] = [0xE1];

/// The code of one instruction.
pub(crate) type Code = Vec<u8>;

/// `sub sp, sp, #bytes`, a multiple of 16.
fn lower(bytes: u64) -> Code {
    let n = bytes / 16;
    assert!(bytes.is_multiple_of(16) && n < 1 << 24, "a stack pointer that is no multiple of 16, or a frame of 256 MiB");
    match n {
        0..=31 => vec![n as u8],
        32..=2047 => vec![0xC0 | (n >> 8) as u8, n as u8],
        _ => vec![0xE0, (n >> 16) as u8, (n >> 8) as u8, n as u8],
    }
}

/// What `Asm::add_imm` makes of `sp` and minus `bytes`.
pub(crate) fn lowered(bytes: u64) -> Vec<Code> {
    moved(bytes, (bytes as i64).wrapping_neg())
}

/// What it makes of `sp` and `bytes`, in an epilogue.
pub(crate) fn raised(bytes: u64) -> Vec<Code> {
    moved(bytes, bytes as i64)
}

/// `by`: the constant that `x16` gets if `bytes` are too many for two immediates.
fn moved(bytes: u64, by: i64) -> Vec<Code> {
    match bytes {
        0 => Vec::new(),
        _ if crate::a64::add_imm(bytes).is_some() => vec![lower(bytes)],
        _ if bytes < 1 << 24 => vec![lower(bytes & !0xFFF), lower(bytes & 0xFFF)],
        _ => {
            let words = crate::a64::constant(crate::a64::X16, by as u64).len();
            [vec![NOTHING.to_vec(); words], vec![lower(bytes)]].concat()
        }
    }
}

/// Whether a register that has none beside it can be saved by the instruction that lowers the stack pointer by `bytes`.
pub(crate) fn alone_first(bytes: i64) -> bool {
    bytes <= 256
}

/// `r`, or `r` and the one behind it, saved at `sp + at`; `first`: at `sp - at`, where `sp` is from then on.
pub(crate) fn saved(r: u8, both: bool, at: i64, first: bool) -> Code {
    let z = (at / 8) as u16 - u16::from(first);
    assert!(at % 8 == 0 && z < 64 && (!first || both || alone_first(at)), "no code for {at}");
    // The number of the register, and the bits in front of that.
    let (float, x) = if is_float(r) { (true, r - V0 - 8) } else { (false, r - 19) };
    assert!(if float { x < 8 } else { x <= LR - 19 }, "a register that no function keeps for its caller");
    let (kind, bits) = match (float, both, first) {
        (false, true, false) => (0b11_0010, 6),
        (false, true, true) => (0b11_0011, 6),
        (false, false, false) => (0b11_0100, 6),
        (false, false, true) => (0b110_1010, 5),
        (true, true, false) => (0b110_1100, 6),
        (true, true, true) => (0b110_1101, 6),
        (true, false, false) => (0b110_1110, 6),
        (true, false, true) => (0b1101_1110, 5),
    };
    let word: u16 = if float || bits == 5 { kind << (bits + if float { 3 } else { 4 }) } else { kind << 10 };
    (word | u16::from(x) << bits | z).to_be_bytes().to_vec()
}

/// `x29` and the return address at `sp + at`, or `first` below it.
pub(crate) fn frame_record(at: i64, first: bool) -> Code {
    let z = (at / 8) as u8 - u8::from(first);
    assert!(at % 8 == 0 && z < 64);
    vec![if first { 0x80 } else { 0x40 } | z]
}

/// A piece of the code.
pub(crate) struct Unwind {
    start: Label,
    end: Label,
    /// Whether it begins with the prologue.
    whole: bool,
    /// What each instruction of the prologue did, in their order.
    prologue: Vec<Code>,
    /// If it ends with an epilogue: what its instructions undo, in their order, without what leaves the function.
    epilogue: Option<Vec<Code>>,
    /// Where that begins. It is one instruction, or three if they go to a function that is far away.
    leaves: Option<Label>,
    /// Whether an exception that gets here ends the program (`uncaught` in `system.rt`).
    guard: bool,
}

/// The pieces of a function while its code is written.
pub(crate) struct Pieces {
    open: Option<(Label, bool)>,
    pub(crate) prologue: Vec<Code>,
    /// Behind the epilogue, if [`Pieces::leave`] was told.
    leaves: Option<Label>,
    guard: bool,
    done: Vec<Unwind>,
}

impl Pieces {
    /// `prologue`: what each of its instructions does.
    pub(crate) fn new(prologue: Vec<Code>, guard: bool) -> Pieces {
        Pieces { open: None, prologue, leaves: None, guard, done: Vec::new() }
    }

    fn here(asm: &mut Asm) -> Label {
        let l = asm.label();
        asm.bind(l);
        l
    }

    /// The prologue begins here, or code that runs behind it.
    pub(crate) fn begin(&mut self, asm: &mut Asm, prologue: bool) {
        if self.open.is_none() {
            self.open = Some((Pieces::here(asm), prologue));
        }
    }

    /// The epilogue has run, and what comes now leaves the function. Without this it is one instruction.
    pub(crate) fn leave(&mut self, asm: &mut Asm) {
        self.leaves = self.open.is_some().then(|| Pieces::here(asm));
    }

    /// The code from here on is not within the frame, or `epilogue` ends here.
    pub(crate) fn end(&mut self, asm: &mut Asm, epilogue: Option<Vec<Code>>) {
        let Some((start, whole)) = self.open.take() else { return };
        let (end, leaves) = (Pieces::here(asm), self.leaves.take());
        // Without a prologue there is nothing to undo.
        if !self.prologue.is_empty() {
            self.done.push(Unwind { start, end, whole, prologue: self.prologue.clone(), epilogue, leaves, guard: self.guard });
        }
    }

    pub(crate) fn done(mut self, asm: &mut Asm) -> Vec<Unwind> {
        self.end(asm, None);
        self.done
    }
}

/// How many bytes the code has that begins with `b`.
#[cfg(test)]
fn size(b: u8) -> usize {
    match b {
        0xC0..=0xDF => 2,
        0xE0 => 4,
        _ => 1,
    }
}

/// The instructions of what a record speaks of, the first instruction and the number of the first code of each epilogue, and the codes.
#[cfg(test)]
pub(super) fn parts(record: &[u8]) -> (usize, Vec<(usize, usize)>, Vec<Code>) {
    let word = |k: usize| u32::from_le_bytes(record[4 * k..4 * k + 4].try_into().expect("4 bytes"));
    let (count, words) = (word(0) >> 22 & 31, word(0) >> 27);
    let alone = word(0) >> 21 & 1 == 1;
    let long = count == 0 && words == 0;
    let (count, words) = if long { (word(1) & 0xFFFF, word(1) >> 16 & 0xFF) } else { (count, words) };
    let first = 1 + usize::from(long);
    let scopes: Vec<u32> = if alone { Vec::new() } else { (0..count as usize).map(|k| word(first + k)).collect() };
    let mut at = 4 * (first + scopes.len());
    let (from, end) = (at, at + 4 * words as usize);
    let (mut codes, mut places) = (Vec::new(), std::collections::HashMap::new());
    while at < end {
        places.insert(at - from, codes.len());
        codes.push(record[at..at + size(record[at])].to_vec());
        at += size(record[at]);
    }
    let bytes = (word(0) & 0x3FFFF) as usize;
    let epilogues = if alone {
        // The end of the function says where it begins.
        let index = places[&(count as usize)];
        let steps = codes[index..].iter().take_while(|c| c[0] != END).count();
        vec![(bytes - steps - 1, index)]
    } else {
        scopes.iter().map(|s| ((s & 0x3FFFF) as usize, places[&((s >> 22) as usize)])).collect()
    };
    (bytes, epilogues, codes)
}

impl Unwind {
    /// The third is where it is left, or once more the end.
    pub(super) fn labels(&self) -> [Label; 3] {
        [self.start, self.end, self.leaves.unwrap_or(self.end)]
    }

    /// The entries for the piece whose [`Unwind::labels`] are at these places: each one's place, and what it says. `guard`: what Windows calls for an
    /// exception.
    pub(super) fn entries(&self, [start, end, leaves]: [u64; 3], guard: Option<u32>) -> Vec<(u64, u64, Vec<u8>)> {
        // The first of the instructions that leave has no code. The others do nothing that counts.
        let more = ((end - leaves) / 4).saturating_sub(1) as usize;
        let epilogue = self.epilogue.as_ref().map(|e| [&e[..], &vec![NOTHING.to_vec(); more]].concat());
        let mut out = Vec::new();
        let (mut at, mut whole) = (start, self.whole);
        while end > at {
            let last = end - at <= 2 * LONGEST - 4;
            let to = if last { end } else { at + LONGEST };
            out.push((at, to, self.record(to - at, whole, epilogue.as_ref().filter(|_| last), guard.filter(|_| self.guard))));
            (at, whole) = (to, false);
        }
        out
    }

    fn record(&self, bytes: u64, whole: bool, epilogue: Option<&Vec<Code>>, guard: Option<u32>) -> Vec<u8> {
        let mut codes: Vec<u8> = if whole { Vec::new() } else { vec![END_HERE] };
        let undo: Vec<&Code> = self.prologue.iter().rev().collect();
        let first = codes.len();
        codes.extend(undo.iter().flat_map(|c| c.iter()));
        codes.push(END);
        // The epilogue has the same steps as the last of these, or its own.
        let epilogue = epilogue.map(|steps| {
            let same = undo.len() >= steps.len() && undo[undo.len() - steps.len()..].iter().zip(steps).all(|(a, b)| *a == b);
            let index = if same {
                first + undo[..undo.len() - steps.len()].iter().map(|c| c.len()).sum::<usize>()
            } else {
                let index = codes.len();
                codes.extend(steps.iter().flatten());
                codes.push(END);
                index
            };
            (bytes / 4 - steps.len() as u64 - 1, index as u32)
        });
        codes.resize(codes.len().next_multiple_of(4), NOTHING[0]);
        let words = codes.len() as u32 / 4;
        assert!(words < 256 && epilogue.is_none_or(|(_, index)| index < 1024), "a prologue with too many steps");
        let flags = (bytes / 4) as u32 | u32::from(guard.is_some()) << 20;
        let mut out = Vec::new();
        let mut word = |w: u32| out.extend(w.to_le_bytes());
        match epilogue {
            // The only epilogue, at the end.
            Some((_, index)) if index < 32 && words < 32 => word(flags | 1 << 21 | index << 22 | words << 27),
            _ => {
                let count = u32::from(epilogue.is_some());
                if words < 32 {
                    word(flags | count << 22 | words << 27);
                } else {
                    word(flags);
                    word(count | words << 16);
                }
                epilogue.iter().for_each(|(at, index)| word(*at as u32 | index << 22));
            }
        }
        out.extend(codes);
        out.extend(guard.iter().flat_map(|g| g.to_le_bytes()));
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The table of the documentation of Windows, a line each.
    #[test]
    fn the_codes_are_those_of_windows() {
        assert_eq!(lower(496), [0x1F]);
        assert_eq!(lower(512), [0xC0, 0x20]);
        assert_eq!(lower(32752), [0xC7, 0xFF]);
        assert_eq!(lower(32768), [0xE0, 0, 8, 0]);
        assert_eq!(saved(19, true, 32, true), [0xCC, 3]);
        assert_eq!(saved(21, true, 16, false), [0xC8, 0x82]);
        assert_eq!(saved(27, true, 504, false), [0xCA, 0x3F]);
        assert_eq!(saved(LR, false, 64, false), [0xD2, 0xC8]);
        assert_eq!(saved(LR, false, 16, true), [0xD5, 0x61]);
        assert_eq!(saved(V0 + 8, true, 32, false), [0xD8, 4]);
        assert_eq!(saved(V0 + 14, true, 64, true), [0xDB, 0x87]);
        assert_eq!(saved(V0 + 9, false, 8, false), [0xDC, 0x41]);
        assert_eq!(saved(V0 + 9, false, 16, true), [0xDE, 0x21]);
        assert_eq!(frame_record(16, true), [0x81]);
        assert_eq!(frame_record(16, false), [0x42]);
        assert_eq!(lowered(4096 + 16), [vec![0xC1, 0], vec![1]]);
        for code in [lower(16), lower(512), lower(1 << 20), saved(19, true, 0, false), FRAME.to_vec()] {
            assert_eq!(size(code[0]), code.len());
        }
    }

    fn piece(whole: bool, prologue: Vec<Code>, epilogue: Option<Vec<Code>>) -> Unwind {
        let mut asm = Asm::new(crate::a64::Reach::FULL);
        let l = asm.label();
        Unwind { start: l, end: l, whole, prologue, epilogue, leaves: None, guard: true }
    }

    #[test]
    fn an_epilogue_shares_the_codes_of_the_prologue() {
        let prologue = vec![frame_record(16, true), FRAME.to_vec(), lower(32)];
        let epilogue = vec![FRAME.to_vec(), frame_record(16, true)];
        let u = piece(true, prologue.clone(), Some(epilogue.clone()));
        // 10 instructions, one epilogue from code 1 on, one word of codes.
        assert_eq!(u.entries([0, 40, 40], None), [(0, 40, vec![10, 0, 0x60, 8, 2, 0xE1, 0x81, END])]);
        // Behind the prologue the first code says so. What Windows calls is behind the codes.
        let u = piece(false, prologue.clone(), Some(epilogue));
        assert_eq!(
            u.entries([0, 40, 36], Some(0x1234)),
            [(0, 40, vec![10, 0, 0xB0, 0x10, END_HERE, 2, 0xE1, 0x81, END, 0xE3, 0xE3, 0xE3, 0x34, 0x12, 0, 0])]
        );
        let u = piece(false, prologue, None);
        assert_eq!(u.entries([8, 48, 48], None)[0].2[..4], [10, 0, 0, 0x10]);
    }

    /// What each instruction does to the stack pointer, by the instruction itself.
    fn moves(words: &[u32]) -> Vec<i64> {
        let mut x16 = 0;
        let one = |w: &u32| {
            let (part, at) = (i64::from(w >> 5 & 0xFFFF), 16 * (w >> 21 & 3));
            match (w >> 23, w & 0x3FF) {
                (0b1_0010_0010, 0x3FF) => i64::from(w >> 10 & 0xFFF) << (12 * (w >> 22 & 1)),
                (0b1_1010_0010, 0x3FF) => -(i64::from(w >> 10 & 0xFFF) << (12 * (w >> 22 & 1))),
                (0b1_0001_0110, 0x3FF) => x16,
                (kind @ (0b1_0010_0101 | 0b1_1010_0101 | 0b1_1110_0101), low) if low & 31 == 16 => {
                    x16 = match kind {
                        0b1_0010_0101 => !(part << at),
                        0b1_1010_0101 => part << at,
                        _ => x16 & !(0xFFFF << at) | part << at,
                    };
                    0
                }
                // `orr x16, xzr, #ones`, a row of ones that is turned.
                (0b1_0110_0100, 0x3F0) if w >> 22 & 1 == 1 => {
                    x16 = ((2_u64 << (w >> 10 & 63)) - 1).rotate_right(w >> 16 & 63) as i64;
                    0
                }
                _ => panic!("what is {w:08x}?"),
            }
        };
        words.iter().map(one).collect()
    }

    /// Up and down the constant has another sign, and may need another number of instructions.
    #[test]
    fn a_frame_of_any_size_has_a_code_for_each_instruction() {
        let sizes = [16, 4080, 4096, 4112, 8192, 65552, (1 << 24) - 16, 1 << 24, (1 << 24) + 16, 0x0123_4560, 0x0FFF_0000, (1 << 28) - 16];
        for bytes in sizes {
            for (by, codes) in [(-(bytes as i64), lowered(bytes)), (bytes as i64, raised(bytes))] {
                let mut asm = Asm::new(crate::a64::Reach::FULL);
                asm.add_imm(crate::a64::SP, crate::a64::SP, by);
                let made = asm.finish_with(0, 1 << 20, |_| 0, &[]).expect("small").code;
                let words: Vec<u32> = made.chunks(4).map(|w| u32::from_le_bytes(w.try_into().expect("4 bytes"))).collect();
                let want: Vec<Code> =
                    moves(&words).iter().map(|m| if *m == 0 { NOTHING.to_vec() } else { lower(m.unsigned_abs()) }).collect();
                assert_eq!(codes, want, "{by}");
            }
        }
        assert_ne!(lowered(1 << 24).len(), raised((1 << 24) + 16).len());
    }

    /// Behind an epilogue is one instruction, or three to a function that is far away: the two more are part of what the record counts.
    #[test]
    fn a_far_jump_belongs_to_the_epilogue() {
        for (between, near) in [(0, true), (100, false)] {
            let mut asm = Asm::new(crate::a64::Reach::NEAR);
            let to = asm.label();
            let mut pieces = Pieces::new(vec![lower(32)], false);
            pieces.begin(&mut asm, true);
            asm.add_imm(crate::a64::SP, crate::a64::SP, -32);
            asm.add_imm(crate::a64::SP, crate::a64::SP, 32);
            pieces.leave(&mut asm);
            asm.jump(to);
            pieces.end(&mut asm, Some(raised(32)));
            (0..between).for_each(|_| asm.put(crate::a64::RET));
            asm.bind(to);
            asm.put(crate::a64::RET);
            let all = pieces.done(&mut asm);
            let made = asm.finish_with(0, 1 << 20, |_| 0, &all[0].labels()).expect("small");
            let record = all[0].entries([made.labels[0], made.labels[1], made.labels[2]], None).remove(0).2;
            let (bytes, epilogues, codes) = parts(&record);
            let (start, index) = epilogues[0];
            let steps: Vec<&[u8]> = codes[index..].iter().take_while(|c| c[0] != END).map(|c| &c[..]).collect();
            let want: &[&[u8]] = if near { &[&[2]] } else { &[&[2], &NOTHING, &NOTHING] };
            assert_eq!((bytes, start, &steps[..]), (if near { 3 } else { 5 }, 1, want));
        }
    }

    /// A function of more than 1 MiB has an entry for each part, and only the last one the epilogue.
    #[test]
    fn a_long_function_has_several_entries() {
        let u = piece(true, vec![lower(16)], Some(vec![lower(16)]));
        let all = u.entries([4, 4 + (3 << 20), 4 + (3 << 20)], None);
        assert_eq!(all.first().map(|e| e.0), Some(4));
        assert_eq!(all.last().map(|e| e.1), Some(4 + (3 << 20)));
        assert!(all.windows(2).all(|w| w[0].1 == w[1].0));
        assert!(all.iter().all(|e| (LONGEST..1 << 20).contains(&(e.1 - e.0))));
        assert_eq!(all.iter().map(|e| e.2[2] >> 5 & 1).collect::<Vec<_>>(), [vec![0; all.len() - 1], vec![1]].concat());
        assert_eq!((all[0].2[4], all[1].2[4]), (1, END_HERE));
    }

    /// Too many codes for the short form of the header.
    #[test]
    fn a_large_frame_has_a_longer_header() {
        let steps: Vec<Code> = (0..64).flat_map(|_| [lower(2048), NOTHING.to_vec()]).collect();
        let u = piece(true, steps, Some(vec![lower(2048 * 64)]));
        let r = &u.entries([0, 4096, 4096], None)[0].2;
        assert_eq!(r[..4], 1024_u32.to_le_bytes());
        // 64 codes of three bytes and the end, then the epilogue with four and one: 50 words. It starts 2 instructions before the end.
        assert_eq!(r[4..8], [1, 0, 50, 0]);
        assert_eq!(r[8..12], (1022_u32 | 193 << 22).to_le_bytes());
        assert_eq!(r.len(), 12 + 4 * 50);
    }
}
