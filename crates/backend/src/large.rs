//! Pages of 2 MB for the heap, for as long as Linux has some at hand.
//!
//! The program asks for them once, for the whole heap (`madvise(MADV_HUGEPAGE)`). With the usual settings that also
//! allows the kernel to move other memory about while the program waits, whenever it touches 2 MB that are new and none are
//! free. On a machine that has run for weeks there often are none however much memory is free, and each try takes
//! milliseconds in vain: a program can spend five times as long there as on its own work.
//!
//! So `grow` looks at what the wish is worth. If it opened 2 MB that nothing was in before, it touches them, which the
//! program is about to do, takes the time, and asks the kernel (`mincore`) whether a part that was not touched is there as well.
//! Then [`after`] decides. The heap stops asking (`MADV_NOHUGEPAGE`) for good when one try gave small pages, or when two in a row
//! were slow: then there are large ones, but each has to be made first.
//!
//! A heap that grows by less than 2 MB at a time never gets here, and makes no call that it did not make before.

use crate::a64::{self, Cc, Logic, Mem, Shift, SP, ZR};
use crate::a64low::MEMORY;
use crate::a64opt::{RESERVED, WISH};
use crate::x86::Label;
use crate::x86opt::{self, address, alu_imm, based, enc, mov_r_imm, mov_r_rm, mov_rm_r, Rm, HEAP};
use crate::{x86, x86c};

/// The size of a large page, and the least that `mincore` is asked about.
const LARGE: i32 = 2 << 20;
const SMALL: i32 = 4096;

/// The word that keeps the decision: 0 or [`WARNED`] as long as the heap asks, and [`STOPPED`] after that.
#[cfg(test)]
const ASKING: u64 = 0;
#[cfg(test)]
const WARNED: u64 = 1;
const STOPPED: i64 = 2;

/// A page is slow from this many ticks of an x86-64 processor on, which are 1 to 2 ms. To clear a large page takes a
/// tenth of it.
const SLOW: i32 = 4 << 20;
/// The same on ARM64, where the clock says how many ticks a second has: 2^-10 of them, 1 ms.
const SLOW_SHIFT: u8 = 10;

/// What the machine code below does with the word: the rule in one place, for the tests.
#[cfg(test)]
fn after(word: u64, large: bool, slow: bool) -> u64 {
    match (large, slow) {
        (false, _) => STOPPED as u64,
        (true, false) => ASKING,
        (true, true) => word + 1,
    }
}

const RAX: u8 = 0;
const RCX: u8 = 1;
const RDX: u8 = 2;
const RSP: u8 = 4;
const RSI: u8 = 6;
const RDI: u8 = 7;
const R9: u8 = 9;
const R10: u8 = 10;

fn syscall(asm: &mut x86::Asm, number: i64) {
    mov_r_imm(asm, RAX, number, false);
    asm.bytes(&[0x0F, 0x05]);
}

/// `rax` = the ticks of the processor. Destroys `rdx`.
fn ticks(asm: &mut x86::Asm) {
    asm.bytes(&[0x0F, 0x31]); // rdtsc
    asm.bytes(&[0x48, 0xC1, 0xE2, 0x20]); // shl rdx, 32
    asm.bytes(&[0x48, 0x09, 0xD0]); // or rax, rdx
}

/// In `grow`, behind `mprotect`: `r10` is how much of the heap could be used before, `r9` how much can be now. Keeps `r8` and `r9`.
pub(crate) fn look(asm: &mut x86::Asm, wish: Rm, reserved: Rm) {
    let skip = asm.label();
    enc(asm, true, false, &[0x83], 7, wish); // cmp qword [WISH], STOPPED
    asm.bytes(&[STOPPED as u8]);
    asm.jcc(x86opt::CC_E, skip);
    // rdi = the first large page behind what could be used before
    enc(asm, true, false, &[x86opt::LEA], RDI, based(R10, HEAP + LARGE - 1));
    x86c::moved(asm, RDI);
    alu_imm(asm, 4, Rm::R(RDI), -LARGE);
    enc(asm, true, false, &[x86opt::LEA], RSI, based(R9, HEAP));
    x86c::moved(asm, RSI);
    enc(asm, true, false, &[x86opt::LEA], RCX, based(RDI, LARGE));
    enc(asm, true, false, &[x86opt::CMP], RCX, Rm::R(RSI));
    asm.jcc(x86opt::CC_A, skip);
    ticks(asm);
    mov_r_rm(asm, R10, Rm::R(RAX));
    // `mov qword [rdi], 0`, as it is: `rdi` is a pointer, and `enc` would count from `gs` in a library.
    asm.bytes(&[0x48, 0xC7, 0x07, 0, 0, 0, 0]);
    ticks(asm);
    enc(asm, true, false, &[x86opt::SUB], RAX, Rm::R(R10));
    mov_r_rm(asm, R10, Rm::R(RAX));
    asm.bytes(&[0x6A, 0x00]); // push 0
    alu_imm(asm, 0, Rm::R(RDI), LARGE / 2);
    mov_r_imm(asm, RSI, i64::from(SMALL), false);
    mov_r_rm(asm, RDX, Rm::R(RSP));
    syscall(asm, 27); // mincore. If it is not allowed, the 0 stays there.
    asm.bytes(&[0x59]); // pop rcx
    decide(asm, wish, skip);
    address(asm, RDI, i64::from(HEAP));
    mov_r_rm(asm, RSI, reserved);
    mov_r_imm(asm, RDX, 15, false); // MADV_NOHUGEPAGE
    syscall(asm, 28); // madvise
    asm.bind(skip);
}

/// From the ticks in `r10` and the byte of `mincore` in `rcx`: the new word. To `go_on` as long as the heap asks.
fn decide(asm: &mut x86::Asm, wish: Rm, go_on: Label) {
    let (fast, large) = (asm.label(), asm.label());
    mov_r_imm(asm, RDX, 0, false);
    alu_imm(asm, 7, Rm::R(R10), SLOW);
    asm.jcc(x86opt::CC_B, fast);
    mov_r_rm(asm, RDX, wish);
    alu_imm(asm, 0, Rm::R(RDX), 1);
    asm.bind(fast);
    asm.bytes(&[0xF6, 0xC1, 0x01]); // test cl, 1
    asm.jcc(x86opt::CC_NE, large);
    mov_r_imm(asm, RDX, STOPPED, false);
    asm.bind(large);
    mov_rm_r(asm, wish, RDX);
    alu_imm(asm, 7, Rm::R(RDX), STOPPED as i32);
    asm.jcc(x86opt::CC_NE, go_on);
}

/// `mrs x, cntvct_el0` and `mrs x, cntfrq_el0`
const COUNT: u32 = 0xD53B_E040;
const FREQUENCY: u32 = 0xD53B_E000;
const ISB: u32 = 0xD503_3FDF;

/// The same on ARM64: `x12` is how much of the heap could be used before, `x13` how much can be now. Destroys `x0`-`x2`, `x8`, `x10` and
/// `x14`-`x17`.
pub(crate) fn look_arm(asm: &mut a64::Asm) {
    let skip = asm.label();
    let large = i64::from(LARGE);
    asm.put(a64::load(Mem::X, 14, MEMORY, WISH));
    asm.put(a64::cmp_imm(14, STOPPED as u64));
    asm.jump_if(Cc::Eq, skip);
    asm.put(a64::add(15, MEMORY, 12));
    asm.mov_imm(10, large - 1);
    asm.put(a64::add(15, 15, 10));
    asm.put(a64::logic_imm(Logic::And, 15, 15, -large as u64));
    asm.put(a64::add(16, MEMORY, 13));
    asm.add_imm(17, 15, large);
    asm.put(a64::cmp(17, 16));
    asm.jump_if(Cc::Hi, skip);
    asm.put(ISB);
    asm.put(COUNT | 10);
    asm.put(ISB);
    asm.put(a64::store(Mem::X, ZR, 15, 0));
    asm.put(ISB);
    asm.put(COUNT | 17);
    asm.put(a64::sub(10, 17, 10));
    asm.add_imm(SP, SP, -16);
    asm.put(a64::store(Mem::X, ZR, SP, 0));
    asm.add_imm(0, 15, large / 2);
    asm.mov_imm(1, i64::from(SMALL));
    asm.add_imm(2, SP, 0);
    asm.mov_imm(8, 232); // mincore
    asm.put(a64::SVC);
    asm.put(a64::load(Mem::X, 1, SP, 0));
    asm.add_imm(SP, SP, 16);
    asm.put(FREQUENCY);
    asm.put(a64::shift_imm(Shift::Lsr, 0, 0, SLOW_SHIFT));
    decide_arm(asm, skip);
    asm.put(a64::mov(0, MEMORY));
    asm.put(a64::load(Mem::X, 1, MEMORY, RESERVED));
    asm.mov_imm(2, 15); // MADV_NOHUGEPAGE
    asm.mov_imm(8, 233); // madvise
    asm.put(a64::SVC);
    asm.bind(skip);
}

/// From the word in `x14`, the ticks in `x10`, those of a slow page in `x0` and the byte of `mincore` in `x1`: the new word.
fn decide_arm(asm: &mut a64::Asm, go_on: a64::Label) {
    let (fast, large) = (asm.label(), asm.label());
    asm.mov_imm(17, 0);
    asm.put(a64::cmp(10, 0));
    asm.jump_if(Cc::Lo, fast);
    asm.add_imm(17, 14, 1);
    asm.bind(fast);
    asm.jump_bit(true, 1, 0, large);
    asm.mov_imm(17, STOPPED);
    asm.bind(large);
    asm.put(a64::store(Mem::X, 17, MEMORY, WISH));
    asm.put(a64::cmp_imm(17, STOPPED as u64));
    asm.jump_if(Cc::Ne, go_on);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Tries one after the other, and the word after each: one without a large page is enough, and so are two slow ones in a row.
    #[test]
    fn a_heap_stops_asking_when_it_does_not_pay() {
        let run = |tries: &[(bool, bool)]| {
            tries.iter().fold(ASKING, |word, (large, slow)| if word == STOPPED as u64 { word } else { after(word, *large, *slow) })
        };
        let (fine, slow, none) = ((true, false), (true, true), (false, false));
        assert_eq!(run(&[]), ASKING);
        assert_eq!(run(&[fine; 9]), ASKING);
        assert_eq!(run(&[none]), STOPPED as u64);
        assert_eq!(run(&[fine, fine, (false, true)]), STOPPED as u64);
        // One can be slow because something else had the processor.
        assert_eq!(run(&[slow]), WARNED);
        assert_eq!(run(&[slow, fine, slow, fine]), ASKING);
        assert_eq!(run(&[slow, slow]), STOPPED as u64);
        assert_eq!(run(&[slow, slow, fine]), STOPPED as u64);
    }

    /// The machine code does what [`after`] says: with given times, so that the machine that this runs on does not matter.
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
    #[test]
    fn the_machine_code_follows_the_rule() {
        // decide(ticks, byte, word, ticks of a slow page) -> whether the heap goes on asking
        type Decide = extern "C" fn(u64, u64, *mut u64, u64) -> u64;
        extern "C" {
            fn mmap(at: *mut u8, bytes: usize, protection: i32, flags: i32, file: i32, from: i64) -> *mut u8;
            fn mprotect(at: *mut u8, bytes: usize, protection: i32) -> i32;
            #[cfg(target_arch = "aarch64")]
            fn __clear_cache(from: *mut u8, to: *mut u8);
        }
        let code = code();
        // SAFETY: new memory that is large enough, and the code is a function of this type.
        let decide: Decide = unsafe {
            let at = mmap(std::ptr::null_mut(), 4096, 3, 0x22, -1, 0);
            assert!(at as isize != -1 && code.len() <= 4096);
            std::ptr::copy_nonoverlapping(code.as_ptr(), at, code.len());
            assert_eq!(mprotect(at, 4096, 5), 0);
            #[cfg(target_arch = "aarch64")]
            __clear_cache(at, at.add(code.len()));
            std::mem::transmute(at)
        };
        let limit = SLOW as u64;
        for before in [ASKING, WARNED] {
            for (ticks, slow) in [(0, false), (limit - 1, false), (limit, true), (limit + 1, true), (1 << 40, true), (u64::MAX, true)] {
                // Only the lowest bit counts.
                for (byte, large) in [(0, false), (1, true), (0xFE, false), (0xFF, true)] {
                    let mut word = before;
                    let goes_on = decide(ticks, byte, &mut word, limit);
                    let expected = after(before, large, slow);
                    assert_eq!((word, goes_on), (expected, u64::from(expected != STOPPED as u64)), "{before} {ticks} {byte}");
                }
            }
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn code() -> Vec<u8> {
        let mut asm = x86::Asm::default();
        let go_on = asm.label();
        mov_r_rm(&mut asm, R10, Rm::R(RDI));
        mov_r_rm(&mut asm, RCX, Rm::R(RSI));
        mov_r_rm(&mut asm, R9, Rm::R(RDX));
        decide(&mut asm, based(R9, 0), go_on);
        mov_r_imm(&mut asm, RAX, 0, false);
        asm.bytes(&[0xC3]);
        asm.bind(go_on);
        mov_r_imm(&mut asm, RAX, 1, false);
        asm.bytes(&[0xC3]);
        asm.finish().expect("code")
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    fn code() -> Vec<u8> {
        let mut asm = a64::Asm::new(a64::Reach::FULL);
        let (go_on, out) = (asm.label(), asm.label());
        asm.add_imm(SP, SP, -16);
        asm.put(a64::store(Mem::X, MEMORY, SP, 0));
        asm.add_imm(MEMORY, 2, -WISH);
        asm.put(a64::load(Mem::X, 14, 2, 0));
        asm.put(a64::mov(10, 0));
        asm.put(a64::mov(0, 3));
        decide_arm(&mut asm, go_on);
        asm.mov_imm(0, 0);
        asm.jump(out);
        asm.bind(go_on);
        asm.mov_imm(0, 1);
        asm.bind(out);
        asm.put(a64::load(Mem::X, MEMORY, SP, 0));
        asm.add_imm(SP, SP, 16);
        asm.put(a64::RET);
        asm.finish(0, 4096, |_| 0).expect("code")
    }
}
