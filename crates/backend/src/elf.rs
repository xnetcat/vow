//! Static ELF executables for ARM64 Linux. (`x86.rs` writes those for x86-64.)
//!
//! The kernel may have pages of 4, 16 or 64 KiB, so the two segments start at multiples of
//! the largest. No page can be written and executed.

/// Where the file is loaded.
pub(crate) const BASE: u64 = 0x40_0000;
const HEADER: u64 = 64;
const SEGMENT: u64 = 56;
const SEGMENTS: u64 = 3;
const PAGE: u64 = 1 << 16;

/// The address of the first byte of the code, which is the entry point.
pub(crate) const CODE: u64 = (BASE + HEADER + SEGMENTS * SEGMENT + 15) & !15;

/// The address of the segment with the state, behind `size` bytes of code.
pub(crate) fn state_address(size: u64) -> u64 {
    crate::a64rt::round_up(CODE + size, PAGE)
}

/// An executable of this code and `state` bytes of zeros at [`state_address`].
pub(crate) fn executable(code: &[u8], state: u64) -> Vec<u8> {
    let size = CODE - BASE + code.len() as u64;
    let mut out: Vec<u8> = Vec::with_capacity(size as usize);
    out.extend([0x7F, b'E', b'L', b'F', 2, 1, 1, 0]); // 64 bits, little-endian, version 1, System V
    out.extend([0; 8]);
    let half = |out: &mut Vec<u8>, k: &[u16]| k.iter().for_each(|k| out.extend(k.to_le_bytes()));
    let word = |out: &mut Vec<u8>, k: &[u32]| k.iter().for_each(|k| out.extend(k.to_le_bytes()));
    let long = |out: &mut Vec<u8>, k: &[u64]| k.iter().for_each(|k| out.extend(k.to_le_bytes()));
    half(&mut out, &[2, 183]); // ET_EXEC, EM_AARCH64
    word(&mut out, &[1]);
    long(&mut out, &[CODE, HEADER, 0]); // entry, segments, no sections
    word(&mut out, &[0]);
    half(&mut out, &[HEADER as u16, SEGMENT as u16, SEGMENTS as u16, 64, 0, 0]);
    // (type, flags, offset, address, bytes in the file, bytes, alignment)
    let (load, stack) = (1, 0x6474_E551);
    let (read_execute, read_write) = (5, 6);
    let segments = [
        (load, read_execute, 0, BASE, size, size, PAGE),
        (load, read_write, 0, state_address(code.len() as u64), 0, state, PAGE),
        (stack, read_write, 0, 0, 0, 0, 16),
    ];
    for (kind, flags, offset, address, in_file, bytes, align) in segments {
        word(&mut out, &[kind, flags]);
        long(&mut out, &[offset, address, address, in_file, bytes, align]);
    }
    out.resize((CODE - BASE) as usize, 0);
    out.extend(code);
    out
}
