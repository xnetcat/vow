//! The file of a program for FreeBSD: a static ELF executable as `x86::elf_with_bss` makes them, with what says that it is one for FreeBSD.
//!
//! The kernel looks at the byte for the system in the header, and at a note with the version of the interface that the program was made for: what later
//! versions changed stays for it as it was.

use crate::x86::BASE;

/// `__FreeBSD_version` of 14.4, the oldest release that this is for.
const VERSION: u32 = 1_404_000;

const HEADER: u64 = 64;
const SEGMENT: u64 = 56;
const SEGMENTS: u64 = 4;
const NOTE: u64 = HEADER + SEGMENTS * SEGMENT;
const NOTE_SIZE: u64 = 24;
const PAGE: u64 = 0x1000;

/// The address of the first byte of the code, which is the entry point.
pub(crate) const ORIGIN: u64 = BASE + (NOTE + NOTE_SIZE).next_multiple_of(16);

/// An executable of this code and `bytes` bytes of zeros at `at`, which can be written. No page can be written and executed.
pub(crate) fn executable(code: &[u8], (at, bytes): (u64, u64)) -> Vec<u8> {
    let size = ORIGIN - BASE + code.len() as u64;
    let mut out: Vec<u8> = Vec::with_capacity(size as usize);
    out.extend([0x7F, b'E', b'L', b'F', 2, 1, 1, 9]); // 64 bits, little-endian, version 1, FreeBSD
    out.extend([0; 8]);
    let half = |out: &mut Vec<u8>, k: &[u16]| k.iter().for_each(|k| out.extend(k.to_le_bytes()));
    let word = |out: &mut Vec<u8>, k: &[u32]| k.iter().for_each(|k| out.extend(k.to_le_bytes()));
    let long = |out: &mut Vec<u8>, k: &[u64]| k.iter().for_each(|k| out.extend(k.to_le_bytes()));
    half(&mut out, &[2, 62]); // ET_EXEC, EM_X86_64
    word(&mut out, &[1]);
    long(&mut out, &[ORIGIN, HEADER, 0]); // entry, segments, no sections
    word(&mut out, &[0]);
    half(&mut out, &[HEADER as u16, SEGMENT as u16, SEGMENTS as u16, 64, 0, 0]);
    // (type, flags, offset, address, bytes in the file, bytes, alignment)
    let (load, note, stack) = (1, 4, 0x6474_E551);
    let (read_execute, read_write, read) = (5, 6, 4);
    let segments = [
        (load, read_execute, 0, BASE, size, size, PAGE),
        (load, read_write, 0, at, 0, bytes, PAGE),
        (note, read, NOTE, BASE + NOTE, NOTE_SIZE, NOTE_SIZE, 4),
        (stack, read_write, 0, 0, 0, 0, 16),
    ];
    for (kind, flags, offset, address, in_file, bytes, align) in segments {
        word(&mut out, &[kind, flags]);
        long(&mut out, &[offset, address, address, in_file, bytes, align]);
    }
    word(&mut out, &[8, 4, 1]); // the length of the name, that of the content, NT_FREEBSD_ABI_TAG
    out.extend(b"FreeBSD\0");
    word(&mut out, &[VERSION]);
    out.resize((ORIGIN - BASE) as usize, 0);
    out.extend(code);
    out
}
