//! Where the runtime keeps its words, in tables of all of them, so that no two can share a place: a table with two that overlap, or one that
//! is outside of its page, does not compile. (`WISH` and `AVX2` once had the same address in two files.)
//!
//! Whoever needs a word adds a line here. The constants are the lines themselves, and the address of the page of x86-64 is private.

/// A word: its name, where it begins and how many bytes it has.
type Word = (&'static str, i64, i64);

/// Whether all `words` lie between `low` and `high`, at multiples of their size up to 8, and no two overlap.
const fn apart(words: &[Word], low: i64, high: i64) -> bool {
    let mut i = 0;
    while i < words.len() {
        let (_, at, size) = words[i];
        let unit = if size >= 8 { 8 } else { size };
        if size < 1 || at < low || at + size > high || (at - low) % unit != 0 {
            return false;
        }
        let mut k = 0;
        while k < i {
            let (_, other, bytes) = words[k];
            if at < other + bytes && other < at + size {
                return false;
            }
            k += 1;
        }
        i += 1;
    }
    true
}

/// The constants of a table, and the check of it. Each line has the name, where it is and its size in bytes.
macro_rules! words {
    ($int:ty, $low:expr, $high:expr; $($(#[$doc:meta])* $name:ident = $at:expr, $size:expr;)*) => {
        $($(#[$doc])* pub(crate) const $name: $int = $at;)*
        const WORDS: &[super::Word] = &[$((stringify!($name), $name as i64, $size)),*];
        const _: () = assert!(super::apart(WORDS, $low as i64, $high as i64), "two words overlap, or one is outside");
    };
}

/// The page of a program for x86-64, just below its memory. In a library it is as far from there as the base of `gs` says (`x86c.rs`), with the
/// same places in it. It is new memory, all 0, that can be read and written: a part of the file's writable segment
/// (`x86rt::segment`), or of what a library reserves for itself (`x86c::RUNTIME`).
pub(crate) mod x86 {
    use crate::x86opt::HEAP;

    const PAGE: i32 = HEAP - 0x1000;

    /// Where the page begins and how many bytes it has, with `front` bytes more in front of it.
    pub(crate) const fn segment(front: i32) -> (i32, i32) {
        (PAGE - front, HEAP - PAGE + front)
    }

    words! { i32, PAGE, HEAP;
        /// The memory: bytes of address space reserved, bytes committed, the size, and the size minus 7 (`x86opt.rs`).
        RESERVED = PAGE, 8;
        COMMITTED = PAGE + 8, 8;
        SIZE = PAGE + 16, 8;
        SIZE_7 = PAGE + 24, 8;
        /// Whether the processor has AVX2: one byte (`vector/x86.rs`).
        AVX2 = PAGE + 32, 1;
        /// Whether the heap still asks for large pages (`large.rs`).
        WISH = PAGE + 40, 8;
        /// What `Processor` gives, for the whole run (`crypt/x86.rs`).
        PROCESSOR = PAGE + 48, 8;
        /// The output (`x86rt.rs`): how much is held back, whether it is at all, a `struct pollfd` and a `struct termios`.
        HELD = PAGE + 64, 8;
        MODE = PAGE + 72, 8;
        POLL = PAGE + 80, 8;
        TERMINAL = PAGE + 128, 36;
        /// The threads (`x86par.rs`). Those that change often have a cache line of their own. The upper half of `IDLE` is used alone, too.
        BLOCKS = PAGE + 256, 8;
        POOL = PAGE + 264, 4;
        IDLE = PAGE + 384, 8;
        TOKENS = PAGE + 512, 4;
        OUT_LOCK = PAGE + 640, 4;
        GROW_LOCK = PAGE + 768, 4;
        /// The secret (`x86rt.rs`), away from what is written while the program runs.
        SECRET = PAGE + 1024, 8 * vow_ir::SECRET_WORDS as i64;
        /// The terminal that is held (`x86proc.rs`): the process that waits for the end, and the end of its pipe plus one.
        WAITER = PAGE + 1152, 8;
        PIPE = PAGE + 1160, 8;
        /// On Windows, how far from `gs` a thread finds its block (`x86win.rs`; `SLOT` of `system.rt` is the same place).
        SLOT = PAGE + 3072, 8;
        /// On Windows, in a program that calls C (`x86c.rs`): the registers of `x86.rs`, and the thread that runs the program, if it has only one.
        /// Elsewhere these are in the other page.
        FOREIGN_MEMORY = PAGE + 3080, 8 * crate::x86c::KEPT.len() as i64;
        FOREIGN_THREAD = PAGE + 3120, 8;
    }
}

/// The other page of x86-64, behind the pointers to the functions of C, in programs that call C (`x86c.rs`).
pub(crate) mod c {
    use crate::x86c::{KEPT, POINTERS, ROOM};

    pub(crate) const PAGE: i32 = POINTERS + ROOM;
    /// More than that is refused (`x86c::finish`).
    pub(crate) const MOST: i32 = 1 << 20;

    words! { i32, PAGE, PAGE + MOST;
        /// The key under which the C library keeps what belongs to each thread.
        KEY = PAGE, 8;
        /// The registers of `x86.rs`.
        MEMORY = PAGE + 8, 8 * KEPT.len() as i64;
        /// The selectors, as many as there are.
        SELECTORS = PAGE + 64, (MOST - 64) as i64;
    }
}

/// What is in front of the memory of a program for ARM64, relative to its address. `a64rt::reserve` makes room for [`FRONT`] bytes there in
/// one piece with the memory, for programs and for libraries, and lets them be read and written before anything uses them. They
/// are new, so they are 0, and nothing but these words is in them.
pub(crate) mod arm {
    /// A page of the largest size there is.
    pub(crate) const FRONT: i64 = 1 << 16;

    words! { i64, -FRONT, 0;
        /// The size minus 7, which is what the address of a word has to be below.
        SIZE_7 = -8, 8;
        SIZE = -16, 8;
        /// The bytes that can be used, and those reserved.
        COMMITTED = -24, 8;
        RESERVED = -32, 8;
        SECRET = RESERVED - 8 * vow_ir::SECRET_WORDS as i64, 8 * vow_ir::SECRET_WORDS as i64;
        /// Whether the heap still asks for large pages (`large.rs`), on Linux.
        WISH = SECRET - 8, 8;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_table_with_a_fault_is_refused() {
        assert!(apart(&[], 0, 4096));
        assert!(apart(&[("a", 0, 8), ("b", 8, 1), ("c", 4088, 8), ("d", 12, 4)], 0, 4096));
        for (second, why) in [
            (("b", 32, 8), "the same place"),
            (("b", 32, 1), "one byte in it"),
            (("b", 39, 1), "its last byte"),
            (("b", 24, 16), "it reaches into it"),
            (("b", 0, 64), "it is around it"),
            (("b", 4092, 8), "it reaches out of the page"),
            (("b", 4096, 8), "it is behind the page"),
            (("b", -8, 8), "it is in front of the page"),
            (("b", 44, 8), "it is at no multiple of 8"),
            (("b", 48, 0), "it has no size"),
        ] {
            assert!(!apart(&[("a", 32, 8), second], 0, 4096), "{why}");
            assert!(!apart(&[second, ("a", 32, 8)], 0, 4096), "{why}");
        }
    }
}
