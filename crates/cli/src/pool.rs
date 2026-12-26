//! The memory of `vow`. The checkers and the compiler make and drop millions of small nodes, and `malloc` took a third of the time of a
//! check, the one in the released programs for Linux more than half.
//!
//! Blocks of up to [`MOST`] bytes come from here, and all others from the system. Each thread has a list of free blocks for every
//! multiple of [`UNIT`] bytes. It takes the first one, or cuts one off a large piece of memory. A block that is freed goes to the
//! front of the list of the thread that frees it, whichever made it. No thread looks at the lists of another, so there is nothing to
//! lock. The pieces are never given back to the system before the program ends, but the lists of a thread that ends go to the next one that
//! starts ([`LEFT`]).

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::UnsafeCell;
use std::ptr::null_mut;
use std::sync::atomic::{AtomicPtr, Ordering};

/// The alignment of every block, and what the sizes are multiples of.
const UNIT: usize = 16;
const SIZES: usize = 64;
/// The largest block that comes from here.
const MOST: usize = SIZES * UNIT;
/// The bytes of the first piece of a thread, and of the largest one. Each is twice as large as the one before.
const FIRST_PIECE: usize = 1 << 16;
const LARGEST_PIECE: usize = 1 << 20;

/// The allocator of `vow`, for `#[global_allocator]`.
pub struct Pools;

/// A free block: what is in it is the address of the next one.
type Block = *mut Next;

struct Next {
    next: Block,
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    /// The thread has asked for nothing yet.
    New,
    Running,
    /// Its lists are in [`LEFT`]. Other values of the thread can still be dropped.
    Ended,
}

struct Pool {
    free: [Block; SIZES],
    /// What is left of the last piece.
    piece: *mut u8,
    bytes: usize,
    next_piece: usize,
    state: State,
}

/// The lists of a thread that ended, in a block of its own.
struct Left {
    pool: Pool,
    next: *mut Left,
}

/// Those of all threads that ended and that no other thread took.
static LEFT: AtomicPtr<Left> = AtomicPtr::new(null_mut());

thread_local! {
    // Neither needs memory to be made, and the first has nothing to drop, so it is there until the thread is gone.
    static POOL: UnsafeCell<Pool> = const { UnsafeCell::new(Pool::new()) };
    static END: End = const { End };
}

/// Hands the lists of its thread on when that ends.
struct End;

impl Drop for End {
    fn drop(&mut self) {
        with_pool(Pool::hand_on);
    }
}

/// The number of the list for blocks of this layout, and `None` if it is one for the system.
#[inline(always)]
fn list(layout: Layout) -> Option<usize> {
    // Nobody may ask for 0 bytes. That would be a very large number here, and one for the system.
    let last = layout.size().wrapping_sub(1);
    (last < MOST && layout.align() <= UNIT).then_some(last / UNIT)
}

impl Pool {
    const fn new() -> Pool {
        Pool { free: [null_mut(); SIZES], piece: null_mut(), bytes: 0, next_piece: FIRST_PIECE, state: State::New }
    }

    /// A block for list `n`, or null if the system has no memory.
    #[inline(always)]
    fn take(&mut self, n: usize) -> *mut u8 {
        let block = self.free[n];
        if block.is_null() {
            return self.cut(n);
        }
        // SAFETY: what is in a list is a block that nobody uses, with the address of the next one in it (`put`).
        self.free[n] = unsafe { (*block).next };
        block.cast()
    }

    /// Puts `block` in list `n`.
    ///
    /// # Safety
    ///
    /// It has `(n + 1) * UNIT` bytes, came from a `Pool`, and nobody uses it any more.
    #[inline(always)]
    unsafe fn put(&mut self, n: usize, block: *mut u8) {
        let block: Block = block.cast();
        // SAFETY: it is large enough and aligned (`UNIT`), and ours by what the caller says.
        unsafe { block.write(Next { next: self.free[n] }) };
        self.free[n] = block;
    }

    /// A block for list `n`, which is empty.
    #[cold]
    #[inline(never)]
    fn cut(&mut self, n: usize) -> *mut u8 {
        let size = (n + 1) * UNIT;
        if self.state == State::Ended {
            // Nobody hands on what this thread gets now. A block of the system can go to a list like any other.
            // SAFETY: the layout is not of 0 bytes.
            return unsafe { System.alloc(piece(size)) };
        }
        if self.bytes < size {
            // SAFETY: the layout is not of 0 bytes.
            let new = unsafe { System.alloc(piece(self.next_piece)) };
            if new.is_null() {
                return new;
            }
            // The rest of the last one is less than the largest block, and is lost.
            (self.piece, self.bytes) = (new, self.next_piece);
            self.next_piece = (self.next_piece * 2).min(LARGEST_PIECE);
        }
        let block = self.piece;
        // SAFETY: `bytes`, which are at least `size`, are left behind `piece`.
        self.piece = unsafe { block.add(size) };
        self.bytes -= size;
        block
    }

    /// Takes the lists of a thread that ended, if there is one. It has none of its own yet.
    fn take_over(&mut self) {
        // All of them at once: with one at a time it could be gone and back while this thread looks at it.
        let first = LEFT.swap(null_mut(), Ordering::Acquire);
        if first.is_null() {
            return;
        }
        // SAFETY: what is in `LEFT` was made by `hand_on`, and now belongs to this thread alone.
        unsafe {
            let Left { pool, next } = first.read();
            *self = pool;
            self.put(LIST_OF_LEFT, first.cast());
            if !next.is_null() {
                let mut last = next;
                while !(*last).next.is_null() {
                    last = (*last).next;
                }
                leave(next, last);
            }
        }
    }

    /// Puts all lists where the next thread finds them.
    fn hand_on(&mut self) {
        let left: *mut Left = self.take(LIST_OF_LEFT).cast();
        let pool = std::mem::replace(self, Pool { state: State::Ended, ..Pool::new() });
        if !left.is_null() {
            // SAFETY: a new block that is large enough (`LIST_OF_LEFT`).
            unsafe {
                left.write(Left { pool, next: null_mut() });
                leave(left, left);
            }
        }
    }
}

/// What a thread does before it uses its pool for the first time.
///
/// # Safety
///
/// It is the pool of this thread, and there is no reference to it.
#[cold]
#[inline(never)]
unsafe fn start(pool: *mut Pool) {
    // SAFETY: the references end before `END` is asked for. To have it dropped when the thread ends can take memory, and then this
    // allocator is called from in here, with a pool that can be used.
    unsafe {
        (*pool).take_over();
        (*pool).state = State::Running;
    }
    // If the thread is ending already, there is nothing to hand on later.
    if END.try_with(|_| ()).is_err() {
        // SAFETY: as above.
        unsafe { (*pool).state = State::Ended };
    }
}

/// The pool of this thread for `f`.
#[inline(always)]
fn with_pool<R>(f: impl FnOnce(&mut Pool) -> R) -> R {
    POOL.with(|p| {
        // SAFETY: only this thread has it, and there is no other reference: `f` is `take`, `put` or `hand_on`, which call only the
        // allocator of the system.
        unsafe {
            if (*p.get()).state == State::New {
                start(p.get());
            }
            f(&mut *p.get())
        }
    })
}

/// The list with blocks for a `Left`.
const LIST_OF_LEFT: usize = (size_of::<Left>() - 1) / UNIT;
const _: () = assert!(LIST_OF_LEFT < SIZES && align_of::<Left>() <= UNIT && size_of::<Next>() <= UNIT);

/// Puts what is linked from `first` to `last` into [`LEFT`].
///
/// # Safety
///
/// They belong to this thread alone.
unsafe fn leave(first: *mut Left, last: *mut Left) {
    let mut before = LEFT.load(Ordering::Relaxed);
    loop {
        // SAFETY: nobody else has it yet.
        unsafe { (*last).next = before };
        match LEFT.compare_exchange_weak(before, first, Ordering::Release, Ordering::Relaxed) {
            Ok(_) => return,
            Err(now) => before = now,
        }
    }
}

/// The layout of a piece with `bytes`, a multiple of `UNIT`.
fn piece(bytes: usize) -> Layout {
    // SAFETY: `UNIT` is a power of two, and `bytes` is at most `LARGEST_PIECE`.
    unsafe { Layout::from_size_align_unchecked(bytes, UNIT) }
}

// SAFETY: a block is in one list or in use, and never both: it is taken out before it is given to somebody, and put in when they free
// it. It has the size of its list, which is at least what was asked for, and the alignment `UNIT`. Whether a block is one of a list says
// its layout alone, which is the same when it is freed. Nothing in here panics.
unsafe impl GlobalAlloc for Pools {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        match list(layout) {
            Some(n) => with_pool(|p| p.take(n)),
            // SAFETY: the caller's obligations are those of `System`.
            None => unsafe { System.alloc(layout) },
        }
    }

    #[inline]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        match list(layout) {
            // SAFETY: `block` was given out for the same layout, so for this list.
            Some(n) => with_pool(|p| unsafe { p.put(n, block) }),
            // SAFETY: a block with this layout came from `System`.
            None => unsafe { System.dealloc(block, layout) },
        }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if list(layout).is_none() {
            // SAFETY: as in `alloc`. The system has memory that is zero already.
            return unsafe { System.alloc_zeroed(layout) };
        }
        // SAFETY: as in `alloc`; the block has that many bytes.
        unsafe {
            let block = self.alloc(layout);
            if !block.is_null() {
                block.write_bytes(0, layout.size());
            }
            block
        }
    }

    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: the caller says that `size` with this alignment is a layout, and that `block` was given out for `layout`.
        unsafe {
            let new = Layout::from_size_align_unchecked(size, layout.align());
            match (list(layout), list(new)) {
                (None, None) => System.realloc(block, layout, size),
                (old, same) if old == same => block,
                _ => {
                    let copy = self.alloc(new);
                    if !copy.is_null() {
                        copy.copy_from_nonoverlapping(block, layout.size().min(size));
                        self.dealloc(block, layout);
                    }
                    copy
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc::channel;

    /// A block whose bytes all say which one it is.
    struct Mine {
        at: *mut u8,
        layout: Layout,
        mark: u8,
    }

    // SAFETY: it is used by one thread at a time.
    unsafe impl Send for Mine {}

    impl Mine {
        fn new(size: usize, align: usize, mark: u8) -> Mine {
            let layout = Layout::from_size_align(size, align).expect("layout");
            let zeroed = mark.is_multiple_of(3);
            // SAFETY: `size` is not 0.
            let at = unsafe {
                if zeroed {
                    Pools.alloc_zeroed(layout)
                } else {
                    Pools.alloc(layout)
                }
            };
            assert!(!at.is_null() && at.addr().is_multiple_of(align));
            let new = Mine { at, layout, mark };
            assert!(!zeroed || new.bytes().iter().all(|b| *b == 0));
            // SAFETY: it has that many bytes.
            unsafe { at.write_bytes(mark, size) };
            new
        }

        fn bytes(&self) -> &[u8] {
            // SAFETY: as above.
            unsafe { std::slice::from_raw_parts(self.at, self.layout.size()) }
        }

        fn is_whole(&self) -> bool {
            self.bytes().iter().all(|b| *b == self.mark)
        }

        fn resize(&mut self, size: usize) {
            // SAFETY: as above.
            unsafe {
                let at = Pools.realloc(self.at, self.layout, size);
                assert!(!at.is_null() && at.addr().is_multiple_of(self.layout.align()));
                let kept = std::slice::from_raw_parts(at, size.min(self.layout.size()));
                assert!(kept.iter().all(|b| *b == self.mark));
                at.write_bytes(self.mark, size);
                *self = Mine { at, layout: Layout::from_size_align(size, self.layout.align()).expect("layout"), mark: self.mark };
            }
        }

        fn free(self) {
            assert!(self.is_whole());
            // SAFETY: as above.
            unsafe { Pools.dealloc(self.at, self.layout) }
        }
    }

    /// Numbers that look random.
    struct Random(u64);

    impl Random {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (self.0 >> 33) as usize % n
        }

        fn block(&mut self) -> Mine {
            let size = [1, UNIT, UNIT + 1, MOST, MOST + 1, 5_000][self.below(6)];
            let size = if self.below(2) == 0 { size } else { 1 + self.below(size) };
            Mine::new(size, 1 << self.below(7), self.below(256) as u8)
        }
    }

    #[test]
    fn no_block_is_part_of_another() {
        let mut random = Random(1);
        let mut all: Vec<Mine> = Vec::new();
        for _ in 0..200_000 {
            match random.below(5) {
                0 | 1 if all.len() < 2_000 => all.push(random.block()),
                2 if !all.is_empty() => {
                    let i = random.below(all.len());
                    assert!(all[i].is_whole());
                    all[i].resize(1 + random.below(2 * MOST));
                }
                _ if !all.is_empty() => all.swap_remove(random.below(all.len())).free(),
                _ => {}
            }
        }
        all.into_iter().for_each(Mine::free);
    }

    #[test]
    fn blocks_go_from_thread_to_thread() {
        let (back, returned) = channel::<Mine>();
        std::thread::scope(|scope| {
            for i in 0..4 {
                let (to, from) = channel::<Mine>();
                let back = back.clone();
                scope.spawn(move || {
                    let mut random = Random(i);
                    for (n, b) in from.into_iter().enumerate() {
                        if n % 2 == 0 {
                            b.free();
                            // Some in place of it, which the last thread frees when this one is gone.
                            back.send(random.block()).expect("receiver");
                        } else {
                            back.send(b).expect("receiver");
                        }
                    }
                });
                scope.spawn(move || {
                    let mut random = Random(100 + i);
                    (0..20_000).for_each(|_| to.send(random.block()).expect("receiver"));
                });
            }
            drop(back);
            let mut held: Vec<Mine> = Vec::new();
            for b in returned {
                assert!(b.is_whole());
                held.push(b);
                if held.len() > 1_000 {
                    held.drain(..500).for_each(Mine::free);
                }
            }
            held.into_iter().for_each(Mine::free);
        });
    }

    /// A pool of this test alone would not see what `LEFT` does, so it looks for the addresses.
    #[test]
    fn the_next_thread_gets_what_one_leaves() {
        let mut pages = std::collections::HashSet::new();
        let mut bytes = 0;
        for i in 0..300 {
            let used = std::thread::spawn(move || {
                let mut random = Random(i);
                let all: Vec<Mine> = (0..500).map(|_| Mine::new(1 + random.below(MOST), 8, 7)).collect();
                let at: Vec<usize> = all.iter().map(|b| b.at.addr() >> 12).collect();
                let bytes: usize = all.iter().map(|b| b.layout.size()).sum();
                all.into_iter().for_each(Mine::free);
                (at, bytes)
            });
            let (at, n) = used.join().expect("no panic");
            pages.extend(at);
            bytes += n;
        }
        // The other tests run beside it, so it is not always the same memory. It is far less than 300 times that of one thread.
        let seen = pages.len() << 12;
        assert!(seen < bytes / 10, "{seen} bytes of pages for {bytes} bytes");
    }

    #[test]
    fn what_other_layouts_ask_for_comes_from_the_system() {
        let list = |size, align| list(Layout::from_size_align(size, align).expect("layout"));
        assert_eq!([list(1, 1), list(16, 16), list(17, 1), list(MOST, 8)], [Some(0), Some(0), Some(1), Some(SIZES - 1)]);
        assert_eq!([list(0, 1), list(8, 32), list(MOST + 1, 1), list(isize::MAX as usize, 1)], [None; 4]);
    }
}
