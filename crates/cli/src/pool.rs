//! The memory of `vow`. The checkers and the compiler make and drop millions of small nodes, and `malloc` took a third of the time of a
//! check, the one in the released programs for Linux more than half.
//!
//! Blocks of up to [`MOST`] bytes come from here, and all others from the system. Each thread has a list of free blocks for every
//! multiple of [`UNIT`] bytes. It takes the first one, or cuts one off a large piece of memory. A block that is freed goes to the
//! front of the list of the thread that frees it, whichever made it. No thread looks at the lists of another, so nearly always there is
//! nothing to lock.
//!
//! The pieces are not given back to the system before the program ends. What bounds them, also in a program that runs for days:
//!
//! - A list has at most two chains of [`chain`] blocks, 64 kB in all. A thread that frees more than it takes gives every other chain to
//!   [`SHARED`], and a thread whose list is empty takes one from there before it cuts a new block. So it does not matter that one thread
//!   makes what another frees.
//! - The lists of a thread that ends go to `SHARED`, and the next one that starts takes them. So there are as many as there were threads at
//!   one time, however many there were in all.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::UnsafeCell;
use std::ptr::null_mut;
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering::*};

/// The alignment of every block, and what the sizes are multiples of.
const UNIT: usize = 16;
const SIZES: usize = 64;
/// The largest block that comes from here.
const MOST: usize = SIZES * UNIT;
/// The bytes of the first piece of a thread, and of the largest one. Each is twice as large as the one before.
const FIRST_PIECE: usize = 1 << 16;
const LARGEST_PIECE: usize = 1 << 20;

/// The blocks in a chain of list `n`: 32 kB.
const fn chain(n: usize) -> usize {
    (1 << 15) / ((n + 1) * UNIT)
}

/// The allocator of `vow`, for `#[global_allocator]`.
pub struct Pools;

/// A free block: what is in it is the address of the next one.
type Block = *mut Next;

struct Next {
    next: Block,
    /// Of the first block of a chain in [`SHARED`]: the next chain. In all others it says nothing.
    chain: Block,
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    /// The thread has asked for nothing yet.
    New,
    Running,
    /// Its lists are in [`SHARED`]. Other values of the thread can still be dropped.
    Ended,
}

/// The free blocks of one size.
#[derive(Clone, Copy)]
struct List {
    first: Block,
    /// How many can be put in before there is a chain, or fewer. Before the first block, and when the thread has ended, 0.
    room: usize,
    /// A chain for later, or null.
    spare: Block,
}

struct Pool {
    lists: [List; SIZES],
    /// What is left of the last piece.
    piece: *mut u8,
    bytes: usize,
    next_piece: usize,
    state: State,
}

/// The lists of a thread that ended, in memory of the system.
struct Left {
    pool: Pool,
    next: *mut Left,
}

/// What belongs to no thread. Only who has the lock changes it. Whether there is a chain can be looked at without it.
struct Shared {
    lock: AtomicBool,
    /// Those of all threads that ended and that no other thread took.
    left: AtomicPtr<Left>,
    /// By size, the first block of the first chain.
    chains: [AtomicPtr<Next>; SIZES],
}

static SHARED: Shared =
    Shared { lock: AtomicBool::new(false), left: AtomicPtr::new(null_mut()), chains: [const { AtomicPtr::new(null_mut()) }; SIZES] };

impl Shared {
    /// Runs `f`, a few steps that do not panic and ask for no memory, while no other thread is in here. A `Mutex` can ask for memory.
    fn locked<R>(&self, f: impl FnOnce() -> R) -> R {
        let mut tries = 0;
        while self.lock.compare_exchange_weak(false, true, Acquire, Relaxed).is_err() {
            tries += 1;
            // Who has the lock may not be running.
            if tries % 64 == 0 {
                std::thread::yield_now();
            } else {
                std::hint::spin_loop();
            }
        }
        let r = f();
        self.lock.store(false, Release);
        r
    }

    /// Gives a chain of blocks for list `n` away.
    ///
    /// # Safety
    ///
    /// They are blocks of that size, linked, and nobody uses them.
    unsafe fn give(&self, n: usize, chain: Block) {
        self.locked(|| {
            // SAFETY: it is a block that is ours.
            unsafe { (*chain).chain = self.chains[n].load(Relaxed) };
            self.chains[n].store(chain, Relaxed);
        });
    }

    /// A chain for list `n`, or null.
    fn get(&self, n: usize) -> Block {
        if self.chains[n].load(Relaxed).is_null() {
            return null_mut();
        }
        self.locked(|| {
            let chain = self.chains[n].load(Relaxed);
            if !chain.is_null() {
                // SAFETY: what is in `chains` was put there by `give`, and nobody else takes it meanwhile.
                self.chains[n].store(unsafe { (*chain).chain }, Relaxed);
            }
            chain
        })
    }
}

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

/// Tells the processor that what is at this address, if anything, is read soon.
#[inline(always)]
fn soon(block: Block) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: this reads nothing, and an address without memory does no harm.
    unsafe {
        std::arch::x86_64::_mm_prefetch::<{ std::arch::x86_64::_MM_HINT_T0 }>(block.cast());
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = block;
}

impl List {
    const EMPTY: List = List { first: null_mut(), room: 0, spare: null_mut() };
}

impl Pool {
    const fn new() -> Pool {
        Pool { lists: [List::EMPTY; SIZES], piece: null_mut(), bytes: 0, next_piece: FIRST_PIECE, state: State::New }
    }

    /// A block for list `n`, or null if the system has no memory.
    #[inline(always)]
    fn take(&mut self, n: usize) -> *mut u8 {
        let list = &mut self.lists[n];
        let block = list.first;
        if block.is_null() {
            return self.refill(n);
        }
        // SAFETY: what is in a list is a block that nobody uses, with the address of the next one in it (`put`).
        list.first = unsafe { (*block).next };
        list.room += 1;
        // The next one was often freed long ago. Waiting for its address took a seventh of a check.
        soon(list.first);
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
        if self.lists[n].room == 0 && !self.make_room(n) {
            // SAFETY: a chain of one, which is ours by what the caller says.
            unsafe {
                (&raw mut (*block).next).write(null_mut());
                return SHARED.give(n, block);
            }
        }
        let list = &mut self.lists[n];
        // SAFETY: it is large enough and aligned (`UNIT`), and ours by what the caller says.
        unsafe { (&raw mut (*block).next).write(list.first) };
        list.first = block;
        list.room -= 1;
    }

    /// Puts the chain of list `n`, which is full, aside, and gives the one away that was there. `false` if the thread has ended and hands
    /// nothing on any more.
    #[cold]
    #[inline(never)]
    fn make_room(&mut self, n: usize) -> bool {
        if self.state == State::Ended {
            return false;
        }
        let list = &mut self.lists[n];
        list.room = chain(n);
        if list.first.is_null() {
            return true;
        }
        let before = std::mem::replace(&mut list.spare, std::mem::replace(&mut list.first, null_mut()));
        if !before.is_null() {
            // SAFETY: it was a chain of this list.
            unsafe { SHARED.give(n, before) };
        }
        true
    }

    /// A block for list `n`, which is empty.
    #[cold]
    #[inline(never)]
    fn refill(&mut self, n: usize) -> *mut u8 {
        if self.state == State::Ended {
            let block = SHARED.get(n);
            // SAFETY: what is in `block` is as in `take`, and the layout is not of 0 bytes. A block of the system can go to a list like
            // any other.
            unsafe {
                if block.is_null() {
                    return System.alloc(piece((n + 1) * UNIT));
                }
                if !(*block).next.is_null() {
                    SHARED.give(n, (*block).next);
                }
            }
            return block.cast();
        }
        let list = &mut self.lists[n];
        let mut chain_of = std::mem::replace(&mut list.spare, null_mut());
        if chain_of.is_null() {
            chain_of = SHARED.get(n);
        }
        if chain_of.is_null() {
            list.room = chain(n);
            return self.cut((n + 1) * UNIT);
        }
        // One of a thread that ended can be shorter. Then it is put aside sooner.
        (list.first, list.room) = (chain_of, 0);
        self.take(n)
    }

    /// `size` new bytes, or null.
    fn cut(&mut self, size: usize) -> *mut u8 {
        if self.bytes < size {
            // SAFETY: the layout is not of 0 bytes.
            let new = unsafe { System.alloc(piece(self.next_piece)) };
            if new.is_null() {
                return new;
            }
            #[cfg(test)]
            tests::FROM_SYSTEM.fetch_add(self.next_piece, Relaxed);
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
        let left = SHARED.locked(|| {
            let left = SHARED.left.load(Relaxed);
            if !left.is_null() {
                // SAFETY: what is in `left` was made by `hand_on`, and nobody else takes it meanwhile.
                SHARED.left.store(unsafe { (*left).next }, Relaxed);
            }
            left
        });
        if !left.is_null() {
            // SAFETY: it belongs to this thread alone now, and the memory came from the system for this layout.
            unsafe {
                *self = left.read().pool;
                System.dealloc(left.cast(), Layout::new::<Left>());
            }
        }
    }

    /// Puts all lists where the next thread finds them.
    fn hand_on(&mut self) {
        let pool = std::mem::replace(self, Pool { state: State::Ended, ..Pool::new() });
        // SAFETY: the layout is not of 0 bytes.
        let left: *mut Left = unsafe { System.alloc(Layout::new::<Left>()) }.cast();
        // If there is no memory for it, the lists are lost.
        if !left.is_null() {
            // SAFETY: new memory for a `Left`, which nobody else has before it is in `SHARED`.
            unsafe { left.write(Left { pool, next: null_mut() }) };
            SHARED.locked(|| {
                // SAFETY: as above.
                unsafe { (*left).next = SHARED.left.load(Relaxed) };
                SHARED.left.store(left, Relaxed);
            });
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
        unsafe { (*pool).hand_on() };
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

const _: () = assert!(size_of::<Next>() <= UNIT && align_of::<Next>() <= UNIT && chain(SIZES - 1) > 1);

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
    use std::sync::atomic::AtomicUsize;
    use std::sync::mpsc::{channel, sync_channel};
    use std::sync::{Mutex, MutexGuard};

    /// The bytes of all pieces.
    pub(super) static FROM_SYSTEM: AtomicUsize = AtomicUsize::new(0);

    /// One test at a time, so that each can say what it took from the system.
    fn alone() -> MutexGuard<'static, ()> {
        static ONE: Mutex<()> = Mutex::new(());
        ONE.lock().unwrap_or_else(|e| e.into_inner())
    }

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
        let _alone = alone();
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
        let _alone = alone();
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

    /// What the system has to give for `rounds` of `round` after the first `rounds`, in bytes.
    fn taken_later(rounds: usize, mut round: impl FnMut()) -> usize {
        (0..rounds).for_each(|_| round());
        let before = FROM_SYSTEM.load(Relaxed);
        (0..rounds).for_each(|_| round());
        FROM_SYSTEM.load(Relaxed) - before
    }

    /// Threads that start at the same time each find the lists of one that ended.
    #[test]
    fn rounds_of_threads_take_no_more_memory() {
        let _alone = alone();
        let taken = taken_later(500, || {
            std::thread::scope(|scope| {
                for i in 0..8 {
                    scope.spawn(move || {
                        let mut random = Random(i);
                        let all: Vec<Mine> = (0..100).map(|_| Mine::new(1 + random.below(MOST), 8, 7)).collect();
                        all.into_iter().for_each(Mine::free);
                    });
                }
            });
        });
        // 4,000 threads with a first piece each would be 250 MB. How many of a round run at one time is not always the same.
        assert!(taken <= 8 * LARGEST_PIECE, "{taken}");
    }

    /// One thread makes what another one frees, as long as both run.
    #[test]
    fn what_another_thread_frees_is_used_again() {
        let _alone = alone();
        let (to, from) = sync_channel::<Vec<Mine>>(1);
        let other = std::thread::spawn(move || from.into_iter().flatten().for_each(Mine::free));
        // 25 MB in each half.
        let taken = taken_later(500, || to.send((0..100).map(|i| Mine::new(512, 8, i)).collect()).expect("receiver"));
        drop(to);
        other.join().expect("no panic");
        assert!(taken <= 2 * LARGEST_PIECE, "{taken}");
    }

    /// Values of a thread are dropped, and new ones are made, after its lists were handed on.
    #[test]
    fn what_a_thread_does_at_its_end_takes_no_more_memory() {
        struct Late(Vec<Mine>);
        impl Drop for Late {
            fn drop(&mut self) {
                self.0.drain(..).for_each(Mine::free);
                (0..50).for_each(|_| Mine::new(300, 8, 9).free());
            }
        }
        thread_local!(static LATE: UnsafeCell<Late> = const { UnsafeCell::new(Late(Vec::new())) });
        let _alone = alone();
        let taken = taken_later(500, || {
            let used = std::thread::spawn(|| {
                // It was asked for before the pool of the thread was, so it is dropped after it on some systems, and before on others.
                LATE.with(|l| l.get());
                let all = (0..100).map(|i| Mine::new(300, 8, i)).collect();
                // SAFETY: only this thread has it, and there is no other reference.
                LATE.with(|l| unsafe { (*l.get()).0 = all });
            });
            used.join().expect("no panic");
        });
        assert!(taken <= LARGEST_PIECE, "{taken}");
    }

    #[test]
    fn what_other_layouts_ask_for_comes_from_the_system() {
        let list = |size, align| list(Layout::from_size_align(size, align).expect("layout"));
        assert_eq!([list(1, 1), list(16, 16), list(17, 1), list(MOST, 8)], [Some(0), Some(0), Some(1), Some(SIZES - 1)]);
        assert_eq!([list(0, 1), list(8, 32), list(MOST + 1, 1), list(isize::MAX as usize, 1)], [None; 4]);
    }
}
