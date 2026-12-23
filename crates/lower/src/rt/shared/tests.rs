//! Threads that allocate, exchange and free blocks at random, in the interpreter, which
//! interrupts them anywhere, and as native code.

use super::*;
use std::process::Command;
use vow_backend::{Exit, Interpreter, Options};
use vow_ir::Program;

/// Statuses with which the program under test ends when something is wrong.
const OVERWRITTEN: i64 = 91;
const NOT_ZERO: i64 = 92;
const LEAKED: i64 = 93;
const TOO_LARGE: i64 = 94;

/// The table that threads exchange blocks through: a lock, the number of threads that are not
/// done, and slots with a block or 0.
const TABLE_LOCK: i64 = 0;
const RUNNING: i64 = 64;
const SLOTS: i64 = 128;

#[derive(Clone, Copy)]
struct Shape {
    threads: i64,
    /// Each thread is followed by another when it ends, until there were this many in turn.
    turns: i64,
    /// What each thread does this many times: put a new block, or none, in a slot of the
    /// table, and free what was there.
    ops: i64,
    slots: i64,
    /// Of 16 operations, how many put a block in a slot.
    fill: i64,
    /// Block sizes are 32 bytes and up to this many, now and then more than `SMALL_LIMIT`.
    spread: i64,
}

fn check(cond: Expr, status: i64) -> Expr {
    if_(cond, Expr::Unit, prim(PrimOp::Abort, vec![int(status)]), Ty::Unit)
}

/// `xorshift`: never 0 for a start that is not 0.
fn step(fb: &mut Fb, x: Expr, then: impl FnOnce(&mut Fb, Expr) -> Expr) -> Expr {
    let mix = |x: Expr, op: PrimOp, by: i64| prim(PrimOp::Xor, vec![x.clone(), prim(op, vec![x, int(by)])]);
    fb.let_(Ty::I64, mix(x, PrimOp::Shl, 13), |fb, x| {
        fb.let_(Ty::I64, mix(x, PrimOp::ShrU, 7), |fb, x| fb.let_(Ty::I64, mix(x, PrimOp::Shl, 17), then))
    })
}

/// The number that `x` picks from `0..n`.
fn pick(x: Expr, shift: i64, n: i64) -> Expr {
    prim(PrimOp::Rem, vec![prim(PrimOp::ShrU, vec![x, int(shift)]), int(n)])
}

/// The program of `main`: starts the threads, waits for them, frees what is left, and gives
/// all that is cached back to the heap. Its result is 0 when only areas are left.
fn program(s: &Shape) -> Program {
    let mut t = FnTable { threaded: true, ..FnTable::default() };
    let main = t.reserve();
    let (alloc, free, fill, leave) = (t.alloc(), t.free(), t.fill(), t.leave());
    // Every word of a block is its address, except that the last tells the size, too.
    let all_equal = t.memo("test.all_equal", |_, me| {
        let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64, Ty::I64]);
        let (a, end, w, status) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
        let wrong = prim(PrimOp::Abort, vec![status.clone()]);
        let next = call(me, vec![add(a.clone(), int(8)), end.clone(), w.clone(), status]);
        let same = if_(eq(load(a.clone()), w), Expr::Unit, wrong, Ty::Unit);
        let one = fb.seq(same, next);
        let body = if_(lt(a, end), one, Expr::Unit, Ty::Unit);
        fb.finish("test.all_equal", Ty::Unit, body)
    });
    let end_of = |p: Expr| add(p.clone(), sub(size_of(load(sub(p, int(8)))), int(8)));
    let new = t.memo("test.new", |t, _| {
        let mut fb = Fb::new(&[Ty::I64]);
        let n = fb.p(0);
        let size = block_size(&mut fb, n);
        let body = t.new_block(&mut fb, call(alloc, vec![size]), |_, fb, p, from| {
            let words = div(sub(end_of(p.clone()), p.clone()), 8);
            let zeros = call(fill, vec![p.clone(), words.clone(), int(0), from.clone()]);
            let seen = call(all_equal, vec![p.clone(), end_of(p.clone()), int(0), int(NOT_ZERO)]);
            let mark = call(fill, vec![p.clone(), words, p.clone(), from]);
            fb.seqs(vec![zeros, seen, mark], p)
        });
        fb.finish("test.new", Ty::I64, body)
    });
    let drop = t.memo("test.drop", |_, _| {
        let mut fb = Fb::new(&[Ty::I64]);
        let p = fb.p(0);
        let intact = call(all_equal, vec![p.clone(), end_of(p.clone()), p.clone(), int(OVERWRITTEN)]);
        let both = fb.seq(intact, call(free, vec![p.clone()]));
        let body = ne0(p, both, Expr::Unit, Ty::Unit);
        fb.finish("test.drop", Ty::Unit, body)
    });
    // The thread's own blocks go through one slot of its own as well, so that not every
    // block changes hands.
    let run = t.memo("test.run", |_, me| {
        let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64, Ty::I64]);
        let (table, x, left, kept) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
        let one = step(&mut fb, x, |fb, x| {
            let small = add(int(24), pick(x.clone(), 8, s.spread));
            let big = add(int(24), pick(x.clone(), 8, 40 * s.spread + 1200));
            let bytes = if_(eq(pick(x.clone(), 40, 16), int(0)), big, small, Ty::I64);
            let wanted = lt(pick(x.clone(), 32, 16), int(s.fill));
            fb.let_(Ty::I64, if_(wanted, call(new, vec![bytes]), int(0), Ty::I64), |fb, p| {
                let slot = add(table.clone(), add(int(SLOTS), mul(pick(x.clone(), 48, s.slots), int(8))));
                fb.let_(Ty::I64, slot, |fb, slot| {
                    let lock = |op| prim(op, vec![add(table.clone(), int(TABLE_LOCK))]);
                    let swapped = fb.let_(Ty::I64, load(slot.clone()), |fb, q| {
                        fb.seqs(vec![store(slot, p.clone()), lock(PrimOp::Unlock)], q)
                    });
                    let swapped = fb.seq(lock(PrimOp::Lock), swapped);
                    let theirs = if_(eq(pick(x.clone(), 44, 3), int(0)), p, swapped, Ty::I64);
                    fb.let_(Ty::I64, theirs, |fb, q| {
                        // A third of the blocks stay with the thread for one operation.
                        fb.seq(call(drop, vec![kept]), call(me, vec![table, x, sub(left.clone(), int(1)), q]))
                    })
                })
            })
        });
        let done = call(drop, vec![fb.p(3)]);
        let body = if_(lt(int(0), left), one, done, Ty::Unit);
        fb.finish("test.run", Ty::Unit, body)
    });
    let thread = t.memo("test.thread", |_, me| {
        let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
        let (table, x, turns) = (fb.p(0), fb.p(1), fb.p(2));
        let next = Expr::Spawn { func: me, args: vec![table.clone(), add(x.clone(), int(1)), sub(turns.clone(), int(1))] };
        let next = if_(lt(int(1), turns), next, Expr::Unit, Ty::Unit);
        let running = add(table.clone(), int(RUNNING));
        let lock = |op| prim(op, vec![add(table.clone(), int(TABLE_LOCK))]);
        let body = fb.seqs(
            vec![
                call(run, vec![table.clone(), x, int(s.ops), int(0)]),
                next,
                call(leave, vec![]),
                lock(PrimOp::Lock),
                store(running.clone(), sub(load(running.clone()), int(1))),
                lock(PrimOp::Unlock),
            ],
            prim(PrimOp::Wake, vec![running, int(i64::MAX)]),
        );
        fb.finish("test.thread", Ty::Unit, body)
    });
    let join = t.memo("test.join", |_, me| {
        let mut fb = Fb::new(&[Ty::I64]);
        let table = fb.p(0);
        let running = add(table.clone(), int(RUNNING));
        let lock = |op| prim(op, vec![add(table.clone(), int(TABLE_LOCK))]);
        let n = fb.let_(Ty::I64, load(running.clone()), |fb, n| fb.seq(lock(PrimOp::Unlock), n));
        let n = fb.seq(lock(PrimOp::Lock), n);
        let body = fb.let_(Ty::I64, n, |fb, n| {
            let again = fb.seq(prim(PrimOp::Wait, vec![running, n.clone()]), call(me, vec![table]));
            ne0(n, again, Expr::Unit, Ty::Unit)
        });
        fb.finish("test.join", Ty::Unit, body)
    });
    let clear = t.memo("test.clear", |_, me| {
        let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
        let (slot, end) = (fb.p(0), fb.p(1));
        let one = fb.seq(call(drop, vec![load(slot.clone())]), call(me, vec![add(slot.clone(), int(8)), end.clone()]));
        let body = if_(lt(slot, end), one, Expr::Unit, Ty::Unit);
        fb.finish("test.clear", Ty::Unit, body)
    });
    let (empty, settle) = (t.empty_store(), t.settle());
    let body = {
        let mut fb = Fb::new(&[]);
        let bytes = SLOTS + 8 * s.slots;
        let table = {
            let size = block_size(&mut fb, int(bytes));
            t.new_block(&mut fb, call(alloc, vec![size]), |_, fb, p, from| {
                fb.seq(call(fill, vec![p.clone(), int(bytes / 8), int(0), from]), p)
            })
        };
        let body = fb.let_(Ty::I64, table, |fb, table| {
            let mut steps = vec![store(add(table.clone(), int(RUNNING)), int(s.threads * s.turns))];
            for k in 0..s.threads {
                let args = vec![table.clone(), int(0x9e37_79b9_7f4a_7c15u64 as i64 ^ (k * 0x1234_5678_9abc + 1)), int(s.turns)];
                steps.push(Expr::Spawn { func: thread, args });
            }
            steps.push(call(join, vec![table.clone()]));
            let first = add(table.clone(), int(SLOTS));
            steps.push(call(clear, vec![first.clone(), add(first, int(8 * s.slots))]));
            steps.push(call(free, vec![table]));
            // The most that may be live, more than once over; one region and two batches of
            // each of the sizes for each thread; and the areas.
            let sizes = s.spread / 16 + 3;
            let live = (s.slots + 2 * s.threads) * (s.spread + 40) + (s.slots / 8 + 64) * (40 * s.spread + 1300);
            let bound = 4 * live + (2 * s.threads + 1) * (REGION + 2 * BATCH * sizes + AREA_BLOCK);
            let top = load(int(USED_END));
            let top = max(fb, top, load(int(HEAP_TOP)));
            steps.push(check(lt(top, int(SHARED_HEAP_START + bound)), TOO_LARGE));
            steps.push(call(leave, vec![]));
            steps.push(call(empty, vec![load(int(AREAS))]));
            steps.push(store(int(STORE_BYTES), int(0)));
            steps.push(call(settle, vec![]));
            let none = if_(eq(load(int(LIVE_BLOCKS)), int(0)), eq(load(int(LIVE_BYTES)), int(0)), Expr::Bool(false), Ty::Bool);
            steps.push(check(none, LEAKED));
            // All that is in use at the end of the heap are areas.
            fb.seqs(steps, int(0))
        });
        fb.finish("main", Ty::I64, body)
    };
    t.define(main, body);
    let funcs = t.funcs.into_iter().map(|f| f.expect("defined")).collect();
    let p = Program { types: vec![], funcs, main, imports: vec![], exports: vec![] };
    vow_backend::validate(&p).expect("a valid program");
    p
}

fn word(mem: &[u8], at: i64) -> i64 {
    i64::from_le_bytes(mem[at as usize..at as usize + 8].try_into().unwrap())
}

/// After the program: the heap is tiled by areas and free blocks, no two of these adjacent, and
/// the records of all areas are empty.
fn check_heap(mem: &[u8], threads: i64) {
    let mut areas = std::collections::BTreeSet::new();
    let (mut a, mut idle) = (word(mem, AREAS), 0);
    while a != 0 {
        assert!(areas.insert(a), "an area is listed twice");
        for size in (MIN_BLOCK..SMALL_LIMIT).step_by(16) {
            assert_eq!(word(mem, a + size), 0, "a block is left in a list");
            assert_eq!(word(mem, a + size + 8), BATCH / size, "room for {size}");
            assert_eq!(word(mem, a + SPARES + size), 0, "a spare is left");
            assert_eq!(word(mem, a + STORED + size), 0, "a batch is left in the store");
        }
        assert_eq!(word(mem, a + REGION_AT), 0, "a region is left");
        a = word(mem, a + NEXT);
    }
    // Each thread starts its successor before it gives its area back.
    assert!(!areas.is_empty() && areas.len() as i64 <= 2 * threads + 1);
    a = word(mem, IDLE_AREAS);
    while a != 0 {
        idle += 1;
        assert!(areas.contains(&a));
        a = word(mem, a + NEXT_IDLE);
    }
    assert_eq!(idle, areas.len(), "every area is idle");
    let (mut b, mut before_free, mut free, mut used) = (SHARED_HEAP_START, false, 0, 0);
    while b < word(mem, HEAP_TOP) {
        let h = word(mem, b);
        let size = h & -16;
        assert!(size >= MIN_BLOCK, "a block of {size} bytes at {b}");
        if h & FREE != 0 {
            assert!(!before_free, "two adjacent free blocks");
            assert_eq!((h, word(mem, b + size - 8)), (size + FREE, size));
            free += size;
        } else {
            assert_eq!(h & PREV_FREE != 0, before_free);
            assert_eq!(areas.range(b..b + size).count(), 1, "a block at {b} that nobody has");
            used += 1;
        }
        before_free = h & FREE != 0;
        b += size;
    }
    assert_eq!(b, word(mem, HEAP_TOP));
    assert!(!before_free, "the last block is free");
    assert_eq!((used, free), (areas.len(), word(mem, FREE_BYTES)));
    assert!(mem[NOWHERE as usize..HEAP_LOCK as usize].iter().all(|b| *b == 0), "nobody's records were written");
    assert!((0..SMALL_LIMIT / 2).step_by(8).all(|o| word(mem, STORE_BASE + o) == 0), "counters of batches");
}

fn interpret(s: &Shape, seed: u64) {
    let p = program(s);
    let mut it = Interpreter::new(&p).expect("valid program");
    it.set_schedule(seed);
    let exit = it.run_main().unwrap_or_else(|e| panic!("seed {seed}: {e:?}"));
    assert_eq!(exit, Exit::Return(0), "seed {seed}");
    check_heap(it.memory(), s.threads);
}

#[test]
fn one_thread_at_a_time() {
    for spread in [16, 100, 900, 3000] {
        interpret(&Shape { threads: 3, turns: 1, ops: 3000, slots: 40, fill: 9, spread }, 0);
    }
}

#[test]
fn interrupted_anywhere() {
    for seed in 1..60 {
        let spread = [16, 60, 500, 1500][seed as usize % 4];
        let (threads, fill) = (2 + seed as i64 % 3, 6 + seed as i64 % 9);
        interpret(&Shape { threads, turns: 1, ops: 150, slots: 1 + seed as i64 % 20, fill, spread }, seed * 0x9e37_79b9);
    }
}

/// Blocks of one size, enough of them that batches move through the store.
#[test]
fn batches_move_between_threads() {
    for seed in 1..12 {
        interpret(&Shape { threads: 2, turns: 1, ops: 1500, slots: 400, fill: 8, spread: 1 }, seed * 77_777);
        interpret(&Shape { threads: 3, turns: 1, ops: 400, slots: 30, fill: 9, spread: 900 }, seed * 77_777);
    }
}

/// Threads that end give what they have to the heap, where it lies between what others have.
#[test]
fn threads_come_and_go() {
    for seed in 1..40 {
        let spread = [16, 60, 500, 1500][seed as usize % 4];
        interpret(&Shape { threads: 3, turns: 12, ops: 20, slots: 12, fill: 9, spread }, seed * 0x1234_5677);
    }
}

fn native(s: &Shape, runs: usize) {
    let p = program(s);
    for optimize in [true, false] {
        let elf = vow_backend::emit_elf_x86_64(&p, &Options { optimize, bounds_checks: false }).expect("emit ELF");
        // Next to the test itself, in the target directory.
        let path = std::env::current_exe().expect("the path of this test").with_file_name(format!("shared-{}-{optimize}-{}", std::process::id(), s.spread));
        std::fs::write(&path, elf).unwrap();
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        for _ in 0..runs {
            let status = loop {
                match Command::new(&path).status() {
                    Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => {
                        std::thread::sleep(std::time::Duration::from_millis(5));
                    }
                    r => break r.expect("run"),
                }
            };
            assert_eq!(status.code(), Some(0), "optimize: {optimize}, spread {}", s.spread);
        }
        let _ = std::fs::remove_file(&path);
    }
}

#[test]
fn native_threads() {
    for spread in [16, 100, 900, 3000] {
        native(&Shape { threads: 4, turns: 1, ops: 100_000, slots: 300, fill: 9, spread }, 4);
        native(&Shape { threads: 4, turns: 60, ops: 300, slots: 100, fill: 9, spread }, 4);
    }
}
