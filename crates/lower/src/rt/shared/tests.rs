//! Threads that allocate, exchange and free blocks at random, in the interpreter, which
//! interrupts them anywhere, as native code, and as WebAssembly on a machine that sees every
//! data race.

#[path = "../../../../backend/tests/common/race.rs"]
mod race;

use super::back;
use super::*;
use race::{End, Host, Machine, Module};
use std::process::Command;
use vow_backend::{Exit, Interpreter, Options};
use vow_ir::Program;

/// Statuses with which the program under test ends when something is wrong.
const OVERWRITTEN: i64 = 91;
const NOT_ZERO: i64 = 92;
const LEAKED: i64 = 93;
const TOO_LARGE: i64 = 94;
const TOO_SMALL: i64 = 96;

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
    /// Every second thread puts a block in a slot every time, and the others only take, so
    /// that blocks always go the same way. Then `fill` is not used, and no block is larger
    /// than `spread` says, so that the store comes to hold most of the heap.
    one_way: bool,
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
    program_for(s, 256, false)
}

/// The same with blocks of `KEPT_LIMIT` bytes and more, none larger than `spread` says. Of each, two words at the start and the last one that was asked for are
/// looked at: that one, and not the last one of the block, which would be right for a block that is too small.
fn sparse(s: &Shape) -> Program {
    program_for(s, 256, true)
}

/// The same, and now and then a thread does what it would before a long wait ([`rest`]).
fn resting(s: &Shape, sparse: bool) -> Program {
    program_with(s, 256, sparse, true)
}

/// The same with pages of so many bytes, which a real system does not have as small as those of `program`.
fn program_for(s: &Shape, page: i64, sparse: bool) -> Program {
    program_with(s, page, sparse, false)
}

fn program_with(s: &Shape, page: i64, sparse: bool, rests: bool) -> Program {
    let mut t = FnTable { threaded: true, gives_back: page, ..FnTable::default() };
    let main = t.reserve();
    let (alloc, free, fill, leave) = (t.alloc(), t.free(), t.fill(), t.leave());
    let rest = rests.then(|| t.rest_at_once());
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
    let header = |p: Expr| prim(PrimOp::LoadWord, vec![sub(p, int(8))]);
    let end_of = |p: Expr| add(p.clone(), sub(size_of(header(p)), int(8)));
    let new = t.memo("test.new", |t, _| {
        let mut fb = Fb::new(&[Ty::I64]);
        let n = fb.p(0);
        if sparse {
            let size = block_size(&mut fb, n);
            let body = fb.let_(Ty::I64, size, |fb, size| {
                fb.let_(Ty::I64, call(alloc, vec![size.clone()]), |fb, p| {
                    let enough = check(le(size.clone(), size_of(header(p.clone()))), TOO_SMALL);
                    let last = add(p.clone(), sub(size.clone(), int(16)));
                    let mark = vec![store(p.clone(), p.clone()), store(add(p.clone(), int(8)), size), store(last, p.clone())];
                    fb.seqs([vec![enough], mark].concat(), p)
                })
            });
            return fb.finish("test.new", Ty::I64, body);
        }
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
        let is = |at: Expr| check(eq(load(at), p.clone()), OVERWRITTEN);
        let intact = if sparse {
            fb.seq(is(p.clone()), is(add(p.clone(), sub(load(add(p.clone(), int(8))), int(16)))))
        } else {
            call(all_equal, vec![p.clone(), end_of(p.clone()), p.clone(), int(OVERWRITTEN)])
        };
        let both = fb.seq(intact, call(free, vec![p.clone()]));
        let body = ne0(p, both, Expr::Unit, Ty::Unit);
        fb.finish("test.drop", Ty::Unit, body)
    });
    // The thread's own blocks go through one slot of its own as well, so that not every
    // block changes hands.
    let run = t.memo("test.run", |_, me| {
        let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64, Ty::I64, Ty::I64]);
        let (table, x, left, kept, often) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3), fb.p(4));
        let one = step(&mut fb, x, |fb, x| {
            let least = if sparse { KEPT_LIMIT } else { 24 };
            let small = add(int(least), pick(x.clone(), 8, s.spread + 24 - least));
            let big = add(int(24), pick(x.clone(), 8, 40 * s.spread + 1200));
            let large = eq(pick(x.clone(), 40, 16), int(if s.one_way || sparse { 16 } else { 0 }));
            let bytes = if_(large, big, small, Ty::I64);
            let wanted = lt(pick(x.clone(), 32, 16), often.clone());
            fb.let_(Ty::I64, if_(wanted, call(new, vec![bytes]), int(0), Ty::I64), |fb, p| {
                let slot = add(table.clone(), add(int(SLOTS), mul(pick(x.clone(), 48, s.slots), int(8))));
                fb.let_(Ty::I64, slot, |fb, slot| {
                    let lock = |op| prim(op, vec![add(table.clone(), int(TABLE_LOCK))]);
                    let swapped =
                        fb.let_(Ty::I64, load(slot.clone()), |fb, q| fb.seqs(vec![store(slot, p.clone()), lock(PrimOp::Unlock)], q));
                    let swapped = fb.seq(lock(PrimOp::Lock), swapped);
                    let theirs = if_(eq(pick(x.clone(), 44, 3), int(0)), p, swapped, Ty::I64);
                    fb.let_(Ty::I64, theirs, |fb, q| {
                        // A third of the blocks stay with the thread for one operation.
                        let mut steps = vec![call(drop, vec![kept])];
                        if let Some(rest) = rest {
                            steps.push(if_(eq(pick(x.clone(), 53, 40), int(0)), call(rest, vec![]), Expr::Unit, Ty::Unit));
                        }
                        fb.seqs(steps, call(me, vec![table, x, sub(left.clone(), int(1)), q, often]))
                    })
                })
            })
        });
        let done = call(drop, vec![fb.p(3)]);
        let body = if_(lt(int(0), left), one, done, Ty::Unit);
        fb.finish("test.run", Ty::Unit, body)
    });
    let thread = t.memo("test.thread", |_, me| {
        let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64, Ty::I64]);
        let (table, x, turns, often) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
        let args = vec![table.clone(), add(x.clone(), int(1)), sub(turns.clone(), int(1)), often.clone()];
        let next = Expr::Spawn { func: me, args };
        let next = if_(lt(int(1), turns), next, Expr::Unit, Ty::Unit);
        let running = add(table.clone(), int(RUNNING));
        let lock = |op| prim(op, vec![add(table.clone(), int(TABLE_LOCK))]);
        let body = fb.seqs(
            vec![
                call(run, vec![table.clone(), x, int(s.ops), int(0), often]),
                next,
                call(leave, vec![]),
                lock(PrimOp::Lock),
                prim(PrimOp::StoreWord, vec![running.clone(), sub(load(running.clone()), int(1))]),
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
            let again = fb.seq(prim(PrimOp::Wait, vec![running, n.clone(), int(-1)]), call(me, vec![table]));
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
    let (empty, common, settle) = (t.empty_store(), t.empty_common(), t.settle());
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
                let often = if s.one_way { 16 * (k % 2) } else { s.fill };
                let x = 0x9e37_79b9_7f4a_7c15u64 as i64 ^ (k * 0x1234_5678_9abc + 1);
                let args = vec![table.clone(), int(x), int(s.turns), int(often)];
                steps.push(Expr::Spawn { func: thread, args });
            }
            steps.push(call(join, vec![table.clone()]));
            let first = add(table.clone(), int(SLOTS));
            steps.push(call(clear, vec![first.clone(), add(first, int(8 * s.slots))]));
            steps.push(call(free, vec![table]));
            // The most that may be live, more than once over; one region and two batches of
            // each of the sizes for each thread; and the areas. The store may hold as much.
            let sizes = s.spread / 16 + 3;
            let live = (s.slots + 2 * s.threads) * (s.spread + 40) + (s.slots / 8 + 64) * (40 * s.spread + 1300);
            // Common blocks, too, where there are blocks so large.
            let common_blocks = if sparse || 40 * s.spread + 1300 > KEPT_LIMIT { COMMON_LEAST } else { 0 };
            let bound = 2 * (2 * live + (2 * s.threads + 1) * (REGION + 2 * BATCH * sizes + AREA_BLOCK + common_blocks));
            let top = load(int(USED_END));
            let top = max(fb, top, load(int(HEAP_TOP)));
            steps.push(check(lt(top, int(SHARED_HEAP_START + bound)), TOO_LARGE));
            steps.push(call(leave, vec![]));
            steps.push(call(empty, vec![load(int(AREAS))]));
            steps.push(store(int(STORE_BYTES), int(0)));
            steps.push(call(common, vec![int(0), int(i64::MAX)]));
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
    let p = Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data: vec![] };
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
        assert_eq!((word(mem, a + KEPT_BYTES), word(mem, a + KEPT_BLOCKS)), (0, 0), "large blocks are left");
        assert!((0..KEPT_CLASSES + 3).all(|k| word(mem, a + KEPT + 8 * k) == 0), "a large block is left in a list");
        a = word(mem, a + NEXT);
    }
    assert_eq!((word(mem, COMMON_BYTES), word(mem, COMMON_BLOCKS), word(mem, COMMON_HELD)), (0, 0, 0), "common blocks are left");
    assert_eq!((word(mem, LAST_TRY), word(mem, MAY_FAIL)), (0, 0), "a request that is not over");
    assert!((0..=COMMON_CLASSES).all(|k| word(mem, COMMON + 8 * k) == 0), "a common block is left in a list");
    // Each thread starts its successor before it gives its area back, and may take long for that: then there are more than two
    // for each of those that run at once. In one of 400 orders of `threads_come_and_go` three threads had eight.
    assert!(!areas.is_empty() && areas.len() as i64 <= 4 * threads + 1, "{} areas", areas.len());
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

/// `p` as WebAssembly, by both emitters, and each also with threads that sleep soon.
fn modules(p: &Program) -> [Module; 4] {
    [(false, false), (true, false), (false, true), (true, true)].map(|(optimize, quick)| {
        let options = Options { optimize, bounds_checks: !optimize, threads: true, ..Options::default() };
        let mut m = Module::new(&vow_backend::emit_wasm(p, &options).expect("emit Wasm"));
        if quick {
            m.hurry();
        }
        m
    })
}

/// Runs a program in some orders on a machine that ends at a data race, and checks the heap.
fn race(p: &Program, threads: i64, seeds: std::ops::Range<u64>) {
    let modules = modules(p);
    for seed in seeds {
        let host = Host { seed, pages: 1024, wakes: seed % 3 == 1, ..Host::default() };
        let mut m = Machine::new(&modules[seed as usize % modules.len()], host);
        m.asked_lock = Some(HEAP_LOCK as usize);
        let end = m.main();
        assert_eq!(end, End::Returned(0), "seed {seed}");
        check_heap(m.memory(), threads);
    }
}

#[test]
fn no_data_race() {
    let shape = Shape { threads: 3, turns: 1, ops: 300, slots: 20, fill: 9, one_way: false, spread: 60 };
    let small = Shape { spread: 16, ops: 1500, slots: 400, ..shape };
    let large = Shape { spread: 1500, ops: 150, ..shape };
    let one_way = Shape { one_way: true, ops: 1500, slots: 100, spread: 1, ..shape };
    let turns = Shape { threads: 3, turns: 8, ops: 20, slots: 12, ..shape };
    let regions = Shape { threads: 4, turns: 8, ops: 2, slots: 1, fill: 16, spread: 1, ..shape };
    std::thread::scope(|scope| {
        for (i, s) in [shape, small, large, one_way, turns, regions].into_iter().enumerate() {
            scope.spawn(move || race(&program(&s), s.threads * s.turns, 100 * i as u64..100 * i as u64 + 16));
        }
        scope.spawn(|| race(&neighbours(100), 2, 0..16));
        scope.spawn(|| race(&sparse(&Shape { ops: 150, slots: 5, spread: 900_000, ..shape }), 3, 700..732));
        scope.spawn(|| {
            let modules = modules(&batches(100));
            for seed in 0..40 {
                let end = Machine::new(&modules[seed as usize % 4], Host { seed, ..Host::default() }).main();
                assert_eq!(end, End::Returned(0), "seed {seed}");
            }
        });
    });
}

/// Each `LoadWord` and each `StoreWord` of the allocator is needed: with a `Load64` or `Store64` in its
/// place there is a race.
#[test]
fn every_shared_word_is_needed() {
    /// Makes the `n`th of them in `e` an ordinary access.
    fn weaken(e: &mut Expr, n: &mut i64) {
        match e {
            Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
            Expr::Let { val, body, .. } => {
                weaken(val, n);
                weaken(body, n);
            }
            Expr::Prim { op, args } => {
                if matches!(op, PrimOp::LoadWord | PrimOp::StoreWord) {
                    if *n == 0 {
                        *op = if *op == PrimOp::LoadWord { PrimOp::Load64 } else { PrimOp::Store64 };
                    }
                    *n -= 1;
                }
                args.iter_mut().for_each(|a| weaken(a, n));
            }
            Expr::Call { args, .. } | Expr::CallImport { args, .. } | Expr::Ctor { args, .. } | Expr::Spawn { args, .. } => {
                args.iter_mut().for_each(|a| weaken(a, n));
            }
            Expr::If { cond, then, els, .. } => [cond, then, els].into_iter().for_each(|e| weaken(e, n)),
            Expr::Match { scrut, arms, .. } => {
                weaken(scrut, n);
                arms.iter_mut().for_each(|a| weaken(&mut a.body, n));
            }
            Expr::Par { calls, body } => {
                calls.iter_mut().flat_map(|c| &mut c.args).for_each(|a| weaken(a, n));
                weaken(body, n);
            }
        }
    }
    let shape = Shape { threads: 3, turns: 1, ops: 300, slots: 20, fill: 9, one_way: false, spread: 60 };
    let programs = [
        batches(40),
        neighbours(60),
        program(&Shape { threads: 4, turns: 8, ops: 2, slots: 1, fill: 16, spread: 1, ..shape }),
        program(&Shape { threads: 3, turns: 8, ops: 20, slots: 12, spread: 500, ..shape }),
        program(&Shape { spread: 1, ops: 1500, slots: 400, ..shape }),
    ];
    // By the name of the function and the place in it, the programs without it.
    let mut weak = std::collections::BTreeMap::<_, Vec<Program>>::new();
    for p in &programs {
        for (i, f) in p.funcs.iter().enumerate().filter(|(_, f)| f.name.starts_with("rt.")) {
            for k in 0.. {
                let (mut e, mut n) = (f.body.clone(), k);
                weaken(&mut e, &mut n);
                if n >= 0 {
                    break;
                }
                let mut p = p.clone();
                p.funcs[i].body = e;
                weak.entry((f.name.clone(), k)).or_default().push(p);
            }
        }
    }
    let names: Vec<&str> = weak.keys().map(|(name, _)| &name[..]).collect();
    for name in ["rt.free", "rt.release", "rt.carve", "rt.take_batch", "rt.give_batch"] {
        assert!(names.contains(&name), "{names:?}");
    }
    let races = |programs: &[Program]| {
        let modules: Vec<_> = programs.iter().map(modules).collect();
        (0..40).any(|seed| {
            modules.iter().any(|of_program| {
                let host = Host { seed, pages: 1024, ..Host::default() };
                matches!(Machine::new(&of_program[seed as usize % 4], host).main(), End::Race(_))
            })
        })
    };
    let (all, next) = (Vec::from_iter(&weak), std::sync::atomic::AtomicUsize::new(0));
    let left = std::sync::Mutex::new(vec![]);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some((at, programs)) = all.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    if !races(programs) {
                        left.lock().unwrap().push(at);
                    }
                }
            });
        }
    });
    let left = left.into_inner().unwrap();
    assert!(left.is_empty(), "of {names:?}, nothing shows that these are needed: {left:?}");
}

/// Two threads that take a batch and give it back, each with a record of its own, until one
/// empties the store: the other looks whether there is a batch all the time. Not for
/// `check_heap`: the batch is made of one block.
fn batches(turns: i64) -> Program {
    const SIZE: i64 = 1008;
    let mut t = FnTable { threaded: true, gives_back: 256, ..FnTable::default() };
    let main = t.reserve();
    let (area, large, take, give, empty) = (t.area(), t.large(), t.take_batch(), t.give_batch(), t.empty_store());
    let turn = t.memo("test.turn", |_, me| {
        let mut fb = Fb::new(&[Ty::I64]);
        let n = fb.p(0);
        let one = fb.let_(Ty::I64, call(area, vec![]), |fb, own| {
            let r = record(own, int(SIZE));
            let one = fb.let_(Ty::I64, call(take, vec![r.clone(), int(SIZE)]), |_, b| {
                ne0(b.clone(), call(give, vec![b, r, int(SIZE)]), Expr::Unit, Ty::Unit)
            });
            fb.seq(one, call(me, vec![sub(n.clone(), int(1))]))
        });
        fb.finish("test.turn", Ty::Unit, if_(lt(int(0), n), one, Expr::Unit, Ty::Unit))
    });
    let other = t.memo("test.other", |_, _| {
        let mut fb = Fb::new(&[Ty::I64]);
        let steps = vec![call(turn, vec![fb.p(0)]), lock(), call(empty, vec![load(int(AREAS))])];
        let body = fb.seqs(steps, unlock());
        fb.finish("test.other", Ty::Unit, body)
    });
    let body = {
        let mut fb = Fb::new(&[]);
        let body = fb.let_(Ty::I64, call(large, vec![int(SIZE)]), |fb, p| {
            let last = store(p.clone(), int(0));
            let first = fb.let_(Ty::I64, call(area, vec![]), |_, own| call(give, vec![p, record(own, int(SIZE)), int(SIZE)]));
            let steps = vec![last, Expr::Spawn { func: other, args: vec![int(turns)] }, first, call(turn, vec![int(3 * turns)])];
            fb.seqs(steps, int(0))
        });
        fb.finish("main", Ty::I64, body)
    };
    t.define(main, body);
    let funcs = t.funcs.into_iter().map(|f| f.expect("defined")).collect();
    let p = Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data: vec![] };
    vow_backend::validate(&p).expect("a valid program");
    p
}

fn interpret(s: &Shape, seed: u64) {
    interpret_program(&program(s), s, seed);
}

fn interpret_program(p: &Program, s: &Shape, seed: u64) {
    let mut it = Interpreter::new(p).expect("valid program");
    it.set_schedule(seed);
    let exit = it.run_main().unwrap_or_else(|e| panic!("seed {seed}: {e:?}"));
    assert_eq!(exit, Exit::Return(0), "seed {seed}");
    check_heap(it.memory(), s.threads);
}

#[test]
fn one_thread_at_a_time() {
    for spread in [16, 100, 900, 3000] {
        interpret(&Shape { threads: 3, turns: 1, ops: 3000, slots: 40, fill: 9, one_way: false, spread }, 0);
    }
    // Some blocks are too large to be kept.
    const { assert!(40 * 9000 > KEPT_LIMIT) };
    interpret(&Shape { threads: 3, turns: 1, ops: 300, slots: 20, fill: 9, one_way: false, spread: 9000 }, 0);
}

#[test]
fn interrupted_anywhere() {
    for seed in 1..60 {
        let spread = [16, 60, 500, 1500][seed as usize % 4];
        let (threads, fill) = (2 + seed as i64 % 3, 6 + seed as i64 % 9);
        interpret(&Shape { threads, turns: 1, ops: 150, slots: 1 + seed as i64 % 20, fill, one_way: false, spread }, seed * 0x9e37_79b9);
    }
}

/// Threads that rest while others allocate and free.
#[test]
fn rests_between() {
    let shape = Shape { threads: 3, turns: 1, ops: 400, slots: 30, fill: 9, one_way: false, spread: 60 };
    let small = Shape { spread: 16, ops: 1500, slots: 200, ..shape };
    let large = Shape { spread: 3000, ops: 300, ..shape };
    let one_way = Shape { one_way: true, ops: 3000, slots: 100, spread: 1, ..shape };
    let turns = Shape { threads: 3, turns: 8, ops: 60, slots: 12, spread: 900, ..shape };
    // Common blocks, too.
    let common = Shape { ops: 400, slots: 8, spread: 900_000, ..shape };
    std::thread::scope(|scope| {
        for s in [shape, small, large, one_way, turns, common] {
            scope.spawn(move || {
                let sparse = s.spread > KEPT_LIMIT;
                let p = resting(&s, sparse);
                for seed in 0..12 {
                    interpret_program(&p, &Shape { threads: s.threads * s.turns, ..s }, seed * 0x2_4680_1357);
                }
                let fewer = Shape { ops: s.ops / 5, ..s };
                race(&resting(&fewer, sparse), s.threads * s.turns, 900..908);
            });
        }
    });
}

/// Blocks that all threads have together, and some that are too large for that, with the limits of real programs.
#[test]
fn common_blocks() {
    let shape = Shape { threads: 3, turns: 1, ops: 400, slots: 12, fill: 9, one_way: false, spread: COMMON_LIMIT + 200_000 };
    let one_way = Shape { threads: 4, one_way: true, slots: 8, spread: 1_200_000, ..shape };
    let turns = Shape { threads: 3, turns: 8, ops: 20, spread: 500_000, ..shape };
    for s in [shape, one_way, turns] {
        let p = sparse(&s);
        for seed in 0..12 {
            interpret_program(&p, &s, seed * 0x5_1234_5677);
        }
    }
}

#[derive(Clone)]
enum Step {
    /// Puts a block of so many bytes, or up to 15 more, in the slots of this range.
    Take(std::ops::Range<i64>, i64),
    /// Frees them.
    Free(std::ops::Range<i64>),
    /// Frees each of these at this distance, from the first on.
    FreeEach(i64, std::ops::Range<i64>),
    /// What follows is done by a thread that has no area yet.
    Another,
    /// The end of `main`: nothing comes after it.
    Settle,
}
use Step::*;

/// The size of the table with the slots: not one of a common block.
const TABLE_BYTES: i64 = 2_100_000;

/// How a program that takes and frees blocks ends if it may have `most` bytes of memory, and its memory then.
fn steps_within(most: i64, steps: &[Step]) -> (Exit, Vec<u8>) {
    const TABLE: i64 = 32;
    let mut t = FnTable { threaded: true, gives_back: 256, ..FnTable::default() };
    let main = t.reserve();
    let (alloc, free, settle) = (t.alloc(), t.free(), t.settle());
    let slot = |table: &Expr, k: Expr| add(table.clone(), mul(k, int(8)));
    let each = |t: &mut FnTable, name: &str, one: &dyn Fn(&Fb, Expr) -> Expr| {
        t.memo(name, |_, me| {
            let mut fb = Fb::new(&[Ty::I64; 5]);
            let (table, k, end, size) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
            let one = one(&fb, slot(&table, k.clone()));
            let step = fb.seq(one, call(me, vec![table, add(k.clone(), fb.p(4)), end.clone(), size, fb.p(4)]));
            fb.finish(name, Ty::Unit, if_(lt(k, end), step, Expr::Unit, Ty::Unit))
        })
    };
    let take = each(&mut t, "test.take", &|fb, at| store(at, call(alloc, vec![fb.p(3)])));
    let drop = each(&mut t, "test.drop", &|_, at| call(free, vec![load(at)]));
    let mut fb = Fb::new(&[]);
    let body = fb.let_(Ty::I64, call(alloc, vec![int(TABLE_BYTES)]), |fb, table| {
        let steps = steps.iter().map(|s| match s {
            Take(k, size) => call(take, vec![table.clone(), int(TABLE + k.start), int(TABLE + k.end), int((*size + 15) & -16), int(1)]),
            Free(k) => call(drop, vec![table.clone(), int(TABLE + k.start), int(TABLE + k.end), int(0), int(1)]),
            FreeEach(n, k) => call(drop, vec![table.clone(), int(TABLE + k.start), int(TABLE + k.end), int(0), int(*n)]),
            Settle => call(settle, vec![]),
            Another => prim(PrimOp::SetOwn, vec![int(0)]),
        });
        let steps = steps.collect();
        fb.seqs(steps, int(0))
    });
    t.define(main, fb.finish("main", Ty::I64, body));
    let funcs = t.funcs.into_iter().map(|f| f.expect("defined")).collect();
    let p = Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data: vec![] };
    vow_backend::validate(&p).expect("a valid program");
    let mut it = Interpreter::new(&p).expect("valid program");
    it.set_max_memory(most);
    let exit = it.run_main().expect("runs");
    (exit, it.memory().to_vec())
}

/// The memory of a program that may have as much as it wants, at its end.
fn after(steps: &[Step]) -> Vec<u8> {
    let (exit, mem) = steps_within(1 << 30, steps);
    assert_eq!(exit, Exit::Return(0));
    mem
}

/// That the steps need `kib` KiB of memory, and at most `more` besides them.
fn fits(kib: i64, more: i64, steps: &[Step]) {
    let ends = |kib: i64| steps_within(kib << 10, steps).0;
    assert_eq!(ends(kib + more), Exit::Return(0), "{kib} KiB and {more}");
    assert_eq!(ends(kib - 1), Exit::Abort(OOM_STATUS), "the test asks for less than it says");
}

/// What the areas, the table of the test, and rests of blocks take at most, in KiB.
const REST: i64 = (TABLE_BYTES >> 10) + 200;

/// A program is not out of memory while there are free blocks that would do, whatever size is asked for and whatever kind they are of
/// ([`FnTable::more_shared`]).
#[test]
fn a_program_is_not_out_of_memory_while_there_are_free_blocks() {
    const KB: i64 = 1 << 10;
    const MB: i64 = 1 << 20;
    // 40 MB stay. Two blocks of 1.9 MB are freed, and three of 1.2 MB are asked for, by the same thread or by another.
    let held = || Take(0..10, 4 * MB);
    fits(43 * KB, REST + 700, &[held(), Take(10..12, 19 * MB / 10), Free(10..12), Take(12..15, 12 * MB / 10)]);
    fits(43 * KB, REST + 700, &[held(), Take(10..12, 19 * MB / 10), Free(10..12), Another, Take(12..15, 12 * MB / 10)]);
    // Many of 300 KB, freed by a thread that blocks for ever then.
    fits(12 * KB, REST + 900, &[Take(0..40, 300 * KB), Free(0..40), Another, Take(0..10, 12 * MB / 10)]);
    // Those that a thread keeps for itself, for one that it does not.
    fits(29 * KB / 10, REST + 300, &[Take(0..60, 50 * KB), Free(0..60), Take(0..1, 29 * MB / 10)]);
    // Small ones, in lists, spares and the store.
    fits(28 * KB / 10, REST + 300, &[Take(0..6000, 480), Free(0..6000), Take(0..1, 28 * MB / 10)]);
    // The store, which has less than half of the heap here, for blocks that are no larger than a region.
    fits(12 * KB + 6000 * 480 / KB, REST + 300, &[Take(0..4, 3 * MB), Take(10..6010, 480), Free(10..6010), Take(7000..7050, 50_000)]);
    // Small ones in holes that have no room for a region: 2.4 MB in 40 of them, for 34,000 blocks of 64 bytes. They need not one page more
    // than the program had before, so there is no room for a last region either.
    let holes = [Take(0..240, 60_000), FreeEach(6, 0..240), Take(300..34_300, 64)];
    let least = |steps: &[Step]| (200..400).find(|pages| steps_within(pages << 16, steps).0 == Exit::Return(0)).expect("enough");
    assert_eq!(least(&holes), least(&holes[..2]));
    // The same where a region is the first for which there is no more memory.
    let has = after(&holes[..2]).len() as i64;
    assert_eq!(steps_within(has, &holes).0, Exit::Return(0));
    // Holes of 102,464 bytes, from two blocks each, for 100,000 bytes, which are rounded up to 106,528.
    let mut steps: Vec<Step> =
        (0..40).flat_map(|k| [98_336, 4128, 4128].into_iter().zip(3 * k..).map(|(size, at)| Take(at..at + 1, size))).collect();
    steps.extend([FreeEach(3, 0..120), FreeEach(3, 1..120), Take(200..240, 100_000)]);
    fits(40 * (102_464 + 4128) / KB, REST, &steps);
    // The only hole that is large enough comes after more of its class than are looked at otherwise.
    let small = |k: i64| Take(2 * k..2 * k + 1, 2_380_000);
    let apart = |k: i64| Take(2 * k + 1..2 * k + 2, 4000);
    let mut steps = vec![Take(100..101, 2_600_000), Take(101..102, 4000)];
    steps.extend((0..12).flat_map(|k| [small(k), apart(k)]));
    steps.extend([Free(100..101), FreeEach(2, 0..24), Take(200..201, 2_590_000)]);
    fits((12 * 2_380_000 + 2_600_000) / KB, REST + 200, &steps);
}

/// Common blocks are used again as they are: the same requests over and over need no more memory, and not the lock of the heap.
#[test]
fn common_blocks_are_taken_again() {
    let once = [Take(0..4, 700_000), Free(0..4)];
    let again: Vec<Step> = (0..20).flat_map(|_| [Free(0..4), Another, Take(0..4, 700_000)]).collect();
    let first = [Take(0..4, 700_000)];
    let all: Vec<Step> = first.into_iter().chain(again).collect();
    assert_eq!(after(&all).len(), after(&once).len());
}

/// What the common lists have follows from what the program has now, and not from what it had: after a peak it is a few MB, and the heap ends
/// where the last block is.
#[test]
fn common_blocks_go_back_after_a_peak() {
    const MOST: i64 = 4 << 20;
    for size in [270_000, 300_000, 1_000_000, 2_000_000] {
        let n = 80_000_000 / size;
        let mem = after(&[Take(0..n, size)]);
        assert!((n * size..n * size + 16 * n + 16).contains(&word(&mem, COMMON_HELD)), "{size}: {}", word(&mem, COMMON_HELD));
        // While three quarters of them are left, a part of that may be kept.
        let mem = after(&[Take(0..n, size), FreeEach(4, 0..n)]);
        let kept = word(&mem, COMMON_BYTES);
        assert!(kept > MOST / 2 && kept <= n * size / 4, "{size}: {kept}");
        for freed in [vec![Free(0..n)], vec![FreeEach(2, 0..n), Another, FreeEach(2, 1..n)]] {
            let mem = after(&[vec![Take(0..n, size)], freed].concat());
            assert_eq!(word(&mem, COMMON_HELD), 0, "{size}");
            assert!(word(&mem, COMMON_BYTES) <= MOST, "{size}: {}", word(&mem, COMMON_BYTES));
            // What is not kept is free for the heap, so its pages go back.
            let used = word(&mem, HEAP_TOP) - word(&mem, FREE_BYTES);
            assert!(used < MOST + (REST << 10), "{size}: {used}");
        }
    }
}

/// A common block is at most an eighth larger than what it is given for, and never smaller.
#[test]
fn common_blocks_are_not_much_too_large() {
    for asked in (262_176..2_097_184).step_by(99_984) {
        for has in [asked - 16, asked, asked + asked / 8, asked + asked / 8 + 32, asked + asked / 4].map(|n| n & -16) {
            if !(262_176..2_097_184).contains(&has) {
                continue;
            }
            let mem = after(&[Take(0..1, has), Free(0..1), Take(1..2, asked)]);
            let fits = asked <= has && has <= asked + asked / 8;
            let left = word(&mem, COMMON_BLOCKS) == 1;
            assert!(fits || left, "{has} for {asked}");
            // An eighth can be more than one class further, and those lists are not looked at.
            assert!(!fits || !left || has > asked + asked / 16, "{has} is not taken for {asked}");
            assert!(word(&mem, COMMON_HELD) >= asked, "{has} for {asked}");
        }
    }
}

/// Which blocks are common. The numbers are written out, so that a limit that moves is seen.
#[test]
fn the_limits_of_common_blocks() {
    for (size, common) in
        [(245_792, false), (262_176, true), (262_192, true), (2_097_152, true), (2_097_168, true), (2_097_184, false), (2_097_200, false)]
    {
        let mem = after(&[Take(0..1, size), Free(0..1)]);
        let (n, bytes) = (word(&mem, COMMON_BLOCKS), word(&mem, COMMON_BYTES));
        assert_eq!((n, bytes), if common { (1, size) } else { (0, 0) }, "{size}");
        // The first word behind the lists ends the search in the last one.
        assert_eq!(word(&mem, 5208 + 8 * 24), 0, "{size}");
    }
}

/// At the end of `main` the blocks that are left for later are not counted, whichever kind they are of.
#[test]
fn kept_blocks_are_not_live_at_the_end() {
    for size in [48, 5000, 300_000, 1_500_000, 3_000_000] {
        let live = |steps: &[Step]| {
            let mem = after(steps);
            (word(&mem, LIVE_BLOCKS), word(&mem, LIVE_BYTES))
        };
        // The table of the test, and what is not freed.
        assert_eq!(live(&[Take(0..3, size), Free(0..2), Settle]).0, 2, "{size}");
        assert_eq!(live(&[Take(0..3, size), Free(0..3), Settle]), (1, TABLE_BYTES), "{size}");
    }
}

/// Blocks of one size, enough of them that batches move through the store.
#[test]
fn batches_move_between_threads() {
    for seed in 1..12 {
        interpret(&Shape { threads: 2, turns: 1, ops: 1500, slots: 400, fill: 8, one_way: false, spread: 1 }, seed * 77_777);
        interpret(&Shape { threads: 3, turns: 1, ops: 400, slots: 30, fill: 9, one_way: false, spread: 900 }, seed * 77_777);
    }
}

/// One thread allocates what another frees: the batches of the second must find their way back.
#[test]
fn blocks_that_always_go_one_way() {
    for seed in 0..4 {
        interpret(&Shape { threads: 2, turns: 1, ops: 40_000, slots: 200, fill: 0, one_way: true, spread: 1 }, seed * 55_555);
        interpret(&Shape { threads: 4, turns: 1, ops: 5000, slots: 20, fill: 0, one_way: true, spread: 200 }, seed * 55_555);
        // Large ones: what the second keeps goes back to the heap.
        interpret(&Shape { threads: 2, turns: 1, ops: 3000, slots: 60, fill: 0, one_way: true, spread: 3000 }, seed * 55_555);
    }
}

/// Threads that end give what they have to the heap, where it lies between what others have.
#[test]
fn threads_come_and_go() {
    for seed in 1..40 {
        let spread = [16, 60, 500, 1500][seed as usize % 4];
        interpret(&Shape { threads: 3, turns: 12, ops: 20, slots: 12, fill: 9, one_way: false, spread }, seed * 0x1234_5677);
        // Hardly more than a region taken, cut and given back, next to those of others.
        if seed % 3 == 0 {
            interpret(&Shape { threads: 4, turns: 8, ops: 2, slots: 1, fill: 16, one_way: false, spread: 1 }, seed * 0x4321_7765);
        }
    }
}

/// One thread takes regions, cuts blocks from them and gives all back, while another frees and
/// allocates the block that lies before: its flag is set and cleared in the header that the
/// first thread changes. Each time, all headers are checked with the lock held.
fn neighbours(turns: i64) -> Program {
    const SIZE: i64 = 1008;
    const WRONG_FLAG: i64 = 95;
    let mut t = FnTable { threaded: true, gives_back: 256, ..FnTable::default() };
    let main = t.reserve();
    let (area, large, free_large, leave) = (t.area(), t.large(), t.free_large(), t.leave());
    let (new, slice, release, list, uncount) = (t.new_region(), t.slice(), t.release(), t.release_list(), t.uncount_record());
    // From the heap and back to it: `rt.large` would keep the block.
    let (fresh, give) = (t.fresh_large(), t.give_large());
    let other = t.memo("test.other", |_, me| {
        let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
        let (table, n) = (fb.p(0), fb.p(1));
        let one = fb.let_(Ty::I64, call(fresh, vec![call(area, vec![]), int(2000), int(2000)]), |fb, p| {
            let gone = call(give, vec![p.clone(), size_of(prim(PrimOp::LoadWord, vec![sub(p, int(8))]))]);
            fb.seq(gone, call(me, vec![table.clone(), sub(n.clone(), int(1))]))
        });
        let done = vec![call(leave, vec![]), prim(PrimOp::StoreWord, vec![table.clone(), int(1)])];
        let done = fb.seqs(done, prim(PrimOp::Wake, vec![table, int(1)]));
        fb.finish("test.other", Ty::Unit, if_(lt(int(0), n), one, done, Ty::Unit))
    });
    let headers = t.memo("test.headers", |_, me| {
        let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
        let (b, before_free) = (fb.p(0), fb.p(1));
        let one = fb.let_(Ty::I64, load(b.clone()), |fb, h| {
            let free = prim(PrimOp::ShrU, vec![and(h.clone(), FREE), int(1)]);
            fb.let_(Ty::I64, free, |fb, free| {
                let flag = if_(eq(free.clone(), int(0)), and(h.clone(), PREV_FREE), int(0), Ty::I64);
                let right = check(eq(flag, before_free), WRONG_FLAG);
                fb.seq(right, call(me, vec![add(b.clone(), size_of(h)), free]))
            })
        });
        fb.finish("test.headers", Ty::Unit, if_(lt(b, load(int(HEAP_TOP))), one, Expr::Unit, Ty::Unit))
    });
    let turn = t.memo("test.turn", |_, me| {
        let mut fb = Fb::new(&[Ty::I64]);
        let n = fb.p(0);
        let one = fb.let_(Ty::I64, call(area, vec![]), |fb, own| {
            let (r, at) = (record(own.clone(), int(SIZE)), add(own, int(NOWHERE + REGION_AT)));
            let one = fb.let_(Ty::I64, call(new, vec![]), |fb, b| {
                let cut = fb.let_(Ty::I64, call(slice, vec![b.clone(), int(SIZE), r.clone(), at.clone()]), |fb, p| {
                    let put = vec![store(p.clone(), load(r.clone())), store(r.clone(), p), bump_word(add(r.clone(), int(8)), int(-1))];
                    fb.seqs(put, Expr::Unit)
                });
                let steps = vec![
                    store(at.clone(), b.clone()),
                    cut,
                    lock(),
                    call(headers, vec![int(SHARED_HEAP_START), int(0)]),
                    call(uncount, vec![r.clone(), int(SIZE)]),
                    call(list, vec![load(r.clone())]),
                    store(r.clone(), int(0)),
                    store(add(r.clone(), int(8)), batch(int(SIZE))),
                    call(release, vec![load(at.clone())]),
                    store(at.clone(), int(0)),
                ];
                let all = fb.seqs(steps, unlock());
                ne0(b, all, Expr::Unit, Ty::Unit)
            });
            fb.seq(one, call(me, vec![sub(n.clone(), int(1))]))
        });
        fb.finish("test.turn", Ty::Unit, if_(lt(int(0), n), one, Expr::Unit, Ty::Unit))
    });
    let join = t.memo("test.join", |_, me| {
        let mut fb = Fb::new(&[Ty::I64]);
        let done = fb.p(0);
        let again = fb.seq(prim(PrimOp::Wait, vec![done.clone(), int(0), int(-1)]), call(me, vec![done.clone()]));
        fb.finish("test.join", Ty::Unit, ne0(prim(PrimOp::LoadWord, vec![done]), Expr::Unit, again, Ty::Unit))
    });
    let body = {
        let mut fb = Fb::new(&[]);
        let body = fb.let_(Ty::I64, call(large, vec![int(2000)]), |fb, table| {
            let steps = vec![
                store(table.clone(), int(0)),
                Expr::Spawn { func: other, args: vec![table.clone(), int(turns)] },
                call(turn, vec![int(turns)]),
                call(join, vec![table.clone()]),
                call(free_large, vec![table.clone(), size_of(prim(PrimOp::LoadWord, vec![sub(table, int(8))]))]),
                call(leave, vec![]),
                check(eq(load(int(LIVE_BLOCKS)), int(0)), LEAKED),
            ];
            fb.seqs(steps, int(0))
        });
        fb.finish("main", Ty::I64, body)
    };
    t.define(main, body);
    let funcs = t.funcs.into_iter().map(|f| f.expect("defined")).collect();
    let p = Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data: vec![] };
    vow_backend::validate(&p).expect("a valid program");
    p
}

#[test]
fn a_block_is_freed_while_the_next_one_is_cut() {
    let p = neighbours(400);
    for seed in 0..12 {
        let mut it = Interpreter::new(&p).expect("valid program");
        it.set_schedule(seed * 0x1357_9bdf);
        let exit = it.run_main().unwrap_or_else(|e| panic!("seed {seed}: {e:?}"));
        assert_eq!(exit, Exit::Return(0), "seed {seed}");
        check_heap(it.memory(), 2);
    }
}

fn native(s: &Shape, runs: usize) {
    let Some(host) = vow_backend::Target::host() else {
        return println!("skipped: there is no native target for this machine");
    };
    let p = program_for(s, back::PAGE, false);
    for optimize in [true, false] {
        let elf = vow_backend::emit_native(&p, &Options { optimize, bounds_checks: false, ..Options::default() }, host)
            .expect("emit an executable");
        // Next to the test itself, in the target directory.
        let path = std::env::current_exe().expect("the path of this test").with_file_name(format!(
            "shared-{}-{optimize}-{}",
            std::process::id(),
            s.spread
        ));
        std::fs::write(&path, elf).unwrap();
        #[cfg(unix)]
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
    native(&Shape { threads: 4, turns: 1, ops: 20_000, slots: 60, fill: 9, one_way: false, spread: 9000 }, 2);
    // Blocks whose pages go back to the system.
    native(&Shape { threads: 4, turns: 1, ops: 20_000, slots: 40, fill: 9, one_way: false, spread: 300_000 }, 4);
    native(&Shape { threads: 4, turns: 20, ops: 500, slots: 40, fill: 9, one_way: true, spread: 300_000 }, 2);
    for spread in [16, 100, 900, 3000] {
        native(&Shape { threads: 4, turns: 1, ops: 100_000, slots: 300, fill: 9, one_way: false, spread }, 4);
        native(&Shape { threads: 4, turns: 1, ops: 100_000, slots: 100, fill: 0, one_way: true, spread }, 2);
        native(&Shape { threads: 4, turns: 60, ops: 300, slots: 100, fill: 9, one_way: false, spread }, 4);
    }
}

/// A large block is written to and freed, and then many small ones for `bytes` bytes lie there at once.
/// Each must be 0 after what [`FnTable::new_block`] leaves to be cleared was cleared.
fn after_a_large_one(bytes: i64) -> Program {
    let mut t = FnTable { threaded: true, gives_back: 256, ..FnTable::default() };
    let main = t.reserve();
    let (alloc, free, fill) = (t.alloc(), t.free(), t.fill());
    let new = t.memo("test.new", |t, _| {
        let mut fb = Fb::new(&[Ty::I64]);
        let n = fb.p(0);
        let size = block_size(&mut fb, n.clone());
        let body = t.new_block(&mut fb, call(alloc, vec![size]), |_, fb, p, from| {
            let words = div(n.clone(), 8);
            let zeros = call(fill, vec![p.clone(), words.clone(), int(0), from]);
            let is_zero = |at: Expr| check(eq(load(at), int(0)), NOT_ZERO);
            let last = add(p.clone(), sub(n, int(8)));
            let mark = prim(PrimOp::Fill64, vec![p.clone(), words, int(-1)]);
            fb.seqs(vec![zeros, is_zero(p.clone()), is_zero(last), mark], p)
        });
        fb.finish("test.new", Ty::I64, body)
    });
    let hold = t.memo("test.hold", |_, me| {
        let mut fb = Fb::new(&[Ty::I64]);
        let k = fb.p(0);
        let one =
            fb.let_(Ty::I64, call(new, vec![int(bytes)]), |fb, p| fb.seq(call(me, vec![sub(k.clone(), int(1))]), call(free, vec![p])));
        fb.finish("test.hold", Ty::Unit, if_(lt(int(0), k), one, Expr::Unit, Ty::Unit))
    });
    let mut fb = Fb::new(&[]);
    let large = fb.let_(Ty::I64, call(new, vec![int(4 * REGION)]), |_, p| call(free, vec![p]));
    let body = fb.seqs(vec![large, call(hold, vec![int(3 * REGION / bytes)])], int(0));
    let body = fb.finish("main", Ty::I64, body);
    t.define(main, body);
    let funcs = t.funcs.into_iter().map(|f| f.expect("defined")).collect();
    let p = Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data: vec![] };
    vow_backend::validate(&p).expect("a valid program");
    p
}

/// What is left of a region, too little for a block, goes with the last one, which may be large then by
/// its header. It is a small one for all that: its memory was used, whatever the last large one found.
#[test]
fn small_blocks_are_cleared_whatever_their_header_says() {
    for bytes in (SMALL_LIMIT - 80..SMALL_LIMIT + 40).step_by(8).chain([24, 40, 200, 488]) {
        let p = after_a_large_one(bytes);
        let mut it = Interpreter::new(&p).expect("valid program");
        assert_eq!(it.run_main().expect("runs"), Exit::Return(0), "{bytes} bytes");
    }
}

/// A thread without an area frees a large block without making one: that would need memory, and there may be none left.
#[test]
fn a_large_block_is_freed_without_an_area() {
    let mut t = FnTable { threaded: true, gives_back: 256, ..FnTable::default() };
    let main = t.reserve();
    let (alloc, free) = (t.alloc(), t.free());
    let mut fb = Fb::new(&[]);
    let body = fb.let_(Ty::I64, call(alloc, vec![int(2 * SMALL_LIMIT)]), |fb, p| {
        let areas = check(eq(load(int(AREA_COUNT)), int(1)), 1);
        let steps = vec![areas.clone(), prim(PrimOp::SetOwn, vec![int(0)]), call(free, vec![p]), check(eq(own(), int(0)), 2), areas];
        fb.seqs(steps, int(0))
    });
    t.define(main, fb.finish("main", Ty::I64, body));
    let funcs = t.funcs.into_iter().map(|f| f.expect("defined")).collect();
    let p = Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data: vec![] };
    vow_backend::validate(&p).expect("a valid program");
    assert_eq!(Interpreter::new(&p).expect("valid program").run_main().expect("runs"), Exit::Return(0));
}

/// Every block in a list of kept ones is as large as any request that looks there, and a request is rounded up by
/// less than an eighth: for all sizes.
#[test]
fn the_classes_of_large_blocks() {
    // Those that threads keep, and the common ones behind them.
    let (limit, classes) = (COMMON_LIMIT, KEPT_CLASSES + COMMON_CLASSES);
    let mut t = FnTable { threaded: true, gives_back: 256, ..FnTable::default() };
    let main = t.reserve();
    let sizes = t.memo("test.sizes", |_, me| {
        let mut fb = Fb::new(&[Ty::I64]);
        let size = fb.p(0);
        let class = add(kept_class(sub(size.clone(), int(1))), int(1));
        let one = fb.let_(Ty::I64, class, |fb, k| {
            fb.let_(Ty::I64, kept_size(k.clone()), |fb, first| {
                let steps = vec![
                    check(le(size.clone(), first.clone()), 1),
                    check(le(mul(first.clone(), int(8)), mul(size.clone(), int(9))), 2),
                    check(le(int(1), k.clone()), 3),
                    // The heap may give 16 bytes more.
                    check(eq(kept_class(first.clone()), k.clone()), 4),
                    check(eq(kept_class(add(first.clone(), int(16))), k.clone()), 5),
                    check(eq(kept_class(sub(first, int(16))), sub(k.clone(), int(1))), 6),
                    check(le(k, int(classes)), 7),
                    check(
                        if_(le(int(0), kept_class(size.clone())), lt(kept_class(size.clone()), int(classes)), Expr::Bool(false), Ty::Bool),
                        8,
                    ),
                ];
                fb.seqs(steps, call(me, vec![add(size.clone(), int(16))]))
            })
        });
        fb.finish("test.sizes", Ty::Unit, if_(lt(size, int(limit)), one, Expr::Unit, Ty::Unit))
    });
    let mut fb = Fb::new(&[]);
    // `2^k` bytes of a vector are the first size of a class.
    let exact = (10..21).map(|k| check(eq(kept_size(kept_class(int(str_block(1 << k)))), int(str_block(1 << k))), 9));
    let body = fb.seqs(exact.chain([call(sizes, vec![int(SMALL_LIMIT)])]).collect(), int(0));
    t.define(main, fb.finish("main", Ty::I64, body));
    let funcs = t.funcs.into_iter().map(|f| f.expect("defined")).collect();
    let p = Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data: vec![] };
    vow_backend::validate(&p).expect("a valid program");
    assert_eq!(Interpreter::new(&p).expect("valid program").run_main().expect("runs"), Exit::Return(0));
}
