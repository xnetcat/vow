//! What a rest does between two looks at whether something has come, counted in blocks and pages: nothing here depends on a clock.

use super::*;
use vow_backend::{Exit, Interpreter};
use vow_ir::{Import, ImportId, Program};

/// The size of the pages here.
const PAGE: usize = 256;
/// Where the program keeps the blocks that it takes, and how many bytes that takes.
const SLOTS: i64 = 6000;

/// Takes a block of each of these sizes, frees every one whose number is not in `kept`, and rests. The host sees the memory after each portion
/// (`after(result of the portion)`), and before the first one.
fn program(threaded: bool, sizes: &[i64], kept: &[usize]) -> Program {
    let mut t = FnTable { threaded, gives_back: PAGE as i64, ..FnTable::default() };
    let main = t.reserve();
    let (alloc, free) = (t.alloc(), t.free());
    let host = |r: Expr| Expr::CallImport { import: ImportId(0), args: vec![r] };
    let portions = t.memo("test.portions", |t, me| {
        let portion = t.portion();
        let mut fb = Fb::new(&[Ty::I64]);
        let own = fb.p(0);
        let next = call(portion, vec![own.clone()]);
        let body = fb.let_(Ty::I64, next, |fb, r| {
            let more = if_(eq(r.clone(), int(MORE)), call(me, vec![own]), Expr::Unit, Ty::Unit);
            fb.seq(host(r), more)
        });
        fb.finish("test.portions", Ty::Unit, body)
    });
    let mut fb = Fb::new(&[]);
    let body = fb.let_(Ty::I64, call(alloc, vec![int(8 * SLOTS + 16)]), |fb, table| {
        let slot = |k: usize| add(table.clone(), int(8 * k as i64));
        let mut steps: Vec<Expr> = Vec::new();
        for (k, size) in sizes.iter().enumerate() {
            steps.push(store(slot(k), call(alloc, vec![int((size + 15) & -16)])));
        }
        for k in (0..sizes.len()).filter(|k| !kept.contains(k)) {
            steps.push(call(free, vec![load(slot(k))]));
        }
        let rest = t.begin_rest(fb, |t, fb, own| {
            let first = if t.threaded { call(t.tidy_own(), vec![own.clone()]) } else { int(MORE) };
            let first = fb.seq(host(int(MORE)), first);
            let first = fb.let_(Ty::I64, first, |_, r| host(r));
            fb.seq(first, call(portions, vec![own]))
        });
        steps.push(rest);
        fb.seqs(steps, int(0))
    });
    t.define(main, fb.finish("main", Ty::I64, body));
    let imports = vec![Import { module: "t".into(), name: "after".into(), params: vec![Ty::I64], ret: Ty::Unit, c: None }];
    let funcs = t.funcs.into_iter().map(|f| f.expect("defined")).collect();
    let p = Program { types: vec![], funcs, main, imports, exports: vec![], data: vec![] };
    vow_backend::validate(&p).expect("a valid program");
    p
}

fn word(mem: &[u8], at: i64) -> i64 {
    i64::from_le_bytes(mem[at as usize..at as usize + 8].try_into().unwrap())
}

/// The pages that each portion gave back, and by how much it made the heap's free bytes more. No page goes back twice, and it is done at the end.
fn portions(threaded: bool, sizes: &[i64], kept: &[usize]) -> Vec<(usize, i64)> {
    let p = program(threaded, sizes, kept);
    let (mut found, mut results) = (Vec::new(), Vec::new());
    let (mut given, mut free) = (std::collections::HashSet::new(), None);
    let mut it = Interpreter::new(&p).expect("a valid program");
    it.set_host(|call| {
        let mut pages = 0;
        for (n, page) in call.memory.chunks_mut(PAGE).enumerate() {
            // The interpreter fills with that what is given back. Another value takes its place, so that a second time is seen.
            if page.iter().all(|b| *b == 0xDB) {
                assert!(given.insert(n), "page {n} goes back twice");
                page.fill(0xAA);
                pages += 1;
            }
        }
        let now = word(call.memory, FREE_BYTES);
        // What went back before the rest does not count.
        match free.replace(now) {
            Some(before) => found.push((pages, now - before)),
            None => given.clear(),
        }
        results.push(call.args[0]);
        Ok(0)
    });
    assert_eq!(it.run_main().expect("runs"), Exit::Return(0));
    drop(it);
    assert_eq!(results.pop(), Some(DONE));
    assert!(results.iter().all(|r| *r == MORE), "{results:?}");
    found
}

/// However much is free, a portion is small, and the next one goes on where it stopped.
#[test]
fn a_portion_is_small_whatever_there_is() {
    let small: Vec<i64> = (0..5000).map(|k| 32 + 16 * (k % 5)).collect();
    // One in the middle of the heap, and one that is cut off at the heap top.
    let one = [100, 900_000, 100, 900_000];
    let many: Vec<i64> = (0..400).map(|k| 1500 + 700 * (k % 9)).collect();
    let every_third: Vec<usize> = (0..400).step_by(3).collect();
    let most = PART as usize / PAGE;
    for threaded in [false, true] {
        for (name, sizes, kept, least) in
            [("small", &small[..], &[4999][..], 100), ("one", &one, &[0, 2], 6000), ("many", &many, &every_third, 1000)]
        {
            let found = portions(threaded, sizes, kept);
            let pages: usize = found.iter().map(|f| f.0).sum();
            assert!(pages >= least, "{name}, {threaded}: {pages} pages");
            // Of what is above the heap top the last page may be one more.
            assert!(found.iter().all(|f| f.0 <= most + 1), "{name}, {threaded}: {found:?}");
            let gives = found.iter().filter(|f| f.0 > 0).count();
            assert!(gives <= pages / (most / 2) + 3, "{name}, {threaded}: {gives} portions for {pages} pages");
            // Of what is put together: so many small blocks, or a batch of them, or a part of the large ones and the block that is more than that. The first
            // portion is what a thread has for itself.
            let largest = sizes.iter().max().unwrap() + 32;
            let put = (PORTION * 112).max(super::shared::BATCH).max(PART + largest);
            assert!(found.iter().skip(1).all(|f| f.1 <= put), "{name}, {threaded}: {found:?}");
        }
    }
}

/// Two peaks of small blocks with a rest after each. The second rest is stopped after `stop` portions, and then comes a third. The host gets the result of each
/// portion, and `ASKED` and what `rt.worth` says after the second rest and after the third.
fn stopped(threaded: bool, blocks: usize, stop: i64) -> Program {
    let mut t = FnTable { threaded, gives_back: PAGE as i64, ..FnTable::default() };
    let main = t.reserve();
    let (alloc, free, worth) = (t.alloc(), t.free(), t.worth());
    let host = |r: Expr| Expr::CallImport { import: ImportId(0), args: vec![r] };
    let portions = t.memo("test.portions", |t, me| {
        let portion = t.portion();
        let mut fb = Fb::new(&[Ty::I64; 2]);
        let (own, n) = (fb.p(0), fb.p(1));
        let next = call(portion, vec![own.clone()]);
        let body = fb.let_(Ty::I64, next, |fb, r| {
            let more = if_(eq(r.clone(), int(MORE)), call(me, vec![own, sub(n.clone(), int(1))]), Expr::Unit, Ty::Unit);
            fb.seq(host(r), more)
        });
        fb.finish("test.portions", Ty::Unit, ne0(n, body, Expr::Unit, Ty::Unit))
    });
    let mut fb = Fb::new(&[]);
    let body = fb.let_(Ty::I64, call(alloc, vec![int(8 * SLOTS + 16)]), |fb, table| {
        let slot = |k: usize| add(table.clone(), int(8 * k as i64));
        let mut steps: Vec<Expr> = Vec::new();
        for (peak, most) in [(true, -1), (true, stop), (false, -1)] {
            if peak {
                steps.extend((0..blocks).map(|k| store(slot(k), call(alloc, vec![int(32 + 16 * (k as i64 % 5))]))));
                steps.extend((0..blocks).map(|k| call(free, vec![load(slot(k))])));
            }
            steps.push(t.begin_rest(fb, |t, fb, own| {
                let first = if t.threaded { call(t.tidy_own(), vec![own.clone()]) } else { int(MORE) };
                let first = fb.let_(Ty::I64, first, |_, _| Expr::Unit);
                fb.seq(first, call(portions, vec![own, int(most)]))
            }));
            steps.push(host(add(int(ASKED), call(worth, vec![]))));
        }
        fb.seqs(steps, int(0))
    });
    t.define(main, fb.finish("main", Ty::I64, body));
    let imports = vec![Import { module: "t".into(), name: "after".into(), params: vec![Ty::I64], ret: Ty::Unit, c: None }];
    let funcs = t.funcs.into_iter().map(|f| f.expect("defined")).collect();
    let p = Program { types: vec![], funcs, main, imports, exports: vec![], data: vec![] };
    vow_backend::validate(&p).expect("a valid program");
    p
}

/// So much more than the results of a portion.
const ASKED: i64 = 100;

/// Wherever a rest is stopped, what it leaves is worth another one, also if an earlier rest had given all of it back. After one that was not stopped nothing is,
/// so none begins again for nothing.
#[test]
fn what_a_stopped_rest_leaves_goes_back_later() {
    for threaded in [false, true] {
        let (mut left_some, mut stop) = (0, 1);
        loop {
            let p = stopped(threaded, 700, stop);
            let (mut were, mut news, mut asked, mut last) = (Vec::new(), 0, Vec::new(), MORE);
            let mut it = Interpreter::new(&p).expect("a valid program");
            it.set_host(|call| {
                let now: Vec<bool> = call.memory.chunks(PAGE).map(|page| page.iter().all(|b| *b == 0xDB)).collect();
                // Pages that had something in them until this portion.
                news += now.iter().enumerate().filter(|(n, gone)| **gone && !were.get(*n).copied().unwrap_or(false)).count() as i64;
                were = now;
                if call.args[0] >= ASKED {
                    asked.push((call.args[0] - ASKED, news, last));
                    news = 0;
                } else {
                    last = call.args[0];
                }
                Ok(0)
            });
            assert_eq!(it.run_main().expect("runs"), Exit::Return(0));
            drop(it);
            let [(0, first, DONE), (worth, _, ended), (0, left, DONE)] = asked[..] else { panic!("{threaded}, {stop}: {asked:?}") };
            assert!(first * PAGE as i64 > 8 * WORTH, "{first} pages");
            if ended == DONE {
                assert_eq!((worth, left), (0, 0), "{threaded}, {stop}");
                break;
            }
            if left * PAGE as i64 >= WORTH {
                assert_eq!(worth, 1, "{threaded}: {left} pages stay after {stop} portions");
                left_some += 1;
            }
            stop += 1;
        }
        assert!(left_some > 10, "{threaded}: {left_some}");
    }
}

/// A rest that was stopped by another thread leaves a part, as one for which the time was over does. One that could not begin changes nothing.
#[test]
fn a_part_is_left_whoever_stopped_the_rest() {
    let left = |ended: i64, then_busy: bool| {
        let mut t = FnTable { threaded: true, gives_back: PAGE as i64, ..FnTable::default() };
        let main = t.reserve();
        let (alloc, tidying) = (t.alloc(), t.tidying(For::Time));
        let mut fb = Fb::new(&[]);
        let took = t.rested(int(ended), int(0), int(1));
        let busy = if then_busy {
            t.begin_rest(&mut fb, |_, fb, own| {
                let used = store(add(own.clone(), int(USED)), int(-1));
                let stops = call(tidying, vec![int(0), int(0), own, int(i64::MAX)]);
                fb.seq(used, stops)
            })
        } else {
            int(BUSY)
        };
        let bit = prim(PrimOp::And, vec![t.load_word(int(AGAIN)), int(1)]);
        let body = fb.let_(Ty::I64, busy, |_, r| if_(eq(r, int(BUSY)), bit, int(-1), Ty::I64));
        let body = fb.seq(took, body);
        let body = fb.let_(Ty::I64, call(alloc, vec![int(32)]), |_, _| body);
        t.define(main, fb.finish("main", Ty::I64, body));
        let funcs = t.funcs.into_iter().map(|f| f.expect("defined")).collect();
        let p = Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data: vec![] };
        vow_backend::validate(&p).expect("a valid program");
        Interpreter::new(&p).expect("a valid program").run_main().expect("runs")
    };
    for then_busy in [false, true] {
        for (ended, bit) in [(DONE, 0), (BUSY, 1), (LEFT, 1)] {
            assert_eq!(left(ended, then_busy), Exit::Return(bit), "{ended}, {then_busy}");
        }
    }
}
