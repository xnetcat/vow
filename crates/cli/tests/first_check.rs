//! What a check takes when nothing is remembered of an earlier one, by both checkers: the blocks of memory that it asks for, which are
//! about one for every node that is made, how much of it is held at once, the questions to the arithmetic solver, and the certificates that the second checker reads. None of
//! them depends on the machine.
//!
//! A check of `std/vec.vow` once became five times as slow in a few months, and one of an `auto` that fails thirty times, and nobody saw it. When a
//! number here is too large, look first for work that is done twice. If the library or the checkers have more to do, raise it.

mod common;
use common::root;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use vow_cli::{check_loaded, load, new_checker, FIRST_USER_FILE};

struct Counting;

thread_local! {
    static BLOCKS: Cell<u64> = const { Cell::new(0) };
    /// The bytes that are held, and the most that were.
    static HELD: Cell<(i64, i64)> = const { Cell::new((0, 0)) };
}

/// Another `more` bytes are held, or fewer.
fn held(more: i64) {
    HELD.with(|h| {
        let (now, most) = h.get();
        h.set((now + more, most.max(now + more)));
    });
}

// SAFETY: all of it is done by `System`.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        BLOCKS.with(|b| b.set(b.get() + 1));
        held(layout.size() as i64);
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        held(-(layout.size() as i64));
        unsafe { System.dealloc(block, layout) }
    }
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        BLOCKS.with(|b| b.set(b.get() + 1));
        held(size as i64 - layout.size() as i64);
        unsafe { System.realloc(block, layout, size) }
    }
}

#[global_allocator]
static MEMORY: Counting = Counting;

#[derive(Debug, Clone, Copy)]
struct Work {
    blocks: u64,
    /// The most bytes that were held at once.
    most: i64,
    /// The questions that the solver worked out.
    solved: u64,
    asked: u64,
    /// The certificates that were written, or kept from an earlier question, and read.
    certificates: u64,
    errors: usize,
}

/// The work of a first check of the program `text`.
fn check(text: &str) -> Work {
    let (root, text) = (root().join("first_check.vow"), text.to_string());
    vow_kernel::with_big_stack(move || {
        BLOCKS.with(|b| b.set(0));
        HELD.with(|h| h.set((0, 0)));
        // What this thread knows of another check is forgotten with it: each has a thread of its own.
        vow_arith::questions();
        vow_arith::certificates();
        let loaded = load::load(&root.to_string_lossy(), Some(text), FIRST_USER_FILE).unwrap_or_else(|_| panic!("the program is not read"));
        let checked = check_loaded(new_checker(true, true), &loaded);
        let (asked, solved) = vow_arith::questions();
        Work {
            blocks: BLOCKS.with(Cell::get),
            most: HELD.with(Cell::get).1,
            solved,
            asked,
            certificates: vow_arith::certificates(),
            errors: checked.diags.len(),
        }
    })
}

/// `check` on a thread that has done nothing yet.
fn alone(text: String) -> Work {
    std::thread::spawn(move || check(&text)).join().expect("no panic")
}

#[test]
fn a_module_is_checked_with_little_work() {
    let mut too_much = Vec::new();
    for (module, blocks, solved, certificates) in [
        ("vec", 1_850_000, 660, 360),
        ("map", 2_400_000, 870, 450),
        ("chan", 550_000, 215, 140),
        ("site", 32_000_000, 11_000, 6_000),
        ("ui", 4_650_000, 1_930, 920),
        ("xml", 4_150_000, 1_820, 910),
        // Proofs with many facts, whose certificates are long.
        ("laws/table", 54_500_000, 7_300, 3_400),
    ] {
        let w = alone(format!("import \"std/{module}.vow\";\n"));
        assert_eq!(w.errors, 0);
        // The second checker asks what the kernel asked before.
        if w.blocks > blocks || w.solved > solved || w.certificates > certificates || w.asked < 2 * w.solved {
            too_much
                .push(format!("std/{module}.vow: {w:?}, and {blocks} blocks, {solved} solved and {certificates} certificates are allowed"));
        }
    }
    assert!(too_much.is_empty(), "{too_much:#?}");
}

/// The measure of a loop follows from the test of a sum, or from a law about the name of a `let`. Both were found only after all that is
/// known at the `continue` had been worked out: this length took 740,000 blocks, and the counter was refused, because there is a limit.
#[test]
fn a_measure_costs_little() {
    const BEFORE: &str = "import \"std/vec.vow\";
        fn step(i: i64) -> i64 { if i < 3 { i + 1 } else if i < 9 { i + 2 } else { i - 1 } }\n";
    const TESTS: i64 = 5;
    let program = |head: &str, last: &str, next: &str| {
        let ifs: String = (0..TESTS).map(|k| format!("let a{} = step(a{k}); if a{0} == {k} {{ break(v) }} else {{\n", k + 1)).collect();
        format!(
            "{BEFORE}proc go(v: vec.Vec(i64)) -> vec.Vec(i64) ends {{ loop (v: vec.Vec(i64) = v, i: i64 = 0{head} {{\nlet a0 = i;\n{ifs}{last} \
             continue({next}){} }} }}\n",
            "}".repeat(TESTS as usize)
        )
    };
    let before = alone(BEFORE.to_string()).blocks;
    let mut too_much = Vec::new();
    for (name, text, blocks) in [
        (
            "a counter",
            program(", rounds: i64 = 0) -> vec.Vec(i64) ends by - 1 - rounds", "let round = rounds + 1;", "v, a3, round"),
            10_000,
        ),
        (
            "a length",
            program(") -> vec.Vec(i64) ends by - vec.len(v)", "let more = vec.len(v) + 1; let v = vec.push(v, i);", "v, a3"),
            30_000,
        ),
    ] {
        let w = alone(text);
        assert_eq!(w.errors, 0, "{name}");
        if w.blocks - before > blocks {
            too_much.push(format!("{name}: {} blocks, and {blocks} are allowed", w.blocks - before));
        }
    }
    assert!(too_much.is_empty(), "{too_much:#?}");
}

#[test]
fn an_auto_that_fails_costs_little() {
    const SUM: &str = "fn s(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { s(n - 1) + n } }\n";
    const LIST: &str = "type L { nil, cons(h: i64, t: L) }
        fn app(a: L, b: L) -> L { match a { nil => b, cons(h, t) => L.cons(h, app(t, b)) } }
        fn rev(a: L) -> L { match a { nil => L.nil, cons(h, t) => app(rev(t), L.cons(h, L.nil)) } }\n";
    const VEC: &str = "import \"std/vec.vow\";\n";
    let mut too_much = Vec::new();
    // A goal that is false for a small number, one that needs a lemma, one about numbers alone, and one about a function of the library.
    for (before, params, goal, blocks) in [
        (SUM, "n: i64", "s(n) < #", 5_000),
        (LIST, "a: L", "Eq(L, rev(rev(a)), a)", 110_000),
        ("", "a: i64, b: i64, ghost h: a <= b", "a < b + # - 40", 9_000),
        (VEC, "v: vec.Vec(i64), x: i64", "vec.len(vec.push(v, x)) < #", 350_000),
    ] {
        const FAILING: u64 = 30;
        let lemma = |i: u64| format!("fn bad{i}({params}) -> {} {{ auto }}\n", goal.replace('#', &i.to_string()));
        let without = alone(before.to_string());
        let with = alone(before.to_string() + &(0..FAILING).map(lemma).collect::<String>());
        let each = (with.blocks - without.blocks) / FAILING;
        assert_eq!((without.errors, with.errors as u64), (0, FAILING));
        if each > blocks {
            too_much.push(format!("{goal}: {each} blocks for each, and {blocks} are allowed"));
        }
    }
    assert!(too_much.is_empty(), "{too_much:#?}");
}

/// Facts whose normal forms have thousands of nodes each, and goals that need them. To keep all that is written of the facts for one goal
/// took half as long again as to write them anew for the next question: it was more than the caches of a processor hold.
#[test]
fn large_facts_are_not_all_held() {
    let mut text = "fn d0(b: Bool, n: i64) -> i64 { match b { true => n + 1, false => n } }\n".to_string();
    for i in 1..8 {
        text += &format!("fn d{i}(b: Bool, n: i64) -> i64 {{ d{0}(b, n) + d{0}(b, n * 3) }}\n", i - 1);
    }
    let facts: String = (0..20).map(|i| format!(", h{i}: d7(b, n + {i}) < {}", 1_000 + i)).collect();
    let goals: String = (0..20).map(|i| format!("ghost let p{i}: d7(b, n + {i}) < {} = auto;\n", 1_001 + i)).collect();
    let few = alone(text.clone());
    let w = alone(format!("{text}fn f(b: Bool, n: i64{facts}) -> i64 {{\n{goals}0 }}\n"));
    assert_eq!((few.errors, w.errors), (0, 0));
    let more = (w.most - few.most) >> 10;
    assert!(more <= 15_000, "{more} KiB are held for large facts");
}

/// Whoever looks for what a text may leave out reads it many times with all names that are known there. Each of them was copied each time.
#[test]
fn to_shorten_a_program_costs_little() {
    let blocks = |calls: usize| {
        let call = |i: usize| format!("fn f{i}(ref v: vec.Vec(i64)) -> i64 {{ vec.len(i64, v) }}\n");
        let text = "import \"std/vec.vow\";\n".to_string() + &(0..calls).map(call).collect::<String>();
        std::thread::spawn(move || {
            vow_kernel::with_big_stack(move || {
                let path = root().join("first_check.vow");
                BLOCKS.with(|b| b.set(0));
                let short =
                    vow_cli::fmt::light::lighten(&path.to_string_lossy(), &text, &|_| None).unwrap_or_else(|_| panic!("it is not read"));
                assert_eq!(short.matches("vec.len(v)").count(), calls);
                BLOCKS.with(Cell::get)
            })
        })
        .join()
        .expect("no panic")
    };
    // The first one may fill the cache that `vow fmt` has.
    blocks(1);
    let each = (blocks(40) - blocks(20)) / 20;
    assert!(each <= 2_100, "{each} blocks for each call that gets shorter");
}
