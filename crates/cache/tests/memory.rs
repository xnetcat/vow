//! Results kept in memory: whatever order the versions of a program come in, every
//! declaration gets the result that checking the program afresh gives.

mod common;

use vow_cache::{CachedEnv, Memory};
use vow_core::{Decl, Diag};
use vow_recheck::Rechecker;
use vow_syntax::{parse_file_partly, Globals, ParseOptions};

fn parse(src: &str) -> Vec<Decl> {
    let mut globals = Globals::with_builtins();
    parse_file_partly(&mut globals, 0, src, &ParseOptions::default(), &mut Vec::new(), &mut Vec::new()).0
}

fn fresh(second: bool) -> CachedEnv {
    let second = second.then(|| Box::new(Rechecker::new()) as Box<dyn vow_cache::SecondChecker>);
    CachedEnv::with_second_checker(None, second)
}

type Results = Vec<(String, Result<Decl, Vec<Diag>>)>;

fn run(mut env: CachedEnv, decls: &[Decl]) -> (Results, CachedEnv) {
    let out = decls.iter().map(|d| (d.name().to_string(), env.check_decl(d))).collect();
    (out, env)
}

/// What a declaration says and where. Its body is left out: a proof that was found without a law
/// is still one when the law is declared, and then a fresh check would use the law. So is the
/// measure, which `auto` adds to a lemma that it proves by induction.
fn statement(d: &Decl) -> String {
    let statement = |f: &vow_core::FnDecl| {
        let body = std::rc::Rc::new(vow_core::Term::Hole { span: vow_core::Span::NONE });
        format!("{:?}", vow_core::FnDecl { body, decreases: None, ..f.clone() })
    };
    match d {
        Decl::Fn(_) | Decl::Rec(_) => d.fns().map(statement).collect(),
        _ => format!("{d:?}"),
    }
}

/// Checks `src` with and without `memory` and compares everything that can be seen.
fn compare(memory: &Memory, second: bool, src: &str) -> usize {
    let decls = parse(src);
    let (want, plain) = run(fresh(second), &decls);
    let (got, mut kept) = run(fresh(second).with_memory(memory), &decls);
    for ((n, w), (_, g)) in want.iter().zip(&got) {
        match (w, g) {
            (Err(w), Err(g)) => assert_eq!(g, w, "{n} in\n{src}"),
            (Ok(w), Ok(g)) => assert!(statement(g) == statement(w), "{n} in\n{src}"),
            _ => panic!("{n}: {g:?} instead of {w:?} in\n{src}"),
        }
    }
    // What a later declaration sees, once it asks for it.
    for d in &decls {
        kept.settle_for(d);
        for x in vow_kernel::deps(d) {
            assert_eq!(kept.env().is_checked(&x), plain.env().is_checked(&x), "{x} in\n{src}");
            let ty = |e: &CachedEnv| e.env().global_type(&x).map(|t| vow_kernel::pretty(&t, &[]));
            assert_eq!(ty(&kept), ty(&plain), "{x} in\n{src}");
        }
    }
    kept.checked()
}

/// The versions of each declaration that the random programs are put together from.
const SLOTS: &[&[&str]] = &[
    &[
        "type Pair { pair(a: i64, b: i64) }",
        "type Pair { pair(first: i64, b: i64) }",
        "type Pair { pair(a: i64, b: i64), none }",
        "type Pair { pair(a: i64, b: 3) }",
        "",
    ],
    &[
        "fn size(n: i64) -> i64 { if n < 0 { 0 } else { n } }",
        "fn size(m: i64) -> i64 { if m < 0 { 0 } else { m } }",
        "fn size(n: i64) -> i64 { if n < 0 { 0 - n } else { n } }",
        "fn size(n: i64) -> i64 { true }",
        "fn size(n: i64) -> i64 { ? }",
        "fn size(n: Bool) -> i64 { true }",
        // Never unfolds, so what is known about it comes from laws.
        "fn size(n: i64) -> i64 decreases n { if 0 < n { size(n - 1) } else { 0 } }",
        "fn size(n: i64) -> i64 decreases n { if 0 < n { size(n - 1) } else { 1 } }",
        "fn size(n: size) -> i64 { 1 }",
        "",
    ],
    &[
        "",
        "fn size_nonneg(n: i64) -> Eq(Bool, 0 <= size(n), true) { if n < 0 with h { auto } else { auto } }",
        "fn size_nonneg(n: i64) -> Eq(Bool, 0 <= size(n), true) { auto }",
        "fn size_lo(n: i64) -> Eq(Bool, 0 <= size(n), true) { if n < 0 with h { auto } else { auto } }",
        "fn size_nonneg(n: i64) -> Eq(Bool, 0 - 1 <= size(n), true) { if n < 0 with h { auto } else { auto } }",
        // It checks whatever becomes of `size`.
        "axiom size_nonneg: (n: i64) -> Eq(Bool, 0 <= size(n), true);",
    ],
    &[
        "fn twice(n: i64) -> i64 { size(n) + size(n) }",
        "fn twice(n: i64) -> i64 { size(n) + size(true) }",
        "fn twice(n: i64) -> i64 { size(n) * 2 }",
    ],
    &[
        "fn twice_nonneg(n: i64) -> Eq(Bool, 0 <= twice(n), true) { auto }",
        "fn twice_nonneg(n: i64, ghost s: Eq(Bool, size(n) < 1000, true)) -> Eq(Bool, 0 <= twice(n), true) { auto }",
        "",
    ],
    &[
        "fn first(p: Pair) -> i64 { p.a }",
        "fn first(p: Pair) -> i64 { match p { pair(x, y) => twice(x) } }",
        "fn first(p: Pair) -> i64 { match p { pair(x, y) => twice(x), none => 0 } }",
        "fn first(p: Pair) -> Bool { p }",
    ],
    &[
        "fn use(p: Pair, ghost h: Eq(Bool, first(p) < 5, true)) -> Eq(Bool, first(p) < 6, true) { auto }",
        "fn use(p: Pair) -> Eq(Bool, 0 <= size(first(p)), true) { auto }",
        "fn use(p: Pair) -> Eq(i64, first(p), 7) { refl(i64, 7) }",
    ],
    // A group: one entry, but after an error each member with a good signature is declared.
    &[
        "rec { proc ping(n: i64) -> i64 { if n < 0 { 0 } else { pong(n - 1) } } proc pong(n: i64) -> i64 { ping(size(n)) } }",
        "rec { proc pong(n: i64) -> i64 { ping(size(n)) } proc ping(n: i64) -> i64 { if n < 0 { 0 } else { pong(n - 1) } } }",
        "rec { proc ping(n: i64) -> i64 { if n < 0 { 0 } else { pong(n - 1) } } proc pong(n: i64) -> i64 { ping(true) } }",
        "rec { proc ping(n: i64) -> i64 { if n < 0 { 0 } else { pong(n - 1) } } proc pong(n: size) -> i64 { ping(1) } }",
        "rec { proc ping(n: size) -> i64 { pong(n - 1) } proc pong(n: i64) -> i64 { 1 } }",
        "rec { proc ping(n: i64) -> Bool { ? } proc pong(m: i64) -> i64 { ? } }",
        "rec { proc ping(n: i64) -> i64 { ping(n) } }",
        "rec { fn ping(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { pong(n - 1) } } fn pong(n: i64) -> i64 decreases n { if n <= 0 { 1 } else { ping(n - 1) } } }",
        "rec { fn ping(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { pong(n) } } fn pong(n: i64) -> i64 decreases n { if n <= 0 { 1 } else { ping(n - 1) } } }",
        "",
    ],
    &[
        "fn known(n: i64) -> Eq(i64, pong(n), if n <= 0 { 1 } else { ping(n - 1) }) { pong.unfold(n) }",
        "fn known(n: i64) -> Eq(i64, ping(0), 0) { ping.unfold(0) }",
    ],
    &[
        "proc play(n: i64) -> i64 { let a = ping(n); pong(a) }",
        "proc play(n: i64) -> i64 { pong(n) }",
        "proc play(n: i64) -> i64 { ping(n) }",
    ],
    // The declarations that a `derive` stands for all have the position of its word.
    &[
        "type Suit { club(n: i64), heart } derive (free, clone)",
        "type Suit { club(n: i64), heart } derive (clone)",
        "type Suit { club(n: i64), heart(p: Pair) } derive (clone, free)",
        "type Suit { club(n: 3), heart } derive (free, clone)",
    ],
    &[
        "fn tidy(s: Suit) -> Unit { Suit.free(Suit.clone(s)) }",
        "fn tidy(s: Suit) -> Unit { Suit.free(Suit.heart) }",
        "fn tidy(s: Suit) -> Unit { Suit.clone(s) }",
    ],
    &[
        "proc main() -> i64 { let p = Pair.pair(1, 2); io.print_i64(first(p)); 0 }",
        "proc main() -> i64 { let p = Pair.pair(1, 2); let a = play(size(first(p))); ping(a) }",
        "proc main() -> i64 { let p = Pair.pair(1, 2); let h = use(p); size(first(p)) }",
        "proc main() -> i64 { let p = Pair.pair(1, 2); ghost let _: Eq(Bool, 0 <= twice(3), true) = auto; true }",
    ],
    // The bodies are the same: which laws there are decides.
    &["fn last(n: i64) -> Eq(Bool, 0 <= size(n) + 1, true) { auto }", "fn last(n: i64) -> Eq(Bool, 0 <= size(n), true) { size_nonneg(n) }"],
];

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

fn random_programs(second: bool, seed: u64, count: usize) {
    vow_kernel::with_big_stack(|| {
        let mut r = Random(seed);
        let memory = Memory::new(1 << 24);
        let mut chosen = vec![0usize; SLOTS.len()];
        let mut space = vec![0usize; SLOTS.len()];
        let (mut checked, mut all) = (0, 0);
        for _ in 0..count {
            let i = r.below(SLOTS.len());
            chosen[i] = r.below(SLOTS[i].len());
            space[r.below(SLOTS.len())] = r.below(4);
            let src: String = (0..SLOTS.len()).map(|i| format!("{}{}\n", "\n".repeat(space[i]), SLOTS[i][chosen[i]])).collect();
            checked += compare(&memory, second, &src);
            all += parse(&src).len();
        }
        assert!(checked * 2 < all, "{checked} of {all} declarations were checked again");
    });
}

#[test]
fn random_versions_with_both_checkers() {
    random_programs(true, 0x9E37_79B9_7F4A_7C15, 1500);
}

#[test]
fn random_versions_with_the_kernel_alone() {
    random_programs(false, 0xD1B5_4A32_D192_ED03, 1500);
}

#[test]
fn a_law_counts_only_in_the_files_where_auto_finds_it() {
    vow_kernel::with_big_stack(|| {
        const SIZE: &str = "axiom size: (n: i64) -> i64;\n";
        const LAW: &str = "axiom size_nonneg: (n: i64) -> Eq(Bool, 0 <= size(n), true);\n";
        const GOAL: &str = "fn goal(n: i64) -> Eq(Bool, 0 - 1 < size(n), true) { auto }\n";
        let memory = Memory::new(1 << 20);
        let with_law = format!("{LAW}{GOAL}");
        let together = format!("{SIZE}{LAW}");
        // The goal has the same text in all of them.
        for (files, accepted) in [
            ([SIZE, LAW, GOAL], false),
            ([SIZE, "", &with_law], true),
            ([SIZE, LAW, GOAL], false),
            (["", &together, GOAL], true),
            ([SIZE, LAW, GOAL], false),
        ] {
            let mut globals = Globals::with_builtins();
            let mut env = fresh(true).with_memory(&memory);
            let mut last = None;
            for (file, src) in files.iter().enumerate() {
                let (decls, _) =
                    parse_file_partly(&mut globals, file as u32, src, &ParseOptions::default(), &mut Vec::new(), &mut Vec::new());
                for d in &decls {
                    last = Some(env.check_decl(d));
                }
            }
            assert_eq!(last.is_some_and(|r| r.is_ok()), accepted, "{files:?}");
        }
    });
}

/// The functions that a text with values and `a[i]` find by a type are not named in the declaration.
#[test]
fn a_text_follows_the_functions_that_there_are() {
    vow_kernel::with_big_stack(|| {
        const SEAT: &str = "type Seat { seat(n: i64) }\n";
        const TEXT: &str =
            "fn text(x: Seat) -> Str { $\"{x}\" }\nfn first(ref a: Array(i64, 2)) -> i64 { a[0] }\nproc main() { print(1) }\n";
        let show = |body: &str| format!("{SEAT}fn Seat.show(x: Seat) -> {body}\n");
        let memory = Memory::new(1 << 24);
        let versions = [
            [show("Str { \"a\" }"), String::new()],
            [show("i64 { 1 }"), String::new()],
            [SEAT.to_string(), String::new()],
            [show("Str { \"b\" }"), String::new()],
            [SEAT.to_string(), "fn Seat.show(x: Seat) -> Str { \"a\" }\n".to_string()],
            [show("Str { x }"), String::new()],
        ];
        let mut accepted = Vec::new();
        for [near, far] in versions.iter().chain(&versions).chain(versions.iter().rev()) {
            let decls = common::parse_with_std(&[near, far, TEXT]);
            let (want, _) = run(fresh(true), &decls);
            let (got, _) = run(fresh(true).with_memory(&memory), &decls);
            for ((n, w), (_, g)) in want.iter().zip(&got) {
                assert!(format!("{w:?}") == format!("{g:?}"), "{n}: {g:?} instead of {w:?} with\n{near}{far}");
            }
            accepted.push(got.iter().find(|r| r.0 == "text").is_some_and(|r| r.1.is_ok()));
        }
        assert_eq!(accepted[..6], [true, false, false, true, false, true]);
    });
}

/// Nor are the functions that a `?` frees values with, and the law `size_grown` for `size(grown(n))`.
#[test]
fn what_is_found_by_its_name_can_come_later() {
    vow_kernel::with_big_stack(|| {
        const TYPES: &str = "type R : Own { ok(s: Str), error(code: i64) }
type Plain : Own { plain(s: Str) }
proc r(n: i64) -> R { if 0 < n { R.ok(\"x\") } else { R.error(n) } }
axiom size: (n: i64) -> i64;
axiom grown: (n: i64) -> i64;
";
        const USES: &str = "proc parts(v: R) -> R { let s = r(1)?; R.free(v); R.ok(s) }
proc held(v: Plain) -> R { let s = r(1)?; match v { plain(p) => Str.drop(p) }; R.ok(s) }
proc both(v: R) -> R { let s = r(1)?; match v { ok(p) => Str.drop(p), error(c) => {} }; R.ok(s) }
fn goal(n: i64) -> Eq(Bool, 0 - 1 < size(grown(n)), true) { auto }
";
        let free_r = |code: &str| {
            format!("proc R.free(v: R) -> Unit {{ io.print_i64({code}); match v {{ ok(s) => Str.drop(s), error(c) => {{}} }} }}\n")
        };
        let free_plain = "fn Plain.free(v: Plain) -> Unit { match v { plain(s) => Str.drop(s) } }\n".to_string();
        let law = "axiom size_grown: (n: i64) -> Eq(Bool, 0 <= size(grown(n)), true);\n".to_string();
        let versions = [String::new(), free_plain.clone(), free_r("1"), law.clone(), free_r("true"), free_r("2") + &free_plain + &law];
        let memory = Memory::new(1 << 24);
        let mut accepted = Vec::new();
        for more in versions.iter().chain(&versions).chain(versions.iter().rev()) {
            let decls = common::parse_with_std(&[&format!(
                "{TYPES}{more}{}",
                if more.contains("R.free") { USES } else { USES.split_once('\n').expect("lines").1 }
            )]);
            let (want, _) = run(fresh(true), &decls);
            let (got, _) = run(fresh(true).with_memory(&memory), &decls);
            for ((n, w), (_, g)) in want.iter().zip(&got) {
                assert!(format!("{w:?}") == format!("{g:?}"), "{n}: {g:?} instead of {w:?} with\n{more}");
            }
            accepted.push(["held", "both", "goal"].map(|n| got.iter().find(|r| r.0 == n).is_some_and(|r| r.1.is_ok())));
        }
        let expected = [
            [false, true, false],
            [true, true, false],
            [false, true, false],
            [false, true, true],
            [false, true, false],
            [true, true, true],
        ];
        assert_eq!(accepted[..6], expected);
    });
}

/// Nor are the functions that `a[i]` and `for x in a` find by the type of `a`: one that is there again is found again.
#[test]
fn what_gives_the_elements_can_come_later() {
    vow_kernel::with_big_stack(|| {
        const RING: &str = "type Ring { of(n: i64) }\n";
        const USES: &str = "fn second(r: Ring) -> i64 { r[1] }\nproc sum(r: Ring) -> i64 { for x in r with s: i64 = 0 { s + x } }\n";
        let at = |value: &str| format!("fn Ring.at(r: Ring, i: i64) -> i64 {{ {value} }}\n");
        let len = "fn Ring.len(r: Ring) -> i64 { 3 }\n";
        let versions = [String::new(), at("i"), at("true"), at("i") + len, at("missing") + len, at("i * 2") + len];
        let memory = Memory::new(1 << 24);
        let mut accepted = Vec::new();
        for more in versions.iter().chain(&versions).chain(versions.iter().rev()) {
            compare(&memory, true, &format!("{RING}{more}{USES}"));
            let (got, _) = run(fresh(true).with_memory(&memory), &parse(&format!("{RING}{more}{USES}")));
            accepted.push(["second", "sum"].map(|n| got.iter().any(|r| r.0 == n && r.1.is_ok())));
        }
        let once = [[false, false], [true, false], [true, false], [true, true], [false, false], [true, true]];
        let back = once.iter().rev();
        assert_eq!(accepted, once.iter().chain(&once).chain(back).copied().collect::<Vec<_>>());
    });
}

/// Nor is `P.ext`, which says when two values of `P` are equal.
#[test]
fn what_makes_values_equal_can_come_later() {
    vow_kernel::with_big_stack(|| {
        const P: &str = "type P { p(a: i64, b: i64) }\naxiom sum: (x: P) -> i64;\n";
        const GOAL: &str = "fn goal(x: P, y: P, ghost h: Eq(i64, sum(x), sum(y))) -> Eq(P, x, y) { auto }\n";
        let ext = |sum: &str| format!("axiom P.ext: (x: P, y: P, ghost h: Eq(i64, sum(x), {sum})) -> Eq(P, x, y);\n");
        let memory = Memory::new(1 << 24);
        let mut accepted = Vec::new();
        for more in [String::new(), ext("sum(y)"), String::new(), ext("sum(y) + 1"), ext("sum(y)")] {
            let decls = common::parse_with_std(&[&format!("{P}{more}{GOAL}")]);
            let (want, _) = run(fresh(true), &decls);
            let (got, _) = run(fresh(true).with_memory(&memory), &decls);
            assert_eq!(format!("{want:?}"), format!("{got:?}"), "with {more}");
            accepted.push(got.iter().any(|r| r.0 == "goal" && r.1.is_ok()));
        }
        assert_eq!(accepted, [false, true, false, false, true]);
    });
}

#[test]
fn a_full_memory_forgets_and_goes_on() {
    vow_kernel::with_big_stack(|| {
        let memory = Memory::new(4_000);
        for n in 0..300 {
            let src = format!("fn f() -> i64 {{ {n} }}\nfn g() -> Eq(i64, f(), {n}) {{ refl(i64, {n}) }}\nfn h() -> Bool {{ f() }}\n");
            compare(&memory, true, &src);
            assert!(memory.size() <= 4_000, "{}", memory.size());
        }
    });
}

#[test]
fn a_copy_goes_its_own_way() {
    vow_kernel::with_big_stack(|| {
        let memory = Memory::new(1 << 20);
        let decls = parse("fn a() -> i64 { 1 }\nfn b() -> Bool { a() }\nfn c() -> i64 { a() }\n");
        let mut one = fresh(true).with_memory(&memory);
        assert!(one.check_decl(&decls[0]).is_ok());
        let mut two = one.copy().expect("both checkers can be copied");
        assert!(one.check_decl(&decls[1]).is_err());
        assert!(two.env().decl("b").is_none() && !two.env().has_errors());
        assert!(two.check_decl(&decls[2]).is_ok() && one.env().decl("c").is_none());
        assert!(one.check_decl(&decls[2]).is_ok());
    });
}
