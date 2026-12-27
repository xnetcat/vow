//! `auto` finds lemmas by their names and tries them within fixed limits, so a lemma that is new can make it miss a proof or find
//! one. Whatever was checked before, a program is accepted exactly when a check without a cache accepts it.

mod common;

use common::TempDir;
use vow_cache::{Cache, CachedEnv, Memory};
use vow_core::Decl;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// How many calls of `f` the goal has. Each of three lemmas about `f` is used for all of them, which are more than the 64 uses that
/// a search has, before `f_same` is.
const CALLS: usize = 20;

const TYPES: &str = "type Nat { zero, succ(n: Nat) }\n";

fn copy(name: &str) -> String {
    format!("fn {name}(a: Nat) -> Nat {{ match a {{ zero => Nat.zero, succ(k) => Nat.succ({name}(k)) }} }}\n")
}

fn lemma(name: &str, to: &str) -> String {
    format!("fn {name}(a: Nat) -> Eq(Nat, f(a), {to}) {{ auto }}\n")
}

fn goal() -> String {
    let list = |one: &str| (0..CALLS).map(|i| one.replace('#', &i.to_string())).collect::<Vec<_>>().join(", ");
    let (params, calls, plain) = (list("x#: Nat"), list("f(x#)"), list("x#"));
    format!("type Many {{ many({params}) }}\nfn goal({params}) -> Eq(Many, Many.many({calls}), Many.many({plain})) {{ auto }}\n")
}

/// The goal behind `lemmas`.
fn program(lemmas: &str) -> String {
    let copies: String = ["f", "g", "h", "e"].map(copy).concat();
    format!("{TYPES}{copies}{lemmas}{}", goal())
}

fn parse(src: &str) -> Vec<Decl> {
    parse_file(&mut Globals::with_builtins(), 0, src, &ParseOptions::default()).expect("parses")
}

/// The names that are refused, each with what is said, and how many declarations were checked.
fn run(mut env: CachedEnv, src: &str) -> (Vec<String>, usize) {
    let refused = parse(src).iter().filter_map(|d| env.check_decl(d).err().map(|ds| format!("{}: {ds:?}", d.name()))).collect();
    (refused, env.checked())
}

fn versions() -> Vec<(&'static str, String, bool)> {
    let same = lemma("f_same", "a");
    let three = [("f_a", "g(a)"), ("f_b", "h(a)"), ("f_c", "e(a)")].map(|(n, to)| lemma(n, to)).concat();
    let copies = ["f_a", "f_b", "f_c"].map(|n| lemma(n, "g(a)")).concat();
    vec![
        ("one lemma", program(&same), true),
        ("three more in front of it", program(&format!("{three}{same}")), false),
        ("three more behind it", program(&format!("{same}{three}")), false),
        ("two more", program(&format!("{}{same}", three.replace("f_c", "c_f"))), true),
        ("three that say the same", program(&format!("{copies}{same}")), true),
        ("no lemma", program(""), false),
        ("only the three", program(&three), false),
        // The search finds it by the name of `f` only.
        ("the lemma with a name about something else", program(&lemma("same_f", "a")), false),
        ("a lemma behind the goal", format!("{}{same}", program("")), false),
        // They are no lemmas, so they use up nothing.
        ("three functions", program(&format!("{}{same}", ["f_a", "f_b", "f_c"].map(copy).concat())), true),
    ]
}

/// Checks the versions one after the other with `env`, so that each of the first five follows each other one and the rest come once.
fn follow_each_other(env: impl Fn() -> CachedEnv) {
    let versions = versions();
    let fresh: Vec<_> = versions.iter().map(|(_, src, _)| run(CachedEnv::with_recheck(None), src).0).collect();
    let mut order: Vec<usize> = (0..5).flat_map(|i| (i + 1..5).flat_map(move |j| [i, j, i])).collect();
    order.extend((5..versions.len()).flat_map(|i| [i, 0]));
    let mut before = "nothing";
    for i in order {
        let (what, src, good) = &versions[i];
        let refused = run(env(), src).0;
        assert_eq!(refused, fresh[i], "{what} after {before}");
        assert_eq!(refused.is_empty(), *good, "{what}: {refused:?}");
        assert!(refused.iter().all(|r| r.starts_with("goal: ") && r.contains("E2034")), "{what}: {refused:?}");
        before = what;
    }
}

#[test]
fn a_program_is_accepted_whatever_the_cache_has() {
    let dir = TempDir::new("sought");
    follow_each_other(|| CachedEnv::with_recheck(Some(Cache::open(&dir.0).expect("opens"))));
}

#[test]
fn a_program_is_accepted_whatever_the_memory_has() {
    let memory = Memory::new(100_000_000);
    follow_each_other(|| CachedEnv::with_recheck(None).with_memory(&memory));
}

/// Only what looked for lemmas about `f` is checked again when there is one more.
#[test]
fn a_new_lemma_costs_those_that_looked_for_it() {
    let dir = TempDir::new("sought-cost");
    let checked = |src: &str| {
        let (refused, checked) = run(CachedEnv::with_recheck(Some(Cache::open(&dir.0).expect("opens"))), src);
        assert_eq!(refused, Vec::<String>::new());
        checked
    };
    let same = lemma("f_same", "a");
    let other = "fn g_same(a: Nat) -> Eq(Nat, g(a), a) { auto }\n";
    let first = program(&format!("{same}{other}"));
    let all = parse(&first).len();
    assert_eq!((checked(&first), checked(&first)), (all, 0));
    // The lemma and the goal: `g_same` asks for lemmas about `g`.
    let more = format!("{}{same}{other}", lemma("f_a", "g(a)"));
    assert_eq!(checked(&program(&more)), 3, "the lemma, `f_same` and the goal");
    // Another proof of the lemma, which changes nothing for who looked at it.
    let proof = more.replace("Eq(Nat, f(a), g(a)) { auto }", "Eq(Nat, f(a), g(a)) { match a { zero => auto, succ(k) => auto } }");
    assert_ne!(proof, more);
    let used = checked(&program(&proof));
    assert!((1..=2).contains(&used), "{used}: the lemma, and the goal if its proof has it");
    // A lemma about something that nobody asks for.
    assert_eq!(checked(&program(&format!("{proof}{}", other.replace("g_same", "h_same").replace("g(a)", "h(a)")))), 1);
    // A function whose name starts in the same way.
    assert_eq!(checked(&program(&format!("{proof}{}", copy("f_other")))), 1);
}

/// A function that a form finds by a type: what was refused before it was there is accepted behind it, and the other way round.
#[test]
fn a_function_that_is_found_by_a_type() {
    let ty = "interface Rank(T: Type) { fn le(a: T, b: T) -> Bool; }\ntype T { t(x: i64) }\n";
    let eq = "fn T.eq(a: T, b: T) -> Bool { true }\n";
    let rank = "instance Rank(T) { fn le(a, b) { true } }\n";
    let dir = TempDir::new("sought-type");
    let memory = Memory::new(100_000_000);
    for (function, used) in [(eq, "fn both(a: T, b: T) -> Bool { a == b }\n"), (rank, "fn both(a: T, b: T) -> Bool { Rank.le(a, b) }\n")] {
        for (between, bad) in [("", 1), (function, 0), ("", 1), (function, 0)] {
            let src = format!("{ty}{between}{used}");
            let refused = run(CachedEnv::with_recheck(None), &src).0;
            assert_eq!(refused.len(), bad, "{refused:?}");
            assert_eq!(run(CachedEnv::with_recheck(Some(Cache::open(&dir.0).expect("opens"))), &src).0, refused);
            assert_eq!(run(CachedEnv::with_recheck(None).with_memory(&memory), &src).0, refused, "with a memory: {src}");
        }
    }
}
