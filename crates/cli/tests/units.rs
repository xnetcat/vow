//! What is kept of whole files (`vow_cache::Units`): an environment that reads its declarations when it is asked for them
//! says the same as one that has them all, and after a change only what depends on it is checked again.

mod common;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use common::{root, run_cmd, vow_bin, TempDir};
use vow_cli::load::{load, Loaded};
use vow_cli::{check_loaded, units, Checked, FIRST_USER_FILE, STD_FILES, STD_MODULES, STD_PREFIX};
use vow_core::{Decl, Span};
use vow_syntax::{parse_file, Globals, ParseOptions};

/// All there is of `d`, positions included.
fn whole(d: &Decl) -> (Span, Vec<u8>) {
    (d.span(), vow_cache::testing::encode_decl(d))
}

fn written(all: &[Decl]) -> Vec<(Span, Vec<u8>)> {
    all.iter().map(whole).collect()
}

/// The declarations of an environment that stays, written down, by their place in memory.
type Known = HashMap<*const Decl, (Span, Vec<u8>)>;

/// A program with all modules of the library whose number leaves the rest `k` when it is divided by `of`. Those of
/// `without`, which take the longest, are left out.
fn library(k: usize, of: usize, without: &[&str]) -> String {
    let all = STD_MODULES.iter().filter(|(name, _)| without.iter().all(|w| !name.starts_with(w)));
    let some = all.enumerate().filter(|(i, _)| i % of == k);
    some.map(|(_, (name, _))| format!("import \"std/{name}\";\n")).collect::<String>() + "proc main() -> i64 { 0 }\n"
}

fn loaded(root: &Path, text: Option<String>) -> Loaded {
    let all = load(&root.to_string_lossy(), text, FIRST_USER_FILE).expect("it loads");
    assert!(all.diags.is_empty(), "{:?}", all.diags);
    all
}

/// The examples that are more than one file.
fn examples() -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut todo = vec![root().join("examples")];
    while let Some(dir) = todo.pop() {
        for e in std::fs::read_dir(dir).expect("a directory").flatten().map(|e| e.path()) {
            if e.is_dir() {
                todo.push(e);
            } else if e.extension().is_some_and(|x| x == "vow") && std::fs::read_to_string(&e).expect("text").contains("import \"") {
                out.push(e);
            }
        }
    }
    out.sort();
    out
}

/// Every file is parsed the same after the names of the files it imports as after those files, and adds the same.
#[test]
fn names_that_were_written_down_do_what_the_text_does() {
    vow_kernel::with_big_stack(|| {
        let mut programs = vec![loaded(Path::new("all.vow"), Some(library(0, 1, &[])))];
        programs.extend(examples().iter().map(|e| load(&e.to_string_lossy(), None, FIRST_USER_FILE).expect("it loads")));
        let (mut parts_seen, mut without) = (0, 0);
        let mut done: HashSet<PathBuf> = HashSet::new();
        for p in programs.iter().filter(|p| p.diags.is_empty()) {
            let std = STD_FILES.iter().enumerate().map(|(i, (_, text))| (i as u32, *text, true, (0..i as u32).collect::<HashSet<u32>>()));
            let own = p.order.iter().filter_map(|n| p.file(*n).map(|f| (*n, f))).map(|(n, f)| {
                let seen = (0..FIRST_USER_FILE).chain(p.transitive_imports(n)).collect();
                (n, f.text.as_str(), f.library, seen)
            });
            let mut all = Globals::with_builtins();
            let mut parts: BTreeMap<u32, Option<Vec<u8>>> = BTreeMap::new();
            let mut texts: HashMap<u32, (&str, bool, HashSet<u32>)> = HashMap::new();
            for (n, text, library, seen) in std.chain(own) {
                if n == FIRST_USER_FILE {
                    all.reserve_prefix(STD_PREFIX);
                }
                let options = ParseOptions { allow_builtin: library, visible: Some(&seen) };
                let Ok(decls) = parse_file(&mut all, n, text, &options) else { break };
                let part = all.part(n);
                parts_seen += usize::from(part.is_some());
                without += usize::from(part.is_none());
                parts.insert(n, part);
                let known = p.file(n).is_some_and(|f| !done.insert(f.canon.clone()));
                texts.insert(n, (text, library, seen.clone()));
                if known {
                    continue;
                }
                let mut few = Globals::with_builtins();
                // In the order of the program: a file that is parsed needs those that it imports.
                for j in (0..FIRST_USER_FILE).chain(p.order.iter().copied()).filter(|j| seen.contains(j)) {
                    match &parts[&j] {
                        Some(part) => few.add_part(j, part).expect("a part"),
                        // One with services or interfaces is parsed.
                        None => {
                            let (text, library, seen) = &texts[&j];
                            let options = ParseOptions { allow_builtin: *library, visible: Some(seen) };
                            drop(parse_file(&mut few, j, text, &options).expect("it parses"));
                        }
                    }
                }
                assert_eq!(written(&parse_file(&mut few, n, text, &options).expect("it parses")), written(&decls));
                assert_eq!(few.part(n), parts[&n]);
                // Taken out, it can be parsed again.
                few.forget(n);
                assert_eq!(written(&parse_file(&mut few, n, text, &options).expect("it parses again")), written(&decls));
                assert_eq!(few.part(n), parts[&n]);
            }
        }
        assert!(parts_seen > 200 && without > 0, "{parts_seen} {without}");
    });
}

#[test]
fn what_is_written_down_of_names_is_not_believed_when_it_is_cut() {
    let mut g = Globals::with_builtins();
    let text = "type T(A: Own) : Own { a(x: A), b } derive (free)\nfn f(x: i64, h: 0 <= x) -> i64 decreases x { x }\nconst g.h: i64 = 3;\n\
                instance Z(T(A: Own)) { fn z(a) { 1 } }\nfn u(ghost U: Type, u: U) -> i64 where U: Z { Z.z(u) }\n";
    let options = ParseOptions { allow_builtin: true, visible: None };
    for (i, (_, text)) in STD_FILES.iter().enumerate() {
        parse_file(&mut g, i as u32, text, &options).expect("the library parses");
    }
    parse_file(&mut g, 6, "interface Z(T: Own) { fn z(ref a: T) -> i64; }", &ParseOptions::default()).expect("it parses");
    assert!(g.part(6).is_none(), "an interface is text that others copy");
    parse_file(&mut g, 7, text, &ParseOptions::default()).expect("it parses");
    let part = g.part(7).expect("a part");
    assert!(g.add_part(8, &part).is_none(), "the names are taken");
    for n in 0..part.len() {
        assert!(Globals::with_builtins().add_part(7, &part[..n]).is_none(), "cut at {n}");
    }
    for i in 0..part.len() {
        let mut other = part.clone();
        other[i] ^= 0x81;
        let _ = Globals::with_builtins().add_part(7, &other);
    }
    assert!(Globals::with_builtins().add_part(7, &[&part[..], &[0]].concat()).is_none());
}

#[test]
fn constants_are_in_each_others_way_wherever_they_are() {
    for (all, clash) in
        [(&["a.b", "a.b.c"][..], true), (&["a.b.c.d", "x", "a.b"], true), (&["a", "a.b", "a.bc", "b.a"], false), (&[], false)]
    {
        assert_eq!(Globals::constants_overlap(all.iter().copied()), clash, "{all:?}");
    }
}

/// Asks two environments the same about every declaration.
fn same_environment(lazy: &Checked, eager: &Checked, known: &mut Known, what: &str) {
    let (a, b) = (lazy.checker.env(), eager.checker.env());
    assert_eq!((&lazy.diags, lazy.declarations), (&eager.diags, eager.declarations), "{what}");
    assert_eq!(lazy.said, eager.said, "{what}");
    assert_eq!((&lazy.axioms, &lazy.laws, &lazy.packages), (&eager.axioms, &eager.laws, &eager.packages), "{what}");
    // Before anything else is asked for, and in the same order.
    assert_eq!(a.axioms(), b.axioms(), "{what}");
    assert_eq!(lazy.checker.assumptions(), eager.checker.assumptions(), "{what}");
    assert!(!eager.checker.assumptions().is_empty(), "{what}: the library has some");
    assert_eq!(written(&lazy.user_decls), written(&eager.user_decls), "{what}");
    assert_eq!(lazy.derived, eager.derived, "{what}");
    let linked = |e: &vow_kernel::Env| e.linked().into_iter().map(whole).collect::<Vec<_>>();
    assert_eq!(linked(a), linked(b), "{what}");
    // Each pair of declarations is printed once, though it has many names.
    let mut seen: HashSet<(*const Decl, *const Decl)> = HashSet::new();
    let mut same = |x: Option<&Decl>, y: Option<&Decl>, n: &str| match (x, y) {
        (Some(x), Some(y)) => {
            if seen.insert((x, y)) {
                assert!(whole(x) == *known.entry(y).or_insert_with(|| whole(y)), "{what}: {n}\n{x:?}\n{y:?}");
            }
        }
        _ => assert!(x.is_none() && y.is_none(), "{what}: {n}"),
    };
    // Backwards, so that what a declaration needs is not there yet when it is asked for.
    for d in b.decls().into_iter().rev() {
        for n in vow_core::later::brings(d).iter().rev() {
            assert!(a.is_checked(n), "{what}: {n}");
            assert_eq!(a.is_derived(n), b.is_derived(n), "{what}: {n}");
            assert_eq!(a.rec_arg(n), b.rec_arg(n), "{what}: {n}");
            // The type is made from the declaration. To write one out as it is computed can take long.
            if n.len() % 8 == 0 {
                assert_eq!(format!("{:?}", a.global_type(n)), format!("{:?}", b.global_type(n)), "{what}: {n}");
            }
            same(a.decl(n), b.decl(n), n);
        }
    }
    let (x, y) = (a.decls(), b.decls());
    assert_eq!(x.len(), y.len(), "{what}");
    x.iter().zip(&y).for_each(|(x, y)| same(Some(x), Some(y), "in the same order"));
    assert_eq!((a.axioms(), lazy.checker.assumptions()), (b.axioms(), eager.checker.assumptions()), "{what}: when all is there");
    assert!(!a.is_checked("no.such.name") && a.decl("no.such.name").is_none());
}

/// The library is checked, and then once more with nothing but what was kept of its files: first all of them, then without
/// those that are left out, which are checked again after the others.
fn read_again(k: usize) {
    let dir = TempDir::new(&format!("units-library-{k}"));
    vow_kernel::with_big_stack(|| {
        let program = loaded(Path::new("all.vow"), Some(library(k, 3, &["crypto/", "tls"])));
        let cache = dir.path("cache");
        let first = units::check(&cache, &program, true).expect("it is checked");
        assert!(first.ok() && first.checker.reused() == 0, "{:?}", first.diags);
        // This one is given every declaration, from what the first run kept of each.
        let entries_of_all = vow_cache::Cache::open(&cache).expect("the cache");
        let eager = check_loaded(Box::new(vow_cache::CachedEnv::with_recheck(Some(entries_of_all))), &program);
        let mut known = Known::new();
        assert_eq!((eager.checker.reused(), eager.checker.damaged().is_none()), (eager.declarations, true));
        same_environment(&first, &eager, &mut known, "at first");
        let entries = |name: &str| -> Vec<PathBuf> {
            let of = std::fs::read_dir(&cache).expect("the cache").flatten().map(|d| d.path());
            let of = of.filter(|d| d.file_name().is_some_and(|n| n.to_string_lossy().starts_with(name)));
            let mut all: Vec<PathBuf> = of.flat_map(|d| std::fs::read_dir(d).expect("a directory").flatten().map(|e| e.path())).collect();
            all.sort();
            all
        };
        let all = units::check(&cache, &program, true).expect("it is checked");
        assert_eq!((all.checker.reused(), all.checker.rechecked()), (all.declarations, Some(0)));
        same_environment(&all, &eager, &mut known, "from units");
        for e in entries("v") {
            std::fs::remove_file(e).expect("rm");
        }
        for e in entries("units-").iter().skip(k).step_by(2) {
            std::fs::remove_file(e).expect("rm");
        }
        let half = units::check(&cache, &program, true).expect("it is checked");
        let again = half.checker.rechecked().expect("it runs");
        assert!(again > 0 && half.checker.reused() > 0 && again + half.checker.reused() == half.declarations);
        same_environment(&half, &eager, &mut known, "from half of the units");
    });
}

#[test]
fn an_environment_that_reads_when_it_is_asked_is_the_same_1() {
    read_again(0);
}

#[test]
fn an_environment_that_reads_when_it_is_asked_is_the_same_2() {
    read_again(1);
}

#[test]
fn an_environment_that_reads_when_it_is_asked_is_the_same_3() {
    read_again(2);
}

/// How deep the members of a group go together, and which of them end, is known of a group that was read from what was kept, too: whichever
/// of its members is asked about first.
#[test]
fn a_group_that_is_read_is_still_a_group() {
    let dir = TempDir::new("units-group");
    let a = "rec {
  fn a.even(n: i64) -> i64 where n <= 100 decreases n { if n <= 0 { 1 } else { a.odd(n - 1) + 1 } }
  fn a.odd(n: i64) -> i64 where n <= 100 decreases n { if n <= 0 { 0 } else { a.even(n - 1) + a.once(n) } }
  fn a.once(n: i64) -> i64 decreases 500 { n }
}
rec {
  proc a.up(n: i64) -> i64 where n <= 60 ends by n { if n <= 0 { 1 } else { let r = a.down(n - 1); r + 1 } }
  proc a.down(n: i64) -> i64 where n <= 60 ends by n { if n <= 0 { 0 } else { let r = a.up(n - 1); r + 2 } }
}
";
    std::fs::write(dir.path("a.vow"), a).expect("write");
    vow_kernel::with_big_stack(|| {
        let cache = dir.path("cache");
        let main = |n: usize| format!("import \"a.vow\";\nproc main() -> i64 {{ let r = a.up({n}); r + a.even({n}) - 1 }}\n");
        let known = [("a.even", 101), ("a.odd", 101), ("a.once", 1), ("a.up", 61), ("a.down", 61)];
        for (round, first) in [0, 0, 1, 2, 3, 4].into_iter().enumerate() {
            let c = units::check(&cache, &loaded(&dir.path("main.vow"), Some(main(round))), true).expect("it is checked");
            assert!(c.ok(), "{:?}", c.diags);
            assert_eq!(c.checker.reused() > 0, round > 0);
            let env = c.checker.env();
            for (name, deep) in known.iter().cycle().skip(first).take(known.len()) {
                assert_eq!(env.depth(name).all, Some(*deep), "{name} in round {round}");
            }
            assert!(env.call_each_other("a.odd", "a.even") && !env.call_each_other("a.odd", "a.once"));
            assert!(env.is_derived("a.odd.unfold") && !env.is_checked("a.up.unfold"));
        }
    });
}

/// What a program assumes, what its files declare and what `derive` made in them is said in full, and in the same order,
/// whichever of its files are taken from the cache.
#[test]
fn what_is_assumed_does_not_depend_on_what_is_kept() {
    let dir = TempDir::new("units-assumed");
    let files = [
        ("a.vow", "axiom a.first: 1 == 1;\ntype a.T { mk(n: i64) } derive (eq)\nextern proc a.host(x: i64) -> i64 = \"env\" \"a_host\";\n"),
        ("b.vow", "import \"a.vow\";\nfn b.f(x: i64) -> i64 { x }\naxiom b.second: b.f(2) == 2;\n"),
        ("c.vow", "import \"b.vow\";\ntype c.U { mk(t: a.T) } derive (eq)\naxiom c.third: b.f(3) == 3;\n"),
        ("main.vow", "import \"c.vow\";\nfn uses() -> b.f(3) == 3 { c.third }\nproc main() -> i64 { 0 }\n"),
    ];
    for (name, text) in files {
        std::fs::write(dir.path(name), text).expect("write");
    }
    vow_kernel::with_big_stack(|| {
        let mut known = Known::new();
        let load_it = || loaded(&dir.path("main.vow"), None);
        let program = load_it();
        let eager = check_loaded(Box::new(vow_cache::CachedEnv::with_recheck(None)), &program);
        assert!(eager.ok(), "{:?}", eager.diags);
        assert_eq!(eager.axioms, ["a.first", "b.second", "c.third"]);
        let all = eager.checker.assumptions();
        let own = |n: &&String| ["a.first", "a.host", "b.second", "c.third"].contains(&&***n);
        assert_eq!(all.iter().filter(own).collect::<Vec<_>>(), ["a.first", "a.host", "b.second", "c.third"]);
        assert!(eager.derived.iter().any(|n| n.starts_with("a.T")) && eager.derived.iter().any(|n| n.starts_with("c.U")));
        let cache = dir.path("cache");
        let first = units::check(&cache, &program, true).expect("it is checked");
        assert_eq!(first.checker.reused(), 0);
        same_environment(&first, &eager, &mut known, "at first");
        let again = units::check(&cache, &program, true).expect("it is checked");
        assert_eq!(again.checker.rechecked(), Some(0));
        same_environment(&again, &eager, &mut known, "all of it kept");
        // Each file is another one once, so that its neighbours are kept and it is not.
        for (name, text) in files {
            std::fs::write(dir.path(name), format!("{text}fn new_in_{}() -> i64 {{ 7 }}\n", &name[..1])).expect("write");
            let program = load_it();
            let eager = check_loaded(Box::new(vow_cache::CachedEnv::with_recheck(None)), &program);
            let lazy = units::check(&cache, &program, true).expect("it is checked");
            assert!(lazy.checker.reused() > 0 && lazy.checker.rechecked() > Some(0), "{name}");
            // What is known by its place in memory is of this program only.
            same_environment(&lazy, &eager, &mut Known::new(), name);
            std::fs::write(dir.path(name), text).expect("write");
        }
    });
}

/// What was checked without the second checker is no help to a run with it.
#[test]
fn what_only_the_first_checker_accepted_is_checked_again() {
    let dir = TempDir::new("units-second");
    std::fs::write(dir.path("a.vow"), "fn a.up(x: i64) -> i64 { x + 1 }\nfn a.is(x: i64) -> a.up(x) == x + 1 { auto }\n").expect("write");
    std::fs::write(dir.path("main.vow"), "import \"a.vow\";\nproc main() -> i64 { a.up(-1) }\n").expect("write");
    let run = |cache: &str, args: &[&str]| {
        let mut c = Command::new(vow_bin());
        c.args(args).current_dir(&dir.0).env(vow_cli::CACHE_DIR_VAR, dir.path(cache));
        let out = run_cmd(&mut c, Duration::from_secs(120));
        assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
        out.stdout
    };
    let native = vow_cli::Target::host().expect("a native target").name();
    let built = ["build", "main.vow", "-o", "built", "--target", native];
    let without = [&built[..], &["--no-recheck"]].concat();
    for args in [&["check", "main.vow"][..], &built] {
        let fresh = run(&format!("fresh-{}", args[0]), args);
        assert!(fresh.contains(" 0 reused from cache"), "{fresh}");
        let cache = format!("used-{}", args[0]);
        for _ in 0..2 {
            run(&cache, &["check", "main.vow", "--no-recheck"]);
            run(&cache, &without);
        }
        assert!(run(&cache, &["check", "main.vow", "--no-recheck"]).contains("second checker off"));
        assert_eq!(run(&cache, args), fresh, "as if nobody had checked it");
        assert!(run(&cache, args).contains(" 0 re-checked"), "and then it is kept");
    }
}

/// How many declarations were checked by the second checker, and how many there are.
fn counts(dir: &Path, cache: &Path) -> (usize, usize) {
    let mut c = Command::new(vow_bin());
    c.args(["check", "main.vow", "--json"]).current_dir(dir).env(vow_cli::CACHE_DIR_VAR, cache);
    let out = run_cmd(&mut c, Duration::from_secs(120));
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    let number = |field: &str| -> usize {
        let at = out.stdout.find(field).expect("the field") + field.len();
        out.stdout[at..]
            .chars()
            .skip_while(|c| !c.is_ascii_digit())
            .take_while(char::is_ascii_digit)
            .collect::<String>()
            .parse()
            .expect("a number")
    };
    assert_eq!(number("\"rechecked\"") + number("\"reused\""), number("\"declarations\""));
    (number("\"rechecked\""), number("\"declarations\""))
}

#[test]
fn a_change_is_checked_and_what_depends_on_it() {
    let dir = TempDir::new("units-change");
    let cache = dir.path("cache");
    let a = "fn a.up(x: i64) -> i64 { x + 1 }\n\nproc a.say(x: i64) { io.print_i64(x) }\n\nproc a.twice(x: i64) { a.say(x); a.say(x) }\n";
    let b = "import \"a.vow\";\nfn b.two(x: i64) -> i64 { a.up(a.up(x)) }\nfn b.is(x: i64) -> b.two(x) == x + 2 { auto }\nproc b.say(x: i64) { a.say(b.two(x)) }\n";
    let main = "import \"b.vow\";\nproc main() -> i64 { b.say(1); 0 }\n";
    let put = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    put("a.vow", a);
    put("b.vow", b);
    put("main.vow", main);
    let first = counts(&dir.0, &cache);
    assert_eq!(first.0, first.1, "at first everything is checked");
    let of = |what: &str, name: &str, text: &str, want: usize| {
        put(name, text);
        assert_eq!(counts(&dir.0, &cache), (want, first.1), "{what}");
        for (name, text) in [("a.vow", a), ("b.vow", b), ("main.vow", main)] {
            put(name, text);
        }
        assert_eq!(counts(&dir.0, &cache), (0, first.1), "the way back from {what}");
    };
    of("a comment", "a.vow", &format!("// Up.\n{a}"), 0);
    // What is said about a declaration has places in it, so one with other places is checked.
    of("a comment inside", "a.vow", &a.replace("{ x + 1 }", "{\n  // One more.\n  x + 1 }"), 1);
    // Nobody sees more of a proc than its type.
    of("the body of a proc", "a.vow", &a.replace("{ io.print_i64(x) }", "{ io.print_i64(x + 1) }"), 1);
    of("the name of a parameter", "a.vow", &a.replace("a.say(x: i64) { io.print_i64(x) }", "a.say(n: i64) { io.print_i64(n) }"), 1);
    // What a function gives counts for `b.two`, `b.is` and `b.say`, which stand on it.
    of("the body of a fn", "a.vow", &a.replace("{ x + 1 }", "{ 1 + x }"), 4);
    of("a use", "main.vow", &main.replace("b.say(1)", "b.say(2)"), 1);
}

/// What is kept of a file says which instances it has and what its functions ask for, and a change of one is noticed where it is used.
#[test]
fn an_instance_in_a_file_that_is_kept() {
    let dir = TempDir::new("units-instance");
    let cache = dir.path("cache");
    let rank = "interface rank.Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law refl(a: T) -> le(a, a); }\ninstance rank.Rank(i64) { fn le(a, b) { a <= b } }\n";
    let seat = "import \"rank.vow\";\ntype seat.Seat { at(row: i64) }\ninstance rank.Rank(seat.Seat) { fn le(a, b) { a.row <= b.row } }\nfn seat.least(ghost T: Type, a: T, b: T) -> T where T: rank.Rank { if rank.Rank.le(a, b) { a } else { b } }\n";
    let main = "import \"seat.vow\";\nfn first(a: seat.Seat, b: seat.Seat) -> seat.Seat { seat.least(a, b) }\nproc main() -> i64 { seat.least(2, 5) }\n";
    let put = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    let files = [("rank.vow", rank), ("seat.vow", seat), ("main.vow", main)];
    files.iter().for_each(|(name, text)| put(name, text));
    let all = counts(&dir.0, &cache);
    assert_eq!(all.0, all.1, "at first everything is checked");
    let of = |what: &str, name: &str, text: &str, want: usize, back: usize| {
        put(name, text);
        assert_eq!(counts(&dir.0, &cache).0, want, "{what}");
        files.iter().for_each(|(name, text)| put(name, text));
        assert_eq!(counts(&dir.0, &cache), (back, all.1), "the way back from {what}");
    };
    of("a use", "main.vow", &main.replace("(2, 5)", "(3, 5)"), 1, 0);
    of("a use of another instance", "main.vow", &main.replace("seat.least(a, b)", "seat.least(b, a)"), 1, 0);
    // The function, its law and `first`. Which instances `first` has is known when it is checked, so there is one entry for its text, with
    // the instances that it had last.
    of("an instance", "seat.vow", &seat.replace("a.row <= b.row", "b.row <= a.row"), 3, 1);
    // What is wrong is the same with what is kept as without.
    let said = |cache: &Path| {
        let mut c = Command::new(vow_bin());
        c.args(["check", "main.vow"]).current_dir(&dir.0).env(vow_cli::CACHE_DIR_VAR, cache);
        let out = run_cmd(&mut c, Duration::from_secs(120));
        assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
        out.stderr
    };
    let seat_line = "instance rank.Rank(seat.Seat) { fn le(a, b) { a.row <= b.row } }\n";
    let empty = "interface rank.Rank(T: Own) { fn other(ref a: T) -> Bool; }\n";
    let wrong = [
        ("no-instance", "seat.vow", seat.replace(seat_line, ""), "E1128"),
        ("false-law", "seat.vow", seat.replace("a.row <= b.row", "a.row < b.row"), "Rank(seat.Seat)"),
        (
            "instance-elsewhere",
            "main.vow",
            format!("{main}type T {{ t }}\ninstance rank.Rank(seat.Seat) {{ fn le(a, b) {{ true }} }}\n"),
            "E1124",
        ),
        ("one-name", "main.vow", format!("{main}{empty}"), "E1003"),
        ("bound", "main.vow", main.replace("seat.least(2, 5)", "{ let b = seat.least(true, false); 0 }"), "E1128"),
    ];
    for (what, name, text, says) in wrong {
        put(name, &text);
        let warm = said(&cache);
        assert!(warm.contains(says), "{what}: {warm}");
        assert_eq!(warm, said(&dir.path(&format!("fresh-{what}"))), "{what}");
        files.iter().for_each(|(name, text)| put(name, text));
        assert_eq!(counts(&dir.0, &cache), (0, all.1), "the way back from {what}");
    }
}

/// The same for an operator: its interface is in a module of the library that is there because a file names it.
#[test]
fn an_operator_of_a_file_that_is_kept() {
    let dir = TempDir::new("units-operator");
    let cache = dir.path("cache");
    let v = "type v.V { at(x: i64) } derive (eq)\ninstance std.Equal(v.V) by derive\ninstance std.Add(v.V) { fn add(a, b) { v.V.at(a.x + b.x) } }\nfn v.twice(ghost T: Type, a: T) -> T where T: std.Add { a + a }\n";
    let main = "import \"v.vow\";\nfn sum(a: v.V, b: v.V) -> v.V { a + b + v.twice(a) }\nproc main() -> i64 { sum(v.V.at(2), v.V.at(5)).x - 11 }\n";
    let put = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    put("v.vow", v);
    put("main.vow", main);
    let all = counts(&dir.0, &cache);
    assert_eq!((all.0, counts(&dir.0, &cache)), (all.1, (0, all.1)));
    put("main.vow", &main.replace("a + b", "b + a"));
    // `main` stands on what `sum` gives.
    assert_eq!(counts(&dir.0, &cache), (2, all.1), "a use");
    // The function of the instance, `sum` and `main`.
    put("v.vow", &v.replace("a.x + b.x", "b.x + a.x"));
    assert_eq!(counts(&dir.0, &cache), (3, all.1), "an instance");
    assert_eq!(counts(&dir.0, &cache), (0, all.1));
}

/// The last of a long chain of declarations is read with all that it stands on, each once and each while the next one waits.
#[test]
fn a_long_chain_is_read_in_less_time_than_it_is_checked() {
    let dir = TempDir::new("units-chain");
    let (cache, n) = (dir.path("cache"), 10_000);
    let links: String = (1..n).map(|i| format!("type c.T{i}(A: Type) {{ mk(x: c.T{}(A)) }}\n", i - 1)).collect();
    std::fs::write(dir.path("c.vow"), format!("type c.T0(A: Type) {{ mk(x: A) }}\n{links}")).expect("write");
    let last = format!("c.T{}(i64)", n - 1);
    let main = |name: &str| format!("import \"c.vow\";\nfn {name}(x: {last}) -> {last} {{ x }}\nproc main() -> i64 {{ 0 }}\n");
    let run = |name: &str| {
        std::fs::write(dir.path("main.vow"), main(name)).expect("write");
        let start = std::time::Instant::now();
        (counts(&dir.0, &cache).0, start.elapsed())
    };
    let (all, first) = run("same");
    let (few, second) = run("other");
    assert!(all > n && few < 5, "{all} and then {few}");
    // It is a fifth of it. When each link looked at all before it, it was ten times as much.
    assert!(second < 2 * first, "{first:?} to check all and {second:?} after a change");
}

/// A unit that is intact but for one declaration: what is wrong with it is noticed when it is read, and the run starts anew.
#[test]
fn a_declaration_that_is_damaged_is_noticed_when_it_is_read() {
    let dir = TempDir::new("units-damaged");
    let cache = dir.path("cache");
    let main = |n: usize| format!("import \"a.vow\";\nfn main_is(x: i64) -> a.up(x) == x + 1 {{ auto }}\nproc main() -> i64 {{ {n} }}\n");
    std::fs::write(dir.path("a.vow"), "fn a.up(x: i64) -> i64 { x + 1 }\n").expect("write");
    std::fs::write(dir.path("main.vow"), main(0)).expect("write");
    let (_, all) = counts(&dir.0, &cache);
    let mut units = Vec::new();
    for d in std::fs::read_dir(&cache).expect("the cache").flatten().map(|d| d.path()).filter(|d| d.is_dir()) {
        let of_units = d.file_name().is_some_and(|n| n.to_string_lossy().starts_with("units-"));
        for e in std::fs::read_dir(&d).expect("a directory").flatten().map(|e| e.path()) {
            if of_units {
                units.push(e);
            } else {
                std::fs::remove_file(e).expect("rm");
            }
        }
    }
    assert_eq!(units.len(), 4);
    for u in &units {
        let mut b = std::fs::read(u).expect("a unit");
        // The last bytes before the code of 32 are of the last declaration.
        let at = b.len() - 33;
        b[at] ^= 1;
        std::fs::write(u, b).expect("write");
    }
    // The proof reads `a.up`, and its file is new.
    std::fs::write(dir.path("main.vow"), main(0).replace("main_is", "main_says")).expect("write");
    assert_eq!(counts(&dir.0, &cache), (all, all), "everything is checked again");
}

/// Checking a program of which nothing changed reads none of its declarations, but making its code does.
#[test]
fn a_declaration_that_is_damaged_is_noticed_when_the_code_is_made() {
    let dir = TempDir::new("units-damaged-code");
    let cache = dir.path("cache");
    std::fs::write(dir.path("a.vow"), "proc a.say(x: i64) { io.print_i64(x + 1) }\n").expect("write");
    std::fs::write(dir.path("main.vow"), "import \"a.vow\";\nproc main() -> i64 { a.say(4); 0 }\n").expect("write");
    let native = vow_cli::Target::host().expect("a native target").name();
    let build = || {
        let mut c = Command::new(vow_bin());
        c.args(["build", "main.vow", "-o", "built", "--target", native]).current_dir(&dir.0).env(vow_cli::CACHE_DIR_VAR, &cache);
        let out = run_cmd(&mut c, Duration::from_secs(120));
        assert_eq!((out.status, &*out.stderr), (Some(0), ""), "{}", out.stdout);
        std::fs::read(dir.path("built")).expect("built")
    };
    let first = build();
    let entries = |kind: &str| -> Vec<PathBuf> {
        let of = std::fs::read_dir(&cache).expect("the cache").flatten().filter(|d| d.file_name().to_string_lossy().starts_with(kind));
        of.flat_map(|d| std::fs::read_dir(d.path()).expect("a directory").flatten().map(|e| e.path())).collect()
    };
    let units: Vec<(PathBuf, Vec<u8>)> = entries("units-").into_iter().map(|p| (p.clone(), std::fs::read(p).expect("a unit"))).collect();
    let mut removed = 0;
    for (unit, whole) in &units {
        for e in entries("runs-").into_iter().chain(entries("code-")) {
            std::fs::remove_file(e).expect("rm");
        }
        let mut b = whole.clone();
        // The last bytes before the code of 32 are of the last declaration.
        let at = b.len() - 33;
        b[at] ^= 1;
        std::fs::write(unit, &b).expect("write");
        assert!(build() == first, "the same program");
        // The unit is not there any more if what is damaged was needed.
        removed += usize::from(!unit.exists());
        std::fs::write(unit, whole).expect("write");
    }
    assert!(removed >= 2, "{removed} of {}: the function and `main` are both in the program", units.len());
}

/// What the comparison of the statements with the files says is the same when it is done for one file after the other, with
/// the texts of others only where they were asked for, and when it is taken from an earlier run.
#[test]
fn the_same_is_said_of_the_statements_of_the_examples() {
    let dir = TempDir::new("units-said");
    let programs = examples();
    let cache = dir.path("cache");
    let mut compared = 0;
    vow_kernel::with_big_stack(|| {
        // Those with files of their own, and some of the others.
        let more =
            |p: &&PathBuf| std::fs::read_to_string(p).expect("text").lines().any(|l| l.starts_with("import \"") && !l.contains("std/"));
        let (own, others): (Vec<&PathBuf>, Vec<&PathBuf>) = programs.iter().partition(more);
        for e in own.into_iter().chain(others.into_iter().step_by(9)) {
            let program = load(&e.to_string_lossy(), None, FIRST_USER_FILE).expect("it loads");
            let Ok(first) = units::check(&cache, &program, true) else { continue };
            let entries = vow_cache::Cache::open(&cache).expect("the cache");
            let all = check_loaded(Box::new(vow_cache::CachedEnv::with_recheck(Some(entries))), &program);
            let again = units::check(&cache, &program, true).expect("it is checked");
            assert_eq!((&first.said, &first.diags), (&all.said, &all.diags), "{}", e.display());
            assert_eq!((&again.said, &again.diags), (&all.said, &all.diags), "{}", e.display());
            compared += 1;
        }
    });
    assert!(compared > 10, "{compared}");
}

/// A file is compared again with what was checked when the answer to something that it asked is another one, and only then.
#[test]
fn a_file_is_compared_again_when_what_it_asked_about_has_changed() {
    let dir = TempDir::new("units-compared");
    let cache = dir.path("cache");
    let a = "fn a.Of(T: Type(0)) -> Type(0) { (value: T) -> T }\n\nfn a.up(from: i64, by: i64) -> i64 { from + by }\n\nfn a.other(x: i64) -> i64 { x }\n";
    let log = "service Log { put(n: i64) -> Unit = io.print_i64 }\n";
    let b = "import \"a.vow\";\nimport \"log.vow\";\nfn b.is(x: i64) -> a.up(from = 1, by = x) == 1 + x { auto }\nfn b.at(f: a.Of(i64)) -> i64 { f(1) }\nproc b.say(x: i64) needs Log { Log.put(x) }\n";
    let main = "import \"b.vow\";\nproc main() -> i64 needs Log { b.say(1); 0 }\n";
    let put = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    for (name, text) in [("a.vow", a), ("log.vow", log), ("b.vow", b), ("main.vow", main)] {
        put(name, text);
    }
    // The key and the entry of `b.vow`, the only file that declares `b.at` and asks about `a.up`.
    let entry = || -> (PathBuf, Vec<u8>) {
        counts(&dir.0, &cache);
        let of = std::fs::read_dir(&cache).expect("the cache").flatten().find(|d| d.file_name().to_string_lossy().starts_with("said-"));
        let all = std::fs::read_dir(of.expect("what was compared").path()).expect("a directory").flatten();
        let has = |b: &[u8], name: &str| b.windows(name.len()).any(|w| w == name.as_bytes());
        let all = all.map(|e| (e.metadata().and_then(|m| m.modified()).expect("a time"), e.path()));
        let mut all: Vec<_> = all.map(|(time, p)| (time, p.clone(), std::fs::read(p).expect("an entry"))).collect();
        all.retain(|(_, _, b)| has(b, "b.at") && has(b, "a.up"));
        // The one that was written last.
        all.sort_by_key(|(time, ..)| *time);
        let (_, path, bytes) = all.pop().expect("one for `b.vow`");
        (path, bytes)
    };
    let first = entry();
    // What changes, and whether the key and the entry of `b.vow` stay the same.
    for (what, file, text, from, to, same) in [
        ("a comment", "a.vow", a, "fn a.up", "// Up.\nfn a.up", (true, true)),
        ("a function that is not asked about", "a.vow", a, "-> i64 { x }", "-> i64 { x + 0 }", (true, true)),
        // This changes neither the names nor what they mean. The text says it, so it is compared.
        ("a name in a type that is asked about", "a.vow", a, "(value: T)", "(other: T)", (true, false)),
        ("the names of an operation", "log.vow", log, "put(n: i64)", "put(number: i64)", (false, false)),
    ] {
        assert!(text.contains(from), "{what}");
        put(file, &text.replace(from, to));
        let now = entry();
        assert_eq!((now.0 == first.0, now.1 == first.1), same, "{what}");
        put(file, text);
        entry();
        assert!(std::fs::read(&first.0).expect("the first entry") == first.1, "the way back from {what}");
    }
}

/// Every member of a group is compared with its text, also when the file is taken from what is kept: what the second one asks about
/// is in the entry of its file. Only the first one was compared.
#[test]
fn every_member_of_a_group_is_compared() {
    let dir = TempDir::new("units-group");
    let cache = dir.path("cache");
    let put = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    put("a.vow", "fn a.Of(T: Type(0)) -> Type(0) { (value: T) -> T }\n");
    put(
        "b.vow",
        "import \"a.vow\";\nrec {\n  proc b.first(n: i64) -> i64 { if n <= 0 { 0 } else { b.second(fn(x) => x, n) } }\n  \
         proc b.second(f: a.Of(i64), n: i64) -> i64 { b.first(f(n) - 1) }\n}\n",
    );
    put("main.vow", "import \"b.vow\";\nproc main() -> i64 { b.first(2) }\n");
    counts(&dir.0, &cache);
    let of = std::fs::read_dir(&cache).expect("the cache").flatten().find(|d| d.file_name().to_string_lossy().starts_with("said-"));
    let all = std::fs::read_dir(of.expect("what was compared").path()).expect("a directory").flatten();
    let entries: Vec<Vec<u8>> = all.map(|e| std::fs::read(e.path()).expect("an entry")).collect();
    let has = |b: &[u8], name: &str| b.windows(name.len()).any(|w| w == name.as_bytes());
    assert!(entries.iter().any(|b| has(b, "b.second") && has(b, "a.Of")), "{} entries", entries.len());
}

/// The answer for a file that did not change is that of a check without a cache when lemmas are new in a file that it imports.
#[test]
fn a_lemma_in_a_file_that_is_kept_can_lose_a_proof() {
    let dir = TempDir::new("units-lemmas");
    let cache = dir.path("cache");
    let list = |one: &str| (0..20).map(|i| one.replace('#', &i.to_string())).collect::<Vec<_>>().join(", ");
    let copy = |f: &str| format!("fn a.{f}(a: a.Nat) -> a.Nat {{ match a {{ zero => a.Nat.zero, succ(k) => a.Nat.succ(a.{f}(k)) }} }}\n");
    let lemma = |f: &str, to: &str| format!("fn a.f_{f}(a: a.Nat) -> Eq(a.Nat, a.f(a), {to}) {{ auto }}\n");
    let (params, calls, plain) = (list("x#: a.Nat"), list("a.f(x#)"), list("x#"));
    let same = lemma("same", "a");
    // They come before `a.f_same` in the order of the names, in which `auto` takes them.
    let three = [("a", "a.g(a)"), ("b", "a.h(a)"), ("c", "a.k(a)")].map(|(f, to)| lemma(f, to)).concat();
    let head = format!("type a.Nat {{ zero, succ(n: a.Nat) }}\n{}", ["f", "g", "h", "k"].map(copy).concat());
    let b = format!(
        "import \"a.vow\";\ntype b.Many {{ many({params}) }}\nfn b.goal({params}) -> Eq(b.Many, b.Many.many({calls}), b.Many.many({plain})) {{ auto }}\nfn b.other(n: i64) -> i64 {{ n }}\n"
    );
    let put = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    put("b.vow", &b);
    put("main.vow", "import \"b.vow\";\nproc main() -> i64 { b.other(0) }\n");
    let said = |a: &str, cache: &Path| {
        put("a.vow", a);
        let mut c = Command::new(vow_bin());
        c.args(["check", "main.vow"]).current_dir(&dir.0).env(vow_cli::CACHE_DIR_VAR, cache);
        let out = run_cmd(&mut c, Duration::from_secs(120));
        (out.status, out.stderr)
    };
    let good = format!("{head}{same}");
    let all = {
        put("a.vow", &good);
        counts(&dir.0, &cache)
    };
    for (what, a, status) in [
        ("three lemmas", format!("{head}{three}{same}"), 1),
        ("no lemma", head.clone(), 1),
        ("three copies of one", format!("{head}{}{same}", ["a", "b", "c"].map(|f| lemma(f, "a.g(a)")).concat()), 0),
    ] {
        let warm = said(&a, &cache);
        assert_eq!(warm.0, Some(status), "{what}: {}", warm.1);
        assert_eq!(warm, said(&a, &dir.path(&format!("fresh-{}", what.replace(' ', "-")))), "{what}");
        assert_eq!(said(&good, &cache).0, Some(0), "the way back from {what}");
        assert_eq!(counts(&dir.0, &cache), (0, all.1), "and nothing is checked then");
    }
    // A lemma about something that `b.vow` does not ask for: nothing of it is checked. There is one entry for a text, for the lemmas
    // that it had last, so this has a cache of its own.
    let cache = dir.path("another");
    put("a.vow", &good);
    assert_eq!(counts(&dir.0, &cache), (all.1, all.1));
    put("a.vow", &format!("{good}fn a.k_same(a: a.Nat) -> Eq(a.Nat, a.k(a), a) {{ auto }}\n"));
    assert_eq!(counts(&dir.0, &cache), (1, all.1 + 1));
}

/// What a search found in a file that is kept counts with what it says, and only from a file where the kernel looks.
#[test]
fn a_lemma_with_the_same_name_can_say_something_else_or_stand_elsewhere() {
    let dir = TempDir::new("units-same-names");
    let list = |one: &str| (0..20).map(|i| one.replace('#', &i.to_string())).collect::<Vec<_>>().join(", ");
    let copy = |f: &str| format!("fn a.{f}(a: a.Nat) -> a.Nat {{ match a {{ zero => a.Nat.zero, succ(k) => a.Nat.succ(a.{f}(k)) }} }}\n");
    let lemma = |f: &str, to: &str| format!("fn a.f_{f}(a: a.Nat) -> Eq(a.Nat, a.f(a), {to}) {{ auto }}\n");
    let three = |to: [&str; 3]| ["a", "b", "c"].iter().zip(to).map(|(f, to)| lemma(f, to)).collect::<String>();
    let (params, calls, plain) = (list("x#: a.Nat"), list("a.f(x#)"), list("x#"));
    let head = format!("type a.Nat {{ zero, succ(n: a.Nat) }}\n{}", ["f", "g", "h", "k"].map(copy).concat());
    let same = lemma("same", "a");
    let b = format!(
        "import \"a.vow\";\nimport \"c.vow\";\ntype b.Many {{ many({params}) }}\nfn b.goal({params}) -> Eq(b.Many, b.Many.many({calls}), b.Many.many({plain})) {{ auto }}\nfn b.other(n: i64) -> i64 {{ n }}\n"
    );
    let put = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    put("b.vow", &b);
    put("main.vow", "import \"b.vow\";\nproc main() -> i64 { b.other(0) }\n");
    let said = |(a, c): &(String, String), cache: &Path| {
        put("a.vow", a);
        put("c.vow", &format!("import \"a.vow\";\n{c}"));
        let mut c = Command::new(vow_bin());
        c.args(["check", "main.vow"]).current_dir(&dir.0).env(vow_cli::CACHE_DIR_VAR, cache);
        let out = run_cmd(&mut c, Duration::from_secs(120));
        (out.status, out.stderr)
    };
    let (alike, others) = (three(["a.g(a)"; 3]), three(["a.g(a)", "a.h(a)", "a.k(a)"]));
    let bad = (format!("{head}{others}{same}"), String::new());
    for (what, good) in [
        // One of them is tried, since they say the same.
        ("they say the same", (format!("{head}{alike}{same}"), String::new())),
        // The kernel looks for lemmas about `a.f` in its file and in that of the goal.
        ("they stand in another file", (format!("{head}{same}"), others.clone())),
    ] {
        let cache = dir.path(&what.replace(' ', "-"));
        assert_eq!(said(&good, &cache).0, Some(0), "{what}: {}", said(&good, &cache).1);
        let warm = said(&bad, &cache);
        assert_eq!(warm.0, Some(1), "after {what}");
        assert_eq!(warm, said(&bad, &dir.path("fresh")), "after {what}");
        assert_eq!(said(&good, &cache).0, Some(0), "the way back: {what}");
    }
}
