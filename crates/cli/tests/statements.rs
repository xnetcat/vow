//! Statements read a second time (docs/LANGUAGE.md 9.6): in all files of the repository, in what `vow expand`
//! prints, and in what `vow check` says. The comparison itself is tested in `crates/recheck/tests/statement.rs`.

mod common;
#[path = "statements/faults.rs"]
mod faults;
#[path = "../../recheck/tests/common/terms.rs"]
mod terms;

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use common::root;
use vow_cache::{Cache, CachedEnv};
use vow_cli::commands::expand::written;
use vow_cli::load::load;
use vow_cli::statements::{read_all, Said};
use vow_cli::{parse_loaded, FIRST_USER_FILE};
use vow_core::Decl;
use vow_recheck::statement::Statements;

fn vow_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).expect("a directory").map(|e| e.expect("an entry").path()) {
        if e.is_dir() && !e.ends_with("target") {
            vow_files(&e, out);
        } else if e.extension().is_some_and(|x| x == "vow") {
            out.push(e);
        }
    }
}

fn files(dirs: &[&str]) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for d in dirs {
        vow_files(&root().join(d), &mut out);
    }
    out.sort();
    out
}

/// A form that the second reader does not know would silently make it look at less.
#[test]
fn every_statement_of_the_repository_is_read() {
    let mut bad = Vec::new();
    let all = files(&["std", "examples", "bench", "site"]);
    assert!(all.len() > 200, "{}", all.len());
    for path in all {
        let text = std::fs::read_to_string(&path).expect("reads");
        let mut s = Statements::default();
        s.read(0, &text);
        bad.extend(s.unread().iter().map(|u| format!("{}: `{}`: {}", path.display(), u.name, u.what)));
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// A directory for what was checked, which the tests of this file share while they run.
struct Results(PathBuf);

static USERS: Mutex<usize> = Mutex::new(0);

impl Results {
    fn new() -> Results {
        *USERS.lock().expect("no panic") += 1;
        Results(Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("statements-{}", std::process::id())))
    }

    fn checker(&self) -> CachedEnv {
        CachedEnv::new(Some(Cache::open(&self.0).expect("a directory for the cache")))
    }
}

impl Drop for Results {
    fn drop(&mut self) {
        let mut users = USERS.lock().unwrap_or_else(|e| e.into_inner());
        *users -= 1;
        if *users == 0 {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
}

/// The functions that are not compared in full, of the applications, the examples, the benchmarks, the site and what they import, and of the library
/// (in `what_expand_prints_says_the_same`). A new form of a body needs a rule in `crates/recheck/src/statement.rs` and what it calls.
const NOT_COMPARED: usize = 0;

/// Where there are programs with an error that somebody is shown or has to find, and parts of programs.
const WRONG_ON_PURPOSE: [&str; 4] = ["/examples/rejected/", "/bench/safety/", "/bench/agents/", "/site/programs/"];

/// Compares the bodies of the programs `all` and of what they import, each file once: the number of functions, those not compared in full, and what is wrong.
fn compare_all(all: &[PathBuf], shards: usize) -> (usize, Vec<String>, Vec<String>) {
    let results = Results::new();
    let seen = Mutex::new(HashSet::<String>::new());
    let study = |shard: usize| {
        let (mut bodies, mut open, mut bad) = (0, Vec::new(), Vec::new());
        for path in all.iter().skip(shard).step_by(shards) {
            let name = path.to_string_lossy();
            let parsed = parse_loaded(&load(&name, None, FIRST_USER_FILE).expect("loads"));
            if parsed.sources[FIRST_USER_FILE as usize..].iter().all(|s| seen.lock().expect("no panic").contains(&s.text)) {
                continue;
            }
            let mut checker = results.checker();
            let wrong =
                parsed.diags.iter().cloned().chain(parsed.decls.iter().flat_map(|(_, d)| checker.check_decl(d).err().unwrap_or_default()));
            if let Some(d) = wrong.collect::<Vec<_>>().first() {
                if !WRONG_ON_PURPOSE.iter().any(|w| name.replace('\\', "/").contains(w)) {
                    bad.push(format!("{name}: {}: {}", d.code, d.message));
                }
                continue;
            }
            // What a program with an error imports is left for the next one.
            let new: Vec<bool> = parsed.sources.iter().map(|s| seen.lock().expect("no panic").insert(s.text.clone())).collect();
            let env = checker.env();
            let texts = read_all(&parsed);
            for d in
                parsed.decls.iter().filter(|(_, d)| new[d.span().file as usize]).flat_map(|(_, d)| d.names()).filter_map(|n| env.decl(n))
            {
                bodies += d.fns().count();
                match texts.compare(d, &|n| env.decl(n)) {
                    Ok(unsure) => open.extend(unsure.iter().map(|u| format!("`{}`: {}", u.name, u.what))),
                    Err(wrong) => bad.extend(wrong.iter().map(|e| format!("{name}: {}: {}", e.code, e.message))),
                }
            }
        }
        (bodies, open, bad)
    };
    let found: Vec<_> = std::thread::scope(|s| {
        let threads: Vec<_> = (0..shards).map(|i| s.spawn(move || study(i))).collect();
        threads.into_iter().map(|t| t.join().expect("no panic")).collect()
    });
    let (mut bodies, mut open, mut bad) = (0, Vec::new(), Vec::new());
    for (n, o, b) in found {
        bodies += n;
        open.extend(o);
        bad.extend(b);
    }
    (bodies, open, bad)
}

/// Each function was compared with its text, and `NOT_COMPARED` of them not in full.
#[test]
fn every_body_of_the_repository_is_compared() {
    let mut all = files(&["apps", "examples", "bench", "site"]);
    // It shows an error.
    all.retain(|p| !p.ends_with("site/programs/sum.vow"));
    let (bodies, open, bad) = compare_all(&all, 4);
    println!("{bodies} functions compared, {} of them not in full", open.len());
    assert!(bad.is_empty(), "{}:\n{}", bad.len(), bad.join("\n"));
    assert!(bodies > 10_000, "{bodies}");
    assert_eq!(open.len(), NOT_COMPARED, "{}", open.join("\n"));
}

/// What a program with an error on purpose imports is compared with the next one that imports it.
#[test]
fn a_wrong_program_hides_nothing() {
    let dir = common::TempDir::new("hides");
    let at = dir.path("examples").join("rejected");
    std::fs::create_dir_all(&at).expect("a directory");
    let files = [
        ("a.vow", "import \"shared.vow\";\nproc main() { print_line(twice(\"a\")); }\n"),
        ("b.vow", "import \"shared.vow\";\nproc main() { print_line(twice(2)); }\n"),
        ("shared.vow", "fn twice(n: i64) -> i64 { n +% n }\n"),
    ];
    let all = files.map(|(name, text)| {
        std::fs::write(at.join(name), text).expect("write");
        at.join(name)
    });
    // `main` of `b.vow` and `twice`. The library is compared, too, with the first program that checks.
    let of_library = compare_all(&all[2..], 1).0 - 1;
    assert_eq!(compare_all(&all, 1), (of_library + 2, vec![], vec![]));
}

/// A fault at a place of an example that is computed is told of, or the second checker refuses the term.
#[test]
fn faults_in_the_examples_are_told_of() {
    let all = files(&["examples"]);
    let results = Results::new();
    let shards = 4;
    let study = |shard: usize| {
        let (mut made, mut kept, mut bad) = ([0; faults::KINDS.len()], 0, Vec::new());
        let mut random = faults::Random(0x9E37_79B9_7F4A_7C15 ^ shard as u64);
        for path in all.iter().skip(shard).step_by(shards) {
            let parsed = parse_loaded(&load(&path.to_string_lossy(), None, FIRST_USER_FILE).expect("loads"));
            let mut checker = results.checker();
            let checked: Result<Vec<Decl>, _> = parsed.decls.iter().map(|(_, d)| checker.check_decl(d)).collect();
            let Ok(checked) = checked else { continue };
            let env = checker.env();
            let texts = read_all(&parsed);
            let names: Vec<_> = parsed.decls.iter().flat_map(|(_, d)| d.names()).cloned().collect();
            let faults = faults::Faults::new(env, &names);
            let mut second = vow_recheck::Rechecker::new();
            for ((user, _), d) in parsed.decls.iter().zip(&checked) {
                let functions = d.names().filter_map(|n| env.decl(n)).filter_map(|d| if let Decl::Fn(f) = d { Some(f) } else { None });
                for f in functions.filter(|f| *user && !matches!(*f.ret, vow_core::Term::Eq { .. })) {
                    for round in 0..3 * faults::KINDS.len() {
                        let kind = round % faults::KINDS.len();
                        let Some(new) = faults.one(f, kind, &mut random).map(Decl::Fn) else { continue };
                        made[kind] += 1;
                        if texts.compare(&new, &|n| env.decl(n)).is_err() {
                            continue;
                        }
                        kept += 1;
                        if second.clone().add(&new).is_ok() {
                            let params: Vec<_> = f.params.iter().map(|p| p.name.clone()).collect();
                            let [old, new] = [&f.body, &terms::body(&new)].map(|t| vow_kernel::pretty(t, &params));
                            bad.push(format!("{}, `{}`:\n{old}\n  is\n{new}", faults::KINDS[kind], f.name));
                        }
                    }
                }
                second.assume(d).expect("checked");
            }
        }
        (made, kept, bad)
    };
    let found: Vec<_> = std::thread::scope(|s| {
        let threads: Vec<_> = (0..shards).map(|i| s.spawn(move || study(i))).collect();
        threads.into_iter().map(|t| t.join().expect("no panic")).collect()
    });
    for (kind, what) in faults::KINDS.iter().enumerate() {
        let made: usize = found.iter().map(|f| f.0[kind]).sum();
        println!("{what}: {made}");
        assert!(made > 10, "{what}: {made}");
    }
    let bad: Vec<&str> = found.iter().flat_map(|f| &f.2).map(String::as_str).collect();
    println!("{} are left to the second checker, {} of them accepted", found.iter().map(|f| f.1).sum::<usize>(), bad.len());
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// The statement of each declaration that `vow expand` prints in full, put where the short one is, is the
/// one that was checked.
#[test]
fn what_expand_prints_says_the_same() {
    let all = files(&["std"]);
    let shards = 4;
    let results = Results::new();
    let checker = || results.checker();
    let study = |shard: usize| {
        let (mut compared, mut open, mut bad) = (0, Vec::new(), Vec::new());
        for path in all.iter().skip(shard).step_by(shards) {
            let name = path.to_string_lossy();
            let loaded = load(&name, None, FIRST_USER_FILE).expect("loads");
            let parsed = parse_loaded(&loaded);
            let Ok(expanded) = written(&loaded, &name, || Box::new(checker())) else { continue };
            let text = &parsed.sources[FIRST_USER_FILE as usize].text.clone();
            let (mut short, mut full) = (Statements::default(), Statements::default());
            short.read(0, text);
            full.read(0, &expanded);
            let names: Vec<&str> = parsed.decls.iter().flat_map(|(_, d)| d.names()).map(|n| &**n).collect();
            let places = names.iter().filter_map(|n| Some((short.written(n)?, full.written(n)?)));
            let mut places: Vec<_> = places.map(|(s, f)| (s.start as usize..s.end as usize, f.start as usize..f.end as usize)).collect();
            if places.is_empty() {
                continue;
            }
            compared += places.len();
            places.sort_by_key(|p| std::cmp::Reverse(p.0.start));
            let mut other = text.clone();
            for (s, f) in places {
                other.replace_range(s, &expanded[f]);
            }
            let mut checker = checker();
            if parsed.decls.iter().any(|(_, d)| checker.check_decl(d).is_err()) {
                continue;
            }
            let env = checker.env();
            let mut parsed = parsed;
            parsed.sources[FIRST_USER_FILE as usize].text = other;
            // It is a file of the library with another text, and may declare what a program may not.
            parsed.files.iter_mut().for_each(|(_, user)| *user = false);
            let statements = read_all(&parsed);
            for (_, d) in parsed.decls.iter().filter(|(_, d)| d.span().file == FIRST_USER_FILE) {
                let Some(d) = env.decl(d.name()) else { continue };
                match statements.compare(d, &|n| env.decl(n)) {
                    Ok(unsure) => open.extend(unsure.iter().map(|u| format!("`{}`: {}", u.name, u.what))),
                    Err(wrong) => bad.extend(wrong.iter().map(|e| format!("{name}: {}: {}", e.code, e.message))),
                }
            }
        }
        (compared, open, bad)
    };
    let found: Vec<_> = std::thread::scope(|s| {
        let threads: Vec<_> = (0..shards).map(|i| s.spawn(move || study(i))).collect();
        threads.into_iter().map(|t| t.join().expect("no panic")).collect()
    });
    let compared: usize = found.iter().map(|f| f.0).sum();
    let open: Vec<&str> = found.iter().flat_map(|f| &f.1).map(String::as_str).collect();
    let bad: Vec<&String> = found.iter().flat_map(|f| &f.2).collect();
    println!("{compared} declarations of the library compared, {} of them not in full", open.len());
    assert_eq!(open.len(), NOT_COMPARED, "{}", open.join("\n"));
    assert!(compared > 1000, "{compared}");
    assert!(bad.is_empty(), "{} of {compared}:\n{}", bad.len(), bad.iter().map(|b| b.as_str()).collect::<Vec<_>>().join("\n"));
}

fn said(text: &str, recheck: bool) -> (Said, Vec<String>) {
    let c = vow_cli::check_program(vow_cli::new_checker(true, recheck), "p.vow", text);
    (c.said, c.diags.iter().map(|d| format!("{}: {}", d.code, d.message)).collect())
}

#[test]
fn check_tells_the_exports_in_their_own_words() {
    let text = "// The host calls this.\nexport fn area(w: i64, // in metres\n    h: i64) -> i64 { w * h }\nproc main() { io.print_i64(area(2, 3)); }\n";
    let (with, diags) = said(text, true);
    assert_eq!(diags, Vec::<String>::new());
    assert_eq!(with.exports, [("area".to_string(), "export fn area(w: i64, h: i64) -> i64".to_string())]);
    assert_eq!(with.unread, []);
    assert_eq!(said(text, false), (Said::default(), Vec::new()));
}

/// It is not taken for equal: `vow check` names it.
#[test]
fn a_statement_that_is_not_read_is_named() {
    let text = "fn f(ghost h: Eq(Str, $\"a{1}\", $\"a{1}\")) -> i64 { 1 }\nproc main() { }\n";
    let (said, diags) = said(text, true);
    assert_eq!(diags, Vec::<String>::new());
    assert_eq!(said.unread.iter().map(|u| u.0.as_str()).collect::<Vec<_>>(), ["f"]);
}

/// What a `derive` of the program makes is compared with its text, too, and options do not keep a type from it.
#[test]
fn types_with_options_and_what_a_derive_makes_are_read() {
    let text = "import \"std/cli.vow\";\ntype Way : Own { way(n: i64 @short(\"n\") @default(3), to: Str) where 0 < n } @version(\"1\") derive (free, cli)\nproc main() { }\n";
    let (said, diags) = said(text, true);
    assert_eq!(diags, Vec::<String>::new());
    assert_eq!(said.unread, []);
}

/// A statement can be as long as it likes: only an expression that is too deep is not read.
#[test]
fn a_long_statement_is_compared() {
    let sum = vec!["x"; 900].join(" + ");
    let facts: String = (0..30).map(|i| format!(", p{i}: {sum} <= {i} || {i} < {sum}")).collect();
    let text = format!("fn f(x: i64) -> i64 where {} {{ x }}\nproc main() {{ }}\n", &facts[2..]);
    let (said, diags) = said(&text, true);
    assert_eq!(diags, Vec::<String>::new());
    assert_eq!(said.unread, []);
}
