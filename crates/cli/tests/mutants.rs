//! The two ownership checkers against each other, and both against what programs do: functions of the library,
//! the examples and the benchmarks are changed at random (a `free` left out, a use repeated, a statement moved
//! into a loop, two arms swapped, calls made at the same time, ..). For each change that still has the right types
//! `vow-linear` and `crates/recheck/src/own.rs` have to say the same. What both accept is run in the reference
//! interpreter with a watch on the heap: it touches and frees only what is allocated, and leaves nothing behind.
//!
//! `VOW_MUTANTS=200 cargo test -p vow-cli --test mutants -- --nocapture` makes 200 changes of each function instead
//! of a few in all, for as long as `VOW_MUTANT_SECONDS` says; `VOW_SEED` chooses others, and
//! `VOW_MUTANTS_OF=examples/bank` takes the programs whose path has this in it.

mod common;
#[path = "mutants/terms.rs"]
mod terms;

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use common::root;
use terms::{mutate, Rng, OPERATORS};
use vow_backend::{Exit, Interpreter};
use vow_cli::load::load;
use vow_cli::{parse_loaded, FIRST_USER_FILE};
use vow_core::{Decl, FnDecl, Name, RecDecl};
use vow_kernel::Env;
use vow_recheck::Rechecker;

/// What is asked for in the environment.
struct Wanted {
    /// Changes of each function, or how many in all if that is 0.
    each: usize,
    seconds: u64,
    seed: u64,
    of: String,
}

fn wanted() -> Wanted {
    let get = |name: &str| std::env::var(name).ok();
    let number = |name: &str| get(name).and_then(|n| n.parse::<u64>().ok());
    Wanted {
        each: number("VOW_MUTANTS").unwrap_or(0) as usize,
        seconds: number("VOW_MUTANT_SECONDS").unwrap_or(40),
        seed: number("VOW_SEED").unwrap_or(1),
        of: get("VOW_MUTANTS_OF").unwrap_or_default(),
    }
}

/// The calls that the interpreter makes for one program at most.
const FUEL: u64 = 200_000;

/// The fewest changes with the right types that a run without other wishes looks at.
const ENOUGH: usize = 300;

#[derive(Default)]
struct Found {
    /// By the operator: changes that were made, that have the right types, that both accept, that ran.
    counts: BTreeMap<&'static str, [usize; 4]>,
    /// How often the checkers gave these two codes.
    codes: BTreeMap<(String, String), usize>,
    wrong: Vec<String>,
    /// Programs that ran unchanged, so that their changes ran, too.
    ran: usize,
    /// The time was over before everything was looked at.
    cut: bool,
}

impl Found {
    fn add(&mut self, other: Found) {
        for (k, v) in other.counts {
            let c = self.counts.entry(k).or_default();
            (0..4).for_each(|i| c[i] += v[i]);
        }
        for (k, v) in other.codes {
            *self.codes.entry(k).or_default() += v;
        }
        self.wrong.extend(other.wrong);
        self.ran += other.ran;
        self.cut |= other.cut;
    }
}

fn vow_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir).expect("a directory").map(|e| e.expect("an entry").path()).collect();
    entries.sort();
    for e in entries {
        if e.is_dir() {
            vow_files(&e, out);
        } else if e.extension().is_some_and(|x| x == "vow") {
            out.push(e);
        }
    }
}

/// The programs: one that imports the whole library, and every file with a program of its own.
fn programs() -> Vec<(String, Option<String>)> {
    let mut modules = Vec::new();
    vow_files(&root().join("std"), &mut modules);
    let mut all = String::new();
    for m in modules {
        let path = m.strip_prefix(root()).expect("in the repository").display().to_string();
        // Two that every program has.
        if path != "std/std.vow" && path != "std/builtins.vow" {
            all.push_str(&format!("import \"{path}\";\n"));
        }
    }
    let mut out = vec![("std".to_string(), Some(all))];
    let mut files = Vec::new();
    for dir in ["crates/cli/tests/mutants", "crates/cli/tests/programs", "examples", "bench"] {
        vow_files(&root().join(dir), &mut files);
    }
    out.extend(files.into_iter().map(|f| (f.display().to_string(), None)));
    // The programs of the short forms are strings in their test.
    let short = include_str!("short.rs").split("r#\"").skip(1).filter_map(|s| s.split("\"#").next());
    let programs = short.filter(|s| s.contains("proc main()")).zip(1..);
    out.extend(programs.map(|(text, n)| (format!("crates/cli/tests/short.rs, program {n}"), Some(text.to_string()))));
    out
}

/// One way to end up with a changed declaration.
struct Mutant {
    decl: Decl,
    operator: &'static str,
}

fn change(rng: &mut Rng, d: &Decl) -> Option<Mutant> {
    let operator = OPERATORS[rng.below(OPERATORS.len())];
    // Now and then a second one, which may undo the harm of the first.
    let second = (rng.below(3) == 0).then(|| OPERATORS[rng.below(OPERATORS.len())]);
    let mut both = |f: &FnDecl| {
        let f = mutate(rng, f, operator)?;
        Some(second.and_then(|op| mutate(rng, &f, op)).unwrap_or(f))
    };
    let decl = match d {
        Decl::Fn(f) => Decl::Fn(both(f)?),
        Decl::Rec(r) => Decl::Rec(RecDecl { first: both(&r.first)?, ..r.clone() }),
        _ => return None,
    };
    Some(Mutant { decl, operator })
}

fn show(d: &Decl) -> String {
    let mut out = String::new();
    for f in d.fns() {
        let names: Vec<Name> = f.params.iter().map(|p| p.name.clone()).collect();
        out.push_str(&format!("{:?} {}(", f.kind, f.name));
        for p in &f.params {
            out.push_str(&format!("{:?} {}, ", p.mult, p.name));
        }
        out.push_str(&format!(")\n{}\n", vow_kernel::pretty(&f.body, &names)));
    }
    out.chars().take(4000).collect()
}

/// Runs the program in `env`: what is wrong with how it uses the heap, or how it ended.
fn run(env: &Env) -> Result<bool, String> {
    let Ok(program) = vow_lower::lower(env) else { return Ok(false) };
    let mut it = Interpreter::new(&program).map_err(|e| format!("{e:?}"))?;
    it.set_fuel(FUEL);
    it.set_max_memory(32 << 20);
    it.watch_heap();
    match it.run_main() {
        Ok(Exit::Return(_)) => match it.live_blocks() {
            Some(0) | None => Ok(true),
            Some(n) => Err(format!("{n} blocks are left")),
        },
        Ok(Exit::Abort(_)) => Ok(false),
        Err(e) => {
            let e = format!("{e:?}");
            // Threads that wait for each other are no mistake with the heap, and no checker says that there are none.
            match ["out of fuel", "too deep", "every thread waits for another one"].iter().any(|w| e.contains(w)) {
                true => Ok(false),
                false => Err(e),
            }
        }
    }
}

/// The part `shard` of `shards` of the work.
fn study(shard: usize, shards: usize, w: &Wanted, until: Instant) -> Found {
    let mut found = Found::default();
    // On a busy machine it goes on until there are enough changes with the right types to say something.
    let least = if w.each == 0 && w.of.is_empty() { ENOUGH / shards + 1 } else { 0 };
    let over = |found: &Found| Instant::now() >= until && found.counts.values().map(|c| c[1]).sum::<usize>() >= least;
    let mut rng = Rng(w.seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (shard as u64 + 1));
    // The library as the kernel gave it back, so that it is checked once for all programs.
    let mut library: HashMap<Name, Decl> = HashMap::new();
    for (number, (path, text)) in programs().into_iter().enumerate() {
        let whole = number == 0;
        if (!whole && number % shards != shard) || !path.contains(&w.of) {
            continue;
        }
        if over(&found) {
            found.cut = true;
            break;
        }
        let Ok(loaded) = load(&path, text, FIRST_USER_FILE) else { continue };
        let parsed = parse_loaded(&loaded);
        if !parsed.diags.is_empty() {
            continue;
        }
        let mut env = Env::new().with_ownership_aside();
        // The environment before each declaration, and what the kernel made of the declaration.
        let mut made: Vec<Decl> = Vec::new();
        let ok = parsed.decls.iter().all(|(user, d)| {
            let known = if *user { None } else { library.get(d.name()) };
            let e = match known {
                Some(e) => env.assume_decl(e).is_ok().then(|| e.clone()),
                None => env.check_decl(d).ok(),
            };
            let fine = env.take_ownership().is_empty();
            match e {
                Some(e) if fine => {
                    if !user {
                        library.entry(d.name().clone()).or_insert_with(|| e.clone());
                    }
                    made.push(e);
                    true
                }
                _ => false,
            }
        });
        // A program that is wrong on purpose.
        if !ok {
            continue;
        }
        let runs = !whole && matches!(run(&env), Ok(true));
        found.ran += usize::from(runs);
        let mut env = Env::new().with_ownership_aside();
        let mut second = Rechecker::new();
        let each = match (w.each, whole) {
            (0, true) => 1,
            (0, false) => 3,
            (n, _) => n,
        };
        for (i, ((user, d), e)) in parsed.decls.iter().zip(&made).enumerate() {
            if (whole && i % shards == shard) || (!whole && *user) {
                for _ in 0..each {
                    if over(&found) {
                        found.cut = true;
                        return found;
                    }
                    if let Some(m) = change(&mut rng, d) {
                        let rest = runs.then(|| (&parsed.decls[i + 1..], &made[i + 1..]));
                        compare(&mut found, &path, m, &env, &second, rest);
                    }
                }
            }
            env.assume_decl(e).expect("it was accepted");
            second.assume(e).expect("it was accepted");
        }
    }
    found
}

/// The declarations after the changed one: as they were parsed, each with whether it is the user's, and as they were checked.
type Rest<'a> = (&'a [(bool, Decl)], &'a [Decl]);

fn compare(found: &mut Found, path: &str, m: Mutant, env: &Env, second: &Rechecker, rest: Option<Rest>) {
    let counts = found.counts.entry(m.operator).or_default();
    counts[0] += 1;
    let mut env = env.clone();
    let checked = env.check_decl(&m.decl);
    let first = env.take_ownership();
    let Ok(elaborated) = checked else { return };
    counts[1] += 1;
    let said = second.clone().add(&elaborated);
    let a = first.first().map_or("ok", |d| d.code);
    let b = said.as_ref().err().map_or("ok", |d| d[0].code);
    // It gave up, which is no opinion.
    if b == "E2690" || b == "E2691" {
        return;
    }
    *found.codes.entry((a.to_string(), b.to_string())).or_default() += 1;
    // The marks of `par let` and `spawn` are looked at with the types there.
    let own = b == "ok" || b.starts_with("E41") || b == "E2538";
    let wrong = |what: String| format!("{path}: `{}`, {}: {what}\n{}", m.decl.name(), m.operator, show(&elaborated));
    if (a == "ok") != (b == "ok") || !own {
        let why = |d: Option<&vow_core::Diag>| d.map_or("ok".to_string(), |d| format!("{} {} {}", d.code, d.message, d.notes.join("; ")));
        found.wrong.push(wrong(format!("the first says {}, the second {}", why(first.first()), why(said.err().as_ref().map(|d| &d[0])))));
        return;
    }
    if a != "ok" {
        return;
    }
    counts[2] += 1;
    let Some((parsed, made)) = rest else { return };
    // What comes after it may say something about it, so it is checked again.
    let fits = parsed.iter().zip(made).all(|((user, d), e)| if *user { env.check_decl(d).is_ok() } else { env.assume_decl(e).is_ok() });
    if !fits || !env.take_ownership().is_empty() {
        return;
    }
    match run(&env) {
        Ok(ended) => counts[3] += usize::from(ended),
        Err(e) => found.wrong.push(wrong(format!("both accept it, and when it runs: {e}"))),
    }
}

#[test]
fn both_checkers_and_the_heap_agree_on_changed_programs() {
    let w = wanted();
    let until = Instant::now() + Duration::from_secs(w.seconds);
    let shards = std::thread::available_parallelism().map_or(2, |n| n.get()).clamp(1, 3);
    let mut found = Found::default();
    std::thread::scope(|s| {
        let parts: Vec<_> = (0..shards)
            .map(|i| {
                s.spawn({
                    let w = &w;
                    move || study_on_big_stack(i, shards, w, until)
                })
            })
            .collect();
        for p in parts {
            found.add(p.join().expect("a part of the work"));
        }
    });
    let sum = |i: usize| found.counts.values().map(|c| c[i]).sum::<usize>();
    println!("{:>8} {:>8} {:>8} {:>8}", "made", "typed", "accepted", "ran");
    for (op, c) in &found.counts {
        println!("{:>8} {:>8} {:>8} {:>8}  {op}", c[0], c[1], c[2], c[3]);
    }
    println!("{:>8} {:>8} {:>8} {:>8}  in all; {} programs run; cut short: {}", sum(0), sum(1), sum(2), sum(3), found.ran, found.cut);
    for ((a, b), n) in &found.codes {
        println!("{n:>8}  {a} {b}");
    }
    assert!(
        found.wrong.is_empty(),
        "{} differences:\n\n{}",
        found.wrong.len(),
        found.wrong.iter().take(12).cloned().collect::<Vec<_>>().join("\n\n")
    );
    assert!(w.each != 0 || !w.of.is_empty() || sum(1) >= ENOUGH, "too few changes have the right types: {}", sum(1));
}

/// Rule 9 sees one declaration, so `check` accepts a call that gives back the function it was given, with
/// what that borrows. No program does it: a call returns no function when it runs.
#[test]
fn a_function_that_borrows_does_not_come_back_from_a_call() {
    let src = "fn idt(ghost T: Type, x: T) -> T { x }\n\
               fn f(s: Str) -> i64 { let g = idt((x: i64) -> i64, fn(x: i64) => x + Str.len(s)); Str.drop(s); g(1) }\n\
               proc main() -> i64 { f(\"text\") }\n";
    let loaded = load("kept.vow", Some(src.into()), FIRST_USER_FILE).expect("loads");
    let mut env = Env::new();
    for (_, d) in parse_loaded(&loaded).decls {
        env.check_decl(&d).unwrap_or_else(|e| panic!("{e:?}"));
    }
    let e = vow_lower::lower(&env).expect_err("it is not built");
    assert_eq!(e[0].code, "E3003", "{e:?}");
}

/// The comparison above believes the watch on the heap, so it has to see what goes wrong.
#[test]
fn the_watch_on_the_heap_sees_each_mistake() {
    let verdict = |body: &str| {
        let src = format!("import \"std/chan.vow\";\nproc main() -> i64 {{ let s = Str.concat(\"ab\", \"cd\"); {body} }}");
        vow_kernel::with_big_stack(|| {
            let loaded = load("watched.vow", Some(src), FIRST_USER_FILE).expect("loads");
            let mut env = Env::new().with_ownership_aside();
            for (_, d) in parse_loaded(&loaded).decls {
                env.check_decl(&d).unwrap_or_else(|e| panic!("{e:?}"));
            }
            run(&env)
        })
    };
    let refused = |body: &str, with: &str| {
        let e = verdict(body).expect_err(body);
        assert!(e.contains(with), "{body}: {e}");
    };
    assert_eq!(verdict("let n = Str.len(s); Str.drop(s); n"), Ok(true));
    refused("Str.drop(s); Str.drop(s); 0", "frees");
    refused("Str.drop(s); Str.len(s)", "touches");
    refused("Str.len(s)", "blocks are left");
    // It waits for ever: what it did before that counts, and nothing else.
    let waits = "match chan.new(i64, 1) { ends(out, back) => { let got = chan.recv(back); chan.close(out); chan.drop(back); match got { got(n) => n, closed => 0 } } }";
    assert_eq!(verdict(&format!("Str.drop(s); {waits}")), Ok(false));
    refused(&format!("Str.drop(s); Str.drop(s); {waits}"), "frees");
}

fn study_on_big_stack(shard: usize, shards: usize, w: &Wanted, until: Instant) -> Found {
    vow_kernel::with_big_stack(|| study(shard, shards, w, until))
}
