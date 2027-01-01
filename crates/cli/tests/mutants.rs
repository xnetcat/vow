//! The two ownership checkers against each other, and both against what programs do: functions of the library,
//! the examples and the benchmarks are changed at random (a `free` left out, a use repeated, a statement moved
//! into a loop, two arms swapped, calls made at the same time, ..). For each change that still has the right types
//! `vow-linear` and `crates/recheck/src/own.rs` have to say the same. What both accept is run in the reference
//! interpreter with a watch on the heap: it touches and frees only what is allocated, and leaves nothing behind.
//!
//! One change is made everywhere it can be and has no time limit: a new value is given as a view, which must not have a block
//! that nobody frees. `FRESH` compares both checkers with what the generator does for each kind of type.
//!
//! `VOW_MUTANTS=200 cargo test -p vow-cli --test mutants -- --nocapture` makes 200 changes of each function instead
//! of a few in all, for as long as `VOW_MUTANT_SECONDS` says; `VOW_SEED` chooses others, and
//! `VOW_MUTANTS_OF=examples/bank` takes the programs whose path has this in it.

mod common;
#[path = "mutants/terms.rs"]
mod terms;

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

use common::root;
use terms::{mutate, Rng, OPERATORS};
use vow_backend::{Exit, Interpreter};
use vow_cli::load::load;
use vow_cli::{parse_loaded, FIRST_USER_FILE, STD_MODULES};
use vow_core::{DataDecl, Decl, FnDecl, FnKind, Mult, Name, Param, RecDecl, Sort, Span, Term, TermRef};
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
    // Not every file of it: the parts of a window are modules for the library alone.
    let all = STD_MODULES.iter().map(|(name, _)| format!("import \"std/{name}\";\n")).collect();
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

/// A declaration of a program, with the environments of both checkers before it.
struct Place<'a> {
    path: &'a str,
    /// It is one of the program that imports the whole library.
    whole: bool,
    decl: &'a Decl,
    /// What the kernel made of it.
    made: &'a Decl,
    env: &'a Env,
    second: &'a Rechecker,
    /// What comes after it, if the unchanged program ran.
    rest: Option<Rest<'a>>,
}

/// Calls `each` for the part `shard` of `shards` of all declarations until it says that this is enough. `ran`, if the
/// unchanged programs are run, counts those that ended well.
fn declarations(shard: usize, shards: usize, of: &str, mut ran: Option<&mut usize>, each: &mut dyn FnMut(Place) -> bool) {
    // The library as the kernel gave it back, so that it is checked once for all programs.
    let mut library: HashMap<Name, Decl> = HashMap::new();
    for (number, (path, text)) in programs().into_iter().enumerate() {
        let whole = number == 0;
        if (!whole && number % shards != shard) || !path.contains(of) {
            continue;
        }
        // Some programs are wrong on purpose. The library is not, and without it most of what is looked at would be missing.
        let Ok(loaded) = load(&path, text, FIRST_USER_FILE) else {
            assert!(!whole, "the library does not load");
            continue;
        };
        assert!(!whole || loaded.diags.is_empty(), "the library: {:?}", loaded.diags);
        let parsed = parse_loaded(&loaded);
        if !parsed.diags.is_empty() {
            assert!(!whole, "the library: {:?}", parsed.diags);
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
        if !ok {
            assert!(!whole, "the library is not accepted");
            continue;
        }
        let runs = !whole && ran.is_some() && matches!(run(&env), Ok(true));
        if let Some(n) = &mut ran {
            **n += usize::from(runs);
        }
        let mut env = Env::new().with_ownership_aside();
        let mut second = Rechecker::new();
        for (i, ((user, decl), e)) in parsed.decls.iter().zip(&made).enumerate() {
            if (whole && i % shards == shard) || (!whole && *user) {
                let rest = runs.then(|| (&parsed.decls[i + 1..], &made[i + 1..]));
                if !each(Place { path: &path, whole, decl, made: e, env: &env, second: &second, rest }) {
                    return;
                }
            }
            env.assume_decl(e).expect("it was accepted");
            second.assume(e).expect("it was accepted");
        }
    }
}

/// The part `shard` of `shards` of the work.
fn study(shard: usize, shards: usize, w: &Wanted) -> Found {
    let until = Instant::now() + Duration::from_secs(w.seconds);
    let mut found = Found::default();
    // On a busy machine it goes on until there are enough changes with the right types to say something.
    let least = if w.each == 0 && w.of.is_empty() { ENOUGH / shards + 1 } else { 0 };
    let over = |found: &Found| Instant::now() >= until && found.counts.values().map(|c| c[1]).sum::<usize>() >= least;
    let mut rng = Rng(w.seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (shard as u64 + 1));
    let mut ran = 0;
    declarations(shard, shards, &w.of, Some(&mut ran), &mut |at| {
        let each = match (w.each, at.whole) {
            (0, true) => 1,
            (0, false) => 3,
            (n, _) => n,
        };
        for _ in 0..each {
            if over(&found) {
                found.cut = true;
                return false;
            }
            if let Some(m) = change(&mut rng, at.decl) {
                compare(&mut found, at.path, m, at.env, at.second, at.rest);
            }
        }
        true
    });
    found.ran = ran;
    found
}

/// The declarations after the changed one: as they were parsed, each with whether it is the user's, and as they were checked.
type Rest<'a> = (&'a [(bool, Decl)], &'a [Decl]);

/// `d` with each of its functions giving its result as a view: of what it borrows, of each of these alone, and of all that
/// it takes, which it then only borrows. `made` is what the kernel made of `d`, and knows which parameters are owned.
fn lent(d: &Decl, made: &Decl) -> Vec<Mutant> {
    let ways = |f: &FnDecl| {
        let known = made.fns().find(|m| m.name == f.name).expect("the same functions");
        let refs = |f: &FnDecl| (0..).zip(&f.params).filter(|(_, p)| p.mult == Mult::Ref).map(|(i, _)| i).collect::<Vec<u32>>();
        let mut out = Vec::new();
        let (all, mut borrowing) = (refs(f), f.clone());
        let owned = borrowing.params.iter_mut().zip(&known.params).filter(|(_, k)| k.mult == Mult::Linear);
        owned.for_each(|(p, _)| p.mult = Mult::Ref);
        if f.lends.is_none() {
            out.extend((all.len() > 1).then(|| all.clone()).into_iter().chain(all.iter().map(|i| vec![*i])).map(|l| (f.clone(), l)));
        }
        let taken = refs(&borrowing);
        if taken.len() > all.len() {
            out.push((borrowing, taken));
        }
        // The host gets no view, which the parser says (`E2550`).
        out.into_iter().map(|(f, l)| FnDecl { lends: Some(l), export: false, ..f }).collect::<Vec<_>>()
    };
    let decls: Vec<Decl> = match d {
        Decl::Fn(f) => ways(f).into_iter().map(Decl::Fn).collect(),
        Decl::Rec(r) => {
            let first = ways(&r.first).into_iter().map(|first| RecDecl { first, ..r.clone() });
            let rest = r.rest.iter().enumerate().flat_map(|(i, f)| ways(f).into_iter().map(move |f| (i, f)));
            let rest = rest.map(|(i, f)| {
                let mut r = r.clone();
                r.rest[i] = f;
                r
            });
            first.chain(rest).map(Decl::Rec).collect()
        }
        _ => Vec::new(),
    };
    decls.into_iter().map(|decl| Mutant { decl, operator: "lend the result" }).collect()
}

/// For each constructor of `d` a function that puts a view together with it, from what it borrows and one text more.
fn assembled(d: &DataDecl) -> Vec<Mutant> {
    let node = |t: Term| std::rc::Rc::new(t);
    let global = |name: String| node(Term::Global { name: name.as_str().into(), span: Span::NONE });
    // The first `n` of `depth` variables in scope as arguments.
    let applied = |f: TermRef, n: usize, depth: usize| {
        (0..n).fold(f, |fun, i| {
            let arg = node(Term::Var { idx: (depth - 1 - i) as u32, span: Span::NONE });
            node(Term::App { fun, arg, span: Span::NONE })
        })
    };
    let one = |c: &vow_core::CtorDecl| {
        let mut params: Vec<Param> = d.params.iter().map(|p| Param { mult: Mult::Ghost, ..p.clone() }).collect();
        let lent = |m: Mult| if m == Mult::Linear { Mult::Ref } else { m };
        params.extend(c.fields.iter().map(|f| Param { mult: lent(f.mult), ..f.clone() }));
        params.push(Param { mult: Mult::Ref, name: "of".into(), ty: global("Str".into()), span: Span::NONE });
        let (n, all) = (params.len(), params.len() - 1);
        Mutant {
            operator: "a new value as a view",
            decl: Decl::Fn(FnDecl {
                assumes: Vec::new(),
                limits: Vec::new(),
                kind: FnKind::Total,
                name: "assembled".into(),
                lends: Some((0..).zip(&params).filter(|(_, p)| p.mult == Mult::Ref).map(|(i, _)| i).collect()),
                params,
                ret: applied(global(d.name.to_string()), d.params.len(), n),
                body: applied(global(format!("{}.{}", d.name, c.name)), all, n),
                export: false,
                compile: false,
                constant: false,
                member: None,
                decreases: None,
                ends: vow_core::Ends::Unsaid,
                span: Span::NONE,
            }),
        }
    };
    d.ctors.iter().map(one).collect()
}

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
    let own = b == "ok" || b.starts_with("E41") || b == "E2538" || b == "E2560";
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

/// How many parts of the work run at the same time, over all tests: each has the whole library for itself, which takes a gigabyte.
const AT_ONCE: usize = 3;
static FREE: (Mutex<usize>, Condvar) = (Mutex::new(AT_ONCE), Condvar::new());

/// The right to run a part of the work.
struct Turn;

impl Turn {
    fn take() -> Turn {
        let mut free = FREE.1.wait_while(FREE.0.lock().expect("nothing fails with it"), |n| *n == 0).expect("nothing fails with it");
        *free -= 1;
        Turn
    }
}

impl Drop for Turn {
    fn drop(&mut self) {
        *FREE.0.lock().expect("nothing fails with it") += 1;
        FREE.1.notify_one();
    }
}

/// Runs `part` with the number of each part of the work, each when it has a turn, and adds up what they find.
fn in_parts(part: impl Fn(usize, usize) -> Found + Sync) -> Found {
    let shards = std::thread::available_parallelism().map_or(2, |n| n.get()).clamp(1, AT_ONCE);
    let mut found = Found::default();
    std::thread::scope(|s| {
        let part = &part;
        let run = move |i| {
            let _turn = Turn::take();
            vow_kernel::with_big_stack(|| part(i, shards))
        };
        let parts: Vec<_> = (0..shards).map(|i| s.spawn(move || run(i))).collect();
        for p in parts {
            found.add(p.join().expect("a part of the work"));
        }
    });
    found
}

impl Found {
    fn sum(&self, i: usize) -> usize {
        self.counts.values().map(|c| c[i]).sum()
    }

    /// Prints the numbers, and fails if the checkers did not say the same everywhere.
    fn report(&self) {
        println!("{:>8} {:>8} {:>8} {:>8}", "made", "typed", "accepted", "ran");
        for (op, c) in &self.counts {
            println!("{:>8} {:>8} {:>8} {:>8}  {op}", c[0], c[1], c[2], c[3]);
        }
        let [made, typed, accepted, ran] = [0, 1, 2, 3].map(|i| self.sum(i));
        println!("{made:>8} {typed:>8} {accepted:>8} {ran:>8}  in all; {} programs run; cut short: {}", self.ran, self.cut);
        for ((a, b), n) in &self.codes {
            println!("{n:>8}  {a} {b}");
        }
        let first = self.wrong.iter().take(12).cloned().collect::<Vec<_>>().join("\n\n");
        assert!(self.wrong.is_empty(), "{} differences:\n\n{first}", self.wrong.len());
    }
}

#[test]
fn both_checkers_and_the_heap_agree_on_changed_programs() {
    let w = wanted();
    let found = in_parts(|i, shards| study(i, shards, &w));
    found.report();
    assert!(w.each != 0 || !w.of.is_empty() || found.sum(1) >= ENOUGH, "too few changes have the right types: {}", found.sum(1));
}

/// Every function gives its result as a view, and every constructor puts one together. There is no time limit: whether a
/// new value has a block that nobody frees must not depend on the speed of the machine.
#[test]
fn both_checkers_agree_on_every_new_value_given_as_a_view() {
    let found = in_parts(|shard, shards| {
        let mut found = Found::default();
        declarations(shard, shards, "", None, &mut |at| {
            let (mut env, mut second) = (at.env.clone(), at.second.clone());
            let changed = match at.made {
                Decl::Data(d) if d.sort == Sort::Own => {
                    env.assume_decl(at.made).expect("it was accepted");
                    second.assume(at.made).expect("it was accepted");
                    assembled(d)
                }
                made => lent(at.decl, made),
            };
            changed.into_iter().for_each(|m| compare(&mut found, at.path, m, &env, &second, None));
            true
        });
        found
    });
    found.report();
    for (op, c) in &found.counts {
        assert!(c[1] >= 100 && c[2] >= 50 && c[2] < c[1], "{op}: {c:?}");
    }
}

/// The call says that its result is a function, and what that borrows is known here only.
#[test]
fn a_function_that_borrows_does_not_come_back_from_a_call() {
    let src = "fn idt(ghost T: Type, x: T) -> T { x }\n\
               fn f(s: Str) -> i64 { let g = idt((x: i64) -> i64, fn(x: i64) => x + Str.len(s)); Str.drop(s); g(1) }\n\
               proc main() -> i64 { f(\"text\") }\n";
    let loaded = load("kept.vow", Some(src.into()), FIRST_USER_FILE).expect("loads");
    let mut env = Env::new();
    let refused: Vec<_> = parse_loaded(&loaded).decls.iter().filter_map(|(_, d)| env.check_decl(d).err()).collect();
    assert_eq!(refused[0][0].code, "E2509", "{refused:?}");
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

/// Types with values that may be in blocks: with itself as a field, through a type that was given it as a parameter, through
/// one of the library, and types that only name themselves.
const FRESH_TYPES: &str = r#"
import "std/vec.vow";
import "std/list.vow";
import "std/option.vow";
type Expr : Own { num(n: i64), text(s: Str), add(a: Expr, b: Expr) }
type Parsed : Own { ok(e: Expr, next: i64), none }
type Stmt(E: Own) : Own { skip, set(e: E, n: i64) }
type Code : Own { stop(n: i64), one(s: Stmt(Code)) }
type Rose : Own { leaf(n: i64), node(all: list.List(Rose)) }
type Chain : Own { end(n: i64), link(n: i64, next: option.Owned(Chain)) }
type Tree : Own { tip(n: i64), many(all: vec.Vec(Tree)) }
type Box(T: Own) : Own { box(x: T) }
type Deep(T: Own) : Own { flat(x: T), deep(w: Deep(T)) }
type Seen : Own { zero, seen(s: Str, ghost before: Seen) }
const TIPS: vec.Table(Tree, _) = [Tree.tip(1), Tree.tip(2)];
proc sum(ref e: Expr) -> i64 { match e { num(n) => n, text(s) => Str.len(s), add(a, b) => { let x = sum(a); let y = sum(b); x + y } } }
proc ok(ref p: Parsed) -> i64 { match p { ok(e, next) => { let n = sum(e); n + next }, none => 0 } }
proc gone(e: Expr) { match e { num(n) => {}, text(t) => Str.drop(t), add(a, b) => { gone(a); gone(b) } } }
"#;

/// What the generator does with a value that is only lent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Made {
    /// It is in registers.
    InPlace,
    /// It would need a block, which nobody frees, so the generator refuses it as a mistake of the checkers.
    InBlock,
}

/// A type, a new value of it from `ref s: Str`, `ref e: Expr` and `n: i64`, whether that may be a view, and what the generator does.
const FRESH: &[(&str, &str, bool, Made)] = &[
    // The type itself.
    ("Expr", "Expr.num(n)", true, Made::InPlace),
    ("Expr", "Expr.text(s)", true, Made::InPlace),
    ("Expr", "Expr.add(e, e)", false, Made::InBlock),
    ("Expr", "Expr.add(Expr.num(n), Expr.num(n))", false, Made::InBlock),
    ("Parsed", "Parsed.ok(Expr.num(n), n)", true, Made::InPlace),
    ("Parsed", "Parsed.ok(e, n)", true, Made::InPlace),
    ("Parsed", "Parsed.ok(Expr.add(e, e), n)", false, Made::InBlock),
    // Two types that contain each other.
    ("Code", "Code.stop(n)", true, Made::InPlace),
    ("Stmt(Code)", "Stmt.set(Code.stop(n), n)", true, Made::InPlace),
    ("Code", "Code.one(Stmt.skip())", false, Made::InBlock),
    ("Stmt(Code)", "Stmt.set(Code.one(Stmt.skip()), n)", false, Made::InBlock),
    // Inside a list, an option.
    ("Rose", "Rose.leaf(n)", true, Made::InPlace),
    ("list.List(Rose)", "list.List.nil()", true, Made::InPlace),
    ("list.List(Rose)", "list.List.cons(Rose.leaf(n), list.List.nil())", false, Made::InBlock),
    ("Rose", "Rose.node(list.List.nil())", false, Made::InBlock),
    ("option.Owned(Chain)", "option.Owned.some(Chain.end(n))", true, Made::InPlace),
    ("Chain", "Chain.link(n, option.Owned.none())", false, Made::InBlock),
    // A vector has its elements in a block of its own, which is there already. Both checkers refuse it all the same: they
    // ask only whether the type is named in the field.
    ("Tree", "Tree.many(TIPS)", false, Made::InPlace),
    // A parameter that is given the type itself.
    ("Box(Box(Expr))", "Box.box(Box.box(Expr.num(n)))", true, Made::InPlace),
    ("Box(Box(Expr))", "Box.box(Box.box(Expr.add(e, e)))", false, Made::InBlock),
    ("Deep(Deep(Str))", "Deep.flat(Deep.flat(s))", true, Made::InPlace),
    ("Deep(Str)", "Deep.deep(Deep.flat(s))", false, Made::InBlock),
    ("Deep(Deep(Str))", "Deep.flat(Deep.deep(Deep.flat(s)))", false, Made::InBlock),
    // A ghost field is not there.
    ("Seen", "Seen.seen(s, Seen.zero)", true, Made::InPlace),
    // New in one arm and lent in the other, through a name, at the end of a loop, in one of its variables.
    ("Expr", "if n < 3 { Expr.num(n) } else { e }", true, Made::InPlace),
    ("Expr", "if n < 3 { e } else { Expr.add(e, e) }", false, Made::InBlock),
    ("Expr", "match e { num(k) => Expr.num(k + n), text(t) => Expr.text(t), add(a, b) => a }", true, Made::InPlace),
    ("Expr", "match e { num(k) => e, text(t) => Expr.add(e, e), add(a, b) => a }", false, Made::InBlock),
    ("Parsed", "let x = if n < 3 { Expr.num(n) } else { e }; Parsed.ok(x, n)", true, Made::InPlace),
    ("Expr", "loop (i: i64 = 0) -> Expr { if i < n { continue(i + 1) } else { break(Expr.num(i)) } }", true, Made::InPlace),
    (
        "Expr",
        "loop (ref x: Expr = e, i: i64 = 0) -> Expr { if i < n { continue(Expr.num(i), i + 1) } else { break(x) } }",
        true,
        Made::InPlace,
    ),
    (
        "Expr",
        "loop (ref x: Expr = e, i: i64 = 0) -> Expr { if i < n { continue(Expr.add(x, x), i + 1) } else { break(x) } }",
        false,
        Made::InBlock,
    ),
];

/// The two checkers on `src`, and what its program does; the library is believed.
fn verdicts(src: &str) -> (Option<Vec<vow_core::Diag>>, Option<Vec<vow_core::Diag>>, Env) {
    let loaded = load("fresh.vow", Some(src.to_string()), FIRST_USER_FILE).expect("loads");
    let parsed = parse_loaded(&loaded);
    assert!(parsed.diags.is_empty(), "{src}\n{:?}", parsed.diags);
    let (mut env, mut second) = (Env::new().with_ownership_aside(), Rechecker::new());
    let (mut one, mut two) = (None, None);
    for (user, d) in &parsed.decls {
        let e = env.check_decl(d).unwrap_or_else(|e| panic!("{src}\n{e:?}"));
        let said = env.take_ownership();
        one = one.or((!said.is_empty()).then_some(said));
        match if *user { second.add(&e) } else { second.assume(&e) } {
            Ok(()) => {}
            Err(said) => {
                two = two.or(Some(said));
                second.assume(&e).expect("only its ownership is wrong");
            }
        }
    }
    (one, two, env)
}

/// A block is made for a field whose type has the type of the value inside, and nobody would free that of a view. So what
/// the checkers accept needs none, whichever way the type gets into the field.
#[test]
fn a_new_value_is_a_view_only_where_the_generator_makes_no_block() {
    vow_kernel::with_big_stack(|| {
        for (ty, value, accepted, made) in FRESH {
            let look = match *ty {
                "Expr" => "sum(made(s, e, i))",
                "Parsed" => "ok(made(s, e, i))",
                _ => "{ let v = made(s, e, i); 1 }",
            };
            let src = format!(
                "{FRESH_TYPES}proc made(ref s: Str, ref e: Expr, n: i64) -> ref {ty} {{ {value} }}\n\
                 proc main() -> i64 {{ let s = Str.concat(\"ab\", \"cd\"); let e = Expr.text(Str.concat(\"e\", \"f\"));\n\
                 let k = for i in 0..9 with k: i64 = 0 {{ let x = {look}; k + x }};\n\
                 match e {{ num(n) => {{}}, text(t) => Str.drop(t), add(a, b) => {{ gone(a); gone(b) }} }}; Str.drop(s); k }}"
            );
            let (one, two, env) = verdicts(&src);
            let codes = [&one, &two].map(|d| d.as_ref().map(|d| d[0].code));
            let expected = if *accepted { [None, None] } else { [Some("E2552"), Some("E2560")] };
            assert_eq!(codes, expected, "{ty}: {value}\n{one:?}\n{two:?}");
            // What the generator does if nobody asks the checkers.
            match (made, vow_lower::lower(&env)) {
                (Made::InPlace, Ok(_)) => assert_eq!(run(&env), Ok(true), "{ty}: {value}"),
                (Made::InBlock, Err(e)) => assert!(e[0].message.contains("a view needs a block"), "{ty}: {value}: {e:?}"),
                (made, got) => panic!("{ty}: {value}: {made:?} was expected: {:?}", got.map(|_| "a program")),
            }
            assert!(!accepted || *made == Made::InPlace, "{ty}: {value}");
        }
    });
}
