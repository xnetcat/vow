//! `vow test`: every `proc test.NAME(..) -> Bool` of the given files runs in a process of its own, with limits on time and
//! memory and its output captured. The tests of a file share an executable (`build`). One with parameters is run for many
//! values (`property.rs`), and with `--schedules` one with threads in many orders of them (`orders.rs`). One that passed before and can only pass again is not run
//! (`remember.rs`).

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use vow_core::{Decl, Diag, FnDecl, FnKind, Term};
use vow_syntax::PROPERTY;

use super::{orders, property, Failure};
use crate::effects::Effects;
use crate::host::{self, Program, Watch};
use crate::json::Json;
use crate::load::{self, is_package, package_dir};
use crate::remember::{Always, Contents, Passed, Since, Store, Under};
use crate::say::Printer;
use crate::{build_test, build_tests, cache_dir, check_tests, codes, new_checker, render, Checked, Target, FIRST_USER_FILE, NO_HOST};

/// What a test program exits with when the test returns `true` and `false`. Not 0 and 1,
/// so that a program that stops in some other way never counts as a verdict.
pub const PASS: u8 = 100;
pub const FAIL: u8 = 101;

/// The most output kept of each stream of one test.
const MAX_OUTPUT: usize = 64 << 10;
const DEFAULT_SECONDS: u64 = 30;
const DEFAULT_MEMORY_MIB: u64 = 2048;

struct Args {
    files: Vec<String>,
    json: bool,
    filter: Option<String>,
    exact: bool,
    /// `--timeout`; without it a test with parameters gets less for each case than one without gets.
    seconds: Option<u64>,
    memory: u64,
    jobs: usize,
    no_cache: bool,
    no_recheck: bool,
    no_opt: bool,
    no_validate: bool,
    cases: u64,
    seed: u64,
    shrink: u64,
    replay: Option<Vec<u64>>,
    rerun: bool,
    /// In how many orders a test with threads runs.
    schedules: Option<u64>,
    /// The only order in which one test runs.
    order: Option<Vec<u32>>,
}

impl Args {
    /// How many seconds a test, or a case of one with parameters, may take.
    fn limit(&self, property: bool) -> u64 {
        self.seconds.unwrap_or(if property { property::DEFAULT_SECONDS } else { DEFAULT_SECONDS })
    }
}

/// The choices after `--replay`, as [`choices_text`] writes them.
fn choices(text: &str) -> Result<Vec<u64>, Failure> {
    let bad = |_| Failure::Usage(format!("--replay needs the numbers that a failed test printed, with commas between them, not `{text}`"));
    text.split(',').map(|n| n.parse().map_err(bad)).collect()
}

fn choices_text(tape: &[u64]) -> String {
    match tape {
        [] => "0".into(),
        t => t.iter().map(u64::to_string).collect::<Vec<_>>().join(","),
    }
}

/// What is wrong with `--exact` alone.
pub(super) const EXACT_ALONE: &str = "--exact is about the name that --filter gives";

fn parse(argv: &[String]) -> Result<Args, Failure> {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut a = Args {
        files: Vec::new(),
        json: false,
        filter: None,
        exact: false,
        seconds: None,
        memory: DEFAULT_MEMORY_MIB,
        jobs: cpus.clamp(1, 4),
        no_cache: false,
        no_recheck: false,
        no_opt: false,
        no_validate: false,
        cases: property::DEFAULT_CASES,
        seed: 0,
        shrink: property::DEFAULT_SHRINK,
        replay: None,
        rerun: false,
        schedules: None,
        order: None,
    };
    let mut it = argv.iter();
    let value =
        |it: &mut std::slice::Iter<String>, opt: &str| it.next().cloned().ok_or_else(|| Failure::Usage(format!("{opt} needs a value")));
    let from = |it: &mut std::slice::Iter<String>, opt: &str, min: u64, max: u64| {
        let v = value(it, opt)?;
        v.parse::<u64>()
            .ok()
            .filter(|n| (min..=max).contains(n))
            .ok_or_else(|| Failure::Usage(format!("{opt} needs a number from {min} to {max}, not `{v}`")))
    };
    let number = |it: &mut std::slice::Iter<String>, opt: &str, max: u64| from(it, opt, 1, max);
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--json" => a.json = true,
            "--no-cache" => a.no_cache = true,
            "--no-recheck" => a.no_recheck = true,
            "--no-opt" => a.no_opt = true,
            "--no-validate" => a.no_validate = true,
            "--rerun" => a.rerun = true,
            "--filter" => a.filter = Some(value(&mut it, arg)?),
            "--exact" => a.exact = true,
            "--timeout" => a.seconds = Some(number(&mut it, arg, 86_400)?),
            "--memory" => a.memory = number(&mut it, arg, 1 << 20)?,
            "--jobs" => a.jobs = number(&mut it, arg, 256)? as usize,
            "--cases" => a.cases = number(&mut it, arg, 1_000_000_000)?,
            "--seed" => a.seed = from(&mut it, arg, 0, i64::MAX as u64)?,
            "--shrink" => a.shrink = from(&mut it, arg, 0, 86_400)?,
            "--schedules" => a.schedules = Some(number(&mut it, arg, 1_000_000_000)?),
            "--order" => {
                let text = value(&mut it, arg)?;
                let bad = || Failure::Usage(format!("--order needs what a failed test printed, such as `3:1,7:2`, not `{text}`"));
                a.order = Some(orders::order_of(&text).ok_or_else(bad)?);
            }
            "--replay" => a.replay = Some(choices(&value(&mut it, arg)?)?),
            s if s.starts_with('-') => return Err(Failure::Usage(format!("unknown option `{s}`"))),
            s => a.files.push(s.to_string()),
        }
    }
    if a.exact && a.filter.is_none() {
        return Err(Failure::Usage(EXACT_ALONE.into()));
    }
    Ok(a)
}

/// The `.vow` files of the package at `dir` whose text is `wanted`, sorted: not those of
/// nested packages or hidden directories.
pub(super) fn package_files(dir: &Path, wanted: impl Fn(&str) -> bool) -> Result<Vec<String>, Failure> {
    let cwd = std::env::current_dir().and_then(crate::disk::canonicalize).ok();
    let mut found = Vec::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(at) = todo.pop() {
        let fail = |e: std::io::Error| Failure::Io(format!("cannot read {}: {e}", at.display()));
        for entry in std::fs::read_dir(&at).map_err(fail)? {
            let entry = entry.map_err(fail)?;
            let path = entry.path();
            if entry.file_name().to_string_lossy().starts_with('.') {
                continue;
            }
            let kind = entry.file_type().map_err(fail)?;
            if kind.is_dir() {
                if !is_package(&path) {
                    todo.push(path);
                }
            } else if kind.is_file() && path.extension().is_some_and(|x| x == "vow") {
                let text = crate::disk::read_itself(&path).map_err(|e| Failure::Io(format!("cannot read {}: {e}", path.display())))?;
                if wanted(&String::from_utf8_lossy(&text)) {
                    let shown = cwd.as_ref().and_then(|c| path.strip_prefix(c).ok()).unwrap_or(&path);
                    found.push(shown.display().to_string());
                }
            }
        }
    }
    found.sort();
    Ok(found)
}

/// A test of a file.
pub(super) struct Test {
    pub name: String,
    /// Whether it has parameters, for which values are made.
    pub property: bool,
}

/// The tests of the root file of `checked`, in source order, and the diagnostics for
/// declarations under `test.` that are not tests.
pub(super) fn tests_of(checked: &Checked) -> (Vec<Test>, Vec<Diag>) {
    let env = checked.checker.env();
    let mut tests: Vec<Test> = Vec::new();
    let mut wrong = Vec::new();
    let gives_bool = |f: &FnDecl| {
        let is_bool = |t: &Term| matches!(t, Term::Global { name, .. } if &**name == vow_core::builtins::BOOL);
        f.kind == FnKind::Proc && is_bool(&env.normalize(&f.ret))
    };
    for d in checked.user_decls.iter().filter(|d| matches!(d, Decl::Fn(_) | Decl::Rec(_) | Decl::Extern(_))) {
        for (name, span) in d.named().filter(|(name, span)| span.file == FIRST_USER_FILE && name.starts_with("test.")) {
            // What was written for a test with parameters.
            let of = name.rsplit_once('.').and_then(|(case, _)| case.strip_suffix(PROPERTY)?.strip_suffix('.'));
            if of.is_some_and(|of| tests.iter().any(|t| t.property && t.name == of)) {
                continue;
            }
            let test = d.fns().find(|f| f.name == *name && gives_bool(f));
            if let Some(f) = test.filter(|f| f.params.is_empty() || env.decl(&driver(&f.name)).is_some()) {
                tests.push(Test { name: name.to_string(), property: !f.params.is_empty() });
                continue;
            }
            let d = Diag::new(
                codes::E_NOT_A_TEST,
                span,
                format!("`{name}` is not a test: a test is `proc {name}(..) -> Bool`; name a helper outside `test.`"),
            );
            wrong.push(match test {
                // What makes its values is written before anything is computed.
                Some(_) => d.note("a test with parameters has to have the result `Bool` in this very word"),
                None => d,
            });
        }
    }
    (tests, wrong)
}

/// The proc that answers `vow test` for the test `name`, which has parameters.
pub(super) fn driver(name: &str) -> String {
    format!("{name}.{PROPERTY}.serve")
}

/// The result of one test.
struct Outcome {
    file: usize,
    name: String,
    /// Why it failed; `None` when it passed.
    failure: Option<String>,
    stdout: String,
    stderr: String,
    millis: u64,
    /// For a test with parameters.
    property: Option<property::Report>,
    /// For one that ran in many orders of its threads.
    orders: Option<orders::Report>,
    /// Whether it did not run, because it passed before and nothing changed.
    unchanged: bool,
}

/// Why a test ran.
enum Why {
    /// It was asked for: `--rerun`, `--replay`, `--schedules`, `--no-cache`.
    Asked,
    Since(Since),
    Always(Always),
}

impl Why {
    /// The word for `--json`, and what it is about.
    fn json(&self) -> (&'static str, Vec<String>) {
        match self {
            Why::Asked => ("asked", Vec::new()),
            Why::Since(Since::New | Since::Nothing) => ("new", Vec::new()),
            Why::Since(Since::Failed) => ("failed", Vec::new()),
            Why::Since(Since::Conditions) => ("conditions", Vec::new()),
            Why::Since(Since::Changed(names)) => ("changed", names.clone()),
            Why::Always(Always::Reaches(k)) => ("always", k.iter().map(|k| k.word().to_string()).collect()),
            Why::Always(Always::System) => ("always", vec!["system".into()]),
            Why::Always(Always::Hashes) => ("always", vec!["hashes".into()]),
            Why::Always(Always::Unchecked) => ("always", Vec::new()),
        }
    }

    /// The reason in the words of the report, for those that are worth a word there.
    fn text(&self) -> Option<(bool, String)> {
        Some(match self {
            Why::Since(Since::Failed) => (false, "the last time it failed".into()),
            Why::Since(Since::Conditions) => (false, "the compiler, the options or the limits are others".into()),
            Why::Since(Since::Changed(names)) => {
                let shown: Vec<String> = names.iter().take(3).map(|n| format!("`{n}`")).collect();
                let more = if names.len() > 3 { format!(" and {} more", names.len() - 3) } else { String::new() };
                (false, format!("{}{more} changed", shown.join(", ")))
            }
            Why::Always(Always::Reaches(k)) => (true, format!("it reaches {}", k.iter().map(|k| k.word()).collect::<Vec<_>>().join(", "))),
            Why::Always(Always::System) => {
                (true, "it asks the system or the processor something that can be answered in another way each time".into())
            }
            Why::Always(Always::Hashes) => (true, "it can have a hash in its hands, which is another one in each process".into()),
            _ => return None,
        })
    }
}

/// The lines that say why tests ran although there was a run before: one for each reason, with the tests.
fn reasons(outcomes: &[Outcome], jobs: &[Job]) -> Vec<String> {
    let known = |j: &Job| !matches!(j.why, Why::Asked | Why::Since(Since::New) | Why::Always(_));
    if !outcomes.iter().any(|o| o.unchanged) && !jobs.iter().any(known) {
        return Vec::new();
    }
    let mut out: Vec<(bool, String, Vec<&str>)> = Vec::new();
    for (o, j) in outcomes.iter().zip(jobs).filter(|(o, _)| !o.unchanged) {
        let Some((always, why)) = j.why.text() else { continue };
        match out.iter_mut().find(|(_, w, _)| *w == why) {
            Some((.., names)) => names.push(&o.name),
            None => out.push((always, why, vec![&o.name])),
        }
    }
    let line = |(always, why, names): (bool, String, Vec<&str>)| {
        let who = match &names[..] {
            [one] => one.to_string(),
            [one, two] => format!("{one}, {two}"),
            [one, rest @ ..] => format!("{one} and {} more", rest.len()),
            [] => String::new(),
        };
        format!("{} {who}: {why}", if always { "always runs:" } else { "ran again:" })
    };
    out.into_iter().map(line).collect()
}

struct Job {
    file: usize,
    name: String,
    property: bool,
    /// What the result is remembered under, if it can be.
    under: Option<Under>,
    /// Why it runs, when it does.
    why: Why,
    what: What,
}

/// What there is to do for a test.
enum What {
    Run(Program),
    /// Its program is not there yet, or could not be built.
    Unbuilt,
    /// In many orders of its threads.
    Order(Box<orders::Program>),
    /// It passed before.
    Known(Passed),
}

/// Everything besides the program that the result of a test depends on.
fn conditions(args: &Args, checked: &Checked, target: Target, options: &vow_backend::Options, property: bool) -> String {
    let limits = (args.memory, options.most_memory, host::inherited_limits());
    let cases = property.then_some((args.cases, args.seed));
    // Every option by name and value, and the checks that `build_test` adds.
    format!("{} {options:?} {} {limits:?} {:?} {cases:?} {PASS} {FAIL}", target.name(), checked.declares_axioms(), args.limit(property))
}

/// A directory of its own for files that nobody needs later, removed when dropped.
pub(super) struct Scratch(PathBuf);

/// What the names of these directories begin with, before the process and 32 random digits.
const SCRATCH: &str = "vow-";

/// A new directory that only this user can look into, with a name that nobody can know before.
pub(super) fn scratch() -> Result<Scratch, Failure> {
    let random = crate::files::random().map_err(|e| Failure::Io(format!("cannot get random bytes: {e}")))?;
    let dir = std::env::temp_dir().join(format!("{SCRATCH}{}-{}", std::process::id(), super::remote::hex(&random)));
    crate::files::private_dir(&dir).map_err(|e| Failure::Io(format!("cannot create {}: {e}", dir.display())))?;
    Ok(Scratch(dir))
}

/// The process that made the directory with this name.
fn scratch_of(name: &str) -> Option<u32> {
    let (pid, random) = name.strip_prefix(SCRATCH)?.split_once('-')?;
    let random = random.len() == 32 && random.bytes().all(|b| b.is_ascii_hexdigit());
    pid.parse().ok().filter(|_| random)
}

/// Removes such directories of this user whose process was killed.
pub(super) fn sweep_scratch() {
    let dir = std::env::temp_dir();
    let own = |m: &std::fs::Metadata| m.is_dir() && super::update::is_own(m);
    for entry in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
        let gone = entry.file_name().to_str().and_then(scratch_of).is_some_and(host::has_ended);
        if gone && entry.path().symlink_metadata().is_ok_and(|m| own(&m)) {
            let _ = std::fs::remove_dir_all(entry.path());
        }
    }
}

impl Scratch {
    pub(super) fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Builds the programs of the jobs in `waiting`, which are of one file: whether each has threads, its place in `jobs`, and
/// what its program calls. They share an executable, those with threads another one; if that cannot be built, each gets
/// its own, so that an error is one of the test that has it. Returns these errors.
fn build(
    checked: &Checked,
    target: Target,
    options: &vow_backend::Options,
    dir: &Path,
    waiting: Vec<(bool, usize, String)>,
    jobs: &mut [Job],
) -> Result<Vec<Diag>, Failure> {
    let mut diags = Vec::new();
    let write = |bytes: &[u8], job: usize| {
        let exe = dir.join(format!("t{job}{}", std::env::consts::EXE_SUFFIX));
        crate::files::write_file(&exe, bytes, 0o700).map_err(|e| Failure::Io(format!("cannot write {}: {e}", exe.display())))?;
        Ok(exe)
    };
    let (threaded, others): (Vec<_>, Vec<_>) = waiting.into_iter().partition(|(threads, ..)| *threads);
    for group in [threaded, others] {
        let entries: Vec<&str> = group.iter().map(|(.., entry)| entry.as_str()).collect();
        if let [(_, first, _), _, ..] = group[..] {
            if let Ok(bytes) = build_tests(checked, target, &entries, (PASS, FAIL), options) {
                let exe = write(&bytes, first)?;
                for (n, (_, job, _)) in group.iter().enumerate() {
                    let which = Program::number(dir, n).map_err(|e| Failure::Io(format!("cannot write in {}: {e}", dir.display())))?;
                    jobs[*job].what = What::Run(Program { exe: exe.clone(), which: Some(which) });
                }
                continue;
            }
        }
        for (_, job, entry) in &group {
            match build_test(checked, target, entry, (PASS, FAIL), options) {
                Ok(bytes) => jobs[*job].what = What::Run(Program { exe: write(&bytes, *job)?, which: None }),
                Err(ds) => diags.extend(ds.into_iter().map(|d| d.note(format!("while building the test `{}`", jobs[*job].name)))),
            }
        }
    }
    Ok(diags)
}

pub fn test(argv: &[String]) -> Result<u8, Failure> {
    let mut args = parse(argv)?;
    if args.files.is_empty() {
        let dir = super::project::current_package()?;
        if let Some(why) = load::refused(&dir) {
            return Err(Failure::Io(format!("cannot read the package {}: {why}", dir.display())));
        }
        args.files = package_files(&dir, vow_syntax::declares_tests)?;
    } else {
        // A file of the package above: say so early when there is none.
        for f in &args.files {
            if !Path::new(f).is_file() {
                let what = if package_dir(Path::new(f)).is_some() { "not a file" } else { "cannot be read" };
                return Err(Failure::Io(format!("{f}: {what}")));
            }
        }
    }
    let target = Target::host().ok_or_else(|| Failure::Io(NO_HOST.into()))?;
    // Before any file is opened that a test process gets.
    let _numbers = host::Numbers::hold().map_err(|e| Failure::Io(format!("cannot open /dev/null: {e}")))?;
    let scratch = scratch()?;
    let most_memory = (!host::LIMITS_MEMORY).then_some(args.memory.saturating_mul(1 << 20));
    let options = vow_backend::Options { optimize: !args.no_opt, validate: !args.no_validate, most_memory, ..Default::default() };
    let store = (!args.no_cache && args.replay.is_none()).then(|| Store::open(&cache_dir())).flatten();
    let mut jobs = Vec::new();
    // The files as `Store::ran` names them.
    let mut places: Vec<PathBuf> = Vec::new();
    let mut broken: Vec<(String, Checked, Vec<Diag>)> = Vec::new();
    let mut filtered = 0;
    for (index, file) in args.files.iter().enumerate() {
        let loaded = load::load(file, None, FIRST_USER_FILE).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
        places.push(loaded.files.first().map(|f| f.canon.clone()).unwrap_or_default());
        let checked = check_tests(new_checker(args.no_cache, !args.no_recheck), &loaded);
        if !checked.ok() {
            let diags = checked.diags.clone();
            broken.push((file.clone(), checked, diags));
            continue;
        }
        let (tests, wrong) = tests_of(&checked);
        let mut diags = wrong;
        // A line to replay a case names one test, though the name may be a part of others.
        let contents = Contents::new(&checked, &loaded);
        let effects = (args.schedules.is_some() || args.order.is_some()).then(|| Effects::new(&checked, &loaded));
        let mut waiting = Vec::new();
        let one = (args.replay.is_some() || args.order.is_some()) && tests.iter().any(|t| Some(&t.name) == args.filter.as_ref());
        let exactly = args.exact || one;
        for Test { name, property } in tests {
            if args.filter.as_ref().is_some_and(|f| if exactly { name != *f } else { !name.contains(f.as_str()) }) {
                filtered += 1;
                continue;
            }
            if let Some(effects) = effects.as_ref().filter(|_| !property) {
                match orders::prepare(&checked, effects, &name) {
                    Ok(Some(p)) => {
                        jobs.push(Job { file: index, name, property, under: None, why: Why::Asked, what: What::Order(Box::new(p)) });
                        continue;
                    }
                    Ok(None) => {}
                    Err(ds) => {
                        diags.extend(ds);
                        continue;
                    }
                }
            }
            let entry = if property { driver(&name) } else { name.clone() };
            let found = store.as_ref().map(|_| contents.key(&entry, property, &conditions(&args, &checked, target, &options, property)));
            let (under, always) = match found {
                Some(Ok(u)) => (Some(u), None),
                Some(Err(a)) => (None, Some(a)),
                None => (None, None),
            };
            let known = store.as_ref().zip(under.as_ref()).filter(|_| !args.rerun).and_then(|(s, u)| s.get(&u.key));
            if let Some(passed) = known.filter(|p| p.cases.is_some() == property) {
                jobs.push(Job { file: index, name, property, under, why: Why::Since(Since::Nothing), what: What::Known(passed) });
                continue;
            }
            let why = match (&store, &under, always) {
                _ if args.rerun => Why::Asked,
                (_, _, Some(a)) => Why::Always(a),
                (Some(s), Some(u), None) => Why::Since(s.since(&loaded.files[0].canon, &name, u)),
                _ => Why::Asked,
            };
            waiting.push((contents.threads(&entry), jobs.len(), entry));
            jobs.push(Job { file: index, name, property, under, why, what: What::Unbuilt });
        }
        diags.extend(super::help::ways_around("test", build(&checked, target, &options, &scratch.0, waiting, &mut jobs)?));
        drop((contents, effects));
        if !diags.is_empty() {
            broken.push((file.clone(), checked, diags));
        }
    }
    jobs.retain(|j| !matches!(j.what, What::Unbuilt));
    if args.replay.is_some() && broken.is_empty() && !(jobs.len() == 1 && jobs[0].property) {
        return Err(Failure::Usage("--replay runs one test with parameters: name it with --filter".into()));
    }
    if args.order.is_some() && broken.is_empty() && !matches!(&*jobs, [Job { what: What::Order(_), .. }]) {
        return Err(Failure::Usage("--order runs one test with threads: name it with --filter".into()));
    }
    let outcomes = run_all(&jobs, &args, store.as_ref(), &places);
    Ok(report(&args, &outcomes, &jobs, &broken, filtered))
}

/// Runs the jobs, `args.jobs` at a time; the results are in the order of the jobs.
fn run_all(jobs: &[Job], args: &Args, store: Option<&Store>, places: &[PathBuf]) -> Vec<Outcome> {
    let next = AtomicUsize::new(0);
    let done: Mutex<Vec<(usize, Outcome)>> = Mutex::new(Vec::new());
    let watch = Watch::new();
    std::thread::scope(|scope| {
        for _ in 0..args.jobs.min(jobs.len()) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                let Some(job) = jobs.get(i) else { break };
                let outcome = match &job.what {
                    What::Known(passed) => known(job, passed),
                    What::Run(program) => run_one(job, program, args, &watch),
                    What::Order(p) => run_orders(job, p, args),
                    // They are taken out before.
                    What::Unbuilt => continue,
                };
                if let (Some(store), Some(under), false) = (store, &job.under, outcome.unchanged) {
                    keep(store, under, &places[job.file], &outcome);
                }
                if let Ok(mut d) = done.lock() {
                    d.push((i, outcome));
                }
            });
        }
    });
    let mut done = done.into_inner().unwrap_or_default();
    done.sort_by_key(|(i, _)| *i);
    done.into_iter().map(|(_, o)| o).collect()
}

/// The outcome of a test that does not have to run.
fn known(job: &Job, passed: &Passed) -> Outcome {
    let report = |[cases, without, refused]: [u64; 3]| property::Report { cases, without, refused, failed: None };
    Outcome {
        file: job.file,
        name: job.name.clone(),
        failure: None,
        stdout: passed.stdout.clone(),
        stderr: passed.stderr.clone(),
        millis: 0,
        property: passed.cases.map(report),
        orders: None,
        unchanged: true,
    }
}

/// Remembers a test that passed, and forgets one that did not.
fn keep(store: &Store, under: &Under, place: &Path, o: &Outcome) {
    store.ran(place, &o.name, under, o.failure.is_some());
    if o.failure.is_some() {
        return store.forget(&under.key);
    }
    let cases = o.property.as_ref().map(|r| [r.cases, r.without, r.refused]);
    store.put(&under.key, &Passed { stdout: o.stdout.clone(), stderr: o.stderr.clone(), cases });
}

/// Reads a stream to its end, keeping the first [`MAX_OUTPUT`] bytes.
pub fn capture(mut stream: impl Read) -> String {
    let mut kept = Vec::new();
    let mut total = 0;
    let mut buffer = [0; 8192];
    loop {
        match stream.read(&mut buffer) {
            Ok(0) => break,
            Ok(n) => {
                total += n;
                let room = MAX_OUTPUT.saturating_sub(kept.len());
                kept.extend_from_slice(&buffer[..n.min(room)]);
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(_) => break,
        }
    }
    let mut text = String::from_utf8_lossy(&kept).into_owned();
    if total > kept.len() {
        text.push_str(&format!("\n... ({total} bytes in all)\n"));
    }
    text
}

/// Held by who makes pipes and starts a program. Linux makes a pipe that no program inherits in one step. macOS makes the pipe first and
/// marks it then, and a program that another thread starts in between has it as well: as a file that is not its own, and as one more
/// that holds the pipe open.
pub fn alone() -> Option<MutexGuard<'static, ()>> {
    static ALONE: Mutex<()> = Mutex::new(());
    cfg!(all(unix, not(target_os = "linux"))).then(|| ALONE.lock().unwrap_or_else(PoisonError::into_inner))
}

/// Starts a program that was just written.
pub fn spawn(command: &mut Command) -> std::io::Result<Child> {
    let _alone = alone();
    spawn_alone(command)
}

/// [`spawn`] for who has [`alone`].
pub fn spawn_alone(command: &mut Command) -> std::io::Result<Child> {
    let mut tries = 0;
    loop {
        match command.spawn() {
            // Another thread's child may hold the file open for writing for a moment.
            Err(e) if e.raw_os_error() == Some(26) && tries < 50 => {
                tries += 1;
                std::thread::sleep(Duration::from_millis(10));
            }
            r => return r,
        }
    }
}

fn run_property(job: &Job, program: &Program, args: &Args, watch: &Watch) -> Outcome {
    let start = Instant::now();
    let settings = property::Settings {
        cases: args.cases,
        seed: args.seed,
        shrink: Duration::from_secs(args.shrink),
        limit: Duration::from_secs(args.limit(true)),
        memory: args.memory.saturating_mul(1 << 20),
        replay: args.replay.clone(),
    };
    let property::Outcome { failure, stdout, stderr, report } = property::run(program, &settings, watch);
    let millis = start.elapsed().as_millis() as u64;
    Outcome {
        file: job.file,
        name: job.name.clone(),
        failure,
        stdout,
        stderr,
        millis,
        property: Some(report),
        orders: None,
        unchanged: false,
    }
}

fn run_orders(job: &Job, p: &orders::Program, args: &Args) -> Outcome {
    let settings = orders::Settings {
        orders: args.schedules.unwrap_or(1),
        seed: args.seed,
        time: Duration::from_secs(args.limit(false)),
        shrink: Duration::from_secs(args.shrink),
        memory: args.memory.saturating_mul(1 << 20),
        order: args.order.clone(),
    };
    let start = Instant::now();
    let (failure, stdout, report) = orders::run(p, &settings);
    let millis = start.elapsed().as_millis() as u64;
    let name = job.name.clone();
    Outcome { file: job.file, name, failure, stdout, stderr: String::new(), millis, property: None, orders: Some(report), unchanged: false }
}

fn run_one(job: &Job, program: &Program, args: &Args, watch: &Watch) -> Outcome {
    if job.property {
        return run_property(job, program, args, watch);
    }
    let start = Instant::now();
    let seconds = args.limit(false);
    let mut command = program.command();
    command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    host::limit(&mut command, args.memory.saturating_mul(1 << 20), seconds);
    let outcome = |failure: Option<String>, stdout, stderr| Outcome {
        file: job.file,
        name: job.name.clone(),
        failure,
        stdout,
        stderr,
        millis: start.elapsed().as_millis() as u64,
        property: None,
        orders: None,
        unchanged: false,
    };
    let mut child = match spawn(&mut command) {
        Ok(c) => c,
        Err(e) => return outcome(Some(format!("cannot be started: {e}")), String::new(), String::new()),
    };
    watch.started(&child);
    let (out, err) = (child.stdout.take(), child.stderr.take());
    std::thread::scope(|scope| {
        let out = scope.spawn(move || out.map(capture).unwrap_or_default());
        let err = scope.spawn(move || err.map(capture).unwrap_or_default());
        let limit = Duration::from_secs(seconds);
        let mut pause = Duration::from_micros(200);
        let status = loop {
            match child.try_wait() {
                Ok(Some(s)) => break Ok(s),
                Ok(None) if start.elapsed() >= limit => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break Err(format!("timed out after {seconds} s"));
                }
                Ok(None) => {
                    std::thread::sleep(pause);
                    pause = (pause * 2).min(Duration::from_millis(5));
                }
                Err(e) => break Err(format!("cannot be waited for: {e}")),
            }
        };
        watch.ended(&child);
        let (stdout, stderr) = (out.join().unwrap_or_default(), err.join().unwrap_or_default());
        let failure = match status {
            Err(e) => Some(e),
            Ok(s) => {
                let (code, signal) = host::ended(s);
                verdict(code, signal, &stderr)
            }
        };
        outcome(failure, stdout, stderr)
    })
}

/// Why a test process that ended this way failed, or `None` if it passed.
pub fn verdict(code: Option<i32>, signal: Option<i32>, stderr: &str) -> Option<String> {
    // The messages the optimised program writes first; with `--no-opt` there are none, but a
    // program that checks has no other way to end like this.
    let overflow = stderr.contains("stack overflow");
    Some(match (code, signal) {
        (Some(c), _) if c == i32::from(PASS) => return None,
        (Some(c), _) if c == i32::from(FAIL) => "returned false".into(),
        // The program says where a sum did not fit; if it says nothing, there was no memory.
        (Some(134), _) => match stderr.lines().next_back() {
            Some(line) if line.contains(" does not fit into a") && line.ends_with("`") => format!("{line} (status 134)"),
            _ => "out of memory (status 134)".into(),
        },
        (Some(c), _) => format!("stopped with status {c} before the test returned"),
        (None, Some(11)) if overflow => "stack overflow".into(),
        (None, Some(11)) => "stack overflow (SIGSEGV)".into(),
        (None, Some(4)) => "memory access out of bounds: a check failed (a false axiom?)".into(),
        (None, Some(24)) => "timed out (processor time)".into(),
        (None, Some(s)) => format!("killed by signal {s}"),
        (None, None) => "ended without a status".into(),
    })
}

/// The beginning of the shell command that runs one test again: on Windows one for PowerShell.
fn one_test(file: &str, name: &str) -> String {
    let (more, quote) = if cfg!(windows) { ("\\:", "''") } else { ("", "'\\''") };
    let plain = |c: char| c.is_ascii_alphanumeric() || "/._-+=".contains(c) || more.contains(c) || c == ',' && !cfg!(windows);
    let quoted =
        if file.chars().all(plain) && !file.starts_with('-') { file.to_string() } else { format!("'{}'", file.replace('\'', quote)) };
    format!("vow test {quoted} --filter {name}")
}

/// The one that runs the order that failed again.
fn again_in_order(args: &Args, file: &str, name: &str, f: &orders::Failed) -> String {
    let memory = if args.memory != DEFAULT_MEMORY_MIB { format!(" --memory {}", args.memory) } else { String::new() };
    format!("{} --order {}{memory}", one_test(file, name), orders::order_text(&f.order))
}

/// The one that runs the case that failed again.
fn again(args: &Args, file: &str, name: &str, f: &property::Failed) -> String {
    let mut line = one_test(file, name);
    match &f.tape {
        Some(t) => line.push_str(&format!(" --replay {}", choices_text(t))),
        // Without its choices, the case is only one of all.
        None => line.push_str(&format!(" --cases {} --seed {}", args.cases, args.seed)),
    }
    if let Some(s) = args.seconds {
        line.push_str(&format!(" --timeout {s}"));
    }
    if args.memory != DEFAULT_MEMORY_MIB {
        line.push_str(&format!(" --memory {}", args.memory));
    }
    if args.no_opt {
        line.push_str(" --no-opt");
    }
    if args.no_validate {
        line.push_str(" --no-validate");
    }
    line
}

/// How many cases a test that passed was run for, and what is odd about them.
fn cases_text(args: &Args, r: &property::Report) -> String {
    if args.replay.is_some() {
        return "the case of these choices".into();
    }
    let mut text = format!("{} case{}", r.cases, if r.cases == 1 { "" } else { "s" });
    if r.without > 0 {
        text.push_str(&format!("; {} more had no values, because the conditions refused all that were made", r.without));
    } else if r.refused >= 9 * r.cases {
        text.push_str(&format!("; the conditions refused {} values", r.refused));
    }
    text
}

fn failed_lines(args: &Args, file: &str, name: &str, f: &property::Failed) -> Vec<String> {
    let mut lines = Vec::new();
    for (name, value) in &f.values {
        let mut parts = value.split('\n');
        lines.push(format!("{name} = {}", parts.next().unwrap_or_default()));
        lines.extend(parts.map(|p| format!("    {p}")));
    }
    if let Some(case) = f.case {
        let shrunk = if f.tries > 0 || f.stopped { format!("; {}", shrunk_text(f)) } else { String::new() };
        lines.push(format!("case {} of {} with seed {}{shrunk}", case + 1, args.cases, args.seed));
    }
    lines.extend(f.notes.iter().cloned());
    lines.push(format!("again: {}", again(args, file, name, f)));
    lines
}

fn shrunk_text(f: &property::Failed) -> String {
    let s = |n: usize| if n == 1 { "" } else { "s" };
    let mut text = match f.steps {
        0 => format!("no smaller values fail ({} tried", f.tries),
        n => format!("made smaller in {n} step{} ({} tried", s(n), f.tries),
    };
    text.push_str(&format!(" in {:.1} s)", f.shrinking.as_secs_f64()));
    if f.stopped {
        text.push_str(", and stopped there for lack of time (--shrink SECONDS)");
    }
    text
}

fn property_json(args: &Args, file: &str, name: &str, r: &property::Report) -> Json {
    let count = |n: u64| Json::Num(n.min(i64::MAX as u64) as i64);
    let failed = r.failed.as_ref().map_or(Json::Null, |f| {
        let value = |(n, v): &(String, String)| Json::Obj(vec![("name", Json::str(n.clone())), ("value", Json::str(v.clone()))]);
        Json::Obj(vec![
            ("case", f.case.map_or(Json::Null, |c| count(c + 1))),
            ("values", Json::Arr(f.values.iter().map(value).collect())),
            ("steps", count(f.steps as u64)),
            ("tried", count(f.tries as u64)),
            ("millis", count(f.shrinking.as_millis() as u64)),
            ("stopped", Json::Bool(f.stopped)),
            ("notes", Json::Arr(f.notes.iter().map(|n| Json::str(n.clone())).collect())),
            ("replay", f.tape.as_ref().map_or(Json::Null, |t| Json::str(choices_text(t)))),
            ("again", Json::str(again(args, file, name, f))),
        ])
    });
    Json::Obj(vec![
        ("cases", count(r.cases)),
        ("without_values", count(r.without)),
        ("refused", count(r.refused)),
        ("seed", count(args.seed)),
        ("failed", failed),
    ])
}

fn orders_json(args: &Args, file: &str, name: &str, r: &orders::Report) -> Json {
    let count = |n: u64| Json::Num(n.min(i64::MAX as u64) as i64);
    let texts = |t: &[String]| Json::Arr(t.iter().map(|s| Json::str(s.clone())).collect());
    let failed = r.failed.as_ref().map_or(Json::Null, |f| {
        let thread = |t: Option<usize>| t.map_or(Json::Null, |t| count(t as u64));
        let step = |(n, s): (usize, &orders::Told)| {
            Json::Obj(vec![
                ("number", count(n as u64)),
                ("thread", thread(s.thread)),
                ("does", Json::str(s.does.clone())),
                ("waits", Json::Bool(s.waits)),
                ("starts", thread(s.starts)),
                ("text", Json::str(s.text.clone())),
            ])
        };
        Json::Obj(vec![
            ("names", texts(&f.names)),
            ("threads", Json::Arr(f.threads.iter().map(|t| count(*t as u64)).collect())),
            ("drawing", texts(&f.drawing)),
            ("steps", Json::Arr(f.numbered().map(step).collect())),
            ("waiting", texts(&f.waiting)),
            ("changes", count(f.changes.into())),
            ("fewest", f.search.as_ref().map_or(Json::Null, |s| Json::Bool(s.fewest))),
            ("tried", f.search.as_ref().map_or(Json::Null, |s| count(s.tries))),
            ("order", Json::str(orders::order_text(&f.order))),
            ("again", Json::str(again_in_order(args, file, name, f))),
        ])
    });
    Json::Obj(vec![
        ("orders", count(r.orders)),
        ("all", Json::Bool(r.all)),
        ("stopped", Json::Bool(r.stopped)),
        ("seed", count(args.seed)),
        ("failed", failed),
    ])
}

fn report(args: &Args, outcomes: &[Outcome], jobs: &[Job], broken: &[(String, Checked, Vec<Diag>)], filtered: usize) -> u8 {
    let failed = outcomes.iter().filter(|o| o.failure.is_some()).count();
    let passed = outcomes.len() - failed;
    let unchanged = outcomes.iter().filter(|o| o.unchanged).count();
    let ok = failed == 0 && broken.is_empty();
    let file = |i: usize| args.files.get(i).map_or("", String::as_str);
    let mut out = Printer(std::io::stdout().lock());
    if args.json {
        let tests = outcomes
            .iter()
            .zip(jobs)
            .map(|(o, j)| {
                let (why, about) = if o.unchanged { ("unchanged", Vec::new()) } else { j.why.json() };
                Json::Obj(vec![
                    ("file", Json::str(file(o.file))),
                    ("name", Json::str(o.name.clone())),
                    ("ok", Json::Bool(o.failure.is_none())),
                    ("reason", o.failure.clone().map_or(Json::Null, Json::str)),
                    ("stdout", Json::str(o.stdout.clone())),
                    ("stderr", Json::str(o.stderr.clone())),
                    ("millis", Json::Num(o.millis as i64)),
                    ("unchanged", Json::Bool(o.unchanged)),
                    ("why", Json::str(why)),
                    ("because", Json::Arr(about.into_iter().map(Json::str).collect())),
                    ("property", o.property.as_ref().map_or(Json::Null, |r| property_json(args, file(o.file), &o.name, r))),
                    ("orders", o.orders.as_ref().map_or(Json::Null, |r| orders_json(args, file(o.file), &o.name, r))),
                ])
            })
            .collect();
        let errors = broken
            .iter()
            .map(|(f, c, diags)| {
                Json::Obj(vec![
                    ("file", Json::str(f.clone())),
                    ("diagnostics", Json::Arr(diags.iter().map(|d| render::json(d, &c.sources, f)).collect())),
                ])
            })
            .collect();
        let doc = Json::Obj(vec![
            ("ok", Json::Bool(ok)),
            ("passed", Json::Num(passed as i64)),
            ("failed", Json::Num(failed as i64)),
            ("unchanged", Json::Num(unchanged as i64)),
            ("filtered", Json::Num(filtered as i64)),
            ("tests", Json::Arr(tests)),
            ("errors", Json::Arr(errors)),
        ]);
        let _ = writeln!(out, "{}", doc.encode());
        return u8::from(!ok);
    }
    let mut err = Printer(std::io::stderr().lock());
    for (f, c, diags) in broken {
        for d in diags {
            let _ = write!(err, "{}", render::human(d, &c.sources, f));
        }
        let _ = write!(err, "{f}: {} error(s), not tested\n{}", diags.len(), super::guide::more(diags));
    }
    for o in outcomes {
        match &o.failure {
            None => {
                let cases = o.property.as_ref().map_or(String::new(), |r| format!(" ({})", cases_text(args, r)));
                let orders = o
                    .orders
                    .as_ref()
                    .map_or(String::new(), |r| format!(" ({})", if args.order.is_some() { "this order".into() } else { r.text() }));
                let same = if o.unchanged { " (unchanged)" } else { "" };
                let _ = writeln!(out, "ok   {}: {}{cases}{orders}{same}", file(o.file), o.name);
            }
            Some(why) => {
                let _ = writeln!(out, "FAIL {}: {}: {why}", file(o.file), o.name);
                if let Some(f) = o.property.as_ref().and_then(|r| r.failed.as_ref()) {
                    for line in failed_lines(args, file(o.file), &o.name, f) {
                        let _ = writeln!(out, "  {line}");
                    }
                }
                if let Some((r, f)) = o.orders.as_ref().and_then(|r| Some((r, r.failed.as_ref()?))) {
                    for line in f.lines(r.orders, r.elapsed, &again_in_order(args, file(o.file), &o.name, f)) {
                        let _ = writeln!(out, "{}", format!("  {line}").trim_end());
                    }
                }
                for (label, text) in [("stdout", &o.stdout), ("stderr", &o.stderr)] {
                    if !text.is_empty() {
                        let _ = writeln!(out, "  {label}:");
                        for line in text.lines() {
                            let _ = writeln!(out, "  | {line}");
                        }
                    }
                }
            }
        }
    }
    for line in reasons(outcomes, jobs) {
        let _ = writeln!(out, "{line}");
    }
    let mut summary = format!("{passed} passed, {failed} failed");
    if unchanged > 0 {
        summary.push_str(&format!(", {unchanged} unchanged"));
    }
    if filtered > 0 {
        summary.push_str(&format!(", {filtered} filtered out"));
    }
    if !broken.is_empty() {
        summary.push_str(&format!(", {} file(s) with errors", broken.len()));
    }
    let _ = writeln!(out, "{summary}");
    u8::from(!ok)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_pass_status_passes() {
        assert_eq!(verdict(Some(100), None, ""), None);
        for code in [0, 1, 101, 134] {
            assert!(verdict(Some(code), None, "").is_some(), "{code}");
        }
        assert_eq!(verdict(Some(134), None, "").as_deref(), Some("out of memory (status 134)"));
        let sum = "p.vow:3:11: the sum does not fit into an `i64`";
        assert_eq!(verdict(Some(134), None, &format!("text\n{sum}\n")), Some(format!("{sum} (status 134)")));
        assert_eq!(verdict(None, Some(11), "stack overflow: the recursion is too deep\n").as_deref(), Some("stack overflow"));
        assert_eq!(verdict(None, Some(11), "").as_deref(), Some("stack overflow (SIGSEGV)"));
        assert_eq!(verdict(None, Some(9), "").as_deref(), Some("killed by signal 9"));
    }
}
