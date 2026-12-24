//! `vow test`: every `proc test.NAME() -> Bool` of the given files is built into an
//! executable of its own and run in its own process, with limits on time and memory and
//! its output captured.

use std::io::{Read, Write};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use vow_core::{Decl, Diag, FnDecl, FnKind, Term};

use super::Failure;
use crate::json::Json;
use crate::load::{self, is_package, package_dir};
use crate::{build_test, check_loaded, codes, new_checker, render, Checked, FIRST_USER_FILE};

/// What a test program exits with when the test returns `true` and `false`. Not 0 and 1,
/// so that a program that stops in some other way never counts as a verdict.
const PASS: u8 = 100;
const FAIL: u8 = 101;

/// The most output kept of each stream of one test.
const MAX_OUTPUT: usize = 64 << 10;
const DEFAULT_SECONDS: u64 = 30;
const DEFAULT_MEMORY_MIB: u64 = 2048;

struct Args {
    files: Vec<String>,
    json: bool,
    filter: Option<String>,
    seconds: u64,
    memory: u64,
    jobs: usize,
    no_cache: bool,
    no_recheck: bool,
    no_opt: bool,
}

fn parse(argv: &[String]) -> Result<Args, Failure> {
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut a = Args {
        files: Vec::new(),
        json: false,
        filter: None,
        seconds: DEFAULT_SECONDS,
        memory: DEFAULT_MEMORY_MIB,
        jobs: cpus.clamp(1, 4),
        no_cache: false,
        no_recheck: false,
        no_opt: false,
    };
    let mut it = argv.iter();
    let value = |it: &mut std::slice::Iter<String>, opt: &str| {
        it.next().cloned().ok_or_else(|| Failure::Usage(format!("{opt} needs a value")))
    };
    let number = |it: &mut std::slice::Iter<String>, opt: &str, max: u64| {
        let v = value(it, opt)?;
        v.parse::<u64>()
            .ok()
            .filter(|n| (1..=max).contains(n))
            .ok_or_else(|| Failure::Usage(format!("{opt} needs a number from 1 to {max}, not `{v}`")))
    };
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--json" => a.json = true,
            "--no-cache" => a.no_cache = true,
            "--no-recheck" => a.no_recheck = true,
            "--no-opt" => a.no_opt = true,
            "--filter" => a.filter = Some(value(&mut it, arg)?),
            "--timeout" => a.seconds = number(&mut it, arg, 86_400)?,
            "--memory" => a.memory = number(&mut it, arg, 1 << 20)?,
            "--jobs" => a.jobs = number(&mut it, arg, 256)? as usize,
            s if s.starts_with('-') => return Err(Failure::Usage(format!("unknown option `{s}`"))),
            s => a.files.push(s.to_string()),
        }
    }
    Ok(a)
}

/// The `.vow` files of the package at `dir` that declare tests, sorted: not those of
/// nested packages or hidden directories.
fn package_tests(dir: &Path) -> Result<Vec<String>, Failure> {
    let cwd = std::env::current_dir().and_then(std::fs::canonicalize).ok();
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
                let text = std::fs::read(&path).map_err(fail)?;
                if vow_syntax::declares_tests(&String::from_utf8_lossy(&text)) {
                    let shown = cwd.as_ref().and_then(|c| path.strip_prefix(c).ok()).unwrap_or(&path);
                    found.push(shown.display().to_string());
                }
            }
        }
    }
    found.sort();
    Ok(found)
}

/// The tests of the root file of `checked`, in source order, and the diagnostics for
/// declarations under `test.` that are not tests.
fn tests_of(checked: &Checked) -> (Vec<String>, Vec<Diag>) {
    let env = checked.checker.env();
    let mut tests = Vec::new();
    let mut wrong = Vec::new();
    let is_test = |f: &FnDecl| {
        let is_bool = |t: &Term| matches!(t, Term::Global { name, .. } if &**name == vow_core::builtins::BOOL);
        f.kind == FnKind::Proc && f.params.is_empty() && is_bool(&env.normalize(&f.ret))
    };
    for d in checked.user_decls.iter().filter(|d| matches!(d, Decl::Fn(_) | Decl::Rec(_) | Decl::Extern(_))) {
        for (name, span) in d.named().filter(|(name, span)| span.file == FIRST_USER_FILE && name.starts_with("test.")) {
            if d.fns().any(|f| f.name == *name && is_test(f)) {
                tests.push(name.to_string());
                continue;
            }
            wrong.push(Diag::new(
                codes::E_NOT_A_TEST,
                span,
                format!("`{name}` is not a test: a test is `proc {name}() -> Bool`; name a helper outside `test.`"),
            ));
        }
    }
    (tests, wrong)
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
}

struct Job {
    file: usize,
    name: String,
    exe: PathBuf,
}

/// A directory for the executables, removed when dropped.
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Result<Scratch, Failure> {
        use std::os::unix::fs::DirBuilderExt;
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let dir = std::env::temp_dir().join(format!("vow-tests-{}-{nanos}", std::process::id()));
        std::fs::DirBuilder::new()
            .mode(0o700)
            .create(&dir)
            .map_err(|e| Failure::Io(format!("cannot create {}: {e}", dir.display())))?;
        Ok(Scratch(dir))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

pub fn test(argv: &[String]) -> Result<u8, Failure> {
    let mut args = parse(argv)?;
    if args.files.is_empty() {
        let dir = super::project::current_package()?;
        args.files = package_tests(&dir)?;
    } else {
        // A file of the package above: say so early when there is none.
        for f in &args.files {
            if !Path::new(f).is_file() {
                let what = if package_dir(Path::new(f)).is_some() { "not a file" } else { "cannot be read" };
                return Err(Failure::Io(format!("{f}: {what}")));
            }
        }
    }
    let scratch = Scratch::new()?;
    let options = vow_backend::Options { optimize: !args.no_opt, ..Default::default() };
    let mut jobs = Vec::new();
    let mut broken: Vec<(String, Checked, Vec<Diag>)> = Vec::new();
    let mut filtered = 0;
    for (index, file) in args.files.iter().enumerate() {
        let loaded = load::load(file, None, FIRST_USER_FILE).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
        let checked = check_loaded(new_checker(args.no_cache, !args.no_recheck), &loaded);
        if !checked.ok() {
            let diags = checked.diags.clone();
            broken.push((file.clone(), checked, diags));
            continue;
        }
        let (tests, wrong) = tests_of(&checked);
        let mut diags = wrong;
        for name in tests {
            if args.filter.as_ref().is_some_and(|f| !name.contains(f.as_str())) {
                filtered += 1;
                continue;
            }
            match build_test(&checked, &name, PASS, FAIL, &options) {
                Ok(bytes) => {
                    let exe = scratch.0.join(format!("t{}", jobs.len()));
                    crate::files::write_file(&exe, &bytes, 0o700)
                        .map_err(|e| Failure::Io(format!("cannot write {}: {e}", exe.display())))?;
                    jobs.push(Job { file: index, name, exe });
                }
                Err(ds) => {
                    diags.extend(ds.into_iter().map(|d| d.note(format!("while building the test `{name}`"))));
                }
            }
        }
        if !diags.is_empty() {
            broken.push((file.clone(), checked, diags));
        }
    }
    let outcomes = run_all(&jobs, &args);
    Ok(report(&args, &outcomes, &broken, filtered))
}

/// Runs the jobs, `args.jobs` at a time; the results are in the order of the jobs.
fn run_all(jobs: &[Job], args: &Args) -> Vec<Outcome> {
    let next = AtomicUsize::new(0);
    let done: Mutex<Vec<(usize, Outcome)>> = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..args.jobs.min(jobs.len()) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                let Some(job) = jobs.get(i) else { break };
                let outcome = run_one(job, args);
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

/// The limits of a test process. `std` links the C library, which has both calls.
fn limit(command: &mut Command, memory: u64, seconds: u64) {
    #[repr(C)]
    struct RLimit {
        current: u64,
        maximum: u64,
    }
    extern "C" {
        fn setrlimit(resource: i32, limit: *const RLimit) -> i32;
        fn prctl(option: i32, a: u64, b: u64, c: u64, d: u64) -> i32;
    }
    const RLIMIT_CPU: i32 = 0;
    const RLIMIT_CORE: i32 = 4;
    const RLIMIT_AS: i32 = 9;
    const PR_SET_PDEATHSIG: i32 = 1;
    let limits = [
        (RLIMIT_AS, memory),
        (RLIMIT_CORE, 0),
        // A backstop, should this process be unable to kill the test.
        (RLIMIT_CPU, seconds.saturating_add(5)),
    ];
    // SAFETY: the closure runs between `fork` and `exec` and only makes system calls, on
    // values it owns.
    unsafe {
        command.pre_exec(move || {
            // The test dies with `vow test`, however that ends.
            prctl(PR_SET_PDEATHSIG, 9, 0, 0, 0);
            for (resource, value) in limits {
                // A limit the user already set lower stays: raising it fails, harmlessly.
                setrlimit(resource, &RLimit { current: value, maximum: value });
            }
            Ok(())
        });
    }
}

/// Reads a stream to its end, keeping the first [`MAX_OUTPUT`] bytes.
fn capture(mut stream: impl Read) -> String {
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

fn run_one(job: &Job, args: &Args) -> Outcome {
    let start = Instant::now();
    let mut command = Command::new(&job.exe);
    command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    limit(&mut command, args.memory.saturating_mul(1 << 20), args.seconds);
    let outcome = |failure: Option<String>, stdout, stderr| Outcome {
        file: job.file,
        name: job.name.clone(),
        failure,
        stdout,
        stderr,
        millis: start.elapsed().as_millis() as u64,
    };
    let mut tries = 0;
    let mut child = loop {
        match command.spawn() {
            Ok(c) => break c,
            // Another thread's child may hold the file open for writing for a moment.
            Err(e) if e.raw_os_error() == Some(26) && tries < 50 => {
                tries += 1;
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => return outcome(Some(format!("cannot be started: {e}")), String::new(), String::new()),
        }
    };
    let (out, err) = (child.stdout.take(), child.stderr.take());
    std::thread::scope(|scope| {
        let out = scope.spawn(move || out.map(capture).unwrap_or_default());
        let err = scope.spawn(move || err.map(capture).unwrap_or_default());
        let limit = Duration::from_secs(args.seconds);
        let mut pause = Duration::from_micros(200);
        let status = loop {
            match child.try_wait() {
                Ok(Some(s)) => break Ok(s),
                Ok(None) if start.elapsed() >= limit => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break Err(format!("timed out after {} s", args.seconds));
                }
                Ok(None) => {
                    std::thread::sleep(pause);
                    pause = (pause * 2).min(Duration::from_millis(5));
                }
                Err(e) => break Err(format!("cannot be waited for: {e}")),
            }
        };
        let (stdout, stderr) = (out.join().unwrap_or_default(), err.join().unwrap_or_default());
        let failure = match status {
            Err(e) => Some(e),
            Ok(s) => verdict(s.code(), s.signal(), &stderr),
        };
        outcome(failure, stdout, stderr)
    })
}

/// Why a test process that ended this way failed, or `None` if it passed.
fn verdict(code: Option<i32>, signal: Option<i32>, stderr: &str) -> Option<String> {
    // The messages the optimised program writes first; with `--no-opt` there are none, but a
    // program that checks has no other way to end like this.
    let overflow = stderr.contains("stack overflow");
    Some(match (code, signal) {
        (Some(c), _) if c == i32::from(PASS) => return None,
        (Some(c), _) if c == i32::from(FAIL) => "returned false".into(),
        (Some(134), _) => "out of memory (status 134)".into(),
        (Some(c), _) => format!("stopped with status {c} before the test returned"),
        (None, Some(11)) if overflow => "stack overflow".into(),
        (None, Some(11)) => "stack overflow (SIGSEGV)".into(),
        (None, Some(4)) => "memory access out of bounds: a check failed (a false axiom?)".into(),
        (None, Some(24)) => "timed out (processor time)".into(),
        (None, Some(s)) => format!("killed by signal {s}"),
        (None, None) => "ended without a status".into(),
    })
}

fn report(args: &Args, outcomes: &[Outcome], broken: &[(String, Checked, Vec<Diag>)], filtered: usize) -> u8 {
    let failed = outcomes.iter().filter(|o| o.failure.is_some()).count();
    let passed = outcomes.len() - failed;
    let ok = failed == 0 && broken.is_empty();
    let file = |i: usize| args.files.get(i).map_or("", String::as_str);
    let mut out = std::io::stdout().lock();
    if args.json {
        let tests = outcomes
            .iter()
            .map(|o| {
                Json::Obj(vec![
                    ("file", Json::str(file(o.file))),
                    ("name", Json::str(o.name.clone())),
                    ("ok", Json::Bool(o.failure.is_none())),
                    ("reason", o.failure.clone().map_or(Json::Null, Json::str)),
                    ("stdout", Json::str(o.stdout.clone())),
                    ("stderr", Json::str(o.stderr.clone())),
                    ("millis", Json::Num(o.millis as i64)),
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
            ("filtered", Json::Num(filtered as i64)),
            ("tests", Json::Arr(tests)),
            ("errors", Json::Arr(errors)),
        ]);
        let _ = writeln!(out, "{}", doc.encode());
        return u8::from(!ok);
    }
    let mut err = std::io::stderr().lock();
    for (f, c, diags) in broken {
        for d in diags {
            let _ = err.write_all(render::human(d, &c.sources, f).as_bytes());
        }
        let _ = writeln!(err, "{f}: {} error(s), not tested", diags.len());
    }
    for o in outcomes {
        match &o.failure {
            None => {
                let _ = writeln!(out, "ok   {}: {}", file(o.file), o.name);
            }
            Some(why) => {
                let _ = writeln!(out, "FAIL {}: {}: {why}", file(o.file), o.name);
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
    let mut summary = format!("{passed} passed, {failed} failed");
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
        assert_eq!(verdict(None, Some(11), "stack overflow: the recursion is too deep\n").as_deref(), Some("stack overflow"));
        assert_eq!(verdict(None, Some(11), "").as_deref(), Some("stack overflow (SIGSEGV)"));
        assert_eq!(verdict(None, Some(9), "").as_deref(), Some("killed by signal 9"));
    }
}
