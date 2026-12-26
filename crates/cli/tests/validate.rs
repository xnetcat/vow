//! `vow-validate` on real programs: it accepts what the compiler makes of them, for each target, and finds mistakes
//! that the compiler makes on purpose.

mod common;
use common::*;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use vow_backend::Vectors;

/// The examples whose output is known.
fn examples() -> Vec<PathBuf> {
    let mut all = vow_files(&root().join("examples"));
    all.retain(|p| p.with_extension("expected").exists());
    all
}

fn lowered(path: &Path) -> vow_ir::Program {
    let loaded = vow_cli::load::load(s(path), None, vow_cli::FIRST_USER_FILE).expect("read");
    let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
    assert!(checked.ok(), "{}: {:?}", path.display(), checked.diags);
    vow_lower::lower(checked.checker.env()).expect("lower")
}

/// Runs `f` on each of `all`, as many at a time as there are processors. The results are in the same order.
fn in_parallel<T: Sync, R: Send>(all: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let done = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(1, |n| n.get()) {
            scope.spawn(|| loop {
                let k = next.fetch_add(1, Ordering::Relaxed);
                let Some(x) = all.get(k) else { break };
                let result = f(x);
                done.lock().expect("no panic").push((k, result));
            });
        }
    });
    let mut done = done.into_inner().expect("no panic");
    done.sort_by_key(|d| d.0);
    done.into_iter().map(|d| d.1).collect()
}

#[test]
fn real_programs_pass_for_every_target_and_the_check_changes_no_byte() {
    let apps = std::fs::read_dir(root().join("bench/apps")).expect("the benchmarks").map(|e| {
        let dir = e.expect("an entry").path();
        dir.join(dir.file_name().expect("a name")).with_extension("vow")
    });
    let mut programs: Vec<PathBuf> = examples().into_iter().chain(apps).collect();
    programs.sort();
    assert!(programs.len() > 50, "{}", programs.len());
    in_parallel(&programs, |path| {
        let program = lowered(path);
        for target in vow_backend::Target::NATIVE {
            for (optimize, vectors) in [(true, Vectors::Auto), (false, Vectors::Auto), (true, Vectors::Avx2)] {
                let make = |validate| {
                    let options = vow_backend::Options { optimize, vectors, validate, ..Default::default() };
                    vow_backend::emit_native(&program, &options, target)
                        .unwrap_or_else(|e| panic!("{} for {target:?}: {e}", path.display()))
                };
                assert!(make(true) == make(false), "{} for {target:?}", path.display());
            }
        }
        // ARM64 writes branches that go far in another way. No program here is long enough for them.
        for optimize in [true, false] {
            let options = vow_backend::Options { optimize, ..Default::default() };
            let made = vow_backend::emit_arm64_with_long_branches(&program, &options, vow_backend::Target::Arm64Linux);
            made.unwrap_or_else(|e| panic!("{} with long branches: {e}", path.display()));
        }
    });
}

/// A program that waits for something that does not come is stopped after this. One that computes without end is stopped
/// much earlier, by the processor time it has used: that does not depend on what else the machine does.
#[cfg(debug_assertions)]
const LIMIT: std::time::Duration = std::time::Duration::from_secs(30);

#[cfg(debug_assertions)]
#[test]
fn it_finds_mistakes_of_the_compiler() {
    let most = std::env::var("VOW_FAULTS").map_or(8, |n| n.parse().expect("a number"));
    let cases = in_parallel(&examples(), |path| {
        let text = std::fs::read_to_string(path.with_extension("expected")).expect("read");
        // The last line is the status.
        let (output, status) = text.rsplit_once("main: ").expect("main line");
        let status: i64 = status.trim_end().parse().expect("a number");
        let right = (output.into(), (status & 0xff) as i32);
        vow_backend::faults::Case { name: path.display().to_string(), program: lowered(path), right }
    });
    let dir = TempDir::new("mistakes");
    let files = AtomicUsize::new(0);
    // What it prints goes to a file: a mistake can print without end.
    let limits = "ulimit -c 0; ulimit -t 2; ulimit -f 20000; exec \"$0\" > \"$0.out\"";
    let run = |code: &[u8]| {
        let exe = dir.path(&files.fetch_add(1, Ordering::Relaxed).to_string());
        std::fs::write(&exe, code).expect("write");
        std::fs::set_permissions(&exe, std::os::unix::fs::PermissionsExt::from_mode(0o755)).expect("chmod");
        // While another thread starts a program, that one has the file open for writing, and the shell says 126.
        let start = || run_cmd(std::process::Command::new("sh").args(["-c", limits]).arg(&exe).current_dir(&dir.0), LIMIT);
        let mut out = start();
        while out.status == Some(126) && out.stderr.contains("busy") {
            out = start();
        }
        let printed = exe.with_extension("out");
        let stdout = std::fs::read(&printed).expect("what it printed");
        let _ = (std::fs::remove_file(&exe), std::fs::remove_file(&printed));
        (!out.timed_out).then(|| (stdout, out.status.unwrap_or(-1)))
    };
    let host = vow_backend::Target::host().expect("a native target");
    let count = vow_backend::faults::count(&cases, host, most, &run);
    println!("{}{} of {} found", count.report, count.found, count.wrong);
    assert!(count.wrong >= 50, "too few faults change something: {}", count.wrong);
    assert!(100 * count.found >= 95 * count.wrong, "{}", count.report);
}

/// Mistakes in the code of single instructions, for ARM64 on any machine: the programs are not run, but there is hardly a
/// place where such a mistake changes nothing.
#[cfg(debug_assertions)]
#[test]
fn it_finds_mistakes_in_instructions_for_arm64() {
    use vow_backend::faults::{with, Fault};
    const PLACES: usize = 3;
    let programs: Vec<_> = examples().into_iter().step_by(3).collect();
    let lowered = in_parallel(&programs, |path| lowered(path));
    let kinds = [Fault::Nothing, Fault::Operand, Fault::Immediate, Fault::Pair, Fault::Args];
    let counts = in_parallel(&kinds, |fault| {
        let (mut made, mut found) = (0, 0);
        for (path, program) in programs.iter().zip(&lowered) {
            let build = |at, validate| {
                let options = vow_backend::Options { validate, ..Default::default() };
                with(*fault, at, || vow_backend::emit_native(program, &options, vow_backend::Target::Arm64Linux))
            };
            let (right, places) = build(usize::MAX, false);
            let right = right.expect("a program without a mistake");
            for at in (0..places).step_by((places / PLACES).max(1)).take(PLACES) {
                match build(at, false).0 {
                    Ok(code) if code != right => made += 1,
                    _ => continue,
                }
                match build(at, true).0 {
                    Ok(_) => println!("not found: {}, {fault:?} {at} of {places}", path.display()),
                    Err(_) => found += 1,
                }
            }
        }
        println!("{fault:?}: {found} of {made}");
        (made, found)
    });
    for (fault, (made, found)) in kinds.iter().zip(counts) {
        assert!(made >= 20 && 100 * found >= 95 * made, "{fault:?}: {found} of {made}");
    }
}

#[test]
fn the_commands_say_what_was_compared_and_leave_it_out() {
    let dir = TempDir::new("counts");
    let file = root().join("examples/bank.vow");
    let out = dir.path("bank");
    let build = |more: &[&str]| {
        let all = [&["build", s(&file), "--counts", "-o", s(&out)], more].concat();
        let made = vow(&all);
        assert_eq!(made.status, Some(0), "{}", made.stderr);
        made.stdout
    };
    for target in ["linux-x86_64", "linux-arm64"] {
        let said = build(&["--target", target]);
        let constants = said.lines().find(|l| l.starts_with("of ")).unwrap_or_else(|| panic!("{said}"));
        // `of N constants in them M are in the code, and K were not compared`
        let numbers: Vec<usize> = constants.split_whitespace().filter_map(|w| w.parse().ok()).collect();
        let [all, seen, unseen] = numbers[..] else { panic!("{said}") };
        assert!(all == seen + unseen && 20 * unseen < all, "{said}");
    }
    let without = "the machine code was not compared with the program";
    assert!(build(&["--target", "linux-x86_64", "--no-validate"]).contains(without));
    assert!(build(&["--target", "linux-x86_64", "--no-opt"]).contains(without));
    // What the message of E4120 names is there for tests, too.
    let test = dir.path("t.vow");
    std::fs::write(&test, "proc test.one() -> Bool {\n  true\n}\n").expect("write");
    let ran = vow(&["test", s(&test), "--no-validate"]);
    assert_eq!(ran.status, Some(0), "{}{}", ran.stdout, ran.stderr);
}

#[cfg(debug_assertions)]
#[test]
fn a_mistake_of_the_compiler_is_an_error_and_not_a_program() {
    use vow_backend::faults::{with, Fault};
    let path = root().join("examples/bank.vow");
    let build = |at| {
        with(Fault::Destroyed, at, || {
            let loaded = vow_cli::load::load(s(&path), None, vow_cli::FIRST_USER_FILE).expect("read");
            let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
            vow_cli::build(&checked, vow_cli::Target::LinuxX86_64, &vow_backend::Options::default())
        })
    };
    let (right, places) = build(usize::MAX);
    right.expect("a program without a mistake");
    let refused = (0..places).find_map(|at| build(at).0.err()).expect("a mistake that matters");
    let [d] = &refused[..] else { panic!("{refused:?}") };
    assert_eq!(d.code, "E4120", "{d:?}");
    assert!(d.notes.iter().any(|n| n.contains("--no-validate")), "{d:?}");
}
