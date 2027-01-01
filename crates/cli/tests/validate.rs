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
    lowered_with(path).0
}

/// Also whether it has axioms: then its accesses are checked when it runs.
fn lowered_with(path: &Path) -> (vow_ir::Program, bool) {
    let loaded = vow_cli::load::load(s(path), None, vow_cli::FIRST_USER_FILE).expect("read");
    let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
    assert!(checked.ok(), "{}: {:?}", path.display(), checked.diags);
    (vow_lower::lower(checked.checker.env()).expect("lower"), checked.declares_axioms())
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
fn real_programs_pass_for_every_target_and_the_check_changes_only_what_it_cannot_follow() {
    let apps = std::fs::read_dir(root().join("bench/apps")).expect("the benchmarks").map(|e| {
        let dir = e.expect("an entry").path();
        dir.join(dir.file_name().expect("a name")).with_extension("vow")
    });
    let mut programs: Vec<PathBuf> = examples().into_iter().chain(apps).collect();
    programs.sort();
    assert!(programs.len() > 50, "{}", programs.len());
    let (same, all) = (AtomicUsize::new(0), AtomicUsize::new(0));
    in_parallel(&programs, |path| {
        let program = lowered(path);
        for target in vow_backend::Target::NATIVE {
            for (optimize, vectors) in [(true, Vectors::Auto), (false, Vectors::Auto), (true, Vectors::Avx2)] {
                let counts: &'static vow_backend::Counts = Box::leak(Box::default());
                let make = |validate| {
                    let options = vow_backend::Options { optimize, vectors, validate, counts: Some(counts), ..Default::default() };
                    let made = vow_backend::emit_native(&program, &options, target);
                    let fewer = counts.lock().expect("the counts").passes.fewer.len();
                    (made.unwrap_or_else(|e| panic!("{} for {target:?}: {e}", path.display())), fewer)
                };
                // A function that it cannot follow has fewer passes, and all others are as they would be.
                let ((with, fewer), (without, _)) = (make(true), make(false));
                assert!(fewer > 0 || with == without, "{} for {target:?}", path.display());
                same.fetch_add(usize::from(with == without), Ordering::Relaxed);
                all.fetch_add(1, Ordering::Relaxed);
            }
        }
        // ARM64 writes branches that go far in another way. No program here is long enough for them.
        for optimize in [true, false] {
            let options = vow_backend::Options { optimize, ..Default::default() };
            let made = vow_backend::emit_arm64_with_long_branches(&program, &options, vow_backend::Target::Arm64Linux);
            made.unwrap_or_else(|e| panic!("{} with long branches: {e}", path.display()));
        }
    });
    let (same, all) = (same.into_inner(), all.into_inner());
    println!("{same} of {all} are the same with the check");
    assert!(2 * same > all, "{same} of {all}");
}

/// All operations for which it matters more than which operands they have: their order, by how much a number is shifted, which of the
/// lanes, and numbers that are not comparable or do not fit.
#[cfg(debug_assertions)]
const VALUES: &str = r#"import "std/simd.vow";
proc size(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n }
proc whole(a: i64, b: i64) -> i64 {
  let p = i64.or(b, 1);
  let q = i64.or(a, 1);
  let c = if p == 0 { 1 } else { i64.div(a, p) } -% if q == 0 { 2 } else { i64.rem(b, q) };
  let d = i64.shl(a, i64.and(b, 63)) -% i64.shr_u(b, i64.and(a, 63)) -% i64.shr_s(a -% b, i64.and(c, 63));
  let e = i64.shl(i64.and(i64.shr_u(d, 7), 1023), 9) +% i64.shr_s(d, 5) -% i64.and(i64.shr_u(c, 11), 255);
  c -% (d -% e *% (b -% a))
}
fn number(b: Bool) -> i64 { if b { 1 } else { 0 } }
proc asks(x: f64, y: f64) -> i64 {
  let a = number(f64.lt(x, y)) +% 2 *% number(f64.le(x, y)) +% 4 *% number(f64.eq(x, y));
  let b = if f64.lt(y, x) { 8 } else { a *% 3 };
  let c = if f64.le(y, x) { print_line(a); 16 } else { b -% a };
  let d = if f64.eq(x, y) { print_line(b); 32 } else { c -% b };
  a *% 1000 +% b *% 100 +% c *% 10 +% d
}
proc rounds(x: f64, y: f64) -> i64 {
  let a = f64.to_i64(f64.div(x, y)) -% f64.to_i64(f64.sub(y, x));
  let b = f64.floor(x) -. f64.ceil(y) -. f64.trunc(f64.div(x, 3.0)) -. f64.round(f64.div(y, 7.0));
  a +% f64.to_i64(b *. 8.0) +% f64.to_i64(f64.min(x, y) *. 3.0) -% f64.to_i64(f64.max(x, y) -. f64.sqrt(f64.abs(y)))
}
proc lanes(a: i64, b: i64) -> i64 {
  let x = simd.i32x4.with_lane(simd.i32x4.with_lane(simd.i32x4.splat(a), 1, b), 2, a *% b);
  let y = simd.i32x4.with_lane(simd.i32x4.splat(b), 3, a -% b);
  let s = simd.i16x8.narrow(x, y);
  let u = simd.u8x16.narrow(s, simd.i16x8.narrow(y, simd.i32x4.sub(x, y)));
  let v = simd.i32x4.sub(simd.i32x4.widen_lo(s), simd.i32x4.widen_hi(s));
  let w = simd.i32x4.select(simd.i32x4.lt(v, x), simd.i32x4.shr_s(y, 3), simd.i32x4.mul(v, y));
  let z = simd.i32x4.xor(w, simd.i32x4.widen_hi(simd.i16x8.widen_lo(u)));
  let t = simd.i64x2.sub(simd.i64x2.widen_lo(z), simd.i64x2.widen_hi(z));
  simd.i64x2.lane(t, 0) *% 31 -% simd.i64x2.lane(t, 1) +% simd.i32x4.bits(z) *% 7 +% simd.u8x16.bits(u)
}
proc main() {
  let n = size("xxxxxxxxxxx");
  let nan = f64.from_bits(9221120237041090549 +% n);
  print_line(loop (i: i64 = 0, s: i64 = 1) -> i64 {
    if i < n *% 3 { continue(i + 1, s *% 7 +% whole(s, i -% n) +% lanes(s, i *% 77 -% 300)) } else { break(s) }
  });
  print_line(loop (i: i64 = 0, s: i64 = 0) -> i64 {
    if i < n {
      let x = f64.from_i64(i -% 3) *. 2.5e18;
      let y = f64.from_i64(n -% i *% 2);
      continue(i + 1, s *% 3 +% asks(x, y) +% asks(y, y) +% asks(y, nan) +% asks(nan, x) +% rounds(x, y) +% rounds(y, nan))
    } else { break(s) }
  });
}
"#;

/// Programs with what the examples have little of: sums that do not fit, products of 128 bits, and procs that end with a call
/// of another one.
#[cfg(all(debug_assertions, unix))]
fn more_programs(dir: &TempDir) -> Vec<PathBuf> {
    const SIZE: &str = "proc size(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n }\n";
    // `n` is 5, which the compiler does not know.
    let sums = ["n + 9223372036854775803", "(-9223372036854775804) - n", "n * 2305843009213693952", "9223372036854775803 + n * n"];
    let stops = sums.iter().map(|sum| {
        format!(
            "{SIZE}proc f(n: i64) -> Unit {{ let r = {sum}; print_line(r) }}\n\
             proc main() {{ print_line(1); f(size(\"xxxxx\")); print_line(2); }}\n"
        )
    });
    let wide = r#"import "std/i128.vow";
SIZEproc f(n: i64, a: i64, b: i64) -> Unit {
  loop (i: i64 = 0) -> Unit {
    if i < n {
      let p = i128.add_wraps(i128.mul(a -% i, b), i128.mul(b, -7 -% i));
      print_line(p.high);
      print_line(p.low);
      continue(i + 1)
    } else { break(Unit.unit) }
  }
}
proc main() { let n = size("xxx"); f(n, 9223372036854775807, -3); f(n, -81985529216486896, 1147797409030816545); }
"#;
    let ends = r#"SIZEproc last(a: i64, b: i64, c: i64) -> i64 {
  print_line(a); print_line(b); print_line(c);
  loop (i: i64 = 0, s: i64 = a) -> i64 { if i < b { print_line(s); continue(i + 1, s *% 3 +% c) } else { break(s) } }
}
proc one(a: i64, b: i64) -> i64 { print_line(a); print_line(b); print_line(a -% b); last(b, a, a *% b) }
proc two(a: i64, b: i64) -> i64 { print_line(b); print_line(a); print_line(b *% b); last(a *% a, b, a) }
proc main() {
  let n = size("xxxxx");
  let x = one(n, 7); let y = two(9, n);
  print_line(x); print_line(y);
  let z = two(n, 3); let w = one(4, n);
  print_line(z -% w);
}
"#;
    let values = [VALUES.to_owned()];
    let write = |(k, text): (usize, String)| {
        let path = dir.path(&format!("more-{k}.vow"));
        std::fs::write(&path, text).expect("write");
        path
    };
    stops.chain([wide, ends].map(|text| text.replace("SIZE", SIZE))).chain(values).enumerate().map(write).collect()
}

/// A program that waits for something that does not come is stopped after this. One that computes without end is stopped
/// much earlier, by the processor time it has used: that does not depend on what else the machine does.
#[cfg(all(debug_assertions, unix))]
const LIMIT: std::time::Duration = std::time::Duration::from_secs(30);

#[cfg(all(debug_assertions, unix))]
#[test]
fn it_finds_mistakes_of_the_compiler() {
    count_mistakes("mistakes", &vow_backend::faults::ALL, &[], (8, 50));
}

/// A pass of the optimiser has a wrong rule, or leaves something else than what it was given. No program with that comes out. The programs of the
/// benchmarks have the loops for it, and print what they have computed.
#[cfg(all(debug_assertions, unix))]
#[test]
fn it_finds_mistakes_of_the_passes() {
    let all: Vec<_> = vow_backend::faults::SLIPS.into_iter().map(vow_backend::faults::Fault::Pass).collect();
    let more = [
        "blur/blur",
        "life/life",
        "matmul/matmul",
        "sieve/sieve",
        "editdist/editdist.tuned",
        "vm/vm",
        "sorting/sorting",
        "saxpy/saxpy",
        "base64/base64",
    ];
    let more = more.map(|p| root().join(format!("bench/apps/{p}.vow")));
    let mut never = count_mistakes("passes", &all, &more, (2, 55));
    // `a_wrong_rule_is_found_where_no_program_needs_it` in `faults/passes.rs` has the others.
    never.retain(|k| !vow_backend::faults::RARE.into_iter().any(|rare| *k == vow_backend::faults::Fault::Pass(rare)));
    assert!(never.is_empty(), "none of these was found: {never:?}");
}

/// What the review of this check got past it: each mistake with a program that needs it. None is missed.
#[cfg(all(debug_assertions, unix))]
#[test]
fn it_finds_the_mistakes_of_the_review() {
    use vow_backend::faults::{Fault, Slip, REVIEW};
    let all: [(Slip, &[&str]); 8] = [
        (Slip::Once, &["digits", "neg"]),
        (Slip::LowWord, &["seventh", "digits", "neg"]),
        (Slip::Unasked, &["bounds"]),
        (Slip::Ahead, &["above", "exit"]),
        (Slip::Elsewhere, &["ways"]),
        (Slip::Writes, &["effects"]),
        (Slip::Params, &["neg", "seventh"]),
        (Slip::Results, &["neg"]),
    ];
    assert!(all.iter().map(|(slip, _)| *slip).eq(REVIEW));
    let (runs, host) = (Runs::new("review"), vow_backend::Target::host().expect("a native target"));
    let counts = in_parallel(&all, |(slip, programs)| {
        let programs: Vec<_> = programs.iter().map(|p| root().join(format!("crates/cli/tests/passes/{p}.vow"))).collect();
        vow_backend::faults::count(&[Fault::Pass(*slip)], &runs.cases(&programs), host, 50, &|code| runs.run(code))
    });
    counts.iter().for_each(|c| print!("{}", c.report));
    for c in counts {
        assert!(c.wrong > 0 && c.found == c.wrong, "{}", c.report);
    }
}

/// For this one the comparison took 82 seconds, in a release build. What it does for a function has a limit, and this is far from it.
#[test]
fn a_program_that_took_long_to_compare_does_not() {
    static COUNTS: vow_backend::Counts = vow_backend::Counts::new(vow_backend::Compared::NOTHING);
    let program = lowered(&root().join("crates/cli/tests/passes/slow.vow"));
    for target in vow_backend::Target::NATIVE {
        let begin = std::time::Instant::now();
        let options = vow_backend::Options { counts: Some(&COUNTS), ..Default::default() };
        vow_backend::emit_native(&program, &options, target).expect("a right program");
        let passes = COUNTS.lock().expect("no panic").passes.clone();
        assert!(passes.functions > 5 && passes.unknown == 0 && passes.fewer.len() <= 1, "{target:?}: {passes:?}");
        assert!(begin.elapsed().as_secs() < 30, "{target:?} took {:?}", begin.elapsed());
    }
}

/// A directory where programs with mistakes run.
#[cfg(all(debug_assertions, unix))]
struct Runs {
    dir: TempDir,
    files: AtomicUsize,
}

#[cfg(all(debug_assertions, unix))]
impl Runs {
    fn new(name: &str) -> Runs {
        Runs { dir: TempDir::new(name), files: AtomicUsize::new(0) }
    }

    fn run(&self, code: &[u8]) -> vow_backend::faults::Ran {
        // What it prints goes to a file: a mistake can print without end.
        let limits = "ulimit -c 0; ulimit -t 2; ulimit -f 20000; exec \"$0\" > \"$0.out\" 2>&1";
        let exe = self.dir.path(&self.files.fetch_add(1, Ordering::Relaxed).to_string());
        std::fs::write(&exe, code).expect("write");
        std::fs::set_permissions(&exe, std::os::unix::fs::PermissionsExt::from_mode(0o755)).expect("chmod");
        let printed = exe.with_extension("out");
        let start = || {
            let out = run_until(std::process::Command::new("sh").args(["-c", limits]).arg(&exe).current_dir(&self.dir.0), LIMIT);
            (out, std::fs::read(&printed).expect("what it printed"))
        };
        let (mut out, mut stdout) = start();
        // While another thread starts a program, that one has the file open for writing. The shell says so where the output goes, and ends with 126.
        while out.status == Some(126) && String::from_utf8_lossy(&stdout).contains("busy") {
            (out, stdout) = start();
        }
        let _ = (std::fs::remove_file(&exe), std::fs::remove_file(&printed));
        // What it was ended by counts, too.
        (!out.timed_out).then(|| (stdout, out.status.unwrap_or_else(|| -out.signal.unwrap_or(1))))
    }

    fn cases(&self, programs: &[PathBuf]) -> Vec<vow_backend::faults::Case> {
        let host = vow_backend::Target::host().expect("a native target");
        in_parallel(programs, |path| {
            let (program, checks) = lowered_with(path);
            let options = vow_backend::Options { bounds_checks: checks, ..Default::default() };
            let code = vow_backend::emit_native(&program, &options, host).expect("a right program");
            let right = self.run(&code).expect("a program that ends");
            if let Ok(text) = std::fs::read_to_string(path.with_extension("expected")) {
                // The last line is the status.
                let (output, status) = text.rsplit_once("main: ").expect("main line");
                let status: i64 = status.trim_end().parse().expect("a number");
                assert_eq!(right, (output.into(), (status & 0xff) as i32), "{}", path.display());
            }
            // The name chooses the places of the mistakes, so it says nothing about where the directories are.
            let name = path.file_name().expect("a file").to_string_lossy().into_owned();
            vow_backend::faults::Case { name, program, checks, right }
        })
    }
}

/// Makes `most` of each kind that change what a program does, or `$VOW_FAULTS`. At least `least` do, and the validator finds 95 of 100. Gives the kinds of which it found none.
#[cfg(all(debug_assertions, unix))]
fn count_mistakes(
    name: &str,
    all: &[vow_backend::faults::Fault],
    more: &[PathBuf],
    (most, least): (usize, usize),
) -> Vec<vow_backend::faults::Fault> {
    let most = std::env::var("VOW_FAULTS").map_or(most, |n| n.parse().expect("a number"));
    let runs = Runs::new(name);
    let programs: Vec<PathBuf> = more.iter().cloned().chain(examples()).chain(more_programs(&runs.dir)).collect();
    let (cases, host) = (runs.cases(&programs), vow_backend::Target::host().expect("a native target"));
    let count = vow_backend::faults::count(all, &cases, host, most, &|code| runs.run(code));
    println!("{}{} of {} found", count.report, count.found, count.wrong);
    assert!(count.wrong >= least, "too few faults change something: {}", count.wrong);
    assert!(100 * count.found >= 95 * count.wrong, "{}", count.report);
    count.never
}

/// Mistakes in the code of single instructions, for processors and systems that may not be here: the programs are not run,
/// but there is hardly a place where such a mistake changes nothing.
#[cfg(debug_assertions)]
#[test]
fn it_finds_mistakes_in_instructions_for_arm64_and_windows() {
    use vow_backend::faults::Fault;
    use vow_backend::Target::{Arm64Linux, Arm64Windows, X86_64Windows};
    // Every third example is enough for most kinds. The others are for a kind that has few places in those, so that the
    // numbers below do not depend on which examples there are.
    let all = examples();
    let first = all.len().div_ceil(3);
    let programs: Vec<_> = (0..3).flat_map(|k| all.iter().skip(k).step_by(3).cloned()).collect();
    let kinds = [
        Fault::Nothing,
        Fault::Operand,
        Fault::Immediate,
        Fault::Args,
        Fault::Unstopped,
        Fault::Message,
        Fault::Frame,
        Fault::Address,
        Fault::Scale,
        Fault::Condition,
        // x86-64 has no instruction that moves two words.
        Fault::Pair,
        // And ARM64 has no number for a byte that leaves the rest of a register as it was.
        Fault::Part,
        // Nor a field that says nothing.
        Fault::Field,
    ];
    let all = kinds.iter().flat_map(|f| [(*f, Arm64Linux), (*f, X86_64Windows)]);
    let all: Vec<_> = all
        .filter(|(f, t)| match f {
            Fault::Pair => *t == Arm64Linux,
            Fault::Part | Fault::Field => *t == X86_64Windows,
            _ => true,
        })
        // The code is that of Linux but for how registers are saved, the runtime and the addresses in the file.
        .chain([Fault::Operand, Fault::Frame, Fault::Address, Fault::Message].map(|f| (f, Arm64Windows)))
        .collect();
    finds(&programs, first, 3, &all, 20);
}

/// The last step is missing, and the ones before it have read all operands: the bit count, the multiplication of a number
/// with itself, the mask for the sign of a float.
#[cfg(debug_assertions)]
#[test]
fn it_finds_a_last_step_that_is_missing() {
    use vow_backend::faults::Fault;
    use vow_backend::Target::{Arm64Linux, X86_64Linux, X86_64Windows};
    const LAST: &str = r#"proc size(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n }
fn bits(n: i64) -> i64 { i64.ctz(n) *% 100 +% i64.ctz(n +% 8) *% 10 +% i64.ctz(n *% 40) +% n }
fn squares(n: i64) -> i64 { let a = n +% 1; let b = a *% a; let c = b *% b; a +% b *% 3 +% c *% 5 +% b *% c +% n }
fn signs(x: f64) -> f64 {
  let a = x +. 1.0;
  let b = f64.neg(a);
  let c = f64.abs(a);
  let d = f64.neg(c);
  a *. 2.0 +. b *. 3.0 +. c *. 5.0 +. d *. 7.0 +. b *. d
}
fn powers(x: f64) -> f64 { let a = x *. x; let b = a *. a; let c = b +. b; x +. a *. 3.0 +. b *. 5.0 +. c *. 7.0 +. a *. c }
proc main() {
  let n = size("xxxxxxxxxxx");
  // Else the compiler works it out.
  print_line(loop (i: i64 = 0, s: i64 = 0) -> i64 {
    if i < n { continue(i + 1, s *% 3 +% bits(i +% s) +% squares(i -% s)) } else { break(s) }
  });
  print_line(loop (i: i64 = 0, s: f64 = 0.0) -> i64 {
    if i < n { continue(i + 1, s *. 0.1 +. signs(f64.from_i64(i)) +. powers(s *. 0.01)) } else { break(f64.to_i64(s)) }
  });
}
"#;
    let dir = TempDir::new("last");
    let path = dir.path("last.vow");
    std::fs::write(&path, LAST).expect("write");
    // ARM64 does the most of this in one step: only the bit count takes two.
    finds(std::slice::from_ref(&path), 1, 12, &[(Fault::Last, Arm64Linux)], 2);
    finds(&[path], 1, 12, &[X86_64Linux, X86_64Windows].map(|t| (Fault::Last, t)), 5);
}

/// The operands and the kinds of steps are right, and what comes out is not.
#[cfg(debug_assertions)]
#[test]
fn it_finds_another_result_of_the_same_operands() {
    use vow_backend::faults::Fault;
    use vow_backend::Target::{Arm64Linux, X86_64Linux, X86_64Windows};
    let dir = TempDir::new("values");
    let path = dir.path("values.vow");
    std::fs::write(&path, VALUES).expect("write");
    let kinds = [Fault::Swap, Fault::Real, Fault::Nan, Fault::Lanes, Fault::Missing];
    let all = kinds.iter().flat_map(|f| [(*f, Arm64Linux), (*f, X86_64Linux), (*f, X86_64Windows)]);
    // Only ARM64 has instructions that do two things.
    finds(&[path], 1, 40, &all.chain([(Fault::Amount, Arm64Linux)]).collect::<Vec<_>>(), 4);
}

/// The jump to the code for processors with AVX2: the wrong way round, or not there.
#[cfg(debug_assertions)]
#[test]
fn it_finds_code_that_runs_on_the_wrong_processor() {
    use vow_backend::faults::Fault;
    use vow_backend::Target::{X86_64Linux, X86_64Windows};
    let programs = ["mandelbrot/mandelbrot.simd.vow", "nbody/nbody.simd.vow"].map(|p| root().join("bench/apps").join(p));
    let all = [Fault::Unable, Fault::Unasked].iter().flat_map(|f| [(*f, X86_64Linux), (*f, X86_64Windows)]);
    finds(&programs, 2, 5, &all.collect::<Vec<_>>(), 2);
}

/// Makes one mistake at up to `most` places of each program, for each kind and target of `all`. There have to be `least` of a
/// kind that change the code, and nearly all of these are refused. The programs behind the `first` ones are for kinds that have fewer.
#[cfg(debug_assertions)]
fn finds(programs: &[PathBuf], first: usize, most: usize, all: &[(vow_backend::faults::Fault, vow_backend::Target)], least: usize) {
    for ((fault, target), (made, found)) in all.iter().zip(counted(programs, first, most, all, least)) {
        assert!(made >= least && 100 * found >= 95 * made, "{fault:?} for {target:?}: {found} of {made}");
    }
}

/// For each kind and target, how many mistakes change the code, and how many of these are refused.
#[cfg(debug_assertions)]
fn counted(
    programs: &[PathBuf],
    first: usize,
    most: usize,
    all: &[(vow_backend::faults::Fault, vow_backend::Target)],
    least: usize,
) -> Vec<(usize, usize)> {
    use vow_backend::faults::{with, Fault};
    let lowered = in_parallel(programs, |path| lowered(path));
    in_parallel(all, |(fault, target)| {
        let (mut made, mut found) = (0, 0);
        for (k, (path, program)) in programs.iter().zip(&lowered).enumerate() {
            if k >= first && made >= least {
                break;
            }
            let build = |at, validate| {
                let options = vow_backend::Options {
                    validate,
                    // What only a program with an axiom has.
                    bounds_checks: *fault == Fault::Limit,
                    // The optimiser leaves no condition on two constants.
                    optimize: *fault != Fault::Side,
                    ..Default::default()
                };
                with(*fault, at, || vow_backend::emit_native(program, &options, *target))
            };
            let (right, places) = build(usize::MAX, false);
            let right = right.expect("a program without a mistake");
            let checked = build(usize::MAX, true).0.expect("a program without a mistake");
            for at in (0..places).step_by((places / most).max(1)).take(most) {
                match build(at, false).0 {
                    Ok(code) if code != right => made += 1,
                    _ => continue,
                }
                match build(at, true).0 {
                    // It was in a function that was made again, as the passes had changed it too much to follow.
                    Ok(code) if code == checked => made -= 1,
                    Ok(_) => println!("not found: {}, {fault:?} {at} of {places} for {target:?}", path.display()),
                    Err(_) => found += 1,
                }
            }
        }
        println!("{fault:?} for {target:?}: {found} of {made}");
        (made, found)
    })
}

/// A constant is read at another address, or its address is another number: one more, or 8 bytes further.
#[cfg(debug_assertions)]
#[test]
fn it_finds_another_address_of_a_constant() {
    use vow_backend::faults::Fault;
    let dir = TempDir::new("addresses");
    let numbers = (0..3000).map(|i| (i * 7919 % 100_003).to_string()).collect::<Vec<_>>().join(", ");
    let path = dir.path("p.vow");
    std::fs::write(
        &path,
        format!(
            "import \"std/vec.vow\";\nconst T: vec.Table(i64, _) = [{numbers}];\nconst R: vec.Table(vec.Vec(i64), _) = [[1, 2], [3], [4, 5, 6]];\n\
             const A: Array(i64, _) = [7, 8, 9];\nproc main() {{\n  print_line(T[0] + T[2999] + A[1] + vec.len(R[1]));\n  \
             for r in R {{ for x in r {{ print_line(T[1500] + x); }} }}\n  for x in A {{ print_line(x); }}\n}}\n"
        ),
    )
    .expect("write");
    // Numbers of more than 32 bits, which are made again behind each call: the first program has few of them on x86-64.
    let calls = dir.path("calls.vow");
    let lines: String = (1..5i64)
        .map(|k| format!("    print_line(i64.xor(T[i], {}));\n    print_line(T[2999 - i] *% {});\n", k << 40 | 0x1234, k << 50 | 0x777))
        .collect();
    std::fs::write(
        &calls,
        format!(
            "import \"std/vec.vow\";\nconst T: vec.Table(i64, _) = [{numbers}];\nproc main() {{\n  for i in 0..3000 {{\n{lines}  }}\n}}\n"
        ),
    )
    .expect("write");
    let kinds = [Fault::Address, Fault::Immediate, Fault::Constant];
    let all: Vec<_> = kinds.iter().flat_map(|f| vow_backend::Target::NATIVE.map(|t| (*f, t))).collect();
    finds(&[path, calls], 1, 30, &all, 4);
}

/// The same for single steps of an instruction, in a program that has all of them.
#[cfg(debug_assertions)]
#[test]
fn it_finds_mistakes_in_single_steps_for_arm64_and_windows() {
    use vow_backend::faults::Fault;
    use vow_backend::Target::{Arm64Linux, Arm64Windows, X86_64Windows};
    const STEPS: &str = r#"proc size(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n }
proc by_number(n: i64) -> i64 {
  match n { 0 => 5, 1 => 17, 2 => n *% 31, 3 => n -% 100, 4 => 77, 5 => n *% n, 6 => 1, other => 1000 +% other }
}
proc again(n: i64) -> i64 {
  match n +% 1 { 0 => 9, 1 => n, 2 => 34, 3 => n *% 7, 4 => 78, 5 => n -% 5, other => other *% 3 }
}
proc known(n: i64) -> i64 {
  let k = 3;
  let a = if k < 5 { n + 1 } else { n + 1000 };
  let b = if k == 4 { n + 7 } else { n *% 3 };
  let c = if k <= 2 { a } else { b };
  a *% 100 +% b *% 10 +% c
}
proc turns(n: i64) -> i64 {
  loop (i: i64 = 0, s: i64 = 0) -> i64 {
    if i < n { continue(i + 1, s *% 3 +% by_number(i -% 1) +% again(i -% 2) +% known(i)) } else { break(s) }
  }
}
proc floats(n: i64) -> f64 {
  let a = F32s.new(16, 0.3);
  let a = loop (i: i64 = 0, a: F32s(16) = a) -> F32s(16) where 0 <= i {
    if i < 16 {
      let x = F32s.get(a, i) *. 1.7 +. f64.from_i64(i *% n);
      continue(i + 1, F32s.set(a, i, x))
    } else { break(a) }
  };
  let sum = loop (i: i64 = 0, s: f64 = 0.0) -> f64 where 0 <= i {
    if i < 16 { continue(i + 1, s *. 0.9 +. F32s.get(a, 15 - i)) } else { break(s) }
  };
  F32s.drop(a);
  sum
}
proc main() {
  let n = size("xxxxxxxxxxx");
  print_line(turns(n));
  print_line(i64.div(n *% 1000, 3) +% i64.rem(n *% 5, 7) +% i64.rem(n -% 100, 9));
  print_line(f64.to_i64(floats(n) *. 1000.0));
}
"#;
    let dir = TempDir::new("steps");
    let path = dir.path("steps.vow");
    std::fs::write(&path, STEPS).expect("write");
    let kinds = [
        Fault::Bound,
        Fault::Unbounded,
        Fault::Signed,
        Fault::Entry,
        Fault::Extend,
        Fault::Step,
        Fault::Side,
        Fault::Word,
        Fault::Limit,
        Fault::Reach,
    ];
    let all = kinds.iter().flat_map(|f| [(*f, Arm64Linux), (*f, X86_64Windows)]);
    // Without the optimiser the code for x86-64 is not compared.
    let all: Vec<_> = all.filter(|(f, t)| (*f, *t) != (Fault::Side, X86_64Windows)).chain([(Fault::Word, Arm64Windows)]).collect();
    finds(&[path, root().join("examples/links.vow")], 2, 12, &all, 10);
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
    // The second time it could take the program from the cache, and nothing would be compared.
    assert_eq!(build(&["--target", "linux-arm64"]), build(&["--target", "linux-arm64"]));
    let without = "the machine code was not compared with the program";
    for (more, why) in [
        (&["--target", "linux-x86_64", "--no-validate"][..], "--no-validate leaves that out"),
        (&["--target", "linux-x86_64", "--no-opt"], "on the stack only"),
        (&["--target", "wasm"], "WebAssembly has no registers"),
    ] {
        let said = build(more);
        assert!(said.contains(without) && said.contains(why), "{said}");
    }
    let page = vow(&["build", s(&root().join("examples/web/queens.vow")), "--target", "web", "--counts", "-o", s(&dir.path("page"))]);
    assert!(page.status == Some(0) && page.stdout.contains(without), "{}{}", page.stdout, page.stderr);
    // What the message of E4120 names is there for tests, too.
    let test = dir.path("t.vow");
    std::fs::write(&test, "proc test.one() -> Bool {\n  true\n}\n").expect("write");
    let ran = vow(&["test", s(&test), "--no-validate"]);
    assert_eq!(ran.status, Some(0), "{}{}", ran.stdout, ran.stderr);
    // `vow check` makes machine code only to see how much stack it takes.
    assert_eq!(vow(&["check", s(&file), "--no-validate"]).status, Some(2));
    let [with, without] = [&[][..], &["--no-validate"]].map(|more| vow(&[&["check", s(&file), "--stack"], more].concat()));
    assert!(with.status == Some(0) && with.stdout.contains("stack of main"), "{}{}", with.stdout, with.stderr);
    assert_eq!(with.stdout.split_once("stack of").map(|x| x.1), without.stdout.split_once("stack of").map(|x| x.1));
    // An error there does not take away what `--waits` has found.
    for (json, says) in [(&[][..], "in a circle"), (&["--json"], "\"waits\":")] {
        let both = vow(&[&["check", s(&file), "--stack", "--most", "1", "--waits"], json].concat());
        assert!(both.status == Some(1) && both.stdout.contains(says), "{}{}", both.stdout, both.stderr);
    }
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
    assert!(!d.notes.iter().any(|n| n.contains("--")), "it does not know which command that was: {d:?}");
    // Each command names the options that it has, and no other one.
    for (command, options) in [
        ("build", &["--no-validate", "--no-opt"][..]),
        ("run", &["--no-validate", "--no-opt"]),
        ("test", &["--no-validate", "--no-opt"]),
        ("check", &["--no-validate"]),
        ("bench", &["--no-opt"]),
        ("profile", &["--no-opt"]),
        ("doc", &[]),
    ] {
        use vow_cli::commands::help;
        let notes = help::ways_around(command, refused.clone())[0].notes.concat();
        let usage = help::of(command).expect("a command");
        for option in ["--no-validate", "--no-opt"] {
            assert_eq!(notes.contains(option), options.contains(&option), "{command}: {notes}");
            assert_eq!(usage.contains(option), options.contains(&option), "{command}: {usage}");
        }
    }
    // The same for a mistake of a pass that no function can do without: one that is there each time a function is made.
    let refused = vow_backend::faults::SLIPS.into_iter().find_map(|slip| {
        let made = || {
            let loaded = vow_cli::load::load(s(&path), None, vow_cli::FIRST_USER_FILE).expect("read");
            let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
            vow_cli::build(&checked, vow_cli::Target::LinuxX86_64, &vow_backend::Options::default())
        };
        with(Fault::Pass(slip), vow_backend::faults::EVERYWHERE, made).0.err()
    });
    let refused = refused.expect("one that is in the last way to make a function, too");
    let [d] = &refused[..] else { panic!("{refused:?}") };
    assert!(d.code == "E4120" && format!("{d:?}").contains("the passes changed what a function does"), "{d:?}");
    // `vow check --stack` makes machine code, too, and leaves the check out if it is told so.
    let stack = |at, validate| {
        with(Fault::Destroyed, at, || {
            let loaded = vow_cli::load::load(s(&path), None, vow_cli::FIRST_USER_FILE).expect("read");
            let checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
            vow_cli::stack::Report::of(&checked, vow_cli::Target::LinuxX86_64, false, validate).map(|_| ())
        })
        .0
    };
    let (at, refused) = (0..places).find_map(|at| Some((at, stack(at, true).err()?))).expect("a mistake that matters");
    assert_eq!(refused.iter().map(|d| d.code).collect::<Vec<_>>(), ["E4120"]);
    stack(at, false).expect("a program that nobody has compared");
}

/// A function that the check cannot follow is made with fewer passes, and is slower. None is in the programs that `bench/run.py` compares with
/// C, as they are and tuned: a pass that does something new, or a check that knows less, shows here before somebody measures it.
#[test]
fn hot_programs_keep_all_their_passes() {
    let dir = TempDir::new("fewer");
    let script = std::fs::read_to_string(root().join("bench/run.py")).expect("the benchmarks");
    let names = script.split_once("\nAPPS = [").and_then(|(_, s)| s.split_once(']')).expect("the list of the programs").0;
    let names: Vec<&str> = names.split('"').skip(1).step_by(2).collect();
    let mut files = Vec::new();
    for name in &names {
        for entry in std::fs::read_dir(root().join("bench/apps").join(name)).expect("a program") {
            files.extend(Some(entry.expect("a file").path()).filter(|p| p.extension().is_some_and(|e| e == "vow")));
        }
    }
    assert!(names.len() >= 17 && files.len() >= 2 * names.len() - 3, "{names:?}: {files:?}");
    let targets: [&[&str]; 3] = [&["linux-x86_64"], &["linux-x86_64", "--cpu", "avx2"], &["linux-arm64"]];
    let all: Vec<_> = targets.iter().flat_map(|t| files.iter().map(move |f| (*t, f))).enumerate().collect();
    in_parallel(&all, |(k, (target, file))| {
        let out = dir.path(&k.to_string());
        let made = vow(&[&["build", s(file), "--counts", "-o", s(&out), "--target"], *target].concat());
        assert_eq!(made.status, Some(0), "{}", made.stderr);
        let said = made.stdout.lines().find(|l| l.starts_with("the passes made ")).unwrap_or_else(|| panic!("{}", made.stdout));
        // `the passes made N instructions of N in N functions, and N of these have fewer passes`
        let numbers: Vec<usize> = said.split_whitespace().filter_map(|w| w.parse().ok()).collect();
        assert!(numbers[2] > 0 && numbers[3] == 0, "{} for {target:?}: {}", file.display(), made.stdout);
        assert!(!made.stderr.contains("was not compared"), "{}", made.stderr);
    });
}

/// What the cache has was compared when it was made: a mistake is refused each time, whatever else the cache has, and a
/// program that was built without the check is another entry.
#[cfg(debug_assertions)]
#[test]
fn what_the_cache_has_was_compared() {
    use vow_backend::faults::{with, Fault};
    let path = root().join("examples/bank.vow");
    let dir = TempDir::new("kept");
    // A cache that others can write to counts for nothing.
    #[cfg(unix)]
    std::fs::set_permissions(&dir.0, std::os::unix::fs::PermissionsExt::from_mode(0o700)).expect("chmod");
    // On Windows there is one only with a key from here, which `ci/test.py` sets and `cargo test` does not.
    if cfg!(windows) && std::env::var_os("VOW_CACHE_KEY").is_none() {
        std::env::set_var("VOW_CACHE_KEY", "the key of this test, which hides nothing");
    }
    let build = |at, validate, cache: Option<&Path>| {
        with(Fault::Nothing, at, || {
            let loaded = vow_cli::load::load(s(&path), None, vow_cli::FIRST_USER_FILE).expect("read");
            let mut checked = vow_cli::check_loaded(vow_cli::new_checker(true, false), &loaded);
            checked.code = cache.and_then(vow_cli::code::Code::open);
            assert_eq!(checked.code.is_some(), cache.is_some());
            let options = vow_backend::Options { validate, ..Default::default() };
            vow_cli::build(&checked, vow_cli::Target::LinuxX86_64, &options)
        })
        .0
        .map_err(|e| e[0].code)
    };
    let right = build(usize::MAX, false, None).expect("a program without a mistake");
    // The compiler writes some code twice and takes the shorter one, so not every place is in the program.
    let at = (0..100).find(|at| build(*at, false, None).as_ref() != Ok(&right)).expect("a place that is");
    let build = |at, validate| build(at, validate, Some(&dir.0));
    let wrong = build(at, false).expect("nobody looks");
    assert!(right != wrong);
    for _ in 0..2 {
        assert_eq!(build(at, true).expect_err("a mistake"), "E4120");
    }
    assert!(build(usize::MAX, true).as_ref() == Ok(&right));
    // Both are kept, each for its own option: now the compiler would do the opposite, and is not asked.
    assert!(build(at, true) == Ok(right));
    assert!(build(usize::MAX, false) == Ok(wrong));
}
