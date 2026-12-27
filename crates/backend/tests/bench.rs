//! Benchmarks, run by hand (they take minutes and need `clang`):
//!
//! ```text
//! cargo test -p vow-backend --release --test bench -- --ignored --nocapture [name]
//! ```
//!
//! Each benchmark is a hand-built IR program and the same program in C. Both print their
//! result, and every variant must print the same thing. Reported in seconds, best of
//! three: unoptimised native, optimised native, optimised Wasm under Node (start-up
//! included), `clang -O0` and `clang -O2`.
//!
//! The compile-time test (not ignored) measures emitting a program of a few thousand
//! functions with and without optimisation.

mod common;
use common::*;
use std::process::Command;
use std::time::Duration;

/// `if cond { then } else { els }` of type I64.
fn if64(cond: Expr, then: Expr, els: Expr) -> Expr {
    if_(cond, then, els, Ty::I64)
}

/// A benchmark: the IR program and the same program in C.
type Bench = fn() -> (Program, &'static str);

fn l(e: &Expr) -> Expr {
    e.clone()
}

/// main = print(f(args)); f(args) & 255
fn main_printing(pb: &mut ProgramBuilder, f: FuncId, args: Vec<Expr>) -> FuncId {
    pb.func("main", &[], Ty::I64, |fb, _| fb.let_(Ty::I64, call(f, args), |fb, r| fb.seq(print(r.clone()), r)))
}

/// LCG: x = x * A + C, acc = acc * 31 + x / 2^32, n times.
fn lcg() -> (Program, &'static str) {
    let mut pb = ProgramBuilder::new();
    let lp = pb.declare("lcg", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(lp, |fb, p| {
        let (i, x, acc) = (l(&p[0]), l(&p[1]), l(&p[2]));
        let step = fb.let_(Ty::I64, add(mul(x, int(6364136223846793005)), int(1442695040888963407)), |_, x2| {
            call(lp, vec![sub(i.clone(), int(1)), x2.clone(), add(mul(acc.clone(), int(31)), div(x2, int(1 << 32)))])
        });
        if64(eq(i.clone(), int(0)), acc.clone(), step)
    });
    let m = main_printing(&mut pb, lp, vec![int(300_000_000), int(42), int(0)]);
    let c = r#"
#include <stdio.h>
#include <stdint.h>
int main(void) {
    uint64_t x = 42, acc = 0;
    for (int64_t i = 300000000; i != 0; i--) {
        x = x * 6364136223846793005ULL + 1442695040888963407ULL;
        acc = acc * 31 + (uint64_t)((int64_t)x / 4294967296LL);
    }
    printf("%lld\n", (long long)(int64_t)acc);
    return (int)(acc & 255);
}
"#;
    (pb.finish(m), c)
}

/// Total Collatz steps of 1..=n.
fn collatz() -> (Program, &'static str) {
    let mut pb = ProgramBuilder::new();
    let steps = pb.declare("steps", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(steps, |_, p| {
        let (m, s) = (l(&p[0]), l(&p[1]));
        let next = add(s.clone(), int(1));
        if64(
            eq(m.clone(), int(1)),
            s.clone(),
            if64(
                eq(rem(m.clone(), int(2)), int(0)),
                call(steps, vec![div(m.clone(), int(2)), next.clone()]),
                call(steps, vec![add(mul(m.clone(), int(3)), int(1)), next]),
            ),
        )
    });
    let outer = pb.declare("outer", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(outer, |_, p| {
        let (n, limit, acc) = (l(&p[0]), l(&p[1]), l(&p[2]));
        if64(
            lt(limit.clone(), n.clone()),
            acc.clone(),
            call(outer, vec![add(n.clone(), int(1)), limit, add(acc, call(steps, vec![n, int(0)]))]),
        )
    });
    let m = main_printing(&mut pb, outer, vec![int(1), int(2_000_000), int(0)]);
    let c = r#"
#include <stdio.h>
#include <stdint.h>
int main(void) {
    int64_t acc = 0;
    for (int64_t n = 1; n <= 2000000; n++) {
        int64_t m = n, s = 0;
        while (m != 1) { m = (m % 2 == 0) ? m / 2 : m * 3 + 1; s++; }
        acc += s;
    }
    printf("%lld\n", (long long)acc);
    return (int)(acc & 255);
}
"#;
    (pb.finish(m), c)
}

fn fib() -> (Program, &'static str) {
    let mut pb = ProgramBuilder::new();
    let f = pb.declare("fib", &[Ty::I64], Ty::I64);
    pb.define(f, |_, p| {
        let n = l(&p[0]);
        if64(lt(n.clone(), int(2)), n.clone(), add(call(f, vec![sub(n.clone(), int(1))]), call(f, vec![sub(n, int(2))])))
    });
    let m = main_printing(&mut pb, f, vec![int(38)]);
    let c = r#"
#include <stdio.h>
#include <stdint.h>
static int64_t fib(int64_t n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
int main(void) {
    int64_t r = fib(38);
    printf("%lld\n", (long long)r);
    return (int)(r & 255);
}
"#;
    (pb.finish(m), c)
}

/// Writes a[i] = i * 3 + 1 for 50 million 8-byte elements in the linear memory, then
/// sums them.
fn array() -> (Program, &'static str) {
    let n: i64 = 50_000_000;
    let mut pb = ProgramBuilder::new();
    let fill = pb.declare("fill", &[Ty::I64, Ty::I64, Ty::I64], Ty::Unit);
    pb.define(fill, |fb, p| {
        let (base, i, n) = (l(&p[0]), l(&p[1]), l(&p[2]));
        let body = fb.seq(
            store64(add(base.clone(), mul(i.clone(), int(8))), add(mul(i.clone(), int(3)), int(1))),
            call(fill, vec![base, add(i.clone(), int(1)), n.clone()]),
        );
        if_(lt(i, n), body, Expr::Unit, Ty::Unit)
    });
    let sum = pb.declare("sum", &[Ty::I64, Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(sum, |_, p| {
        let (base, i, n, acc) = (l(&p[0]), l(&p[1]), l(&p[2]), l(&p[3]));
        if64(
            lt(i.clone(), n.clone()),
            call(sum, vec![base.clone(), add(i.clone(), int(1)), n, add(acc.clone(), load64(add(base, mul(i, int(8)))))]),
            acc,
        )
    });
    let run = pb.func("run", &[], Ty::I64, |fb, _| {
        fb.let_(Ty::I64, mem_grow(int(8 * n)), |fb, base| {
            fb.seq(call(fill, vec![base.clone(), int(0), int(n)]), call(sum, vec![base, int(0), int(n), int(0)]))
        })
    });
    let m = main_printing(&mut pb, run, vec![]);
    let c = r#"
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
int main(void) {
    int64_t n = 50000000;
    int64_t *a = calloc(n, 8);
    for (int64_t i = 0; i < n; i++) a[i] = i * 3 + 1;
    int64_t acc = 0;
    for (int64_t i = 0; i < n; i++) acc += a[i];
    printf("%lld\n", (long long)acc);
    return (int)(acc & 255);
}
"#;
    (pb.finish(m), c)
}

/// 15,000 x 15,000 iterations with a data-dependent branch.
fn nested() -> (Program, &'static str) {
    let mut pb = ProgramBuilder::new();
    let inner = pb.declare("inner", &[Ty::I64, Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(inner, |fb, p| {
        let (j, i, n, acc) = (l(&p[0]), l(&p[1]), l(&p[2]), l(&p[3]));
        let step = fb.let_(Ty::I64, add(acc.clone(), mul(i.clone(), j.clone())), |_, a| {
            let a2 = if64(lt(j.clone(), a.clone()), sub(a.clone(), j.clone()), add(a, i.clone()));
            call(inner, vec![add(j.clone(), int(1)), i.clone(), n.clone(), a2])
        });
        if64(lt(j.clone(), n.clone()), step, acc)
    });
    let outer = pb.declare("outer", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(outer, |_, p| {
        let (i, n, acc) = (l(&p[0]), l(&p[1]), l(&p[2]));
        if64(
            lt(i.clone(), n.clone()),
            call(outer, vec![add(i.clone(), int(1)), n.clone(), call(inner, vec![int(0), i, n, acc.clone()])]),
            acc,
        )
    });
    let m = main_printing(&mut pb, outer, vec![int(0), int(15_000), int(0)]);
    let c = r#"
#include <stdio.h>
#include <stdint.h>
int main(void) {
    int64_t n = 15000, acc = 0;
    for (int64_t i = 0; i < n; i++)
        for (int64_t j = 0; j < n; j++) {
            int64_t a = (int64_t)((uint64_t)acc + (uint64_t)i * (uint64_t)j);
            acc = j < a ? a - j : a + i;
        }
    printf("%lld\n", (long long)acc);
    return (int)(acc & 255);
}
"#;
    (pb.finish(m), c)
}

/// A loop calling a function too large to inline (and `noinline` in C), 200 million
/// times.
fn calls() -> (Program, &'static str) {
    let mut pb = ProgramBuilder::new();
    let g = pb.func("g", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64, |fb, p| {
        let (x, y, z) = (l(&p[0]), l(&p[1]), l(&p[2]));
        fb.let_(Ty::I64, add(mul(x.clone(), int(3)), y.clone()), |fb, t| {
            fb.let_(Ty::I64, sub(mul(t.clone(), int(5)), z.clone()), |fb, u| {
                fb.let_(Ty::I64, add(mul(u.clone(), int(7)), mul(x.clone(), y.clone())), |_, v| {
                    if64(
                        lt(t.clone(), u.clone()),
                        add(sub(v.clone(), t.clone()), mul(z.clone(), int(11))),
                        sub(add(v.clone(), u.clone()), mul(add(x.clone(), int(13)), add(y.clone(), int(17)))),
                    )
                })
            })
        })
    });
    let lp = pb.declare("loop", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(lp, |_, p| {
        let (i, acc) = (l(&p[0]), l(&p[1]));
        if64(eq(i.clone(), int(0)), acc.clone(), call(lp, vec![sub(i.clone(), int(1)), call(g, vec![acc.clone(), i.clone(), add(acc, i)])]))
    });
    let twice = pb.func("twice", &[], Ty::I64, |_, _| add(call(lp, vec![int(100_000_000), int(1)]), call(g, vec![int(1), int(2), int(3)])));
    let lp2 = pb.func("start", &[], Ty::I64, |_, _| add(call(lp, vec![int(100_000_000), int(2)]), call(twice, vec![])));
    let m = main_printing(&mut pb, lp2, vec![]);
    let c = r#"
#include <stdio.h>
#include <stdint.h>
typedef uint64_t u;
__attribute__((noinline)) static int64_t g(int64_t x, int64_t y, int64_t z) {
    int64_t t = (int64_t)((u)x * 3 + (u)y);
    int64_t uu = (int64_t)((u)t * 5 - (u)z);
    int64_t v = (int64_t)((u)uu * 7 + (u)x * (u)y);
    return t < uu ? (int64_t)((u)v - (u)t + (u)z * 11)
                  : (int64_t)((u)v + (u)uu - ((u)x + 13) * ((u)y + 17));
}
static int64_t loop(int64_t i, int64_t acc) {
    for (; i != 0; i--) acc = g(acc, i, (int64_t)((u)acc + (u)i));
    return acc;
}
int main(void) {
    int64_t r = (int64_t)((u)loop(100000000, 2) + (u)loop(100000000, 1) + (u)g(1, 2, 3));
    printf("%lld\n", (long long)r);
    return (int)(r & 255);
}
"#;
    (pb.finish(m), c)
}

/// Runs `cmd` three times under `/usr/bin/time`; returns the least CPU time (user + sys)
/// of the child, and checks every run printed `want` (the first run sets it). CPU time
/// rather than wall time because the machine may be shared.
fn best_of_three(cmd: &[&std::ffi::OsStr], want: &mut Option<Vec<u8>>, what: &str, parse: fn(Vec<u8>) -> Vec<u8>) -> f64 {
    let mut best = f64::MAX;
    for _ in 0..3 {
        let times = scratch_path("time", "txt");
        let out = Command::new("/usr/bin/time").arg("-f").arg("%U %S").arg("-o").arg(&times).args(cmd).output().expect("run");
        let t = std::fs::read_to_string(&times).unwrap();
        let _ = std::fs::remove_file(&times);
        // A non-zero exit status adds a line before the times.
        let last = t.lines().last().unwrap_or_default();
        let cpu: f64 = last.split_whitespace().map(|x| x.parse::<f64>().unwrap()).sum();
        best = best.min(cpu);
        let out = parse(out.stdout);
        match want {
            None => *want = Some(out),
            Some(w) => assert_eq!(&out, w, "{} printed something else", what),
        }
    }
    best
}

fn plain(out: Vec<u8>) -> Vec<u8> {
    out
}

/// The output of the Node runner's single job.
fn node_output(out: Vec<u8>) -> Vec<u8> {
    let line = String::from_utf8(out).unwrap();
    let words: Vec<&str> = line.trim_end().split(' ').collect();
    assert_eq!(words[0], "OK", "{}", line);
    unhex(words[3])
}

#[test]
#[ignore]
fn benchmarks() {
    let filter: Vec<String> = std::env::args().skip(1).filter(|a| !a.starts_with('-') && a != "benchmarks").collect();
    let all: Vec<(&str, Bench)> =
        vec![("lcg", lcg), ("collatz", collatz), ("fib38", fib), ("array50m", array), ("nested", nested), ("calls", calls)];
    let mut rows = Vec::new();
    for (name, make) in all {
        if !filter.is_empty() && !filter.iter().any(|f| f == name) {
            continue;
        }
        let (p, c) = make();
        vow_backend::validate(&p).unwrap();
        let dir = scratch_path(name, "d");
        std::fs::create_dir_all(&dir).unwrap();
        let mut want = None;
        let mut times = Vec::new();
        for opt in MODES {
            let elf = emit_executable_with(&p, opt).unwrap();
            let path = dir.join(format!("vow-{}", opt));
            write_executable(&path, &elf);
            times.push(best_of_three(&[path.as_os_str()], &mut want, &format!("{} native optimize {}", name, opt), plain));
        }
        let (runner, spec) = node_job(&emit_wasm_with(&p, true).unwrap());
        let node = std::ffi::OsStr::new("node");
        times.push(best_of_three(&[node, runner.as_os_str(), spec.as_os_str()], &mut want, &format!("{} wasm", name), node_output));
        let src = dir.join("bench.c");
        std::fs::write(&src, c).unwrap();
        for level in ["-O0", "-O2"] {
            let exe = dir.join(format!("c{}", level));
            let ok = Command::new("clang").arg(level).arg("-o").arg(&exe).arg(&src).status().expect("clang");
            assert!(ok.success());
            times.push(best_of_three(&[exe.as_os_str()], &mut want, &format!("{} clang {}", name, level), plain));
        }
        eprintln!("{:10} {:?}", name, times);
        rows.push((name, times));
        let _ = std::fs::remove_dir_all(&dir);
    }
    eprintln!("\nCPU seconds (user + sys), best of three:\n| benchmark | native unopt | native opt | Wasm opt (Node) | clang -O0 | clang -O2 | opt / clang -O2 |");
    eprintln!("|---|---|---|---|---|---|---|");
    for (name, t) in rows {
        eprintln!("| {} | {:.3} | {:.3} | {:.3} | {:.3} | {:.3} | {:.2}x |", name, t[0], t[1], t[2], t[3], t[4], t[1] / t[4]);
    }
}

/// A program of `n` functions, each calling a few earlier ones, with arithmetic, lets,
/// branches and a self tail call in every tenth.
pub fn many_functions(n: usize) -> Program {
    let mut pb = ProgramBuilder::new();
    let mut fs = Vec::new();
    for k in 0..n {
        let f = pb.declare(&format!("f{}", k), &[Ty::I64, Ty::I64], Ty::I64);
        let earlier: Vec<FuncId> = fs.iter().rev().step_by(7).take(3).copied().collect();
        pb.define(f, |fb, p| {
            let (a, b) = (l(&p[0]), l(&p[1]));
            fb.let_(Ty::I64, add(mul(a.clone(), int(k as i64 + 1)), b.clone()), |fb, t| {
                fb.let_(Ty::I64, if64(lt(t.clone(), int(100)), sub(t.clone(), a.clone()), div(t.clone(), int(3))), |_, u| {
                    let mut e = add(u.clone(), rem(t.clone(), int(7)));
                    for g in &earlier {
                        e = add(e, call(*g, vec![u.clone(), int(k as i64)]));
                    }
                    if k % 10 == 9 {
                        if64(lt(a.clone(), int(1)), e, call(f, vec![sub(a, int(1)), u]))
                    } else {
                        e
                    }
                })
            })
        });
        fs.push(f);
    }
    let last = *fs.last().unwrap();
    let m = pb.func("main", &[], Ty::I64, |_, _| call(last, vec![int(3), int(4)]));
    pb.finish(m)
}

/// The processor time this process has used, which other work on the machine does not
/// change much. In steps of 10 ms.
#[cfg(windows)]
fn cpu_time() -> Duration {
    extern "system" {
        fn GetCurrentProcess() -> *mut std::ffi::c_void;
        fn GetProcessTimes(process: *mut std::ffi::c_void, made: *mut u64, ended: *mut u64, kernel: *mut u64, user: *mut u64) -> i32;
    }
    let (mut made, mut ended, mut kernel, mut user) = (0, 0, 0, 0);
    // SAFETY: each of the four has room for a `FILETIME`, which is 64 bits, in steps of 100 ns.
    let ok = unsafe { GetProcessTimes(GetCurrentProcess(), &mut made, &mut ended, &mut kernel, &mut user) };
    assert!(ok != 0, "{}", std::io::Error::last_os_error());
    Duration::from_nanos((kernel + user) * 100)
}

/// The same.
#[cfg(not(windows))]
fn cpu_time() -> Duration {
    let Ok(stat) = std::fs::read_to_string("/proc/self/stat") else {
        // macOS: minutes, seconds and hundredths.
        let ps = std::process::Command::new("ps").args(["-o", "time=", "-p", &std::process::id().to_string()]).output().expect("ps");
        let text = String::from_utf8(ps.stdout).expect("text");
        let (minutes, seconds) = text.trim().split_once(':').expect("minutes and seconds");
        return Duration::from_secs_f64(minutes.parse::<f64>().expect("a number") * 60.0 + seconds.parse::<f64>().expect("a number"));
    };
    // The fields after the command, which is in parentheses: utime and stime are 14 and 15.
    let fields: Vec<&str> = stat.rsplit(')').next().unwrap().split_whitespace().collect();
    let ticks: u64 = fields[11..13].iter().map(|t| t.parse::<u64>().unwrap()).sum();
    Duration::from_millis(ticks * 10)
}

/// The processor time of one run of `make`.
fn time_of(make: impl Fn()) -> Duration {
    let start = cpu_time();
    make();
    cpu_time() - start
}

/// The least of three runs of `make`, which other work on the machine makes longer.
fn least_time(make: impl Fn()) -> Duration {
    time_of(&make).min(time_of(&make)).min(time_of(&make))
}

#[test]
fn compile_time_of_a_few_thousand_functions() {
    let p = many_functions(3000);
    vow_backend::validate(&p).unwrap();
    let native = |optimize, validate| {
        let options = vow_backend::Options { optimize, bounds_checks: true, validate, ..Default::default() };
        drop(vow_backend::emit_native(&p, &options, host()).unwrap());
    };
    let mut report = Vec::new();
    let mut within = |what: String, took: Duration, limit: Duration| {
        report.push(format!("{what}: {took:?}"));
        assert!(took < limit, "{what} took {took:?}, and the limit is {limit:?}");
    };
    for opt in MODES {
        let wasm = least_time(|| drop(emit_wasm_with(&p, opt).unwrap()));
        within(format!("wasm optimize {opt}"), wasm, Duration::from_secs(2));
        within(format!("native optimize {opt}"), least_time(|| native(opt, false)), Duration::from_secs(2));
    }
    // Following the code costs a part of what making it does, on every machine. It is about a third here. The two take turns, and
    // there are more of them while it looks like too much: a slow stretch of the machine, or a slower core, is in one of the two only.
    let (mut made, mut checked) = (Duration::MAX, Duration::MAX);
    for round in 0..12 {
        made = made.min(time_of(|| native(true, false)));
        checked = checked.min(time_of(|| native(true, true)));
        if round >= 2 && checked < made * 7 / 4 {
            break;
        }
    }
    within("native with the check".into(), checked, made * 7 / 4);
    eprintln!("compile time for {} functions: {}", p.funcs.len(), report.join(", "));
}

/// Writes the benchmark executables to `$VOW_DUMP` for inspection (manual).
#[test]
#[ignore]
fn dump_executables() {
    let dir = std::path::PathBuf::from(std::env::var("VOW_DUMP").expect("VOW_DUMP"));
    for (name, make) in
        [("lcg", lcg as Bench), ("collatz", collatz), ("fib38", fib), ("array50m", array), ("nested", nested), ("calls", calls)]
    {
        let (p, _) = make();
        for opt in MODES {
            std::fs::write(dir.join(format!("{}-{}", name, opt)), emit_executable_with(&p, opt).unwrap()).unwrap();
        }
    }
}
