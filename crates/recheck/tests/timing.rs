//! Test 5: the rechecker takes at most three times as long as the kernel on the standard library and the examples.

mod common;

use std::sync::LazyLock;
use std::time::{Duration, Instant};

use common::*;
use vow_kernel::Env;
use vow_recheck::Rechecker;

#[test]
fn rechecker_within_3x_of_kernel() {
    let mut progs = vec![Program { name: "std".into(), sources: Vec::new(), retry: true }];
    let mut files: Vec<_> = std::fs::read_dir(repo().join("examples"))
        .map(|rd| rd.filter_map(|e| e.ok().map(|e| e.path())).filter(|p| p.extension().is_some_and(|x| x == "vow")).collect())
        .unwrap_or_default();
    files.sort();
    for f in files {
        progs.push(Program { name: f.display().to_string(), sources: vec![read(&f)], retry: true });
    }
    // Parse once; elaborate once (the kernel's elaborated output is the input of both).
    let elaborated: Vec<_> = progs.iter().filter_map(elaborate).collect();
    let n: usize = elaborated.iter().map(|e| e.decls.len()).sum();
    let mine = |es: &[Elaborated]| {
        let t = Instant::now();
        for e in es {
            let mut rc = Rechecker::new();
            for d in &e.decls {
                rc.add(d).expect("rechecker accepts");
            }
        }
        t.elapsed()
    };
    // Public API against public API (the kernel starts a thread per declaration).
    let t = Instant::now();
    for e in &elaborated {
        let mut env = Env::new();
        for d in &e.decls {
            env.check_decl(d).expect("kernel accepts its own output");
        }
    }
    let (tk, tr) = (t.elapsed(), mine(&elaborated));
    let ratio = tr.as_secs_f64() / tk.as_secs_f64().max(1e-9);
    // Printed only: one sample of each says little on a machine that does other work.
    eprintln!("timing (public APIs): {n} declarations; kernel {tk:?}, rechecker {tr:?}, ratio {ratio:.2}");
    // The comparison that counts: both on one thread with a big stack, so that neither hands anything to another
    // thread, in the time that the processor worked for this thread. Rounds alternate and the fastest of each side
    // is kept. So other work on the machine decides little.
    let job = Carry(elaborated);
    let Carry((best_k, best_r)) = vow_kernel::with_big_stack(move || {
        let Carry(elaborated) = { job };
        let (mut best_k, mut best_r) = (Duration::MAX, Duration::MAX);
        for _ in 0..7 {
            let start = worked();
            for e in &elaborated {
                let mut env = Env::new();
                for d in &e.decls {
                    env.check_decl(d).expect("kernel accepts its own output");
                }
            }
            let middle = worked();
            mine(&elaborated);
            best_k = best_k.min(middle - start);
            best_r = best_r.min(worked() - middle);
        }
        Carry((best_k, best_r))
    });
    let ratio2 = best_r.as_secs_f64() / best_k.as_secs_f64().max(1e-9);
    eprintln!("timing (kernel on one big stack, best of 7): kernel {best_k:?}, rechecker {best_r:?}, ratio {ratio2:.2}");
    // It is about 1.
    assert!(ratio2 < 3.0, "rechecker is {ratio2:.2}x the kernel on one stack (kernel {best_k:?}, rechecker {best_r:?})");
}

/// How long the processor has worked for this thread, where the system says that, and else the time.
fn worked() -> Duration {
    static START: LazyLock<Instant> = LazyLock::new(Instant::now);
    let ran = std::fs::read_to_string("/proc/thread-self/schedstat").ok();
    match ran.and_then(|t| t.split(' ').next()?.parse().ok()) {
        Some(ns) => Duration::from_nanos(ns),
        None => START.elapsed(),
    }
}

/// Moves a value to and from the kernel's big-stack thread, which runs while the caller
/// blocks.
struct Carry<T>(T);
// SAFETY: the value is only touched by one thread at a time; `with_big_stack` joins.
unsafe impl<T> Send for Carry<T> {}
