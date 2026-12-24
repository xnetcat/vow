//! `web/vow.js` with modules that have threads (`vow-threads.js`, `vow-worker.js`), as a program in JavaScript uses it:
//! `wasm_threads.mjs` has the cases, for `wasm_threads.vow`, in Node, Bun and Deno. What modules do when they
//! run as a program is in `parallel.rs`, and pages are in `ui.rs`.

mod common;

use common::*;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::Duration;

fn module(d: &TempDir) -> PathBuf {
    let module = d.path("threads.wasm");
    let source = root().join("crates/cli/tests/wasm_threads.vow");
    let built = vow(&["build", s(&source), "--target", "wasm", "--threads", "-o", s(&module)]);
    assert_eq!(built.status, Some(0), "{}{}", built.stdout, built.stderr);
    module
}

/// Runs `cases`, or all, in `engine`. The standard input is a pipe that has 200,000 bytes after a while.
fn cases(engine: &str, module: &PathBuf, web: Option<&PathBuf>, cases: &[&str]) -> Out {
    let mut c = Command::new("sh");
    let limit = if web.is_none() { "280" } else if engine == "node" { "15" } else { "90" };
    c.args(["-c", "(sleep 0.3; head -c 200000 /dev/zero) | timeout \"$@\"", "sh", limit, engine]);
    if engine == "deno" {
        c.args(["run", "--quiet", "--no-lock", "-A"]);
    }
    c.arg(root().join("crates/cli/tests/wasm_threads.mjs")).arg(module).args(cases).stdin(Stdio::null());
    if let Some(web) = web {
        c.env("VOW_WEB", web).env("VOW_LIMIT", if engine == "node" { "6000" } else { "60000" }).env("VOW_PROGRAMS", "40");
    }
    run_cmd(&mut c, Duration::from_secs(300))
}

#[test]
fn threads_from_javascript() {
    let d = TempDir::new("wasm-threads");
    let module = module(&d);
    let failed = Mutex::new(String::new());
    std::thread::scope(|scope| {
        for engine in engines() {
            let (module, failed) = (&module, &failed);
            scope.spawn(move || {
                let out = cases(engine, module, None, &[]);
                if out.status != Some(0) || out.timed_out || !out.stdout.is_empty() || !out.stderr.is_empty() {
                    *failed.lock().unwrap() += &format!("{engine}: {:?}\n{}{}\n", out.status, out.stdout, out.stderr);
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    assert!(failed.is_empty(), "{failed}");
}

/// Every step with which the threads wait for each other is needed: a case fails without it.
#[test]
fn what_the_host_does_is_needed() {
    // The file, what is taken out, what is there instead, and the case that finds it. Node and Bun end a worker that sleeps by
    // themselves, so what is there for Deno is seen in Deno.
    const MUTANTS: &[(&str, &str, &str, &str)] = &[
        ("worker", "    lock();\n    for (let from", "    for (let from", "output_of_threads"),
        ("worker", "=== 2) Atomics.notify(common, LOCK, 1); };", "=== 3) return; };", "output_of_threads"),
        ("worker", "while (Atomics.exchange(common, LOCK, 2) !== 0) {", "if (Atomics.exchange(common, LOCK, 2) !== 0) {", "output_of_threads"),
        ("worker", "    unlock();\n    tell();", "    unlock();", "output_of_threads"),
        ("worker", "        tell();\n        stay();", "        stay();", "long_texts"),
        ("worker", "      lock(); // for ever", "      // for ever", "the_end_cuts_no_text"),
        ("threads", "    Atomics.notify(common, TAIL);\n", "", "long_texts"),
        ("threads", "    Atomics.store(common, TOLD, 0);\n", "", "output_of_threads"),
        ("threads", "      Atomics.notify(to, 0);\n", "", "exports_start_threads_and_wait_for_them"),
        ("threads", "    drain(); // so that what was printed before the call is there\n", "", "output_of_threads"),
        ("threads", "          drain();\n          const { resolve }", "          const { resolve }", "output_of_threads"),
        ("threads", "          idle.push(self);\n", "", "workers_are_used_again"),
        ("threads", "workers.map((w) => w.terminate())", "[]", "a_deadlock_is_a_wait"),
        ("threads", "      while (!writing && Atomics.load(common, CLOSED) === 0 && Atomics.compareExchange(common, LOCK, 0, 1) !== 0) drain();\n", "", "the_end_cuts_no_text"),
        ("threads", "for (const w of workers) w.wake();", "", "a_hundred_programs_leave_no_worker"),
        ("worker", "          stay();\n        },\n        print_i64", "        },\n        print_i64", "a_hundred_programs_leave_no_worker"),
        ("worker", "          stay(); // it may have been woken\n", "", "a_hundred_programs_leave_no_worker"),
    ];
    let d = TempDir::new("wasm-threads-mutants");
    let module = module(&d);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let missed = Mutex::new(String::new());
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| {
                loop {
                    let k = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    let Some((file, from, to, case)) = MUTANTS.get(k) else { return };
                    let web = d.path(&format!("web{k}"));
                    std::fs::create_dir(&web).unwrap();
                    for name in ["vow.js", "vow-threads.js", "vow-worker.js"] {
                        let mut text = std::fs::read_to_string(root().join("web").join(name)).unwrap();
                        if name == format!("vow-{file}.js") {
                            assert_eq!(text.matches(from).count(), 1, "{name}: {from}");
                            text = text.replace(from, to);
                        }
                        std::fs::write(web.join(name), text).unwrap();
                    }
                    let engine = if case.starts_with("a_hundred") { "deno" } else { "node" };
                    if !engines().contains(&engine) {
                        continue;
                    }
                    let out = cases(engine, &module, Some(&web), &[case]);
                    if out.status == Some(0) && !out.timed_out {
                        *missed.lock().unwrap() += &format!("{case} does not find that {file} is without {from:?}\n");
                    } else if std::env::var_os("VOW_SHOW").is_some() {
                        eprintln!("{file} {from:?}\n    {}", out.stderr.lines().next().unwrap_or(""));
                    }
                }
            });
        }
    });
    let missed = missed.into_inner().unwrap();
    assert!(missed.is_empty(), "{missed}");
}
