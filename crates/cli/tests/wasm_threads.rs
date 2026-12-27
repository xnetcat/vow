//! `web/vow.js` with modules that have threads (`vow-threads.js`, `vow-worker.js`), as a program in JavaScript uses it:
//! `wasm_threads.mjs` has the cases, for `wasm_threads.vow`, in Node, Bun and Deno. What modules do when they
//! run as a program is in `parallel.rs`, and pages are in `ui.rs`.

mod common;

use common::*;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;
use std::time::Duration;

fn module(d: &TempDir) -> PathBuf {
    let module = d.path("threads.wasm");
    let source = root().join("crates/cli/tests/wasm_threads.vow");
    let built = vow(&["build", s(&source), "--target", "wasm", "--threads", "-o", s(&module)]);
    assert_eq!(built.status, Some(0), "{}{}", built.stdout, built.stderr);
    module
}

/// Runs `cases`, or all, in `engine`, which may have options, with the files in `web`. The standard input is a pipe that has
/// 200,000 bytes after a while. `fails`: a case is expected to fail, often because it does not end. `part`: see
/// `wasm_threads.mjs`.
fn cases(engine: &str, module: &PathBuf, web: &PathBuf, cases: &[&str], part: &str, fails: bool) -> Out {
    let limit = match (fails, engine) {
        (false, _) => 600,
        (true, "node") => 15,
        (true, _) => 60,
    };
    let mut words = engine.split(' ');
    let mut c = Command::new(words.next().unwrap());
    c.args(words);
    if engine == "deno" {
        c.args(["run", "--quiet", "--no-lock", "-A"]);
    }
    c.arg(root().join("crates/cli/tests/wasm_threads.mjs")).arg(module).args(cases).env("VOW_WEB", web).env("VOW_PART", part);
    if fails {
        c.env("VOW_LIMIT", if engine == "node" { "6000" } else { "40000" }).env("VOW_PROGRAMS", "40");
    }
    // On Windows the whole stack of each worker counts from its start, 32 MiB, and for all programs at once there is not enough.
    static ALONE: Mutex<()> = Mutex::new(());
    let _alone = cfg!(windows).then(|| ALONE.lock().unwrap_or_else(|e| e.into_inner()));
    run_fed(&mut c, Duration::from_secs(limit), |mut stdin| {
        std::thread::sleep(Duration::from_millis(300));
        let _ = std::io::Write::write_all(&mut stdin, &[0; 200_000]); // a program may have ended without reading it
    })
}

/// A directory with the files of `web/`, with each `(file, from, to)` of `changes` done.
fn changed_web(web: &std::path::Path, changes: &[(&str, &str, &str)]) {
    std::fs::create_dir(web).unwrap();
    for name in ["vow.js", "vow-threads.js", "vow-worker.js", "vow-net.js"] {
        let mut text = std::fs::read_to_string(root().join("web").join(name)).unwrap();
        for (file, from, to) in changes {
            if name == format!("vow-{file}.js") || name == format!("{file}.js") {
                assert_eq!(text.matches(from).count(), 1, "{name}: {from}");
                text = text.replace(from, to);
            }
        }
        std::fs::write(web.join(name), text).unwrap();
    }
}

/// What `print` in `vow-worker.js` does with a text of 13 bytes, while the thread has the lock of the output: it uses up the
/// stack in the middle of it, or goes no further after it.
const NO_STACK: (&str, &str, &str) = (
    "worker",
    "      put(head + 4, part);\n",
    "      if (part.length === 13) { const fall = () => 1 + fall(); fall(); }\n      put(head + 4, part);\n",
);
const NO_END: (&str, &str, &str) =
    ("worker", "      from += part.length;\n", "      from += part.length;\n      if (part.length === 13) for (tell();;);\n");
/// Of two threads that print 13 bytes each, one has the lock and waits until the other has ended the program, which it does
/// because its stack is used up in front of the lock. Then the stack of the first one ends, too. The word 8 of `common` is free.
const TWO_ENDS: [(&str, &str, &str); 2] = [
    ("worker", "    lock();\n    for (let from", "    const fall = () => 1 + fall(), second = bytes.length === 13 && Atomics.add(common, 8, 1) === 1;\n    \
     if (second) { while (Atomics.load(common, LOCK) === 0) Atomics.wait(common, LOCK, 0, 1); fall(); }\n    lock();\n    for (let from"),
    ("worker", "      put(head + 4, part);\n",
     "      if (part.length === 13) { while (Atomics.load(common, OVER) === 0) Atomics.wait(common, OVER, 0, 1); fall(); }\n      put(head + 4, part);\n"),
];

#[test]
fn threads_from_javascript() {
    let d = TempDir::new("wasm-threads");
    let (module, web) = (module(&d), root().join("web"));
    let failed = Mutex::new(String::new());
    std::thread::scope(|scope| {
        for (engine, part) in engines().iter().flat_map(|e| [(e, "0/2"), (e, "1/2")]) {
            let (module, web, failed) = (&module, &web, &failed);
            scope.spawn(move || {
                let out = cases(engine, module, web, &[], part, false);
                if out.status != Some(0) || out.timed_out || !out.stdout.is_empty() || !out.stderr.is_empty() {
                    *failed.lock().unwrap() += &format!("{engine}: {:?}\n{}{}\n", out.status, out.stdout, out.stderr);
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    assert!(failed.is_empty(), "{failed}");
}

/// The stack may end anywhere, also inside `print`, while other threads wait for the lock that the thread has.
#[test]
fn where_the_stack_ends() {
    let d = TempDir::new("wasm-threads-stack");
    let module = module(&d);
    let (no_stack, no_end, two_ends) = (d.path("no-stack"), d.path("no-end"), d.path("two-ends"));
    changed_web(no_stack.as_ref(), &[NO_STACK]);
    changed_web(two_ends.as_ref(), &TWO_ENDS);
    changed_web(no_end.as_ref(), &[NO_END]);
    let web = root().join("web");
    let failed = Mutex::new(String::new());
    std::thread::scope(|scope| {
        for engine in engines() {
            let mut runs = vec![(*engine, &no_stack, "the_stack_ends_inside_print"), (*engine, &two_ends, "the_stack_ends_in_two_threads")];
            if *engine == "node" {
                runs.push(("node", &no_end, "a_thread_that_does_nothing_more")); // the others cannot end a worker in a loop
                                                                                 // Without Liftoff, so that calls take the same room all the time.
                runs.push(("node --no-liftoff", &web, "the_stack_ends_anywhere"));
            }
            for (engine, web, case) in runs {
                let (module, failed) = (&module, &failed);
                scope.spawn(move || {
                    let out = cases(engine, module, web, &[case], "0/1", false);
                    if out.status != Some(0) || out.timed_out || !out.stdout.is_empty() || !out.stderr.is_empty() {
                        *failed.lock().unwrap() += &format!("{engine}: {:?}\n{}{}\n", out.status, out.stdout, out.stderr);
                    }
                });
            }
        }
    });
    let failed = failed.into_inner().unwrap();
    assert!(failed.is_empty(), "{failed}");
}

/// How often a case may miss a fault.
const TRIES: usize = 5;

/// Every step with which the threads wait for each other is needed: a case fails without it.
#[test]
fn what_the_host_does_is_needed() {
    // The file, what is taken out, what is there instead, and the case that finds it. Node and Bun end a worker that sleeps by
    // themselves, so what is there for Deno is seen in Deno.
    const MUTANTS: &[(&str, &str, &str, &str)] = &[
        ("worker", "    lock();\n    for (let from", "    for (let from", "output_of_threads"),
        ("worker", "    if (before === 2) Atomics.notify(common, LOCK, 1);\n", "", "output_of_threads"),
        ("worker", "while (Atomics.exchange(common, LOCK, 2) !== 0) {", "if (Atomics.exchange(common, LOCK, 2) !== 0) {", "output_of_threads"),
        ("worker", "    unlock();\n    tell();", "    unlock();", "output_of_threads"),
        ("worker", "        tell();\n        stay();", "        stay();", "long_texts"),
        ("worker", "    if (!held) lock(); // for ever", "    // for ever", "the_end_cuts_no_text"),
        ("threads", "    Atomics.notify(common, TAIL);\n", "", "long_texts"),
        ("threads", "    Atomics.store(common, TOLD, 0);\n", "", "output_of_threads"),
        ("threads", "      Atomics.notify(to, 0);\n", "", "a_late_answer_wakes_the_thread"),
        ("threads", "    drain(); // so that what was printed before the call is there\n", "", "output_of_threads"),
        ("threads", "          drain();\n          const { resolve }", "          const { resolve }", "output_of_threads"),
        ("threads", "          idle.push(self);\n", "", "workers_are_used_again"),
        ("threads", "workers.map((w) => w.terminate())", "[]", "a_deadlock_is_a_wait"),
        ("threads", "      while (!held && Atomics.load(common, CLOSED) === 0 && Atomics.compareExchange(common, LOCK, 0, 1) !== 0 && waits()) drain();\n", "", "the_end_cuts_no_text"),
        ("threads", "for (const w of workers) w.wake();", "", "a_hundred_programs_leave_no_worker"),
        ("worker", "          stay();\n        },\n        print_i64", "        },\n        print_i64", "a_hundred_programs_leave_no_worker"),
        ("worker", "        tick,\n", "        tick: () => {},\n", "a_busy_thread_is_ended"),
        ("worker", "        tick,\n", "        tick: stay,\n", "patience_in_workers"),
        ("worker", "        since = null;\n        return slept", "        return slept", "patience_in_workers"),
        ("worker", "        limit = m.limit;\n        since = null;\n", "        limit = m.limit;\n", "patience_in_workers"),
        ("vow", "    if (team?.runs()) ", "    if (false) ", "one_main"),
        ("threads", "    take();\n    if (pieces", "    drain();\n    if (pieces", "no_code_of_the_page_inside_the_runtime"),
        ("threads", "      deliver();\n      return f();", "      return f();", "output_calls_the_program_before_the_next_text"),
        ("worker", "still(() => new WebAssembly.Instance(m.module, env))", "new WebAssembly.Instance(m.module, env)", "a_thread_begins_while_the_memory_stands_still"),
        ("worker", "        stay();\n        Atomics.wait(words", "        Atomics.wait(words", "a_thread_begins_while_the_memory_stands_still"),
        ("worker", "      if (held) unlock(); // the first one waits for it\n", "", "the_stack_ends_in_two_threads"),
        ("threads", " && waits()) drain();", ") drain();", "a_thread_that_does_nothing_more"),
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
                    let mut changes = match *case {
                        "the_stack_ends_in_two_threads" => TWO_ENDS.to_vec(),
                        "a_thread_that_does_nothing_more" => vec![NO_END],
                        _ => Vec::new(),
                    };
                    changes.push((file, from, to));
                    changed_web(web.as_ref(), &changes);
                    // Bun asks a worker to leave, which has to come out of its loop for that.
                    let engine = if case.starts_with("a_hundred") {
                        "deno"
                    } else if from.contains("Atomics.wait(words") || from.contains("tick") {
                        "bun"
                    } else {
                        "node"
                    };
                    if !engines().contains(&engine) {
                        continue;
                    }
                    // Some of them make a race, which does not go wrong each time.
                    let found = (0..TRIES)
                        .map(|_| cases(engine, &module, &web, &[case], "0/1", true))
                        .find(|out| out.status != Some(0) || out.timed_out);
                    let Some(out) = found else {
                        *missed.lock().unwrap() += &format!("{case} does not find that {file} is without {from:?}\n");
                        continue;
                    };
                    if std::env::var_os("VOW_SHOW").is_some() {
                        eprintln!("{file} {from:?}\n    {}", out.stderr.lines().next().unwrap_or(""));
                    }
                }
            });
        }
    });
    let missed = missed.into_inner().unwrap();
    assert!(missed.is_empty(), "{missed}");
}
