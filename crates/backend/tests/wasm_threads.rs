//! WebAssembly modules with threads (`wasmpar.rs`): what they ask of their host, and what
//! happens when it cannot give that. What the threads compute is in `par.rs`.

mod common;
use common::race::{End, Host, Machine, Module};
use common::*;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use vow_backend::Vectors;

const LOCK: i64 = 1024;
const DONE: i64 = 1152;

/// The steps one after the other, and then `last`.
fn seqs(fb: &mut Fb, steps: Vec<Expr>, last: Expr) -> Expr {
    steps.into_iter().rev().fold(last, |rest, s| fb.seq(s, rest))
}

fn lock() -> Expr {
    prim(PrimOp::Lock, vec![int(LOCK)])
}

fn unlock() -> Expr {
    prim(PrimOp::Unlock, vec![int(LOCK)])
}

/// `count(n)` takes a time in proportion to `n`, and is `n`.
fn count(pb: &mut ProgramBuilder) -> FuncId {
    let count = pb.declare("count", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(count, |_, p| {
        let more = call(count, vec![sub(p[0].clone(), int(1)), add(p[1].clone(), int(1))]);
        if_(eq(p[0].clone(), int(0)), p[1].clone(), more, Ty::I64)
    });
    count
}

/// `finish()` counts the thread, and `join(n)` waits for `n` of them.
fn finish_and_join(pb: &mut ProgramBuilder) -> (FuncId, FuncId) {
    let finish = pb.func("finish", &[], Ty::Unit, |fb, _| {
        let one = prim(PrimOp::StoreWord, vec![int(DONE), add(load64(int(DONE)), int(1))]);
        seqs(fb, vec![lock(), one, unlock(), prim(PrimOp::Wake, vec![int(DONE), int(1 << 20)])], Expr::Unit)
    });
    let join = pb.declare("join", &[Ty::I64], Ty::Unit);
    pb.define(join, |fb, p| {
        fb.let_(Ty::I64, prim(PrimOp::LoadWord, vec![int(DONE)]), |fb, n| {
            let more = fb.seq(prim(PrimOp::Wait, vec![int(DONE), n.clone(), int(-1)]), call(join, vec![p[0].clone()]));
            if_(eq(n, p[0].clone()), Expr::Unit, more, Ty::Unit)
        })
    });
    (finish, join)
}

fn main_of(mut pb: ProgramBuilder, steps: impl FnOnce(&mut Fb) -> Vec<Expr>) -> Program {
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let steps = steps(fb);
        seqs(fb, steps, int(0))
    });
    pb.finish(main)
}

/// `main` prints the sum of two calls that may run at the same time.
fn a_par() -> Program {
    let mut pb = ProgramBuilder::new();
    let count = count(&mut pb);
    main_of(pb, |fb| {
        let calls: Vec<ParCall> =
            (1..3).map(|i| ParCall { local: fb.fresh(Ty::I64), func: count, args: vec![int(i * 1000), int(0)] }).collect();
        let sum = add(Expr::Local(calls[0].local), Expr::Local(calls[1].local));
        vec![Expr::Par { calls, body: Box::new(print(sum)) }]
    })
}

/// `main` starts `n` threads, and waits for them.
fn spawns(n: i64) -> Program {
    let mut pb = ProgramBuilder::new();
    let (finish, join) = finish_and_join(&mut pb);
    main_of(pb, |_| (0..n).map(|_| Expr::Spawn { func: finish, args: vec![] }).chain([call(join, vec![int(n)]), print(int(7))]).collect())
}

/// The same with threads that all wait for each other, so that none ends before the last one is there.
fn waits_for_all(n: i64) -> Program {
    let mut pb = ProgramBuilder::new();
    let (finish, join) = finish_and_join(&mut pb);
    let both = pb.func("both", &[], Ty::Unit, |fb, _| fb.seq(call(finish, vec![]), call(join, vec![int(n)])));
    main_of(pb, |_| (0..n).map(|_| Expr::Spawn { func: both, args: vec![] }).chain([call(join, vec![int(n)]), print(int(7))]).collect())
}

/// Only locks: something in the host may still call it from two threads.
fn a_lock() -> Program {
    main_of(ProgramBuilder::new(), |_| vec![lock(), print(int(1)), unlock()])
}

fn face(p: &Program, threads: bool) -> (String, String) {
    let wasm = vow_backend::emit_wasm(p, &Options { threads, ..Options::default() }).expect("emit");
    let (face, run) = run_wasm_sessions(&[(wasm, vec![("main", vec![])])]).remove(0).expect("it runs");
    assert_eq!(run.exits, [Exit::Return(0)]);
    face
}

/// What a module with threads imports and exports, and that one without them is as before.
#[test]
fn the_interface() {
    let of = |imports: &str, exports: &str| (imports.to_string(), exports.to_string());
    assert_eq!(face(&a_par(), false), of("vow.print_i64:function", "main:function"));
    assert_eq!(
        face(&a_par(), true),
        of(
            "vow.print_i64:function,vow.tick:function,vow.cannot:function,vow.sleeping:function,wasi.thread-spawn:function,vow.sleeps:global,vow.processors:global,vow.memory:memory",
            "main:function,memory:memory,wasi_thread_start:function"
        )
    );
    for threads in [false, true] {
        assert_eq!(
            face(&spawns(2), threads),
            of(
                "vow.print_i64:function,vow.tick:function,vow.cannot:function,vow.sleeping:function,wasi.thread-spawn:function,vow.sleeps:global,vow.memory:memory",
                "main:function,memory:memory,wasi_thread_start:function"
            )
        );
        assert_eq!(
            face(&a_lock(), threads),
            of(
                "vow.print_i64:function,vow.tick:function,vow.cannot:function,vow.sleeping:function,vow.sleeps:global,vow.memory:memory",
                "main:function,memory:memory"
            )
        );
    }
    // To be asked for threads changes nothing in a program that has no use for them.
    let mut pb = ProgramBuilder::new();
    let count = count(&mut pb);
    let p = main_of(pb, |_| vec![store64(int(64), call(count, vec![int(5), int(0)])), print(load64(int(64)))]);
    for optimize in MODES {
        let emit = |threads| vow_backend::emit_wasm(&p, &Options { optimize, threads, ..Options::default() }).unwrap();
        assert_eq!(emit(true), emit(false));
    }
}

/// The names that such a module has for its threads are not free for the program.
#[test]
fn names_for_threads() {
    let with = |imports: Option<&str>, export: Option<&str>, spawns: bool| {
        let mut pb = ProgramBuilder::new();
        let nothing = pb.func("nothing", &[], Ty::Unit, |_, _| Expr::Unit);
        let import = imports.map(|name| pb.import("wasi", name, &[Ty::I64], Ty::I64));
        let other = pb.func("other", &[], Ty::I64, |_, _| import.map_or(int(1), |i| call_import(i, vec![int(1)])));
        if let Some(name) = export {
            pb.export(name, other);
        }
        let p = main_of(pb, |_| if spawns { vec![Expr::Spawn { func: nothing, args: vec![] }] } else { vec![] });
        vow_backend::emit_wasm(&p, &Options { threads: true, ..Options::default() }).map(|_| ()).map_err(|e| (e.kind, e.message))
    };
    let refused = |r: Result<(), (ErrorKind, String)>, what: &str| {
        let (kind, message) = r.unwrap_err();
        assert!(kind == ErrorKind::Unsupported && message.contains(what), "{message}");
    };
    refused(with(Some("thread-spawn"), None, true), "the import wasi.thread-spawn");
    refused(with(None, Some("wasi_thread_start"), true), "the export wasi_thread_start");
    assert_eq!(with(Some("thread-spawned"), Some("wasi_thread_started"), true), Ok(()));
    // Without threads they are names like any other.
    assert_eq!(with(Some("thread-spawn"), Some("wasi_thread_start"), false), Ok(()));
}

/// A job for one run of `main` in an engine whose host gives less than usual.
fn run_with(p: &Program, limits: &str) -> Vec<Result<Outcome, String>> {
    let modules = NATIVE_MODES.map(|mode| emit_wasm_threads(p, mode));
    engines().into_iter().flat_map(|engine| run_wasm_limited(engine, &modules, limits)).collect()
}

/// A host that gives no more threads: a `Spawn` ends the program, and a `Par` does without.
#[test]
fn no_more_threads() {
    for (n, given) in [(1, 0), (5, 3)] {
        for run in run_with(&waits_for_all(n), &format!("\"threads\":{given}")) {
            let e = run.unwrap_err();
            assert!(e.contains("no thread"), "{e}");
        }
        // With enough of them the same program ends.
        for run in run_with(&waits_for_all(n), &format!("\"threads\":{n}")) {
            assert_eq!(run, Ok(Outcome::returned(&[7], 0)));
        }
    }
    for run in run_with(&a_par(), "\"threads\":0") {
        assert_eq!(run, Ok(Outcome::returned(&[3000], 0)));
    }
    let module = machine_module(&a_par());
    for seed in 0..20 {
        for threads in 0..3 {
            let mut m = Machine::new(&module, Host { seed, threads, ..Host::default() });
            assert_eq!((m.main(), &m.output[..]), (End::Returned(0), &b"3000\n"[..]));
            assert!(m.started <= threads);
        }
    }
}

fn machine_module(p: &Program) -> Module {
    Module::new(&vow_backend::emit_wasm(p, &Options { threads: true, vectors: Vectors::Off, ..Options::default() }).unwrap())
}

/// One thread makes the memory larger and tells another one the address, again and again, and that one uses it at once,
/// with the lock still held: an engine that has not told it of the new size has no other chance to do so. In every kind of
/// access; and in Node also without the guard pages with which it does without the size in an ordinary one.
#[test]
fn memory_that_was_just_made() {
    const BOX: i64 = 1280;
    const ROUNDS: i64 = 40;
    const STEP: i64 = 8 << 20;
    type Use = fn(Expr) -> Expr;
    let uses: [(&str, Use); 6] = [
        ("load", load64),
        ("load_word", |at| prim(PrimOp::LoadWord, vec![at])),
        ("store", |at| store64(at, int(7))),
        ("store_word", |at| prim(PrimOp::StoreWord, vec![at, int(7)])),
        ("fill", |at| fill64(at, int(60), int(-1))),
        ("fill with a pattern", |at| fill64(at, int(60), int(7))),
    ];
    let program = |access: Use, loads: bool| {
        let mut pb = ProgramBuilder::new();
        let (finish, join) = finish_and_join(&mut pb);
        // After the lock was given back, so that the other one gets it.
        let pause = pb.declare("pause", &[Ty::I64], Ty::Unit);
        pb.define(pause, |fb, p| {
            let more = fb.seq(prim(PrimOp::StoreWord, vec![int(8), p[0].clone()]), call(pause, vec![sub(p[0].clone(), int(1))]));
            if_(eq(p[0].clone(), int(0)), Expr::Unit, more, Ty::Unit)
        });
        let give = pb.declare("give", &[Ty::I64], Ty::Unit);
        pb.define(give, |fb, p| {
            let n = p[0].clone();
            let full = seqs(fb, vec![unlock(), call(pause, vec![int(500)])], call(give, vec![n.clone()]));
            let fill = seqs(
                fb,
                vec![store64(int(BOX), add(mem_grow(int(STEP)), int(STEP - 512))), unlock()],
                call(give, vec![sub(n.clone(), int(1))]),
            );
            let look = fb.seq(lock(), if_(eq(load64(int(BOX)), int(0)), fill, full, Ty::Unit));
            if_(eq(n, int(0)), call(finish, vec![]), look, Ty::Unit)
        });
        let take = pb.declare("take", &[Ty::I64, Ty::I64], Ty::I64);
        pb.define(take, |fb, p| {
            let (n, sum) = (p[0].clone(), p[1].clone());
            let look = fb.let_(Ty::I64, load64(int(BOX)), |fb, at| {
                let none = seqs(fb, vec![unlock(), call(pause, vec![int(500)])], call(take, vec![n.clone(), sum.clone()]));
                let more = |sum| call(take, vec![sub(n.clone(), int(1)), sum]);
                let empty = |fb: &mut Fb, last| seqs(fb, vec![store64(int(BOX), int(0)), unlock()], last);
                let some = if loads {
                    fb.let_(Ty::I64, access(at.clone()), |fb, x| empty(fb, more(add(sum.clone(), add(x, int(1))))))
                } else {
                    let rest = empty(fb, more(add(sum.clone(), int(1))));
                    fb.seq(access(at.clone()), rest)
                };
                if_(eq(at, int(0)), none, some, Ty::I64)
            });
            let look = fb.seq(lock(), look);
            if_(eq(n, int(0)), sum.clone(), look, Ty::I64)
        });
        main_of(pb, |_| {
            vec![
                Expr::Spawn { func: give, args: vec![int(ROUNDS)] },
                print(call(take, vec![int(ROUNDS), int(0)])),
                call(join, vec![int(1)]),
            ]
        })
    };
    let modules: Vec<Vec<u8>> = uses
        .iter()
        .enumerate()
        .flat_map(|(i, (_, access))| NATIVE_MODES.map(|mode| emit_wasm_threads(&program(*access, i < 2), mode)))
        .collect();
    let bare = "node --disable-wasm-trap-handler";
    let known =
        Command::new("node").args(["--disable-wasm-trap-handler", "-e", "0"]).stderr(Stdio::null()).status().is_ok_and(|s| s.success());
    std::thread::scope(|scope| {
        for engine in engines().into_iter().chain(known.then_some(bare)) {
            let modules = &modules;
            scope.spawn(move || {
                for (i, run) in run_wasm_batch_in(engine, modules).into_iter().enumerate() {
                    let (what, mode) = (uses[i / NATIVE_MODES.len()].0, NATIVE_MODES[i % NATIVE_MODES.len()]);
                    assert_eq!(run, Ok(Outcome::returned(&[ROUNDS], 0)), "{what} {mode:?} in {engine}");
                }
            });
        }
    });
}

/// The host tells one thread an address that it has from another one: an argument of an export. In every kind of
/// access there, and in both emitters, the thread knows the size of the memory; and where the module looks at it again
/// is needed.
#[test]
fn an_address_from_the_host() {
    let mut pb = ProgramBuilder::new();
    let (finish, join) = finish_and_join(&mut pb);
    // The last 1024 bytes of new memory.
    let new = pb.func("new", &[Ty::I64], Ty::I64, |fb, p| {
        fb.let_(Ty::I64, add(mem_grow(p[0].clone()), sub(p[0].clone(), int(1024))), |fb, at| fb.seq(store64(at.clone(), int(7)), at))
    });
    let at = |p: &[Expr]| p[0].clone();
    let uses = [
        pb.func("load", &[Ty::I64], Ty::I64, |_, p| load64(at(p))),
        pb.func("load_word", &[Ty::I64], Ty::I64, |_, p| prim(PrimOp::LoadWord, vec![at(p)])),
        pb.func("store", &[Ty::I64, Ty::Bool], Ty::Unit, |_, p| store64(at(p), int(8))),
        pb.func("store_word", &[Ty::I64], Ty::Unit, |_, p| prim(PrimOp::StoreWord, vec![at(p), int(9)])),
        pb.func("zero", &[Ty::I64], Ty::Unit, |_, p| fill64(at(p), int(100), int(0))),
        pb.func("fill", &[Ty::I64], Ty::F64, |fb, p| fb.seq(fill64(at(p), int(100), int(3)), Expr::F64(0))),
        pb.func("wake", &[Ty::I64], Ty::Unit, |_, p| prim(PrimOp::Wake, vec![at(p), int(1)])),
    ];
    let names = ["load", "load_word", "store", "store_word", "zero", "fill", "wake"];
    pb.export("new", new);
    names.iter().zip(uses).for_each(|(name, f)| pb.export(name, f));
    let p = main_of(pb, |_| vec![Expr::Spawn { func: finish, args: vec![] }, call(join, vec![int(1)])]);
    for optimize in MODES {
        let module = Module::new(
            &vow_backend::emit_wasm(&p, &Options { threads: true, optimize, vectors: Vectors::Off, ..Options::default() }).unwrap(),
        );
        let [_, refreshes] = module.refreshes();
        assert_eq!(refreshes.len(), names.len() + 1);
        let calls = |module: &Module, name: &str| {
            let mut m = Machine::new(module, Host::default());
            assert!(matches!(m.call("new", &[1024]), End::Returned(_)));
            let end = m.call_other("new", &[1 << 21]);
            let End::Returned(at) = end else { panic!("{end:?}") };
            m.call(name, if name == "store" { vec![at, 1] } else { vec![at] }.as_slice())
        };
        for name in names {
            let end = calls(&module, name);
            assert!(matches!(end, End::Returned(_)), "{name}: {end:?}");
            let needed = refreshes.iter().any(|at| {
                let mut m = module.clone();
                m.leave_out(*at);
                matches!(calls(&m, name), End::Race(e) if e.contains("beyond the size"))
            });
            assert!(needed, "{name}");
        }
    }
}

/// More threads than there are blocks: the last one has no place.
#[test]
fn too_many_threads() {
    let mut pb = ProgramBuilder::new();
    let forever = pb.func("forever", &[], Ty::Unit, |_, _| prim(PrimOp::Wait, vec![int(64), int(0), int(-1)]));
    let start = pb.declare("start", &[Ty::I64], Ty::Unit);
    pb.define(start, |fb, p| {
        let one =
            seqs(fb, vec![print(p[0].clone()), Expr::Spawn { func: forever, args: vec![] }], call(start, vec![add(p[0].clone(), int(1))]));
        if_(eq(p[0].clone(), int(2000)), Expr::Unit, one, Ty::Unit)
    });
    let p = main_of(pb, |_| vec![call(start, vec![int(0)])]);
    let module = machine_module(&p);
    let mut m = Machine::new(&module, Host { threads: 5000, ..Host::default() });
    let End::Trap(e) = m.main() else { panic!("it has to end") };
    assert!(e.starts_with("no thread"), "{e}");
    assert!(m.output.ends_with(b"\n1024\n"), "{:?}", String::from_utf8_lossy(&m.output[m.output.len() - 20..]));
}

/// The thread that may not sleep (a page's main thread) makes the calls of a `Par` itself, waits for a
/// lock without sleeping, and cannot wait for an event.
#[test]
fn a_thread_that_may_not_sleep() {
    for run in run_with(&a_par(), "\"sleeps\":false") {
        assert_eq!(run, Ok(Outcome::returned(&[3000], 0)));
    }
    for run in run_with(&spawns(3), "\"sleeps\":false") {
        // The threads may all be done before it looks.
        assert!(
            run.clone().is_ok_and(|o| o == Outcome::returned(&[7], 0)) || run.clone().is_err_and(|e| e.contains("would sleep")),
            "{run:?}"
        );
    }
    // Four threads that take a lock again and again, and this one, too.
    let mut pb = ProgramBuilder::new();
    let (finish, _) = finish_and_join(&mut pb);
    let turns = pb.declare("turns", &[Ty::I64], Ty::Unit);
    pb.define(turns, |fb, p| {
        let steps = vec![lock(), store64(int(64), add(load64(int(64)), int(1))), unlock()];
        let more = seqs(fb, steps, call(turns, vec![sub(p[0].clone(), int(1))]));
        if_(eq(p[0].clone(), int(0)), call(finish, vec![]), more, Ty::Unit)
    });
    // Looks until all are done.
    let look = pb.declare("look", &[], Ty::I64);
    pb.define(look, |fb, _| {
        let all = fb.let_(Ty::I64, load64(int(64)), |fb, n| fb.seq(unlock(), n));
        let again = fb.seq(unlock(), call(look, vec![]));
        fb.seq(lock(), if_(eq(load64(int(DONE)), int(5)), all, again, Ty::I64))
    });
    let p = main_of(pb, |fb| {
        let threads = (0..4).map(|_| Expr::Spawn { func: turns, args: vec![int(100)] }).collect();
        vec![seqs(fb, threads, Expr::Unit), call(turns, vec![int(100)]), print(call(look, vec![]))]
    });
    for run in run_with(&p, "\"sleeps\":false") {
        assert_eq!(run, Ok(Outcome::returned(&[500], 0)));
    }
    let mut module = machine_module(&p);
    module.hurry();
    for seed in 0..40 {
        let mut m = Machine::new(&module, Host { seed, sleeps: false, ..Host::default() });
        assert_eq!((m.main(), &m.output[..]), (End::Returned(0), &b"500\n"[..]), "order {seed}");
    }
}

/// Several threads ask for memory until there is none: the program ends with 134, once.
#[test]
fn memory_runs_out() {
    let mut pb = ProgramBuilder::new();
    let (_, join) = finish_and_join(&mut pb);
    let grow = pb.declare("grow", &[], Ty::Unit);
    pb.define(grow, |fb, _| {
        let more = grow_or_end(fb, int(100_000));
        fb.let_(Ty::I64, more, |fb, at| fb.seq(store64(at.clone(), at), call(grow, vec![])))
    });
    let p = main_of(pb, |_| (0..4).map(|_| Expr::Spawn { func: grow, args: vec![] }).chain([call(join, vec![int(4)])]).collect());
    for run in run_with(&p, "\"pages\":300") {
        assert_eq!(run, Ok(Outcome { output: vec![], exit: Exit::Abort(134) }));
    }
    let module = machine_module(&p);
    for seed in 0..40 {
        assert_eq!(Machine::new(&module, Host { seed, ..Host::default() }).main(), End::Abort(134), "order {seed}");
    }
    // Others may still take the lock, as the host does to look at the memory: it is given back, at both places
    // where the memory cannot be had. Without that call it is not.
    for (asks, place) in [(100_000, 1), (1 << 40, 0), (-1, 0)] {
        let mut pb = ProgramBuilder::new();
        let grow = pb.declare("grow", &[], Ty::Unit);
        pb.define(grow, |fb, _| {
            let more = grow_or_end(fb, int(asks));
            fb.let_(Ty::I64, more, |fb, at| fb.seq(store64(at.clone(), at), call(grow, vec![])))
        });
        let module = machine_module(&main_of(pb, |_| vec![lock(), call(grow, vec![])]));
        let mut m = Machine::new(&module, Host::default());
        assert_eq!((m.main(), m.grow_lock()), (End::Abort(134), 0), "{asks}");
        let mut calls: Vec<_> = (0..4).flat_map(|i| module.calls(module.runtime() + i)).collect();
        calls.retain(|at| module.refuses_after(*at));
        assert_eq!(calls.len(), 2, "{calls:?}");
        let mut without = module.clone();
        without.leave_out(calls[place]);
        let mut m = Machine::new(&without, Host::default());
        assert_eq!(m.main(), End::Abort(134), "{asks}");
        assert_ne!(m.grow_lock(), 0, "{asks}: nothing shows that the call at {:?} is needed", calls[place]);
    }
}

/// One thread ends the program while others compute, wait for a lock and wait for ever.
#[test]
fn any_thread_ends_the_program() {
    let mut pb = ProgramBuilder::new();
    let (_, join) = finish_and_join(&mut pb);
    let count = count(&mut pb);
    let end = pb.func("end", &[Ty::I64], Ty::Unit, |fb, p| {
        seqs(fb, vec![lock(), store64(int(64), call(count, vec![int(1000), int(0)]))], abort(p[0].clone()))
    });
    let forever = pb.declare("forever", &[], Ty::Unit);
    pb.define(forever, |fb, _| fb.seq(prim(PrimOp::StoreWord, vec![int(72), int(1)]), call(forever, vec![])));
    let p = main_of(pb, |_| {
        let threads = (0..2)
            .map(|_| Expr::Spawn { func: forever, args: vec![] })
            .chain((0..3).map(|_| Expr::Spawn { func: end, args: vec![int(41)] }));
        threads.chain([call(join, vec![int(1)]), print(int(6))]).collect()
    });
    for run in run_with(&p, "\"processors\":2") {
        assert_eq!(run, Ok(Outcome { output: vec![], exit: Exit::Abort(41) }));
    }
}

/// The end of `main` is the end, whatever the others do.
#[test]
fn main_ends_first() {
    let mut pb = ProgramBuilder::new();
    let forever = pb.declare("forever", &[], Ty::Unit);
    pb.define(forever, |fb, _| fb.seq(prim(PrimOp::StoreWord, vec![int(72), int(1)]), call(forever, vec![])));
    let sleep = pb.func("sleep", &[], Ty::Unit, |_, _| prim(PrimOp::Wait, vec![int(80), int(0), int(-1)]));
    let p = main_of(pb, |_| vec![Expr::Spawn { func: forever, args: vec![] }, Expr::Spawn { func: sleep, args: vec![] }, print(int(5))]);
    for run in run_with(&p, "\"processors\":2") {
        assert_eq!(run, Ok(Outcome::returned(&[5], 0)));
    }
}

/// Threads that wait for each other wait for ever, without using a processor.
#[test]
fn a_deadlock_waits() {
    let mut pb = ProgramBuilder::new();
    let (finish, join) = finish_and_join(&mut pb);
    let p = main_of(pb, |_| vec![Expr::Spawn { func: finish, args: vec![] }, call(join, vec![int(2)])]);
    let module = machine_module(&p);
    for seed in 0..20 {
        assert_eq!(Machine::new(&module, Host { seed, ..Host::default() }).main(), End::Deadlock);
    }
    let from = Instant::now();
    assert_eq!(run_wasm_timeout(&emit_wasm_threads(&p, NATIVE_MODES[1]), Duration::from_secs(3)), None);
    assert!(from.elapsed() >= Duration::from_secs(3));
}

/// A thread that ends is used again: a thousand of them, one after the other, are one worker.
#[test]
fn threads_are_used_again() {
    let mut pb = ProgramBuilder::new();
    let (finish, join) = finish_and_join(&mut pb);
    let again = pb.declare("again", &[Ty::I64, Ty::I64], Ty::Unit);
    pb.define(again, |fb, p| {
        let next = call(again, vec![sub(p[0].clone(), int(1)), add(p[1].clone(), int(1))]);
        let more = seqs(fb, vec![Expr::Spawn { func: finish, args: vec![] }, call(join, vec![add(p[1].clone(), int(1))])], next);
        if_(eq(p[0].clone(), int(0)), Expr::Unit, more, Ty::Unit)
    });
    let p = main_of(pb, |_| vec![call(again, vec![int(1000), int(0)]), print(load64(int(DONE)))]);
    // The next may start before the last has gone to sleep, so there can be a few.
    for run in run_with(&p, "\"threads\":10") {
        assert_eq!(run, Ok(Outcome::returned(&[1000], 0)));
    }
    let module = machine_module(&p);
    let mut m = Machine::new(&module, Host::default());
    assert_eq!(m.main(), End::Returned(0));
    assert!(m.started < 10, "{}", m.started);
}

/// An address that is not in the memory, in every instruction that takes one: a trap, and nothing of
/// the runtime, whose words come before the program's in the shared memory, is reached.
#[test]
fn addresses_outside_the_memory() {
    let words = |at: i64| {
        let at = || int(at);
        vec![
            load64(at()),
            prim(PrimOp::LoadWord, vec![at()]),
            prim(PrimOp::Lock, vec![at()]),
            prim(PrimOp::Unlock, vec![at()]),
            prim(PrimOp::Wait, vec![at(), int(1), int(-1)]),
            prim(PrimOp::Wake, vec![at(), int(1)]),
            prim(PrimOp::StoreWord, vec![at(), int(0)]),
            store64(at(), int(0)),
            fill64(at(), int(1), int(0)),
        ]
    };
    let mut jobs = Vec::new();
    for (n, at) in [-8, 1 << 32, (1 << 32) - 65536, i64::MIN, 1 << 31].into_iter().enumerate() {
        for (i, access) in words(at).into_iter().enumerate() {
            let mut pb = ProgramBuilder::new();
            let (finish, join) = finish_and_join(&mut pb);
            let p = main_of(pb, |fb| {
                let access = if i < 2 { fb.let_(Ty::I64, access, |_, v| print(v)) } else { access };
                vec![Expr::Spawn { func: finish, args: vec![] }, call(join, vec![int(1)]), access]
            });
            let mode = NATIVE_MODES[(i + n) % 2];
            jobs.push((format!("access {i} at {at} {mode:?}"), emit_wasm_threads(&p, mode)));
        }
    }
    let modules: Vec<Vec<u8>> = jobs.iter().map(|j| j.1.clone()).collect();
    for ((what, _), run) in jobs.iter().zip(run_wasm_batch(&modules)) {
        let e = run.expect_err(what);
        // Where the address is known, an atomic access may be to one that is no multiple of its size.
        assert!(outside_the_memory(&e) || e.contains("unaligned"), "{what}: {e}");
    }
}
