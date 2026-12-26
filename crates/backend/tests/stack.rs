//! How much stack a program needs (`vow_backend::stack`): a recursion whose depth is known does not overflow,
//! however small the usual stack is; one that is deeper than was said ends with the message, like one about which nothing is known.

mod common;
use common::*;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::ExitStatusExt;
use std::process::{Command, Output};
use vow_backend::{emit_native_and_stack, StackUse};

const MESSAGE: &str = "stack overflow: the recursion is too deep\n";
const DEEP: i64 = 400_000;

/// `deep(n)`: calls itself `n` times, one in the other, and has something to do after each.
fn deep(b: &mut ProgramBuilder) -> FuncId {
    let deep = b.declare("deep", &[Ty::I64], Ty::I64);
    b.define(deep, |_, a| {
        let more = prim(PrimOp::Xor, vec![call(deep, vec![sub(a[0].clone(), int(1))]), a[0].clone()]);
        if_(eq(a[0].clone(), int(0)), int(7), more, Ty::I64)
    });
    deep
}

fn result(n: i64) -> i64 {
    (1..=n).fold(7, |x, k| x ^ k)
}

fn in_main(n: i64) -> (Program, FuncId) {
    let mut b = ProgramBuilder::new();
    // It gets another number when this one goes away.
    b.func("unused", &[], Ty::I64, |_, _| int(0));
    let deep = deep(&mut b);
    let main = b.func("main", &[], Ty::I64, |fb, _| fb.let_(Ty::I64, call(deep, vec![int(n)]), |fb, x| fb.seq(print(x), int(0))));
    (b.finish(main), deep)
}

/// Two threads that each add their result to a word.
fn in_threads(n: i64) -> (Program, FuncId) {
    const LOCK: i64 = 4096;
    const SUM: i64 = LOCK + 8;
    const LEFT: i64 = LOCK + 16;
    let mut b = ProgramBuilder::new();
    let deep = deep(&mut b);
    let thread = b.func("thread", &[Ty::I64], Ty::Unit, |fb, a| {
        fb.let_(Ty::I64, call(deep, vec![a[0].clone()]), |fb, x| {
            let steps = [
                prim(PrimOp::Lock, vec![int(LOCK)]),
                store64(int(SUM), add(load64(int(SUM)), x)),
                prim(PrimOp::StoreWord, vec![int(LEFT), add(load64(int(LEFT)), int(1))]),
                prim(PrimOp::Unlock, vec![int(LOCK)]),
                prim(PrimOp::Wake, vec![int(LEFT), int(9)]),
            ];
            steps.into_iter().rev().fold(Expr::Unit, |rest, s| fb.seq(s, rest))
        })
    });
    let wait = b.declare("wait", &[], Ty::Unit);
    b.define(wait, |fb, _| {
        fb.let_(Ty::I64, prim(PrimOp::LoadWord, vec![int(LEFT)]), |fb, seen| {
            let more = fb.seq(prim(PrimOp::Wait, vec![int(LEFT), seen.clone(), int(-1)]), call(wait, vec![]));
            if_(eq(seen, int(2)), Expr::Unit, more, Ty::Unit)
        })
    });
    let main = b.func("main", &[], Ty::I64, |fb, _| {
        let steps =
            [Expr::Spawn { func: thread, args: vec![int(n)] }, Expr::Spawn { func: thread, args: vec![int(n)] }, call(wait, vec![])];
        let locked = fb.seq(prim(PrimOp::Lock, vec![int(LOCK)]), print(load64(int(SUM))));
        steps.into_iter().chain([locked]).rev().fold(int(0), |rest, s| fb.seq(s, rest))
    });
    (b.finish(main), deep)
}

/// Both halves of a `Par` go deep.
fn in_par(n: i64) -> (Program, FuncId) {
    let mut b = ProgramBuilder::new();
    let deep = deep(&mut b);
    let main = b.func("main", &[], Ty::I64, |fb, _| {
        let (x, y) = (fb.fresh(Ty::I64), fb.fresh(Ty::I64));
        let one = |local| ParCall { local, func: deep, args: vec![int(n)] };
        let body = fb.seq(print(add(Expr::Local(x), Expr::Local(y))), int(0));
        Expr::Par { calls: vec![one(x), one(y)], body: Box::new(body) }
    });
    (b.finish(main), deep)
}

fn nested(p: &Program, f: FuncId, n: i64) -> Vec<u64> {
    (0..p.funcs.len()).map(|i| if i == f.0 as usize { n as u64 } else { 1 }).collect()
}

fn emit(p: &Program, nested: Vec<u64>, optimize: bool, target: Target) -> (Vec<u8>, StackUse) {
    emit_native_and_stack(p, &Options { optimize, nested, ..Options::default() }, target).expect("emit")
}

/// With a stack of so many KiB as the usual one.
fn run(bytes: &[u8], stack: u64) -> Output {
    run_within(bytes, &format!("ulimit -s {stack}"))
}

/// With these limits of the shell.
fn run_within(bytes: &[u8], limits: &str) -> Output {
    let path = scratch_path("stack", "elf");
    std::fs::write(&path, bytes).expect("write");
    std::fs::set_permissions(&path, PermissionsExt::from_mode(0o755)).expect("chmod");
    let script = format!("ulimit -c 0; {limits} && exec '{}'", path.display());
    let out = loop {
        let out = Command::new("sh").arg("-c").arg(&script).output().expect("run");
        // Another test's fork may still have the file open for writing.
        if out.status.code() != Some(126) {
            break out;
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    };
    let _ = std::fs::remove_file(&path);
    out
}

type Make = fn(i64) -> (Program, FuncId);
const PLACES: [(&str, Make, i64); 3] = [("main", in_main, 1), ("threads", in_threads, 2), ("par", in_par, 2)];

#[test]
fn a_recursion_with_a_bound_has_the_stack_it_needs() {
    for (name, make, times) in PLACES {
        let (p, f) = make(DEEP);
        for optimize in [false, true] {
            let (bytes, need) = emit(&p, nested(&p, f, DEEP + 1), optimize, host());
            let deepest = need.main.max(need.threads.flatten()).expect("a bound");
            assert!(deepest > 16 * DEEP as u64, "{name} {optimize}: {deepest}");
            // On macOS the limit does not matter: the file says how much it needs.
            let out = run(&bytes, 1024);
            let text = format!("{:?} {need:?} {}", out.status, String::from_utf8_lossy(&out.stderr));
            assert_eq!(String::from_utf8_lossy(&out.stdout), format!("{}\n", times * result(DEEP)), "{name} {optimize}: {text}");
            assert_eq!(out.status.code(), Some(0), "{name} {optimize}: {text}");
        }
    }
}

/// Nobody gets less than what was promised. The stated depth needs far more than the program then uses.
#[test]
#[cfg(target_os = "linux")]
fn a_stack_that_there_is_no_room_for_is_named() {
    let (p, f) = in_threads(100);
    let (bytes, need) = emit(&p, nested(&p, f, 50 * DEEP), true, host());
    let size = need.threads.flatten().expect("a bound").next_multiple_of(16 << 10);
    assert!(size > 300 << 20, "{size}");
    let out = run_within(&bytes, "ulimit -s 1024; ulimit -v 200000");
    let says = format!("cannot start a thread with a stack of {size} bytes\n");
    assert_eq!((out.status.code(), String::from_utf8_lossy(&out.stderr)), (Some(134), says.into()));
    let out = run(&bytes, 1024);
    assert_eq!((out.status.code(), out.stdout), (Some(0), format!("{}\n", 2 * result(100)).into_bytes()));
}

#[test]
fn a_recursion_without_a_bound_or_with_a_wrong_one_ends_with_the_message() {
    for (name, make, _) in PLACES {
        let (p, f) = make(20 * DEEP);
        for optimize in [false, true] {
            for bound in [0, DEEP + 1, 3] {
                let (bytes, need) = emit(&p, nested(&p, f, bound), optimize, host());
                assert_eq!(need.main.max(need.threads.flatten()).is_some(), bound > 0 || name == "threads", "{name} {need:?}");
                let out = run(&bytes, 1024);
                assert_eq!(String::from_utf8_lossy(&out.stderr), MESSAGE, "{name} {optimize} {bound} {:?} {need:?}", out.status);
                // On macOS both threads of a `Par` may overflow at once. The first one takes the handler away before it ends the
                // program, and at that moment the system has no stack for the signal of the other: then it is SIGILL (4).
                let two = cfg!(target_os = "macos") && name == "par" && out.status.signal() == Some(4);
                assert!(two || out.status.signal() == Some(11), "{name} {optimize} {bound} {:?}", out.status);
                assert_eq!(out.stdout.len(), 0, "{name} {optimize} {bound}");
            }
        }
    }
}

/// The frames are what the code takes: with a stack of just the bytes that were computed, one that goes
/// as deep as was said fits, whatever the function keeps on the stack.
#[test]
fn frames_of_all_sizes_fit() {
    for words in [0i64, 1, 5, 30, 300] {
        let mut b = ProgramBuilder::new();
        let wide = b.declare("wide", &[Ty::I64, Ty::I64], Ty::I64);
        b.define(wide, |fb, a| {
            // The words are read before the call and added after it.
            let kept: Vec<LocalId> = (0..words).map(|_| fb.fresh(Ty::I64)).collect();
            let below = fb.fresh(Ty::I64);
            let sum = kept.iter().fold(Expr::Local(below), |s, k| add(s, Expr::Local(*k)));
            let next = call(wide, vec![sub(a[0].clone(), int(1)), add(a[1].clone(), int(1))]);
            let inner = Expr::Let { local: below, val: Box::new(next), body: Box::new(add(sum, a[1].clone())) };
            let body = kept.iter().enumerate().rev().fold(inner, |body, (i, k)| Expr::Let {
                local: *k,
                val: Box::new(load64(int(8 * i as i64))),
                body: Box::new(body),
            });
            if_(eq(a[0].clone(), int(0)), int(1), body, Ty::I64)
        });
        let depth = 2_000_000 / (words + 8);
        let main =
            b.func("main", &[], Ty::I64, |fb, _| fb.let_(Ty::I64, call(wide, vec![int(depth), int(0)]), |fb, x| fb.seq(print(x), int(0))));
        let p = b.finish(main);
        for optimize in [false, true] {
            let (bytes, need) = emit(&p, nested(&p, wide, depth + 1), optimize, host());
            let out = run(&bytes, 256);
            let want = format!("{}\n", 1 + depth * (depth - 1) / 2);
            assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{words} {optimize} {need:?}: {:?}", out.status);
        }
    }
}

/// `deep(n)` of [`deep`] with `print` at its end, called by a function that keeps so many words.
fn prints_at_the_end(words: i64, thread: bool, n: i64) -> (Program, FuncId) {
    const DONE: i64 = 65000;
    let mut b = ProgramBuilder::new();
    let deep = b.declare("deep", &[Ty::I64], Ty::I64);
    b.define(deep, |fb, a| {
        let more = prim(PrimOp::Xor, vec![call(deep, vec![sub(a[0].clone(), int(1))]), a[0].clone()]);
        let last = fb.seq(print(int(5)), int(0));
        if_(eq(a[0].clone(), int(0)), last, more, Ty::I64)
    });
    let start = b.func("start", &[], Ty::Unit, |fb, _| {
        let kept: Vec<LocalId> = (0..words).map(|_| fb.fresh(Ty::I64)).collect();
        let after = fb.let_(Ty::I64, call(deep, vec![int(n)]), |fb, x| {
            let sum = kept.iter().fold(x, |s, k| add(s, Expr::Local(*k)));
            let used = prim(PrimOp::StoreWord, vec![int(DONE - 8), sum]);
            let done = prim(PrimOp::StoreWord, vec![int(DONE), int(1)]);
            let wake = fb.seq(done, prim(PrimOp::Wake, vec![int(DONE), int(1)]));
            fb.seq(used, wake)
        });
        kept.iter().enumerate().rev().fold(after, |body, (i, k)| Expr::Let {
            local: *k,
            val: Box::new(load64(int(8 * i as i64))),
            body: Box::new(body),
        })
    });
    let wait = b.declare("wait", &[], Ty::Unit);
    b.define(wait, |fb, _| {
        let more = fb.seq(prim(PrimOp::Wait, vec![int(DONE), int(0), int(-1)]), call(wait, vec![]));
        if_(eq(prim(PrimOp::LoadWord, vec![int(DONE)]), int(1)), Expr::Unit, more, Ty::Unit)
    });
    let main = b.func("main", &[], Ty::I64, |fb, _| {
        let first = if thread { Expr::Spawn { func: start, args: vec![] } } else { call(start, vec![]) };
        let then = fb.seq(call(wait, vec![]), int(0));
        fb.seq(first, then)
    });
    (b.finish(main), deep)
}

/// A stack is a number of whole pages, so most have room to spare. These needs are the last ones that a size has to hold, with the
/// deepest that the runtime goes on top: `print` asks for the lock of the output.
#[test]
fn a_stack_that_is_just_large_enough() {
    const PAGE: u64 = 16 << 10;
    const DEPTH: i64 = 5000;
    const WORDS: i64 = 40;
    for thread in [true, false] {
        for optimize in [true, false] {
            let made = |words: i64, n: i64| {
                let (p, f) = prints_at_the_end(words, thread, n);
                let (bytes, need) = emit(&p, nested(&p, f, n + 1), optimize, host());
                (bytes, if thread { need.threads.flatten() } else { need.main }.expect("a bound"))
            };
            // The depth goes near the end of a page, and the words of the first function the rest of the way.
            let first = made(WORDS, DEPTH).1;
            assert!(first > 64 << 10, "{first}");
            let frame = made(WORDS, DEPTH + 1).1 - first;
            let left = first.next_multiple_of(PAGE) - first;
            let n = DEPTH + (left / frame) as i64;
            let mut least = PAGE;
            for words in (WORDS..=WORDS + (frame / 8) as i64 + 2).step_by(2) {
                let (bytes, need) = made(words, n);
                let spare = need.next_multiple_of(PAGE) - need;
                least = least.min(spare);
                let out = run(&bytes, 1024);
                let text = format!(
                    "{thread} {optimize} {words}: {need}, {spare} to spare: {:?} {}",
                    out.status,
                    String::from_utf8_lossy(&out.stderr)
                );
                assert_eq!((out.status.code(), &out.stdout[..]), (Some(0), &b"5\n"[..]), "{text}");
            }
            assert!(least < 16, "{least}");
        }
    }
}

/// The size of the first stack that a file for macOS asks for: the second number of its LC_MAIN.
fn asked_for(file: &[u8]) -> u64 {
    let word = |at: usize| u32::from_le_bytes(file[at..at + 4].try_into().expect("four bytes"));
    let mut at = 32;
    for _ in 0..word(16) {
        if word(at) == 0x8000_0028 {
            return u64::from(word(at + 16)) | u64::from(word(at + 20)) << 32;
        }
        at += word(at + 4) as usize;
    }
    panic!("no LC_MAIN");
}

/// Whoever has a lower limit than the usual 8 MB gets what the program needs, too, and nobody gets less than usual.
#[test]
fn a_file_for_macos_asks_for_the_stack_of_main() {
    const USUAL: u64 = 8 << 20;
    for (depth, known, want) in
        [(100, true, USUAL..=USUAL), (DEEP / 4, true, USUAL..=USUAL), (DEEP, false, 0..=0), (4 * DEEP, true, USUAL + 1..=16 * USUAL)]
    {
        let (p, f) = in_main(depth);
        let bound = if known { depth + 1 } else { 0 };
        for (target, optimize) in [(Target::Arm64Macos, true), (Target::X86_64Macos, true), (Target::X86_64Macos, false)] {
            let (bytes, need) = emit(&p, nested(&p, f, bound), optimize, target);
            let asked = asked_for(&bytes);
            assert!(want.contains(&asked) && asked.is_multiple_of(16384), "{target:?} {depth} {known}: {asked} {need:?}");
            assert!(asked == 0 || need.main.is_some_and(|n| n <= asked), "{target:?} {depth}: {asked} {need:?}");
        }
    }
}

#[test]
fn every_target_has_a_number() {
    let (p, f) = in_threads(DEEP);
    for target in Target::NATIVE {
        for optimize in [false, true] {
            let (_, need) = emit(&p, nested(&p, f, DEEP + 1), optimize, target);
            let threads = need.threads.flatten().expect("a bound");
            assert!(threads >= 16 * DEEP as u64 && threads < 400 * DEEP as u64, "{target:?} {optimize}: {threads}");
            assert!(need.main.is_some_and(|b| b < 1 << 20), "{target:?} {optimize}: {:?}", need.main);
            let (_, unknown) = emit(&p, Vec::new(), optimize, target);
            assert_eq!((unknown.threads, unknown.main), (Some(None), need.main), "{target:?} {optimize}");
            let circle = unknown.frames.iter().find(|f| f.need.is_none() && !f.circle.is_empty()).expect("the reason");
            assert_eq!((circle.func, &circle.circle[..]), (Some(f), &[f][..]), "{target:?} {optimize}");
        }
    }
}
