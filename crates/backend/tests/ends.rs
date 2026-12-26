//! A module that its host can end (`Options::stoppable`) asks it now and then whatever it computes (`wasmopt/turns.rs`), and
//! computes the same as without that.

mod common;
use common::*;
use std::time::Duration;

fn options(small: bool, stoppable: bool) -> Options {
    Options { small, stoppable, ..Options::default() }
}

/// Ends each module by a `tick` that throws. One that does not ask runs for years, so there is a limit.
fn ends(name: &str, p: &Program) {
    vow_backend::validate(p).expect("valid");
    let script = scratch_path("turns", "mjs");
    std::fs::write(
        &script,
        "import { readFileSync } from 'node:fs';\n\
         const vow = { tick: () => { throw new Error('ended'); }, print_i64: () => {}, abort: () => {} };\n\
         const { exports } = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(process.argv[2])), { vow });\n\
         try { exports.main(); console.log('returned'); } catch (e) { console.log(e.message); }\n",
    )
    .expect("write");
    let plain = vow_backend::emit_wasm(p, &Options { optimize: false, ..options(false, true) });
    let optimized = |small| vow_backend::optimized_wasm_with(p, &options(small, true));
    let all = [("for speed", optimized(false)), ("small", optimized(true)), ("plain", plain)];
    parallel(&all, |(how, bytes)| {
        let module = scratch_path("turns", "wasm");
        std::fs::write(&module, bytes.as_ref().expect("a module")).expect("write");
        let out = scratch_path("turns", "txt");
        let mut child = std::process::Command::new("node")
            .args([&script, &module])
            .stdout(std::fs::File::create(&out).expect("create"))
            .spawn()
            .expect("node");
        let start = std::time::Instant::now();
        let ended = loop {
            if child.try_wait().expect("wait").is_some() {
                break true;
            }
            if start.elapsed() > Duration::from_secs(20) {
                child.kill().expect("kill");
                child.wait().expect("wait");
                break false;
            }
            std::thread::sleep(Duration::from_millis(10));
        };
        let said = std::fs::read_to_string(&out).expect("read");
        [&module, &out].iter().for_each(|p| std::fs::remove_file(p).expect("remove"));
        assert!(ended, "{name}, {how}: it never asks");
        assert_eq!(said, "ended\n", "{name}, {how}");
    });
    std::fs::remove_file(&script).expect("remove");
}

/// The result is that of the interpreter, for speed and small, with counting and without.
fn agrees(name: &str, p: Program) {
    let want = check(name, p.clone());
    let all = [options(false, false), options(true, false), options(false, true), options(true, true)];
    let modules: Vec<_> = all.iter().map(|o| vow_backend::optimized_wasm_with(&p, o).expect("a module")).collect();
    for (run, how) in run_wasm_batch(&modules).iter().zip(["for speed", "small", "for speed, counting", "small, counting"]) {
        assert_eq!(run.as_ref(), Ok(&want), "{name}, {how}");
    }
}

/// `loop (i = first) { if i + tested < last { continue(i + step) } else { break(i) } }`, and prints how it ends and a sum.
fn counting(first: i64, step: i64, tested: i64, last: i64) -> Program {
    let mut pb = ProgramBuilder::new();
    let turn = pb.declare("turn", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(turn, |fb, p| {
        let (i, sum) = (p[0].clone(), p[1].clone());
        let more = call(turn, vec![add(i.clone(), int(step)), add(mul(sum.clone(), int(31)), i.clone())]);
        let end = fb.seq(print(i.clone()), sum);
        if_(lt(add(i, int(tested)), int(last)), more, end, Ty::I64)
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| fb.seq(print(call(turn, vec![int(first), int(7)])), int(0)));
    pb.finish(main)
}

/// A counter that seems to be near its end wraps around, or is not what is tested.
#[test]
fn loops_that_only_seem_short() {
    const MAX: i64 = i64::MAX;
    for (name, first, step, tested, last) in [
        ("wraps at once", MAX - 1, 2, 2, 0),
        ("wraps in the last turn", MAX - 100, 7, 7, MAX - 1),
        ("wraps although the first is beyond the end", MAX, 2, 2, 5),
        ("another number is tested", 0, 1, -1_000_000_000_000_000, 1),
        ("another number wraps", 0, 1, i64::MIN, -5),
    ] {
        ends(name, &counting(first, step, tested, last));
    }
    // The same with ends that are reached.
    let far = 1 << 50;
    for (name, first, step, tested, last) in [
        ("wraps, and ends", MAX - 1, far + 2, far + 2, 0),
        ("ends after wrapping in the last turn", MAX - 100, far + 1, far + 1, MAX - far),
        ("another number is tested, and it ends", 0, 1, -20_000, 1),
        ("no turn", 10, 1, 1, 5),
        ("one more", 0, 1, 1, 10),
        ("one more by two", 0, 2, 2, 9),
        ("as many as are counted at once", 0, 1, 1, 1024),
        ("one more than that", 0, 1, 1, 1025),
        ("and one more", 0, 1, 1, 1026),
        ("the last number", MAX - 10, 1, 1, MAX),
    ] {
        agrees(name, counting(first, step, tested, last));
    }
}

/// Two sets of functions that call the next one twice each, and are the same; the second is called from outside, so it stays, and
/// has callers before what they call.
fn levels(n: usize, from: impl Fn(&Expr) -> Expr) -> Program {
    let mut pb = ProgramBuilder::new();
    let body = |fb: &mut Fb, x: &Expr, below: FuncId, k: usize| {
        let two = add(call(below, vec![add(x.clone(), int(1))]), mul(call(below, vec![sub(x.clone(), int(k as i64))]), int(3)));
        fb.let_(Ty::I64, two, |_, r| prim(PrimOp::Xor, vec![add(mul(r, int(5)), x.clone()), int(k as i64)]))
    };
    let leaf = pb.func("leaf", &[Ty::I64], Ty::I64, |_, p| add(rem(p[0].clone(), int(1000)), div(p[0].clone(), int(7))));
    let mut inner = vec![leaf];
    for k in 1..=n {
        let below = inner[k - 1];
        inner.push(pb.func(&format!("inner{k}"), &[Ty::I64], Ty::I64, |fb, p| body(fb, &p[0], below, k)));
    }
    for k in (1..=n).rev() {
        let below = inner[k - 1];
        let outer = pb.func(&format!("outer{k}"), &[Ty::I64], Ty::I64, |fb, p| body(fb, &p[0], below, k));
        pb.export(&format!("outer{k}"), outer);
    }
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let first = fb.seq(print(from(&call(inner[n], vec![int(5)]))), int(0));
        fb.seq(print(call(inner[n], vec![int(9)])), first)
    });
    pb.finish(main)
}

/// Neither a loop nor recursion, and yet it does not end: a function counts by what its calls cost, also when they lead to another one
/// that is the same.
#[test]
fn calls_that_double() {
    ends("calls that double", &levels(64, Expr::clone));
    agrees("a few calls that double", levels(9, Expr::clone));
}
