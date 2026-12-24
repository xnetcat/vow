//! `PrimOp::Secret` and the rotations the optimiser makes of shifts: the secret is the interpreter's
//! fixed words or the host's in Wasm, random and the same everywhere in one native process,
//! different in the next, drawn by one `getrandom` only where a program reads it; and every
//! `(x << k) | (x >>> (64 - k))` gives what the shifts give.

mod common;
use common::*;
use std::process::{Command, Stdio};

const W: usize = SECRET_WORDS as usize;

fn secret(k: u8) -> Expr {
    prim(PrimOp::Secret(k), vec![])
}

fn xor(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Xor, vec![a, b])
}

fn shl(a: Expr, k: i64) -> Expr {
    prim(PrimOp::Shl, vec![a, int(k)])
}

fn shr_u(a: Expr, k: i64) -> Expr {
    prim(PrimOp::ShrU, vec![a, int(k)])
}

fn rotl(a: Expr, k: i64) -> Expr {
    prim(PrimOp::Or, vec![shl(a.clone(), k), shr_u(a, 64 - k)])
}

fn seqs(fb: &mut Fb, steps: Vec<Expr>, last: Expr) -> Expr {
    steps.into_iter().rev().fold(last, |rest, s| fb.seq(s, rest))
}

/// The lines the program of `program` prints, for the words `w`.
fn expected(w: &[i64; W]) -> Vec<i64> {
    let all = w.iter().enumerate().fold(0i64, |a, (k, x)| a ^ x.rotate_left(k as u32 + 1));
    let mut lines = w.to_vec();
    lines.push(w[2] ^ (7 * 3 + 1));
    lines.push(w[3].rotate_left(13));
    lines.push(all);
    lines.push(1);
    lines
}

/// Prints the five words; word 2 kept across a call (so it is reloaded where it is not kept in a
/// register); a rotation of word 3; a mix of all five; and whether two threads see the mix that
/// `main` sees.
fn program() -> Program {
    let mut pb = ProgramBuilder::new();
    let g = pb.func("g", &[Ty::I64], Ty::I64, |_, p| add(mul(p[0].clone(), int(3)), int(1)));
    let after = pb.declare("after_a_call", &[Ty::I64], Ty::I64);
    pb.define(after, |fb, p| fb.let_(Ty::I64, secret(2), |fb, s| fb.let_(Ty::I64, call(g, vec![p[0].clone()]), |_, r| xor(s, r))));
    let all =
        pb.func("all", &[Ty::I64], Ty::I64, |_, p| (0..SECRET_WORDS).fold(p[0].clone(), |a, k| xor(a, rotl(secret(k), i64::from(k) + 1))));
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut steps: Vec<Expr> = (0..SECRET_WORDS).map(|k| print(secret(k))).collect();
        steps.push(print(call(after, vec![int(7)])));
        steps.push(print(rotl(secret(3), 13)));
        let mine = fb.fresh(Ty::I64);
        let (a, b) = (fb.fresh(Ty::I64), fb.fresh(Ty::I64));
        let calls = vec![ParCall { local: a, func: all, args: vec![int(0)] }, ParCall { local: b, func: all, args: vec![int(0)] }];
        let same = if_(
            eq(Expr::Local(a), Expr::Local(mine)),
            if_(eq(Expr::Local(b), Expr::Local(mine)), int(1), int(0), Ty::I64),
            int(0),
            Ty::I64,
        );
        let both = Expr::Par { calls, body: Box::new(print(same)) };
        let shown =
            Expr::Let { local: mine, val: Box::new(call(all, vec![int(0)])), body: Box::new(fb.seq(print(Expr::Local(mine)), both)) };
        steps.push(shown);
        seqs(fb, steps, int(0))
    });
    pb.finish(main)
}

fn lines(output: &[u8]) -> Vec<i64> {
    String::from_utf8(output.to_vec()).expect("text").lines().map(|l| l.parse().expect("a number")).collect()
}

#[test]
fn the_interpreter_has_fixed_words_or_the_ones_it_is_given() {
    let p = program();
    let run = interp_session(&p, &[("main", vec![])], None).expect("runs");
    assert_eq!(lines(&run.output), expected(&vow_backend::DEFAULT_SECRET));
    let mine = [1, -2, 3, i64::MIN, i64::MAX];
    let mut it = Interpreter::new(&p).expect("valid");
    it.set_secret(mine);
    it.run_main().expect("runs");
    assert_eq!(lines(&it.take_output()), expected(&mine));
}

#[test]
fn wasm_imports_the_words_it_reads_and_nothing_else() {
    let p = program();
    let names: Vec<String> = (0..W).map(|k| format!("vow.secret{k}:global")).collect();
    let one_and_three = main_only(|fb| {
        let steps = vec![print(secret(3)), print(secret(1))];
        seqs(fb, steps, int(0))
    });
    let none = main_only(|fb| fb.seq(print(int(5)), int(0)));
    let mut jobs = Vec::new();
    for mode in NATIVE_MODES {
        for q in [&p, &one_and_three, &none] {
            jobs.push((emit_wasm_in(q, mode).expect("emit"), vec![("main", vec![])]));
        }
    }
    let s = vow_backend::DEFAULT_SECRET;
    for (i, run) in run_wasm_sessions(&jobs).into_iter().enumerate() {
        let ((imports, _), session) = run.unwrap_or_else(|e| panic!("job {i}: {e}"));
        match i % 3 {
            0 => {
                assert_eq!(imports, format!("vow.print_i64:function,{}", names.join(",")));
                assert_eq!(lines(&session.output), expected(&s));
            }
            1 => {
                assert_eq!(imports, format!("vow.print_i64:function,{},{}", names[1], names[3]));
                assert_eq!(lines(&session.output), vec![s[3], s[1]]);
            }
            _ => assert_eq!(imports, "vow.print_i64:function"),
        }
    }
}

#[test]
fn natively_the_words_are_drawn_once_per_process() {
    let p = program();
    for mode in NATIVE_MODES {
        let elf = emit_native(&p, mode).expect("emit");
        let words = |elf: &[u8]| {
            let (out, status) = run_elf(elf).unwrap_or_else(|e| panic!("{mode:?}: {e}"));
            assert_eq!(status, 0, "{mode:?}");
            let got = lines(&out);
            let w: [i64; W] = got[..W].try_into().expect("five words");
            // The same words wherever the program reads them, in every thread.
            assert_eq!(got, expected(&w), "{mode:?}");
            w
        };
        let (a, b) = (words(&elf), words(&elf));
        for k in 0..W {
            assert_ne!(a[k], b[k], "{mode:?}: word {k} is the same in two processes");
            assert_ne!(a[k], vow_backend::DEFAULT_SECRET[k], "{mode:?}: word {k} is the interpreter's");
        }
        // Nothing of the interpreter's words is in the executable.
        for w in vow_backend::DEFAULT_SECRET {
            assert!(!elf.windows(8).any(|x| x == w.to_le_bytes()), "{mode:?}");
        }
    }
}

fn install(elf: &[u8]) -> std::path::PathBuf {
    let path = scratch_path("secret", "elf");
    std::fs::write(&path, elf).expect("write elf");
    std::fs::set_permissions(&path, std::os::unix::fs::PermissionsExt::from_mode(0o755)).expect("chmod");
    path
}

/// The program under `strace`, which makes `getrandom` fail as `inject` says; the calls it made,
/// its output, its error output and its status.
fn traced(elf: &[u8], inject: Option<&str>) -> (Vec<String>, Vec<u8>, String, Option<i32>) {
    let path = install(elf);
    let log = scratch_path("secret-strace", "log");
    let mut c = Command::new("strace");
    c.arg("-f").arg("-o").arg(&log);
    if let Some(i) = inject {
        c.arg("-e").arg(format!("inject=getrandom:{i}"));
    }
    // A fresh file may still be open for writing in a thread that forks: try again.
    let out = loop {
        let got = c.arg(&path).stdout(Stdio::piped()).stderr(Stdio::piped()).output().expect("strace");
        if !String::from_utf8_lossy(&got.stderr).contains("Text file busy") {
            break got;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
        c = Command::new("strace");
        c.arg("-f").arg("-o").arg(&log);
        if let Some(i) = inject {
            c.arg("-e").arg(format!("inject=getrandom:{i}"));
        }
    };
    let calls = std::fs::read_to_string(&log)
        .expect("log")
        .lines()
        .filter_map(|l| Some(l.split_once(' ')?.1.trim().split_once('(')?.0.to_string()))
        .collect();
    std::fs::remove_file(&log).expect("remove");
    std::fs::remove_file(&path).expect("remove");
    (calls, out.stdout, String::from_utf8_lossy(&out.stderr).into_owned(), out.status.code())
}

#[test]
fn one_getrandom_before_anything_else_and_none_without_the_secret() {
    if Command::new("strace").arg("-V").output().is_err() {
        eprintln!("no strace: not counted");
        return;
    }
    let p = program();
    let none = main_only(|fb| fb.seq(print(int(5)), int(0)));
    for mode in NATIVE_MODES {
        let (calls, out, _, status) = traced(&emit_native(&p, mode).expect("emit"), None);
        assert_eq!(status, Some(0), "{mode:?}");
        assert_eq!(lines(&out).len(), W + 4, "{mode:?}");
        assert_eq!(calls.iter().filter(|c| *c == "getrandom").count(), 1, "{mode:?}: {calls:?}");
        let first_thread = calls.iter().position(|c| c == "clone" || c == "clone3");
        let drawn = calls.iter().position(|c| c == "getrandom").expect("drawn");
        assert!(first_thread.is_none_or(|t| drawn < t), "{mode:?}: drawn after a thread started: {calls:?}");
        let (calls, _, _, status) = traced(&emit_native(&none, mode).expect("emit"), None);
        assert_eq!(status, Some(0));
        assert!(!calls.iter().any(|c| c == "getrandom"), "{mode:?}: {calls:?}");
    }
}

#[test]
fn a_failing_getrandom_ends_the_program_and_an_interrupted_one_is_repeated() {
    if Command::new("strace").arg("-V").output().is_err() {
        eprintln!("no strace: not counted");
        return;
    }
    let p = program();
    for mode in NATIVE_MODES {
        let elf = emit_native(&p, mode).expect("emit");
        for error in ["ENOSYS", "EPERM", "EFAULT"] {
            let (_, out, err, status) = traced(&elf, Some(&format!("error={error}")));
            assert_eq!(status, Some(134), "{mode:?} {error}");
            assert!(out.is_empty(), "{mode:?} {error}: main ran");
            assert!(err.contains("the system gives no random numbers"), "{mode:?} {error}: {err:?}");
        }
        // Fewer bytes than asked for is a failure as well.
        let (_, out, _, status) = traced(&elf, Some("retval=8"));
        assert_eq!((status, out.is_empty()), (Some(134), true), "{mode:?} short");
        // Interrupted twice, then it succeeds.
        let (calls, out, _, status) = traced(&elf, Some("error=EINTR:when=1..2"));
        assert_eq!(status, Some(0), "{mode:?} EINTR");
        assert_eq!(calls.iter().filter(|c| *c == "getrandom").count(), 3, "{mode:?}: {calls:?}");
        let got = lines(&out);
        assert_eq!(got, expected(&got[..W].try_into().unwrap()), "{mode:?} EINTR");
    }
}

#[test]
fn a_word_that_does_not_exist_is_rejected() {
    let p = main_only(|_| secret(SECRET_WORDS));
    let err = vow_backend::validate(&p).expect_err("rejected").message;
    assert!(err.contains("a secret has 5 words"), "{err}");
    assert_eq!(emit_wasm(&p).unwrap_err().message, err);
    assert_eq!(emit_executable(&p).unwrap_err().message, err);
    assert_eq!(vow_backend::interpret(&p, 1000).unwrap_err().message, err);
    let p = main_only(|_| secret(255));
    assert!(vow_backend::validate(&p).is_err());
}

/// Every count, with `|`, `^` and `+` and both orders, and pairs of shifts that are not a rotation
/// (the counts do not add up to 64, or the shifted values differ), over operands from memory; the
/// interpreter, which shifts, is the reference.
#[test]
fn rotations_of_every_count() {
    let xs: Vec<i64> = vec![0, 1, -1, i64::MIN, i64::MAX, 0x0123_4567_89AB_CDEF, -0x5bf6_c7dd_d660_ce30, 1 << 31, 3 << 62];
    let programs: Vec<(String, Program)> = (1..64)
        .collect::<Vec<i64>>()
        .chunks(16)
        .map(|ks| {
            let mut pb = ProgramBuilder::new();
            let ks = ks.to_vec();
            let n = xs.len() as i64;
            let f = pb.declare("each", &[Ty::I64, Ty::I64], Ty::I64);
            pb.define(f, |fb, p| {
                let (i, sum) = (p[0].clone(), p[1].clone());
                let step = fb.let_(Ty::I64, load64(mul(i.clone(), int(8))), |fb, x| {
                    fb.let_(Ty::I64, load64(mul(add(i.clone(), int(1)), int(8))), |_, y| {
                        let mut vals = Vec::new();
                        for &k in &ks {
                            let (l, r) = (shl(x.clone(), k), shr_u(x.clone(), 64 - k));
                            vals.push(prim(PrimOp::Or, vec![l.clone(), r.clone()]));
                            vals.push(prim(PrimOp::Or, vec![r.clone(), l.clone()]));
                            vals.push(xor(l.clone(), r.clone()));
                            vals.push(add(r.clone(), l.clone()));
                            // Not rotations.
                            vals.push(prim(PrimOp::Or, vec![l.clone(), shr_u(x.clone(), (65 - k) % 64)]));
                            vals.push(prim(PrimOp::Or, vec![l, shr_u(y.clone(), 64 - k)]));
                            vals.push(prim(PrimOp::Or, vec![shl(x.clone(), k), shl(x.clone(), 64 - k)]));
                        }
                        let s = vals.into_iter().fold(sum.clone(), |s, v| add(mul(s, int(0x5851_F42D_4C95_7F2D)), v));
                        call(f, vec![add(i.clone(), int(1)), s])
                    })
                });
                if_(lt(i, int(n - 1)), step, sum, Ty::I64)
            });
            let xs = xs.clone();
            let main = pb.func("main", &[], Ty::I64, |fb, _| {
                let shown = print(call(f, vec![int(0), int(0)]));
                let mut steps: Vec<Expr> = xs.iter().enumerate().map(|(i, x)| store64(int(8 * i as i64), int(*x))).collect();
                steps.push(shown);
                seqs(fb, steps, int(0))
            });
            (format!("rotations by {}..{}", ks[0], ks[ks.len() - 1]), pb.finish(main))
        })
        .collect();
    check_all(&programs);
}
