//! What only the targets for ARM64 have: files that Apple's and LLVM's tools accept, a
//! signature that covers all of the program, long branches in a real program, and a limit for
//! the memory. (What programs do, `check_all` compares in every other file.)

mod common;

use common::*;
use std::process::{Command, Output};
use vow_core::sha256::sha256;

const ARM64: [Target; 2] = [Target::Arm64Linux, Target::Arm64Macos];

fn emit(p: &Program, target: Target, optimize: bool) -> Vec<u8> {
    vow_backend::emit_native(p, &Options { optimize, ..Options::default() }, target).expect("emit")
}

/// A program that uses every part of the runtime: memory, both ways to print, growth, `fill`, the
/// secret, data and every operation.
fn everything() -> Program {
    with(|_| true)
}

/// The same with these operations of the system.
fn with(has: impl Fn(SysOp) -> bool) -> Program {
    let mut p = main_only(|fb| {
        let mut steps = vec![print(mem_grow(int(65536))), fill64(int(0), int(8), int(7)), print_bytes(int(64), int(4))];
        steps.push(print(prim(PrimOp::Secret(0), vec![])));
        for row in SYS_TABLE.iter().filter(|row| has(row.op)) {
            // Handles that are not open and addresses inside the memory.
            let args = row.args.iter().map(|a| match a {
                SysArg::Int | SysArg::Short => int(99),
                SysArg::Is(k) => int(*k),
                _ => int(1024),
            });
            steps.push(print(sys(row.op, args.collect())));
        }
        steps.into_iter().rev().fold(int(0), |rest, s| fb.seq(s, rest))
    });
    p.data = vec![(64, b"data".to_vec()), (1000, vec![1; 9000])];
    p
}

/// The same with `Par`, `Spawn` and what goes with them.
fn threads() -> Program {
    let mut pb = ProgramBuilder::new();
    let work = pb.declare("work", &[Ty::I64], Ty::I64);
    pb.define(work, |fb, p| {
        let end = fb.seq(print(int(1)), int(1));
        if_(eq(p[0].clone(), int(0)), end, call(work, vec![sub(p[0].clone(), int(1))]), Ty::I64)
    });
    let thread = pb.func("thread", &[], Ty::Unit, |fb, _| {
        let steps = [prim(PrimOp::Lock, vec![int(64)]), prim(PrimOp::Unlock, vec![int(64)]), prim(PrimOp::Wake, vec![int(72), int(1)])];
        steps.into_iter().rev().fold(Expr::Unit, |rest, s| fb.seq(s, rest))
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let (a, b) = (fb.fresh(Ty::I64), fb.fresh(Ty::I64));
        let calls = [(a, 5), (b, 6)].map(|(local, n)| ParCall { local, func: work, args: vec![int(n)] });
        let par = Expr::Par { calls: calls.into(), body: Box::new(add(Expr::Local(a), Expr::Local(b))) };
        let wait = fb.seq(prim(PrimOp::Wait, vec![int(72), int(1), int(-1)]), par);
        fb.seq(Expr::Spawn { func: thread, args: vec![] }, wait)
    });
    let mut p = pb.finish(main);
    p.data = everything().data;
    p
}

/// A program so small that it needs the least of everything.
fn nothing() -> Program {
    main_only(|_| int(3))
}

fn u32_at(b: &[u8], at: usize) -> usize {
    u32::from_le_bytes(b[at..at + 4].try_into().expect("4 bytes")) as usize
}

fn u64_at(b: &[u8], at: usize) -> usize {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes")) as usize
}

/// The numbers of a signature have their highest byte first.
fn big_at(b: &[u8], at: usize) -> usize {
    u32::from_be_bytes(b[at..at + 4].try_into().expect("4 bytes")) as usize
}

/// The commands of a Mach-O file: what kind each is, and its bytes.
fn commands(file: &[u8]) -> Vec<(usize, &[u8])> {
    let mut at = 32;
    let end = at + u32_at(file, 20);
    let list: Vec<_> = (0..u32_at(file, 16))
        .map(|_| {
            let c = &file[at..at + u32_at(file, at + 4)];
            at += c.len();
            (u32_at(c, 0), c)
        })
        .collect();
    assert_eq!(at, end, "the sizes of the commands add up");
    list
}

/// The code of an executable for ARM64.
fn code(file: &[u8], target: Target) -> &[u8] {
    if target == Target::Arm64Linux {
        // From the entry point to the end of the first segment.
        let base = u64_at(file, 64 + 16);
        return &file[u64_at(file, 24) - base..u64_at(file, 64 + 32)];
    }
    let (_, text) = commands(file).into_iter().find(|(k, c)| *k == 0x19 && c[8..].starts_with(b"__TEXT\0")).expect("a segment for code");
    let (size, at) = (u64_at(text, 72 + 40), u32_at(text, 72 + 48));
    &file[at..at + size]
}

#[test]
fn the_signature_covers_every_page() {
    for p in [everything(), threads(), nothing()] {
        for optimize in MODES {
            let file = emit(&p, Target::Arm64Macos, optimize);
            let (_, command) = commands(&file).into_iter().find(|(k, _)| *k == 0x1D).expect("LC_CODE_SIGNATURE");
            let (start, size) = (u32_at(command, 8), u32_at(command, 12));
            assert_eq!(start + size, file.len(), "nothing comes after the signature");
            let blob = &file[start..];
            assert_eq!((big_at(blob, 0), big_at(blob, 4), big_at(blob, 8)), (0xFADE_0CC0, size, 1));
            let directory = &blob[big_at(blob, 16)..];
            assert_eq!((big_at(directory, 0), big_at(directory, 12)), (0xFADE_0C02, 0x2_0002));
            let (hashes, pages, limit) = (big_at(directory, 16), big_at(directory, 28), big_at(directory, 32));
            assert_eq!((limit, pages), (start, start.div_ceil(4096)), "up to the signature itself");
            for (i, page) in file[..start].chunks(4096).enumerate() {
                let at = hashes + 32 * i;
                assert_eq!(directory[at..at + 32], sha256(page), "page {i}");
            }
        }
    }
}

/// macOS promises nothing about system calls, so only functions of libSystem make them.
#[test]
fn macos_programs_make_no_system_calls() {
    let calls = |p: &Program, target| {
        let file = emit(p, target, true);
        code(&file, target).as_chunks::<4>().0.iter().filter(|w| u32::from_le_bytes(**w) & 0xFFE0_001F == 0xD400_0001).count()
    };
    assert_eq!((calls(&everything(), Target::Arm64Macos), calls(&threads(), Target::Arm64Macos)), (0, 0));
    assert!(calls(&everything(), Target::Arm64Linux) > SYS_TABLE.len());
}

/// Runs a tool on the file. `None`, and a line that says so, if the tool is not here.
fn tool(command: &[&str], file: &std::path::Path) -> Option<Output> {
    match Command::new(command[0]).args(&command[1..]).arg(file).output() {
        Ok(out) => Some(out),
        Err(_) => {
            println!("skipped: {} is not here to look at the file", command[0]);
            None
        }
    }
}

#[test]
fn the_tools_accept_the_files() {
    for (name, p) in [("everything", everything()), ("threads", threads()), ("nothing", nothing())] {
        for optimize in MODES {
            let macos = scratch_path(name, "macho");
            std::fs::write(&macos, emit(&p, Target::Arm64Macos, optimize)).expect("write");
            let says: [(&[&str], &[&str]); 5] = [
                (&["codesign", "-v", "--strict", "-vvvv"], &["valid on disk", "satisfies its Designated Requirement"]),
                (&["codesign", "-d", "-vvv"], &["Signature=adhoc", "Identifier=vow-program"]),
                (&["otool", "-l"], &["LC_MAIN", "minos 11.0", "/usr/lib/libSystem.B.dylib", "LC_CODE_SIGNATURE"]),
                (&["otool", "-Iv"], &["__got", "__exit"]),
                (
                    &["dyld_info", "-platform", "-segments", "-linked_dylibs", "-fixups", "-imports"],
                    &["arm64", "macOS", "libSystem/__exit"],
                ),
            ];
            for (command, words) in says {
                let Some(out) = tool(command, &macos) else { continue };
                let text = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
                assert!(out.status.success(), "{command:?}: {text}");
                for word in words {
                    assert!(text.contains(word), "{command:?} says nothing of {word}: {text}");
                }
                for bad in ["malformed", "error:", "invalid", "truncated"] {
                    assert!(!text.contains(bad), "{command:?}: {text}");
                }
            }
            let linux = scratch_path(name, "elf");
            std::fs::write(&linux, emit(&p, Target::Arm64Linux, optimize)).expect("write");
            // Among Apple's tools it is not in the path.
            let objdump: &[&str] = if cfg!(target_os = "macos") { &["xcrun", "llvm-objdump", "-p"] } else { &["llvm-objdump", "-p"] };
            if let Some(out) = tool(objdump, &linux) {
                let text = String::from_utf8_lossy(&out.stdout).into_owned();
                assert!(out.status.success() && text.contains("elf64-littleaarch64") && text.contains("STACK"), "{text}");
            }
            for f in [macos, linux] {
                std::fs::remove_file(f).expect("remove");
            }
        }
    }
}

/// The kernel compares each page with the signature: a file that somebody changed does not run. Without
/// System Integrity Protection, as on GitHub's machines, it may; the signature is wrong there as well.
///
/// The changed program is only started where the variable `CI` is set. A version of macOS (27.2) has left
/// the process of such a start behind for good: it could not be ended until the machine was restarted. A
/// machine of CI is thrown away afterwards.
#[test]
fn a_changed_program_does_not_start() {
    if host() != Target::Arm64Macos {
        println!("skipped: only macOS looks at signatures");
        return;
    }
    let file = emit(&nothing(), Target::Arm64Macos, true);
    assert_eq!(run_elf(&file).expect("runs"), (vec![], 3));
    // The status: mov x0, #3.
    let mut changed = file.clone();
    let at = file.as_chunks::<4>().0.iter().rposition(|w| *w == 0xD280_0060_u32.to_le_bytes()).expect("the status");
    changed[4 * at] ^= 0x20;
    let path = scratch_path("changed", "macho");
    std::fs::write(&path, &changed).expect("write");
    let looked = tool(&["codesign", "-v"], &path).expect("codesign");
    std::fs::remove_file(&path).expect("remove");
    assert!(!looked.status.success(), "codesign accepts a changed file");
    if std::env::var_os("CI").is_none() {
        println!("skipped: the changed program is only started in CI");
        return;
    }
    match run_elf(&changed) {
        Err(e) => assert!(e.contains("signal 9;"), "{e}"),
        Ok(ran) => {
            let out = Command::new("csrutil").arg("status").output().expect("csrutil");
            let says = String::from_utf8_lossy(&out.stdout).into_owned();
            assert!(!says.contains("status: enabled"), "it ran: {ran:?}; {says}");
            println!("skipped: this machine runs changed programs: {}", says.trim());
        }
    }
}

#[test]
fn the_same_program_gives_the_same_file() {
    for target in ARM64 {
        assert!(emit(&everything(), target, true) == emit(&everything(), target, true));
        assert!(emit(&threads(), target, true) == emit(&threads(), target, true));
    }
}

/// Whoever has no threads does not pay for them: no atomic instruction is in the file. What holds a terminal has to be right
/// with threads, too, and its code is the same without: one exchange in `Hold`, and one in what lets go.
#[test]
fn only_programs_with_threads_have_code_for_them() {
    // `ldxr` and `stxr`, `cas`, `swp` and `ldadd`, and those that acquire or release, of 32 or 64 bits.
    let is = |w: u32| match w & 0xBFA0_7C00 {
        0x8800_7C00 => 'x',
        0x88A0_7C00 => 'c',
        _ if matches!(w & 0xBF20_FC00, 0xB820_0000 | 0xB820_8000) => 'f',
        _ => ' ',
    };
    for target in ARM64 {
        for optimize in MODES {
            let count = |program: &Program, kind| {
                let file = emit(program, target, optimize);
                code(&file, target).as_chunks::<4>().0.iter().filter(|w| is(u32::from_le_bytes(**w)) == kind).count()
            };
            // An exchange is a load and a store. What lets go is there once, however many call it.
            let holds = |op| matches!(op, SysOp::Hold | SysOp::Release);
            for (program, exclusives) in
                [(with(|op| !holds(op)), 0), (with(|op| op == SysOp::Release), 2), (with(|op| op == SysOp::Hold), 4), (everything(), 4)]
            {
                for (kind, n) in [('x', exclusives), ('c', 0), ('f', 0)] {
                    assert_eq!(count(&program, kind), n, "{target:?} {optimize} {kind}");
                }
            }
            // A program for Linux has both, and one for macOS the single instructions only.
            let threads = threads();
            assert!(count(&threads, 'c') > 5 && count(&threads, 'f') > 5, "{target:?}");
            assert_eq!(count(&threads, 'x') > 20, target == Target::Arm64Linux, "{target:?}");
        }
    }
}

/// `f(n)`: a condition, then so much work that no conditional branch of the usual form reaches
/// over it, which is 1 MiB, and a jump back.
#[test]
fn branches_over_more_than_a_mebibyte() {
    // Every constant takes four instructions, and the call one.
    fn work(fb: &mut Fb, numbers: std::ops::Range<i64>) -> Expr {
        let (from, n) = (numbers.start, numbers.end - numbers.start);
        if n == 1 {
            return print(int(from.wrapping_mul(0x1E37_79B9_7F4A_7C15)));
        }
        let first = work(fb, from..from + n / 2);
        let second = work(fb, from + n / 2..numbers.end);
        fb.seq(first, second)
    }
    let mut pb = ProgramBuilder::new();
    let f = pb.declare("f", &[Ty::I64], Ty::I64);
    pb.define(f, |fb, p| {
        let again = call(f, vec![sub(p[0].clone(), int(1))]);
        let work = work(fb, 1..60_000);
        let far = fb.seq(work, again);
        if_(eq(p[0].clone(), int(0)), int(9), far, Ty::I64)
    });
    let m = pb.func("main", &[], Ty::I64, |_, _| call(f, vec![int(2)]));
    let p = pb.finish(m);
    for target in ARM64 {
        for optimize in MODES {
            assert!(code(&emit(&p, target, optimize), target).len() > 1 << 20);
        }
    }
    let want = interp_session(&p, &[("main", vec![])], None).expect("interpret");
    for mode in NATIVE_MODES {
        assert_eq!(run_elf_bounded(&emit_native(&p, mode).expect("emit")).expect("runs"), (want.output.clone(), 9), "{mode:?}");
    }
}

/// ARM64 has no trap for a division by zero: `sdiv` gives 0. The language proves every divisor, but an
/// axiom can be wrong, and without optimisation nothing may go on with a made-up number then:
/// it ends as on x86-64, also where nobody reads the result.
#[test]
fn a_division_by_zero_ends_the_plain_program() {
    if !host().arm64() {
        println!("skipped: x86-64 has a trap for it");
        return;
    }
    let ends = |used: bool, op: PrimOp| {
        let mut pb = ProgramBuilder::new();
        let zero = pb.func("zero", &[], Ty::I64, |_, _| sub(mem_size(), mem_size()));
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            let q =
                fb.let_(Ty::I64, prim(op, vec![int(7), call(zero, vec![])]), |fb, q| fb.seq(print(int(2)), if used { q } else { int(0) }));
            fb.seq(print(int(1)), q)
        });
        let file = emit_executable_with(&pb.finish(m), false).expect("emit");
        match run_elf(&file) {
            // Windows has no signals: the status is the one of the trap, STATUS_INTEGER_DIVIDE_BY_ZERO.
            Ok(end) if host() == Target::Arm64Windows => assert_eq!(end, (b"1\n".to_vec(), 0xC000_0094_u32 as i32), "{op:?}"),
            Ok(end) => panic!("it ended by itself: {end:?}"),
            Err(e) => {
                assert!(e.contains("signal 8;") && e.contains(r#""1\n""#), "SIGFPE after what was printed before: {e}")
            }
        }
    };
    for used in [false, true] {
        for op in [PrimOp::Div, PrimOp::Rem] {
            ends(used, op);
        }
    }
}

/// `vow run` on macOS. The file is gone as soon as the program runs, and nothing else changes.
#[test]
fn a_program_can_delete_its_own_file() {
    if host() != Target::Arm64Macos {
        println!("skipped: only macOS needs this");
        return;
    }
    let p = main_only(|fb| fb.seq(print(int(5)), int(3)));
    for optimize in MODES {
        let options = Options { optimize, deletes_itself: true, ..Options::default() };
        let path = scratch_path("deletes itself", "macho");
        write_executable(&path, &vow_backend::emit_native(&p, &options, host()).expect("emit"));
        let out = program(&path).output().expect("runs");
        assert_eq!((out.stdout, out.status.code()), (b"5\n".to_vec(), Some(3)));
        assert!(!path.exists());
    }
}

/// The memory grows to the limit and not one step further.
#[test]
fn the_memory_has_a_limit() {
    if !host().arm64() {
        println!("skipped: on x86-64 `setrlimit` limits the memory");
        return;
    }
    let mut pb = ProgramBuilder::new();
    let more = pb.declare("more", &[], Ty::I64);
    pb.define(more, |fb, _| {
        let steps = vec![print(grow_or_end(fb, int(65536))), store8(sub(mem_size(), int(1)), int(1))];
        steps.into_iter().rev().fold(call(more, vec![]), |rest, s| fb.seq(s, rest))
    });
    let p = pb.finish(more);
    for (limit, steps) in [(65536, 0), (65537, 0), (3 * 65536, 2), (1 << 20, 15), (100 << 20, 1599)] {
        in_both_modes(|| {
            let want: Vec<i64> = (0..steps).map(|k| INITIAL_MEMORY + 65536 * k).collect();
            assert_eq!(run_with_memory(&p, limit), (lines(&want), 134), "{limit}");
        });
    }
    // Not even the memory at the start.
    assert_eq!(run_with_memory(&p, 65535), (vec![], 134));
}

/// Two words next to each other are loaded with one `ldp`, but not if one of them was stored a moment before: `ldp` waits for
/// such a word several times as long as `ldr` does.
#[test]
fn words_that_were_just_stored_are_loaded_one_by_one() {
    let at = |a: &Expr, k: i64| add(a.clone(), int(k));
    let named = |fb: &mut Fb, val: Expr, body: &dyn Fn(&mut Fb, Expr) -> Expr| {
        let local = fb.fresh(Ty::I64);
        Expr::Let { local, val: Box::new(val), body: Box::new(body(fb, Expr::Local(local))) }
    };
    // `f(v, i)`, 1000 times: `round` gets `v`, `i`, the words at `v` and at `v + 8`, and what comes next, for the next `v`.
    type Next<'a> = &'a dyn Fn(Expr) -> Expr;
    type Round<'a> = &'a dyn Fn(&mut Fb, [Expr; 4], Next) -> Expr;
    let program = |before: &dyn Fn(&Expr) -> Expr, round: Round| {
        let mut pb = ProgramBuilder::new();
        let f = pb.declare("f", &[Ty::I64, Ty::I64], Ty::I64);
        pb.define(f, |fb, p| {
            let (v, i) = (p[0].clone(), p[1].clone());
            let first = named(fb, load64(v.clone()), &|fb, a| {
                named(fb, load64(at(&v, 8)), &|fb, b| {
                    round(fb, [v.clone(), i.clone(), a.clone(), b], &|v| call(f, vec![v, add(i.clone(), int(1))]))
                })
            });
            let more = fb.seq(before(&v), first);
            if_(lt(i.clone(), int(1000)), more, add(load64(v.clone()), load64(int(40000))), Ty::I64)
        });
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            let steps = [
                print(mem_grow(int(1 << 17))),
                store64(int(40000), int(0)),
                store64(add(load64(int(1032)), int(8)), int(300)),
                print(call(f, vec![load64(int(1032)), int(0)])),
            ];
            steps.into_iter().rev().fold(int(0), |rest, s| fb.seq(s, rest))
        });
        // Two addresses that the compiler does not know.
        let mut p = pb.finish(main);
        p.data = vec![(1024, [20000i64, 4096].iter().flat_map(|a| a.to_le_bytes()).collect())];
        p
    };
    let nothing_before = |_: &Expr| Expr::Unit;
    // As `vec.push`: a length and a capacity, and another place when it is full.
    let push = program(&nothing_before, &|fb, [v, i, len, cap], next| {
        let q = load64(int(1024));
        let moved = fb.seq(store64(at(&q, 8), int(5000)), q);
        named(fb, if_(lt(len.clone(), cap), v, moved, Ty::I64), &|fb, v| {
            let place = add(at(&v, 16), prim(PrimOp::Mul, vec![len.clone(), int(8)]));
            let stores = fb.seq(store64(place, i.clone()), store64(v.clone(), add(len.clone(), int(1))));
            fb.seq(stores, next(v))
        })
    });
    // The second word, and none of the two.
    let word = |k: i64| {
        program(&nothing_before, &move |fb, [v, _, a, b], next| fb.seq(store64(add(v.clone(), int(k)), add(add(a, b), int(1))), next(v)))
    };
    // A part of the second word, just before in the same block; and the byte behind it.
    let byte = |k: i64| {
        program(&move |v| store8(add(v.clone(), int(k)), int(7)), &|fb, [v, i, a, b], next| {
            fb.seq(store64(int(40000), add(add(a, b), i)), next(v))
        })
    };
    let (second, behind) = (word(8), word(24));
    let (part, byte_behind) = (byte(9), byte(16));
    for target in ARM64 {
        // `ldp` of two registers of 64 bits, but not from the stack.
        let pairs = |p: &Program| {
            let file = emit(p, target, true);
            let words = code(&file, target).as_chunks::<4>().0.iter().map(|w| u32::from_le_bytes(*w));
            words.filter(|w| w & 0xFFC0_0000 == 0xA940_0000 && w >> 5 & 31 != 31).count()
        };
        let runtime = pairs(&main_only(|fb| {
            let steps = fb.seq(print(mem_grow(int(1 << 17))), print(int(1)));
            fb.seq(steps, int(0))
        }));
        let found = [&push, &second, &behind, &part, &byte_behind].map(|p| pairs(p) - runtime);
        assert_eq!(found, [0, 0, 1, 0, 1], "{target:?}");
    }
    let programs = [("push", push), ("second", second), ("behind", behind), ("part", part), ("byte behind", byte_behind)];
    check_all(&programs.map(|(name, p)| (name.to_string(), p)));
}
