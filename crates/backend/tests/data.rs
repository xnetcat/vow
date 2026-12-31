//! `Program::data`: what the memory holds at the start, on the interpreter, under Node (Wasm)
//! and natively, and what `validate` refuses.

mod common;
use common::*;

fn with_data(mut p: Program, data: &[(i64, &[u8])]) -> Program {
    p.data = data.iter().map(|(at, bytes)| (*at, bytes.to_vec())).collect();
    p
}

/// Prints the bytes at each address and returns the size of the memory.
fn show(addresses: &[i64]) -> Program {
    main_only(|fb| addresses.iter().rev().fold(mem_size(), |rest, at| fb.seq(print(load8(int(*at))), rest)))
}

#[test]
fn the_bytes_are_there_and_the_rest_is_zero() {
    let p = with_data(show(&[0, 7, 8, 10, 11, 4000, 4001, 4002, 65535]), &[(8, &[1, 2, 3]), (11, &[]), (4001, &[255])]);
    expect("pieces", p, &[0, 0, 1, 3, 0, 0, 255, 0, 0], INITIAL_MEMORY);
    let p = with_data(show(&[0, 65535]), &[(0, &[9]), (65535, &[8])]);
    expect("first and last byte", p, &[9, 8], INITIAL_MEMORY);
}

/// Data past the usual size gives a memory of as many times that size as it needs, which
/// grows as any other and is written as any other.
#[test]
fn the_memory_is_large_enough() {
    let long: Vec<u8> = (0..200_000u32).map(|i| (i % 251) as u8 + 1).collect();
    let end = 3456 + long.len() as i64;
    let p = with_data(show(&[3455, 3456, 65536, 131_072, end - 1, end, 262_143]), &[(3456, &long)]);
    let at = |a: i64| i64::from(long[(a - 3456) as usize]);
    expect("large", p, &[0, at(3456), at(65536), at(131_072), at(end - 1), 0, 0], 4 * INITIAL_MEMORY);
    let p = with_data(show(&[65536]), &[(65536, &[5])]);
    expect("one byte more", p, &[5], 2 * INITIAL_MEMORY);

    let p = main_only(|fb| {
        let stmts = [
            print(mem_grow(int(100_000))),
            print(load8(int(2 * INITIAL_MEMORY + 99_999))),
            store8(int(65537), int(200)),
            print(load64(int(65536))),
            print_bytes(int(65530), int(4)),
        ];
        stmts.into_iter().rev().fold(mem_size(), |rest, s| fb.seq(s, rest))
    });
    let p = with_data(p, &[(65530, b"text\n\0\x07\x07")]);
    let mut output = lines(&[2 * INITIAL_MEMORY, 0, 7 + (200 << 8)]);
    output.extend(b"text");
    // `at 65536` is the first of the two last bytes, and the second is overwritten.
    let exit = Exit::Return(2 * INITIAL_MEMORY + 100_000);
    expect_outcome("grown", p, Outcome { output, exit });
}

/// A program that uses no memory operation of its own but has data has a memory.
#[test]
fn data_that_nothing_reads() {
    let p = with_data(main_only(|_| int(3)), &[(100, b"unused")]);
    expect("unused", p, &[], 3);
}

#[test]
fn invalid_data() {
    let refused = |data: &[(i64, &[u8])], kind: ErrorKind, message: &str| {
        let p = with_data(show(&[0]), data);
        let e = vow_backend::validate(&p).expect_err(message);
        assert!(e.kind == kind && e.message.contains(message), "{e:?}");
        assert!(emit_wasm(&p).is_err() && emit_executable(&p).is_err() && Interpreter::new(&p).is_err());
    };
    refused(&[(-1, b"x")], ErrorKind::Invalid, "before the end 0");
    refused(&[(8, b"abc"), (10, b"d")], ErrorKind::Invalid, "piece 1 of the data is at address 10, before the end 11");
    refused(&[(20, b"abc"), (8, b"d")], ErrorKind::Invalid, "before the end 23");
    refused(&[(1 << 28, b"x")], ErrorKind::Limit, "implementation limit");
    refused(&[(i64::MAX, b"xy")], ErrorKind::Limit, "implementation limit");
    vow_backend::validate(&with_data(show(&[0]), &[(0, b"abc"), (3, b"d"), (4, b"")])).unwrap();
}

/// The last piece from `CONSTANTS` on is never written. A native program maps its pages from its own file instead of copying them, and a page
/// can be 4 or 16 KiB.
#[test]
fn constants_are_there_whatever_their_length() {
    for n in [1, 8, 4095, 4096, 4097, 16_383, 16_384, 16_385, 65_536, 65_537, 200_000i64] {
        let bytes: Vec<u8> = (0..n).map(|i| (i % 251) as u8 + 1).collect();
        let end = CONSTANTS + n;
        let size = (end + INITIAL_MEMORY - 1) / INITIAL_MEMORY * INITIAL_MEMORY;
        let p = main_only(|fb| {
            let stmts = [
                print(load8(int(CONSTANTS))),
                print(load8(int(CONSTANTS + n / 2))),
                print(load8(int(end - 1))),
                print(if end < size { load8(int(end)) } else { int(0) }),
                print(load8(int(size - 1))),
                // What is in front of it and behind it stays memory like any other.
                store8(int(CONSTANTS - 1), int(7)),
                print(load8(int(CONSTANTS - 1))),
                print(mem_grow(int(100_000))),
                store64(int(size), int(-5)),
                print(load64(int(size))),
                print(load8(int(end - 1))),
            ];
            stmts.into_iter().rev().fold(mem_size(), |rest, s| fb.seq(s, rest))
        });
        let at = |i: i64| i64::from(bytes[i as usize]);
        let last = if end == size { at(n - 1) } else { 0 };
        let want = [at(0), at(n / 2), at(n - 1), 0, last, 7, size, -5, at(n - 1)];
        expect(&format!("{n} bytes"), with_data(p, &[(100, b"near"), (CONSTANTS, &bytes)]), &want, size + 100_000);
    }
}

/// The targets whose programs run here.
fn targets() -> Vec<vow_backend::Target> {
    use vow_backend::Target::{Arm64Macos, X86_64Macos};
    let rosetta = || std::process::Command::new("arch").args(["-x86_64", "/usr/bin/true"]).status().is_ok_and(|s| s.success());
    let more = (host() == Arm64Macos && rosetta()).then_some(X86_64Macos);
    [host()].into_iter().chain(more).collect()
}

fn emitted(p: &Program, target: vow_backend::Target) -> Vec<u8> {
    let options = Options { optimize: optimize(), ..Options::default() };
    vow_backend::emit_native(p, &options, target).expect("a program")
}

/// A write to a constant ends the program, natively and in the interpreter.
#[test]
fn a_constant_cannot_be_written() {
    in_both_modes(|| {
        let bytes = vec![3; 40_000];
        for at in [CONSTANTS, CONSTANTS + 20_000, CONSTANTS + 39_999] {
            for write in [store8(int(at), int(1)), store64(int(at & -8), int(1)), fill64(int(at & -8), int(1), int(1))] {
                let p = with_data(main_only(|fb| fb.seq(write, load8(int(at)))), &[(CONSTANTS, &bytes)]);
                let e = vow_backend::interpret(&p, FUEL).unwrap_err();
                assert!(e.kind == ErrorKind::Runtime && e.message.contains("constant"), "{e:?}");
                for target in targets() {
                    let ran = run_elf(&emitted(&p, target));
                    assert!(ran.as_ref().is_err_and(|e| e.contains("signal")), "{at} on {target:?}: {ran:?}");
                }
            }
        }
    });
}

/// The pages of large constants are those of the file: a copy would work as well, but takes memory and time in every process.
/// (FreeBSD has no call that makes them so.)
#[cfg(all(unix, not(target_os = "freebsd")))]
#[test]
fn large_constants_are_not_copied() {
    use std::io::{Read, Write};
    const BYTES: i64 = 1 << 20;
    // It says that it runs, and waits.
    let steps = [sys(SysOp::Write, vec![int(1), int(CONSTANTS), int(1)]), sys(SysOp::Read, vec![int(0), int(0), int(1)])];
    let p = main_only(|fb| steps.map(print).into_iter().rev().fold(int(0), |rest, s| fb.seq(s, rest)));
    let p = with_data(p, &[(CONSTANTS, &vec![b'x'; BYTES as usize])]);
    in_both_modes(|| {
        for target in targets() {
            let path = scratch_path("mapped", "elf");
            write_executable(&path, &emitted(&p, target));
            let piped = std::process::Stdio::piped;
            let mut child = program(&path).stdin(piped()).stdout(piped()).spawn().expect("it starts");
            child.stdout.as_mut().expect("piped").read_exact(&mut [0]).expect("it runs");
            let maps = if cfg!(target_os = "macos") {
                let out = std::process::Command::new("vmmap").arg(child.id().to_string()).output().expect("vmmap");
                String::from_utf8_lossy(&out.stdout).into_owned()
            } else {
                std::fs::read_to_string(format!("/proc/{}/maps", child.id())).expect("the map")
            };
            child.stdin.take().expect("piped").write_all(b"x").expect("it waits");
            assert!(child.wait().expect("it ends").success(), "{target:?}");
            let _ = std::fs::remove_file(&path);
            // `FROM-TO`, and the file at the end of the line. The code is a longer piece of it, and what is mapped from it keeps its rights; a
            // copy has `r--`.
            let size = |line: &str| {
                let ends = line.split_whitespace().filter_map(|w| w.split_once('-'));
                let ends = ends.filter_map(|(a, b)| Some((i64::from_str_radix(a, 16).ok()?, i64::from_str_radix(b, 16).ok()?)));
                ends.map(|(a, b)| b - a).next()
            };
            let name = path.file_name().expect("a name").to_string_lossy();
            let mapped = maps.lines().filter(|l| l.contains(&*name) && l.contains("r-x") && size(l) == Some(BYTES));
            assert_eq!(mapped.count(), 1, "{target:?}\n{maps}");
        }
    });
}

/// Where the system refuses to map the pages, as a sandbox may, the constants are copied, and nobody can write to them then either.
#[cfg(debug_assertions)]
#[test]
fn constants_that_the_system_does_not_map() {
    use vow_backend::faults::{with, Fault};
    use vow_backend::Target::{Arm64Windows, X86_64FreeBsd, X86_64Windows};
    in_both_modes(|| {
        for (n, target) in [1, 16_384, 40_000i64].into_iter().flat_map(|n| targets().into_iter().map(move |t| (n, t))) {
            let bytes: Vec<u8> = (0..n).map(|i| (i % 251) as u8 + 1).collect();
            let made = |p: Program| {
                let (program, places) = with(Fault::Refused, 0, || emitted(&with_data(p, &[(CONSTANTS, &bytes)]), target));
                // Windows and FreeBSD have no such call.
                assert_eq!(places, usize::from(!matches!(target, X86_64Windows | Arm64Windows | X86_64FreeBsd)), "{target:?}");
                run_elf(&program)
            };
            let ends = [CONSTANTS, CONSTANTS + n / 2, CONSTANTS + n - 1];
            // The memory behind them is one that a program can write to.
            let behind = (CONSTANTS + n + INITIAL_MEMORY - 1) / INITIAL_MEMORY * INITIAL_MEMORY;
            let read = main_only(|fb| {
                let shown = ends.iter().map(|at| print(load8(int(*at))));
                let more = [print(mem_grow(int(100_000))), store64(int(behind), int(5)), print(load64(int(behind)))];
                shown.chain(more).rev().fold(int(0), |rest, s| fb.seq(s, rest))
            });
            let mut want: Vec<i64> = ends.iter().map(|at| i64::from(bytes[(at - CONSTANTS) as usize])).collect();
            want.extend([behind, 5]);
            assert_eq!(made(read), Ok((lines(&want), 0)), "{n} bytes on {target:?}");
            for at in ends {
                let ran = made(main_only(|fb| fb.seq(store8(int(at), int(1)), load8(int(at)))));
                assert!(ran.as_ref().is_err_and(|e| e.contains("signal")), "{at} on {target:?}: {ran:?}");
            }
        }
    });
}

/// The interpreter says what the IR means, so it refuses every operation that writes to a constant, and none that reads one.
#[test]
fn the_interpreter_refuses_every_write_to_a_constant() {
    let (at, n) = (int(CONSTANTS + 64), 4000);
    let vector = |op, wide, args| prim(PrimOp::Simd(Simd { op, lanes: Lanes::I64, wide }), args);
    let load = |wide| vector(SimdOp::Load, wide, vec![at.clone()]);
    let words = || at.clone();
    let writes = [
        store64(words(), int(1)),
        store8(words(), int(1)),
        fill64(words(), int(1), int(1)),
        // Only its end is in it.
        fill64(int(CONSTANTS - 8), int(2), int(1)),
        prim(PrimOp::Store16, vec![words(), int(1)]),
        prim(PrimOp::Store32, vec![words(), int(1)]),
        prim(PrimOp::StoreWord, vec![words(), int(1)]),
        prim(PrimOp::FStore, vec![words(), float(1.0)]),
        prim(PrimOp::FStore32, vec![words(), float(1.0)]),
        prim(PrimOp::Lock, vec![words()]),
        vector(SimdOp::Store, false, vec![words(), load(false)]),
        vector(SimdOp::Store, true, vec![words(), load(true)]),
        print(sys(SysOp::Getrandom, vec![words(), int(8), int(0)])),
        print(sys(SysOp::Getrandom, vec![int(CONSTANTS - 8), int(9), int(0)])),
        print(sys(SysOp::ClockGettime, vec![int(1), words()])),
        print(sys(SysOp::Pipe, vec![words(), int(0)])),
        print(sys(SysOp::Getsockname, vec![int(0), int(1000), words()])),
    ];
    let bytes = vec![3; n];
    let run = |s: Expr| vow_backend::interpret(&with_data(main_only(|fb| fb.seq(s, int(0))), &[(CONSTANTS, &bytes)]), FUEL);
    for write in writes {
        let text = format!("{write:?}");
        let e = run(write).expect_err(&text);
        assert!(e.kind == ErrorKind::Runtime && e.message.contains("writes to a constant"), "{text}: {e:?}");
    }
    let end = CONSTANTS + n as i64;
    let reads = [
        print(load64(words())),
        print(prim(PrimOp::LoadWord, vec![words()])),
        print(sys(SysOp::Write, vec![int(1), words(), int(4)])),
        print_bytes(words(), int(4)),
        // Nothing is written, or only next to it.
        fill64(words(), int(0), int(1)),
        print(sys(SysOp::Getrandom, vec![words(), int(0), int(0)])),
        store8(int(CONSTANTS - 1), int(1)),
        store8(int(end), int(1)),
    ];
    for read in reads {
        let text = format!("{read:?}");
        run(read).expect(&text);
    }
}

/// What a host function writes is seen as well.
#[test]
fn the_interpreter_refuses_a_host_that_writes_to_a_constant() {
    let p = |at: i64| {
        let mut p = with_data(main_only(|_| call_import(ImportId(0), vec![int(at)])), &[(CONSTANTS, &[1, 2, 3])]);
        p.imports.push(vow_ir::Import { module: "env".into(), name: "poke".into(), params: vec![Ty::I64], ret: Ty::I64, c: None });
        p
    };
    for (at, wrong) in [(CONSTANTS + 1, true), (CONSTANTS - 1, false), (CONSTANTS + 3, false)] {
        let p = p(at);
        let mut it = Interpreter::new(&p).expect("a program");
        it.set_host(|call| {
            call.memory[call.args[0] as usize] ^= 1;
            Ok(0)
        });
        let ran = it.run_main();
        assert_eq!(ran.as_ref().is_err_and(|e| e.message.contains("writes to a constant")), wrong, "{at}: {ran:?}");
    }
}
