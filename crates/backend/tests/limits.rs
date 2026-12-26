//! Implementation limits: `validate` rejects exactly what the emitters or the default
//! stacks cannot handle, and whatever it accepts near a limit compiles and runs on all
//! three implementations.

mod common;
use common::*;
use vow_backend::limits::{MAX_FRAME_SLOTS, MAX_NESTING};

/// `Big` with one constructor of `n` I64 fields (`n + 1` slots).
fn big(pb: &mut ProgramBuilder, n: usize) -> TypeId {
    let fields = vec![Ty::I64; n];
    pb.data("Big", &[("B", &fields)])
}

fn big_value(t: TypeId, n: usize) -> Expr {
    ctor(t, 0, (0..n as i64).map(int).collect())
}

fn rejects(p: &Program, needle: &str) {
    let err = vow_backend::validate(p).expect_err(needle);
    // Limits are a typed kind, so callers never match on message text.
    assert_eq!(err.kind, vow_backend::ErrorKind::Limit, "{}", err.message);
    let err = err.message;
    assert!(err.contains(needle), "expected {:?} in {:?}", needle, err);
    assert!(emit_wasm(p).is_err() && emit_executable(p).is_err());
}

/// `main = let b = Big(..); f(b, f(b, ... f(b, 0)))` with `depth` nested calls, where
/// `f(b, n) = n + 1`: every pending call keeps a 999-slot argument live.
fn nested_big_calls(depth: usize) -> Program {
    let mut pb = ProgramBuilder::new();
    let t = big(&mut pb, 998);
    let f = pb.func("f", &[Ty::Data(t), Ty::I64], Ty::I64, |_, p| add(p[1].clone(), int(1)));
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        fb.let_(Ty::Data(t), big_value(t, 998), |_, b| {
            let mut e = int(0);
            for _ in 0..depth {
                e = call(f, vec![b.clone(), e]);
            }
            e
        })
    });
    pb.finish(m)
}

#[test]
fn live_slots_are_bounded_so_frames_fit_default_stacks() {
    // Regression: 200 nested calls each holding a 999-slot value were accepted and then
    // exhausted Node's stack (and needed an ~8 MB native frame at 998 calls).
    rejects(&nested_big_calls(200), "stack frame of more than");
    rejects(&nested_big_calls(998), "stack frame of more than");
    // The deepest nesting that fits runs everywhere.
    let fits = (1..20).take_while(|&n| vow_backend::validate(&nested_big_calls(n)).is_ok()).last().unwrap();
    assert!(fits >= 5, "a frame of {} slots should hold several 999-slot values", MAX_FRAME_SLOTS);
    expect("nested big calls", nested_big_calls(fits), &[], fits as i64);
}

#[test]
fn match_scratch_counts_toward_the_frame() {
    // Regression: nested matches on 999-slot values need a scratch local per slot in Wasm;
    // validate ignored them and emit_wasm then failed (over 50,000 locals).
    let build = |levels: usize| {
        let mut pb = ProgramBuilder::new();
        let t = big(&mut pb, 998);
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            fn nest(fb: &mut Fb, t: TypeId, left: usize) -> Expr {
                if left == 0 {
                    return int(5);
                }
                fb.match_(big_value(t, 998), t, Ty::I64, |fb, _, f| add(f[1].clone(), nest(fb, t, left - 1)))
            }
            nest(fb, t, levels)
        });
        pb.finish(m)
    };
    rejects(&build(30), "stack frame of more than");
    let fits = (1..30).take_while(|&n| vow_backend::validate(&build(n)).is_ok()).last().unwrap();
    assert!(fits >= 2);
    expect("nested big matches", build(fits), &[], 5 + fits as i64);
}

#[test]
fn wasm_function_size_is_bounded() {
    in_both_modes(|| {
        // Regression: 3000 calls passing a 999-slot local produced an 8.6 MB Wasm function,
        // over the engines' 7,654,321-byte limit.
        let build = |uses: usize| {
            let mut pb = ProgramBuilder::new();
            let t = big(&mut pb, 998);
            let g = pb.func("g", &[Ty::Data(t)], Ty::I64, |fb, p| fb.match_(p[0].clone(), t, Ty::I64, |_, _, f| f[997].clone()));
            let m = pb.func("main", &[], Ty::I64, |fb, _| {
                fb.let_(Ty::Data(t), big_value(t, 998), |_, b| {
                    // A balanced tree of additions over `uses` calls: shallow, and no locals.
                    fn tree(g: FuncId, b: &Expr, uses: usize) -> Expr {
                        if uses == 1 {
                            return call(g, vec![b.clone()]);
                        }
                        add(tree(g, b, uses / 2), tree(g, b, uses - uses / 2))
                    }
                    tree(g, &b, uses)
                })
            });
            pb.finish(m)
        };
        rejects(&build(3000), "code may exceed 7000000 bytes");
        let p = build(1500);
        let wasm = emit_wasm_with(&p, false).unwrap();
        assert!(wasm.len() > 4_000_000, "the accepted case is large: {} bytes", wasm.len());
        expect("big body", p, &[], 1500 * 997);
    });
}

/// `1 + (1 + (... + 0))` nested `depth` deep.
fn nested_adds(depth: usize) -> Program {
    main_only(|_| {
        let mut e = int(0);
        for _ in 0..depth {
            e = add(int(1), e);
        }
        e
    })
}

#[test]
fn every_entry_point_handles_the_nesting_limit_on_a_small_stack() {
    in_both_modes(|| {
        // Regression: validate overflowed the stack of a 6 MiB thread (debug build) at the
        // nesting it allows. The entry points now run on their own large stack.
        let at_limit = nested_adds(MAX_NESTING);
        let over = nested_adds(MAX_NESTING + 1);
        std::thread::Builder::new()
            .stack_size(256 << 10)
            .spawn(move || {
                vow_backend::validate(&at_limit).unwrap();
                assert_eq!(vow_backend::interpret(&at_limit, 10).unwrap(), Run { output: vec![], exit: Exit::Return(MAX_NESTING as i64) });
                emit_wasm(&at_limit).unwrap();
                emit_executable(&at_limit).unwrap();
                assert!(vow_backend::validate(&over).is_err());
                // Deep `Box` chains are dropped iteratively by nobody; keep the drop off this
                // small stack's critical path by leaking them.
                std::mem::forget(at_limit);
                std::mem::forget(over);
            })
            .unwrap()
            .join()
            .unwrap();
        expect("nesting at the limit", nested_adds(MAX_NESTING), &[], MAX_NESTING as i64);
    });
}

#[cfg(unix)]
#[test]
fn print_exits_nonzero_when_stdout_is_unusable() {
    in_both_modes(|| {
        // The ELF's print gives up with status 1 on a write error (here EBADF), and since a
        // write that makes no progress is treated the same way it can never spin forever.
        let p = main_only(|fb| fb.seq(print(int(42)), int(7)));
        let elf = emit_executable(&p).unwrap();
        let path = scratch_path("closed-stdout", "elf");
        {
            use std::io::Write;
            use std::os::unix::fs::OpenOptionsExt;
            let mut f = std::fs::OpenOptions::new().write(true).create_new(true).mode(0o755).open(&path).unwrap();
            f.write_all(&elf).unwrap();
        }
        let run = |redirect: &str| {
            for _ in 0..100 {
                let out = std::process::Command::new("sh").arg("-c").arg(format!("'{}' {}", path.display(), redirect)).output().unwrap();
                // 126: ETXTBSY from a concurrent fork in another test thread; retry.
                if out.status.code() != Some(126) {
                    return out.status.code();
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            panic!("could not run {}", path.display());
        };
        assert_eq!(run(">/dev/null"), Some(7));
        assert_eq!(run(">&-"), Some(1));
        let _ = std::fs::remove_file(path);
    });
}

/// `f_k` holds a near-limit frame and calls `f_{k-1}`; `main` calls `f_depth`.
fn chain_of_big_frames(depth: usize) -> Program {
    let mut pb = ProgramBuilder::new();
    let t = big(&mut pb, 998);
    let mut prev: Option<FuncId> = None;
    for k in 0..depth {
        let f = pb.func(&format!("f{}", k), &[Ty::I64], Ty::I64, |fb, p| {
            // Six 999-slot values live at once: a frame close to MAX_FRAME_SLOTS.
            let mut vals = Vec::new();
            fn hold(fb: &mut Fb, t: TypeId, left: usize, vals: &mut Vec<Expr>, last: Expr) -> Expr {
                if left == 0 {
                    return last;
                }
                fb.let_(Ty::Data(t), big_value(t, 998), |fb, v| {
                    vals.push(v);
                    hold(fb, t, left - 1, vals, last)
                })
            }
            let inner = match prev {
                Some(g) => add(call(g, vec![add(p[0].clone(), int(1))]), int(1)),
                None => p[0].clone(),
            };
            hold(fb, t, 6, &mut vals, inner)
        });
        prev = Some(f);
    }
    let last = prev.unwrap();
    let m = pb.func("main", &[], Ty::I64, |_, _| call(last, vec![int(0)]));
    pb.finish(m)
}

#[test]
fn chains_of_maximal_frames_fit_the_default_stacks() {
    let depth = 16; // 32 exceeds Node's default stack; 16 is the documented guarantee
    let p = chain_of_big_frames(depth);
    vow_backend::validate(&p).unwrap();
    expect("chain of big frames", p, &[], 2 * (depth as i64 - 1));
}

#[test]
fn memory_operations_and_imports_stay_within_their_measured_bounds() {
    in_both_modes(|| {
        // Inside a match on a 301-slot value, Wasm scratch locals have indices above 300 (two-
        // byte LEBs), so the memory operations' code is at its largest. The emitters fail with
        // an internal error if any function exceeds what `validate` measured.
        let mut pb = ProgramBuilder::new();
        let t = big(&mut pb, 300);
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            fb.match_(big_value(t, 300), t, Ty::I64, |fb, _, f| {
                let mut body = add(load64(int(8)), load8(int(16)));
                for i in (0..4_000i64).rev() {
                    let field = f[(i % 300) as usize].clone();
                    let stmt = match i % 5 {
                        0 => store64(int(i * 8 % 60_000), field),
                        1 => store8(int(i % 60_000), field),
                        2 => print_bytes(int(i % 1000), int(i % 3)),
                        3 => prim(PrimOp::Store64, vec![int(16), add(load64(int(i % 60_000)), mem_size())]),
                        _ => fb.let_(Ty::I64, mem_grow(int(i % 2)), |_, _| Expr::Unit),
                    };
                    body = fb.seq(stmt, body);
                }
                body
            })
        });
        let p = pb.finish(m);
        vow_backend::validate(&p).unwrap();
        check("many memory operations", p);

        // The same for host imports (Wasm only).
        let mut pb = ProgramBuilder::new();
        let t = big(&mut pb, 300);
        let f = pb.import("env", "truthy", &[Ty::I64], Ty::Bool);
        let m = pb.func("main", &[], Ty::I64, |fb, _| {
            fb.match_(big_value(t, 300), t, Ty::I64, |fb, _, fields| {
                let mut body = int(0);
                for i in 0..4_000usize {
                    body = fb.let_(Ty::Bool, call_import(f, vec![fields[i % 300].clone()]), |_, _| body);
                }
                body
            })
        });
        let p = pb.finish(m);
        vow_backend::validate(&p).unwrap();
        emit_wasm(&p).unwrap();
    });
}

/// `p` is over a limit of the optimising Wasm emitter, which says so with `needle`.
fn not_optimized(p: &Program, needle: &str) {
    let e = vow_backend::optimized_wasm(p, true).expect_err(needle);
    assert_eq!(e.kind, ErrorKind::Limit, "{}", e.message);
    assert!(e.message.contains(needle), "expected {:?} in {:?}", needle, e.message);
}

#[test]
fn control_flow_nested_too_deep_for_the_optimising_wasm_emitter() {
    // A jump table with an arm for each constructor, each arm in a `block` of its own.
    let build = |arms: usize| {
        let names: Vec<String> = (0..arms).map(|c| format!("C{}", c)).collect();
        let ctors: Vec<(&str, &[Ty])> = names.iter().map(|n| (n.as_str(), &[Ty::I64][..])).collect();
        let mut pb = ProgramBuilder::new();
        let t = pb.data("T", &ctors);
        let f = pb.func("f", &[Ty::Data(t), Ty::I64], Ty::I64, |fb, p| {
            fb.match_(p[0].clone(), t, Ty::I64, |fb, c, x| {
                let seen = print(x[0].clone());
                fb.seq(seen, mul(p[1].clone(), int(i64::from(c) + 3)))
            })
        });
        let last = arms as u32 - 1;
        let m = pb.func("main", &[], Ty::I64, |_, _| {
            let first = call(f, vec![ctor(t, 0, vec![int(7)]), int(1)]);
            let second = call(f, vec![ctor(t, last / 2, vec![int(8)]), first]);
            call(f, vec![ctor(t, last, vec![int(9)]), second])
        });
        pb.finish(m)
    };
    let result = |arms: i64| 3 * ((arms - 1) / 2 + 3) * (arms - 1 + 3);
    vow_backend::optimized_wasm(&build(900), true).unwrap();
    expect("a table of 900 arms", build(900), &[7, 8, 9], result(900));
    not_optimized(&build(1100), "nested too deep");
    expect("a table of 1100 arms", build(1100), &[7, 8, 9], result(1100));
}

/// The sum of all, in a tree of little depth.
fn sum(all: &[Expr]) -> Expr {
    match all {
        [one] => one.clone(),
        _ => add(sum(&all[..all.len() / 2]), sum(&all[all.len() / 2..])),
    }
}

#[test]
fn more_locals_than_the_optimising_wasm_emitter_makes() {
    // For each of these numbers it keeps an address of 32 bits and a product, too, from one
    // sum to the next.
    let build = |values: usize| {
        let mut pb = ProgramBuilder::new();
        let t = big(&mut pb, 998);
        let make = pb.func("make", &[Ty::I64], Ty::Data(t), |_, p| ctor(t, 0, (0..998).map(|i| add(p[0].clone(), int(8 * i))).collect()));
        fn with(fb: &mut Fb, t: TypeId, make: FuncId, left: usize, had: Vec<Expr>) -> Expr {
            if left > 0 {
                return fb.match_(call(make, vec![int(8 * left as i64)]), t, Ty::I64, |fb, _, more| {
                    with(fb, t, make, left - 1, had.iter().cloned().chain(more).collect())
                });
            }
            let line = |offset: i64| {
                let part = |x: &Expr| prim(PrimOp::Xor, vec![load64(add(x.clone(), int(offset))), mul(x.clone(), int(7))]);
                print(sum(&had.iter().map(part).collect::<Vec<_>>()))
            };
            let rest = fb.seq(line(8), sum(&had));
            let rest = fb.seq(store64(int(800), int(1)), rest);
            fb.seq(line(0), rest)
        }
        let m = pb.func("main", &[], Ty::I64, |fb, _| with(fb, t, make, values, vec![]));
        pb.finish(m)
    };
    vow_backend::optimized_wasm(&build(1), true).unwrap();
    not_optimized(&build(3), "too many locals");
    check("many locals", build(3));
}

#[test]
fn the_largest_functions_are_optimised() {
    // About as many operations as `validate` accepts in one function (`lib.rs` has a test of
    // what happens above the limit of the optimising emitters, which is far from this).
    let p = main_only(|fb| {
        fb.let_(Ty::I64, mem_size(), |fb, x| {
            let stores: Vec<Expr> = (0..14_000)
                .map(|k| store64(prim(PrimOp::And, vec![mul(x.clone(), int(k)), int(0x7ff8)]), add(x.clone(), int(k))))
                .collect();
            fn all(fb: &mut Fb, stores: &[Expr]) -> Expr {
                match stores {
                    [one] => one.clone(),
                    _ => {
                        let (a, b) = stores.split_at(stores.len() / 2);
                        let (a, b) = (all(fb, a), all(fb, b));
                        fb.seq(a, b)
                    }
                }
            }
            let stores = all(fb, &stores);
            fb.seq(stores, load64(int(0)))
        })
    });
    let optimized = vow_backend::optimized_wasm(&p, true).unwrap();
    assert!(4 * optimized.len() < 3 * emit_wasm_with(&p, false).unwrap().len());
    check("a very large function", p);
}

/// Two thousand numbers that are needed after calls, and in between thousands that are needed for a moment only. For each
/// of the long ones the allocator looks at registers full of short ones, and has to stop where it is clear that they
/// are worth more. On ARM64 that took 16 seconds here, and now it is a tenth of one.
#[test]
fn many_long_and_short_values_take_bounded_work() {
    const N: usize = 998;
    let mut pb = ProgramBuilder::new();
    let t = big(&mut pb, N);
    let make = pb.func("make", &[Ty::I64], Ty::Data(t), |_, p| ctor(t, 0, (0..N as i64).map(|i| add(p[0].clone(), int(8 * i))).collect()));
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        fb.match_(call(make, vec![int(1024)]), t, Ty::I64, |fb, _, few| {
            fb.match_(call(make, vec![int(2048)]), t, Ty::I64, |fb, _, more| {
                let had: Vec<Expr> = few.iter().cloned().chain(more).collect();
                let line = |offset: i64| {
                    let part = |x: &Expr| prim(PrimOp::Xor, vec![load64(add(x.clone(), int(offset))), mul(x.clone(), int(7))]);
                    print(sum(&had.iter().map(part).collect::<Vec<_>>()))
                };
                let first = fb.seq(line(0), store64(int(800), int(1)));
                let rest = fb.seq(line(8), sum(&had));
                fb.seq(first, rest)
            })
        })
    });
    let program = pb.finish(main);
    for target in [vow_backend::Target::Arm64Linux, vow_backend::Target::X86_64Linux] {
        let start = std::time::Instant::now();
        vow_backend::emit_native(&program, &vow_backend::Options::default(), target).unwrap();
        assert!(start.elapsed().as_secs() < 10, "{target:?}: {:?}", start.elapsed());
    }
}
