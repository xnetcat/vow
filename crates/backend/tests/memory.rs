//! Linear memory, `PrintBytes` and `Abort`: hand-written programs run on the interpreter,
//! under Node (Wasm) and natively (ELF), which must agree on output bytes and result, with
//! the interpreter's outcome also checked against a value computed here.

mod common;
use common::*;

const MIN: i64 = i64::MIN;
const MAX: i64 = i64::MAX;
const MIB: i64 = 1 << 20;

/// `s1; s2; ...; last`, each statement of type `Unit`.
fn block(fb: &mut Fb, stmts: Vec<Expr>, last: Expr) -> Expr {
    stmts.into_iter().rev().fold(last, |body, s| fb.seq(s, body))
}

/// `if cond { then } else { () }`
fn when(cond: Expr, then: Expr) -> Expr {
    if_(cond, then, Expr::Unit, Ty::Unit)
}

/// `fill(from, to, step)`: stores `i * 0x0101_0101_0101_0101 + 7` at every `i` in
/// `from, from + step, ..` below `to`, as a self tail loop.
fn fill_loop(pb: &mut ProgramBuilder) -> FuncId {
    let f = pb.declare("fill", &[Ty::I64, Ty::I64, Ty::I64], Ty::Unit);
    pb.define(f, |fb, p| {
        let (i, to, step) = (p[0].clone(), p[1].clone(), p[2].clone());
        let body = fb.seq(
            store64(i.clone(), add(mul(i.clone(), int(0x0101_0101_0101_0101)), int(7))),
            call(f, vec![add(i.clone(), step.clone()), to.clone(), step]),
        );
        if_(lt(i, to), body, Expr::Unit, Ty::Unit)
    });
    f
}

/// What `fill_loop` stores at `i`.
fn fill_value(i: i64) -> i64 {
    i.wrapping_mul(0x0101_0101_0101_0101).wrapping_add(7)
}

/// `sum64(i, to, step, acc)`: the sum of the 8-byte words at `i, i + step, ..` below `to`.
fn sum_loop(pb: &mut ProgramBuilder) -> FuncId {
    let f = pb.declare("sum64", &[Ty::I64, Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(f, |_, p| {
        let (i, to, step, acc) = (p[0].clone(), p[1].clone(), p[2].clone(), p[3].clone());
        if_(lt(i.clone(), to.clone()), call(f, vec![add(i.clone(), step.clone()), to, step, add(acc.clone(), load64(i))]), acc, Ty::I64)
    });
    f
}

#[test]
fn loads_and_stores_round_trip_extreme_values() {
    let p = main_only(|fb| {
        let stmts = vec![
            store64(int(0), int(MIN)),
            print(load64(int(0))),
            store64(int(8), int(MAX)),
            print(load64(int(8))),
            store64(int(16), int(-1)),
            print(load64(int(16))),
            print(load8(int(16))),
            print(load8(int(23))),
            store64(int(24), int(0x0102_0304_0506_0708)),
            print(load8(int(24))),
            print(load8(int(31))),
            store8(int(40), int(255)),
            print(load8(int(40))),
            print(load64(int(40))),
            store8(int(41), int(256)),
            store8(int(42), int(-1)),
            store8(int(43), int(0x1234)),
            store8(int(44), int(MIN)),
            store8(int(45), int(MAX)),
            print(load64(int(40))),
            // Unaligned.
            store64(int(1001), int(MIN + 5)),
            print(load64(int(1001))),
            print(load8(int(1001))),
            print(load8(int(1008))),
            print(mem_size()),
        ];
        block(fb, stmts, load8(int(42)))
    });
    let word40 = 255 | (255 << 16) | (0x34 << 24) | (0xFF << 40);
    expect("round trips", p, &[MIN, MAX, -1, 255, 255, 8, 1, 255, 255, word40, MIN + 5, 5, 0x80, INITIAL_MEMORY], 255);
}

#[test]
fn first_and_last_valid_bytes_before_and_after_growth() {
    let p = main_only(|fb| {
        fb.let_(Ty::I64, mem_size(), |fb, s| {
            let stmts = vec![
                store64(int(0), int(-2)),
                store64(sub(s.clone(), int(16)), int(MAX)),
                store8(sub(s.clone(), int(1)), int(22)),
                print(load8(int(0))),
                print(load64(int(0))),
                print(load8(sub(s.clone(), int(1)))),
                print(load64(sub(s.clone(), int(8)))),
                print(load64(sub(s.clone(), int(16)))),
            ];
            let after = fb.let_(Ty::I64, mem_grow(int(1)), |fb, old| {
                let stmts = vec![
                    print(old.clone()),
                    print(load8(old.clone())),
                    store8(old.clone(), int(33)),
                    print(load8(sub(mem_size(), int(1)))),
                    print(load64(sub(mem_size(), int(8)))),
                    store64(sub(mem_size(), int(8)), int(MIN)),
                    print(load64(sub(mem_size(), int(8)))),
                ];
                block(fb, stmts, mem_size())
            });
            block(fb, stmts, after)
        })
    });
    let s = INITIAL_MEMORY;
    expect("first and last bytes", p, &[254, -2, 22, 22 << 56, MAX, s, 0, 33, (22 << 48) | (33 << 56), MIN], s + 1);
}

#[test]
fn growth_by_one_byte_a_page_and_many_megabytes_stays_zeroed() {
    let mut pb = ProgramBuilder::new();
    let sum = sum_loop(&mut pb);
    let grow_many = pb.declare("grow_many", &[Ty::I64, Ty::I64], Ty::I64);
    // grow_many(k, acc): k growths by 1000 bytes; returns the sum of the old sizes.
    pb.define(grow_many, |_, p| {
        if_(
            le(p[0].clone(), int(0)),
            p[1].clone(),
            call(grow_many, vec![sub(p[0].clone(), int(1)), add(p[1].clone(), mem_grow(int(1000)))]),
            Ty::I64,
        )
    });
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let big = 64 * MIB;
        let stmts = vec![
            print(mem_grow(int(1))),
            print(mem_size()),
            print(load8(int(INITIAL_MEMORY))),
            print(mem_grow(int(0))),
            print(mem_size()),
            print(mem_grow(int(65536))),
            print(mem_size()),
            print(load64(sub(mem_size(), int(8)))),
            store64(sub(mem_size(), int(8)), int(-1)),
        ];
        let rest = fb.let_(Ty::I64, mem_grow(int(big)), |fb, old| {
            let stmts = vec![
                print(old.clone()),
                print(mem_size()),
                // Every 4096th word of the new 64 MiB is zero, and so is the last.
                print(call(sum, vec![old.clone(), mem_size(), int(4096), int(0)])),
                print(load64(sub(mem_size(), int(8)))),
                store64(sub(mem_size(), int(8)), int(77)),
                print(load64(sub(mem_size(), int(8)))),
                print(call(grow_many, vec![int(100), int(0)])),
                print(mem_size()),
                print(call(sum, vec![sub(mem_size(), int(100_000)), mem_size(), int(8), int(0)])),
            ];
            block(fb, stmts, load64(sub(old, int(8))))
        });
        block(fb, stmts, rest)
    });
    let s = INITIAL_MEMORY;
    let before_big = s + 1 + 65536;
    let after_big = before_big + 64 * MIB;
    let olds: i64 = (0..100).map(|k| after_big + 1000 * k).sum();
    expect(
        "growth",
        pb.finish(m),
        &[s, s + 1, 0, s + 1, s + 1, s + 1, before_big, 0, before_big, after_big, 0, 0, 77, olds, after_big + 100_000, 0],
        -1,
    );
}

#[test]
fn growth_that_fails_yields_minus_one_and_changes_nothing() {
    let p = main_only(|fb| {
        let steps = vec![
            print(mem_grow(int(-5))),
            print(mem_grow(int(MIN))),
            print(mem_grow(int(MAX))),
            print(mem_grow(int(1 << 45))),
            print(mem_size()),
            print(mem_grow(int(65536))),
            store64(sub(mem_size(), int(8)), int(7)),
            print(load64(sub(mem_size(), int(8)))),
            print(mem_grow(int(-1))),
            print(mem_size()),
        ];
        block(fb, steps, int(0))
    });
    let want = lines(&[-1, -1, -1, -1, INITIAL_MEMORY, INITIAL_MEMORY, 7, -1, INITIAL_MEMORY + 65536]);
    expect_outcome("growth that fails", p, Outcome { output: want, exit: Exit::Return(0) });
}

#[test]
fn print_bytes_empty_short_and_megabytes_interleaved_with_print_i64() {
    let size = 3 * MIB;
    let mut pb = ProgramBuilder::new();
    let fill = fill_loop(&mut pb);
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let hello: Vec<Expr> = b"hello".iter().enumerate().map(|(i, b)| store8(int(size + 100 + i as i64), int(i64::from(*b)))).collect();
        let mut stmts = vec![print(mem_grow(int(size + 1000))), call(fill, vec![int(0), int(size), int(8)])];
        stmts.extend(hello);
        stmts.extend([
            print(int(1)),
            print_bytes(int(0), int(0)),
            print(int(2)),
            print_bytes(int(size + 100), int(5)),
            print(int(3)),
            print_bytes(int(0), int(size)),
            print(int(4)),
            print_bytes(mem_size(), int(0)),
            print_bytes(sub(mem_size(), int(1)), int(1)),
            print(int(MIN)),
        ]);
        block(fb, stmts, int(5))
    });
    let mut want = lines(&[INITIAL_MEMORY, 1, 2]);
    want.extend_from_slice(b"hello");
    want.extend(lines(&[3]));
    for i in (0..size).step_by(8) {
        want.extend_from_slice(&fill_value(i).to_le_bytes());
    }
    want.extend(lines(&[4]));
    want.push(0);
    want.extend(lines(&[MIN]));
    expect_outcome("print_bytes", pb.finish(m), Outcome { output: want, exit: Exit::Return(5) });
}

#[test]
fn abort_in_nested_calls_and_in_a_tail_loop() {
    // main -> f1 -> f2 -> f3, which aborts with 21 after printing.
    let mut pb = ProgramBuilder::new();
    let f3 = pb.func("f3", &[Ty::I64], Ty::I64, |fb, p| {
        block(fb, vec![print(p[0].clone()), abort(add(p[0].clone(), int(1))), print(int(999))], int(0))
    });
    let f2 = pb.func("f2", &[Ty::I64], Ty::I64, |_, p| add(call(f3, vec![mul(p[0].clone(), int(2))]), int(1)));
    let f1 = pb.func("f1", &[Ty::I64], Ty::Unit, |_, p| print(call(f2, vec![p[0].clone()])));
    let m = pb.func("main", &[], Ty::I64, |fb, _| block(fb, vec![print(int(5)), call(f1, vec![int(10)]), print(int(6))], int(0)));
    expect_outcome("abort in nested calls", pb.finish(m), Outcome { output: lines(&[5, 20]), exit: Exit::Abort(21) });

    // A tail loop that aborts on its fourth iteration, with a code beyond eight bits, in a
    // program that also uses memory (so the memory registers are live).
    let mut pb = ProgramBuilder::new();
    let lp = pb.declare("lp", &[Ty::I64], Ty::I64);
    pb.define(lp, |fb, p| {
        let i = p[0].clone();
        let step = block(fb, vec![print(load64(int(0))), store64(int(0), i.clone())], call(lp, vec![add(i.clone(), int(1))]));
        let stop = fb.seq(abort(add(int(300), load64(int(0)))), int(0));
        if_(eq(i, int(3)), stop, step, Ty::I64)
    });
    let m = pb.func("main", &[], Ty::I64, |_, _| call(lp, vec![int(0)]));
    let p = pb.finish(m);
    expect_outcome("abort in a tail loop", p.clone(), Outcome { output: lines(&[0, 0, 1]), exit: Exit::Abort(302) });
    assert_eq!(Exit::Abort(302).status(), 46);

    // Negative and huge codes, and an abort inside an operand.
    for code in [-1, MIN, MAX, 256, 134] {
        let p = main_only(|fb| add(int(1), fb.seq(abort(int(code)), int(0))));
        expect_outcome(&format!("abort({})", code), p, Outcome { output: vec![], exit: Exit::Abort(code) });
    }
}

/// The bump allocator: the heap pointer lives at address 0 and starts at 64; `alloc(n)`
/// returns 8-byte aligned blocks, growing the memory as needed.
fn bump_allocator(pb: &mut ProgramBuilder) -> (FuncId, FuncId) {
    let init = pb.func("heap_init", &[], Ty::Unit, |_, _| store64(int(0), int(64)));
    let alloc = pb.func("alloc", &[Ty::I64], Ty::I64, |fb, p| {
        let n = p[0].clone();
        fb.let_(Ty::I64, load64(int(0)), |fb, ptr| {
            // end = ptr + ((n + 7) / 8) * 8
            let end_val = add(ptr.clone(), mul(div(add(n, int(7)), int(8)), int(8)));
            fb.let_(Ty::I64, end_val, |fb, end| {
                let grown = fb.let_(Ty::I64, mem_grow(sub(end.clone(), mem_size())), |_, _| Expr::Unit);
                let grow = when(lt(mem_size(), end.clone()), grown);
                block(fb, vec![grow, store64(int(0), end)], ptr)
            })
        })
    });
    (init, alloc)
}

#[test]
fn bump_and_free_list_allocators_build_arrays_and_lists() {
    let mut pb = ProgramBuilder::new();
    let (init, alloc) = bump_allocator(&mut pb);
    let fill = fill_loop(&mut pb);
    let sum = sum_loop(&mut pb);
    // Arrays: a block [len, elements...].
    let new_array = pb.func("new_array", &[Ty::I64], Ty::I64, |fb, p| {
        let n = p[0].clone();
        fb.let_(Ty::I64, call(alloc, vec![add(int(8), mul(n.clone(), int(8)))]), |fb, a| {
            let body = vec![
                store64(a.clone(), n.clone()),
                call(fill, vec![add(a.clone(), int(8)), add(add(a.clone(), int(8)), mul(n, int(8))), int(8)]),
            ];
            block(fb, body, a)
        })
    });
    let array_sum = pb.func("array_sum", &[Ty::I64], Ty::I64, |_, p| {
        let a = p[0].clone();
        call(sum, vec![add(a.clone(), int(8)), add(add(a.clone(), int(8)), mul(load64(a), int(8))), int(8), int(0)])
    });
    // Cells of 16 bytes [value, next] from a free list whose head lives at address 8.
    let cell = pb.func("cell", &[Ty::I64, Ty::I64], Ty::I64, |fb, p| {
        let (v, next) = (p[0].clone(), p[1].clone());
        fb.let_(Ty::I64, load64(int(8)), |fb, head| {
            let c = if_(eq(head.clone(), int(0)), call(alloc, vec![int(16)]), fb.seq(store64(int(8), load64(head.clone())), head), Ty::I64);
            fb.let_(Ty::I64, c, |fb, c| block(fb, vec![store64(c.clone(), v), store64(add(c.clone(), int(8)), next)], c))
        })
    });
    let build = pb.declare("build", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(build, |_, p| {
        let (n, list) = (p[0].clone(), p[1].clone());
        if_(le(n.clone(), int(0)), list.clone(), call(build, vec![sub(n.clone(), int(1)), call(cell, vec![n, list])]), Ty::I64)
    });
    let list_sum = pb.declare("list_sum", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(list_sum, |_, p| {
        let (l, acc) = (p[0].clone(), p[1].clone());
        if_(eq(l.clone(), int(0)), acc.clone(), call(list_sum, vec![load64(add(l.clone(), int(8))), add(acc, load64(l))]), Ty::I64)
    });
    let free_all = pb.declare("free_all", &[Ty::I64], Ty::Unit);
    pb.define(free_all, |fb, p| {
        let l = p[0].clone();
        let step = fb.let_(Ty::I64, load64(add(l.clone(), int(8))), |fb, next| {
            block(
                fb,
                vec![store64(add(l.clone(), int(8)), int(0)), store64(l.clone(), load64(int(8))), store64(int(8), l.clone())],
                call(free_all, vec![next]),
            )
        });
        if_(eq(l, int(0)), Expr::Unit, step, Ty::Unit)
    });
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let arrays: Vec<Expr> =
            [0, 10, 1000, 100_000].iter().map(|&n| print(call(array_sum, vec![call(new_array, vec![int(n)])]))).collect();
        let mut stmts = vec![call(init, vec![])];
        stmts.extend(arrays);
        stmts.push(print(load64(int(0))));
        let lists = fb.let_(Ty::I64, call(build, vec![int(5000), int(0)]), |fb, l| {
            let first = vec![print(call(list_sum, vec![l.clone(), int(0)])), print(load64(int(0))), call(free_all, vec![l])];
            let again = fb.let_(Ty::I64, call(build, vec![int(3000), int(0)]), |fb, l2| {
                // Reused cells: the heap pointer has not moved.
                block(fb, vec![print(call(list_sum, vec![l2, int(0)])), print(load64(int(0)))], mem_size())
            });
            block(fb, first, again)
        });
        block(fb, stmts, lists)
    });
    let p = pb.finish(m);

    // The same computation in Rust.
    let mut heap = 64i64;
    let mut printed = Vec::new();
    for n in [0i64, 10, 1000, 100_000] {
        let a = heap;
        heap += 8 + 8 * n;
        printed.push((0..n).map(|k| fill_value(a + 8 + 8 * k)).fold(0i64, i64::wrapping_add));
    }
    printed.push(heap);
    let after_arrays = heap;
    printed.push(5000 * 5001 / 2);
    heap += 16 * 5000;
    printed.push(heap);
    printed.push(3000 * 3001 / 2);
    printed.push(heap);
    let size = INITIAL_MEMORY.max(heap);
    assert!(after_arrays > INITIAL_MEMORY, "the arrays outgrow the initial memory");
    expect("allocators", p, &printed, size);
}

#[test]
fn building_a_string_in_memory() {
    // A string at address S: its length at S, its bytes from S + 8.
    const S: i64 = 1024;
    let mut pb = ProgramBuilder::new();
    let push = pb.func("push", &[Ty::I64], Ty::Unit, |fb, p| {
        fb.let_(Ty::I64, load64(int(S)), |fb, len| {
            block(fb, vec![store8(add(int(S + 8), len.clone()), p[0].clone())], store64(int(S), add(len, int(1))))
        })
    });
    // digits(n) for n <= 0 appends the decimal digits of -n (so MIN works).
    let digits = pb.declare("digits", &[Ty::I64], Ty::Unit);
    pb.define(digits, |fb, p| {
        let n = p[0].clone();
        let last = call(push, vec![sub(int(48), rem(n.clone(), int(10)))]);
        let more = fb.seq(call(digits, vec![div(n.clone(), int(10))]), last.clone());
        if_(lt(int(-10), n), last, more, Ty::Unit)
    });
    let push_int = pb.func("push_int", &[Ty::I64], Ty::Unit, |fb, p| {
        let n = p[0].clone();
        if_(
            lt(n.clone(), int(0)),
            fb.seq(call(push, vec![int(45)]), call(digits, vec![n.clone()])),
            call(digits, vec![sub(int(0), n)]),
            Ty::Unit,
        )
    });
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut stmts: Vec<Expr> = b"x=".iter().map(|b| call(push, vec![int(i64::from(*b))])).collect();
        for (k, n) in [-12345, MIN, MAX, 0, 7].iter().enumerate() {
            if k > 0 {
                stmts.push(call(push, vec![int(44)]));
            }
            stmts.push(call(push_int, vec![int(*n)]));
        }
        stmts.push(call(push, vec![int(10)]));
        stmts.push(print_bytes(int(S + 8), load64(int(S))));
        block(fb, stmts, load64(int(S)))
    });
    let text = format!("x=-12345,{},{},0,7\n", MIN, MAX);
    expect_outcome("string building", pb.finish(m), Outcome { output: text.clone().into_bytes(), exit: Exit::Return(text.len() as i64) });
}

/// Grows by `step` bytes until growth fails; prints nothing.
fn grow_forever(step: i64) -> Program {
    let mut pb = ProgramBuilder::new();
    let lp = pb.declare("lp", &[Ty::I64], Ty::I64);
    pb.define(lp, |fb, p| {
        let touched = fb.seq(store8(sub(mem_size(), int(1)), int(1)), call(lp, vec![add(p[0].clone(), int(1))]));
        let more = grow_statement(fb, step);
        fb.seq(more, touched)
    });
    let m = pb.func("main", &[], Ty::I64, |_, _| call(lp, vec![int(0)]));
    pb.finish(m)
}

fn grow_statement(fb: &mut Fb, step: i64) -> Expr {
    // A `Unit`-typed statement, which prints nothing.
    if_(lt(grow_or_end(fb, int(step)), int(0)), print(int(0)), Expr::Unit, Ty::Unit)
}

#[test]
fn growth_to_the_limit_ends_as_abort_134_on_all_three() {
    in_both_modes(|| {
        // Interpreter: a 64 MiB maximum. Wasm: the module's 65,535-page maximum (Node grants
        // it; reserving is lazy). Native: a reservation of 64 MiB (`run_with_memory`). Each ends as Abort(134) after a different number of steps; the
        // program prints nothing, so the outcomes are identical.
        let p = grow_forever(16 * MIB);
        let want = Session { output: vec![], exits: vec![Exit::Abort(134)] };
        let interp = interp_session(&p, &[("main", vec![])], Some(64 * MIB)).unwrap();
        assert_eq!(interp, want);
        let wasm = run_wasm_sessions(&[(emit_wasm(&p).unwrap(), vec![("main", vec![])])]).remove(0).unwrap();
        assert_eq!(wasm.1, want);
        assert_eq!(run_with_memory(&p, 64 * MIB), (vec![], 134));
        // A much lower limit still leaves room for the initial memory.
        assert_eq!(run_with_memory(&p, MIB), (vec![], 134));

        // Under the limit the memory works and grows until the reservation is used up: print
        // the step before each 4 MiB growth, touching the last byte after it.
        let mut pb = ProgramBuilder::new();
        let lp = pb.declare("lp", &[Ty::I64], Ty::I64);
        pb.define(lp, |fb, p| {
            let stmts = vec![print(p[0].clone()), grow_statement(fb, 4 * MIB), store8(sub(mem_size(), int(1)), int(1))];
            block(fb, stmts, call(lp, vec![add(p[0].clone(), int(1))]))
        });
        let m = pb.func("main", &[], Ty::I64, |_, _| call(lp, vec![int(0)]));
        let (output, status) = run_with_memory(&pb.finish(m), 64 * MIB);
        let steps = output.iter().filter(|b| **b == b'\n').count() as i64;
        assert_eq!((output, status), (lines(&(0..steps).collect::<Vec<_>>()), 134));
        // 256 MiB of address space gives a 128 MiB reservation, halved to 64 MiB: the initial
        // 64 KiB plus 15 growths of 4 MiB, the 16th fails.
        assert_eq!(steps, 16, "growth steps before the limit");

        // The interpreter's default maximum is 1 GiB.
        let p = main_only(|fb| block(fb, vec![print(mem_grow(int((1 << 30) - INITIAL_MEMORY - 1)))], mem_grow(int(2))));
        assert_eq!(vow_backend::interpret(&p, FUEL).unwrap(), Run { output: lines(&[INITIAL_MEMORY]), exit: Exit::Return(-1) });
    });
}

#[test]
fn wasm_memory_reaches_its_maximum_and_maps_high_addresses_correctly() {
    in_both_modes(|| {
        // Grows to exactly MAX_WASM_MEMORY, uses its last byte (an address above 2^31, a
        // negative i32), then fails to grow by one more byte.
        let max = vow_backend::limits::MAX_WASM_MEMORY;
        let p = main_only(|fb| {
            let stmts = vec![
                print(mem_grow(int(max - INITIAL_MEMORY))),
                print(mem_size()),
                store8(int(max - 1), int(7)),
                store64(int(max - 16), int(MIN)),
                print(load8(int(max - 1))),
                print(load64(int(max - 16))),
                print(load64(int(max - 8))),
                print_bytes(int(max - 1), int(1)),
                print(mem_grow(int(0))),
                print(mem_grow(int(1))),
            ];
            block(fb, stmts, int(0))
        });
        let mut want = lines(&[INITIAL_MEMORY, max, 7, MIN, 7 << 56]);
        want.push(7);
        want.extend(lines(&[max, -1]));
        let wasm = run_wasm_sessions(&[(emit_wasm(&p).unwrap(), vec![("main", vec![])])]).remove(0).unwrap();
        assert_eq!(wasm.1, Session { output: want, exits: vec![Exit::Return(0)] });
    });
}

#[test]
fn native_memory_grows_beyond_four_gibibytes() {
    in_both_modes(|| {
        // Wasm stops at 4 GiB; the native memory does not, and addresses above 2^32 work.
        let g = 1i64 << 30;
        let p = main_only(|fb| {
            let stmts = vec![
                print(mem_grow(int(8 * g))),
                store64(sub(mem_size(), int(8)), int(123)),
                store8(int(4 * g + 3), int(9)),
                store8(int(3), int(5)),
                print(load64(sub(mem_size(), int(8)))),
                print(load8(int(4 * g + 3))),
                print(load8(int(3))),
                print(load8(int(5 * g))),
            ];
            block(fb, stmts, mem_size())
        });
        let (output, status) = run_with_memory(&p, 16 * g);
        assert_eq!(output, lines(&[INITIAL_MEMORY, 123, 9, 5, 0]));
        assert_eq!(status, ((INITIAL_MEMORY + 8 * g) & 0xFF) as i32);
    });
}

#[test]
fn out_of_range_addresses_fail_instead_of_wrapping() {
    in_both_modes(|| {
        // The IR forbids these; each implementation must stop rather than touch another byte.
        // In Wasm an address of 2^32 + 5 must not wrap to 5.
        for (name, addr) in [("2^32 + 5", (1i64 << 32) + 5), ("-1", -1), ("MIN", MIN), ("size", INITIAL_MEMORY)] {
            let p = main_only(|fb| fb.seq(store8(int(5), int(1)), load8(int(addr))));
            let err = vow_backend::interpret(&p, FUEL).unwrap_err();
            assert_eq!(err.kind, ErrorKind::Runtime, "{}", name);
            assert!(err.message.contains("outside the memory"), "{}: {}", name, err.message);
            let wasm = run_wasm_batch(&[emit_wasm(&p).unwrap()]).remove(0);
            assert!(wasm.as_ref().is_err_and(|e| outside_the_memory(e)), "{}: {:?}", name, wasm);
            let elf = run_elf(&emit_executable(&p).unwrap());
            assert!(elf.as_ref().is_err_and(|e| e.contains("signal")), "{}: {:?}", name, elf);
        }
        // An 8-byte access that starts in bounds but ends outside.
        let p = main_only(|_| load64(sub(mem_size(), int(7))));
        assert!(vow_backend::interpret(&p, FUEL).is_err());
        assert!(run_elf(&emit_executable(&p).unwrap()).is_err());
        assert!(run_wasm_batch(&[emit_wasm(&p).unwrap()]).remove(0).is_err());
    });
}

#[test]
fn programs_without_memory_pay_nothing_for_it() {
    if matches!(host(), Target::X86_64Windows | Target::Arm64Windows | Target::X86_64FreeBsd) {
        // What the runtime keeps is in front of the memory there, so every program has some.
        return;
    }
    in_both_modes(|| {
        // No memory, global or memory export in Wasm (checked by `expected_interface` in every
        // differential test), and no mmap in the native start-up code.
        let mmap: &[u8] = match host() {
            Target::Arm64Macos => b"_mmap\0",
            // The memory is a part of the file, and this makes it usable.
            Target::X86_64Macos => b"_mprotect\0",
            Target::Arm64Linux => &[0xC8, 0x1B, 0x80, 0xD2], // mov x8, #222
            _ => &[0xB8, 0x09, 0x00, 0x00, 0x00, 0x0F, 0x05],
        };
        let contains = |hay: &[u8]| hay.windows(mmap.len()).any(|w| w == mmap);
        let plain = main_only(|fb| fb.seq(print(int(1)), int(0)));
        assert!(!contains(&emit_executable(&plain).unwrap()));
        let with_memory = main_only(|_| mem_size());
        assert!(contains(&emit_executable(&with_memory).unwrap()));
        expect("memory size only", with_memory, &[], INITIAL_MEMORY);
    });
}

/// Loads and stores of 16 and 32 bits: which bytes they touch, what they cut off, and the sign.
#[test]
fn narrow_numbers_keep_their_low_bits_and_their_sign() {
    let of = |op, args| prim(op, args);
    let (load16, store16) = (|a| prim(PrimOp::Load16, vec![a]), |a, v| of(PrimOp::Store16, vec![a, v]));
    let (load32, store32) = (|a| prim(PrimOp::Load32, vec![a]), |a, v| of(PrimOp::Store32, vec![a, v]));
    let values =
        [0, 1, -1, 127, 128, 32767, 32768, -32768, -32769, 65535, 65536, 0x7FFF_FFFF, 0x8000_0000, -0x8000_0001, 0x1_0000_0000, MIN, MAX];
    let mut want = Vec::new();
    for v in values {
        let (low16, low32) = (v & 0xFFFF, v & 0xFFFF_FFFF);
        want.extend([i64::from(v as i16), low16 << 16 | !(0xFFFF << 16), i64::from(v as i32), low32 << 16 | !(0xFFFF_FFFF << 16)]);
    }
    let mut pb = ProgramBuilder::new();
    // The value as a constant and as one the optimiser does not know, at any address.
    let round = pb.declare("round", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(round, |fb, p| {
        let (v, at, left) = (p[0].clone(), p[1].clone(), p[2].clone());
        let stmts = vec![
            store64(at.clone(), int(-1)),
            store16(add(at.clone(), int(2)), v.clone()),
            print(load16(add(at.clone(), int(2)))),
            print(load64(at.clone())),
            store64(at.clone(), int(-1)),
            store32(add(at.clone(), int(2)), v.clone()),
            print(load32(add(at.clone(), int(2)))),
            print(load64(at.clone())),
        ];
        let body = block(fb, stmts, call(round, vec![v, add(at, int(8)), sub(left.clone(), int(1))]));
        if_(eq(left, int(0)), int(0), body, Ty::I64)
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let stmts = values.iter().map(|v| fb_drop(call(round, vec![int(*v), int(4093), int(1)]))).collect();
        block(fb, stmts, int(0))
    });
    expect("narrow numbers", pb.finish(main), &want, 0);
    let p = main_only(|fb| {
        let mut stmts = Vec::new();
        for v in values {
            stmts.extend([store64(int(800), int(-1)), store16(int(802), int(v)), print(load16(int(802))), print(load64(int(800)))]);
            stmts.extend([store64(int(800), int(-1)), store32(int(802), int(v)), print(load32(int(802))), print(load64(int(800)))]);
        }
        block(fb, stmts, int(0))
    });
    expect("narrow constants", p, &want, 0);
}

/// A call for its effects.
fn fb_drop(e: Expr) -> Expr {
    when(eq(e, int(1)), Expr::Unit)
}

/// The last bytes of the memory, and one more.
#[test]
fn narrow_accesses_outside_the_memory_fail() {
    let ops: [(PrimOp, i64); 3] = [(PrimOp::Load16, 2), (PrimOp::Load32, 4), (PrimOp::FLoad32, 4)];
    let load = |op, at| {
        let x = prim(op, vec![at]);
        if op == PrimOp::FLoad32 {
            bits(x)
        } else {
            x
        }
    };
    let store = |op, at| match op {
        PrimOp::Load16 => prim(PrimOp::Store16, vec![at, int(-5)]),
        PrimOp::Load32 => prim(PrimOp::Store32, vec![at, int(-5)]),
        _ => prim(PrimOp::FStore32, vec![at, float(1.5)]),
    };
    for (op, bytes) in ops {
        let p = main_only(|fb| fb.seq(store(op, sub(mem_size(), int(bytes))), load(op, sub(mem_size(), int(bytes)))));
        check(&format!("the last {bytes} bytes"), p);
    }
    let mut programs = Vec::new();
    for (op, bytes) in ops {
        for at in [INITIAL_MEMORY - bytes + 1, INITIAL_MEMORY, -1, -bytes, MIN, MAX, MAX - bytes + 1, (1 << 32) + 8] {
            for known in [true, false] {
                let at = if known { int(at) } else { add(mem_size(), int(at.wrapping_sub(INITIAL_MEMORY))) };
                programs.push((format!("{op:?} at {at:?}"), main_only(|_| load(op, at.clone()))));
                programs.push((format!("a store like {op:?} at {at:?}"), main_only(|fb| fb.seq(store(op, at.clone()), int(0)))));
            }
        }
    }
    in_both_modes(|| {
        let modules: Vec<Vec<u8>> = programs.iter().map(|(_, p)| emit_wasm(p).unwrap()).collect();
        for ((name, p), wasm) in programs.iter().zip(run_wasm_batch(&modules)) {
            assert!(vow_backend::interpret(p, FUEL).is_err(), "{name}");
            assert!(wasm.as_ref().is_err_and(|e| outside_the_memory(e)), "{name}: {wasm:?}");
            let elf = run_elf(&emit_executable(p).unwrap());
            assert!(elf.as_ref().is_err_and(|e| e.contains("signal")), "{name}: {elf:?}");
        }
    });
}

/// The values `Fill64` is tested with: equal bytes and different ones.
const FILLS: [i64; 5] = [0, -1, 0x7F7F_7F7F_7F7F_7F7F, 0x0102_0304_0506_0708, 0x0101_0101_0101_0100];

/// Every length around the places where an implementation changes its method, at an address
/// that is not aligned, between bytes that must stay.
#[test]
fn fills_of_every_length_leave_their_surroundings_alone() {
    let mut pb = ProgramBuilder::new();
    // mark(a, end): the bytes a, a + 1, .. below end become 0xAB.
    let mark = pb.declare("mark", &[Ty::I64, Ty::I64], Ty::Unit);
    pb.define(mark, |fb, p| {
        let step = fb.seq(store8(p[0].clone(), int(0xAB)), call(mark, vec![add(p[0].clone(), int(1)), p[1].clone()]));
        if_(lt(p[0].clone(), p[1].clone()), step, Expr::Unit, Ty::Unit)
    });
    // sum(a, end, acc): a hash of the bytes.
    let sum = pb.declare("sum", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(sum, |_, p| {
        let next = add(mul(p[2].clone(), int(31)), load8(p[0].clone()));
        if_(lt(p[0].clone(), p[1].clone()), call(sum, vec![add(p[0].clone(), int(1)), p[1].clone(), next]), p[2].clone(), Ty::I64)
    });
    let lengths: Vec<i64> = (0..=40).chain(124..=132).chain([255, 256, 1000]).collect();
    let mut want = Vec::new();
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut stmts = Vec::new();
        for (k, &n) in lengths.iter().enumerate() {
            let (from, value) = (1000 + 8 + k as i64 % 9, FILLS[k % FILLS.len()]);
            let end = from + 8 * n + 40;
            // The count reaches the primitive as a value the compiler does not know.
            stmts.push(call(mark, vec![int(1000), int(end)]));
            stmts.push(fill64(int(from), sub(mem_size(), int(INITIAL_MEMORY - n)), int(value)));
            stmts.push(print(call(sum, vec![int(1000), int(end), int(0)])));
            let mut bytes = vec![0xABu8; (end - 1000) as usize];
            for w in 0..n {
                let at = (from - 1000 + 8 * w) as usize;
                bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
            }
            want.push(bytes.iter().fold(0i64, |acc, b| acc.wrapping_mul(31).wrapping_add(i64::from(*b))));
        }
        block(fb, stmts, int(0))
    });
    expect("fills", pb.finish(main), &want, 0);
}

/// The last words of the memory can be filled; a count below 1 stores nothing and the
/// address then does not matter.
#[test]
fn fills_at_the_edges_and_of_nothing() {
    for value in FILLS {
        let p = main_only(|fb| {
            let stmts = vec![
                fill64(int(INITIAL_MEMORY - 16), int(2), int(value)),
                print(load64(int(INITIAL_MEMORY - 8))),
                fill64(int(0), int(INITIAL_MEMORY / 8), int(value)),
                print(load64(int(INITIAL_MEMORY / 2))),
                fill64(int(-1), int(0), int(7)),
                fill64(int(MIN), int(-1), int(7)),
                fill64(int(8), int(MIN), int(7)),
            ];
            block(fb, stmts, load64(int(8)))
        });
        expect("edges", p, &[value, value], value);
    }
}

/// A fill is a write: what was loaded before it is loaded again, in straight code and in a
/// loop, and it is never removed. It does not change the size.
#[test]
fn loads_are_not_kept_across_a_fill() {
    let p = main_only(|fb| {
        fb.let_(Ty::I64, load64(int(4000)), |fb, before| {
            let fill = fill64(int(3992), int(3), int(5));
            let after = fb.let_(Ty::I64, load64(int(4000)), |_, after| add(mul(before, int(10)), after));
            let size = fb.let_(Ty::I64, after, |fb, x| fb.seq(print(sub(mem_size(), int(INITIAL_MEMORY))), x));
            fb.seq(fill, size)
        })
    });
    expect("straight", p, &[0], 5);
    let mut pb = ProgramBuilder::new();
    let count = pb.declare("count", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(count, |fb, p| {
        fb.let_(Ty::I64, load64(int(4000)), |fb, x| {
            let next = call(count, vec![sub(p[0].clone(), int(1)), add(p[1].clone(), x)]);
            let step = fb.seq(fill64(int(4000), int(1), p[0].clone()), next);
            if_(eq(p[0].clone(), int(0)), p[1].clone(), step, Ty::I64)
        })
    });
    let main = pb.func("main", &[], Ty::I64, |_, _| call(count, vec![int(10), int(0)]));
    // 0 + 10 + 9 + .. + 2: each round reads what the one before it filled in.
    expect("loop", pb.finish(main), &[], 54);
}

/// What is loaded before something that writes and what is loaded behind it, where both are
/// needed only after that: an emitter that computes operands late must not move the first
/// load over the write, nor the second one before it.
#[test]
fn loads_do_not_swap_with_what_writes() {
    type Write = fn(&mut Fb, FuncId) -> Expr;
    type Read = fn() -> Expr;
    const AT: i64 = 4000;
    let writes: [(&str, Write); 10] = [
        ("store64", |fb, _| fb.seq(store64(int(AT), int(-7)), int(1))),
        ("store8", |fb, _| fb.seq(store8(int(AT), int(77)), int(1))),
        ("fstore", |fb, _| fb.seq(prim(PrimOp::FStore, vec![int(AT), float(1.5)]), int(1))),
        ("store16", |fb, _| fb.seq(prim(PrimOp::Store16, vec![int(AT + 4), int(-77)]), int(1))),
        ("store32", |fb, _| fb.seq(prim(PrimOp::Store32, vec![int(AT - 1), int(-77)]), int(1))),
        ("fstore32", |fb, _| fb.seq(prim(PrimOp::FStore32, vec![int(AT), float(1.5)]), int(1))),
        ("fill64", |fb, _| fb.seq(fill64(int(AT - 8), int(3), int(99)), int(1))),
        ("read", |_, _| sys(SysOp::Read, vec![int(0), int(AT), int(5)])),
        ("call", |_, f| call(f, vec![int(3)])),
        ("grow", |_, _| mem_grow(int(1))),
    ];
    let reads: [(&str, Read); 7] = [
        ("load64", || load64(int(AT))),
        ("load8", || load8(int(AT))),
        ("fload", || bits(prim(PrimOp::FLoad, vec![int(AT)]))),
        ("load16", || prim(PrimOp::Load16, vec![int(AT)])),
        ("load32", || prim(PrimOp::Load32, vec![int(AT)])),
        ("fload32", || bits(prim(PrimOp::FLoad32, vec![int(AT)]))),
        ("size", mem_size),
    ];
    for (what, write) in writes {
        for (how, read) in &reads {
            let mut pb = ProgramBuilder::new();
            // Calls itself, so that it stays a call.
            let writer = pb.declare("writer", &[Ty::I64], Ty::I64);
            pb.define(writer, |fb, p| {
                let next = call(writer, vec![sub(p[0].clone(), int(1))]);
                let next = add(next, int(1));
                let body = fb.seq(store64(int(AT), p[0].clone()), next);
                if_(lt(int(0), p[0].clone()), body, int(0), Ty::I64)
            });
            let main = pb.func("main", &[], Ty::I64, |fb, _| {
                // Unknown to the optimiser, and as a float no NaN.
                let first = sys(SysOp::Read, vec![int(0), int(AT), int(6)]);
                let written = write(fb, writer);
                fb.let_(Ty::I64, first, |fb, first| {
                    fb.let_(Ty::I64, read(), |fb, before| {
                        fb.let_(Ty::I64, written, |fb, written| {
                            fb.let_(Ty::I64, read(), |_, after| add(mul(sub(before, after), int(10)), sub(written, first)))
                        })
                    })
                })
            });
            check(&format!("{how} around {what}"), pb.finish(main));
        }
    }
}

#[test]
fn fills_outside_the_memory_fail() {
    in_both_modes(|| {
        let size = INITIAL_MEMORY;
        // 2^61 words are 2^64 bytes, and 2^32 + 5 must not wrap to 5.
        let cases = [(size - 8, 2), (size, 1), (-8, 1), (-8, 2), (8, 1 << 61), (0, i64::MAX), ((1 << 32) + 5, 1), (5, 1 << 29)];
        for (addr, words) in cases {
            for value in [0, 0x0102] {
                let p = main_only(|fb| fb.seq(fill64(int(addr), int(words), int(value)), int(0)));
                let name = format!("{words} words at {addr}");
                let err = vow_backend::interpret(&p, FUEL).unwrap_err();
                assert!(err.message.contains("outside the memory"), "{name}: {}", err.message);
                assert!(run_wasm_batch(&[emit_wasm(&p).unwrap()]).remove(0).is_err(), "{name}");
                let elf = run_elf(&emit_executable(&p).unwrap());
                assert!(elf.as_ref().is_err_and(|e| e.contains("signal")), "{name}: {elf:?}");
            }
        }
    });
}
