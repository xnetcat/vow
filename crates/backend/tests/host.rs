//! The host interface: imports called from the program and exports called by the host,
//! under Node (Wasm) and the interpreter, which must agree. Linux rejects imports.

mod common;
use common::*;

/// `s1; s2; ...; last`, each statement of type `Unit`.
fn block(fb: &mut Fb, stmts: Vec<Expr>, last: Expr) -> Expr {
    stmts.into_iter().rev().fold(last, |body, s| fb.seq(s, body))
}

/// Runs `calls` on the interpreter and under Node and asserts both give `want`.
fn agree(name: &str, p: &Program, calls: &[Call], want: &Session) {
    let interp = interp_session(p, calls, None).unwrap_or_else(|e| panic!("{}: interpreter: {}", name, e));
    assert_eq!(&interp, want, "{}: interpreter", name);
    for opt in MODES {
        let wasm = emit_wasm_with(p, opt).unwrap_or_else(|e| panic!("{}: emit_wasm: {}", name, e));
        let (interface, session) = run_wasm_sessions(&[(wasm, calls.to_vec())]).remove(0).unwrap_or_else(|e| panic!("{}: {}", name, e));
        assert_eq!(interface, expected_interface(p), "{} (optimize {}): interface", name, opt);
        assert_eq!(&session, want, "{} (optimize {}): Wasm", name, opt);
    }
}

/// A program importing every test host function.
fn importer() -> Program {
    let mut pb = ProgramBuilder::new();
    let add3 = pb.import("env", "add3", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    let truthy = pb.import("env", "truthy", &[Ty::I64], Ty::Bool);
    let log = pb.import("env", "log", &[Ty::I64, Ty::Bool], Ty::Unit);
    let const42 = pb.import("env", "const42", &[], Ty::I64);
    let as_int = |b: Expr| if_(b, int(1), int(0), Ty::I64);
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let stmts = vec![
            print(call_import(add3, vec![int(1), int(2), int(i64::MAX)])),
            // The host returns 7 for a Bool: any non-zero value is true.
            print(as_int(call_import(truthy, vec![int(7)]))),
            print(as_int(call_import(truthy, vec![int(0)]))),
            print(as_int(call_import(truthy, vec![int(-1)]))),
            call_import(log, vec![int(-5), boolean(true)]),
            print(int(8)),
            call_import(log, vec![call_import(const42, vec![]), lt(int(2), int(1))]),
        ];
        block(fb, stmts, call_import(const42, vec![]))
    });
    pb.finish(m)
}

#[test]
fn imports_with_i64_and_bool_arguments_and_every_result_type() {
    let p = importer();
    let mut output = lines(&[i64::MIN + 2, 1, 0, 1]);
    output.extend_from_slice(b"log -5 1\n8\nlog 42 0\n");
    agree("imports", &p, &[("main", vec![])], &Session { output, exits: vec![Exit::Return(42)] });
}

/// Exports keeping a counter at address 0 and a flag at address 8.
fn counter() -> Program {
    let mut pb = ProgramBuilder::new();
    let add = pb.func("add", &[Ty::I64], Ty::I64, |fb, p| {
        fb.let_(Ty::I64, add(load64(int(0)), p[0].clone()), |fb, n| fb.seq(store64(int(0), n.clone()), n))
    });
    let get = pb.func("get", &[], Ty::I64, |_, _| load64(int(0)));
    let reset = pb.func("reset", &[], Ty::Unit, |_, _| store64(int(0), int(0)));
    let set_flag = pb.func("set_flag", &[Ty::Bool, Ty::I64], Ty::Bool, |fb, p| {
        let was = eq(load64(int(8)), int(1));
        fb.let_(Ty::Bool, was, |fb, was| {
            let v = if_(p[0].clone(), int(1), int(0), Ty::I64);
            block(fb, vec![store64(int(8), v), print(p[1].clone())], was)
        })
    });
    let fail = pb.func("fail", &[Ty::I64], Ty::Unit, |_, p| abort(p[0].clone()));
    let m = pb.func("main", &[], Ty::I64, |_, _| call(get, vec![]));
    pb.export("add", add);
    pb.export("get", get);
    pb.export("reset", reset);
    pb.export("set_flag", set_flag);
    pb.export("fail", fail);
    // The same function may be exported twice, and main may be exported under a new name.
    pb.export("counter_value", get);
    pb.export("entry", m);
    pb.finish(m)
}

#[test]
fn exports_called_with_arguments_keep_state_in_memory() {
    let p = counter();
    let calls: Vec<Call> = vec![
        ("add", vec![5]),
        ("add", vec![-12]),
        ("get", vec![]),
        ("counter_value", vec![]),
        ("main", vec![]),
        ("set_flag", vec![1, 77]),
        ("set_flag", vec![0, 78]),
        ("set_flag", vec![1, 79]),
        ("reset", vec![]),
        ("entry", vec![]),
        ("add", vec![i64::MAX]),
        ("add", vec![1]),
        ("fail", vec![300]),
        ("get", vec![]),
    ];
    let r = Exit::Return;
    let want = Session {
        output: lines(&[77, 78, 79]),
        exits: vec![r(5), r(-7), r(-7), r(-7), r(-7), r(0), r(1), r(0), r(0), r(0), r(i64::MAX), r(i64::MIN), Exit::Abort(300)],
    };
    agree("counter", &p, &calls, &want);

    // The interpreter refuses what a Wasm host could not do either.
    let mut it = Interpreter::new(&p).unwrap();
    assert_eq!(it.call_export("nope", &[]).unwrap_err().kind, ErrorKind::Runtime);
    assert!(it.call_export("add", &[]).unwrap_err().message.contains("takes 1 arguments"));
    assert_eq!(it.call_export("fail", &[3]).unwrap(), Exit::Abort(3));
    assert!(it.call_export("get", &[]).unwrap_err().message.contains("has ended"));
}

/// A host may pass any `i64` for a `Bool` parameter: every non-zero value is true, however
/// the parameter is used, and calls between functions of the program are unaffected.
#[test]
fn bool_arguments_of_exports_are_normalised() {
    let mut pb = ProgramBuilder::new();
    let as_int = |b: Expr| if_(b, int(1), int(0), Ty::I64);
    let id = pb.func("id", &[Ty::Bool], Ty::Bool, |_, p| p[0].clone());
    let branch = pb.func("branch", &[Ty::Bool], Ty::I64, |_, p| as_int(p[0].clone()));
    // Bool parameters between and after integers, which must arrive unchanged; the Bools
    // go on to other functions of the program and to a host import.
    let log = pb.import("env", "log", &[Ty::I64, Ty::Bool], Ty::Unit);
    let mixed = pb.func("mixed", &[Ty::I64, Ty::Bool, Ty::I64, Ty::Bool], Ty::I64, |fb, p| {
        let stmts = vec![
            call_import(log, vec![p[0].clone(), p[1].clone()]),
            call_import(log, vec![p[2].clone(), call(id, vec![p[3].clone()])]),
            print(call(branch, vec![p[1].clone()])),
        ];
        block(fb, stmts, add(p[0].clone(), p[2].clone()))
    });
    // A self tail call: only the host's arguments pass through the entry function.
    let toggle = pb.declare("toggle", &[Ty::Bool, Ty::I64], Ty::Bool);
    pb.define(toggle, |_, p| {
        let flipped = if_(p[0].clone(), boolean(false), boolean(true), Ty::Bool);
        if_(le(p[1].clone(), int(0)), p[0].clone(), call(toggle, vec![flipped, sub(p[1].clone(), int(1))]), Ty::Bool)
    });
    let m = pb.func("main", &[], Ty::I64, |_, _| as_int(call(id, vec![boolean(true)])));
    pb.export("id", id);
    pb.export("same", id);
    pb.export("branch", branch);
    pb.export("mixed", mixed);
    pb.export("toggle", toggle);
    let p = pb.finish(m);

    let values = [0, 1, 2, -1, 256, 1 << 32, i64::MIN, i64::MAX];
    let (mut calls, mut exits, mut output): (Vec<Call>, Vec<Exit>, Vec<u8>) = (vec![], vec![], vec![]);
    for v in values {
        let t = i64::from(v != 0);
        for (name, args, want) in [
            ("id", vec![v], t),
            ("same", vec![v], t),
            ("branch", vec![v], t),
            ("mixed", vec![v, v, 7, v], v.wrapping_add(7)),
            ("toggle", vec![v, 0], t),
            ("toggle", vec![v, 3], 1 - t),
        ] {
            calls.push((name, args));
            exits.push(Exit::Return(want));
        }
        output.extend_from_slice(format!("log {v} {t}\nlog 7 {t}\n{t}\n").as_bytes());
    }
    calls.push(("main", vec![]));
    exits.push(Exit::Return(1));
    agree("bool exports", &p, &calls, &Session { output, exits });
}

/// What all calls in the program have in common, a constant argument here and that nothing
/// uses the result, does not hold for the host's.
#[test]
fn exports_serve_the_host_whatever_the_program_passes() {
    let mut pb = ProgramBuilder::new();
    let f = pb.declare("sum", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(f, |fb, p| {
        let (n, k) = (p[0].clone(), p[1].clone());
        let rest = call(f, vec![sub(n.clone(), int(1)), k.clone()]);
        let step = fb.let_(Ty::I64, rest, |fb, r| fb.seq(print(n.clone()), add(mul(r, int(3)), k.clone())));
        if_(lt(n, int(1)), k, step, Ty::I64)
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let unused: Vec<Expr> = (0..3).map(|n| fb.let_(Ty::I64, call(f, vec![int(n), int(10)]), |_, _| Expr::Unit)).collect();
        block(fb, unused, int(0))
    });
    pb.export("sum", f);
    let p = pb.finish(main);
    let calls = [("sum", vec![2, 11]), ("main", vec![]), ("sum", vec![1, -5]), ("sum", vec![0, 10])];
    let output = lines(&[1, 2, 1, 1, 2, 1]);
    let exits = [11 * 13, 0, -20, 10].map(Exit::Return).to_vec();
    agree("an export the program calls", &p, &calls, &Session { output, exits });
}

#[test]
fn a_host_function_reads_bytes_from_the_exported_memory() {
    let mut pb = ProgramBuilder::new();
    let sum_bytes = pb.import("env", "sum_bytes", &[Ty::I64, Ty::I64], Ty::I64);
    let write = pb.func("write", &[Ty::I64, Ty::I64], Ty::Unit, |_, p| store8(p[0].clone(), p[1].clone()));
    let checksum = pb.func("checksum", &[Ty::I64, Ty::I64], Ty::I64, |_, p| call_import(sum_bytes, p.to_vec()));
    let m = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut stmts: Vec<Expr> = b"hello".iter().enumerate().map(|(i, b)| store8(int(100 + i as i64), int(i64::from(*b)))).collect();
        stmts.push(print_bytes(int(100), int(5)));
        // The last byte of the memory, and a grown region.
        stmts.push(store8(sub(mem_size(), int(1)), int(200)));
        block(fb, stmts, call_import(sum_bytes, vec![int(100), int(5)]))
    });
    pb.export("write", write);
    pb.export("checksum", checksum);
    let p = pb.finish(m);
    let hello: i64 = b"hello".iter().map(|b| i64::from(*b)).sum();
    let last = INITIAL_MEMORY - 1;
    let calls: Vec<Call> = vec![
        ("main", vec![]),
        ("checksum", vec![last - 1, 2]),
        ("write", vec![last - 1, 7]),
        ("checksum", vec![last - 1, 2]),
        ("checksum", vec![0, INITIAL_MEMORY]),
    ];
    let want = Session {
        output: b"hello".to_vec(),
        exits: vec![Exit::Return(hello), Exit::Return(200), Exit::Return(0), Exit::Return(207), Exit::Return(hello + 207)],
    };
    agree("memory reader", &p, &calls, &want);
}

#[test]
fn native_targets_reject_imports_with_the_unsupported_kind() {
    in_both_modes(|| {
        let p = importer();
        vow_backend::validate(&p).unwrap();
        vow_backend::validate_for(&p, vow_backend::Target::Wasm).unwrap();
        for target in Target::NATIVE {
            let err = vow_backend::validate_for(&p, target).unwrap_err();
            assert_eq!(err.kind, ErrorKind::Unsupported, "{}", err);
            assert!(err.message.contains("env.add3"), "{}", err);
            assert_eq!(vow_backend::emit_native(&p, &Options::default(), target).unwrap_err(), err);
        }
        // Declaring an import is enough, even if nothing calls it.
        let mut p = main_only(|_| int(0));
        p.imports.push(Import { module: "env".into(), name: "unused".into(), params: vec![], ret: Ty::Unit, c: None });
        assert_eq!(emit_executable(&p).unwrap_err().kind, ErrorKind::Unsupported);
        emit_wasm(&p).unwrap();

        // Exports have no effect there.
        let p = counter();
        let (output, status) = run_elf(&emit_executable(&p).unwrap()).unwrap();
        assert_eq!((output, status), (vec![], 0));
    });
}

#[test]
fn the_plain_interpreter_entry_point_refuses_imports() {
    let err = vow_backend::interpret(&importer(), FUEL).unwrap_err();
    assert_eq!(err.kind, ErrorKind::Runtime);
    assert!(err.message.contains("env.add3") && err.message.contains("set_host"), "{}", err);

    // A host function's failure ends the run with an error naming it.
    let mut pb = ProgramBuilder::new();
    let missing = pb.import("env", "missing", &[], Ty::I64);
    let m = pb.func("main", &[], Ty::I64, |_, _| call_import(missing, vec![]));
    let p = pb.finish(m);
    let err = interp_session(&p, &[("main", vec![])], None).unwrap_err();
    assert!(err.message.contains("env.missing failed"), "{}", err);
}

/// Twelve programs of a test that was stopped took five processors for ten hours: nobody was left to end them.
#[cfg(unix)]
#[test]
fn a_program_without_its_test_ends() {
    let mut endless = std::process::Command::new("sh");
    endless.args(["-c", "while :; do :; done"]);
    ends_alone(&mut endless, std::time::Duration::from_secs(1));
    let ended = common::ended(endless.status().expect("start sh"));
    assert_eq!(ended, (None, Some(14)), "by `SIGALRM`");
}
