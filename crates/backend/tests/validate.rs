//! `validate` rejects every documented invariant violation, and every entry point then
//! returns that error instead of panicking or emitting code.

mod common;
use common::*;

fn l(i: u32) -> Expr {
    Expr::Local(LocalId(i))
}

fn func(params: u32, locals: Vec<Ty>, ret: Ty, body: Expr) -> Func {
    Func { name: "f".into(), params, locals, ret, body }
}

/// One type `Pair = P(I64, Bool) | Q`, and `main() = 0`.
fn base() -> Program {
    Program {
        types: vec![TypeDef {
            name: "Pair".into(),
            ctors: vec![
                CtorDef { name: "P".into(), fields: vec![Ty::I64, Ty::Bool] },
                CtorDef { name: "Q".into(), fields: vec![] },
            ],
        }],
        funcs: vec![func(0, vec![], Ty::I64, int(0))],
        main: FuncId(0),
        imports: vec![],
        exports: vec![],
        data: vec![],
    }
}

/// `base()` with main's locals and body replaced.
fn main_with(locals: Vec<Ty>, body: Expr) -> Program {
    let mut p = base();
    p.funcs[0].locals = locals;
    p.funcs[0].body = body;
    p
}

/// `base()` plus function 1 `f(params..) -> ret` with `locals` and `body`.
fn with_func(params: u32, locals: Vec<Ty>, ret: Ty, body: Expr) -> Program {
    let mut p = base();
    p.funcs.push(func(params, locals, ret, body));
    p
}

fn reject(p: Program, needle: &str) {
    let err = vow_backend::validate(&p).expect_err(needle).message;
    assert!(err.contains(needle), "expected an error mentioning {:?}, got {:?}", needle, err);
    assert_eq!(emit_wasm(&p).unwrap_err().message, err);
    assert_eq!(emit_elf_x86_64(&p).unwrap_err().message, err);
    assert_eq!(vow_backend::interpret(&p, 1000).unwrap_err().message, err);
}

fn accept(p: &Program) {
    vow_backend::validate(p).unwrap_or_else(|e| panic!("rejected a valid program: {}", e));
}

fn pair(i: i64, b: bool) -> Expr {
    ctor(TypeId(0), 0, vec![int(i), boolean(b)])
}

fn match_pair(scrut: Expr, binders: Vec<LocalId>, result: Ty, p_arm: Expr, q_arm: Expr) -> Expr {
    Expr::Match {
        scrut: Box::new(scrut),
        ty: TypeId(0),
        arms: vec![MatchArm { binders, body: p_arm }, MatchArm { binders: vec![], body: q_arm }],
        result,
    }
}

fn let_(local: u32, val: Expr, body: Expr) -> Expr {
    Expr::Let { local: LocalId(local), val: Box::new(val), body: Box::new(body) }
}

#[test]
fn the_base_programs_are_valid() {
    accept(&base());
    accept(&main_with(
        vec![Ty::I64, Ty::Bool],
        match_pair(pair(1, true), vec![LocalId(0), LocalId(1)], Ty::I64, l(0), int(2)),
    ));
}

#[test]
fn types() {
    let mut p = base();
    p.types.push(TypeDef { name: "Never".into(), ctors: vec![] });
    reject(p, "has no constructors");

    let mut p = base();
    p.types[0].ctors[1].fields.push(Ty::Data(TypeId(0)));
    reject(p, "acyclic");

    let mut p = base();
    p.types.insert(0, TypeDef { name: "Fwd".into(), ctors: vec![CtorDef { name: "F".into(), fields: vec![Ty::Data(TypeId(1))] }] });
    reject(p, "acyclic");

    let mut p = base();
    p.types[0].ctors[0].fields.push(Ty::Data(TypeId(77)));
    reject(p, "acyclic");
}

#[test]
fn main_signature() {
    let mut p = base();
    p.main = FuncId(5);
    reject(p, "does not exist");

    let mut p = base();
    p.funcs[0] = func(1, vec![Ty::I64], Ty::I64, int(0));
    reject(p, "must take no parameters and return I64");

    let mut p = base();
    p.funcs[0] = func(0, vec![], Ty::Bool, boolean(true));
    reject(p, "must take no parameters and return I64");
}

#[test]
fn function_signatures() {
    reject(with_func(2, vec![Ty::I64], Ty::I64, int(0)), "2 parameters but only 1 locals");
    reject(with_func(0, vec![Ty::Data(TypeId(9))], Ty::I64, int(0)), "type 9 does not exist");
    reject(with_func(0, vec![], Ty::Data(TypeId(9)), int(0)), "type 9 does not exist");
    reject(with_func(0, vec![], Ty::Bool, int(0)), "the body has type I64, expected Bool");
}

#[test]
fn locals() {
    reject(main_with(vec![], l(0)), "local 0 does not exist");
    // Used before its binder.
    reject(main_with(vec![Ty::I64], let_(0, l(0), l(0))), "outside its binder's scope");
    // Used after its binder's scope ended.
    reject(
        main_with(vec![Ty::I64, Ty::I64], add(let_(0, int(1), l(0)), l(0))),
        "outside its binder's scope",
    );
    // A match binder used in another arm.
    reject(
        main_with(vec![Ty::I64, Ty::Bool], match_pair(pair(1, true), vec![LocalId(0), LocalId(1)], Ty::I64, int(1), l(0))),
        "outside its binder's scope",
    );
    reject(with_func(1, vec![Ty::I64], Ty::I64, let_(0, int(1), int(2))), "assigns parameter 0");
    reject(main_with(vec![Ty::I64], let_(0, int(1), let_(0, int(2), l(0)))), "assigned more than once");
    reject(
        main_with(vec![Ty::I64], add(let_(0, int(1), l(0)), let_(0, int(2), l(0)))),
        "assigned more than once",
    );
    reject(
        main_with(
            vec![Ty::I64, Ty::Bool],
            let_(0, int(1), match_pair(pair(1, true), vec![LocalId(0), LocalId(1)], Ty::I64, int(1), int(2))),
        ),
        "assigned more than once",
    );
    reject(main_with(vec![Ty::I64], int(0)), "local 0 is never assigned");
    reject(main_with(vec![Ty::Bool], let_(0, int(1), int(0))), "the value of let 0 has type I64, expected Bool");
    reject(main_with(vec![Ty::I64], let_(3, int(1), int(0))), "binder local 3 does not exist");
}

#[test]
fn calls() {
    reject(main_with(vec![], call(FuncId(9), vec![])), "function 9, which does not exist");
    let callee = |body: Expr| {
        let mut p = with_func(2, vec![Ty::I64, Ty::Bool], Ty::I64, int(0));
        p.funcs[0].body = body;
        p
    };
    reject(callee(call(FuncId(1), vec![int(1)])), "takes 2 arguments, given 1");
    reject(callee(call(FuncId(1), vec![int(1), int(2)])), "argument 1 of call to f has type I64, expected Bool");
    accept(&callee(call(FuncId(1), vec![int(1), boolean(true)])));
}

#[test]
fn prims() {
    reject(main_with(vec![], add(int(1), boolean(true))), "argument 1 of Add has type Bool");
    reject(main_with(vec![], prim(PrimOp::Mul, vec![int(1)])), "Mul takes 2 arguments, given 1");
    reject(main_with(vec![], prim(PrimOp::Div, vec![int(1), int(2), int(3)])), "Div takes 2 arguments, given 3");
    reject(main_with(vec![], prim(PrimOp::PrintI64, vec![int(1), int(2)])), "PrintI64 takes 1 arguments, given 2");
    reject(main_with(vec![], lt(int(1), int(2))), "the body has type Bool, expected I64");
    reject(main_with(vec![], print(int(1))), "the body has type Unit, expected I64");
    reject(main_with(vec![], rem(Expr::Unit, int(2))), "argument 0 of Rem has type Unit");
}

#[test]
fn constructors() {
    let in_let = |e: Expr| main_with(vec![Ty::Data(TypeId(0))], let_(0, e, int(0)));
    accept(&in_let(pair(1, true)));
    reject(in_let(ctor(TypeId(4), 0, vec![])), "type 4 does not exist");
    reject(in_let(ctor(TypeId(0), 2, vec![])), "has no constructor 2");
    reject(in_let(ctor(TypeId(0), 0, vec![int(1)])), "takes 2 arguments, given 1");
    reject(in_let(ctor(TypeId(0), 0, vec![int(1), int(2)])), "argument 1 of constructor 0 of type 0 has type I64, expected Bool");
    reject(in_let(ctor(TypeId(0), 1, vec![int(1)])), "takes 0 arguments, given 1");
}

#[test]
fn ifs() {
    reject(main_with(vec![], if_(int(1), int(1), int(2), Ty::I64)), "an if condition has type I64, expected Bool");
    reject(main_with(vec![], if_(boolean(true), boolean(true), int(2), Ty::I64)), "a then branch has type Bool");
    reject(main_with(vec![], if_(boolean(true), int(1), Expr::Unit, Ty::I64)), "an else branch has type Unit");
    reject(main_with(vec![], if_(boolean(true), int(1), int(2), Ty::Data(TypeId(3)))), "type 3 does not exist");
}

#[test]
fn matches() {
    let locals = vec![Ty::I64, Ty::Bool];
    let binders = vec![LocalId(0), LocalId(1)];
    reject(
        main_with(locals.clone(), match_pair(int(3), binders.clone(), Ty::I64, int(1), int(2))),
        "a match scrutinee has type I64",
    );
    reject(
        main_with(locals.clone(), match_pair(pair(1, true), vec![LocalId(0)], Ty::I64, int(1), int(2))),
        "match arm 0 has 1 binders for 2 fields",
    );
    reject(
        main_with(vec![Ty::Bool, Ty::Bool], match_pair(pair(1, true), binders.clone(), Ty::I64, int(1), int(2))),
        "binder 0 of arm 0 has type Bool, expected I64",
    );
    reject(
        main_with(locals.clone(), match_pair(pair(1, true), binders.clone(), Ty::I64, l(1), int(2))),
        "match arm 0 has type Bool, expected I64",
    );
    let mut too_few = match_pair(pair(1, true), binders.clone(), Ty::I64, int(1), int(2));
    if let Expr::Match { arms, .. } = &mut too_few {
        arms.pop();
    }
    reject(main_with(locals.clone(), too_few), "has 1 arms for 2 constructors");
    let mut wrong_ty = match_pair(pair(1, true), binders.clone(), Ty::I64, int(1), int(2));
    if let Expr::Match { ty, .. } = &mut wrong_ty {
        *ty = TypeId(8);
    }
    reject(main_with(locals.clone(), wrong_ty), "type 8 does not exist");
    reject(
        main_with(locals, match_pair(pair(1, true), binders, Ty::Data(TypeId(2)), int(1), int(2))),
        "type 2 does not exist",
    );
}

#[test]
fn implementation_limits() {
    in_both_modes(|| {
        // Nesting: 1001 nested additions are rejected; 5000 chained lets are fine.
        let mut deep = int(0);
        for _ in 0..1001 {
            deep = add(deep, int(1));
        }
        reject(main_with(vec![], deep), "nest more than 1000 deep");
        let mut chain = l(4999);
        for i in (0..5000).rev() {
            chain = let_(i, if i == 0 { int(0) } else { add(l(i - 1), int(1)) }, chain);
        }
        let p = main_with(vec![Ty::I64; 5000], chain);
        accept(&p);
        assert_eq!(vow_backend::interpret(&p, 10).unwrap(), Run { output: vec![], exit: Exit::Return(4999) });
        assert!(emit_wasm(&p).is_ok() && emit_elf_x86_64(&p).is_ok());

        // A type that doubles in size each level flattens to more than 1000 slots.
        let mut p = base();
        p.types.clear();
        p.types.push(TypeDef { name: "T0".into(), ctors: vec![CtorDef { name: "C".into(), fields: vec![Ty::I64; 4] }] });
        for t in 1..10 {
            let prev = Ty::Data(TypeId(t - 1));
            p.types.push(TypeDef { name: format!("T{}", t), ctors: vec![CtorDef { name: "C".into(), fields: vec![prev, prev] }] });
        }
        reject(p, "more than 1000 slots");

        // Parameters beyond 1000 slots.
        reject(with_func(1001, vec![Ty::I64; 1001], Ty::I64, int(0)), "parameters flatten to more than 1000 slots");
    });
}

#[test]
fn interpreter_errors_instead_of_hanging_or_crashing() {
    // An infinite self tail loop runs out of fuel.
    let mut pb = ProgramBuilder::new();
    let spin = pb.declare("spin", &[Ty::I64], Ty::I64);
    pb.define(spin, |_, p| call(spin, vec![add(p[0].clone(), int(1))]));
    let m = pb.func("main", &[], Ty::I64, |_, _| call(spin, vec![int(0)]));
    let p = pb.finish(m);
    assert_eq!(vow_backend::interpret(&p, 1_000_000).unwrap_err().message, "out of fuel");

    // Unbounded non-tail recursion reports an error rather than overflowing the stack.
    let mut pb = ProgramBuilder::new();
    let down = pb.declare("down", &[Ty::I64], Ty::I64);
    pb.define(down, |_, p| add(call(down, vec![add(p[0].clone(), int(1))]), int(1)));
    let m = pb.func("main", &[], Ty::I64, |_, _| call(down, vec![int(0)]));
    let p = pb.finish(m);
    assert!(vow_backend::interpret(&p, u64::MAX).unwrap_err().message.contains("too deep"));

    // Division by zero breaks the IR contract; the interpreter reports it.
    let p = main_only(|_| div(int(1), int(0)));
    assert!(vow_backend::interpret(&p, 10).unwrap_err().message.contains("division by zero"));
}

/// `base()` plus `imports`, and main's body replaced.
fn with_imports(imports: Vec<Import>, body: Expr) -> Program {
    let mut p = main_with(vec![], body);
    p.imports = imports;
    p
}

fn import(params: Vec<Ty>, ret: Ty) -> Import {
    Import { module: "env".into(), name: "f".into(), params, ret }
}

#[test]
fn memory_primitives_are_typed() {
    let unit_then_zero = |e: Expr| let_(0, e, int(0));
    let m = |e: Expr| main_with(vec![Ty::Unit], unit_then_zero(e));
    reject(main_with(vec![], prim(PrimOp::Load64, vec![boolean(true)])), "argument 0 of Load64 has type Bool");
    reject(main_with(vec![], prim(PrimOp::Load8, vec![int(0), int(1)])), "Load8 takes 1 arguments, given 2");
    reject(m(prim(PrimOp::Store64, vec![int(0), boolean(false)])), "argument 1 of Store64 has type Bool");
    reject(m(prim(PrimOp::Store8, vec![int(0)])), "Store8 takes 2 arguments, given 1");
    reject(m(prim(PrimOp::Fill64, vec![int(0), int(1)])), "Fill64 takes 3 arguments, given 2");
    reject(m(prim(PrimOp::Fill64, vec![int(0), int(1), boolean(true)])), "argument 2 of Fill64 has type Bool");
    reject(main_with(vec![], prim(PrimOp::Fill64, vec![int(0), int(1), int(2)])), "the body has type Unit");
    accept(&m(prim(PrimOp::Fill64, vec![int(0), int(1), int(2)])));
    reject(main_with(vec![], prim(PrimOp::MemSize, vec![int(0)])), "MemSize takes 0 arguments, given 1");
    reject(main_with(vec![], prim(PrimOp::MemGrow, vec![])), "MemGrow takes 1 arguments, given 0");
    reject(m(prim(PrimOp::PrintBytes, vec![int(0), Expr::Unit])), "argument 1 of PrintBytes has type Unit");
    reject(m(prim(PrimOp::Abort, vec![boolean(true)])), "argument 0 of Abort has type Bool");
    // Results: stores, PrintBytes and Abort are Unit; loads, MemSize and MemGrow are I64.
    reject(main_with(vec![], prim(PrimOp::Store64, vec![int(0), int(0)])), "the body has type Unit");
    reject(main_with(vec![], prim(PrimOp::Abort, vec![int(1)])), "the body has type Unit");
    reject(m(prim(PrimOp::MemGrow, vec![int(1)])), "the value of let 0 has type I64, expected Unit");
    accept(&main_with(vec![Ty::Unit], let_(0, prim(PrimOp::Abort, vec![int(3)]), prim(PrimOp::MemSize, vec![]))));
}

#[test]
fn floats_and_integers_do_not_mix() {
    let one = || float(1.0);
    let as_unit = |e: Expr| main_with(vec![Ty::F64], let_(0, e, int(0)));
    reject(main_with(vec![], one()), "the body has type F64, expected I64");
    reject(main_with(vec![], add(int(1), one())), "argument 1 of Add has type F64, expected I64");
    reject(as_unit(prim(PrimOp::FAdd, vec![one(), int(1)])), "argument 1 of FAdd has type I64, expected F64");
    reject(as_unit(prim(PrimOp::FSqrt, vec![one(), one()])), "FSqrt takes 1 arguments, given 2");
    reject(as_unit(prim(PrimOp::FLt, vec![one(), one()])), "the value of let 0 has type Bool, expected F64");
    reject(as_unit(prim(PrimOp::FToBits, vec![one()])), "the value of let 0 has type I64, expected F64");
    reject(as_unit(prim(PrimOp::FFromBits, vec![one()])), "argument 0 of FFromBits has type F64, expected I64");
    reject(as_unit(prim(PrimOp::FLoad, vec![one()])), "argument 0 of FLoad has type F64, expected I64");
    reject(as_unit(prim(PrimOp::FStore, vec![int(0), int(0)])), "argument 1 of FStore has type I64, expected F64");
    reject(as_unit(prim(PrimOp::Load64, vec![int(0)])), "the value of let 0 has type I64, expected F64");
    accept(&as_unit(prim(PrimOp::FLoad, vec![int(8)])));
    // A constant NaN has the bits a program sees.
    for bits in [0x7ff8_0000_0000_0001, 0xfff8_0000_0000_0000, 0x7ff0_0000_0000_0001] {
        reject(as_unit(Expr::F64(bits)), "NaN");
    }
    accept(&as_unit(Expr::F64(0x7ff8_0000_0000_0000)));
}

#[test]
fn call_import_is_checked_against_the_import() {
    let imports = vec![import(vec![Ty::I64, Ty::Bool], Ty::I64)];
    let call = |args: Vec<Expr>| Expr::CallImport { import: ImportId(0), args };
    accept(&with_imports(imports.clone(), call(vec![int(1), boolean(true)])));
    reject(with_imports(vec![], call(vec![])), "call to import 0, which does not exist");
    reject(with_imports(imports.clone(), call(vec![int(1)])), "call to import env.f takes 2 arguments, given 1");
    reject(with_imports(imports.clone(), call(vec![int(1), int(2)])), "argument 1 of call to import env.f has type I64, expected Bool");
    let unit = vec![import(vec![], Ty::Unit)];
    reject(with_imports(unit, Expr::CallImport { import: ImportId(0), args: vec![] }), "the body has type Unit");
}

#[test]
fn import_signatures_cross_the_host_interface() {
    reject(with_imports(vec![import(vec![Ty::Unit], Ty::I64)], int(0)), "import 0 (env.f): parameter 0 has type Unit");
    reject(with_imports(vec![import(vec![Ty::I64, Ty::Data(TypeId(0))], Ty::I64)], int(0)), "parameter 1 has type Data");
    reject(with_imports(vec![import(vec![], Ty::Data(TypeId(0)))], int(0)), "import results must be I64, F64, Bool or Unit");
    for ret in [Ty::I64, Ty::Bool, Ty::Unit, Ty::F64] {
        accept(&with_imports(vec![import(vec![Ty::I64, Ty::Bool, Ty::F64], ret)], int(0)));
    }
    let p = with_imports(vec![import(vec![Ty::I64; 1001], Ty::Unit)], int(0));
    assert_eq!(vow_backend::validate(&p).unwrap_err().kind, ErrorKind::Limit);
    reject(p, "takes more than 1000 parameters");
    let many = vec![import(vec![], Ty::Unit); vow_backend::limits::MAX_IMPORTS + 1];
    let p = with_imports(many, int(0));
    assert_eq!(vow_backend::validate(&p).unwrap_err().kind, ErrorKind::Limit);
    reject(p, "more than 10000 imports");
    accept(&with_imports(vec![import(vec![], Ty::Unit); vow_backend::limits::MAX_IMPORTS], int(0)));
}

/// `base()` plus function 1 `f(params) -> ret` and `exports`.
fn with_exports(params: Vec<Ty>, ret: Ty, body: Expr, exports: &[(&str, u32)]) -> Program {
    let mut p = with_func(params.len() as u32, params, ret, body);
    p.exports = exports.iter().map(|(n, f)| Export { name: (*n).into(), func: FuncId(*f) }).collect();
    p
}

#[test]
fn export_names_and_signatures() {
    accept(&with_exports(vec![Ty::I64, Ty::Bool], Ty::Bool, l(1), &[("f", 1), ("g", 1), ("start", 0)]));
    accept(&with_exports(vec![], Ty::Unit, Expr::Unit, &[("f", 1)]));
    reject(with_exports(vec![], Ty::I64, int(0), &[("main", 1)]), "export 0 (main): the name \"main\" is reserved");
    reject(with_exports(vec![], Ty::I64, int(0), &[("memory", 1)]), "the name \"memory\" is reserved");
    reject(with_exports(vec![], Ty::I64, int(0), &[("f", 1), ("g", 0), ("f", 0)]), "export 2 (f): the name is exported more than once");
    reject(with_exports(vec![], Ty::I64, int(0), &[("f", 7)]), "export 0 (f): function 7 does not exist");
    reject(with_exports(vec![Ty::Unit], Ty::I64, int(0), &[("f", 1)]), "parameter 0 of f has type Unit");
    reject(
        with_exports(vec![Ty::I64, Ty::Data(TypeId(0))], Ty::I64, int(0), &[("f", 1)]),
        "export parameters must be I64, F64 or Bool",
    );
    reject(
        with_exports(vec![], Ty::Data(TypeId(0)), ctor(TypeId(0), 1, vec![]), &[("f", 1)]),
        "export results must be I64, F64, Bool or Unit",
    );
    let many: Vec<(String, u32)> = (0..=vow_backend::limits::MAX_EXPORTS).map(|i| (format!("e{}", i), 1)).collect();
    let refs: Vec<(&str, u32)> = many.iter().map(|(n, f)| (n.as_str(), *f)).collect();
    let p = with_exports(vec![], Ty::I64, int(0), &refs);
    assert_eq!(vow_backend::validate(&p).unwrap_err().kind, ErrorKind::Limit);
    reject(p, "more than 10000 exports");
}

#[test]
fn imports_are_rejected_only_for_linux() {
    in_both_modes(|| {
        let p = with_imports(vec![import(vec![], Ty::I64)], Expr::CallImport { import: ImportId(0), args: vec![] });
        accept(&p);
        vow_backend::validate_for(&p, vow_backend::Target::Wasm).unwrap();
        let err = vow_backend::validate_for(&p, vow_backend::Target::X86_64Linux).unwrap_err();
        assert_eq!(err.kind, ErrorKind::Unsupported);
        assert_eq!(emit_elf_x86_64(&p).unwrap_err(), err);
        // An invalid program is reported as invalid on every target, not as unsupported.
        let bad = with_imports(vec![import(vec![Ty::Unit], Ty::I64)], int(0));
        assert_eq!(vow_backend::validate_for(&bad, vow_backend::Target::X86_64Linux).unwrap_err().kind, ErrorKind::Invalid);
    });
}
