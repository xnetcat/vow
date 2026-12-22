//! Lowering unit tests: the shapes of erasure and instantiation, checked on the IR and
//! by running it in the reference interpreter.

use vow_core::Diag;
use vow_ir::{Expr, Func, Program, Ty};
use vow_kernel::Env;
use vow_syntax::{parse_file, Globals, ParseOptions};

fn check(src: &str) -> Env {
    let mut globals = Globals::with_builtins();
    let decls = parse_file(&mut globals, 0, src, &ParseOptions::default()).unwrap_or_else(|d| panic!("parse: {d:?}"));
    let mut env = Env::new();
    for d in &decls {
        if let Err(diags) = env.check_decl(d) {
            panic!("check: {diags:?}");
        }
    }
    env
}

fn lower(src: &str) -> Program {
    let env = check(src);
    vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower: {d:?}"))
}

fn lower_err(src: &str) -> Vec<Diag> {
    let env = check(src);
    match vow_lower::lower(&env) {
        Ok(p) => panic!("expected an error, got {p:?}"),
        Err(d) => d,
    }
}

fn run(p: &Program) -> (Vec<i64>, i64) {
    run_fuel(p, 1_000_000)
}

fn run_fuel(p: &Program, fuel: u64) -> (Vec<i64>, i64) {
    let r = vow_backend::interpret(p, fuel).expect("interpret");
    let out = String::from_utf8(r.output).expect("utf-8 output");
    let lines = out.lines().map(|l| l.parse().expect("an integer line")).collect();
    let vow_backend::Exit::Return(code) = r.exit else { panic!("aborted: {:?}", r.exit) };
    (lines, code)
}

fn func<'p>(p: &'p Program, name: &str) -> &'p Func {
    p.funcs.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no function {name}"))
}

fn ty_named<'p>(p: &'p Program, name: &str) -> (usize, &'p vow_ir::TypeDef) {
    p.types.iter().enumerate().find(|(_, t)| t.name == name).unwrap_or_else(|| panic!("no type {name}"))
}

#[test]
fn ghost_fields_in_the_middle_of_a_constructor_are_dropped() {
    let p = lower(
        "type T { mk(a: i64, ghost g: Eq(i64, a, a), b: Bool, e: Eq(Bool, b, b), c: i64) }
         fn third(t: T) -> i64 { match t { mk(a, g, b, e, c) => if b { c } else { a } } }
         proc main() -> i64 { third(T.mk(1, refl(i64, 1), true, refl(Bool, true), 7)) }",
    );
    let (_, t) = ty_named(&p, "T");
    assert_eq!(t.ctors[0].fields, vec![Ty::I64, Ty::Bool, Ty::I64]);
    let third = func(&p, "third");
    let Expr::Match { arms, .. } = &third.body else { panic!("{:?}", third.body) };
    assert_eq!(arms[0].binders.len(), 3);
    assert_eq!(run(&p), (vec![], 7));
}

#[test]
fn data_with_only_ghost_fields_has_an_empty_constructor() {
    let p = lower(
        "type Proof { mk(ghost x: i64, ghost h: Eq(i64, x, x)) }
         proc use_it(p: Proof) -> i64 { match p { mk(x, h) => 5 } }
         proc main() -> i64 { use_it(Proof.mk(3, refl(i64, 3))) }",
    );
    let (_, t) = ty_named(&p, "Proof");
    assert!(t.ctors[0].fields.is_empty());
    assert_eq!(func(&p, "use_it").params, 1);
    assert_eq!(run(&p), (vec![], 5));
}

#[test]
fn nested_instances_are_separate_types_ordered_inner_first() {
    let p = lower(
        "type Option(A: Type) { none, some(value: A) }
         type Pair(A: Type, B: Type) { mk(a: A, b: B) }
         fn get(ghost A: Type, o: Option(A), d: A) -> A { match o { none => d, some(v) => v } }
         proc main() -> i64 {
           let x = Option.some(Option(i64), Option.some(i64, 4));
           let y = Pair.mk(Bool, i64, true, 1);
           let z = Pair.mk(i64, Bool, 2, false);
           get(i64, get(Option(i64), x, Option.none(i64)), 0)
         }",
    );
    let (inner, _) = ty_named(&p, "Option(i64)");
    let (outer, o) = ty_named(&p, "Option(Option(i64))");
    assert!(inner < outer, "a type's fields mention only smaller type ids");
    assert_eq!(o.ctors[1].fields, vec![Ty::Data(vow_ir::TypeId(inner as u32))]);
    let (_, bi) = ty_named(&p, "Pair(Bool, i64)");
    let (_, ib) = ty_named(&p, "Pair(i64, Bool)");
    assert_eq!(bi.ctors[0].fields, vec![Ty::Bool, Ty::I64]);
    assert_eq!(ib.ctors[0].fields, vec![Ty::I64, Ty::Bool]);
    // One copy of `get` per type argument.
    func(&p, "get(i64)");
    func(&p, "get(Option(i64))");
    assert_eq!(run(&p), (vec![], 4));
}

#[test]
fn value_arguments_do_not_affect_layout() {
    let p = lower(
        "type Below(n: i64) { mk(v: i64, ghost ok: Eq(Bool, v < n, true)) }
         fn val(n: i64, b: Below(n)) -> i64 { match b { mk(v, ok) => v } }
         proc main() -> i64 { val(10, Below.mk(10, 3, refl(Bool, true))) + val(20, Below.mk(20, 4, refl(Bool, true))) }",
    );
    assert_eq!(p.types.len(), 1);
    assert_eq!(run(&p), (vec![], 7));
}

#[test]
fn unit_results_and_unit_matches() {
    let p = lower(
        "proc say(x: i64) -> Unit { io.print_i64(x) }
         fn nothing() -> Unit { Unit.unit }
         proc main() -> i64 {
           say(1);
           let u = nothing();
           match u { unit => 2 }
         }",
    );
    assert_eq!(func(&p, "say").ret, Ty::Unit);
    assert_eq!(func(&p, "nothing").ret, Ty::Unit);
    assert_eq!(run(&p), (vec![1], 2));
}

#[test]
fn proofs_computed_at_run_time_are_discarded() {
    let p = lower(
        "fn lemma(x: i64) -> Eq(i64, x, x) { refl(i64, x) }
         proc main() -> i64 {
           let p = lemma(3);
           ghost let q = lemma(4);
           5
         }",
    );
    assert!(p.funcs.iter().all(|f| f.name != "lemma"), "a pure proof is never called");
    assert_eq!(func(&p, "main").body, Expr::Int(5));
}

#[test]
fn proc_returning_a_proof_keeps_its_effects() {
    let p = lower(
        "proc noisy(x: i64) -> Eq(i64, x, x) { io.print_i64(x); refl(i64, x) }
         proc main() -> i64 {
           let unused = noisy(1);
           let h = noisy(2);
           3
         }",
    );
    assert_eq!(func(&p, "noisy").ret, Ty::Unit);
    assert_eq!(run(&p), (vec![1, 2], 3));
}

#[test]
fn unused_proc_lets_are_kept_and_order_is_left_to_right() {
    let p = lower(
        "proc p(x: i64) -> i64 { io.print_i64(x); x }
         fn f(a: i64, b: i64) -> i64 { a - b }
         proc main() -> i64 {
           let unused = p(1);
           f(p(2), { p(3); p(4) })
         }",
    );
    assert_eq!(run(&p), (vec![1, 2, 3, 4], -2));
}

#[test]
fn ghost_parameters_and_arguments_are_erased() {
    let p = lower(
        "fn pick(ghost n: i64, x: i64, ghost h: Eq(i64, n, x), y: i64) -> i64 { x + y }
         proc main() -> i64 { pick(4, 4, refl(i64, 4), 1) }",
    );
    let f = func(&p, "pick");
    assert_eq!(f.params, 2);
    assert_eq!(f.locals[..2], [Ty::I64, Ty::I64]);
    assert_eq!(run(&p), (vec![], 5));
}

/// The last expression evaluated by `e`, following lets, ifs and matches.
fn tails(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Let { body, .. } => tails(body, out),
        Expr::If { then, els, .. } => {
            tails(then, out);
            tails(els, out);
        }
        Expr::Match { arms, .. } => arms.iter().for_each(|a| tails(&a.body, out)),
        other => out.push(other.clone()),
    }
}

#[test]
fn self_tail_calls_stay_in_tail_position() {
    let p = lower(
        "type Dir { up, down }
         proc walk(d: Dir, n: i64, acc: i64) -> i64 {
           if n == 0 { acc } else {
             match d with h {
               up => walk(Dir.down, n - 1, acc + 1),
               down => { let x = acc - 1; walk(Dir.up, n - 1, x) },
             }
           }
         }
         proc main() -> i64 { walk(Dir.up, 1000001, 0) }",
    );
    let (walk_id, walk) = p.funcs.iter().enumerate().find(|(_, f)| f.name == "walk").expect("walk");
    let mut t = Vec::new();
    tails(&walk.body, &mut t);
    let self_calls = t
        .iter()
        .filter(|e| matches!(e, Expr::Call { func, .. } if func.0 as usize == walk_id))
        .count();
    assert_eq!(self_calls, 2, "{t:?}");
    assert_eq!(run_fuel(&p, 10_000_000), (vec![], 1));
}

#[test]
fn bool_matches_become_ifs() {
    let p = lower(
        "fn not(b: Bool) -> Bool { match b with h { false => true, true => false } }
         proc main() -> i64 { if not(false) { 1 } else { 0 } }",
    );
    let Expr::If { then, els, .. } = &func(&p, "not").body else { panic!() };
    assert_eq!((&**then, &**els), (&Expr::Bool(false), &Expr::Bool(true)));
    assert_eq!(run(&p), (vec![], 1));
}

#[test]
fn errors_carry_codes_and_spans() {
    let d = lower_err("type N { z, s(n: N) } proc main() -> i64 { let x = N.z; 0 }");
    assert_eq!(d[0].code, "E3005");
    assert!(d[0].span.end > d[0].span.start);
    let d = lower_err("fn main() -> i64 { 0 }");
    assert_eq!(d[0].code, "E3002");
    let d = lower_err("fn f() -> i64 { 0 }");
    assert_eq!(d[0].code, "E3001");
}

#[test]
fn instances_are_keyed_by_structure_not_by_printed_names() {
    // `fn(P2: Type) => P2` (the identity) and `fn(P2: Type) => KP()` (constantly the
    // global P2) print alike but are different type arguments.
    let p = lower(
        "type P2 { mk(a: i64, b: i64) }
         fn KP() -> Type { P2 }
         fn ident(ghost F: Type -> Type, x: F(i64)) -> F(i64) { x }
         fn sum(p: P2) -> i64 { match p { mk(a, b) => a + b } }
         proc main() -> i64 {
           let u = ident(fn(P2: Type) => P2, 5);
           let v = ident(fn(P2: Type) => KP(), P2.mk(30, 4));
           io.print_i64(u);
           sum(v)
         }",
    );
    assert_eq!(p.funcs.iter().filter(|f| f.name.starts_with("ident")).count(), 2);
    assert_eq!(run(&p), (vec![5], 34));
}

#[test]
fn instances_that_erase_different_fields_are_different_types() {
    let p = lower(
        "type T(A: Type, B: Type) { mk(x: A, y: i64, z: B) }
         fn build(ghost A: Type, ghost B: Type, a: A, y: i64, b: B) -> T(A, B) { T.mk(A, B, a, y, b) }
         fn gety(t: T(Eq(i64, 0, 0), i64)) -> i64 { match t { mk(x, y, z) => (y * 100) + z } }
         fn getx(t: T(i64, Eq(i64, 0, 0))) -> i64 { match t { mk(x, y, z) => (x * 100) + y } }
         proc main() -> i64 {
           io.print_i64(getx(build(i64, Eq(i64, 0, 0), 1, 2, refl(i64, 0))));
           gety(build(Eq(i64, 0, 0), i64, refl(i64, 0), 3, 4))
         }",
    );
    // Both instances have runtime fields [i64, i64], but keep different source fields.
    assert_eq!(p.types.len(), 2, "{:?}", p.types);
    assert_eq!(run(&p), (vec![102], 304));
}
