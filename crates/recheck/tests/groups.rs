//! Groups of procs that call each other (docs/LANGUAGE.md 5.9), from source: what both checkers accept,
//! what the kernel refuses, and groups the kernel never made, which the second checker refuses
//! by itself.

mod common;

use std::rc::Rc;

use common::std_sources;
use vow_core::{Decl, FnDecl, FnKind, Mult, Param, RecDecl, Span, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

struct Made {
    decls: Vec<Decl>,
    env: Env,
    rc: Rechecker,
}

/// Std in both checkers, `src` elaborated by the kernel, or its first diagnostic.
fn elaborate(src: &str) -> Result<Made, (&'static str, String)> {
    let first = |d: Vec<vow_core::Diag>| (d[0].code, format!("{d:?}"));
    let (mut g, mut env, mut rc) = (Globals::with_builtins(), Env::new(), Rechecker::new());
    for (i, (s, b)) in std_sources().iter().enumerate() {
        for d in parse_file(&mut g, i as u32, s, &ParseOptions { allow_builtin: *b, visible: None }).expect("std parses") {
            rc.add(&env.check_decl(&d).expect("std")).expect("std");
        }
    }
    let decls = parse_file(&mut g, 9, src, &ParseOptions { allow_builtin: false, visible: None }).map_err(first)?;
    let decls = decls.iter().map(|d| env.check_decl(d)).collect::<Result<Vec<_>, _>>().map_err(first)?;
    Ok(Made { decls, env, rc })
}

fn both(src: &str) -> Made {
    let mut m = elaborate(src).unwrap_or_else(|(_, d)| panic!("the kernel rejects:\n{src}\n{d}"));
    for d in &m.decls {
        m.rc.add(d).unwrap_or_else(|e| panic!("the second checker rejects `{}`: {e:?}\n{src}", d.name()));
    }
    m
}

fn rejects(src: &str, code: &str) {
    match elaborate(src) {
        Ok(_) => panic!("accepted, expected {code}:\n{src}"),
        Err((c, d)) => assert_eq!(c, code, "{src}\n{d}"),
    }
}

/// Both accept `src`, the last declaration of which is a group. Then `corrupt` changes that
/// group, and the second checker rejects it with `code` and knows none of its members.
fn recheck_rejects(src: &str, code: &str, corrupt: impl Fn(&mut RecDecl)) {
    let mut m = elaborate(src).unwrap_or_else(|(_, d)| panic!("{src}\n{d}"));
    let last = m.decls.pop().expect("a declaration");
    for d in &m.decls {
        m.rc.add(d).unwrap();
    }
    m.rc.clone().add(&last).unwrap_or_else(|e| panic!("before corrupting: {e:?}"));
    let Decl::Rec(mut r) = last else { panic!("not a group") };
    corrupt(&mut r);
    let e = m.rc.add(&Decl::Rec(r.clone())).expect_err("the corrupted group is accepted");
    assert_eq!(e[0].code, code, "{e:?}\n{src}");
    // A proc that calls a member of the refused group is refused, whichever it is.
    for f in r.members() {
        let call = f.params.iter().fold(global(&f.name), |t, _| app(t, int(0)));
        let user = proc_of("user", vec![], f.ret.clone(), call);
        assert!(m.rc.clone().add(&Decl::Fn(user)).is_err(), "`{}` is still known", f.name);
    }
}

fn global(n: &str) -> TermRef {
    Rc::new(Term::Global { name: n.into(), span: Span::NONE })
}
fn int(value: i64) -> TermRef {
    Rc::new(Term::Int { value, span: Span::NONE })
}
fn app(fun: TermRef, arg: TermRef) -> TermRef {
    Rc::new(Term::App { fun, arg, span: Span::NONE })
}
fn proc_of(name: &str, params: Vec<Param>, ret: TermRef, body: TermRef) -> FnDecl {
    FnDecl {
        kind: FnKind::Proc,
        name: name.into(),
        params,
        ret,
        body,
        export: false,
        constant: false,
        decreases: None,
        ends: vow_core::Ends::Unsaid,
        span: Span::NONE,
        lends: None,
    }
}

const EVEN_ODD: &str = "rec {
  proc even(n: i64) -> Bool { if n == 0 { true } else { odd(n - 1) } }
  proc odd(n: i64) -> Bool { if n == 0 { false } else { even(n - 1) } }
}
";

#[test]
fn both_accept_groups() {
    for src in [
        EVEN_ODD.to_string(),
        format!("{EVEN_ODD}proc main() -> i64 {{ let e = even(10); if e {{ 0 }} else {{ 1 }} }}"),
        // Members that move, borrow and prove.
        "rec {
           proc eat(s: Str, n: i64) -> Unit { if n <= 0 { Str.drop(s) } else { look(s, n) ; eat(s, n - 1) } }
           proc look(ref s: Str, n: i64) -> Unit { if n <= 1 { Unit.unit } else { eat(Str.clone(s), n - 2) } }
         }".to_string(),
        "rec {
           proc a(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> i64 { if 1 <= n with k { b(n - 1, auto) } else { 0 } }
           proc b(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> i64 { a(n, h) }
         }".to_string(),
        // Generic ones, that call each other at another type, and one that stands for itself.
        "type Box(T: Own) : Own { box(x: T) }
         rec {
           proc a(T: Own, x: T, n: i64, done: proc(x: T) -> i64) -> i64 { if n <= 0 { done(x) } else { b(T, x, n - 1, done) } }
           proc b(T: Own, x: T, n: i64, done: proc(x: T) -> i64) -> i64 { a(T, x, n, done) }
           proc alone(n: i64) -> i64 { n }
         }".to_string(),
        // Loops, `par let`, and a lambda that calls a member.
        "rec {
           proc sum(n: i64) -> i64 { loop (i: i64 = 0, s: i64 = 0) -> i64 { if i < n { let x = leaf(i); continue(i + 1, s + x) } else { break(s) } } }
           proc leaf(n: i64) -> i64 { if n <= 2 { n } else { par let a = sum(n - 1), b = sum(n - 2); a + b } }
           proc apply(f: proc(n: i64) -> i64, n: i64) -> i64 { f(n) }
           proc top(n: i64) -> i64 { apply(proc(n: i64) => leaf(n), n) }
         }".to_string(),
    ] {
        both(&src);
    }
}

/// A member is a proc: it may not end, so nothing that has to be true may rest on one.
#[test]
fn what_the_kernel_refuses() {
    let cheat = "rec { proc a() -> std.Empty { b() } proc b() -> std.Empty { a() } }\n";
    both(cheat);
    for (src, code) in [
        ("fn f() -> std.Empty { a() }", "E1010"),
        ("proc f() -> i64 { ghost let h = a(); 0 }", "E1010"),
        ("proc f(ghost h: Eq(std.Empty, a(), a())) -> i64 { 0 }", "E1010"),
        ("fn f() -> i64 { let g = fn(n: i64) => a(); 0 }", "E1010"),
        ("proc f() -> Eq(i64, 0, 1) { let e = b(); match e { } }", ""),
    ] {
        let src = format!("{cheat}{src}");
        // The last is a proc, and may claim what it likes as well.
        if code.is_empty() {
            drop(both(&src))
        } else {
            rejects(&src, code)
        }
    }
    for (src, code) in [
        // Inside of the group.
        ("rec { proc a() -> i64 { ghost let x = b(); 0 } proc b() -> i64 { a() } }", "E1010"),
        ("rec { proc a() -> i64 { b() } proc b() -> i64 { ghost let x = a(); 0 } }", "E1010"),
        // Types that mention a member, of which there is none when they are checked.
        ("rec { proc a() -> i64 { 0 } proc b(ghost h: Eq(i64, a(), 0)) -> i64 { 0 } }", "E1010"),
        ("rec { proc a(ghost h: Eq(i64, b(), 0)) -> i64 { 0 } proc b() -> i64 { 0 } }", "E1010"),
        // The result of a call is only known by its type.
        ("rec { proc one() -> i64 { 1 } proc use() -> Eq(i64, 1, 1) { let n = one(); refl(i64, n) } }", "E2002"),
        ("rec { proc one() -> i64 { 1 } proc use() -> Eq(i64, 1, 1) { let n = one(); ghost let h: Eq(i64, n, 1) = auto; h } }", "E2035"),
        // Ownership, in the first member and in the last.
        ("rec { proc a(s: Str) -> Unit { b(s); Str.drop(s) } proc b(s: Str) -> Unit { a(s) } }", "E2502"),
        ("rec { proc a(s: Str) -> Unit { b(s) } proc b(s: Str) -> Unit { a(s); a(s) } }", "E2502"),
        ("rec { proc a(s: Str) -> i64 { 0 } proc b(s: Str) -> i64 { a(s) } }", "E2503"),
        ("rec { proc a(s: Str) -> i64 { b(s) } proc b(s: Str) -> i64 { 0 } }", "E2503"),
        ("rec { proc a(ref s: Str) -> i64 { b(s) } proc b(s: Str) -> i64 { a(s) } }", "E2505"),
        // An argument of the wrong type, of a later member and of an earlier one.
        ("rec { proc a() -> i64 { b(true) } proc b(n: i64) -> i64 { n } }", "E2002"),
        ("rec { proc b(n: i64) -> i64 { n } proc a() -> i64 { b(true) } }", "E2002"),
    ] {
        rejects(src, code);
    }
}

#[test]
fn the_second_checker_refuses_what_is_no_group_of_procs() {
    // A total function that is allowed to call a later one.
    for at in [0, 1] {
        recheck_rejects(EVEN_ODD, "E2660", |r| member(r, at).kind = FnKind::Total);
    }
    // A measure that both have, and that stays what it is.
    recheck_rejects(EVEN_ODD, "E2633", |r| [0, 1].iter().for_each(|at| member(r, *at).decreases = Some(int(0))));
    // The same name twice, and a name that is taken.
    recheck_rejects(EVEN_ODD, "E2605", |r| r.rest[0].name = "even".into());
    recheck_rejects(EVEN_ODD, "E2605", |r| r.first.name = "std.and".into());
}

/// The member of number `i`.
fn member(r: &mut RecDecl, i: usize) -> &mut FnDecl {
    if i == 0 {
        &mut r.first
    } else {
        &mut r.rest[i - 1]
    }
}

/// A signature that mentions a member: before it, after it, or itself.
#[test]
fn the_second_checker_refuses_signatures_that_mention_the_group() {
    let src = "rec { proc a() -> i64 { b() } proc b() -> i64 { a() } }";
    for at in [0, 1] {
        for of in ["a", "b"] {
            let fact = || Rc::new(Term::Eq { ty: global("i64"), lhs: global(of), rhs: int(0), span: Span::NONE });
            recheck_rejects(src, "E2604", |r| member(r, at).ret = fact());
            recheck_rejects(src, "E2604", |r| {
                member(r, at).params.push(Param { mult: Mult::Ghost, name: "h".into(), ty: fact(), span: Span::NONE })
            });
        }
    }
}

/// Wrong bodies are found in every member, and with the signatures as they are.
#[test]
fn the_second_checker_checks_every_member() {
    for at in [0, 1] {
        recheck_rejects(EVEN_ODD, "E2602", |r| member(r, at).body = int(3));
        // Another parameter or result, to which the calls no longer fit.
        recheck_rejects(EVEN_ODD, "E2602", |r| member(r, at).params[0].ty = global("Bool"));
        recheck_rejects(EVEN_ODD, "E2602", |r| member(r, at).ret = global("i64"));
    }
}

/// The call `f(n)` of a member with one parameter, in its body, below `k` more variables.
fn call(f: &str, k: u32) -> TermRef {
    app(global(f), Rc::new(Term::Var { idx: k, span: Span::NONE }))
}

/// `let` (or `ghost let`) of an unused `val` of the type `ty` before `body`, which has no variables.
fn let_(mult: Mult, ty: TermRef, val: TermRef, body: TermRef) -> TermRef {
    Rc::new(Term::Let { mult, name: "x".into(), ty: Some(ty), val, body, span: Span::NONE, run: Default::default() })
}

/// A member is a proc for the other bodies too: what is not run cannot call it, and it is no value.
#[test]
fn the_second_checker_refuses_members_where_no_proc_may_be() {
    let unit = || global("Unit.unit");
    let src = "rec { proc a(n: i64) -> Unit { b(n) } proc b(n: i64) -> Unit { a(n) } }";
    for at in [0, 1] {
        for of in ["a", "b"] {
            let fact = |t: TermRef| Rc::new(Term::Eq { ty: global("Unit"), lhs: t.clone(), rhs: t, span: Span::NONE });
            // In what is only there for the checker: a value, a type, a proof.
            recheck_rejects(src, "E2613", |r| member(r, at).body = let_(Mult::Ghost, global("Unit"), call(of, 0), unit()));
            recheck_rejects(src, "E2613", |r| {
                let proof = Rc::new(Term::Refl { ty: global("Unit"), val: call(of, 0), span: Span::NONE });
                member(r, at).body = let_(Mult::Ghost, fact(call(of, 0)), proof, unit())
            });
            // Not called, or with too much.
            recheck_rejects(src, "E2615", |r| member(r, at).body = let_(Mult::Many, global("Unit"), global(of), unit()));
            recheck_rejects(src, "E2615", |r| member(r, at).body = app(call(of, 0), int(1)));
        }
        // One that is not there.
        recheck_rejects(src, "E2604", |r| member(r, at).body = call("c", 0));
    }
}

/// What lowering believes about the elaborated body of a member: whether a `match` borrows, which decides
/// who frees the block of a field, and what the variables of its arms are.
#[test]
fn the_second_checker_refuses_wrong_marks_in_a_group() {
    let src = "type Tag(T: Own) { tag(n: i64) }
        type D : Own { d(x: Tag(D), s: Str) }
        rec {
          proc look(ref d: D) -> i64 { match d { d(x, s) => Str.len(s) } }
          proc eat(d: D) -> Unit { match d { d(x, s) => Str.drop(s) } }
          proc call(d: D) -> Unit { let n = look(d); eat(d) }
        }";
    let mark = |r: &mut RecDecl, at: usize, to: Option<bool>, mults: [Mult; 2]| {
        let Term::Match { borrow, arms, .. } = Rc::make_mut(&mut member(r, at).body) else { panic!("a match") };
        *borrow = to.unwrap_or(*borrow);
        arms[0].mults = mults.to_vec();
    };
    // A borrowed value that is taken: its block would be freed at every look.
    recheck_rejects(src, "E2651", |r| mark(r, 0, Some(false), [Mult::Many, Mult::Ref]));
    recheck_rejects(src, "E2651", |r| mark(r, 0, Some(false), [Mult::Many, Mult::Linear]));
    // The variables: of what may be copied, of what is linear, of what is only for the checker.
    for (at, mults) in [
        (0, [Mult::Ref, Mult::Ref]),
        (0, [Mult::Many, Mult::Linear]),
        (0, [Mult::Many, Mult::Many]),
        (0, [Mult::Ghost, Mult::Ref]),
        (1, [Mult::Linear, Mult::Linear]),
        (1, [Mult::Many, Mult::Ref]),
        (1, [Mult::Many, Mult::Many]),
    ] {
        recheck_rejects(src, "E2618", |r| mark(r, at, None, mults));
    }
    // One of the pair: a value that is taken and marked as borrowed, with the variables of the other.
    recheck_rejects(src, "E2618", |r| mark(r, 1, Some(true), [Mult::Many, Mult::Linear]));
}

/// The environment has no group: later code sees a proc for each member.
#[test]
fn each_member_is_a_proc_of_its_own_afterwards() {
    let m = both(EVEN_ODD);
    for n in ["even", "odd"] {
        assert!(matches!(m.env.decl(n), Some(Decl::Fn(f)) if &*f.name == n && f.kind == FnKind::Proc));
    }
    assert!(m.env.decls().iter().all(|d| !matches!(d, Decl::Rec(_))));
}

// ----- `fn`s that call each other -----

const TOTAL: &str = "rec {
  fn even(n: i64) -> Bool decreases n { if n <= 0 { true } else { odd(n - 1) } }
  fn odd(k: i64) -> Bool decreases k { if k <= 0 { false } else { even(k - 1) } }
}
";

/// `f` has the measure `2 * n` and `g`, whose number is its second parameter, `2 * m + 1`.
const TWO: &str = "rec {
  fn f(n: i64, up: Bool) -> i64 decreases 2 * n { if 1 <= n && n < 1000 { g(up, n - 1) } else { 0 } }
  fn g(up: Bool, m: i64) -> i64 decreases 2 * m + 1 { if 0 <= m && m < 1000 { f(m, up) } else { 1 } }
}
";

#[test]
fn both_accept_groups_of_total_functions() {
    for src in [
        format!("{TOTAL}proc main() -> i64 {{ let e = even(10); if e {{ 0 }} else {{ 1 }} }}"),
        TWO.to_string(),
        // The lemmas are there after the group, and each is what its body says.
        format!("{TOTAL}fn two(n: i64, h: Eq(Bool, n <= 0, true)) -> Eq(Bool, odd(n), if n <= 0 {{ false }} else {{ even(n - 1) }}) {{ odd.unfold(n) }}"),
        // Lemmas that use each other where that decreases, and values that are borrowed and owned.
        "rec {
           fn a(n: i64) -> Eq(i64, n, n) decreases n { if 0 < n { b(n - 1); refl(i64, n) } else { refl(i64, n) } }
           fn b(n: i64) -> Eq(i64, n, n) decreases n { if 0 < n { a(n - 1); refl(i64, n) } else { refl(i64, n) } }
         }".to_string(),
        "rec {
           fn eat(s: Str, n: i64) -> i64 decreases n { if n <= 0 { Str.drop(s); 0 } else { let k = look(s, n - 1); Str.drop(s); k } }
           fn look(ref s: Str, n: i64) -> i64 decreases n { if n <= 0 { Str.len(s) } else { eat(Str.clone(s), n - 1) } }
         }".to_string(),
        // Type parameters, a type function among them, and one that calls only itself.
        "rec {
           fn A(n: i64) -> Type decreases n { if n <= 0 { i64 } else { B(n - 1) } }
           fn B(n: i64) -> Type decreases n { if n <= 0 { Bool } else { A(n - 1) } }
           fn alone(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { alone(n - 1) } }
         }".to_string(),
        // A member that does not lead back is called like any other function: with a larger measure, and passed on as it is.
        "rec {
           fn a(n: i64) -> i64 decreases n { let g = other; if 0 < n { b(n - 1) + g(n) } else { other(9) } }
           fn other(n: i64) -> i64 decreases 5 { n }
           fn b(n: i64) -> i64 decreases n { if 0 < n { a(n - 1) } else { other(n + 1) } }
         }".to_string(),
        // A proof by induction that was found calls the lemma itself, which nobody wrote.
        "rec {
           fn sum(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { twice(n - 1) } }
           fn twice(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { sum(n - 1) } }
         }
         rec {
           fn zero(n: i64) -> sum(n) == 0 decreases n { sum.unfold(n); if n <= 0 { auto } else { other(n - 1); auto } }
           fn other(n: i64) -> twice(n) == 0 decreases n { twice.unfold(n); if n <= 0 { auto } else { zero(n - 1); auto } }
         }".to_string(),
    ] {
        both(&src);
    }
    let m = both(TOTAL);
    for n in ["even", "odd"] {
        assert!(matches!(m.env.decl(n), Some(Decl::Fn(f)) if &*f.name == n && f.kind == FnKind::Total));
        assert!(m.env.is_derived(&format!("{n}.unfold")));
    }
}

/// Everything that would let a group prove what is false.
#[test]
fn what_the_kernel_refuses_of_total_groups() {
    for (src, code) in [
        // Nothing decreases, in the first call, in the second, or in either.
        ("rec { fn a(n: i64) -> std.Empty decreases n { b(n) } fn b(n: i64) -> std.Empty decreases n { a(n) } }", "E2037"),
        ("rec { fn a(n: i64) -> std.Empty decreases n { b(n) } fn b(n: i64) -> std.Empty decreases n - 1 { a(n) } }", "E2037"),
        ("rec { fn a(n: i64) -> std.Empty decreases n - 1 { b(n) } fn b(n: i64) -> std.Empty decreases n { a(n) } }", "E2037"),
        // It decreases for ever, below 0.
        ("rec { fn a(n: i64) -> std.Empty decreases n { b(n - 1) } fn b(n: i64) -> std.Empty decreases n { a(n - 1) } }", "E2037"),
        ("rec { fn a(n: i64) -> Eq(i64, 0, 1) decreases 1 { b(n) } fn b(n: i64) -> Eq(i64, 0, 1) decreases 0 { a(n) } }", "E2037"),
        // A cycle of three with one step that does not decrease.
        ("rec {
            fn a(n: i64) -> i64 decreases n { if 5 <= n { b(n - 1) } else { 0 } }
            fn b(n: i64) -> i64 decreases n { if 5 <= n { c(n - 1) } else { 0 } }
            fn c(n: i64) -> i64 decreases n { if 5 <= n { a(n + 2) } else { 0 } }
          }", "E2037"),
        // It is the measure of the one that is called that counts, at its parameters: `y`, not `x`.
        ("rec {
            fn a(x: i64, y: i64) -> i64 decreases y { if 0 < x { b(x - 1, y) } else { 0 } }
            fn b(x: i64, y: i64) -> i64 decreases x { if 0 < x { a(y, x) } else { 0 } }
          }", "E2037"),
        // One calls itself without an end.
        ("rec { fn a(n: i64) -> i64 decreases n { a(n) } fn b(n: i64) -> i64 decreases n { 0 } }", "E2037"),
        // In a proof, a type and a ghost argument a call has to decrease as well.
        ("rec {
            fn a(n: i64) -> i64 decreases n { ghost let e = b(n); 0 }
            fn b(n: i64) -> std.Empty decreases n { match a(n) { _ => b(n) } }
          }", "E2037"),
        ("rec { fn a(n: i64) -> i64 decreases n { ghost let h: Eq(i64, b(n), b(n)) = refl(i64, b(n)); 0 } fn b(n: i64) -> i64 decreases n { if 0 < n { a(n - 1) } else { 0 } } }", "E2037"),
        // Without parameters.
        ("rec { fn a() -> std.Empty decreases 1 { b() } fn b() -> std.Empty decreases 1 { a() } }", "E2037"),
        // In a lambda the facts of the call are not there, and its variable is not the parameter.
        ("rec { fn a(n: i64) -> i64 decreases n { let g = fn(n: i64) => b(n - 1); g(n) } fn b(n: i64) -> i64 decreases n { a(n) } }", "E2037"),
        // The product wraps: `4611686018427387904 * 2` is less than 0, and `* 4` is 0.
        ("rec { fn a(n: i64) -> i64 decreases 4 * n { if 0 < n { b(n - 1) } else { 0 } } fn b(n: i64) -> i64 decreases 4 * n { if 0 < n { a(n - 1) } else { 0 } } }", "E2037"),
        // Without all arguments it could be called by somebody else.
        ("rec { fn a(n: i64) -> i64 decreases n { let g = b; g(n) } fn b(n: i64) -> i64 decreases n { a(n) } }", "E2036"),
        // One without a measure, also where it is structural by itself.
        ("rec { fn a(n: i64) -> i64 { b(n) } fn b(n: i64) -> i64 decreases n { 0 } }", "E2540"),
        ("rec { fn a(n: i64) -> i64 decreases n { 0 } fn b(n: i64) -> i64 { a(n) } }", "E2540"),
        ("type N { z, s(n: N) } rec { fn a(n: N) -> i64 { match n { z => 0, s(m) => b(m) } } fn b(n: N) -> i64 { a(n) } }", "E2540"),
        // A signature or a measure that mentions a member.
        ("rec { fn a(n: i64) -> i64 decreases n { 0 } fn b(n: i64, ghost h: Eq(i64, a(n), 1)) -> i64 decreases n { 0 } }", "E2004"),
        ("rec { fn a(n: i64) -> i64 decreases b(n) { 0 } fn b(n: i64) -> i64 decreases n { 0 } }", "E2004"),
        ("rec { fn a(n: i64) -> i64 decreases n { 0 } fn b(n: i64) -> i64 decreases a(n) { 0 } }", "E2004"),
        // The lemma of a member is not there before the group is, and no name is taken twice.
        ("rec { fn a(n: i64) -> i64 decreases n { 0 } fn b(n: i64) -> Eq(i64, a(n), 0) decreases n { a.unfold(n) } }", "E2004"),
        ("rec { fn a(n: i64) -> i64 decreases n { 0 } fn a(n: i64) -> i64 decreases n { 0 } }", "E1003"),
        // Nothing unfolds inside of the group.
        ("rec { fn a(n: i64) -> i64 decreases n { 1 } fn b(n: i64) -> i64 decreases n { if 0 < n { ghost let h: Eq(i64, a(n - 1), 1) = refl(i64, 1); 0 } else { 0 } } }", "E2002"),
        // A wrong measure, a wrong body, and ownership.
        ("rec { fn a(n: i64) -> i64 decreases true { 0 } fn b(n: i64) -> i64 decreases n { 0 } }", "E2002"),
        ("rec { fn a(n: i64) -> i64 decreases n { true } fn b(n: i64) -> i64 decreases n { 0 } }", "E2002"),
        ("rec { fn a(n: i64) -> i64 decreases n { 0 } fn b(s: Str, n: i64) -> i64 decreases n { a(n - 1) } }", "E2503"),
        ("rec { fn a(n: i64) -> i64 decreases n { 0 } fn b(s: Str, n: i64) -> i64 decreases n { if 0 < n { a(n - 1) } else { 0 } } }", "E2503"),
    ] {
        rejects(src, code);
    }
}

/// The same in the terms that the second checker reads, whatever the kernel said of them.
#[test]
fn the_second_checker_checks_the_measures_of_a_group() {
    let n = || Rc::new(Term::Var { idx: 0, span: Span::NONE });
    let minus = |by: i64| app(app(global("i64.sub"), n()), int(by));
    for at in [0, 1] {
        let other = ["odd", "even"][at];
        recheck_rejects(TOTAL, "E2660", |r| member(r, at).decreases = None);
        recheck_rejects(TOTAL, "E2660", |r| member(r, at).kind = FnKind::Proc);
        recheck_rejects(TOTAL, "E2660", |r| member(r, at).constant = true);
        // A measure that is always the same, that is smaller where it calls, or larger where it is called.
        recheck_rejects(TOTAL, "E2633", |r| member(r, at).decreases = Some(int(0)));
        recheck_rejects(TOTAL, "E2633", |r| member(r, at).decreases = Some(minus(1)));
        recheck_rejects(TOTAL, "E2633", |r| member(r, at).decreases = Some(minus(-1)));
        // A call with the same number, or with none.
        recheck_rejects(TOTAL, "E2633", |r| member(r, at).body = call(other, 0));
        recheck_rejects(TOTAL, "E2632", |r| member(r, at).body = global(other));
        // A measure, or a type, that mentions a member or its lemma.
        recheck_rejects(TOTAL, "E2604", |r| member(r, at).decreases = Some(call(other, 0)));
        recheck_rejects(TOTAL, "E2604", |r| member(r, at).ret = call(other, 0));
        recheck_rejects(TOTAL, "E2604", |r| member(r, at).body = call(&format!("{other}.unfold"), 0));
        // A name that is that of a lemma.
        recheck_rejects(TOTAL, "E2605", |r| member(r, at).name = format!("{other}.unfold").into());
    }
    // The measures exchanged: each is then in scope of the other one's parameters.
    recheck_rejects(TWO, "E2602", |r| {
        let first = r.first.decreases.clone();
        r.first.decreases = std::mem::replace(&mut r.rest[0].decreases, first);
    });
}
