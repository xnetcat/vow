//! Bodies read a second time (docs/LANGUAGE.md 9.6): each small change of a term that was checked, of the kind that a
//! mistake in the parser or in elaboration would make, is told of when it is compared with the text.

mod common;

use common::terms::*;
use common::texts::Checked;
use vow_core::{Decl, LoopVar, Mult, Overflow, Run, Term, TermRef};
use vow_recheck::statement::Statements;

/// The functions that are damaged. Sums that do not fit stop the program, as in a file without a `vow.pkg`.
const PROGRAM: &str = r#"
type P { p(x: i64, y: i64) } derive (eq)
type S { circle(r: i64), rect(w: i64, h: i64), none }
type O { has(p: P), no }
type D { d(a: O, b: Bool) }
fn diff(a: i64, b: i64, c: i64) -> i64 { a - b - c }
fn mixed(a: i64, b: i64, c: i64) -> i64 { a + b * c }
fn shadow(x: i64) -> i64 { let x = x + 1; let y = x * 2; x + y }
fn area(s: S) -> i64 { match s { circle(r) => 3 * r * r, rect(w, h) => w * h - w, none => 0 } }
fn both(d: D) -> i64 { match d { d(has(p(x, _)), true) => x, d(has(p(_, y)), false) => y, _ => 0 } }
proc double(n: i64) -> i64 { n * 2 }
proc triple(n: i64) -> i64 { n * 3 }
proc effects(n: i64) -> i64 { print_line(n); print_line(n + 1); let a = double(n); let b = triple(n); a - b }
proc sums(n: i64) -> i64 { loop (i: i64 = 0, s: i64 = 0) -> i64 where 0 <= i ends by n - i { if n <= i { break(s) } else { continue(i + 1, s + i) } } }
type Way { up, down, left }
type By { of(n: i64) }
type R { ok(n: i64), bad(why: i64) }
type Down { of(n: i64) }
instance std.Ord(By) { fn le(a, b) { a.n <= b.n } }
instance std.Ord(Down) { fn le(a, b) { b.n <= a.n } }
const LOW: i64 = 3;
const HIGH: i64 = 9;
fn turned(w: Way) -> Way { match w { up => Way.down, down => Way.left, left => Way.up } }
fn later(ghost T: Type, a: T, b: T) -> T where T: std.Ord { if a < b { b } else { a } }
fn of_by(a: By, b: By) -> By { later(a, b) }
fn wide(n: i64) -> i64 { n + 4294967298 }
fn moved(q: P) -> P { q with { x = q.y + 1 } }
fn named(n: i64) -> S { S.rect(w = n, h = n + 1) }
fn within(n: i64, hi: i64) -> Bool { n in LOW..hi && !(n == HIGH) || n < 0 }
fn half(x: f64, y: f64) -> f64 { x -. y *. 0.5 }
fn first(ref v: vec.Vec(i64)) -> i64 { if 1 < vec.len(v) { v[0] - v[1] } else { 0 } }
fn same(a: P, b: P) -> Bool { a == b }
proc asked(n: i64) -> R { if n < 0 { R.bad(n) } else { R.ok(n * 2) } }
proc tried(n: i64) -> R { let a = asked(n)?; let b = asked(a + 1)?; R.ok(a - b) }
proc count(n: i64) -> i64 { for i in 1..n with s: i64 = 0 { s * 2 + i } }
proc twice(n: i64) -> i64 { n * 2 }
proc two(n: i64) -> i64 { par let a = twice(n), b = twice(n + 1); a - b }
service Clock { now() -> i64 }
proc timed(n: i64) -> i64 needs Clock { Clock.now() - n }
proc given() -> i64 { provide Clock { now() => 7 } { timed(2) } }
fn proved(n: i64) -> i64 where 0 <= n { ghost let m = n + 1; let k = n; k }
proc freed(a: Str, b: Str) -> i64 { Str.drop(a); let n = Str.len(b); Str.drop(b); n }
fn bound(a: i64, b: i64) -> i64 { let f = fn(x: i64) => fn(y: i64) => x * a - y * b; f(1)(2) }
fn deep(n: i64) -> i64 { if n < 0 { -1 } else if n == 0 { 0 } else { 1 } }
interface Size(T: Own) { fn size(ref a: T) -> i64; fn twice(ref a: T) -> i64 { Size.size(a) * 2 } }
instance Size(P) { fn size(a) { a.x } }
instance std.Ord(P) by derive
proc before(n: i64) -> i64 where 0 <= n needs Clock { Clock.now() - n }
proc either(ghost T: Type, a: T, b: T, n: i64) -> T where T: Size, 0 <= n needs Clock { if Clock.now() - Size.size(a) == n { a } else { b } }
proc asks(p: P) -> P { provide Clock { now() => 7 } { let n = before(3); print_line(n); either(p, P.p(1, 2), 1) } }
fn big(p: P) -> i64 { Size.twice(p) + Size.size(p) }
proc is_low(n: i64) -> Bool { n < 3 }
proc careful(n: i64) -> Bool { n < 9 && is_low(n) }
proc brave(n: i64) -> Bool { n < 9 || is_low(n) }
fn next(n: i64) -> i64 where 1 <= n { n - 1 }
proc told(n: i64) -> i64 where 0 <= n { print_line(n); next(n + 1) }
fn slow(n: i64) -> i64 { n + 0 }
fn fast(n: i64) -> i64 { n }
compile fn slow_is(n: i64) -> Eq(i64, slow(n), fast(n)) { auto }
rec { proc even(n: i64) -> Bool { if n <= 0 { true } else { odd(n - 1) } } proc odd(n: i64) -> Bool { if n <= 0 { false } else { even(n - 1) } } }
type Any = i64 where true
type W { up(n: i64), down, left }
proc of(ghost A: Type, x: A) -> A { x }
proc other_of(ghost A: Type, x: A) -> A { x }
proc apply(ghost A: Own, f: proc(x: A) -> A, a: A) -> A { f(a) }
proc passed(n: i64) -> i64 { apply(of(i64), n) }
fn halves(n: i64) -> i64 { i64.div(a = n, b = 2) - i64.rem(n, b = 3) }
fn rest(w: W) -> W { match w { up(1) => W.left, down => down } }
proc any(n: i64) -> Any { double(n) }
proc read(n: i64) -> i64 { match any(n) { 1 => 5, n => n } }
proc rounds(n: i64) -> i64 { (for i in 0..double(n) with s: i64 = 6 { s + i }) - (for i in 0..double(n + 1) with s: i64 = 7 { s - i }) }
fn minus(n: i64) -> i64 { n -% -(7) *% -n }
fn kernel(a: i64, b: i64) -> i64 where a in 0..9, b in 0..9 { i64.add_exact(a, b) *% i64.sub_exact(a, b = b) +% i64.and(a, b = 3) }
proc again(n: i64) -> i64 { io.print_i64(x = n); for k in 0..5 with sum: i64 = 0 { if k == 2 { continue(sum = sum) } else { sum + k } } }
fn picked(w: W) -> W { match rest(match rest(match rest(w) { left => W.up(1), other => other }) { left => W.up(2), other => other }) { left => W.up(3), other => other } }
fn hides(double: i64) -> i64 { let next = double - 2; next - 3 }
rec { proc here(n: i64) -> i64 { if n <= 0 { 1 } else { there(n - 1) - here(n - 1) } } proc there(n: i64) -> i64 { if n <= 0 { 2 } else { here(n - 1) } } }
interface Rank(T: Type) {
  fn le(a: T, b: T) -> Bool;
  fn lt(a: T, b: T) -> Bool { !le(b, a) }
  law refl(a: T) -> le(a, a);
  law irrefl(a: T) -> !lt(a, a);
  fn near(a: T, b: T) -> Bool where 0 <= 1, 0 <= 2;
}
type Q(A: Type, B: Type) { q(a: A, b: B) }
instance Rank(i64) { fn le(a, b) { a <= b } fn near(_, _) { true } }
instance Rank(Q(A: Type, B: Type)) where A: Rank, B: Rank {
  fn le(p, q) { Rank.lt(p.a, q.a) || Rank.le(p.a, q.a) && Rank.le(p.b, q.b) }
  law refl(p) { Rank.refl(p.a); Rank.refl(p.b); auto }
  law irrefl(p) { refl(p); auto }
  fn near(a, b) { le(a, b) }
}
fn direct(a: Q(i64, i64), b: Q(i64, i64)) -> Bool { Q.Rank.lt(a, b) && Q.Rank.near(a = b, b = a) }
proc texts() { print_line($"{""}"); print($"{""}"); print_line($"a{"b"}"); print_line($""); print($"{{"); print_line($"{1}{"c"}"); }
fn alike(a: i64, a: i64) -> i64 { a }
fn unlike(b: i64) -> i64 { alike(b, 7) }
proc main() { print_line($"{diff(1, 2, 3)} {sums(4)}"); let k = 5; let f = fn(a: i64) => a + k; print_line(f(2)); }
"#;

type Fault = Box<dyn Fn(&TermRef) -> TermRef>;

/// The first node behind `skip` others for which `f` has another one.
fn node(skip: usize, f: impl Fn(&TermRef) -> Option<TermRef> + 'static) -> Fault {
    Box::new(move |t| {
        let mut n = 0;
        rewrite_first(t, &mut |t| {
            let new = f(t)?;
            n += 1;
            (n > skip).then_some(new)
        })
    })
}

fn args_of(t: &TermRef) -> (TermRef, Vec<TermRef>) {
    let (mut head, mut args) = (t.clone(), Vec::new());
    while let Term::App { fun, arg, .. } = &*head.clone() {
        args.insert(0, arg.clone());
        head = fun.clone();
    }
    (head, args)
}

fn is(t: &TermRef, name: &str) -> bool {
    matches!(&**t, Term::Global { name: n, .. } if **n == *name)
}

/// What a call of `name` with all its `n` arguments is instead.
fn call(name: &'static str, n: usize, f: impl Fn(&[TermRef]) -> TermRef + 'static) -> Fault {
    nth_call(name, n, 0, f)
}

fn nth_call(name: &'static str, n: usize, skip: usize, f: impl Fn(&[TermRef]) -> TermRef + 'static) -> Fault {
    node(skip, move |t| {
        let (head, args) = args_of(t);
        (is(&head, name) && args.len() == n).then(|| f(&args))
    })
}

fn ap(name: &str, args: &[&TermRef]) -> TermRef {
    app(gl(name), &args.iter().map(|a| (*a).clone()).collect::<Vec<_>>())
}

/// `new` for the first `old`.
fn other(old: &'static str, new: &'static str) -> Fault {
    node(0, move |t| is(t, old).then(|| gl(new)))
}

/// The variable `by` further out for the one number `skip`, in the order of the term.
fn variable(skip: usize, by: i64) -> Fault {
    node(skip, move |t| match &**t {
        Term::Var { idx, .. } => Some(var(u32::try_from(i64::from(*idx) + by).unwrap_or(0))),
        _ => None,
    })
}

fn number(old: i64, new: i64) -> Fault {
    node(0, move |t| matches!(**t, Term::Int { value, .. } if value == old).then(|| int(new)))
}

/// The `match` number `skip` with what two of its arms do exchanged.
fn arms(skip: usize, i: usize, k: usize) -> Fault {
    node(skip, move |t| {
        let Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } = &**t else { return None };
        let mut arms = arms.clone();
        let (a, b) = (arms.get(i)?.body.clone(), arms.get(k)?.body.clone());
        (arms[i].body, arms[k].body) = (b, a);
        let (scrut, scrut_ty, eq_name, motive) = (scrut.clone(), scrut_ty.clone(), eq_name.clone(), motive.clone());
        Some(mk(Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow: *borrow, span: *span }))
    })
}

/// The `match` number `skip` with what it does in the arm of `ctor` changed.
fn arm(skip: usize, ctor: &'static str, f: impl Fn(&TermRef) -> TermRef + 'static) -> Fault {
    node(skip, move |t| {
        let Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } = &**t else { return None };
        let mut arms = arms.clone();
        let a = arms.iter_mut().find(|a| *a.ctor == *ctor)?;
        a.body = f(&a.body);
        let (scrut, scrut_ty, eq_name, motive) = (scrut.clone(), scrut_ty.clone(), eq_name.clone(), motive.clone());
        Some(mk(Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow: *borrow, span: *span }))
    })
}

/// `t` in the scope with (`by` = 1) or without (-1) a variable that is not mentioned.
fn moved(t: &TermRef, by: i64) -> TermRef {
    fn go(t: &TermRef, at: u32, by: i64) -> TermRef {
        match &**t {
            Term::Var { idx, .. } if *idx >= at => var(u32::try_from(i64::from(*idx) + by).expect("not mentioned")),
            Term::App { fun, arg, span } => mk(Term::App { fun: go(fun, at, by), arg: go(arg, at, by), span: *span }),
            Term::Var { .. } | Term::Global { .. } | Term::Auto { .. } | Term::Int { .. } | Term::Str { .. } => t.clone(),
            Term::Let { mult, name, ty, val, body, run, span } => {
                let (ty, val, body) = (ty.as_ref().map(|ty| go(ty, at, by)), go(val, at, by), go(body, at + 1, by));
                mk(Term::Let { mult: *mult, name: name.clone(), ty, val, body, run: *run, span: *span })
            }
            other => panic!("{other:?}"),
        }
    }
    go(t, 0, by)
}

/// A `let` with another value, body or way to run.
fn with(t: &TermRef, val: TermRef, body: TermRef) -> TermRef {
    let Term::Let { mult, name, ty, span, run, .. } = &**t else { panic!("no `let`") };
    mk(Term::Let { mult: *mult, name: name.clone(), ty: ty.clone(), val, body, span: *span, run: *run })
}

fn parts(t: &TermRef) -> Option<(&TermRef, &TermRef)> {
    let Term::Let { val, body, .. } = &**t else { return None };
    Some((val, body))
}

/// `let a = x; let b = y; ..` with the values exchanged.
fn exchanged(t: &TermRef) -> Option<TermRef> {
    let (x, rest) = parts(t)?;
    let (y, body) = parts(rest)?;
    Some(with(t, moved(y, -1), with(rest, moved(x, 1), body.clone())))
}

fn left_out(t: &TermRef) -> Option<TermRef> {
    let (_, body) = parts(t)?;
    let (x, rest) = parts(body)?;
    Some(with(body, moved(x, -1), rewrite_vars(rest)))
}

/// For the body of a second `let` behind one that is left out: neither is mentioned in it, but what is further out.
fn rewrite_vars(t: &TermRef) -> TermRef {
    fn go(t: &TermRef, at: u32) -> TermRef {
        match &**t {
            Term::Var { idx, .. } if *idx > at => var(*idx - 1),
            Term::Let { .. } => {
                let (x, body) = parts(t).expect("a `let`");
                with(t, go(x, at), go(body, at + 1))
            }
            Term::App { fun, arg, span } => mk(Term::App { fun: go(fun, at), arg: go(arg, at), span: *span }),
            _ => t.clone(),
        }
    }
    go(t, 0)
}

fn change_loop(t: &TermRef, f: &dyn Fn(&mut Vec<LoopVar>, &mut TermRef)) -> Option<TermRef> {
    let Term::Loop { vars, ret, ends, body, span } = &**t else { return None };
    let (mut vars, mut body) = (vars.clone(), body.clone());
    f(&mut vars, &mut body);
    Some(mk(Term::Loop { vars, ret: ret.clone(), ends: ends.clone(), body, span: *span }))
}

fn broken_with(by: i64) -> Fault {
    node(0, move |t| match &**t {
        Term::Break { value, span } => Some(mk(Term::Break { value: moved(value, by), span: *span })),
        _ => None,
    })
}

fn continued(f: impl Fn(&mut Vec<TermRef>) + 'static) -> Fault {
    node(0, move |t| match &**t {
        Term::Continue { args, span } => {
            let mut args = args.clone();
            f(&mut args);
            Some(mk(Term::Continue { args, span: *span }))
        }
        _ => None,
    })
}

fn let_as(skip: usize, name: &'static str, f: impl Fn(&mut Mult, &mut Run) + 'static) -> Fault {
    node(skip, move |t| {
        let Term::Let { mult, name: n, ty, val, body, span, run } = &**t else { return None };
        let (mut mult, mut run) = (*mult, *run);
        (**n == *name).then(|| f(&mut mult, &mut run))?;
        Some(mk(Term::Let { mult, name: n.clone(), ty: ty.clone(), val: val.clone(), body: body.clone(), span: *span, run }))
    })
}

/// What is wrong, in which function, and how.
fn faults() -> Vec<(&'static str, &'static str, Fault)> {
    let (sub, add, mul) = ("i64.sub_or_stop", "i64.add_or_stop", "i64.mul_or_stop");
    vec![
        // The order and the nesting of operators.
        ("the operands of `-` exchanged", "diff", call(sub, 2, move |a| ap(sub, &[&a[1], &a[0]]))),
        (
            "`-` binds to the right",
            "diff",
            call(sub, 2, move |a| {
                let (_, of) = args_of(&a[0]);
                ap(sub, &[&of[0], &ap(sub, &[&of[1], &a[1]])])
            }),
        ),
        ("`+` for `-`", "diff", other(sub, add)),
        ("a sum that wraps around", "diff", other(sub, "i64.sub")),
        (
            "`+` before `*`",
            "mixed",
            call(add, 2, move |a| {
                let (_, of) = args_of(&a[1]);
                ap(mul, &[&ap(add, &[&a[0], &of[0]]), &of[1]])
            }),
        ),
        ("the operands of `-.` exchanged", "half", call("f64.sub", 2, |a| ap("f64.sub", &[&a[1], &a[0]]))),
        ("`<` for `<=`", "within", other("i64.le", "i64.lt")),
        ("`<=` for the `<` of a range", "within", other("i64.lt", "i64.le")),
        ("the value behind its range", "within", call("i64.le", 2, |a| ap("i64.le", &[&a[1], &a[0]]))),
        (
            "`!` left out",
            "within",
            node(0, |t| {
                let Term::Match { scrut, .. } = &**t else { return None };
                is(&args_of(scrut).0, "i64.eq").then(|| scrut.clone())
            }),
        ),
        ("`&&` for `||`", "within", arm(0, "true", |_| gl("false"))),
        ("`||` for `&&`", "within", arm(1, "false", |_| gl("true"))),
        // Variables and fields.
        ("another variable", "mixed", variable(0, -1)),
        ("the outer one of two with a name", "shadow", variable(1, 1)),
        ("the first of two values for the second", "same", call("P.eq", 2, |a| ap("P.eq", &[&a[0], &a[0]]))),
        ("the field beside it", "area", arm(0, "rect", |t| variable(0, -1)(t))),
        ("the field beside it, in a nested pattern", "both", arm(0, "true", |t| variable(0, -1)(t))),
        (
            "the field beside it, behind a dot",
            "P.Size.size",
            node(0, |t| {
                let Term::Match { .. } = &**t else { return None };
                Some(arm(0, "p", |_| var(0))(t))
            }),
        ),
        ("the other field changed", "moved", call("P.p", 2, |a| ap("P.p", &[&a[1], &a[0]]))),
        ("what is changed is changed twice", "moved", call("P.p", 2, |a| ap("P.p", &[&a[0], &a[0]]))),
        ("another variable is captured", "bound", variable(1, -1)),
        ("a parameter for a captured variable", "bound", variable(3, -2)),
        ("the outer parameter for the inner one", "bound", variable(2, 1)),
        (
            "the arguments of a function value exchanged",
            "bound",
            node(0, |t| {
                let (head, a) = args_of(t);
                (matches!(*head, Term::Var { .. }) && a.len() == 2).then(|| app(head, &[a[1].clone(), a[0].clone()]))
            }),
        ),
        // Numbers and texts.
        ("a number that is one more", "area", number(3, 4)),
        ("a number of 32 bits", "wide", number(4_294_967_298, 2)),
        ("a sign that is lost", "deep", number(-1, 1)),
        (
            "another number with a point",
            "half",
            node(0, |t| match &**t {
                Term::Float { span, .. } => Some(mk(Term::Float { bits: 0.25f64.to_bits(), span: *span })),
                _ => None,
            }),
        ),
        ("another constant", "within", other("LOW", "HIGH")),
        ("a part of a text left out", "main", nth_call("Str.concat", 2, 1, |a| a[0].clone())),
        ("two parts of a text exchanged", "main", nth_call("Str.concat", 2, 1, |a| ap("Str.concat", &[&a[1], &a[0]]))),
        (
            "other bytes in a text",
            "main",
            node(0, |t| match &**t {
                Term::Str { bytes, span } if **bytes == *b" " => Some(mk(Term::Str { bytes: b"_"[..].into(), span: *span })),
                _ => None,
            }),
        ),
        ("no end of a line", "effects", nth_call("Str.concat", 2, 0, |a| a[0].clone())),
        // Arms.
        ("the arms of an `if` exchanged", "deep", arms(0, 0, 1)),
        ("the arms of the second `if` exchanged", "deep", arms(1, 0, 1)),
        ("the arms of two constructors exchanged", "turned", arms(0, 0, 1)),
        ("the last arm for another one", "turned", arms(0, 1, 2)),
        ("the arms of a nested pattern exchanged", "both", arms(1, 0, 1)),
        ("a value that no arm takes", "both", number(0, 1)),
        ("another constructor", "turned", other("Way.left", "Way.up")),
        // What runs, and in which order.
        ("two effects exchanged", "effects", node(0, exchanged)),
        ("an effect left out", "effects", node(0, left_out)),
        (
            "an effect that runs twice",
            "effects",
            node(0, |t| {
                let (x, body) = parts(t)?;
                let (y, rest) = parts(body)?;
                let body = with(body, y.clone(), rest.clone());
                Some(with(t, ap("std.both", &[x, x]), body))
            }),
        ),
        ("the values of two calls exchanged", "effects", node(2, exchanged)),
        ("another function of the same type", "effects", other("double", "triple")),
        ("another variable is freed", "freed", call("Str.drop", 1, |a| moved(&app(gl("Str.drop"), a), -1))),
        ("the failure of a `?` as a success", "tried", other("R.bad", "R.ok")),
        ("the results of `par let` exchanged", "two", node(0, exchanged)),
        ("one after the other for `par let`", "two", let_as(0, "a", |_, run| *run = Run::Here)),
        ("`par let` for one after the other", "effects", let_as(0, "a", |_, run| *run = Run::WithNext)),
        ("another operation is given", "given", number(7, 8)),
        (
            "another operation is called",
            "timed",
            node(0, |t| {
                let (_, body) = parts(t)?;
                Some(with(t, int(0), body.clone()))
            }),
        ),
        ("a call behind `&&` that always runs", "careful", node(0, |t| behind(t, "true"))),
        ("a call behind `||` that always runs", "brave", node(0, |t| behind(t, "false"))),
        ("a call that runs beside the rest", "two", let_as(0, "a", |_, run| *run = Run::Here)),
        (
            "a call of a statement that runs beside the rest",
            "careful",
            node(0, |t| {
                let Term::Let { mult, name, ty, val, body, span, .. } = &**t else { return None };
                matches!(**val, Term::Match { .. }).then(|| {
                    mk(Term::Let {
                        mult: *mult,
                        name: name.clone(),
                        ty: ty.clone(),
                        val: val.clone(),
                        body: body.clone(),
                        run: Run::WithNext,
                        span: *span,
                    })
                })
            }),
        ),
        ("a sum that stops before what is shown", "told", node(0, exchanged)),
        // Loops.
        ("`break` with another state", "sums", broken_with(1)),
        ("`continue` with the states exchanged", "sums", continued(|a| a.swap(0, 1))),
        ("`continue` with the old number", "sums", call("i64.add_exact", 3, |a| a[0].clone())),
        ("`continue` with the old state", "sums", call(add, 2, |a| a[0].clone())),
        ("another first state", "sums", node(0, |t| change_loop(t, &|vars, _| vars[1].init = int(1)))),
        (
            "the first states exchanged",
            "count",
            node(0, |t| change_loop(t, &|vars, _| (vars[0].init, vars[1].init) = (vars[1].init.clone(), vars[0].init.clone()))),
        ),
        ("the arms of the `if` in a loop exchanged", "sums", arms(0, 0, 1)),
        ("`for` with the number at the end", "count", other("i64.lt", "i64.le")),
        ("`for` from another number", "count", number(1, 0)),
        ("`for` in steps of two", "count", call("i64.add_exact", 3, |a| ap("i64.add_exact", &[&a[0], &int(2), &a[2]]))),
        ("`for` that ends with its number", "count", broken_with(1)),
        ("`for` that forgets its value", "count", continued(|a| a[1] = var(1))),
        // Calls.
        ("the element at another number", "first", number(0, 1)),
        ("the elements exchanged", "first", call(sub, 2, move |a| ap(sub, &[&a[1], &a[0]]))),
        ("two named arguments exchanged", "named", call("S.rect", 2, |a| ap("S.rect", &[&a[1], &a[0]]))),
        ("the instance of another type", "of_by", other("By.std.Ord.le", "Down.std.Ord.le")),
        (
            "the order the other way round",
            "later",
            node(0, |t| {
                let (head, a) = args_of(t);
                (is(&head, "std.not") && a.len() == 1).then(|| a[0].clone())
            }),
        ),
        ("another member of an interface", "big", other("P.Size.twice", "P.Size.size")),
        ("another member of a group", "even", other("odd", "even")),
        // What exists only for a proof.
        ("a ghost value that is computed", "proved", let_as(0, "m", |m, _| *m = Mult::Many)),
        ("a value that is a ghost", "proved", let_as(0, "k", |m, _| *m = Mult::Ghost)),
        // Forms that a term has in another shape than the text.
        ("another function that is passed on", "passed", other("of", "other_of")),
        ("the named arguments of `i64.div` exchanged", "halves", call("i64.div", 3, |a| ap("i64.div", &[&a[1], &a[0], &a[2]]))),
        (
            "a minus left out",
            "minus",
            node(0, |t| {
                let (head, a) = args_of(t);
                (is(&head, "i64.sub_or_stop") && matches!(a.first().map(|a| &**a), Some(Term::Int { value: 0, .. }))).then(|| a[1].clone())
            }),
        ),
        ("an argument behind which there are conditions and services", "asks", number(3, 4)),
        ("the arguments of `i64.sub_exact` exchanged", "kernel", call("i64.sub_exact", 3, |a| ap("i64.sub_exact", &[&a[1], &a[0], &a[2]]))),
        ("`continue` with a name and another value", "again", continued(|a| a[1] = var(2))),
        ("the value of a match for that of the one in it", "picked", number(2, 1)),
        ("another arm for the rest", "rest", arm(0, "up", |t| arm(0, "false", |_| gl("W.down"))(t))),
        ("the rest of a constructor", "rest", arm(0, "down", |_| gl("W.left"))),
        ("the rest of a number", "read", arm(0, "false", |_| int(1))),
        (
            "two loops exchanged",
            "rounds",
            node(0, move |t| {
                let (head, a) = args_of(t);
                (is(&head, sub) && format!("{a:?}").matches("Var { idx: 1").count() == 1 && matches!(*a[1], Term::Var { idx: 0, .. }))
                    .then(|| ap(sub, &[&a[1], &a[0]]))
            }),
        ),
        ("the end of a later loop for that of an earlier one", "rounds", number(6, 7)),
        ("the function behind a variable with its name", "hides", number(3, 2)),
        ("two calls in a group exchanged", "here", node(0, exchanged)),
        ("the short name of another member", "Q.Rank.near", other("Q.Rank.le", "Q.Rank.lt")),
        ("another function of an instance", "direct", other("Q.Rank.lt", "Q.Rank.le")),
        (
            "the arguments of such a function exchanged",
            "direct",
            node(0, |t| {
                let (head, a) = args_of(t);
                let [first @ .., x, y, p, q] = &a[..] else { return None };
                let new: Vec<&TermRef> = first.iter().chain([y, x, p, q]).collect();
                is(&head, "Q.Rank.near").then(|| ap("Q.Rank.near", &new))
            }),
        ),
        // What no person has written.
        ("the default of an interface", "Size.twice.default", number(2, 3)),
        ("an instance that does not take the default", "P.Size.twice", other("Size.twice.default", "Size.size.default")),
        ("a derived equality of other fields", "P.eq", arm(1, "p", |t| variable(0, -1)(t))),
        ("a derived equality without its last field", "P.eq", arm(0, "true", |_| gl("true"))),
        ("a derived order the other way round", "P.std.Ord.le", arms(0, 0, 1)),
        ("a derived order of other fields", "P.std.Ord.le", arm(1, "p", |t| variable(0, -1)(t))),
        ("a derived order without its last field", "P.std.Ord.le", arm(1, "true", |_| gl("true"))),
        ("a derived order with another last answer", "P.std.Ord.le", arm(1, "false", |_| gl("false"))),
    ]
}

fn program() -> Checked {
    let mut c = Checked::library(&["builtins", "std", "operators", "eq", "option", "vec"]);
    c.globals.set_overflow(u32::try_from(c.texts.len()).expect("few files"), Overflow::Trap);
    c.add(PROGRAM, false);
    c
}

/// What stands in the arm `ctor` of the match `t`, if that is a `let`, without the match.
fn behind(t: &TermRef, ctor: &str) -> Option<TermRef> {
    let Term::Match { arms, eq_name, .. } = &**t else { return None };
    let arm = arms.iter().find(|a| *a.ctor == *ctor)?;
    matches!(*arm.body, Term::Let { .. }).then(|| moved(&arm.body, -i64::from(eq_name.is_some())))
}

/// What the comparison says of `d` in place of the declaration that was checked.
fn said(c: &Checked, s: &Statements, d: &Decl) -> Vec<String> {
    match s.compare(d, &|n| c.env.decl(n)) {
        Ok(unsure) => unsure.iter().map(|u| format!("not compared: `{}`: {}", u.name, u.what)).collect(),
        Err(wrong) => wrong.iter().map(|d| format!("{}: {}", d.code, d.message)).collect(),
    }
}

#[test]
fn each_fault_of_a_body_is_told_of() {
    vow_kernel::with_big_stack(|| {
        let c = program();
        let mut s = Statements::default();
        for (file, text) in (0..).zip(&c.texts) {
            s.read(file, text);
        }
        c.derived.iter().for_each(|(span, text)| s.read_derived(*span, text));
        s.overflows(u32::try_from(c.texts.len() - 1).expect("few files"), Overflow::Trap);
        let all = c.names.iter().chain(&c.members).filter_map(|n| c.env.decl(n));
        let mut bad: Vec<String> = all.flat_map(|d| said(&c, &s, d)).map(|m| format!("without a fault: {m}")).collect();
        let faults = faults();
        assert!(faults.len() >= 103, "{}", faults.len());
        for (what, of, fault) in &faults {
            let d = c.env.decl(of).unwrap_or_else(|| panic!("`{of}`"));
            let new = fault(&body(d));
            if format!("{new:?}") == format!("{:?}", body(d)) {
                bad.push(format!("{what}, `{of}`: nothing was changed"));
                continue;
            }
            let said = said(&c, &s, &with_body(d, new));
            println!("{what}, `{of}`: {}", said.join("; "));
            if !said.iter().any(|m| m.starts_with("E4109: the checked body")) {
                bad.push(format!("{what}, `{of}`: {said:?}"));
            }
        }
        assert!(bad.is_empty(), "{} of {}:\n{}", bad.len(), faults.len(), bad.join("\n"));
    });
}
