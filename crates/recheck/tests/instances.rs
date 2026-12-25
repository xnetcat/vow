//! Instances of interfaces (docs/LANGUAGE.md 5.12) as the second checker and the second reader have them: the function
//! of another type is never accepted where a type has its own, however the checked terms came about, and what a nested
//! type takes does not double with each level.

mod common;

use common::terms::*;
use common::{read, repo, std_sources};
use vow_core::{Decl, MemberOf, Span, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::statement::Statements;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// Instances that no type tells apart: `size` and `twice` do not mention `T`.
const SIZES: &str =
    "interface Size(T: Own) { fn size(u: Unit) -> i64; law small(u: Unit) -> size(u) <= 9; fn twice(u: Unit) -> i64 { size(u) + size(u) } }
type A { a }
type B { b }
type P(X: Own, Y: Own) : Own { p(x: X, y: Y) }
instance Size(A) { fn size(u) { 1 } }
instance Size(B) { fn size(u) { 2 } }
instance Size(i64) { fn size(u) { 3 } }
instance Size(P(X: Own, Y: Own)) where X: Size, Y: Size {
  fn size(u) { if Size.size(X, u) <= Size.size(Y, u) { Size.size(X, u) } else { Size.size(Y, u) } }
  law small(u) { Size.small(X, u); Size.small(Y, u); auto }
}
fn sized(ghost T: Own, ref x: T) -> i64 where T: Size { Size.size(T, Unit.unit) + Size.twice(T, Unit.unit) }
fn cond(x: A) -> i64 where sized(x) == 3 { sized(x) }
fn both(ghost T: Own, ghost U: Own, ref x: T, ref y: U) -> i64 where T: Size, U: Size, sized(x) <= sized(y) { sized(y) }
fn same(ghost T: Own, ref x: T) -> Eq(i64, sized(x), sized(x)) where T: Size { refl(i64, sized(x)) }
fn deep(ref x: P(P(A, B), i64), y: B) -> i64 where sized(x) <= sized(y) { sized(x) + sized(y) }
fn direct(u: Unit) -> Eq(i64, Size.size(B, u), Size.size(B, u)) { refl(i64, Size.size(B, u)) }
";

struct Program {
    texts: Vec<String>,
    env: Env,
    decls: Vec<Decl>,
    /// Where those of the program itself start.
    own: usize,
}

fn program(text: &str) -> Program {
    let mut sources = std_sources();
    sources.push((text.to_string(), false));
    let (mut globals, mut env, mut decls, mut own) = (Globals::with_builtins(), Env::new(), Vec::new(), 0);
    for (i, (src, allow_builtin)) in sources.iter().enumerate() {
        own = decls.len();
        let file = u32::try_from(i).expect("few files");
        let parsed = parse_file(&mut globals, file, src, &ParseOptions { allow_builtin: *allow_builtin, visible: None });
        for d in parsed.unwrap_or_else(|e| panic!("{e:?}\n{src}")) {
            decls.push(env.check_decl(&d).unwrap_or_else(|e| panic!("{e:?}")));
        }
    }
    Program { texts: sources.into_iter().map(|s| s.0).collect(), env, decls, own }
}

/// The type and the member whose function `name` is, by the declarations.
fn member_of(p: &Program, name: &str) -> Option<MemberOf> {
    p.decls.iter().flat_map(|d| d.fns()).find(|f| *f.name == *name)?.member.clone()
}

fn spine(t: &TermRef) -> (TermRef, Vec<TermRef>) {
    let (mut head, mut args) = (t.clone(), Vec::new());
    while let Term::App { fun, arg, .. } = &*head.clone() {
        args.push(arg.clone());
        head = fun.clone();
    }
    args.reverse();
    (head, args)
}

/// Whether a parameter with this name stands for a member.
fn is_hidden(name: &str) -> bool {
    name.contains('.') && !name.starts_with('%')
}

/// `t` with the `n`-th thing that comes from an instance replaced by that of `other`, another one of the same interface;
/// `None` when there are fewer. `arguments` are the ones that a function gets for a `where`, the others are calls.
fn swapped(p: &Program, t: &TermRef, n: &mut usize, by: &dyn Fn(&MemberOf) -> Option<TermRef>, arguments: bool) -> Option<TermRef> {
    let (head, args) = spine(t);
    if let Term::Global { name, .. } = &*head {
        let hidden: Vec<bool> = p
            .decls
            .iter()
            .flat_map(|d| d.fns())
            .find(|f| f.name == *name)
            .map(|f| f.params.iter().map(|p| is_hidden(&p.name)).collect())
            .unwrap_or_default();
        for (i, a) in args.iter().enumerate() {
            let (inner, _) = spine(&match &**a {
                Term::Field { scrut, .. } => scrut.clone(),
                Term::Lam { .. } => {
                    let mut b = a.clone();
                    while let Term::Lam { body, .. } = &*b.clone() {
                        b = body.clone();
                    }
                    b
                }
                _ => a.clone(),
            });
            let own = match &*inner {
                Term::Global { name, .. } => member_of(p, name),
                _ => None,
            };
            if let (true, true, Some(m)) = (arguments, hidden.get(i).copied().unwrap_or(false), own) {
                if let Some(other) = by(&m) {
                    if *n == 0 {
                        let mut args = args.clone();
                        args[i] = other;
                        return Some(app(head.clone(), &args));
                    }
                    *n -= 1;
                }
            }
        }
        if let (false, Some(other)) = (arguments, member_of(p, name).and_then(|m| by(&m))) {
            // The function itself, with the arguments that are its own.
            let first = hidden.iter().zip(&args).rposition(|(h, _)| *h).map_or(0, |i| i + 1);
            if *n == 0 {
                return Some(app(other, &args[first..]));
            }
            *n -= 1;
        }
    }
    // The names behind a law in short are compared by the second checker: see `a_law_in_short_is_checked`.
    if matches!(&**t, Term::Field { .. }) {
        return None;
    }
    let mut inside = children(t);
    for c in &mut inside {
        if let Some(new) = swapped(p, c, n, by, arguments) {
            *c = new;
            return Some(with_children(t, inside));
        }
    }
    None
}

/// `d` with a new `n`-th swap in its statement or in its body.
fn swap(p: &Program, d: &Decl, n: usize, by: &dyn Fn(&MemberOf) -> Option<TermRef>, arguments: bool, in_body: bool) -> Option<Decl> {
    let Decl::Fn(f) = d else { return None };
    let (mut f, mut n) = (f.clone(), n);
    let mut done = false;
    let mut go = |t: &mut TermRef| {
        if let (false, Some(new)) = (done, swapped(p, t, &mut n, by, arguments)) {
            *t = new;
            done = true;
        }
    };
    if in_body {
        go(&mut f.body);
    } else {
        f.params.iter_mut().for_each(|p| go(&mut p.ty));
        go(&mut f.ret);
    }
    done.then_some(Decl::Fn(f))
}

/// What the second reader says of `d` instead of the declaration of the program.
fn compared(p: &Program, statements: &Statements, d: &Decl) -> Result<usize, String> {
    let declared = |n: &str| p.env.decl(n);
    statements.compare(d, &declared).map(|unsure| unsure.len()).map_err(|ds| ds[0].message.clone())
}

fn swaps(text: &str) -> [usize; 4] {
    let p = program(text);
    let mut statements = Statements::default();
    for (file, text) in (0..).zip(&p.texts) {
        statements.read(file, text);
    }
    let instances: Vec<(MemberOf, usize)> = p
        .decls
        .iter()
        .flat_map(|d| d.fns())
        .filter_map(|f| Some((f.member.clone()?, f.params.iter().filter(|p| is_hidden(&p.name)).count())))
        .collect();
    let types: Vec<&MemberOf> = instances.iter().filter(|(_, hidden)| *hidden == 0).map(|(m, _)| m).collect();
    let mut rc = Rechecker::new();
    let mut made = [0; 4];
    for (i, d) in p.decls.iter().enumerate() {
        if i >= p.own {
            assert_eq!(compared(&p, &statements, d), Ok(0), "{}", d.name());
            for of in types.iter().map(|m| &m.of).collect::<std::collections::BTreeSet<_>>() {
                let by = |m: &MemberOf| {
                    let has = m.of != *of && types.iter().any(|o| o.of == *of && o.member == m.member);
                    has.then(|| gl(&format!("{of}.{}", m.member)))
                };
                for (kind, (arguments, in_body)) in [(true, false), (true, true), (false, false), (false, true)].into_iter().enumerate() {
                    for n in 0.. {
                        let Some(other) = swap(&p, d, n, &by, arguments, in_body) else { break };
                        made[kind] += 1;
                        let what =
                            format!("`{}`, swap {n} for that of `{of}`, arguments: {arguments}, body: {in_body}\n{other:?}", d.name());
                        // The statement is compared with the text.
                        if !in_body {
                            assert!(compared(&p, &statements, &other).is_err(), "the second reader accepts {what}");
                        }
                        // What a function gets for a `where` is that of the type before it.
                        if arguments {
                            assert!(rc.clone().add(&other).is_err(), "the second checker accepts {what}");
                        }
                    }
                }
            }
        }
        rc.add(d).unwrap_or_else(|e| panic!("{}: {e:?}", d.name()));
    }
    made
}

/// Every instance in what was checked, replaced by each other one of the same interface.
#[test]
fn no_instance_stands_for_another() {
    let (sizes, program) =
        vow_kernel::with_big_stack(|| (swaps(SIZES), swaps(&read(&repo().join("crates/cli/tests/programs/interfaces.vow")))));
    println!("{sizes:?} {program:?}");
    assert!(sizes.iter().all(|n| *n >= 4), "{sizes:?}");
    assert!(program[1] >= 10, "{program:?}");
}

/// The laws of a nested type are written in short, and only what they really stand for is accepted.
#[test]
fn a_law_in_short_is_checked() {
    vow_kernel::with_big_stack(|| {
        let p = program(&format!("{SIZES}fn use(ref x: P(P(A, B), i64)) -> i64 {{ sized(x) }}\n"));
        let (last, before) = p.decls.split_last().expect("some");
        let mut rc = Rechecker::new();
        before.iter().for_each(|d| rc.add(d).expect("the program is right"));
        rc.clone().add(last).expect("it is right");
        let mut env = Env::new();
        before.iter().for_each(|d| env.check_decl(d).map(drop).expect("the program is right"));
        // What can be wrong with `P.Size.small(P(A, B), i64, _, names..)` and the word behind it.
        type Change = (&'static str, fn(&str, Vec<TermRef>) -> (&'static str, &'static str, Vec<TermRef>));
        let changes: [Change; 7] = [
            ("nothing", |_, a| ("P.Size.small", "Size.small", a)),
            ("a name is missing", |_, mut a| {
                a.pop();
                ("P.Size.small", "Size.small", a)
            }),
            ("a name too many", |_, mut a| {
                a.push(gl("sized"));
                ("P.Size.small", "Size.small", a)
            }),
            ("names in another order", |_, mut a| {
                let n = a.len();
                a.swap(n - 1, n - 2);
                ("P.Size.small", "Size.small", a)
            }),
            ("another type", |_, mut a| {
                a[1] = gl("B");
                ("P.Size.small", "Size.small", a)
            }),
            ("another member", |_, a| ("P.Size.small", "Size.size", a)),
            ("the law of another type", |_, a| ("A.Size.small", "Size.small", a)),
        ];
        for (what, change) in changes {
            let mut found = 0;
            let new = map_terms(last, &mut |t| {
                rewrite(t, &mut |x| {
                    let Term::Field { scrut, field, span } = &**x else { return None };
                    let (_, args) = spine(scrut);
                    found += 1;
                    let (name, member, args) = change(field, args);
                    Some(mk(Term::Field { scrut: app(gl(name), &args), field: member.into(), span: *span }))
                })
            });
            assert!(found > 0, "{what}: there is no law in short");
            assert_eq!(rc.clone().add(&new).is_ok(), what == "nothing", "the second checker, {what}: {new:?}");
            let kernel = env.clone().check_decl(&new);
            // The first checker writes the names itself.
            if !what.contains("name") {
                assert_eq!(kernel.is_ok(), what == "nothing", "the kernel, {what}: {kernel:?}");
            }
        }
    });
}

/// What was checked can be taken over without a check, as the proof cache does, also with a law in short. Anything that is
/// not elaborated is refused in every place, by the check of the second checker and by both ways to take something over.
#[test]
fn nothing_that_is_not_elaborated_is_taken() {
    vow_kernel::with_big_stack(|| {
        let use_it = "fn use(ref x: P(P(A, B), i64)) -> i64 { sized(x) }\n";
        let (mut tried, mut laws) = (0, 0);
        for (text, plant) in [(format!("{SIZES}{use_it}"), true), (nested(3), false)] {
            let p = program(&text);
            let (mut env, mut rc) = (Env::new(), Rechecker::new());
            for (i, d) in p.decls.iter().enumerate() {
                let mut nodes = 0;
                map_terms(d, &mut |t| {
                    nodes += size(t);
                    t.clone()
                });
                for n in (0..nodes).filter(|_| plant && i >= p.own) {
                    let field = |scrut: TermRef, field: &str| mk(Term::Field { scrut, field: field.into(), span: Span::NONE });
                    let left_out = || mk(Term::LeftOut { span: Span::NONE });
                    let others: [&dyn Fn(&TermRef) -> TermRef; 6] = [
                        &|_| mk(Term::Hole { span: Span::NONE }),
                        &|_| left_out(),
                        &|_| field(left_out(), "Size.size"),
                        &|t| field(t.clone(), "x"),
                        &|t| field(app(t.clone(), &[left_out(), t.clone()]), "Size.size"),
                        &|t| mk(Term::ByType { form: vow_core::Form::Equal, args: [t.clone(), t.clone()], span: Span::NONE }),
                    ];
                    for (which, other) in others.iter().enumerate() {
                        let (mut left, mut same) = (Some(n), false);
                        let new = map_terms(d, &mut |t| {
                            let here = size(t);
                            match left {
                                Some(at) if at < here => {
                                    left = None;
                                    replace_nth(t, at, &mut |x| {
                                        same = which == 1 && matches!(**x, Term::LeftOut { .. });
                                        // `Size.size` of a type, with all its parts, is what a law in short looks like.
                                        same |= which == 4 && matches!(&**x, Term::Global { name, .. } if member_of(&p, name).is_some());
                                        other(x)
                                    })
                                }
                                _ => {
                                    left = left.map(|at| at - here);
                                    t.clone()
                                }
                            }
                        });
                        if same {
                            continue;
                        }
                        tried += 1;
                        let at = || format!("{}, node {n}, change {which}: {new:?}", d.name());
                        assert!(env.assume_decl(&new).is_err(), "the kernel took {}", at());
                        assert!(rc.assume(&new).is_err(), "the second checker took {}", at());
                        assert!(rc.add(&new).is_err(), "the second checker accepted {}", at());
                    }
                }
                map_terms(d, &mut |t| {
                    rewrite(t, &mut |x| {
                        laws += usize::from(matches!(**x, Term::Field { .. }));
                        None
                    })
                });
                env.assume_decl(d).unwrap_or_else(|e| panic!("the kernel does not take back {}: {e:?}", d.name()));
                rc.assume(d).unwrap_or_else(|e| panic!("the second checker does not take back {}: {e:?}", d.name()));
            }
        }
        assert!(tried > 2_000 && laws > 5, "{tried} changes, {laws} laws in short");
    });
}

/// A law in short is a proof that nobody runs: where something runs, the call itself has to stand.
#[test]
fn a_law_in_short_does_not_run() {
    vow_kernel::with_big_stack(|| {
        let text = format!(
            "{SIZES}fn use(ref x: P(A, B)) -> i64 {{ sized(x) }}
fn proof(u: Unit) -> Size.size(P(A, B), u) <= 9 {{ Size.small(P(A, B), u) }}
fn one(u: Unit, ghost h: Size.size(P(A, B), u) <= 9) -> i64 {{ 1 }}
fn hidden(u: Unit) -> i64 {{ one(u, Size.small(P(A, B), u)) }}\n"
        );
        let p = program(&text);
        let find = |name: &str| p.decls.iter().position(|d| &**d.name() == name).expect("it is there");
        let mut short = None;
        rewrite(&body(&p.decls[find("use")]), &mut |x| {
            if matches!(**x, Term::Field { .. }) {
                short = Some(x.clone());
            }
            None
        });
        let short = short.expect("a law in short");
        let (proof, hidden) = (find("proof"), find("hidden"));
        let (mut env, mut rc) = (Env::new(), Rechecker::new());
        for d in p.decls.iter().filter(|d| !["proof", "hidden"].contains(&&**d.name())) {
            env.assume_decl(d).expect("it was checked");
            rc.assume(d).expect("it was checked");
        }
        for (i, right) in [(proof, false), (hidden, true)] {
            let d = &p.decls[i];
            let mut found = 0;
            let new = with_body(
                d,
                rewrite(&body(d), &mut |x| {
                    let (head, args) = spine(x);
                    matches!(&*head, Term::Global { name, .. } if &**name == "P.Size.small").then(|| {
                        found += 1;
                        app(short.clone(), &args[args.len() - 1..])
                    })
                }),
            );
            assert!(found > 0, "{}", d.name());
            assert_eq!(env.clone().check_decl(&new).is_ok(), right, "the kernel, {}", d.name());
            assert_eq!(rc.clone().add(&new).is_ok(), right, "the second checker, {}", d.name());
        }
    });
}

/// A law is remembered with the values around it: the same variables with the same types can stand for other values.
#[test]
fn a_law_is_remembered_with_its_scope() {
    vow_kernel::with_big_stack(|| {
        // The kernel accepts it here, the second checker below.
        let p = program(
            "interface I(T: Own) { fn v(ref a: T) -> i64; law same(a: T, b: T) -> v(a) == v(b); }
type D(n: i64) { d(v: i64, h: v == n) }
instance I(D(n: i64)) { fn v(a) { a.v } law same(a, b) { ghost let x = a.h; ghost let y = b.h; auto } }
type B(T: Type, n: i64) { b(x: T, k: i64, h: k == n) }
instance I(B(T: Type, n: i64)) where T: I { fn v(a) { a.k } law same(a, b) { ghost let x = a.h; ghost let y = b.h; auto } }
fn use(ghost T: Type, ghost a: T, ghost b: T) -> I.v(a) == I.v(b) where T: I { I.same(a, b) }
fn up(n: i64) -> i64 decreases 0 { n + 1 }
fn dn(n: i64) -> i64 decreases 0 { n - 1 }
fn t(x: i64, c: Bool, ghost p: B(D(1), up(x)), ghost q: B(D(1), dn(x))) -> Unit {
  if c { let n = up(x); let y = x; ghost let h: p.k == p.k = use(B(D(1), n), p, p); Unit.unit }
  else { let n = dn(x); let y = x; ghost let h: q.k == q.k = use(B(D(1), n), q, q); Unit.unit }
}\n",
        );
        let mut rc = Rechecker::new();
        for d in &p.decls {
            rc.add(d).unwrap_or_else(|e| panic!("the second checker refuses {}: {e:?}", d.name()));
        }
    });
}

/// A function is the one of an instance because its declaration says so, and not by its name.
#[test]
fn only_the_record_makes_an_instance() {
    vow_kernel::with_big_stack(|| {
        let p = program(SIZES);
        let without = |d: &Decl| match d {
            Decl::Fn(f) if &*f.name == "B.Size.size" => Decl::Fn(vow_core::FnDecl { member: None, ..f.clone() }),
            _ => d.clone(),
        };
        let of_a = |d: &Decl| match d {
            Decl::Fn(f) if &*f.name == "B.Size.size" => {
                Decl::Fn(vow_core::FnDecl { member: Some(MemberOf { of: "A".into(), member: "Size.size".into() }), ..f.clone() })
            }
            _ => d.clone(),
        };
        let mut statements = Statements::default();
        for (file, text) in (0..).zip(&p.texts) {
            statements.read(file, text);
        }
        // Without a record it is a function given by hand, which only the call for a nested type cannot have.
        for (change, first) in [(&without as &dyn Fn(&Decl) -> Decl, "deep"), (&of_a, "B.Size.twice")] {
            let refused = |add: &mut dyn FnMut(&Decl) -> bool| p.decls.iter().map(change).find(|d| !add(d)).map(|d| d.name().to_string());
            let mut rc = Rechecker::new();
            let mut env = Env::new();
            assert_eq!(refused(&mut |d| rc.add(d).is_ok()).as_deref(), Some(first), "the second checker");
            assert_eq!(refused(&mut |d| env.check_decl(d).is_ok()).as_deref(), Some(first), "the kernel");
            let of_b = p.decls.iter().find(|d| &**d.name() == "B.Size.size").map(change).expect("the function");
            assert!(compared(&p, &statements, &of_b).is_err(), "the second reader");
        }
        // Nor can any other function say that it is one.
        let sized = p.decls.iter().find(|d| &**d.name() == "sized").expect("the function");
        let Decl::Fn(f) = sized else { panic!("a function") };
        let of_a = Some(MemberOf { of: "A".into(), member: "Size.size".into() });
        assert!(compared(&p, &statements, &Decl::Fn(vow_core::FnDecl { member: of_a, ..f.clone() })).is_err());
    });
}

/// `P(i64, P(i64, ..))` with so many types in each other.
fn nested(levels: usize) -> String {
    let (mut ty, mut value) = ("i64".to_string(), "1".to_string());
    for _ in 0..levels {
        (ty, value) = (format!("P(i64, {ty})"), format!("P.p(1, {value})"));
    }
    format!(
        "interface Rank(T: Own) {{ fn le(ref a: T, ref b: T) -> Bool; law refl(a: T) -> le(a, a); law tot(a: T, b: T) -> le(a, b) || le(b, a); }}
type P(A: Type, B: Type) {{ p(a: A, b: B) }}
instance Rank(i64) {{ fn le(p, q) {{ p <= q }} }}
instance Rank(P(A: Type, B: Type)) where A: Rank, B: Rank {{
  fn le(p, q) {{ if Rank.le(p.a, q.a) {{ if Rank.le(q.a, p.a) {{ Rank.le(p.b, q.b) }} else {{ true }} }} else {{ false }} }}
  law refl(x) {{ Rank.refl(x.a); Rank.refl(x.b); auto }}
  law tot(p, q) {{ Rank.tot(p.a, q.a); Rank.tot(p.b, q.b); Rank.refl(p.a); auto }}
}}
fn least(ghost T: Type, a: T, b: T) -> T where T: Rank {{ if Rank.le(a, b) {{ a }} else {{ b }} }}
fn nested(x: {ty}) -> {ty} {{ least(x, {value}) }}
"
    )
}

/// The work for a nested type with laws in steps and not in seconds. It doubled with each level; now 24 levels are within what a
/// declaration may take, and twice the depth is never more than 32 times the steps.
#[test]
fn the_depth_of_a_type_does_not_double_the_work() {
    let steps = |levels: usize| {
        vow_kernel::with_big_stack(move || {
            let p = program(&nested(levels));
            let kernel = p.env.steps();
            let mut rc = Rechecker::new();
            p.decls.iter().for_each(|d| rc.add(d).unwrap_or_else(|e| panic!("{levels} levels, {}: {e:?}", d.name())));
            (kernel, rc.steps())
        })
    };
    let (six, twelve, more) = (steps(6), steps(12), steps(24));
    println!("steps of the kernel and of the second checker: {six:?}, {twelve:?}, {more:?}");
    for (which, [a, b, c], limit) in
        [("the kernel", [six.0, twelve.0, more.0], 20_000_000), ("the second checker", [six.1, twelve.1, more.1], vow_recheck::FUEL)]
    {
        assert!(c < limit / 10 * 9, "{which} takes {c} steps for 24 levels");
        assert!(b < 32 * a && c < 32 * b, "{which}: {a}, {b}, {c}");
    }
}

/// What is shared between the terms of a deep type has to be the same term, or a walk over all of it would not end.
#[test]
fn the_terms_of_a_deep_type_are_small() {
    let size = |levels: usize| {
        vow_kernel::with_big_stack(move || {
            let p = program(&nested(levels));
            size(&body(p.decls.last().expect("one")))
        })
    };
    let (a, b) = (size(8), size(16));
    assert!(b < 16 * a, "{a} and {b} parts");
}
