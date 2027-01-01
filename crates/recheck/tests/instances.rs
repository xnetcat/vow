//! Instances of interfaces (docs/LANGUAGE.md 5.14) as the second checker and the second reader have them: the function
//! of another type is never accepted where a type has its own, however the checked terms came about, and what a nested
//! type takes does not double with each level.

mod common;

use common::terms::*;
use common::{read, repo, std_sources};
use vow_core::{Decl, MemberOf, Mult, Span, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::statement::Statements;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, parse_file_expanding, Globals, ParseOptions};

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
            for of in types.iter().filter_map(|m| m.of.as_ref()).collect::<std::collections::BTreeSet<_>>() {
                let by = |m: &MemberOf| {
                    let has = m.of.as_ref() != Some(of) && types.iter().any(|o| o.of.as_ref() == Some(of) && o.member == m.member);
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
        assert!(tried > 2_000 && laws >= 5, "{tried} changes, {laws} laws in short");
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
instance I(B(T: Type, n: i64)) where T: I { fn v(a) { a.k } law same(a, b) { I.same(a.x, b.x); ghost let x = a.h; ghost let y = b.h; auto } }
fn use(ghost T: Type, ghost a: T, ghost b: T) -> I.v(a) == I.v(b) where T: I { I.same(a, b) }
fn up(n: i64) -> i64 decreases 0 { n + 1 }
fn dn(n: i64) -> i64 decreases 0 { n - 1 }
fn t(x: i64, c: Bool, ghost p: B(D(1), up(x)), ghost q: B(D(1), dn(x))) -> Unit {
  if c { let n = up(x); let y = x; ghost let h: p.k == p.k = use(B(D(1), n), p, p); Unit.unit }
  else { let n = dn(x); let y = x; ghost let h: q.k == q.k = use(B(D(1), n), q, q); Unit.unit }
}
fn both(x: i64, ghost p: B(D(1), up(x)), ghost q: B(D(1), dn(x)), ghost a: p.k == p.k, ghost b: q.k == q.k) -> Unit { Unit.unit }
fn arguments(x: i64, ghost p: B(D(1), up(x)), ghost q: B(D(1), dn(x))) -> Unit {
  both(x, p, q, { let n = up(x); use(B(D(1), n), p, p) }, { let n = dn(x); use(B(D(1), n), q, q) })
}
fn deeper(x: i64) -> Unit {
  ghost let f: (ghost n: i64, ghost p: B(D(1), n)) -> p.k == p.k = fn(ghost n: i64, ghost p: B(D(1), n)) => use(B(D(1), n), p, p);
  ghost let g: (ghost n: i64, ghost p: B(D(1), n)) -> p.k == p.k = fn(ghost n: i64, ghost p: B(D(1), n)) => use(B(D(1), n), p, p);
  Unit.unit
}\n",
        );
        let mut rc = Rechecker::new();
        for d in &p.decls {
            rc.add(d).unwrap_or_else(|e| panic!("the second checker refuses {}: {e:?}", d.name()));
        }
        // Each of the six stands among other variables.
        let mut laws = 0;
        for d in &p.decls {
            map_terms(d, &mut |t| {
                rewrite(t, &mut |x| {
                    laws += usize::from(matches!(**x, Term::Field { .. }));
                    None
                })
            });
        }
        assert_eq!(laws, 6);
    });
}

/// The answers of both checkers on `d` behind the declarations `before`, which were checked: the first and the second.
fn accepted(before: &[Decl], d: &Decl) -> (bool, bool) {
    let (mut env, mut rc) = (Env::new(), Rechecker::new());
    for b in before {
        env.assume_decl(b).unwrap_or_else(|e| panic!("{}: {e:?}", b.name()));
        rc.assume(b).unwrap_or_else(|e| panic!("{}: {e:?}", b.name()));
    }
    (env.check_decl(d).is_ok(), rc.add(d).is_ok())
}

/// `t` with `f` of the arguments in the last call of `name` that is found in it.
fn with_arguments(t: &TermRef, name: &str, f: &dyn Fn(&mut Vec<TermRef>)) -> TermRef {
    let mut found = 0;
    let new = rewrite(t, &mut |x| {
        let (head, mut args) = spine(x);
        let is = matches!(&*head, Term::Global { name: n, .. } if **n == *name) && !args.is_empty();
        is.then(|| {
            found += 1;
            f(&mut args);
            app(head, &args)
        })
    });
    assert!(found > 0, "no call of {name} in {t:?}");
    new
}

/// Two calls of the same member are equal when their arguments are, and for no other reason: else `true` is `false`.
#[test]
fn equal_members_have_equal_arguments() {
    vow_kernel::with_big_stack(|| {
        let p = program(
            "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; }
type O { n, s }
instance Rank(O) { fn le(a, b) { match a { n => true, s => match b { n => false, s => true } } } }
fn swap(a: O, b: O) -> Eq(Bool, Rank.le(a, b), Rank.le(a, b)) { refl(Bool, Rank.le(a, b)) }\n",
        );
        let (swap, before) = p.decls.split_last().expect("some");
        assert_eq!(accepted(before, swap), (true, true));
        let Decl::Fn(f) = swap else { panic!("a function") };
        let Term::Eq { ty, lhs, rhs, span } = &*f.ret else { panic!("an equation") };
        let rhs = with_arguments(rhs, "O.Rank.le", &|args| args.reverse());
        let ret = mk(Term::Eq { ty: ty.clone(), lhs: lhs.clone(), rhs, span: *span });
        assert_eq!(accepted(before, &Decl::Fn(vow_core::FnDecl { ret, ..f.clone() })), (false, false));
    });
}

/// The function of an instance for a type with parameters is the one for these parameters only, also where its type is the same.
#[test]
fn the_instance_for_other_parameters_is_another() {
    vow_kernel::with_big_stack(|| {
        let p = program(&format!("{SIZES}fn use(ref x: P(A, B)) -> i64 {{ sized(x) }}\n"));
        let (last, before) = p.decls.split_last().expect("some");
        assert_eq!(accepted(before, last), (true, true));
        // `P(B, A)` with all that belongs to it.
        let turned = with_body(
            last,
            with_arguments(&body(last), "P.Size.size", &|args| {
                let half = (args.len() - 1) / 2;
                args[..2 * half].rotate_left(half);
            }),
        );
        assert_eq!(accepted(before, &turned), (false, false), "{turned:?}");
    });
}

/// `P.Size.small(A, B)` in short, as a call of `sized` gets it, for the types `of` instead of `A` and `B`.
fn law_of(p: &Program, of: &[&str]) -> TermRef {
    let mut found = None;
    let user = p.decls.iter().find(|d| &**d.name() == "use").expect("it is there");
    rewrite(&body(user), &mut |x| {
        if let Term::Field { scrut, field, span } = &**x {
            let (head, mut args) = spine(scrut);
            of.iter().enumerate().for_each(|(i, t)| args[i] = gl(t));
            found = Some(mk(Term::Field { scrut: app(head, &args), field: field.clone(), span: *span }));
        }
        None
    });
    found.expect("a law in short")
}

/// Only the record of a function says that a law in short can stand for it.
#[test]
fn a_law_in_short_is_that_of_an_instance() {
    vow_kernel::with_big_stack(|| {
        let p = program(&format!(
            "{SIZES}fn use(ref x: P(A, B)) -> i64 {{ sized(x) }}
fn one(u: Unit, ghost h: Size.size(P(A, B), u) <= 9) -> i64 {{ 1 }}
fn hidden(u: Unit) -> i64 {{ one(u, Size.small(P(A, B), u)) }}\n"
        ));
        let short = law_of(&p, &["A", "B"]);
        let (last, before) = p.decls.split_last().expect("some");
        let new = with_body(
            last,
            rewrite(&body(last), &mut |x| {
                let (head, args) = spine(x);
                matches!(&*head, Term::Global { name, .. } if &**name == "P.Size.small")
                    .then(|| app(short.clone(), &args[args.len() - 1..]))
            }),
        );
        let before: Vec<Decl> = before.iter().filter(|d| &**d.name() != "use").cloned().collect();
        assert_eq!(accepted(&before, &new), (true, true));
        let without = |d: &Decl| match d {
            Decl::Fn(f) if &*f.name == "P.Size.small" => Decl::Fn(vow_core::FnDecl { member: None, ..f.clone() }),
            _ => d.clone(),
        };
        let before: Vec<Decl> = before.iter().map(without).filter(|d| &**d.name() != "deep").collect();
        assert_eq!(accepted(&before, &new), (false, false));
    });
}

/// Laws of two types are two proofs, also when they say the same.
#[test]
fn laws_of_two_types_are_not_the_same() {
    vow_kernel::with_big_stack(|| {
        let p = program(
            "interface I(T: Own) { fn n(u: Unit) -> i64; law l(u: Unit) -> 0 <= 1; }
type A { a }
type B { b }
type P(X: Own, Y: Own) : Own { p(x: X, y: Y) }
instance I(A) { fn n(u) { 1 } }
instance I(B) { fn n(u) { 1 } }
instance I(P(X: Own, Y: Own)) where X: I, Y: I { fn n(u) { 1 } law l(u) { I.l(X, u); I.l(Y, u) } }
fn asks(ghost T: Own, ref x: T) -> i64 where T: I { 1 }
fn use(ref x: P(A, B)) -> i64 { asks(x) }
fn same(u: Unit) -> Eq((ghost u: Unit) -> 0 <= 1, fn(ghost u: Unit) => auto, fn(ghost u: Unit) => auto) { refl((ghost u: Unit) -> 0 <= 1, fn(ghost u: Unit) => auto) }\n",
        );
        let (same, before) = p.decls.split_last().expect("some");
        let Decl::Fn(f) = same else { panic!("a function") };
        let Term::Eq { ty, .. } = &*f.ret else { panic!("an equation") };
        for (other, right) in [(["A", "B"], true), (["B", "A"], false)] {
            let (lhs, rhs, span) = (law_of(&p, &["A", "B"]), law_of(&p, &other), Span::NONE);
            let ret = mk(Term::Eq { ty: ty.clone(), lhs: lhs.clone(), rhs, span });
            let body = mk(Term::Refl { ty: ty.clone(), val: lhs, span });
            let d = Decl::Fn(vow_core::FnDecl { ret, body, ..f.clone() });
            assert_eq!(accepted(before, &d), (right, right), "{other:?}");
        }
    });
}

/// Which instance a function belongs to is a part of what it is: what was proved with it does not hold for another one.
#[test]
fn the_record_is_in_the_hash() {
    let p = program(SIZES);
    let hash = |d: &Decl| vow_kernel::decl_hash(d, &|_| Some([0; 32]));
    let d = p.decls.iter().find(|d| &**d.name() == "B.Size.size").expect("the function");
    let Decl::Fn(f) = d else { panic!("a function") };
    let record = |of: Option<&str>, member: &str| Some(MemberOf { of: of.map(Into::into), member: member.into() });
    let records =
        [None, record(None, "Size.size"), record(Some(""), "Size.size"), record(Some("A"), "Size.size"), record(Some("B"), "Size.twice")];
    let mut all: Vec<_> = records.into_iter().map(|member| hash(&Decl::Fn(vow_core::FnDecl { member, ..f.clone() }))).collect();
    all.push(hash(d));
    assert_eq!(all.iter().collect::<std::collections::HashSet<_>>().len(), all.len());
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
                Decl::Fn(vow_core::FnDecl { member: Some(MemberOf { of: Some("A".into()), member: "Size.size".into() }), ..f.clone() })
            }
            _ => d.clone(),
        };
        let mut statements = Statements::default();
        for (file, text) in (0..).zip(&p.texts) {
            statements.read(file, text);
        }
        // Without a record the law about it, which says that it is one, has no function that it could be about. And nothing can be
        // the member of a type under the name of another.
        for (change, first) in [(&without as &dyn Fn(&Decl) -> Decl, "B.Size.small"), (&of_a, "B.Size.size")] {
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
        let of_a = Some(MemberOf { of: Some("A".into()), member: "Size.size".into() });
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

/// Each function of an instance gets the members that it uses and no others, so more of them do not multiply the work for a
/// type in a type. With all members for each, four functions were too many at eight levels.
#[test]
fn members_that_are_not_used_cost_nothing() {
    let each = |f: &dyn Fn(usize) -> String| (0..8).map(f).collect::<Vec<_>>().join(" ");
    let (mut ty, mut value) = ("i64".to_string(), "1".to_string());
    for _ in 0..24 {
        (ty, value) = (format!("P(i64, {ty})"), format!("P.p(1, {value})"));
    }
    // Member `i` of a pair is `i` of the one half and the one before `i` of the other.
    let text = format!(
        "interface R(T: Own) {{ {} {} }}
type P(A: Type, B: Type) {{ p(a: A, b: B) }}
instance R(i64) {{ {} }}
instance R(P(A: Type, B: Type)) where A: R, B: R {{ {} {} }}
fn all(ghost T: Type, a: T, b: T) -> T where T: R {{ if {} {{ a }} else {{ b }} }}
fn deep(x: {ty}) -> {ty} {{ all(x, {value}) }}\n",
        each(&|i| format!("fn f{i}(ref a: T, ref b: T) -> Bool;")),
        each(&|i| format!("law l{i}(a: T) -> f{i}(a, a);")),
        each(&|i| format!("fn f{i}(p, q) {{ p <= q }}")),
        each(&|i| format!("fn f{i}(p, q) {{ R.f{i}(p.a, q.a) && R.f{}(p.b, q.b) }}", (i + 7) % 8)),
        each(&|i| format!("law l{i}(x) {{ R.l{i}(x.a); R.l{}(x.b); auto }}", (i + 7) % 8)),
        each(&|i| format!("R.f{i}(a, b)")).replace(") R", ") && R"),
    );
    vow_kernel::with_big_stack(|| {
        let p = program(&text);
        let mut rc = Rechecker::new();
        p.decls.iter().for_each(|d| rc.add(d).unwrap_or_else(|e| panic!("{}: {e:?}", d.name())));
        println!("steps of the kernel and of the second checker: {}, {}", p.env.steps(), rc.steps());
        assert!(p.env.steps() < 15_000_000 && rc.steps() < vow_recheck::FUEL / 4 * 3);
        let hidden = |name: &str| -> Vec<String> {
            let f = p.decls.iter().flat_map(|d| d.fns()).find(|f| *f.name == *name).expect("the function");
            f.params.iter().filter(|p| is_hidden(&p.name)).map(|p| p.name.to_string()).collect()
        };
        assert_eq!(hidden("P.R.f3"), ["A.R.f3", "B.R.f2"]);
        assert_eq!(hidden("P.R.l3"), ["A.R.f3", "A.R.l3", "B.R.f2", "B.R.l2"]);
        assert_eq!(hidden("all").len(), 16);
    });
}

/// `type B(A: Own, C: Own) { k0(f0: A, f1: C), .. }` with `std.Ord` or `std.Equal` by derive.
fn wide(ctors: usize, fields: usize, interface: &str) -> String {
    let fields = |i: usize| (0..fields).map(|j| format!("f{j}: {}", ["A", "C"][(i + j) % 2])).collect::<Vec<_>>().join(", ");
    let ctors = (0..ctors).map(|i| format!("k{i}({})", fields(i))).collect::<Vec<_>>().join(", ");
    let eq = if interface == "std.Equal" { " derive (eq)" } else { "" };
    format!("type B(A: Own, C: Own) : Own {{ {ctors} }}{eq}\ninstance {interface}(B(A: Own, C: Own)) where A: {interface}, C: {interface} by derive\n")
}

/// The largest types that `by derive` takes: what the kernel accepts, the second checker has to have the steps for. With 24
/// constructors of four fields it gave up.
#[test]
fn the_largest_derived_instances_are_within_the_limits() {
    std::thread::scope(|threads| {
        for (ctors, fields, interface) in
            [(24, 4, "std.Ord"), (24, 10, "std.Ord"), (24, 10, "std.Equal"), (1, 50, "std.Ord"), (1, 50, "std.Equal")]
        {
            threads.spawn(move || {
                vow_kernel::with_big_stack(|| {
                    let p = program(&wide(ctors, fields, interface));
                    let mut rc = Rechecker::new();
                    let mut most = 0;
                    for d in &p.decls {
                        rc.add(d).unwrap_or_else(|e| panic!("{ctors} constructors with {fields} fields, {}: {e:?}", d.name()));
                        most = most.max(rc.steps());
                    }
                    println!("{interface}, {ctors} constructors with {fields} fields: {most} steps");
                    assert!(most < vow_recheck::FUEL / 2);
                });
            });
        }
    });
}

/// Whether both checkers accept `text`, and the second reader finds what it says; or the codes of the first errors.
fn check(text: &str) -> Result<(), String> {
    let mut sources = std_sources();
    sources.push((text.to_string(), false));
    let (mut globals, mut env, mut rc, mut decls) = (Globals::with_builtins(), Env::new(), Rechecker::new(), Vec::new());
    let codes = |ds: Vec<vow_core::Diag>| ds.iter().map(|d| d.code).collect::<Vec<_>>().join(" ");
    let mut written = Vec::new();
    for (file, (src, allow_builtin)) in (0..).zip(&sources) {
        let options = ParseOptions { allow_builtin: *allow_builtin, visible: None };
        let (parsed, derived) = parse_file_expanding(&mut globals, file, src, &options).map_err(codes)?;
        written.extend(derived);
        for d in parsed {
            let d = env.check_decl(&d).map_err(codes)?;
            rc.add(&d).map_err(|e| format!("the second checker: {}", codes(e)))?;
            decls.push(d);
        }
    }
    let mut statements = Statements::default();
    (0..).zip(&sources).for_each(|(file, (src, _))| statements.read(file, src));
    written.iter().for_each(|d| statements.read_derived(d.span, &d.text));
    let declared = |n: &str| env.decl(n);
    for d in &decls {
        statements.compare(d, &declared).map_err(|e| format!("the second reader: {} {}", e[0].message.clone(), codes(e)))?;
    }
    Ok(())
}

/// Checks each text on threads of its own, and compares what comes out.
fn all(cases: &[(&str, Result<(), &str>)]) {
    std::thread::scope(|threads| {
        for (text, wanted) in cases {
            threads.spawn(move || {
                vow_kernel::with_big_stack(|| {
                    assert_eq!(check(text), wanted.map_err(str::to_string), "{text}");
                });
            });
        }
    });
}

/// The type of an operand says which operator it is, and not how the operand is written.
#[test]
fn an_operand_of_any_form() {
    let v = "type V { v(x: i64) } instance std.Ord(V) by derive instance std.Add(V) { fn add(a, b) { V.v(a.x + b.x) } }
instance std.Equal(V) { fn eq(a, b) { a.x == b.x } }
fn of(ghost T: Type, a: T) -> T { a }
fn f(c: Bool, a: V, b: V) -> V { (if c { a } else { b }) + a }
fn g(c: Bool, a: V, b: V) -> Bool { (match c { true => a, false => b }) <= a && ({ let x = a; x }) < b && (a with { x = 3 }) >= b }
fn h(a: V, b: V) -> Bool { of(a) + b == b && of(a) < of(b) && a + b + a == ({ let c = a; c + b }) }
fn k(a: V, b: V) -> i64 where a + b == b + a, a in b..a + a { 1 }
type W { w(v: V) }
fn W.at(w: W, i: i64) -> V where 0 <= i { w.v }
fn l(w: W) -> Bool { w[0] + w[1] <= (if w.v < w[2] { w[3] } else { w.v }) }
";
    // Numbers stay numbers, also where the type of an operand is known only from what is around it.
    let numbers = "type N = i64 where 0 < self
fn a(e: std.Empty) -> i64 { std.absurd(e) + 1 }
fn b(e: std.Empty) -> Bool { std.absurd(e) < 1 }
fn c(c: Bool, e: std.Empty) -> i64 { (if c { std.absurd(e) } else { 2 }) * 3 }
fn d(c: Bool, n: N) -> i64 { (if c { n } else { 0 }) * 3 + (match c { true => { let x: N = n; x }, false => 4 }) }
fn e(c: Bool, e: std.Empty) -> Bool { std.absurd(e) == 1 + 2 }
";
    all(&[(v, Ok(())), (numbers, Ok(()))]);
}

/// The names in what `by derive` writes are none that a type of the program can have.
#[test]
fn a_derived_instance_beside_any_names() {
    let of = |ctors: &str| {
        format!(
            "type C {{ {ctors} }} derive (eq) instance std.Ord(C) by derive instance std.Equal(C) by derive
type W {{ w(a0: C, b0: C), a(p: C), b1(x: i64), ctor_0, std(k: i64, fact_1: C) }} derive (eq)
instance std.Ord(W) by derive instance std.Equal(W) by derive\n"
        )
    };
    let texts = ["c0, c1", "fact_1, fact_2", "a0, b1, c, p, ctor_1", "a, b"].map(of);
    all(&texts.each_ref().map(|t| (t.as_str(), Ok(()))));
}

/// A refinement has the operators and the instances of the type of its values, and no others.
#[test]
fn one_meaning_for_the_values_of_a_refinement() {
    let v = "type V { v(x: i64) } derive (eq)
instance std.Ord(V) by derive instance std.Equal(V) by derive instance std.Show(V) { fn show(a) { $\"v{a.x}\" } }
instance std.Add(V) { fn add(a, b) { V.v(a.x + b.x) } }
type P = V where 0 < self.x derive (eq)
type Q = P where true derive (eq)
type N = i64 where 0 < self derive (eq)
";
    let uses = format!(
        "{v}
fn first(ghost T: Own, ref p: T, ref q: T) -> Bool where T: std.Ord {{ p <= q }}
fn same(ghost T: Own, ref p: T, ref q: T) -> Bool where T: std.Equal {{ p == q }}
fn text(ghost T: Own, ref p: T) -> Str where T: std.Show {{ $\"<{{p}}>\" }}
fn total(ghost T: Own, ghost p: T, ghost q: T) -> std.Ord.le(p, q) || std.Ord.le(q, p) where T: std.Ord {{ std.Ord.le_total(p, q); auto }}
fn law(p: Q, q: Q) -> first(p, q) || first(q, p) {{ ghost let r = total(p, q); auto }}
fn is_the_operator(p: Q, q: Q) -> Eq(Bool, first(p, q), p <= q) {{ auto }}
fn is_that_of_the_value(p: P, q: P, v: V) -> Eq(Bool, same(p, q), same(V, p, q)) where v == p {{ auto }}
fn numbers(m: N, n: N) -> Eq(Bool, first(m, n), m <= n) {{ auto }}
fn sum(p: P, q: P) -> V {{ p + q }}
fn small(p: P, q: P) -> i64 where std.Ord.le(p, q), first(P, p, q), std.Ord.le(P, p, q), p in q..=q {{ 1 }}
type W {{ w(p: P, n: N), z(q: Q) }} derive (eq)
instance std.Ord(W) by derive instance std.Equal(W) by derive
type Two(A: Own) : Own {{ two(a: A, b: A) }}
instance std.Ord(Two(A: Own)) where A: std.Ord by derive
fn nested(ref a: Two(Q), ref b: Two(Q)) -> Bool {{ first(a, b) }}
type S {{ s(x: V) }}
fn S.at(s: S, i: i64) -> V where 0 <= i {{ s.x }}
type T = S where 0 < self.x.x
fn at(t: T) -> Bool {{ t[1] == t[2] }}
type Below(n: i64) = i64 where self in 0..n
type Up(n: i64) = V where n < self.x
type G(A: Own) : Own = Two(A) where true
type H(A: Own, n: i64) : Own = G(Two(A)) where true
type Z(A: Own) : Own = A where true
fn below(p: Below(9), q: Below(9)) -> i64 where std.Ord.le(Below(9), p, q), first(Below(n = 9), p, q), p < q {{ 1 }}
fn up(p: Up(9), q: Up(9)) -> i64 where std.Ord.le(Up(9), p, q), first(Up(9), p, q), p < q {{ 1 }}
fn any(ghost A: Own, ref p: H(A, 3), ref q: H(A, 3)) -> i64 where A: std.Ord, std.Ord.le(H(A, 3), p, q), first(p, q), p < q {{ 1 }}
fn itself(ghost A: Own, ref p: Z(A), ref q: Z(A)) -> i64 where A: std.Ord, std.Ord.le(Z(A), p, q), first(p, q) {{ 1 }}
fn one(ref p: G(P), ref q: G(P)) -> i64 where std.Ord.le(G(P), p, q), first(G(P), p, q) {{ 1 }}
"
    );
    let own = |i: &str| format!("{v}instance {i} {{ fn le(a, b) {{ true }} }}\n");
    let (p, q, n) = (own("std.Ord(P)"), own("std.Ord(Q)"), own("std.Ord(N)"));
    let show = format!("{v}instance std.Show(Q) {{ fn show(a) {{ $\"q\" }} }}\n");
    // An interface without an operator may tell the two apart.
    let other = format!("{v}interface Size(T: Own) {{ fn size(ref a: T) -> i64; }} instance Size(V) {{ fn size(a) {{ 1 }} }} instance Size(P) {{ fn size(a) {{ 2 }} }}\n");
    let refused = Err("E1123");
    all(&[(&uses, Ok(())), (&p, refused), (&q, refused), (&n, refused), (&show, refused), (&other, Ok(()))]);
}

/// The member for a refinement is that of its values, for the two in their order: nothing else can stand in its place.
#[test]
fn nothing_else_is_the_member_of_a_refinement() {
    vow_kernel::with_big_stack(|| {
        let p = program(
            "type V { v(x: i64) }
instance std.Ord(V) by derive
fn V.other(a: V, b: V) -> Bool { true }
type P = V where 0 < self.x
fn first(ghost T: Own, ref p: T, ref q: T) -> Bool where T: std.Ord { p <= q }
fn use(p: P, q: P) -> Bool { first(p, q) }\n",
        );
        let (last, before) = p.decls.split_last().expect("some");
        assert_eq!(accepted(before, last), (true, true));
        // `fn(a, b) => f(a.self, b.self)` with another body.
        let forged = |new: &dyn Fn(TermRef, Vec<TermRef>) -> TermRef| {
            let member = |t: &TermRef| {
                let Term::Lam { mult, name, dom, body, span } = &**t else { panic!("a function: {t:?}") };
                let Term::Lam { mult: m, name: n, dom: d, body: inner, span: s } = &**body else { panic!("of two: {t:?}") };
                let (f, args) = spine(inner);
                let inner = mk(Term::Lam { mult: *m, name: n.clone(), dom: d.clone(), body: new(f, args), span: *s });
                mk(Term::Lam { mult: *mult, name: name.clone(), dom: dom.clone(), body: inner, span: *span })
            };
            let new = with_arguments(&body(last), "first", &|args| args[1] = member(&args[1]));
            accepted(before, &with_body(last, new))
        };
        assert_eq!(forged(&|f, args| app(f, &args)), (true, true));
        assert_eq!(forged(&|f, args| app(f, &[args[1].clone(), args[0].clone()])), (false, false), "turned");
        assert_eq!(forged(&|f, args| app(f, &[args[0].clone(), args[0].clone()])), (false, false), "one of them twice");
        assert_eq!(forged(&|_, args| app(gl("V.other"), &args)), (false, false), "another function");
        assert_eq!(forged(&|_, _| gl("Bool.true")), (false, false), "no function at all");
        let bare = with_arguments(&body(last), "first", &|args| args[1] = gl("V.std.Ord.le"));
        assert_eq!(accepted(before, &with_body(last, bare)), (false, false), "that of the values as it is");
    });
}

/// What the function of an instance computes is no constant, whichever operator calls it; the operators of `Str` and `Bool`
/// need no instance.
#[test]
fn an_operator_in_a_constant() {
    let v = "type V { v(x: i64) } derive (eq) instance std.Ord(V) by derive instance std.Add(V) { fn add(a, b) { a } }\n";
    let of = |value: &str| format!("{v}const C: {value};\n");
    let refused =
        ["Bool = V.v(1) < V.v(2)", "Bool = V.v(1) <= V.v(2)", "Bool = V.v(1) == V.v(2)", "Bool = V.v(1) != V.v(2)", "V = V.v(1) + V.v(2)"];
    let refused = refused.map(of);
    let accepted = ["Bool = 1 < 2", "Bool = \"a\" < \"b\"", "Bool = true <= false", "Bool = \"a\" == \"b\""].map(of);
    let cases = refused.iter().map(|t| (t.as_str(), Err("E1105"))).chain(accepted.iter().map(|t| (t.as_str(), Ok(()))));
    all(&cases.collect::<Vec<_>>());
}

/// `Str` has every instance that its operators need, so a type around it can have them by derive; and an instance may call the
/// function that a type has already.
#[test]
fn strings_and_functions_that_are_there() {
    let text = "type D : Own { d(s: Str, n: i64) } derive (eq)
instance std.Equal(D) by derive instance std.Ord(D) by derive
fn same(ghost T: Own, ref p: T, ref q: T) -> Bool where T: std.Equal { p == q }
fn f(ref a: Str, ref b: Str, ref d: D) -> Bool { same(a, b) && same(d, d) }
fn g(ghost a: Str, ghost b: Str) -> Eq(Bool, same(a, b), a == b) { auto }
type V { v(x: i64, y: i64) }
fn V.eq(a: V, b: V) -> Bool { a.x == b.x }
instance std.Equal(V) { fn eq(a, b) { V.eq(a, b) } law eq_refl(a) { auto } }
";
    let another = "type V { v(x: i64) } fn V.eq(a: V, b: V) -> Bool { a.x == b.x } instance std.Equal(V) { fn eq(a, b) { V.eq(b, a) } }\n";
    all(&[(text, Ok(())), (another, Err("E1126"))]);
}

/// Two interfaces, the second for all types, and types without an instance of them.
const MEMBERS: &str = "type P(X: Type, Y: Type) { p(x: X, y: Y) }
type H : Own { h(n: i64) }
interface I(T: Type) {
  fn m(x: T) -> i64;
  fn n(x: T, i: i64) -> Bool where 0 <= i;
  law l(x: T) -> m(x) == m(x);
}
interface L(T: Own) { fn s(ref x: T) -> i64; fn t(ref x: T, y: T) -> i64; }
instance I(i64) { fn m(x) { x } fn n(x, i) { x <= i } }
";

/// The last declaration of `MEMBERS` with `text` behind it as the function `of.member` of an instance, by its record.
fn as_member(text: &str, of: &str, member: &str) -> (Vec<Decl>, Decl) {
    let mut decls = program(&format!("{MEMBERS}{text}\n")).decls;
    let Some(Decl::Fn(f)) = decls.pop() else { panic!("a function") };
    let member_of = Some(MemberOf { of: Some(of.into()), member: member.into() });
    decls.retain(|d| **d.name() != format!("{of}.{member}"));
    (decls, Decl::Fn(vow_core::FnDecl { name: format!("{of}.{member}").into(), member: member_of, ..f }))
}

/// A function that says it is a member of an instance has the type that the interface says, for its type. Whoever calls the
/// function that stands for the member is checked by that type.
#[test]
fn a_recorded_member_has_the_type_of_the_interface() {
    vow_kernel::with_big_stack(|| {
        let both = "ghost X: Type, ghost Y: Type";
        let m = "instance I(P(X: Type, Y: Type)) where X: I { fn m(x) { I.m(x.x) } fn n(x, i) { true } }\n";
        let right = [
            (format!("fn f({both}, x: P(X, Y), i: i64) -> Bool where X: I, 0 <= i {{ I.n(x.x, i) }}"), "P", "I.n"),
            (format!("fn f({both}, x: P(X, Y), i: i64) -> Bool where 0 <= i {{ true }}"), "P", "I.n"),
            ("fn f(x: Bool) -> i64 { 1 }".into(), "Bool", "I.m"),
            // What is lent of a type whose values may be copied is a value like any other.
            (format!("fn f({both}, x: P(X, Y)) -> i64 {{ 1 }}"), "P", "L.s"),
            (format!("fn f({both}, x: P(X, Y), y: P(X, Y)) -> i64 {{ 1 }}"), "P", "L.t"),
            ("fn f(ref x: H) -> i64 { 1 }".into(), "H", "L.s"),
            ("fn f(ref x: H, y: H) -> i64 { match y { h(n) => n } }".into(), "H", "L.t"),
        ];
        for (text, of, member) in right {
            let (before, f) = as_member(&text, of, member);
            assert_eq!(accepted(&before, &f), (true, true), "{of}.{member}: {text}");
        }
        let wrong = [
            ("another argument type", format!("fn f({both}, x: Bool, i: i64) -> Bool where 0 <= i {{ true }}"), "P", "I.n"),
            ("the pair the other way around", format!("fn f({both}, x: P(Y, X), i: i64) -> Bool where 0 <= i {{ true }}"), "P", "I.n"),
            ("one parameter twice", format!("fn f({both}, x: P(Y, Y), i: i64) -> Bool where 0 <= i {{ true }}"), "P", "I.n"),
            ("another type at the end", format!("fn f({both}, x: P(X, Y), i: Bool) -> Bool where i {{ true }}"), "P", "I.n"),
            ("another condition", format!("fn f({both}, x: P(X, Y), i: i64) -> Bool where 1 <= i {{ true }}"), "P", "I.n"),
            ("a condition that runs", format!("fn f({both}, x: P(X, Y), i: i64, h: 0 <= i) -> Bool {{ true }}"), "P", "I.n"),
            ("a value that does not run", format!("fn f({both}, ghost x: P(X, Y)) -> i64 {{ 1 }}"), "P", "I.m"),
            ("fewer parameters", format!("fn f({both}, x: P(X, Y), i: i64) -> Bool {{ true }}"), "P", "I.n"),
            ("more parameters", format!("fn f({both}, x: P(X, Y), i: i64, j: i64) -> Bool where 0 <= i {{ true }}"), "P", "I.n"),
            ("another result type", format!("fn f({both}, x: P(X, Y)) -> Bool {{ true }}"), "P", "I.m"),
            ("one parameter of the type", "fn f(ghost X: Type, x: P(X, X)) -> i64 { 1 }".into(), "P", "I.m"),
            ("no parameter of the type", "fn f(x: P(i64, i64)) -> i64 { 1 }".into(), "P", "I.m"),
            ("a type that is owned", "fn f(x: H) -> i64 { match x { h(n) => n } }".into(), "H", "I.m"),
            ("taken, not lent", "fn f(x: H) -> i64 { match x { h(n) => n } }".into(), "H", "L.s"),
            ("lent, not taken", "fn f(ref x: H, ref y: H) -> i64 { 1 }".into(), "H", "L.t"),
            ("a law about something else", format!("{m}fn f({both}, x: P(X, Y)) -> 0 <= 1 {{ auto }}"), "P", "I.l"),
            ("no interface", "fn f(x: Bool) -> i64 { 1 }".into(), "Bool", "I.k"),
            ("a function that stands for no member", "fn k(x: Bool) -> i64 { 1 } fn f(x: Bool) -> i64 { 1 }".into(), "Bool", "k"),
            ("a proc", "proc f(x: Bool) -> i64 { 1 }".into(), "Bool", "I.m"),
        ];
        let mut taken = Vec::new();
        for (what, text, of, member) in wrong {
            let (before, f) = as_member(&text, of, member);
            let Decl::Fn(new) = &f else { panic!("a function") };
            // It is the record that is wrong.
            assert_eq!(accepted(&before, &Decl::Fn(vow_core::FnDecl { member: None, ..new.clone() })), (true, true), "{what}");
            let answers = accepted(&before, &f);
            taken.extend((answers != (false, false)).then(|| format!("{what}: {answers:?}")));
            let group = Decl::Rec(vow_core::RecDecl { first: new.clone(), rest: Vec::new(), span: Span::NONE });
            assert_eq!(accepted(&before, &group), (false, false), "{what}, in a group");
        }
        assert_eq!(taken, [""; 0], "the kernel and the second checker");
        // Nor is it one under another name.
        let (before, f) = as_member("fn f(x: Bool) -> i64 { 1 }", "Bool", "I.m");
        let Decl::Fn(f) = f else { panic!("a function") };
        assert_eq!(accepted(&before, &Decl::Fn(vow_core::FnDecl { name: "f".into(), ..f })), (false, false), "another name");
    });
}

/// In a function with `where T: L` the member is a parameter, and the call is checked by the type that this has.
#[test]
fn a_member_that_is_a_parameter_has_its_own_type() {
    vow_kernel::with_big_stack(|| {
        let mut sources = std_sources();
        sources.push((format!("{MEMBERS}fn f(ghost T: Own, ref x: T) -> i64 where T: L {{ L.s(x) }}\n"), false));
        let (mut globals, mut env, mut decls) = (Globals::with_builtins(), Env::new(), Vec::new());
        for (file, (text, allow_builtin)) in (0..).zip(&sources) {
            let options = ParseOptions { allow_builtin: *allow_builtin, visible: None };
            decls.extend(parse_file(&mut globals, file, text, &options).expect("it is right"));
        }
        let Some(Decl::Fn(f)) = decls.pop() else { panic!("a function") };
        decls.iter().for_each(|d| assert!(env.check_decl(d).is_ok(), "{}", d.name()));
        let at = f.params.iter().position(|p| &*p.name == "T.L.s").expect("the member");
        let mut count = 0;
        let mut accepts = |change: &dyn Fn(&mut Mult, &mut TermRef)| {
            let (mut f, mut ty) = (f.clone(), (*f.params[at].ty).clone());
            let Term::Pi { mult, dom, .. } = &mut ty else { panic!("a function type") };
            change(mult, dom);
            count += 1;
            (f.name, f.params[at].ty) = (format!("f{count}").into(), mk(ty));
            env.check_decl(&Decl::Fn(f)).is_ok()
        };
        assert!(accepts(&|_, _| ()));
        assert!(!accepts(&|mult, dom| (*mult, *dom) = (Mult::Many, gl("i64"))), "another type");
        assert!(!accepts(&|mult, _| *mult = Mult::Ghost), "a value that does not run");
        assert!(!accepts(&|mult, _| *mult = Mult::Linear), "a value that is taken");
    });
}

/// So it is with the members that an operator calls: what the operands are and what comes out is that of the parameter. Only the
/// operand that says for which type the operator is has to be there. The other one may be one that the member leaves out at run time,
/// as in every call. No text gives a member such a type, and both checkers take it.
#[test]
fn an_operator_of_a_type_parameter_has_the_type_of_its_member() {
    vow_kernel::with_big_stack(|| {
        let mut all = Vec::new();
        for (interface, member, ret, body) in [
            ("std.Ord", "le", "Bool", "x <= y"),
            ("std.Ord", "le", "Bool", "x < y"),
            ("std.Ord", "le", "Bool", "x > y"),
            ("std.Equal", "eq", "Bool", "x == y"),
            ("std.Equal", "eq", "Bool", "x != y"),
            ("std.Show", "show", "Str", "$\"{x}\""),
            ("std.Add", "add", "T", "x + y"),
        ] {
            let text = format!("fn f(ghost T: Own, ref x: T, ref y: T) -> {ret} where T: {interface} {{ {body} }}\n");
            let mut sources = std_sources();
            sources.push((text, false));
            let (mut globals, mut env, mut decls) = (Globals::with_builtins(), Env::new(), Vec::new());
            for (file, (text, allow_builtin)) in (0..).zip(&sources) {
                let options = ParseOptions { allow_builtin: *allow_builtin, visible: None };
                decls.extend(parse_file(&mut globals, file, text, &options).unwrap_or_else(|e| panic!("{body}: {e:?}")));
            }
            let Some(Decl::Fn(f)) = decls.pop() else { panic!("a function") };
            let mut second = Rechecker::new();
            for d in &decls {
                let checked = env.check_decl(d).unwrap_or_else(|e| panic!("{}: {e:?}", d.name()));
                second.assume(&checked).unwrap_or_else(|e| panic!("{}: {e:?}", d.name()));
            }
            let at = f.params.iter().position(|p| *p.name == *format!("T.{interface}.{member}")).expect("the member");
            // Changes the parameters and the result of the member; the laws, which are about it, say nothing.
            // A name of its own for each: one that is declared already would be refused for that.
            let mut count = 0;
            let mut accepts = |change: &dyn Fn(usize, &mut Mult, &mut TermRef), ret: Option<&str>| {
                let mut f = f.clone();
                f.params.iter_mut().skip(at + 1).filter(|p| p.name.starts_with("T.")).for_each(|law| law.ty = gl("i64"));
                fn changed(t: &TermRef, i: usize, change: &dyn Fn(usize, &mut Mult, &mut TermRef), ret: Option<&str>) -> TermRef {
                    let Term::Pi { .. } = &**t else { return ret.map_or_else(|| t.clone(), gl) };
                    let mut t = (**t).clone();
                    let Term::Pi { mult, dom, cod, .. } = &mut t else { panic!("a function type") };
                    *cod = changed(cod, i + 1, change, ret);
                    change(i, mult, dom);
                    mk(t)
                }
                f.params[at].ty = changed(&f.params[at].ty, 0, change, ret);
                count += 1;
                f.name = format!("f{count}").into();
                let checked = env.check_decl(&Decl::Fn(f));
                if let Err(ds) = &checked {
                    assert!(ds.iter().all(|d| d.code != "E2005"), "{ds:?}");
                }
                checked.is_ok_and(|d| {
                    second.add(&d).unwrap_or_else(|e| panic!("{body}: {e:?}"));
                    true
                })
            };
            assert!(accepts(&|_, _, _| (), None), "{body}: as it is");
            let mut taken = Vec::new();
            taken.extend(accepts(&|_, _, _| (), Some("i64")).then(|| "another result".to_string()));
            for k in 0..if member == "show" { 1 } else { 2 } {
                let with = |to: Mult| move |i: usize, m: &mut Mult, _: &mut TermRef| *m = if i == k { to } else { *m };
                let other = |i: usize, _: &mut Mult, dom: &mut TermRef| *dom = if i == k { gl("i64") } else { dom.clone() };
                taken.extend(accepts(&other, None).then(|| format!("operand {k} of another type")));
                taken.extend(accepts(&with(Mult::Linear), None).then(|| format!("operand {k} taken")));
                taken.extend(accepts(&with(Mult::Ghost), None).then(|| format!("operand {k} not there")));
            }
            all.extend(taken.iter().map(|what| format!("{body}: {what}")));
        }
        let left_out = ["x <= y: 1", "x < y: 0", "x > y: 0", "x == y: 1", "x != y: 1", "x + y: 1"];
        assert_eq!(all, left_out.map(|o| o.replace(": ", ": operand ") + " not there"));
    });
}
