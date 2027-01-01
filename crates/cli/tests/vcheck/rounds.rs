//! Why a loop ends, and a `proc` that calls itself (5.12, 6.6): measures that get smaller, and variables that are taken apart. What the file says of it
//! is checked and not believed.

use super::owned::{base, tagged, Base};
use super::procs::{as_it_is, Case, THINGS};
use super::*;
use vow_core::Rounds;
use vow_syntax::{parse_file, ParseOptions};

/// Each says that it ends. The good one does for the reason that it gives, and the bad one does not, or gives no reason.
const PAIRS: &[Case] = &[
    ("a round with the same measure", "E2707", "proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { if 0 < i { continue(i) } else { break(i) } } }", "proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { if 0 < i { continue(i -% 1) } else { break(i) } } }"),
    ("a measure that wraps around", "E2707", "proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { if i == 0 { break(i) } else { continue(i -% 1) } } }", "proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { if i <= 0 { break(i) } else { continue(i -% 1) } } }"),
    ("one of two ways on does not get smaller", "E2707", "proc f(n: i64, b: Bool) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { if 0 < i { if b { continue(i -% 1) } else { continue(i) } } else { break(i) } } }", "proc f(n: i64, b: Bool) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { if 1 < i { if b { continue(i -% 1) } else { continue(i -% 2) } } else { break(i) } } }"),
    ("the measure is the other variable", "E2707", "proc f(n: i64) -> i64 ends { loop (i: i64 = n, k: i64 = n) -> i64 ends by k { if 0 < i { continue(i -% 1, k) } else { break(k) } } }", "proc f(n: i64) -> i64 ends { loop (i: i64 = n, k: i64 = n) -> i64 ends by i { if 0 < i { continue(i -% 1, k) } else { break(k) } } }"),
    ("the variables change places", "E2707", "proc f(n: i64) -> i64 ends { loop (i: i64 = n, k: i64 = n) -> i64 ends by i { if 0 < i { continue(k, i -% 1) } else { break(k) } } }", "proc f(n: i64) -> i64 ends { loop (i: i64 = n, k: i64 = n) -> i64 ends by i { if 0 < i { continue(i -% 1, i) } else { break(k) } } }"),
    ("a measure counted from the end", "E2707", "proc f(n: i64, ghost h: n < 1000) -> i64 ends { loop (i: i64 = 0, ghost lo: 0 <= i = auto) -> i64 ends by n -% i { if i < n { continue(i, auto) } else { break(i) } } }", "proc f(n: i64, ghost h: n < 1000) -> i64 ends { loop (i: i64 = 0, ghost lo: 0 <= i = auto) -> i64 ends by n -% i { if i < n { continue(i +% 1, auto) } else { break(i) } } }"),
    ("only the loop inside gets smaller", "E2707", "proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { let r = loop (k: i64 = i) -> i64 ends by k { if 0 < k { continue(k -% 1) } else { break(k) } }; if 0 < i { continue(i) } else { break(r) } } }", "proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { let r = loop (k: i64 = i) -> i64 ends by k { if 0 < k { continue(k -% 1) } else { break(k) } }; if 0 < i { continue(i -% 1) } else { break(r) } } }"),
    ("a loop inside that gives no reason", "E2706", "proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { let r = loop (k: i64 = i) -> i64 { if k == 0 { break(k) } else { continue(k -% 1) } }; if 0 < i { continue(i -% 1) } else { break(r) } } }", "proc f(n: i64) -> i64 { loop (i: i64 = n) -> i64 ends by i { let r = loop (k: i64 = i) -> i64 { if k == 0 { break(k) } else { continue(k -% 1) } }; if 0 < i { continue(i -% 1) } else { break(r) } } }"),
    ("a loop without a variable that goes on", "E2707", "proc f(n: i64) -> i64 ends { loop () -> i64 ends by n { let k = say(n); if k == 0 { break(k) } else { continue() } } }", "proc f(n: i64) -> i64 ends { loop () -> i64 ends by n { let k = say(n); if k == 0 { break(k) } else { break(n) } } }"),
    ("a loop that ends and calls what does not", "E2706", "proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { let r = turns(i); if 0 < i { continue(i -% 1) } else { break(r) } } }", "proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { let r = say(i); if 0 < i { continue(i -% 1) } else { break(r) } } }"),
    ("a round takes nothing apart", "E2706", "proc f(r: Row) -> i64 ends { loop (r: Row = r) -> i64 { match r { end => break(0), more(_, s) => continue(r) } } }", "proc f(r: Row) -> i64 ends { loop (r: Row = r) -> i64 { match r { end => break(0), more(_, s) => continue(s) } } }"),
    ("a round puts together again what it took apart", "E2706", "proc f(r: Row) -> i64 ends { loop (r: Row = r) -> i64 { match r { end => break(0), more(n, s) => continue(Row.more(n, s)) } } }", "proc f(r: Row) -> i64 ends { loop (r: Row = r, k: Row = Row.end) -> i64 { match r { end => break(0), more(n, s) => continue(s, Row.more(n, k)) } } }"),
    ("a round takes apart one variable and then the other", "E2706", "proc f(a: Row, b: Row) -> i64 ends { loop (a: Row = a, b: Row = b) -> i64 { match a { end => break(0), more(n, s) => continue(b, s) } } }", "proc f(a: Row, b: Row) -> i64 ends { loop (a: Row = a, b: Row = b) -> i64 { match b { end => break(0), more(n, s) => continue(b, s) } } }"),
    ("a part of something outside", "E2706", "proc f(a: Row) -> i64 ends { loop (r: Row = a) -> i64 { match a { end => break(0), more(n, s) => continue(s) } } }", "proc f(a: Row) -> i64 ends { loop (r: Row = a) -> i64 { match a { end => break(0), more(n, s) => match r { end => break(n), more(_, t) => continue(t) } } } }"),
    ("calls itself with the same measure", "E2633", "proc f(n: i64) -> i64 ends by n { if 0 < n { f(n) } else { n } }", "proc f(n: i64) -> i64 ends by n { if 0 < n { f(n -% 1) } else { n } }"),
    ("a measure of a proc that goes below 0", "E2633", "proc f(n: i64) -> i64 ends by n { if n == 0 { n } else { f(n -% 1) } }", "proc f(n: i64) -> i64 ends by n { if n <= 0 { n } else { f(n -% 1) } }"),
    ("calls itself in a proc that it gives away, with any number", "E2633", "proc f(n: i64) -> i64 ends by n { if 0 < n { twice(proc(k) => f(k), n) } else { n } }", "proc f(n: i64) -> i64 ends by n { if 0 < n { twice(proc(k) => f(n -% 1), n) } else { n } }"),
    ("a proc with a measure that calls what does not end", "E2706", "proc f(n: i64) -> i64 ends by n { if 0 < n { let k = turns(n); f(n -% 1) } else { n } }", "proc f(n: i64) -> i64 ends by n { if 0 < n { let k = say(n); f(n -% 1) } else { n } }"),
    ("a proc with a measure and a loop without one", "E2706", "proc f(n: i64) -> i64 ends by n { if 0 < n { let k = loop (i: i64 = n) -> i64 { if i == 0 { break(i) } else { continue(i -% 1) } }; f(n -% 1) } else { n } }", "proc f(n: i64) -> i64 ends by n { if 0 < n { let k = loop (i: i64 = n) -> i64 ends by i { if 0 < i { continue(i -% 1) } else { break(i) } }; f(n -% 1) } else { n } }"),
    ("calls itself in a loop, with the same measure", "E2633", "proc f(n: i64) -> i64 ends by n { if 0 < n { loop (i: i64 = 3, k: i64 = n) -> i64 ends by i { let r = f(n); if 0 < i { continue(i -% 1, r) } else { break(r) } } } else { n } }", "proc f(n: i64) -> i64 ends by n { if 0 < n { loop (i: i64 = 3, k: i64 = n) -> i64 ends by i { let r = f(n -% 1); if 0 < i { continue(i -% 1, r) } else { break(r) } } } else { n } }"),
    ("two loops without a variable, one in the other", "E2707", "proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { let r = loop () -> i64 ends by i { let k = say(i); break(k) }; if 0 < i { continue(r) } else { break(r) } } }", "proc f(n: i64) -> i64 ends { loop (i: i64 = n) -> i64 ends by i { let r = loop () -> i64 ends by i { let k = say(i); break(k) }; if 0 < i { continue(i -% 1) } else { break(r) } } }"),
];

/// `t` with something else in the place of why each loop ends, the outer loops first.
pub(super) fn with_ends(t: &TermRef, f: &mut dyn FnMut(&Rounds) -> Rounds) -> TermRef {
    rewrite(t, &mut |t| {
        let Term::Loop { vars, ret, ends, body, span } = &**t else { return None };
        let ends = f(ends);
        Some(mk(Term::Loop { vars: vars.clone(), ret: ret.clone(), ends, body: with_ends(body, f), span: *span }))
    })
}

/// The last declaration of `text`. The kernel refuses what it says of its end, so it sees the same without that, and then it is put back.
fn claimed(b: &Base, text: &str) -> FnDecl {
    let mut b = b.clone();
    let parsed = parse_file(&mut b.globals, 99, text, &ParseOptions { allow_builtin: true, visible: None }).expect("parses");
    let mut found = None;
    for d in &parsed {
        let Decl::Fn(f) = d else {
            b.env.check_decl(d).expect("right");
            continue;
        };
        let mut said = Vec::new();
        let body = with_ends(&f.body, &mut |e| {
            said.push(e.clone());
            Rounds::Unsaid
        });
        let silent = if f.name.as_ref() == "f" { FnDecl { body, ends: Ends::Unsaid, decreases: None, ..f.clone() } } else { f.clone() };
        let Ok(Decl::Fn(right)) = b.env.check_decl(&Decl::Fn(silent)) else { panic!("{text}: not even without its end") };
        let Decl::Fn(right) = super::procs::bare(&Decl::Fn(right)) else { unreachable!() };
        let mut said = said.into_iter();
        let body = with_ends(&right.body, &mut |_| said.next().expect("as many loops"));
        found = Some(FnDecl { body, ends: f.ends, decreases: f.decreases.clone(), ..right });
    }
    found.expect("a proc")
}

/// `THINGS`, the good ones and the bad ones with their code.
struct Pairs {
    all: Vec<Decl>,
    good: Vec<FnDecl>,
    bad: Vec<(FnDecl, &'static str)>,
}
fn pairs() -> Pairs {
    let b = base(&[]);
    let things = as_it_is(&b, THINGS);
    let (mut good, mut bad) = (Vec::new(), Vec::new());
    for (i, (_, code, wrong, right)) in PAIRS.iter().enumerate() {
        for (tag, text) in [("bad", wrong), ("good", right)] {
            let whole = format!("{THINGS}{text}");
            let last = if tag == "bad" { Decl::Fn(claimed(&b, &whole)) } else { as_it_is(&b, &whole).pop().expect("one") };
            let Some(Decl::Fn(f)) = tagged(&[last], &format!("{tag}{i}.")).pop() else { unreachable!() };
            if tag == "bad" {
                bad.push((f, *code));
            } else {
                good.push(f);
            }
        }
    }
    Pairs { all: b.decls.iter().chain(&things).cloned().collect(), good, bad }
}

fn on_a_large_stack(run: impl FnOnce() + Send) {
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, run).expect("thread").join().expect("no panic");
    });
}

#[test]
fn what_says_that_it_ends_does() {
    on_a_large_stack(|| {
        let Pairs { mut all, good, bad } = pairs();
        let mut second = Rechecker::new();
        all.iter().for_each(|d| second.add(d).expect("right"));
        for f in &good {
            assert!(second.add(&Decl::Fn(f.clone())).is_ok(), "{}", f.name);
        }
        for (f, code) in &bad {
            let found = second.add(&Decl::Fn(f.clone())).expect_err("no reason")[0].code;
            assert_eq!(found, *code, "{}: {}", f.name, PAIRS[f.name[3..f.name.len() - 2].parse::<usize>().expect("a number")].0);
        }
        all.extend(good.iter().chain(bad.iter().map(|(f, _)| f)).cloned().map(Decl::Fn));
        let said = judge("rounds", &all);
        let of = |f: &FnDecl| said.iter().find(|v| *v.1 == *f.name).map(|v| (v.0.as_str(), v.2.as_str())).expect("said");
        for f in &good {
            assert_eq!(of(f).0, "proved", "{}: {}", f.name, of(f).1);
        }
        for (f, code) in &bad {
            // Nobody has found a reason for a measure that does not get smaller, so the file has none.
            let want = if *code == "E2706" { ("refused", "it does not end as it says") } else { ("not judged", "`auto`") };
            assert_eq!(of(f), want, "{}", f.name);
        }
    });
}

/// Each bad one with every reason that a good one has, and with each variable as the one that is taken apart.
#[test]
fn no_reason_makes_a_wrong_end_right() {
    on_a_large_stack(|| {
        let Pairs { mut all, good, bad } = pairs();
        let whole: Vec<Decl> = all.iter().cloned().chain(good.iter().cloned().map(Decl::Fn)).collect();
        let mut whys: Vec<Reason> =
            reasons(&whole).values().filter(|r| matches!(r, Reason::Facts { .. } | Reason::Falls(_))).cloned().collect();
        assert!(whys.len() >= 15, "{}", whys.len());
        whys.push(Reason::Equal);
        whys.extend((0..4).map(Reason::Part));
        let mut second = Rechecker::new();
        all.iter().for_each(|d| second.add(d).expect("right"));
        let (mut said, mut names) = (Reasons::new(), Vec::new());
        for (f, _) in &bad {
            for (i, why) in whys.iter().enumerate() {
                let mut twin = FnDecl { name: format!("{}~{i}", f.name).into(), ..f.clone() };
                let Decl::Fn(renamed) = rename(&Decl::Fn(f.clone()), &twin.name) else { unreachable!() };
                twin.body = fresh(&renamed.body);
                if matches!(why, Reason::Part(_)) {
                    twin.body = with_ends(&twin.body, &mut |e| if matches!(e, Rounds::Unsaid) { Rounds::Apart } else { e.clone() });
                }
                let mut places = Vec::new();
                marks(&twin.body, &twin.name, &mut places);
                for at in places {
                    (0..12).for_each(|scope| _ = said.insert((at, scope), why.clone()));
                }
                assert!(second.add(&Decl::Fn(twin.clone())).is_err(), "{}", twin.name);
                names.push(twin.name.to_string());
                all.push(Decl::Fn(twin));
            }
        }
        let third: BTreeMap<_, _> = judge_with("lies", &all, &said).into_iter().map(|v| (v.1, v.0)).collect();
        for name in names {
            assert_ne!(third[&name], "proved", "{name}");
        }
    });
}

/// The good ones damaged at random, with the reasons that hold for what they were. What the third checker takes, the second takes too.
#[test]
fn damaged_loops_end_or_are_not_proved() {
    on_a_large_stack(|| {
        let Pairs { mut all, good, .. } = pairs();
        let whole: Vec<Decl> = all.iter().cloned().chain(good.iter().cloned().map(Decl::Fn)).collect();
        let (known, pools) = (reasons(&whole), pools(&whole));
        let mut second = Rechecker::new();
        all.iter().for_each(|d| second.add(d).expect("right"));
        let (mut rng, mut said, mut made) = (Rng(0x1007), Reasons::new(), Vec::new());
        let ops = ["change-int", "change-var", "swap-args", "replace-subterm", "measure", "measure", "turn", "change-global"];
        for f in &good {
            for i in 0..120 {
                let op = ops[i % ops.len()];
                let changed = match op {
                    "measure" => Some(Decl::Fn(FnDecl { body: with_ends(&f.body, &mut |e| other_measure(&mut rng, e)), ..f.clone() })),
                    "turn" => Some(Decl::Fn(FnDecl { body: turned(&f.body), ..f.clone() })),
                    _ => mutate(&mut rng, &Decl::Fn(f.clone()), &pools, op),
                };
                let Some(changed) = changed else { continue };
                let Decl::Fn(m) = rename(&changed, &format!("{}~{i}", f.name)) else { unreachable!() };
                let Some(m) = with_reasons_of(f, &m, &known, &mut said) else { continue };
                let m = Decl::Fn(m);
                made.push((m.name().to_string(), second.add(&m).is_ok(), format!("[{op}] {m:?}")));
                all.push(m);
            }
        }
        let third: BTreeMap<_, _> = judge_with("loops", &all, &said).into_iter().map(|v| (v.1, v.0)).collect();
        let mut counts = BTreeMap::new();
        for (name, right, text) in made {
            let proved = third[&name] == "proved";
            assert!(right || !proved, "the third checker takes `{name}`: {}", &text[..text.len().min(3000)]);
            *counts.entry((right, third[&name].clone())).or_insert(0) += 1;
        }
        println!("damaged loops: {counts:?}");
        assert!(counts[&(true, "proved".to_string())] > 100 && counts[&(false, "refused".to_string())] > 100, "{counts:?}");
    });
}

fn other_measure(rng: &mut Rng, e: &Rounds) -> Rounds {
    let Rounds::By(m) = e else { return e.clone() };
    Rounds::By(match rng.below(6) {
        0 => app(gl("i64.add"), &[m.clone(), int(1)]),
        1 => app(gl("i64.sub"), &[int(0), m.clone()]),
        2 => app(gl("i64.mul"), &[m.clone(), int(2)]),
        3 => int(3),
        i => var(i as u32 - 4),
    })
}

/// The first `continue` with its first two values exchanged.
fn turned(t: &TermRef) -> TermRef {
    rewrite_first(t, &mut |t| {
        let Term::Continue { args, span } = &**t else { return None };
        let mut args = args.clone();
        if args.len() > 1 {
            args.swap(0, 1);
        }
        Some(mk(Term::Continue { args, span: *span }))
    })
}

/// A `proc` without a body, or one whose body is not judged, is believed to end if it says so. So is a builtin, but for the four that
/// call what they are given. What calls one that is believed to end has it behind its name.
#[test]
fn an_end_that_is_believed_is_named() {
    on_a_large_stack(|| {
        let b = base(&[]);
        // Floating-point numbers are not judged, and the loop goes on for ever.
        let spins = "{ let x = 1.5; loop (i: i64 = n) -> i64 { if i == i { continue(i) } else { break(i) } } }";
        let mut all = b.decls.clone();
        for (name, ends) in [("spins", "ends"), ("says_nothing", "")] {
            all.push(Decl::Fn(FnDecl { name: name.into(), ..claimed(&b, &format!("proc f(n: i64) -> i64 {ends} {spins}")) }));
        }
        let Decl::Extern(outside) = &as_it_is(&b, "builtin proc outside(n: i64) -> i64;")[0] else { unreachable!() };
        for name in ["outside", "fun.run"] {
            all.push(Decl::Extern(vow_core::ExternDecl { name: name.into(), ..outside.clone() }));
        }
        for of in ["outside", "fun.run", "spins", "says_nothing"] {
            let body = app(gl(of), &[var(0)]);
            let Decl::Fn(f) = function(&format!("calls_{of}"), vec![param(Mult::Many, gl("i64"))], gl("i64"), body) else { unreachable!() };
            all.push(Decl::Fn(FnDecl { kind: FnKind::Proc, ends: Ends::Always, ..f }));
        }
        let said = judge("believed", &all);
        let of = |n: &str| said.iter().find(|v| v.1 == n).map(|v| (v.0.as_str(), v.2.as_str())).expect("said");
        assert_eq!((of("outside").0, of("fun.run").0), ("believed", "believed"));
        assert_eq!(of("calls_outside"), ("proved", "uses axioms"));
        assert_eq!(of("calls_fun.run"), ("refused", "it does not end as it says"));
        assert_eq!((of("spins"), of("says_nothing")), (("not judged", "floating-point numbers"), ("not judged", "floating-point numbers")));
        assert_eq!(of("calls_spins"), ("proved", "uses spins, which was not judged"));
        assert_eq!(of("calls_says_nothing"), ("refused", "it does not end as it says"));
    });
}
