//! Whether a proc ends, in the second checker (docs/LANGUAGE.md 5.12): what the kernel writes down is accepted, and each false
//! claim that is put in its place is refused.

mod common;

use common::terms::{app, gl, int, rewrite, var};
use common::{read, repo};
use vow_core::{Decl, Ends, FnDecl, Rounds, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// What the programs below call: one that ends, one that nobody knows it of, one that goes on for ever.
const OTHERS: &str = "
proc other() -> i64 { loop (i: i64 = 9) -> i64 { if i < 9 { break(i) } else { continue(i) } } }
proc server() -> i64 forever { loop () -> i64 forever { continue() } }
proc call(f: proc(x: i64) -> i64) -> i64 ends { f(1) }
type Tree : Own { leaf, node(left: Tree, x: i64) }
extern \"C\" proc t.fire(n: c.long) = \"t\" \"fire\";
extern proc t.host(n: i64) = \"env\" \"host\";
";

#[derive(Clone)]
struct Base {
    globals: Globals,
    env: Env,
    second: Rechecker,
}

impl Base {
    fn new() -> Base {
        let mut b = Base { globals: Globals::with_builtins(), env: Env::new(), second: Rechecker::new() };
        for name in ["builtins", "std", "eq", "vec", "fun"] {
            let text = read(&repo().join(format!("std/{name}.vow")));
            b.take(&text, true);
        }
        b.take(OTHERS, false);
        b
    }

    /// Checks `text` with both, and returns what the kernel made of it.
    fn take(&mut self, text: &str, library: bool) -> Vec<Decl> {
        let checked = self.first(text, library);
        for d in &checked {
            self.second.add(d).unwrap_or_else(|e| panic!("`{}`: {e:?}", d.name()));
        }
        checked
    }

    fn first(&mut self, text: &str, library: bool) -> Vec<Decl> {
        let options = ParseOptions { allow_builtin: library, visible: None };
        let decls = parse_file(&mut self.globals, 0, text, &options).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
        decls.iter().map(|d| self.env.check_decl(d).unwrap_or_else(|e| panic!("{e:?}\n{text}"))).collect()
    }

    /// The codes of the second checker for `d`, on a copy.
    fn codes(&self, d: &Decl) -> Vec<&'static str> {
        self.second.clone().add(d).err().unwrap_or_default().iter().map(|d| d.code).collect()
    }
}

fn with_base(f: impl FnOnce(Base) + Send) {
    vow_kernel::with_big_stack(|| f(Base::new()));
}

/// `d` with each of its functions changed.
fn changed(d: &Decl, f: impl Fn(&FnDecl) -> FnDecl) -> Decl {
    match d {
        Decl::Fn(x) => Decl::Fn(f(x)),
        Decl::Rec(r) => Decl::Rec(vow_core::RecDecl { first: f(&r.first), rest: r.rest.iter().map(&f).collect(), span: r.span }),
        _ => panic!("no function"),
    }
}

/// `t` with another reason for the end of each loop.
fn with_rounds(t: &TermRef, rounds: &Rounds) -> TermRef {
    rewrite(t, &mut |t| match &**t {
        Term::Loop { vars, ret, body, span, .. } => Some(std::rc::Rc::new(Term::Loop {
            vars: vars.clone(),
            ret: ret.clone(),
            ends: rounds.clone(),
            body: with_rounds(body, rounds),
            span: *span,
        })),
        _ => None,
    })
}

#[test]
fn what_the_kernel_found_is_true_here_too() {
    let cases = [
        ("proc f(n: i64) -> i64 { n }", Ends::Always),
        ("proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i < n { continue(i + 1) } else { break(i) } } }", Ends::Always),
        ("proc f(n: i64) -> i64 { loop (i: i64 = n) -> i64 { if 0 < i { continue(i - 1) } else { break(i) } } }", Ends::Always),
        ("proc f(n: i64) -> i64 { loop () -> i64 { break(n) } }", Ends::Always),
        ("proc f(t: Tree) -> i64 { match t { leaf => 0, node(l, x) => { let a = f(l); a + x } } }", Ends::Always),
        ("proc f(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { call(proc(x) => f(n - 1)) } }", Ends::Always),
        (
            "rec {
               proc f(n: i64) -> i64 where n < 1000 ends by n { if n <= 1 { 0 } else { g(n - 2) } }
               proc g(n: i64) -> i64 where n < 1000 ends by n + 1 { if n < 0 { 0 } else { f(n) } }
             }",
            Ends::Always,
        ),
        ("proc f(n: i64) -> i64 { loop () -> i64 forever { continue() } }", Ends::Forever),
        ("proc f(n: i64) -> i64 { server() }", Ends::Forever),
        ("proc f(n: i64) -> i64 { other() }", Ends::Unsaid),
        ("proc f(n: i64) -> i64 { f(n) }", Ends::Unsaid),
        ("proc f(k: fun.Once(Unit, i64)) -> i64 { fun.run(Unit, i64, k, Unit.unit) }", Ends::Unsaid),
    ];
    with_base(|base| {
        for (text, ends) in cases {
            let checked = base.clone().take(text, false);
            assert!(checked[0].fns().all(|f| f.ends == ends), "{text}");
        }
    });
}

#[test]
fn a_false_claim_is_refused() {
    let never = [
        "proc f(n: i64) -> i64 { other() }",
        "proc f(n: i64) -> i64 { call(proc(x) => other()) }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { continue(i) } }",
        "proc f(n: i64) -> i64 { f(n) }",
        "proc f(n: i64) -> i64 { if n <= 0 { 0 } else { f(n - 1) } }",
        "proc f(n: i64) -> i64 { call(f) }",
        "proc f(t: Tree) -> i64 { match t { leaf => 0, node(l, x) => f(Tree.node(l, x)) } }",
        "proc f(k: fun.Once(Unit, i64)) -> i64 { fun.run(Unit, i64, k, Unit.unit) }",
        "proc f(k: fun.Proc(Unit, i64)) -> i64 { fun.drop(Unit, i64, k); 0 }",
        "proc f(n: i64) -> i64 { t.fire(n); n }",
        "proc f(n: i64) -> i64 { t.host(n); n }",
        "rec { proc f(n: i64) -> i64 { g(n) } proc g(n: i64) -> i64 { f(n) } }",
    ];
    let only_forever = [
        "proc f(n: i64) -> i64 { server() }",
        "proc f(n: i64) -> i64 { call(proc(x) => server()) }",
        "proc f(n: i64) -> i64 { loop () -> i64 forever { continue() } }",
    ];
    with_base(|base| {
        for (text, ends) in
            never.iter().flat_map(|t| [(t, Ends::Always), (t, Ends::Forever)]).chain(only_forever.iter().map(|t| (t, Ends::Always)))
        {
            let mut b = base.clone();
            let checked = b.first(text, false).pop().expect("one");
            assert_eq!(b.codes(&checked), [""; 0], "{text}");
            let claimed = changed(&checked, |f| FnDecl { ends, ..f.clone() });
            assert_eq!(b.codes(&claimed), ["E2706"], "{ends:?} {text}");
        }
        // Only a proc says so.
        let mut b = base.clone();
        let checked = b.first("fn f(n: i64) -> i64 { n }", false).pop().expect("one");
        assert_eq!(b.codes(&changed(&checked, |f| FnDecl { ends: Ends::Always, ..f.clone() })), ["E2706"]);
    });
}

#[test]
fn a_false_measure_of_a_loop_is_refused() {
    // In the scope of the body `i` is 0 and `n` is 1.
    let up = "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i < n { continue(i + 1) } else { break(i) } } }";
    let wraps = "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { continue(i + 1) } }";
    let skips = "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i < n { continue(i) } else { if n < i { continue(i - 1) } else { break(i) } } } }";
    with_base(|base| {
        let minus = |a: TermRef, b: TermRef| app(gl("i64.sub"), &[a, b]);
        let measures = [var(0), var(1), int(0), minus(var(0), var(1)), minus(int(0), int(1)), minus(var(1), var(0))];
        for text in [up, wraps, skips] {
            let mut b = base.clone();
            let checked = b.first(text, false).pop().expect("one");
            let with = |m: &TermRef| changed(&checked, |f| FnDecl { body: with_rounds(&f.body, &Rounds::By(m.clone())), ..f.clone() });
            for m in &measures {
                assert_eq!(b.codes(&with(m)), ["E2707"], "{m:?} {text}");
            }
            // `n - i` is none, since it may wrap.
            assert_eq!(b.codes(&with(&minus(int(-1), var(0)))).is_empty(), text == up, "{text}");
            // A number is what a measure is, and it is in scope.
            assert!(!b.codes(&with(&gl("Bool.true"))).is_empty() && !b.codes(&with(&var(2))).is_empty(), "{text}");
        }
    });
}

#[test]
fn a_loop_that_takes_nothing_apart_is_refused() {
    let walks =
        "proc f(t: Tree) -> i64 { loop (t: Tree = t, n: i64 = 0) -> i64 { match t { leaf => break(n), node(l, x) => continue(l, x) } } }";
    let others = [
        "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i < n { continue(i + 1) } else { break(i) } } }",
        "proc f(t: Tree) -> i64 { loop (t: Tree = t) -> i64 { match t { leaf => break(0), node(l, x) => continue(Tree.node(l, x)) } } }",
        "proc f(s: Tree, t: Tree) -> i64 {
           loop (s: Tree = s, t: Tree = t) -> i64 { match s { leaf => { eat(t); break(0) }, node(l, x) => continue(t, l) } }
         }",
        "proc f(t: Tree) -> i64 {
           loop (t: Tree = t) -> i64 {
             match t { leaf => break(0), node(l, x) => if x == 0 { continue(l) } else { continue(Tree.node(l, 0)) } }
           }
         }",
    ];
    with_base(|mut base| {
        base.take("proc eat(t: Tree) { match t { leaf => {}, node(l, x) => eat(l) } }", false);
        let mut b = base.clone();
        let checked = b.first(walks, false).pop().expect("one");
        assert!(checked.fns().all(|f| f.ends == Ends::Always));
        assert_eq!(b.codes(&checked), [""; 0]);
        for text in others {
            let mut b = base.clone();
            let checked = b.first(text, false).pop().expect("one");
            assert_eq!(b.codes(&checked), [""; 0], "{text}");
            let claimed = changed(&checked, |f| FnDecl { body: with_rounds(&f.body, &Rounds::Apart), ends: Ends::Always, ..f.clone() });
            assert_eq!(b.codes(&claimed), ["E2707"], "{text}");
        }
    });
}

#[test]
fn a_false_measure_of_a_proc_is_refused() {
    let one = "proc f(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { f(n - 1) } }";
    let two = "rec {
      proc f(n: i64) -> i64 where n < 1000 ends by n { if n <= 1 { 0 } else { g(n - 2) } }
      proc g(n: i64) -> i64 where n < 1000 ends by n + 1 { if n < 0 { 0 } else { f(n) } }
    }";
    with_base(|base| {
        for text in [one, two] {
            let mut b = base.clone();
            let checked = b.first(text, false).pop().expect("one");
            assert_eq!(b.codes(&checked), [""; 0]);
            for m in [int(0), app(gl("i64.sub"), &[int(0), var(0)])] {
                let other = changed(&checked, |f| FnDecl { decreases: Some(m.clone()), ..f.clone() });
                assert!(!b.codes(&other).is_empty(), "{m:?} {text}");
            }
            // Without a measure the claim has no reason.
            let none = changed(&checked, |f| FnDecl { decreases: None, ..f.clone() });
            assert_eq!(b.codes(&none), ["E2706"], "{text}");
        }
        // The measures of both are compared: with that of `f` in both, the call from `g` gets nothing smaller.
        let mut b = base.clone();
        let checked = b.first(two, false).pop().expect("one");
        let same = changed(&checked, |f| FnDecl { decreases: Some(var(0)), ..f.clone() });
        assert!(!b.codes(&same).is_empty());
        let first = changed(&checked, |f| FnDecl { decreases: f.decreases.clone().filter(|_| *f.name == *"f"), ..f.clone() });
        assert_eq!(b.codes(&first), ["E2706"]);
    });
}

/// The measures of a group bound the calls in it, and not the loops of a member. So a call of one that says nothing about its end is no
/// step to an end, whichever measure it has. Programs cannot say that: `ends by` is both, the claim and the measure.
#[test]
fn a_measure_says_nothing_about_the_loops_of_a_member() {
    let text = "rec {
      proc f(n: i64) -> i64 where n < 1000 ends by n + 1 { if n < 0 { 0 } else { g(n) } }
      proc g(n: i64) -> i64 where n < 1000 ends by n {
        let k = loop (i: i64 = n) -> i64 { if 0 < i { continue(i - 1) } else { break(i) } };
        if n <= 0 { k } else { f(n - 2) }
      }
    }";
    let says = |d: &Decl, f: Ends, g: Ends, rounds: Option<Rounds>| {
        changed(d, |x| match &rounds {
            _ if *x.name == *"f" => FnDecl { ends: f, ..x.clone() },
            Some(r) => FnDecl { ends: g, body: with_rounds(&x.body, r), ..x.clone() },
            None => FnDecl { ends: g, ..x.clone() },
        })
    };
    use Ends::{Always, Forever, Unsaid};
    with_base(|base| {
        // The claims of `f` and `g`, the loop of `g`, and what the second checker says.
        let cases = [
            (Always, Always, None, ""),
            (Forever, Forever, None, ""),
            (Forever, Forever, Some(Rounds::Forever), ""),
            (Unsaid, Unsaid, Some(Rounds::Unsaid), ""),
            (Always, Unsaid, Some(Rounds::Unsaid), "E2706"),
            (Forever, Unsaid, Some(Rounds::Unsaid), "E2706"),
            (Always, Forever, Some(Rounds::Forever), "E2706"),
            // `g` itself calls one that says less.
            (Unsaid, Always, None, "E2706"),
            (Forever, Always, None, "E2706"),
        ];
        let mut b = base.clone();
        let checked = b.first(text, false).pop().expect("one");
        for (f, g, rounds, code) in cases {
            let said = b.codes(&says(&checked, f, g, rounds.clone()));
            assert_eq!(said.first().copied().unwrap_or(""), code, "f: {f:?}, g: {g:?} {rounds:?}");
        }
    });
}

/// Which members are on a circle this checker finds by itself: those on none need no measure, and those on one do.
#[test]
fn only_calls_that_come_back_need_measures() {
    let others = "proc even(n: i64) -> i64 ends by n { if n <= 0 { 1 } else { odd(n - 1) } }
      proc odd(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { even(n - 1) } }";
    let good = [
        "proc top(n: i64) -> i64 ends { even(n) }",
        "proc top(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { even(n + 5) + top(n - 1) } }",
        "proc top(n: i64) -> i64 forever { loop () -> i64 forever { if even(n) == 1 { continue() } else { break(3) } } }",
    ];
    with_base(|base| {
        for top in good {
            base.clone().take(&format!("rec {{ {top} {others} }}"), false);
        }
        // A way back that only a lambda has: the measures of `f` and `g` are gone, or do not get smaller.
        let text = "rec {
          proc f(n: i64) -> i64 where n < 1000 ends by n + 1 { if n < 0 { 0 } else { g(n) } }
          proc g(n: i64) -> i64 where n < 1000 ends by n { if n <= 0 { 0 } else { call(proc(x) => f(n - 2)) } }
        }";
        let mut b = base.clone();
        let checked = b.first(text, false).pop().expect("one");
        assert_eq!(b.codes(&checked), [""; 0]);
        let none = changed(&checked, |f| FnDecl { decreases: None, ..f.clone() });
        assert_eq!(b.codes(&none), ["E2706"]);
        let same = changed(&checked, |f| FnDecl { decreases: Some(var(0)), ..f.clone() });
        assert!(!b.codes(&same).is_empty());
        // Three circles that share members are one.
        let text = "rec {
          proc a(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { b(n - 1) + d(n - 1) } }
          proc b(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { a(n - 1) + c(n - 1) } }
          proc c(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { b(n - 1) } }
          proc d(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { a(n - 1) } }
        }";
        let mut b = base.clone();
        let checked = b.first(text, false).pop().expect("one");
        assert_eq!(b.codes(&checked), [""; 0]);
        for name in ["a", "b", "c", "d"] {
            let one = changed(&checked, |f| FnDecl { decreases: f.decreases.clone().filter(|_| *f.name != *name), ..f.clone() });
            assert_eq!(b.codes(&one), ["E2706"], "{name}");
        }
    });
}

/// A variable that is lent (7.5) is a finite value, too: a loop that goes on with a field of it ends, and one that gets the same view again, or
/// one of something else, is not known to.
#[test]
fn a_loop_over_a_view_ends_as_one_over_a_value() {
    let walks = [
        "proc f(ref t: Tree) -> i64 {
           loop (ref at: Tree = t, n: i64 = 0) -> i64 { match at { leaf => break(n), node(l, x) => continue(l, x) } }
         }",
        // The loop gives a view.
        "proc f(ref t: Tree) -> ref Tree { loop (ref at: Tree = t) -> Tree { match at { leaf => break(at), node(l, x) => continue(l) } } }",
        // A field of a field.
        "proc f(ref t: Tree) -> i64 {
           loop (ref at: Tree = t) -> i64 {
             match at { leaf => break(0), node(l, x) => match l { leaf => break(x), node(m, y) => if x < y { continue(l) } else { continue(m) } } }
           }
         }",
        // The view stays, and a number gets smaller.
        "proc f(ref t: Tree, n: i64) -> i64 {
           loop (ref at: Tree = t, n: i64 = n) -> i64 { if 0 < n { continue(at, n - 1) } else { break(depth(at)) } }
         }",
    ];
    let others = [
        "proc f(ref t: Tree) -> i64 { loop (ref at: Tree = t) -> i64 { match at { leaf => break(0), node(l, x) => continue(at) } } }",
        "proc f(ref t: Tree) -> i64 { loop (ref at: Tree = t) -> i64 { match at { leaf => break(0), node(l, x) => continue(t) } } }",
        // Another value. The first one has to be a part of both (E2553).
        "proc f(ref t: Tree, ref o: Tree) -> i64 {
           loop (ref at: Tree = either(t, o)) -> i64 { match at { leaf => break(0), node(l, x) => if x == 0 { continue(l) } else { continue(o) } } }
         }",
        // A part, but of what stays.
        "proc f(ref t: Tree) -> i64 { loop (ref at: Tree = t) -> i64 { match t { leaf => break(depth(at)), node(l, x) => continue(l) } } }",
        // Each round gets a part of the other one.
        "proc f(ref s: Tree, ref t: Tree) -> i64 {
           loop (ref a: Tree = either(s, t), ref b: Tree = either(t, s)) -> i64 { match a { leaf => break(depth(b)), node(l, x) => continue(b, l) } }
         }",
        // What a function gives may be all of it.
        "proc f(ref t: Tree) -> i64 { loop (ref at: Tree = t) -> i64 { match at { leaf => break(0), node(l, x) => continue(same(at)) } } }",
    ];
    with_base(|mut base| {
        base.take("fn depth(ref t: Tree) -> i64 { match t { leaf => 0, node(l, x) => 1 + depth(l) } }", false);
        base.take("fn same(ref t: Tree) -> ref Tree { t }", false);
        base.take("fn either(ref s: Tree, ref t: Tree) -> ref Tree { match s { leaf => t, node(l, x) => s } }", false);
        for text in walks {
            let mut b = base.clone();
            let checked = b.first(text, false).pop().expect("one");
            assert!(checked.fns().all(|f| f.ends == Ends::Always), "{text}");
            assert_eq!(b.codes(&checked), [""; 0], "{text}");
        }
        for text in others {
            let mut b = base.clone();
            let checked = b.first(text, false).pop().expect("one");
            assert!(checked.fns().all(|f| f.ends == Ends::Unsaid), "{text}");
            assert_eq!(b.codes(&checked), [""; 0], "{text}");
            let claimed = changed(&checked, |f| FnDecl { body: with_rounds(&f.body, &Rounds::Apart), ends: Ends::Always, ..f.clone() });
            assert_eq!(b.codes(&claimed), ["E2707"], "{text}");
        }
    });
}
