//! Values that are built one from another: each change of a vector has parts of the vector before it several times, so its normal form doubles
//! with each change. Neither checker may write it. And what they remember in its place holds only as long as what it depends on.

mod common;

use common::terms::{children, gl, map_terms, rewrite, with_children};
use vow_core::{Decl, Diag, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// Both checkers behind the library files that the programs need.
struct Both {
    names: Globals,
    kernel: Env,
    second: Rechecker,
}

impl Both {
    fn new(more: &str) -> Both {
        let mut both = Both { names: Globals::with_builtins(), kernel: Env::new(), second: Rechecker::new() };
        let mut files = common::std_sources();
        files.extend(["eq", "vec"].map(|f| (common::read(&common::repo().join(format!("std/{f}.vow"))), true)));
        files.push((more.to_string(), false));
        for (i, (text, library)) in files.iter().enumerate() {
            for d in both.parsed(i as u32, text, *library) {
                let d = both.kernel.check_decl(&d).unwrap_or_else(|e| panic!("{}: {e:?}", d.name()));
                both.second.add(&d).unwrap_or_else(|e| panic!("{}: {e:?}", d.name()));
            }
        }
        both
    }

    fn parsed(&mut self, file: u32, text: &str, library: bool) -> Vec<Decl> {
        let options = ParseOptions { allow_builtin: library, visible: None };
        parse_file(&mut self.names, file, text, &options).unwrap_or_else(|e| panic!("{e:?}\n{text}"))
    }

    /// The one declaration of `text`, checked by the kernel.
    fn checked(&mut self, text: &str) -> Result<Decl, Vec<Diag>> {
        let all = self.parsed(90, text, false);
        let [d] = &all[..] else { panic!("one declaration: {text}") };
        self.kernel.check_decl(d)
    }
}

/// A loop over a vector of records with `fields` numbers, which changes two elements in turns, `changes` times, each time from what the change
/// before has left.
fn chain(changes: usize, fields: usize) -> [String; 2] {
    let all = |f: &dyn Fn(usize) -> String| (0..fields).map(f).collect::<Vec<_>>().join(", ");
    let record = format!("type P{fields} {{ p({}) }}\n", all(&|j| format!("f{j}: i64")));
    let set = |to: &str, from: &str, at: &str, x: &str| {
        let args = format!("{from}, {at}, P{fields}.p({x})");
        format!("let {to} = vec.set({args}); ghost let _ = vec.len_set(P{fields}, {args});\n")
    };
    let mut body = String::from("let a = v[i - 2]; let b = v[i + 2];\n");
    body += &set("w0", "v", "i - 2", &all(&|j| format!("i64.xor(a.f{j}, b.f{j})")));
    for c in 1..changes {
        let (from, at) = (format!("w{}", c - 1), if c % 2 == 1 { "i - 2" } else { "i + 2" });
        body += &format!("let x{c} = {from}[i]; let y{c} = {from}[{at}];\n");
        body += &set(&format!("w{c}"), &from, at, &all(&|j| format!("y{c}.f{j} +% x{c}.f{}", (j + c) % fields)));
    }
    let ty = format!("vec.Vec(P{fields})");
    let kern = format!(
        "proc kern{changes}_{fields}(v: {ty}) -> {ty} {{
  let n = vec.len(v);
  loop (i: i64 = 2, v: {ty} = v) -> {ty} where 2 <= i, vec.len(v) == n {{
    if i < n - 2 {{
      {body}
      continue(i + 1, w{})
    }} else {{ break(v) }}
  }}
}}",
        changes - 1
    );
    [record, kern]
}

/// The steps of both checkers.
fn steps(fields: usize, changes: &[usize]) -> Vec<[u64; 2]> {
    let changes = changes.to_vec();
    vow_kernel::with_big_stack(move || {
        let mut both = Both::new(&chain(1, fields)[0]);
        let each = |k: &usize| {
            let d = both.checked(&chain(*k, fields)[1]).unwrap_or_else(|e| panic!("{k} changes of {fields} fields: {e:?}"));
            let kernel = both.kernel.steps();
            both.second.add(&d).unwrap_or_else(|e| panic!("{k} changes of {fields} fields, second checker: {e:?}"));
            [kernel, both.second.steps()]
        };
        changes.iter().map(each).collect()
    })
}

/// With twice the changes either checker took the square of the steps, and gave up after 20 million at the fourth.
#[test]
fn a_chain_of_changes_takes_steps_for_each_change() {
    for (fields, most) in [(2, [12_000, 7_000]), (8, [18_000, 10_000]), (16, [30_000, 16_000])] {
        let changes = [2, 4, 8, 16];
        for (k, used) in changes.iter().zip(steps(fields, &changes)) {
            println!("{k} changes of {fields} fields: {used:?}");
            for (who, used, most) in [("the kernel", used[0], most[0]), ("the second checker", used[1], most[1])] {
                assert!(used <= most * *k as u64, "{who} takes {used} steps for {k} changes of {fields} fields");
            }
        }
    }
}

/// What the pairs below are about: functions that come to a stop at a truth value, records, one of them with a proof, and two functions that
/// are one of their arguments. An `f` and a `g` that are variables have no body, so a fact about `f(x)` is one about `x` alone.
const ABOUT: &str = "type P { p(x: i64, y: i64) }
type B { b(n: i64, ghost h: Eq(Bool, n < 9, true), m: i64) }
fn pick(b: Bool) -> i64 { match b { true => 1, false => 2 } }
fn twice(b: Bool, c: Bool) -> i64 { match b { true => pick(c), false => pick(b) } }
fn mix(a: P, b: P) -> P { P.p(pick(a.x < b.y), twice(b.x < a.y, a.x < a.y)) }
fn lo(a: i64, b: i64) -> i64 { a }
fn hi(a: i64, b: i64) -> i64 { b }
";

/// Two programs that differ in one place: where the text of the right one has `{..}`, this is in it, and `other` is in the wrong one.
/// Both checkers accept the right one. The kernel refuses the text of the wrong one, and the second checker the term that the kernel made of the
/// right one with the same change in it.
fn pair(both: &mut Both, name: &str, (lets, fact, goal): (&str, &str, &str), other: &str) {
    let text = format!(
        "fn {name}(k: i64, m: i64, f: (p: P) -> i64, g: (h: (i: i64) -> i64) -> i64, e: (b: B) -> i64) -> Unit {{
  {lets}
  if {fact} {{ ghost let goal: Eq(Bool, {goal}, true) = auto; Unit.unit }} else {{ Unit.unit }}
}}"
    );
    let (from, to) = (text.rfind("{{").expect("a place"), text.rfind("}}").expect("its end"));
    let this = &text[from + 2..to];
    let [right, wrong] = [this, other].map(|x| format!("{}{x}{}", &text[..from], &text[to + 2..]));
    let made = both.checked(&right).unwrap_or_else(|e| panic!("{right}\n{e:?}"));
    let why = both.checked(&wrong.replacen(name, &format!("{name}_w"), 1)).err();
    let why = why.unwrap_or_else(|| panic!("the kernel accepts\n{wrong}"));
    assert!(why.iter().all(|d| d.code == "E2035"), "{wrong}\n{why:?}");

    // What stands in the last place of the text stands in the last one of the term.
    let is = |t: &Term| match t {
        Term::Int { value, .. } => value.to_string() == this,
        Term::Global { name, .. } => **name == *this,
        _ => false,
    };
    let changed = |at: usize| {
        let mut n = 0;
        let d = map_terms(&made, &mut |t| {
            rewrite(t, &mut |t| {
                n += usize::from(is(t));
                (is(t) && n == at).then(|| match &**t {
                    Term::Int { span, .. } => Term::Int { value: other.parse().expect("a number"), span: *span }.into(),
                    _ => gl(other),
                })
            })
        });
        (renamed(d, &format!("{name}_{at}")), n)
    };
    let (d, all) = changed(0);
    both.second.add(&d).unwrap_or_else(|e| panic!("{right}\n{e:?}"));
    assert!(all > 1, "{right}");
    let why = both.second.add(&changed(all).0).err();
    let why = why.unwrap_or_else(|| panic!("the second checker accepts\n{wrong}"));
    assert!(why.iter().all(|d| d.code == "E2631"), "{wrong}\n{why:?}");
}

fn renamed(d: Decl, name: &str) -> Decl {
    match d {
        Decl::Fn(mut f) => {
            f.name = name.into();
            Decl::Fn(f)
        }
        _ => unreachable!("only functions are here"),
    }
}

/// Programs in which a part of a fact is the same as another one, and the same programs where it is not.
#[test]
fn what_is_remembered_is_not_used_elsewhere() {
    vow_kernel::with_big_stack(|| {
        let b = &mut Both::new(ABOUT);
        let w = "let w = P.p(k, 71);";
        let xy = "let w = P.p(k, 71); let x = P.p(f(w), f(w)); let y = P.p(f(x), f(w));";
        let all: &[((&str, &str, &str), &str)] = &[
            // The value of a variable, and the same one written out.
            ((w, "f(w) < 5", "f(P.p(k, {{71}})) < 6"), "72"),
            ((w, "f(P.p(k, 71)) < 5", "lo(1, 2) == 1 && f(P.p({{lo}}(k, m), 71)) < 6"), "hi"),
            (("let w = P.p(k, 71); ghost let u = P.p(k, 71);", "f(w) < 5", "lo(1, 2) == 1 && f(P.p({{lo}}(k, m), u.y)) < 6"), "hi"),
            ((xy, "f(y) < 5", "f(P.p(f(P.p(f(w), f(w))), f(P.p(k, {{71}})))) < 6"), "72"),
            ((xy, "f(y) < 5", "f(P.p(f(P.p(f(w), f(P.p(k, {{71}})))), f(w))) < 6"), "72"),
            // Two values in the same place of the context, one after the other.
            (
                (
                    "let z = if k < m { let w = P.p(k, 71); if f(w) < 5 { ghost let goal: Eq(Bool, f(P.p(k, 71)) < 6, true) = auto; 1 } else { 2 } } else { 3 };
                    let w = P.p(k, 72);",
                    "f(w) < 5 && f(P.p(m, 72)) < 5",
                    "f(P.p(k, {{72}})) < 6",
                ),
                "71",
            ),
            // The same in a function, of its argument and of a variable of the context.
            ((w, "g(fn(i: i64) => f(P.p(i, k))) < 5", "lo(1, 2) == 1 && g(fn(i: i64) => f(P.p({{lo}}(i, k), w.x))) < 6"), "hi"),
            (
                (w, "g(fn(i: i64) => g(fn(j: i64) => f(P.p(i, j)))) < 5", "lo(1, 2) == 1 && g(fn(i: i64) => g(fn(j: i64) => f(P.p({{lo}}(i, j), j)))) < 6"),
                "hi",
            ),
            ((w, "g(fn(i: i64) => f(w) + i) < 5", "g(fn(j: i64) => f(P.p(k, {{71}})) + j) < 6"), "72"),
            // A part with a proof: another proof is no other value, and another number is one.
            (
                ("let z = 0;", "k < 9 && k < 8 && e(B.b(k, auto, 71)) < 5", "e(B.b(k, auto, {{71}})) < 6"),
                "72",
            ),
            // A proof of its own in each arm.
            (
                (
                    "let z = if k < 9 with h { e(B.b(k, h, 71)) } else { 0 };",
                    "z < 5",
                    "(if k < 9 with h { e(B.b(k, h, {{71}})) } else { 0 }) < 6",
                ),
                "72",
            ),
            // Calls that stop, one of them behind an arm that was taken.
            ((w, "f(mix(w, P.p(m, k))) < 5", "f(mix(P.p(k, {{71}}), P.p(m, k))) < 6"), "72"),
            ((w, "f(P.p(twice(true, k < 71), 1)) < 5", "f(P.p(pick(k < {{71}}), 1)) < 6"), "72"),
            ((w, "f(P.p(twice(k < m, k < 71), 1)) < 5", "f(P.p(twice(k < m, k < {{71}}), 1)) < 6"), "72"),
        ];
        for (i, (right, other)) in all.iter().enumerate() {
            pair(b, &format!("q{i}"), *right, other);
        }
    });
}

/// The functions of two records, of texts, floats, types and functions that the next pairs are about.
const MORE: &str = "type P { p(x: i64, y: i64) }
fn pick(b: Bool) -> i64 { match b { true => 1, false => 2 } }
fn kcip(b: Bool) -> i64 { match b { true => 2, false => 1 } }
fn rick(b: Bool) -> i64 { match b { false => 1, true => 2 } }
type Ab { aa, bb, cc }
fn is_aa(x: Ab) -> i64 { match x { aa => 1, _ => 2 } }
fn is_bb(x: Ab) -> i64 { match x { bb => 1, _ => 2 } }
";

/// Of a pair: the parameters, what stands before the proof, and the two values that are compared.
type Parts = (&'static str, &'static str, &'static str, &'static str);

/// A function with the last of `{}` in the text, and the two others, filled in differently: with `this` everywhere, and with `this` and then `other`.
/// Both checkers accept the first. The kernel refuses the second. The second checker refuses the term of the first with the last place as it
/// is in the term of the function that has `other` everywhere. The two have the same length, so places in the text are the same.
fn twins(both: &mut Both, name: &str, (params, lets, fact, goal): Parts, [this, other]: [&str; 2]) {
    assert_eq!(this.len(), other.len());
    let text = |name: &str, early: &str, late: &str| {
        let (lets, fact, goal) = (lets.replace("{}", early), fact.replace("{}", early), goal.replace("{}", late));
        format!(
            "fn {name}({params}) -> Unit {{ {lets}
  if {fact} < 5 {{ ghost let goal: Eq(Bool, {goal} < 6, true) = auto; Unit.unit }} else {{ Unit.unit }}
}}"
        )
    };
    let [a, b] = [(this, "a"), (other, "b")].map(|(x, n)| {
        let text = text(&format!("{name}{n}"), x, x);
        let d = both.checked(&text).unwrap_or_else(|e| panic!("{text}\n{e:?}"));
        both.second.add(&d).unwrap_or_else(|e| panic!("{text}\n{e:?}"));
        d
    });
    let wrong = text(&format!("{name}w"), this, other);
    let why = both.checked(&wrong).err().unwrap_or_else(|| panic!("the kernel accepts\n{wrong}"));
    assert!(why.iter().all(|d| d.code == "E2035"), "{wrong}\n{why:?}");

    let (Decl::Fn(mut a), Decl::Fn(b)) = (a, b) else { unreachable!("only functions are here") };
    let places = mix(&a.body, &b.body, usize::MAX).1;
    assert!(places > 1, "{wrong}");
    a.body = mix(&a.body, &b.body, places).0;
    let why = both.second.add(&renamed(Decl::Fn(a), &format!("{name}m"))).err();
    let why = why.unwrap_or_else(|| panic!("the second checker accepts\n{wrong}"));
    assert!(why.iter().all(|d| d.code == "E2631"), "{wrong}\n{why:?}");
}

/// `a` with the place number `at`, from 1, of those where `b` is another term as it is there; and how many places there are.
fn mix(a: &TermRef, b: &TermRef, at: usize) -> (TermRef, usize) {
    let text = |t: &TermRef| format!("{t:?}");
    if text(a) == text(b) {
        return (a.clone(), 0);
    }
    let (x, y) = (children(a), children(b));
    if x.len() != y.len() || text(&with_children(a, y.clone())) != text(b) {
        return (if at == 1 { b } else { a }.clone(), 1);
    }
    let mut places = 0;
    let all = x.iter().zip(&y).map(|(x, y)| {
        let (t, n) = mix(x, y, at.wrapping_sub(places));
        places += n;
        t
    });
    let all = all.collect();
    (with_children(a, all), places)
}

/// For each part that a number has to depend on, a program that is right because two are the same, and one that is wrong because they differ there.
#[test]
fn what_differs_has_another_number() {
    vow_kernel::with_big_stack(|| {
        let both = &mut Both::new(MORE);
        let f = "b: Bool, c: Bool, k: i64, m: i64, f: (p: P) -> i64";
        let elim = "a: P, b: P, h: Eq(P, a, b), f: (p: P) -> i64, k: i64, m: i64";
        let elims = "f(Eq.elim(P, a, b, fn(x: P, e: Eq(P, a, x)) => P, h, P.p({}, 1)))";
        let all: &[(Parts, [&str; 2])] = &[
            // The domain of a function type, and its result.
            (("k: i64, s: (ghost T: Type, n: i64) -> i64", "", "s((x: {}) -> i64, k)", "s((x: {}) -> i64, k)"), ["i64 ", "Bool"]),
            (("k: i64, s: (ghost T: Type, n: i64) -> i64", "", "s((x: i64) -> {}, k)", "s((x: i64) -> {}, k)"), ["i64 ", "Bool"]),
            (("k: i64, s: (ghost T: Type, n: i64) -> i64", "", "s(({}x: i64) -> i64, k)", "s(({}x: i64) -> i64, k)"), ["      ", "ghost "]),
            (("s: (ghost x: Str) -> i64", "", "s({})", "s({})"), ["\"ab\"", "\"ba\""]),
            (("s: (x: f64) -> i64", "", "s({})", "s({})"), ["1.5", "2.5"]),
            (("s: (x: f64) -> i64", "", "s({})", "s({})"), ["(0.0) ", "(-0.0)"]),
            (("k: i64, s: (ghost T: Type(1), n: i64) -> i64", "", "s({}, k)", "s({}, k)"), ["Type", "Own "]),
            ((elim, "", elims, elims), ["k", "m"]),
            // Of a call that stops, the function, its argument, and the arm where it stops: behind a variable, and without one.
            ((f, "", "f(P.p({}(b), 0))", "f(P.p({}(b), 0))"), ["pick", "kcip"]),
            // The same results, of other arms.
            ((f, "", "f(P.p({}(b), 0))", "f(P.p({}(b), 0))"), ["pick", "rick"]),
            ((f, "let w = P.p({}(b), 0);", "f(w)", "f(P.p({}(b), 0))"), ["pick", "kcip"]),
            ((f, "let w = P.p(pick({}), 0);", "f(w)", "f(P.p(pick({}), 0))"), ["b", "c"]),
            (("x: Ab, f: (p: P) -> i64", "", "f(P.p({}(x), 0))", "f(P.p({}(x), 0))"), ["is_aa", "is_bb"]),
            (("x: Ab, f: (p: P) -> i64", "let w = P.p({}(x), 0);", "f(w)", "f(P.p({}(x), 0))"), ["is_aa", "is_bb"]),
        ];
        for (i, (text, two)) in all.iter().enumerate() {
            twins(both, &format!("r{i}"), *text, *two);
        }
    });
}

/// Values that are large when they are written out, `levels` tests one in the other.
fn large(levels: usize) -> String {
    let mut all = String::from(
        "type P { p(x: i64, y: i64) }
fn rec(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { rec(n - 1) + 1 } }
fn half(n: i64) -> i64 decreases n { if n <= 1 { 0 } else { half(n - 2) + 1 } }
fn w0(n: i64, a: i64) -> i64 { a }
",
    );
    for i in 1..=levels {
        let before = format!("w{}(n, a)", i - 1);
        all += &format!("fn w{i}(n: i64, a: i64) -> i64 {{ if rec(n) < {i} {{ {before} }} else {{ {before} +% 1 }} }}\n");
    }
    all
}

/// A fact that is too large to be written is left out after the steps of one fact, and the others prove the goal. It has few different parts.
#[test]
fn a_large_fact_leaves_steps_for_the_others() {
    vow_kernel::with_big_stack(|| {
        let mut both = Both::new(&large(24));
        let goal = "0 <= half(n) && (n < 0 || half(n) <= n) { auto }";
        for (i, h) in ["f(P.p(w20(m, a), 1)) < 5", "f(P.p(w24(m, a), 1)) < 5", "w24(m, a) < 5"].iter().enumerate() {
            let text = format!("fn t{i}(n: i64, f: (p: P) -> i64, m: i64, a: i64, ghost h: {h}) -> {goal}");
            let d = both.checked(&text).unwrap_or_else(|e| panic!("{text}\n{e:?}"));
            both.second.add(&d).unwrap_or_else(|e| panic!("{text}\n{e:?}"));
        }
    });
}

/// A comparison that is the value of a variable is still one that the solver reads.
#[test]
fn a_comparison_stays_one() {
    vow_kernel::with_big_stack(|| {
        let mut both = Both::new(&large(9));
        for (i, x) in ["w9(m, a)", "half(m)"].iter().enumerate() {
            let text = format!(
                "fn t{i}(i: i64, m: i64, a: i64, ghost h: i < {x}) -> i64 {{ let c = i < {x}; ghost let g: i <= {x} = auto; if c {{ 1 }} else {{ 2 }} }}"
            );
            let d = both.checked(&text).unwrap_or_else(|e| panic!("{text}\n{e:?}"));
            both.second.add(&d).unwrap_or_else(|e| panic!("{text}\n{e:?}"));
        }
    });
}
