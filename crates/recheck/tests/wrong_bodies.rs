//! Whole functions that are not what the text says, compared with the text (docs/LANGUAGE.md 9.6). The wrong ones are programs, too, so that the
//! term that is compared is one that both checkers accept. A variable `made_..` of a wrong program is one that elaboration could have made.

mod common;

use common::terms::*;
use common::texts::Checked;
use vow_core::{Decl, FnDecl, Overflow, Term, TermRef};
use vow_recheck::statement::Statements;

/// What a program needs, the text of `f`, and wrong programs for `f`.
struct Case {
    what: &'static str,
    needs: &'static str,
    right: &'static str,
    wrong: &'static [&'static str],
}

const fn case(what: &'static str, needs: &'static str, right: &'static str, wrong: &'static [&'static str]) -> Case {
    Case { what, needs, right, wrong }
}

const P: &str = "type P { p(x: i64, y: i64) }\nfn mk(a: i64) -> P { P.p(a + 1, 2) }\nproc say(n: i64) -> i64 { print_line(n); n }\n";
const G: &str = "fn g(a: i64, b: i64) -> i64 { a + b }\nproc say(n: i64) -> i64 { print_line(n); n }\nfn two(a: i64, b: i64) -> i64 { a -% b }\nproc ap(f: proc(n: i64) -> i64) -> i64 { 0 }\n";
const R: &str = "type R { ok(n: i64), bad(w: i64) }\nproc g(n: i64) -> R { if n < 0 { R.bad(n) } else { R.ok(n) } }\nproc say(n: i64) -> i64 { print_line(n); n }\nproc door.close(n: i64) -> Unit { print_line(n) }\n";
const D: &str = "type D { d(x: i64) }\nfn D.show(a: D) -> Str { $\"high{a.x}\" }\nfn low.show(a: D) -> Str { $\"low\" }\nfn D.at(a: D, i: i64) -> i64 where 0 <= i, i < 5 { a.x +% i }\ntype E { e(x: i64) }\nfn E.at(a: D, i: i64) -> i64 where 0 <= i, i < 5 { a.x -% i }\nfn E.show(ref a: Str) -> Str { \"E\" }\nfn low.len(ref v: vec.Vec(i64)) -> i64 { 1 }\n";
const W: &str = "type W : Own { w(n: i64) }\nproc W.free(w: W) { let w(n) = w; print_line(n); }\nfn W.drop(w: W) -> Unit { let w(_) = w; Unit.unit }\ntype R { ok(n: i64), bad(n: i64) }\nproc g(n: i64) -> R { if n < 0 { R.bad(n) } else { R.ok(n) } }\n";

/// In a package where a sum that does not fit stops the program.
const TRAP: &[Case] = &[
    // The function of an operator.
    case("a sum of `u64` that wraps around", "", "fn f(a: u64, b: u64) -> u64 { a + b }", &["fn f(a: u64, b: u64) -> u64 { a +% b }"]),
    case("one that should", "", "fn f(a: u64, b: u64) -> u64 { a -% b }", &["fn f(a: u64, b: u64) -> u64 { a - b }"]),
    case("a product of `i128`", "", "fn f(a: i128, b: i128) -> i128 { a * b }", &["fn f(a: i128, b: i128) -> i128 { a *% b }"]),
    case(
        "the function of the library for a sum of `i64`",
        "",
        "fn f(a: i64, b: i64) -> i64 { a + b }",
        &["fn f(a: i64, b: i64) -> i64 { std.Add.add(a, b) }", "fn f(a: i64, b: i64) -> i64 { a +% b }"],
    ),
    case("one for `==`", "", "fn f(a: i64, b: i64) -> Bool { a == b }", &["fn f(a: i64, b: i64) -> Bool { std.Equal.eq(a, b) }"]),
    case("one for `<=`", "", "fn f(ref a: Str, ref b: Str) -> Bool { a <= b }", &["fn f(ref a: Str, ref b: Str) -> Bool { std.Ord.le(a, b) }"]),
    case("a sum in a constant", "", "const f: i64 = 5 + 6;", &["const f: i64 = 5 +% 6;"]),
    case("one in a list", "", "const f: vec.Table(i64, _) = [1 + 2, 5];", &["const f: vec.Table(i64, _) = [1 +% 2, 5];"]),
    // The function of a form.
    case("the text of a value", D, "proc f(a: D) { print_line($\"{a}!\") }", &["proc f(a: D) { print_line($\"{low.show(a)}!\") }"]),
    case(
        "the text of a text",
        D,
        "proc f(ref a: Str) { print_line($\"{a}!\") }",
        &["proc f(ref a: Str) { print_line($\"{E.show(a)}!\") }", "proc f(ref a: Str) { print_line($\"{std.show_str(a)}!\") }"],
    ),
    case("the text of a number", D, "fn f(a: i64) -> Str { $\"{a}\" }", &["fn f(a: i64) -> Str { $\"{std.Show.show(a)}\" }"]),
    case("the element of a value", D, "fn f(a: D) -> i64 { a[1] }", &["fn f(a: D) -> i64 { E.at(a, 1) }"]),
    case(
        "the number of elements",
        D,
        "proc f(ref v: vec.Vec(i64)) -> i64 { for _ in v with n: i64 = 0 { n +% 1 } }",
        &["proc f(ref v: vec.Vec(i64)) -> i64 { for _ in 0..low.len(v) with n: i64 = 0 { n +% 1 } }"],
    ),
    // What can end the program, in another branch or not in the text.
    case(
        "a sum out of its branch",
        G,
        "proc f(a: i64, b: i64) -> i64 { if a < 0 { a + b } else { 0 } }",
        &[
            "proc f(a: i64, b: i64) -> i64 { let made_q = a + b; if a < 0 { made_q } else { 0 } }",
            "proc f(a: i64, b: i64) -> i64 { let made_q = i64.add_must_fit(a, b); if a < 0 { i64.add_exact(a, b, made_q) } else { 0 } }",
        ],
    ),
    case(
        "a call out of its branch",
        G,
        "fn f(a: i64, b: i64) -> i64 { if a < 0 { g(a, b) } else { 0 } }",
        &["fn f(a: i64, b: i64) -> i64 { let made_q = g(a, b); if a < 0 { made_q } else { 0 } }"],
    ),
    case(
        "a sum from behind `&&`",
        G,
        "fn f(a: i64, b: i64) -> Bool { a < 3 && a + b < 7 && b < 3 }",
        &["fn f(a: i64, b: i64) -> Bool { let made_q = a + b < 7; a < 3 && made_q && b < 3 }"],
    ),
    case(
        "a sum out of an arm",
        G,
        "fn f(o: option.Option(i64), b: i64) -> i64 { match o { some(x) => x, none => b + 1 } }",
        &["fn f(o: option.Option(i64), b: i64) -> i64 { let made_q = b + 1; match o { some(x) => x, none => made_q } }"],
    ),
    case(
        "a sum out of a loop",
        G,
        "proc f(a: i64, n: i64) -> i64 { for i in 0..n with s: i64 = 0 { s +% (a + 1) } }",
        &["proc f(a: i64, n: i64) -> i64 { let made_q = a + 1; for i in 0..n with s: i64 = 0 { s +% made_q } }"],
    ),
    case(
        "a sum out of a function that is never called",
        G,
        "proc f(a: i64) -> i64 { ap(proc(n) => a * a) }",
        &["proc f(a: i64) -> i64 { let made_q = a * a; ap(proc(n) => made_q) }"],
    ),
    case(
        "a sum that is not there",
        G,
        "proc f(a: i64, b: i64) -> i64 { a -% b }",
        &[
            "proc f(a: i64, b: i64) -> i64 { let made_q = a + b; a -% b }",
            "proc f(a: i64, b: i64) -> i64 { let made_q = g(a, b); a -% b }",
            "proc f(a: i64, b: i64) -> i64 { let made_q = io.print_i64(a); a -% b }",
        ],
    ),
    case(
        "a value without a name left out",
        G,
        "fn f(a: i64, b: i64) -> i64 { let _ = g(a, b); a }",
        &["fn f(a: i64, b: i64) -> i64 { a }"],
    ),
    // In front of an effect that stands further left.
    case(
        "a sum in front of a proc",
        G,
        "proc f(a: i64, b: i64) -> i64 { two(say(a), a + b) }",
        &[
            "proc f(a: i64, b: i64) -> i64 { let made_q = a + b; let made_p = say(a); two(made_p, made_q) }",
            "proc f(a: i64, b: i64) -> i64 { let made_q = i64.add_must_fit(a, b); let made_p = say(a); two(made_p, i64.add_exact(a, b, made_q)) }",
        ],
    ),
    case(
        "a call in front of a proc",
        G,
        "proc f(a: i64, b: i64) -> i64 { two(say(a), g(a, b)) }",
        &["proc f(a: i64, b: i64) -> i64 { let made_q = g(a, b); let made_p = say(a); two(made_p, made_q) }"],
    ),
    case(
        "a sum in front of a `?`",
        R,
        "proc f(n: i64, m: i64) -> R { R.ok(g(n)? -% (m + 1)) }",
        &["proc f(n: i64, m: i64) -> R { let made_q = m + 1; let made_p = g(n)?; R.ok(made_p -% made_q) }"],
    ),
    // The value that a `with` changes.
    case("a value of which no field is left", P, "fn f(a: i64) -> P { mk(a) with { x = 1, y = 2 } }", &["fn f(a: i64) -> P { P.p(1, 2) }"]),
    case(
        "one behind a proc",
        P,
        "proc f(a: i64) -> P { mk(say(a)) with { x = 1, y = 2 } }",
        &["proc f(a: i64) -> P { let made_q = say(a); P.p(1, 2) }"],
    ),
    // What a `?` does with a failure.
    case(
        "a proc with the name of one that frees",
        R,
        "proc f(n: i64) -> R { let a = g(n)?; R.ok(a) }",
        &["proc f(n: i64) -> R { match g(n) { ok(a) => R.ok(a), bad(w) => { let made_q = door.close(w); R.bad(w) } } }"],
    ),
    case(
        "what is freed, and in which order",
        W,
        "proc f(n: i64) -> R { let a = W.w(1); let b = W.w(2); let x = g(n)?; W.free(a); W.free(b); R.ok(x) }",
        &[
            "proc f(n: i64) -> R { let a = W.w(1); let b = W.w(2); match g(n) { bad(e) => { W.drop(b); W.free(a); R.bad(e) }, ok(x) => { W.free(a); W.free(b); R.ok(x) } } }",
            "proc f(n: i64) -> R { let a = W.w(1); let b = W.w(2); match g(n) { bad(e) => { W.free(a); W.free(b); R.bad(e) }, ok(x) => { W.free(a); W.free(b); R.ok(x) } } }",
        ],
    ),
    case(
        "what is freed in a vector",
        W,
        "proc f(n: i64, v: vec.Vec(W), u: vec.Vec(i64)) -> R { let x = g(n)?; vec.drain(v, W.free); vec.drop(u); R.ok(x) }",
        &["proc f(n: i64, v: vec.Vec(W), u: vec.Vec(i64)) -> R { match g(n) { bad(e) => { vec.drop(u); vec.free_all(v, W.drop); R.bad(e) }, ok(x) => { vec.drain(v, W.free); vec.drop(u); R.ok(x) } } }"],
    ),
    // A proc runs also if its result is a proof.
    case(
        "a proc that gives a proof",
        G,
        "proc f(a: i64, b: i64) -> 0 <= 1 { print_line(a + b); auto }",
        &["proc f(a: i64, b: i64) -> 0 <= 1 { print_line(a +% b); auto }"],
    ),
    case(
        "a call of one",
        "proc p(n: i64) -> 0 <= 1 { print_line(n); auto }",
        "proc f(a: i64, b: i64) -> i64 { let h = p(a); let k = p(b); a }",
        &[
            "proc f(a: i64, b: i64) -> i64 { let k = p(b); let h = p(a); a }",
            "proc f(a: i64, b: i64) -> i64 { let h = p(a); a }",
            "proc f(a: i64, b: i64) -> i64 { let h = p(a); let k = p(b); let made_q = p(b); a }",
        ],
    ),
];

/// In one where it wraps around.
const WRAP: &[Case] = &[
    case("a sum of `u64`", "", "fn f(a: u64, b: u64) -> u64 { a + b }", &["fn f(a: u64, b: u64) -> u64 { std.Add.add(a, b) }"]),
    case("a sum of `i64`", "", "fn f(a: i64, b: i64) -> i64 { a + b }", &["fn f(a: i64, b: i64) -> i64 { std.Add.add(a, b) }"]),
];

/// Programs that are what their text says, though the term has another shape.
const SAME: &[&str] = &[
    // Brackets or a block around what stands behind `&&` and `||`.
    "proc f(n: i64) -> Bool { p(1) && (p(2) && p(3)) }",
    "proc f(n: i64) -> Bool { p(1) || (p(2) || p(3)) }",
    "proc f(n: i64) -> Bool { n < 5 && (n < 6 && p(3)) }",
    "proc f(n: i64) -> Bool { p(1) && { p(2) && p(3) } }",
    "proc f(n: i64) -> Bool { (p(1) && p(2)) && ((p(3) || p(4)) && (p(5) && n < 3)) }",
    "proc f(n: i64) -> Bool { p(1) && { let m = q(2); p(m) && (m < 3 && p(n)) } }",
    "fn f(a: Eq(Bool, true && (true && true), true)) -> Bool { true && (true && true) }",
    // Nothing of a law runs, so nothing in front of it has to be found.
    "fn f(a: By, b: By, h: a <= b) -> a in mean(a, b)..=b || true { let k = mean(a, b) in a..b; auto }",
    // A type of the program with a name of the library.
    "type set.Set : Own { set(t: Str) }
     proc set.free(s: set.Set) -> Unit { let set(t) = s; Str.drop(t); print_line(1); }
     proc f(n: i64) -> E { let a = set.Set.set(Str.from_i64(n)); let k = e(n)?; set.free(a); E.ok(k) }",
    // The value of a `with`.
    "proc f(u: u64, r: P) -> i64 { let a = (if u < 3 { r } else { P.p(1, 2) }) with { x = 1 }; a.x }",
    "proc f(a: i64) -> P { mk(q(a)) with { x = 1, y = 2 } }",
    "fn f(a: i64) -> P { let h = mk(a) with { x = 1 } with { y = 3 }; h }",
    "proc f(a: i64, r: P) -> P { let h = (r with { x = q(1) }) with { y = 3, x = q(a) }; h }",
    // The type of a value that is computed, where another variable says it.
    "proc f(u: u64, n: i64) -> i64 { let x = if u < 3 { 1 } else { match n { 1 => 4, _ => 8 } }; x }",
    "proc f(u: u64, n: i64) -> i64 { let x = match q(n) { 1 => if u < 3 { q(5) } else { 4 }, _ => q(8) }; x }",
    // An interface whose operands stand the other way round, with a `?` or a proc in them.
    "proc f(n: i64) -> E { let x = By.of(q(1)) < By.of(e(n)?); let y = By.of(q(1)) >= By.of(e(3)?); E.ok(if x && y { 1 } else { 2 }) }",
    // The test of a sum behind the first half of a range.
    "proc f(n: i64) -> Bool { let x = q(n) in q(3)..(-(-n)); x }",
    "proc f(n: i64) -> Bool { q(n) in 3..=(n * n + 1) }",
];

const NEEDS_SAME: &str = "type P { p(x: i64, y: i64) }
type E { ok(n: i64), bad(w: i64) }
type By { of(n: i64) }
instance std.Ord(By) { fn le(a, b) { a.n <= b.n } }
instance std.Equal(By) { fn eq(a, b) { a.n == b.n } }
fn mean(a: By, b: By) -> By { By.of(a.n + b.n) }
fn mk(a: i64) -> P { P.p(a + 1, 2) }
proc p(n: i64) -> Bool { print_line(n); n < 9 }
proc q(n: i64) -> i64 { print_line(n); n }
proc e(n: i64) -> E { if n < 0 { E.bad(n) } else { E.ok(n) } }
";

fn library() -> Checked {
    let mut c = Checked::new();
    let names = ["builtins", "std", "operators", "eq", "option", "vec", "table/key", "u64", "i128"];
    for (file, name) in (0..).zip(names) {
        c.globals.set_overflow(file, Overflow::Trap);
        c.add(&common::read(&common::repo().join(format!("std/{name}.vow"))), true);
    }
    c
}

fn with(library: &Checked, text: &str, overflow: Overflow) -> Result<Checked, String> {
    let mut c = library.clone();
    c.globals.set_overflow(u32::try_from(c.texts.len()).expect("few files"), overflow);
    c.try_add(text, false)?;
    Ok(c)
}

/// The variables with a name like those of elaboration.
fn renamed(t: &TermRef) -> TermRef {
    rewrite(t, &mut |n| match &**n {
        Term::Let { mult, name, ty, val, body, run, span } if name.starts_with("made_") => Some(mk(Term::Let {
            mult: *mult,
            name: format!("%{name}").as_str().into(),
            ty: ty.as_ref().map(renamed),
            val: renamed(val),
            body: renamed(body),
            run: *run,
            span: *span,
        })),
        _ => None,
    })
}

/// What the comparison with `texts` says of the declarations of the last file, or only of `f`.
fn compared(c: &Checked, texts: &[String], overflow: Overflow, only_f: bool) -> Vec<String> {
    let mut s = Statements::default();
    let last = u32::try_from(texts.len() - 1).expect("few files");
    for (file, text) in (0..).zip(texts) {
        s.read(file, text);
        s.imports(file, 0..file);
    }
    c.derived.iter().for_each(|(span, text)| s.read_derived(*span, text));
    s.overflows(last, overflow);
    let mut out = Vec::new();
    for d in c.names.iter().chain(&c.members).filter_map(|n| c.env.decl(n)) {
        if d.span().file != last || (only_f && **d.name() != *"f") {
            continue;
        }
        let d = match d {
            Decl::Fn(f) => Decl::Fn(FnDecl { body: renamed(&f.body), ..f.clone() }),
            d => d.clone(),
        };
        match s.compare(&d, &|n| c.env.decl(n)) {
            Ok(unsure) => out.extend(unsure.iter().map(|u| format!("not compared: `{}`: {}", u.name, u.what))),
            Err(wrong) => out.extend(wrong.iter().map(|d| format!("{}: {}", d.code, d.message))),
        }
    }
    out
}

fn all_are_told_of(cases: &[Case], overflow: Overflow) {
    vow_kernel::with_big_stack(|| {
        let library = library();
        let mut bad = Vec::new();
        for Case { what, needs, right, wrong } in cases {
            let c = with(&library, &format!("{needs}{right}"), overflow).unwrap_or_else(|e| panic!("{what}: {e}"));
            let said = compared(&c, &c.texts, overflow, false);
            if !said.is_empty() {
                bad.push(format!("{what}: a difference where there is none: {said:?}"));
            }
            for text in *wrong {
                let w = with(&library, &format!("{needs}{text}"), overflow).unwrap_or_else(|e| panic!("{what}: {text}: {e}"));
                let said = compared(&w, &c.texts, overflow, true);
                if !said.iter().any(|m| m.starts_with("E4109: the checked ")) {
                    bad.push(format!("{what}: nothing is said of `{text}`: {said:?}"));
                }
            }
        }
        assert!(bad.is_empty(), "{}", bad.join("\n"));
    });
}

#[test]
fn a_function_that_is_not_the_one_of_the_text_is_told_of() {
    all_are_told_of(TRAP, Overflow::Trap);
    all_are_told_of(WRAP, Overflow::Wrap);
}

#[test]
fn another_shape_is_no_difference() {
    vow_kernel::with_big_stack(|| {
        let library = library();
        let mut bad = Vec::new();
        for text in SAME {
            let c = with(&library, &format!("{NEEDS_SAME}{text}"), Overflow::Trap).unwrap_or_else(|e| panic!("{text}: {e}"));
            let said = compared(&c, &c.texts, Overflow::Trap, false);
            if !said.is_empty() {
                bad.push(format!("{text}\n  {said:?}"));
            }
        }
        assert!(bad.is_empty(), "{}", bad.join("\n"));
    });
}

/// A value whose type has a function that frees it is not taken apart, unless that function stands further down.
#[test]
fn a_function_that_frees_counts_from_its_place_on() {
    const TYPES: &str = "type V : Own { ok(t: Str), bad }
type E { ok(n: i64), bad(w: i64) }
proc v(n: i64) -> V { if n < 3 { V.ok(Str.from_i64(n)) } else { V.bad } }
proc e(n: i64) -> E { if n < 0 { E.bad(n) } else { E.ok(n) } }
proc gone(v: V) -> i64 { match v { ok(t) => { Str.drop(t); 1 }, bad => 0 } }\n";
    const FREE: &str = "proc V.free(v: V) -> Unit { let n = gone(v); print_line(n); }\n";
    const F: &str = "proc f(n: i64) -> E { let a = v(n); let k = e(n)?; E.ok(gone(a) +% k) }\n";
    vow_kernel::with_big_stack(|| {
        let library = library();
        let [first, last] = [format!("{TYPES}{FREE}{F}"), format!("{TYPES}{F}{FREE}")]
            .map(|text| with(&library, &text, Overflow::Trap).unwrap_or_else(|e| panic!("{e}")));
        for c in [&first, &last] {
            assert_eq!(compared(c, &c.texts, Overflow::Trap, false), [""; 0]);
        }
        let said = compared(&last, &first.texts, Overflow::Trap, true);
        assert!(said.iter().any(|m| m.starts_with("E4109: the checked body of `f`")), "{said:?}");
    });
}

struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }

    /// A condition of `&&` and `||`, with procs, brackets and blocks. Each has a number of its own.
    fn condition(&mut self, depth: u64, number: &mut u64) -> String {
        *number += 1;
        let i = *number;
        if depth == 0 {
            return match self.below(7) {
                0 => format!("n < {i}"),
                1 | 2 => format!("p({i})"),
                3 => format!("n in {i}..n +% 99"),
                4 => format!("n in {i}..q(3)"),
                5 => format!("q({i}) in 1..5"),
                _ => format!("!p({i})"),
            };
        }
        let op = ["&&", "||"][self.below(2) as usize];
        let operands: Vec<String> = (0..2 + self.below(2))
            .map(|_| {
                let depth = self.below(depth);
                let of = self.condition(depth, number);
                match self.below(4) {
                    0 => format!("{{ {of} }}"),
                    1 => format!("{{ let m = {of}; m }}"),
                    _ => format!("({of})"),
                }
            })
            .collect();
        operands.join(&format!(" {op} "))
    }
}

#[test]
fn conditions_with_brackets_and_procs_are_compared() {
    vow_kernel::with_big_stack(|| {
        let library = library();
        let mut random = Random(0x9E37_79B9_7F4A_7C15);
        let (mut text, mut others, mut numbers) = (NEEDS_SAME.to_string(), Vec::new(), Vec::new());
        for i in 0..300 {
            let depth = 1 + random.below(3);
            let mut n = 0;
            let of = random.condition(depth, &mut n);
            text += &format!("proc c{i}(n: i64) -> Bool {{ {of} }}\n");
            others.push(of);
            numbers.push(n);
        }
        let c = with(&library, &text, Overflow::Trap).unwrap_or_else(|e| panic!("{e}"));
        let said = compared(&c, &c.texts, Overflow::Trap, false);
        assert!(said.is_empty(), "{}", said.join("\n"));
        // With the operands of each `&&` and `||` around, each is another program.
        let mut texts = c.texts.clone();
        let mut changed = NEEDS_SAME.to_string();
        for (i, of) in others.iter().enumerate() {
            changed += &format!("proc c{i}(n: i64) -> Bool {{ {} }}\n", of.replace("&&", "@").replace("||", "&&").replace('@', "||"));
        }
        *texts.last_mut().expect("one") = changed;
        let said = compared(&c, &texts, Overflow::Trap, false);
        assert_eq!(said.iter().filter(|m| m.starts_with("E4109: the checked body")).count(), others.len(), "{said:?}");
    });
}

/// The table of the second checker, which is written on its own, has the functions that the compiler takes for an `e?`.
#[test]
fn the_functions_that_free_are_those_of_the_compiler() {
    let mut types = vec!["W".to_string(), "my.Own".to_string()];
    for entry in std::fs::read_dir(common::repo().join("std")).expect("the library") {
        let path = entry.expect("a file").path();
        if path.extension().is_some_and(|e| e == "vow") {
            let text = common::read(&path);
            let names = text.lines().filter_map(|l| l.trim_start().strip_prefix("type "));
            types.extend(
                names.map(|l| l.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.')).next().expect("a name").to_string()),
            );
        }
    }
    assert!(types.iter().any(|t| t == "set.Set") && types.len() > 100, "{}", types.len());
    for of in types.iter().map(String::as_str).chain(["Str", "Array", "Bytes", "I32s", "I16s", "F32s"]) {
        let (one, with) = vow_core::passing::free(of);
        assert_eq!(vow_recheck::freeing::functions_of(of), [one, with], "{of}");
    }
}
