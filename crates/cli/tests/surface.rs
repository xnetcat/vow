//! The short forms of LANGUAGE.md 3 in whole programs: what they mean when they run,
//! what `auto` learns from them in both checkers, and the ways to misuse them.

mod common;
use common::*;

fn write(dir: &TempDir, src: &str) -> String {
    let file = dir.path("p.vow");
    std::fs::write(&file, src).expect("write");
    s(&file).to_string()
}

/// Runs `src` with and without the optimiser; the status and the output.
fn runs(src: &str) -> (i32, String) {
    let dir = TempDir::new("surface");
    let file = write(&dir, src);
    let out = vow(&["run", &file, "--no-cache"]);
    let plain = vow(&["run", &file, "--no-cache", "--no-opt"]);
    assert_eq!((out.status, &out.stdout), (plain.status, &plain.stdout), "{}", out.stderr);
    assert_ne!(out.status, Some(125), "{src}\n{}", out.stderr);
    (out.status.unwrap_or(-1), out.stdout)
}

/// `src` is accepted by both checkers.
fn accepted(src: &str) {
    let dir = TempDir::new("surface");
    let out = vow(&["check", &write(&dir, src), "--no-cache"]);
    assert_eq!(out.status, Some(0), "{src}\n{}", out.stderr);
}

/// The diagnostics of `src`, which must be rejected with `code` first.
fn rejected(src: &str, code: &str) -> String {
    let dir = TempDir::new("surface");
    let out = vow(&["check", &write(&dir, src), "--no-cache"]);
    assert_eq!(out.status, Some(1), "{src}\n{}", out.stdout);
    let first = out.stderr.lines().next().unwrap_or("");
    assert!(first.contains(&format!("error[{code}]")), "{src}\n{}", out.stderr);
    out.stderr
}

// ----- operators -----------------------------------------------------------------------

#[test]
fn precedence_and_order_of_evaluation() {
    let (status, out) = runs(
        "proc show(x: i64) -> i64 { io.print_i64(x); x }\n\
         proc say(x: i64, b: Bool) -> Bool { io.print_i64(x); b }\n\
         proc main() -> i64 {\n\
           let a = show(1) + show(2) * show(3) - show(4);\n\
           let b = say(10, true) && say(11, false) && say(12, true);\n\
           let c = say(20, false) || say(21, true) || say(22, true);\n\
           let d = say(30, false) && say(31, true) || say(32, true);\n\
           let e = !say(40, true) || say(41, false);\n\
           if a == 3 && !b && c && d && !e { 7 } else { 1 }\n\
         }\n",
    );
    assert_eq!(status, 7);
    assert_eq!(out.split_whitespace().collect::<Vec<_>>(), "1 2 3 4 10 11 20 21 30 32 40 41".split(' ').collect::<Vec<_>>());
}

/// An operand that is not evaluated takes nothing and frees nothing: what it would consume is
/// left, so the ownership rules see a branch.
#[test]
fn a_skipped_operand_does_not_consume() {
    let take = "proc take(s: Str) -> Bool { Str.drop(s); true }\n";
    rejected(&format!("{take}proc f(b: Bool, s: Str) -> Bool {{ b && take(s) }}"), "E2504");
    accepted(&format!("{take}proc f(b: Bool, s: Str) -> Bool {{ take(s) && b }}"));
}

// ----- what `auto` learns --------------------------------------------------------------

#[test]
fn a_branch_knows_its_condition() {
    accepted(
        "fn both(n: i64, ref a: Array(i64, n), i: i64) -> i64 {\n\
           if 0 <= i && i < n { Array.get(i64, n, a, i, auto, auto) } else { 0 }\n\
         }\n\
         fn neither(n: i64, ref a: Array(i64, n), i: i64) -> i64 {\n\
           if i < 0 || i >= n { 0 } else { Array.get(i64, n, a, i, auto, auto) }\n\
         }\n\
         fn nested(n: i64, ref a: Array(i64, n), i: i64, j: i64) -> i64 {\n\
           if !(i < 0 || !(i < n && !(j < 0 || n <= j))) { Array.get(i64, n, a, i, auto, auto) + Array.get(i64, n, a, j, auto, auto) } else { 0 }\n\
         }\n\
         fn named(n: i64, ref a: Array(i64, n), i: i64) -> i64 {\n\
           if 0 <= i && i < n with h { ghost let k: Eq(Bool, 0 <= i && i < n, true) = h; Array.get(i64, n, a, i, auto, auto) } else { 0 }\n\
         }\n\
         fn split(n: i64, ref a: Array(i64, n), i: i64) -> i64 {\n\
           let inside = 0 <= i && i < n;\n\
           if inside { Array.get(i64, n, a, i, auto, auto) } else { 0 }\n\
         }\n\
         fn by_match(n: i64, ref a: Array(i64, n), i: i64) -> i64 {\n\
           match 0 <= i && i < n { true => Array.get(i64, n, a, i, auto, auto), false => 0 }\n\
         }\n\
         fn down(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { 1 + down(n - 1) } }\n",
    );
}

/// The second operand is evaluated when the first has decided nothing, so it knows that.
#[test]
fn an_operand_knows_the_ones_before_it() {
    accepted(
        "fn is(n: i64, ref a: Array(i64, n), i: i64, x: i64) -> Bool { 0 <= i && i < n && Array.get(i64, n, a, i, auto, auto) == x }\n\
         fn is_not(n: i64, ref a: Array(i64, n), i: i64, x: i64) -> Bool { i < 0 || i >= n || Array.get(i64, n, a, i, auto, auto) != x }\n",
    );
    for wrong in ["0 <= i || i < n && ", "0 <= i && i <= n && ", "i < 0 && i >= n || ", "0 <= i && !(i < n) && "] {
        let src = format!("fn is(n: i64, ref a: Array(i64, n), i: i64) -> Bool {{ {wrong}Array.get(i64, n, a, i, auto, auto) == 1 }}");
        rejected(&src, "E2035");
    }
}

/// The equations of truth values that hold, and close variants that do not.
#[test]
fn laws_of_truth_values() {
    let law = |l: &str, r: &str| format!("fn law(p: Bool, q: Bool, r: Bool, x: i64, y: i64) -> Eq(Bool, {l}, {r}) {{ auto }}");
    for (l, r) in [
        ("p && q", "q && p"),
        ("!(p && q)", "!p || !q"),
        ("p && (q || r)", "p && q || p && r"),
        ("!!p", "p"),
        ("p && !p", "false"),
        ("x < y", "!(y <= x)"),
        ("x != y", "x < y || y < x"),
        ("if p { x } else { y } == x || x != y", "true"),
        ("(if p { q } else { r }) || !q || !r", "true"),
    ] {
        accepted(&law(l, r));
    }
    for (l, r) in [
        ("p && q", "p || q"),
        ("!(p && q)", "!p && !q"),
        ("p", "q"),
        ("p", "true"),
        ("p && !q", "false"),
        ("x < y", "!(y < x)"),
        ("x < y || y < x", "true"),
        ("p", "!p"),
        ("true", "false"),
    ] {
        rejected(&law(l, r), "E2035");
    }
}

/// Whether the branches of an `if` name their proof does not matter to what the `if` is,
/// unless a branch uses it.
#[test]
fn a_proof_that_is_not_used_does_not_tell_two_choices_apart() {
    let pick = "fn pick(b: Bool, x: Unit, y: Unit) -> Unit { if b { x } else { y } }\n";
    accepted(&format!(
        "{pick}fn same(b: Bool, x: Unit, y: Unit) -> Eq(Unit, pick(b, x, y), if b with h {{ x }} else {{ y }}) {{ refl(Unit, pick(b, x, y)) }}\n\
         fn same2(b: Bool, x: Unit, y: Unit) -> Eq(Unit, pick(b, x, y), match b {{ false => y, true => x }}) {{ refl(Unit, pick(b, x, y)) }}\n"
    ));
    rejected(
        &format!("{pick}fn other(b: Bool, x: Unit, y: Unit) -> Eq(Unit, pick(b, x, y), if b with h {{ y }} else {{ y }}) {{ refl(Unit, pick(b, x, y)) }}\n"),
        "E2002",
    );
    // The branch is a function of its proof, and the two functions differ.
    let using = |e: &str| {
        format!(
            "fn at(b: Bool, x: Unit, ghost p: Eq(Bool, b, true), u: Unit) -> Unit {{ if b {{ x }} else {{ u }} }}\n\
             fn law(b: Bool, x: Unit, ghost q: Eq(Bool, b, true)) -> Eq(Unit, if b with h {{ at(b, x, h, x) }} else {{ x }}, {e}) {{ refl(Unit, {e}) }}\n"
        )
    };
    accepted(&using("if b with k { at(b, x, k, x) } else { x }"));
    rejected(&using("if b { x } else { x }"), "E2002");
}

// ----- final arguments left out ----------------------------------------------------------

#[test]
fn facts_at_the_end_may_be_left_out() {
    let (status, _) = runs(
        "type Small { mk(n: i64, ghost lo: Eq(Bool, 0 <= n, true), ghost hi: Eq(Bool, n < 10, true)) }\n\
         axiom same: (n: i64) -> (ghost p: Eq(Bool, 0 <= n, true)) -> Eq(i64, n, n);\n\
         fn yes(ghost p: Eq(Bool, 1 <= 2, true)) -> i64 { 1 }\n\
         fn down(n: i64, ghost p: Eq(Bool, 0 <= n, true)) -> i64 decreases n { if n == 0 { 0 } else { 1 + down(n - 1) } }\n\
         proc sum(n: i64, ref a: Array(i64, n)) -> i64 {\n\
           loop (i: i64 = 0, s: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = auto) -> i64 {\n\
             if i < n { continue(i + 1, s + Array.get(i64, n, a, i)) } else { break(s) }\n\
           }\n\
         }\n\
         proc main() -> i64 {\n\
           let a = Array.new(i64, 4, 3);\n\
           let a = Array.set(i64, 4, a, 1, i64.div(9, 2));\n\
           let s = sum(4, a);\n\
           Array.drop(i64, 4, a);\n\
           ghost let e = same(4);\n\
           ghost let u = down.unfold(3);\n\
           match Small.mk(7) { mk(n, lo, hi) => s + n + yes() + down(3) }\n\
         }\n",
    );
    assert_eq!(status, 13 + 7 + 1 + 3);
    // Some of them, from the end.
    accepted("fn f(n: i64, ref a: Array(i64, n), i: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 { if i < n { Array.get(i64, n, a, i, lo) } else { 0 } }");
}

/// What is left out is still proved, and the message names it.
#[test]
fn a_fact_that_is_left_out_is_proved() {
    let e = rejected("fn f(n: i64, ref a: Array(i64, n), i: i64) -> i64 { if 0 <= i { Array.get(i64, n, a, i) } else { 0 } }", "E2035");
    for part in ["could not prove `hi`, argument 6 of `Array.get`, which was left out", "goal: i < n", "write a proof as argument 6"] {
        assert!(e.contains(part), "{e}");
    }
    let e = rejected("fn f(n: i64) -> i64 { i64.div(1, n) }", "E2035");
    assert!(e.contains("`nz`, argument 3 of `i64.div`"), "{e}");
    let e = rejected("proc f() -> i64 { loop (i: i64 = 3, ghost lo: Eq(Bool, 0 <= i, true) = auto) -> i64 { continue(i - 1) } }", "E2035");
    assert!(e.contains("goal: 0 <= i - 1"), "{e}");
}

/// What leaves nothing out: fewer arguments than that, a second argument list, a local
/// variable, facts that are not at the end or not written as such.
#[test]
fn what_is_not_left_out() {
    let f = "fn f(n: i64, m: i64, ghost p: Eq(Bool, 0 <= n, true)) -> i64 { n + m }\n";
    let waits = "(m: i64, ghost p: Eq(Bool, 0 <= n, true)) -> i64";
    accepted(&format!("{f}fn g(n: i64) -> i64 {{ ghost let h: {waits} = f(n); 0 }}"));
    accepted(&format!("{f}fn g(ghost p: Eq(Bool, 0 <= 1, true)) -> i64 {{ f(1, 2)(p) }}"));
    // A call that gives all but the proof is a whole call; the function is a lambda.
    let last = "(ghost p: Eq(Bool, 0 <= n, true)) -> i64";
    rejected(&format!("{f}fn g(n: i64) -> i64 {{ ghost let h: {last} = f(n, 2); 0 }}"), "E2035");
    accepted(&format!("{f}fn g(n: i64) -> i64 {{ ghost let h: {last} = fn(ghost p: Eq(Bool, 0 <= n, true)) => f(n, 2, p); 0 }}"));
    // The parameter `f` hides the declaration.
    accepted(&format!("{f}fn g(f: (n: i64, m: i64) -> i64) -> i64 {{ f(1, 2) }}"));
    // Not facts at the end.
    rejected("fn f(ghost p: Eq(Bool, 0 <= 1, true), n: i64) -> i64 { n }\nfn g() -> i64 { f(1) }", "E2002");
    rejected("fn f(n: i64, p: Eq(Bool, 0 <= 1, true)) -> i64 { n }\nfn g() -> i64 { f(1) }", "E2002");
    rejected("fn f(n: i64, ghost p: Eq(Unit, Unit.unit, Unit.unit)) -> i64 { n }\nfn g() -> i64 { f(1) }", "E2002");
    // `i64` is a parameter here, so the type is not one that `auto` proves.
    rejected("fn f(i64: Type, x: i64, ghost p: Eq(i64, x, x)) -> i64 { 1 }\nfn g(u: Unit) -> i64 { f(Unit, u) }", "E2002");
    // A proc is passed on with its first ghost arguments, and called with all but the facts.
    accepted(
        "proc one(ghost k: i64, n: i64, ghost p: Eq(Bool, 0 <= 1, true)) -> i64 { n }\n\
         proc use(f: proc(n: i64, ghost p: Eq(Bool, 0 <= 1, true)) -> i64) -> i64 { f(1, auto) + one(2, 3) }\n\
         proc main() -> i64 { use(one(7)) }\n",
    );
}

// ----- laws ----------------------------------------------------------------------------

/// `half`, whose value only its laws tell without looking at the recursion.
const HALF: &str = "\
fn half(n: i64) -> i64 decreases n {
  if n <= 1 { 0 } else { half(n - 2) + 1 }
}
fn half_nonneg(n: i64) -> Eq(Bool, 0 <= half(n) && half(n) <= if n < 0 { 0 } else { n }, true) decreases n {
  ghost let by = half.unfold(n);
  if n <= 1 { auto } else {
    ghost let less = half_nonneg(n - 2);
    auto
  }
}
";
/// What a law says that `auto` does not find out: `LOW_USED` is a case of it that no induction proves.
const LOW: &str = "\
fn low(n: i64, m: i64) -> i64 decreases n {
  if n <= 0 { m } else { low(n - 1, if m < n { m } else { n }) }
}
fn low_most(n: i64, m: i64) -> Eq(Bool, low(n, m) <= m, true) { auto }
";
const LOW_USED: &str = "fn used(n: i64) -> Eq(Bool, low(n, 50) <= 50, true) { auto }\n";
const HALF_USED: &str = "fn used(n: i64, ghost p: Eq(Bool, 0 <= n, true)) -> Eq(Bool, half(n) <= n, true) { auto }\n";

#[test]
fn laws_are_used_by_themselves() {
    accepted(&format!("{HALF}{HALF_USED}"));
    // Of a string that is not there any more, and of the length in the type of a variable.
    accepted(
        "fn gone(s: Str) -> i64 {\n\
           let n = Str.len(s);\n\
           Str.drop(s);\n\
           ghost let some: Eq(Bool, 0 <= n, true) = auto;\n\
           n\n\
         }\n\
         fn last(n: i64, ref a: Array(i64, n)) -> i64 {\n\
           if n == 0 { 0 } else { Array.get(i64, n, a, n - 1, auto, auto) }\n\
         }\n",
    );
    // Only what the law says.
    let e = rejected(&format!("{HALF}fn more(n: i64) -> Eq(Bool, half(n) < n, true) {{ auto }}\n"), "E2035");
    assert!(e.contains("fact: half_nonneg: "), "{e}");
    assert!(e.contains("the goal is false, and the facts hold, when "), "{e}");
}

/// A law about a number decides the tests on it inside a call, too: `n != 0` is known here, and
/// `0 <= n` only by the law of the array, and `clamp(x, n) < n` takes both and the body of `clamp`.
#[test]
fn laws_are_used_inside_calls() {
    let clamp = "fn clamp(x: i64, n: i64) -> i64 { if x < 0 { 0 } else { if n <= 0 { 0 } else { if x < n { x } else { n - 1 } } } }\n\
                 fn less(k: i64, n: i64) -> i64 { if n <= 0 { k } else { k - 1 } }\n";
    let get = "Array.get(i64, n, a, clamp(x, n))";
    let walk = "if k <= 0 { 0 } else { 1 + walk(n, a, less(k, n)) }";
    let program = |get: &str, walk: &str| {
        format!(
            "{clamp}fn get(n: i64, ref a: Array(i64, n), x: i64) -> i64 {{ {get} }}\n\
             proc byte(ref s: Str, x: i64) -> i64 {{ let n = Str.len(s); if n == 0 {{ 0 }} else {{ Str.byte(s, clamp(x, n)) }} }}\n\
             fn walk(n: i64, ref a: Array(i64, n), k: i64) -> i64 decreases k {{ {walk} }}\n"
        )
    };
    let known = |e: &str| format!("if n == 0 {{ 0 }} else {{ {e} }}");
    accepted(&program(&known(get), &known(walk)));
    // Without the test both are false for the empty array.
    let e = rejected(&program(get, &known(walk)), "E2035");
    assert!(e.contains("the goal is false, and the facts hold, when "), "{e}");
    rejected(&program(&known(get), walk), "E2037");
}

/// A law is a proof like any other: one that fails, that is something else, or that is what is
/// being proved, is none.
#[test]
fn what_is_not_a_law() {
    let f = "fn f(n: i64) -> i64 decreases n { if n <= 0 { -1 } else { f(n - 1) } }\n";
    let used = "fn used(n: i64) -> Eq(Bool, 0 <= f(n), true) { auto }\n";
    let e = rejected(&format!("{f}{used}"), "E2035");
    assert!(e.contains("the goal is false when n = 0\n"), "{e}");
    let e = rejected(
        &format!("axiom h: (n: i64) -> i64;\nfn f(n: i64) -> i64 decreases n {{ if n <= 0 {{ h(n) }} else {{ f(n - 1) }} }}\n{used}"),
        "E2035",
    );
    assert!(e.contains("a lemma about it, declared before and named `f_..`"), "{e}");
    for law in [
        // False, so rejected itself; it must not prove itself or anything else.
        "fn f_nonneg(n: i64) -> Eq(Bool, 0 <= f(n), true) { auto }",
        // Not a proof, of other parameters, with an open premise.
        "fn f_nonneg(n: i64) -> i64 { n }",
        "fn f_nonneg(b: Bool) -> Eq(Bool, 0 <= 1, true) { auto }",
        "fn f_nonneg(n: i64, ghost p: Eq(Bool, 0 <= f(n), true)) -> Eq(Bool, 0 <= f(n), true) { auto }",
        // About something else.
        "fn f_other(n: i64, ghost p: Eq(Bool, 0 <= f(n), true)) -> Eq(Bool, 0 <= f(n), true) { auto }",
    ] {
        let e = rejected(&format!("{f}{law}\n{used}"), "E2035");
        assert!(e.contains("fn used"), "{law}\n{e}");
    }
    // Declared too late.
    rejected(
        &format!("{}{LOW_USED}{}", &LOW[..LOW.find("fn low_most").expect("law")], &LOW[LOW.find("fn low_most").expect("law")..]),
        "E2035",
    );
}

/// A file is accepted or not whatever else the program contains: a law in a third file, neither
/// that of the function nor that of the goal, is not used.
#[test]
fn laws_of_other_files_are_not_used() {
    let dir = TempDir::new("surface-laws");
    let at = LOW.find("fn low_most").expect("law");
    std::fs::write(dir.path("f.vow"), &LOW[..at]).expect("write");
    std::fs::write(dir.path("laws.vow"), format!("import \"f.vow\";\n{}", &LOW[at..])).expect("write");
    let main = dir.path("main.vow");
    let check = |text: String| {
        std::fs::write(&main, text).expect("write");
        vow(&["check", s(&main), "--no-cache"])
    };
    let out = check(format!("import \"f.vow\";\nimport \"laws.vow\";\n{LOW_USED}"));
    assert_eq!(out.status, Some(1), "{}", out.stdout);
    assert!(out.stderr.contains("error[E2035]"), "{}", out.stderr);
    let out = check(format!("import \"f.vow\";\n{}{LOW_USED}", &LOW[at..]));
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// A proof in the cache is reused only while the laws it used are what they were: a function
/// does not name them, so nothing else would tell.
#[test]
fn cached_proofs_know_their_laws() {
    let dir = TempDir::new("surface-cache");
    let cache = dir.path("cache");
    let file = dir.path("p.vow");
    let check = |text: &str| {
        std::fs::write(&file, text).expect("write");
        let mut c = std::process::Command::new(vow_bin());
        c.args(["check", s(&file)]).env("VOW_CACHE_DIR", &cache);
        run_cmd(&mut c, std::time::Duration::from_secs(120))
    };
    let at = LOW.find("fn low_most").expect("law");
    let whole = format!("{LOW}{LOW_USED}");
    let first = check(&whole);
    assert_eq!(first.status, Some(0), "{}", first.stderr);
    let again = check(&whole);
    assert_eq!(again.status, Some(0), "{}", again.stderr);
    // The law is gone.
    let gone = check(&format!("{}{LOW_USED}", &LOW[..at]));
    assert_eq!(gone.status, Some(1), "{}", gone.stdout);
    // The law is an axiom now, and the program says so.
    let assumed = "axiom low_most: (n: i64, m: i64) -> Eq(Bool, low(n, m) <= m, true);\n";
    let axiom = check(&format!("{}{assumed}{LOW_USED}", &LOW[..at]));
    assert_eq!(axiom.status, Some(0), "{}", axiom.stderr);
    // A law that says less.
    let less = "fn low_most(n: i64, m: i64) -> Eq(Bool, low(n, m) == low(n, m), true) { auto }\n";
    let less = check(&format!("{}{less}{LOW_USED}", &LOW[..at]));
    assert_eq!(less.status, Some(1), "{}", less.stdout);
    assert_eq!(check(&whole).status, Some(0));
}

// ----- patterns --------------------------------------------------------------------------

const TYPES: &str = "\
type Opt { none, some(v: i64) }
type Pair { mk(a: Opt, b: Opt) }
type List : Own { nil, cons(head: i64, tail: List) }
type Named : Own { mk(name: Str, n: i64, ghost big: Eq(Bool, 0 <= n, true)) }
type Shape { dot, circle(r: i64), rect(w: i64, h: i64), at(p: Pair) }
";

/// Every way through a match with nested patterns gives the arm that is first in the text.
#[test]
fn nested_patterns_take_the_first_arm_that_matches() {
    let (_, out) = runs(&format!(
        "{TYPES}\
         fn pick(p: Pair) -> i64 {{\n\
           match p {{\n\
             mk(some(0), some(y)) => 100 + y,\n\
             mk(some(x), none()) => 200 + x,\n\
             mk(_, some(7)) => 300,\n\
             mk(some(x), o) => match o {{ some(y) => 400 + x * 10 + y, none => 1 }},\n\
             _ => 500,\n\
           }}\n\
         }}\n\
         fn area(s: Shape) -> i64 {{ match s {{ circle(r) => 3 * r * r, rect(w, h) => w * h, at(mk(some(x), _)) => x, _ => -1 }} }}\n\
         proc main() -> i64 {{\n\
           io.print_i64(pick(Pair.mk(Opt.some(0), Opt.some(7))));\n\
           io.print_i64(pick(Pair.mk(Opt.some(0), Opt.none)));\n\
           io.print_i64(pick(Pair.mk(Opt.some(1), Opt.some(7))));\n\
           io.print_i64(pick(Pair.mk(Opt.some(1), Opt.some(2))));\n\
           io.print_i64(pick(Pair.mk(Opt.none, Opt.some(7))));\n\
           io.print_i64(pick(Pair.mk(Opt.none, Opt.some(8))));\n\
           io.print_i64(pick(Pair.mk(Opt.none, Opt.none)));\n\
           io.print_i64(area(Shape.rect(3, 4)));\n\
           io.print_i64(area(Shape.dot));\n\
           io.print_i64(area(Shape.at(Pair.mk(Opt.some(9), Opt.none))));\n\
           io.print_i64(area(Shape.at(Pair.mk(Opt.none, Opt.none))));\n\
           0\n\
         }}\n"
    ));
    assert_eq!(out.split_whitespace().collect::<Vec<_>>().join(" "), "107 200 300 412 300 500 500 12 -1 9 -1");
}

/// Numbers and strings, with what each arm knows about them.
#[test]
fn numbers_and_strings_in_patterns() {
    let (_, out) = runs(
        "fn day(n: i64) -> i64 { match n { 0 => 10, -1 => 20, 9_000_000_000 => 30, _ => n } }\n\
         fn part(n: i64) -> i64 { match n { 0 => 0, _ => i64.div(100, n) } }\n\
         proc once() -> i64 { io.print_i64(77); 3 }\n\
         proc main() -> i64 {\n\
           io.print_i64(day(0)); io.print_i64(day(-1)); io.print_i64(day(9_000_000_000)); io.print_i64(day(4)); io.print_i64(part(7));\n\
           match once() { 1 => 0, 2 => 0, 3 => { io.print_i64(5); 0 }, _ => 0 }\n\
         }\n",
    );
    assert_eq!(out.split_whitespace().collect::<Vec<_>>().join(" "), "10 20 30 4 14 77 5");
    // An arm knows that the numbers before it are not the value, and `_` that none is.
    accepted("fn f(n: i64) -> i64 { match n { 3 => { ghost let p: Eq(Bool, n < 4, true) = auto; 0 }, 4 => { ghost let p: Eq(Bool, n == 3, false) = auto; 1 }, _ => { ghost let p: Eq(Bool, n == 3 || n == 4, false) = auto; 2 } } }");
    rejected("fn f(n: i64) -> i64 { match n { 3 => 0, _ => { ghost let p: Eq(Bool, n == 4, false) = auto; 2 } } }", "E2035");
}

/// `let` with a constructor takes a value apart for the rest of the block, ghost fields and
/// linear ones included, and with `else` the block has the value of the arm that is taken.
#[test]
fn let_with_a_constructor() {
    let (status, out) = runs(&format!(
        "{TYPES}\
         proc length(x: Named) -> i64 {{\n\
           let mk(name, n, big) = x;\n\
           ghost let p: Eq(Bool, 0 <= n, true) = auto;\n\
           let k = Str.len(name);\n\
           Str.drop(name);\n\
           k + n\n\
         }}\n\
         proc drop(xs: List) -> Unit {{\n\
           loop (xs: List = xs) -> Unit {{\n\
             let cons(_, tail) = xs else {{ nil => break(Unit.unit) }};\n\
             continue(tail)\n\
           }}\n\
         }}\n\
         proc second(xs: List) -> i64 {{\n\
           let cons(a, rest) = xs else {{ nil => -1 }};\n\
           io.print_i64(a);\n\
           let cons(b, rest) = rest else {{ nil => {{ io.print_i64(0); -2 }} }};\n\
           drop(rest);\n\
           b\n\
         }}\n\
         proc empty(xs: List) -> Bool {{ let nil() = xs else {{ cons(_, rest) => {{ drop(rest); false }} }}; true }}\n\
         proc main() -> i64 {{\n\
           io.print_i64(if empty(List.nil) && !empty(List.cons(5, List.nil)) {{ 1 }} else {{ 0 }});\n\
           io.print_i64(second(List.nil));\n\
           io.print_i64(second(List.cons(5, List.nil)));\n\
           io.print_i64(second(List.cons(6, List.cons(7, List.cons(8, List.nil)))));\n\
           let x = {{ let mk(some(a), _) = Pair.mk(Opt.some(2), Opt.none) else {{ _ => 0 }}; a * 10 }};\n\
           x + length(Named.mk(\"abc\", 4))\n\
         }}\n"
    ));
    assert_eq!(status, 27);
    assert_eq!(out.split_whitespace().collect::<Vec<_>>().join(" "), "1 -1 5 0 -2 6 7");
}

/// What patterns do not let through.
#[test]
fn patterns_that_are_refused() {
    let case = |body: &str, code: &str| rejected(&format!("{TYPES}{body}\n"), code);
    // Nothing linear is lost, by `_` as an arm, as a variable or in an arm that others reach.
    let e = case("proc f(l: List) -> i64 { match l { nil => 1, _ => 2 } }", "E2081");
    assert!(e.contains("write an arm for `cons`"), "{e}");
    case("proc f(l: List) -> i64 { match l { nil => 1, cons(_, _) => 2 } }", "E2503");
    case("proc f(l: List) -> i64 { match l { cons(_, nil()) => 1, _ => 2 } }", "E2081");
    case("proc f(l: List) -> i64 { let cons(h, _) = l else { nil => 0 }; h }", "E2503");
    case("proc f(l: List) -> i64 { let cons(h, t) = l else { _ => 0 }; h }", "E2503");
    // A value that is taken apart is gone; without linear parts it is still there.
    case("proc f(l: List) -> List { match l { cons(1, cons(2, t)) => t, cons(_, t) => t, nil => List.nil } }", "E2502");
    accepted(&format!("{TYPES}fn f(p: Pair) -> Opt {{ match p {{ mk(some(1), _) => Opt.none, mk(o, _) => o }} }}"));
    // A borrowed list may be looked at like this.
    accepted(&format!("{TYPES}fn f(ref l: List) -> i64 {{ match l {{ cons(a, cons(b, nil())) => a + b, _ => 0 }} }}"));
    // Coverage.
    let e = case("fn f(o: Opt) -> i64 { let some(x) = o; x }", "E2017");
    assert!(e.contains("`else { none => .. }`"), "{e}");
    case("fn f(o: Opt) -> i64 { match o { some(0) => 1, some(_) => 2 } }", "E2017");
    case("fn f(p: Pair) -> i64 { match p { mk(some(_), some(_)) => 1, mk(none(), _) => 2 } }", "E2017");
    case("fn f(o: Opt) -> i64 { match o { some(0) => 1, none => 2 } }", "E0113");
    case("fn f(n: i64) -> i64 { match n { 0 => 1, 1 => 2 } }", "E0113");
    // Arms that nothing reaches.
    case("fn f(o: Opt) -> i64 { match o { some(_) => 1, none => 2, _ => 3 } }", "E2080");
    case("fn f(n: i64) -> i64 { match n { _ => 1, 3 => 2 } }", "E0112");
    case("fn f(o: Opt) -> i64 { match o { some(x) => 1, some(3) => 2, none => 3 } }", "E0112");
    // Patterns that do not fit together.
    case("fn f(o: Opt) -> i64 { match o { some(0) => 1, some(none()) => 2, _ => 3 } }", "E0111");
    case("fn f(p: Pair) -> i64 { match p { mk(some(a), _) => 1, mk(some(a, b), _) => 2, _ => 3 } }", "E0111");
    case("fn f(p: Pair) -> i64 { match p { mk(some(a), some(a)) => 1, _ => 3 } }", "E1005");
    case("fn f(o: Opt) -> i64 { match o { Opt.some(a) => 1, _ => 3 } }", "E0110");
    case("fn f(p: Pair) -> i64 { match p with h { mk(some(a), _) => 1, _ => 3 } }", "E0114");
    // `none` is a variable here, which would take everything.
    let e = case("fn f(p: Pair) -> i64 { match p { mk(none, _) => 1 } }", "E2083");
    assert!(e.contains("write `none()`"), "{e}");
    accepted(&format!("{TYPES}fn f(p: Pair) -> Opt {{ match p {{ mk(none, _) => none }} }}"));
    // A field can have the name of a choice of its type, and the others are still reached.
    let level = "type Level { low, high }\ntype User { user(id: i64, low: Level) }\n";
    accepted(&format!("{level}fn f(x: User) -> i64 {{ x.id }}"));
    accepted(&format!("{level}fn f(x: User) -> User {{ x with {{ low = Level.high }} }}"));
}

/// The arm `_` proves its goal for each constructor it stands for, and the names of an arm
/// hide others as the names of the text do.
#[test]
fn arms_for_the_rest_are_checked_for_each_constructor() {
    accepted(&format!(
        "{TYPES}fn rank(s: Shape) -> i64 {{ match s {{ dot => 0, circle(_) => 1, _ => 2 }} }}\n\
         fn low(s: Shape) -> Eq(Bool, 0 <= rank(s), true) {{ match s {{ dot => refl(Bool, true), _ => refl(Bool, true) }} }}\n"
    ));
    let e = rejected(
        &format!(
            "{TYPES}fn rank(s: Shape) -> i64 {{ match s {{ dot => 0, circle(_) => -1, _ => 2 }} }}\n\
             fn low(s: Shape) -> Eq(Bool, 0 <= rank(s), true) {{ match s {{ dot => refl(Bool, true), _ => refl(Bool, true) }} }}\n"
        ),
        "E2002",
    );
    assert_eq!(e.matches("error[").count(), 1, "{e}");
    // `x` of the second arm is the parameter, and `y` is the first field in one arm and the
    // second in another.
    let (status, _) = runs(&format!(
        "{TYPES}fn f(x: i64, p: Pair) -> i64 {{ match p {{ mk(some(x), some(1)) => x, mk(_, some(2)) => x * 2, mk(some(y), _) => y * 3, mk(_, y) => match y {{ some(x) => x * 4, none => x * 5 }} }} }}\n\
         proc main() -> i64 {{ f(1, Pair.mk(Opt.some(7), Opt.some(1))) + f(4, Pair.mk(Opt.some(7), Opt.some(2))) + f(1, Pair.mk(Opt.some(3), Opt.none)) + f(1, Pair.mk(Opt.none, Opt.some(6))) + f(2, Pair.mk(Opt.none, Opt.none)) }}\n"
    ));
    assert_eq!(status, 7 + 8 + 9 + 24 + 10);
}

/// Texts whose translation would be huge are refused quickly.
#[test]
fn patterns_do_not_explode() {
    let start = std::time::Instant::now();
    let n = 24;
    let fields: Vec<String> = (0..n).map(|i| format!("f{i}: Opt")).collect();
    let arm = |i: usize| {
        let ps: Vec<&str> = (0..n).map(|j| if i == j { "some(_)" } else { "_" }).collect();
        format!("mk({}) => {i}", ps.join(", "))
    };
    // Each arm tests another field, so the last is reached in many ways.
    let arms: Vec<String> = (0..n).map(arm).collect();
    let src = format!(
        "{TYPES}type Wide {{ mk({}) }}\nfn f(w: Wide) -> i64 {{ match w {{ {}, _ => 99 }} }}\n",
        fields.join(", "),
        arms.join(", ")
    );
    accepted(&src);
    let pairs = |i: usize| {
        let ps: Vec<&str> = (0..n).map(|j| if j / 2 == i { "some(_)" } else { "_" }).collect();
        format!("mk({}) => {i}", ps.join(", "))
    };
    let arms: Vec<String> = (0..n / 2).map(pairs).collect();
    let src = format!(
        "{TYPES}type Wide {{ mk({}) }}\nfn f(w: Wide) -> i64 {{ match w {{ {}, _ => {} }} }}\n",
        fields.join(", "),
        arms.join(", "),
        ["1"; 40].join(" + ")
    );
    rejected(&src, "E0115");
    let many: Vec<String> = (0..300).map(|i| format!("{i} => {i}")).collect();
    rejected(&format!("fn f(n: i64) -> i64 {{ match n {{ {}, _ => 0 }} }}", many.join(", ")), "E0115");
    // `_` inside `_`, each for a hundred constructors.
    let names: Vec<String> = (0..100).map(|i| format!("c{i}")).collect();
    let nested = (0..6).fold("1".to_string(), |b, _| format!("match e {{ c0 => 0, _ => {b} }}"));
    let src = format!("type E {{ {} }}\nfn f(e: E) -> i64 {{ {nested} }}\n", names.join(", "));
    rejected(&src, "E2082");
    let deep: String = (0..300).map(|_| "let mk(a, b) = p; ".to_string()).collect();
    rejected(&format!("{TYPES}fn f(p: Pair) -> i64 {{ {deep} 0 }}"), "E0103");
    assert!(start.elapsed() < std::time::Duration::from_secs(60), "{:?}", start.elapsed());
}

// ----- string literals that are borrowed ------------------------------------------------

/// A literal may be lent; an `if` or `match` whose branches are all literals, too. Nothing
/// else that has no owner may, and a function cannot keep what it was lent.
#[test]
fn a_literal_may_be_lent() {
    let (status, out) = runs(
        "fn size(ref s: Str) -> i64 { Str.len(s) }\n\
         proc say(n: i64) -> Unit { io.print_str(match n { 0 => \"none\", 1 => \"one\", _ => if n < 0 { \"less\" } else { \"many\" } }); io.print_str(\"\\n\") }\n\
         proc main() -> i64 { say(0); say(1); say(-4); say(9); let s = Str.concat(\"ab\", \"cd\"); let same = Str.eq(s, \"abcd\") && !Str.eq(\"abcd\", \"abce\"); Str.drop(s); \
         if same { size(\"four\") + size(\"\") } else { 0 } }\n",
    );
    assert_eq!((status, out.as_str()), (4, "none\none\nless\nmany\n"));
    for (src, code) in [
        ("proc f() -> Unit { io.print_str(Str.clone(\"a\")) }", "E2506"),
        ("proc f(b: Bool) -> Unit { io.print_str(if b { \"a\" } else { Str.clone(\"b\") }) }", "E2506"),
        // `s` is lent, so it is still there after the call.
        ("proc f(b: Bool, s: Str) -> Unit { io.print_str(if b { \"a\" } else { s }) }", "E2503"),
        ("fn f(ref s: Str) -> Str { s }\nproc g() -> Str { f(\"a\") }", "E2505"),
        ("fn f(ref s: Str) -> Unit { Str.drop(s) }\nproc g() -> Unit { f(\"a\") }", "E2505"),
        // The branch that uses up `t` lends nothing that lives on, but the other one leaks it.
        ("proc f(b: Bool, t: Str) -> Unit { io.print_str(if b { Str.drop(t); \"a\" } else { \"b\" }) }", "E2504"),
    ] {
        rejected(src, code);
    }
}

/// So may a value that needs no freeing, whatever it is written as: a generic function lends
/// its keys, and those may be numbers. Both checkers see a `let` before the call.
#[test]
fn a_value_that_needs_no_freeing_may_be_lent() {
    let src = "import \"std/ordmap.vow\";\n\
         fn le(a: i64, b: i64) -> Bool { a <= b }\n\
         fn twice(n: i64) -> i64 { n + n }\n\
         proc main() -> i64 { let m = ordmap.set(i64, i64, le, ordmap.new(i64, i64, le), 5, 7); \
         let m = ordmap.set(i64, i64, le, m, 6, 30); let k = 2; \
         let r = ordmap.get(i64, i64, le, m, 5, 0) + ordmap.get(i64, i64, le, m, twice(k + 1), 0) + ordmap.get(i64, i64, le, m, 4, 5); \
         FREE; r }\n";
    let free = "ordmap.free(i64, i64, le, m, fn(k: i64) => Unit.unit, fn(v: i64) => Unit.unit)";
    let (status, _) = runs(&src.replace("FREE", free));
    assert_eq!(status, 42);
    rejected("fn f(ghost T: Own, ref x: T, y: T) -> T { y }\nfn g(n: i64, s: Str) -> Str { f(Str, Str.from_i64(n), s) }", "E2506");
}

/// A block that ends with `;`, or is empty, has the value `Unit.unit`, and so has an `if`
/// without `else` whose condition is false. An `if`, `match`, `loop` or block that is a
/// statement needs no `;`, and as the value of an arm no `,`.
#[test]
fn a_block_without_a_final_expression() {
    let (status, out) = runs(
        "fn nothing() -> Unit {}\n\
         proc say(n: i64) -> Unit { io.print_i64(n); }\n\
         proc some(n: i64) -> Unit { if 3 < n { say(n); } match n { 1 => { say(-1); } 7 => if n == 7 { say(8); } _ => {} } }\n\
         proc more(n: i64) -> i64 { if n == 0 { say(5); } else if n == 1 { say(6); } loop (i: i64 = 0) -> Unit { if i < n { continue(i + 1) } else { break({}) } } { say(7); } \
         if n == 0 { 1 } else { 2 } - 1 }\n\
         proc main() -> i64 { some(1); some(2); some(4); nothing(); io.print_i64(more(0) + more(1) + more(2)); let u: Unit = { let x = 3; }; ghost let _: Eq(Unit, u, Unit.unit) = refl(Unit, {}); 0 }\n",
    );
    assert_eq!((status, out.as_str()), (0, "-1\n4\n5\n7\n6\n7\n7\n2\n"));
    // It is a value like any other: the type it does not fit is an error that says what to change.
    let e = rejected("fn f(n: i64) -> i64 { let m = n + 1; }", "E2002");
    assert!(e.contains("a block that ends with `;`, and an `else` that is left out, have the value `Unit.unit`"), "{e}");
    let e = rejected("fn f(n: i64) -> i64 { if n < 0 { 1 } }", "E2002");
    assert!(e.contains("a block that ends with `;`, and an `else` that is left out, have the value `Unit.unit`"), "{e}");
    assert!(!rejected("fn f(n: i64) -> i64 { Unit.unit }", "E2002").contains("ends with `;`"));
    // An owner that a statement throws away is still one.
    rejected("proc f() -> Unit { Str.concat(\"a\", \"b\"); }", "E2503");
    let e = rejected("proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i < n { continue(i + 1); } else { break(i) } } }", "E2032");
    assert!(e.contains("without `;` after it"), "{e}");
}

/// A field that is a fact is one wherever a field of the same value is read.
#[test]
fn the_facts_that_a_value_holds() {
    let (status, _) = runs(
        "type Account { account(balance: i64, ghost ok: Eq(Bool, 0 <= balance && balance <= 1000000, true)) }\n\
         type Pair { pair(a: Account, b: Account, ghost order: Eq(Bool, a.balance <= b.balance, true)) }\n\
         type Named(n: i64) : Own { named(name: Str, x: i64, ghost short: Eq(Bool, Str.len(name) < 100, true), ghost up: Eq(Bool, n < x, true)) }\n\
         fn give(a: Account, n: i64) -> Account { if 0 < n && n <= a.balance { Account.account(a.balance - n) } else { a } }\n\
         fn both(p: Pair) -> Eq(Bool, 0 <= p.b.balance - p.a.balance && p.a.balance + p.b.balance <= 2000000, true) { auto }\n\
         fn sum(a: Account, b: Account) -> i64 { let s = a.balance + b.balance; ghost let _: Eq(Bool, 0 <= s && s <= 2000000, true) = auto; s }\n\
         fn last(ref p: Named(5)) -> i64 { if 0 < Str.len(p.name) { Str.byte(p.name, Str.len(p.name) - 1) + i64.rem(100, p.x) } else { 0 } }\n\
         proc main() -> i64 { let s = \"ab\"; if Str.len(s) < 100 { let p = Named.named(5, s, 7); let n = last(p); let named(s, _) = p; Str.drop(s); n + give(Account.account(4), 3).balance } else { Str.drop(s); 0 } }\n",
    );
    assert_eq!(status, 98 + 2 + 1);
    let types = "type Odd { odd(v: i64, ghost ok: Eq(i64, i64.rem(v, 2), 1)) }\n\
         type Two { small(v: i64, ghost ok: Eq(Bool, v < 10, true)), large(v: i64) }\n\
         type Some { some(v: i64, w: i64, ghost ok: Eq(Bool, v < w, true)) }\n";
    for src in [
        // The fact is about this value, not another one.
        "fn f(a: Odd, b: Odd) -> Eq(i64, i64.rem(a.v + b.v, 2), 1) { auto }",
        "fn f(a: Some, b: Some) -> Eq(Bool, a.v < b.w, true) { auto }",
        // One of two constructors holds no fact about the type.
        "fn f(a: Two) -> Eq(Bool, match a { small(v, _) => v, large(v) => v } < 10, true) { auto }",
        "fn f(a: i64) -> Eq(Bool, 0 <= a, true) { auto }",
    ] {
        rejected(&format!("{types}{src}"), "E2035");
    }
    let e = rejected(&format!("{types}fn f(a: Some) -> Eq(Bool, a.v < 0, true) {{ auto }}"), "E2035");
    assert!(e.contains("= fact: a.ok: a.v < a.w"), "{e}");
}

/// A fact that a loop carries needs no initial value when `auto` proves it, and one that does
/// not hold is named.
#[test]
fn the_facts_of_a_loop() {
    let (status, _) = runs(
        "proc main() -> i64 { loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true), n: i64 = i64.div(20, 2), ghost hi: Eq(Bool, i <= n && n <= 10, true)) -> i64 {\n\
         if i < n { continue(i + 1, auto, n) } else { ghost let _: Eq(i64, i, n) = auto; break(i) } } }\n",
    );
    assert_eq!(status, 10);
    let of = |init: &str, next: &str| {
        format!("proc main() -> i64 {{ loop (i: i64 = {init}, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 {{ if i < 5 {{ continue({next}) }} else {{ break(i) }} }} }}")
    };
    let e = rejected(&of("-1", "i + 1"), "E2035");
    assert!(e.contains("could not prove `lo`, which has to hold when the loop starts"), "{e}");
    let e = rejected(&of("0", "i - 1"), "E2035");
    assert!(e.contains("could not prove `lo`, argument 2 of `continue`, which was left out"), "{e}");
    let e = rejected("proc main() -> i64 { loop (i: i64) -> i64 { break(i) } }", "E0100");
    assert!(e.contains("expected `=` and the initial value"), "{e}");
    // Nothing is known of the result of a loop but its type.
    let e = rejected(
        "proc main() -> i64 { let n = loop (i: i64 = 0) -> i64 { if i < 5 { continue(i + 1) } else { break(i) } }; i64.div(1, n) }",
        "E2035",
    );
    assert!(e.contains("`n` is the result of a loop or a proc, of which only its type is known"), "{e}");
}

/// `Str.byte_lo` is a law about an index that has to be in bounds, which needs a law itself.
#[test]
fn laws_that_need_laws() {
    accepted("fn f(s: Str, i: i64) -> Str { if 0 <= i && i < Str.len(s) - 1 { let b = Str.byte(s, i + 1); Str.push(s, b) } else { s } }");
}

/// `'a'` is the number of the byte.
#[test]
fn numbers_of_bytes() {
    let (status, out) = runs(
        "fn digit(b: i64) -> i64 { match b { '0' => 100, '\\n' => 1, '\\'' => 2, '\\\\' => 3, '\\xfF' => 4, '\"' => 5, _ => if 'a' <= b && b <= 'z' { b - 'a' } else { -1 } } }\n\
         proc main() -> i64 { io.print_i64(digit('0') + digit(39)); io.print_i64(digit(10) + digit(92)); io.print_i64(digit(255) + digit(34)); digit('c') }\n",
    );
    assert_eq!((status, out.as_str()), (2, "102\n4\n9\n"));
    for (literal, code) in [("'ab'", "E0116"), ("''", "E0116"), ("'\u{e9}'", "E0116"), ("'\\q'", "E0006"), ("'a", "E0004")] {
        rejected(&format!("fn f() -> i64 {{ {literal} }}"), code);
    }
    // By number, too, it is a byte and not a character.
    accepted("fn f() -> Eq(i64, '\\u{61}', 97) { auto }");
    rejected("fn f() -> i64 { '\\u{e9}' }", "E0116");
    rejected("fn f() -> i64 { '\\u{d800}' }", "E0006");
}

/// A pattern may leave out the last fields when they are facts, and `auto` knows them.
#[test]
fn facts_left_out_of_patterns() {
    let types = "type Part(n: i64) { part(i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) }\n\
         type Two { same(ghost lo: Eq(Bool, 1 <= 2, true)), other(a: i64, b: i64) }\n\
         type Marked { marked(ghost p: Eq(Bool, 0 <= 1, true), v: i64) }\n\
         type Tagged { tagged(v: i64, ghost of: i64, ghost ok: Eq(Bool, v < of, true)) }\n";
    let (status, _) = runs(&format!(
        "{types}fn at(n: i64, ref a: Array(i64, n), p: Part(n)) -> i64 {{ let part(i) = p; Array.get(i64, n, a, i) }}\n\
         fn pick(n: i64, p: Part(n), t: Two) -> i64 {{ match p {{ part(0) => 7, part(i) => match t {{ same => i, other(a) => a, }}, }} }}\n\
         proc main() -> i64 {{ let a = Array.new(i64, 3, 5); let x = at(3, a, Part.part(3, 2)); Array.drop(i64, 3, a); x + pick(3, Part.part(3, 0), Two.same()) }}\n"
    )
    .replace("other(a) => a,", "other(a, b) => a + b,"));
    assert_eq!(status, 12);
    for (body, says) in [
        // Only proofs, only at the end, and all or none of the others.
        ("fn f(t: Two) -> i64 { match t { same => 0, other(a) => a } }", "constructor `other` has 2 fields but the arm binds 1"),
        ("fn f(m: Marked) -> i64 { let marked(v) = m; v }", "constructor `marked` has 2 fields but the arm binds 1"),
        ("fn f(t: Tagged) -> i64 { let tagged(v) = t; v }", "constructor `tagged` has 3 fields but the arm binds 1"),
        ("fn f(p: Part(4)) -> i64 { let part() = p; 0 }", "constructor `part` has 3 fields but the arm binds 0"),
    ] {
        let e = rejected(&format!("{types}{body}"), "E2019");
        assert!(e.contains(says), "{body}\n{e}");
    }
}

/// Those that are left out may prove anything, by whatever name the type is written; but
/// what says more than that something holds keeps its name.
#[test]
fn proofs_left_out_of_patterns() {
    let types = "fn half(n: i64) -> i64 { i64.div(n, 2) }\n\
         fn Pos(n: i64) -> Type { Eq(Bool, 0 < n, true) }\n\
         fn All(f: (i: i64) -> i64) -> Type { (i: i64) -> Pos(f(i)) }\n\
         type Laws(f: (i: i64) -> i64) { laws(ghost all: All(f), same: Eq((i: i64) -> i64, f, f)) }\n";
    let data = "type V(T: Type, y: T) { v(x: T, ghost is: Eq(T, x, y)) }\n\
         type W : Own { w(s: Str, n: i64, ghost of: i64, ghost p: Pos(n), ghost l: Laws(fn(i: i64) => 1), ghost e: Eq(i64, of, n + 1)), none }\n\
         fn left(ghost y: i64, a: V(i64, y)) -> i64 { let v(x) = a; x }\n\
         // What is left out in the middle of a nested pattern, too, and `auto` still knows the last one.\n\
         type Pair(y: i64) { pair(a: V(i64, y), b: i64) }\n\
         fn both(ghost y: i64, a: Pair(y)) -> i64 { match a { pair(v(1), b) => b, pair(v(x), b) => x - b } }\n\
         fn get(ref a: W) -> i64 { match a { w(s, n, of) => { ghost let same: Eq(i64, of, n + 1) = auto; n + Str.len(s) }, none => 0 } }\n\
         fn free(a: W) -> Unit { match a { w(s, n, of, p, l) => Str.drop(s), none => Unit.unit } }\n";
    let main = "proc main() -> i64 { let a = W.w(\"four\", 3, 4, auto, Laws.laws(fn(i: i64) => 1, fn(i: i64) => refl(Bool, true), refl((i: i64) -> i64, fn(i: i64) => 1)), auto); \
         let n = get(a); free(a); \
         n + left(5, V.v(i64, 5, 5, refl(i64, 5))) + both(1, Pair.pair(1, V.v(i64, 1, 1, refl(i64, 1)), 30)) + both(6, Pair.pair(6, V.v(i64, 6, 6, refl(i64, 6)), 5)) }\n";
    assert_eq!(runs(&format!("{types}{data}{main}")).0, 43);
    // A number, a truth value, one of two reasons, what is there at run time, what has no end.
    for (rest, fields) in [
        ("ghost n: i64", 2),
        ("ghost b: Bool", 2),
        ("ghost u: Unit", 2),
        ("ghost p: Two", 2),
        ("p: Eq(i64, 1, 1)", 2),
        ("ghost r: Own", 2),
        ("ghost f: (i: i64) -> i64", 2),
        ("ghost a: Eq(i64, 1, 1), ghost n: i64", 3),
        ("ghost r: More", 2),
    ] {
        let own = if rest.ends_with("Own") { ": Type(1) " } else { "" };
        let src = format!(
            "{types}type Two {{ one(ghost h: Eq(i64, 1, 1)), two(ghost h: Eq(i64, 1, 1)) }}\n\
             type More : Own {{ more(ghost next: More, ghost h: Eq(i64, 1, 1)) }}\n\
             type T {own}{{ t(x: i64, {rest}) }}\nfn f(v: T) -> i64 {{ match v {{ t(x) => x }} }}"
        );
        let e = rejected(&src, "E2019");
        assert!(e.contains(&format!("constructor `t` has {fields} fields but the arm binds 1")), "{rest}\n{e}");
    }
}

/// In the arm of a `match` on a variable `auto` knows what the variable is, one that exists at
/// run time as well as a ghost: what is known about `d` is known about its fields.
#[test]
fn an_arm_knows_what_was_matched() {
    let types = "type R { some(n: i64, ghost up: Eq(Bool, 0 < n, true)), none }\n\
         type Two { two(a: i64, b: i64) }\n\
         type Own2 : Own { own2(s: Str, n: i64) }\n\
         type Up(n: i64) { up(ghost h: Eq(Bool, 0 < n, true)) }\n\
         fn f(r: R) -> i64 { match r { some(n) => n, none => -1 } }\n\
         fn sum(t: Two) -> i64 { t.a + t.b }\n\
         fn len(ref o: Own2) -> i64 { Str.len(o.s) + o.n }\n";
    // `[c]` is a number, and shows that `c` holds.
    let shows = |body: &str| body.replace('[', "{ ghost let _: Eq(Bool, ").replace(']', ", true) = auto; 1 }");
    for (params, body) in [
        // From a fact about `d` to its field, a contradiction, and back.
        ("d: R, h: Eq(Bool, f(d) == 7, true)", "match d { some(n) => [n == 7], none => [false] }"),
        ("d: R", "match d { some(n) => [f(d) == n && 0 < f(d)], none => [f(d) < 0] }"),
        ("d: Two, h: Eq(Bool, sum(d) == 7, true)", "{ let two(a, b) = d; [a + b == 7 && d.a == a] }"),
        ("d: Two, h: Eq(Bool, d.a < 5, true)", "match d { two(3, b) => [b == d.b], two(a, b) => [a < 5] }"),
        (
            "d: R, e: R, h: Eq(Bool, f(d) < f(e), true)",
            "match d { some(n) => match e { some(m) => [n < m], none => [false] }, none => [true] }",
        ),
        // The equation by its name says the same.
        ("d: R, h: Eq(Bool, f(d) == 7, true)", "match d with same { some(n) => [n == 7], none => [false] }"),
        // An equation that was given.
        ("d: Two, e: Two, h: Eq(Two, e, d), k: Eq(Bool, sum(e) == 7, true)", "[sum(d) == 7]"),
    ] {
        let body = shows(body);
        let proofs = params.replace("h: Eq", "ghost h: Eq").replace("k: Eq", "ghost k: Eq");
        accepted(&format!("{types}fn t({proofs}) -> i64 {{ {body} }}"));
        // The same with nothing there at run time, in a proof.
        let ghosts = proofs.replace("d: ", "ghost d: ").replace("e: ", "ghost e: ");
        accepted(&format!("{types}fn t({ghosts}) -> i64 {{ ghost let n: i64 = {body}; 1 }}"));
    }
    for good in [
        // An owned value that is taken apart, and one that is lent.
        "fn t(d: Own2, ghost h: Eq(Bool, len(d) == 7, true)) -> i64 { let own2(s, n) = d; ghost let _: Eq(i64, Str.len(s) + n, 7) = auto; Str.drop(s); n }",
        "fn t(ref d: Own2, ghost h: Eq(Bool, len(d) == 7, true)) -> i64 { match d { own2(s, n) => { ghost let _: Eq(i64, Str.len(s) + n, 7) = auto; n } } }",
        // A place is still one.
        "fn t(ref d: Own2) -> i64 { Str.len(match d { own2(s, n) => s }) }",
    ] {
        accepted(&format!("{types}{good}"));
    }
    // Nothing that does not hold, and nothing about another value or a later variable of the name.
    for body in [
        "match d { some(n) => [f(d) == n + 1], none => 0 }",
        "match d { some(n) => [f(e) == n], none => 0 }",
        "match d { some(n) => { let d = e; [f(d) == n] }, none => 0 }",
        "match d { some(n) => 1, none => [false] }",
        "{ let r = match d { some(n) => n, none => 0 }; [f(d) == r] }",
    ] {
        rejected(&format!("{types}fn t(d: R, e: R) -> i64 {{ {} }}", shows(body)), "E2035");
    }
}

/// Which proof a function is given does not matter for its value, so facts about a call with
/// one hold for the call with another; everything else that differs does matter.
#[test]
fn a_value_does_not_depend_on_the_proofs_given() {
    let elements = "import \"std/vec.vow\";
type P { p(x: i64, y: i64) }
fn Pos(n: i64) -> Type { Eq(Bool, 0 < n, true) }
fn half(n: i64, ghost h: Pos(n)) -> i64 { n }
fn down(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> i64 decreases n { if n == 0 { 0 } else { i64.xor(down(n - 1), n) } }
fn small(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> i64 { if n < 9 with k { half(n + 1, auto) } else { n } }
";
    let read = |test: &str, use_: &str| {
        format!(
            "{elements}fn f(n: i64, ref a: Array(i64, n), ref v: vec.Vec(P), i: i64, j: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true),\n\
             ghost jl: Eq(Bool, 0 <= j, true), ghost jh: Eq(Bool, j < n, true), ghost vh: Eq(Bool, i < vec.len(P, v), true)) -> i64 {{\n\
             if {test} {{ ghost let p: Eq(Bool, {use_}, true) = auto; 1 }} else {{ 0 }}\n}}\n"
        )
    };
    for (test, use_) in [
        ("Array.get(i64, n, a, i, lo, hi) < 7", "Array.get(i64, n, a, i) < 7"),
        ("Array.get(i64, n, a, i) < 7", "Array.get(i64, n, a, i, auto, hi) < 7"),
        ("vec.at(P, v, i, lo, vh).x < 7", "vec.at(P, v, i).x < 7"),
        ("Array.get(i64, n, a, i, lo, hi) < 0 - 9", "small(1, auto) < 7"),
    ] {
        accepted(&read(test, use_));
    }
    for (test, use_) in
        [("Array.get(i64, n, a, i, lo, hi) < 7", "Array.get(i64, n, a, j) < 7"), ("vec.at(P, v, i, lo, vh).x < 7", "vec.at(P, v, i).y < 7")]
    {
        rejected(&read(test, use_), "E2035");
    }
    // Through a name for the fact, and of a recursive function. What is not a proof counts,
    // before the proof and after it.
    accepted(&format!("{elements}fn f(n: i64, ghost p: Eq(Bool, 0 < n, true), ghost q: Pos(n), ghost k: Eq(Bool, half(n, p) < 7, true)) -> Eq(Bool, half(n, q) < 7, true) {{ auto }}\n"));
    let below = |more: &str, m: &str| {
        format!("{elements}fn f(n: i64, m: i64, ghost p: Eq(Bool, 0 <= n, true), ghost q: Eq(Bool, 0 <= {m}, true){more}, ghost k: Eq(Bool, down(n, p) < 7, true)) -> Eq(Bool, down({m}, q) < 7, true) {{ auto }}\n")
    };
    accepted(&below("", "n"));
    accepted(&below(", ghost e: Eq(i64, n, m)", "n"));
    rejected(&below("", "m"), "E2035");
    let last = |y: &str| {
        format!("{elements}fn g(n: i64, ghost h: Eq(Bool, 0 <= n, true), x: i64) -> i64 decreases n {{ if n == 0 {{ x }} else {{ i64.xor(g(n - 1, auto, x), n * x) }} }}\nfn f(n: i64, ghost p: Eq(Bool, 0 <= n, true), ghost q: Eq(Bool, 0 <= n, true), ghost k: Eq(Bool, g(n, p, 1) < 7, true)) -> Eq(Bool, g(n, q, {y}) < 7, true) {{ auto }}\n")
    };
    accepted(&last("1"));
    rejected(&last("2"), "E2035");
}

/// `t.Way.left` is a constructor and `left` a field of this type.
const FIELD: &str = "type t.Way { left, right }\ntype t.Box { box(n: i64, left: t.Way) }\n";

/// The matches that the compiler makes for `x.f`, `x with { .. }`, `e?` and proofs have the names of fields as variables. There such a
/// name never means a constructor, also when the terms are checked again as parts of types.
#[test]
fn a_field_may_have_the_name_of_a_constructor_of_its_type() {
    let ok = |text: &str| accepted(&format!("{FIELD}{text}\n"));
    ok("fn t.n(b: t.Box) -> i64 { b.n }\nfn t.w(b: t.Box) -> t.Way { b.left }");
    ok("type t.Deep { deep(right: t.Way, b: t.Box) }\nfn t.n(d: t.Deep) -> i64 { d.b.n }");
    ok("type t.Any(A: Type) { none, any(none: t.Any(A), v: A) }\ntype t.One { one(none: t.Any(i64), v: i64) }\nfn t.v(o: t.One) -> i64 { o.v }");
    ok("type t.Low { low(n: i64, ghost left: t.Way, h: 0 < n) }\nfn t.f(b: t.Low) -> 0 < b.n { b.h }\nfn t.g(b: t.Low) -> t.Low { b with { left = t.Way.right } }");
    ok("fn t.f(b: t.Box) -> i64 where 0 < b.n { b.n }\nfn t.g(b: t.Box, h: 0 < b.n) -> i64 { t.f(b) }");
    ok("fn t.up(b: t.Box) -> t.Box { b with { n = b.n + 1 } }\nfn t.turn(b: t.Box) -> t.Box { b with { left = t.Way.right } }\nfn t.same(b: t.Box) -> Eq(i64, t.turn(b).n, b.n) { auto }");
    // Several constructors in a proof: they are different, and equal ones have equal fields.
    let two = "type t.Two { a(n: i64, left: t.Way), c }\n";
    ok(&format!("{two}fn t.p(w: t.Way, h: Eq(t.Two, t.Two.a(1, w), t.Two.c)) -> Eq(i64, 1, 2) {{ auto }}"));
    ok(&format!("{two}fn t.p(w: t.Way, k: i64, h: Eq(t.Two, t.Two.a(k, w), t.Two.a(3, w))) -> Eq(i64, k, 3) {{ auto }}"));
    // The variable of a `let` with a `?`.
    let r = "type t.R { ok(w: t.Way), error(left: t.Way) }\nfn t.g(n: i64) -> t.R { if 0 < n { t.R.ok(t.Way.left) } else { t.R.error(t.Way.left) } }\n";
    ok(&format!("{r}fn t.f(n: i64) -> t.R {{ let left = t.g(n)?; t.R.ok(t.Way.right) }}\nfn t.q(n: i64) -> Eq(t.R, t.f(n), t.f(n)) {{ match t.g(n) as z {{ ok(_) => refl(t.R, t.f(n)), error(_) => refl(t.R, t.f(n)) }} }}"));
    // With an owner, and run.
    let (status, out) = runs(
        "type t.Way { left, right }\ntype t.Box : Own { box(n: i64, left: t.Way, s: Str) }\n\
         proc t.turn(b: t.Box) -> t.Box { b with { left = t.Way.right } }\n\
         fn t.side(ref b: t.Box) -> i64 { match b.left { left => 1, right => 2 } }\n\
         proc main() -> i64 { let b = t.turn(t.Box.box(5, t.Way.left, Str.clone(\"ab\"))); io.print_str(b.s); let k = b.n * 10 + t.side(b); match b { box(_, _, s) => { Str.drop(s); k } } }\n",
    );
    assert_eq!((status, out.as_str()), (52, "ab"));
}

/// A pattern of the program is still refused when an unused variable in it has the name of a constructor, and mistakes in the matches
/// that the compiler makes are told with the name of the field.
#[test]
fn a_written_pattern_with_the_name_of_a_constructor() {
    let no = |text: &str, code: &str| rejected(&format!("{FIELD}{text}\n"), code);
    let e = no("fn t.f(b: t.Box) -> i64 { match b { box(n, left) => n } }", "E2083");
    assert!(e.contains("write `left()`"), "{e}");
    no("fn t.f(b: t.Box) -> i64 { let box(n, left) = b; n }", "E2083");
    no("fn t.f(b: t.Box) -> i64 { match b { box(1, left) => 1, box(n, _) => n } }", "E2083");
    no("type t.D { d(b: t.Box) }\nfn t.f(d: t.D) -> i64 { match d { d(box(n, left)) => n } }", "E2083");
    // The same name with `()` is the constructor.
    let (status, _) = runs(&format!(
        "{FIELD}fn t.f(b: t.Box) -> i64 {{ match b {{ box(n, left()) => n, _ => 1 }} }}\n\
         proc main() -> i64 {{ t.f(t.Box.box(7, t.Way.left)) * 10 + t.f(t.Box.box(7, t.Way.right)) }}\n"
    ));
    assert_eq!(status, 71);
    let own = "type t.Way : Own { left, right(s: Str) }\ntype t.Box : Own { box(n: i64, left: t.Way) }\ntype t.R : Own { ok(w: t.Way), error(k: i64) }\n";
    let e = rejected(&format!("{own}proc t.f(b: t.Box) -> t.Box {{ b with {{ left = t.Way.left }} }}\n"), "E2503");
    assert!(e.contains("`left` is never consumed"), "{e}");
    let g = "proc t.g(n: i64) -> t.R { t.R.error(n) }\n";
    let e = rejected(&format!("{own}{g}proc t.f(n: i64) -> t.R {{ let left = t.g(n)?; t.R.error(2) }}\n"), "E2503");
    assert!(e.contains("`left` is never consumed"), "{e}");
    let r = "type t.R { ok(w: t.Way), error(k: i64) }\nfn t.g(n: i64) -> t.R { t.R.error(n) }\n";
    let e = no(&format!("{r}fn t.f(n: i64) -> t.R {{ let left = t.g(n)?; ? }}"), "E2001");
    assert!(e.contains("left: t.Way"), "{e}");
}

/// The patterns that messages propose can be written: they have no name that a pattern may not have.
#[test]
fn a_proposed_pattern_can_be_written() {
    let types = "type t.Way { left, right }\ntype t.S { none, some(left1: i64, left: t.Way) }\n";
    let text = |more: &str| format!("{types}fn t.f(s: t.S) -> i64 {{ match s {{ none => 0{more} }} }}\n");
    let e = rejected(&text(""), "E2017");
    assert!(e.contains("add the arm `some(left1, left2) => ..`"), "{e}");
    accepted(&text(", some(left1, left2) => 1"));
    rejected(&text(", some(left1, left) => 1"), "E2083");
    let e =
        rejected("const size: i64 = 3;\ntype t.S { none, some(size: i64) }\nfn t.f(s: t.S) -> i64 { match s { none => 0 } }\n", "E2017");
    assert!(e.contains("add the arm `some(size1) => ..`"), "{e}");
}
