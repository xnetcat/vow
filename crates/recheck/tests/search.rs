//! What `auto` finds by unfolding, equations, lemmas, cases and induction (LANGUAGE.md 8.3): the programs of `search.txt`, and
//! random equations about recursive functions, each compared with its values.

mod common;

use common::std_sources;
use vow_core::Decl;
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// The declarations of `src` that the kernel accepts, all of which the second checker has to accept, and for the others the code
/// and the notes.
fn check(src: &str) -> Vec<(String, Result<(), Vec<String>>)> {
    let mut files = std_sources();
    if let Some(rest) = src.strip_prefix("import \"std/vec.vow\";\n") {
        files.extend(["std/eq.vow", "std/vec.vow"].map(|f| (std::fs::read_to_string(common::repo().join(f)).expect(f), true)));
        files.push((rest.to_string(), false));
    } else {
        files.push((src.to_string(), false));
    }
    let (mut g, mut env, mut rc) = (Globals::with_builtins(), Env::new(), Rechecker::new());
    let mut out = Vec::new();
    for (i, (s, builtin)) in files.iter().enumerate() {
        let opts = ParseOptions { allow_builtin: *builtin, visible: None };
        out.clear();
        for d in parse_file(&mut g, i as u32, s, &opts).unwrap_or_else(|e| panic!("{e:?}\n{s}")) {
            let checked = env.check_decl(&d).map_err(|e| [vec![e[0].code.to_string()], e[0].notes.clone()].concat());
            if let Ok(d) = &checked {
                rc.add(d).unwrap_or_else(|e| panic!("only the second checker rejects `{}`: {e:?}\n{}", d.name(), text(s, d)));
            }
            out.push((d.name().to_string(), checked.map(|_| ())));
        }
    }
    out
}

fn text<'s>(src: &'s str, d: &Decl) -> &'s str {
    src.get(d.span().start as usize..d.span().end as usize).unwrap_or("")
}

/// The programs of `search.txt` whose number is `part` modulo 4.
fn programs(part: usize) {
    vow_kernel::with_big_stack(move || {
        let src = std::fs::read_to_string(common::repo().join("crates/recheck/tests/search.txt")).expect("search.txt");
        let programs: Vec<&str> = src.split("=== ").filter(|p| !p.is_empty()).collect();
        assert!(programs.len() > 45);
        for p in programs.iter().skip(part).step_by(4) {
            let (head, body) = p.split_once('\n').expect("a name");
            let results = check(body);
            let (last, before) = results.split_last().expect("a declaration");
            assert!(before.iter().all(|r| r.1.is_ok()), "{head}: {results:?}");
            match (&last.1, head.ends_with(" no")) {
                (Ok(()), false) => {}
                (Err(e), true) => assert!(["E2034", "E2035"].contains(&&*e[0]), "{head}: {e:?}"),
                (Ok(()), true) => panic!("{head} is false and was accepted"),
                (Err(e), false) => panic!("{head} is not proved: {e:?}"),
            }
        }
    });
}

#[test]
fn programs_1() {
    programs(0);
}

#[test]
fn programs_2() {
    programs(1);
}

#[test]
fn programs_3() {
    programs(2);
}

#[test]
fn programs_4() {
    programs(3);
}

// ----- Messages -----

/// What the last declaration of `src` fails with.
fn notes(src: &str) -> Vec<String> {
    check(src).pop().and_then(|r| r.1.err()).unwrap_or_else(|| panic!("accepted:\n{src}"))
}

const LISTS: &str = "type L { nil, cons(n: i64, l: L) }
fn len(l: L) -> i64 { match l { nil => 0, cons(n, r) => len(r) + 1 } }
fn app(a: L, b: L) -> L { match a { nil => b, cons(n, r) => L.cons(n, app(r, b)) } }
fn onto(l: L, on: L) -> L { match l { nil => on, cons(n, r) => onto(r, L.cons(n, on)) } }
";

/// A failure is said soon, also where a small term stands for a large value or is a part of itself.
#[test]
fn small_failures_with_large_values() {
    vow_kernel::with_big_stack(|| {
        let tree = "type T { tip, fork(a: T, b: T) }
            fn tree(n: i64) -> T decreases n { if n <= 0 { T.tip } else { let t = tree(n - 1); T.fork(t, t) } }\n";
        let said = notes(&format!("{tree}fn bad() -> Eq(T, tree(60), T.tip) {{ auto }}")).join("\n");
        assert!(said.contains("compute to different values"), "{said}");
        // Two values that are the same, which are found to be so in less than the work there is, or not at all.
        notes(&format!("{tree}fn bad(n: i64) -> Eq(T, tree(60), if n < 5 {{ tree(60) }} else {{ T.tip }}) {{ auto }}"));
        let node = "type N { leaf, node(a: N, b: N, c: N, d: N, e: N) }\n";
        for (more, what) in [("", "N.node(n, n, n, n, n)"), (", k: N, ghost g: Eq(N, k, N.node(n, m, n, m, n))", "N.node(k, k, k, k, k)")] {
            let said = notes(&format!("{node}fn bad(n: N, m: N{more}, ghost h: Eq(N, n, {what})) -> Eq(N, n, m) {{ auto }}"));
            assert!(said.iter().all(|n| n.len() < 4000), "{said:?}");
        }
    });
}

/// A type is looked at for each of its arguments: one that cannot have a value is no reason to show values.
#[test]
fn a_field_that_cannot_be_is_no_case() {
    vow_kernel::with_big_stack(|| {
        let keep = "type Box(A: Type) { box(x: A) }
            fn keep(n: i64) -> i64 decreases n { if n <= 0 { n } else { let _ = keep(n - 1); n } }\n";
        for (fields, is_false) in
            [("a: Box(i64), b: Box(Eq(i64, 0, 1))", false), ("a: Box(Box(Eq(i64, 0, 1)))", false), ("a: Box(i64), b: Box(Box(i64))", true)]
        {
            let said = notes(&format!("{keep}type R {{ r({fields}) }}\nfn bad(n: i64, r: R) -> Eq(i64, keep(n), n + 1) {{ auto }}"));
            assert_eq!(said.iter().any(|n| n.starts_with("the goal is false when")), is_false, "{fields}: {said:?}");
        }
    });
}

/// A lemma that a message says `auto` proves and then uses does both.
#[test]
fn the_lemma_of_a_message_can_be_pasted() {
    vow_kernel::with_big_stack(|| {
        let need = "fn need(a: L, b: L, ghost h: Eq(i64, len(app(a, b)), len(a) + len(b))) -> i64 { 0 }\n";
        let goals = [
            "fn use(a: L, b: L, n: i64) -> i64 where 0 <= n { need(a, b, auto) }\n",
            "fn use(a: L, b: L) -> i64 { ghost let _: Eq(Bool, len(app(a, b)) == len(a) + len(b) + 1, false) = auto; 0 }\n",
            "fn use(a: L, b: L, c: L) -> i64 { ghost let _: Eq(L, app(app(a, b), c), app(a, app(b, c))) = auto; 0 }\n",
        ];
        for goal in goals {
            let notes = notes(&format!("{LISTS}{need}{goal}"));
            let hint =
                notes.iter().find_map(|n| n.strip_prefix("hint: declare this lemma before, which `auto` proves and then uses here: `"));
            let lemma = hint.and_then(|h| h.strip_suffix('`')).unwrap_or_else(|| panic!("{notes:?}"));
            assert!(!notes.iter().any(|n| n.starts_with("the goal is false")), "it is true: {notes:?}");
            let all = check(&format!("{LISTS}{need}{lemma}\n{goal}"));
            assert!(all.iter().all(|r| r.1.is_ok()), "{lemma}: {all:?}");
        }
    });
}

/// The same where the lemma says more than the goal: it is about every accumulator, or about two arguments that are one in the goal.
#[test]
fn a_more_general_lemma_can_be_pasted() {
    vow_kernel::with_big_stack(|| {
        const MORE: &str = "fn app_nil(a: L) -> Eq(L, app(a, L.nil), a) { auto }
fn app_app(a: L, b: L, c: L) -> Eq(L, app(app(a, b), c), app(a, app(b, c))) { auto }
fn slow(l: L) -> L { match l { nil => L.nil, cons(n, r) => app(slow(r), L.cons(n, L.nil)) } }
fn sum(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { sum(n - 1) + n } }
fn sum_from(n: i64, acc: i64) -> i64 decreases n { if n <= 0 { acc } else { sum_from(n - 1, acc + n) } }
fn power(b: i64, n: i64) -> i64 decreases n { if n <= 0 { 1 } else { b * power(b, n - 1) } }
fn power.from(b: i64, n: i64, acc: i64) -> i64 decreases n { if n <= 0 { acc } else { power.from(b, n - 1, acc * b) } }
fn on(l: L) -> i64 { match l { nil => 0, cons(n, r) => on(r) + 1 } }
";
        for (goal, lemma) in [
            ("fn f(l: L) -> len(onto(l, L.nil)) == len(l) { auto }", "len(onto(l, on)) == len(l) + len(on)"),
            ("fn f(l: L) -> len(l) == len(onto(l, L.nil)) { auto }", "len(l) + len(on) == len(onto(l, on))"),
            ("fn f(l: L) -> Eq(L, onto(l, L.nil), slow(l)) { auto }", "Eq(L, onto(l, on), app(slow(l), on))"),
            ("fn f(n: i64) -> Eq(i64, sum(n), sum_from(n, 0)) { auto }", "Eq(i64, sum(n) + acc, sum_from(n, acc))"),
            (
                "fn f(b: i64, n: i64) -> Eq(i64, power.from(b, n, 1), power(b, n)) { auto }",
                "Eq(i64, power.from(b, n, acc), power(b, n) * acc)",
            ),
            ("fn f(l: L) -> Eq(i64, len(onto(l, L.cons(5, L.nil))), len(l) + 1) { auto }", "Eq(i64, len(onto(l, on)), len(l) + len(on))"),
            (
                "fn f(l: L) -> i64 { ghost let _: Eq(i64, len(onto(l, l)), len(l) + len(l)) = auto; 0 }",
                "Eq(i64, len(onto(l1, l)), len(l1) + len(l))",
            ),
            // The new variable is called as the parameter of `onto`, and the function `on` stands in the lemma.
            ("fn f(l: L) -> on(onto(l, L.nil)) == on(l) { auto }", "on(onto(l, on1)) == on(l) + on(on1)"),
        ] {
            let said = notes(&format!("{LISTS}{MORE}{goal}"));
            let hint =
                said.iter().find_map(|n| n.strip_prefix("hint: declare this lemma before, which `auto` proves and then uses here: `"));
            let found = hint.and_then(|h| h.strip_suffix('`')).unwrap_or_else(|| panic!("{goal}: {said:?}"));
            assert!(found.contains(lemma), "{goal}: {found}");
            let all = check(&format!("{LISTS}{MORE}{found}\n{goal}"));
            assert!(all.iter().all(|r| r.1.is_ok()), "{found}: {all:?}");
        }
        // Nothing is guessed for what is false.
        for goal in ["Eq(i64, len(onto(l, L.nil)), len(l) + 1)", "Eq(L, onto(l, L.nil), l)"] {
            let said = notes(&format!("{LISTS}{MORE}fn f(l: L) -> {goal} {{ auto }}")).join("\n");
            assert!(said.contains("the goal is false") && !said.contains("declare this lemma"), "{goal}: {said}");
        }
    });
}

/// The type of `f.unfold` has the proofs in it that are in the body of `f`, and who writes the equation has others.
#[test]
fn an_unfolded_call_proves_what_one_writes_for_it() {
    vow_kernel::with_big_stack(|| {
        let f = "fn f(n: i64, k: i64) -> i64 where 0 <= n decreases n { if n <= 0 { k } else { f(n - 1, k + 1) } }\n";
        let list =
            "fn g(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> L decreases n { if n <= 0 { L.nil } else { L.cons(n, g(n - 1, auto)) } }\n";
        let accepted = |text: &str| check(&format!("{LISTS}{f}{list}{text}")).iter().all(|r| r.1.is_ok());
        for text in [
            "fn a() -> Eq(i64, f(1, 0), f(0, 1)) { f.unfold(1, 0) }",
            "fn a() -> Eq(i64, f(2, 0), if 2 <= 0 { 0 } else { f(1, 1) }) { f.unfold(2, 0) }",
            "fn a(n: i64, k: i64) -> Eq(i64, f(n, k), if n <= 0 { k } else { f(n - 1, k + 1) }) where 0 <= n { f.unfold(n, k) }",
            "fn a() -> i64 { ghost let h: Eq(i64, f(1, 0), f(0, 1)) = f.unfold(1, 0); 0 }",
            "fn need(ghost h: Eq(i64, f(1, 0), f(0, 1))) -> i64 { 0 }\nfn a() -> i64 { need(f.unfold(1, 0)) }",
            "fn a() -> Eq(L, g(1), L.cons(1, g(0))) { g.unfold(1) }",
        ] {
            assert!(accepted(text), "{text}: {:?}", check(&format!("{LISTS}{f}{list}{text}")));
        }
        for text in [
            "fn a() -> Eq(i64, f(1, 0), f(0, 2)) { f.unfold(1, 0) }",
            "fn a() -> Eq(i64, f(0, 1), f(1, 0)) { f.unfold(1, 0) }",
            "fn a() -> Eq(i64, f(1, 0), f(0, 1)) { f.unfold(2, 0) }",
            "fn a() -> Eq(L, g(1), L.cons(2, g(0))) { g.unfold(1) }",
            "fn a() -> Eq(L, g(1), g(0)) { g.unfold(1) }",
        ] {
            assert!(!accepted(text), "{text}");
        }
    });
}

/// The type of `cut` has the proofs of the conditions of `items` in it, and the one of `0 <= size(l)` takes the law `size_nonneg`. The kernel
/// makes these proofs again when it writes the type, but it took the result for another type, because it had `refl` for `0 <= 0`, and left
/// them out. Then the second checker refused the program.
#[test]
fn a_type_that_is_found_has_its_proofs() {
    vow_kernel::with_big_stack(|| {
        const ITEMS: &str = "fn size(l: L) -> i64 { match l { nil => 0, cons(n, r) => if size(r) < 1000 { size(r) +% 1 } else { 1000 } } }
fn size_nonneg(l: L) -> Eq(Bool, 0 <= size(l), true) { auto }
fn items(l: L, i: i64, k: i64, to: L) -> L where 0 <= i, k <= size(l) decreases k - i { if i < k { L.cons(i, items(l, i + 1, k, to)) } else { to } }
fn split(l: L, i: i64, m: i64, k: i64, to: L) -> Eq(L, items(l, i, k, to), items(l, i, m, items(l, m, k, to))) where 0 <= i, i <= m, m <= k, k <= size(l) decreases m - i { auto }
fn all(l: L, m: i64) -> (to: L) -> Eq(L, items(l, m, size(l), to), items(l, m, size(l), to)) where 0 <= m { fn(to: L) => auto }
";
        for text in [
            "fn cut(l: L, to: L) -> i64 { ghost let cut = split(l, 0, size(l), size(l), to); 0 }",
            "fn cut(l: L, to: L) -> Eq(L, items(l, 0, size(l), to), items(l, 0, size(l), items(l, size(l), size(l), to))) { let cut = split(l, 0, size(l), size(l), to); cut }",
            "fn cut(l: L, to: L) -> Eq(L, items(l, 0, size(l), to), items(l, 0, size(l), items(l, size(l), size(l), to))) { split(l, 0, size(l), size(l), to) }",
            "fn cut(l: L) -> i64 { ghost let cut = all(l, size(l)); 0 }",
            "fn cut(l: L) -> i64 { let cut = all(l, size(l)); 0 }",
        ] {
            let all = check(&format!("{LISTS}{ITEMS}{text}"));
            assert!(all.iter().all(|r| r.1.is_ok()), "{text}: {all:?}");
        }
        for text in [
            "fn cut(l: L, to: L) -> i64 { ghost let cut = split(l, 0 - size(l), size(l), size(l), to); 0 }",
            "fn cut(l: L, to: L) -> i64 { ghost let cut = split(l, 0, size(l), size(l) + 1, to); 0 }",
            "fn cut(l: L) -> i64 { ghost let cut = all(l, 0 - 1); 0 }",
        ] {
            assert!(check(&format!("{LISTS}{ITEMS}{text}")).iter().any(|r| r.1.is_err()), "{text}");
        }
    });
}

/// An argument that is left out is found as a value and written as a term. In the one of `trans` stands `at(l, if false { 1 } else { 0 }, auto, auto)`,
/// and the kernel wrote `refl` for the first of the proofs, `0 <= 0`. Then it was not what the type of `pick.unfold` has, and only the second
/// checker saw it.
#[test]
fn an_argument_that_is_found_keeps_its_proofs() {
    vow_kernel::with_big_stack(|| {
        const PICK: &str = "fn size(l: L) -> i64 { match l { nil => 0, cons(n, r) => if size(r) < 1000 { size(r) +% 1 } else { 1000 } } }
fn at(l: L, i: i64) -> i64 where 0 <= i, i < size(l) decreases i { if i <= 0 { size(l) } else { 1 +% at(l, i - 1) } }
fn pick(last: Bool, l: L, best: i64, left: i64) -> i64 decreases left {
  let i = if last { 1 } else { 0 };
  if i < size(l) && 0 < left { pick(last, l, at(l, i), left - 1) } else { best }
}
fn trans(ghost T: Type, ghost a: T, ghost b: T, ghost c: T, ghost ab: Eq(T, a, b), ghost bc: Eq(T, b, c)) -> Eq(T, a, c) { auto }
";
        let given = "l: L, best: i64, left: i64";
        for text in [
            format!("fn a({given}, ghost none: size(l) == 0) -> Eq(i64, pick(false, l, best, left), best) {{ trans(pick.unfold(false, l, best, left), auto) }}"),
            format!("fn a({given}, last: Bool, ghost none: size(l) == 0) -> Eq(i64, pick(last, l, best, left), best) {{ trans(pick.unfold(last, l, best, left), auto) }}"),
        ] {
            let all = check(&format!("{LISTS}{PICK}{text}"));
            assert!(all.iter().all(|r| r.1.is_ok()), "{text}: {all:?}");
        }
        for text in [
            // Not without the condition, nor for the other index.
            format!("fn a({given}) -> Eq(i64, pick(false, l, best, left), best) {{ trans(pick.unfold(false, l, best, left), auto) }}"),
            format!("fn a({given}, ghost one: size(l) == 1) -> Eq(i64, pick(false, l, best, left), best) {{ trans(pick.unfold(false, l, best, left), auto) }}"),
            format!("fn a({given}, ghost none: size(l) == 0) -> Eq(i64, pick(false, l, best, left), best) {{ trans(pick.unfold(true, l, best, left), auto) }}"),
            // Two calls that have proofs about different numbers.
            "fn a(l: L, ghost two: 2 <= size(l)) -> Eq(i64, at(l, 0), at(l, 1)) { auto }".to_string(),
            "fn a(l: L, ghost two: 2 <= size(l)) -> Eq(i64, at(l, 0), at(l, 1)) { refl(i64, at(l, 0)) }".to_string(),
            "fn a(l: L, k: Bool, ghost two: 2 <= size(l), ghost is: Eq(i64, at(l, if k { 1 } else { 0 }), 5)) -> Eq(i64, at(l, 0), 5) { is }".to_string(),
            "fn a(l: L, ghost two: 2 <= size(l), ghost is: Eq(i64, at(l, 1), 5)) -> Eq(i64, at(l, 0), 5) { trans(auto, is) }".to_string(),
        ] {
            assert!(check(&format!("{LISTS}{PICK}{text}")).iter().any(|r| r.1.is_err()), "{text}");
        }
    });
}

/// A goal that is a fact in scope word for word, with a function in it, which the search does not look into.
#[test]
fn a_fact_proves_itself() {
    vow_kernel::with_big_stack(|| {
        const VALUE: &str = "type Nat { nat(n: i64, d: L) }
fn at(l: L, i: i64) -> i64 where 0 <= i { match l { nil => 0, cons(n, r) => if i <= 0 { n } else { at(r, i - 1) } } }
fn worth(f: (i64) -> i64, i: i64, l: L) -> L { match l { nil => L.nil, cons(_, r) => L.cons(f(i), worth(f, i +% 1, r)) } }
fn value(q: Nat) -> L { worth(fn(i) => if 0 <= i && i < q.n { at(q.d, i) } else { 0 }, 0, q.d) }
";
        let accepted = |text: &str| check(&format!("{LISTS}{VALUE}{text}")).iter().all(|r| r.1.is_ok());
        let given = "w: L, q: Nat, v: L, ghost is: Eq(L, w, app(value(q), v))";
        assert!(accepted(&format!("fn same({given}) -> Eq(L, w, app(value(q), v)) {{ auto }}")));
        assert!(accepted(&format!("proc same({given}) -> Eq(L, w, app(value(q), v)) {{ let h: Eq(L, w, app(value(q), v)) = auto; h }}")));
        for wrong in ["Eq(L, v, app(value(q), v))", "Eq(L, w, app(value(q), w))", "Eq(L, w, value(q))"] {
            assert!(!accepted(&format!("fn same({given}) -> {wrong} {{ auto }}")), "{wrong}");
        }
        // The function is another one: 1 and not 0 behind the end.
        let other = "worth(fn(i) => if 0 <= i && i < q.n { at(q.d, i) } else { 1 }, 0, q.d)";
        assert!(!accepted(&format!("fn same({given}) -> Eq(L, w, app({other}, v)) {{ auto }}")));
    });
}

#[test]
fn a_message_has_the_case_that_is_left_or_values() {
    vow_kernel::with_big_stack(|| {
        // It takes a statement about every list to put `l` onto. The message says so by the one that is left, and has that statement.
        let said = notes(&format!("{LISTS}fn len_back(l: L) -> Eq(i64, len(onto(l, L.nil)), len(l)) {{ auto }}")).join("\n");
        assert!(
            said.contains("left to prove when `l` is `L.cons(n, l1)`: Eq(i64, len(onto(l1, L.cons(n, L.nil))), len(l1) + 1)"),
            "{said}"
        );
        let lemma = "`fn len_onto(ghost l: L, ghost on: L) -> Eq(i64, len(onto(l, on)), len(l) + len(on)) { auto }`";
        assert!(said.contains(&format!("which `auto` proves and then uses here: {lemma}")), "{said}");
        // Values are computed, so the goal is false for them.
        let said = notes(&format!("{LISTS}fn f(a: L, b: L) -> Eq(L, app(a, b), app(b, a)) {{ auto }}")).join("\n");
        assert!(said.contains("the goal is false when a = L.cons(") && !said.contains("hint"), "{said}");
        let said = notes(&format!("{LISTS}fn f(a: L, i: i64) -> Eq(i64, len(L.cons(i, a)), 1) where 0 <= i {{ auto }}")).join("\n");
        assert!(said.contains("the goal is false, and the facts hold, when a = L.cons("), "{said}");
    });
}

/// Values are given for a false goal only when every fact in scope was computed for them and holds, also one about a variable that is
/// not in the goal, one in a value, and one that is a function.
#[test]
fn values_agree_with_every_fact() {
    vow_kernel::with_big_stack(|| {
        const HEAD: &str = "type O { none, some(v: i64) }
type R { r(x: i64, ghost lo: Eq(Bool, 5 < x, true)) }
type Never { }
axiom any: (n: i64) -> O;
fn pick(n: i64) -> O { if 1 < n && n < 9 { O.some(n) } else { O.none } }
fn s(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { i64.xor(s(n - 1), 0) + n } }
fn has(l: L, x: i64) -> Bool { match l { nil => false, cons(h, t) => h == x || has(t, x) } }
";
        let said = |goal: &str| notes(&format!("{LISTS}{HEAD}{goal}")).join("\n");
        for goal in [
            "fn f(n: i64) -> i64 { match pick(n) { none => 0, some(v) => { ghost let _: 0 < s(n) = auto; 0 } } }",
            "fn f(a: L, n: i64) -> 0 < len(a) where has(a, n) { auto }",
            "fn f(n: i64, ghost k: (i: i64) -> Eq(Bool, i < n, true)) -> 0 < s(n) { auto }",
            "fn f(n: i64, no: Never) -> 0 < s(n) { auto }",
            "fn f(n: i64, r: R, ghost h: Eq(i64, r.x, n)) -> 0 < s(n) { auto }",
        ] {
            let said = said(goal);
            assert!(!said.contains("the goal is false") || said.contains("the solver cannot exclude"), "{goal}\n{said}");
            assert!(!said.contains("the facts hold"), "{goal}\n{said}");
        }
        let unread = said("fn f(n: i64) -> i64 { match pick(n) { none => 0, some(v) => { ghost let _: 0 < s(n) = auto; 0 } } }");
        assert!(unread.contains("it did not look at `Eq(O, pick(n), O.some(v))`"), "{unread}");
        // The solver reads no equation of an `O`. One that holds, or that computes to one that does for the values, is no reason for doubt.
        for (fact, holds) in [("Eq(O, O.none, O.none)", true), ("Eq(O, pick(n), O.none)", true), ("Eq(O, any(n), O.none)", false)] {
            let said = said(&format!("fn f(n: i64, ghost h: {fact}) -> n < 1 where 0 < n, n < 2 {{ auto }}"));
            let sure = said.contains("the goal is false, and the facts hold, when n = 1");
            assert!(sure == holds && said.contains("it did not look at") != holds, "{fact}\n{said}");
        }
        // With the facts that hold there are values, and the numbers next to those in the goal and the facts are among them.
        for (goal, values) in [
            ("fn f(a: L, n: i64) -> len(a) < 1 where has(a, n) { auto }", ", and the facts hold, when a = L.cons(0, L.nil), n = 0"),
            ("fn f(n: i64) -> s(n) < 700 where n < 40 { auto }", ", and the facts hold, when n = 39"),
            ("fn f(a: L, x: i64) -> has(a, x) where 3 < x { auto }", ", and the facts hold, when a = L.nil, x = 4"),
            ("fn f(n: i64) -> i64 { match pick(n) { none => 0, some(v) => { ghost let _: s(n) < 36 = auto; 0 } } }", " when n = 8, v = 8"),
        ] {
            let said = said(goal);
            assert!(said.contains(&format!("the goal is false{values}")), "{goal}\n{said}");
        }
    });
}

/// A lemma that is false for some values is not offered.
#[test]
fn no_false_lemma_is_offered() {
    vow_kernel::with_big_stack(|| {
        const HAS: &str = "fn has(l: L, x: i64) -> Bool { match l { nil => false, cons(h, t) => h == x || has(t, x) } }\n";
        for goal in [
            "fn use(a: L, x: i64, s: Str) -> i64 { if 3 < x && Str.len(s) == 2 { ghost let _: has(a, x) = auto; Str.drop(s); 0 } else { Str.drop(s); 1 } }",
            "fn use(a: L, x: i64, s: Str) -> i64 { if 100 < x && Str.len(s) == 2 { ghost let _: has(a, x) = auto; Str.drop(s); 0 } else { Str.drop(s); 1 } }",
        ] {
            let said = notes(&format!("{LISTS}{HAS}{goal}")).join("\n");
            assert!(!said.contains("fn has"), "{said}");
        }
    });
}

// ----- Random equations -----

const FUNCTIONS: &str = "type N { z, s(n: N) }
type L { nil, cons(h: i64, t: L) }
fn plus(a: N, b: N) -> N { match a { z => b, s(k) => N.s(plus(k, b)) } }
fn twice(a: N) -> N { match a { z => N.z, s(k) => N.s(N.s(twice(k))) } }
fn app(a: L, b: L) -> L { match a { nil => b, cons(h, t) => L.cons(h, app(t, b)) } }
fn onto(a: L, b: L) -> L { match a { nil => b, cons(h, t) => onto(t, L.cons(h, b)) } }
fn grow(a: L, by: i64) -> L { match a { nil => L.nil, cons(h, t) => L.cons(h + by, grow(t, by)) } }
fn len(a: L) -> i64 { match a { nil => 0, cons(h, t) => len(t) + 1 } }
fn sum(a: L) -> i64 { match a { nil => 0, cons(h, t) => h + sum(t) } }
fn number(a: N) -> i64 { match a { z => 0, s(k) => number(k) + 1 } }
fn half(n: i64) -> i64 decreases n { if n <= 1 { 0 } else { half(n - 2) + 1 } }
fn to(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { to(n - 1) + n } }
";

#[derive(Clone, Copy, PartialEq)]
enum Ty {
    N,
    L,
    I,
}

#[derive(Clone, Debug, PartialEq)]
enum Value {
    N(u32),
    /// The first element is the last one here.
    L(Vec<i64>),
    I(i64),
}

#[derive(Clone)]
enum E {
    Var(usize),
    Int(i64),
    Call(&'static str, Vec<E>),
}

/// The parameters of every goal.
const PARAMS: [(&str, Ty); 6] = [("a", Ty::N), ("b", Ty::N), ("l", Ty::L), ("m", Ty::L), ("i", Ty::I), ("j", Ty::I)];

const CALLS: &[(&str, &[Ty], Ty)] = &[
    ("N.z", &[], Ty::N),
    ("N.s", &[Ty::N], Ty::N),
    ("plus", &[Ty::N, Ty::N], Ty::N),
    ("twice", &[Ty::N], Ty::N),
    ("L.nil", &[], Ty::L),
    ("L.cons", &[Ty::I, Ty::L], Ty::L),
    ("app", &[Ty::L, Ty::L], Ty::L),
    ("onto", &[Ty::L, Ty::L], Ty::L),
    ("grow", &[Ty::L, Ty::I], Ty::L),
    ("len", &[Ty::L], Ty::I),
    ("sum", &[Ty::L], Ty::I),
    ("number", &[Ty::N], Ty::I),
    ("half", &[Ty::I], Ty::I),
    ("to", &[Ty::I], Ty::I),
    ("+", &[Ty::I, Ty::I], Ty::I),
    ("*", &[Ty::I, Ty::I], Ty::I),
];

fn eval(e: &E, env: &[Value]) -> Value {
    use Value::{I, L, N};
    let (f, args) = match e {
        E::Var(i) => return env[*i].clone(),
        E::Int(n) => return I(*n),
        E::Call(f, args) => (*f, args.iter().map(|a| eval(a, env)).collect::<Vec<_>>()),
    };
    match (f, &args[..]) {
        ("N.z", []) => N(0),
        ("N.s", [N(a)]) => N(a + 1),
        ("plus", [N(a), N(b)]) => N(a + b),
        ("twice", [N(a)]) => N(2 * a),
        ("L.nil", []) => L(Vec::new()),
        ("L.cons", [I(h), L(t)]) => L([&t[..], &[*h]].concat()),
        ("app", [L(a), L(b)]) => L([&b[..], &a[..]].concat()),
        ("onto", [L(a), L(b)]) => L(b.iter().chain(a.iter().rev()).copied().collect()),
        ("grow", [L(a), I(by)]) => L(a.iter().map(|x| x.wrapping_add(*by)).collect()),
        ("len", [L(a)]) => I(a.len() as i64),
        ("sum", [L(a)]) => I(a.iter().fold(0, |s, x| s.wrapping_add(*x))),
        ("number", [N(a)]) => I(i64::from(*a)),
        ("half", [I(n)]) => I(if *n <= 1 { 0 } else { n / 2 }),
        ("to", [I(n)]) => I(if *n <= 0 { 0 } else { (i128::from(*n) * (i128::from(*n) + 1) / 2) as i64 }),
        ("+", [I(a), I(b)]) => I(a.wrapping_add(*b)),
        ("*", [I(a), I(b)]) => I(a.wrapping_mul(*b)),
        _ => unreachable!("{f} {args:?}"),
    }
}

fn show(e: &E) -> String {
    match e {
        E::Var(i) => PARAMS[*i].0.to_string(),
        E::Int(n) => n.to_string(),
        E::Call(op @ ("+" | "*"), args) => format!("({} {op} {})", show(&args[0]), show(&args[1])),
        E::Call(f, args) if args.is_empty() => (*f).to_string(),
        E::Call(f, args) => format!("{f}({})", args.iter().map(show).collect::<Vec<_>>().join(", ")),
    }
}

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % n as u64) as usize
    }

    fn term(&mut self, ty: Ty, depth: usize) -> E {
        if depth == 0 || self.below(5) == 0 {
            if ty == Ty::I && self.below(3) == 0 {
                return E::Int(self.below(3) as i64);
            }
            // Mostly the first of the two variables, so that the sides have something in common.
            let first = PARAMS.iter().position(|p| p.1 == ty).expect("a variable");
            return E::Var(first + usize::from(self.below(3) == 0));
        }
        let calls: Vec<_> = CALLS.iter().filter(|c| c.2 == ty).collect();
        let (f, args, _) = calls[self.below(calls.len())];
        E::Call(f, args.iter().map(|a| self.term(*a, depth - 1)).collect())
    }

    /// A term that is equal to `e` for every value: one law of these functions is used somewhere in it.
    fn rewritten(&mut self, e: &E) -> E {
        let call = |f, args: &[&E]| E::Call(f, args.iter().map(|a| (*a).clone()).collect());
        let E::Call(f, args) = e else { return e.clone() };
        let new = match (*f, &args[..]) {
            ("plus" | "+" | "*", [a, b]) => Some(call(*f, &[b, a])),
            ("twice", [a]) => Some(call("plus", &[a, a])),
            ("app", [E::Call("app", x), c]) => Some(call("app", &[&x[0], &call("app", &[&x[1], c])])),
            ("len" | "sum", [E::Call("app" | "onto", x)]) => Some(call("+", &[&call(*f, &[&x[0]]), &call(*f, &[&x[1]])])),
            ("len", [E::Call("grow", x)]) => Some(call("len", &[&x[0]])),
            ("number", [E::Call("plus", x)]) => Some(call("+", &[&call("number", &[&x[0]]), &call("number", &[&x[1]])])),
            _ => None,
        };
        match new.filter(|_| self.below(4) > 0) {
            Some(e) => e,
            None if args.is_empty() => e.clone(),
            None => {
                let mut args = args.clone();
                let k = self.below(args.len());
                args[k] = self.rewritten(&args[k]);
                E::Call(f, args)
            }
        }
    }
}

/// Values for the parameters: every small one, and numbers at the ends.
fn values() -> Vec<Vec<Value>> {
    let of = |ty: Ty| match ty {
        Ty::N => (0..3).map(Value::N).collect::<Vec<_>>(),
        Ty::L => [vec![], vec![1], vec![2, 1], vec![0, 0, 3]].map(Value::L).to_vec(),
        Ty::I => [-1, 0, 1, 2, 5, i64::MIN, i64::MAX].map(Value::I).to_vec(),
    };
    let mut all = vec![Vec::new()];
    for (_, ty) in PARAMS {
        all = all.iter().flat_map(|env| of(ty).into_iter().map(move |v| [&env[..], &[v]].concat())).collect();
    }
    all
}

/// `count` random goals, a third of them with an equation as a fact: none that is false for some values is accepted.
fn random(seed: u64, count: usize) {
    vow_kernel::with_big_stack(move || {
        let (mut r, envs) = (Random(seed), values());
        let mut src = FUNCTIONS.to_string();
        let mut truth = Vec::new();
        for k in 0..count {
            let ty = [Ty::N, Ty::L, Ty::I, Ty::I][r.below(4)];
            let left = r.term(ty, 3);
            // Half of them are true: what is not found of these shows that the test has something to find.
            let right = if r.below(2) == 0 { r.rewritten(&left) } else { r.term(ty, 2) };
            let fact = (r.below(3) == 0).then(|| {
                let ty = [Ty::N, Ty::L, Ty::I][r.below(3)];
                (ty, r.term(ty, 1), r.term(ty, 2))
            });
            let eq = |ty: Ty, a: &E, b: &E| {
                let ty = match ty {
                    Ty::N => "N",
                    Ty::L => "L",
                    Ty::I => "i64",
                };
                format!("Eq({ty}, {}, {})", show(a), show(b))
            };
            let given = fact.as_ref().map_or(String::new(), |(ty, a, b)| format!(", ghost h: {}", eq(*ty, a, b)));
            src += &format!("fn goal{k}(a: N, b: N, l: L, m: L, i: i64, j: i64{given}) -> {} {{ auto }}\n", eq(ty, &left, &right));
            let holds = |env: &Vec<Value>| fact.as_ref().is_none_or(|(_, a, b)| eval(a, env) == eval(b, env));
            truth.push(envs.iter().filter(|e| holds(e)).all(|env| eval(&left, env) == eval(&right, env)));
        }
        let results = check(&src);
        let goals = &results[results.len() - count..];
        let (mut found, mut missed) = (0, 0);
        for (k, (goal, _)) in goals.iter().zip(&truth).enumerate().filter(|(_, (g, _))| g.1.is_ok()) {
            assert!(truth[k], "{} is false: {}", goal.0, src.lines().find(|l| l.contains(&format!("fn goal{k}("))).unwrap_or(""));
            found += 1;
        }
        for (goal, _) in goals.iter().zip(&truth).filter(|(g, t)| **t && g.1.is_err()) {
            missed += 1;
            if std::env::var_os("SHOW").is_some() {
                eprintln!("not found: {}", src.lines().find(|l| l.contains(&format!("fn {}(", goal.0))).unwrap_or(""));
            }
        }
        eprintln!("{found} of {} true ones proved, {} false ones refused", found + missed, count - found - missed);
        assert!(found * 2 > missed && found > count / 8);
    });
}

#[test]
fn random_equations_1() {
    random(0x5EED_0001, 60);
}

#[test]
fn random_equations_2() {
    random(0x5EED_0002, 60);
}

/// Many more: `SEED=n cargo test -p vow-recheck --test search -- --ignored --nocapture`, with `SHOW=1` for the true ones that are
/// not found.
#[test]
#[ignore = "takes about a minute"]
fn random_equations_at_length() {
    let first: u64 = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let run = |k: u64| {
        std::thread::spawn(move || (0..8).for_each(|n| random(first.wrapping_add(k * 8 + n).wrapping_mul(0x9E37_79B9_7F4A_7C15), 60)))
    };
    for t in (0..4).map(run).collect::<Vec<_>>() {
        t.join().expect("a goal that is false, or one that only one checker accepts");
    }
}

/// A goal is said to be false, and not looked for, only when every value in scope can be there: `auto` proves the first goals with
/// what the length of an array says, and the others have a proof that is only not found.
#[test]
fn values_agree_with_every_type_in_scope() {
    vow_kernel::with_big_stack(|| {
        const HEAD: &str = "type N { zero, succ(n: N) }
fn clamp(n: i64) -> i64 { if n < 0 { 0 } else { n } }
fn s(n: i64) -> i64 decreases n { if n <= 0 { n } else { s(n - 1) + n } }
fn pos(n: N) -> Bool { match n { zero => false, succ(m) => true } }
fn Odd(n: N) -> Type { match n { zero => Eq(Bool, false, true), succ(m) => match m { zero => Unit, succ(k) => Odd(k) } } }
fn P(n: i64) -> Type decreases n { if n <= 0 { Eq(Bool, false, true) } else { if n == 1 { Unit } else { P(n - 1) } } }
axiom Held : i64 -> Type;
type Hold { hold(n: i64, ghost ok: Held(n)) }
type Two(T: Type) { two(a: T, b: T) }
type Never { more(x: Never) }
type Nor { more(x: Two(Nor), n: i64) }
";
        for scope in ["ref b: Bytes(n)", "ref b: Array(i64, n)", "ghost b: I32s(n)", "ghost T: Type, ref b: Array(T, n)"] {
            let all = check(&format!("{HEAD}fn f(ghost n: i64, {scope}) -> Eq(i64, s(clamp(n)) + n * n, s(n) + n * n) {{ auto }}"));
            assert!(all.iter().all(|r| r.1.is_ok()), "{scope}: {all:?}");
        }
        for (scope, goal) in [
            ("n: N, ghost h: Odd(n)", "Eq(Bool, pos(n), true)"),
            ("n: i64, ghost h: P(n)", "0 < s(n)"),
            ("ghost n: i64, ghost h: Held(n)", "0 < s(n)"),
            ("ghost n: i64, h: Hold", "0 < s(n)"),
            ("n: i64, ghost h: (i: i64) -> Bytes(i)", "0 < s(n)"),
            ("n: i64, x: Never", "0 < s(n)"),
            ("n: i64, x: Nor", "0 < s(n)"),
        ] {
            let said = notes(&format!("{HEAD}fn f({scope}) -> {goal} {{ auto }}")).join("\n");
            assert!(!said.contains("the goal is false when n = "), "{scope}\n{said}");
        }
        // These have values, so that the goal is false for some.
        for (scope, values) in [
            ("ghost n: i64, ref b: Bytes(n)", "n = 5"),
            ("n: i64, x: N, y: Two(Two(i64))", "n = 5"),
            ("n: i64, ghost T: Type, x: T, y: Two(T), f: (x: T) -> T", "n = 5"),
            ("n: i64, x: Str, f: (i: i64) -> N", "n = 5"),
        ] {
            let said = notes(&format!("{HEAD}fn f({scope}) -> s(n) < 5 {{ auto }}")).join("\n");
            assert!(said.contains(&format!("the goal is false when {values}")), "{scope}\n{said}");
        }
    });
}

/// Where several functions could be named, a message names the same one in every run.
#[test]
fn a_message_is_the_same_in_every_run() {
    vow_kernel::with_big_stack(|| {
        let funs: String =
            (0..6).map(|i| format!("fn g{i}(l: L) -> i64 {{ match l {{ nil => {i}, cons(h, t) => g{i}(t) * 2 }} }}\n")).collect();
        let text = format!(
            "{LISTS}{funs}fn f(ghost p: L -> L, l: L) -> g0(p(l)) + g1(p(l)) + g2(p(l)) + g3(p(l)) < g4(p(l)) + g5(p(l)) {{ auto }}"
        );
        let first = notes(&text);
        assert!(first.iter().any(|n| n.contains("knows no more about `g0`")), "{first:?}");
        assert!((0..8).all(|_| notes(&text) == first));
    });
}

/// What was found for a goal about one instance says nothing about the same goal for another one, in the same declaration too. The
/// functions of an instance that is not known have no values.
#[test]
fn values_are_those_of_the_instance() {
    vow_kernel::with_big_stack(|| {
        const HEAD: &str = "interface R(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law le_refl(a: T) -> le(a, a); }
type Up { up(v: i64) }
type Down { down(v: i64) }
instance R(Up) { fn le(a, b) { a.v <= b.v } }
instance R(Down) { fn le(a, b) { b.v <= a.v } }
fn count(ghost T: Type, a: T, b: T, l: L) -> i64 where T: R { match l { nil => 0, cons(h, t) => count(a, b, t) + (if R.le(a, b) { 1 } else { 0 }) } }
fn length(l: L) -> i64 { match l { nil => 0, cons(h, t) => length(t) + 1 } }
fn count_up(ghost l: L) -> Eq(i64, count(Up.up(1), Up.up(2), l), length(l)) { auto }
fn count_down(ghost l: L) -> Eq(i64, count(Down.down(1), Down.down(2), l), 0) { auto }
";
        let (up, down) = ("Eq(i64, count(Up.up(1), Up.up(2), l), length(l))", "Eq(i64, count(Down.down(1), Down.down(2), l), length(l))");
        let same = "fn same(ghost T: Type, a: T, l: L) -> Eq(i64, count(a, a, l), length(l)) where T: R { auto }";
        let all = check(&format!("{LISTS}{HEAD}{same}"));
        assert!(all.iter().all(|r| r.1.is_ok()), "{all:?}");
        for (first, second) in [(up, down), (down, up)] {
            let said = notes(&format!("{LISTS}{HEAD}fn f(l: L) -> i64 {{ ghost let a: {first} = auto; ghost let b: {second} = auto; 0 }}"));
            assert!(said.iter().any(|n| n.starts_with("goal: Eq(i64, count(Down, ")), "{said:?}");
            let is_false = |n: &String| n.starts_with("the goal is false") && n.ends_with(" when l = L.cons(0, L.nil)");
            assert!(said.iter().any(is_false), "{said:?}");
        }
        for goal in ["Eq(i64, count(a, a, l), 0)", "Eq(i64, count(a, b, l), length(l))"] {
            let said = notes(&format!("{LISTS}{HEAD}fn f(ghost T: Type, a: T, b: T, l: L) -> {goal} where T: R {{ auto }}")).join("\n");
            assert!(said.contains("left to prove") && !said.contains("the goal is false when"), "{goal}\n{said}");
        }
    });
}

/// A term without variables has one value. If it is not computed, the values that the solver has for it are none that make the goal
/// false: the program would give 0 here.
#[test]
fn a_term_that_is_not_computed_has_no_values() {
    vow_kernel::with_big_stack(|| {
        for (goal, term) in [
            ("fn f() -> f64.to_i64(0.0 /. 0.0) == 0 { auto }", "f64.to_i64(0.0 /. 0.0)"),
            ("fn f(n: i64) -> f64.to_i64(2.5) == n + 1 where 0 <= n { auto }", "f64.to_i64(2.5)"),
            ("axiom c.d: (n: i64) -> i64;\nfn f() -> c.d(1) == 0 { auto }", "c.d(1)"),
        ] {
            let said = notes(goal).join("\n");
            assert!(said.contains(&format!("`{term}` is not computed here, so its value is unknown")), "{said}");
            assert!(said.contains("the solver cannot exclude") && !said.contains("the goal is false when"), "{said}");
        }
        let said = notes("fn f(x: f64) -> f64.to_i64(x) == 0 { auto }").join("\n");
        assert!(said.contains("the goal is false when f64.to_i64(x) = "), "{said}");
    });
}

/// What is found out before a search takes no steps of the declaration, however much is in scope.
#[test]
fn a_large_scope_costs_no_proof() {
    vow_kernel::with_big_stack(|| {
        let types: String = (1..28).map(|i| format!("type R{i} {{ r{i}(a: R{}, b: R{}) }}\n", i - 1, i - 1)).collect();
        let scope: String = (0..150).map(|i| format!(", ghost x{i}: R27")).collect();
        let goals = "  ghost let _: Eq(L, same(a), a) = auto;\n".repeat(200);
        let all = check(&format!(
            "type L {{ nil, cons(h: i64, t: L) }}
fn same(a: L) -> L {{ match a {{ nil => L.nil, cons(h, t) => L.cons(h, t) }} }}
type R0 {{ r0(a: i64, b: i64) }}
{types}fn f(a: L{scope}) -> i64 {{
{goals}  0
}}"
        ));
        assert!(all.iter().all(|r| r.1.is_ok()), "{:?}", all.iter().find(|r| r.1.is_err()));
    });
}

/// A goal with a condition does not follow from a search for it: the lemma without the condition can have a proof that it has not.
#[test]
fn a_condition_hides_no_lemma() {
    vow_kernel::with_big_stack(|| {
        let goal = "fn f(a: L) -> Eq(L, app(a, L.nil), a) where 0 < len(a) { auto }";
        let said = notes(&format!("{LISTS}{goal}")).join("\n");
        let lemma = "fn app_is(ghost a: L) -> Eq(L, app(a, L.nil), a) { auto }";
        assert!(said.contains("which `auto` proves and then uses here") && said.contains(lemma), "{said}");
        let all = check(&format!("{LISTS}{lemma}\n{goal}"));
        assert!(all.iter().all(|r| r.1.is_ok()), "{all:?}");
    });
}
