//! What the module answers, without a browser. `ci/play.mjs` compares it with `vow` for whole programs.

use vow_cli::json::{parse, Json, Value};
use vow_play::{Files, Options, Play, Reason};

fn value(j: &Json) -> Value {
    parse(&j.encode()).expect("JSON")
}

fn open(play: &mut Play, text: &str) {
    play.open(Files { root: "main.vow".into(), texts: [("main.vow".to_string(), text.to_string())].into() });
}

fn check(play: &mut Play, text: &str) -> Value {
    open(play, text);
    value(&play.check())
}

fn text(v: &Value) -> &str {
    v.as_str().unwrap_or_else(|| panic!("no text: {v:?}"))
}

fn list(v: &Value) -> &[Value] {
    match v {
        Value::Arr(all) => all,
        _ => panic!("no list: {v:?}"),
    }
}

fn codes(v: &Value) -> Vec<&str> {
    list(v.get("diagnostics")).iter().map(|d| text(d.get("code"))).collect()
}

const GOOD: &str = "fn half(n: i64, ghost low: Eq(Bool, 0 <= n, true)) -> i64 { n + 2 }\nproc main() -> i64 { half(4) }\n";

#[test]
fn the_hash_is_of_what_the_declarations_say() {
    let mut play = Play::new();
    let first = check(&mut play, GOOD);
    assert_eq!(first.get("ok").as_bool(), Some(true), "{first:?}");
    assert_eq!(first.get("own").as_int(), Some(2));
    let hash = text(first.get("hash")).to_string();
    assert_eq!(hash.len(), 64);

    let same = [GOOD.replace(' ', "  "), GOOD.replace("{ ", "{\n    // why\n    "), format!("// first\n\n{GOOD}\n// last\n")];
    for other in same {
        assert_eq!(text(check(&mut play, &other).get("hash")), hash, "{other}");
    }
    // Every other text of a declaration has another hash, and so has another order.
    let lines: Vec<&str> = GOOD.lines().collect();
    let others = [
        GOOD.replace("n + 2", "n + 3"),
        GOOD.replace("half", "part"),
        GOOD.replace("low", "at_least"),
        lines[0].to_string(),
        format!("fn a() -> i64 {{ 1 }}\n{GOOD}"),
    ];
    let mut seen = vec![hash.clone()];
    for other in others {
        let answer = check(&mut play, &other);
        let hash = text(answer.get("hash")).to_string();
        assert!(!seen.contains(&hash), "{other}");
        seen.push(hash);
    }
    // One that does not check has one, too: the text is a program, only not a right one.
    let wrong = check(&mut play, &GOOD.replace("half(4)", "half(0 - 4)"));
    assert_eq!(wrong.get("ok").as_bool(), Some(false));
    assert!(!seen.contains(&text(wrong.get("hash")).to_string()));
    assert_eq!(text(check(&mut play, GOOD).get("hash")), hash);
}

/// With an error of the front end nothing is known about the declarations.
#[test]
fn a_program_that_cannot_be_read_has_no_hash() {
    let mut play = Play::new();
    for wrong in ["fn f( -> i64 { 1 }\n", "fn f() -> i64 { g() }\n", "import \"nowhere.vow\";\nfn f() -> i64 { 1 }\n"] {
        let said = check(&mut play, wrong);
        assert!(!codes(&said).is_empty(), "{wrong}");
        assert!(matches!(said.get("hash"), Value::Null), "{said:?}");
        assert_eq!((said.get("declarations").as_int(), said.get("own").as_int()), (Some(0), Some(0)));
        assert!(list(said.get("laws")).is_empty());
    }
}

/// The rules about a whole program hold here as they do for `vow check`.
#[test]
fn a_program_with_two_turns_is_refused() {
    let mut play = Play::new();
    let texts = [
        include_str!("../../cli/tests/rejected/E2708_turn_in_turn.vow"),
        include_str!("../../cli/tests/rejected/E2709_turn_by_hand.vow"),
        include_str!("../../cli/tests/rejected/E2710_turn_leaves.vow"),
    ];
    for (program, code) in texts.into_iter().zip(["E2708", "E2709", "E2710"]) {
        let said = check(&mut play, program);
        assert_eq!((said.get("ok").as_bool(), codes(&said)), (Some(false), vec![code]), "{said:?}");
        let (said, module) = play.build(false, &Options { vectors: true, pages: None });
        assert!(module.is_none() && codes(&value(&said)) == [code], "{program}");
    }
}

#[test]
fn a_goal_that_is_not_proved_comes_as_data() {
    let mut play = Play::new();
    let program = "fn half(n: i64, ghost low: Eq(Bool, 0 <= n, true)) -> i64 { n }\n// \u{1f600}\nfn f(x: i64) -> i64 { half(x + 1) }\n";
    let said = check(&mut play, program);
    assert_eq!(codes(&said), ["E2035"], "{said:?}");
    let d = &list(said.get("diagnostics"))[0];
    assert_eq!(text(d.get("goal")), "0 <= x + 1");
    let example = &list(d.get("counterexample"))[0];
    assert_eq!(text(example.get("name")), "x");
    let x: i64 = text(example.get("value")).parse().expect("a number");
    assert!(x + 1 < 0, "{x} is not a counterexample");
    // Units of UTF-16: the face is two, and four bytes.
    let units: Vec<u16> = program.encode_utf16().collect();
    let at = |name: &str| d.get(name).as_int().and_then(|n| usize::try_from(n).ok()).expect("an offset");
    // The argument is missing in front of the parenthesis.
    assert_eq!((at("from"), units[at("to")]), (at("to"), u16::from(b')')), "{d:?}");
}

/// Place, goal and purpose of what was proved.
fn proved(play: &mut Play, program: &str) -> Vec<(String, String, String)> {
    open(play, program);
    let units: Vec<u16> = program.encode_utf16().collect();
    let said = value(&play.proved());
    let entry = |p: &Value| {
        let at = |name: &str| p.get(name).as_int().and_then(|n| usize::try_from(n).ok()).expect("an offset");
        let place = String::from_utf16(&units[at("from")..at("to")]).expect("text");
        assert_eq!(text(p.get("file")), "main.vow");
        (place, text(p.get("goal")).to_string(), p.get("by").as_str().unwrap_or_default().to_string())
    };
    list(&said).iter().map(entry).collect()
}

#[test]
fn what_was_proved_follows_the_text() {
    let own = |all: &[(&str, &str, &str)]| all.iter().map(|(a, b, c)| (a.to_string(), b.to_string(), c.to_string())).collect::<Vec<_>>();
    let mut play = Play::new();
    let half = "fn half(n: i64, ghost low: Eq(Bool, 0 <= n, true)) -> i64 { n }\n";
    let rest = "// \u{1f600}\nfn f(x: i64) -> i64 { if 0 <= x { half(x) } else { 0 } }\n\
        proc main() -> i64 { let s = Str.from_i64(f(3)); let n = Str.len(s); Str.drop(s); n }\n";
    let first = own(&[("half(x)", "0 <= x", "`low` of `half`"), ("s", "s is freed once", "`s` of `Str.drop`")]);
    assert_eq!(proved(&mut play, &format!("{half}{rest}")), first);
    // Text in front of it, inside of it, and a wrong declaration beside it.
    assert_eq!(proved(&mut play, &format!("// more\n{half}{rest}")), first);
    let spread = rest.replace("half(x)", "half( x )");
    assert_eq!(proved(&mut play, &format!("{half}{spread}"))[0].0, "half( x )");
    assert_eq!(proved(&mut play, &format!("{half}fn wrong() -> i64 {{ true }}\n{rest}")), first);
    // The same call of another function, and one that cannot be made.
    let other = half.replace("0 <= n", "-1 < n");
    assert_eq!(proved(&mut play, &format!("{other}{rest}"))[0].1, "-1 < x");
    let not = half.replace("0 <= n", "5 <= n");
    assert_eq!(proved(&mut play, &format!("{not}{rest}")), first[1..], "`f` is wrong, and `main` has its type");
    // In the short forms: at the number of an element, and at a call that leaves out more than the facts.
    let short = "fn low(n: i64) -> i64 where 0 <= n, n < 9 { n }\nfn f(n: i64, ref a: Array(i64, n), i: i64) -> i64 where 0 <= i && i < n && i < 5 { a[i] + low(i) }\n\
        proc g(k: i64) -> i64 where 0 <= k { loop (i: i64 = k) -> i64 where 0 <= i { if i < 3 { continue(i + 1) } else { break(i) } } }\n";
    let whole = "loop (i: i64 = k) -> i64 where 0 <= i { if i < 3 { continue(i + 1) } else { break(i) } }";
    let facts = own(&[
        ("i", "0 <= i", "`lo` of `Array.get`"),
        ("i", "i < n", "`hi` of `Array.get`"),
        ("low(i)", "0 <= i", "`0 <= n` of `low`"),
        ("low(i)", "i < 9", "`n < 9` of `low`"),
        (whole, "0 <= k", "`0 <= i` when the loop starts"),
        ("continue(i + 1)", "0 <= i + 1", "`0 <= i` of `continue`"),
    ]);
    assert_eq!(proved(&mut play, short), facts);
    let said = check(&mut play, &format!("{short}fn wrong() -> i64 {{ low(9) }}\n"));
    let message = text(list(said.get("diagnostics"))[0].get("message"));
    assert!(message.contains("could not prove `n < 9`, argument 3 of `low`, which was left out"), "{message}");
    // How a table is made of its elements, and what is derived, is not in the text.
    assert_eq!(proved(&mut play, "import \"std/vec.vow\";\nconst T: vec.Table(i64, _) = [1, 2, 3];\n"), []);
    assert_eq!(proved(&mut play, "type Color { red, green } derive(eq, show)\n"), []);
}

/// Everything that is told about the examples is a place in them, and says something.
#[test]
fn what_was_proved_in_the_examples() {
    let mut play = Play::new();
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut facts = 0;
    for name in ["bounded", "queue", "records", "sha256", "tokens"] {
        let program = std::fs::read_to_string(dir.join(format!("{name}.vow"))).expect("an example");
        for (place, goal, by) in proved(&mut play, &program) {
            assert!(
                (!goal.starts_with("Eq(Bool") || goal.ends_with(", false)")) && goal != "true" && !place.is_empty(),
                "{name}: {place}: {goal} {by}"
            );
            if goal.ends_with(" once") {
                assert!(goal.starts_with(&place), "{name}: {place}: {goal}");
            } else {
                facts += 1;
                // `auto`, a call that leaves it out, or the number in `a[i]`.
                let there = place == "auto" || place.ends_with([')', '}']) || program.contains(&format!("[{place}]"));
                assert!(there, "{name}: {place}: {goal} {by}");
            }
        }
    }
    assert!(facts > 20, "{facts}");
}

/// What stopped the module is said about the declaration, and the others are checked.
#[test]
fn a_declaration_that_ended_the_module_is_left_out() {
    let mut play = Play::new();
    open(&mut play, GOOD);
    while play.next().is_none_or(|(_, name)| name != "`half`") {
        assert!(play.step());
    }
    let (key, name) = play.next().expect("a declaration");
    let mut after = Play::new();
    after.refuse(key, &name, Reason::TooDeep);
    let said = check(&mut after, GOOD);
    assert_eq!(codes(&said), ["E2026"], "{said:?}");
    assert!(text(list(said.get("diagnostics"))[0].get("message")).starts_with("`half` is nested too deeply"));
}

#[test]
fn a_program_becomes_a_module_with_the_memory_that_it_may_have() {
    let mut play = Play::new();
    open(&mut play, "proc main() -> i64 { let s = Str.from_i64(4); let n = Str.len(s); Str.drop(s); n }\n");
    let mut built = |pages| {
        let (said, module) = play.build(false, &Options { vectors: true, pages });
        assert_eq!(said.get_ok(), Some(true), "{}", said.encode());
        module.expect("a module")
    };
    let (free, bound) = (built(None), built(Some(300)));
    assert_eq!(&free[..4], b"\0asm");
    assert!(bound != free, "it has a limit");
    open(&mut play, "fn f() -> i64 { true }\n");
    let (said, none) = play.build(false, &Options { vectors: true, pages: None });
    assert_eq!((said.get_ok(), none), (Some(false), None));
}

trait Ok_ {
    fn get_ok(&self) -> Option<bool>;
}

impl Ok_ for Json {
    fn get_ok(&self) -> Option<bool> {
        value(self).get("ok").as_bool()
    }
}

#[test]
fn proofs_of_another_build_are_refused() {
    let mut play = Play::new();
    assert!(play.use_proofs(b"VOWPACK1".to_vec()).is_err());
    // And the library is checked here.
    assert_eq!(check(&mut play, GOOD).get("ok").as_bool(), Some(true));
}

#[test]
fn the_other_answers() {
    let mut play = Play::new();
    let formatted = value(&play.format("fn  f( ) -> i64 {1}"));
    assert_eq!(text(formatted.get("text")), "fn f() -> i64 { 1 }\n");
    let refused = value(&play.format("fn f( -> i64 { 1 }"));
    assert_eq!((refused.get("ok").as_bool(), codes(&refused).len()), (Some(false), 1));

    open(&mut play, GOOD);
    let at = GOOD.find("half(4)").expect("the call");
    let hover = value(&play.hover(at + 1));
    assert!(text(hover.get("code")).contains("fn half("), "{hover:?}");
    assert_eq!(hover.get("from").as_int(), i64::try_from(at).ok());
    let items = value(&play.complete(at + 2));
    assert!(list(items.get("items")).iter().any(|i| text(i.get("label")) == "half"));

    let words = value(&play.paint("fn f(x: i64) -> i64 { x } // a"));
    let kinds: Vec<&str> = list(&words).iter().map(|w| text(w.get("kind"))).collect();
    assert!(kinds.contains(&"keyword") && kinds.contains(&"comment"), "{kinds:?}");
    // The program that is open is still the same one.
    assert_eq!(value(&play.check()).get("own").as_int(), Some(2));
}
