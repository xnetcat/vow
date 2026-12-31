//! What the diagnostics say to change: constructs of other languages, names that do not
//! exist, and calls with an argument too few, too many or in the wrong place.

mod common;
use common::*;

/// What `vow check` prints for `src`, which it must refuse.
fn refused(src: &str) -> String {
    let dir = TempDir::new("hints");
    let file = dir.path("main.vow");
    std::fs::write(&file, src).expect("write");
    let out = vow(&["check", s(&file), "--no-cache"]);
    assert_eq!(out.status, Some(1), "accepted: {src}\n{}", out.stdout);
    out.stderr
}

#[test]
fn constructs_of_other_languages() {
    for (src, says) in [
        ("fn f(a: ref Str) -> i64 { 1 }", "`ref a: T`"),
        ("fn f(a: ghost i64) -> i64 { 1 }", "`ghost h: T`"),
        ("ghost fn f(a: i64) -> i64 { 1 }", "a lemma a `fn`"),
        ("def f(a: i64) -> i64 { 1 }", "`fn name(a: T) -> R { .. }`"),
        ("struct P { x: i64, y: i64 }", "a type lists its constructors"),
        ("enum P { a, b }", "a type lists its constructors"),
        ("type P { x: i64, y: i64 }", "a type lists its constructors"),
        ("use std.vec;", "`import \"std/vec.vow\";`"),
        ("fn f<T>(a: T) -> T { a }", "`fn f(ghost T: Type, x: T) -> T`"),
        ("fn f(a: i64) { a }", "`fn f(..) -> T { .. }`"),
        ("proc f(a: i64) -> () { io.print_i64(a) }", "`Unit.unit`"),
        ("fn f(a: i64) -> (i64, i64) { a }", "there are no tuples"),
        ("fn f(a: i64) -> i64 requires 0 < a { a }", "`-> i64 where 0 < n`"),
        ("fn f(a: i64) where 0 < a -> i64 { a }", "after the result type"),
        ("fn f(a: i64) -> i64 { let mut x = a; x }", "a variable never changes"),
        ("fn f(a: i64) -> i64 { let x = 0; x = 3; x }", "a variable never changes"),
        ("fn f(a: i64) -> i64 { let x = 0; x += 3; x }", "a variable never changes"),
        ("fn f(a: i64) -> i64 { while a < 3 { 1 } a }", "the loops are `for i in"),
        ("fn f(a: i64) -> i64 { while (a < 3) { 1 } a }", "the loops are `for i in"),
        ("fn f(a: i64) -> i64 { for i in a { 1 } a }", "loop not allowed in the body of a `fn`"),
        ("fn f(a: i64) -> i64 { for i in 0..a { 1 } a }", "loop not allowed in the body of a `fn`"),
        ("fn f(a: i64) -> i64 { let r = 0..3; a }", "a range stands after `in`"),
        ("fn f(ref s: Str) -> i64 { s.len() }", "there are no methods; the value is an argument, as in `Str.len(s)`"),
        ("import \"std/vec.vow\"; fn f(v: vec.Vec(i64)) -> vec.Vec(i64) { v.push(3) }", "the value is an argument: `vec.push(x, ..)`"),
        ("fn f(ref s: Str) -> i64 { s.byte(3) }", "the value is an argument: `Str.byte(x, ..)`"),
        ("fn f(a: i64) -> i64 { return a; }", "there is no `return`"),
        ("fn f(a: i64) -> i64 { if a < 0 { return 0; } a }", "there is no `return`"),
        ("fn f(a: i64) -> i64 { if a < 0 { 1 } elif a < 3 { 2 } else { 3 } }", "`else if`"),
        ("fn f(a: Bool) -> i64 { match a { true -> 1, false -> 2 } }", "`pattern => value`"),
        ("fn f(a: i64) -> i64 { match a { x if x < 3 => 1, _ => 2 } }", "a pattern has no condition"),
        ("type R { ok, bad(c: i64) } fn f(r: R) -> i64 { let ok = r else { bad(c) => c }; 0 }", "`let ok() = e else { .. };`"),
        ("type R { ok, bad(c: i64) } fn f(r: R) -> i64 { match r { ok() => 0, bad(c) => c } }", "`nil => ..`"),
        ("fn f(a: i64) -> i64 { let g = (x: i64) => x + 1; g(a) }", "`fn(x: A) => e`"),
        ("fn f(a: Bool) -> Bool { a and a }", "`&&` is \"and\""),
        ("fn f(a: Bool) -> Bool { not a }", "`!a` is \"not\""),
        ("fn f(a: i64) -> i64 { i64::add(a, 1) }", "a dot joins the parts of a name"),
        ("type P { mk(x: i64) } fn f(a: i64) -> P { P { x: a } }", "a constructor makes a value"),
        ("type P { mk(x: i64) } fn f(a: i64) -> P { P(a) }", "a constructor makes a value of it: `P.mk(x: i64)`"),
        ("fn f(a: i64) -> i64 { a << 2 }", "`i64.shl(a, n)`"),
        ("fn f(a: i64) -> i64 { a >> 2 }", "`i64.shr_s(a, n)`"),
        ("fn f(a: i64) -> i64 { a / 2 }", "`i64.div(a, b)`"),
        ("fn f(a: i64) -> i64 { a % 2 }", "`i64.rem(a, b)`"),
        ("fn f() -> Str { 'abc' }", "a string stands in double quotes"),
        ("import \"std/list.vow\"; fn f(ref a: list.List(i64)) -> i64 { a[0] }", "the types that have them: `Array`, `vec.Vec`"),
        ("fn f(a: f64) -> f64 { a * 2.0 }", "`+.` and `<.`"),
        ("fn f(a: Bool) -> Bool { a == 0 }", "a truth value is its own test, `a` or `!a`"),
        ("type C { red, green } fn f(a: C) -> Bool { a == 0 }", "`match` looks at one"),
        ("type C { red, green } fn f(a: C) -> Bool { a == C.red }", "`derive (eq)`"),
        ("fn f(ref s: Str) -> i64 { Str.len(ref s) }", "a call says nothing about lending"),
        ("import \"std/option.vow\"; fn f() -> option.Option(i64) { option.Option.none }", "write `option.Option.none()`"),
        ("type P { at(x: i64) } fn f() -> P { at(1) }", "a constructor has its type in front: `P.at`\n"),
        ("fn g() -> i64 { 1 } fn f() -> i64 { main.g() }", "`g` is there without a name in front"),
        (
            "import \"std/vec.vow\"; proc d(s: Str) { Str.drop(s) } proc f(v: vec.Vec(Str)) { vec.free_all(v, d) }",
            "`d` is a proc, and a `fn` is wanted here",
        ),
        (
            "fn f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i < n { continue(i + 1) } else { break(i) } } }",
            "write `proc` instead of `fn`",
        ),
        ("proc p() -> i64 { 1 } fn f() -> i64 { p() }", "write `proc` instead of `fn`"),
        ("import \"../lib/std/vec.vow\"; fn f() -> i64 { 1 }", "`import \"std/vec.vow\";` in every directory"),
        ("import \"std/map.vow\"; proc f(m: map.Map(i64)) { print_line(map.len(m)) }", "free it with `map.free(m, fn(x) => Unit.unit)`"),
        ("import \"std/map.vow\"; proc f(m: map.Map(Str)) { print_line(map.len(m)) }", "free it with `map.free(m, Str.drop)`"),
        ("import \"std/vec.vow\"; proc f(v: vec.Vec(i64)) { print_line(vec.len(v)) }", "free it with `vec.drop(v)`"),
        ("import \"std/vec.vow\"; proc f(v: vec.Vec(Str)) { print_line(vec.len(v)) }", "free it with `vec.free_all(v, Str.drop)`"),
        ("import \"std/text.vow\"; proc f(l: text.List) { print_line(text.length(l)) }", "free it with `text.drop_list(l)`"),
        ("import \"std/json.vow\"; proc f(v: json.Value) { print_line(json.as_int(v, 0)) }", "free it with `json.free(v)`"),
        ("type P : Own { p(s: Str) } derive (free) proc f(q: P) { print_line(1) }", "free it with `P.free(q)`"),
        ("type P : Own { p(s: Str) } proc f(q: P) { print_line(1) }", "take it apart with a `match`"),
        ("type P : Own { p(s: Str) } proc P.free(q: P) { print_line(1) }", "take it apart with a `match`"),
        (
            "import \"std/map.vow\"; proc f() { let m: map.Map(i64) = map.new(); let n = map.set(m, \"a\", 1); print_line(1) }",
            "free it with `map.free(n, fn(x) => ..)`",
        ),
        (
            "import \"std/map.vow\"; proc f() { let m: map.Map(i64) = map.new(); print_line(1) }",
            "free it with `map.free(m, fn(x) => Unit.unit)`",
        ),
        ("proc f() { let s = Str.clone(\"a\"); print_line(1) }", "free it with `Str.drop`"),
        (
            "import \"std/map.vow\"; proc f(ref m: map.Map(Str)) -> option.Owned(Str) {\
             map.look(m, \"k\", option.Owned.none(Str), fn(ref v) => option.Owned.some(Str.clone(v))) }",
            "these have one owner; `map.find` is there for `map.look`",
        ),
        ("import \"std/vec.vow\"; proc f(v: vec.Vec(Str)) { vec.drop(v) }", "these have one owner; `vec.free_all` is there for `vec.drop`"),
        (
            "import \"std/chan.vow\"; proc f(ref s: chan.Sender(Str)) { chan.put(s, \"a\"); }",
            "these have one owner; `chan.send` is there for `chan.put`",
        ),
        (
            "import \"std/chan.vow\"; proc f(r: chan.Receiver(Str)) { chan.drop(r) }",
            "these have one owner; `chan.finish` is there for `chan.drop`",
        ),
        // The whole condition at once, not one part of it after the other.
        (
            "proc far(i: i64) -> i64 { 1 } proc f(ref s: Str) -> i64 { loop (i: i64 = 0) -> i64 where 0 <= i {\
             if i < Str.len(s) { let k = far(i); continue(i +% k) } else { break(i) } } }",
            "it would follow from `0 <= k && k <= Str.len(s) - i`",
        ),
        // The program ends if `i + k` does not fit, so the rest is not asked for.
        (
            "proc far(i: i64) -> i64 { 1 } proc f(ref s: Str) -> i64 { loop (i: i64 = 0) -> i64 where 0 <= i {\
             if i < Str.len(s) { let k = far(i); continue(i + k) } else { break(i) } } }",
            "it would follow from `0 <= k`\n",
        ),
    ] {
        let e = refused(src);
        assert!(e.contains(says), "{src}\nexpected {says}, got\n{e}");
    }
    // What the hints recommend is accepted.
    let src = "import \"std/map.vow\";\nimport \"std/vec.vow\";\nproc f(m: map.Map(i64), n: map.Map(Str), v: vec.Vec(Str), w: vec.Vec(i64)) {\n  \
        print_line(map.len(m) + map.len(n));\n  map.free(m, fn(x) => Unit.unit);\n  map.free(n, Str.drop);\n  vec.free_all(v, Str.drop);\n  vec.drop(w)\n}\n\
        proc far(i: i64) -> i64 { 1 }\nproc f2(ref s: Str) -> i64 {\n  loop (i: i64 = 0) -> i64 where 0 <= i {\n    \
        if i < Str.len(s) { let k = far(i); if 0 <= k { continue(i + k) } else { break(i) } } else { break(i) }\n  }\n}\n";
    let dir = TempDir::new("hints-free");
    std::fs::write(dir.path("main.vow"), src).expect("write");
    let out = vow(&["check", s(&dir.path("main.vow"))]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let dir = TempDir::new("hints");
    let file = dir.path("main.vow");
    let src = "import \"std/vec.vow\";\nimport \"std/map.vow\";\nimport \"std/intmap.vow\";\nimport \"std/option.vow\";\n\
        type Pair { pair(a: i64, b: i64) }\ntype Colour { red, green }\n\
        fn first(ghost T: Type, x: T) -> T { x }\n\
        fn part(n: i64) -> i64 where 0 < n { ghost let _: 1 <= n = auto; i64.div(100, n) + i64.rem(100, n) }\n\
        fn at(ref v: vec.Vec(i64), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < vec.len(i64, v), true)) -> i64 { vec.at(i64, v, i) }\n\
        fn bits(a: i64, n: i64) -> i64 { i64.shl(a, n) + i64.shr_s(a, n) + i64.shr_u(a, n) + i64.xor(a, -1) }\n\
        fn some(x: i64) -> option.Option(i64) { if x < 0 { option.Option.none(i64) } else { option.Option.some(i64, x) } }\n\
        proc count(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { if i < n { continue(i + 1) } else { break(i) } } }\n\
        proc main() -> i64 { let f = fn(x: i64) => x + 1; if f(1) == 2 { io.print_str(\"two\\n\"); } count(first(i64, 5)) }\n";
    std::fs::write(&file, src).expect("write");
    let out = vow(&["run", s(&file)]);
    assert_eq!((out.status, out.stdout.ends_with("two\n")), (Some(5), true), "{}{}", out.stdout, out.stderr);
}

/// What a hint names for values with one owner is there, and so is what it is there for.
#[test]
fn the_functions_that_a_hint_names_exist() {
    let calls: String = vow_kernel::FOR_OWNED.iter().map(|(copied, owned)| format!("  {copied}();\n  {owned}();\n")).collect();
    let imports = ["chan", "deque", "intmap", "map", "vec"].map(|m| format!("import \"std/{m}.vow\";\n")).concat();
    let e = refused(&format!("{imports}proc main() {{\n{calls}  vec.nothing_like_it();\n}}\n"));
    let unknown: Vec<&str> = e.lines().filter(|l| l.contains("error[E1001]")).collect();
    assert!(unknown.len() == 1 && unknown[0].contains("vec.nothing_like_it"), "{unknown:#?}");
}

#[test]
fn names_that_do_not_exist() {
    let e = refused(
        "proc main() -> i64 {\n  let counter = 1;\n  io.print(1);\n  let v = vec.new(i64);\n  let o = option.Option.some(i64, 1);\n  \
         let l = Str.length(\"a\");\n  helper(cuonter);\n  Colour.red;\n  nothing_like_it;\n  let s: String = \"\";\n  0\n}\n\
         fn helper(n: i64) -> i64 { n }\ntype Colour { red, green }\n",
    );
    for (name, says) in [
        ("io.print", "hint: did you mean `std.print` or `io.print_i64` or `io.print_str`?"),
        ("vec.new", "`vec.new` is in the standard library; add `import \"std/vec.vow\";` to use it"),
        ("option.Option.some", "add `import \"std/option.vow\";` to use it"),
        ("Str.length", "hint: did you mean `Str.len`?"),
        ("helper", "`helper` is declared further down in this file"),
        ("cuonter", "hint: did you mean `counter`?"),
        ("Colour.red", "`Colour.red` is declared further down in this file"),
        ("String", "hint: the type of strings is `Str`"),
    ] {
        let at = e.find(&format!("found `{name}`")).unwrap_or_else(|| panic!("no error for {name}: {e}"));
        let note = e[at..].lines().find(|l| l.trim_start().starts_with("= ")).unwrap_or_default();
        assert!(note.contains(says), "{name}: expected {says}, got {note}");
    }
    let last = &e[e.find("found `nothing_like_it`").expect("reported")..];
    let own = &last[..last.find("error[").unwrap_or(last.len())];
    assert!(!own.contains("  = "), "a hint for a name unlike all others: {own}");
}

#[test]
fn arguments_of_a_call() {
    const HALF: &str = "fn half(n: i64, d: i64, ghost ok: Eq(Bool, 0 < d, true)) -> i64 { i64.div(n, d) }\n";
    for (src, says) in [
        (
            "fn f(n: i64) -> i64 { half(n) }",
            "it has 1 argument and needs 3, next `d: i64`, of `half(n: i64, d: i64, ghost ok: 0 < d) -> i64`",
        ),
        ("proc f() -> Unit { io.print_i64(half) }", "it has no arguments and needs 3, next `n: i64`"),
        ("fn f() -> i64 { half(4, 2, auto, 3) }", "too many arguments for `half`: expected 3, found 4"),
        ("fn f() -> i64 { half(\"a\", 2) }", "argument 1 is for the parameter `n: i64` of `half("),
        ("fn f(ref a: Array(i64, 4)) -> i64 { Array.get(a, 4, a, 0) }", "argument 1 is for the parameter `ghost T: Type` of `Array.get("),
        (
            "type Box(T: Type) { box(value: T) } fn f() -> Box(i64) { Box.box(i64, 1, 2) }",
            "too many arguments for `Box.box`: expected 2, found 3",
        ),
    ] {
        let e = refused(&format!("{HALF}{src}"));
        assert!(e.contains(says), "{src}\nexpected {says}, got\n{e}");
    }
}

#[test]
fn the_way_in() {
    for arg in ["--help", "-h", "help"] {
        let out = vow(&[arg]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        assert!(out.stdout.starts_with("usage:\n  vow check FILE"), "{}", out.stdout);
    }
    assert_eq!(vow(&["halp"]).status, Some(2));
}

/// The help of each command: on both ways to ask for it, and with an example that is no wrong usage.
#[test]
fn every_command_has_help_and_an_example() {
    use vow_cli::commands::{help, NAMES};
    let names: Vec<&str> = help::ALL.iter().map(|c| c.name).collect();
    for name in NAMES.iter().chain(&["check", "build", "run"]) {
        assert!(names.contains(name), "`vow help` does not know `{name}`");
    }
    let dir = TempDir::new("help");
    let run = |at: &std::path::Path, args: &[&str]| {
        let mut c = std::process::Command::new(vow_bin());
        run_cmd(c.args(args).current_dir(at).stdin(std::process::Stdio::null()), std::time::Duration::from_secs(120))
    };
    let app = dir.path("app");
    for name in ["geom", "app"] {
        assert_eq!(run(dir.path(".").as_path(), &["new", name]).status, Some(0));
    }
    std::fs::write(app.join("prog.vow"), "proc main() -> i64 {\n  let n = 1;\n  n - 1\n}\n").expect("write");
    let overview = vow(&["help"]).stdout;
    for c in help::ALL {
        let out = vow(&["help", c.name]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        assert!(
            out.stdout.starts_with(&format!("usage:\n  vow {}", c.name)) && out.stdout.ends_with(&format!("\nexample: {}\n", c.example)),
            "{}",
            out.stdout
        );
        // No file is needed to ask, and a wrong one is no hindrance.
        for args in [vec![c.name, "--help"], vec![c.name, "-h"], vec![c.name, "gone.vow", "--help"]] {
            assert_eq!((vow(&args).status, vow(&args).stdout), (Some(0), out.stdout.clone()), "{args:?}");
        }
        assert!(overview.contains(&format!("\n  vow {}", c.name)), "{overview}");
        let args: Vec<String> =
            c.example.replace("7:3", "2:7").replace("vow new app", "vow new other").split(' ').skip(1).map(String::from).collect();
        let done = run(&app, &args.iter().map(String::as_str).collect::<Vec<_>>());
        // The language server ends with 1 when its input ends without the word for it.
        // `vow update` leaves what cargo built alone, before it asks the network for anything.
        let status = match c.name {
            "lsp" => 1,
            "update" => 2,
            "profile" if !cfg!(all(target_os = "linux", target_arch = "x86_64")) => 2,
            _ => 0,
        };
        assert_eq!(done.status, Some(status), "{}: {}{}", c.example, done.stdout, done.stderr);
    }
}

/// What is wrong in one command is answered with the usage of this one, not of all.
#[test]
fn a_wrong_option_shows_the_usage_of_its_command() {
    for (args, name) in
        [(&["check", "a.vow", "--opt"][..], "check"), (&["run"], "run"), (&["test", "--jobs", "x"], "test"), (&["guide", "--all"], "guide")]
    {
        let out = vow(args);
        assert_eq!(out.status, Some(2));
        assert!(
            out.stderr.contains(&format!("\nusage:\n  vow {name}")) && out.stderr.ends_with(&format!("`vow help {name}` says more\n")),
            "{}",
            out.stderr
        );
        assert_eq!(out.stderr.matches("\n  vow ").count(), 1, "{}", out.stderr);
    }
    assert!(vow(&["halp"]).stderr.contains("\n  vow lsp\n"));
}

/// What agents that saw the language for the first time had to find out for themselves.
#[test]
fn how_to_go_on() {
    let args = "import \"std/env.vow\"; import \"std/vec.vow\"; import \"std/text.vow\";
proc n(ref words: vec.Vec(Str)) -> i64 { vec.len(words) }
proc main() { match env.args() { ok(words) => { print_line(n(words)); text.drop_list(words) }, error(_) => {} } }";
    assert!(refused(args).contains("hint: `text.to_vec` converts it"), "{}", refused(args));
    assert!(refused("fn h(n: i64) -> Str { n }").contains("hint: `Str.from_i64` converts it"));
    // A slice is made of a text without a copy.
    let part = refused("import \"std/http.vow\"; proc f(ref s: Str) -> i64 { http.digits(s) }");
    assert!(part.contains("expected: text.Part") && part.contains("hint: `text.whole` converts it"), "{part}");
    // A loop variable that is a part of nothing at first.
    let list = "type L : Own { nil, cons(x: Str, r: L) }
proc last(ref l: L) -> i64 { loop (ref best: Str = \"\", ref l: L = l) -> i64 { match l { nil => break(Str.len(best)), cons(x, r) => continue(x, r) } } }";
    let first = refused(list);
    assert!(first.contains("E2553") && first.contains("begin with a part of this one, too"), "{first}");
    // Functions that make something else of it do not count.
    assert!(!refused("fn h(s: Str) -> i64 { s }").contains("converts it"));
    assert!(refused("type P { p(x: i64) } fn f(ref p: P) -> i64 { p.x }").contains("leave out `ref`; where it is needed"));
    let wraps = refused("fn g(i: i64) -> i64 where 0 <= i { i } fn f(i: i64) -> i64 where 0 <= i { g(i + 2) }");
    assert!(wraps.contains("`i + 2` does not fit") && wraps.contains("compare without adding: `i < n - 2`"), "{wraps}");
    // A program that runs says what it says, and nothing of the compiler, but for what is only assumed.
    let dir = TempDir::new("hints-run");
    let file = dir.path("main.vow");
    for (src, says) in [
        ("proc main() { print_line(1) }", ""),
        ("axiom no: Eq(Bool, true, false);\nproc main() { ghost let _ = no; print_line(1) }", "axioms used: no"),
    ] {
        std::fs::write(&file, src).expect("write");
        let out = vow(&["run", s(&file)]);
        assert_eq!(out.stdout, "1\n");
        assert!(if says.is_empty() { out.stderr.is_empty() } else { out.stderr.contains(says) }, "{}", out.stderr);
    }
}

/// `--help` after `--` is an argument of the program.
#[test]
fn the_program_gets_its_own_help_option() {
    let dir = TempDir::new("help-run");
    let file = dir.path("prog.vow");
    std::fs::write(
        &file,
        "import \"std/env.vow\";\nproc main() -> i64 {\n  let ok(args) = env.args() else { error(code) => 1 };\n  let v = text.to_vec(args);\n  let n = vec.len(Str, v);\n  vec.each(Str, v, proc(i: i64, ref a: Str) => std.print_line(Str.clone(a)));\n  vec.free_all(Str, v, Str.drop);\n  n\n}\n",
    )
    .expect("write");
    let out = vow(&["run", s(&file), "--", "--help"]);
    assert_eq!((out.status, &*out.stdout), (Some(1), "--help\n"), "{}", out.stderr);
}

/// A group of `fn`s: what stands in for a value that is taken apart, a measure that is the same on both sides, and what is there
/// only after the group.
#[test]
fn groups_of_functions() {
    let two = |a: &str, b: &str| format!("rec {{\n  {a}\n  {b}\n}}\nproc main() -> i64 {{ 0 }}\n");
    let down = "fn down(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { up(n - 1) } }";
    let up = "fn up(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { down(n - 1) } }";
    for (src, code, says) in [
        (two("fn up(n: i64) -> i64 { down(n) }", down), "E2540", "those of a group may not: give each how deep it may go, `d: i64`"),
        (
            two("fn up(n: i64) -> i64 where n < 9 decreases n { if n <= 0 { 0 } else { down(n) } }", down),
            "E2037",
            "give `up` the measure `2 * n + 1` and `down` `2 * n`",
        ),
        // Its own lemma, in a group and alone, that of another member, and a type that mentions a member.
        (two("fn up(n: i64) -> i64 decreases n { ghost let h = up.unfold(n); 0 }", down), "E1001", "`up.unfold` is there after the group"),
        (
            "fn up(n: i64) -> i64 decreases n { ghost let h = up.unfold(n); 0 }\n".to_string(),
            "E1001",
            "`up.unfold` is there after the function whose body it is about",
        ),
        (two(up, "fn down(n: i64) -> i64 decreases n { ghost let h = up.unfold(n); 0 }"), "E2004", "`up.unfold` is there after the group"),
        (
            two("fn up(n: i64) -> i64 decreases n { 0 }", "fn law(n: i64) -> up(n) == 0 decreases n { auto }"),
            "E2004",
            "what is said about `up` goes after the group",
        ),
    ] {
        let said = refused(&src);
        assert!(said.contains(code) && said.contains(says), "{src}\n{said}");
    }
    // Where the measures differ, and one is only not known to be smaller, the advice would be wrong.
    let said = refused(&two("fn up(n: i64) -> i64 decreases n { down(n + 1) }", down));
    assert!(said.contains("E2037") && !said.contains("2 * n"), "{said}");
}

/// Whatever a message says is missing is not among the facts that it lists, and with it in the condition the program checks.
#[test]
fn a_hint_names_what_is_not_known() {
    let part = "type Part(n: i64) { part(from: i64, to: i64) where ok: 0 <= from && from <= to && to <= n }\n";
    let work = [
        // The law about the length proves the first goal of the measure, and the message is about the second.
        ("fn f(ref s: Str, i: i64, j: i64) -> i64 where 0 <= i && i <= jMORE decreases Str.len(s) - i { if i < j { f(s, i + 1, j) } else { 0 } }", "j <= Str.len(s)"),
        ("fn f(ref s: Str, i: i64, j: i64) -> i64 where 0 <= i && i <= jMORE decreases Str.len(s) - i { if i < j { s[i] + f(s, i + 1, j) } else { 0 } }", ""),
        ("fn f(ref s: Str, i: i64, j: i64) -> Part(Str.len(s)) where 0 <= i && i <= jMORE { Part.part(i, j) }", "j <= Str.len(s)"),
        ("fn f(ref s: Str, i: i64) -> i64 where 0 <= iMORE { s[i] }", ""),
        ("fn f(ref s: Str, i: i64, k: i64) -> i64 where 0 <= i && i < Str.len(s)MORE { if k < Str.len(s) - i { s[i + k] } else { 0 } }", "0 <= k"),
        ("fn f(ref s: Str, i: i64, k: i64) -> i64 where 0 <= i && i <= Str.len(s) && 0 <= kMORE { ghost let _: i + k <= Str.len(s) = auto; 0 }", ""),
        ("import \"std/vec.vow\"; proc f(ref v: vec.Vec(i64), n: i64) -> i64 where 0 <= nMORE { for k in 0..n - 1 with t: i64 = 0 { t + v[k] + v[k + 1] } }", ""),
        ("fn f(a: i64, b: i64) -> i64 where 0 <= aMORE decreases a + b { if 0 < a { f(a - 1, b) } else { 0 } }", ""),
        ("fn f(a: i64, b: i64) -> i64 where 0 <= a && a <= 1000 && 0 <= bMORE decreases a + b { if 0 < a { f(a - 1, b) } else { 0 } }", ""),
    ];
    let mut said = 0;
    for (src, wanted) in work {
        let text = |more: &str| {
            let (imports, rest) = src.split_once("; ").filter(|(a, _)| a.starts_with("import")).unwrap_or(("", src));
            let imports = if imports.is_empty() { String::new() } else { format!("{imports};\n") };
            format!("{imports}{part}{}\n", rest.replace("MORE", more))
        };
        let e = refused(&text(""));
        // Of the first error: with its fact there may be another one.
        let first = e.split("\n\n").next().unwrap_or_default().split("error[").nth(1).unwrap_or_default();
        let facts: Vec<&str> = first.lines().filter_map(|l| l.trim().strip_prefix("= fact: ")).collect();
        let hint = first.lines().find_map(|l| l.trim().strip_prefix("= it would follow from `")?.strip_suffix('`'));
        assert!(wanted.is_empty() || hint == Some(wanted), "{src}\n{e}");
        let Some(hint) = hint else { continue };
        said += 1;
        let known = facts.iter().flat_map(|f| f.rsplit(": ").next().unwrap_or(f).split(" && ")).any(|f| hint.split(" && ").any(|h| h == f));
        assert!(!known, "`{hint}` is a fact already:\n{e}");
        let dir = TempDir::new("hints-enough");
        std::fs::write(dir.path("main.vow"), text(&format!(" && {hint}"))).expect("write");
        let out = vow(&["check", s(&dir.path("main.vow")), "--no-cache"]);
        // Right, or what is wrong now stands behind it. The condition with the hint is longer.
        let place = |e: &str| {
            let mut at = e.lines().next().unwrap_or_default().split("main.vow:").nth(1).unwrap_or_default().split(':');
            let mut number = || at.next().and_then(|n| n.parse::<usize>().ok()).unwrap_or_else(|| panic!("no place:\n{e}"));
            (number(), number())
        };
        let (line, column) = place(&e);
        let enough = out.status == Some(0) || (line, column + hint.len() + 4) < place(&out.stderr);
        assert!(enough, "`{hint}` is not enough:\n{e}\n{}", out.stderr);
    }
    assert!(4 <= said, "{said}");
}
