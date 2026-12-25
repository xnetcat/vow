//! A `derive` that a program declares (docs/DERIVE.md): what it may do, what is said when it does something else, and `cli`
//! of `std/cli.vow` on every target.

mod common;
use common::*;
use std::process::Command;
use std::time::Duration;

/// Puts `files` into a directory of its own and runs `vow` with `args` there.
fn vow_in(dir: &TempDir, files: &[(&str, &str)], args: &[&str]) -> Out {
    for (name, text) in files {
        std::fs::write(dir.path(name), text).expect("a file");
    }
    run_cmd(Command::new(vow_bin()).args(args).current_dir(s(&dir.path("."))), Duration::from_secs(120))
}

/// The same for `vow check use.vow`, with all that it prints.
fn checked(dir: &TempDir, files: &[(&str, &str)]) -> Out {
    let out = vow_in(dir, files, &["check", "use.vow"]);
    Out { stdout: out.stdout + &out.stderr, ..out }
}

/// The function `NAME.derive`, whose body is `body`, and what stands before it.
fn a_derive(name: &str, before: &str, kind: &str, body: &str) -> String {
    format!("import \"std/derive.vow\";\n{before}\n{kind} {name}.derive(ref d: derive.Data) -> derive.Made {{ {body} }}\n")
}

/// What `vow check` says of a type `T` with `derive (w)`, where `w` is `text`.
fn told(name: &str, text: &str) -> Out {
    let dir = TempDir::new(name);
    let user = "import \"w.vow\";\n\ntype T { a(x: i64), b } derive (w)\n\nproc main() {}\n";
    checked(&dir, &[("w.vow", text), ("use.vow", user)])
}

/// What a `derive` is not to do, with the code and a part of the message.
#[test]
fn a_derive_that_does_something_else_is_refused() {
    let made = |code: &str| format!("derive.Made.made(\"\", \"{code}\")");
    let cases: &[(&str, &str, &str, String, &[&str])] = &[
        ("loops", "", "proc", "loop (i: i64 = 0) -> derive.Made { continue(i + 1) }".into(), &["E1086", "did not end within"]),
        (
            "grows",
            "fn w.f(n: i64) -> i64 decreases n { if n <= 0 { 1 } else { w.f(n - 1) + w.f(n - 1) } }",
            "fn",
            "derive.Made.made(\"\", std.push_i64(\"// \", w.f(60)))".into(),
            &["E1086", "did not end within"],
        ),
        (
            "deep",
            "proc w.f(n: i64) -> i64 { 1 + w.f(n + 1) }",
            "proc",
            "derive.Made.made(\"\", $\"// {w.f(0)}\")".into(),
            &["E1086", "calls nest too deep"],
        ),
        (
            "memory",
            "",
            "proc",
            "derive.Made.made(\"\", loop (s: Str = \"aaaaaaaa\") -> Str { let t = Str.clone(s); continue(std.append(s, t)) })".into(),
            &["E1086", "needs more than 64 MiB"],
        ),
        (
            "arrays",
            "",
            "proc",
            "loop (i: i64 = 0) -> derive.Made { let a = Array.new(4000000, 1); Array.drop(a); continue(i + 1) }".into(),
            &["E1086", "did not end within"],
        ),
        (
            "large",
            "",
            "proc",
            "derive.Made.made(\"\", for i in 0..200000 with s: Str = \"\" { Str.concat(s, \"// a line\\n\") })".into(),
            &["E1086", "expected at most 1048576"],
        ),
        (
            "waits",
            "import \"std/chan.vow\";",
            "proc",
            "let ends(a, b) = chan.new(i64, 1); let n = match chan.recv(b) { got(x) => x, closed => 0 }; chan.close(a); chan.drop(b); \
             derive.Made.made(\"\", $\"// {n}\")"
                .into(),
            &["E1086", "waits for another one"],
        ),
        ("bytes", "", "fn", made("// \\xff"), &["E1086", "not UTF-8"]),
        (
            "files",
            "import \"std/fs.vow\";",
            "proc",
            "match fs.read(\"/etc/hostname\") { ok(s) => derive.Made.made(\"\", s), error(code) => derive.Made.made(\"\", \"\") }".into(),
            &["E1087", "`read-files`", "w.derive -> fs.read"],
        ),
        ("clock", "import \"std/time.vow\";", "proc", "derive.Made.made(\"\", $\"// {time.now()}\")".into(), &["E1087", "`clock`"]),
        (
            "chance",
            "import \"std/random.vow\";",
            "proc",
            "match random.seed() { ok(n) => derive.Made.made(\"\", $\"// {n}\"), error(code) => derive.Made.made(\"\", \"\") }".into(),
            &["E1087", "`random`", "w.derive -> random.seed"],
        ),
        (
            "environment",
            "import \"std/env.vow\";",
            "proc",
            "let n = \"HOME\"; let v = env.var(n); Str.drop(n); \
             match v { value(s) => derive.Made.made(\"\", s), missing => derive.Made.made(\"\", \"\"), error(code) => derive.Made.made(\"\", \"\") }"
                .into(),
            &["E1087", "w.derive -> env.var"],
        ),
        (
            "through a variable",
            "import \"std/fs.vow\";\nproc w.go(f: proc(ref p: Str) -> io.Text) -> Str { \
             let p = \"/etc/hostname\"; let r = f(p); Str.drop(p); match r { ok(s) => s, error(code) => \"\" } }",
            "proc",
            "derive.Made.made(\"\", w.go(proc(ref p) => fs.read(p)))".into(),
            &["E1087", "`read-files`", "w.derive -> fs.read"],
        ),
        ("threads", "proc w.go() {}", "proc", format!("spawn w.go(); {}", made("")), &["E1087", "`threads`"]),
        // What it prints would be mistaken for its answer.
        ("prints", "", "proc", format!("std.print_line(\"+x\"); {}", made("")), &["E1087", "`output`"]),
        ("nonsense", "", "fn", made("this is )( no program"), &["E0100", "in line 1 of what `derive (w)` made for `T`: this is )("]),
        ("elsewhere", "", "fn", made("fn T.a1() -> i64 { 1 }\\nfn main2() -> i64 { 1 }"), &["E1090", "found `main2`", "in line 2"]),
        ("library", "", "fn", made("fn Str.mine() -> i64 { 1 }"), &["E1090", "found `Str.mine`"]),
        ("prefix", "", "fn", made("fn T2.x() -> i64 { 1 }"), &["E1090", "found `T2.x`"]),
        ("axiom", "", "fn", made("axiom T.no: Eq(i64, 0, 1);"), &["E1090", "cannot make an `axiom`"]),
        ("extern", "", "fn", made("extern proc T.e(a: i64) -> Unit = \\\"m\\\" \\\"n\\\";"), &["E1090", "`extern`"]),
        ("export", "", "fn", made("export fn T.e(a: i64) -> i64 { a }"), &["E1090", "`export`"]),
        ("import", "", "fn", made("import \\\"std/fs.vow\\\";"), &["E1090", "cannot import"]),
        ("nested", "", "fn", made("type T.U { u } derive (w)"), &["E1090", "only the built-in words"]),
        ("again", "", "fn", made("fn T.x() -> i64 { 1 }\\nfn T.x() -> i64 { 2 }"), &["`T.x`", "in line 2"]),
        ("constructor", "", "fn", made("fn T.a() -> i64 { 1 }"), &["`T.a`", "in line 1"]),
        (
            "type error",
            "",
            "fn",
            made("// one\\nfn T.n(x: T) -> i64 {\\n  true\\n}"),
            &["E2002", "in line 3 of what `derive (w)` made for `T`: true"],
        ),
        ("leak", "", "fn", made("fn T.n(s: Str) -> i64 { 1 }"), &["E2503", "in line 1"]),
        (
            "captured",
            "fn size(n: i64) -> i64 { n * 2 }",
            "fn",
            made("fn T.twice(x: T) -> i64 { match x { a(size) => size(size), b => 0 } }"),
            &["E1091", "`size` is a variable here"],
        ),
        ("refuses", "", "fn", "derive.Made.wrong(d.ctors[1].at, \"not this\")".into(), &["E2035"]),
        ("own file", "", "fn", "let x: i64 = true; derive.Made.made(\"\", \"\")".into(), &["E1086", "its file does not check", "E2002"]),
    ];
    // Two at a time: each of the first ones runs until it is stopped.
    let wrong = std::sync::Mutex::new(String::new());
    std::thread::scope(|scope| {
        for part in 0..2 {
            let wrong = &wrong;
            scope.spawn(move || {
                for (name, before, kind, body, wants) in cases.iter().skip(part).step_by(2) {
                    let out = told(&format!("made-{}", name.replace(' ', "-")), &a_derive("w", before, kind, body));
                    let all = wants.iter().all(|w| out.stdout.contains(w)) && !out.stdout.contains("a bug in vow");
                    if out.status != Some(1) || !all {
                        *wrong.lock().expect("no panic") += &format!("{name}: {:?}, no {wants:?} in\n{}\n", out.status, out.stdout);
                    }
                }
            });
        }
    });
    let wrong = wrong.into_inner().expect("no panic");
    assert!(wrong.is_empty(), "{wrong}");
}

/// The place of a refusal is that of the part that it names, and a function of another type is none.
#[test]
fn a_refusal_names_its_place() {
    let out = told(
        "made-at",
        &a_derive(
            "w",
            "",
            "fn",
            "if 1 < vec.len(d.ctors) { derive.Made.wrong(d.ctors[1].at, \"not this\") } else { derive.Made.made(\"\", \"\") }",
        ),
    );
    assert!(out.stdout.contains("use.vow:3:21: error[E1088]: cannot derive `w` for `T`: not this"), "{}", out.stdout);
    let other = "import \"std/derive.vow\";\nfn w.derive(ref d: derive.Data) -> i64 { 1 }\n";
    let out = told("made-other", other);
    assert!(out.stdout.contains("error[E1085]: `w.derive` is no `derive`"), "{}", out.stdout);
    let out = told("made-none", "import \"std/derive.vow\";\n");
    assert!(out.stdout.contains("error[E1040]") && out.stdout.contains("`w.derive`"), "{}", out.stdout);
}

/// A `derive` cannot be used in its own file, or in one that it needs.
#[test]
fn a_derive_comes_from_another_file() {
    let dir = TempDir::new("made-cycle");
    let own = a_derive("w", "", "fn", "derive.Made.made(\"\", \"\")") + "type T { a } derive (w)\n";
    let out = checked(&dir, &[("use.vow", &own)]);
    assert!(out.stdout.contains("error[E1085]") && out.stdout.contains("in a file of its own"), "{}", out.stdout);
    let w = "import \"use.vow\";\n".to_string() + &a_derive("w", "", "fn", "derive.Made.made(\"\", \"\")");
    let out = checked(&dir, &[("w.vow", &w), ("use.vow", "import \"w.vow\";\ntype T { a } derive (w)\n")]);
    assert!(out.stdout.contains("E4001"), "{}", out.stdout);
}

/// All that a `derive` gets of a type, as a function that returns it.
const TELLS: &str = r#"import "std/derive.vow";

proc tell.attrs(ref attrs: vec.Vec(derive.Attr)) -> Str {
  for a in attrs with out: Str = "" {
    let out = std.append(out, $" @{a.name}");
    for t in a.args with out: Str = out { std.append(out, $"({t.text}|{t.name})") }
  }
}

proc tell.derive(ref d: derive.Data) -> derive.Made {
  let head = $"{derive.applied(d)} [{derive.binders(d)}] {d.owned} {d.refines} ({d.doc}){tell.attrs(d.attrs)}\n";
  let all = for c in d.ctors with out: Str = head {
    let out = std.append(out, $"{c.name} ({c.doc}){tell.attrs(c.attrs)} where {c.fact_name}: {c.fact}\n");
    for f in c.fields with out: Str = out {
      std.append(out, $"  {f.name}: {f.ty.text} = {f.ty.name}/{vec.len(f.ty.args)} {f.ty.owned} {f.erased} ({f.doc}){tell.attrs(f.attrs)}\n")
    }
  };
  let all = for k in d.known with out: Str = all {
    let out = std.append(out, $"{k.name} {k.owned}:");
    let out = for n in k.functions with out: Str = out { std.append(out, $" {n}") };
    Str.push(out, '\n')
  };
  let x = derive.fresh(d, "x");
  let q = derive.quote(all);
  Str.drop(all);
  let code = $"fn {d.name}.told() -> Str {{ let {x} = {q}; {x} }}\n";
  Str.drop(q);
  Str.drop(x);
  derive.Made.made("type.of(any) ctor.of(any,name) field.of(any*) field.tag", code)
}
"#;

#[test]
fn what_a_derive_gets() {
    let user = r#"import "tell.vow";
type In : Own { i(s: Str) } derive (free, clone)

// About it,
// in two lines.
type T(A: Own, n: i64) : Own {
  // The first.
  one(
    x: vec.Vec(A) @tag, // An x.
    // Above.
    x_: Array(i64,   n) @of(1, "a{b}", In.i),
    ghost y: i64,
    z: option.Owned(In) @of(-5, n + 1)
  ) @of("c", two) where big: 0 <= y && y < n,
  two @tell.of(1, x), // The second.
} @of(true) derive (tell)

proc main() { std.print(T.told()); }
"#;
    let dir = TempDir::new("made-tell");
    let out = vow_in(&dir, &[("tell.vow", TELLS), ("use.vow", user)], &["run", "use.vow"]);
    let want = r#"T(A, n) [ghost A: Own, ghost n: i64, ] true false (About it,
in two lines.) @of(true|true)
one (The first.) @of("c"|c)(two|two) where big: 0 <= y && y < n
  x: vec.Vec(A) = vec.Vec/1 true false (An x.) @tag
  x_: Array(i64, n) = Array/2 true false (Above.) @of(1|1)("a{b}"|a{b})(In.i|In.i)
  y: i64 = i64/0 false true ()
  z: option.Owned(In) = option.Owned/1 true false () @of(-5|-5)(n + 1|)
two (The second.) @of(1|1)(x|x) where : 
In true: clone free
"#;
    assert_eq!((out.status, out.stdout.as_str()), (Some(0), want), "{}", out.stderr);
}

/// Options are read by some word, stand where it reads them, and have the arguments that it wants.
#[test]
fn options_are_read_or_refused() {
    let dir = TempDir::new("made-options");
    let check = |option: &str, words: &str| {
        let user = format!("import \"tell.vow\";\nimport \"std/json.vow\";\ntype T {{ t(x: i64 {option}, y: i64) }} derive ({words})\n");
        checked(&dir, &[("tell.vow", TELLS), ("use.vow", &user)]).stdout
    };
    for (option, words, want) in [
        ("@of @tag", "tell", ""),
        ("@tell.of(1) @rename(\"q\")", "json, tell", ""),
        ("@tags", "tell", "behind a field: no word of this `derive` has it there\n"),
        ("@tags", "tell", "did you mean `@tag`?"),
        ("@tag(1)", "tell", "error[E1088]: cannot derive `tell` for `T`: the option `@tag` takes no argument"),
        ("@json.of(1)", "json, tell", "error[E1089]: nothing reads the option `@json.of`"),
        ("@tag @tag", "tell", "error[E1089]: the option `@tag` is there twice"),
        ("@rename(5)", "json", "error[E1089]: the option `@rename` takes the name in JSON as a string"),
        ("@rename(\"y\")", "json", "error[E1089]: another one is called `y` in JSON, too"),
        ("@omit_empty(1)", "json", "error[E1089]: the option `@omit_empty` takes no argument"),
        ("@default", "json", "error[E1089]: the option `@default` takes one argument"),
        ("@default(true)", "json", "error[E2002]"),
    ] {
        let out = check(option, words);
        let good = if want.is_empty() { out.starts_with("ok:") } else { out.contains(want) };
        assert!(good, "{option}: no {want:?} in\n{out}");
    }
    let late = "import \"tell.vow\";\ntype T { t(x: i64) where 0 < x @tag } derive (tell)\n";
    let out = checked(&dir, &[("tell.vow", TELLS), ("use.vow", late)]).stdout;
    assert!(out.contains("stand before its `where`"), "{out}");
}

/// The same answer with the cache, without it and from another directory; it is not made twice, and `vow expand` prints what was
/// made.
#[test]
fn the_same_every_time() {
    let dir = TempDir::new("made-same");
    let user = "import \"tell.vow\";\ntype T { a(x: i64) } derive (tell)\nproc main() { std.print(T.told()); }\n";
    let files = [("tell.vow", TELLS), ("use.vow", user)];
    let shown = vow_in(&dir, &files, &["expand", "use.vow"]);
    assert_eq!(shown.status, Some(0), "{}", shown.stderr);
    assert!(shown.stdout.contains("// `tell` of `T`\nfn T.told() -> Str {"), "{}", shown.stdout);
    for args in [&["expand", "use.vow"][..], &["expand", "--no-cache", "use.vow"]] {
        let again = vow_in(&dir, &files, args);
        assert!(again.stdout == shown.stdout || again.status == Some(2), "{}{}", again.stdout, again.stderr);
    }
    let moved = format!("\n\n// more above\n{user}");
    let below = vow_in(&dir, &[("use.vow", &moved)], &["run", "use.vow"]);
    assert_eq!((below.status, below.stdout.contains("a () where")), (Some(0), true), "{}", below.stderr);
    // Another `tell` is another answer.
    let other = TELLS.replace("{d.owned}", "changed");
    let out = vow_in(&dir, &[("tell.vow", &other)], &["run", "use.vow"]);
    assert!(out.stdout.contains("T [] changed false"), "{}", out.stdout);
}

/// `vow fmt` keeps what is written, and lays it out in one way.
#[test]
fn options_have_one_layout() {
    let dir = TempDir::new("made-fmt");
    let user = "import \"tell.vow\";\n\ntype T {\n  one( x: i64@tag@of( 1,2 ), // An x.\n y: i64) @  of(1, a),\n  two @tell .of(1, x)\n}@of( true )derive(tell)\n\ntype R = i64 where self in 0..5@of(1) derive (tell)\n";
    let want = "import \"tell.vow\";\n\ntype T {\n  one(\n    x: i64 @tag @of(1, 2), // An x.\n    y: i64,\n  ) @of(1, a),\n  two @tell.of(1, x),\n} @of(true) derive (tell)\n\ntype R = i64 where self in 0..5 @of(1) derive (tell)\n";
    let out = vow_in(&dir, &[("tell.vow", TELLS), ("use.vow", user)], &["fmt", "use.vow"]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    assert_eq!(std::fs::read_to_string(dir.path("use.vow")).expect("the file"), want);
    let out = vow_in(&dir, &[], &["fmt", "--check", "use.vow"]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
}

/// A `derive` in the file of a `derive`, and one with a dot in its name.
#[test]
fn a_derive_can_use_another() {
    let first = a_derive("first", "", "proc", "derive.Made.made(\"\", $\"fn {d.name}.name() -> Str {{ \\\"{d.name}\\\" }}\\n\")");
    let second = "import \"first.vow\";\n".to_string()
        + &a_derive(
            "second",
            "type second.Word { word } derive (first)\n",
            "proc",
            "let w = second.Word.name(); let c = $\"fn {d.name}.made_by() -> Str {{ \\\"{w}\\\" }}\\n\"; Str.drop(w); derive.Made.made(\"\", c)",
        );
    let user = "import \"second.vow\";\ntype T { a } derive (second.derive, first)\nproc main() { std.print_line(T.made_by()); std.print_line(T.name()); }\n";
    let dir = TempDir::new("made-two");
    let out = vow_in(&dir, &[("first.vow", &first), ("second.vow", &second), ("use.vow", user)], &["run", "use.vow"]);
    assert_eq!((out.status, out.stdout.as_str()), (Some(0), "second.Word\nT\n"), "{}{}", out.stdout, out.stderr);
}

/// The files in docs/DERIVE.md, which stand in it with their names, print what is said there, and `vow expand` shows the text there.
#[test]
fn the_page_about_derive() {
    let page = std::fs::read_to_string(root().join("docs/DERIVE.md")).expect("the page");
    let dir = TempDir::new("made-page");
    let block = |kind: &str| -> Vec<String> {
        let start = format!("\n```{kind}\n");
        page.split(&start).skip(1).map(|b| b.split("```").next().unwrap_or("").to_string()).collect()
    };
    let (mut want, mut files) = (String::new(), 0);
    for text in block("vow") {
        let name =
            text.lines().next().and_then(|l| l.strip_prefix("// ")).filter(|n| n.ends_with(".vow")).unwrap_or("alone.vow").to_string();
        for l in text.lines().filter_map(|l| l.strip_prefix("// prints: ")) {
            want += &format!("{l}\n");
        }
        std::fs::write(dir.path(&name), text).expect("a file");
        files += 1;
    }
    assert_eq!(files, 3);
    let alone = vow_in(&dir, &[], &["check", "alone.vow"]);
    assert_eq!(alone.status, Some(0), "{}", alone.stderr);
    let run = vow_in(&dir, &[], &["run", "main.vow"]);
    assert_eq!((run.status, run.stdout), (Some(0), want), "{}", run.stderr);
    let shown = vow_in(&dir, &[], &["expand", "main.vow"]).stdout;
    assert!(shown.starts_with(&block("text")[0]), "{shown}");
}

/// `@rename`, `@omit_empty` and `@default` of `json`: what is left out is read back as the same value.
#[test]
fn json_with_options() {
    let program = r#"import "std/json.vow";
type Kind { small @rename("S"), wide(n: i64 @rename("w\"{x}")) @rename("W") } derive (eq, show, json)
type A : Own {
  a(
    x: i64 @rename("theX") @default(5), s: Str @omit_empty, v: vec.Vec(i64) @json.omit_empty,
    k: Kind @default(Kind.wide(3)), o: option.Option(i64) @omit_empty, t: Str @default("none")
  ) where ok: 0 <= x,
} derive (free, eq, show, json)

proc back(ref s: Str) {
  match json.read(s, A.from_json) {
    ok(a) => {
      print_line(a);
      let t = json.write(a, A.to_json);
      print_line(t);
      match json.read(t, A.from_json) { ok(b) => { print_line(A.eq(a, b)); A.free(b) }, error(why) => std.print_line(why) };
      Str.drop(t);
      A.free(a)
    }
    error(why) => std.print_line(why),
  }
}

proc main() {
  back("{}");
  back("{\"theX\":7,\"s\":\"q\",\"v\":[1],\"k\":\"S\",\"o\":4,\"t\":\"\"}");
  back("{\"theX\":-7}");
  back("{\"s\":3}");
  back("{\"k\":{\"W\":{\"w\\\"{x}\":\"\"}}}");
}
"#;
    let dir = TempDir::new("made-json");
    let out = vow_in(&dir, &[("j.vow", program)], &["run", "j.vow"]);
    let want = "a(5, \"\", [], wide(3), none, \"none\")\n{\"theX\":5,\"k\":{\"W\":{\"w\\\"{x}\":3}},\"t\":\"none\"}\ntrue\n\
                a(7, \"q\", [1], small, some(4), \"\")\n{\"theX\":7,\"s\":\"q\",\"v\":[1],\"k\":\"S\",\"o\":4,\"t\":\"\"}\ntrue\n\
                this does not hold: 0 <= x\n.s: a string is expected\n.k.W.w\"{x}: a whole number is expected\n";
    assert_eq!((out.status, out.stdout.as_str()), (Some(0), want), "{}", out.stderr);
}

/// What `derive (WORD)` of `import` says of each type: a part of the message, or nothing when it takes it.
fn refusals(word: &str, import: &str, before: &str, cases: &[(&str, &str, &str)]) {
    let mut wrong = String::new();
    for (i, (body, words, want)) in cases.iter().enumerate() {
        let dir = TempDir::new(&format!("made-{word}-{i}"));
        let text = format!("import \"{import}\";\n{before}\ntype A {body} derive ({words})\nproc main() {{}}\n");
        let out = checked(&dir, &[("use.vow", &text)]);
        let good = if want.is_empty() {
            out.status == Some(0)
        } else {
            out.status == Some(1) && out.stdout.contains("error[E1088]") && out.stdout.contains(want)
        };
        if !good {
            wrong += &format!("{body}: {:?}, no `{want}` in\n{}\n", out.status, out.stdout);
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

/// Each mistake in the description of an API is said at its place, when the program is compiled.
#[test]
fn what_api_refuses() {
    let before = "type Book : Own { book(id: i64, title: Str) } derive (free, clone, json)\ntype Shade { red, blue }";
    let all = [
        ("x(id: i64) @get(\"/b/{id}/{id}\", Book)", "the path has `{id}` twice"),
        ("x(id: i64) @get(\"/b/x/x/{id}\", Book)", ""),
        ("x(id: i64) @get(\"/b/{ix}\", Book)", "there is no field `ix`"),
        ("x(id: i64) @get(\"b\", Book)", "a path starts with `/`"),
        ("x(id: i64) @get(\"/b c\", Book)", "`b c` in the path"),
        ("x(id: i64) @get(\"/b/../c\", Book)", "`..` in the path"),
        ("x(id: i64)", "a call has one of `@get"),
        ("x(id: i64) @get(\"/b\") @post(\"/b\")", "a call has one of `@get"),
        ("x(id: i64) @get()", "`@get` takes the path and the type of the answer"),
        ("x(id: i64) @get(\"/b\", Shade)", "the answer: a value of `Shade` is no JSON"),
        ("x(id: Shade) @get(\"/b\", Book)", "a value of `Shade` is no JSON"),
        ("x(f: proc(a: i64) -> i64) @post(\"/b\", Book)", "a value of `proc(a: i64) -> i64` is no JSON"),
        ("x(id: i64) @get(\"/b/{id}\", Book) @status(404)", "200 to 299"),
        ("x(id: i64) @get(\"/b/{id}\", Book), y(no: i64) @get(\"/b/{no}\")", "`x` has the same method and the same path"),
        ("x(id: i64) @get(\"/b/{id}\", Book), y(no: i64) @delete(\"/b/{no}\")", ""),
        ("x(id: vec.Vec(i64)) @get(\"/b/{id}\", Book)", "is no part of a path"),
        ("x(b: Book @body) @get(\"/b\", Book)", "have no body"),
        ("x(b: Book @body, c: i64) @post(\"/b\", Book)", "it is the whole body"),
        ("x(b: Book @body, c: i64 @query) @post(\"/b\", Book)", ""),
        ("x(b: i64, c: i64 @rename(\"b\")) @post(\"/b\", Book)", "another field is called `b`"),
        ("x(b: option.Option(i64) @default(3)) @get(\"/b\", Book)", "a `@default` is never used"),
        ("x(id: i64 @default(5)) @get(\"/b/{id}\", Book)", "a `@default` is never used"),
        ("x(id: i64 @query) @get(\"/b/{id}\", Book)", "it is in the path"),
        ("x(id: i64, ghost h: 0 <= id) @get(\"/b\", Book)", "a `ghost` field is in no request"),
        ("x(id: i64) @get(\"/b\", Book) where 0 <= id", ""),
        ("route(id: i64) @get(\"/b\", Book)", "a function of its own with this name"),
    ];
    let bodies: Vec<String> = all.iter().map(|c| format!(": Own {{ {} }}", c.0)).collect();
    let mut cases: Vec<(&str, &str, &str)> = bodies.iter().zip(&all).map(|(b, c)| (b.as_str(), "free, api", c.1)).collect();
    cases.push((": Own { x(id: i64) @get(\"/b\") }", "api", "it has no `free`"));
    cases.push(("(T: Own) : Own { x(v: T) @get(\"/b\") }", "api", "a type with parameters is no API"));
    refusals("api", "std/api.vow", before, &cases);
}

#[test]
fn what_soa_refuses() {
    let many = |n: usize| format!("{{ t({}) }}", (0..n).map(|i| format!("f{i}: i64")).collect::<Vec<_>>().join(", "));
    let (most, more) = (many(16), many(17));
    let cases = [
        (most.as_str(), "soa", ""),
        (&more, "soa", "it has 17 fields"),
        ("{ a(x: i64), b }", "soa", "one constructor"),
        ("{ a }", "soa", "it has no field"),
        ("= i64 where 0 <= self", "soa", "one constructor"),
        ("{ a(x: i64) where 0 <= x }", "soa", "it has a condition"),
        ("{ a(x: i64, ghost h: 0 <= x) }", "soa", "a `ghost` field"),
        (": Own { a(x: i64, name: Str) }", "soa", "a `Str` has one owner"),
        ("(T: Type) { a(x: T) }", "soa", "a type with parameters"),
        // Fields with the names of variables of the made code.
        ("{ v(v: i64, i: i64, a: i64, x0: i64, q0: i64, len: i64, hi: i64, soa: i64) }", "soa", ""),
    ];
    refusals("soa", "std/soa.vow", "", &cases);
}
