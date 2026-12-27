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

/// A condition that a `derive` copies reads a field. If the type has a constructor with the name of that path, the copy could mean both.
#[test]
fn a_condition_that_means_a_constructor_by_now() {
    let text = "fn T.low(T: A) -> Bool { 0 <= T.n }";
    let derive = a_derive("w", "", "fn", &format!("derive.Made.made(\"\", \"{text}\")"));
    let user = |ctor: &str| {
        format!("import \"w.vow\";\ntype A {{ a(n: i64) }}\ntype T {{ {ctor}(T: A) where 0 <= T.n }} derive (w)\nproc main() -> i64 {{ if T.low(A.a(1)) {{ 0 }} else {{ 1 }} }}\n")
    };
    let dir = TempDir::new("copied");
    let out = checked(&dir, &[("w.vow", &derive), ("use.vow", &user("n"))]);
    assert!(out.status == Some(1) && out.stdout.contains("E1091") && out.stdout.contains("`T.n` reads a field"), "{}", out.stdout);
    let out = checked(&dir, &[("w.vow", &derive), ("use.vow", &user("t"))]);
    assert_eq!(out.status, Some(0), "{}", out.stdout);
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
            "sums",
            "proc w.f(n: i64) -> i64 { n + 9223372036854775807 }",
            "proc",
            "derive.Made.made(\"\", $\"// {w.f(Str.len(d.name))}\")".into(),
            &["E1086", "stopped: w.vow:2:27: the sum does not fit into an `i64`"],
        ),
        // Each round copies 8 MB, so a limit for rounds alone is none.
        (
            "copies",
            "",
            "proc",
            "let big = loop (s: Str = \"aaaaaaaa\") -> Str { if 8000000 < Str.len(s) { break(s) } else { let t = Str.clone(s); continue(std.append(s, t)) } }; \
             loop (i: i64 = 0, big: Str = big) -> derive.Made { let t = Str.clone(big); Str.drop(t); continue(i + 1, big) }"
                .into(),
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
        ("instance", "", "fn", made("instance I(T) { fn f(a) { 1 } }"), &["E1090", "cannot make an `instance`"]),
        ("axiom", "", "fn", made("axiom T.no: Eq(i64, 0, 1);"), &["E1090", "cannot make an `axiom`"]),
        ("extern", "", "fn", made("extern proc T.e(a: i64) -> Unit = \\\"m\\\" \\\"n\\\";"), &["E1090", "`extern`"]),
        ("extern c", "", "fn", made("extern \\\"C\\\" proc T.e(a: c.int) -> c.int = \\\"c\\\" \\\"abs\\\";"), &["E1090", "`extern \"C\"`"]),
        ("extern c type", "", "fn", made("extern \\\"C\\\" type T.H;"), &["E1090", "`extern \"C\"`"]),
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
        // A place in a note is one in the text that was made, too.
        (
            "leak in an arm",
            "",
            "fn",
            made("fn T.n(x: T, s: Str) -> i64 {\\n  match x {\\n    a(n) => n,\\n    b => { Str.drop(s); 0 }\\n  }\\n}"),
            &["E2504", "in line 4 of what", "arm `a` (line 3, column 5 of what was made)"],
        ),
        (
            "captured",
            "fn size(n: i64) -> i64 { n * 2 }",
            "fn",
            made("fn T.twice(x: T) -> i64 { match x { a(size) => size(size), b => 0 } }"),
            &["E1091", "`size` is a variable here"],
        ),
        // A place that is none, and one that is too large to add to another.
        ("far", "", "fn", "derive.Made.wrong(4294967295, \"no\")".into(), &["E1088", "cannot derive `w` for `T`: no"]),
        ("farther", "", "fn", "derive.Made.wrong(9223372036854775807, \"no\")".into(), &["E1088", "cannot derive `w` for `T`: no"]),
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

/// What is made can say that it ends. The kernel checks that as in a program, and a wrong measure is an error at the word.
#[test]
fn a_derive_can_make_a_proc_that_ends() {
    let half = |name: &str, next: &str| {
        let made = format!(
            "proc {{d.name}}.half(n: i64) -> i64 where 0 <= n ends {{{{ loop (lo: i64 = 0, hi: i64 = n) -> i64 where 0 <= lo, lo <= hi ends by hi - lo \
             {{{{ if lo < hi - 1 {{{{ continue({next}) }}}} else {{{{ break(lo) }}}} }}}} }}}}\\n"
        );
        let text = a_derive("w", "", "proc", &format!("derive.Made.made(\"\", $\"{made}\")"));
        let user = "import \"w.vow\";\ntype T { a } derive (w)\nproc main() -> i64 ends { T.half(9) }\n";
        checked(&TempDir::new(name), &[("w.vow", &text), ("use.vow", user)])
    };
    let out = half("made-ends", "lo + 1, hi - 1");
    assert_eq!(out.status, Some(0), "{}", out.stdout);
    let out = half("made-ends-not", "lo, hi");
    assert!(out.status == Some(1) && out.stdout.contains("use.vow:2:22: error[E2703]"), "{}", out.stdout);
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

#[test]
fn what_row_refuses() {
    let cases = [
        ("{ a }", "row", ""),
        ("{ a(x: i64), b }", "row", "a row has the fields of one constructor"),
        ("{ a(x: i64, ghost h: 0 <= x) }", "row", "a `ghost` field"),
        (": Own { a(x: i64, name: Str) }", "row", "it has no `free`"),
        ("(T: Type) { a(x: T) }", "row", "a type with parameters"),
        ("{ a(x: i64, b: i64 @rename(\"X\")) }", "row", "another column is called `X`"),
        ("{ a(order: i64) }", "row", ""),
        ("{ a(x: i64 @rename(\"x; drop\")) }", "row", "cannot be the name of a column"),
        ("{ a(x: i64 @rename(\"\")) }", "row", "cannot be the name of a column"),
        ("{ a(x: Shade) }", "row", "a value of `Shade` is no cell of a row"),
        ("{ a(x: i64 @rename(\"a\\\"b\")) }", "row", "cannot be the name of a column"),
        ("{ a(x: Mark) }", "row", "`Mark` does not say what its column is: write `fn Mark.column_text() -> Str"),
        (": Own { a(x: option.Owned(sql.Value)) }", "free, row", "a `sql.Value` can be null itself"),
        (": Own { a(x: sql.Value @default(sql.Value.null)) }", "free, row", "a `@default` is never used"),
        ("{ a(x: i64 @column(\"check (x in (1, 2))\")) }", "row", "cannot have a comma"),
        ("{ a(x: i64 @column(\"default 1; drop table t\")) }", "row", "no `;`"),
        ("{ a(x: i64 @column(\"-- the key\")) }", "row", "no comment"),
        ("{ a(x: i64 @column(\"/* the key\")) }", "row", "no comment"),
        ("{ a(x: i64 @column(\"unique) strict\")) }", "row", "no `)` without its `(`"),
        ("{ a(x: i64 @column(\"check (x < 3\")) }", "row", "has to close its parentheses"),
        ("{ a(x: i64 @column(\"default '\")) }", "row", "has to close its quotes"),
        ("{ a(x: i64 @column(\"collate [a\")) }", "row", "has to close its quotes"),
        ("{ a(x: i64 @column(\"check (x <> 'it''s ;-- (') default (1 - -1)\")) }", "row", ""),
        ("{ a(x: i64 @column(\"default {1}\")) }", "row", ""),
        ("{ a(x: option.Option(i64) @default(3)) }", "row", "a `@default` is never used"),
        ("{ a, b @rename(\"a\") }", "row", "another choice has the same name"),
    ];
    refusals("row", "std/row.vow", "type Shade { red }\ntype Mark { mark(n: i64) }\nfn Mark.to_value(x: Mark) -> sql.Value { sql.of_int(x.n) }\nproc Mark.of_value(ref v: sql.Value) -> sql.As(Mark) { let n = sql.read_int(v)?; sql.As.ok(Mark.mark(n)) }", &cases);
}

/// An error in what a `derive` makes of the argument of an option is told at that argument, for each of two that are the same, too.
#[test]
fn an_error_in_a_default_is_told_there() {
    let dir = TempDir::new("default-place");
    let of = |a: &str, b: &str| {
        format!("import \"std/row.vow\";\ntype R {{\n  r(\n    id: i64 @default({a}),\n    n: i64 @default({b})\n  )\n}} derive (row)\nproc main() {{}}\n")
    };
    for (a, b, places) in [
        ("nope", "1", vec!["use.vow:4:22"]),
        ("1", "nope + 1", vec!["use.vow:5:21"]),
        ("nope", "nope", vec!["use.vow:4:22", "use.vow:5:21"]),
        ("\"a\"", "1", vec!["use.vow:4:22"]),
    ] {
        let out = checked(&dir, &[("use.vow", &of(a, b))]);
        let told: Vec<&str> = out.stdout.lines().filter_map(|l| l.split(": error[").next().filter(|p| l.len() > p.len())).collect();
        assert_eq!((out.status, &told), (Some(1), &places), "{a}, {b}: {}", out.stdout);
    }
}

/// Numbers that a column cannot hold: 64 bits without a sign, and 128. What refines `i64` is an integer (`std/row.vow` in the tests).
#[test]
fn wide_numbers_are_no_cells() {
    let cases = [
        (
            "{ a(x: u64) }",
            "row",
            "a value of `u64` is no cell of a row, because a column `integer` holds an `i64`: store its text, or `x.bits`",
        ),
        (
            "{ a(x: option.Option(i128)) }",
            "row",
            "a value of `i128` is no cell of a row, because a column `integer` holds an `i64`: store its text",
        ),
        ("{ a(x: i32) }", "row", ""),
    ];
    refusals("row", "std/row.vow", "import \"std/u64.vow\";\nimport \"std/i128.vow\";\nimport \"std/i32.vow\";", &cases);
    // Types of the program with these names are types like others.
    let cases = [
        ("{ a(x: i32) }", "row", "a value of `i32` is no cell of a row: write"),
        ("{ a(x: u64) }", "row", "a value of `u64` is no cell of a row: write"),
        ("{ a(x: u8) }", "row", ""),
    ];
    refusals("row", "std/row.vow", "type i32 { red }\ntype u64 { u64(bits: i64) }\ntype u8 = i64 where 0 <= self", &cases);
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
        // A client sends an empty list as no field at all, so the default would come instead of it.
        ("x(l: vec.Vec(i64) @default(vec.new(i64))) @get(\"/b\", Book)", "in a query an empty list and one that is missing are the same"),
        ("x(l: vec.Vec(i64) @default(vec.new(i64))) @post(\"/b\", Book)", ""),
        ("x(l: vec.Vec(i64)) @get(\"/b\", Book)", ""),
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
        (": Own { a(x: i64) }", "soa", "a value of it has one owner"),
        (": Own { a(v: vec.Vec(i64)) }", "soa", "a `vec.Vec(i64)` has one owner"),
        ("(T: Type) { a(x: T) }", "soa", "a type with parameters"),
        // Fields with the names of variables of the made code.
        ("{ v(v: i64, i: i64, a: i64, x0: i64, q0: i64, len: i64, hi: i64, soa: i64) }", "soa", ""),
    ];
    refusals("soa", "std/soa.vow", "", &cases);
}

/// A name in an expression of the type means what it means outside, also when a field has it: in what the library makes, and an
/// error in what another `derive` makes without care.
#[test]
fn a_default_means_the_same_in_every_derive() {
    let program = r#"import "std/cli.vow";
import "std/json.vow";
const level: i64 = 3;
const x1: i64 = 4;
fn size(n: i64) -> i64 { n * 2 }
type O : Own {
  o(level: i64 @default(1), depth: i64 @default(level), size: i64 @default(size(5)), x0: i64 @default(x1)) where level < 100 && x0 < 9
} derive (free, json, cli, show)
proc main() {
  match O.parse(text.words("--level 9 --size 1")) { ok(o) => { print_line(o); O.free(o) }, help(s) => std.print_line(s), error(s) => std.print_line(s) };
  match O.parse(text.words("--x0 9")) { ok(o) => { print_line(o); O.free(o) }, help(s) => std.print_line(s), error(s) => std.print_line(s) };
  match json.read("{\"level\":9,\"size\":1}", O.from_json) { ok(o) => { print_line(o); O.free(o) }, error(s) => std.print_line(s) };
}
"#;
    let dir = TempDir::new("made-default");
    let out = vow_in(&dir, &[("o.vow", program)], &["run", "o.vow"]);
    let want = "o(9, 3, 1, 4)\nthis does not hold: x0 < 9\no(9, 3, 1, 4)\n";
    assert_eq!((out.status, out.stdout.as_str()), (Some(0), want), "{}", out.stderr);

    // An owned value moves into the variable that the condition reads, so here it cannot be told apart.
    let owned = "import \"std/cli.vow\";\nconst name: i64 = 3;\ntype P : Own { p(name: Str, n: i64 @default(name)) where 0 < Str.len(name) } derive (free, cli)\nproc main() {}\n";
    let out = checked(&dir, &[("use.vow", owned)]);
    assert!(out.stdout.contains("error[E1091]: `name` is a variable here, and `P` means something else"), "{}", out.stdout);

    // It binds the fields by their names and puts the text of the option among them.
    let careless = a_derive(
        "w",
        "",
        "proc",
        "let code = for c in d.ctors with s: Str = \"\" { for f in c.fields with s: Str = s { std.append(s, $\"  let {f.name} = {derive.code(f.attrs, \"default\", \"0\")};\\n\") } }; \
         let sum = for c in d.ctors with s: Str = \"0\" { for f in c.fields with s: Str = s { std.append(s, $\" + {f.name}\") } }; \
         let all = $\"fn {d.name}.sum() -> i64 {{\\n{code}  {sum}\\n}}\\n\"; Str.drop(code); Str.drop(sum); derive.Made.made(\"field.default(any)\", all)",
    );
    let before = "import \"w.vow\";\ntype conf { conf(level: i64) }\nconst level: i64 = 3;\nconst conf.level: i64 = 5;\nfn size(n: i64) -> i64 { n }\n";
    for (fields, wants) in [
        ("level: i64 @default(1), depth: i64 @default(level)", "`level` is a variable here, and `T` means something else by that name"),
        ("size: i64 @default(1), depth: i64 @default(size(2))", "`size` is a variable here, and `T` means something else by that name"),
        ("depth: i64 @default(size(level)), size: i64 @default(1)", "`size` is a variable here, and `T` means something else by that name"),
        ("size: i64 @default(1), depth: i64 @default(level)", ""),
        ("size: i64 @default(1), depth: i64 @default(2)", ""),
        ("conf: i64 @default(1), depth: i64 @default(conf.level)", "`conf.level` is a variable here"),
    ] {
        let user = format!("{before}type T {{ t({fields}) }} derive (w)\nproc main() {{ io.print_i64(T.sum()) }}\n");
        let out = checked(&dir, &[("w.vow", &careless), ("use.vow", &user)]);
        let good = if wants.is_empty() { out.status == Some(0) } else { out.stdout.contains("error[E1091]") && out.stdout.contains(wants) };
        assert!(good, "{fields}: no {wants:?} in\n{}", out.stdout);
    }
}

/// An option that another word reads is nothing to a `derive` that does not read it.
#[test]
fn an_option_of_another_word_is_in_nobodys_way() {
    let sum = a_derive(
        "w",
        "",
        "proc",
        "let code = for c in d.ctors with s: Str = \"\" { for f in c.fields with s: Str = s { std.append(s, $\"  let {f.name} = 1;\\n\") } }; \
         let sum = for c in d.ctors with s: Str = \"0\" { for f in c.fields with s: Str = s { std.append(s, $\" + {f.name}\") } }; \
         let all = $\"fn {d.name}.sum() -> i64 {{\\n{code}  {sum}\\n}}\\n\"; Str.drop(code); Str.drop(sum); derive.Made.made(\"\", all)",
    );
    let user = "import \"w.vow\";\nimport \"std/json.vow\";\nconst level: i64 = 3;\n\
                type T { t(level: i64, depth: i64 @default(level), more: i64 @json.default(level)) } derive (json, w)\nproc main() { print_line(T.sum()) }\n";
    let dir = TempDir::new("made-other-option");
    let out = vow_in(&dir, &[("w.vow", &sum), ("use.vow", user)], &["run", "use.vow"]);
    assert_eq!((out.status, out.stdout.as_str()), (Some(0), "3\n"), "{}", out.stderr);
}

/// All `derive`s of a program have one limit together, whose message says who used it up, and what is over it is not tried again.
#[test]
fn derives_of_a_program_have_one_limit() {
    let dir = TempDir::new("made-together");
    let loops = a_derive(
        "w",
        "",
        "proc",
        "loop (i: i64 = 0) -> derive.Made { if 10000000 < i { break(derive.Made.made(\"\", \"\")) } else { continue(i + 1) } }",
    );
    let user = |n: usize| -> String {
        "import \"w.vow\";\n".to_string()
            + &(0..n).map(|i| format!("type T{i} {{ a }} derive (w)\n")).collect::<String>()
            + "proc main() {}\n"
    };
    let one = checked(&dir, &[("w.vow", &loops), ("use.vow", &user(1))]);
    assert_eq!(one.status, Some(0), "{}", one.stdout);
    let start = std::time::Instant::now();
    let many = checked(&dir, &[("use.vow", &user(40))]);
    assert!(
        many.stdout.contains("`w.derive` did not end within the 100 million steps that all `derive`s of a program have together"),
        "{}",
        many.stdout
    );
    assert!(many.stdout.contains("those before it took ") && !many.stdout.contains("use.vow:2:"), "{}", many.stdout);
    let first = start.elapsed();
    assert!(first < Duration::from_secs(90), "{first:?}");
    // The answers are kept, and cost the same as before: a cache does not decide what a program may do.
    let again = checked(&dir, &[]);
    assert_eq!(again.stdout, many.stdout);
    assert!(start.elapsed() < first * 2, "{first:?} {:?}", start.elapsed());
}

/// A type that a `derive` makes can have a `derive` with words of the language, whose functions are checked and shown like others.
#[test]
fn a_derive_in_what_is_made() {
    let w = "import \"std/json.vow\";\n".to_string()
        + &a_derive(
            "w",
            "",
            "proc",
            "derive.Made.made(\"\", $\"type {d.name}.Row : Own {{ row(id: i64, name: Str) }} derive (free, eq, json, show)\\n\
             proc {d.name}.x() -> Str {{ let r = {d.name}.Row.row(1, \\\"a\\\"); let s = json.write(r, {d.name}.Row.to_json); {d.name}.Row.free(r); s }}\\n\")",
        );
    let user = "import \"w.vow\";\ntype T { a } derive (w)\ntype U { a } derive (w)\nproc main() { std.print_line(T.x()); std.print_line(U.x()); }\n";
    let dir = TempDir::new("made-inner");
    let out = vow_in(&dir, &[("w.vow", &w), ("use.vow", user)], &["run", "use.vow"]);
    let line = "{\"id\":1,\"name\":\"a\"}\n";
    assert_eq!((out.status, out.stdout), (Some(0), line.repeat(2)), "{}", out.stderr);
    let shown = vow_in(&dir, &[], &["expand", "use.vow"]);
    assert_eq!(shown.status, Some(0), "{}", shown.stderr);
    for part in ["// `w` of `T`\ntype T.Row : Own", "// `eq` of `T.Row`\nfn T.Row.eq(", "// `json` of `U.Row`\n"] {
        assert!(shown.stdout.contains(part), "no {part} in\n{}", shown.stdout);
    }
}

/// What a `derive` says comes from a package, so a terminal does not obey it, and it is not endless.
#[test]
fn a_message_of_a_derive_is_plain() {
    let long = a_derive(
        "w",
        "",
        "proc",
        "derive.Made.wrong(d.at, for i in 0..5000 with s: Str = \"\\x1b[2J\\x1b]0;x\\x07\\nerror\\r \\xe2\\x80\\xae\" { Str.concat(s, \"ab\") })",
    );
    let out = told("made-message", &long);
    assert!(out.stdout.contains("cannot derive `w` for `T`: [2J ]0;x  error"), "{}", out.stdout);
    let odd = |c: char| (c.is_control() && c != '\n') || c == '\u{202e}';
    assert!(!out.stdout.contains(odd) && out.stdout.contains(" ..") && out.stdout.len() < 2000, "{:?}", out.stdout);
}

/// What `cli` refuses: two names for one command, however they come together.
#[test]
fn cli_names_are_there_once() {
    let dir = TempDir::new("made-names");
    for (ctors, wants) in [
        ("add, remove @alias(\"add\")", "the command `add` is there twice"),
        ("add @alias(\"rm\"), remove @alias(\"rm\")", "the command `rm` is there twice"),
        ("add @alias(\"a\", \"a\")", "the command `a` is there twice"),
        ("add @alias(\"add\")", "the command `add` is there twice"),
        ("add, new @name(\"add\")", "the command `add` is there twice"),
        ("add @alias(\"a b\")", "no command can be called `a b`"),
        ("add @alias(\"-x\")", "no command can be called `-x`"),
        ("add @alias(\"a\"), remove @alias(\"rm\", \"del\")", ""),
    ] {
        let user = format!("import \"std/cli.vow\";\ntype T : Own {{ {ctors}, other(x: i64) }} derive (free, cli)\nproc main() {{}}\n");
        let out = checked(&dir, &[("use.vow", &user)]);
        let good = if wants.is_empty() { out.status == Some(0) } else { out.stdout.contains("error[E1088]") && out.stdout.contains(wants) };
        assert!(good, "{ctors}: no {wants:?} in\n{}", out.stdout);
    }
}

/// The part of a condition that does not hold, and all of it where it is no list of parts.
#[test]
fn which_part_does_not_hold() {
    let program = r#"import "std/cli.vow";
type A { a(code: i64, by: i64) where code != '&' && code != '\'' && (by == 1 || by == 2) } derive (cli)
type B { b(code: i64, by: i64) where code == 1 && by == 2 || by == 3 } derive (cli)
"#;
    let calls = [("A", "38 1"), ("A", "39 1"), ("A", "1 3"), ("B", "2 2")];
    let calls: String = calls
        .iter()
        .map(|(t, l)| format!("  match {t}.parse(text.words(\"{l}\")) {{ ok(_) => std.print_line(\"ok\"), help(s) => std.print_line(s), error(s) => std.print_line(s) }};\n"))
        .collect();
    let program = format!("{program}proc main() {{\n{calls}}}\n");
    let dir = TempDir::new("made-parts");
    let out = vow_in(&dir, &[("use.vow", &program)], &["run", "use.vow"]);
    let want = "this does not hold: code != '&'\nthis does not hold: code != '\\''\nthis does not hold: (by == 1 || by == 2)\nthis does not hold: code == 1 && by == 2 || by == 3\n";
    assert_eq!((out.status, out.stdout.as_str()), (Some(0), want), "{}", out.stderr);
}

/// Words that a type of the program has for its values are no commands for the shell which completes them.
#[cfg(unix)]
#[test]
fn a_shell_does_not_run_what_it_completes() {
    let program = r#"import "std/cli.vow";
type C { c(n: i64) }
proc C.cli_value(ref s: Str) -> cli.As(C) { cli.As.ok(C.c(Str.len(s))) }
fn C.cli_values() -> Str { "$(touch${IFS}pwned) `touch${IFS}pwned` *.vow a;b c'd \"q $HOME x\\y plain" }
type T { t(code: option.Option(C), d: C @arg) } @name("tool") derive (cli)
proc main() {
  match T.completions("SHELL") { ok(s) => std.print(s), error(s) => std.print_line(s) }
}
"#;
    let words = ["$(touch${IFS}pwned)", "`touch${IFS}pwned`", "*.vow", "a;b", "c'd", "\"q", "$HOME", "x\\y", "plain"];
    let dir = TempDir::new("made-shell");
    let script = |shell: &str| {
        let out = vow_in(&dir, &[("use.vow", &program.replace("SHELL", shell))], &["run", "use.vow"]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        std::fs::write(dir.path(&format!("tool.{shell}")), &out.stdout).expect("a file");
        out.stdout
    };
    script("bash");
    // Each answer is put into the line as it is, so it is read once more: that has to give the words again.
    let ask = "source ./tool.bash; f=$(complete -p tool | sed 's/.*-F \\([^ ]*\\).*/\\1/'); \
               for line in 'tool --code ' 'tool --code pl'; do COMP_WORDS=(tool --code \"${line#tool --code }\"); COMP_CWORD=2; COMP_LINE=$line; COMP_POINT=${#line}; \
               COMPREPLY=(); $f tool \"${COMP_WORDS[2]}\" --code; for w in \"${COMPREPLY[@]}\"; do eval \"printf '%s\\n' $w\"; done; echo ==; done";
    let out = run_cmd(Command::new("bash").args(["--norc", "-c", ask]).current_dir(dir.path(".")), Duration::from_secs(20));
    assert_eq!(out.stdout, words.join("\n") + "\n==\nplain\n==\n", "{}", out.stderr);
    script("zsh");
    script("fish");
    let have = |shell: &str| Command::new(shell).arg("--version").output().is_ok();
    for shell in ["zsh", "fish"].into_iter().filter(|s| have(s)) {
        let out = run_cmd(Command::new(shell).args(["-n", &format!("tool.{shell}")]).current_dir(dir.path(".")), Duration::from_secs(20));
        assert_eq!(out.status, Some(0), "{}", out.stderr);
    }
    assert!(!dir.path("pwned").exists());
}

/// A `derive` does not call C, whichever way it gets there. Its file may declare functions of C for the program.
#[test]
fn a_derive_does_not_reach_c() {
    let dir = TempDir::new("made-c");
    let declared = "extern \"C\" proc w.abs(n: c.int) -> c.int = \"c\" \"abs\";\nproc w.go(f: proc(n: i64) -> i64) -> i64 { f(3) }\nproc w.deep() -> i64 { w.abs(3) }";
    let package = "package w\nversion 0.1.0\nffi\nlink c linux \"libc.so.6\" macos \"/usr/lib/libSystem.B.dylib\"\n";
    let user = "import \"w.vow\";\ntype T { a } derive (w)\nproc main() { print_line(0 < T.n()) }\nproc other() -> i64 { w.abs(3) }\n";
    for (value, wants) in [
        ("w.abs(3)", "w.derive -> w.abs"),
        ("w.deep()", "w.derive -> w.deep -> w.abs"),
        ("{ let f: proc(n: i64) -> i64 = proc(n) => w.deep(); w.go(f) }", "-> w.abs"),
        ("w.go(proc(n) => if n in 0..9 { w.abs(n) } else { 0 })", "-> w.abs"),
        ("7", ""),
    ] {
        let w = a_derive(
            "w",
            declared,
            "proc",
            &format!("let n = {value}; derive.Made.made(\"\", $\"fn {{d.name}}.n() -> i64 {{{{ {{n}} }}}}\\n\")"),
        );
        let out = checked(&dir, &[("vow.pkg", package), ("w.vow", &w), ("use.vow", user)]);
        let good = if wants.is_empty() { out.status == Some(0) } else { out.stdout.contains("error[E1087]") && out.stdout.contains(wants) };
        assert!(good, "{value}: no {wants:?} in\n{}", out.stdout);
    }
}

/// `wire.answer`: a page of another site can make a browser send a form here, or anything by `GET`. Nothing that changes something is called.
#[test]
fn pages_of_other_sites_call_nothing() {
    let program = r#"import "std/api/wire.vow";
type Shop : Own {
  pay(id: i64, cents: i64 @query) @post("/pay/{id}", Str),
  add(name: Str) @post("/add", Str),
  show(id: i64) @get("/pay/{id}", Str),
} derive (free, api)

proc said(word: Str) -> api.Answer(Str) { std.print($"[{word}] "); api.Answer.ok(word) }

proc routed(ref method: Str, ref target: Str, ref body: Str) -> option.Owned(api.Reply) {
  let s = "";
  let r = Shop.route(
    s, method, target, body,
    pay = proc(ref s: Str, id: i64, cents: i64) => said($"paid {id} {cents}"),
    add = proc(ref s: Str, name: Str) => said(name),
    show = proc(ref s: Str, id: i64) => said($"shown {id}")
  );
  Str.drop(s);
  r
}

proc ask(hosts: Str, sites: Str, method: Str, target: Str, headers: Str, body: Str) {
  let lines = text.to_vec(text.lines(headers));
  let hs = for l in lines with hs: http.Headers = http.Headers.nil {
    let at = option.or(text.find(l, ": ", 0), 0);
    http.add(hs, text.slice(l, 0, at), text.slice(l, at + 2, Str.len(l)))
  };
  vec.free_all(lines, Str.drop);
  Str.drop(headers);
  let q = http.Request.mk(method, target, 1, hs, body);
  let r = if hosts == "" { wire.answer(q, routed) } else { wire.answer_to(hosts, sites, q, routed) };
  Str.drop(hosts);
  Str.drop(sites);
  http.drop_request(q);
  match r {
    none => std.print_line("none"),
    some(r) => { let mk(status, headers, body) = r; http.drop_headers(headers); Str.drop(body); std.print_line($"{status}") },
  }
}

proc main() {
CALLS}
"#;
    let (pay, form) = ("/pay/7?cents=100000", "content-type: application/x-www-form-urlencoded");
    // The sites that may ask, the method, the target, the headers, the body, and what comes of it.
    type Ask<'a> = (&'a str, &'a str, &'a str, &'a [&'a str], &'a str, &'a str);
    let cases: &[Ask] = &[
        // The attack: the body says nothing, and the call needs none.
        ("", "POST", pay, &["host: shop.example", "origin: http://evil.example", form], "a=b", "403"),
        ("", "POST", pay, &["host: shop.example", "origin: http://evil.example"], "", "403"),
        ("", "POST", pay, &["host: shop.example", "origin: null"], "", "403"),
        ("", "POST", pay, &["host: shop.example", "sec-fetch-site: cross-site"], "", "403"),
        ("", "POST", pay, &["host: shop.example", "sec-fetch-site: same-site", "origin: https://a.shop.example"], "", "403"),
        ("", "POST", pay, &["host: shop.example", "origin: http://shop.example:81"], "", "403"),
        ("", "POST", pay, &["host: shop.example", "origin: http://shop.example.evil.example"], "", "403"),
        ("", "POST", pay, &["origin: http://"], "", "403"),
        ("", "POST", pay, &["host: shop.example", "origin: http://shop.example", "origin: http://evil.example"], "", "403"),
        ("", "PUT", pay, &["host: shop.example", "origin: http://evil.example"], "", "403"),
        ("", "OPTIONS", pay, &["host: shop.example", "origin: http://evil.example"], "", "403"),
        // Without an `origin`, as an old browser sends it.
        ("", "POST", pay, &["host: shop.example", form], "a=b", "415"),
        ("", "POST", pay, &["host: shop.example"], "a=b", "415"),
        ("", "POST", pay, &["host: shop.example", "content-type: text/plain; x=application/json"], "{}", "415"),
        ("", "GET", "/pay/7", &["host: shop.example", form], "a=b", "415"),
        // Elsewhere the program goes on.
        ("", "POST", "/other", &["host: shop.example", "origin: http://evil.example", form], "a=b", "none"),
        // The pages of this server, programs, and pages that the program names.
        ("", "POST", pay, &["host: shop.example", "origin: https://Shop.example"], "", "[paid 7 100000] 200"),
        ("", "POST", pay, &["host: 127.0.0.1:9", "origin: https://shop.example", "sec-fetch-site: same-origin"], "", "[paid 7 100000] 200"),
        // A page without TLS is one of this site only on this machine, or when the program says so.
        ("", "POST", pay, &["host: shop.example", "origin: http://shop.example"], "", "403"),
        ("", "POST", pay, &["host: 127.0.0.1:9", "origin: http://127.0.0.1:9"], "", "[paid 7 100000] 200"),
        ("http://shop.example", "POST", pay, &["host: shop.example", "origin: http://shop.example"], "", "[paid 7 100000] 200"),
        ("", "POST", pay, &["host: shop.example"], "", "[paid 7 100000] 200"),
        ("", "POST", "/add", &["host: h", "Content-Type: Application/JSON; charset=utf-8"], "{\\\"name\\\":\\\"x\\\"}", "[x] 200"),
        // A page of another site that shows a picture from here, or a script that asks. Following a link is no such page.
        ("", "GET", "/pay/7", &["host: shop.example", "origin: http://evil.example", "sec-fetch-site: cross-site"], "", "403"),
        ("", "GET", "/pay/7", &["host: shop.example", "origin: http://evil.example"], "", "403"),
        (
            "",
            "GET",
            "/pay/7",
            &["host: shop.example", "sec-fetch-site: cross-site", "sec-fetch-mode: no-cors", "sec-fetch-dest: image"],
            "",
            "403",
        ),
        (
            "",
            "GET",
            "/pay/7",
            &["host: shop.example", "sec-fetch-site: same-site", "sec-fetch-mode: no-cors", "sec-fetch-dest: script"],
            "",
            "403",
        ),
        (
            "",
            "GET",
            "/pay/7",
            &["host: shop.example", "sec-fetch-site: cross-site", "sec-fetch-mode: navigate", "sec-fetch-dest: iframe"],
            "",
            "403",
        ),
        (
            "",
            "GET",
            "/pay/7",
            &["host: shop.example", "sec-fetch-site: cross-site", "sec-fetch-mode: navigate", "sec-fetch-dest: document"],
            "",
            "[shown 7] 200",
        ),
        (
            "",
            "POST",
            pay,
            &["host: shop.example", "sec-fetch-site: cross-site", "sec-fetch-mode: navigate", "sec-fetch-dest: document"],
            "",
            "403",
        ),
        (
            "",
            "GET",
            "/pay/7",
            &["host: shop.example", "sec-fetch-site: none", "sec-fetch-mode: navigate", "sec-fetch-dest: document"],
            "",
            "[shown 7] 200",
        ),
        (
            "https://app.example",
            "GET",
            "/pay/7",
            &["host: h", "origin: https://app.example", "sec-fetch-site: cross-site"],
            "",
            "[shown 7] 200",
        ),
        // Some proxies write the port of the scheme, which is the same as none. Another port is another server.
        ("", "POST", pay, &["host: shop.example:443", "origin: https://shop.example"], "", "[paid 7 100000] 200"),
        ("", "POST", pay, &["host: 127.0.0.1:80", "origin: http://127.0.0.1"], "", "[paid 7 100000] 200"),
        ("", "POST", pay, &["host: shop.example:80", "origin: https://shop.example"], "", "403"),
        ("", "POST", pay, &["host: 127.0.0.1:443", "origin: http://127.0.0.1"], "", "403"),
        ("", "POST", pay, &["host: 127.0.0.1", "origin: http://127.0.0.1:81"], "", "403"),
        (
            "https://b.example https://app.example",
            "POST",
            pay,
            &["host: h", "origin: https://app.example", "sec-fetch-site: cross-site"],
            "",
            "[paid 7 100000] 200",
        ),
        ("https://b.example https://app.example", "POST", pay, &["host: h", "origin: http://app.example"], "", "403"),
        ("https://b.example", "POST", pay, &["host: h", "origin: https://b.example", form], "a=b", "415"),
    ];
    // The names of the server, "" for those of this machine, the `host` headers, and whether it is asked under one of them.
    let names: &[(&str, &[&str], bool)] = &[
        ("", &["host: localhost:8080"], true),
        ("", &["host: LocalHost"], true),
        ("", &["host: 127.0.0.1:8080"], true),
        ("", &["host: [::1]:8080"], true),
        ("", &["host: [::1]"], true),
        // A page whose name leads to this machine by now: for the browser all is of one site.
        ("", &["host: evil.example:8080", "origin: http://evil.example:8080", "sec-fetch-site: same-origin"], false),
        ("", &["host: evil.example:8080"], false),
        ("", &["host: localhost.evil.example"], false),
        ("", &["host: 127.0.0.1.evil.example:8080"], false),
        ("", &["host: [::1].evil.example"], false),
        ("", &["host: [::1"], false),
        ("", &["host: ::1"], false),
        ("", &["host: localhost, 127.0.0.1"], false),
        ("", &["host: localhost", "host: evil.example"], false),
        ("", &["host: "], false),
        ("", &["host: :8080"], false),
        ("", &[], false),
        ("shop.example, h", &["host: Shop.example:443"], true),
        ("shop.example, h", &["host: h"], true),
        ("shop.example, h", &["host: localhost"], false),
        ("shop.example, h", &["host: a.shop.example"], false),
        ("shop.example,", &["host: "], false),
        ("shop.example,", &[], false),
    ];
    let mut calls = String::new();
    let mut wants: Vec<(&str, String)> = Vec::new();
    for (hosts, headers, known) in names {
        let from = headers.join("\\n");
        for (method, target, does) in
            [("GET", "/pay/7", "[shown 7] 200"), ("HEAD", "/pay/7", ""), ("POST", pay, "[paid 7 100000] 200"), ("GET", "/x", "none")]
        {
            // What the program itself has at a path is its own matter.
            let want = if *known || does == "none" { does } else { "403" };
            if want.is_empty() {
                continue;
            }
            calls += &format!("  ask(\"{hosts}\", \"\", \"{method}\", \"{target}\", \"{from}\", \"\");\n");
            wants.push((want, format!("{method} {target} of {hosts:?} with {headers:?}")));
        }
    }
    for (sites, method, target, headers, body, want) in cases {
        wants.push((want, format!("{method} {target} for {sites:?} with {headers:?} and {body:?}")));
        calls += &format!(
            "  ask(\"shop.example, 127.0.0.1, h\", \"{sites}\", \"{method}\", \"{target}\", \"{}\", \"{body}\");\n",
            headers.join("\\n")
        );
    }
    let dir = TempDir::new("made-wire");
    let out = vow_in(&dir, &[("use.vow", &program.replace("CALLS", &calls))], &["run", "use.vow"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let found: Vec<&str> = out.stdout.lines().collect();
    assert_eq!(found.len(), wants.len(), "{}", out.stdout);
    for (found, (want, asked)) in found.iter().zip(&wants) {
        assert_eq!(found, want, "{asked}");
    }
}
