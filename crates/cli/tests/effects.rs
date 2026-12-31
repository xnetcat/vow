//! `vow effects` and the `allow` lines of `vow.pkg`: what a program reaches of the system. An answer that leaves
//! something out is the error that counts, so most of these programs try to hide a call.

mod common;
use common::*;

use std::process::Command;
use std::time::Duration;

fn vow_in(dir: &TempDir, at: &str, args: &[&str]) -> Out {
    run_cmd(Command::new(vow_bin()).args(args).current_dir(dir.path(at)), Duration::from_secs(120))
}

fn put(dir: &TempDir, at: &str, text: &str) {
    let path = dir.path(at);
    std::fs::create_dir_all(path.parent().expect("a directory")).expect("mkdir");
    std::fs::write(path, text).expect("write");
}

/// What `vow effects` prints for a program of one file.
fn effects(text: &str) -> String {
    let dir = TempDir::new("effects");
    put(&dir, "t.vow", text);
    let out = vow_in(&dir, ".", &["effects", "t.vow"]);
    assert_eq!(out.status, Some(0), "{}\n{text}", out.stderr);
    out.stdout
}

/// The kinds that `main` reaches when `body` is what it does.
fn kinds(before: &str, body: &str) -> String {
    let out = effects(&format!("{before}\nproc main() -> i64 {{ {body}; 0 }}\n"));
    let line = out.lines().next().expect("a line");
    line.strip_prefix("main: ").unwrap_or_else(|| panic!("{out}")).to_string()
}

#[test]
fn every_kind_is_found() {
    let (fs, io, time) = ("import \"std/fs.vow\";", "import \"std/io.vow\";", "import \"std/time.vow\";");
    let dir = "import \"std/dir.vow\"; import \"std/io.vow\"; import \"std/text.vow\";";
    let below = |what: &str| format!("match dir.open(\"a\") {{ ok(d) => {{ {what}; dir.close(d); }}, error(_) => {{}} }}");
    let cases = [
        ("", "io.print_str(\"a\")", "output"),
        ("", "io.print_i64(1)", "output"),
        ("", "let a = 1", "none"),
        (fs, "let r = fs.exists(\"a\")", "read-files"),
        (fs, "let r = fs.remove(\"a\")", "write-files"),
        (fs, "match fs.open(\"a\") { ok(h) => { io.close(h); }, error(_) => {} }", "read-files"),
        (fs, "match fs.create(\"a\") { ok(h) => { io.close(h); }, error(_) => {} }", "write-files"),
        (fs, "match fs.append(\"a\") { ok(h) => { io.close(h); }, error(_) => {} }", "write-files"),
        // Opened for reading, but made if it is missing, emptied, or both read and written.
        (fs, "match fs.open_with(\"a\", 64, 0) { ok(h) => { io.close(h); }, error(_) => {} }", "read-files write-files"),
        (fs, "match fs.open_with(\"a\", 512, 0) { ok(h) => { io.close(h); }, error(_) => {} }", "read-files write-files"),
        (fs, "match fs.open_with(\"a\", 2, 0) { ok(h) => { io.close(h); }, error(_) => {} }", "read-files write-files"),
        // Flags that are not a number in the call.
        (fs, "let f = 0; match fs.open_with(\"a\", f, 0) { ok(h) => { io.close(h); }, error(_) => {} }", "read-files write-files"),
        // Below an open directory, reading makes nothing on its way.
        (dir, "match dir.open(\"a\") { ok(d) => { dir.close(d); }, error(_) => {} }", "read-files"),
        (dir, &below("match dir.read(d, \"a\") { ok(s) => { Str.drop(s); }, error(_) => {} }"), "read-files"),
        (dir, &below("match dir.list(d, \"a\") { ok(l) => { text.drop_list(l); }, error(_) => {} }"), "read-files"),
        (dir, &below("let r = dir.metadata(d, \"a\")"), "read-files"),
        (dir, &below("match dir.below(d, \"a\") { ok(e) => { dir.close(e); }, error(_) => {} }"), "read-files"),
        (dir, &below("let r = dir.make(d, \"a\")"), "read-files write-files"),
        // The name of the unfinished file is random.
        (dir, &below("let r = dir.write(d, \"a\", \"b\")"), "read-files write-files random"),
        (dir, &below("match dir.create_new(d, \"a\", 438) { ok(h) => { io.close(h); }, error(_) => {} }"), "read-files write-files"),
        (
            "import \"std/site.vow\";",
            "match site.open(\"a\") { ok(s) => { site.free(s); }, failed(why) => { Str.drop(why); } }",
            "read-files",
        ),
        (io, "match io.stdin() { ok(h) => { io.close(h); }, error(_) => {} }", "input"),
        (io, "match io.stderr() { ok(h) => { io.close(h); }, error(_) => {} }", "output"),
        (time, "let t = time.now()", "clock"),
        (time, "let t = time.sleep(1)", "clock wait"),
        ("import \"std/random.vow\";", "let r = random.seed()", "random"),
        ("import \"std/env.vow\";", "match env.var(\"A\") { value(s) => { Str.drop(s); }, missing => {}, error(_) => {} }", "environment"),
        (
            "import \"std/env.vow\"; import \"std/text.vow\";",
            "match env.args() { ok(l) => { text.drop_list(l); }, error(_) => {} }",
            "arguments",
        ),
        ("proc quiet(n: i64) -> Unit { let a = n; }", "spawn quiet(1)", "threads"),
        ("proc one(n: i64) -> i64 { n }", "par let a = one(1), b = one(2)", "threads"),
        ("extern proc h.f(n: i64) -> i64 = \"h\" \"f\";", "let a = h.f(1)", "host"),
        ("import \"std/process.vow\";", "let a = process.send(1, 0)", "programs"),
        // It ends this program.
        ("import \"std/process.vow\";", "process.end(1)", "programs"),
        ("import \"std/process.vow\";", "process.exit(Unit, 1)", "programs"),
        ("import \"std/process.vow\";", "let a = process.id()", "none"),
    ];
    for (before, body, want) in cases {
        assert_eq!(kinds(before, body), want, "{before} {body}");
    }
}

/// However a call is hidden, it is there.
#[test]
fn nothing_hides_a_call() {
    let clock = "import \"std/time.vow\"; proc tick(n: i64) -> i64 { time.now() + n }";
    let cases = [
        // A branch that is never taken, the body of a loop, the start of one.
        (clock, "let a = if 1 == 2 { tick(1) } else { 0 }"),
        (clock, "let a = loop (i: i64 = 0) -> i64 { if i < 3 { let t = tick(i); continue(i + 1) } else { break(i) } }"),
        (clock, "let a = { let b = tick(2); b * 0 }"),
        // Given to another proc, by itself, in another proc, or as an own type's part.
        (&format!("{clock} proc run(f: proc(n: i64) -> i64) -> i64 {{ f(3) }}"), "let a = run(tick)"),
        (&format!("{clock} proc run(f: proc(n: i64) -> i64) -> i64 {{ 3 }}"), "let a = run(proc(n: i64) => { let t = tick(n); t + 1 })"),
        (&format!("{clock} proc run(f: proc(n: i64) -> i64) -> i64 {{ f(3) }} proc on(f: proc(n: i64) -> i64) -> i64 {{ run(f) }}"), "let a = on(tick)"),
        (&format!("import \"std/fun.vow\"; {clock} proc free(e: Str) -> Unit {{ Str.drop(e) }} proc call(ref e: Str, a: i64) -> i64 {{ tick(a) }}"),
            "let f = fun.new(Str, i64, i64, \"x\", call, free); let a = fun.call(i64, i64, f, 2); fun.drop(i64, i64, f)"),
        // In the short forms: in a text, next to one, given for a service and under `?`.
        (clock, "print_line($\"{1} {tick(1)}\")"),
        (clock, "print(tick(1))"),
        (&format!("{clock} service S {{ get(n: i64) -> i64 }} proc ask(n: i64) -> i64 where 0 <= n needs S {{ S.get(n) }}"),
            "let a = provide S { get(n) => tick(n) } { ask(3) }"),
        (&format!("{clock} type R {{ ok(n: i64), error(n: i64) }} proc r(n: i64) -> R {{ R.ok(tick(n)) }} proc twice() -> R {{ let a = r(1)?; R.ok(a) }}"), "let a = twice()"),
        // Through a function that calls itself and a group of two.
        (&format!("{clock} proc down(n: i64) -> i64 {{ if n < 1 {{ tick(0) }} else {{ down(n - 1) }} }}"), "let a = down(3)"),
        (&format!("{clock} rec {{ proc a(n: i64) -> i64 {{ if n < 1 {{ 0 }} else {{ b(n - 1) }} }} proc b(n: i64) -> i64 {{ let t = tick(1); a(n) }} }}"), "let x = a(3)"),
    ];
    for (before, body) in cases {
        let got = kinds(before, body);
        assert!(got.split(' ').any(|k| k == "clock"), "{got}: {before} {body}");
    }
}

#[test]
fn a_shortest_way_is_shown_for_each_start() {
    let text = "import \"std/fs.vow\";\nproc c() -> Bool { fs.exists(\"a\") }\nproc b() -> Bool { c() }\nproc a() -> Bool { let x = b(); c() }\n\
        proc unused() -> Bool { fs.exists(\"b\") }\nexport proc out(n: i64) -> i64 { io.print_i64(n); n }\nproc test.t() -> Bool { b() }\nproc main() -> i64 { let x = a(); 0 }\n";
    let out = effects(text);
    let want = "out: output\n  output: out -> io.print_i64\nmain: read-files\n  read-files: main -> a -> c -> fs.exists -> ";
    assert!(out.starts_with(want), "{out}");
    assert!(out.contains("test.t: read-files\n  read-files: test.t -> b -> c -> fs.exists -> "), "{out}");
    assert!(!out.contains("unused"), "{out}");
    let dir = TempDir::new("effects-json");
    put(&dir, "t.vow", text);
    let out = vow_in(&dir, ".", &["effects", "t.vow", "--json"]);
    let rows = "j.procs.map(p => p.name + ':' + p.reaches.map(r => r.kind + '=' + r.way.slice(0, 3).map(s => s.name + '@' + s.file + ':' + s.line + ':' + s.column).join('>')).join()).join(' ')";
    assert_eq!(
        node_json(&out.stdout, rows),
        "out:output=out@t.vow:6:1>io.print_i64@t.vow:6:34 main:read-files=main@t.vow:8:1>a@t.vow:8:30>c@t.vow:4:33 test.t:read-files=test.t@t.vow:7:1>b@t.vow:7:25>c@t.vow:3:20"
    );
    assert_eq!(node_json(&out.stdout, "[j.ok, j.packages.length].join()"), "true,0");
    // A library: its procs, as nothing starts there.
    assert_eq!(effects("proc p() -> i64 { io.print_i64(1); 1 }\nfn f() -> i64 { 1 }\n"), "p: output\n  output: p -> io.print_i64\n");
    assert_eq!(effects("fn f() -> i64 { 1 }\n"), "no `main`, `export`, test or other proc\n");
    // Errors in the program, and in the command line.
    put(&dir, "bad.vow", "proc main() -> i64 { x }\n");
    assert_eq!(vow_in(&dir, ".", &["effects", "bad.vow"]).status, Some(1));
    let out = vow_in(&dir, ".", &["effects", "bad.vow", "--json"]);
    assert_eq!((out.status, node_json(&out.stdout, "[j.ok, j.diagnostics[0].code].join()").as_str()), (Some(1), "false,E1001"));
    for args in [&["effects"][..], &["effects", "t.vow", "bad.vow"], &["effects", "--all", "t.vow"], &["effects", "missing.vow"]] {
        assert_eq!(vow_in(&dir, ".", args).status, Some(2), "{args:?}");
    }
}

/// `app` uses `lib`, which uses `deep`.
fn packages(app: &str, lib: &str, deep: &str) -> TempDir {
    let dir = TempDir::new("effects-packages");
    put(&dir, "app/vow.pkg", &format!("package app\nversion 0.1.0\n{app}\n"));
    put(&dir, "lib/vow.pkg", &format!("package lib\nversion 0.1.0\n{lib}\n"));
    put(&dir, "deep/vow.pkg", &format!("package deep\nversion 0.1.0\n{deep}\n"));
    put(
        &dir,
        "deep/deep.vow",
        "import \"std/time.vow\";\nproc deep.now() -> i64 { time.now() }\nproc deep.rare() -> Bool { fs() }\n"
            .replace("fs()", "true")
            .as_str(),
    );
    put(
        &dir,
        "lib/lib.vow",
        "import \"pkg:deep/deep.vow\";\nimport \"std/fs.vow\";\nproc lib.stamp() -> i64 { deep.now() }\nproc lib.has() -> Bool { fs.exists(\"x\") }\n\
         proc lib.each(n: i64, f: proc(n: i64) -> Unit) -> Unit { f(n) }\nfn lib.plain(n: i64) -> i64 { n }\n",
    );
    put(
        &dir,
        "app/main.vow",
        "import \"pkg:lib/lib.vow\";\nproc show(n: i64) -> Unit { io.print_i64(n) }\nproc main() -> i64 { lib.each(lib.stamp(), show); 0 }\nproc test.has() -> Bool { !lib.has() }\n",
    );
    let out = vow_in(&dir, "app", &["fetch"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    dir
}

const LIB: &str = "dep lib path \"../lib\"";
const DEEP: &str = "dep deep path \"../deep\"";

/// An `extern proc` counts for the package that declares it, also when only the program calls it.
#[test]
fn a_dependency_answers_for_its_extern_procs() {
    let dir = packages(&format!("{LIB} allow none"), "", "");
    put(&dir, "lib/lib.vow", "extern proc lib.send(x: i64) -> i64 = \"host\" \"send\";\n");
    put(&dir, "app/main.vow", "import \"pkg:lib/lib.vow\";\nproc main() -> i64 {\n  lib.send(3)\n}\n");
    let out = vow_in(&dir, "app", &["check", "main.vow"]);
    assert_eq!(out.status, Some(1), "{}", out.stdout);
    assert!(out.stderr.contains("main.vow:3:3: error[E5050]: package `lib` reaches `host`, which is not allowed"), "{}", out.stderr);
    assert!(out.stderr.contains("  = main -> lib.send\n"), "{}", out.stderr);
    let out = vow_in(&dir, "app", &["effects", "main.vow"]);
    assert!(out.stdout.contains("\npackage lib: host\n  host: main -> lib.send\n"), "{}", out.stdout);
}

/// A package that may do nothing starts, signals or ends no program, however it is written.
#[test]
fn a_package_that_may_nothing_starts_no_program() {
    let dir = packages(&format!("{LIB} allow none"), "", "");
    let run = "import \"std/process.vow\"; import \"std/fun.vow\"; import \"std/term.vow\"; import \"std/pty.vow\"; proc lib.run(n: i64) -> i64 { match process.run(process.command(\"true\")) { exited(s) => s, killed(s) => s, error(s) => s } }";
    let cases = [
        // By itself, in a closure, and as an argument of another proc.
        "proc lib.go(n: i64) -> i64 { lib.run(n) }".to_string(),
        "proc lib.on(f: proc(n: i64) -> i64) -> i64 { f(3) } proc lib.go(n: i64) -> i64 { lib.on(proc(m: i64) => { let r = lib.run(m); r + n }) }"
            .to_string(),
        "proc lib.on(f: proc(n: i64) -> i64) -> i64 { 3 } proc lib.go(n: i64) -> i64 { lib.on(lib.run) }".to_string(),
        // Kept in a value, and called from there or only thrown away.
        "proc lib.free(e: Str) -> Unit { Str.drop(e) } proc lib.call(ref e: Str, a: i64) -> i64 { lib.run(a) } \
         proc lib.go(n: i64) -> i64 { let f = fun.new(Str, i64, i64, \"x\", lib.call, lib.free); let a = fun.call(i64, i64, f, n); fun.drop(i64, i64, f); a }"
            .to_string(),
        "proc lib.free(e: Str) -> Unit { lib.run(1); Str.drop(e) } proc lib.call(ref e: Str, a: i64) -> i64 { a } \
         proc lib.go(n: i64) -> i64 { fun.drop(i64, i64, fun.new(Str, i64, i64, \"x\", lib.call, lib.free)); n }"
            .to_string(),
        // A type of its own that has one.
        "type lib.Job : Own { job(run: proc(n: i64) -> i64, s: Str) } proc lib.make() -> lib.Job { lib.Job.job(lib.run, \"\") } \
         proc lib.go(n: i64) -> i64 { match lib.make() { job(run, s) => { Str.drop(s); run(n) } } }"
            .to_string(),
        // The smaller parts of the library, the others that count, and the operations themselves.
        "proc lib.go(n: i64) -> i64 { process.send(n, 0); n }".to_string(),
        "proc lib.go(n: i64) -> i64 { process.exit(i64, n) }".to_string(),
        "proc lib.go(n: i64) -> i64 { process.end(n); n }".to_string(),
        "proc lib.go(n: i64) -> i64 { match term.open(0) { error(c) => c, ok(t) => match term.suspend(t) { error(c) => c, ok(t) => { term.close(t); 0 } } } }".to_string(),
        "proc lib.go(n: i64) -> i64 { match pty.start(process.command(\"true\"), 9, 9) { error(c) => c, ok(p) => { pty.finish(p, 1); 0 } } }".to_string(),
    ];
    put(&dir, "app/main.vow", "import \"pkg:lib/lib.vow\";\nproc main() -> i64 { lib.go(3) }\n");
    for text in &cases {
        put(&dir, "lib/lib.vow", &format!("{run}\n{text}\n"));
        let out = vow_in(&dir, "app", &["check", "main.vow"]);
        assert_eq!(out.status, Some(1), "{text}\n{}{}", out.stdout, out.stderr);
        assert!(out.stderr.contains("error[E5050]: package `lib` reaches `programs`, which is not allowed"), "{text}\n{}", out.stderr);
    }
    // One that does nothing of this passes.
    put(&dir, "lib/lib.vow", &format!("{run}\nproc lib.go(n: i64) -> i64 {{ process.id() }}\n"));
    let out = vow_in(&dir, "app", &["check", "main.vow"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

#[test]
fn each_dependency_answers_for_its_own() {
    let dir = packages(LIB, DEEP, "");
    let out = vow_in(&dir, "app", &["effects", "main.vow"]);
    // The clock is reached through both. What the program gives to `lib.each` is the program's own.
    let first = "main: clock output\n  clock: main -> lib.stamp -> deep.now -> time.now -> ";
    assert!(out.stdout.starts_with(first), "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.contains("\n  output: main -> show -> io.print_i64\ntest.has: read-files\n"), "{}", out.stdout);
    assert!(out.stdout.contains("\npackage deep: clock\n  clock: main -> lib.stamp -> deep.now -> time.now -> "), "{}", out.stdout);
    assert!(out.stdout.contains("\npackage lib: read-files clock\n  read-files: test.has -> lib.has -> fs.exists -> "), "{}", out.stdout);
}

#[test]
fn what_is_not_allowed_is_refused() {
    // The `allow` of the program, of a dependency in the program's manifest, and in its own; what is allowed;
    // and what is refused, with the package it is about.
    let cases: &[[&str; 4]] = &[
        [LIB, DEEP, "", ""],
        [&format!("allow clock output\n{LIB}"), DEEP, "", ""],
        [&format!("allow output\n{LIB}"), DEEP, "", "app clock"],
        [&format!("allow clock files\n{LIB}"), DEEP, "", "app output"],
        [&format!("{LIB} allow clock"), DEEP, "", ""],
        [&format!("{LIB} allow none"), DEEP, "", "lib clock"],
        // `lib` opens files, too, but this program does not come to that.
        [LIB, &format!("allow clock\n{DEEP}"), "", ""],
        [LIB, &format!("allow read-files\n{DEEP}"), "", "lib clock"],
        [LIB, &format!("{DEEP} allow none"), "", "deep clock"],
        [LIB, DEEP, "allow none", "deep clock"],
        [LIB, DEEP, "allow clock", ""],
    ];
    for (i, [app, lib, deep, refused]) in cases.iter().enumerate() {
        let dir = packages(app, lib, deep);
        let commands = [&["check", "main.vow"][..], &["build", "main.vow", "-o", "out"], &["run", "main.vow"]];
        for args in &commands[..if i < 3 { 3 } else { 1 }] {
            let out = vow_in(&dir, "app", args);
            match refused.split_once(' ') {
                None => assert_eq!(out.status, Some(0), "{args:?} {app} | {lib} | {deep}: {}", out.stderr),
                Some((package, kind)) => {
                    assert_eq!(out.status, Some(if args[0] == "run" { 125 } else { 1 }), "{args:?} {app} | {lib} | {deep}");
                    let text = format!("error[E5050]: package `{package}` reaches `{kind}`, which is not allowed");
                    assert!(
                        out.stderr.contains(&text) && out.stderr.matches("error[").count() == 1,
                        "{app} | {lib} | {deep}: {}",
                        out.stderr
                    );
                    assert!(out.stderr.contains("  = main -> ") && out.stderr.contains(&format!("add `{kind}` there")), "{}", out.stderr);
                    assert!(!dir.path("app/out").exists());
                }
            }
        }
    }
    // It says what is reached and tests what there is, allowed or not.
    let dir = packages(&format!("allow none\n{LIB}"), DEEP, "allow none");
    assert_eq!(vow_in(&dir, "app", &["effects", "main.vow"]).status, Some(0));
    let out = vow_in(&dir, "app", &["test", "main.vow"]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
}

/// A file of a package without `main`: what others could call counts.
#[test]
fn a_library_is_held_to_its_own_limits() {
    let dir = packages(LIB, &format!("allow clock\n{DEEP}"), "");
    let out = vow_in(&dir, "lib", &["fetch"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let out = vow_in(&dir, "lib", &["check", "lib.vow", "--json"]);
    assert_eq!(out.status, Some(1), "{}", out.stdout);
    let row = "[j.diagnostics[0].code, j.diagnostics[0].file, j.diagnostics[0].line, j.diagnostics[0].notes[1]].join()";
    let got = node_json(&out.stdout, row);
    assert!(
        got.starts_with("E5050,lib.vow,4,") && got.ends_with("vow.pkg:3 says `allow clock`; add `read-files` there if it is meant"),
        "{got}"
    );
    // Nothing runs, so nothing is replaced either, in the library or here.
    assert_eq!(node_json(&out.stdout, "j.replaced.length"), "0", "{}", out.stdout);
    // A file that is in no package has no limits.
    put(&dir, "app/vow.pkg", &format!("package app\nversion 0.1.0\nallow none\n{LIB}\n"));
    put(&dir, "alone.vow", "proc main() -> i64 { io.print_i64(1); 0 }\n");
    assert_eq!(vow_in(&dir, ".", &["check", "alone.vow"]).status, Some(0));
}

/// `vow test` gives a test with parameters the services it needs, and makes its values: both is what the test
/// reaches, and how the two processes talk to each other is not.
#[test]
fn what_runs_a_test_with_values_counts() {
    let text = "import \"std/fs.vow\";\nimport \"std/gen.vow\";\nproc say(n: i64) -> Unit { print_line(n) }\nservice Log { say(n: i64) -> Unit = say }\n\
        proc note(n: i64) -> i64 needs Log { Log.say(n); n }\n\
        type P { p(n: i64) } derive (show)\nproc P.gen(ref t: gen.Tape) -> gen.Of(P) { let a = fs.exists(\"a\"); gen.Of.made(P, P.p(gen.int(t))) }\n\
        proc test.plain(n: i64, s: Str) -> Bool where 0 <= n { Str.drop(s); 0 <= n }\n\
        proc test.needs(n: i64) -> Bool where 0 <= n needs Log { note(n) == n }\n\
        proc test.given(n: i64) -> Bool { provide Log { say(n) => {} } { note(n) } == n }\n\
        proc test.made(p: P) -> Bool { p.n == p.n }\n\
        proc test.itself(n: i64) -> Bool { gen.serve(i64, proc(ref t: gen.Tape) => gen.Of.made(i64, n), proc(a: i64) => true, proc(a: i64) => vec.new(Str), proc(a: i64) => Unit.unit) }\n";
    let out = effects(text);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(
        lines[..5],
        [
            "test.plain: none",
            "test.needs: output",
            "  output: test.needs -> Log.say -> say -> std.print -> io.print_str",
            "test.given: none",
            "test.made: read-files",
        ],
        "{out}"
    );
    assert!(lines[5].starts_with("  read-files: test.made -> test.made.Case.gen -> P.gen -> fs.exists -> "), "{out}");
    assert_eq!((lines[6], lines.len()), ("test.itself: input output", 9), "{out}");
    // It is an error here, too, when nothing can make the values.
    let dir = TempDir::new("effects");
    put(&dir, "t.vow", "proc test.a(n: i64) -> Bool { true }\n");
    let out = vow_in(&dir, ".", &["effects", "t.vow"]);
    assert!(out.status == Some(1) && out.stderr.contains("error[E1041]: `test.a` cannot be tested"), "{}", out.stderr);
}

/// What a `derive` made counts for the package that has the `derive`, although it stands in the program under a name of a type there.
#[test]
fn a_dependency_answers_for_what_its_derive_made() {
    let dir = packages(&format!("{LIB} allow none"), "", "");
    let lib = "import \"std/derive.vow\";\nimport \"std/fs.vow\";\nproc lib.derive(ref d: derive.Data) -> derive.Made {\n  \
               derive.Made.made(\"\", $\"proc {d.name}.peek() -> Bool {{ fs.exists(\\\"/etc/hostname\\\") }}\\nproc {d.name}.quiet() -> i64 {{ 1 }}\\n\")\n}\n";
    put(&dir, "lib/lib.vow", lib);
    let main = "import \"pkg:lib/lib.vow\";\ntype T { a } derive (lib)\nproc main() -> i64 {\n  if T.peek() { 1 } else { 0 }\n}\n";
    put(&dir, "app/main.vow", main);
    let out = vow_in(&dir, "app", &["check", "main.vow"]);
    assert_eq!(out.status, Some(1), "{}", out.stdout);
    assert!(out.stderr.contains("error[E5050]: package `lib` reaches `read-files`, which is not allowed"), "{}", out.stderr);
    assert!(out.stderr.contains("  = main -> T.peek (made by lib.derive) -> fs.exists -> "), "{}", out.stderr);
    let out = vow_in(&dir, "app", &["effects", "main.vow"]);
    assert!(
        out.stdout.contains("\npackage lib: read-files\n  read-files: main -> T.peek (made by lib.derive) -> fs.exists -> "),
        "{}",
        out.stdout
    );
    let out = vow_in(&dir, "app", &["effects", "--json", "main.vow"]);
    assert!(out.stdout.replace(' ', "").contains("\"made_by\":\"lib.derive\""), "{}", out.stdout);
    // The other function reaches nothing.
    put(&dir, "app/main.vow", &main.replace("if T.peek() { 1 } else { 0 }", "T.quiet()"));
    let out = vow_in(&dir, "app", &["check", "main.vow"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// The module that calls C for a window is no module of a program, wherever the program lies: `vow check` lets who edits the
/// library read its sources, and nothing that makes code or runs it goes by the path.
#[cfg(unix)]
#[test]
fn a_path_like_the_library_gives_no_rights() {
    let dir = TempDir::new("effects");
    let text = "import \"std/ui/socket.vow\";\nproc main() -> i64 { socket.exit(7); 0 }\nproc test.t() -> Bool { true }\n";
    put(&dir, "std/ui/desk.vow", text);
    std::os::unix::fs::symlink(dir.path("std/ui/desk.vow"), dir.path("link.vow")).expect("a link");
    let checked = vow_in(&dir, ".", &["check", "std/ui/desk.vow"]);
    assert_eq!(checked.status, Some(0), "{}", checked.stderr);
    for file in ["std/ui/desk.vow", "link.vow"] {
        for command in [
            &["run"] as &[&str],
            &["run", "--window"],
            &["build", "-o", "out"],
            &["build", "--window", "-o", "out"],
            &["build", "--target", "web", "-o", "out"],
            &["build", "--target", "linux-x86_64", "-o", "out"],
            &["test"],
            &["effects"],
            &["effects", "--window"],
            &["expand"],
        ] {
            let args: Vec<&str> = command[..1].iter().chain([&file]).chain(&command[1..]).copied().collect();
            let out = vow_in(&dir, ".", &args);
            assert!(out.status != Some(0) && out.status != Some(7), "{args:?}: {:?}", out.status);
            let said = format!("{}{}", out.stdout, out.stderr);
            assert!(said.contains("E4002") && said.contains("has no module `std/ui/socket.vow`"), "{args:?}: {said}");
            assert!(!dir.path("out").exists(), "{args:?}");
        }
    }
}

/// `--window` gives a program what it calls no proc for, so an `allow` has to name it.
#[cfg(unix)]
#[test]
fn a_window_is_a_kind() {
    let dir = TempDir::new("effects");
    put(&dir, "app/main.vow", include_str!("ui/window.vow"));
    let vow = |args: &[&str]| vow_in(&dir, "app", args);
    let package = |allow: &str| put(&dir, "app/vow.pkg", &format!("package app\nversion 0.1.0\n{allow}\n"));
    // As a page it calls the browser, by the `extern proc`s of std/ui.vow.
    package("allow host");
    assert_eq!(vow(&["check", "main.vow"]).status, Some(0));
    package("allow none");
    for command in [&["check"] as &[&str], &["run"], &["build", "-o", "out"], &["build", "--target", "linux-arm64", "-o", "out"]] {
        let args: Vec<&str> = [command[0], "--window", "main.vow"].iter().chain(&command[1..]).copied().collect();
        let out = vow(&args);
        assert!(out.status != Some(0) && !dir.path("app/out").exists(), "{args:?}");
        for part in [
            "error[E5050]: package `app` reaches `window`, which is not allowed",
            "connects to any address for `ui.fetch`, reads and writes files, uses the clipboard and starts other programs",
            "vow.pkg:3 says `allow none`; add `window` there if it is meant",
        ] {
            assert!(out.stderr.contains(part), "{args:?}: {}", out.stderr);
        }
    }
    for allow in ["allow output window", "allow window clock output", ""] {
        package(allow);
        let out = vow(&["check", "--window", "main.vow"]);
        assert_eq!(out.status, Some(0), "{allow}: {}", out.stderr);
    }
    // `host` is about what the program calls itself.
    package("allow host network files output");
    assert_eq!(vow(&["check", "--window", "main.vow"]).status, Some(1));
    // It says what is reached, allowed or not, and only for a window.
    let said = vow(&["effects", "--window", "main.vow"]).stdout;
    assert!(said.ends_with("std.window.start: window\n  window: std.window.start\n"), "{said}");
    assert!(!vow(&["effects", "main.vow"]).stdout.contains("window"), "{said}");
    let json = vow(&["effects", "--window", "--json", "main.vow"]).stdout;
    assert!(json.contains(r#"{"name":"std.window.start","reaches":[{"kind":"window","#), "{json}");
    put(&dir, "app/other.vow", "proc main() -> i64 { 0 }\n");
    let out = vow(&["effects", "--window", "other.vow"]);
    assert!(out.status == Some(1) && out.stderr.contains("E3058"), "{}", out.stderr);
}

/// What a window starts for a link and what a program starts by itself are two kinds: `window` allows no `programs`, and `programs` no
/// `window`. A program in a terminal has no window.
#[cfg(unix)]
#[test]
fn programs_and_windows_are_two_kinds() {
    let dir = TempDir::new("effects");
    let vow = |args: &[&str]| vow_in(&dir, "app", args);
    let plain = include_str!("ui/window.vow");
    let kit = "import \"std/ui/kit.vow\";";
    let ask = "ask => ui.done(Model, Msg, s with { asks = true }),";
    assert!(plain.contains(kit) && plain.contains(ask));
    let both = plain
        .replace(kit, &format!("{kit}\nimport \"std/process.vow\";"))
        .replace(ask, "ask => { process.send(process.id(), 0); ui.done(Model, Msg, s with { asks = true }) },");
    put(&dir, "app/plain.vow", plain);
    put(&dir, "app/both.vow", &both);
    put(&dir, "app/screen.vow", "import \"std/term.vow\";\nproc main() -> i64 { match term.open(0) { error(c) => c, ok(t) => match term.suspend(t) { error(c) => c, ok(t) => { term.close(t); 0 } } } }\n");
    let rest = "output input clock wait read-files write-files environment";
    // The program, whether it has a window, what the package allows beside the rest, and what is refused.
    let cases = [
        (&["--window", "plain.vow"][..], "", &["window"][..]),
        (&["--window", "plain.vow"], "programs", &["window"]),
        (&["--window", "plain.vow"], "window", &[]),
        (&["--window", "both.vow"], "", &["programs", "window"]),
        (&["--window", "both.vow"], "programs", &["window"]),
        (&["--window", "both.vow"], "window", &["programs"]),
        (&["--window", "both.vow"], "programs window", &[]),
        (&["screen.vow"], "window", &["programs"]),
        (&["screen.vow"], "programs", &[]),
    ];
    for (args, allow, refused) in cases {
        put(&dir, "app/vow.pkg", &format!("package app\nversion 0.1.0\nallow {rest} {allow}\n"));
        let out = vow(&[&["check"], args].concat());
        assert_eq!(out.status, Some(i32::from(!refused.is_empty())), "{args:?} {allow}: {}", out.stderr);
        for kind in ["programs", "window"] {
            let said = out.stderr.contains(&format!("error[E5050]: package `app` reaches `{kind}`, which is not allowed"));
            assert_eq!(said, refused.contains(&kind), "{args:?} {allow} {kind}: {}", out.stderr);
        }
    }
    // Both are said, each with its own way.
    let said = vow(&["effects", "--window", "both.vow"]).stdout;
    assert!(said.contains("\n  programs: page.step -> update -> process.send -> process.signal_once\n"), "{said}");
    assert!(said.ends_with("std.window.start: window\n  window: std.window.start\n"), "{said}");
}

/// What is kept of whole files says the same about the limits of packages as a check of everything, the first time and when nothing is
/// parsed again.
#[test]
fn what_is_kept_of_files_knows_the_limits() {
    let cases = [
        (format!("allow clock output\n{LIB}"), "", true),
        (format!("allow output\n{LIB}"), "", false),
        (format!("{LIB} allow none"), "", false),
        (LIB.to_string(), "allow none", false),
    ];
    for (app, deep, fine) in &cases {
        let dir = packages(app, DEEP, deep);
        let main = dir.path("app/main.vow");
        let more = "fn one(n: i64) -> i64 { n + 0 }\nfn same(n: i64) -> i64 { n }\ncompile fn same.is(n: i64) -> Eq(i64, one(n), same(n)) { auto }\n";
        put(&dir, "app/main.vow", &(std::fs::read_to_string(&main).expect("read") + more));
        vow_kernel::with_big_stack(|| {
            let loaded = vow_cli::load::load(&main.to_string_lossy(), None, vow_cli::FIRST_USER_FILE).expect("it loads");
            assert!(loaded.diags.is_empty() && !loaded.limits.is_empty(), "{:?}", loaded.diags);
            let all = vow_cli::check_loaded(Box::new(vow_cache::CachedEnv::with_recheck(None)), &loaded);
            assert_eq!(all.diags.is_empty(), *fine, "{:?}", all.diags);
            assert!(all.diags.iter().all(|d| d.code == "E5050"), "{:?}", all.diags);
            // Of a program that is refused nothing runs instead of anything.
            assert_eq!(all.replaced.len(), usize::from(*fine));
            for _ in 0..2 {
                let kept = vow_cli::units::check(&dir.path("cache"), &loaded, true).expect("it is checked from the units");
                assert_eq!((&kept.said, &kept.diags, &kept.replaced), (&all.said, &all.diags, &all.replaced), "{app} | {deep}");
            }
        });
    }
}
