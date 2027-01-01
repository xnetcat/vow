//! Functions that are kept (docs/LANGUAGE.md 7.2, rule 9), through the command line: with the modules of the library that keep them or do not,
//! with services, and from another file. `vow check` says what `vow build` says. The rule itself is tested in `crates/recheck/tests/hidden.rs`, and
//! against what is built in `crates/lower/tests/kept.rs`.

mod common;
use common::*;

const TOOLS: &str = r#"import "std/chan.vow"; import "std/fun.vow"; import "std/shared.vow"; import "std/task.vow"; import "std/vec.vow"; import "std/order.vow"; import "lib.vow";
proc nothing(e: Unit) -> Unit { Unit.unit }
proc stored(f: proc(n: i64) -> i64) -> fun.Proc(i64, i64) { fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, n: i64) => f(n), nothing) }
proc keep(f: proc(n: i64) -> i64) -> i64 { let p = stored(f); let r = fun.call(i64, i64, p, 1); fun.drop(i64, i64, p); r }
proc calls(f: proc(n: i64) -> i64) -> i64 { f(1) }
"#;

const LIB: &str = r#"import "std/fun.vow";
proc lib.nothing(e: Unit) -> Unit { Unit.unit }
proc lib.calls(f: proc(n: i64) -> i64) -> i64 { f(1) }
proc lib.keep(f: proc(n: i64) -> i64) -> i64 {
  let p = fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, n: i64) => f(n), lib.nothing); fun.drop(i64, i64, p); 1
}
"#;

/// Whether it is wrong, what stands before `main`, and the value that `main` takes while `s` is there. `$L` borrows `s`.
const PROGRAMS: &[(bool, &str, &str)] = &[
    (true, "", "keep($L)"),
    (false, "", "calls($L)"),
    (true, "", "lib.keep($L)"),
    (false, "", "lib.calls($L)"),
    // Behind a lock, in a channel, and given to who uses it.
    (true, "proc put(f: proc(n: i64) -> i64) -> i64 { let c = shared.new(stored(f)); shared.drop(c, proc(p) => fun.drop(i64, i64, p)); 1 }\n", "put($L)"),
    (
        true,
        "proc put(f: proc(n: i64) -> i64) -> i64 {
  let ends(a, b) = chan.new(fun.Proc(i64, i64), 1); let x = chan.send(a, stored(f)); chan.close(a); chan.finish(b, proc(p) => fun.drop(i64, i64, p));
  match x { sent => 1, refused(p) => { fun.drop(i64, i64, p); 2 } }
}\n",
        "put($L)",
    ),
    (true, "proc hand(f: proc(n: i64) -> i64, k: proc(p: fun.Proc(i64, i64)) -> i64) -> i64 { k(stored(f)) }\n", "hand($L, proc(p) => { let r = fun.call(i64, i64, p, 1); fun.drop(i64, i64, p); r })"),
    // A group of threads is waited for. What one of them keeps or starts is not.
    (false, "", "{ task.start(2, proc(i: i64) => { let x = i + Str.len(s); }); 1 }"),
    (false, "", "{ let v = task.all(2, 2, proc(i: i64) => i + Str.len(s)); let n = vec.len(v); vec.drop(v); n }"),
    (true, "", "{ task.start(2, proc(i: i64) => { let x = keep($L); }); 1 }"),
    (true, "proc quiet(f: proc(n: i64) -> i64) { f(1); }\nproc go(f: proc(n: i64) -> i64) { spawn quiet(f); }\n", "{ task.start(2, proc(i: i64) => go($L)); 1 }"),
    // What a `provide` gives is there for its block.
    (true, "service Log { put(n: i64) -> i64 }\nproc use() -> i64 needs Log { keep(proc(n: i64) => Log.put(n)) }\n", "provide Log { put(n) => n + Str.len(s) } { use() }"),
    (false, "service Log { put(n: i64) -> i64 }\nproc use() -> i64 needs Log { calls(proc(n: i64) => Log.put(n)) }\n", "provide Log { put(n) => n + Str.len(s) } { use() }"),
    (false, "service Log { put(n: i64) -> i64 }\nproc use() -> i64 needs Log { keep(proc(n: i64) => Log.put(n)) }\n", "provide Log { put(n) => n } { use() }"),
    (
        true,
        "service Log { put(n: i64) -> i64 }\nproc inner() -> i64 needs Log { Log.put(1) }\nproc use() -> i64 needs Log { keep(proc(n: i64) => inner()) }\n",
        "provide Log { put(n) => n + Str.len(s) } { use() }",
    ),
    // An operation that keeps what it is given, and one that does not.
    (true, "service Reg { on(f: proc(n: i64) -> i64) -> i64 }\nproc use(ref s: Str) -> i64 needs Reg { Reg.on($L) }\n", "provide Reg { on(f) => keep(f) } { use(s) }"),
    (false, "service Reg { on(f: proc(n: i64) -> i64) -> i64 }\nproc use(ref s: Str) -> i64 needs Reg { Reg.on($L) }\n", "provide Reg { on(f) => calls(f) } { use(s) }"),
    // The body of a transaction gets what borrows and what keeps. It may not give the one to the other.
    (false, "proc with_tx(f: proc(n: i64) -> i64, body: proc(exec: proc(n: i64) -> i64, later: proc(f: proc(n: i64) -> i64) -> i64) -> i64) -> i64 { body(f, keep) }\n", "with_tx($L, proc(exec, later) => { let a = exec(1); let b = later(proc(n: i64) => n + 1); a + b })"),
    (true, "proc with_tx(f: proc(n: i64) -> i64, body: proc(exec: proc(n: i64) -> i64, later: proc(f: proc(n: i64) -> i64) -> i64) -> i64) -> i64 { body(f, keep) }\n", "with_tx($L, proc(exec, later) => later(exec))"),
    // One that only hands on what keeps.
    (false, "proc setup(run: proc(body: proc(on: proc(f: proc(n: i64) -> i64) -> i64) -> i64) -> i64, ref s: Str) -> i64 { run(proc(on) => { let a = on(proc(n: i64) => n); a + Str.len(s) }) }\n", "setup(proc(body) => body(keep), s)"),
    (true, "proc setup(run: proc(body: proc(on: proc(f: proc(n: i64) -> i64) -> i64) -> i64) -> i64, ref s: Str) -> i64 { run(proc(on) => on($L)) }\n", "setup(proc(body) => body(keep), s)"),
    // Who has a lock waits for its function. A new thread is not waited for.
    (false, "", "{ let l = order.new(i64, 1, 5); let r = order.run(0, proc(u, turn) => order.use(turn, l, 1, proc(x, by, turn) => order.Did.did(x + by + Str.len(s), 1, turn))); order.drop(l, proc(x) => Unit.unit); r }"),
    (true, "", "{ let l = order.new(i64, 1, 5); let r = order.run(0, proc(u, turn) => order.use(turn, l, 1, proc(x, by, turn) => { let k = keep($L); order.Did.did(x + by, k, turn) })); order.drop(l, proc(x) => Unit.unit); r }"),
    (false, "", r#"order.run(0, proc(u, turn) => { let opened(tx, r, turn) = order.open(order.channel(i64, value = 2, room = 1), turn, 1); let turn = order.stop(r, turn, proc(x) => Unit.unit); let turn = order.start(tx, turn, 0, proc(tx, a, turn) => { let n = Str.len("a"); order.close(tx, turn) }); order.Back.back(1, turn) })"#),
    (true, "", "order.run(0, proc(u, turn) => { let opened(tx, r, turn) = order.open(order.channel(i64, value = 2, room = 1), turn, 1); let turn = order.stop(r, turn, proc(x) => Unit.unit); let turn = order.start(tx, turn, 0, proc(tx, a, turn) => { let n = Str.len(s); order.close(tx, turn) }); order.Back.back(1, turn) })"),
    // A value with a function that `derive` frees.
    (true, "type Reg : Own { reg(p: fun.Proc(i64, i64), n: i64) } derive (free)\nproc on(r: Reg, f: proc(n: i64) -> i64) -> Reg { let reg(p, n) = r; fun.drop(i64, i64, p); Reg.reg(stored(f), n) }\n", "{ let r = on(Reg.reg(stored(proc(n: i64) => n), 1), $L); Reg.free(r); 1 }"),
];

#[test]
fn checked_as_it_is_built() {
    let dir = TempDir::new("kept");
    std::fs::write(dir.path("lib.vow"), LIB).expect("write");
    let exe = dir.path("t");
    for (i, (wrong, before, value)) in PROGRAMS.iter().enumerate() {
        let text =
            format!("{TOOLS}{before}proc main() -> i64 {{ let s = Str.concat(\"a\", \"b\"); let r = {value}; Str.drop(s); r - r }}\n");
        let text = text.replace("$L", "proc(n: i64) => n + Str.len(s)");
        let file = dir.path(&format!("t{i}.vow"));
        std::fs::write(&file, &text).expect("write");
        // Twice: what each declaration keeps comes from the cache the second time.
        for _ in 0..2 {
            let out = vow(&["check", s(&file)]);
            assert_eq!(out.stderr.contains("error[E2521]"), *wrong, "{text}\n{}", out.stderr);
            assert_eq!(out.status == Some(0), !wrong, "{text}\n{}", out.stderr);
        }
        if !wrong {
            let out = vow(&["build", s(&file), "-o", s(&exe)]);
            assert_eq!(out.status, Some(0), "{text}\n{}", out.stderr);
            assert_eq!(run_cmd(&mut std::process::Command::new(&exe), std::time::Duration::from_secs(20)).status, Some(0), "{text}");
        }
    }
}

/// The message leads to where a function is kept in the end: with the place, if that is in the file, and else with the names.
#[test]
fn it_says_where_a_function_is_kept() {
    let dir = TempDir::new("kept-where");
    std::fs::write(dir.path("lib.vow"), LIB).expect("write");
    for (call, says) in [
        ("keep", "= because: `stored` gives it to `fun.new` at 3:"),
        ("on", "= because: `stored` gives it to `fun.new` at 3:"),
        ("lib.keep", "= because: `lib.keep` gives it to `fun.new`\n"),
    ] {
        let file = dir.path("t.vow");
        let text = format!(
            "{TOOLS}proc on(f: proc(n: i64) -> i64) -> i64 {{ keep(f) }}
proc main() -> i64 {{ let s = Str.concat(\"a\", \"b\"); let r = {call}(proc(n: i64) => n + Str.len(s)); Str.drop(s); r - r }}\n"
        );
        std::fs::write(&file, text).expect("write");
        let out = vow(&["check", s(&file)]);
        assert!(out.status == Some(1) && out.stderr.contains(says), "{call}: {}", out.stderr);
    }
}

/// The lists of a package are found like those of the program.
#[test]
fn a_package_that_keeps_a_function() {
    let dir = TempDir::new("kept-package");
    for p in ["app", "keeper"] {
        std::fs::create_dir_all(dir.path(p)).expect("create");
        let needs = if p == "app" { "dep keeper path \"../keeper\"\n" } else { "" };
        std::fs::write(dir.path(&format!("{p}/vow.pkg")), format!("package {p}\nversion 0.1.0\n{needs}")).expect("write");
    }
    std::fs::write(dir.path("keeper/keep.vow"), LIB.replace("lib.", "keeper.")).expect("write");
    let mut fetch = std::process::Command::new(vow_bin());
    let out = run_cmd(fetch.arg("fetch").current_dir(dir.path("app")), std::time::Duration::from_secs(60));
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    for (call, wrong) in [("keep", true), ("calls", false)] {
        let file = dir.path(&format!("app/{call}.vow"));
        let text = format!(
            "import \"pkg:keeper/keep.vow\";
proc on(f: proc(n: i64) -> i64) -> i64 {{ keeper.{call}(f) }}
proc main() -> i64 {{ let s = Str.concat(\"a\", \"b\"); let r = on(proc(n: i64) => n + Str.len(s)); Str.drop(s); r - r }}\n"
        );
        std::fs::write(&file, text).expect("write");
        let out = vow(&["check", s(&file)]);
        assert_eq!((out.status == Some(0), out.stderr.contains("error[E2521]")), (!wrong, wrong), "{call}: {}", out.stderr);
    }
}
