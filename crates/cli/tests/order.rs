//! Locks in an order (`std/order.vow`, docs/THREADS.md 4), attacks on it, and `vow check --waits`.

mod common;
use common::*;

use vow_lsp::json::parse;

fn on(text: &str, args: &[&str]) -> Out {
    let dir = TempDir::new("order");
    let file = dir.path("t.vow");
    std::fs::write(&file, text).unwrap();
    let file = file.to_str().unwrap();
    vow(&[&args[..1], &[file], &args[1..]].concat())
}

/// `more` between a proc that takes a lock of the level 1 and a `main` that calls `go` with one.
fn program(more: &str) -> String {
    format!(
        r#"import "std/order.vow"; import "std/task.vow"; import "std/fun.vow"; import "std/shared.vow"; import "std/chan.vow"; import "std/vec.vow";
proc take(ref a: order.Lock(i64, 1)) -> i64 {{
  order.run(0, proc(u, turn) => order.use(turn, a, 0, proc(x, u, turn) => order.Did.did(x + 1, x, turn)))
}}
{more}
proc main() -> i64 {{
  let a: order.Lock(i64, 1) = order.new(5);
  let r = go(a);
  io.print_i64(r);
  order.drop(a, proc(n) => {{ io.print_i64(n) }});
  0
}}
"#
    )
}

/// `go`, which has the lock while `body` runs; `body` binds `r`.
fn holding(body: &str) -> String {
    program(&format!(
        "proc go(ref a: order.Lock(i64, 1)) -> i64 {{
  order.run(0, proc(u, turn) => order.use(turn, a, 0, proc(x, u, turn) => {{ {body} order.Did.did(x, r, turn) }}))
}}"
    ))
}

fn refused(text: &str, code: &str) -> String {
    let out = on(text, &["check"]);
    assert_eq!(out.status, Some(1), "{text}\n{}{}", out.stdout, out.stderr);
    assert!(out.stderr.contains(&format!("error[{code}]")), "expected {code} for\n{text}\n{}", out.stderr);
    out.stderr
}

#[test]
fn locks_that_are_taken_in_order_run() {
    let text = r#"import "std/order.vow";
import "std/task.vow";

proc add(ref l: order.Row(i64, 3, 4), i: i64, j: i64) where 0 <= i, i < j, j < 4 {
  order.run(0, proc(u, turn) => order.use_at(turn, l, i, 0, proc(x, u, turn) => {
    let back(u, turn) = order.use_at(turn, l, j, 0, proc(y, u, turn) => order.Did.did(y + 1, 0, turn));
    order.Did.did(x + 1, u, turn)
  }));
  Unit.unit
}

// Both halves have a turn above the lock that is held.
proc deep(ref a: order.Lock(i64, 1), ref b: order.Lock(i64, 2), ref c: order.Lock(i64, 2)) -> i64 {
  order.run(0, proc(u, turn) => order.use(turn, a, 0, proc(x, u, turn) => {
    let back(both, turn) = order.both(
      turn, 10, 20,
      proc(n, turn) => order.use(turn, b, n, proc(y, n, turn) => order.Did.did(y + n, y, turn)),
      proc(n, turn) => order.use(turn, c, n, proc(y, n, turn) => order.Did.did(y + n, y, turn))
    );
    let two(p, q) = both;
    order.Did.did(x + 1, p + q, turn)
  }))
}

// Has its own handle, and takes its turn while the one that started it still has the lock.
proc later(ghost n: i64, l: order.Lock(i64, n)) where 0 <= n, n < 100 {
  order.run(0, proc(u, turn) => order.use(turn, l, 0, proc(x, u, turn) => order.Did.did(x + 1, 0, turn)));
  order.drop(l, proc(x) => Unit.unit)
}

proc main() -> i64 {
  let l: order.Row(i64, 3, 4) = order.row(4, proc(i) => i);
  let m = order.clone_row(l);
  task.start(4, proc(k) => for n in 0..500 {
    add(l, 0, 3);
    add(m, 1, 2);
    add(l, 0, 1);
    add(m, 2, 3)
  });
  order.drop_row(m, proc(x) => { io.print_i64(0 - 1) });
  order.drop_row(l, proc(x) => { io.print_i64(x) });
  let a: order.Lock(i64, 1) = order.new(0);
  let b: order.Lock(i64, 2) = order.new(1);
  let c: order.Lock(i64, 2) = order.new(2);
  io.print_i64(deep(a, b, c) + deep(a, b, c));
  order.run(0, proc(u, turn) => order.use(turn, a, 0, proc(x, u, turn) => {
    spawn later(1, order.clone(a));
    order.Did.did(x, 0, turn)
  }));
  order.drop(a, proc(x) => Unit.unit);
  order.drop(b, proc(x) => { io.print_i64(x) });
  order.drop(c, proc(x) => { io.print_i64(x) });
  0
}
"#;
    let out = on(text, &["run"]);
    assert_eq!((out.status, &*out.stdout), (Some(0), "4003\n4002\n4001\n4000\n36\n21\n42\n"), "{}", out.stderr);
    let out = on(text, &["check", "--waits"]);
    assert!(
        out.stdout.contains("no threads wait for each other in a circle there") && out.stdout.contains("not looked at: "),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

#[test]
fn the_philosophers_eat() {
    let dir = TempDir::new("philosophers");
    let (from, exe) = (root().join("examples/philosophers.vow"), dir.path("p"));
    for opt in [&[][..], &["--no-opt"]] {
        let out = vow(&[&["build", s(&from), "-o", s(&exe)][..], opt].concat());
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        let out = run_cmd(&mut std::process::Command::new(&exe), std::time::Duration::from_secs(120));
        let text = format!("5000 meals\n{}", "a fork was used 2000 times\n".repeat(5));
        assert_eq!((out.status, out.stdout), (Some(0), text), "{}", out.stderr);
    }
}

#[test]
fn another_order_does_not_compile() {
    let two = |first: &str, second: &str, levels: (&str, &str)| {
        format!(
            r#"import "std/order.vow";
proc go(ref a: order.Lock(i64, {}), ref b: order.Lock(i64, {})) -> i64 {{
  order.run(0, proc(u, turn) => order.use(turn, {first}, 0, proc(y, u, turn) => {{
    let back(r, turn) = order.use(turn, {second}, 0, proc(x, u, turn) => order.Did.did(x, y, turn));
    order.Did.did(y, r, turn)
  }}))
}}"#,
            levels.0, levels.1
        )
    };
    let ok = on(&two("a", "b", ("1", "2")), &["check"]);
    assert_eq!(ok.status, Some(0), "{}", ok.stderr);
    refused(&two("b", "a", ("1", "2")), "E2035");
    refused(&two("a", "a", ("1", "2")), "E2035");
    // Two locks of one level have no order.
    refused(&two("a", "b", ("2", "2")), "E2035");
    // Above the largest number there would be the smallest.
    refused(&two("a", "b", ("9223372036854775807", "1")), "E2035");
    refused(&two("a", "b", ("-1", "2")), "E2035");
}

#[test]
fn a_row_is_taken_upwards() {
    let row = |first: &str, i: &str, j: &str| {
        format!(
            r#"import "std/order.vow";
proc go(ref l: order.Row(i64, {first}, 9), i: i64) -> i64 where 0 <= i, i < 8 {{
  order.run(0, proc(u, turn) => order.use_at(turn, l, {i}, 0, proc(y, u, turn) => {{
    let back(r, turn) = order.use_at(turn, l, {j}, 0, proc(x, u, turn) => order.Did.did(x, y, turn));
    order.Did.did(y, r, turn)
  }}))
}}"#
        )
    };
    let ok = on(&row("0", "i", "i + 1"), &["check"]);
    assert_eq!(ok.status, Some(0), "{}", ok.stderr);
    refused(&row("0", "i + 1", "i"), "E2035");
    refused(&row("0", "i", "i"), "E2035");
    // The levels of the row would wrap.
    refused(&row("9223372036854775804", "i", "i + 1"), "E2035");
}

#[test]
fn a_turn_is_used_once() {
    let user = |more: &str| program(&format!("{more}\nproc go(ref a: order.Lock(i64, 1)) -> i64 {{ take(a) }}"));
    // The turn from outside, in the function that has the lock.
    let outer = "proc bad(ref a: order.Lock(i64, 1), turn: order.Turn(0)) -> order.Back(i64, 0) {
  order.use(turn, a, 0, proc(y, u, t) => {
    let back(r, more) = order.use(turn, a, 0, proc(x, u, t) => order.Did.did(x, y, t));
    match more { turn => order.Did.did(y, r, t) }
  })
}";
    refused(&user(outer), "E2509");
    let argument = "proc bad(ref a: order.Lock(i64, 1), turn: order.Turn(0)) -> order.Back(i64, 0) {
  order.use(turn, a, turn, proc(y, old, t) => match old { turn => order.Did.did(y, 0, t) })
}";
    refused(&user(argument), "E2502");
    // The turn for the levels above cannot be given back as the result.
    let kept = "proc bad(ref a: order.Lock(i64, 1), turn: order.Turn(0)) -> order.Back(order.Turn(2), 0) {
  order.use(turn, a, 0, proc(y, u, t) => order.Did.did(y, t, t))
}";
    refused(&user(kept), "E2502");
}

#[test]
fn a_thread_has_one_turn() {
    let ways = [
        holding("let r = take(a);"),
        holding("par let r = take(a), s = take(a);"),
        holding("task.start(3, proc(i) => { take(a); Unit.unit }); let r = 0;"),
        holding("let all = task.all(3, 3, proc(i) => take(a)); let r = vec.len(all); vec.drop(all);"),
        holding("let r = loop (i: i64 = 0) -> i64 { if i < 3 { let s = take(a); continue(i + 1) } else { break(i) } };"),
        // In a function that is passed.
        program(
            "proc hold(ref a: order.Lock(i64, 1), f: proc(n: i64) -> i64) -> i64 {
  order.run(0, proc(u, turn) => order.use(turn, a, 0, proc(x, u, turn) => { let y = f(x); order.Did.did(x, y, turn) }))
}
proc go(ref a: order.Lock(i64, 1)) -> i64 { hold(a, proc(n) => take(a)) }",
        ),
        // In a function that is stored.
        program(
            "proc go(ref a: order.Lock(i64, 1)) -> i64 {
  let f = fun.new(order.clone(a), proc(ref l, n: i64) => take(l), proc(l) => order.drop(l, proc(n) => Unit.unit));
  let r = order.run(0, proc(u, turn) => order.use(turn, a, 0, proc(x, u, turn) => { let y = fun.call(f, 0); order.Did.did(x, y, turn) }));
  fun.drop(f);
  r
}",
        ),
        // Without a lock at that moment, but with a turn that could take one.
        program(
            "proc go(ref a: order.Lock(i64, 1)) -> i64 {
  order.run(0, proc(u, turn) => { let r = take(a); order.Back.back(r, turn) })
}",
        ),
    ];
    for text in ways {
        let said = refused(&text, "E2708");
        assert!(said.contains("the way there: `order.run(") && said.contains("`take`"), "{said}");
    }
    // `build` and `run` say it, too.
    let out = on(&holding("let r = take(a);"), &["run"]);
    assert!(out.status == Some(125) && out.stderr.contains("E2708"), "{}", out.stderr);
}

/// A library for C and a module for JavaScript begin at their exports.
#[test]
fn an_export_has_one_turn_too() {
    let two = "import \"std/order.vow\";
proc one() -> i64 { order.run(0, proc(u, turn) => order.Back.back(1, turn)) }
export proc two() -> i64 { order.run(0, proc(u, turn) => { let r = one(); order.Back.back(r, turn) }) }
";
    refused(two, "E2708");
    refused(&format!("{two}proc main() -> i64 {{ 0 }}\n"), "E2708");
    // An export that cannot be built does not hide what `main` does.
    let hidden = "axiom magic: i64;\nexport proc wide() -> i64 { magic }\n";
    refused(&format!("{}{hidden}", holding("let r = take(a);")), "E2708");
}

#[test]
fn a_test_has_one_turn_too() {
    let text = holding("let r = take(a);").replace("proc main() -> i64 {", "proc test.it() -> Bool {").replace("  0\n}\n", "  true\n}\n");
    let out = on(&text, &["test"]);
    assert!(out.status == Some(1) && (out.stdout.clone() + &out.stderr).contains("E2708"), "{}{}", out.stdout, out.stderr);
}

#[test]
fn a_turn_is_not_made_by_hand() {
    let bodies = [
        "let back(r, t) = order.use(order.Turn.turn(0), a, 0, proc(x, u, turn) => order.Did.did(x, 0, turn)); match t { turn => r }",
        "let lock(c) = a; order.inside(c, 0, proc(x, u, turn: order.Turn(0)) => order.Did.did(x, 0, turn))",
        "let lock(c) = a; let b = order.Lock.lock(i64, 7, shared.clone(c)); order.drop(b, proc(n) => Unit.unit); 0",
        "let r: order.Row(i64, 5, 0) = order.Row.row(i64, 5, 0, vec.new()); order.drop_row(r, proc(n) => Unit.unit); 0",
    ];
    for body in bodies {
        refused(&program(&format!("proc go(ref a: order.Lock(i64, 1)) -> i64 {{ {body} }}")), "E2709");
    }
}

/// Neither in what a `derive` made, whose file nobody wrote, nor by a word that the library derives nothing with.
#[test]
fn a_derive_makes_no_turn() {
    let dir = TempDir::new("order-forge");
    let forge = |body: &str| {
        format!(
            "import \"std/derive.vow\"; import \"std/order.vow\"; import \"std/shared.vow\";\n\
             proc forge.derive(ref d: derive.Data) -> derive.Made {{ derive.Made.made(\"\", $\"{body}\\n\") }}\n"
        )
    };
    let main = "import \"forge.vow\"; import \"std/order.vow\";\ntype P { p(n: i64) } derive (forge)\n";
    let bodies = [
        (
            "proc {d.name}.forge() -> order.Turn(0) {{ order.Turn.turn(0) }}",
            "proc go() { let t = P.forge(); match t { turn => Unit.unit } }",
        ),
        // Nobody calls it.
        ("proc {d.name}.forge() -> order.Turn(0) {{ order.Turn.turn(0) }}", "proc go() {}"),
        ("proc {d.name}.forge() -> order.Lock(i64, 7) {{ order.Lock.lock(i64, 7, shared.new(5)) }}", "proc go() {}"),
    ];
    let file = dir.path("main.vow");
    let file = file.to_str().unwrap();
    for (body, go) in bodies {
        std::fs::write(dir.path("forge.vow"), forge(body)).unwrap();
        std::fs::write(dir.path("main.vow"), format!("{main}{go}\nproc main() {{ go() }}\n")).unwrap();
        let out = dir.path("built");
        let build = ["build", file, "-o", out.to_str().unwrap()];
        let commands: [&[&str]; 7] = [
            &["check", file, "--no-cache"],
            &["check", file],
            &["check", file],
            &["check", file, "--json"],
            &["check", file, "--waits"],
            &["test", file],
            &build,
        ];
        for args in commands {
            let out = vow(args);
            let said = format!("{}{}", out.stdout, out.stderr);
            assert!(out.status == Some(1) && said.contains("E2709"), "{args:?} {body}: {said}");
            assert_eq!(said.matches("E2709").count() > 0, said.contains("main.vow"), "{args:?} {said}");
        }
    }
}

/// What the library declares is known by its file. A program may use the same names for something else, and `vow check` and `vow build` say
/// the same of it.
#[test]
fn names_like_those_of_the_library() {
    let same = |text: &str, code: Option<&str>| {
        let dir = TempDir::new("order-names");
        let (file, out) = (dir.path("t.vow"), dir.path("built"));
        std::fs::write(&file, text).unwrap();
        let (file, built) = (file.to_str().unwrap(), out.to_str().unwrap());
        for args in [&["check", file][..], &["check", file], &["check", file, "--no-cache"], &["build", file, "-o", built]] {
            let out = vow(args);
            let status = i32::from(code.is_some());
            assert!(out.status == Some(status) && out.stderr.contains(code.unwrap_or("")), "{args:?} {text}\n{}{}", out.stdout, out.stderr);
        }
    };
    // A page in a window begins at a proc with this name; this program has no window.
    let twice = "import \"std/order.vow\";
proc one() -> i64 { order.run(0, proc(u, turn) => order.Back.back(1, turn)) }
proc two() -> i64 { order.run(0, proc(u, turn) => { let r = one(); order.Back.back(r, turn) }) }
";
    same(&format!("{twice}proc window.start() -> Bool {{ true }}\nproc main() -> i64 {{ two() }}"), Some("E2708"));
    same(&format!("{twice}proc window.start() -> Bool {{ two() == 1 }}\nproc main() -> i64 {{ 0 }}"), None);
    // Neither of these has to do with locks.
    let own = "proc order.inside(n: i64) -> i64 { n }
proc order.run(n: i64) -> i64 { if n < 1 { order.inside(n) } else { order.run(n - 1) } }
proc main() -> i64 { order.run(3) }";
    same(own, None);
    // The library's `order.inside` runs what its thread does with a lock. This one has none.
    let accepts = "import \"std/net.vow\";
proc order.inside(ref at: net.Listener) -> i64 { match net.accept(at) { ok(c) => { let _ = io.close(c); 1 }, error(code) => 0 } }
proc main() -> i64 {
  match net.listen(net.Address.v4(2130706433, 0)) {
    ok(at) => { let n = order.inside(at); let _ = net.close_listener(at); n },
    error(code) => 0,
  }
}";
    let out = on(accepts, &["check", "--waits"]);
    assert!(out.status == Some(0) && !out.stdout.contains("may have a lock"), "{}{}", out.stdout, out.stderr);
}

/// `vow check` says of a test what `vow test` says of it, also if there is nothing else or another test has an error that only a build
/// finds.
#[test]
fn check_looks_at_tests() {
    let one = "import \"std/order.vow\"; import \"std/fun.vow\";
proc one() -> i64 { order.run(0, proc(u, turn) => order.Back.back(1, turn)) }";
    let twice = "order.run(0, proc(u, turn) => { let r = one(); order.Back.back(r == 1, turn) })";
    let kept = "proc keep(turn: order.Turn(0)) { match turn { turn => Unit.unit } }";
    let left = "order.run(0, proc(u, turn) => { spawn keep(turn); loop () -> order.Back(Bool, 0) { continue() } })";
    for (text, code) in [
        (format!("{one}\nproc test.a() -> Bool {{ {twice} }}"), "E2708"),
        (format!("{one}\nproc test.good() -> Bool {{ one() == 1 }}\nproc test.a() -> Bool {{ {twice} }}\nproc main() {{}}"), "E2708"),
        (format!("import \"std/bench.vow\"; {one}\nbench \"a\" {{ {twice} }}"), "E2708"),
        (format!("{one}\n{kept}\nproc test.a() -> Bool {{ {left} }}"), "E2710"),
    ] {
        refused(&text, code);
    }
    for args in [&["check"][..], &["test"]] {
        let out = on(
            &format!(
                "import \"std/gen.vow\"; {one}\nproc test.good() -> Bool {{ one() == 1 }}\nproc test.also(n: i64) -> Bool {{ one() == 1 }}"
            ),
            args,
        );
        assert_eq!(out.status, Some(0), "{args:?}: {}{}", out.stdout, out.stderr);
    }
}

#[test]
fn what_has_no_order_is_listed() {
    let listed = |go: &str| {
        let out = on(&program(go), &["check", "--waits"]);
        assert_eq!(out.status, Some(0), "{go}\n{}", out.stderr);
        out.stdout.lines().filter_map(|l| l.strip_prefix("  `")).map(|l| l.rsplit("): ").next().unwrap().to_string()).collect::<Vec<_>>()
    };
    assert_eq!(listed("proc go(ref a: order.Lock(i64, 1)) -> i64 { take(a) }"), [""; 0]);
    let group =
        "proc go(ref a: order.Lock(i64, 1)) -> i64 { let v = task.all(4, 2, proc(i) => take(a)); let n = vec.len(v); vec.drop(v); n }";
    assert_eq!(listed(group), [""; 0]);
    // The cell inside of a lock.
    let cell = "proc go(ref a: order.Lock(i64, 1)) -> i64 { let lock(c) = a; shared.use(c, 0, proc(s, k) => shared.Did.did(s, s)) }";
    assert_eq!(listed(cell), ["shared.use -> shared.take_out -> chan.recv"]);
    // In a thread, in a function of a group, and through a function that is passed.
    let hidden =
        "proc wait(r: chan.Receiver(i64)) { let u = chan.recv(r); match u { got(n) => Unit.unit, closed => Unit.unit } chan.drop(r) }
proc call(f: proc(n: i64)) { f(1) }
proc go(ref a: order.Lock(i64, 1)) -> i64 {
  let ends(s, r) = chan.new(i64, 1);
  spawn wait(r);
  task.start(2, proc(i) => call(proc(n) => { chan.put(s, n); Unit.unit }));
  chan.close(s);
  1
}";
    assert_eq!(listed(hidden), ["chan.recv", "chan.put -> chan.send"]);

    let out = on(&program(cell), &["check", "--waits", "--json"]);
    let doc = parse(&out.stdout).unwrap_or_else(|e| panic!("{e:?}: {}", out.stdout));
    let waits = doc.get("waits");
    let [one] = waits.items() else { panic!("{}", out.stdout) };
    assert_eq!((one.get("name").as_str(), one.get("line").as_int()), (Some("go"), Some(5)), "{}", out.stdout);
    assert_eq!(one.get("way").items().len(), 3);
}

/// The rules are about the library and not about names.
#[test]
fn a_program_may_have_such_names_itself() {
    let text = "proc order.run(n: i64) -> i64 { if n <= 0 { 0 } else { order.run(n - 1) } }
proc main() -> i64 { order.run(3) }";
    let out = on(text, &["check", "--waits"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// C keeps `take` and calls it from another function, while the thread has its turn. Nothing between the two is written in Vow.
#[test]
fn attack_a_turn_through_c() {
    let text = holding("t.fire(); let r = 0;").replace(
        "proc go(",
        "extern \"C\" proc t.keep(f: proc(n: c.long) -> Unit) = \"test\" \"keep\";
extern \"C\" proc t.fire() = \"test\" \"fire\";
proc again(n: i64) -> Unit { let a: order.Lock(i64, 1) = order.new(n); io.print_i64(take(a)); order.drop(a, proc(n) => Unit.unit); }
proc go(",
    );
    let check = |text: &str| {
        let dir = TempDir::new("order-c");
        std::fs::write(dir.path("vow.pkg"), "package t\nversion 0.1.0\nffi\nlink test linux \"libtest.so\" macos \"libtest.dylib\"\n")
            .unwrap();
        std::fs::write(dir.path("t.vow"), text).unwrap();
        vow(&["check", dir.path("t.vow").to_str().unwrap()])
    };
    let with = text.replace("  let r = go(a);", "  t.keep(again);\n  let r = go(a);");
    assert_ne!(with, text);
    let out = check(&with);
    assert!(out.status == Some(1) && out.stderr.contains("error[E2708]") && out.stderr.contains("`take`"), "{}{}", out.stdout, out.stderr);
    // Without a proc for C there is nothing that it could call.
    let out = check(&text);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// A page has no `main` that counts: what its window calls does.
#[test]
fn a_window_is_looked_at_too() {
    let page = std::fs::read_to_string(root().join("crates/cli/tests/ui/window.vow")).unwrap();
    // There are no windows of `std/ui` on Windows yet.
    if cfg!(windows) {
        let out = on(&page, &["check", "--window", "--waits"]);
        assert!(out.status == Some(2) && out.stdout.is_empty() && out.stderr.contains("--window is for macOS and Linux"), "{}", out.stderr);
        return;
    }
    let ask = "ask => ui.done(Model, Msg, s with { asks = true }),";
    assert_eq!(page.matches(ask).count(), 1);
    // `more` has the proc that the page calls when it is asked.
    let with = |more: &str| {
        let imports = "import \"std/order.vow\"; import \"std/chan.vow\"; import \"std/fun.vow\";";
        let calls = "ask => { let _ = called(); ui.done(Model, Msg, s with { asks = true }) },";
        format!("{imports}\n{}", page.replace(ask, calls).replace("proc update(", &format!("{more}\nproc update(")))
    };
    let waits = |text: &str| on(text, &["check", "--window", "--waits"]);
    let out = waits(&page);
    assert!(out.status == Some(0) && out.stdout.contains("no threads wait"), "{}{}", out.stdout, out.stderr);
    let text = with(
        "proc called() -> i64 {
  let ends(s, r) = chan.new(i64, 1);
  chan.close(s);
  let n = match chan.recv(r) { got(n) => n, closed => 0 };
  chan.drop(r);
  n
}",
    );
    let out = waits(&text);
    assert!(
        out.status == Some(0) && out.stdout.contains("`called` ") && out.stdout.contains("chan.recv"),
        "{text}{}{}",
        out.stdout,
        out.stderr
    );
    let text = with(
        "proc one() -> i64 { order.run(0, proc(u, turn) => order.Back.back(1, turn)) }
proc called() -> i64 { order.run(0, proc(u, turn) => { let r = one(); order.Back.back(r, turn) }) }",
    );
    let out = on(&text, &["check", "--window"]);
    assert!(out.status == Some(1) && out.stderr.contains("error[E2708]"), "{text}{}{}", out.stdout, out.stderr);
    let out = on(&page.replace("proc main() {}", ""), &["check", "--waits"]);
    assert!(out.status == Some(2) && out.stderr.contains("--window --waits"), "{}{}", out.stdout, out.stderr);
}

/// Two threads, a lock of the level 1 and one of the level 2. `one` takes them in their order. `giver` has a turn, and `escape` is what it
/// does with that before it goes on for ever, without a lock.
fn escaping(more: &str, escape: &str) -> String {
    format!(
        r#"import "std/order.vow"; import "std/time.vow"; import "std/shared.vow"; import "std/chan.vow"; import "std/vec.vow"; import "std/fun.vow";
type Locks : Own {{ locks(lo: order.Lock(i64, 1), hi: order.Lock(i64, 2)) }}
proc free(l: Locks) {{
  let locks(lo, hi) = l;
  order.drop(lo, proc(n) => Unit.unit);
  order.drop(hi, proc(n) => Unit.unit)
}}
proc over(t: order.Turn(0)) {{ match t {{ turn => Unit.unit }} }}
proc two(old: order.Turn(0), l: Locks) {{
  let _ = order.run(old, proc(old, turn) => order.use(turn, l.hi, old, proc(x, old, turn) => {{
    let back(r, old) = order.use(old, l.lo, 0, proc(y, u, t) => order.Did.did(y + 1, 0, t));
    match old {{ turn => order.Did.did(x + 1, r, turn) }}
  }}));
  free(l)
}}
{more}
proc giver(l: Locks) {{
  order.run(l, proc(l, turn) => {{
    {escape}
    loop () -> order.Back(i64, 0) {{ let _ = time.sleep(1000000000); continue() }}
  }});
  Unit.unit
}}
proc one(ref l: Locks) -> i64 {{
  order.run(0, proc(u, turn) => order.use(turn, l.lo, 0, proc(x, u, turn) => {{
    let back(r, turn) = order.use(turn, l.hi, 0, proc(y, u, t) => order.Did.did(y + 1, 0, t));
    order.Did.did(x + 1, r, turn)
  }}))
}}
proc main() -> i64 {{
  let l = Locks.locks(order.new(i64, 1, 0), order.new(i64, 2, 0));
  spawn giver(Locks.locks(order.clone(l.lo), order.clone(l.hi)));
  for i in 0..100 {{ let _ = one(l); }}
  free(l);
  0
}}
"#
    )
}

/// A thread that is given the turn of another one, which never ends, could have two.
#[test]
fn a_turn_does_not_leave_its_thread() {
    let mine = "type Mine : Own { mine(turn: order.Turn(0), n: i64) }";
    let ways = [
        ("given to another thread", "", "spawn two(turn, l);"),
        // In a type of the program, in a result of the library, and through a function that is passed and has it in its environment.
        (
            "given to another thread",
            &*format!("{mine} proc open(m: Mine, l: Locks) {{ let mine(t, n) = m; two(t, l) }}"),
            "spawn open(Mine.mine(turn, 1), l);",
        ),
        (
            "given to another thread",
            "proc open(b: order.Back(i64, 0), l: Locks) { let back(n, t) = b; two(t, l) }",
            "spawn open(order.Back.back(1, turn), l);",
        ),
        // Cells, channels, lists, types that hold themselves, stored functions.
        (
            "kept",
            "proc open(c: shared.Cell(order.Turn(0)), l: Locks) { shared.drop(c, proc(t) => over(t)); free(l) }",
            "spawn open(shared.new(turn), l);",
        ),
        (
            "kept",
            "proc open(r: chan.Receiver(order.Turn(0)), l: Locks) {
  let u = chan.recv(r);
  chan.finish(r, proc(t) => over(t));
  match u { got(t) => two(t, l), closed => free(l) }
}",
            "let ends(s, r) = chan.new(order.Turn(0), 1);
    match chan.send(s, turn) { sent => Unit.unit, refused(t) => over(t) }
    chan.close(s);
    spawn open(r, l);",
        ),
        ("kept", "", "let v = vec.push(vec.new(order.Turn(0)), turn); vec.drain(v, proc(t) => over(t)); free(l);"),
        (
            "kept",
            mine,
            "let v = vec.push(vec.new(Mine), Mine.mine(turn, 1)); vec.drain(v, proc(m) => { let mine(t, n) = m; over(t) }); free(l);",
        ),
        (
            "kept",
            "type List : Own { nil, cons(turn: order.Turn(0), rest: List) }
proc end(l: List) { match l { nil => Unit.unit, cons(t, rest) => { over(t); end(rest) } } }",
            "end(List.cons(turn, List.nil)); free(l);",
        ),
        (
            "kept",
            "proc open(f: fun.Once(i64, i64), l: Locks) { let _ = fun.run(f, 1); free(l) }",
            "spawn open(fun.once(turn, proc(t: order.Turn(0), n: i64) => { over(t); n }, proc(t: order.Turn(0)) => over(t)), l);",
        ),
        // A proc for values of any type names no turn.
        (
            "kept",
            "proc keep(ghost T: Own, x: T) -> shared.Cell(T) { shared.new(x) }",
            "shared.drop(keep(turn), proc(t) => over(t)); free(l);",
        ),
    ];
    for (how, more, escape) in ways {
        let said = refused(&escaping(more, escape), "E2710");
        assert!(said.contains(&format!("`order.run` is {how}: ")), "{said}");
        // The place is in the program, not in the library.
        let place = if more.contains("(ghost T: Own") { "proc keep(" } else { "proc giver(" };
        assert!(said.contains(place), "{said}");
    }
    // The same on one thread: it calls `order.run` again.
    refused(&escaping("", "two(turn, l);"), "E2708");
}

/// What stays on the thread of the turn may be of any type, and so may what the caller waits for.
#[test]
fn a_turn_may_be_passed_on() {
    let text = r#"import "std/order.vow";
type Mine : Own { mine(turn: order.Turn(0), n: i64) }
proc open(m: Mine) -> order.Back(i64, 0) { let mine(t, n) = m; order.Back.back(n + 1, t) }
proc work(turn: order.Turn(0), n: i64) -> order.Back(i64, 0) { order.Back.back(n * 2, turn) }
proc half(n: i64) -> i64 { i64.div(n, 2) }
proc main() -> i64 {
  io.print_i64(order.run(3, proc(n, turn) => open(Mine.mine(turn, n))));
  io.print_i64(order.run(5, proc(n, turn) => {
    par let a = work(turn, n), b = half(n);
    let back(r, turn) = a;
    order.Back.back(r + b, turn)
  }));
  0
}
"#;
    for args in [&["run"][..], &["run", "--no-opt"]] {
        let out = on(text, args);
        assert_eq!((out.status, &*out.stdout), (Some(0), "4\n12\n"), "{}", out.stderr);
    }
}

/// Nobody comes to the connection who needs the lock first. A loop that asks is not seen, and the text says so.
#[test]
fn what_waits_for_something_outside_with_a_lock() {
    let text = r#"import "std/order.vow"; import "std/net.vow"; import "std/task.vow";
proc wait(ref l: order.Lock(i64, 1), ref at: net.Listener) -> i64 {
  order.run(0, proc(u, turn) => order.use(turn, l, 0, proc(x, u, turn) => {
    let n = match net.accept(at) { ok(c) => { let _ = io.close(c); 1 }, error(code) => 0 };
    order.Did.did(x, n, turn)
  }))
}
proc ask(ref l: order.Lock(i64, 1), ref s: task.Stop) -> i64 {
  order.run(0, proc(u, turn) => order.use(turn, l, 0, proc(x, u, turn) => {
    loop () -> Unit { if task.stopped(s) { break(Unit.unit) } else { continue() } };
    order.Did.did(x, 0, turn)
  }))
}
proc main() -> i64 {
  match net.listen(net.local(0)) {
    ok(at) => {
      let l: order.Lock(i64, 1) = order.new(0);
      // Without the lock that is nobody's trouble.
      match net.accept(at) { ok(c) => { let _ = io.close(c); }, error(code) => Unit.unit }
      let n = wait(l, at);
      let s = task.new();
      let m = ask(l, s);
      task.drop(s);
      order.drop(l, proc(n) => Unit.unit);
      let _ = net.close_listener(at);
      n + m
    },
    error(code) => 1,
  }
}
"#;
    let out = on(text, &["check", "--waits", "--json"]);
    let doc = parse(&out.stdout).expect("JSON");
    let [one] = doc.get("waits").items() else { panic!("{}{}", out.stdout, out.stderr) };
    assert_eq!((one.get("name").as_str(), one.get("outside").as_bool()), (Some("wait"), Some(true)), "{}", out.stdout);
    let out = on(text, &["check", "--waits"]);
    let said = "1 place waits for something outside while the thread may have a lock";
    assert!(out.stdout.contains(said) && out.stdout.contains("loops that ask again and again"), "{}", out.stdout);
}

/// The compiler makes one function of two lambdas that are the same. If one is the library's, the other is still listed.
#[test]
fn a_lambda_that_the_library_has_too() {
    use vow_cli::{check_loaded, load, new_checker, FIRST_USER_FILE};
    let all = "task.all(2, 1, proc(i) => {
    let ends(s, r) = chan.new(i64, 1);
    chan.close(s);
    let n = match chan.recv(r) { got(n) => n, closed => i };
    chan.drop(r);
    n
  })";
    let imports = "import \"std/chan.vow\"; import \"std/task.vow\"; import \"std/vec.vow\";";
    let dir = TempDir::new("order-lambda");
    std::fs::write(dir.path("a.vow"), format!("{imports}\nproc a.first() {{ vec.drop({all}) }}\n")).unwrap();
    let main = dir.path("main.vow");
    std::fs::write(&main, format!("import \"a.vow\"; {imports}\nproc main() {{ a.first(); vec.drop({all}) }}\n")).unwrap();
    let main = main.to_str().unwrap().to_string();
    vow_kernel::with_big_stack(move || {
        let checked = check_loaded(new_checker(true, false), &load::load(&main, None, FIRST_USER_FILE).expect("loads"));
        assert!(checked.ok(), "{:?}", checked.diags);
        let number = |end: &str| checked.sources.iter().position(|s| s.path.ends_with(end)).expect("a file") as u32;
        // As if `a.vow` were the library's.
        let own = std::collections::HashSet::from([number("main.vow")]);
        let waits = vow_lower::waits(vow_lower::Given { own: Some(&own), ..checked.given() }, None).expect("lowers");
        let found: Vec<(&str, u32)> = waits.iter().map(|w| (&*w.decl, w.span.file)).collect();
        assert_eq!(found, [("main", number("main.vow"))], "{waits:?}");
    });
}
