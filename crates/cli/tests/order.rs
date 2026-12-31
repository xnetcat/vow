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
    // These names are the library's.
    let own = "proc order.inside(n: i64) -> i64 { n }
proc order.run(n: i64) -> i64 { if n < 1 { order.inside(n) } else { order.run(n - 1) } }
proc main() -> i64 { order.run(3) }";
    same(own, Some("E1003"));
    // The library's `order.inside` runs what its thread does with a lock. This one has none.
    let accepts = "import \"std/net.vow\";
proc inside(ref at: net.Listener) -> i64 { match net.accept(at) { ok(c) => { let _ = io.close(c); 1 }, error(code) => 0 } }
proc main() -> i64 {
  match net.listen(net.Address.v4(2130706433, 0)) {
    ok(at) => { let n = inside(at); let _ = net.close_listener(at); n },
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

/// Whatever waits is listed with a lock held: the bell of `std/watch.vow`, and a file that has another end, also in a task and when a proc of the
/// library is passed by its name.
#[test]
fn whatever_waits_for_somebody_is_listed() {
    let listed = |import: &str, before: &str, body: &str| {
        let go = format!(
            "{before}\nproc go(ref a: order.Lock(i64, 1)) -> i64 {{\n  order.run(0, proc(u, turn) => order.use(turn, a, 0, proc(x, u, turn) => {{ {body} order.Did.did(x, 0, turn) }}))\n}}"
        );
        let out = on(&format!("{import}{}", program(&go)), &["check", "--waits"]);
        assert_eq!(out.status, Some(0), "{go}\n{}", out.stderr);
        out.stdout.lines().filter_map(|l| l.strip_prefix("  `")).map(|l| l.rsplit(" -> ").next().unwrap().to_string()).collect::<Vec<_>>()
    };
    let bell = "match watch.bell() { error(c) => Unit.unit, ok(b) => { let mk(h) = b; let _ = watch.readable(h, 1000); io.close(h); } }";
    // To make a bell connects it to itself.
    assert_eq!(listed("import \"std/watch.vow\"; ", "", bell), ["net.connect_once", "net.watch_once"]);
    let open = |f: &str| format!("match {f}(\"pipe\") {{ ok(h) => {{ io.close(h); }}, error(c) => Unit.unit }}");
    let look = format!("proc look(i: i64) {{ {} }}", open("fs.open"));
    let named = format!("proc through(f: proc(ref p: Str) -> io.Open) {{ {} }}", open("f"));
    for (before, body) in [
        ("", open("fs.open")),
        (&look, "look(1);".into()),
        (&look, "task.start(2, look);".into()),
        (&look, "vec.drop(task.all(i64, 2, 0, proc(i) => { look(i); 1 }));".into()),
        (&named, "through(fs.open);".into()),
    ] {
        assert_eq!(listed("import \"std/fs.vow\"; ", before, &body), ["fs.open_once"], "{body}");
    }
    assert!(listed("", "", "print(1);").is_empty());
}

/// The rules go by the names of the library, which no program has.
#[test]
fn a_program_has_no_such_names_itself() {
    let text = "proc order.run(n: i64) -> i64 { if n <= 0 { 0 } else { order.run(n - 1) } }
proc main() -> i64 { order.run(3) }";
    let out = on(text, &["check", "--waits"]);
    assert!(out.status == Some(1) && out.stderr.contains("error[E1003]"), "{}{}", out.stdout, out.stderr);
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
    // There are no windows of `std/ui` on Windows and FreeBSD yet.
    if cfg!(any(windows, target_os = "freebsd")) {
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
import "std/arc.vow"; import "std/box.vow";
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
        // One value for several owners, and a block of its own.
        (
            "kept",
            "proc open(a: arc.Arc(order.Turn(0)), l: Locks) { arc.free(a, proc(t) => over(t)); free(l) }",
            "spawn open(arc.new(turn), l);",
        ),
        ("kept", "", "over(box.take(box.new(turn))); free(l);"),
    ];
    for (how, more, escape) in ways {
        let said = refused(&escaping(more, escape), "E2710");
        assert!(said.contains(&format!("a turn of `order.run`, or an end of a channel with one in it, is {how}: ")), "{said}");
        // The place is in the program, not in the library.
        let place = said.contains("proc giver(") || more.contains("(ghost T: Own") && said.contains("proc keep(");
        assert!(place, "{said}");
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

// ----- Channels -----

/// A file of tests/order.
fn program_file(name: &str) -> String {
    let path = root().join("crates/cli/tests/order").join(name);
    path.to_str().expect("a path").to_string()
}

/// What each shape gives does not depend on the order of its threads.
#[test]
fn the_shapes_in_many_orders_of_their_threads() {
    let test = |n: &str, more: &[&str]| vow(&[&["test", &program_file("shapes.vow"), "--schedules", n], more].concat());
    let out = test("500", &[]);
    assert!(out.status == Some(0) && out.stdout.contains("4 passed, 0 failed"), "{}{}", out.stdout, out.stderr);
    let out = test("2000", &["--filter", "serve"]);
    assert!(out.status == Some(0) && out.stdout.contains("test.serve (all 576 orders)"), "{}{}", out.stdout, out.stderr);
}

#[test]
fn nothing_waits_outside_of_the_order() {
    let workers = root().join("examples/workers.vow");
    for file in [program_file("shapes.vow"), program_file("levels.vow"), workers.to_str().unwrap().to_string()] {
        let out = vow(&["check", "--waits", &file]);
        assert!(
            out.status == Some(0) && out.stdout.contains("every wait for a lock, a channel, a cell"),
            "{file}: {}{}",
            out.stdout,
            out.stderr
        );
    }
}

/// `body` with a sender `s` and a receiver `r` of one channel, taken in this order, and `more` before it.
fn with_ends(more: &str, body: &str) -> String {
    format!(
        "import \"std/order.vow\"; import \"std/chan.vow\"; import \"std/vec.vow\"; import \"std/task.vow\"; import \"std/shared.vow\";
{more}
proc main() -> i64 {{
  order.run(0, proc(u, turn) => {{
    let opened(s, r, turn) = order.open(order.channel(i64, value = 2, room = 1), turn, 1);
    {body}
    let turn = order.stop(r, turn, proc(x) => Unit.unit);
    order.Back.back(0, order.close(s, turn))
  }})
}}
"
    )
}

#[test]
fn an_end_stays_on_its_thread() {
    let out = on(&with_ends("", ""), &["check"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let pass = |how: &str| {
        let more = format!("proc same(ghost T: Own, x: T) -> T {{ x }}
proc never(ghost T: Own, x: T) {{ never(x) }}
proc one(ghost T: Own, r: chan.Receiver(T)) -> T {{ match chan.recv(r) {{ got(x) => {{ chan.finish(r, proc(x) => never(x)); x }}, closed => one(r) }} }}
proc pass(ghost T: Own, x: T) -> T {{ {how} }}");
        with_ends(&more, "let r = pass(r);")
    };
    // A call and a branch for which the thread waits are on it.
    for how in ["same(x)", "par let y = same(x), n = same(1); y"] {
        let out = on(&pass(how), &["check"]);
        assert_eq!(out.status, Some(0), "{how}: {}", out.stderr);
    }
    for how in [
        "let ends(a, b) = chan.new(T, 1); task.give(a, x); chan.close(a); one(b)",
        "let v = vec.push(vec.new(T), x); let taken(v, x) = vec.pop(v); vec.drain(v, proc(x) => never(x)); x",
        "let c = shared.new(x); let ends(a, b) = chan.new(T, 1); shared.drop(c, proc(x) => task.give(a, x)); chan.close(a); one(b)",
    ] {
        let err = refused(&pass(how), "E2710");
        assert!(err.contains("an end of a channel with one in it"), "{err}");
    }
    let forever = "loop () -> order.Back(i64, 0) { let _ = time.sleep(1000000000); continue() }";
    let given = |to: &str| {
        format!(
            "import \"std/order.vow\"; import \"std/time.vow\";
type Mine : Own {{ mine(s: order.Sender(i64, 2, 1, 0), turn: order.Turn(3)) }}
proc other(m: Mine) {{ let mine(s, turn) = m; match order.close(s, turn) {{ turn => Unit.unit }} }}
proc keep(s: order.Sender(i64, 2, 1, 0)) -> order.Turn(0) {{ let _ = time.sleep(1000000000); keep(s) }}
proc main() -> i64 {{
  order.run(0, proc(u, turn) => {{
    let opened(s, r, turn) = order.open(order.channel(i64, value = 2, room = 1), turn, 1);
    let turn = order.stop(r, turn, proc(x) => Unit.unit);
    {to}
  }})
}}
"
        )
    };
    // What a new thread gets besides its end may have no other one in it.
    for to in [
        format!("spawn other(Mine.mine(s, turn)); {forever}"),
        format!(
            "let more(t, turn) = order.more_senders(s, turn);
    let turn = order.start(t, turn, s, proc(t, s, turn) => {{
      match order.put(s, 1) {{ sent => Unit.unit, refused(n) => Unit.unit, stopped(n) => Unit.unit }}
      let turn = order.close(t, turn);
      match turn {{ turn => {} }}
    }});
    match turn {{ turn => {forever} }}",
            // No proc gives `s` back there: the turn that this takes is on the other thread.
            "keep(s)"
        ),
    ] {
        refused(&given(&to), "E2710");
    }
}

/// Whoever takes an end apart has a turn from before it, and whoever makes one writes any level.
#[test]
fn an_end_is_not_made_or_taken_apart_by_hand() {
    let whole = |more: &str| format!("import \"std/order.vow\"; import \"std/chan.vow\";\n{more}\nproc main() -> i64 {{ 0 }}\n");
    for (more, what) in [
        ("proc f(s: order.Sender(i64, 2, 1, 0)) -> order.Turn(0) { let end(o, before) = s; let out(c) = o; chan.close(c); before }", "order.End"),
        // Under a name of its own.
        (
            "fn My(b: i64) -> Own { order.Asker(i64, i64, 1, 2, b) }
proc f(s: My(0)) -> order.Turn(0) { match s { end(o, before) => { let asks(c) = o; chan.close(c); before } } }",
            "order.End",
        ),
        // Of any channel.
        ("proc f(ghost X: Own, ghost k: i64, x: order.End(X, 1, k), free: proc(x: X)) -> order.Turn(k) { let end(o, before) = x; free(o); before }", "order.End"),
        ("proc f(d: order.Debt(i64, i64, 1, 2, 0)) -> order.Answerer(i64, i64, 1, 2, 0) { let debt(to, r) = d; chan.close(to); r }", "order.Debt"),
        ("proc f(ref s: order.Server(i64, i64)) -> chan.Sender(order.Question(i64, i64)) { let server(c) = s; chan.clone_sender(c) }", "order.Server"),
        ("proc f(c: chan.Sender(order.Question(i64, i64))) -> order.Server(i64, i64) { order.Server.server(c) }", "order.Server.server"),
        ("proc f(c: order.Out(i64, 1, 2), t: order.Turn(0)) -> order.Sender(i64, 1, 2, 0) { order.End.end(c, t) }", "order.End.end"),
        ("proc f(ghost X: Own, x: X) -> order.End(X, 1, 0) { order.hold(X, 1, 0, x) }", "order.hold"),
        (
            "proc f(ref c: chan.Receiver(i64)) {
  let r = order.In.in(i64, 0, 5, chan.clone_receiver(c));
  order.begin(r, 1, proc(x: order.Receiver(i64, 0, 5, 0), a, turn) => order.stop(x, turn, proc(n) => Unit.unit))
}",
            "order.begin",
        ),
        // Two sides that nobody holds yet, and the turn of a thread that would hold them: `order.opens` asks for no level that fits.
        ("proc f() -> order.Sides(i64, 5, 0) { order.sides(i64, 5, 0, 1) }", "order.sides"),
        (
            "proc f(ghost X: Own, x: X, y: X, turn: order.Turn(0)) -> order.Opened(X, X, 9223372036854775807, 0, 0) {
  order.opens(X, X, 9223372036854775807, 0, 0, turn, x, y)
}",
            "order.opens",
        ),
        ("proc f(c: chan.Sender(i64)) -> order.Out(i64, 1, 2) { order.Out.out(i64, 1, 2, c) }", "order.Out.out"),
        ("proc f(c: chan.Receiver(i64)) -> order.In(i64, 1, 2) { order.In.in(i64, 1, 2, c) }", "order.In.in"),
        ("proc f(c: chan.Sender(order.Question(i64, i64))) -> order.Asks(i64, i64, 1, 2) { order.Asks.asks(i64, i64, 1, 2, c) }", "order.Asks.asks"),
        (
            "proc f(c: chan.Receiver(order.Question(i64, i64))) -> order.Answers(i64, i64, 1, 2) { order.Answers.answers(i64, i64, 1, 2, c) }",
            "order.Answers.answers",
        ),
        ("proc f(to: chan.Sender(i64)) -> order.Question(i64, i64) { order.Question.question(1, to) }", "order.Question.question"),
        // `order.reply` would send to a channel of the program, which may be full.
        (
            "proc f(to: chan.Sender(i64), r: order.Answerer(i64, i64, 1, 2, 0)) -> order.Answerer(i64, i64, 1, 2, 0) {
  order.reply(order.Debt.debt(i64, i64, 1, 2, 0, to, r), 1)
}",
            "order.Debt.debt",
        ),
        ("proc f(to: chan.Sender(i64)) { order.produce(0, order.Out.out(i64, -1, -1, to), proc(n: i64) => order.Made.end()) }", "order.produce"),
        ("proc f(a: chan.Receiver(i64), b: chan.Sender(i64)) { order.step(order.In.in(i64, -10, -20, a), order.Out.out(i64, -12, -18, b), proc(n) => n) }", "order.step"),
        ("proc f(a: chan.Receiver(i64), b: chan.Sender(i64)) { order.reduce(order.In.in(i64, -1, -1, a), 0, proc(n, m) => n, b) }", "order.reduce"),
    ] {
        let err = refused(&whole(more), "E2709");
        assert!(err.contains(&format!("`{what}`")), "{err}");
    }
}

/// A shape waits for threads that a turn does not know, and a thread with ends has a turn already.
#[test]
fn a_shape_is_not_in_a_turn() {
    let pool = "proc sum() -> i64 {
  order.pool(1, 2, proc(n) => if n < 5 { order.Made.made(n + 1, n) } else { order.Made.end() }, proc(n) => n, 0, proc(a, b) => a + b)
}
proc deep() -> i64 { order.run(0, proc(u, turn) => order.Back.back(sum(), turn)) }";
    let whole =
        |more: &str, main: &str| format!("import \"std/order.vow\"; import \"std/task.vow\";\n{more}\nproc main() -> i64 {{ {main} }}\n");
    let server = |of: &str| {
        format!("order.serve(0, proc(s, q: i64) => order.Answer.answer(s, q), proc(s) => Unit.unit, 0, proc(u, ref to) => {of})")
    };
    let start = |of: &str| {
        format!(
            "order.run(0, proc(u, turn) => {{
    let opened(s, r, turn) = order.open(order.channel(i64, value = 2, room = 1), turn, 1);
    let turn = order.start(r, turn, 0, proc(r, a, turn) => {{ let n = {of}; order.stop(r, turn, proc(x) => Unit.unit) }});
    order.Back.back(0, order.close(s, turn))
  }})"
        )
    };
    for (text, what) in [
        (whole(pool, "deep()"), "`order.pool` inside of an `order.run`"),
        (whole(pool, &server("deep()")), "`order.pool` inside of an `order.run`"),
        (
            whole("", &server("order.run(0, proc(u, turn) => order.Back.back(order.call(to, 1), turn))")),
            "`order.call` inside of an `order.run`",
        ),
        (
            whole("", &format!("order.run(0, proc(u, turn) => order.Back.back({}, turn))", server("1"))),
            "`order.serve` inside of an `order.run`",
        ),
        (whole(pool, &start("sum()")), "`order.pool` inside of a thread of `order.start`"),
        (whole("", &start("order.run(0, proc(u, turn) => order.Back.back(1, turn))")), "`order.run` inside of a thread of `order.start`"),
    ] {
        let err = refused(&text, "E2708");
        assert!(err.contains(what) && err.contains("the way there: ") && err.contains("t.vow:"), "{what}: {err}");
    }
    // The error is at the user's text, also where a proc of the library calls the function in which it happens.
    let through = "import \"std/par.vow\";
proc one(turn: order.Turn(0)) -> order.Back(i64, 0) {
  par.each(0, 0, 10, 1, proc(ref c, i) => {
    let _ = order.pool(1, 2, proc(n) => if n < 5 { order.Made.made(n + 1, n) } else { order.Made.end() }, proc(n) => n, 0, proc(a, b) => a + b);
  });
  order.Back.back(0, turn)
}";
    let err = refused(&whole(through, "order.run(0, proc(u, turn) => one(turn))"), "E2708");
    assert!(err.lines().next().is_some_and(|l| l.contains("t.vow:3:1: ")) && err.contains("`par.each(i64)`"), "{err}");
    // The other way round, with a lock in a worker and in the clients of a server.
    let turned = "proc one(ref l: order.Lock(i64, 0), n: i64) -> i64 {
  order.run(n, proc(n, turn) => order.use(turn, l, n, proc(s, n, turn) => order.Did.did(s + n, s, turn)))
}";
    let main = format!(
        "let l: order.Lock(i64, 0) = order.new(0);
  let n = {};
  order.drop(l, proc(n) => Unit.unit);
  n",
        server("one(l, order.pool(1, 2, proc(n) => if n < 5 { order.Made.made(n + 1, n) } else { order.Made.end() }, proc(n) => one(l, order.call(to, n)), 0, proc(a, b) => b))")
    );
    let out = on(&whole(turned, &main), &["check"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// Two ends that share a turn could go back in any order. So a turn stays below the highest number: where the next end would bring it there,
/// nobody takes one, whether the channel or a lock around it has the high level.
#[test]
fn a_turn_does_not_reach_the_top() {
    let run = |body: &str| {
        format!(
            "import \"std/order.vow\";
proc f(ref l: order.Lock(i64, 9223372036854775806)) -> i64 {{
  order.run(0, proc(u, turn) => {{ {body} order.Back.back(0, turn) }})
}}
proc main() -> i64 {{ 0 }}
"
        )
    };
    let give = "let turn = order.stop(r, turn, proc(x) => Unit.unit); let turn = order.close(s, turn);";
    let of = |value: &str, more: &str| {
        run(&format!("let opened(s, r, turn) = order.open(order.channel(i64, value = {value}, room = 0), turn, 1); {more} {give}"))
    };
    let accepted = |text: &str| {
        let out = on(text, &["check"]);
        assert_eq!(out.status, Some(0), "{text}\n{}", out.stderr);
    };
    let top = |text: &str| {
        let err = refused(text, "E2035");
        assert!(err.contains("could not prove `order.fits(") && err.contains("has to stay below 9223372036854775807"), "{err}");
    };
    let requests = |text: &str| {
        text.replace("order.open(order.channel(i64,", "order.open_requests(order.requests(i64, i64,")
            .replace("stop(", "stop_answerer(")
            .replace("close(", "close_asker(")
            .replace("more_senders", "more_askers")
            .replace("more_receivers", "more_answerers")
    };
    let sender = "let more(t, turn) = order.more_senders(s, turn); let turn = order.close(t, turn);";
    let receiver = "let more(t, turn) = order.more_receivers(r, turn); let turn = order.stop(t, turn, proc(x) => Unit.unit);";
    for kind in [&|t: &str| t.to_string(), &requests as &dyn Fn(&str) -> String] {
        // The turn after both ends is two above the level of the first one.
        accepted(&kind(&of("9223372036854775804", "")));
        for value in ["9223372036854775805", "9223372036854775806", "9223372036854775807"] {
            top(&kind(&of(value, "")));
        }
        for more in [sender, receiver] {
            accepted(&kind(&of("9223372036854775803", more)));
            top(&kind(&of("9223372036854775804", more)));
        }
        // In a lock at the top.
        for more in [sender, receiver, "let opened(a, b, turn) = order.open(order.channel(i64, value = 1, room = 0), turn, 1); let turn = order.stop(b, turn, proc(x) => Unit.unit); let turn = order.close(a, turn);"] {
            let body = format!("let back(u, turn) = order.use(turn, l, 0, proc(x, u, turn) => {{ {more} order.Did.did(x, 0, turn) }});");
            top(&kind(&of("1", &body)));
        }
        // The order of two ends may be what brings it there.
        let swap = |value: &str| {
            kind(&run(&format!(
                "let opened(s, r, turn) = order.open(order.channel(i64, value = {value}, room = 0), turn, 1);
    let swapped(r, s, turn) = order.swap(s, r, turn);
    let swapped(s, r, turn) = order.swap(r, s, turn); {give}"
            )))
        };
        accepted(&swap("9223372036854775804"));
        top(&swap("9223372036854775805"));
    }
    let up = |room: &str| {
        let more = "proc turned(s: order.Sender(i64, 0, ROOM, 0), r: order.Receiver(i64, 0, ROOM, 1), turn: order.Turn(order.above(1, ROOM))) -> order.Turn(0) {
  let swapped(r, s, turn) = order.swap(s, r, turn);
  order.stop(r, order.close(s, turn), proc(x) => Unit.unit)
}";
        run("").replace("proc main", &format!("{}\nproc main", more.replace("ROOM", room)))
    };
    accepted(&up("9223372036854775804"));
    top(&up("9223372036854775805"));
    // For any `k` below some number.
    let any = |k: &str| {
        format!(
            "import \"std/order.vow\";
proc f(ghost k: i64, ref s: order.Sender(i64, 2, 1, 0), turn: order.Turn(k)) -> order.Turn(k) where 0 <= k{k} {{
  let more(e, turn) = order.more_senders(s, turn);
  order.close(e, turn)
}}
proc main() -> i64 {{ 0 }}
"
        )
    };
    accepted(&any(", k < 1000000"));
    top(&any(""));
}

/// The first channel of this program had the turn at the highest number, so the ends of the second one did not raise it, went back before
/// those of the first one, and `order.recv` waited for ever for the thread that called it.
#[test]
fn attack_ends_that_share_a_turn() {
    let text = "import \"std/order.vow\";
proc main() -> i64 {
  order.run(0, proc(u, turn) => {
    let opened(s0, r0, turn) = order.open(order.channel(i64, value = 9223372036854775805, room = 0), turn, 1);
    let opened(s, r, turn) = order.open(order.channel(i64, value = 1, room = 0), turn, 1);
    let turn = order.close(s0, order.stop(r0, turn, proc(x) => Unit.unit));
    match order.recv(r, turn) { got(x) => Unit.unit, closed => Unit.unit }
    let opened(s1, r1, turn) = order.open(order.channel(i64, value = 9223372036854775805, room = 0), turn, 1);
    let turn = order.close(s, order.stop(r, turn, proc(x) => Unit.unit));
    order.Back.back(0, order.close(s1, order.stop(r1, turn, proc(x) => Unit.unit)))
  })
}
";
    refused(text, "E2035");
}

/// The hint for a wait in a lock at the top looks for the ends that the thread has, and came to an end that did not raise the turn.
#[test]
fn a_hint_comes_to_an_end_at_the_top() {
    for level in ["9223372036854775805", "9223372036854775806"] {
        let text = format!(
            "import \"std/order.vow\";
proc go(ref l: order.Lock(i64, {level})) -> i64 {{
  order.run(0, proc(u, turn) => {{
    let opened(s0, r0, turn) = order.open(order.channel(i64, value = 5, room = 0), turn, 1);
    let back(u, turn) = order.use(turn, l, 0, proc(x, u, turn) => {{
      let more(s, turn) = order.more_senders(s0, turn);
      match order.recv(r0, turn) {{ got(x) => Unit.unit, closed => Unit.unit }}
      order.Did.did(x, 0, order.close(s0, turn))
    }});
    order.Back.back(0, order.close(s0, order.stop(r0, turn, proc(x) => Unit.unit)))
  }})
}}
proc take(s: order.Sender(i64, 1, 0, 9223372036854775807), r: order.Receiver(i64, 1, 0, 9223372036854775807), turn: order.Turn(9223372036854775807)) {{
  match order.recv(r, turn) {{ got(x) => Unit.unit, closed => Unit.unit }}
  match order.stop(r, order.close(s, turn), proc(x) => Unit.unit) {{ turn => Unit.unit }}
}}
proc main() -> i64 {{ 0 }}
"
        );
        let (send, done) = std::sync::mpsc::channel();
        let run = std::thread::spawn(move || send.send(refused(&text, "E2035")));
        let err = done.recv_timeout(std::time::Duration::from_secs(60)).expect("the compiler does not end");
        assert!(err.contains("`order.recv(r, ..)` waits at level 1"), "{err}");
        run.join().expect("a run").expect("an answer");
    }
}

/// Both branches of `order.both` have the turn that was given, and no lower one.
#[test]
fn a_branch_has_the_turn_that_was_given() {
    let of = |own: i64, first: &str, second: &str| {
        format!(
            "import \"std/order.vow\";
proc f(ref a: order.Lock(i64, 3), ref b: order.Lock(i64, {own})) -> i64 {{
  order.run(0, proc(u, turn) => order.use(turn, a, 0, proc(x, u, turn) => {{
    let back(two, turn) = order.both(turn, 0, 0, proc(u, turn) => {{ {first} }}, proc(u, turn) => {{ {second} }});
    let two(p, q) = two;
    order.Did.did(x, p + q, turn)
  }}))
}}
proc main() -> i64 {{ 0 }}
"
        )
    };
    let (take, not) = ("order.use(turn, b, 0, proc(y, u, turn) => order.Did.did(y, 1, turn))", "order.Back.back(1, turn)");
    for (first, second) in [(take, not), (not, take), (take, take)] {
        let out = on(&of(4, first, second), &["check"]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        refused(&of(3, first, second), "E2035");
        refused(&of(0, first, second), "E2035");
    }
}

/// The turn after `order.swap`, and that of a new thread, are above both ends.
#[test]
fn a_turn_after_a_swap_and_in_a_new_thread() {
    // The turn that `with` names is right if this compiles: after `s` at 4 and `r` at 9.
    let swapped = |turn: i64, first: i64| {
        format!(
            "import \"std/order.vow\";
proc f(s: order.Sender(i64, 4, 9, 0), r: order.Receiver(i64, 4, 9, 5), turn: order.Turn(10)) -> order.Swapped(
  order.Out(i64, 4, 9), order.In(i64, 4, 9), 4, 9, 0
) {{ order.swap(s, r, turn) }}
proc keep(r: order.Receiver(i64, 4, 9, 0), s: order.Sender(i64, 4, 9, {first})) {{ keep(r, s) }}
proc g(s: order.Sender(i64, 4, 9, 0), r: order.Receiver(i64, 4, 9, 5), turn: order.Turn(10)) -> order.Turn({turn}) {{
  let swapped(r, s, turn) = f(s, r, turn);
  keep(r, s);
  turn
}}
proc main() -> i64 {{ 0 }}
"
        )
    };
    let out = on(&swapped(11, 10), &["check"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    for (turn, first) in [(10, 10), (5, 10), (0, 10), (11, 0), (11, 9)] {
        refused(&swapped(turn, first), "E2002");
    }
    // `f` of `order.start`, `start2` and `start3` gets a turn above all of its ends, whatever this thread had before.
    let ends = [("s", "order.Sender(i64, 4, 9", 4), ("r", "order.Receiver(i64, 4, 9", 9), ("t", "order.Sender(i64, 2, 7", 2)];
    for n in 1..=3 {
        let started = |low: i64| {
            let (mut before, mut turn, mut params, mut names) = (6, 0, String::new(), String::new());
            for (name, ty, owes) in &ends[..n] {
                params += &format!("{name}: {ty}, {before}), ");
                names += &format!("{name}, ");
                before = before.max(*owes) + 1;
                turn = turn.max(*owes) + 1;
            }
            let turn = turn - low;
            let proc = ["start", "start2", "start3"][n - 1];
            let each =
                |of: &str| ["A", "B", "C"][..n].iter().map(|t| of.replace('T', t).replace('x', &t.to_lowercase())).collect::<String>();
            let (types, owned, owns) = (each("ghost T: Own, "), each("x: T, "), each("x, "));
            format!(
                "import \"std/order.vow\";
proc go({types}ghost k: i64, {owned}turn: order.Turn(k)) -> order.Turn(0) {{ go({owns}turn) }}
proc f({params}turn: order.Turn({before})) -> order.Turn(6) {{
  order.{proc}({names}turn, 0, proc({names}u, turn) => {{ let same: order.Turn({turn}) = turn; go({names}same) }})
}}
proc main() -> i64 {{ 0 }}
"
            )
        };
        let out = on(&started(0), &["check"]);
        assert_eq!(out.status, Some(0), "{}\n{}", started(0), out.stderr);
        refused(&started(1), "E2002");
    }
}

/// Each condition of a proc that waits, just right and one too low, and each proc that gives an end back, for the last one and for another.
#[test]
fn every_condition_at_its_border() {
    let mut text = String::from("import \"std/order.vow\";\n");
    let mut wrong = Vec::new();
    let mut line = 1;
    let mut add = |right: bool, proc: String| {
        line += 1;
        text += &proc.replace("NAME", &format!("line{line}"));
        text.push('\n');
        if !right {
            wrong.push(line);
        }
    };
    let sent = "sent => Unit.unit, refused(x) => Unit.unit";
    let kinds = [
        ("Sender(i64", true, format!("match order.send(e, turn, 1) {{ {sent} }}"), "close(e, turn)", false),
        (
            "Receiver(i64",
            false,
            "match order.recv(e, turn) { got(x) => Unit.unit, closed => Unit.unit }".into(),
            "stop(e, turn, proc(x) => Unit.unit)",
            false,
        ),
        (
            "Asker(i64, i64",
            true,
            "match order.ask(e, turn, 1) { answer(a) => Unit.unit, refused(q) => Unit.unit, lost => Unit.unit }".into(),
            "close_asker(e, turn)",
            true,
        ),
        (
            "Answerer(i64, i64",
            false,
            "let e = match order.next(e, turn) { closed(r) => r, got(q, d) => order.reply(d, q) };".into(),
            "stop_answerer(e, turn, proc(x) => Unit.unit)",
            false,
        ),
    ];
    for (ty, sends, wait, back, asks) in kinds {
        // The thread owes 4, and then 7 for `e`, at which it waits at `at`.
        for at in 0..10 {
            let (value, room) = if sends { (7, at) } else { (at, 7) };
            add(
                at >= if asks { 8 } else { 5 },
                format!("proc NAME(b: order.Sender(i64, 4, 9, 0), e: order.{ty}, {value}, {room}, 5), turn: order.Turn(8)) -> order.Turn(0) {{ {wait} let turn = order.{back}; order.close(b, turn) }}"),
            );
            // Now `e` is not the last one.
            add(
                at >= 9,
                format!("proc NAME(e: order.{ty}, {value}, {room}, 0), b: order.Sender(i64, 4, 9, 8), turn: order.Turn(9)) -> order.Turn(0) {{ {wait} let turn = order.close(b, turn); order.{back} }}"),
            );
            // In a branch, which has the turn of the thread.
            if !ty.starts_with("Answerer") {
                for (one, other) in [(wait.as_str(), ""), ("", wait.as_str())] {
                    add(
                        at >= 9,
                        format!("proc NAME(ref e: order.{ty}, {value}, {room}, 0), turn: order.Turn(9)) -> order.Turn(9) {{ let back(two, turn) = order.both(turn, 0, 0, proc(u, turn) => {{ {one} order.Back.back(0, turn) }}, proc(u, turn) => {{ {other} order.Back.back(0, turn) }}); let two(a, b) = two; turn }}"),
                    );
                }
            }
        }
        // The turn after `e` alone is 8, and after another end 9 or, for one like it, one more.
        for turn in [7, 8, 9] {
            add(turn == 8, format!("proc NAME(e: order.{ty}, 7, 7, 0), turn: order.Turn({turn})) -> order.Turn(0) {{ order.{back} }}"));
        }
    }
    for turn in 0..5 {
        for lock in ["order.use(turn, l, 0", "order.use_at(turn, r, 1, 0"] {
            add(
                turn <= 3,
                format!("proc NAME(ref l: order.Lock(i64, 3), ref r: order.Row(i64, 2, 2), turn: order.Turn({turn})) -> order.Back(i64, {turn}) {{ {lock}, proc(x, u, turn: order.Turn(4)) => order.Did.did(x, 0, turn)) }}"),
            );
        }
    }
    text += "proc main() -> i64 { 0 }\n";
    let out = on(&text, &["check"]);
    let lines = out.stderr.lines().filter(|l| l.contains(": error["));
    let found: Vec<usize> =
        lines.map(|l| l.split("t.vow:").nth(1).and_then(|l| l.split(':').next()?.parse().ok()).expect("a line")).collect();
    assert!(wrong.len() > 100 && line - wrong.len() > 30, "{line} {}", wrong.len());
    let differs = (2..=line).find(|l| found.contains(l) != wrong.contains(l));
    assert_eq!(
        differs.and_then(|l| text.lines().nth(l - 1)),
        None,
        "refused: {}\n{}",
        !differs.is_some_and(|l| wrong.contains(&l)),
        out.stderr
    );
}

/// Everything in `std/order.vow` is either named in docs/THREADS.md and for use, or refused elsewhere.
#[test]
fn what_the_page_does_not_name_is_not_for_use() {
    let text = std::fs::read_to_string(root().join("std/order.vow")).unwrap();
    let page = std::fs::read_to_string(root().join("docs/THREADS.md")).unwrap();
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let named = |name: &str| page.match_indices(name).any(|(i, _)| !page[i + name.len()..].starts_with(word));
    // The declarations, and the constructors of each type.
    let (mut all, mut of): (Vec<String>, Option<String>) = (Vec::new(), None);
    for l in text.lines() {
        let start = ["proc ", "fn ", "type "].iter().find_map(|w| Some((*w, l.strip_prefix(w)?)));
        if let Some((kind, rest)) = start {
            let name: String = rest.chars().take_while(|c| word(*c) || *c == '.').collect();
            of = None;
            if kind == "type " {
                of = Some(name.clone());
            } else {
                all.push(name);
            }
        }
        let Some(ty) = &of else { continue };
        // `type .. { a(..), b }` on one line, or a line for each.
        let body = if start.is_some() { l.split_once(") : Own {").or(l.split_once(") {")).map_or("", |b| b.1) } else { l.trim_start() };
        let mut depth = 0;
        for part in body.split_inclusive([',', '(', ')', '}']) {
            let name: String = part.trim_start().chars().take_while(|c| word(*c)).collect();
            if depth == 0 && !name.is_empty() && (start.is_some() || l.starts_with("  ") && !l.starts_with("   ")) && name != "where" {
                all.push(format!("{ty}.{name}"));
            }
            depth += i32::from(part.ends_with('(')) - i32::from(part.ends_with(')'));
        }
        if l == "}" || l.ends_with(" }") {
            of = None;
        }
    }
    for known in
        ["order.Turn.turn", "order.Made.end", "order.PoolPart.work", "order.Reply.lost", "order.begin3", "order.hold", "order.Next.got"]
    {
        assert!(all.iter().any(|n| n == known), "{known} is not among {all:?}");
    }
    let list = vow_lower::order_for_use();
    for name in &all {
        assert_eq!(named(name), list.contains(&&**name), "`{name}`: named in docs/THREADS.md, and for use in crates/lower/src/order.rs");
    }
    for name in list {
        assert!(all.iter().any(|n| n == name), "`{name}` is for use, and not there");
    }
}

/// What a program says that has one of the five mistakes that are made first: who waits for whom, by the names in the call, and what to do.
#[test]
fn the_likeliest_mistakes_with_channels() {
    let says = |text: &str, code: &str, parts: &[&str]| {
        let err = refused(text, code);
        for p in parts {
            assert!(err.contains(p), "`{p}` is not in\n{err}");
        }
    };
    let ends = |body: &str| format!("import \"std/order.vow\";\n{body}\nproc main() -> i64 {{ 0 }}\n");
    // 1. One thread sends all jobs and then reads the results.
    let all = |start: &str| {
        format!(
            "import \"std/order.vow\";
proc main() -> i64 {{
  order.run(0, proc(u, turn) => {{
    let opened(done, results, turn) = order.open(order.channel(i64, value = 1, room = 0), turn, 16);
    let opened(jobs, take, turn) = order.open(order.channel(i64, value = 4, room = 3), turn, 16);
    {start}
    let sum = match order.recv(results, turn) {{ got(x) => x, closed => 0 }};
    let turn = order.stop(take, turn, proc(x) => Unit.unit);
    let turn = order.close(jobs, turn);
    let turn = order.stop(results, turn, proc(x) => Unit.unit);
    order.Back.back(sum, order.close(done, turn))
  }})
}}
"
        )
    };
    let send = "for i in 0..100 { match order.send(jobs, turn, i) { sent => Unit.unit, refused(x) => Unit.unit } }";
    says(
        &all(send),
        "E2035",
        &[
            "`order.send(jobs, ..)` waits at level 3, and this thread may only wait at a level from 6 on",
            "until a thread receives from that channel or gives its receiver back: level 3 is the `room` of the channel",
            "for a value from `done` at level 1, for room in the channel of `results` at level 0, for a value from `jobs` at level 4 and for room in the channel of `take` at level 3",
            "`take` is the other side of the channel: if no other thread has one, this one waits for itself",
            "hint: give one of the two sides to a new thread first (`order.start`); `order.pool` sends, works and reads on threads of their own",
        ],
    );
    says(&all(""), "E2035", &["`order.recv(results, ..)` waits at level 1,", "`done` is the other side of the channel"]);
    // 2. A worker whose jobs have a lower level than what it owes.
    let work = |jobs: i64| {
        ends(&format!(
            "proc work(jobs: order.Receiver(i64, {jobs}, 3, 0), done: order.Sender(i64, 5, 9, 4), turn: order.Turn(6)) -> order.Turn(0) {{
  match order.recv(jobs, turn) {{
    got(x) => match order.send(done, turn, x) {{ sent => Unit.unit, refused(x) => Unit.unit }},
    closed => Unit.unit,
  }}
  order.stop(jobs, order.close(done, turn), proc(x) => Unit.unit)
}}"
        ))
    };
    says(
        &work(4),
        "E2035",
        &[
            "`order.recv(jobs, ..)` waits at level 4, and this thread may only wait at a level from 6 on",
            "for a value from `done` at level 5",
            "hint: `value = 6` or more for the channel of `jobs` is right if no thread at its other side waits for `done`",
            "receive with `order.recv_for`, which waits for a limited time",
        ],
    );
    // What the hint says is enough.
    let out = on(&work(6), &["check"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    // The same with two threads that go back and forth, where no level helps.
    let other = "if `jobs` and `done` lead to the same thread, and the two go back and forth, no levels are right for both: let one ask with `order.ask` \
                 and the other one answer (`order.requests`), or `order.call` a server of `order.serve`";
    says(&work(4), "E2035", &[other]);
    // 3. A question while the thread has something that the server may wait for.
    let ask = |room: i64| {
        ends(&format!(
            "proc work(log: order.Asker(i64, i64, 1, {room}, 0), jobs: order.Sender(i64, 4, 3, 2), turn: order.Turn(5)) -> order.Turn(0) {{
  let n = match order.ask(log, turn, 1) {{ answer(n) => n, refused(q) => q, lost => 0 }};
  order.close_asker(log, order.close(jobs, turn))
}}"
        ))
    };
    says(
        &ask(2),
        "E2035",
        &[
            "`order.ask(log, ..)` waits at level 2, and this thread may only wait at a level from 5 on",
            "until a thread takes the question and answers it",
            "hint: `room = 5` or more for the channel of `log` is right if the thread that answers never waits for `jobs`",
        ],
    );
    let out = on(&ask(5), &["check"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    // 4. Ends in the wrong order, to give one back or to a new thread.
    for call in ["order.close(s, turn)", "order.start(s, turn, 0, proc(s, a, turn) => order.close(s, turn))"] {
        let text = with_ends("", &format!("let turn = {call};"));
        says(
            &text,
            "E2002",
            &[
                "`r` was taken after `s`, and the end taken last goes first",
                "hint: call `order.stop(r, ..)` before this, or change the order of the last two with `order.swap`",
            ],
        );
    }
    // 5. An end that is still there at the end.
    says(
        "import \"std/order.vow\";
proc main() -> i64 {
  order.run(0, proc(u, turn) => {
    let opened(s, r, turn) = order.open(order.channel(i64, value = 2, room = 1), turn, 1);
    order.Back.back(0, order.stop(r, turn, proc(x) => Unit.unit))
  })
}
",
        "E2002",
        &[
            "the turn at the end is one from after `s` was taken",
            "with `order.close(s, ..)`, or give it to a new thread with `order.start`",
        ],
    );
    // Levels that are not numbers are shown as they are.
    let any = "proc give(ghost v: i64, ghost r: i64, ghost b: i64, ref s: order.Sender(i64, v, r, b), ref turn: order.Turn(5)) {
  match order.send(s, turn, 1) { sent => Unit.unit, refused(x) => Unit.unit }
}";
    says(&ends(any), "E2035", &["k <= room"]);
}

/// The turns are not there in the program that runs: a sender is the sender of a channel, and so is what is done with it.
#[test]
fn a_channel_with_levels_costs_what_one_without_does() {
    let with = "import \"std/order.vow\";
proc give(s: order.Sender(i64, 0, 1, 0), n: i64, turn: order.Turn(1)) -> order.Turn(0) {
  for i in 0..n { match order.send(s, turn, i) { sent => Unit.unit, refused(x) => Unit.unit } }
  order.close(s, turn)
}
proc main() -> i64 {
  order.run(0, proc(u, turn) => {
    let opened(s, r, turn) = order.open(order.channel(i64, value = 0, room = 1), turn, 1000);
    let swapped(r, s, turn) = order.swap(s, r, turn);
    let turn = order.start(s, turn, 3000, proc(s, n, turn) => give(s, n, turn));
    let sum = loop (sum: i64 = 0) -> i64 { match order.recv(r, turn) { closed => break(sum), got(x) => continue(sum + x) } };
    io.print_i64(sum);
    order.Back.back(0, order.stop(r, turn, proc(x) => Unit.unit))
  })
}
";
    let without = "import \"std/chan.vow\";
proc give(s: chan.Sender(i64), n: i64) {
  for i in 0..n { match chan.send(s, i) { sent => Unit.unit, refused(x) => Unit.unit } }
  chan.close(s)
}
proc main() -> i64 {
  let ends(s, r) = chan.new(i64, 1000);
  spawn give(s, 3000);
  let sum = loop (sum: i64 = 0) -> i64 { match chan.recv(r) { closed => break(sum), got(x) => continue(sum + x) } };
  io.print_i64(sum);
  chan.finish(r, proc(x) => Unit.unit);
  0
}
";
    let dir = TempDir::new("order-cost");
    for target in ["linux-x86_64", "linux-arm64", "wasm"] {
        let size = |name: &str, text: &str| {
            let (file, to) = (dir.path(&format!("{name}.vow")), dir.path(name));
            std::fs::write(&file, text).unwrap();
            let out = vow(&["build", file.to_str().unwrap(), "--target", target, "-o", to.to_str().unwrap()]);
            assert_eq!(out.status, Some(0), "{}", out.stderr);
            std::fs::read(&to).unwrap().len()
        };
        let (a, b) = (size("with", with), size("without", without));
        // Not one word more, also not in what a new thread is given.
        assert_eq!(a, b, "{target}: {a} bytes with levels, {b} without");
    }
}
