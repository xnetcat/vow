//! Programs that start others, and programs in a terminal: `std/process.vow`, `std/term.vow` and `std/pty.vow` as executables. What
//! needs no other program is in `tests/std/term.vow`, `vt.vow` and `cells.vow`.

mod outside;

use outside::*;
use std::process::Stdio;

const NATIVE: [Target; 2] = [Target::Native, Target::Plain];

fn processes(what: &str, want: &str, status: i32) {
    for target in NATIVE {
        let ran = run(program("crates/cli/tests/outside/process.vow").command(target).arg(what), b"");
        assert_eq!((ran.text(), ran.status), (want, Some(status)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

#[test]
fn how_programs_end_and_why_they_do_not_start() {
    let want = "exited(0)\nexited(3)\nkilled(9)\nerror(2)\nerror(13)\nerror(13)\nerror(2)\nerror(2)\nerror(22)\nerror(22)\nerror(22)\n\
        error(22)\nerror(2)\n";
    processes("ends", want, 0);
}

#[test]
fn what_programs_get() {
    let want = "exited(0) [2:a;b $(id) \"':\n] [err\n]\nexited(0) [new\n/usr\nfed] []\nexited(0) [ONLY=this one\n] []\n\
        exited(0) [gone\n] []\nexited(0) [closed\n] []\nexited(0) [a\nb\nc\n] []\n";
    processes("gets", want, 0);
}

#[test]
fn more_than_a_pipe_holds() {
    processes("much", "exited(0) true 300000\nexited(0)\nexited(0) 40951\n", 0);
}

#[test]
fn programs_are_stopped() {
    let want = "killed(15)\n0\nkilled(9)\n22\nfalse\nstill runs\nkilled(15)\ntrue\nexited(1) [0\n] []\n";
    processes("stops", want, 0);
}

#[test]
fn a_thousand_programs_leave_nothing_open() {
    processes("many", "500 600\n", 0);
}

/// What was printed is written before the program ends.
#[test]
fn a_program_ends_with_its_status() {
    processes("exit", "written first\n", 307 & 255);
}

fn terminal(what: &str, want: &str) {
    for target in NATIVE {
        let held = program("crates/cli/tests/outside/held.vow").build(target);
        let ran = run(program("crates/cli/tests/outside/pty.vow").command(target).arg(what).arg(held), b"");
        assert_eq!((ran.text(), ran.status), (want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

#[test]
fn a_program_is_told_what_happens_in_its_terminal() {
    let open = "screen true, mouse true, cursor false, paste true, wraps false, keys 1";
    let want = format!(
        "size 60x20\n{open}\nsize 60x20\nkey(\"Ctrl+c\", \"\")\nkey(\"Alt+Shift+x\", \"\")\nkey(\"ArrowUp\", \"\")\nkey(\"F5\", \"\")\n\
         key(\"é\", \"é\")\nkey(\"日\", \"日\")\nother(\"\u{fffd}\")\nkey(\"z\", \"z\")\npaste(\"one\\ntwox\")\nmouse(down, 0, 3, 4, 0)\n\
         mouse(up, 0, 3, 4, 0)\nkey(\"Escape\", \"\")\nsize(70, 22)\n{open}\nit ends with 0\n\
         screen false, mouse false, cursor true, paste false, wraps true, keys 0\nexited(0)\n"
    );
    terminal("events", &want);
}

/// Returned, ended, with a full stack, and by a signal, of which the first cannot be noticed by the program.
#[test]
fn the_terminal_is_what_it_was_after_every_end() {
    let want = "close good\nend good\ndeep good\nKILL good\nTERM good\nABRT good\nSEGV good\nHUP good\nover\n\
        screen false, mouse false, cursor true, paste false, wraps true, keys 0\nexited(0)\n";
    terminal("ends", want);
}

#[test]
fn a_terminal_of_one_cell_and_bytes_that_are_nothing() {
    terminal("small", "true\nexited(0)\n");
}

#[test]
fn a_terminal_that_goes_away_ends_the_program() {
    terminal("gone", "true\n");
}

/// Without a terminal, in the world in memory and in WebAssembly there is an error, and nothing else happens.
#[test]
fn elsewhere_it_is_an_error() {
    let text = "import \"std/pty.vow\";\n\
        proc main() -> i64 {\n\
          print_line(process.run(process.command(\"/bin/echo\")));\n\
          match pty.start(process.command(\"/bin/echo\"), 80, 24) {\n\
            ok(p) => print_line(pty.finish(p, 1)),\n\
            error(code) => print_line(code),\n\
          };\n\
          match io.stdin() { ok(h) => { print_line(term.is_terminal(h)); io.close(h); } error(code) => print_line(code) };\n\
          0\n\
        }\n";
    let p = source("elsewhere.vow", text);
    let want = "error(38)\n38\nfalse\n";
    let (mut it, _) = p.interpret(|_| {});
    assert_eq!(String::from_utf8_lossy(&it.take_output()), want);
    let ran = run(&mut p.command(Target::Wasm), b"");
    assert_eq!((ran.text(), ran.status), (want, Some(0)), "{}", String::from_utf8_lossy(&ran.stderr));
    // A session of its own has no terminal, whatever this test has.
    for target in NATIVE {
        let held = program("crates/cli/tests/outside/held.vow").build(target);
        let text = "import \"std/process.vow\";\nproc main() -> i64 { match process.output(process.session(process.shell(\"exec $HELD\"))) {\
             ok(end, out, errors) => { print_line(end); std.print(out); Str.drop(errors) } error(code) => print_line(code) }; 0 }\n";
        let ran = run(source("session.vow", text).command(target).env("HELD", held).stderr(Stdio::null()), b"");
        assert_eq!((ran.text(), ran.status), ("exited(3)\nno terminal: 25\n", Some(0)), "{target:?}");
    }
}
