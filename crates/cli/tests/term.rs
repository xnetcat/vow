//! Programs that start others, and programs in a terminal: `std/process.vow`, `std/term.vow` and `std/pty.vow` as executables. What
//! needs no other program is in `tests/std/term.vow`, `vt.vow` and `cells.vow`. What needs a shell, signals or `stty` is for Unix alone, and `windows.rs` has
//! tests of its own for that.

mod outside;

use outside::*;
use std::path::Path;
use std::process::Command;
#[cfg(unix)]
use std::process::Stdio;
use std::sync::atomic::{AtomicUsize, Ordering};

const NATIVE: [Target; 2] = [Target::Native, Target::Plain];

fn processes(what: &str, want: &str, status: i32) {
    for target in NATIVE {
        let ran = run(program("crates/cli/tests/outside/process.vow").command(target).arg(what), b"");
        assert_eq!((ran.text(), ran.status), (want, Some(status)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

#[cfg(unix)]
#[test]
fn how_programs_end_and_why_they_do_not_start() {
    let want = "exited(0)\nexited(3)\nkilled(9)\nerror(2)\nerror(13)\nerror(13)\nerror(2)\nerror(2)\nerror(22)\nerror(22)\nerror(22)\n\
        error(22)\nerror(2)\n";
    processes("ends", want, 0);
}

#[cfg(unix)]
#[test]
fn what_programs_get() {
    let want = "exited(0) [2:a;b $(id) \"':\n] [err\n]\nexited(0) [new\n/usr\nfed] []\nexited(0) [ONLY=this one\n] []\n\
        exited(0) [gone\n] []\nexited(0) [closed\n] []\nexited(0) [a\nb\nc\n] []\n";
    processes("gets", want, 0);
}

#[cfg(unix)]
#[test]
fn more_than_a_pipe_holds() {
    processes("much", "exited(0) true 300000\nexited(0)\nexited(0) 40951\n", 0);
}

#[cfg(unix)]
#[test]
fn programs_are_stopped() {
    let want = "killed(15)\n0\nkilled(9)\n22\nfalse\nstill runs\nkilled(15)\ntrue\nexited(1) [0\n] []\n";
    processes("stops", want, 0);
}

#[cfg(unix)]
#[test]
fn a_thousand_programs_leave_nothing_open() {
    processes("many", "500 600\n", 0);
}

/// No number means a group, or everybody, because the system reads less of it.
#[cfg(unix)]
#[test]
fn a_signal_goes_to_one_process() {
    processes("numbers", "0\n3\n22\n22\n22\n22\n", 0);
}

#[cfg(unix)]
#[test]
fn nobody_waits_for_what_others_write() {
    processes("waits", "error 2\nexited(4)\nstill runs, killed(15)\nstill runs, killed(15)\ntrue\n", 0);
    processes("throws", "exited(0)\nexited(0) [0\n] []\n", 0);
}

/// Files that this program got from the one that started it stay with it, also those whose numbers are above its limit.
#[cfg(unix)]
#[test]
fn a_program_gets_three_files() {
    let opens = "ulimit -n 2000 && exec 5</etc/passwd 200</etc/passwd 1100</etc/passwd && ulimit -n 256 && exec \"$0\" files";
    for target in NATIVE {
        let program = program("crates/cli/tests/outside/process.vow").build(target);
        let ran = run(Command::new("/bin/bash").args(["-c", opens]).arg(program), b"");
        assert_eq!(
            (ran.text(), ran.status),
            ("exited(0) [closed\n] []\n", Some(0)),
            "{target:?}: {}",
            String::from_utf8_lossy(&ran.stderr)
        );
    }
}

/// The same where `close_range` is missing, as on a Linux before 5.9 or in a container that does not know it.
#[cfg(target_os = "linux")]
#[test]
fn a_program_gets_three_files_from_an_older_system() {
    let dir = folder("older");
    let (code, older) = (dir.join("older.c"), dir.join("older"));
    std::fs::write(
        &code,
        "#include <errno.h>\n#include <linux/filter.h>\n#include <linux/seccomp.h>\n#include <sys/prctl.h>\n#include <unistd.h>\n\
         int main(int n, char **a) {\n  (void)n;\n  struct sock_filter f[] = {\n    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, 0),\n    \
         BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 436, 0, 1),\n    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | ENOSYS),\n    \
         BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),\n  };\n  struct sock_fprog p = { 4, f };\n  \
         if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) || prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &p)) return 99;\n  \
         execv(a[1], a + 1);\n  return 98;\n}\n",
    )
    .expect("write");
    assert!(Command::new("cc").arg("-o").arg(&older).arg(&code).status().expect("cc").success());
    // The files have numbers above the limit that the program has.
    let opens = "ulimit -n 2000 && exec 5</etc/passwd 200</etc/passwd 1100</etc/passwd && ulimit -Sn 64 && exec \"$0\" \"$1\" files";
    for target in NATIVE {
        let program = program("crates/cli/tests/outside/process.vow").build(target);
        let ran = run(Command::new("/bin/bash").args(["-c", opens]).arg(&older).arg(program), b"");
        assert_eq!(
            (ran.text(), ran.status),
            ("exited(0) [closed\n] []\n", Some(0)),
            "{target:?}: {}",
            String::from_utf8_lossy(&ran.stderr)
        );
    }
    std::fs::remove_dir_all(dir).expect("remove");
}

/// A directory of `PATH` that is relative is one of the place where the program starts.
#[cfg(unix)]
#[test]
fn a_relative_path_begins_where_the_program_starts() {
    use std::os::unix::fs::PermissionsExt;
    let dir = folder("job");
    let tool = dir.join("job/bin/tool");
    std::fs::create_dir_all(dir.join("job/bin")).expect("create");
    std::fs::write(&tool, "#!/bin/sh\necho found\n").expect("write");
    std::fs::set_permissions(&tool, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    let mut command = program("crates/cli/tests/outside/process.vow").command(Target::Native);
    let ran = run(command.arg("job").current_dir(&dir).env("PATH", "bin:/usr/bin:/bin"), b"");
    assert_eq!(ran.text(), "exited(0) [found\n] []\n");
    std::fs::remove_dir_all(dir).expect("remove");
}

/// What was printed is written before the program ends.
#[test]
fn a_program_ends_with_its_status() {
    processes("exit", "written first\n", 307 & 255);
}

#[cfg(unix)]
fn terminal(what: &str, want: &str) {
    terminal_with("held", what, want);
}

#[cfg(unix)]
fn terminal_with(held: &str, what: &str, want: &str) {
    for target in NATIVE {
        let held = program(&format!("crates/cli/tests/outside/{held}.vow")).build(target);
        let ran = run(program("crates/cli/tests/outside/pty.vow").command(target).arg(what).arg(held), b"");
        assert_eq!((ran.text(), ran.status), (want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

#[cfg(unix)]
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
#[cfg(unix)]
#[test]
fn the_terminal_is_what_it_was_after_every_end() {
    let want =
        "close true\nend true\ndeep true\nKILL true\nTERM true\nABRT true\nSEGV true\nHUP true\noutput true\ninput true\nboth true\n\
        screen false, mouse false, cursor true, paste false, wraps true, keys 0\nexited(0)\n";
    terminal("ends", want);
}

/// Three threads hold it by turns; the last words go into a pipe that is full, which keeps nobody waiting for ever; and a program ends
/// because nobody reads its output.
#[cfg(unix)]
#[test]
fn a_terminal_is_held_by_threads_and_without_a_reader() {
    terminal_with("hold", "holds", "race true\nfull true\nbroken true\nexited(0)\n");
}

/// A signal for a program that is just being started does not take the terminal of the one that starts it.
#[cfg(any(target_os = "linux", target_os = "freebsd"))]
#[test]
fn a_terminal_is_held_while_programs_begin() {
    terminal_with("hold", "signals", "signals true\nexited(0)\n");
}

/// Linux has two signals that the others have not. They are an error there, and no other signal.
#[cfg(any(target_os = "macos", target_os = "freebsd"))]
#[test]
fn signals_that_are_not_there() {
    processes("strangers", "22\n22\nstill here\n", 0);
}

#[cfg(unix)]
#[test]
fn a_terminal_of_one_cell_and_bytes_that_are_nothing() {
    terminal("small", "true\nexited(0)\ntrue\nexited(0)\n");
}

#[cfg(unix)]
#[test]
fn a_terminal_that_goes_away_ends_the_program() {
    terminal("gone", "true\n");
}

/// macOS throws away what nobody has read half a second after the end of a program, if nobody else has the terminal open, and lets a shell wait for ever.
/// FreeBSD throws it away after a second.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn the_last_words_in_a_terminal_wait_for_a_reader() {
    terminal("late", "true false\nexited(0)\nkilled(9)\ntrue\nexited(3)\n");
}

/// Without a terminal, in the world in memory and in WebAssembly there is an error, and nothing else happens.
#[cfg(unix)]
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
    // `std/process.vow` feeds and reads a program from two threads.
    let ran = run(Command::new("node").arg(root().join("crates/cli/tests/program.mjs")).arg(p.build(Target::Wasm)), b"");
    assert_eq!((ran.text(), ran.status), (want, Some(0)), "{}", String::from_utf8_lossy(&ran.stderr));
    // A session of its own has no terminal, whatever this test has.
    for target in NATIVE {
        let held = program("crates/cli/tests/outside/held.vow").build(target);
        let text =
            "import \"std/process.vow\";\nproc main() -> i64 { match process.output(process.session(process.shell(\"exec $HELD\"))) {\
             ok(end, out, errors) => { print_line(end); std.print(out); Str.drop(errors) } error(code) => print_line(code) }; 0 }\n";
        let ran = run(source("session.vow", text).command(target).env("HELD", held).stderr(Stdio::null()), b"");
        assert_eq!((ran.text(), ran.status), ("exited(3)\nno terminal: 25\n", Some(0)), "{target:?}");
    }
}

/// Runs `program` in a terminal of 60 columns and 14 rows, unless `size` says something else, and does `steps` (`outside/drive.vow`).
fn driven(size: &str, steps: &[&str], program: &Path, args: &[&str], dir: &Path) -> String {
    let mut drive = self::program("crates/cli/tests/outside/drive.vow").command(Target::Native);
    let ran = run(
        drive.arg(size).args(steps).arg("--").arg(program).args(args).env("TERM", "xterm-256color").env_remove("NO_COLOR").current_dir(dir),
        b"",
    );
    assert_eq!(ran.status, Some(0), "{steps:?}: {}{}", ran.text(), String::from_utf8_lossy(&ran.stderr));
    ran.text().to_string()
}

const AS_BEFORE: &str = "screen false, mouse false, cursor true, wraps true\n";

/// A directory of its own for the files of a test, also if another test, which runs at the same time, gives the same name.
fn folder(name: &str) -> std::path::PathBuf {
    static COUNTER: AtomicUsize = AtomicUsize::new(0);
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("term-{}-{n}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("directory");
    dir
}

/// `std/prompt.vow` with a person at a terminal, and with a pipe.
#[test]
fn questions_of_a_script() {
    for target in NATIVE {
        let asks = program("crates/cli/tests/outside/prompt.vow").build(target);
        let ran = run(Command::new(&asks).arg("drive").arg(&asks), b"");
        let text = ran.text();
        assert!(ran.status == Some(0) && text.ends_with("exited(0)\n"), "{text}");
        // The program says it afterwards; nothing of it was shown while it was typed.
        assert!(
            text.contains("Password:\nsaid geheim\n") && text.matches("geheim").count() == text.matches("said geheim").count(),
            "{text}"
        );
        for want in ["said Ada", "said Köln", "true", "Built", "Not sent"] {
            assert!(text.contains(want), "{want}:\n{text}");
        }
        let ran = run(&mut Command::new(&asks), b"Bob\n\nsecret\nno\ngreen\n4\n");
        assert!(ran.status == Some(0) && ran.text().contains("said Bob"), "{}", ran.text());
        // A hundred and more answers that are none do not make up for the one that follows.
        let ran = run(Command::new(&asks).arg("patient"), format!("{}yes\n", "perhaps\n".repeat(150)).as_bytes());
        assert_eq!((ran.status, ran.text()), (Some(0), "true\n"));
        // Nobody answers: every question ends.
        let ran = run(&mut Command::new(&asks), b"");
        assert!(ran.status == Some(0) && ran.text().contains("nothing\n"), "{}", ran.text());
    }
}

/// `Ctrl+z` stops every program of the job, so that the shell has the terminal, and `fg` has all of them go on.
#[cfg(unix)]
#[test]
fn a_job_of_two_programs_is_stopped() {
    let dir = folder("job");
    for target in NATIVE {
        let held = program("crates/cli/tests/outside/held.vow").build(target);
        // What is typed is on the screen, too, but not with these words. The second program begins when `yes` has written something: what a
        // shell starts ignores `Ctrl+z` until it is set up, and a `yes` that is not would miss it and go on.
        let job = format!("=yes | {{ read -r x; exec {} end; }}", held.to_str().expect("a path"));
        // Two keys after each start: with the second one, the program has read what the terminal answers to its questions, which
        // the shell would get otherwise.
        let steps = [
            "=PS1='ready''>'",
            "Enter",
            "+ready>",
            &job,
            "Enter",
            "+size 200x20",
            "a",
            "+key(\"a\"",
            "b",
            "+key(\"b\"",
            "Ctrl+z",
            "+Stopped",
            "=echo 'the shell 'answers",
            "Enter",
            "+the shell answers",
            "=fg",
            "Enter",
            "+back 200x20",
            "c",
            "+key(\"c\"",
            "d",
            "+key(\"d\"",
            "q",
            "+ready>fg",
            "=echo 'after 'it",
            "Enter",
            "+after it",
            "=exit 0",
            "Enter",
        ];
        let shown = driven("200x20", &steps, Path::new("/bin/bash"), &["--norc", "--noprofile", "-i"], &dir);
        assert_eq!(shown, format!("{AS_BEFORE}exited(0)\n"), "{target:?}");
    }
    std::fs::remove_dir_all(dir).expect("remove");
}

/// Killed, told to end, and with other sizes while it draws, a program of `std/tui.vow` leaves the terminal as it was.
#[test]
fn an_interface_that_is_disturbed() {
    let dir = folder("disturbed");
    for i in 0..300 {
        std::fs::write(dir.join(format!("file{i}")), "x\n".repeat(200)).expect("write");
    }
    let files = program("examples/tui/files.vow").build(Target::Native);
    let at = dir.to_str().expect("a path");
    // On Windows nothing of a program runs any more when another one ends it, so the terminal stays as it is.
    let signals = if cfg!(windows) { &[][..] } else { &[("!9", "killed(9)\n"), ("!15", "killed(15)\n"), ("!1", "killed(1)\n")] };
    for &(signal, end) in signals {
        let shown = driven("60x14", &["+file0", signal], &files, &[at], &dir);
        // This program leads its session. When such a one ends, macOS and FreeBSD take the terminal away from everybody, and nobody can do
        // anything between that and `kill -9`.
        if cfg!(any(target_os = "macos", target_os = "freebsd")) && signal == "!9" {
            assert!(shown.ends_with(end), "{shown}");
        } else {
            assert_eq!(shown, format!("{AS_BEFORE}{end}"));
        }
    }
    let mut steps = vec!["+file0"];
    for size in ["%1x1", "%200x60", "%2x1", "%1x40", "%61x3", "%9x9", "%300x100", "%30x5"] {
        steps.extend([size, "ArrowDown", "PageDown"]);
    }
    steps.extend(["%1x1", "quiet", "ArrowDown", "@0,0", "quiet", "%60x14", "Home", "+file0 ", "Ctrl+c"]);
    assert_eq!(driven("60x14", &steps, &files, &[at], &dir), format!("{AS_BEFORE}exited(0)\n"));
    std::fs::remove_dir_all(dir).expect("remove");
}

/// `examples/tui/files.vow`: a folder is made and removed, a file gets another name but not one that is taken, and orders for the terminal in a name are shown.
#[test]
fn the_example_with_files() {
    let all = folder("files");
    let dir = all.join("files");
    std::fs::create_dir(&dir).expect("directory");
    std::fs::write(dir.join("a.txt"), "first\n\x1b[2Jsecond \x1b]0;title\x07").expect("write");
    std::fs::write(dir.join("b.txt"), "other").expect("write");
    // Windows has no control characters in names.
    let odd = if cfg!(windows) { "c[31md" } else { "c\x1b[31md" };
    std::fs::write(dir.join(odd), b"no\0text").expect("write");
    let files = program("examples/tui/files.vow").build(Target::Native);
    let steps = [
        "+a.txt",
        "+first",
        "ArrowDown",
        "+other",
        "r",
        "+Another name",
        "Ctrl+a",
        "Delete",
        "Delete",
        "Delete",
        "Delete",
        "Delete",
        "=a.txt",
        "Enter",
        "+this name is taken",
        "Home",
        "Delete",
        "=e",
        "Enter",
        "-Another name",
        "+e.txt",
        "n",
        "+A new folder",
        "=new",
        "Enter",
        "-A new folder",
        "+(Enter opens this folder.)",
        "Enter",
        "+files/new",
        "Backspace",
        "-files/new",
        "+folder",
        "Delete",
        "+Remove new?",
        "Tab",
        "Enter",
        "-folder",
        "Home",
        "ArrowDown",
        "+This is no text",
        "show",
        "q",
    ];
    let shown = driven("80x20", &steps, &files, &["files"], &all);
    assert!(shown.ends_with(&format!("{AS_BEFORE}exited(0)\n")) && !shown.contains('\x1b'), "{shown}");
    let mut names: Vec<String> =
        std::fs::read_dir(&dir).expect("read").map(|e| e.expect("entry").file_name().into_string().expect("text")).collect();
    names.sort();
    assert_eq!(names, ["a.txt", odd, "e.txt"], "{shown}");
    assert_eq!(std::fs::read(dir.join("e.txt")).expect("read"), b"other");
    std::fs::remove_dir_all(all).expect("remove");
}

/// `examples/tui/chat.vow`: two people, and somebody who writes orders for the terminal into the room.
#[test]
fn the_example_with_two_people() {
    let dir = folder("chat");
    let room = dir.join("room");
    std::fs::write(&room, "Eve\t\x1b[2J\x1b[1;1Hgone\x07 \u{202e}olleh\nhalf a li").expect("write");
    let chat = program("examples/tui/chat.vow").build(Target::Native);
    std::thread::scope(|s| {
        let ada = s.spawn(|| {
            driven(
                "60x12",
                &["+Eve", "+Say something", "quiet", "=Hello, Bob", "Enter", "+Hello, Ada", "show", "Ctrl+c"],
                &chat,
                &["Ada", "room"],
                &dir,
            )
        });
        let bob = s
            .spawn(|| driven("40x9", &["+Hello, Bob", "=Hello, Ada", "Enter", "+Bob Hello, Ada", "Ctrl+c"], &chat, &["Bob", "room"], &dir));
        assert_eq!(bob.join().expect("Bob"), format!("{AS_BEFORE}exited(0)\n"));
        let shown = ada.join().expect("Ada");
        assert!(shown.contains("Eve") && shown.contains("gone") && !shown.contains(['\x1b', '\x07', '\u{202e}']), "{shown}");
    });
    assert!(std::fs::read_to_string(&room).expect("read").ends_with("half a liAda\tHello, Bob\nBob\tHello, Ada\n"));
    std::fs::remove_dir_all(dir).expect("remove");
    // What is said goes to the room after a line end, so the name of a room has none.
    let ran = run(Command::new(&chat).args(["Ada", "a\nb"]), b"");
    assert_eq!((ran.status, &*ran.stderr), (Some(2), &b"Usage: chat NAME FILE\n"[..]));
}

/// `examples/tui/processes.vow` finds a program that this test has started, and stops it.
#[cfg(unix)]
#[test]
fn the_example_that_stops_a_program() {
    let dir = folder("processes");
    let name = format!("nap{}", std::process::id());
    let sleeps = source("nap.vow", "import \"std/time.vow\";\nproc main() -> i64 { time.sleep(300000000000); 0 }\n").build(Target::Native);
    // The name of a program is that of the link on Linux and macOS, and that of the file on FreeBSD.
    if cfg!(target_os = "freebsd") {
        std::fs::copy(sleeps, dir.join(&name)).expect("copy");
    } else {
        std::os::unix::fs::symlink(sleeps, dir.join(&name)).expect("link");
    }
    let mut child = Command::new(dir.join(&name)).spawn().expect("start");
    let processes = program("examples/tui/processes.vow").build(Target::Native);
    let (search, asks) = (format!("={name}"), format!("+Stop {name}?"));
    let steps = [
        "+programs",
        "/",
        // Letters are text there: this one ends the program elsewhere.
        "=q",
        "Backspace",
        &search,
        "+1 programs",
        "Tab",
        "ArrowDown",
        "+Delete stops it",
        "Delete",
        &asks,
        "Tab",
        "Enter",
        "+was asked to end",
        "q",
    ];
    let shown = driven("90x20", &steps, &processes, &[], &dir);
    let _ = child.kill();
    let end = child.wait().expect("wait");
    assert_eq!(shown, format!("{AS_BEFORE}exited(0)\n"));
    assert_eq!(std::os::unix::process::ExitStatusExt::signal(&end), Some(15));
    std::fs::remove_dir_all(dir).expect("remove");
}

/// The tests that the examples of `examples/tui/` have themselves, without a terminal.
#[test]
fn the_examples_pass_their_tests() {
    for name in ["chat", "files", "processes"] {
        let out =
            Command::new(env!("CARGO_BIN_EXE_vow")).arg("test").arg(root().join(format!("examples/tui/{name}.vow"))).output().expect("vow");
        assert!(out.status.success(), "{name}:\n{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    }
}

/// `SIGSEGV` from outside ends a program, though the handler for a full stack gets it first and there is no access that fails again: on
/// ARM64 the program went on, with the terminal let go. With threads, and while it waits.
#[cfg(unix)]
#[test]
fn a_signal_for_a_fault_ends_a_program_that_has_none() {
    use std::io::Read;
    use std::os::unix::process::ExitStatusExt;
    let alone = "import \"std/time.vow\";\nproc main() -> i64 { print_line(1); io.flush(); time.sleep(60000000000); 0 }\n";
    let threads = "import \"std/time.vow\";\nproc nap(n: i64) -> i64 { time.sleep(n); n }\n\
        proc main() -> i64 { print_line(1); io.flush(); par let a = nap(60000000000), b = nap(50000000000); a - b }\n";
    for (name, text) in [("fault.vow", alone), ("faults.vow", threads)] {
        for target in NATIVE {
            let mut child = source(name, text).command(target).stdout(Stdio::piped()).spawn().expect("start");
            let mut one = [0; 2];
            child.stdout.take().expect("stdout").read_exact(&mut one).expect("a line");
            // Both threads sleep then. If not, it is another case.
            std::thread::sleep(std::time::Duration::from_millis(100));
            let sent = Command::new("kill").args(["-SEGV", &child.id().to_string()]).status().expect("kill");
            assert!(sent.success());
            let start = std::time::Instant::now();
            let end = loop {
                match child.try_wait().expect("wait") {
                    Some(end) => break end,
                    None if start.elapsed().as_secs() > 40 => {
                        let _ = child.kill();
                        panic!("{name} {target:?} goes on: {:?}", child.wait());
                    }
                    None => std::thread::sleep(std::time::Duration::from_millis(5)),
                }
            };
            assert_eq!(end.signal(), Some(11), "{name} {target:?}: {end}");
        }
    }
}

/// Where `ui.store` keeps a text in a terminal: only in a folder with a path from the root on.
#[test]
fn the_folder_of_what_is_kept() {
    let p = program("crates/cli/tests/outside/state.vow");
    let (root, local) = if cfg!(windows) { ("C:\\u\\me", "C:/u/me/app/a%20b") } else { ("/u/me", "") };
    let at = root.replace('\\', "/");
    for (vars, want) in [
        (vec![("XDG_STATE_HOME", root), ("HOME", "/other")], format!("{at}/app/a%20b")),
        (vec![("HOME", root), ("LOCALAPPDATA", "/other")], format!("{at}/.local/state/app/a%20b")),
        (vec![("XDG_STATE_HOME", "here"), ("HOME", "there"), ("LOCALAPPDATA", root)], local.to_string()),
        (vec![], String::new()),
    ] {
        let mut c = p.command(Target::Native);
        c.env_remove("XDG_STATE_HOME").env_remove("HOME").env_remove("LOCALAPPDATA").envs(vars.iter().copied());
        assert_eq!(run(&mut c, b"").text(), format!("[{want}]\n"), "{vars:?}");
    }
}
