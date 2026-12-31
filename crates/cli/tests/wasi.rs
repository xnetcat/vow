//! `vow build --target wasi` and `--target wasi2`: programs for hosts of WASI preview 1, which is `node:wasi` here, and of WASI 0.2, which are
//! wasmtime and jco if `VOW_WASMTIME` and `VOW_JCO` name them. That files, streams, arguments and
//! clocks do what they do elsewhere is in `io.rs`; this is what only such a host has. With the path of `wasmtime` in `VOW_WASMTIME` some of it runs there, too.

mod outside;

use outside::{hosts_of_two, program, root, run, source, status_on, two, Dir, Program, Ran, Target};
use std::process::Command;
use vow_backend::Options;

/// The hosts of both forms.
fn hosts() -> Vec<Target> {
    let mut all = vec![Target::Wasi];
    all.extend(hosts_of_two());
    all
}

/// A command that runs `p` with these directories: `NAME=PATH`, with commas between.
fn with(p: &Program, target: Target, dirs: &str) -> Command {
    if target.is_two() {
        let dirs: Vec<&str> = dirs.split(',').filter(|d| !d.is_empty()).collect();
        return two(&p.build(target), target, &dirs);
    }
    let mut c = p.command(target);
    c.env("WASI_DIRS", dirs);
    c
}

fn files(target: Target, dirs: &str, dir: &Dir, input: &str) -> Ran {
    let p = program("crates/cli/tests/outside/files.vow");
    run(with(p, target, dirs).current_dir(&dir.0), input.as_bytes())
}

/// A path belongs to the directory with the longest name that it begins with, by whole parts, and to nothing if there is none.
#[test]
fn a_program_sees_the_directories_it_was_given() {
    let dir = Dir::new("dirs");
    for (name, text) in [("one/f", "1"), ("one/in/f", "2"), ("two/f", "3"), ("f", "4"), ("one/data/f", "5")] {
        let path = dir.path(name);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("directory");
        std::fs::write(path, text).expect("write");
    }
    let cases: [(&str, &[(&str, &str)]); 7] = [
        // Nothing at all.
        ("", &[("f", "13"), ("/f", "13"), (".", "13"), ("/", "13"), ("", "2")]),
        // An absolute path is not looked for where the program was started.
        (".=.", &[("f", "ok 4"), ("./f", "ok 4"), (".//./f", "ok 4"), ("one/f", "ok 1"), ("/f", "13"), ("one/", "21"), ("none", "2")]),
        // Without a directory for them, relative paths begin at `/`.
        ("/=.", &[("f", "ok 4"), ("/f", "ok 4"), ("//./one/f", "ok 1")]),
        ("/data=one", &[("/data/f", "ok 1"), ("data/f", "ok 1"), ("/dat/f", "13"), ("/data2/f", "13"), ("/dataf", "13"), ("f", "13")]),
        // The longest name counts, whatever the order.
        ("/a=one,/a/in=two", &[("/a/f", "ok 1"), ("/a/in/f", "ok 3"), ("/a/inner", "2"), ("/a/data/f", "ok 5")]),
        ("/a/in=two,/a=one", &[("/a/f", "ok 1"), ("/a/in/f", "ok 3"), ("/a", "21"), ("/a/", "21")]),
        // A name with a `/` at its end, and one that is relative beside one that is not.
        ("/a/=one,a=two", &[("/a/f", "ok 1"), ("a/f", "ok 3"), ("./a/f", "ok 3"), ("b", "13")]),
    ];
    for (target, (dirs, paths)) in hosts().into_iter().flat_map(|t| cases.map(|c| (t, c))) {
        let encode = |s: &str| s.bytes().map(|b| format!("%{b:02x}")).collect::<String>();
        let input: String = paths.iter().map(|(path, _)| format!("read {} \n", encode(path))).collect();
        let ran = files(target, dirs, &dir, &input);
        let want: String = paths.iter().map(|(_, r)| r.replace("ok ", "ok %3") + "\n").collect();
        let got = ran.text().lines().map(|l| if l.starts_with("ok ") && !l.contains('%') { l.replace("ok ", "ok %3") } else { l.into() });
        assert_eq!(got.map(|l| l + "\n").collect::<String>(), want, "{target:?} {dirs}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// What is outside of the directories stays there, whatever the path.
#[test]
fn no_path_leads_out_of_a_directory() {
    for target in hosts() {
        let dir = Dir::new(&format!("sandbox-{target:?}"));
        std::fs::create_dir(dir.path("in")).expect("directory");
        std::fs::write(dir.path("secret"), "secret").expect("write");
        #[cfg(unix)]
        std::os::unix::fs::symlink("../secret", dir.path("in/link")).expect("link");
        // Without the link its name is one like any other.
        let link = if cfg!(unix) { "link" } else { ".." };
        let paths = ["../secret", "./../secret", "x/../../secret", link, "/../secret", "..", "../"];
        let input: String = paths
            .iter()
            .flat_map(|p| [format!("read {p} \n"), format!("write {p} x\n"), format!("remove {p} \n"), format!("rename {p} got\n")])
            .collect();
        let ran = files(target, ".=in", &dir, &input);
        assert_eq!(ran.status, Some(0), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
        assert_eq!(ran.text().lines().count(), input.lines().count());
        for (line, answer) in input.lines().zip(ran.text().lines()) {
            // The link itself is in the directory.
            let own = line.starts_with("remove link") || line.starts_with("rename link");
            assert!(own || answer.parse::<u32>().is_ok(), "{target:?} {line}: {answer}");
        }
        assert_eq!(std::fs::read(dir.path("secret")).expect("read"), b"secret");
    }
}

/// WASI has 64 bits without a sign for a time, and hosts give one before 1970 as if there were a sign.
#[test]
fn times_that_only_a_host_has() {
    let dir = Dir::new("ages");
    std::fs::write(dir.path("f"), "").expect("write");
    let p = program("crates/cli/tests/outside/files.vow");
    let most = i64::MAX as u64;
    let before = |seconds: u64| (seconds * 1_000_000_000).wrapping_neg();
    for (host, want) in [
        (0, 0),
        (most, i64::MAX),
        (most + 1, i64::MAX),
        (15_000_000_000_000_000_000, i64::MAX),
        // The last time of XFS, in 2486, and the first of file systems with 32 bits, in 1901.
        (16_299_260_424_999_999_999, i64::MAX),
        (before(1 << 31), -(1i64 << 31) * 1_000_000_000),
        (before(1), -1_000_000_000),
        (u64::MAX, -1),
    ] {
        let ran =
            run(p.command(Target::Wasi).env("WASI_FAKE", format!("{{\"modified\": \"{host}\"}}")).current_dir(&dir.0), b"modified f \n");
        assert_eq!(ran.text(), format!("ok {want}\n"), "{host}");
    }
}

/// A clock that fails while the program waits does not look like the end of the wait.
#[test]
fn a_clock_that_fails() {
    let text =
        "import \"std/time.vow\";\nproc main() -> i64 {\n  match time.sleep_until(time.monotonic()) { ok => 0, error(code) => code }\n}\n";
    let p = source("clock.vow", text);
    let dir = Dir::new("clock");
    assert_eq!(run(p.command(Target::Wasi).current_dir(&dir.0), b"").status, Some(0));
    // 28 is "invalid argument" in WASI.
    assert_eq!(run(p.command(Target::Wasi).env("WASI_FAKE", "{\"clock\": 28}").current_dir(&dir.0), b"").status, Some(22));
}

/// Hosts may refuse to wait for a stream, and may return from a wait at once. A program looks again as often as it has to, and its stack does not
/// grow with that: what is read and written is whole after 50,000 looks, and a pause is as long as it should be.
#[cfg(unix)]
#[test]
fn a_host_that_does_not_wait() {
    use std::io::{BufRead, BufReader, Read, Write};
    use std::os::unix::net::UnixStream;
    use std::process::Stdio;
    let copy = "proc main() -> i64 {\n  OPEN\n  match io.read_stdin() {\n    error(code) => code,\n    ok(s) => {\n      io.print_str(s);\n      Str.drop(s);\n      \
                for i in 0..30000 { io.print_i64(i); }\n      0\n    },\n  }\n}\n";
    let sleep = "import \"std/time.vow\";\nproc main() -> i64 { time.sleep(100000000); io.print_i64(7); 0 }\n";
    let long = "late\n".to_string() + &(0..30_000).map(|i| format!("{i}\n")).collect::<String>();
    // A program that opens files reads in another way.
    let plain = format!("import \"std/io.vow\";\n{}", copy.replace("OPEN", ""));
    let opens = format!(
        "import \"std/fs.vow\";\n{}",
        copy.replace("OPEN", "match fs.open(\"none\") { ok(h) => io.close(h), error(code) => io.Done.ok };")
    );
    let cases = [
        ("reads", &*plain, true, &*long),
        ("opens and reads", &*opens, true, &*long),
        ("writes", &*plain, false, &*long),
        ("sleeps", sleep, false, "7\n"),
    ];
    let dir = Dir::new("hurried");
    let run_all = |n: usize, options: Options| {
        for (k, (what, text, input_is_late, want)) in cases.into_iter().enumerate() {
            let what = format!("{what}, {options:?}");
            let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "p.vow", text);
            let module = dir.path(&format!("{n}-{k}.wasm"));
            std::fs::write(&module, vow_cli::build(&checked, vow_cli::Target::Wasi, &options).unwrap_or_else(|e| panic!("{e:?}")))
                .expect("write");
            let ends = || {
                let (ours, theirs) = UnixStream::pair().expect("a pair");
                theirs.set_nonblocking(true).expect("not to block");
                (ours, Stdio::from(std::os::fd::OwnedFd::from(theirs)))
            };
            let ((to, stdin), (mut from, stdout)) = (ends(), ends());
            // A program that has ended says below why.
            let give = |mut to: UnixStream| drop(to.write_all(b"late\n"));
            let to = if input_is_late {
                Some(to)
            } else {
                give(to);
                None
            };
            let mut command = Command::new("node");
            command.args(["--no-warnings", "--no-turbo-fast-api-calls"]).arg(root().join("crates/cli/tests/run_wasi.mjs")).arg(&module);
            command.env("WASI_FAKE", "{\"hurried\": true}").current_dir(&dir.0);
            let mut child = command.stdin(stdin).stdout(stdout).stderr(Stdio::piped()).spawn().expect("start");
            drop(command); // which has their ends, too
            let mut errors = BufReader::new(child.stderr.take().expect("stderr"));
            let mut said = Vec::new();
            // Nobody gives or takes anything before that.
            while !said.ends_with(b"50000 pauses\n") && errors.read_until(b'\n', &mut said).expect("read") > 0 {}
            if let Some(to) = to {
                give(to);
            }
            let mut got = String::new();
            from.read_to_string(&mut got).expect("read");
            errors.read_to_end(&mut said).expect("read");
            let status = child.wait().expect("wait").code();
            let said = String::from_utf8_lossy(&said);
            assert_eq!((status, &*said), (Some(0), "50000 pauses\n"), "{what}: {} bytes", got.len());
            assert!(got == want, "{what}: {} bytes and not {}", got.len(), want.len());
        }
    };
    let options = [Options::default(), Options { optimize: false, ..Default::default() }, Options { small: true, ..Default::default() }];
    std::thread::scope(|s| {
        for (n, options) in options.into_iter().enumerate() {
            let run_all = &run_all;
            s.spawn(move || run_all(n, options));
        }
    });
}

/// A handle that was opened for the other direction is a bad one, on every target and with every host.
#[test]
fn the_wrong_direction() {
    let text = "import \"std/fs.vow\";\nproc shut(r: io.Open, use: proc(ref h: io.Handle) -> i64) -> Unit {\n  match r {\n    error(code) => io.print_i64(1000 + code),\n    \
                ok(h) => {\n      io.print_i64(use(h));\n      io.close(h);\n    },\n  }\n}\n\
                proc main() -> i64 {\n  shut(fs.create(\"f\"), proc(ref h: io.Handle) => match io.read_all(h) {\n    ok(s) => { Str.drop(s); 0 },\n    error(code) => code,\n  });\n  \
                shut(fs.open(\"f\"), proc(ref h: io.Handle) => match io.write_all(h, \"x\") { ok => 0, error(code) => code });\n  0\n}\n";
    let p = source("direction.vow", text);
    let dir = Dir::new("direction");
    for target in [Target::Native, Target::Wasm, Target::Wasi] {
        let ran = run(p.command(target).current_dir(&dir.0), b"");
        assert!(ran.text().starts_with("9\n9\n"), "{target:?}: {}", ran.text());
    }
    if Command::new("bun").arg("--version").output().is_err() {
        println!("skipped: Bun is not installed");
        return;
    }
    let ran =
        run(Command::new("bun").arg(root().join("crates/cli/tests/run_wasi.mjs")).arg(p.build(Target::Wasi)).current_dir(&dir.0), b"");
    assert_eq!(ran.text(), "9\n9\n", "Bun: {}", String::from_utf8_lossy(&ran.stderr));
}

/// The names of the streams, where a host shows no `/dev` or cannot open them.
#[test]
fn streams_by_name() {
    let p = program("crates/cli/tests/outside/files.vow");
    let dir = Dir::new("streams");
    for target in hosts() {
        let ran = run(
            with(p, target, ".=.").current_dir(&dir.0),
            b"write %2fdev%2fstdout there%0a\nread %2fdev%2fnull \nread %2fdev%2fstdin \nlast",
        );
        assert!(ran.text().starts_with("there\n") && ran.text().contains("\n13\n"), "{target:?}: {}", ran.text());
        assert_eq!(ran.status, Some(0));
        let ran = run(with(program("examples/wc.vow"), target, "").arg("/dev/stdin").current_dir(&dir.0), b"a b\n");
        let said = String::from_utf8_lossy(&ran.stderr);
        assert_eq!((ran.status, ran.text()), (Some(0), "1 2 4 /dev/stdin\n"), "{target:?}: {said}");
    }
}

/// The host gets the low eight bits of what `main` returns, and nothing is lost of what was printed before.
#[test]
fn status_and_output() {
    let dir = Dir::new("status");
    // WASI 0.2 only has right and wrong.
    for (target, (result, status)) in hosts().into_iter().flat_map(|t| [(0, 0), (3, 3), (256, 0), (-1, 255), (300, 44)].map(|r| (t, r))) {
        let p = source(&format!("status{result}.vow"), &format!("proc main() -> i64 {{\n  io.print_i64({result});\n  {result}\n}}\n"));
        let ran = p.run::<&str>(target, &[], b"", &dir.0);
        assert_eq!((ran.status, ran.text()), (Some(status_on(target, status)), &format!("{result}\n")[..]), "{target:?}");
    }
    let numbers = "proc main() -> i64 {\n  io.print_i64(-9223372036854775807 - 1);\n  io.print_i64(9223372036854775807);\n  io.print_i64(-10);\n  io.print_i64(10);\n  io.print_i64(-9);\n  0\n}\n";
    std::fs::write(dir.path("file"), "").expect("write");
    for target in hosts() {
        let ran = source("numbers.vow", numbers).run::<&str>(target, &[], b"", &dir.0);
        assert_eq!(ran.text(), "-9223372036854775808\n9223372036854775807\n-10\n10\n-9\n", "{target:?}");
        // An output that nobody can write to ends the program with status 1.
        let broken = match target {
            // It says of every output that it was written to.
            Target::Jco => continue,
            // It says so of a file that is only open for reading, but not of one that is full.
            Target::Wasmtime if cfg!(target_os = "linux") => std::fs::File::create("/dev/full").expect("open"),
            Target::Wasmtime => continue,
            _ => std::fs::File::open(dir.path("file")).expect("open"),
        };
        let status = source("numbers.vow", numbers).command(target).stdout(broken).status().expect("run");
        assert_eq!(status.code(), Some(1), "{target:?}");
    }
}

/// A sum that does not fit ends the program as elsewhere: what was printed before is there, then the message, and the status is 134.
/// A module for its exports has no `_start`, and no name of this is seen from outside.
#[test]
fn a_sum_that_does_not_fit() {
    let dir = Dir::new("sums");
    for (what, sum) in [("sum", "n + 4611686018427387904"), ("difference", "-4611686018427387905 - n"), ("product", "n * 2")] {
        let text = format!("fn far(n: i64) -> i64 {{ {sum} }}\nproc main() -> i64 {{\n  print_line(\"before\");\n  io.print_i64(far(4611686018427387904));\n  3\n}}\n");
        let p = source(&format!("far-{what}.vow"), &text);
        let [there, here] = [Target::Native, Target::Wasi].map(|t| p.run::<&str>(t, &[], b"", &dir.0));
        let message = String::from_utf8_lossy(&here.stderr);
        assert_eq!((here.status, here.text()), (Some(134), "before\n"), "{what}: {message}");
        assert!(message.contains(&format!("the {what} does not fit")), "{what}: {message}");
        // The native program is lowered without the places here.
        for target in hosts_of_two() {
            let ran = p.run::<&str>(target, &[], b"", &dir.0);
            assert_eq!((ran.status, ran.text(), &ran.stderr[..]), (Some(1), "before\n", &here.stderr[..]), "{target:?} {what}");
        }
        let place = format!("far-{what}.vow:1:25: ");
        assert_eq!((there.status, &*message), (Some(134), &*format!("{place}{}", String::from_utf8_lossy(&there.stderr))), "{what}");
        for options in [Options::default(), Options { optimize: false, ..Options::default() }] {
            let module = build_with(&text, &options).expect("built");
            assert_eq!(interface(&module).1, ["main", "_start", "memory"], "{what}");
            std::fs::write(dir.path("m.wasm"), &module).expect("write");
            let script = root().join("crates/cli/tests/run_wasi.mjs");
            let ran = run(Command::new("node").arg("--no-warnings").arg(script).arg("m.wasm").current_dir(&dir.0), b"");
            assert_eq!(
                (ran.status, String::from_utf8_lossy(&ran.stderr).into_owned()),
                (Some(134), message.replace(&format!("far-{what}.vow"), "p.vow"))
            );
        }
    }
    let (_, exports) = interface(&build("export fn double(n: i64) -> i64 { n * 2 }\n").expect("built"));
    assert_eq!(exports, ["main", "double", "memory"]);
}

fn build(text: &str) -> Result<Vec<u8>, String> {
    build_with(text, &Options::default())
}

fn build_with(text: &str, options: &Options) -> Result<Vec<u8>, String> {
    let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "p.vow", text);
    assert!(checked.ok(), "{:?}", checked.diags);
    vow_cli::build(&checked, vow_cli::Target::Wasi, options)
        .map_err(|d| d.iter().map(|d| format!("{} {}", d.code, d.message)).collect::<Vec<_>>().join("\n"))
}

/// The modules and names that a module imports, and the names that it exports, each with its kind.
fn interface(module: &[u8]) -> (Vec<String>, Vec<String>) {
    let (mut imports, mut exports, mut at) = (Vec::new(), Vec::new(), 8);
    let number = |at: &mut usize| {
        let (mut n, mut shift) = (0, 0);
        loop {
            let b = module[*at];
            *at += 1;
            n |= usize::from(b & 127) << shift;
            shift += 7;
            if b < 128 {
                return n;
            }
        }
    };
    let name = |at: &mut usize| {
        let n = number(at);
        *at += n;
        String::from_utf8(module[*at - n..*at].to_vec()).expect("a name")
    };
    while at < module.len() {
        let kind = module[at];
        at += 1;
        let size = number(&mut at);
        let mut p = at;
        at += size;
        if kind == 2 {
            for _ in 0..number(&mut p) {
                let from = name(&mut p);
                imports.push(format!("{from}.{}", name(&mut p)));
                assert_eq!(module[p], 0, "only functions are imported");
                p += 1;
                number(&mut p);
            }
        } else if kind == 7 {
            for _ in 0..number(&mut p) {
                exports.push(name(&mut p));
                p += 1;
                number(&mut p);
            }
        }
    }
    (imports, exports)
}

/// A module asks its host for what it uses and for nothing else, least of all for `vow.*`.
#[test]
fn what_a_module_imports() {
    let of = |names: &[&str]| names.iter().map(|n| format!("wasi_snapshot_preview1.{n}")).collect::<Vec<_>>();
    let (imports, exports) = interface(&build("proc main() -> i64 { 0 }\n").expect("built"));
    assert_eq!((imports, exports), (of(&["proc_exit"]), ["main", "_start", "memory"].map(String::from).to_vec()));
    let (mut imports, _) =
        interface(&build("proc main() -> i64 { print(1); let s = Str.push(\"\", 'a'); Str.drop(s); 0 }\n").expect("built"));
    imports.sort();
    // The second is for a pipe that does not block.
    assert_eq!(imports, of(&["fd_write", "poll_oneoff", "proc_exit"]));
    // A program without `main` is there for its exports. A function that it has from its host is imported as it says.
    let text = "extern proc next(n: i64) -> i64 = \"host\" \"next\";\nexport proc twice(n: i64) -> i64 { next(next(n)) }\n";
    let (imports, exports) = interface(&build(text).expect("built"));
    assert!(imports.contains(&"host.next".into()), "{imports:?}");
    assert!(exports.contains(&"twice".into()) && !exports.contains(&"_start".into()), "{exports:?}");
}

#[test]
fn what_such_a_host_does_not_have_is_an_error() {
    let spawn = std::fs::read_to_string(root().join("examples/http_server.vow")).expect("read");
    assert!(build(&spawn).expect_err("threads").starts_with("E3900 not supported on this target: WASI preview 1 has no threads"));
    let socket = "import \"std/net.vow\";\nproc main() -> i64 {\n  match net.listen(net.local(0)) {\n    ok(l) => { net.close_listener(l); 0 },\n    error(code) => code,\n  }\n}\n";
    assert!(build(socket)
        .expect_err("sockets")
        .starts_with("E3900 not supported on this target: WASI preview 1 has no way to open a socket"));
    assert!(build("export proc _start() -> i64 { 0 }\nproc main() -> i64 { 0 }\n").expect_err("a name").starts_with("E3057"));
}

/// The secret of the hash maps is drawn by the host, once for each run.
#[test]
fn maps_have_a_secret() {
    let text = "import \"std/table.vow\";\nproc main() -> i64 {\n  io.print_i64(table.secret0());\n  io.print_i64(table.secret0());\n  io.print_i64(table.secret4());\n  0\n}\n";
    let checked = vow_cli::check_program(vow_cli::new_checker(true, false), "s.vow", text);
    if !checked.ok() {
        panic!("{:?}", checked.diags);
    }
    let dir = Dir::new("secret");
    for target in hosts() {
        let once = || source("secret.vow", text).run::<&str>(target, &[], b"", &dir.0).text().to_string();
        let (a, b) = (once(), once());
        let words: Vec<&str> = a.lines().collect();
        assert!(words[0] == words[1] && words[0] != words[2] && a != b, "{target:?}: {a} {b}");
    }
}

/// A command that runs a program in wasmtime, with the directory where it starts and nothing else.
fn wasmtime(p: &outside::Program, options: &[&str]) -> Option<Command> {
    let Some(host) = std::env::var_os("VOW_WASMTIME") else {
        println!("skipped: VOW_WASMTIME does not name a wasmtime");
        return None;
    };
    let mut c = Command::new(host);
    c.args(["run", "--dir", "."]).args(options).arg(p.build(Target::Wasi));
    Some(c)
}

/// Links are read as elsewhere. Where the program runs nobody can say, so that is an error, also with a `PWD`.
#[cfg(unix)]
#[test]
fn links_and_no_directory_to_run_in() {
    let dir = Dir::new("links");
    std::fs::create_dir_all(dir.path("a/b")).expect("directories");
    std::fs::write(dir.path("a/b/f"), "").expect("a file");
    for (name, to) in [("l", "a/b"), ("a/up", ".."), ("a/b/root", "/l/f")] {
        std::os::unix::fs::symlink(to, dir.path(name)).expect("a link");
    }
    let p = program("crates/cli/tests/outside/paths.vow");
    let want = "error 38\nerror 38\na/b\n/a/b\na/b\n/a/b/f\nerror 22\n/\n..\n/a/b\na/b\nerror 2\nerror 2\nerror 38\nerror 22\n";
    for target in hosts() {
        let mut c = with(p, target, "/=.,.=.");
        c.env("PWD", "/a").args(["l", "/l", "/l/f", "/a/up", "/a/up/l", "/none", "a"]).current_dir(&dir.0);
        let ran = run(&mut c, b"");
        assert_eq!((ran.text(), ran.status), (want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// The examples print what they print elsewhere, and end with the same status.
#[test]
fn examples_in_wasmtime() {
    let dir = Dir::new("wasmtime");
    for name in ["bank", "config", "csv", "dates", "floats", "generic", "handlers", "links", "script", "strings", "tokens", "word_index"] {
        let Some(mut c) = wasmtime(program(&format!("examples/{name}.vow")), &[]) else { return };
        let ran = run(c.current_dir(&dir.0), b"");
        let expected = std::fs::read_to_string(root().join(format!("examples/{name}.expected"))).expect("read");
        let (text, main) = expected.trim_end().rsplit_once('\n').expect("two lines");
        let status = main.strip_prefix("main: ").and_then(|n| n.parse::<i64>().ok()).expect("a status") & 255;
        assert_eq!(ran.text(), format!("{text}\n"), "{name}: {}", String::from_utf8_lossy(&ran.stderr));
        // It has no statuses from 126 on, and ends with another one for them.
        assert!(ran.status == Some(status as i32) || status > 125 && ran.status != Some(0), "{name}: {:?} and not {status}", ran.status);
    }
}

/// Files, arguments, the environment, clocks and random numbers.
#[test]
fn the_outside_world_in_wasmtime() {
    let p = program("crates/cli/tests/outside/files.vow");
    let Some(mut c) = wasmtime(p, &[]) else { return };
    let input = "write a hello\nread a \nappend a %20you\nread a \nnew a x\nnew b x\npatch a XY\nread a \ncopy a c\nread c \nread none \n\
                 mkdir d \nmkdir d \nmkdirs d/e/f \nwrite d/g 1\nwrite d/a-longer-name 2\nlist d \nlist . \nlist a \nrmdir d \nrename c d/c\n\
                 stat d \nstat d/c \nstat none \nexists d/c \nexists c \nremove d/c \nremove d/c \nread d \nread \n";
    let (native, there) = (Dir::new("native"), Dir::new("there"));
    let want = p.run::<&str>(Target::Native, &[], input.as_bytes(), &native.0);
    let ran = run(c.current_dir(&there.0), input.as_bytes());
    assert_eq!((ran.status, ran.text()), (Some(0), want.text()), "{}", String::from_utf8_lossy(&ran.stderr));
    // A list of many files, whose entries come in several pieces.
    std::fs::create_dir(there.path("many")).expect("directory");
    for i in 0..3000 {
        std::fs::write(there.path(&format!("many/{i:050}")), "").expect("write");
    }
    let ran = run(wasmtime(p, &[]).expect("wasmtime").current_dir(&there.0), b"list many \nread %2fetc%2fpasswd \nread ../native/a \n");
    let lines: Vec<&str> = ran.text().lines().collect();
    let names: std::collections::BTreeSet<&str> = lines[0].trim_start_matches("ok ").split_terminator(',').collect();
    assert_eq!((names.len(), lines[0].matches(',').count()), (3000, 3000));
    assert_eq!((ran.status, lines.len()), (Some(0), 3), "{:?}", &lines[1..]);
    assert!(lines[1..].iter().all(|l| l.parse::<u32>().is_ok()), "{:?}", &lines[1..]);

    let p = program("crates/cli/tests/outside/environment.vow");
    let mut c = wasmtime(p, &["--env", "VOW_TEST=a=b", "--env", "VOW_TEST_EMPTY="]).expect("wasmtime");
    let ran = run(c.args(["a", "", "x y", "\u{fc}"]).current_dir(&there.0), b"");
    assert_eq!(
        (ran.status, ran.text()),
        (Some(0), "a\n\nx y\n\u{fc}\na=b\n\nmissing\n0\n0\nend\n"),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
}

/// The outside world of WASI 0.2: the same program does there what it does natively.
#[test]
fn the_outside_world_of_two() {
    let p = program("crates/cli/tests/outside/files.vow");
    let input = "write a hello\nread a \nappend a %20you\nread a \nnew a x\nnew b x\npatch a XY\nread a \ncopy a c\nread c \nread none \n\
                 mkdir d \nmkdir d \nmkdirs d/e/f \nwrite d/g 1\nwrite d/a-longer-name 2\nlist d \nlist . \nlist a \nrmdir d \nrename c d/c\n\
                 stat d \nstat d/c \nstat none \nexists d/c \nexists c \nremove d/c \nremove d/c \nread d \nread \n";
    let native = Dir::new("native-of-two");
    let want = p.run::<&str>(Target::Native, &[], input.as_bytes(), &native.0);
    for target in hosts_of_two() {
        let there = Dir::new(&format!("there-{target:?}"));
        let ran = run(with(p, target, ".=.").current_dir(&there.0), input.as_bytes());
        assert_eq!((ran.status, ran.text()), (Some(0), want.text()), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
        // Names that are no text: WASI has no way to say them.
        #[cfg(target_os = "linux")]
        {
            use std::os::unix::ffi::OsStrExt;
            std::fs::create_dir(there.path("odd")).expect("directory");
            std::fs::write(there.path("odd").join(std::ffi::OsStr::from_bytes(b"\xff")), "").expect("write");
            let ran = run(with(p, target, ".=.").current_dir(&there.0), b"read odd/%ff \nwrite odd/%ff x\nread a \n");
            let lines: Vec<&str> = ran.text().lines().collect();
            assert_eq!(lines, ["84", "84", "ok helXY%20you"], "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
        }
    }
}

/// Nothing that a program opens in WASI 0.2 stays with the host: 500 rounds with every kind of it, where the host holds only a few.
#[test]
fn nothing_is_left_with_the_host() {
    let p = program("crates/cli/tests/outside/given_back.vow");
    // Only this host can be told how many it may hold.
    let Some(wasmtime) = std::env::var_os("VOW_WASMTIME") else {
        println!("skipped: VOW_WASMTIME is not set");
        return;
    };
    let dir = Dir::new("given-back");
    let mut c = Command::new(wasmtime);
    c.args(["run", "--allow-precompiled", "--dir", ".", "-S", "inherit-network,max-resources=20", "-S", "max-component-handles=20"]);
    let ran = run(c.arg(p.build(Target::Wasmtime)).current_dir(&dir.0), b"");
    assert_eq!((ran.status, ran.text()), (Some(0), "500"), "{}", String::from_utf8_lossy(&ran.stderr));
}

/// Files used for something else than what they were opened for, two handles that append to one file, places that not every host can say, and handles
/// that are no files.
#[test]
fn what_a_file_was_opened_for() {
    let want = "log: from-a B from-a B from-a B \ncut: 0\nlog: from+a+b\nappend: error 9\nwrite: 0\nto write: error 9\nfar: 22\nlarge: 27\nwrite: 0\n\
                far: startx\nto read: 9\nresize: 22\nentries of a file: error 20\ndirectory: error 21\ndirectory at 3: error 21\nentries: true\n\
                to a directory: 9\nentries of a text: error 20\nto a text: 9\nentries of the input: error 20\nnew: hello\n";
    let own = if cfg!(target_os = "linux") { vec![Target::Native] } else { vec![] };
    for target in own.into_iter().chain(hosts_of_two()) {
        let dir = Dir::new(&format!("opened-for-{target:?}"));
        let ran = program("crates/cli/tests/outside/opened_for.vow").run::<&str>(target, &[], b"", &dir.0);
        assert_eq!((ran.text(), ran.status), (want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// A wait for standard input ends when it should, although a host may say at once that there is something, and what came is read afterwards.
#[test]
fn a_deadline_for_the_input() {
    use std::io::Write;
    let text = "import \"std/task.vow\";\nproc main() -> i64 {\n  let ok(h) = io.stdin() else { error(code) => code };\n  \
                let from = time.monotonic();\n  let k = task.new_for(200000000);\n  \
                let first = match task.ready(k, h, false, 0) { ok => 0, error(code) => code };\n  \
                print_line($\"{first} {200000000 <= time.monotonic() - from}\");\n  task.drop(k);\n  let k = task.new_for(60000000000);\n  \
                let second = match task.ready(k, h, false, 0) { ok => 0, error(code) => code };\n  task.drop(k);\n  \
                match io.read_all(h) {\n    ok(s) => { print_line($\"{second} {s}\"); Str.drop(s) },\n    error(code) => print_line($\"error {code}\"),\n  };\n  \
                io.close(h);\n  0\n}\n";
    let p = source("quiet.vow", text);
    let dir = Dir::new("quiet");
    for target in hosts_of_two() {
        let mut command = with(p, target, ".=.");
        let pipe = std::process::Stdio::piped;
        let mut child = command.current_dir(&dir.0).stdin(pipe()).stdout(pipe()).stderr(pipe()).spawn().expect("start");
        let mut to = child.stdin.take().expect("stdin");
        let from = std::io::BufReader::new(child.stdout.take().expect("stdout"));
        let (told, said) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            for line in std::io::BufRead::lines(from).map_while(Result::ok) {
                let _ = told.send(line);
            }
        });
        let mut line = || {
            said.recv_timeout(std::time::Duration::from_secs(60)).unwrap_or_else(|_| {
                let _ = child.kill();
                let ended = child.wait();
                panic!("{target:?} says nothing: {ended:?}")
            })
        };
        // It has given up by then, also on a slow machine, or it would say 0.
        let first = line();
        to.write_all(b"late").expect("write");
        drop(to);
        let second = line();
        assert_eq!((&*first, &*second, child.wait().expect("wait").code()), ("125 true", "0 late", Some(0)), "{target:?}");
    }
}

/// A pipe leads to another program, and there is none: the public call says so. The one behind a token is not that of a program.
#[test]
fn there_are_no_pipes() {
    let text = "import \"std/process.vow\";\nimport \"std/task.vow\";\nproc main() -> i64 {\n  let t = task.new_for(1000000);\n  \
                task.wait(t);\n  task.drop(t);\n  match process.pipe_once(Bytes.new(8, 0)) {\n    \
                ok(b, r, w) => { Bytes.drop(b); io.close(r); io.close(w); print_line(\"there\") },\n    \
                error(b, code) => { Bytes.drop(b); print_line($\"error {code}\") },\n  };\n  0\n}\n";
    let p = source("pipes.vow", text);
    let dir = Dir::new("pipes");
    for target in hosts_of_two() {
        let ran = run(with(p, target, "").current_dir(&dir.0), b"");
        assert_eq!((ran.text(), ran.status), ("error 38\n", Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// No host writes behind the last place that all of them can say. Few file systems have files of that size, and the one in memory is one.
#[test]
fn the_far_end_of_a_file() {
    let four = "error 27\nerror 27\nerror 27\n";
    let want = format!("at 9007199252643840\nwrote 1048576\n{four}first 115\n{four}error 27\n");
    let at = std::path::PathBuf::from(format!("/dev/shm/vow-far-{}", std::process::id()));
    if std::fs::create_dir(&at).is_err() {
        println!("skipped: there is no /dev/shm");
        return;
    }
    let ran: Vec<_> = (hosts_of_two().into_iter())
        .map(|target| (target, program("crates/cli/tests/outside/far_end.vow").run::<&str>(target, &[], b"", &at)))
        .collect();
    std::fs::remove_dir_all(&at).expect("remove");
    for (target, ran) in ran {
        assert_eq!((ran.text(), ran.status), (&*want, Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}

/// A function of a program with the name of one of the runtime is one of the program.
#[test]
fn a_name_of_the_runtime() {
    let p = source("rt.vow", "proc rt.handle() { print_line(\"mine\") }\nproc main() -> i64 {\n  rt.handle();\n  0\n}\n");
    let dir = Dir::new("rt");
    for target in outside::with_wasi() {
        let ran = p.run::<&str>(target, &[], b"", &dir.0);
        assert_eq!((ran.text(), ran.status), ("mine\n", Some(0)), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    }
}
