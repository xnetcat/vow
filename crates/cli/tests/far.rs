//! What `vow` does with the network, from a server on this machine: `vow run URL` and `vow update`. And `vow completions`.

mod common;
use common::*;

use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

const LIMIT: Duration = Duration::from_secs(120);

/// Serves `files`, by path, until the test ends: with status 200, or what a path says that starts with `/to`: the way to another.
fn serve(files: Vec<(String, Vec<u8>)>) -> String {
    let listener = TcpListener::bind("127.0.0.1:0").expect("a port");
    let base = format!("http://{}", listener.local_addr().expect("an address"));
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { continue };
            let mut head = Vec::new();
            let mut b = [0; 1];
            while !head.ends_with(b"\r\n\r\n") && stream.read(&mut b).is_ok_and(|n| n == 1) {
                head.push(b[0]);
            }
            let head = String::from_utf8_lossy(&head).into_owned();
            let path = head.split(' ').nth(1).unwrap_or_default().split('?').next().unwrap_or_default();
            let found = files.iter().find(|f| f.0 == path);
            let (status, more) = match found {
                Some((p, to)) if p.starts_with("/to") => ("302 Found", format!("Location: {}\r\n", String::from_utf8_lossy(to))),
                Some(_) => ("200 OK", String::new()),
                None => ("404 Not Found", String::new()),
            };
            let body = found.map_or(&[][..], |f| &f.1);
            let _ = write!(stream, "HTTP/1.1 {status}\r\n{more}Content-Length: {}\r\nConnection: close\r\n\r\n", body.len());
            let _ = stream.write_all(body);
        }
    });
    base
}

const PROGRAM: &str = "import \"std/env.vow\";\nimport \"std/text.vow\";\nproc main() -> i64 {\n  io.print_str(\"from afar\\n\");\n  match env.args() { ok(l) => { let n = text.length(l); text.drop_list(l); n }, error(code) => 99 }\n}\n";

#[test]
fn a_program_from_an_address() {
    let digest = |b: &[u8]| vow_kernel::sha256(b).iter().map(|b| format!("{b:02x}")).collect::<String>();
    let base = serve(vec![
        ("/a/prog.vow".into(), PROGRAM.into()),
        ("/two.vow".into(), "import \"prog.vow\";\nproc main() -> i64 { 0 }\n".into()),
        ("/bad.vow".into(), "proc main() -> i64 { true }\n".into()),
        ("/bytes.vow".into(), vec![0xFF, 0xFE]),
        ("/to-file".into(), b"file:///etc/hostname".to_vec()),
        ("/to-prog".into(), b"/a/prog.vow".to_vec()),
    ]);
    let run = |path: &str, args: &[&str]| vow(&[&["run", &format!("{base}{path}")], args].concat());
    let out = run("/a/prog.vow", &["--", "x", "y"]);
    // `main` gives the number of arguments, the program's own name among them or not.
    assert!(matches!(out.status, Some(2 | 3)), "{:?} {}{}", out.status, out.stdout, out.stderr);
    assert_eq!(out.stdout, "from afar\n");
    let told = format!("/a/prog.vow (SHA-256 {}) reaches: arguments output", digest(PROGRAM.as_bytes()));
    assert!(out.stderr.contains(&told), "{}", out.stderr);
    assert_eq!(run("/to-prog", &[]).stdout, "from afar\n");
    let right = run(&format!("/a/prog.vow#sha256={}", digest(PROGRAM.as_bytes())), &[]);
    assert_eq!(right.stdout, "from afar\n", "{}", right.stderr);
    for (path, status, says) in [
        (format!("/a/prog.vow#sha256={}", "0".repeat(64)), 126, "has the SHA-256"),
        ("/none.vow".to_string(), 126, "cannot download"),
        ("/to-file".into(), 126, "cannot download"),
        ("/two.vow".into(), 125, "prog.vow"),
        ("/bad.vow".into(), 125, "E2002"),
        ("/bytes.vow".into(), 126, "UTF-8"),
    ] {
        let out = run(&path, &[]);
        assert!(
            out.status == Some(status) && out.stderr.contains(says) && out.stdout.is_empty(),
            "{path}: {:?} {}",
            out.status,
            out.stderr
        );
    }
    let out = vow(&["check", &format!("{base}/a/prog.vow")]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let out = vow(&["build", &format!("{base}/a/prog.vow")]);
    assert!(out.status == Some(2) && out.stderr.contains("takes a file"), "{}", out.stderr);
    let out = vow(&["run", "http://example.org/x.vow"]);
    assert!(out.status == Some(126) && out.stderr.contains("https://"), "{}", out.stderr);
}

/// An archive with a `vow` that says it has this version.
fn archive(dir: &Path, version: &str) -> Vec<u8> {
    let at = dir.join(format!("made-{version}"));
    std::fs::create_dir_all(&at).expect("a directory");
    let file = at.join("vow");
    std::fs::write(&file, format!("#!/bin/sh\necho 'vow {version}'\n")).expect("write");
    // As it may come: who may start it is for the update to say.
    let made = Command::new("tar").args(["-czf"]).arg(at.join("a.tar.gz")).arg("-C").arg(&at).arg("vow").status().expect("tar");
    assert!(made.success());
    std::fs::read(at.join("a.tar.gz")).expect("the archive")
}

#[test]
fn an_update_replaces_the_executable() {
    let triple = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", arch) => format!("{arch}-unknown-linux-musl"),
        (_, arch) => format!("{arch}-apple-darwin"),
    };
    let name = format!("vow-{triple}.tar.gz");
    let dir = TempDir::new("update");
    let digest = |b: &[u8]| vow_kernel::sha256(b).iter().map(|b| format!("{b:02x}")).collect::<String>();
    let own = env!("CARGO_PKG_VERSION");
    let release = |version: &str, wrong: bool| {
        let bytes = archive(dir.path("").as_path(), version);
        let sum = if wrong { "0".repeat(64) } else { digest(&bytes) };
        serve(vec![("/SHA256SUMS".into(), format!("{sum}  {name}\n").into_bytes()), (format!("/{name}"), bytes)])
    };
    let exe = dir.path("bin/vow");
    std::fs::create_dir_all(exe.parent().expect("a directory")).expect("a directory");
    let update = |base: &str, args: &[&str]| {
        // A copy: the update replaces it.
        std::fs::copy(vow_bin(), &exe).expect("a copy");
        let out = run_cmd(Command::new(&exe).arg("update").args(args).env("VOW_BASE_URL", base), LIMIT);
        let now = run_cmd(Command::new(&exe).arg("--version"), LIMIT).stdout;
        let left = std::fs::read_dir(exe.parent().expect("a directory")).expect("it reads").count();
        assert_eq!(left, 1, "something is left beside it");
        (out, now)
    };
    let same = format!("vow {own}\n");

    let newer = release("99.0.0", false);
    let (out, now) = update(&newer, &["--check"]);
    assert!(out.status == Some(1) && out.stdout.contains("vow 99.0.0 is there") && now == same, "{}{}", out.stdout, out.stderr);
    let (out, now) = update(&newer, &[]);
    assert!(out.status == Some(0) && now == "vow 99.0.0\n", "{}{}", out.stdout, out.stderr);
    for (version, says) in [(own, "is the newest release"), ("0.0.1", "the newest release is 0.0.1")] {
        let (out, now) = update(&release(version, false), &[]);
        assert!(out.status == Some(0) && out.stdout.contains(says) && now == same, "{}{}", out.stdout, out.stderr);
    }
    // Nothing is changed by what is broken.
    let broken = serve(vec![
        ("/SHA256SUMS".into(), format!("{}  {name}\n", digest(b"no archive")).into_bytes()),
        (format!("/{name}"), b"no archive".to_vec()),
    ]);
    let without = serve(vec![("/SHA256SUMS".into(), b"\n".to_vec())]);
    for (base, says) in [
        (release("99.0.1", true), "the checksum of"),
        (release("no-version", false), "does not run on this system"),
        (broken, "does not hold the file"),
        (without, "has no vow-"),
        (serve(Vec::new()), "cannot download"),
    ] {
        let (out, now) = update(&base, &[]);
        assert!(out.status == Some(2) && out.stderr.contains(says) && now == same, "{says}: {}{}", out.stdout, out.stderr);
    }
    // What cargo made is not touched. Never tried on the one of these tests, which a mistake would replace for all of them.
    for (at, beside, says) in [
        ("new/debug", &["new/debug/.cargo-lock"][..], "built by cargo"),
        ("old/debug", &["old/debug/deps/x", "old/debug/.fingerprint/x"], "built by cargo"),
        ("home/bin", &["home/.crates.toml"], "installed by cargo"),
    ] {
        let exe = dir.path(at).join("vow");
        for file in beside.iter().map(|f| dir.path(f)).chain([exe.clone()]) {
            std::fs::create_dir_all(file.parent().expect("a directory")).expect("a directory");
            std::fs::write(file, "").expect("it writes");
        }
        std::fs::copy(vow_bin(), &exe).expect("a copy");
        let out = run_cmd(Command::new(&exe).arg("update").env("VOW_BASE_URL", &newer), LIMIT);
        assert!(out.status == Some(2) && out.stderr.contains(says), "{at}: {}{}", out.stdout, out.stderr);
        assert_eq!(run_cmd(Command::new(&exe).arg("--version"), LIMIT).stdout, same, "{at}");
    }
    // And the layout that this cargo has is one of them.
    let real = vow_bin();
    let beside = Path::new(&real).parent().expect("a directory");
    assert!(beside.join(".cargo-lock").is_file(), "{}", beside.display());
}

/// What bash offers for a line, sorted: files come in the order of the directory, and bash sorts what it shows.
fn offered(script: &Path, words: &[&str]) -> Vec<String> {
    let words: Vec<String> = words.iter().map(|w| format!("'{w}'")).collect();
    let line = format!(
        "source '{}'; COMP_WORDS=({}); COMP_CWORD={}; _vow; printf '%s\\n' \"${{COMPREPLY[@]}}\"",
        script.display(),
        words.join(" "),
        words.len() - 1
    );
    let out = run_cmd(Command::new("bash").args(["--norc", "-c", &line]).current_dir(script.parent().expect("a directory")), LIMIT);
    assert_eq!(out.stderr, "");
    let mut all: Vec<String> = out.stdout.lines().filter(|l| !l.is_empty()).map(String::from).collect();
    all.sort();
    all
}

#[test]
fn shells_complete_commands_options_and_files() {
    let dir = TempDir::new("completions");
    let script = dir.path("vow.bash");
    for shell in ["bash", "zsh", "fish"] {
        let out = vow(&["completions", shell]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        for command in ["check", "test", "update", "completions"] {
            assert!(out.stdout.contains(command), "{shell}: {command}");
        }
        let file = dir.path(&format!("vow.{shell}"));
        std::fs::write(&file, &out.stdout).expect("write");
        // Whoever has the shell can read it.
        let flag = if shell == "fish" { "--no-execute" } else { "-n" };
        if let Ok(read) = Command::new(shell).arg(flag).arg(&file).output() {
            assert!(read.status.success(), "{shell}: {}", String::from_utf8_lossy(&read.stderr));
        }
    }
    assert_eq!(vow(&["completions", "tcsh"]).status, Some(2));
    assert_eq!(vow(&["completions"]).status, Some(2));

    for name in ["a b.vow", "main.vow", "main.txt"] {
        std::fs::write(dir.path(name), "").expect("write");
    }
    std::fs::create_dir(dir.path("more")).expect("a directory");
    assert_eq!(offered(&script, &["vow", "pro"]), ["profile"]);
    assert_eq!(offered(&script, &["vow", "test", "--fi"]), ["--filter"]);
    assert_eq!(offered(&script, &["vow", "check", "--ta"]), [""; 0]);
    assert_eq!(offered(&script, &["vow", "build", "--target", "li"]), ["linux-arm64", "linux-x86_64"]);
    assert_eq!(offered(&script, &["vow", "check", "m"]), ["main.vow", "more"]);
    assert_eq!(offered(&script, &["vow", "check", "a"]), ["a b.vow"]);
    assert_eq!(offered(&script, &["vow", "run", "main.vow", "--", "main."]), ["main.txt", "main.vow"]);
    assert_eq!(offered(&script, &["vow", "help", "upd"]), ["update"]);
}
