//! Real windows: `--window`. The windows of these tests are worked by a script (`VOW_WINDOW`), which nobody sees.
#![cfg(target_os = "macos")]

mod common;

use common::*;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

struct Work(PathBuf);

impl Work {
    fn new(name: &str) -> Work {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("window-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("create work dir");
        Work(dir)
    }

    fn build(&self, file: &str, target: &str) -> PathBuf {
        let exe = self.0.join(format!("{target}-program"));
        let res = vow(&["build", "--window", root().join(file).to_str().unwrap(), "--target", target, "-o", exe.to_str().unwrap()]);
        assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
        exe
    }

    /// Runs the program with the script in a home of its own, and returns the folder that it stored things in.
    fn run(&self, exe: &Path, home: &str, script: &str) -> PathBuf {
        let home = self.0.join(home);
        std::fs::create_dir_all(&home).expect("create home");
        let file = home.join("script.txt");
        std::fs::write(&file, script).expect("write");
        let mut cmd = std::process::Command::new(exe);
        cmd.env("VOW_WINDOW", &file).env("TMPDIR", &home);
        let res = run_cmd(&mut cmd, std::time::Duration::from_secs(60));
        assert!(!res.timed_out, "the script did not end: {}{}", res.stdout, res.stderr);
        assert_eq!((res.status, &*res.stdout, &*res.stderr), (Some(0), "", ""));
        home.join("vow-window")
    }
}

impl Drop for Work {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn read(dir: &Path, key: &str) -> String {
    std::fs::read_to_string(dir.join(format!("{key}.txt"))).unwrap_or_else(|e| panic!("{key}: {e}"))
}

const PROGRAM: &str = "crates/cli/tests/ui/window.vow";

#[test]
fn keys_the_clipboard_and_an_input_method() {
    let work = Work::new("keys");
    let exe = work.build(PROGRAM, native());
    let script = "size 420 400\npress 200 65\ntext Åse\nkey Meta+a\nkey Meta+c\nkey ArrowRight\nkey Meta+v\nkey Shift+ArrowLeft\n\
                  key Backspace\nkey Tab\nwork か\nwork かん\ntext 漢字\nwork x\npress 200 65\ntext !\nquit\n";
    let dir = work.run(&exe, "a", script);
    assert_eq!(read(&dir, "typed"), "ÅseÅs!");
    // What an input method had begun stays when the focus goes away.
    assert_eq!(read(&dir, "noted"), "漢字x");
    // The next start finds what was stored.
    let dir = work.run(&exe, "a", "stored before\n");
    assert_eq!(read(&dir, "before"), "ÅseÅs!");
}

#[test]
fn requests() {
    let server = std::net::TcpListener::bind("127.0.0.1:0").expect("listen");
    let port = server.local_addr().expect("address").port();
    std::thread::spawn(move || {
        for stream in server.incoming().flatten() {
            let mut stream = stream;
            let (mut got, mut buf) = (Vec::new(), [0; 4096]);
            let (head, body) = loop {
                let n = stream.read(&mut buf).unwrap_or(0);
                got.extend_from_slice(&buf[..n]);
                let text = String::from_utf8_lossy(&got).to_string();
                if let Some((head, body)) = text.split_once("\r\n\r\n") {
                    let lower = head.to_lowercase();
                    let long = lower.lines().find_map(|l| l.strip_prefix("content-length: ")?.parse().ok()).unwrap_or(0);
                    if body.len() >= long {
                        break (lower, body.to_string());
                    }
                }
                if n == 0 {
                    break (String::new(), String::new());
                }
            };
            let (status, answer) = if head.starts_with("get /wind ") {
                ("200 OK", "west, 14 m/s".to_string())
            } else if head.starts_with("post /book ") && head.contains("content-type: application/json") {
                ("201 Created", format!("booked {body}"))
            } else {
                ("404 Not Found", "nothing here".to_string())
            };
            let _ = write!(stream, "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{answer}", answer.len());
        }
    });
    let work = Work::new("requests");
    let exe = work.build(PROGRAM, native());
    let ask = |home: &str, url: &str, body: &str| {
        let notes = if body.is_empty() { String::new() } else { format!("press 200 140\ntext {body}\n") };
        let script = format!("size 420 400\npress 200 65\ntext {url}\n{notes}press 200 197\nstored answer\n");
        read(&work.run(&exe, home, &script), "answer")
    };
    assert_eq!(ask("a", &format!("http://127.0.0.1:{port}/wind"), ""), "good 200 west, 14 m/s");
    assert_eq!(ask("b", &format!("http://127.0.0.1:{port}/book"), "{\"pier\":3}"), "good 201 booked {\"pier\":3}");
    assert_eq!(ask("c", &format!("http://127.0.0.1:{port}/no"), ""), "bad 404 nothing here");
    // Port 1: nobody listens there.
    assert!(ask("d", "http://127.0.0.1:1/", "").starts_with("bad 0 "));
    assert!(ask("e", "file:///etc/hosts", "").contains("only from addresses that begin with https://"));
}

/// The screen gets what the same program draws without one.
#[test]
fn a_window_shows_the_picture_of_its_program() {
    let work = Work::new("picture");
    let png = work.0.join("window.png");
    let script = format!("built\nsize 420 400\nwait 20\npicture {}\n", png.display());
    work.run(&work.build(PROGRAM, native()), "a", &script);
    let shown = std::fs::read(&png).expect("a picture");
    let scale = i64::from(shown[18]) * 256 + i64::from(shown[19]);
    assert!(scale == 420 || scale == 840, "the picture is {scale} wide");
    let source = std::fs::read_to_string(root().join(PROGRAM)).expect("read");
    let source = source.replace(
        "import \"std/ui/dom.vow\";",
        "import \"std/ui/dom.vow\";\nimport \"std/fs.vow\";\nimport \"std/ui/picture.vow\";\nimport \"std/ui/face.vow\";",
    );
    let (body, _) = source.split_once("proc main() {}").expect("main");
    let drawn = work.0.join("drawn.png");
    let program = work.0.join("drawn.vow");
    std::fs::write(
        &program,
        format!(
            "{body}proc main() {{\n  let s = Model.model(\"\", \"\", false);\n  let c = picture.of(s, show, 420, 400, {}.0, false, face.built());\n  \
             let png = picture.png(c);\n  paint.drop(c);\n  let ok = match fs.write(\"{}\", png) {{ ok => true, error(code) => false }};\n  \
             Str.drop(png);\n  free_model(s)\n}}\n",
            scale / 420,
            drawn.display()
        ),
    )
    .expect("write");
    let res = vow(&["run", program.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    assert!(shown == std::fs::read(&drawn).expect("a picture"), "the window shows something else: see {}", png.display());
}

#[test]
fn an_intel_mac_does_the_same() {
    if !rosetta() {
        return;
    }
    let work = Work::new("intel");
    let exe = work.build(PROGRAM, "macos-x86_64");
    let dir =
        work.run(&exe, "a", "size 420 400\npress 200 65\nwork かん\ntext 漢字\nkey Meta+a\nkey Meta+c\nkey ArrowRight\nkey Meta+v\nquit\n");
    assert_eq!(read(&dir, "typed"), "漢字漢字");
}

#[test]
fn what_has_no_window() {
    let work = Work::new("wrong");
    let file = work.0.join("plain.vow");
    std::fs::write(&file, "proc main() { print_line(1) }\n").expect("write");
    let res = vow(&["check", "--window", file.to_str().unwrap()]);
    assert_eq!(res.status, Some(1));
    let said = format!("{}{}", res.stdout, res.stderr);
    assert!(said.contains("page.start") && said.contains("page.stop"), "{said}");
    let page = root().join(PROGRAM);
    let res = vow(&["build", "--window", page.to_str().unwrap(), "--target", "wasm", "-o", work.0.join("x").to_str().unwrap()]);
    assert_ne!(res.status, Some(0));
    assert!(format!("{}{}", res.stdout, res.stderr).contains("--window"), "{}{}", res.stdout, res.stderr);
}
