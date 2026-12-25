//! Real windows: `--window`. The windows of these tests are worked by a script (`VOW_WINDOW`), which nobody sees: on Linux
//! they open on a screen of their own, Xvfb, or in a compositor of their own.
#![cfg(unix)]

mod common;

use common::*;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

/// The key that shortcuts are held with.
const HOLD: &str = if cfg!(target_os = "macos") { "Meta" } else { "Ctrl" };

/// An X server without a screen, which ends with the test.
struct Screen(std::process::Child, String);

impl Screen {
    fn open() -> Option<Screen> {
        use std::process::{Command, Stdio};
        let mut cmd = Command::new("Xvfb");
        // Xvfb takes the first number that is free and writes it to its standard output.
        cmd.args(["-displayfd", "1", "-screen", "0", "1280x1024x24", "-nolisten", "tcp", "-noreset"]);
        let mut child = cmd.stdout(Stdio::piped()).stderr(Stdio::null()).spawn().ok()?;
        let mut line = String::new();
        let out = child.stdout.take().expect("standard output");
        std::io::BufRead::read_line(&mut std::io::BufReader::new(out), &mut line).expect("the number of the screen");
        assert!(!line.trim().is_empty(), "Xvfb does not start");
        Some(Screen(child, format!(":{}", line.trim())))
    }
}

impl Drop for Screen {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

struct Work(PathBuf, Option<Screen>);

impl Work {
    /// `None` on a Linux without Xvfb.
    fn new(name: &str) -> Option<Work> {
        let screen = if cfg!(target_os = "macos") { None } else { Screen::open() };
        if screen.is_none() && !cfg!(target_os = "macos") {
            println!("skipping {name}: Xvfb is not installed");
            return None;
        }
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("window-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("create work dir");
        Some(Work(dir, screen))
    }

    fn build(&self, file: &str, target: &str) -> PathBuf {
        let exe = self.0.join(format!("{target}-program"));
        let res = vow(&["build", "--window", root().join(file).to_str().unwrap(), "--target", target, "-o", exe.to_str().unwrap()]);
        assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
        exe
    }

    /// Runs the program with the script in a home of its own, and returns the folder that it stored things in.
    fn run(&self, exe: &Path, home: &str, script: &str) -> PathBuf {
        let (mut cmd, dir) = self.command(exe, home, script);
        let res = run_cmd(&mut cmd, std::time::Duration::from_secs(60));
        assert!(!res.timed_out, "the script did not end: {}{}", res.stdout, res.stderr);
        assert_eq!((res.status, &*res.stdout, &*res.stderr), (Some(0), "", ""));
        dir
    }

    fn command(&self, exe: &Path, home: &str, script: &str) -> (std::process::Command, PathBuf) {
        let home = self.0.join(home);
        std::fs::create_dir_all(&home).expect("create home");
        let file = home.join("script.txt");
        std::fs::write(&file, script).expect("write");
        let mut cmd = std::process::Command::new(exe);
        cmd.env("VOW_WINDOW", &file).env("TMPDIR", &home);
        if let Some(screen) = &self.1 {
            cmd.env("DISPLAY", &screen.1).env_remove("XAUTHORITY").env_remove("WAYLAND_DISPLAY");
        }
        (cmd, home.join("vow-window"))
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
    let Some(work) = Work::new("keys") else { return };
    let exe = work.build(PROGRAM, native());
    // What an input method had begun stays when the focus goes away. X11 has none: dead keys end with their letter.
    let (begun, noted) = if cfg!(target_os = "macos") { ("work x\n", "漢字x") } else { ("", "漢字") };
    let script = format!(
        "size 420 400\npress 200 65\ntext Åse\nkey {HOLD}+a\nkey {HOLD}+c\nkey ArrowRight\nkey {HOLD}+v\nkey Shift+ArrowLeft\n\
         key Backspace\nkey Tab\nwork か\nwork かん\ntext 漢字\n{begun}press 200 65\ntext !\nquit\n"
    );
    let dir = work.run(&exe, "a", &script);
    assert_eq!(read(&dir, "typed"), "ÅseÅs!");
    assert_eq!(read(&dir, "noted"), noted);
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
    let Some(work) = Work::new("requests") else { return };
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
    let Some(work) = Work::new("picture") else { return };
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

/// What AppKit gives to VoiceOver and others, asked for in the process itself; and what they do to a part.
#[cfg(target_os = "macos")]
#[test]
fn those_who_do_not_see_the_screen() {
    let Some(work) = Work::new("reader") else { return };
    let (first, second, third) = (work.0.join("1.txt"), work.0.join("2.txt"), work.0.join("3.txt"));
    let script = format!(
        "built\nsize 420 400\ntree {}\nfill Address=høst\nfill Notes=x\ntree {}\nuse Ask\nwait 50\ntree {}\nuse Stay\npress 200 140\ntext y\nquit\n",
        first.display(),
        second.display(),
        third.display()
    );
    let dir = work.run(&work.build(PROGRAM, native()), "a", &script);
    let tree = |path: &Path| std::fs::read_to_string(path).expect("a tree");
    assert_eq!(
        tree(&first),
        "AXStaticText = Address at 24 24, 47 by 18\n\
         AXTextField Address at 24 46, 372 by 39\n\
         AXStaticText = Notes at 24 101, 34 by 18\n\
         AXTextField Notes at 24 123, 372 by 39\n\
         AXButton Send at 24 178, 372 by 38\n\
         AXButton Ask at 24 232, 372 by 38\n"
    );
    let later = tree(&second);
    assert!(later.contains("AXTextField Address = høst at 24 46"), "{later}");
    assert!(later.contains("AXTextField Notes = x (focus) at"), "{later}");
    // While a question has to be answered, nothing else is there.
    let asked = tree(&third);
    assert!(
        asked.starts_with("AXGroup/AXApplicationDialog Leave the harbour? at ") && asked.contains("AXButton Stay (focus) at"),
        "{asked}"
    );
    assert!(!asked.contains("Address"), "{asked}");
    assert_eq!((&*read(&dir, "typed"), &*read(&dir, "noted")), ("høst", "xy"));
}

#[cfg(target_os = "macos")]
#[test]
fn an_intel_mac_does_the_same() {
    if !rosetta() {
        return;
    }
    let Some(work) = Work::new("intel") else { return };
    let exe = work.build(PROGRAM, "macos-x86_64");
    let dir =
        work.run(&exe, "a", "size 420 400\npress 200 65\nwork かん\ntext 漢字\nkey Meta+a\nkey Meta+c\nkey ArrowRight\nkey Meta+v\nquit\n");
    assert_eq!(read(&dir, "typed"), "漢字漢字");
}

/// Keys that are pressed while another program is slow to give its text are not lost, and the text comes whole.
#[cfg(target_os = "linux")]
#[test]
fn a_late_text_from_another_program() {
    struct Program(std::process::Child, PathBuf);
    impl Program {
        fn waits_for(&mut self, text: &str) {
            let start = std::time::Instant::now();
            let now = || std::fs::read_to_string(self.1.join("typed.txt")).unwrap_or_default();
            while now() != text {
                assert!(start.elapsed().as_secs() < 30, "`{}` and not `{text}`", now());
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
        }
        fn signal(&self, name: &str) {
            let sent = std::process::Command::new("kill").args([name, &self.0.id().to_string()]).status();
            assert!(sent.expect("kill").success());
        }
        fn ends(&mut self) {
            std::fs::write(self.1.join("go.txt"), "").expect("write");
            assert!(self.0.wait().expect("an end").success());
        }
    }
    impl Drop for Program {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
    let Some(work) = Work::new("late") else { return };
    let exe = work.build(PROGRAM, native());
    let start = |home: &str, keys: &str| {
        let (mut cmd, dir) = work.command(&exe, home, &format!("size 420 400\npress 200 65\n{keys}stored go\ntext !\nquit\n"));
        Program(cmd.spawn().expect("it starts"), dir)
    };
    let mut owner = start("owner", "text there\nkey Ctrl+a\nkey Ctrl+c\nkey ArrowRight\ntext .\n");
    owner.waits_for("there.");
    owner.signal("-STOP");
    let mut other = start("other", "text abc\nkey Ctrl+v\nkey Shift+ArrowLeft\nkey Backspace\nkey x\n");
    other.waits_for("abx");
    owner.signal("-CONT");
    other.waits_for("abxthere");
    other.ends();
    assert_eq!(read(&other.1, "typed"), "abxthere!");
    owner.ends();
}

/// The German keyboard has dead keys and a third level.
#[cfg(target_os = "linux")]
#[test]
fn a_keyboard_with_dead_keys() {
    let Some(work) = Work::new("dead") else { return };
    let screen = &work.1.as_ref().expect("a screen").1;
    let set = std::process::Command::new("setxkbmap").args(["-display", screen, "de"]).status().expect("setxkbmap comes with Xvfb");
    assert!(set.success());
    let exe = work.build(PROGRAM, native());
    let script = "size 420 400\npress 200 65\nkey #65105\nkey e\nkey #65104\nkey q\nkey ü\nkey €\nkey Shift+z\nkey @\nquit\n";
    let dir = work.run(&exe, "a", script);
    assert_eq!(read(&dir, "typed"), "é`qü€Z@");
}

/// A window by Wayland. `ui/wayland.py` is the compositor: it checks every request, and does what the plan says.
#[cfg(target_os = "linux")]
#[test]
fn a_window_by_wayland() {
    if std::process::Command::new("python3").arg("--version").output().is_err() {
        println!("skipping a_window_by_wayland: python3 is not installed");
        return;
    }
    let work = Work(Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("window-wayland-{}", std::process::id())), None);
    std::fs::create_dir_all(&work.0).expect("create work dir");
    let exe = work.build(PROGRAM, native());
    let run = |name: &str, without: &str, plan: &str| {
        let (file, home) = (work.0.join(format!("{name}.txt")), work.0.join(name));
        std::fs::create_dir_all(&home).expect("create home");
        std::fs::write(&file, plan.replace(", ", "\n")).expect("write");
        let mut cmd = std::process::Command::new("python3");
        cmd.arg(root().join("crates/cli/tests/ui/wayland.py")).arg(&file).arg(&exe);
        cmd.env("WITHOUT", without).env("HOME", &home).env("XDG_DATA_HOME", &home);
        cmd.env_remove("DISPLAY").env_remove("VOW_WINDOW");
        let res = run_cmd(&mut cmd, std::time::Duration::from_secs(60));
        assert_eq!((res.status, &*res.stderr), (Some(0), ""), "{name}: {}", res.stdout);
        (res.stdout, home.join("window"))
    };
    // Keys on two levels and two layouts, one that is held down, a dead key, an input method, and the clipboard in both directions.
    let keys = "50 enter 200 65, 50 press, 50 focus, 50 hold 1 0, 50 key AC03, 50 hold 0 0, 600 down AC01, 50 up AC01, 50 key AE12, \
        50 key AD03, 50 hold 128 0, 50 key AD03, 50 hold 0 1, 50 key AD01, 50 hold 0 0, 50 work かん, 50 text 漢字, 50 hold 4 0, \
        50 key AC01, 50 key AB03, 300 take, 50 offer, 50 offer, 50 drag, 50 key AB04, 300 hold 0 0, 50 close";
    let (said, dir) = run("keys", "", keys);
    let copied = said.lines().find_map(|l| l.strip_prefix("copied ")).expect("a text");
    let many = copied.chars().filter(|c| *c == 'a').count();
    assert!((3..60).contains(&many), "the key repeats {many} times");
    assert_eq!(copied.replace('a', ""), "Dé€й漢字");
    assert_eq!(read(&dir, "typed"), "from another program");
    assert!(said.contains("input method on") && said.ends_with("exit 0\n"), "{said}");
    // Other sizes, pictures that the compositor keeps, and parts of a pixel.
    let sizes = "50 enter 200 65, 50 press, 50 focus, 50 ping, 300 size 500 450, 50 is 500 450, 50 keep, 200 key AC01, 200 key AC01, \
        200 key AC01, 300 give, 50 more, 300 scale 150, 50 is 625 563, 100 move 200 197, 50 leave, 50 close";
    let (said, _) = run("sizes", "", sizes);
    assert!(said.contains("pong") && said.contains("shape 4") && said.ends_with("exit 0\n"), "{said}");
    // Compositors that have less, and one that ends.
    let few = "wp_cursor_shape_manager_v1 wp_viewporter wl_data_device_manager zwp_text_input_manager_v3 zxdg_decoration_manager_v1";
    let (said, _) = run("few", few, "50 enter 200 65, 50 press, 50 focus, 300 key AC01, 50 close");
    assert!(said.contains("cursor surface") && said.ends_with("exit 0\n"), "{said}");
    let (said, _) = run("blind", "wl_seat", "300 size 500 450, 50 is 500 450, 50 close");
    assert!(said.ends_with("exit 0\n"), "{said}");
    let (said, _) = run("end", "", "50 die");
    assert!(said.ends_with("exit 0\n"), "{said}");
}

/// The same in Weston, which others have written.
#[cfg(target_os = "linux")]
#[test]
fn a_window_in_weston() {
    let work = Work(Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("window-weston-{}", std::process::id())), None);
    let folder = work.0.join("run");
    std::fs::create_dir_all(&folder).expect("create work dir");
    std::fs::set_permissions(&folder, std::os::unix::fs::PermissionsExt::from_mode(0o700)).expect("permissions");
    let log = std::fs::File::create(work.0.join("weston.txt")).expect("create");
    let mut cmd = std::process::Command::new("weston");
    cmd.args(["--backend=headless", "--socket=vow", "--idle-time=0", "--no-config"]).env("XDG_RUNTIME_DIR", &folder);
    cmd.env_remove("DISPLAY").env_remove("WAYLAND_DISPLAY").stdout(log.try_clone().expect("log")).stderr(log);
    let Ok(child) = cmd.spawn() else {
        println!("skipping a_window_in_weston: weston is not installed");
        return;
    };
    let _weston = Screen(child, String::new());
    let start = std::time::Instant::now();
    while !folder.join("vow").exists() {
        let said = std::fs::read_to_string(work.0.join("weston.txt")).unwrap_or_default();
        assert!(start.elapsed().as_secs() < 30, "weston does not start: {said}");
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    let exe = work.build(PROGRAM, native());
    let png = work.0.join("weston.png");
    let script = work.0.join("script.txt");
    let lines =
        format!("built\nsize 420 400\npress 200 65\ntext 漢字\nwait 100\nsize 500 450\nwait 100\npicture {}\nquit\n", png.display());
    std::fs::write(&script, lines).expect("write");
    let mut cmd = std::process::Command::new(&exe);
    cmd.env("XDG_RUNTIME_DIR", &folder).env("WAYLAND_DISPLAY", "vow").env("VOW_WINDOW", &script).env("TMPDIR", &work.0);
    cmd.env_remove("DISPLAY");
    let res = run_cmd(&mut cmd, std::time::Duration::from_secs(60));
    let said = std::fs::read_to_string(work.0.join("weston.txt")).unwrap_or_default();
    assert_eq!((res.status, &*res.stdout, &*res.stderr), (Some(0), "", ""), "{said}");
    assert_eq!(read(&work.0.join("vow-window"), "typed"), "漢字");
    let shown = std::fs::read(&png).expect("a picture");
    assert_eq!((&shown[16..20], &shown[20..24]), (&500u32.to_be_bytes()[..], &450u32.to_be_bytes()[..]));
}

#[test]
fn what_has_no_window() {
    let Some(work) = Work::new("wrong") else { return };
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
