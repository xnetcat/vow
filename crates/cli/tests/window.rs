//! Real windows: `--window`. The windows of these tests are worked by a script (`VOW_WINDOW`), which nobody sees: on Linux
//! they open on a screen of their own, Xvfb, or in a compositor of their own.
#![cfg(unix)]

mod common;

use common::*;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

/// The key that shortcuts are held with.
const HOLD: &str = if cfg!(target_os = "macos") { "Meta" } else { "Ctrl" };

/// On macOS all programs have one clipboard, so a test that copies and pastes there runs alone among those that do.
#[cfg(target_os = "macos")]
fn the_clipboard() -> std::sync::MutexGuard<'static, ()> {
    static ONE: std::sync::Mutex<()> = std::sync::Mutex::new(());
    ONE.lock().unwrap_or_else(|failed| failed.into_inner())
}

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
/// Long texts, bytes that are no text, and a hundred requests at once.
const ODD: &str = "crates/cli/tests/ui/odd.vow";

#[cfg(target_os = "linux")]
fn python(test: &str) -> bool {
    let there = std::process::Command::new("python3").arg("--version").output().is_ok();
    if !there {
        println!("skipping {test}: python3 is not installed");
    }
    there
}

#[cfg(target_os = "linux")]
impl Work {
    fn by_wayland(name: &str) -> Work {
        let work = Work(Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("window-{name}-{}", std::process::id())), None);
        std::fs::create_dir_all(&work.0).expect("create work dir");
        work
    }

    /// Runs the program in the compositor `ui/wayland.py`, and returns what that says, what the program says, and the folder of its store.
    fn plan(&self, exe: &Path, name: &str, set: (&str, &str), plan: &str) -> (String, String, PathBuf) {
        let (file, home) = (self.0.join(format!("{name}.txt")), self.0.join(name));
        std::fs::create_dir_all(&home).expect("create home");
        std::fs::write(&file, plan.replace(", ", "\n")).expect("write");
        let mut cmd = std::process::Command::new("python3");
        cmd.arg(root().join("crates/cli/tests/ui/wayland.py")).arg(&file).arg(exe);
        cmd.env(set.0, set.1).env("HOME", &home).env("XDG_DATA_HOME", &home);
        cmd.env_remove("DISPLAY").env_remove("VOW_WINDOW");
        let res = run_cmd(&mut cmd, std::time::Duration::from_secs(60));
        assert_eq!(res.status, Some(0), "{name}: {}{}", res.stdout, res.stderr);
        (res.stdout, res.stderr, home.join("window"))
    }

    /// Starts `ui/clipboard.py`, which is another program with a text to paste.
    fn clipboard(&self, how: &[&str]) -> Screen {
        let mut cmd = std::process::Command::new("python3");
        cmd.arg(root().join("crates/cli/tests/ui/clipboard.py")).args(how);
        cmd.env("DISPLAY", &self.1.as_ref().expect("a screen").1).stdout(std::process::Stdio::piped());
        let mut child = cmd.spawn().expect("python3");
        let mut line = String::new();
        let out = child.stdout.take().expect("standard output");
        std::io::BufRead::read_line(&mut std::io::BufReader::new(out), &mut line).expect("a line");
        Screen(child, line.trim().to_string())
    }
}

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
    #[cfg(target_os = "macos")]
    let _alone = the_clipboard();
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

/// A program in a window learns how the programs end that it starts itself, also after a request, which has a process of its own.
#[test]
fn a_program_that_a_window_starts() {
    let Some(work) = Work::new("starts") else { return };
    let source = std::fs::read_to_string(root().join(PROGRAM)).expect("read");
    let (import, said) = ("import \"std/ui/kit.vow\";", "let said = $\"bad {input.number} {input.text}\";");
    assert!(source.contains(import) && source.contains(said));
    let source = source
        .replace(
            import,
            "import \"std/ui/kit.vow\";\nimport \"std/process.vow\";\n\
             proc runs(script: Str) -> process.End {\n  match process.start(process.shell(script)) {\n    \
             ok(c) => process.reap(process.drop_ends(c)),\n    error(code) => process.End.error(code),\n  }\n}",
        )
        .replace(said, "let said = $\"{input.number} {runs(\"exit 7\")} {runs(\"kill -9 $$\")}\";");
    let program = work.0.join("starts.vow");
    std::fs::write(&program, source).expect("write");
    let exe = work.build(program.to_str().expect("a path"), native());
    let script = "size 420 400\npress 200 65\ntext http://127.0.0.1:1/\npress 200 197\nstored answer\n";
    assert_eq!(read(&work.run(&exe, "a", script), "answer"), "0 exited(7) killed(9)");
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

/// A page whose model has so many numbers. A press adds 1 to the last one and stores it.
fn large(fields: usize) -> String {
    let list = |f: &dyn Fn(usize) -> String| (0..fields).map(f).collect::<Vec<_>>().join(", ");
    let (names, types, numbers) = (list(&|i| format!("f{i}")), list(&|i| format!("f{i}: i64")), list(&|i| i.to_string()));
    let last = fields - 1;
    format!(
        "import \"std/ui/dom.vow\";\nimport \"std/ui/kit.vow\";\n\n\
         type Model : Own {{ model(text: Str, {types}) }}\ntype Msg {{ add }}\n\n\
         fn start(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) {{ ui.done(Model, Msg, Model.model(\"\", {numbers})) }}\n\
         proc update(s: Model, m: Msg, ref input: draw.Input) -> ui.Step(Model, Msg) {{\n  let n = s.f{last} + 1;\n  \
         ui.store(ui.done(Model, Msg, s with {{ f{last} = n }}), \"last\", $\"{{n}}\")\n}}\n\
         fn show(d: draw.Draw(Msg), ref s: Model) -> draw.Draw(Msg) {{ kit.button(d, kit.Kind.plain, $\"{{s.f{last}}}\", Msg.add) }}\n\n\
         export proc page.start(data: Str, url: Str) -> dom.Page(Model, Msg) {{ dom.start(data, url, start) }}\n\
         export proc page.step(p: dom.Page(Model, Msg), event: Str) -> dom.Page(Model, Msg) {{ dom.step(p, event, update, show) }}\n\
         export proc page.stop(p: dom.Page(Model, Msg)) {{\n  \
         dom.stop(p, fn(s) => match s {{ model(text, {names}) => Str.drop(text) }})\n}}\n\nproc main() {{}}\n"
    )
}

/// The programs of `examples/ui/` and one with a much larger model have windows on every system. The functions of a window once had the model in thirty variables,
/// and the frame of one was too large for the gallery. The optimiser takes most of the time, so only the
/// gallery is built with it, for the system of the test.
#[test]
fn examples_and_a_large_model() {
    let Some(work) = Work::new("examples") else { return };
    let big = work.0.join("large.vow");
    std::fs::write(&big, large(600)).expect("write");
    let example = |name: &str| root().join(format!("examples/ui/{name}.vow"));
    let build = |name: &str, file: &Path, target: &str| {
        let exe = work.0.join(format!("{name}-{target}"));
        let mut args = vec!["build", "--window", file.to_str().unwrap(), "--target", target, "-o", exe.to_str().unwrap()];
        if (name, target) != ("gallery", native()) {
            args.push("--no-opt");
        }
        let res = vow(&args);
        assert_eq!(res.status, Some(0), "{name} for {target}: {}{}", res.stdout, res.stderr);
    };
    // The others find in the cache what this one has checked.
    build("gallery", &example("gallery"), native());
    let mut files: Vec<_> = ["gallery", "board", "mail", "settings"].map(|name| (name, example(name))).into();
    files.push(("large", big));
    std::thread::scope(|s| {
        for (name, file) in &files {
            let build = &build;
            s.spawn(move || {
                for target in ["linux-x86_64", "linux-arm64", "macos-arm64", "macos-x86_64"] {
                    if (*name, target) != ("gallery", native()) {
                        build(name, file, target);
                    }
                }
            });
        }
    });
    let program = |name: &str| work.0.join(format!("{name}-{}", native()));
    let png = work.0.join("gallery.png");
    work.run(&program("gallery"), "gallery", &format!("size 900 700\nkey Tab\nwait 20\npicture {}\nquit\n", png.display()));
    let shown = std::fs::read(&png).expect("a picture");
    assert!(shown[16..20] == 900u32.to_be_bytes() || shown[16..20] == 1800u32.to_be_bytes(), "{:?}", &shown[16..20]);
    let dir = work.run(&program("large"), "large", "size 400 300\npress 20 20\npress 20 20\nquit\n");
    assert_eq!(read(&dir, "last"), "601");
    let (mut cmd, _) = work.command(Path::new(vow_bin()), "settings", "size 400 300\nquit\n");
    cmd.args(["run", "--window", "--no-opt"]).arg(example("settings"));
    let res = run_cmd(&mut cmd, std::time::Duration::from_secs(60));
    assert_eq!((res.status, res.timed_out), (Some(0), false), "{}{}", res.stdout, res.stderr);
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
    let _alone = the_clipboard();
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
    if !python("a_window_by_wayland") {
        return;
    }
    let work = Work::by_wayland("wayland");
    let exe = work.build(PROGRAM, native());
    let run = |name: &str, without: &str, plan: &str| {
        let (said, wrong, dir) = work.plan(&exe, name, ("WITHOUT", without), plan);
        assert_eq!(wrong, "", "{name}: {said}");
        (said, dir)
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

/// A title and a label that are no UTF-8 and have a zero in them.
#[test]
fn bytes_that_are_no_text() {
    let Some(work) = Work::new("broken") else { return };
    let script = "size 420 400\npress 200 228\nstored broken\nwait 20\npress 200 65\ntext still here\nquit\n";
    let dir = work.run(&work.build(ODD, native()), "a", script);
    assert_eq!(read(&dir, "typed"), "still here");
}

/// The processes of this executable that are neither the program nor its children: those that send its requests.
fn requests_of(exe: &Path, program: u32) -> Vec<String> {
    let exe = exe.canonicalize().expect("the program");
    let all = std::fs::read_dir("/proc").expect("/proc").flatten().filter(|dir| {
        let parent = std::fs::read_to_string(dir.path().join("status")).unwrap_or_default();
        dir.file_name() != *program.to_string()
            && std::fs::read_link(dir.path().join("exe")).is_ok_and(|file| file == exe)
            && !parent.contains(&format!("\nPPid:\t{program}\n"))
    });
    all.map(|dir| dir.file_name().to_string_lossy().into_owned()).collect()
}

/// Answers that come at once must not be lost, however the processes take turns; and a process that is ended gives an answer, too.
#[test]
fn a_hundred_requests() {
    let server = std::net::TcpListener::bind("127.0.0.1:0").expect("listen");
    let port = server.local_addr().expect("address").port();
    // What asks for `/wait` waits for ever.
    std::thread::spawn(move || {
        let mut waiting = Vec::new();
        for mut stream in server.incoming().flatten() {
            let mut buf = [0; 4096];
            let n = stream.read(&mut buf).unwrap_or(0);
            if buf[..n].starts_with(b"GET /wait") {
                waiting.push(stream);
            } else {
                let _ = stream.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nhi");
            }
        }
    });
    let Some(work) = Work::new("many") else { return };
    let exe = work.build(ODD, native());
    let script =
        |path: &str| format!("size 420 400\npress 200 65\ntext http://127.0.0.1:{port}/{path}\npress 200 282\nstored answers\nquit\n");
    for i in 0..3 {
        assert_eq!(read(&work.run(&exe, &format!("{i}"), &script("")), "answers"), "100 good, 0 bad");
    }
    if cfg!(target_os = "linux") {
        let (mut cmd, dir) = work.command(&exe, "one", &script(""));
        let mut one = std::process::Command::new("taskset");
        one.args(["-c", "0"]).arg(&exe).envs(cmd.get_envs().filter_map(|(k, v)| Some((k, v?))));
        one.env_remove("XAUTHORITY").env_remove("WAYLAND_DISPLAY");
        let res = run_cmd(&mut one, std::time::Duration::from_secs(60));
        assert_eq!((res.status, &*res.stderr, &*read(&dir, "answers")), (Some(0), "", "100 good, 0 bad"), "on one core");
        // Requests are sent by processes of their own.
        let ended;
        (cmd, ended) = work.command(&exe, "ended", &script("wait"));
        let mut program = cmd.spawn().expect("it starts");
        let start = std::time::Instant::now();
        let all = loop {
            let all = requests_of(&exe, program.id());
            if all.len() == 100 {
                break all;
            }
            assert!(start.elapsed().as_secs() < 30, "{all:?}");
            std::thread::sleep(std::time::Duration::from_millis(10));
        };
        assert!(std::process::Command::new("kill").arg("-9").args(all).status().expect("kill").success());
        assert!(program.wait().expect("an end").success());
        assert_eq!(read(&ended, "answers"), "0 good, 100 bad");
        assert!(read(&ended, "why").contains("has ended before it had the answer"));
    }
}

/// A request of the X server has a length of two bytes. A longer text once was requests of its own from some place on.
#[cfg(target_os = "linux")]
#[test]
fn a_text_is_no_request() {
    if !python("a_text_is_no_request") {
        return;
    }
    let Some(work) = Work::new("long") else { return };
    let exe = work.build(ODD, native());
    work.run(&exe, "title", "size 420 400\npress 200 174\nstored titled\nquit\n");
    assert_eq!(work.clipboard(&["atom", "_NET_WM_NAME"]).1, "True");
    assert_eq!(work.clipboard(&["atom", "VOW_INJECTED_BY_TEXT"]).1, "False");
    // A copied text goes out in parts.
    let script = "size 420 400\npress 200 120\nstored filled\npress 200 65\nkey Ctrl+a\nkey Ctrl+c\ntext x\nstored go\nquit\n";
    let (mut cmd, from) = work.command(&exe, "from", script);
    let mut owner = Screen(cmd.spawn().expect("it starts"), String::new());
    let start = std::time::Instant::now();
    while !from.join("typed.txt").exists() {
        assert!(start.elapsed().as_secs() < 30, "nothing is copied");
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    let to = work.run(&exe, "to", "size 420 400\npress 200 65\nkey Ctrl+v\nstored typed\nquit\n");
    let all: String = (0..60000).map(|i| format!("{i} ")).collect();
    assert!(read(&to, "typed") == all, "{} bytes instead of {}", read(&to, "typed").len(), all.len());
    std::fs::write(from.join("go.txt"), "").expect("write");
    assert!(owner.0.wait().expect("an end").success());
}

/// Programs that begin to give a text and then do something else.
#[cfg(target_os = "linux")]
#[test]
fn a_text_that_does_not_come() {
    if !python("a_text_that_does_not_come") {
        return;
    }
    let Some(work) = Work::new("owners") else { return };
    let exe = work.build(ODD, native());
    let paste = |how: &str, keys: &str| {
        let owner = work.clipboard(&[how]);
        assert_eq!(owner.1, "ready");
        let (mut cmd, dir) = work.command(&exe, how, &format!("size 420 400\npress 200 65\nkey Ctrl+v\n{keys}stored typed\nquit\n"));
        let res = run_cmd(&mut cmd, std::time::Duration::from_secs(60));
        assert_eq!((res.status, &*res.stdout), (Some(0), ""), "{how}: {}", res.stderr);
        (read(&dir, "typed"), res.stderr)
    };
    // The next text has nothing of the one before.
    let late = "the other program does not give the text to paste\n";
    assert_eq!(paste("abort", "key Ctrl+v\n"), ("whole".to_string(), late.to_string()));
    let long = "the text to paste is longer than 16 MiB\n";
    assert_eq!(paste("endless", "key Ctrl+v\n"), ("whole".to_string(), long.to_string()));
    assert_eq!(paste("silent", "text a\n"), ("a".to_string(), String::new()));
    let (typed, said) = paste("2000000", "");
    assert!(typed.len() == 2_000_000 && typed.bytes().all(|b| b == b'z') && said.is_empty(), "{} bytes, {said}", typed.len());
}

/// A compositor that does what it should not, or what the program does not expect.
#[cfg(target_os = "linux")]
#[test]
fn an_odd_compositor() {
    if !python("an_odd_compositor") {
        return;
    }
    let work = Work::by_wayland("odd");
    let exe = work.build(PROGRAM, native());
    let run = |name: &str, longer: &str, plan: &str| {
        let plan = format!("50 enter 200 65, 50 press, 50 focus, {plan}, 50 hold 0 0, 50 key AC01, 50 close");
        let (said, wrong, dir) = work.plan(&exe, name, ("LONGER", longer), &plan);
        assert!(said.ends_with("exit 0\n"), "{name}: {said}{wrong}");
        (said, wrong, read(&dir, "typed"))
    };
    // The file with the keys ends before the length that the message has.
    let (_, wrong, typed) = run("short", "100000", "50 key AC03");
    assert_eq!((&*wrong, &*typed), ("", "da"));
    // Files that nobody uses are closed, and none is taken for another one.
    let copy = "50 hold 4 0, 50 key AC01, 100 key AB03, 50 hold 0 0";
    let plan = format!(
        "50 text one, {copy}, 50 text two, {copy}, 50 early, 50 take, 50 late, 300 strays 1200, 300 keymaps 1200, 50 files 40, \
         50 take, 50 replaced, 50 take"
    );
    let (said, wrong, _) = run("files", "0", &plan);
    assert_eq!((said.matches("copied two\n").count(), &*wrong), (3, ""), "{said}");
    assert!(said.contains("before \n") || said.contains("before one\n"), "{said}");
    // The window goes on while a text comes slowly, and refuses one that is too long.
    let (_, wrong, typed) = run("slow", "0", "50 gives drips, 50 offer, 50 hold 4 0, 200 key AB04, 200 ping, 50 answers");
    assert_eq!((&*wrong, &*typed), ("", "a"));
    let plan = "50 gives 20, 50 offer, 50 hold 4 0, 900 key AB04, 50 hold 0 0, 50 text b, 50 gives, 50 hold 4 0, 200 key AB04";
    let (said, wrong, typed) = run("long", "0", plan);
    assert!(said.contains("nobody reads any more"), "{said}");
    assert_eq!((&*wrong, &*typed), ("the text to paste is longer than 16 MiB\n", "bfrom another programa"));
    // A size that no picture has.
    let (_, wrong, _) = run("wide", "0", "900 size 100000 40, 50 is 16383 40, 200 size 420 400");
    assert_eq!(wrong, "");
}

/// A program with a window starts processes that are copies of it, so it must not have threads: one of them could hold a lock at that moment.
#[test]
fn a_window_has_no_threads_on_linux() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("window-threads-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create work dir");
    let page = std::fs::read_to_string(root().join(ODD)).expect("read");
    let line = "proc numbers(n: i64) -> Str {";
    assert_eq!(page.matches(line).count(), 1);
    let threads =
        page.replace(line, &format!("proc one(n: i64) -> i64 {{ n }}\n{line}\n  par let a = one(n), b = one(0);\n  let n = a + b;"));
    let file = dir.join("threads.vow");
    std::fs::write(&file, threads).expect("write");
    for target in ["linux-x86_64", "linux-arm64"] {
        let exe = dir.join(target);
        let res = vow(&["build", "--window", file.to_str().unwrap(), "--target", target, "-o", exe.to_str().unwrap()]);
        let said = format!("{}{}", res.stdout, res.stderr);
        assert!(res.status == Some(1) && !exe.exists() && said.contains("thread"), "{target}: {said}");
    }
    let _ = std::fs::remove_dir_all(&dir);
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
    let exe = work.0.join("x");
    for target in ["wasm", "windows-x86_64", "windows-arm64", "freebsd-x86_64"] {
        let res = vow(&["build", "--window", page.to_str().unwrap(), "--target", target, "-o", exe.to_str().unwrap()]);
        assert!(res.status != Some(0) && !exe.exists(), "{target}");
        let said = format!("--window is for macOS and Linux, not for {target}");
        assert!(res.stderr.contains(&said), "{}{}", res.stdout, res.stderr);
    }
}
