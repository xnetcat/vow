//! What stands in the name of a file does nothing on a terminal: not in what a tool says about an error, and not in what it prints there.
use super::*;

/// Sets the title of a window, rings, and clears the screen in the way of the C1 characters. The second is what has to be shown.
const ODD: &str = "q\x1b]0;x\x07\u{9b}2J\x7fé";
const SHOWN: &str = "q?]0;x??2J?é";

/// What a terminal obeys in `text`, apart from the ends of lines, tabs and the colours of the tool.
fn obeyed(text: &str) -> String {
    let mut parts = text.split("\x1b[");
    let mut rest = parts.next().expect("a part").to_string();
    for part in parts {
        let end = part.find(|c: char| !c.is_ascii_digit() && c != ';').unwrap_or(part.len());
        rest.push_str(if part[end..].starts_with('m') { &part[end + 1..] } else { "\x1b" });
    }
    rest.chars().filter(|c| c.is_control() && !matches!(c, '\n' | '\r' | '\t')).collect()
}

/// Builds the tools, three at a time, and runs `test` with each of them.
pub(crate) fn with_tools(top: &TempDir, tools: &[String], test: impl Fn(&str, &Path) + Sync) {
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| {
                while let Some(tool) = tools.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let exe = top.path(&format!("{tool}.exe"));
                    build(tool, &exe, &[]);
                    test(tool, &exe);
                }
            });
        }
    });
}

/// Each tool with the name of a file that is not there, or with a wrong option.
#[test]
fn no_message_has_what_a_terminal_obeys() {
    let (top, files) = place("names");
    std::fs::write(files.join("f"), "a = 1\n").expect("a file");
    let option = format!("--{ODD}");
    with_tools(&top, &tools(), |tool, exe| {
        let args: &[&str] = match tool {
            "vawk" => &["1", ODD],
            "vdiff" => &[ODD, "f"],
            "vfd" => &["x", ODD],
            "vgrep" => &["x", ODD],
            "vjq" => &[".", ODD],
            "vps" => &[&option],
            "vreplace" => &["a", "b", ODD],
            "vsed" => &["p", ODD],
            "vtoml" => &["get", ODD, "a"],
            _ => &[ODD],
        };
        let (_, err, status) = say(&mut Command::new(exe), args, b"", &files);
        assert_ne!(status, Some(0), "{tool}");
        assert!(err.contains(SHOWN), "{tool}: {err:?}");
        assert_eq!(obeyed(&err), "", "{tool}: {err:?}");
        if tool == "vdiff" {
            let patch = format!("--- a\n+++ b/{ODD}\n@@ -1 +1 @@\n-a\n+b\n");
            let (_, err, status) = say(&mut Command::new(exe), &["--apply"], patch.as_bytes(), &files);
            assert_eq!((obeyed(&err).as_str(), status, err.contains(SHOWN)), ("", Some(1), true), "{err:?}");
        }
    });
}

/// Each tool with a wrong option that is no UTF-8: a control character of one byte, one of two, and the first byte of a character without its rest.
#[cfg(unix)]
#[test]
fn a_wrong_option_is_not_obeyed() {
    use std::os::unix::ffi::OsStrExt;
    let (top, files) = place("options");
    with_tools(&top, &tools(), |tool, exe| {
        for option in [&b"--q\x9b2J\xff"[..], b"--q\xc2\x9b2J\xc3"] {
            let mut command = Command::new(exe);
            command.arg(std::ffi::OsStr::from_bytes(option)).arg("x").current_dir(&files).stdin(Stdio::null());
            let out = command.output().expect("start");
            assert!(!out.status.success(), "{tool}");
            let err = String::from_utf8(out.stderr).unwrap_or_else(|e| panic!("{tool}: {:?}", e.as_bytes()));
            assert!(!err.is_empty() && obeyed(&err).is_empty(), "{tool}: {err:?}");
        }
    });
}

/// The tools that print the names of files, on a terminal and into a pipe, where a name has to stay what it is.
#[cfg(unix)]
#[test]
fn no_name_on_a_terminal_is_obeyed() {
    use std::os::fd::{AsRawFd, FromRawFd};
    extern "C" {
        fn posix_openpt(flags: i32) -> i32;
        fn grantpt(fd: i32) -> i32;
        fn unlockpt(fd: i32) -> i32;
        fn ptsname(fd: i32) -> *const std::ffi::c_char;
    }
    // `ptsname` has one place for its answer.
    static ONE: std::sync::Mutex<()> = std::sync::Mutex::new(());
    // Written when the program has ended, by who has the terminal open until then: macOS may throw away what nobody has read when the last one closes it.
    const OVER: &str = "\0over\0";
    let on_terminal = |exe: &Path, args: &[&str], input: &str, dir: &Path| {
        let (master, path) = {
            let _one = ONE.lock().expect("the lock");
            let fd = unsafe { posix_openpt(2) };
            assert!(0 <= fd && unsafe { grantpt(fd) == 0 && unlockpt(fd) == 0 }, "a terminal");
            let path = unsafe { std::ffi::CStr::from_ptr(ptsname(fd)) }.to_str().expect("a name").to_string();
            (unsafe { std::fs::File::from_raw_fd(fd) }, path)
        };
        let end = || std::fs::OpenOptions::new().read(true).write(true).open(&path).expect("the other end");
        let mut own = end();
        let mut command = Command::new(exe);
        command.args(args).current_dir(dir).env("TERM", "xterm").env_remove("NO_COLOR").stdin(Stdio::piped()).stdout(end()).stderr(end());
        let mut child = command.spawn().expect("start");
        drop(command);
        child.stdin.take().expect("an input").write_all(input.as_bytes()).expect("write");
        let mut reader = master.try_clone().expect("a copy");
        let said = std::thread::spawn(move || {
            let (mut all, mut piece) = (Vec::new(), [0; 4096]);
            // Linux ends the output of a terminal that nobody has open with an error.
            while let Ok(n @ 1..) = reader.read(&mut piece) {
                all.extend_from_slice(&piece[..n]);
                if all.ends_with(OVER.as_bytes()) {
                    all.truncate(all.len() - OVER.len());
                    break;
                }
            }
            String::from_utf8_lossy(&all).into_owned()
        });
        let status = child.wait().expect("the end").code();
        own.write_all(OVER.as_bytes()).expect("write");
        let said = said.join().expect("the output");
        assert!(0 <= master.as_raw_fd());
        (said, status)
    };
    let (top, files) = place("terminal");
    let name = format!("{ODD}.toml");
    std::fs::create_dir(files.join("d")).expect("a directory");
    std::fs::write(files.join("d").join(&name), "a = 1\n").expect("a file");
    std::fs::write(files.join("f"), "a = 2\n").expect("a file");
    let odd = format!("d/{name}");
    // Not in order, for `vsort`.
    let down = format!("e/{ODD}");
    std::fs::create_dir(files.join("e")).expect("a directory");
    // What `vreplace` changes, new for each run.
    std::fs::create_dir(files.join("r")).expect("a directory");
    let renew = || std::fs::write(files.join("r").join(&name), "a = 1\n").expect("a file");
    std::fs::write(files.join(&down), "b\na\n").expect("a file");
    // What `vtoml fmt` would change.
    let badly = format!("b/{ODD}");
    std::fs::create_dir(files.join("b")).expect("a directory");
    std::fs::write(files.join(&badly), "a=1\n").expect("a file");
    let patch = format!("--- a/{odd}\n+++ b/{odd}\n@@ -1 +1 @@\n-a = 1\n+a = 3\n");
    // What is behind the name of a tool: its arguments, its input, and whether it prints the name as it is into a pipe.
    let work: [(&str, &[&str], &str, bool); 26] = [
        ("vbat", &["--paging=never", &odd], "", false),
        ("vbat", &["--paging=never", "--color=never", "--decorations=always", "--style=header", &odd], "", false),
        ("vdiff", &["-q", "f", &odd], "", true),
        ("vdiff", &["-s", &odd, &odd], "", true),
        ("vdiff", &["-u", "f", &odd], "", false),
        ("vdiff", &["-r", "d", "."], "", true),
        ("vdiff", &["--apply", "--check"], &patch, true),
        ("vdu", &["-a", "d"], "", true),
        ("vfd", &["q", "d"], "", true),
        ("vfd", &["--color=never", "q", "d"], "", true),
        ("vfd", &["-0", "q", "d"], "", true),
        ("vgrep", &["-l", "a", "d"], "", true),
        ("vgrep", &["a", "d"], "", true),
        ("vgrep", &["-c", "a", "d"], "", true),
        ("vgrep", &["--color=never", "--no-heading", "a", "d"], "", true),
        ("vgrep", &["--files", "d"], "", true),
        ("vhash", &[&odd], "", true),
        ("vloc", &["--by-file", "d"], "", true),
        ("vreplace", &["-p", "1", "2", "r"], "", false),
        ("vreplace", &["-l", "1", "2", "r"], "", true),
        ("vreplace", &["-c", "1", "2", "r"], "", true),
        ("vsort", &["-c", &down], "", false),
        ("vwc", &[&odd], "", true),
        ("vwc", &["-l", &odd, "f"], "", true),
        ("vsed", &["-n", "F", &odd], "", true),
        ("vtoml", &["fmt", "-c", &badly], "", true),
    ];
    let mut some: Vec<String> = work.iter().map(|w| w.0.to_string()).collect();
    some.dedup();
    with_tools(&top, &some, |tool, exe| {
        for (_, args, input, plain) in work.iter().filter(|w| w.0 == tool) {
            if tool == "vreplace" {
                renew();
            }
            let (said, status) = on_terminal(exe, args, input, &files);
            // Whoever asks for zero bytes gets the names for a program.
            if args.contains(&"-0") {
                assert!(said.contains(ODD), "{tool} {args:?}: {said:?}");
            } else {
                assert_eq!(obeyed(&said), "", "{tool} {args:?}: {said:?}");
                assert!(said.contains('q'), "{tool} {args:?}, {status:?}: {said:?}");
            }
            if tool == "vreplace" {
                renew();
            }
            let (out, _, _) = say(&mut Command::new(exe), args, input.as_bytes(), &files);
            assert_eq!(out.contains(ODD), *plain, "{tool} {args:?}: {out:?}");
        }
    });
}
