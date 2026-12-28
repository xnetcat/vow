//! The tools that change files: `vsed -i`, `vreplace`, `vtoml set` and `vdiff --apply`. Whatever happens, a file has all of its old content or
//! all of its new one, under its name, with its rights.

use super::*;
use std::collections::BTreeSet;
use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};

/// Rights that a file can have: those that a umask of 022 takes something from, one that nobody else can read, and one with setuid.
const MODES: [u32; 6] = [0o600, 0o644, 0o664, 0o666, 0o775, 0o4755];

struct Place {
    top: TempDir,
    files: PathBuf,
}

impl Place {
    fn new(tag: &str, tools: &[&str]) -> Place {
        let (top, files) = place(tag);
        for tool in tools {
            build(tool, &top.path(tool), &[]);
        }
        Place { top, files }
    }

    fn write(&self, name: &str, text: impl AsRef<[u8]>, mode: u32) {
        let path = self.files.join(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        let _ = std::fs::remove_file(&path);
        std::fs::write(&path, text).expect("a file");
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(mode)).expect("rights");
    }

    fn read(&self, name: &str) -> String {
        std::fs::read_to_string(self.files.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"))
    }

    fn mode(&self, name: &str) -> u32 {
        std::fs::metadata(self.files.join(name)).expect("a file").mode() & 0o7777
    }

    fn names(&self) -> Vec<String> {
        let entries = std::fs::read_dir(&self.files).expect("a directory");
        let names: BTreeSet<String> = entries.map(|e| e.expect("a name").file_name().to_string_lossy().into_owned()).collect();
        names.into_iter().collect()
    }

    /// Runs a tool with a umask that takes away what others may write.
    fn run(&self, tool: &str, args: &[&str]) -> (String, String, Option<i32>) {
        self.shell("umask 022; exec \"$0\" \"$@\"", tool, args, b"")
    }

    fn shell(&self, script: &str, tool: &str, args: &[&str], input: &[u8]) -> (String, String, Option<i32>) {
        say(Command::new("sh").args(["-c", script]).arg(self.top.path(tool)), args, input, &self.files)
    }
}

/// `f` with a line at the end that a patch changes, too.
fn text(lines: usize) -> String {
    format!("{}k = 1\n", "# aaaa aaaa aaaa\n".repeat(lines))
}

/// A tool, its arguments, and what `text` becomes.
type Change = (&'static str, Vec<&'static str>, fn(&str) -> String);

/// The ways to change `f` or, through a link, the same file under the name `l`.
fn changes() -> Vec<Change> {
    let letters: fn(&str) -> String = |s| s.replace('a', "b");
    let number: fn(&str) -> String = |s| s.replace("k = 1", "k = 2");
    vec![
        ("vsed", vec!["-i", "s/a/b/g", "f"], letters),
        ("vsed", vec!["-i.old", "s/a/b/g", "f"], letters),
        ("vsed", vec!["-i", "--follow-symlinks", "s/a/b/g", "l"], letters),
        ("vreplace", vec!["a", "b", "f"], letters),
        ("vreplace", vec!["--sync", "a", "b", "l"], letters),
        ("vtoml", vec!["set", "f", "k", "2"], number),
        ("vtoml", vec!["set", "l", "k", "2"], number),
        ("vdiff", vec!["--apply", "p"], number),
    ]
}

fn patch(lines: usize) -> String {
    format!("--- f\n+++ f\n@@ -{0} +{0} @@\n-k = 1\n+k = 2\n", lines + 1)
}

#[test]
fn a_changed_file_keeps_its_rights() {
    let p = Place::new("rights", &["vsed", "vreplace", "vtoml", "vdiff"]);
    let old = text(5);
    symlink("f", p.files.join("l")).expect("a link");
    p.write("p", patch(5), 0o644);
    for (tool, args, new) in changes() {
        for mode in MODES {
            p.write("f", &old, mode);
            let owner = std::fs::metadata(p.files.join("f")).map(|m| (m.uid(), m.gid())).expect("a file");
            let (_, err, status) = p.run(tool, &args);
            assert_eq!((err.as_str(), status), ("", Some(0)), "{tool} {args:?}");
            assert_eq!(p.read("f"), new(&old), "{tool} {args:?}");
            assert_eq!(p.mode("f"), mode, "{tool} {args:?} {mode:o}");
            assert_eq!(std::fs::metadata(p.files.join("f")).map(|m| (m.uid(), m.gid())).expect("a file"), owner);
            assert!(p.files.join("l").symlink_metadata().expect("a link").is_symlink());
            if args[0] == "-i.old" {
                assert_eq!((p.read("f.old"), p.mode("f.old")), (old.clone(), mode), "the backup, {mode:o}");
                std::fs::remove_file(p.files.join("f.old")).expect("the backup");
            }
        }
    }
    assert_eq!(p.names(), ["f", "l", "p"]);

    // The backup stands beside the file that a link leads to, and has its name, as with GNU sed.
    p.write("d/real", "a\n", 0o640);
    symlink("d/real", p.files.join("far")).expect("a link");
    assert_eq!(p.run("vsed", &["-i.b", "--follow-symlinks", "s/a/b/", "far"]).2, Some(0));
    assert_eq!((p.read("d/real"), p.read("d/real.b"), p.mode("d/real.b")), ("b\n".into(), "a\n".into(), 0o640));

    // Beside the file that a link leads to there can be no new one: only then the old one is written over.
    p.write("shut/real", &old, 0o664);
    std::fs::set_permissions(p.files.join("shut"), std::fs::Permissions::from_mode(0o555)).expect("rights");
    symlink("shut/real", p.files.join("over")).expect("a link");
    let before = p.names();
    for (tool, args) in [("vreplace", ["a", "b", "over"].as_slice()), ("vtoml", &["set", "over", "k", "2"])] {
        let (_, err, status) = p.run(tool, args);
        assert_eq!((err.as_str(), status, p.mode("over")), ("", Some(0), 0o664), "{tool}");
    }
    assert_eq!((p.read("over"), p.names()), (old.replace('a', "b").replace("k = 1", "k = 2"), before));
    std::fs::set_permissions(p.files.join("shut"), std::fs::Permissions::from_mode(0o755)).expect("rights");

    // Who gives a file to somebody else has to be root.
    p.write("f", &old, 0o4755);
    if std::os::unix::fs::chown(p.files.join("f"), Some(12345), Some(12345)).is_ok() {
        for (tool, args, _) in changes() {
            p.write("f", &old, 0o664);
            std::os::unix::fs::chown(p.files.join("f"), Some(12345), Some(12345)).expect("an owner");
            std::fs::set_permissions(p.files.join("f"), std::fs::Permissions::from_mode(0o4755)).expect("rights");
            p.run(tool, &args);
            let now = std::fs::metadata(p.files.join("f")).expect("a file");
            assert_eq!((now.uid(), now.gid(), now.mode() & 0o7777), (12345, 12345, 0o4755), "{tool} {args:?}");
        }
    }
}

/// `ulimit -f` makes a write fail in the middle of a file, as a full disk does.
#[test]
fn a_write_that_fails_leaves_the_old_file() {
    let p = Place::new("full", &["vsed", "vreplace", "vtoml", "vdiff"]);
    let old = text(30_000);
    symlink("f", p.files.join("l")).expect("a link");
    p.write("p", patch(30_000), 0o644);
    for (tool, args, _) in changes() {
        // Also where the signal for that would end the tool.
        for (mode, trap) in [(0o644, "trap '' XFSZ"), (0o664, "trap '' XFSZ"), (0o644, ":")] {
            p.write("f", &old, mode);
            let (_, err, status) = p.shell(&format!("umask 022; {trap}; ulimit -f 200; exec \"$0\" \"$@\""), tool, &args, b"");
            assert!(err.contains("File too large"), "{tool} {args:?}: {err}");
            assert_ne!(status, Some(0), "{tool} {args:?}");
            assert!(p.read("f") == old, "{tool} {args:?}: {} of {} bytes", p.read("f").len(), old.len());
            assert_eq!((p.mode("f"), p.names()), (mode, vec!["f".into(), "l".into(), "p".into()]), "{tool} {args:?}");
        }
    }
}

/// A script that ends with an error has not made the whole new file.
#[test]
fn vsed_puts_nothing_in_place_after_an_error() {
    let p = Place::new("error", &["vsed"]);
    let old = "a\nb\nc\nd\n";
    for script in ["2s//x/", "/b/!{3s//y/};1s/a/A/w /dev/full", "2w /dev/full"] {
        for option in ["-i", "-i.old", "-si", "--in-place"] {
            if script.contains("full") && !cfg!(target_os = "linux") {
                continue;
            }
            p.write("f", old, 0o644);
            p.write("g", old, 0o644);
            let option = if option == "-si" { vec!["-s", "-i"] } else { vec![option] };
            let (_, err, status) = p.run("vsed", &[&option[..], &[script, "f", "g"]].concat());
            assert!(err.starts_with("vsed: ") && status != Some(0), "{script}: {err}");
            assert_eq!((p.read("f"), p.read("g")), (old.into(), old.into()), "{script} {option:?}: {err}");
            for name in p.names() {
                assert!(["f", "g"].contains(&name.as_str()), "{script} {option:?}: {name}");
            }
        }
    }
    // An end that the script asks for is none: the file ends there, as with GNU sed.
    for (script, new, status) in [("2q5", "a\nb\n", 5), ("s/b/x/;2q", "a\nx\n", 0), ("2Q7", "a\n", 7)] {
        p.write("f", old, 0o644);
        assert_eq!(p.run("vsed", &["-i", script, "f"]), (String::new(), String::new(), Some(status)), "{script}");
        assert_eq!(p.read("f"), new, "{script}");
    }
}

#[test]
fn vdiff_applies_to_one_file_under_two_names() {
    let p = Place::new("spellings", &["vdiff"]);
    let old = (1..=20).map(|i| format!("{i}\n")).collect::<String>();
    let new = old.replace("2\n3\n", "2\nthree\n").replace("18\n", "eighteen\n");
    let patch = |a: &str, b: &str| {
        format!("--- {a}\n+++ {a}\n@@ -2,3 +2,3 @@\n 2\n-3\n+three\n 4\n--- {b}\n+++ {b}\n@@ -17,3 +17,3 @@\n 17\n-18\n+eighteen\n 19\n")
    };
    for (a, b) in [("f", "./f"), ("d/f", "d//f"), ("./d/./f", "d/f"), ("f", "f"), ("d/../f", "f")] {
        p.write("f", &old, 0o644);
        p.write("d/f", &old, 0o644);
        let (out, err, status) = p.shell("exec \"$0\" \"$@\"", "vdiff", &["--apply", "--strip", "0"], patch(a, b).as_bytes());
        let name = if a.contains("d/") && !a.contains("..") { "d/f" } else { "f" };
        if status == Some(0) {
            assert_eq!(p.read(name), new, "{a} {b}: {out}{err}");
        } else {
            // `..` in a name may be refused, and then nothing changes.
            assert!(a.contains("..") && p.read(name) == old, "{a} {b}: {err}");
        }
    }
    // Two names of one file, by a link and by another name on the disk.
    p.write("f", &old, 0o644);
    symlink("f", p.files.join("l")).expect("a link");
    let (_, err, status) = p.shell("exec \"$0\" \"$@\"", "vdiff", &["--apply"], patch("f", "l").as_bytes());
    assert_eq!((status, p.read("f")), (Some(1), old.clone()), "{err}");
    std::fs::hard_link(p.files.join("f"), p.files.join("h")).expect("a second name");
    let (_, err, status) = p.shell("exec \"$0\" \"$@\"", "vdiff", &["--apply"], patch("f", "h").as_bytes());
    assert_eq!((status, p.read("f").contains("three"), p.read("h").contains("eighteen")), (Some(0), true, true), "{err}");
}

#[test]
fn vdiff_changes_only_regular_files_of_the_directory() {
    let p = Place::new("outside", &["vdiff"]);
    p.write("secret", "1\n", 0o600);
    p.write("in/f", "1\n", 0o644);
    p.write("in/dir/x", "1\n", 0o644);
    let inside = p.files.join("in");
    symlink("../secret", inside.join("l")).expect("a link");
    symlink("../made", inside.join("dangling")).expect("a link");
    symlink("f", inside.join("near")).expect("a link");
    assert!(Command::new("mkfifo").arg(inside.join("pipe")).status().expect("mkfifo").success());
    let run = |patch: &str| say(Command::new(p.top.path("vdiff")).arg("--apply"), &[], patch.as_bytes(), &inside);
    for (name, why) in [
        ("l", "a link, and a patch would change the file it leads to"),
        ("dangling", "a link, and a patch would change the file it leads to"),
        ("near", "a link, and a patch would change the file it leads to"),
        ("pipe", "not a regular file"),
        ("dir", "a directory"),
    ] {
        for old in ["-1 +1 @@\n-1\n", "-0,0 +1 @@\n"] {
            // The first part fits, and is not done either.
            let patch = format!("--- f\n+++ f\n@@ -1 +1 @@\n-1\n+2\n--- {name}\n+++ {name}\n@@ {old}+2\n");
            let (_, err, status) = run(&patch);
            let expected = format!("vdiff: line 7 of the patch: {name}: {why}\nvdiff: the patch does not fit; no file was changed\n");
            assert_eq!((err, status), (expected, Some(1)), "{name}");
        }
        // Nor does a patch of git take one away or change its rights.
        for patch in [
            format!("diff --git a/{name} b/{name}\ndeleted file mode 100644\nindex e69de29..0000000\n"),
            format!("diff --git a/{name} b/{name}\nold mode 100644\nnew mode 100755\n"),
            format!("diff --git a/{name} b/{name}\nnew file mode 100644\nindex 0000000..e69de29\n"),
        ] {
            assert_eq!(run(&patch).2, Some(1), "{patch}");
        }
    }
    assert_eq!((p.read("secret"), p.read("in/f")), ("1\n".into(), "1\n".into()));
    assert!(!p.files.join("made").exists());
    assert!(inside.join("l").symlink_metadata().expect("the link").is_symlink());
}

/// Two new files whose names differ in capitals alone. Most disks of macOS take them for one: then the second does not take the place of the first.
#[test]
fn vdiff_makes_no_new_file_over_another_one() {
    let p = Place::new("capitals", &["vdiff"]);
    p.write("Probe", "", 0o644);
    let one = p.files.join("probe").exists();
    let patch = "--- /dev/null\n+++ A.txt\n@@ -0,0 +1 @@\n+first\n--- /dev/null\n+++ a.txt\n@@ -0,0 +1 @@\n+second\n";
    let (_, err, status) = say(Command::new(p.top.path("vdiff")).arg("--apply"), &[], patch.as_bytes(), &p.files);
    if one {
        assert_eq!((err.as_str(), status), ("vdiff: a.txt: File exists\nvdiff: no file was changed\n", Some(2)));
        assert_eq!(p.names(), ["Probe"]);
    } else {
        assert_eq!((p.read("A.txt").as_str(), p.read("a.txt").as_str(), err.as_str(), status), ("first\n", "second\n", "", Some(0)));
    }
}

#[test]
fn vdiff_does_what_a_patch_of_git_says_without_lines() {
    let p = Place::new("git_patch", &["vdiff"]);
    let run = |args: &[&str], patch: &str| p.shell("umask 022; exec \"$0\" --apply \"$@\"", "vdiff", args, patch.as_bytes());
    let patch = "diff --git a/new b/new\nnew file mode 100755\nindex 0000000..e69de29\n\
                 diff --git a/gone b/gone\ndeleted file mode 100644\nindex e69de29..0000000\n\
                 diff --git a/tool b/tool\nold mode 100644\nnew mode 100755\n\
                 diff --git a/both b/both\nold mode 100644\nnew mode 100755\nindex d00491f..0cfbf08\n--- a/both\n+++ b/both\n@@ -1 +1 @@\n-1\n+2\n\
                 diff --git \"a/n\\nl\" \"b/n\\nl\"\nnew file mode 100644\nindex 0000000..e69de29\n";
    p.write("gone", "", 0o644);
    p.write("tool", "1\n", 0o664);
    p.write("both", "1\n", 0o644);
    let (_, err, status) = run(&[], patch);
    assert_eq!((err.as_str(), status), ("", Some(0)));
    assert_eq!(p.names(), ["both", "n\nl", "new", "tool"]);
    assert_eq!((p.read("new"), p.read("both"), p.read("tool")), ("".into(), "2\n".into(), "1\n".into()));
    assert_eq!(["new", "both", "tool", "n\nl"].map(|n| p.mode(n)), [0o755, 0o755, 0o775, 0o644]);
    // And back.
    let (_, err, status) = run(&["--reverse"], patch);
    assert_eq!((err.as_str(), status), ("", Some(0)));
    assert_eq!(p.names(), ["both", "gone", "tool"]);
    assert_eq!((p.read("gone"), p.read("both")), ("".into(), "1\n".into()));
    assert_eq!(["both", "tool", "gone"].map(|n| p.mode(n)), [0o644, 0o664, 0o644]);
    // What it cannot do is said, and nothing is done.
    for (patch, why) in [
        ("diff --git a/tool b/other\nsimilarity index 100%\nrename from tool\nrename to other\n", "another name"),
        ("diff --git a/s b/s\nnew file mode 120000\nindex 0000000..e69de29\n", "a symbolic link"),
        ("diff --git a/tool b/tool\nindex 1..2 100644\nBinary files a/tool and b/tool differ\n", "a binary file"),
        ("diff --git a/tool b/tool\ndeleted file mode 100644\nindex e69de29..0000000\n", ""),
    ] {
        let (_, err, status) = run(&[], patch);
        assert!(err.contains(why) && status == Some(1), "{patch}: {err}");
    }
    assert_eq!((p.names(), p.read("tool")), (vec!["both".into(), "gone".into(), "tool".into()], "1\n".into()));
}

/// Runs a tool and stops it before and after each system call of its first thread: `at_stop` gets the number of the stop and the process, and says
/// whether it goes on, or is killed. The status in the end; `None` after a signal. It has 30 seconds.
#[cfg(target_os = "linux")]
pub(crate) fn traced(command: &mut Command, mut at_stop: impl FnMut(usize, i32) -> bool) -> Option<i32> {
    use std::os::unix::process::CommandExt;
    extern "C" {
        fn ptrace(request: i64, pid: i64, address: usize, data: usize) -> i64;
        fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
        fn alarm(seconds: u32) -> u32;
        fn signal(number: i32, what: usize) -> usize;
    }
    const TRACE_ME: i64 = 0;
    const KILL: i64 = 8;
    const SYSTEM_CALL: i64 = 24;
    const SIGTRAP: i32 = 5;
    const SIGXFSZ: i32 = 25;
    // SAFETY: system calls that only change the new process, between `fork` and `exec`: a file that gets too large is an error for it, no signal (1: SIG_IGN).
    unsafe {
        command.pre_exec(|| {
            signal(SIGXFSZ, 1);
            alarm(30);
            if ptrace(TRACE_ME, 0, 0, 0) == 0 {
                Ok(())
            } else {
                Err(std::io::Error::last_os_error())
            }
        });
    }
    // `waitpid` below waits for it: `Child::wait` does not know a process that stopped.
    #[allow(clippy::zombie_processes)]
    let child = command.stdin(Stdio::null()).spawn().expect("start");
    let pid = child.id() as i32;
    let mut status = 0;
    // It stops first at its start.
    for stop in 0.. {
        // SAFETY: `status` is there for the answer, and `pid` is our own child, which nobody else waits for.
        assert_eq!(unsafe { waitpid(pid, &mut status, 0) }, pid);
        if status & 0xff != 0x7f {
            break;
        }
        if !at_stop(stop, pid) {
            // SAFETY: as above; the process is stopped.
            unsafe {
                ptrace(KILL, pid as i64, 0, 0);
                waitpid(pid, &mut status, 0);
            }
            return None;
        }
        // A signal that is not from the tracing, as that of the alarm, is passed on.
        let sent = (status >> 8) & 0xff;
        let sent = if sent == SIGTRAP { 0 } else { sent as usize };
        // SAFETY: as above.
        assert_eq!(unsafe { ptrace(SYSTEM_CALL, pid as i64, 0, sent) }, 0);
    }
    (status & 0x7f == 0).then_some((status >> 8) & 0xff)
}

/// Kills a tool before the system call `n` of its first thread: whether it came that far.
#[cfg(target_os = "linux")]
fn killed_at(command: &mut Command, n: usize) -> bool {
    let mut far = false;
    traced(command.stdout(Stdio::null()).stderr(Stdio::null()), |stop, _| {
        far = stop == 2 * n + 1;
        !far
    });
    far
}

/// A file that can only be written over is cut off when that fails half way: the whole new content stays beside it, and the message names it.
#[test]
#[cfg(target_os = "linux")]
fn a_copy_that_fails_half_way_keeps_the_whole_one() {
    extern "C" {
        fn prlimit(pid: i32, resource: i32, new: *const [u64; 2], old: *mut [u64; 2]) -> i32;
    }
    const FILE_SIZE: i32 = 1;
    let p = Place::new("half", &["vsed", "vreplace", "vtoml", "vproto"]);
    let old = text(3000);
    p.write("shut/real", &old, 0o664);
    std::fs::set_permissions(p.files.join("shut"), std::fs::Permissions::from_mode(0o555)).expect("rights");
    symlink("shut/real", p.files.join("over")).expect("a link");
    let fields: String = (1..100).map(|n| format!("int32 f{n} = {n}; ")).collect();
    p.write("a.proto", format!("syntax = \"proto3\"; message M {{ {fields} }}"), 0o644);
    let made = p.run("vproto", &["a.proto"]).0;
    let before = p.names();
    let tools: [(&str, &[&str], String); 4] = [
        ("vsed", &["-i", "--follow-symlinks", "s/a/b/g", "over"], old.replace('a', "b")),
        ("vreplace", &["a", "b", "over"], old.replace('a', "b")),
        ("vtoml", &["set", "over", "k", "2"], old.replace("k = 1", "k = 2")),
        ("vproto", &["a.proto", "-o", "over"], made),
    ];
    if std::fs::write(p.files.join("shut/probe"), "").is_ok() {
        return; // Root can make a file everywhere, and nothing is written over.
    }
    for (tool, args, new) in tools {
        std::fs::write(p.files.join("shut/real"), &old).expect("the old file");
        let said = p.top.path("said");
        let mut limited = false;
        let mut command = Command::new(p.top.path(tool));
        command.args(args).current_dir(&p.files).stderr(std::fs::File::create(&said).expect("a file"));
        let status = traced(&mut command, |_, pid| {
            if !limited && std::fs::metadata(p.files.join("shut/real")).expect("the file").len() == 0 {
                // SAFETY: the limit is there to be read, and the old one is not asked for.
                assert_eq!(unsafe { prlimit(pid, FILE_SIZE, &[4096, 4096], std::ptr::null_mut()) }, 0);
                limited = true;
            }
            true
        });
        let err = std::fs::read_to_string(&said).expect("what it said");
        assert!(limited && status.is_some_and(|n| n != 0) && err.contains("File too large"), "{tool}: {status:?} {err}");
        assert_eq!(p.read("over").len(), 4096, "{tool}");
        let left: Vec<String> = p.names().into_iter().filter(|name| !before.contains(name)).collect();
        assert_eq!(left.len(), 1, "{tool}: {left:?}\n{err}");
        assert!(p.read(&left[0]) == new && err.contains(&format!("the whole new content is in {}", left[0])), "{tool}: {left:?}\n{err}");
        std::fs::remove_file(p.files.join(&left[0])).expect("to remove it");
    }
    std::fs::set_permissions(p.files.join("shut"), std::fs::Permissions::from_mode(0o755)).expect("rights");
}

/// Another program makes the file `new` before or after any system call of `vdiff --apply`, which makes a file of that name: the other one stays.
#[test]
#[cfg(target_os = "linux")]
fn vdiff_replaces_no_file_that_comes_into_being() {
    let p = Place::new("own", &["vdiff"]);
    p.write("p", "--- /dev/null\n+++ new\n@@ -0,0 +1 @@\n+first\n", 0o644);
    let new = p.files.join("new");
    let mut seen = [0, 0];
    for n in 0.. {
        assert!(n < 2000, "it does not end");
        let said = p.top.path("said");
        let mut command = Command::new(p.top.path("vdiff"));
        command.args(["--apply", "p"]).current_dir(&p.files).stderr(std::fs::File::create(&said).expect("a file"));
        let (mut far, mut theirs) = (false, false);
        let status = traced(&mut command, |stop, _| {
            if stop == n {
                far = true;
                theirs =
                    std::fs::OpenOptions::new().write(true).create_new(true).open(&new).and_then(|mut f| f.write_all(b"theirs")).is_ok();
            }
            true
        });
        let err = std::fs::read_to_string(&said).expect("what it said");
        assert_eq!(
            (p.read("new").as_str(), status == Some(0)),
            if theirs { ("theirs", false) } else { ("first\n", true) },
            "stop {n}: {err}"
        );
        seen[theirs as usize] += 1;
        for name in p.names().iter().filter(|name| *name != "p") {
            std::fs::remove_file(p.files.join(name)).expect("to remove it");
        }
        if !far {
            break;
        }
    }
    assert!(0 < seen[0] && 10 < seen[1], "{seen:?}");
}

/// Another program changes one of the files of a patch before or after any system call: either all files are what the patch makes of them, or all
/// others are what they were, and nothing else is left. `other`: the first file belongs to root and is written over in its place.
#[cfg(target_os = "linux")]
fn all_or_none(p: &Place, other: bool, theirs_at: &str) {
    let patch = "--- first\n+++ first\n@@ -1 +1 @@\n-1\n+one\n\
                 --- gone\n+++ /dev/null\n@@ -1 +0,0 @@\n-2\n\
                 --- /dev/null\n+++ dir/in/new\n@@ -0,0 +1 @@\n+three\n\
                 --- second\n+++ second\n@@ -1 +1 @@\n-4\n+four\n\
                 --- /dev/null\n+++ new\n@@ -0,0 +1 @@\n+five\n";
    let before = [("first", "1\n"), ("gone", "2\n"), ("second", "4\n")];
    let after = [("first", "one\n"), ("dir/in/new", "three\n"), ("second", "four\n"), ("new", "five\n")];
    let mut seen = [0, 0];
    // Every second stop is before a call.
    for n in (0..).step_by(2) {
        assert!(n < 3000, "it does not end");
        for name in p.names() {
            let path = p.files.join(name);
            let _ = if path.is_dir() { std::fs::remove_dir_all(path) } else { std::fs::remove_file(path) };
        }
        p.write("p", patch, 0o644);
        for (name, text) in before {
            p.write(name, text, 0o666);
        }
        if other {
            let status = Command::new("sudo").args(["-n", "chown", "0:0"]).arg(p.files.join("first")).status();
            assert!(status.expect("sudo").success());
        }
        let said = p.top.path("said");
        let mut command = Command::new(p.top.path("vdiff"));
        command.args(["--apply", "p"]).current_dir(&p.files).stderr(std::fs::File::create(&said).expect("a file"));
        command.stdout(Stdio::null());
        let mut far = false;
        let status = traced(&mut command, |stop, _| {
            if stop == n {
                far = true;
                std::fs::write(p.files.join(theirs_at), "theirs\n").expect("a file");
            }
            true
        });
        let err = std::fs::read_to_string(&said).expect("what it said");
        let done = status == Some(0);
        let want: Vec<(&str, &str)> = if done { after.to_vec() } else { before.to_vec() };
        for (name, text) in want {
            let now = p.read(name);
            assert!(now == text || name == theirs_at && now == "theirs\n", "stop {n}, {status:?}, {name}: {now}{err}");
        }
        let mut names = if done { vec!["dir", "first", "new", "p", "second"] } else { vec!["first", "gone", "p", "second"] };
        if !names.contains(&theirs_at) && far {
            names.push(theirs_at);
            names.sort();
        }
        assert_eq!(p.names(), names, "stop {n}, {status:?}: {err}");
        seen[done as usize] += 1;
        if !far {
            break;
        }
    }
    assert!(10 < seen[0] && 0 < seen[1], "{seen:?}");
}

/// Removes what an earlier round left, and writes these files with the permissions 0666.
#[cfg(target_os = "linux")]
fn afresh(p: &Place, files: &[(&str, &str)]) {
    std::fs::set_permissions(&p.files, PermissionsExt::from_mode(0o755)).expect("rights");
    for name in p.names() {
        let path = p.files.join(name);
        let _ = if path.is_dir() { std::fs::remove_dir_all(path) } else { std::fs::remove_file(path) };
    }
    for (name, text) in files {
        p.write(name, text, 0o666);
    }
}

/// `vdiff --apply p`, stopped at each system call: the status and what it said.
#[cfg(target_os = "linux")]
fn applied(p: &Place, at_stop: impl FnMut(usize)) -> (Option<i32>, String) {
    let said = p.top.path("said");
    let mut command = Command::new(p.top.path("vdiff"));
    command.args(["--apply", "p"]).current_dir(&p.files).stderr(std::fs::File::create(&said).expect("a file")).stdout(Stdio::null());
    let mut at_stop = at_stop;
    let status = traced(&mut command, |stop, _| {
        at_stop(stop);
        true
    });
    (status, std::fs::read_to_string(&said).expect("what it said"))
}

/// Another program writes to a file that the patch removes, and then puts a second file at its name: when `vdiff` has moved the first one away, it can
/// neither remove it nor put it back, and says where it is.
#[test]
#[cfg(target_os = "linux")]
fn vdiff_keeps_what_it_could_not_put_back() {
    let p = Place::new("moved_away", &["vdiff"]);
    let patch = "--- first\n+++ first\n@@ -1 +1 @@\n-1\n+one\n--- gone\n+++ /dev/null\n@@ -1 +0,0 @@\n-2\n";
    let mut seen = 0;
    for n in 0.. {
        assert!(n < 2000, "it does not end");
        afresh(&p, &[("p", patch), ("first", "1\n"), ("gone", "2\n")]);
        let (mut far, mut both) = (false, false);
        let gone = p.files.join("gone");
        let (status, err) = applied(&p, |stop| {
            if stop == n {
                far = true;
                // Only a file that is there is written to.
                let _ = std::fs::OpenOptions::new().write(true).open(&gone).and_then(|mut f| f.write_all(b"theirs, the first\n"));
            }
            if stop == n + 1 {
                both = std::fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&gone)
                    .and_then(|mut f| f.write_all(b"the second\n"))
                    .is_ok();
            }
        });
        if both && status != Some(0) {
            assert_eq!(p.read("gone"), "the second\n", "stop {n}: {err}");
            let place = p.names().into_iter().find(|name| p.read(name) == "theirs, the first\n");
            // The old text is lost if they wrote the first after the last look.
            if let Some(place) = place {
                seen += 1;
                assert!(err.contains(&format!("what was gone is in {place} now")), "stop {n}: {err}");
            } else {
                assert!(p.names().iter().any(|name| p.read(name) == "2\n" && err.contains(name)), "stop {n}: {:?} {err}", p.names());
            }
            assert!(!err.contains("no file was changed"), "stop {n}: {err}");
        }
        assert!(!p.names().iter().any(|n| n.starts_with(".vdiff") && !err.contains(n)), "stop {n}: {:?} {err}", p.names());
        if !far {
            break;
        }
    }
    assert!(0 < seen, "no stop was between the look and the rename");
}

/// Somebody writes to a file that has its new text already, as many bytes as were there, before a later file fails: what they wrote stays, and the text from before
/// the patch is in a file that the message names. `other`: the file belongs to root and is written over in its place.
#[cfg(target_os = "linux")]
fn what_others_wrote(p: &Place, other: bool) {
    let patch = "--- first\n+++ first\n@@ -1 +1 @@\n-1\n+one\n--- second\n+++ second\n@@ -1 +1 @@\n-4\n+four\n";
    let (mut kept, mut missed) = (Vec::new(), Vec::new());
    for n in 0.. {
        assert!(n < 2000, "it does not end");
        afresh(p, &[("p", patch), ("first", "1\n"), ("second", "4\n")]);
        let first = p.files.join("first");
        if other {
            assert!(Command::new("sudo").args(["-n", "chown", "0:0"]).arg(&first).status().expect("sudo").success());
        }
        let (mut far, mut wrote) = (false, false);
        let (status, err) = applied(p, |stop| {
            if stop == n {
                far = true;
                if p.read("first") == "one\n" && p.read("second") == "4\n" {
                    // The clock of a file system can stand still for some milliseconds, and the time of a file of root cannot be set.
                    if other {
                        std::thread::sleep(Duration::from_millis(30));
                    }
                    let mut f = std::fs::OpenOptions::new().write(true).open(&first).expect("a file");
                    f.write_all(b"two\n").expect("to write");
                    if !other {
                        f.set_modified(std::time::SystemTime::now() + Duration::from_secs(10)).expect("a time");
                    }
                    p.write("second", "theirs\n", 0o666);
                    wrote = true;
                }
            }
        });
        if wrote && status != Some(0) {
            let saved = p.names().into_iter().find(|name| name.starts_with(".vdiff") && p.read(name) == "1\n");
            if p.read("first") == "two\n" {
                kept.push(n);
                let saved = saved.unwrap_or_else(|| panic!("stop {n}: {:?} {err}", p.names()));
                assert!(err.contains("first could not be put back") && err.contains(&saved), "stop {n}: {err}");
                assert!(!err.contains("no file was changed"), "stop {n}: {err}");
            } else {
                missed.push(n);
            }
            assert_eq!(p.read("second"), "theirs\n", "stop {n}: {err}");
        }
        if !far {
            break;
        }
    }
    // While the file itself is being written, nobody can tell the two apart.
    let while_it_writes = missed.len() <= if other { 8 } else { 0 } && missed.last() < kept.first();
    assert!(!kept.is_empty() && while_it_writes, "other: {other}, kept {kept:?}, missed {missed:?}");
}

#[test]
#[cfg(target_os = "linux")]
fn vdiff_undoes_nothing_that_others_wrote() {
    what_others_wrote(&Place::new("others_wrote", &["vdiff"]), false);
}

#[test]
#[cfg(target_os = "linux")]
fn vdiff_undoes_nothing_that_others_wrote_in_place() {
    let p = Place::new("others_wrote_over", &["vdiff"]);
    let sudo = Command::new("sudo").args(["-n", "true"]).stderr(Stdio::null()).status().is_ok_and(|s| s.success());
    if p.files.metadata().expect("metadata").uid() == 0 || !sudo {
        println!("NOT RUN: vdiff_undoes_nothing_that_others_wrote_in_place needs a user who is not root, and sudo without a password");
        return;
    }
    what_others_wrote(&p, true);
}

/// The directory lets nobody remove a file from some moment on: a patch that is applied is a success, also if a saved text stays, and each file that stays is named.
#[test]
#[cfg(target_os = "linux")]
fn vdiff_says_what_it_left_of_an_applied_patch() {
    let p = Place::new("left_aside", &["vdiff"]);
    if p.files.metadata().expect("metadata").uid() == 0 {
        println!("NOT RUN: vdiff_says_what_it_left_of_an_applied_patch needs a user who is not root");
        return;
    }
    let patch = "--- first\n+++ first\n@@ -1 +1 @@\n-1\n+one\n--- second\n+++ second\n@@ -1 +1 @@\n-4\n+four\n";
    let mut seen = 0;
    for n in 0.. {
        assert!(n < 2000, "it does not end");
        afresh(&p, &[("p", patch), ("first", "1\n"), ("second", "4\n")]);
        let mut far = false;
        let (status, err) = applied(&p, |stop| {
            if stop == n {
                far = true;
                std::fs::set_permissions(&p.files, PermissionsExt::from_mode(0o555)).expect("rights");
            }
        });
        let done = p.read("first") == "one\n" && p.read("second") == "four\n";
        assert_eq!(status, Some(if done { 0 } else { 2 }), "stop {n}: {err}");
        if done {
            for name in p.names().iter().filter(|name| name.starts_with(".vdiff")) {
                seen += 1;
                assert!(
                    err.contains(&format!("the patch is applied, but {name} could not be removed: Permission denied")),
                    "stop {n}: {err}"
                );
            }
        }
        if !far {
            break;
        }
    }
    std::fs::set_permissions(&p.files, PermissionsExt::from_mode(0o755)).expect("rights");
    assert!(0 < seen);
}

#[test]
#[cfg(target_os = "linux")]
fn vdiff_changes_all_files_or_none() {
    let places = ["second", "new"].map(|theirs_at| (Place::new(&format!("all_{theirs_at}"), &["vdiff"]), theirs_at));
    let sudo = Command::new("sudo").args(["-n", "true"]).stderr(Stdio::null()).status().is_ok_and(|s| s.success());
    let root = std::os::unix::fs::MetadataExt::uid(&places[0].0.files.metadata().expect("metadata")) == 0;
    let over = (sudo && !root).then(|| Place::new("all_over", &["vdiff"]));
    std::thread::scope(|scope| {
        for (p, theirs_at) in &places {
            scope.spawn(move || all_or_none(p, false, theirs_at));
        }
        if let Some(p) = &over {
            scope.spawn(move || all_or_none(p, true, "second"));
        }
    });
}

#[test]
#[cfg(target_os = "linux")]
fn a_kill_at_any_system_call_leaves_a_whole_file() {
    let p = Place::new("killed", &["vsed", "vreplace", "vtoml", "vdiff"]);
    let old = text(1000);
    symlink("f", p.files.join("l")).expect("a link");
    p.write("p", patch(1000), 0o644);
    for (tool, args, new) in changes() {
        let new = new(&old);
        for mode in [0o664, 0o4755] {
            let mut seen = [0, 0];
            for n in 0.. {
                p.write("f", &old, mode);
                assert!(n < 1000, "{tool} {args:?} does not end");
                let far = killed_at(Command::new(p.top.path(tool)).args(&args).current_dir(&p.files), n);
                let now = p.read("f");
                assert!(now == old || now == new, "{tool} {args:?} {mode:o}, call {n}: {} bytes", now.len());
                assert_eq!(p.mode("f"), mode, "{tool} {args:?}, call {n}");
                assert!(p.files.join("l").symlink_metadata().expect("a link").is_symlink());
                seen[(now == new) as usize] += 1;
                for name in p.names() {
                    if name == "f.old" {
                        assert!(p.read(&name) == old, "{tool} {args:?}, call {n}: the backup");
                    }
                    if !["f", "l", "p"].contains(&name.as_str()) {
                        std::fs::remove_file(p.files.join(name)).expect("to remove it");
                    }
                }
                if !far {
                    break;
                }
            }
            assert!(10 < seen[0] && 0 < seen[1], "{tool} {args:?}: {seen:?}");
        }
    }
}

/// Files of a repository that somebody else has made: one that never ends, and one that waits for ever.
#[test]
fn vbat_does_not_wait_for_a_hostile_repository() {
    let p = Place::new("hostile", &["vbat"]);
    p.write("f", "one\ntwo\n", 0o644);
    for name in ["index", "HEAD", "commondir", "packed-refs", "refs/heads/main", "objects/info/alternates", ""] {
        for kind in ["pipe", "endless", "directory"] {
            let _ = std::fs::remove_dir_all(p.files.join(".git"));
            let _ = std::fs::remove_file(p.files.join(".git"));
            p.write(".git/HEAD", "ref: refs/heads/main\n", 0o644);
            p.write(".git/index", b"DIRC\0\0\0\x02\0\0\0\0", 0o644);
            p.write(".git/refs/heads/main", "0123456789012345678901234567890123456789\n", 0o644);
            std::fs::create_dir_all(p.files.join(".git/objects/info")).expect("a directory");
            let path = if name.is_empty() { p.files.join(".git") } else { p.files.join(".git").join(name) };
            if name.is_empty() {
                std::fs::remove_dir_all(p.files.join(".git")).expect("to remove it");
            } else {
                let _ = std::fs::remove_file(&path);
            }
            match kind {
                "pipe" => assert!(Command::new("mkfifo").arg(&path).status().expect("mkfifo").success()),
                "endless" => symlink("/dev/zero", &path).expect("a link"),
                _ => std::fs::create_dir_all(&path).expect("a directory"),
            }
            let mut command = Command::new("sh");
            // A limit on memory, too: reading without an end must not take the machine.
            command.args(["-c", "ulimit -v 4000000 2>/dev/null; exec \"$0\" \"$@\""]).arg(p.top.path("vbat"));
            let mut child = command
                .args(["--style=changes", "--decorations=always", "--color=never", "f"])
                .current_dir(&p.files)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .expect("start");
            let start = std::time::Instant::now();
            while child.try_wait().expect("a child").is_none() {
                if Duration::from_secs(30) < start.elapsed() {
                    let _ = child.kill();
                    panic!("{name}: {kind}: no end");
                }
                std::thread::sleep(Duration::from_millis(5));
            }
            let out = child.wait_with_output().expect("the end");
            assert_eq!(out.status.code(), Some(0), "{name}: {kind}: {}", String::from_utf8_lossy(&out.stderr));
            assert!(String::from_utf8_lossy(&out.stdout).contains("two"), "{name}: {kind}");
        }
    }
}
