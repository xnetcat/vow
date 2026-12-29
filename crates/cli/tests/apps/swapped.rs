//! Somebody who may write in the directory puts something else at the name of a file while a tool changes that file. The tool writes nothing into what is
//! there then, gives its content to nobody, and leaves the old file as it was.
use super::*;
use std::fs::File;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
use std::process::{Child, Output};
use std::time::Instant;

extern "C" {
    fn kill(process: i32, signal: i32) -> i32;
}

#[cfg(target_os = "linux")]
const STOP: [i32; 2] = [19, 18];
#[cfg(not(target_os = "linux"))]
const STOP: [i32; 2] = [17, 19];

const OLD: &str = "a = 1\n";
const OTHER: &str = "private = 1\n";
/// What comes to the name of the file.
const SWAPS: [&str; 5] = ["a link", "another file", "a pipe", "nothing", "a second name"];

fn make(path: &Path, content: &str, mode: u32) {
    std::fs::write(path, content).expect("a file");
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).expect("permissions");
}

fn pipe(path: &Path) {
    assert!(Command::new("mkfifo").arg(path).status().expect("mkfifo").success());
}

/// A directory with `f`, which only its owner can read, and `other` beside the directory, which everybody can read.
struct Scene {
    dir: PathBuf,
    other: PathBuf,
}

impl Scene {
    fn new(top: &Path, name: &str) -> Scene {
        let dir = top.join(name.replace(' ', "_"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("in")).expect("a directory");
        let scene = Scene { other: dir.join("other"), dir: dir.join("in") };
        make(&scene.other, OTHER, 0o644);
        make(&scene.dir.join("f"), OLD, 0o600);
        scene
    }

    /// The old file gets the name `gone`, and `what` its own.
    fn swap(&self, what: &str) {
        let f = self.dir.join("f");
        std::fs::rename(&f, self.dir.join("gone")).expect("another name");
        match what {
            "a link" => std::os::unix::fs::symlink(&self.other, &f).expect("a link"),
            "another file" => make(&f, OTHER, 0o644),
            "a pipe" => pipe(&f),
            "a second name" => std::fs::hard_link(&self.other, &f).expect("a name"),
            _ => {}
        }
    }

    /// Everything is as after `swap`, and there is nothing else.
    fn check(&self, what: &str, tool: &str) {
        let look = |path: &Path| (text_of(path), path.metadata().expect("metadata").mode() & 0o7777);
        assert_eq!(look(&self.other), (OTHER.into(), 0o644), "{tool}: {what}");
        assert_eq!(look(&self.dir.join("gone")), (OLD.into(), 0o600), "{tool}: {what}");
        let f = self.dir.join("f");
        let kind = f.symlink_metadata().map(|m| m.mode() >> 12).unwrap_or(0);
        let want = match what {
            "a link" => 10,
            "a pipe" => 1,
            "nothing" => 0,
            _ => 8,
        };
        assert_eq!(kind, want, "{tool}: {what}");
        if kind == 8 {
            assert_eq!(look(&f), (OTHER.into(), 0o644), "{tool}: {what}");
        }
        assert_eq!(new_files(&self.dir), Vec::<String>::new(), "{tool}: {what}");
    }
}

fn text_of(path: &Path) -> String {
    std::fs::read_to_string(path).expect("a text")
}

/// The files that a tool makes beside another one.
fn new_files(dir: &Path) -> Vec<String> {
    let entries = std::fs::read_dir(dir).expect("a directory");
    let names = entries.map(|e| e.expect("an entry").file_name().into_string().expect("text"));
    names.filter(|n| n.starts_with(".v") || n.starts_with("sed")).collect()
}

fn start(exe: &Path, args: &[&str], dir: &Path, input: &str) -> Child {
    let mut command = Command::new(exe);
    command.args(args).current_dir(dir).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = command.spawn().expect("start");
    child.stdin.take().expect("an input").write_all(input.as_bytes()).expect("the input");
    child
}

/// Opens a pipe to write into it, if somebody reads it: without `O_NONBLOCK` that would wait for a reader, for ever if none comes.
fn writer(path: &Path) -> std::io::Result<File> {
    let no_wait = if cfg!(target_os = "linux") { 0o4000 } else { 4 };
    std::fs::OpenOptions::new().write(true).custom_flags(no_wait).open(path)
}

/// The pipe at `path`, once `child` reads it: the tool is held there until it is released. `case` names the tool and what is swapped.
pub fn held_at(path: &Path, child: &mut Child, case: &str) -> File {
    let start = Instant::now();
    loop {
        if let Ok(pipe) = writer(path) {
            return pipe;
        }
        if child.try_wait().expect("a child").is_some() {
            let mut said = String::new();
            let _ = std::io::Read::read_to_string(child.stderr.as_mut().expect("an output"), &mut said);
            panic!("{case}: the tool is gone and did not read the pipe: {said}");
        }
        if start.elapsed() >= Duration::from_secs(60) {
            let _ = child.kill();
            panic!("{case}: the tool did not read the pipe within a minute");
        }
        std::thread::sleep(Duration::from_millis(2));
    }
}

/// Closes the pipe and waits until `child` is gone, and reads what it says meanwhile: 400 complaints may be more than a pipe holds. When the writer of a pipe
/// closes it before the reader reads, macOS can leave the reader waiting for ever, also after a byte was written. So it is opened and closed again for as long as
/// the tool is there.
pub fn released(pipe: File, path: &Path, child: Child, case: &str) -> Output {
    drop(pipe);
    let (id, path) = (i32::try_from(child.id()).expect("a number of a process"), path.to_path_buf());
    let (there, gone) = std::sync::mpsc::channel::<()>();
    let again = std::thread::spawn(move || {
        let start = Instant::now();
        while gone.recv_timeout(Duration::from_millis(5)) == Err(std::sync::mpsc::RecvTimeoutError::Timeout) {
            if start.elapsed() >= Duration::from_secs(60) {
                unsafe { kill(id, 9) };
                return false;
            }
            drop(writer(&path));
        }
        true
    });
    let out = child.wait_with_output().expect("the end");
    drop(there);
    assert!(again.join().expect("the pipe"), "{case}: the tool did not end within a minute of the end of the pipe");
    out
}

fn wait_for_new(dir: &Path) {
    let start = std::time::Instant::now();
    while new_files(dir).is_empty() {
        assert!(start.elapsed() < Duration::from_secs(60), "there is no new file");
        std::thread::sleep(Duration::from_millis(2));
    }
}

fn refused(out: &Output, what: &str, tool: &str) {
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{tool}: {what}");
    assert!(err.contains("changed since it was read"), "{tool}: {what}: {err}");
}

/// A pipe that the tool reads holds it between reading the file and putting the new one in place.
#[test]
fn a_file_is_swapped_while_a_pipe_holds_the_tool() {
    let (top, files) = place("swapped");
    let tools: [(&str, &[&str]); 3] =
        [("vsed", &["-i", "r pause", "f"]), ("vsed", &["-i.old", "r pause", "f"]), ("vreplace", &["1", "2", "f", "pause"])];
    std::thread::scope(|scope| {
        for tool in ["vsed", "vreplace"] {
            let exe = top.path(tool);
            scope.spawn(move || build(tool, &exe, &[]));
        }
    });
    for (tool, args) in tools {
        for what in SWAPS {
            let scene = Scene::new(&files, what);
            let pause = scene.dir.join("pause");
            pipe(&pause);
            let mut child = start(&top.path(tool), args, &scene.dir, "");
            let case = format!("{tool}: {what}");
            // It is past what it looks at before it reads the pipe, so the swap comes while it is held.
            let held = held_at(&pause, &mut child, &case);
            wait_for_new(&scene.dir);
            scene.swap(what);
            refused(&released(held, &pause, child, &case), what, tool);
            scene.check(what, tool);
            assert!(!scene.dir.join("f.old").exists(), "{tool}: {what}");
        }
        // The same without anything of it: the pipe alone does no harm.
        let scene = Scene::new(&files, "none");
        let pause = scene.dir.join("pause");
        pipe(&pause);
        let mut child = start(&top.path(tool), args, &scene.dir, "");
        let held = held_at(&pause, &mut child, tool);
        wait_for_new(&scene.dir);
        assert!(released(held, &pause, child, tool).status.success(), "{tool}");
        let f = scene.dir.join("f");
        assert_eq!(f.metadata().expect("metadata").mode() & 0o7777, 0o600, "{tool}");
        assert_eq!(text_of(&f), if tool == "vsed" { OLD } else { "a = 2\n" }, "{tool}");
    }
}

/// The file is behind a link, in a directory where the tool can make no new one, so that it is written over in its place.
#[test]
fn a_file_that_is_written_over_is_swapped() {
    let (top, files) = place("swapped_over");
    let tools: [(&str, &[&str]); 2] =
        [("vsed", &["-i", "--follow-symlinks", "r pause", "link"]), ("vreplace", &["1", "2", "link", "pause"])];
    if std::fs::metadata("/").expect("metadata").uid() == files.metadata().expect("metadata").uid() {
        eprintln!("not run: root can write in every directory");
        return;
    }
    let closed = |dir: &Path, mode| std::fs::set_permissions(dir, std::fs::Permissions::from_mode(mode)).expect("permissions");
    for (tool, args) in tools {
        build(tool, &top.path(tool), &[]);
        for what in SWAPS.iter().copied().chain(["none"]) {
            let scene = Scene::new(&files, what);
            let beside = scene.other.parent().expect("a directory").to_path_buf();
            std::os::unix::fs::symlink("in/f", beside.join("link")).expect("a link");
            let pause = beside.join("pause");
            pipe(&pause);
            closed(&scene.dir, 0o555);
            let mut child = start(&top.path(tool), args, &beside, "");
            let case = format!("{tool}: {what}");
            let held = held_at(&pause, &mut child, &case);
            wait_for_new(&beside);
            if what != "none" {
                closed(&scene.dir, 0o755);
                scene.swap(what);
                closed(&scene.dir, 0o555);
            }
            let out = released(held, &pause, child, &case);
            if what == "none" {
                assert!(out.status.success(), "{tool}: {}", String::from_utf8_lossy(&out.stderr));
                let f = scene.dir.join("f");
                assert_eq!(text_of(&f), if tool == "vsed" { OLD } else { "a = 2\n" }, "{tool}");
                assert_eq!(f.metadata().expect("metadata").mode() & 0o7777, 0o600, "{tool}");
            } else {
                refused(&out, what, tool);
            }
            closed(&scene.dir, 0o755);
            if what != "none" {
                scene.check(what, tool);
            }
            assert_eq!(new_files(&beside), Vec::<String>::new(), "{tool}: {what}");
        }
        // The new file, which waits beside the link, is swapped: what is there then does not get into the old one.
        let scene = Scene::new(&files, "the new file");
        let beside = scene.other.parent().expect("a directory").to_path_buf();
        std::os::unix::fs::symlink("in/f", beside.join("link")).expect("a link");
        let pause = beside.join("pause");
        pipe(&pause);
        closed(&scene.dir, 0o555);
        let mut child = start(&top.path(tool), args, &beside, "");
        let case = format!("{tool}: the new file");
        let held = held_at(&pause, &mut child, &case);
        wait_for_new(&beside);
        let new = beside.join(&new_files(&beside)[0]);
        std::fs::remove_file(&new).expect("a file");
        std::os::unix::fs::symlink("other", &new).expect("a link");
        refused(&released(held, &pause, child, &case), "the new file", tool);
        closed(&scene.dir, 0o755);
        assert_eq!((text_of(&scene.dir.join("f")), text_of(&scene.other)), (OLD.into(), OTHER.into()), "{tool}");
    }
}

/// The tools that no pipe holds are stopped while the new file is there.
#[test]
fn a_file_is_swapped_while_the_tool_is_stopped() {
    let (top, files) = place("swapped_stopped");
    let rest = "# more\n".repeat(200_000);
    let patch = "--- f\n+++ f\n@@ -1 +1 @@\n-a = 1\n+a = 2\n";
    let tools: [(&str, &[&str], &str); 2] = [("vtoml", &["set", "f", "a", "2"], ""), ("vdiff", &["--apply"], patch)];
    std::thread::scope(|scope| {
        for (tool, args, input) in tools {
            let (exe, files, rest) = (top.path(tool), files.join(tool), &rest);
            scope.spawn(move || {
                build(tool, &exe, &[]);
                for what in SWAPS {
                    let mut late = 0;
                    // It may be over before it is stopped.
                    let held = (0..50).any(|_| {
                        let scene = Scene::new(&files, what);
                        let f = scene.dir.join("f");
                        make(&f, &format!("{OLD}{rest}"), 0o600);
                        let mut child = start(&exe, args, &scene.dir, input);
                        let id = i32::try_from(child.id()).expect("a number");
                        while new_files(&scene.dir).is_empty() && child.try_wait().expect("a child").is_none() {}
                        unsafe { kill(id, STOP[0]) };
                        std::thread::sleep(Duration::from_millis(20));
                        let held = !new_files(&scene.dir).is_empty() && text_of(&f).starts_with(OLD);
                        if held {
                            scene.swap(what);
                        }
                        unsafe { kill(id, STOP[1]) };
                        if held {
                            let out = child.wait_with_output().expect("the end");
                            if out.status.success() {
                                // It was stopped between its last look at the old file and the rename. No system has one step for both, as the README says.
                                // They are one system call after the other, so that is rare: a look that comes earlier is a fault.
                                late += 1;
                                assert!(late < 3, "{tool}: {what}: it did not see that {late} times");
                                return false;
                            }
                            refused(&out, what, tool);
                            // `vdiff`, which may have changed other files by then, keeps the new content and says where it is.
                            for name in new_files(&scene.dir).into_iter().filter(|_| tool == "vdiff") {
                                let new = scene.dir.join(name);
                                assert_eq!(new.metadata().expect("metadata").mode() & 0o7777, 0o600, "{what}");
                                std::fs::remove_file(new).expect("a file");
                            }
                            make(&scene.dir.join("gone"), &text_of(&scene.dir.join("gone")).replace(rest.as_str(), ""), 0o600);
                            scene.check(what, tool);
                        } else {
                            child.wait_with_output().expect("the end");
                        }
                        held
                    });
                    assert!(held, "{tool} was never stopped in time");
                }
            });
        }
    });
}

/// `vsort -o` with one of its inputs: the result goes into the file that was opened, and an input is that file.
#[test]
fn an_output_of_vsort_is_swapped() {
    let (top, files) = place("swapped_output");
    let exe = top.path("vsort");
    build("vsort", &exe, &[]);
    for (args, late) in [(["f", "pause", "-o", "f"], false), (["pause", "f", "-o", "f"], true)] {
        for what in SWAPS {
            let scene = Scene::new(&files, what);
            let f = scene.dir.join("f");
            make(&f, "b\na\n", 0o600);
            let pause = scene.dir.join("pause");
            pipe(&pause);
            let mut child = start(&exe, &args, &scene.dir, "");
            // It opens the pipe when it has opened, and in the first order also read, the file.
            let mut hold = held_at(&pause, &mut child, what);
            std::thread::sleep(Duration::from_millis(20));
            scene.swap(what);
            if late && what == "a pipe" {
                std::fs::remove_file(&f).expect("a pipe that nobody writes to would hold it");
            }
            hold.write_all(b"c\n").expect("the pipe");
            let out = released(hold, &pause, child, what);
            let err = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.success(), !late, "{what}: {err}");
            let gone = text_of(&scene.dir.join("gone"));
            assert_eq!(gone, if late { "b\na\n" } else { "a\nb\nc\n" }, "{what}: {err}");
            assert_eq!((text_of(&scene.other), scene.other.metadata().expect("metadata").mode() & 0o777), (OTHER.into(), 0o644));
        }
    }
}

/// The same in the first moment: the new file has just been made, and the old one was not opened to be written yet.
#[cfg(target_os = "linux")]
#[test]
fn a_file_that_is_written_over_is_swapped_at_once() {
    let (top, files) = place("swapped_at_once");
    if std::fs::metadata("/").expect("metadata").uid() == files.metadata().expect("metadata").uid() {
        eprintln!("not run: root can write in every directory");
        return;
    }
    let tools: [(&str, &[&str]); 2] = [("vsed", &["-i", "--follow-symlinks", "s/1/2/", "link"]), ("vreplace", &["1", "2", "link"])];
    let closed = |dir: &Path, mode| std::fs::set_permissions(dir, std::fs::Permissions::from_mode(mode)).expect("permissions");
    for (tool, args) in tools {
        build(tool, &top.path(tool), &[]);
        for what in SWAPS {
            let scene = Scene::new(&files, what);
            let beside = scene.other.parent().expect("a directory").to_path_buf();
            std::os::unix::fs::symlink("in/f", beside.join("link")).expect("a link");
            closed(&scene.dir, 0o555);
            let said = top.path("said");
            let mut command = Command::new(top.path(tool));
            command.args(args).current_dir(&beside).stderr(std::fs::File::create(&said).expect("a file"));
            let mut done = false;
            let status = damage::traced(&mut command, |_, _| {
                if !done && !new_files(&beside).is_empty() {
                    closed(&scene.dir, 0o755);
                    scene.swap(what);
                    closed(&scene.dir, 0o555);
                    done = true;
                }
                true
            });
            closed(&scene.dir, 0o755);
            let err = text_of(&said);
            assert!(done && status.is_some_and(|s| s != 0), "{tool}: {what}: {status:?}");
            assert!(err.contains("changed since it was read"), "{tool}: {what}: {err}");
            scene.check(what, tool);
            assert_eq!(new_files(&beside), Vec::<String>::new(), "{tool}: {what}");
        }
    }
}

/// Everything in `dir`: the names, what the files say, and when a name last came or went.
fn outside_of(dir: &Path) -> (Vec<(String, String)>, i64, i64) {
    let entries = std::fs::read_dir(dir).expect("a directory");
    let mut all: Vec<(String, String)> =
        entries.map(|e| e.expect("an entry")).map(|e| (e.file_name().into_string().expect("text"), text_of(&e.path()))).collect();
    all.sort();
    let meta = dir.metadata().expect("metadata");
    (all, meta.mtime(), meta.mtime_nsec())
}

/// `dir` gets the name `moved`, and a link to `to` its own.
fn move_away(dir: &Path, moved: &Path, to: &Path) {
    std::fs::rename(dir, moved).expect("another name");
    std::os::unix::fs::symlink(to, dir).expect("a link");
}

/// A directory outside with `f`, and with a file under each name that the tool gave a new file in `dir`.
fn decoy(outside: &Path, dir: &Path) {
    std::fs::create_dir_all(outside).expect("a directory");
    make(&outside.join("f"), OTHER, 0o644);
    for name in new_files(dir) {
        make(&outside.join(name), "decoy\n", 0o644);
    }
}

/// The directory of a named file becomes a link to a place outside while the file is changed: nothing there is read, written, made or removed.
#[test]
fn a_directory_is_swapped_while_a_pipe_holds_the_tool() {
    let (top, files) = place("swapped_directory");
    let tools: [(&str, &[&str]); 3] = [
        ("vsed", &["-i", "s/1/2/;r ../pause", "sub/f"]),
        ("vsed", &["-i.old", "s/1/2/;r ../pause", "sub/f"]),
        ("vreplace", &["1", "2", "sub/f", "../pause"]),
    ];
    std::thread::scope(|scope| {
        for tool in ["vsed", "vreplace"] {
            let exe = top.path(tool);
            scope.spawn(move || build(tool, &exe, &[]));
        }
    });
    for (i, (tool, args)) in tools.into_iter().enumerate() {
        let at = files.join(i.to_string());
        let (work, outside) = (at.join("work"), at.join("outside"));
        let sub = work.join("sub");
        std::fs::create_dir_all(&sub).expect("a directory");
        make(&sub.join("f"), OLD, 0o600);
        let pause = at.join("pause");
        pipe(&pause);
        let mut child = start(&top.path(tool), args, &work, "");
        let held = held_at(&pause, &mut child, tool);
        wait_for_new(&sub);
        decoy(&outside, &sub);
        let before = outside_of(&outside);
        let moved = work.join("moved");
        move_away(&sub, &moved, &outside);
        let out = released(held, &pause, child, tool);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(outside_of(&outside), before, "{tool} {args:?}: {err}");
        // `vsed` holds the directory open and changes the file that it read. `vreplace` opens it again, and it is not the same one.
        assert_eq!(out.status.success(), tool == "vsed", "{err}");
        assert_eq!(err.contains("changed since it was read"), tool == "vreplace", "{err}");
        assert_eq!(text_of(&moved.join("f")), if tool == "vsed" { "a = 2\n" } else { OLD });
        if args[0] == "-i.old" {
            assert_eq!(text_of(&moved.join("f.old")), OLD);
        }
        assert_eq!(new_files(&moved), Vec::<String>::new(), "{tool} {args:?}");
    }
}

/// The same for a directory in which `vreplace` found a file.
#[test]
fn a_found_directory_is_swapped_after_the_new_files_are_written() {
    let (top, files) = place("swapped_found");
    let exe = top.path("vreplace");
    build("vreplace", &exe, &[]);
    let (tree, outside) = (files.join("work/tree"), files.join("outside"));
    for name in ["d0", "d1", "d2"] {
        std::fs::create_dir_all(tree.join(name)).expect("a directory");
        make(&tree.join(name).join("f"), OLD, 0o600);
    }
    let pause = files.join("pause");
    pipe(&pause);
    // The tree is gone through first, and then the pipe is read.
    let mut child = start(&exe, &["1", "2", "tree", "../pause"], &files.join("work"), "");
    let held = held_at(&pause, &mut child, "vreplace");
    for name in ["d2", "d1", "d0"] {
        wait_for_new(&tree.join(name));
    }
    decoy(&outside, &tree.join("d1"));
    let before = outside_of(&outside);
    let moved = tree.join("moved");
    move_away(&tree.join("d1"), &moved, &outside);
    refused(&released(held, &pause, child, "vreplace"), "a directory", "vreplace");
    assert_eq!(outside_of(&outside), before);
    assert_eq!((text_of(&moved.join("f")), new_files(&moved)), (OLD.into(), Vec::new()));
    for name in ["d0", "d2"] {
        assert_eq!(text_of(&tree.join(name).join("f")), "a = 2\n");
        assert_eq!(new_files(&tree.join(name)), Vec::<String>::new());
    }
}

/// Stops a tool as soon as `seen` says so, does `then`, and lets it go on. `None` if it was over before that.
fn stopped(mut child: Child, seen: impl Fn() -> bool, then: impl FnOnce() -> bool) -> Option<std::process::Output> {
    let id = i32::try_from(child.id()).expect("a number");
    while !seen() && child.try_wait().expect("a child").is_none() {}
    unsafe { kill(id, STOP[0]) };
    std::thread::sleep(Duration::from_millis(20));
    let held = child.try_wait().expect("a child").is_none() && then();
    unsafe { kill(id, STOP[1]) };
    let out = child.wait_with_output().expect("the end");
    held.then_some(out)
}

/// Directories of a tree become links to places outside while `vreplace` goes through it: it does not go into them.
#[test]
fn directories_are_swapped_while_vreplace_goes_through_a_tree() {
    let (top, files) = place("swapped_tree");
    let exe = top.path("vreplace");
    build("vreplace", &exe, &[]);
    let done = (0..20).any(|round| {
        let at = files.join(round.to_string());
        let (tree, outside) = (at.join("tree"), at.join("outside"));
        let names: Vec<String> = (0..300).map(|i| format!("d{i}")).collect();
        for name in &names {
            std::fs::create_dir_all(tree.join(name)).expect("a directory");
            make(&tree.join(name).join("f"), OLD, 0o600);
            std::fs::create_dir_all(outside.join(name)).expect("a directory");
            make(&outside.join(name).join("f"), OTHER, 0o644);
        }
        // With `--sync` each new file takes a while.
        let child = start(&exe, &["--sync", "1", "2", "tree"], &at, "");
        let mut before = Vec::new();
        let seen = || names.iter().any(|name| !new_files(&tree.join(name)).is_empty());
        let out = stopped(child, seen, || {
            let mut swapped = 0;
            for name in &names {
                if new_files(&tree.join(name)).is_empty() && text_of(&tree.join(name).join("f")) == OLD {
                    move_away(&tree.join(name), &tree.join(format!("{name}.moved")), &outside.join(name));
                    swapped += 1;
                }
            }
            before = names.iter().map(|name| outside_of(&outside.join(name))).collect();
            swapped > 0
        });
        let Some(out) = out else { return false };
        let after: Vec<_> = names.iter().map(|name| outside_of(&outside.join(name))).collect();
        assert_eq!(after, before, "{}", String::from_utf8_lossy(&out.stderr));
        assert!(!out.status.success());
        true
    });
    assert!(done, "vreplace was never stopped in time");
}

/// A directory of a patch becomes a link to a place outside while the patch is applied: the files go into the directory that was looked at.
#[test]
fn a_directory_is_swapped_while_a_patch_is_applied() {
    let (top, files) = place("swapped_patch");
    let exe = top.path("vdiff");
    build("vdiff", &exe, &[]);
    let names: Vec<String> = (0..100).map(|i| format!("a/f{i}")).collect();
    let mut patch: String = names.iter().map(|n| format!("--- {n}\n+++ {n}\n@@ -1 +1 @@\n-a = 1\n+a = 2\n")).collect();
    patch.push_str("--- /dev/null\n+++ sub/new\n@@ -0,0 +1 @@\n+a = 2\n");
    std::fs::write(files.join("patch"), patch).expect("a patch");
    let done = (0..20).any(|round| {
        let at = files.join(round.to_string());
        let (work, outside) = (at.join("work"), at.join("outside"));
        std::fs::create_dir_all(work.join("a")).expect("a directory");
        std::fs::create_dir_all(work.join("sub")).expect("a directory");
        std::fs::create_dir_all(&outside).expect("a directory");
        for name in &names {
            make(&work.join(name), OLD, 0o600);
        }
        let child = start(&exe, &["--apply", "../../patch"], &work, "");
        let mut before = None;
        let seen = || !new_files(&work.join("a")).is_empty();
        let out = stopped(child, seen, || {
            let early = !work.join("sub/new").exists() && new_files(&work.join("sub")).is_empty();
            if early {
                move_away(&work.join("sub"), &work.join("moved"), &outside);
                before = Some(outside_of(&outside));
            }
            early
        });
        let Some(out) = out else { return false };
        assert_eq!(Some(outside_of(&outside)), before, "{}", String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(text_of(&work.join("moved/new")), "a = 2\n");
        assert_eq!(text_of(&work.join(&names[99])), "a = 2\n");
        true
    });
    assert!(done, "vdiff was never stopped in time");
}

/// A program of the functions of `vdiff` and `posix`, with a stop between two of their steps: it prints a line there and waits for the end of its input. It is built
/// in a copy of the packages, where it can import them.
pub fn hook(top: &Path, name: &str, source: &str) -> PathBuf {
    for package in ["posix", "walk", "vdiff"] {
        let to = top.join("apps").join(package);
        std::fs::create_dir_all(&to).expect("a directory");
        for entry in std::fs::read_dir(root().join("apps").join(package)).expect("a directory") {
            let path = entry.expect("an entry").path();
            // Where somebody built the tool there is a directory with a cache, too.
            if path.is_file() {
                std::fs::copy(&path, to.join(path.file_name().expect("a name"))).expect("a copy");
            }
        }
    }
    let file = top.join("apps/vdiff").join(format!("{name}.vow"));
    std::fs::write(&file, source).expect("a program");
    let exe = top.join(name);
    let out = run_cmd(Command::new(vow_bin()).args(["build", s(&file), "-o", s(&exe)]), Duration::from_secs(600));
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    exe
}

/// Runs a `hook` in `dir`, does `then` while it waits, and lets it end. The status and what it complained of.
fn hooked(exe: &Path, dir: &Path, then: impl FnOnce()) -> (Option<i32>, String) {
    let mut command = Command::new(exe);
    command.current_dir(dir).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = command.spawn().expect("start");
    let mut out = std::io::BufReader::new(child.stdout.take().expect("an output"));
    let mut said = String::new();
    while said != "waits\n" {
        said.clear();
        assert_ne!(std::io::BufRead::read_line(&mut out, &mut said).expect("a line"), 0, "{said}");
    }
    then();
    drop(child.stdin.take());
    let mut rest = String::new();
    std::io::Read::read_to_string(&mut out, &mut rest).expect("the rest");
    let out = child.wait_with_output().expect("the end");
    (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
}

/// The two halves of `posix.locate`. It writes a line into what the link `d/l` leads to.
const LOCATED: &str = r#"
import "pkg:posix/replace.vow";

proc main() -> i64 {
  match posix.open_directory("d/l") {
    error(_) => 2,
    ok(h) => {
      print_line("waits");
      let _ = io.flush();
      match io.read_stdin() {
        ok(s) => Str.drop(s),
        error(_) => {},
      }
      match posix.located_in(h, "d/l") {
        error(_) => 1,
        ok(spot) => {
          let done = match posix.open_in(spot.dir, spot.file, 1025, 0) {
            error(_) => 3,
            ok(f) => {
              let line = "written\n";
              let _ = io.write_all(f, line);
              let _ = io.close(f);
              Str.drop(line);
              0
            },
          };
          posix.close_spot(spot);
          done
        },
      }
    },
  }
}
"#;

/// The directory of a link gets a link to a place outside in its stead, after the tool opened it and before it read the link in it.
#[test]
fn the_directory_of_a_link_is_swapped_before_the_link_is_read() {
    let (top, files) = place("swapped_link_read");
    let exe = hook(&top.path("build"), "located", LOCATED);
    let cases: [(&str, &[(&str, &str)]); 3] = [
        ("one link", &[("l", "f")]),
        ("a chain", &[("l", "m"), ("m", "f")]),
        ("through a directory", &[("l", "sub/m"), ("sub/m", "../f")]),
    ];
    for (name, links) in cases {
        let dir = files.join(name.replace(' ', "_"));
        let (tree, outside) = (dir.join("tree"), dir.join("outside"));
        std::fs::create_dir_all(tree.join("d/sub")).expect("a directory");
        std::fs::create_dir_all(outside.join("sub")).expect("a directory");
        make(&tree.join("d/f"), OLD, 0o644);
        make(&outside.join("victim"), OTHER, 0o644);
        // What the same names lead to in the other directory.
        for (from, to) in links {
            std::os::unix::fs::symlink(to, tree.join("d").join(from)).expect("a link");
            std::os::unix::fs::symlink(outside.join("victim"), outside.join(from)).expect("a link");
        }
        let (status, _) = hooked(&exe, &tree, || move_away(&tree.join("d"), &tree.join("gone"), &outside));
        assert_eq!(status, Some(0), "{name}");
        assert_eq!(text_of(&outside.join("victim")), OTHER, "{name}");
        assert_eq!(text_of(&tree.join("gone/f")), format!("{OLD}written\n"), "{name}");
    }
}

/// The two halves of `vdiff --apply`: the files of `../patch` are read, and then changed.
const APPLIED: &str = r#"
import "apply.vow";

proc main() -> i64 {
  match fs.read("../patch") {
    error(_) => 3,
    ok(patch) => {
      let w = vdiff.work(patch, vdiff.Apply.apply(-2, false, false, 2));
      Str.drop(patch);
      print_line("waits");
      let _ = io.flush();
      match io.read_stdin() {
        ok(s) => Str.drop(s),
        error(_) => {},
      }
      vdiff.commit(w)
    },
  }
}
"#;

/// A directory that a patch has read in is moved away before the patch makes directories below it: it is not made again, and everything goes where the files are.
#[test]
fn a_directory_of_a_patch_is_moved_away_before_one_is_made_in_it() {
    let (top, files) = place("swapped_made");
    let exe = hook(&top.path("build"), "applied", APPLIED);
    let patch = "--- d/f\n+++ d/f\n@@ -1 +1 @@\n-a = 1\n+a = 2\n--- /dev/null\n+++ d/sub/deep/new\n@@ -0,0 +1 @@\n+a = 2\n";
    for swapped in [false, true] {
        let dir = files.join(swapped.to_string());
        let (work, outside) = (dir.join("work"), dir.join("outside"));
        std::fs::create_dir_all(work.join("d")).expect("a directory");
        std::fs::create_dir_all(&outside).expect("a directory");
        make(&work.join("d/f"), OLD, 0o600);
        std::fs::write(dir.join("patch"), patch).expect("a patch");
        let (status, _) = hooked(&exe, &work, || {
            std::fs::rename(work.join("d"), work.join("moved")).expect("another name");
            if swapped {
                std::os::unix::fs::symlink(&outside, work.join("d")).expect("a link");
            }
        });
        assert_eq!(status, Some(0));
        assert_eq!(text_of(&work.join("moved/f")), "a = 2\n");
        assert_eq!(text_of(&work.join("moved/sub/deep/new")), "a = 2\n");
        let left: Vec<_> = std::fs::read_dir(&work).expect("a directory").map(|e| e.expect("an entry").file_name()).collect();
        assert_eq!(left.len(), if swapped { 2 } else { 1 }, "{left:?}");
        assert_eq!(std::fs::read_dir(&outside).expect("a directory").count(), 0);
    }
}

/// `vdiff --apply` as `vdiff.commit` does it, with a stop before the first file is renamed.
const RENAMED: &str = r#"
import "apply.vow";

proc main() -> i64 {
  match fs.read("../patch") {
    error(_) => 3,
    ok(patch) => {
      let w = vdiff.work(patch, vdiff.Apply.apply(-2, false, false, 2));
      Str.drop(patch);
      let w = vdiff.prepare(w);
      let asides = vdiff.asides(w.held, w.all);
      print_line("waits");
      let _ = io.flush();
      match io.read_stdin() {
        ok(s) => Str.drop(s),
        error(_) => {},
      }
      let done = vdiff.steps(w.held, w.all, asides);
      let whole = vdiff.take_back(w.held, w.all, asides, done);
      let steps(_, _, states) = done;
      vec.free_all(states, Str.drop);
      vec.free_all(asides, Str.drop);
      vdiff.free_work(w);
      if whole { 0 } else { 1 }
    },
  }
}
"#;

/// A directory that does not stay open, past the 24th, is moved away before the first rename. The files before it are put back, and those after
/// it were never changed: nothing is said about them.
#[test]
fn a_directory_of_a_patch_is_moved_away_before_the_first_rename() {
    let (top, files) = place("swapped_renamed");
    let exe = hook(&top.path("build"), "renamed", RENAMED);
    let (work, outside) = (files.join("work"), files.join("outside"));
    std::fs::create_dir_all(&outside).expect("a directory");
    let names: Vec<String> = (0..30).map(|i| format!("d{i:02}/f")).collect();
    for name in &names {
        let path = work.join(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        make(&path, OLD, 0o600);
    }
    let patch: String = names.iter().map(|n| format!("--- {n}\n+++ {n}\n@@ -1 +1 @@\n-a = 1\n+a = 2\n")).collect();
    std::fs::write(files.join("patch"), patch).expect("a patch");
    let moved = outside.join("d25");
    let (status, err) = hooked(&exe, &work, || std::fs::rename(work.join("d25"), &moved).expect("another name"));
    assert_eq!(status, Some(0), "{err}");
    assert!(err.contains("d25/f: No such file or directory"), "{err}");
    assert!(!err.contains("could not be put back"), "{err}");
    for (i, name) in names.iter().enumerate() {
        let at = if i == 25 { moved.join("f") } else { work.join(name) };
        assert_eq!(text_of(&at), OLD, "{name}");
    }
}

/// The directories of the parts `a/b/f`, `a/g` and `a/b/c/f` of a patch, with a stop before the last, in which it makes a file. `MOST` of them stay open.
const BELOW: &str = r#"
import "held.vow";

proc main() -> i64 {
  let dirs(index, open, noted, _, near) = vdiff.no_dirs();
  let d = vdiff.Dirs.dirs(index, open, noted, MOST, near);
  let d = vdiff.hold(vdiff.hold(d, "a/b/f"), "a/g");
  print_line("waits");
  let _ = io.flush();
  match io.read_stdin() {
    ok(s) => Str.drop(s),
    error(_) => {},
  }
  let d = vdiff.hold(d, "a/b/c/f");
  let r = match vdiff.dir_held(d, "a/b/c/f") {
    error(_) => 2,
    ok(h) => {
      let r = match dir.open_name(h, "made", 193, 420) {
        error(_) => 3,
        ok(f) => {
          io.close(f);
          0
        },
      };
      io.close(h);
      r
    },
  };
  vdiff.close_dirs(d);
  r
}
"#;

/// Another directory gets the name of one that `vdiff` has open or has noted, while it is in the one above it. What is below that name is looked for in the
/// one that it knows, or not at all.
#[test]
fn a_directory_of_a_patch_is_swapped_between_two_parts() {
    let (top, files) = place("swapped_below");
    for (most, status) in [("24", 0), ("0", 2)] {
        let exe = hook(&top.path(&format!("build{most}")), "below", &BELOW.replace("MOST", most));
        let work = files.join(format!("work{most}"));
        for dir in ["a/b/c", "other/c"] {
            std::fs::create_dir_all(work.join(dir)).expect("a directory");
        }
        let (now, _) = hooked(&exe, &work, || {
            std::fs::rename(work.join("a/b"), work.join("moved")).expect("another name");
            std::fs::rename(work.join("other"), work.join("a/b")).expect("another name");
        });
        assert!(!work.join("a/b/c/made").exists(), "{most} stay open: a file in the wrong directory");
        assert_eq!((now, work.join("moved/c/made").exists()), (Some(status), status == 0), "{most} stay open");
    }
}

/// A directory is moved out of the tree while `vreplace` is far below it, after the one over it was closed: `..` leads to another directory then, and nothing there is
/// touched.
#[test]
fn a_parent_is_moved_away_while_vreplace_is_far_below_it() {
    let (top, files) = place("swapped_parent");
    let exe = top.path("vreplace");
    build("vreplace", &exe, &[]);
    let done = (0..20).any(|round| {
        let at = files.join(round.to_string());
        let (tree, outside) = (at.join("tree"), at.join("outside"));
        let mut levels = vec![tree];
        for _ in 0..60 {
            let next = levels[levels.len() - 1].join("d");
            levels.push(next);
        }
        std::fs::create_dir_all(&levels[60]).expect("a directory");
        for dir in &levels {
            make(&dir.join("f"), OLD, 0o600);
        }
        std::fs::create_dir_all(outside.join("d")).expect("a directory");
        make(&outside.join("f"), OTHER, 0o644);
        make(&outside.join("d/f"), OTHER, 0o644);
        let child = start(&exe, &["--sync", "1", "2", "tree"], &at, "");
        let seen = || !new_files(&levels[60]).is_empty();
        let mut before = (0, 0);
        let out = stopped(child, seen, || {
            // The walk is still far below level 40, and the directory over that one, past the 24th, is closed.
            let early = new_files(&levels[50]).is_empty() && text_of(&levels[50].join("f")) == OLD;
            if early {
                std::fs::rename(&levels[40], outside.join("moved")).expect("another name");
                before = outside.metadata().map(|m| (m.mtime(), m.mtime_nsec())).expect("metadata");
            }
            early
        });
        let Some(out) = out else { return false };
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("changed since it was read"), "{err}");
        // Nothing was made there, also not for a while.
        assert_eq!(outside.metadata().map(|m| (m.mtime(), m.mtime_nsec())).expect("metadata"), before, "{err}");
        for (dir, names) in [(outside.clone(), 3), (outside.join("d"), 1)] {
            assert_eq!(std::fs::read_dir(&dir).expect("a directory").count(), names, "{err}");
            assert_eq!(text_of(&dir.join("f")), OTHER, "{err}");
        }
        true
    });
    assert!(done, "vreplace was never stopped in time");
}
