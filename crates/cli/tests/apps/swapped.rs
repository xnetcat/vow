//! Somebody who may write in the directory puts something else at the name of a file while a tool changes that file. The tool writes nothing into what is
//! there then, gives its content to nobody, and leaves the old file as it was.
use super::*;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::process::Child;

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

/// Writes to a pipe, which waits until the tool reads it.
fn write_pipe(path: PathBuf) -> std::thread::JoinHandle<()> {
    std::thread::spawn(move || {
        let pipe = std::fs::OpenOptions::new().write(true).open(path).expect("a pipe");
        // On macOS a reader that is still opening can miss the end of a pipe that is closed at once, and then waits for ever.
        std::thread::sleep(Duration::from_millis(20));
        drop(pipe);
    })
}

fn wait_for_new(dir: &Path) {
    let start = std::time::Instant::now();
    while new_files(dir).is_empty() {
        assert!(start.elapsed() < Duration::from_secs(60), "there is no new file");
        std::thread::sleep(Duration::from_millis(2));
    }
}

fn refused(child: Child, what: &str, tool: &str) {
    let out = child.wait_with_output().expect("the end");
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
            let child = start(&top.path(tool), args, &scene.dir, "");
            wait_for_new(&scene.dir);
            scene.swap(what);
            let writer = write_pipe(pause);
            refused(child, what, tool);
            writer.join().expect("the pipe");
            scene.check(what, tool);
            assert!(!scene.dir.join("f.old").exists(), "{tool}: {what}");
        }
        // The same without anything of it: the pipe alone does no harm.
        let scene = Scene::new(&files, "none");
        let pause = scene.dir.join("pause");
        pipe(&pause);
        let child = start(&top.path(tool), args, &scene.dir, "");
        wait_for_new(&scene.dir);
        write_pipe(pause).join().expect("the pipe");
        assert!(child.wait_with_output().expect("the end").status.success(), "{tool}");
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
            let child = start(&top.path(tool), args, &beside, "");
            wait_for_new(&beside);
            if what != "none" {
                closed(&scene.dir, 0o755);
                scene.swap(what);
                closed(&scene.dir, 0o555);
            }
            let writer = write_pipe(pause);
            if what == "none" {
                let out = child.wait_with_output().expect("the end");
                assert!(out.status.success(), "{tool}: {}", String::from_utf8_lossy(&out.stderr));
                let f = scene.dir.join("f");
                assert_eq!(text_of(&f), if tool == "vsed" { OLD } else { "a = 2\n" }, "{tool}");
                assert_eq!(f.metadata().expect("metadata").mode() & 0o7777, 0o600, "{tool}");
            } else {
                refused(child, what, tool);
            }
            writer.join().expect("the pipe");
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
        let child = start(&top.path(tool), args, &beside, "");
        wait_for_new(&beside);
        let new = beside.join(&new_files(&beside)[0]);
        std::fs::remove_file(&new).expect("a file");
        std::os::unix::fs::symlink("other", &new).expect("a link");
        write_pipe(pause).join().expect("the pipe");
        refused(child, "the new file", tool);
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
                            refused(child, what, tool);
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
            let child = start(&exe, &args, &scene.dir, "");
            // It opens the pipe when it has opened, and in the first order also read, the file.
            let mut hold = std::fs::OpenOptions::new().write(true).open(&pause).expect("a pipe");
            std::thread::sleep(Duration::from_millis(20));
            scene.swap(what);
            if late && what == "a pipe" {
                std::fs::remove_file(&f).expect("a pipe that nobody writes to would hold it");
            }
            hold.write_all(b"c\n").expect("the pipe");
            drop(hold);
            let out = child.wait_with_output().expect("the end");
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
    let mut all: Vec<(String, String)> = entries
        .map(|e| e.expect("an entry"))
        .map(|e| (e.file_name().into_string().expect("text"), text_of(&e.path())))
        .collect();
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
        let child = start(&top.path(tool), args, &work, "");
        wait_for_new(&sub);
        decoy(&outside, &sub);
        let before = outside_of(&outside);
        let moved = work.join("moved");
        move_away(&sub, &moved, &outside);
        write_pipe(pause).join().expect("the pipe");
        // `vsed` holds the directory open and changes the file that it read. `vreplace` opens it again, and it is not the same one.
        if tool == "vsed" {
            let out = child.wait_with_output().expect("the end");
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            assert_eq!(text_of(&moved.join("f")), "a = 2\n");
            if args[0] == "-i.old" {
                assert_eq!(text_of(&moved.join("f.old")), OLD);
            }
        } else {
            refused(child, "a directory", tool);
            assert_eq!(text_of(&moved.join("f")), OLD);
        }
        assert_eq!(outside_of(&outside), before, "{tool} {args:?}");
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
    let child = start(&exe, &["1", "2", "tree", "../pause"], &files.join("work"), "");
    for name in ["d2", "d1", "d0"] {
        wait_for_new(&tree.join(name));
    }
    let writer_of_pipe = || write_pipe(pause.clone()).join().expect("the pipe");
    decoy(&outside, &tree.join("d1"));
    let before = outside_of(&outside);
    let moved = tree.join("moved");
    move_away(&tree.join("d1"), &moved, &outside);
    writer_of_pipe();
    refused(child, "a directory", "vreplace");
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
