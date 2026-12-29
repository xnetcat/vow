//! Trees deeper and wider than the files that a program may have open: a new terminal on macOS allows 256.
use super::*;

/// 300 directories one in another, and 300 next to each other, with a file in each. The paths of the files.
fn many(root: &Path) -> Vec<String> {
    let mut files = Vec::new();
    let mut deep = String::from("deep");
    for _ in 0..300 {
        deep.push_str("/d");
        files.push(format!("{deep}/f"));
    }
    files.extend((0..300).map(|i| format!("wide/w{i}/f")));
    for file in &files {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(path, "a = 1\n").expect("a file");
    }
    files
}

/// Runs a tool that may have `files` files open.
fn with_open(files: u32, exe: &Path, args: &[&str], dir: &Path) {
    let mut command = Command::new("sh");
    command.args(["-c", &format!("ulimit -n {files} && exec \"$0\" \"$@\"")]).arg(exe).args(args).current_dir(dir);
    let out = run_cmd(&mut command, Duration::from_secs(300));
    assert_eq!(out.status, Some(0), "{args:?}: {}", out.stderr);
}

fn all_say(root: &Path, files: &[String], content: &str) {
    for file in files {
        assert_eq!(std::fs::read_to_string(root.join(file)).expect("a text"), content, "{file}");
    }
}

#[test]
fn vreplace_needs_few_handles_for_a_large_tree() {
    let (top, root) = place("deep_vreplace");
    let exe = top.path("vreplace");
    build("vreplace", &exe, &[]);
    let files = many(&root);
    with_open(64, &exe, &["1", "2", "."], &root);
    all_say(&root, &files, "a = 2\n");
    // Below 50 or so a program gets 25 on macOS, whatever the limit says.
    with_open(16, &exe, &["2", "3", "."], &root);
    all_say(&root, &files, "a = 3\n");
}

#[test]
fn a_patch_of_many_directories_needs_few_handles() {
    let (top, root) = place("deep_vdiff");
    let exe = top.path("vdiff");
    build("vdiff", &exe, &[]);
    let files = many(&root);
    let patch: String = files.iter().map(|n| format!("--- {n}\n+++ {n}\n@@ -1 +1 @@\n-a = 1\n+a = 2\n")).collect();
    let at = top.path("patch");
    std::fs::write(&at, patch).expect("a patch");
    with_open(64, &exe, &["--apply", s(&at)], &root);
    all_say(&root, &files, "a = 2\n");
    with_open(16, &exe, &["--apply", "--reverse", s(&at)], &root);
    all_say(&root, &files, "a = 1\n");
}

/// The directory in which 400 new files wait is moved out of a tree of 1200 directories. It is looked for once: a search through the tree for
/// each of the files took most of a minute.
#[test]
fn a_directory_that_is_gone_is_looked_for_once() {
    let (top, files) = place("deep_gone");
    let exe = top.path("vreplace");
    build("vreplace", &exe, &[]);
    let (tree, outside) = (files.join("work/tree"), files.join("outside"));
    std::fs::create_dir_all(&outside).expect("a directory");
    let kept: Vec<_> = (0..1200).map(|i| tree.join(format!("d{i}/e"))).collect();
    for dir in &kept {
        std::fs::create_dir_all(dir).expect("a directory");
    }
    std::fs::write(tree.join("d0/f"), "old\n").expect("a file");
    std::fs::create_dir_all(tree.join("z")).expect("a directory");
    for i in 0..400 {
        std::fs::write(tree.join(format!("z/{i}")), "old\n").expect("a file");
    }
    let pause = files.join("pause");
    assert!(Command::new("mkfifo").arg(&pause).status().expect("mkfifo").success());
    let mut command = Command::new(&exe);
    command.args(["old", "new", "tree", "../pause"]).current_dir(files.join("work"));
    let child = command.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("start");
    // The tree is gone through before the pipe is opened, so every new file is written when this returns.
    let writer = std::fs::OpenOptions::new().write(true).open(&pause).expect("a pipe");
    std::fs::rename(tree.join("z"), outside.join("z")).expect("another name");
    let start = std::time::Instant::now();
    // On macOS a reader that is still opening can miss the end of a pipe that is closed at once.
    std::thread::sleep(Duration::from_millis(20));
    drop(writer);
    let out = child.wait_with_output().expect("the end");
    let took = start.elapsed();
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("changed since it was read"));
    assert_eq!(std::fs::read_to_string(tree.join("d0/f")).expect("a text"), "new\n");
    assert_eq!(std::fs::read_to_string(outside.join("z/0")).expect("a text"), "old\n");
    assert!(took < Duration::from_secs(20), "{took:?}");
}

/// The walk counts the directories in a part of a directory's entries by looking at that part. It looked at every entry, which is slow for a
/// directory with very many files: these calls took 20 seconds then.
const COUNTED: &str = r#"
import "pkg:walk/held.vow";

proc main() -> i64 {
  let v = for i in 0..400000 with v: vec.Vec(walk.Entry) = vec.new() {
    vec.push(v, walk.Entry.entry("", fs.directory()))
  };
  let n = for i in 0..100000 with n: i64 = 0 { n + walk.directories(v, i, i + 1) };
  vec.free_all(v, walk.Entry.free);
  if n == 100000 { 0 } else { 1 }
}
"#;

#[test]
fn a_part_of_a_directory_is_counted_by_itself() {
    let (top, files) = place("deep_counted");
    let exe = swapped::hook(&top.path("build"), "counted", COUNTED);
    let out = run_cmd(Command::new(&exe).current_dir(&files), Duration::from_secs(8));
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}
