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

/// Runs a tool that may have 64 files open.
fn with_64(exe: &Path, args: &[&str], dir: &Path) {
    let mut command = Command::new("sh");
    command.args(["-c", "ulimit -n 64 && exec \"$0\" \"$@\""]).arg(exe).args(args).current_dir(dir);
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
    with_64(&exe, &["1", "2", "."], &root);
    all_say(&root, &files, "a = 2\n");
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
    with_64(&exe, &["--apply", s(&at)], &root);
    all_say(&root, &files, "a = 2\n");
    with_64(&exe, &["--apply", "--reverse", s(&at)], &root);
    all_say(&root, &files, "a = 1\n");
}
