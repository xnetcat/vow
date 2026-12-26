use super::*;

#[test]
fn vdiff_prints_what_diff_prints() {
    let (top, files) = place("vdiff");
    let exe = top.path("vdiff");
    build("vdiff", &exe, &[]);
    compare("vdiff", &files, false, 1, || {
        let mut command = Command::new(&exe);
        command.env("TZ", "UTC");
        command
    });
    let module = top.path("vdiff.wasm");
    build("vdiff", &module, &["--target", "wasm"]);
    compare("vdiff", &files, false, 4, || in_engine("node", &module));
}

/// All files below `dir` with what is in them, by name.
fn tree(dir: &Path) -> Vec<(PathBuf, Vec<u8>)> {
    let mut all = Vec::new();
    for entry in std::fs::read_dir(dir).expect("a directory") {
        let path = entry.expect("an entry").path();
        if path.symlink_metadata().expect("what it is").is_dir() {
            all.extend(tree(&path));
        } else {
            all.push((path.clone(), std::fs::read(path).unwrap_or_default()));
        }
    }
    all.sort();
    all
}

#[test]
#[cfg(unix)]
fn vdiff_applies_all_or_nothing() {
    let (top, files) = place("vdiff_apply");
    let exe = top.path("vdiff");
    build("vdiff", &exe, &[]);
    let write = |path: &str, text: &str| {
        let path = files.join(path);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(path, text).expect("a file");
    };
    let lines = |n: usize| (0..n).map(|i| format!("line {i}\n")).collect::<String>();
    write("a/long", &lines(2000));
    write("b/long", &lines(2000).replace("line 77\n", "").replace("line 1500\n", "new\nnewer\n"));
    write("a/with space\nand line", "1\n2\n3");
    write("b/with space\nand line", "1\n2\n4\n");
    write("a/gone", "x\n");
    write("b/sub/dir/made", "y\n");
    let run = |args: &[&str], input: &[u8], dir: &Path| say(&mut Command::new(&exe), args, input, dir);
    let (patch, _, status) = run(&["-rNu", "a", "b"], b"", &files);
    assert_eq!(status, Some(1));

    let (a, b) = (files.join("a"), files.join("b"));
    let by_name = |dir: &Path| -> Vec<_> {
        tree(dir).into_iter().map(|(path, text)| (path.strip_prefix(dir).expect("below").to_path_buf(), text)).collect()
    };
    let (old, new) = (by_name(&a), by_name(&b));
    // One hunk of the last file does not fit: nothing changes, and nothing stays behind.
    let spoiled = patch.replace("-3\n", "-5\n");
    let (_, err, status) = run(&["--apply"], spoiled.as_bytes(), &a);
    assert_eq!((err.as_str(), status), ("vdiff: the patch does not fit; no file was changed\n", Some(1)));
    assert_eq!(by_name(&a), old);
    // There, and back.
    assert_eq!(run(&["--apply"], patch.as_bytes(), &a).2, Some(0));
    assert_eq!(by_name(&a), new);
    assert_eq!(run(&["--apply", "--reverse"], patch.as_bytes(), &a).2, Some(0));
    assert_eq!(by_name(&a), old);
    // The lines have moved, and a line of the context is another one.
    write("a/long", &format!("first\n{}", lines(2000).replace("line 1503\n", "other\n")));
    let (out, _, status) = run(&["--apply"], patch.as_bytes(), &a);
    assert_eq!(status, Some(0), "{out}");
    assert!(out.contains("Hunk #1 succeeded at 76 (offset 1 line).\nHunk #2 succeeded at 1498 with fuzz 1 (offset 1 line).\n"), "{out}");

    // A directory that cannot be written: the file that could be is not changed either.
    if !std::env::var("USER").is_ok_and(|u| u == "root") {
        use std::os::unix::fs::PermissionsExt;
        write("c/one", "1\n");
        write("c/shut/two", "2\n");
        let shut = files.join("c/shut");
        std::fs::set_permissions(&shut, std::fs::Permissions::from_mode(0o555)).expect("permissions");
        let patch = "--- one\n+++ one\n@@ -1 +1 @@\n-1\n+3\n--- shut/two\n+++ shut/two\n@@ -1 +1 @@\n-2\n+3\n";
        let before = tree(&files.join("c"));
        let (_, err, status) = run(&["--apply"], patch.as_bytes(), &files.join("c"));
        std::fs::set_permissions(&shut, std::fs::Permissions::from_mode(0o755)).expect("permissions");
        assert_eq!((err.as_str(), status), ("vdiff: shut/two: Permission denied\nvdiff: no file was changed\n", Some(2)));
        assert_eq!(tree(&files.join("c")), before);
    }

    // The disk takes no more in the middle of the second file: the first is not changed either.
    write("e/one", "1\n");
    write("e/two", &"2\n".repeat(400_000));
    let patch = "--- one\n+++ one\n@@ -1 +1 @@\n-1\n+3\n--- two\n+++ two\n@@ -1,4 +1,5 @@\n+3\n 2\n 2\n 2\n 2\n";
    let before = tree(&files.join("e"));
    let mut short = Command::new("sh");
    short.args(["-c", "trap '' XFSZ; ulimit -f 200; exec \"$0\" \"$@\""]).arg(&exe);
    let (_, err, status) = say(&mut short, &["--apply"], patch.as_bytes(), &files.join("e"));
    assert_eq!((err.as_str(), status), ("vdiff: two: File too large\nvdiff: no file was changed\n", Some(2)));
    assert!(tree(&files.join("e")) == before);

    // Names that lead out of the directory.
    write("d/in", "1\n");
    write("out", "1\n");
    std::os::unix::fs::symlink("..", files.join("d/up")).expect("a link");
    for name in ["../out", "up/out", "/out", "in/../../out"] {
        let patch = format!("--- {name}\n+++ {name}\n@@ -1 +1 @@\n-1\n+2\n");
        assert_eq!(run(&["--apply"], patch.as_bytes(), &files.join("d")).2, Some(1), "{name}");
    }
    assert_eq!(std::fs::read(files.join("out")).expect("a file"), b"1\n");
    // Damaged patches.
    for cut in 1..patch.len().min(700) {
        if patch.is_char_boundary(cut) {
            let (_, _, status) = run(&["--apply", "--check"], &patch.as_bytes()[..cut], &b);
            assert!(matches!(status, Some(0 | 1)), "{cut}: {status:?}");
        }
    }
}

#[test]
#[cfg(unix)]
fn vdiff_holds_out() {
    let (top, files) = place("vdiff_hard");
    let exe = top.path("vdiff");
    build("vdiff", &exe, &[]);
    let run = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    // One line of 20 MB, and all lines the same or all different.
    std::fs::write(files.join("long"), "word ".repeat(4_000_000)).expect("a file");
    std::fs::write(files.join("longer"), "word ".repeat(4_000_001)).expect("a file");
    let (out, _, status) = run(&["-q", "-w", "long", "longer"]);
    assert_eq!((out.as_str(), status), ("Files long and longer differ\n", Some(1)));
    std::fs::write(files.join("same"), "x\n".repeat(200_000)).expect("a file");
    std::fs::write(files.join("fewer"), "x\n".repeat(100_000)).expect("a file");
    let (out, _, status) = run(&["-e", "same", "fewer"]);
    assert_eq!((out.as_str(), status), ("100001,200000d\n", Some(1)));
    let numbers = |from: u32| (from..from + 200_000).map(|i| format!("{i}\n")).collect::<String>();
    std::fs::write(files.join("n1"), numbers(0)).expect("a file");
    std::fs::write(files.join("n2"), numbers(1_000_000)).expect("a file");
    let (out, _, status) = run(&["n1", "n2"]);
    assert_eq!((out.lines().next(), out.lines().count(), status), (Some("1,200000c1,200000"), 400_002, Some(1)));
    // Directories in themselves by links, two of them, so that there are 2^40 paths.
    std::fs::create_dir_all(files.join("p/d")).expect("a directory");
    std::fs::create_dir_all(files.join("q/d")).expect("a directory");
    std::os::unix::fs::symlink(".", files.join("p/d/again")).expect("a link");
    std::os::unix::fs::symlink(".", files.join("q/d/again")).expect("a link");
    std::os::unix::fs::symlink("../d", files.join("p/d/more")).expect("a link");
    std::os::unix::fs::symlink("../d", files.join("q/d/more")).expect("a link");
    let expected = "vdiff: p/d/again: recursive directory loop\nvdiff: p/d/more: recursive directory loop\n";
    assert_eq!(run(&["-r", "p", "q"]), (String::new(), expected.into(), Some(2)));
    assert_eq!(unread(&mut Command::new(&exe), &["n1", "n2"], &files), Some(2));
    // Of a directory that cannot be read nobody knows what is missing in it, so nothing is said of the other one.
    use std::os::unix::fs::PermissionsExt;
    for name in ["s/shut/in", "t/shut/in", "t/shut/more", "s/z", "t/z"] {
        std::fs::create_dir_all(files.join(name).parent().expect("a directory")).expect("a directory");
        std::fs::write(files.join(name), name).expect("a file");
    }
    std::fs::set_permissions(files.join("s/shut"), PermissionsExt::from_mode(0o0)).expect("no rights");
    if std::fs::read_dir(files.join("s/shut")).is_err() {
        let expected = "vdiff: s/shut: Permission denied\n";
        assert_eq!(run(&["-rq", "s", "t"]), ("Files s/z and t/z differ\n".into(), expected.into(), Some(2)));
    }
    std::fs::set_permissions(files.join("s/shut"), PermissionsExt::from_mode(0o755)).expect("rights");
    if cfg!(target_os = "linux") {
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a device");
        let out = Command::new(&exe).args(["n1", "n2"]).current_dir(&files).stdout(full).stderr(Stdio::piped()).output().expect("start");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "vdiff: standard output: No space left on device\n");
        assert_eq!(out.status.code(), Some(2));
    }
}
