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

/// Damaged patches, and those that cannot be applied as a whole: the status, a part of what is said, and nothing is changed. Where the status is 0, what `f` is then.
#[test]
#[cfg(unix)]
fn vdiff_drops_no_part_of_a_patch() {
    use std::os::unix::fs::PermissionsExt;
    let (top, files) = place("vdiff_table");
    let exe = top.path("vdiff");
    build("vdiff", &exe, &[]);
    let lines: String = (1..10).map(|i| format!("{i}\n")).collect();
    let (head, one, two) = ("--- f\n+++ f\n", "@@ -1,2 +1,2 @@\n-1\n+one\n 2\n", "@@ -8,2 +8,2 @@\n 8\n-9\n+nine\n");
    let new = |name: &str| format!("--- /dev/null\n+++ {name}\n@@ -0,0 +1 @@\n+x\n");
    let edit = |name: &str| format!("--- {name}\n+++ {name}\n@@ -1 +1 @@\n-a\n+b\n");
    let gone = |name: &str| format!("--- {name}\n+++ /dev/null\n@@ -1 +0,0 @@\n-a\n");
    let both = lines.replace('1', "one").replace('9', "nine");
    let first = lines.replace('1', "one");
    let cases: [(String, i32, &str); 27] = [
        (format!("{head}{one}{two}"), 0, &both),
        (format!("{head}\n{one}{two}"), 0, &both),
        (format!("{head} \n\r\n{one}{two}"), 0, &both),
        (format!("{head}{one}-- \n2.1\n\n"), 0, &first),
        (format!("{head}{one}\nOnly in a: b\n"), 0, &first),
        (format!("{head}word\n{one}{two}"), 1, "line 3 of the patch: a hunk for the file has to be here"),
        (head.into(), 1, "line 3 of the patch: a hunk for the file has to be here"),
        (format!("{head}{one}--- a\n+++ a\n"), 1, "line 9 of the patch: a hunk for the file has to be here"),
        (format!("{head}@{one}"), 1, "line 3 of the patch: the hunk is damaged"),
        (format!("{head}{}", one.replace("-1,2", "1,2")), 1, "line 3 of the patch: the hunk is damaged"),
        (format!("{head}{one}@{two}"), 1, "line 7 of the patch: the hunk is damaged"),
        (format!("{head}{one}{}", two.replace("-8", "8")), 1, "line 7 of the patch: the hunk is damaged"),
        (format!("{head}{one}\n{two}"), 1, "line 7 of the patch: the hunk is damaged"),
        (format!("{head}{one}word\n{two}"), 1, "line 8 of the patch: a hunk that belongs to no file"),
        (format!("{head}{one}word\n@{two}"), 1, "line 8 of the patch: a hunk that belongs to no file"),
        (one.into(), 1, "line 1 of the patch: a hunk that belongs to no file"),
        (format!("text\n{one}{head}{two}"), 1, "line 2 of the patch: a hunk that belongs to no file"),
        (format!("{}--- f\n++ f\n{one}", edit("a")), 1, "line 8 of the patch: a hunk that belongs to no file"),
        (format!("{head}@@ -1 +1 @@\n-1\n+one\n+more\n"), 1, "line 6 of the patch: the hunk is damaged"),
        (format!("{head}@@ -1 +1 @@\n-1\n+one\n-2\n"), 1, "line 6 of the patch: the hunk is damaged"),
        (format!("{}{}", new("n"), new("n/m")), 1, "n: in the patch it is a file, and the directory of n/m"),
        (format!("{}{}", new("n/k/m"), new("n")), 1, "n: in the patch it is a file, and the directory of n/k/m"),
        (format!("{}{}", gone("a"), new("a/b")), 1, "a/b: Not a directory"),
        (format!("{}{}", edit("a"), gone("shut/b")), 2, "shut/b: Permission denied\nvdiff: no file was changed"),
        (format!("{}{}{}", edit("a"), new("d/e/x"), new("shut/c")), 2, "shut/c: Permission denied\nvdiff: no file was changed"),
        (format!("{}{}", new("d/e/x"), edit("shut/b")), 2, "shut/b: Permission denied\nvdiff: no file was changed"),
        (format!("{}{}", new("d/e/x"), new("shut/c/y")), 2, "shut/c/y: Permission denied\nvdiff: no file was changed"),
    ];
    let root = std::env::var("USER").is_ok_and(|u| u == "root");
    for (n, (patch, want, said)) in cases.iter().enumerate() {
        if root && *want == 2 {
            continue;
        }
        let dir = files.join(n.to_string());
        std::fs::create_dir_all(dir.join("shut")).expect("a directory");
        for (name, text) in [("f", lines.as_str()), ("a", "a\n"), ("shut/b", "a\n")] {
            std::fs::write(dir.join(name), text).expect("a file");
        }
        std::fs::set_permissions(dir.join("shut"), PermissionsExt::from_mode(0o555)).expect("permissions");
        let before = tree(&dir);
        if *want < 2 {
            let (_, _, status) = say(&mut Command::new(&exe), &["--apply", "--check"], patch.as_bytes(), &dir);
            assert_eq!(status, Some(*want), "--check: {patch}");
            assert!(tree(&dir) == before, "--check: {patch}");
        }
        let (_, err, status) = say(&mut Command::new(&exe), &["--apply"], patch.as_bytes(), &dir);
        let after = tree(&dir);
        let dirs = dir.join("d").exists() || dir.join("n").exists();
        std::fs::set_permissions(dir.join("shut"), PermissionsExt::from_mode(0o755)).expect("permissions");
        assert_eq!(status, Some(*want), "{patch}: {err}");
        if *want == 0 {
            assert_eq!((std::fs::read_to_string(dir.join("f")).expect("a file").as_str(), err.as_str()), (*said, ""), "{patch}");
        } else {
            assert!(err.contains(said), "{patch}: {err}");
            assert!(after == before && !dirs, "{patch}: {err}");
        }
    }
}

/// Blank lines can stand before the first hunk of a file that is not there yet, too, and of one that a patch taken back makes again.
#[test]
#[cfg(unix)]
fn vdiff_makes_a_file_after_blank_lines() {
    let (top, files) = place("vdiff_blank");
    let exe = top.path("vdiff");
    build("vdiff", &exe, &[]);
    for (n, blank) in ["", "\n", "\n \n\n"].into_iter().enumerate() {
        let dir = files.join(n.to_string());
        std::fs::create_dir(&dir).expect("a directory");
        for (args, hunk) in [(&["--apply"][..], "@@ -0,0 +1 @@\n+x\n"), (&["--apply", "--reverse"], "@@ -1 +0,0 @@\n-x\n")] {
            let patch = format!("--- f\n+++ f\n{blank}{hunk}");
            let (_, err, status) = say(&mut Command::new(&exe), args, patch.as_bytes(), &dir);
            assert_eq!((status, err.as_str()), (Some(0), ""), "{args:?}: {patch}");
            assert_eq!(std::fs::read_to_string(dir.join("f")).expect("a file"), "x\n", "{args:?}: {patch}");
            std::fs::remove_file(dir.join("f")).expect("remove");
        }
    }
}

/// A patch of git that was cut off changes nothing, wherever that was, and one that is whole without a hunk is applied.
#[test]
#[cfg(unix)]
fn vdiff_sees_that_a_patch_of_git_was_cut_off() {
    use std::os::unix::fs::PermissionsExt;
    let (top, files) = place("vdiff_cut");
    let exe = top.path("vdiff");
    build("vdiff", &exe, &[]);
    let name = "diff --git a/k b/k\n";
    let index = "index 5626abf..814f4a4";
    let whole = format!("diff --git a/e b/e\n{index} 100644\n--- a/e\n+++ b/e\n@@ -1 +1 @@\n-one\n+two\n");
    let mode = "old mode 100644\nnew mode 100755\n";
    let new = "diff --git a/n b/n\nnew file mode 100644\n";
    let gone = "diff --git a/z b/z\ndeleted file mode 100644\n";
    let cut = [
        name.into(),
        format!("{name}{index} 100644\n"),
        format!("{name}{index} 100644\n--- a/k\n"),
        format!("{name}--- a/k\n"),
        format!("{name}{index} 100644\n--- a"),
        format!("{name}{index} 100644\n--- a/k\n+++ b/k\n"),
        format!("{name}{mode}{index}\n"),
        format!("{name}{mode}index 5626"),
        format!("{name}{mode}--- a/k\n"),
        format!("{name}old mode 100644\n"),
        format!("{name}old mode 100644\nnew mode 1007"),
        format!("{name}deleted file mode 100644\nindex 5626abf..0000000\n"),
        format!("{new}index 0000000..814f4a4\n"),
        format!("{new}index 0000000..e69de28\n"),
        format!("{new}ind"),
        format!("{new}--- /dev/null\n"),
    ];
    let good = [
        format!("{name}{mode}"),
        format!("{name}{}", mode.trim_end()),
        // The mail behind it has lines like those of a patch.
        format!("{name}{mode}-- \n2.43.0\n\nFrom 1\nSubject: x\n\n--- old\nindex 1..2\nrename from x\n"),
        format!("{new}index 0000000..e69de29\n"),
        // Mercurial writes no line `index`.
        new.into(),
        format!("{gone}index e69de29..0000000\n"),
        gone.into(),
        format!("{new}index {}..473a0f4c3be8a93681a267e3b1e9a7dcda1185436fe141f7749120a303721813\n", "0".repeat(64)),
    ];
    // At the end, behind a patch that is whole, and before one. In the middle a part of a word is a line of text.
    let all = cut.iter().flat_map(|p| [p.clone(), format!("{whole}{p}"), format!("{}\n{whole}", p.trim_end())]);
    let all = all.filter(|p| !p.contains("\nind\n")).map(|p| (p, false));
    let all = all.chain(good.iter().map(|p| (p.clone(), true)));
    for (n, (patch, fits)) in all.enumerate() {
        let dir = files.join(n.to_string());
        std::fs::create_dir(&dir).expect("a directory");
        for (name, text) in [("k", "one\n"), ("e", "one\n"), ("z", "")] {
            std::fs::write(dir.join(name), text).expect("a file");
            std::fs::set_permissions(dir.join(name), PermissionsExt::from_mode(0o644)).expect("permissions");
        }
        // Not only the content: a mode that was changed is a change.
        let look = || (tree(&dir), dir.join("k").metadata().expect("metadata").permissions().mode());
        let before = look();
        let (_, err, status) = say(&mut Command::new(&exe), &["--apply"], patch.as_bytes(), &dir);
        assert_eq!((status, look() == before), (Some(i32::from(!fits)), !fits), "{patch}: {err}");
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

/// A patch that makes a file and removes it again changes nothing there, so the directory of the file need not be there.
#[test]
fn a_file_that_a_patch_makes_and_removes_needs_no_directory() {
    let (top, files) = place("vdiff_neither");
    let exe = top.path("vdiff");
    build("vdiff", &exe, &[]);
    let patch = "--- /dev/null\n+++ missing/f\n@@ -0,0 +1 @@\n+x\n--- missing/f\n+++ /dev/null\n@@ -1 +0,0 @@\n-x\n\
                 --- g\n+++ g\n@@ -1 +1 @@\n-a\n+b\n";
    std::fs::write(files.join("g"), "a\n").expect("a file");
    for args in [&["--apply", "--check"][..], &["--apply"]] {
        let (_, err, status) = super::say(&mut Command::new(&exe), args, patch.as_bytes(), &files);
        assert_eq!(status, Some(0), "{args:?}: {err}");
    }
    assert_eq!(std::fs::read_to_string(files.join("g")).expect("a file"), "b\n");
    assert!(!files.join("missing").exists());
}
