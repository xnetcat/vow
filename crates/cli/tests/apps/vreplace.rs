use super::*;

#[test]
fn vreplace_prints_what_is_expected() {
    let (top, files) = place("vreplace");
    let exe = top.path("vreplace");
    build("vreplace", &exe, &[]);
    compare("vreplace", &files, false, 1, || Command::new(&exe));
    let module = top.path("vreplace.wasm");
    build("vreplace", &module, &["--target", "wasm"]);
    compare("vreplace", &files, false, 6, || in_engine("node", &module));
}

/// The names of what vreplace left beside the files.
#[cfg(unix)]
fn left_over(dir: &Path) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(dir).expect("a directory").map(|e| e.expect("an entry").path());
    entries.filter(|p| p.file_name().is_some_and(|n| n.to_string_lossy().starts_with(".vreplace"))).collect()
}

#[test]
#[cfg(unix)]
fn vreplace_changes_files() {
    use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};
    let (top, files) = place("vreplace_files");
    let exe = top.path("vreplace");
    build("vreplace", &exe, &[]);
    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    let read = |name: &str| std::fs::read_to_string(files.join(name)).expect("a file");
    let write = |name: &str, s: &str| {
        let path = files.join(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(path, s).expect("a file");
    };
    write("d/a", "one two\n");
    write("d/sub/b", "two\0");
    write("d/sub/n\nl", "two two");
    write("d/run", "two");
    write("d/other", "three");
    std::fs::set_permissions(files.join("d/run"), PermissionsExt::from_mode(0o750)).expect("rights");
    std::fs::hard_link(files.join("d/a"), files.join("second")).expect("a second name");
    symlink("d/a", files.join("link")).expect("a link");
    symlink("..", files.join("d/up")).expect("a link");
    let before = std::fs::metadata(files.join("d/other")).expect("a file").ino();
    assert_eq!(say(&["-c", "two", "2", "d"]), ("d/a:1\nd/run:1\nd/sub/n\nl:2\n".into(), String::new(), Some(0)));
    assert_eq!((read("d/a").as_str(), read("d/sub/n\nl").as_str(), read("d/sub/b").as_str()), ("one 2\n", "2 2", "two\0"));
    // Rights stay, another name of a file keeps the old text, and a file without a match is not touched.
    assert_eq!(std::fs::metadata(files.join("d/run")).expect("a file").mode() & 0o777, 0o750);
    assert_eq!(read("second"), "one two\n");
    assert_eq!(std::fs::metadata(files.join("d/other")).expect("a file").ino(), before);
    // What a link leads to is changed, and the link stays one. The same file by several names is changed once.
    assert_eq!(say(&["2", "22", "link", "./d/a", "d/a"]), (String::new(), String::new(), Some(0)));
    assert_eq!(read("d/a"), "one 22\n");
    assert!(files.join("link").symlink_metadata().expect("a link").is_symlink());
    assert_eq!(say(&["--sync", "-c", "22", "23", "d/a"]), ("d/a:1\n".into(), String::new(), Some(0)));
    assert_eq!(say(&["23", "22", "d/a"]), (String::new(), String::new(), Some(0)));
    // One that cannot be read does not keep the others from it.
    let (out, err, status) = say(&["-l", "22", "3", "gone", "d/a"]);
    assert_eq!((out.as_str(), err.as_str(), status), ("d/a\n", "vreplace: gone: No such file or directory\n", Some(1)));
    // Nothing is written with --preview, and nothing by a wrong command.
    say(&["-p", "3", "4", "d"]);
    say(&["3", "$4", "d"]);
    assert_eq!(read("d/a"), "one 3\n");
    // In a directory where nothing can be made, a file stays as it is.
    std::fs::set_permissions(files.join("d/sub"), PermissionsExt::from_mode(0o555)).expect("rights");
    if std::fs::write(files.join("d/sub/new"), "").is_err() {
        let (_, err, status) = say(&["-I", "2 2", "x", "d"]);
        assert_eq!((err.as_str(), status), ("vreplace: d/sub/n?l: Permission denied\n", Some(1)));
        assert_eq!(read("d/sub/n\nl"), "2 2");
    }
    std::fs::set_permissions(files.join("d/sub"), PermissionsExt::from_mode(0o755)).expect("rights");
    // Nobody reads what it would do.
    write("many", &"two\n".repeat(200_000));
    assert!(unread(&mut Command::new(&exe), &["-p", "two", "3", "many"], &files).is_some());
    std::fs::remove_file(files.join("many")).expect("to remove it");
    // The disk takes no more in the middle of a file: that one stays, and the others are changed.
    write("e/a", "two\n");
    write("e/b", &"two\n".repeat(200_000));
    write("e/c", "two\n");
    let mut short = Command::new("sh");
    short.args(["-c", "trap '' XFSZ; ulimit -f 200; exec \"$0\" \"$@\""]).arg(&exe);
    let (_, err, status) = super::say(&mut short, &["two", "three", "e/a", "e/b", "e/c"], b"", &files);
    assert_eq!((err.as_str(), status), ("vreplace: e/b: File too large\n", Some(1)));
    assert_eq!((read("e/a").as_str(), read("e/c").as_str()), ("three\n", "three\n"));
    assert!(read("e/b") == "two\n".repeat(200_000));
    assert_eq!([left_over(&files.join("d")), left_over(&files.join("e"))], [Vec::<PathBuf>::new(), Vec::new()]);
}

/// A pipe in the list holds vreplace between reading the files and putting them in place.
#[test]
#[cfg(unix)]
fn vreplace_loses_nothing() {
    let (top, files) = place("vreplace_loses");
    let exe = top.path("vreplace");
    build("vreplace", &exe, &[]);
    let made = Command::new("mkfifo").arg(files.join("pipe")).status().expect("mkfifo");
    assert!(made.success());
    let start = |names: &[&str]| {
        let mut command = Command::new(&exe);
        command.args(["old", "new"]).args(names).arg("pipe").current_dir(&files);
        command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("start")
    };
    let wait_for = |count: usize| {
        for _ in 0..600 {
            if left_over(&files).len() == count {
                return;
            }
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        panic!("{} files beside the others", left_over(&files).len());
    };
    let write = |name: &str, s: &str| std::fs::write(files.join(name), s).expect("a file");
    let read = |name: &str| std::fs::read_to_string(files.join(name)).expect("a file");

    // Somebody writes to a file in the meantime: that stays, and the other file is changed.
    write("a", "old a");
    write("b", "old b");
    let child = start(&["a", "b"]);
    wait_for(2);
    assert_eq!((read("a").as_str(), read("b").as_str()), ("old a", "old b"));
    write("a", "old a, and more");
    write("pipe", "nothing");
    let out = child.wait_with_output().expect("the end");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "vreplace: a: changed since it was read; it stays as it is\n");
    assert_eq!(out.status.code(), Some(1));
    assert_eq!((read("a").as_str(), read("b").as_str()), ("old a, and more", "new b"));
    assert_eq!(left_over(&files), Vec::<PathBuf>::new());

    // Killed before the first is in place: all are as they were.
    let mut child = start(&["a"]);
    wait_for(1);
    // The new file is there before its text is.
    let whole = || left_over(&files).iter().all(|p| std::fs::read(p).is_ok_and(|t| t == b"new a, and more"));
    for _ in 0..600 {
        if whole() {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    child.kill().expect("the end");
    child.wait().expect("the end");
    assert_eq!(read("a"), "old a, and more");
    for path in left_over(&files) {
        assert_eq!(std::fs::read_to_string(&path).expect("a file"), "new a, and more");
        std::fs::remove_file(path).expect("to remove it");
    }

    // Killed at any time, each file has all of its old content or all of its new one.
    let old = "old text\n".repeat(20_000);
    let new = old.replace("old", "new");
    let names: Vec<String> = (0..40).map(|i| format!("big{i}")).collect();
    for wait in [5, 20, 40, 60, 80, 120, 200, 400] {
        for name in &names {
            write(name, &old);
        }
        let mut command = Command::new(&exe);
        let mut child = command.args(["old", "new"]).args(&names).current_dir(&files).spawn().expect("start");
        std::thread::sleep(std::time::Duration::from_millis(wait));
        let _ = child.kill();
        child.wait().expect("the end");
        for name in &names {
            let s = read(name);
            assert!(s == old || s == new, "{name}: {} bytes after {wait} ms", s.len());
        }
        for path in left_over(&files) {
            std::fs::remove_file(path).expect("to remove it");
        }
    }
}

/// Which directories are around a file is what the system says. `PWD` can lead elsewhere, or be missing.
#[test]
#[cfg(unix)]
fn vreplace_does_not_believe_pwd() {
    let (top, files) = place("vreplace_pwd");
    let exe = top.path("vreplace");
    build("vreplace", &exe, &[]);
    for dir in ["repo/.git", "repo/sub", "else/sub"] {
        std::fs::create_dir_all(files.join(dir)).expect("a directory");
    }
    std::fs::write(files.join("repo/.gitignore"), "/sub/secret\n").expect("a file");
    std::fs::write(files.join("else/.ignore"), "taken\n").expect("a file");
    let (secret, taken) = (files.join("repo/sub/secret"), files.join("repo/sub/taken"));
    std::os::unix::fs::symlink(files.join("repo/sub"), files.join("link")).expect("a link");
    let other = files.join("else/sub");
    for dir in [files.join("repo/sub"), files.join("link")] {
        for pwd in [Some(other.as_path()), Some(Path::new("/")), Some(Path::new("")), Some(Path::new("sub")), Some(&dir), None] {
            for args in [&["old", "new", "."][..], &["old", "new", "../sub"], &["old", "new", files.to_str().expect("a path")]] {
                std::fs::write(&secret, "old\n").expect("a file");
                std::fs::write(&taken, "old\n").expect("a file");
                let mut command = Command::new(&exe);
                match pwd {
                    Some(pwd) => command.env("PWD", pwd),
                    None => command.env_remove("PWD"),
                };
                let (_, err, status) = super::say(&mut command, args, b"", &dir);
                assert_eq!((err.as_str(), status), ("", Some(0)), "{pwd:?} {args:?}");
                let read = |path: &Path| std::fs::read_to_string(path).expect("a file");
                assert_eq!((read(&secret).as_str(), read(&taken).as_str()), ("old\n", "new\n"), "{pwd:?} {args:?}");
            }
        }
    }
}

/// A file with rules that is a link is read, where the walk begins and below it, so that `vreplace` leaves out what `vgrep` leaves out.
#[test]
#[cfg(unix)]
fn linked_rules_count_for_vreplace_as_for_vgrep() {
    let (top, files) = place("vreplace_linked_rules");
    for tool in ["vreplace", "vgrep"] {
        build(tool, &top.path(tool), &[]);
    }
    let (tree, rules) = (files.join("tree"), files.join("rules"));
    for dir in [&tree.join(".git"), &tree.join("sub"), &rules.join("info")] {
        std::fs::create_dir_all(dir).expect("a directory");
    }
    let link = |to: &Path, at: PathBuf| std::os::unix::fs::symlink(to, at).expect("a link");
    std::fs::write(rules.join("top"), "one\n").expect("a file");
    std::fs::write(rules.join("below"), "two\n").expect("a file");
    std::fs::write(rules.join("info/exclude"), "three\n").expect("a file");
    link(Path::new("../rules/top"), tree.join(".gitignore"));
    link(&rules.join("below"), tree.join("sub/.gitignore"));
    link(&rules.join("info"), tree.join(".git/info"));
    let names = ["kept", "one", "three", "sub/kept", "sub/two", "sub/three"];
    for name in names {
        std::fs::write(tree.join(name), "old\n").expect("a file");
    }
    let lines = |tool: &str, args: &[&str]| {
        let (out, err, status) = super::say(&mut Command::new(top.path(tool)), args, b"", &tree);
        assert_eq!((err.as_str(), status), ("", Some(0)), "{tool} {args:?}");
        let mut lines: Vec<String> = out.lines().map(|l| l.trim_start_matches("./").to_string()).collect();
        lines.sort();
        lines
    };
    let found = lines("vgrep", &["--files", "."]);
    assert_eq!(found, ["kept", "sub/kept"]);
    assert_eq!(lines("vreplace", &["-l", "old", "new", "."]), found);
    for name in names {
        let now = if found.iter().any(|f| f == name) { "new\n" } else { "old\n" };
        assert_eq!(std::fs::read_to_string(tree.join(name)).expect("a file"), now, "{name}");
    }
}
