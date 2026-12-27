use super::*;

#[test]
fn vtoml_reads_what_tomllib_reads() {
    let (top, files) = place("vtoml");
    let exe = top.path("vtoml");
    build("vtoml", &exe, &[]);
    compare("vtoml", &files, false, 1, || Command::new(&exe));
    let module = top.path("vtoml.wasm");
    build("vtoml", &module, &["--target", "wasm"]);
    compare("vtoml", &files, false, 5, || in_engine("node", &module));
}

#[test]
#[cfg(unix)]
fn vtoml_changes_files() {
    use std::os::unix::fs::{symlink, PermissionsExt};
    let (top, files) = place("vtoml_files");
    let exe = top.path("vtoml");
    build("vtoml", &exe, &[]);
    let say = |args: &[&str], input: &str| say(&mut Command::new(&exe), args, input.as_bytes(), &files);
    let read = |name: &str| std::fs::read_to_string(files.join(name)).expect("a file");
    let write = |name: &str, s: &str| std::fs::write(files.join(name), s).expect("a file");
    let fine = (String::new(), String::new(), Some(0));
    write("a.toml", "# one\na = 1 # two\n");
    std::fs::set_permissions(files.join("a.toml"), PermissionsExt::from_mode(0o640)).expect("rights");
    symlink("a.toml", files.join("link")).expect("a link");
    assert_eq!(say(&["set", "a.toml", "a", "-2.5"], ""), fine);
    assert_eq!(say(&["set", "link", "b.c", "[1]"], ""), fine);
    assert_eq!(read("a.toml"), "# one\na = -2.5 # two\n\n[b]\nc = [1]\n");
    assert_eq!(say(&["del", "a.toml", "b"], ""), fine);
    assert_eq!(read("a.toml").trim_end(), "# one\na = -2.5 # two");
    assert_eq!(std::fs::metadata(files.join("a.toml")).expect("a file").permissions().mode() & 0o777, 0o640);
    assert!(files.join("link").symlink_metadata().expect("a link").is_symlink());
    // What is wrong stays as it is, and nothing is left beside it.
    write("bad.toml", "a = 1\na = 2\n");
    for args in [&["fmt", "bad.toml"][..], &["set", "bad.toml", "b", "1"], &["set", "a.toml", "a.b", "1"], &["set", "a.toml", "b", "x"]] {
        assert_ne!(say(args, "").2, Some(0), "{args:?}");
    }
    assert_eq!((read("bad.toml").as_str(), read("a.toml").trim_end()), ("a = 1\na = 2\n", "# one\na = -2.5 # two"));
    std::fs::write(files.join("n\nl"), "a=1").expect("a file");
    assert_eq!(say(&["fmt", "n\nl"], ""), fine);
    assert_eq!(read("n\nl"), "a = 1\n");
    let left = std::fs::read_dir(&files)
        .expect("a directory")
        .filter(|e| e.as_ref().expect("an entry").file_name().to_string_lossy().starts_with(".vtoml"))
        .count();
    assert_eq!(left, 0);
    // Much, and much inside of each other.
    let many: String = (0..20_000).map(|i| format!("[t{i}]\nx={i} # {i}\n")).collect();
    write("many.toml", &many);
    assert_eq!(say(&["fmt", "many.toml"], ""), fine);
    assert_eq!(say(&["set", "many.toml", "t19999.x", "7"], ""), fine);
    assert!(read("many.toml").ends_with("\n[t19999]\nx = 7 # 19999\n"));
    assert!(unread(&mut Command::new(&exe), &["get", "many.toml"], &files).is_some());
    // A remark behind the last item of a list stays with it when another comes.
    for (old, new) in [
        ("a = [\n  1, # one\n  2 # two\n]\n", "a = [\n  1, # one\n  2, # two\n  3\n]\n"),
        ("a = [\r\n  1,\r\n  2, # two\r\n  # end\r\n]\r\n", "a = [\r\n  1,\r\n  2, # two\r\n  3,\r\n  # end\r\n]\r\n"),
        ("a = [\n  1,\n  2]\n", "a = [\n  1,\n  2,\n  3]\n"),
    ] {
        assert_eq!(say(&["set", "-", "a.2", "3"], old), (new.into(), String::new(), Some(0)));
    }
    let deep = format!("a = {}{}\n", "[".repeat(200), "]".repeat(200));
    assert_eq!(say(&["fmt", "-"], &deep), (deep.clone(), String::new(), Some(0)));
    assert_eq!(say(&["fmt", "-"], &format!("a = {}", "[".repeat(100_000))).2, Some(2));
    let path = format!("a{}", ".0".repeat(150));
    let (out, _, status) = say(&["set", "-", &path, "[1]"], &deep);
    assert_eq!((out.contains("[1]"), status), (true, Some(0)));
    // What is no regular file has no text to change, and nobody waits for one that writes into a pipe.
    assert!(Command::new("mkfifo").arg(files.join("pipe")).status().expect("mkfifo").success());
    for args in [&["set", "pipe", "a", "2"][..], &["del", "pipe", "a"], &["fmt", "pipe"]] {
        let out = run_cmd(Command::new(&exe).args(args).current_dir(&files), Duration::from_secs(60));
        assert_eq!((out.stdout.as_str(), out.stderr.as_str()), ("", "vtoml: pipe: not a regular file\n"), "{args:?}");
        assert_ne!(out.status, Some(0), "{args:?}");
    }
    if cfg!(target_os = "linux") {
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a device");
        let out =
            Command::new(&exe).args(["get", "a.toml"]).current_dir(&files).stdout(full).stderr(Stdio::piped()).output().expect("start");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "vtoml: standard output: No space left on device\n");
        assert_eq!(out.status.code(), Some(1));
    }
}
