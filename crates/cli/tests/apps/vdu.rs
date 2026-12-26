use super::*;

#[test]
fn vdu_prints_what_du_prints() {
    let (top, files) = place("vdu");
    let exe = top.path("vdu");
    build("vdu", &exe, &[]);
    compare("vdu", &files, false, 1, || Command::new(&exe));
    let module = top.path("vdu.wasm");
    build("vdu", &module, &["--target", "wasm"]);
    compare("vdu", &files, false, 4, || in_engine("node", &module));
}

#[test]
#[cfg(unix)]
fn vdu_holds_out() {
    let (top, files) = place("vdu_hard");
    let exe = top.path("vdu");
    build("vdu", &exe, &[]);
    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    for (name, size) in [("a/x", 10), ("b/y", 300), ("c", 7), (".d/z", 2)] {
        let path = files.join(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(path, vec![b'x'; size]).expect("a file");
    }
    // The order is that of the names, or of the sizes.
    assert_eq!(say(&["-ab"]).0, "2\t./.d/z\n2\t./.d\n10\t./a/x\n10\t./a\n300\t./b/y\n300\t./b\n7\t./c\n319\t.\n");
    assert_eq!(say(&["-abc", "--sort", "-d1"]).0, "2\t./.d\n7\t./c\n10\t./a\n300\t./b\n319\t.\n319\ttotal\n");
    // Links in a circle end, and a file with two names counts once.
    std::os::unix::fs::symlink("..", files.join("a/up")).expect("a link");
    std::fs::hard_link(files.join("b/y"), files.join("a/same")).expect("a second name");
    assert_eq!(say(&["-Lb"]), ("2\t./.d\n310\t./a\n0\t./b\n319\t.\n".into(), String::new(), Some(0)));
    assert_eq!(say(&["-lsb", "a", "b"]).0, "312\ta\n300\tb\n");
    // Without rights: said once, and the rest counts. The administrator may read everything.
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(files.join("b"), PermissionsExt::from_mode(0o0)).expect("no rights");
    if std::fs::read_dir(files.join("b")).is_err() {
        let expected = "vdu: cannot read directory 'b': Permission denied\n";
        assert_eq!(say(&["-sb", "b", "c"]), ("0\tb\n7\tc\n".into(), expected.into(), Some(1)));
    }
    std::fs::set_permissions(files.join("b"), PermissionsExt::from_mode(0o755)).expect("rights");
    // Directories inside of each other, as many as a path has room for: 4,096 bytes on Linux and 1,024 on macOS.
    let deep = files.join("deep").join("d/".repeat(if cfg!(target_os = "macos") { 400 } else { 1500 }));
    std::fs::create_dir_all(&deep).expect("directories");
    std::fs::write(deep.join("end"), "12345").expect("a file");
    assert_eq!(say(&["-sb", "deep"]), ("5\tdeep\n".into(), String::new(), Some(0)));
    assert_eq!(unread(&mut Command::new(&exe), &["-a", "deep"], &files), Some(1));
    if cfg!(target_os = "linux") {
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a device");
        let out = Command::new(&exe).current_dir(&files).stdout(full).stderr(Stdio::piped()).output().expect("start");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "vdu: write error: No space left on device\n");
        assert_eq!(out.status.code(), Some(1));
    }
}
