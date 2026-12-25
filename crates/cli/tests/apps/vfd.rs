use super::*;

#[test]
fn vfd_prints_what_fd_prints() {
    let (top, files) = place("vfd");
    let exe = top.path("vfd");
    build("vfd", &exe, &[]);
    compare("vfd", &files, false, 1, || Command::new(&exe));

    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    // What fd says depends on which processor was faster; here it is the first in order.
    assert_eq!(say(&["-1", "txt"]).0, "a/b/c/Y.TXT\n");
    assert_eq!(say(&["--max-results", "3"]).0, "-dash\nUPPER/\nUPPER/Lower.Rs\n");
    assert_eq!(say(&["--max-results=2", ".", "src", "a"]).0, "src/[x].c\nsrc/main.c\n");
    // Directories come in the order of the command line.
    assert_eq!(say(&["-d1", ".", "src", "a/b"]).0, "src/[x].c\nsrc/main.c\nsrc/main.h\na/b/c/\n");
    let (_, err, status) = say(&["(", "a"]);
    assert_eq!((err.contains("the pattern (, at byte"), status), (true, Some(1)), "{err}");
    let (_, err, status) = say(&["-t", "q"]);
    assert_eq!((err.contains("there is no type q"), status), (true, Some(1)), "{err}");
    let (_, err, status) = say(&["-S", "+1x"]);
    assert_eq!((err.contains("+1x is no size"), status), (true, Some(1)), "{err}");
    let (_, err, status) = say(&["a/b"]);
    assert_eq!((err.as_str(), status), ("vfd: no name has a / in it; to see what is in a/b: vfd . a/b\n", Some(1)));

    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::PermissionsExt;
        let run = |args: &[&str]| Command::new(&exe).args(args).current_dir(&files).output().expect("it runs").stdout;
        // A name that is no text stays as it is.
        std::fs::write(files.join(std::ffi::OsStr::from_bytes(b"b\xffd.txt")), "").expect("a file");
        assert_eq!(run(&["d\\.txt"]), b"b\xffd.txt\n");
        // Programs.
        std::fs::write(files.join("src/run"), "").expect("a file");
        std::fs::set_permissions(files.join("src/run"), PermissionsExt::from_mode(0o755)).expect("its mode");
        assert_eq!(run(&["-tx"]), b"src/run\n");
        assert_eq!(run(&["-tx", "-te", "."]), b"src/run\n");
        // Links in a circle end, and a directory that nobody may read is left out.
        std::os::unix::fs::symlink("..", files.join("src/round")).expect("a link");
        assert_eq!(run(&["-L", "main", "src"]), b"src/main.c\nsrc/main.h\n");
    }
}
