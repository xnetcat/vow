use super::*;

#[test]
fn vawk_prints_what_gawk_prints() {
    let (top, files) = place("vawk");
    let exe = top.path("vawk");
    build("vawk", &exe, &[]);
    compare("vawk", &files, false, 1, || Command::new(&exe));
    let module = top.path("vawk.wasm");
    build("vawk", &module, &["--target", "wasm"]);
    compare("vawk", &files, false, 4, || in_engine("node", &module));
}

#[test]
#[cfg(unix)]
fn vawk_holds_out() {
    let (top, files) = place("vawk_hard");
    let exe = top.path("vawk");
    build("vawk", &exe, &[]);
    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    let good = |args: &[&str]| {
        let (out, err, status) = say(args);
        assert_eq!((err.as_str(), status), ("", Some(0)), "{args:?}");
        out
    };

    // One line of 20 MB with four million fields, set one after the other.
    std::fs::write(files.join("long"), "word ".repeat(4_000_000)).expect("a file");
    assert_eq!(good(&["{ print NF, length($0), $4000000; $1 = \"x\"; print substr($0, 1, 8) }", "long"]), "4000000 20000000 word\nx word w\n");
    assert_eq!(good(&["NR == 1 { for (i = 1; i < 300000; i++) $1 = $1 + i; print $1 }", "long"]), "44999850000\n");

    // All bytes, more expressions than are kept, and calls that go deep.
    let bytes: Vec<u8> = (0..1_000_000u32).map(|i| (i.wrapping_mul(2654435761) >> 24) as u8).collect();
    std::fs::write(files.join("bytes"), &bytes).expect("a file");
    let out = Command::new(&exe).args(["{ printf \"%s%s\", s, $0; s = \"\\n\" }", "bytes"]).current_dir(&files).output().expect("start");
    assert!(out.stdout == bytes || [out.stdout, vec![b'\n']].concat() == bytes);
    assert_eq!(good(&["BEGIN { for (i = 0; i < 2000; i++) n += (\"x\" i) ~ (\"^x\" i \"$\"); print n }"]), "2000\n");
    assert_eq!(good(&["function f(n) { return n ? 1 + f(n - 1) : 0 } BEGIN { print f(1000000) }"]), "1000000\n");

    // Names with line ends, a file that is written and read again, and one that grows while it is read.
    std::fs::write(files.join("a\nb"), "1\n2\n").expect("a file");
    assert_eq!(good(&["{ n += $1 } END { print n, FILENAME }", "a\nb"]), "3 a\nb\n");
    let program = "{ print $1 * 2 > \"o\\nut\" } END { close(\"o\\nut\"); while ((getline x < \"o\\nut\") > 0) print x }";
    assert_eq!(good(&[program, "a\nb"]), "2\n4\n");
    let program = "NR < 5 { print \"3\" >> FILENAME; close(FILENAME); n += $1; next } END { print NR, n }";
    assert_eq!(good(&[program, "a\nb"]), "6 9\n");

    // A thousand files at once, and one that cannot be written.
    let program = "BEGIN { for (i = 0; i < 900; i++) print i > (\"many\" i); for (i = 0; i < 900; i++) close(\"many\" i); getline x < \"many899\"; print x }";
    assert_eq!(good(&[program]), "899\n");
    let (out, err, status) = say(&["BEGIN { print 1; print 2 > \"none/x\"; print 3 }"]);
    assert_eq!((out.as_str(), status), ("1\n", Some(2)));
    assert_eq!(err, "vawk: cannot redirect to `none/x': No such file or directory\n");

    // Nobody reads what it prints, and the disk is full.
    let mut child = Command::new(&exe)
        .args(["BEGIN { while (1) print \"y\" }"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start");
    let mut first = [0; 10];
    child.stdout.take().expect("an output").read_exact(&mut first).expect("ten bytes");
    let out = child.wait_with_output().expect("the end");
    assert_eq!((String::from_utf8_lossy(&out.stderr).as_ref(), out.status.success()), ("", false));
    if cfg!(target_os = "linux") {
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a device");
        let out = Command::new(&exe).args(["BEGIN { print 1 }"]).stdout(full).stderr(Stdio::piped()).output().expect("start");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "vawk: cannot write to the standard output: No space left on device\n");
        assert_eq!(out.status.code(), Some(2));
    }
}
