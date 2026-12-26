use super::*;

#[test]
fn vloc_counts_what_cloc_counts() {
    let (top, files) = place("vloc");
    let exe = top.path("vloc");
    build("vloc", &exe, &[]);
    compare("vloc", &files, false, 1, || Command::new(&exe));
    let module = top.path("vloc.wasm");
    build("vloc", &module, &["--target", "wasm"]);
    compare("vloc", &files, false, 5, || in_engine("node", &module));
}

#[test]
#[cfg(unix)]
fn vloc_holds_out() {
    let (top, files) = place("vloc_hard");
    let exe = top.path("vloc");
    build("vloc", &exe, &[]);
    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    let write = |name: &str, s: &[u8]| {
        let path = files.join(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(path, s).expect("a file");
    };
    // A comment and quotes that nobody closes, a line of 3 MB, and every byte.
    write("a.c", format!("/*{}\n\nx", " y".repeat(1_500_000)).as_bytes());
    write("b.py", b"\"\"\"\nx\n\n");
    write("c.rs", &(1..=255).collect::<Vec<u8>>());
    write("d.rs", format!("{}\n{}\nx\n", "/*".repeat(200_000), "*/".repeat(200_000)).as_bytes());
    let expected = "language,filename,blank,comment,code\nRust,c.rs,0,0,2\nRust,d.rs,0,2,1\nC,a.c,1,2,0\nPython,b.py,1,2,0\nSUM,,2,6,3\n";
    assert_eq!(say(&["--by-file", "--csv"]), (expected.into(), String::new(), Some(0)));
    // A comment of C goes on behind a `\`, whatever ends the line; one of JavaScript does not.
    write("on/a.c", b"// a \\\nb \\\n\nint c; // d \\\r\n e\nx\n// f \\");
    write("on/a.js", b"// a \\\nb();\n");
    let expected = "language,filename,blank,comment,code\nC,on/a.c,1,4,2\nJavaScript,on/a.js,0,1,1\nSUM,,1,5,3\n";
    assert_eq!(say(&["--by-file", "--csv", "on"]).0, expected);
    // Many files on all processors: the sums are those of one after the other.
    for i in 0..3000 {
        write(&format!("many/{}/{i}.go", i % 37), format!("// {i}\n\nx\n{}", "y\n".repeat(i % 5)).as_bytes());
    }
    assert_eq!(say(&["--csv", "many"]).0, "files,language,blank,comment,code\n3000,Go,3000,3000,9000\n3000,SUM,3000,3000,9000\n");
    // Links in a circle end, and are said.
    std::os::unix::fs::symlink("..", files.join("many/up")).expect("a link");
    assert_eq!(say(&["--csv", "many"]).1, "");
    let (out, err, status) = say(&["-L", "--csv", "many"]);
    assert!(out.contains(",Go,") && err.contains("a link in a circle") && status == Some(1), "{out}{err}");
    assert_eq!(unread(&mut Command::new(&exe), &["--by-file", "--csv", "many"], &files), Some(1));
    if cfg!(target_os = "linux") {
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a device");
        let out = Command::new(&exe).current_dir(&files).stdout(full).stderr(Stdio::piped()).output().expect("start");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "vloc: standard output: No space left on device\n");
        assert_eq!(out.status.code(), Some(1));
    }
}
