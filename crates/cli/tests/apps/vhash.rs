use super::*;

#[test]
fn vhash_prints_what_cksum_prints() {
    let (top, files) = place("vhash");
    let exe = top.path("vhash");
    build("vhash", &exe, &[]);
    compare("vhash", &files, false, 1, || Command::new(&exe));
    let module = top.path("vhash.wasm");
    build("vhash", &module, &["--target", "wasm"]);
    compare("vhash", &files, false, 4, || in_engine("node", &module));
}

#[test]
#[cfg(unix)]
fn vhash_holds_out() {
    let (top, files) = place("vhash_hard");
    let exe = top.path("vhash");
    build("vhash", &exe, &[]);
    // More files than are read at once, in their order; then one of them is another.
    let names: Vec<String> = (0..500).map(|i| format!("f{i}")).collect();
    for (i, name) in names.iter().enumerate() {
        std::fs::write(files.join(name), vec![i as u8; i * 100]).expect("a file");
    }
    let args: Vec<&str> = names.iter().map(String::as_str).collect();
    let (list, err, status) = say(&mut Command::new(&exe), &args, b"", &files);
    assert_eq!((err.as_str(), status), ("", Some(0)));
    assert!(list.lines().zip(&names).all(|(line, name)| line.len() == 66 + name.len() && line.ends_with(&format!("  {name}"))));
    std::fs::write(files.join("f250"), "other").expect("a file");
    let (out, err, status) = say(&mut Command::new(&exe), &["-c", "--quiet"], list.as_bytes(), &files);
    assert_eq!((out.as_str(), status), ("f250: FAILED\n", Some(1)));
    assert_eq!(err, "vhash: WARNING: 1 computed checksum did NOT match\n");
    // A name of a file is not followed by anything that somebody could put there: the last `) = ` counts, and escapes are read.
    let tricky = "a) = 00\nBLAKE3 (f1";
    std::fs::write(files.join(tricky), "x").expect("a file");
    let (line, _, _) = say(&mut Command::new(&exe), &["--tag", tricky], b"", &files);
    assert_eq!(line.lines().count(), 1);
    let (out, _, status) = say(&mut Command::new(&exe), &["-c"], line.as_bytes(), &files);
    assert_eq!((out.as_str(), status), ("\\a) = 00\\nBLAKE3 (f1: OK\n", Some(0)));
    // When nobody reads what it prints, it does not go on with the other files: the last is a pipe, which would wait for ever.
    assert!(Command::new("mkfifo").arg(files.join("pipe")).status().expect("mkfifo").success());
    let more: Vec<&str> = std::iter::repeat_n("f1", 5000).chain(["pipe"]).collect();
    assert_eq!(unread(&mut Command::new(&exe), &more, &files), Some(1));
    let sums = format!("{}{}", format!("{}\n", list.lines().nth(1).expect("a line")).repeat(20_000), list.lines().next().expect("a line"));
    std::fs::write(files.join("sums"), sums.replace(&names[0], "pipe")).expect("a list");
    assert_eq!(unread(&mut Command::new(&exe), &["-c", "sums"], &files), Some(1));
    if cfg!(target_os = "linux") {
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a device");
        let out = Command::new(&exe).arg("f1").current_dir(&files).stdout(full).stderr(Stdio::piped()).output().expect("start");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "vhash: 'standard output': No space left on device\n");
        assert_eq!(out.status.code(), Some(1));
    }
}
