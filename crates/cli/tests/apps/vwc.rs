use super::*;

#[test]
fn vwc_prints_what_wc_prints() {
    let (top, files) = place("vwc");
    let exe = top.path("vwc");
    build("vwc", &exe, &[]);
    compare("vwc", &files, false, 1, || Command::new(&exe));
    let module = top.path("vwc.wasm");
    build("vwc", &module, &["--target", "wasm"]);
    compare("vwc", &files, false, 4, || in_engine("node", &module));

    // A large file is counted in pieces, which begin inside of characters and words, or in bytes that are no text.
    let part = "ab \u{e9}\u{4e2d}\u{3000}\u{1f600}x\tlong_word\n\u{a0}y".as_bytes();
    let (times, mut long) = (500_000, part.repeat(500_000));
    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    std::fs::write(files.join("long"), &long).expect("a file");
    let (lines, words, chars) = (times, 4 * times + 1, 21 * times);
    let expected = format!("{lines:>8} {words:>8} {chars:>8} {:>8} long\n", long.len());
    assert_eq!(say(&["-lwmc", "long"]).0, expected);
    long.fill(0x80);
    std::fs::write(files.join("long"), &long).expect("a file");
    assert_eq!(say(&["-lwmc", "long"]).0, format!("{:>8} {:>8} {:>8} {:>8} long\n", 0, 0, 0, long.len()));
    // One word.
    long.fill(b'w');
    std::fs::write(files.join("long"), &long).expect("a file");
    assert_eq!(say(&["-lwmcL", "long"]).0, format!("{:>8} {:>8} {:>8} {:>8} {:>8} long\n", 0, 1, long.len(), long.len(), long.len()));

    // What the system makes when it is read says that it has no bytes.
    if cfg!(target_os = "linux") {
        let there = std::fs::read("/proc/version").expect("a file").len();
        assert_eq!(say(&["-c", "/proc/version"]).0, format!("{there} /proc/version\n"));
    }
    let (_, err, status) = say(&["--total=x", "a"]);
    assert_eq!((err.as_str(), status), ("vwc: --total is auto, always, only or never, not x\n", Some(1)));
}
