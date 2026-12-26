use super::*;

#[test]
fn vmd_writes_the_html_of_markdown_it() {
    let (top, files) = place("vmd");
    let exe = top.path("vmd");
    build("vmd", &exe, &[]);
    compare("vmd", &files, false, 1, || Command::new(&exe));
    let module = top.path("vmd.wasm");
    build("vmd", &module, &["--target", "wasm"]);
    compare("vmd", &files, false, 3, || in_engine("node", &module));
}

#[test]
fn vmd_holds_out() {
    let (top, files) = place("vmd_hard");
    let exe = top.path("vmd");
    build("vmd", &exe, &[]);
    let say = |args: &[&str], input: &str| say(&mut Command::new(&exe), args, input.as_bytes(), &files);
    // Nothing in a document reaches the terminal as an order, in whatever part of it it stands.
    let bad = "\u{1b}]0;x\u{7}\u{9b}31m\u{8}";
    let all = format!(
        "# {bad}\n\n{bad} `{bad}` [{bad}](<{bad}>) ![{bad}](<{bad}>) <i {bad}>\n\n    {bad}\n\n<div>{bad}</div>\n\n| {bad} |\n|--|\n| {bad} |\n\n- {bad}\n\n> {bad}\n"
    );
    for args in [&["-w", "40"][..], &["--headings"]] {
        let (out, _, status) = say(args, &all);
        assert_eq!(status, Some(0));
        assert!(!out.is_empty() && out.chars().all(|c| c == '\n' || !c.is_control()), "{out:?}");
    }
    // Colours end with each line, so that a pager can begin anywhere.
    let (out, _, _) = say(&["--color=always", "-w", "9"], "**aaa bbb *ccc ddd* eee `fff ggg hhh`**\n");
    for line in out.lines() {
        assert!(line.starts_with("\x1b[0;1") && line.ends_with("\x1b[0m"), "{line:?}");
    }
    // No line is wider than was asked for, whatever stands inside of what.
    let words = "lorem ipsum dolor sit amet ".repeat(20);
    let deep = format!("> - 1. > {words}\n\n{words}\n\n- {words}\n  - {words}\n\n# {words}\n\n| a | b |\n|--|--|\n| {words} | {words} |\n");
    let (out, _, _) = say(&["-w", "33"], &deep);
    let widest = out.lines().map(|l| l.chars().count()).max();
    assert!(widest.is_some_and(|n| 28 < n && n <= 33), "{widest:?}");
    // Much of it, and much inside of each other.
    let (out, _, status) = say(&["-w", "20"], &format!("{}x\n", "> ".repeat(20_000)));
    assert_eq!((out.contains('x'), status), (true, Some(0)));
    let (out, _, status) = say(&[], &format!("{}\n", "a".repeat(2_000_000)));
    assert_eq!((out.len(), status), (2_000_000 + 25_000, Some(0)));
    std::fs::write(files.join("many.md"), "# head\n\ntext\n\n".repeat(50_000)).expect("a file");
    for args in [&["many.md"][..], &["--html", "many.md"]] {
        assert_eq!(unread(&mut Command::new(&exe), args, &files), Some(1));
    }
    if cfg!(target_os = "linux") {
        std::fs::write(files.join("a.md"), "a\n").expect("a file");
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a device");
        let out = Command::new(&exe).arg("a.md").current_dir(&files).stdout(full).stderr(Stdio::piped()).output().expect("start");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "vmd: standard output: No space left on device\n");
        assert_eq!(out.status.code(), Some(1));
    }
}
