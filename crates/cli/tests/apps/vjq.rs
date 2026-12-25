use super::*;

/// What vjq says to a program that it does not run: the byte, and what is wrong there.
const REFUSED: [(&str, u32, &str); 47] = [
    ("1 as", 2, "`as` is not in vjq"),
    (". as $x|$x", 2, "`as` is not in vjq"),
    ("$x", 0, "`$x` is not in vjq"),
    ("$__loc__", 0, "`$__loc__` is not in vjq"),
    ("@base64", 0, "`@base64` is not in vjq"),
    ("..", 0, "`..` is not in vjq"),
    ("if . then 1 else 2 end", 0, "`if` is not in vjq"),
    ("def f: 1; f", 0, "`def` is not in vjq"),
    ("try 1", 0, "`try` is not in vjq"),
    ("reduce .[] as $x (0;.)", 0, "`reduce` is not in vjq"),
    ("foreach .[] as $x (0;.)", 0, "`foreach` is not in vjq"),
    ("label $x|1", 0, "`label` is not in vjq"),
    ("import \"a\" as a;1", 0, "`import` is not in vjq"),
    ("1?//2", 1, "`?//` is not in vjq"),
    (".a=1", 2, "`=` is not in vjq"),
    (".a|=1", 2, "`|=` is not in vjq"),
    (".a+=1", 2, "`+=` is not in vjq"),
    (".a//=1", 2, "`//=` is not in vjq"),
    ("[.[]|input]", 5, "`input` is not in vjq"),
    ("foo", 0, "`foo` is not in vjq"),
    ("floor", 0, "`floor` is not in vjq"),
    ("error(\"a\")", 0, "`error` with an argument is not in vjq"),
    ("limit(1;1)", 0, "`limit` with more than one argument is not in vjq"),
    ("length(1)", 0, "`length` with an argument is not in vjq"),
    ("map", 0, "`map` needs an argument"),
    ("select()", 7, "`)` is not expected here"),
    ("(1", 2, "the program ends too early"),
    ("[1", 2, "the program ends too early"),
    ("{a", 2, "the program ends too early"),
    ("{a:1", 4, "the program ends too early"),
    ("\"a", 2, "a string does not end"),
    ("\"\\x\"", 1, "no such escape in a string"),
    ("\"\\u12\"", 1, "no such escape in a string"),
    ("\"\\(1\"", 4, "`\"` is not expected here"),
    ("1)", 1, "`)` is not expected here"),
    ("1 == 1 == 1", 6, "`==` is not expected here"),
    ("1,2;3", 3, "`;` is not expected here"),
    (".a.", 2, "`.` is not expected here"),
    (".a . b", 3, "`.` is not expected here"),
    (". a", 2, "`a` is not expected here"),
    (".[", 2, "the program ends too early"),
    ("1|", 2, "the program ends too early"),
    ("|1", 0, "`|` is not expected here"),
    ("&", 0, "`&` is not expected here"),
    ("1 é", 2, "`é` is not expected here"),
    ("'a'", 0, "`'` is not expected here"),
    (".5", 0, "not a number"),
];

/// What vjq says about a text that is not JSON.
const NOT_JSON: [(&[u8], &str, &str); 14] = [
    (b"nan", "a value is expected", "line 1, column 1"),
    (b"[1,]", "a value is expected", "line 1, column 4"),
    (b"[01]", "not a number", "line 1, column 2"),
    (b"[1.]", "not a number", "line 1, column 4"),
    (b"[1\n,2\n 3]", "`,` or `]` is expected", "line 3, column 2"),
    (b"{\"a\" 1}", "`:` is expected", "line 1, column 6"),
    (b"{a:1}", "a name in quotes is expected", "line 1, column 2"),
    (b"[1", "the text ends in a value", "line 1, column 3"),
    (b"\"a", "the text ends in a value", "line 1, column 3"),
    (b"\"a\tb\"", "a control character in a string has to be escaped", "line 1, column 3"),
    (b"\"\\x\"", "no such escape in a string", "line 1, column 2"),
    (b"\"\\ud800\"", "one half of a surrogate pair", "line 1, column 2"),
    (b"\xff\xfe1\0", "a value is expected", "line 1, column 1"),
    (b"1e1234567890", "this number is too large", "line 1, column 1"),
];

/// What the native program and the module both have to do, besides the cases.
fn vjq_does_more(command: &(impl Fn() -> Command + Sync), files: &Path, step: usize) {
    let say = |args: &[&str], input: &[u8]| say(&mut command(), args, input, files);
    for (filter, at, why) in REFUSED.into_iter().step_by(step) {
        let expected = format!("vjq: error in the filter at byte {at}: {why}\n");
        assert_eq!(say(&[filter], b"[1]"), (String::new(), expected, Some(3)), "{filter}");
    }
    for (text, why, place) in NOT_JSON.into_iter().step_by(step) {
        // What comes before is printed.
        let (out, err, status) = say(&["-c", "."], &[b"[0]\n", text].concat());
        let shown = String::from_utf8_lossy(text);
        assert_eq!((out.as_str(), status), ("[0]\n", Some(5)), "{shown}: {err}");
        let place = place.replacen("line 3", "line 4", 1).replacen("line 1", "line 2", 1);
        assert!(err.ends_with(&format!("this is not JSON: {why}, at {place}\n")) && err.lines().count() == 1, "{shown}: {err}");
    }

    // Values in each other, up to a limit and beyond.
    let deep = |n: usize| ["[".repeat(n), "]".repeat(n)].concat();
    assert_eq!(say(&["-c", "."], deep(10_000).as_bytes()), (deep(10_000) + "\n", String::new(), Some(0)));
    let (out, err, status) = say(&["."], deep(200_000).as_bytes());
    assert_eq!((out.as_str(), status), ("", Some(5)));
    assert!(err.contains("more than 10000 values in each other, at line 1, column 10001"), "{err}");
    let (_, err, status) = say(&[&"(".repeat(100_000)], b"1");
    assert_eq!(status, Some(3));
    assert!(err.contains("too many filters in each other"), "{err}");

    // A file that is not there is an error, and the others are read all the same.
    let (out, err, status) = say(&["-c", ".", "missing", "two.json"], b"");
    assert_eq!((out.as_str(), status), ("1\n[2]\n{\"a\":3}\n", Some(2)));
    assert_eq!(err, "vjq: error: could not open missing: no such file or directory\n");

    // A long text of lines is read in pieces by several processors. That cannot be seen: not with an error in the middle, with a
    // value over many lines, with lines without a value, nor when the text is damaged from some place on.
    let mut text = String::new();
    let (mut out, mut err) = (String::new(), String::new());
    let mut line = 0;
    let mut damaged = None;
    for i in 0..60_000 {
        line += 1;
        if i == 31_000 {
            text.push_str("[\"no name\"]\n");
            err.push_str(&format!("vjq: error (at <stdin>:{line}): Cannot index array with string \"a\"\n"));
        } else if i == 42_000 {
            text.push_str(&format!("{{\"a\":[{}1]}}\n", "1,\n".repeat(400_000)));
            out.push_str(&format!("[{}1]\n", "1,".repeat(400_000)));
            line += 400_000;
        } else {
            if i == 50_000 {
                damaged = Some((text.len(), out.len(), line));
            }
            text.push_str(&format!("{{\"b\":\"{}\\n\",\"a\":{{\"c\":{i}}}}}\n", "é".repeat(i % 97)));
            out.push_str(&format!("{{\"c\":{i}}}\n"));
            if i % 1000 == 0 {
                text.push_str("  \r\n\n");
                line += 2;
            }
        }
    }
    let (o, e, status) = say(&["-c", ".a"], text.as_bytes());
    assert!(o == out, "the output of a long text, of {} and {} bytes", o.len(), out.len());
    assert_eq!((e.as_str(), status), (err.as_str(), Some(0)));
    let (at, printed, line) = damaged.expect("a place");
    text.replace_range(at..at + 1, "}");
    let (o, e, status) = say(&["-c", ".a"], text.as_bytes());
    assert!(o == out[..printed], "the output of a damaged text, of {} and {} bytes", o.len(), printed);
    assert_eq!(e, format!("{err}vjq: error (at <stdin>:{line}): this is not JSON: a value is expected, at line {line}, column 1\n"));
    assert_eq!(status, Some(5));
}

#[test]
fn vjq_prints_what_jq_prints() {
    let (top, files) = place("vjq");
    let exe = top.path("vjq");
    let module = top.path("vjq.wasm");
    build("vjq", &exe, &[]);
    build("vjq", &module, &["--target", "wasm"]);
    compare("vjq", &files, true, 1, || Command::new(&exe));
    vjq_does_more(&|| Command::new(&exe), &files, 1);
    // Most of the time goes into starting the engine.
    compare("vjq", &files, true, 4, || in_engine("node", &module));
    vjq_does_more(&|| in_engine("node", &module), &files, 4);

    // A disk that is full is an error; that nobody reads any more is not.
    if cfg!(target_os = "linux") {
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a full device");
        let ran = Command::new(&exe).args([".", "records.json"]).current_dir(&files).stdout(full).output().expect("start");
        assert_eq!(ran.status.code(), Some(2));
        assert_eq!(String::from_utf8_lossy(&ran.stderr), "vjq: error: writing the results failed: no space left\n");
    }
    std::fs::write(files.join("long"), "[1,2,3]\n".repeat(500_000)).expect("a file");
    let mut child =
        Command::new(&exe).args([".", "long"]).current_dir(&files).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("start");
    let mut first = [0; 4];
    child.stdout.take().expect("the output").read_exact(&mut first).expect("the first bytes");
    let ran = child.wait_with_output().expect("the end");
    assert_eq!((&first, ran.status.code(), ran.stderr.as_slice()), (b"[\n  ", Some(0), &b""[..]));
}
