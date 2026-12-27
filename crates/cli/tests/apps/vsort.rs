use super::*;

#[test]
fn vsort_prints_what_sort_prints() {
    let (top, files) = place("vsort");
    let exe = top.path("vsort");
    build("vsort", &exe, &[]);
    compare("vsort", &files, false, 1, || Command::new(&exe));
    // Everything in parts that wait in files.
    let parts = |args: &[&str], text: &[u8]| {
        let mut all = vec!["-S", "1b"];
        all.extend(args);
        say(&mut Command::new(&exe), &all, text, &files)
    };

    // Lines that are the same but for their number stay in order, in the memory and in parts; more than 200 parts are put together on the way.
    let mut text = String::new();
    let mut expected: Vec<(usize, usize)> = Vec::new();
    for i in 0..400_000 {
        let key = i * 7919 % 1000;
        text.push_str(&format!("{key} {i} some more text for this line, so that it is long enough\n"));
        expected.push((key, i));
    }
    expected.sort();
    let lines = |keys: &[(usize, usize)]| -> String {
        keys.iter().map(|(key, i)| format!("{key} {i} some more text for this line, so that it is long enough\n")).collect()
    };
    let expected = (lines(&expected), String::new(), Some(0));
    assert!(say(&mut Command::new(&exe), &["-s", "-n", "-k1,1"], text.as_bytes(), &files) == expected, "in the memory");
    assert!(parts(&["-s", "-n", "-k1,1"], text.as_bytes()) == expected, "in parts");
    let first: String =
        (0..1000).map(|key| text.lines().find(|l| l.starts_with(&format!("{key} "))).expect("a line").to_string() + "\n").collect();
    assert!(parts(&["-u", "-n", "-k1,1"], text.as_bytes()).0 == first, "the first ones, in parts");

    // Fewer parts wait where a program may have few open files, and they are put together more often.
    std::fs::write(files.join("many"), &text).expect("a file");
    for most in [14, 40] {
        let script = format!("ulimit -n {most}; exec {} -S 1b -s -n -k1,1 many", s(&exe));
        let ran = say(&mut Command::new("sh"), &["-c", &script], b"", &files);
        assert_eq!((ran.1.as_str(), ran.2), ("", Some(0)), "{most} open files");
        assert!(ran.0 == expected.0, "{most} open files");
    }
    std::fs::remove_file(files.join("many")).expect("removed");

    // Nothing is left where the parts were.
    let waiting = files.join("waiting");
    std::fs::create_dir(&waiting).expect("a directory");
    assert_eq!(parts(&["-T", "waiting", "-c"], b"b\na\n").2, Some(1));
    assert!(parts(&["-T", "waiting"], text.as_bytes()).2 == Some(0));
    assert_eq!(std::fs::read_dir(&waiting).expect("it is there").count(), 0);
    let (out, err, status) = parts(&["-T", "nowhere"], text.as_bytes());
    assert_eq!((out.len(), status), (0, Some(2)), "{err}");

    // Long lines, longer than what there is room for.
    let long = |b: char| b.to_string().repeat(3_000_000) + "\n";
    let text = long('b') + "c\n" + &long('a') + "\n" + &long('b');
    let sorted = "\n".to_string() + &long('a') + &long('b') + &long('b') + "c\n";
    assert!(say(&mut Command::new(&exe), &[], text.as_bytes(), &files).0 == sorted, "in the memory");
    assert!(parts(&[], text.as_bytes()).0 == sorted, "in parts");

    // The output can be one of the files that are read.
    std::fs::write(files.join("same"), "b\nc\na").expect("a file");
    assert_eq!(say(&mut Command::new(&exe), &["same", "-o", "same"], b"", &files), (String::new(), String::new(), Some(0)));
    assert_eq!(std::fs::read_to_string(files.join("same")).expect("it is there"), "a\nb\nc\n");
    // What cannot be read changes nothing, and nothing new is made.
    for args in [&["same", "nothing", "-o", "new"][..], &["nothing", "-o", "new"], &["new", "-o", "new"]] {
        let (_, err, status) = say(&mut Command::new(&exe), args, b"", &files);
        let name = if args[0] == "new" { "new" } else { "nothing" };
        assert_eq!((err, status), (format!("vsort: {name}: no such file or directory\n"), Some(2)), "{args:?}");
        assert!(!files.join("new").exists(), "{args:?}");
    }
    assert_eq!(say(&mut Command::new(&exe), &["same", "nothing", "-o", "same"], b"", &files).2, Some(2));
    assert_eq!(std::fs::read_to_string(files.join("same")).expect("it is there"), "a\nb\nc\n");

    let (_, err, status) = say(&mut Command::new(&exe), &["-c", "words"], b"", &files);
    assert_eq!((err.as_str(), status), ("vsort: words:2: disorder: apple\n", Some(1)));
    // Options without a meaning.
    for (args, why) in [
        (&["-t", ""][..], "-t takes one byte"),
        (&["-o", ""], "-o needs the name of a file"),
        (&["-c", "-C"], "-c and -C do not go together"),
        (&["-n", "-h", "-k1,1n", "-k2"], "-n, -g, -h, -M and -V do not go together"),
    ] {
        let (out, err, status) = say(&mut Command::new(&exe), &[args, &["words"]].concat(), b"", &files);
        assert_eq!((out.as_str(), err, status), ("", format!("vsort: {why}\n"), Some(2)), "{args:?}");
    }
    if cfg!(target_os = "linux") {
        let (_, err, status) = say(&mut Command::new(&exe), &["words", "-o", "/dev/full"], b"", &files);
        assert_eq!(status, Some(2), "{err}");
    }
}
