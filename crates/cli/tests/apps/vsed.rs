use super::*;

/// Lines of many kinds, more than are read at once; some with letters beyond ASCII, some with bytes that are no text.
fn lines(count: usize, plain: bool) -> Vec<u8> {
    let words: [&[u8]; 12] = [b"one", b"two", b"", b"b", b"aab", b"x", "é".as_bytes(), "日本".as_bytes(), b"o_n", b"-", b"\t", b"\xff"];
    let (mut out, mut seed) = (Vec::new(), 7u64);
    let mut random = |n: usize| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize % n
    };
    for _ in 0..count {
        for _ in 0..[0, 1, 3, 9][random(4)] {
            out.extend(words[random(if plain { 6 } else { 12 })]);
            out.extend([b" ".as_slice(), b""][random(2)]);
        }
        out.push(b'\n');
    }
    out
}

#[test]
fn vsed_prints_what_sed_prints() {
    let (top, files) = place("vsed");
    let exe = top.path("vsed");
    build("vsed", &exe, &[]);
    compare("vsed", &files, true, 1, || Command::new(&exe));
    let module = top.path("vsed.wasm");
    build("vsed", &module, &["--target", "wasm"]);
    compare("vsed", &files, true, 4, || in_engine("node", &module));

    // A script with one command does many lines at once, and says the same as when it goes line by line.
    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    std::fs::write(files.join("plain"), lines(20_000, true)).expect("a file");
    std::fs::write(files.join("mixed"), lines(20_000, false)).expect("a file");
    for expression in [
        "one",
        "o*",
        "^",
        "$",
        "^$",
        " *",
        "\\s*$",
        "[^o]*",
        "\\bo",
        "\\w*\\b",
        ".",
        "..$",
        "\\(.\\)\\1",
        "\\(o\\)\\(n\\)*",
        "\\n",
        "\\`o",
        "é",
    ] {
        for (quick, slow) in [
            (format!("s/{expression}/<&>/"), format!("{{s/{expression}/<&>/}}")),
            (format!("s/{expression}/<&>/g"), format!("{{s/{expression}/<&>/g}}")),
            (format!("s/{expression}//3g"), format!("{{s/{expression}//3g}}")),
            (format!("/{expression}/d"), format!("{{/{expression}/d}}")),
            (format!("/{expression}/!d"), format!("{{/{expression}/!d}}")),
        ] {
            for file in ["plain", "mixed"] {
                assert!(say(&[&quick, file]) == say(&[&slow, file]), "{quick} {file}");
            }
        }
        let quick = say(&["-n", &format!("s/{expression}/<&>/2p"), "mixed"]);
        assert!(quick == say(&["-n", &format!("{{s/{expression}/<&>/2p}}"), "mixed"]), "{expression}");
    }

    // One line of 20 MB, and a file without any text in it.
    let long = "word ".repeat(4_000_000);
    std::fs::write(files.join("long"), &long).expect("a file");
    assert!(say(&["s/word/W/g", "long"]).0 == "W ".repeat(4_000_000));
    assert!(say(&["-E", "s/(w)(o)/\\2\\1/3999999g", "long"]).0.ends_with("word owrd owrd "));
    let bytes: Vec<u8> = (0..1_000_000u32).map(|i| (i.wrapping_mul(2654435761) >> 24) as u8).collect();
    std::fs::write(files.join("bytes"), &bytes).expect("a file");
    let out = Command::new(&exe).args(["s/a/a/g;s/\\(.\\)x/\\1x/", "bytes"]).current_dir(&files).output().expect("start");
    assert!(out.stdout == bytes);
}

#[test]
#[cfg(unix)]
fn vsed_changes_files_and_loses_none() {
    use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};
    let (top, files) = place("vsed_edit");
    let exe = top.path("vsed");
    build("vsed", &exe, &[]);
    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    let write = |name: &str, text: &str| std::fs::write(files.join(name), text).expect("a file");
    let read = |name: &str| std::fs::read_to_string(files.join(name)).expect("a file");
    let names = || {
        let mut v: Vec<String> =
            std::fs::read_dir(&files).expect("a directory").map(|e| e.expect("a name").file_name().into_string().expect("text")).collect();
        v.sort();
        v
    };

    write("a", "one\ntwo");
    write("b\nc", "one\n");
    std::fs::set_permissions(files.join("a"), std::fs::Permissions::from_mode(0o640)).expect("rights");
    assert_eq!(say(&["-i.old", "1s/one/1/;$s/$/!/", "a", "b\nc"]), (String::new(), String::new(), Some(0)));
    assert_eq!((read("a"), read("b\nc")), ("1\ntwo!".into(), "1!\n".into()));
    assert_eq!((read("a.old"), read("b\nc.old")), ("one\ntwo".into(), "one\n".into()));
    assert_eq!(std::fs::metadata(files.join("a")).expect("a file").mode() & 0o777, 0o640);
    assert_eq!(names(), ["a", "a.old", "b\nc", "b\nc.old"]);

    // A link becomes a file, or with --follow-symlinks stays one.
    symlink("a", files.join("link")).expect("a link");
    assert_eq!(say(&["-i", "--follow-symlinks", "s/two/2/", "link"]).2, Some(0));
    assert_eq!(read("a"), "1\n2!");
    assert!(std::fs::symlink_metadata(files.join("link")).expect("a link").is_symlink());
    assert_eq!(say(&["-i", "s/2/3/", "link"]).2, Some(0));
    assert_eq!((read("a"), read("link")), ("1\n2!".into(), "1\n3!".into()));
    assert!(std::fs::symlink_metadata(files.join("link")).expect("a file").is_file());

    // What cannot be changed is named, and the rest is changed.
    std::fs::create_dir(files.join("dir")).expect("a directory");
    let (_, err, status) = say(&["-i", "s/1/one/", "dir", "none", "a"]);
    assert_eq!(status, Some(4));
    assert_eq!(err, "vsed: couldn't edit dir: not a regular file\nvsed: can't read none: No such file or directory\n");
    assert_eq!(read("a"), "one\n2!");

    // Killed at any time, it leaves the old text or the new one.
    let old = "one word and another\n".repeat(400_000);
    let new = old.replace("word", "WORD");
    for wait in [0, 3, 10, 20, 40, 80] {
        write("big", &old);
        let mut child = Command::new(&exe).args(["-i", "s/word/WORD/", "big"]).current_dir(&files).spawn().expect("start");
        std::thread::sleep(std::time::Duration::from_millis(wait));
        let _ = child.kill();
        let _ = child.wait();
        let now = read("big");
        assert!(now == old || now == new, "after {wait} ms there are {} bytes", now.len());
    }

    // A script that never ends does when nobody reads what it prints.
    for script in [":a;p;ba", ":a;=;ba", ":a;l;ba", ":a;i\\\nx\nba", ":a;w /dev/stdout\nba", ":a;R big\nN;P;ba"] {
        for option in ["-n", "-u"] {
            assert_eq!(unread(&mut Command::new(&exe), &[option, script, "big"], &files), Some(4), "{option} {script}");
        }
    }

    // Nobody reads what it prints, and the disk is full.
    let mut child =
        Command::new(&exe).args(["p", "big"]).current_dir(&files).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("start");
    let mut first = [0; 10];
    child.stdout.take().expect("an output").read_exact(&mut first).expect("ten bytes");
    let out = child.wait_with_output().expect("the end");
    assert_eq!((String::from_utf8_lossy(&out.stderr).as_ref(), out.status.success()), ("", false));
    if cfg!(target_os = "linux") {
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a device");
        let out = Command::new(&exe).args(["p", "a"]).current_dir(&files).stdout(full).stderr(Stdio::piped()).output().expect("start");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "vsed: couldn't write: No space left on device\n");
        assert_eq!(out.status.code(), Some(4));
    }
}

/// A suffix that gives the name of the file itself: there is no copy, and the file is changed.
#[test]
#[cfg(unix)]
fn a_copy_under_the_name_of_the_file() {
    let (top, files) = place("vsed_own_name");
    let exe = top.path("vsed");
    build("vsed", &exe, &[]);
    let read = |name: &str| std::fs::read_to_string(files.join(name)).expect("a file");
    let is_link = |name: &str| files.join(name).symlink_metadata().expect("a file").is_symlink();
    let sorted = || {
        let entries = std::fs::read_dir(&files).expect("a directory");
        let mut names: Vec<String> = entries.map(|e| e.expect("an entry").file_name().into_string().expect("text")).collect();
        names.sort();
        names
    };
    let work: [(&[&str], [&str; 3], bool); 9] = [
        // `f`, `f2`, which is another name of `f`, and whether `fl` still is one to `f`.
        (&["-i*", "s/x/y/", "f"], ["y\n", "x\n", "y\n"], true),
        (&["-i./*", "s/x/y/", "f"], ["y\n", "x\n", "y\n"], true),
        (&["-i*", "s/x/y/", "./f"], ["y\n", "x\n", "y\n"], true),
        (&["-i*", "s/x/y/", "fl"], ["x\n", "x\n", "y\n"], false),
        (&["-i./*", "s/x/y/", "fl"], ["x\n", "x\n", "y\n"], false),
        (&["--follow-symlinks", "-i*", "s/x/y/", "fl"], ["y\n", "x\n", "y\n"], true),
        (&["--follow-symlinks", "-i./*", "s/x/y/", "fl"], ["y\n", "x\n", "y\n"], true),
        // Another name of the same file is no such name.
        (&["-i2", "s/x/y/", "f"], ["y\n", "x\n", "y\n"], true),
        (&["-il", "s/x/y/", "f"], ["y\n", "x\n", "x\n"], false),
    ];
    for (args, want, linked) in work {
        for name in sorted() {
            std::fs::remove_file(files.join(name)).expect("a file");
        }
        std::fs::write(files.join("f"), "x\n").expect("a file");
        std::fs::hard_link(files.join("f"), files.join("f2")).expect("a name");
        std::os::unix::fs::symlink("f", files.join("fl")).expect("a link");
        assert_eq!(say(&mut Command::new(&exe), args, b"", &files), (String::new(), String::new(), Some(0)), "{args:?}");
        assert_eq!(([read("f"), read("f2"), read("fl")], is_link("fl")), (want.map(String::from), linked), "{args:?}");
        assert_eq!(sorted(), ["f", "f2", "fl"], "{args:?}");
    }
}

/// Where few files may be open, the text that stands there is whole, the error says so, and a link in the directory of its file needs no more than
/// the file.
#[test]
#[cfg(target_os = "linux")]
fn a_link_where_few_files_may_be_open() {
    let (top, files) = place("vsed_few");
    let exe = top.path("vsed");
    build("vsed", &exe, &[]);
    let path = |name: &str| files.join(name);
    // The arguments, and how many files may be open so that it works.
    let work: [(&[&str], usize); 5] =
        [(&["f"], 7), (&["l"], 7), (&["--follow-symlinks", "l"], 7), (&["far/l"], 8), (&["--follow-symlinks", "far/l"], 8)];
    for most in 5..11 {
        for (args, enough) in work {
            let name = args[args.len() - 1];
            for old in ["f", "l", "far/l"] {
                let _ = std::fs::remove_file(path(old));
            }
            std::fs::create_dir_all(path("far")).expect("a directory");
            std::fs::write(path("f"), "x\n").expect("a file");
            std::os::unix::fs::symlink("f", path("l")).expect("a link");
            std::os::unix::fs::symlink("../f", path("far/l")).expect("a link");
            let script = format!("ulimit -n {most}; exec \"$0\" -i s/x/y/ {}", args.join(" "));
            let ran = say(Command::new("sh").arg("-c").arg(script).arg(&exe), &[], b"", &files);
            let read = |name: &str| std::fs::read_to_string(path(name)).expect("a file");
            if enough <= most {
                assert_eq!((ran.1.as_str(), ran.2, read(name).as_str()), ("", Some(0), "y\n"), "{args:?} {most}");
            } else {
                assert!(ran.1.contains("Too many open files") && ran.2 != Some(0), "{args:?} {most}: {}", ran.1);
                assert_eq!((read("f"), read(name)), ("x\n".into(), "x\n".into()), "{args:?} {most}");
            }
            let count = |dir: &str| std::fs::read_dir(path(dir)).expect("a directory").count();
            assert_eq!((count("."), count("far")), (3, 1), "{args:?} {most}: a file is left");
        }
    }
    // The output of the program is opened for a script that names it, and only for that.
    for (script, out) in [("w /dev/stdout", "y\n"), ("W /dev/stdout", "y\n"), ("s/y/z/w /dev/stdout", "z\n"), ("p", "")] {
        std::fs::write(path("f"), "y\n").expect("a file");
        assert_eq!(say(&mut Command::new(&exe), &["-i", script, "f"], b"", &files), (out.into(), String::new(), Some(0)), "{script}");
    }
}
