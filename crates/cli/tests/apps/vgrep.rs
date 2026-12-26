use super::*;

#[test]
fn vgrep_prints_what_ripgrep_prints() {
    let (top, files) = place("vgrep");
    let exe = top.path("vgrep");
    build("vgrep", &exe, &[]);
    compare("vgrep", &files, false, 1, || Command::new(&exe));
    let module = top.path("vgrep.wasm");
    build("vgrep", &module, &["--target", "wasm"]);
    compare("vgrep", &files, false, 4, || in_engine("node", &module));

    // The rules of the directories above hold, too: the file sub/x/m.c is left out by git, not by ripgrep 14.1.
    let say = |args: &[&str], dir: &Path| say(&mut Command::new(&exe), args, b"", dir);
    let (out, _, status) = say(&["-l", "fn", "sub"], &files);
    assert_eq!((out.as_str(), status), ("sub/a.o\nsub/build\nsub/top\nsub/x/y/m.c\n", Some(0)));
    let (out, _, status) = say(&["-l", "fn"], &files.join("sub/x"));
    assert_eq!((out.as_str(), status), ("y/m.c\n", Some(0)));

    // Which directories are around is what the system says, and not `PWD`, which may lead to other rules, or be missing.
    let other = top.path("other");
    std::fs::create_dir_all(other.join(".git")).expect("a directory");
    std::fs::write(other.join(".gitignore"), "y\n").expect("a file");
    std::os::unix::fs::symlink(files.join("sub/x"), top.path("link")).expect("a link");
    for pwd in [Some(other.as_path()), Some(Path::new("")), Some(Path::new("/nowhere")), None] {
        for dir in [files.join("sub/x"), top.path("link")] {
            let mut command = Command::new(&exe);
            match pwd {
                Some(pwd) => command.env("PWD", pwd),
                None => command.env_remove("PWD"),
            };
            let (out, _, status) = self::say(&mut command, &["-l", "fn"], b"", &dir);
            assert_eq!((out.as_str(), status), ("y/m.c\n", Some(0)), "{pwd:?}");
        }
        // The rules around what a link leads to, and not those around the link.
        let mut command = Command::new(&exe);
        command.env("PWD", pwd.unwrap_or(Path::new("/")));
        let (out, _, _) = self::say(&mut command, &["-l", "fn", "../link", "../files/sub/../sub/x"], b"", &other);
        assert_eq!(out, "../link/y/m.c\n../files/sub/../sub/x/y/m.c\n", "{pwd:?}");
    }

    // In a worktree of git `.git` is a file; the names to leave out are in the directory of the repository that it leads to.
    let tree = top.path("tree");
    std::fs::create_dir_all(tree.join("in")).expect("a directory");
    let own = files.join(".git/worktrees/tree");
    std::fs::create_dir_all(&own).expect("a directory");
    std::fs::write(own.join("commondir"), "../..\n").expect("a file");
    std::fs::write(tree.join(".git"), format!("gitdir: {}\n", s(&own))).expect("a file");
    for name in ["excluded", "open", "in/excluded", "in/open"] {
        std::fs::write(tree.join(name), "fn\n").expect("a file");
    }
    assert_eq!(say(&["-l", "fn"], &tree).0, "in/open\nopen\n");
    assert_eq!(say(&["-l", "fn"], &tree.join("in")).0, "open\n");

    // An expression has to be one by itself, and not only between the brackets that -w, -x and a second -e put around it.
    for args in [&["-w", "a)|(b"][..], &["-x", "a)|(b"], &["-e", "a)|(b", "-e", "c"], &["-e", "c", "-e", "a)|(b"]] {
        let (out, err, status) = say(args, &files);
        assert_eq!((out.as_str(), status), ("", Some(2)), "{args:?}");
        assert!(err.starts_with("vgrep: the expression is wrong at byte 1: "), "{args:?}: {err}");
    }
    let (_, err, _) = say(&["-w", "-e", "ok", "-e", "[a"], &files);
    assert_eq!(err, "vgrep: the expression is wrong at byte 0: this [ is not closed\n");
    let (_, err, _) = say(&["-g", "[z-a]", "fn"], &files);
    assert_eq!(err, "vgrep: error parsing glob '[z-a]': invalid range; 'z' > 'a'\n");
    // The names of files are no JSON, and there is no summary of a search either.
    assert_eq!(say(&["--files", "--json", "sub/a.o"], &files).0, "sub/a.o\n");

    // Errors are named, and the rest is searched all the same.
    let (out, err, status) = say(&["half", "missing", "code/one.vow", "."], &files.join("text"));
    assert_eq!(status, Some(2));
    assert_eq!(
        err.lines().collect::<Vec<_>>(),
        ["vgrep: missing: no such file or directory", "vgrep: code/one.vow: no such file or directory"]
    );
    assert!(out.starts_with("./words:2:") || out.starts_with("./words:"), "{out}");
    let (_, err, status) = say(&["half("], &files);
    assert_eq!((err.as_str(), status), ("vgrep: the expression is wrong at byte 4: this ( is not closed\n", Some(2)));

    // A binary file in a directory is left out wherever its zero byte is; ripgrep prints what comes in blocks before it.
    let mut late = b"half\n".repeat(30_000);
    late.push(0);
    std::fs::write(files.join("text/late"), late).expect("a file");
    let (out, _, _) = say(&["-l", "half", "text"], &files);
    assert_eq!(out, "text/words\n");

    // Links are not followed, but for those among the arguments; so a loop does no harm.
    std::os::unix::fs::symlink(".", files.join("docs/loop")).expect("a link");
    std::os::unix::fs::symlink("final", files.join("docs/other")).expect("a link");
    assert_eq!(say(&["-l", "fn", "docs"], &files).0, "docs/final\n");
    assert_eq!(say(&["-l", "fn", "docs/loop", "docs/other"], &files).0, "docs/loop/final\ndocs/other\n");

    // Directories in directories, and more files than fit into one reading of a directory.
    let mut deep = files.join("deep_ones");
    for _ in 0..300 {
        deep = deep.join("d");
    }
    std::fs::create_dir_all(&deep).expect("directories");
    std::fs::write(deep.join("f"), "fn\n").expect("a file");
    let many = files.join("many");
    std::fs::create_dir(&many).expect("a directory");
    for i in 0..3000 {
        std::fs::write(many.join(format!("a_long_name_for_a_file_{i:04}")), format!("fn {i}\n")).expect("a file");
    }
    let (out, _, _) = say(&["-c", "fn", "deep_ones"], &files);
    assert_eq!(out, format!("deep_ones/{}f:1\n", "d/".repeat(300)));
    let (out, _, _) = say(&["7$", "many"], &files);
    let expected: Vec<String> = (0..300).map(|i| format!("many/a_long_name_for_a_file_{:04}:fn {}", i * 10 + 7, i * 10 + 7)).collect();
    assert_eq!(out.lines().collect::<Vec<_>>(), expected);
}

/// Files larger than a buffer, and larger than what one processor searches: the lines at the borders, their numbers, and zero bytes.
#[test]
fn vgrep_searches_large_files_in_pieces() {
    let (top, files) = place("vgrep-large");
    let exe = top.path("vgrep");
    build("vgrep", &exe, &[]);
    let line = |i: usize| if i % 1000 == 7 { format!("half {i}\n") } else { format!("{:>1$}\n", i, 10 + i * 7 % 97) };
    let text: String = (0..160_000).map(line).collect();
    assert!(8 << 20 < text.len());
    std::fs::write(files.join("large"), &text).expect("a file");
    let expected: String = (0..160).map(|i| format!("{}:half {}\n", i * 1000 + 8, i * 1000 + 7)).collect();
    let say = |args: &[&str]| say(&mut Command::new(&exe), args, b"", &files);
    assert_eq!(say(&["-n", "half", "large"]).0, expected);
    assert_eq!(say(&["-c", "", "large"]).0, "160000\n");
    assert_eq!(say(&["-vc", "half", "large"]).0, "159840\n");
    // With lines around them it is read as a stream.
    let (out, _, _) = say(&["-nB1", "half", "large"]);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!((lines.len(), lines[4], lines[478]), (479, "1008:half 1007", "159008:half 159007"));
    assert_eq!(lines[477], format!("159007-{}", line(159_006).trim_end_matches('\n')));
    // The offsets are those in the file.
    let at = text.find("half 159007").expect("the last one");
    assert!(say(&["-bo", "half", "large"]).0.ends_with(&format!("\n{at}:half\n")));

    // The mark at the beginning counts nowhere, also in the pieces after the first.
    std::fs::write(files.join("marked"), format!("\u{feff}{text}")).expect("a file");
    for args in [&["-nbo", "half"][..], &["-c", "^ *1$"], &["-nB1", "half"], &["-c", ""]] {
        let of = |name: &str| say(&[args, &[name]].concat()).0;
        assert_eq!(of("marked"), of("large"), "{args:?}");
    }
    std::fs::remove_file(files.join("marked")).expect("removed");

    // A zero byte near the end: in a directory the search ends there and says so, as in a file that is named.
    let mut late = text.into_bytes();
    let last = late.len() - 3;
    late[last] = 0;
    std::fs::write(files.join("large"), late).expect("a file");
    let (out, _, status) = say(&["half"]);
    assert_eq!(status, Some(0));
    assert!(out.starts_with("large:half 7\nlarge:half 1007\n"));
    let warning = format!("\nlarge: WARNING: stopped searching binary file after match (found \"\\0\" byte around offset {last})\n");
    assert!(out.ends_with(&warning), "{}", out.len());
    let (out, _, status) = say(&["half", "large"]);
    assert_eq!(status, Some(0));
    assert!(out.ends_with(&format!("binary file matches (found \"\\0\" byte around offset {last})\n")), "{}", out.len());

    // One line of 20 MB.
    let mut long = vec![b'a'; 20_000_000];
    long.extend(b"half\n");
    std::fs::write(files.join("long"), long).expect("a file");
    assert_eq!(say(&["-bo", "half", "long"]).0, "20000000:half\n");
}

#[test]
fn vgrep_and_what_is_around_it() {
    let (top, files) = place("vgrep-around");
    let exe = top.path("vgrep");
    build("vgrep", &exe, &[]);

    // What comes through a pipe is printed at once, and not when the pipe ends.
    let mut child = Command::new(&exe).arg("half").current_dir(&files).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("start");
    let mut to = child.stdin.take().expect("a pipe");
    let mut from = child.stdout.take().expect("a pipe");
    for text in [&b"half 1\n"[..], b"half 2\n"] {
        to.write_all(text).expect("written");
        let mut got = [0; 7];
        from.read_exact(&mut got).expect("the line");
        assert_eq!(got, text);
    }
    // Nobody listens any more: the program ends although there is more to read.
    drop(from);
    let text = b"half\n".repeat(50_000);
    while to.write_all(&text).is_ok() {}
    assert_eq!(child.wait().expect("the end").code(), Some(0));

    // Links that lead around in circles, and nowhere.
    std::fs::create_dir_all(files.join("a")).expect("a directory");
    std::fs::create_dir_all(files.join("b")).expect("a directory");
    std::fs::write(files.join("a/a\nname"), "half\n").expect("a file");
    for (path, to) in [("a/b", "../b"), ("b/a", "../a"), ("none", "nowhere")] {
        std::os::unix::fs::symlink(to, files.join(path)).expect("a link");
    }
    let (out, err, status) = say(&mut Command::new(&exe), &["-L", "half"], b"", &files);
    assert_eq!((out.as_str(), status), ("a/a\nname:half\nb/a/a\nname:half\n", Some(2)));
    let circle = "a link that leads to where it is in";
    assert_eq!(err, format!("vgrep: a/b/a: {circle}\nvgrep: b/a/b: {circle}\nvgrep: none: no such file or directory\n"));

    if cfg!(target_os = "linux") {
        let full = std::fs::File::create("/dev/full").expect("the device");
        let ran = Command::new(&exe).args(["half", "a"]).current_dir(&files).stdout(full).output().expect("start");
        assert_eq!((String::from_utf8_lossy(&ran.stderr).as_ref(), ran.status.code()), ("vgrep: the output: no space left\n", Some(2)));
    }

    // Braces and brackets that somebody wrote to stop the program: such a rule of a file counts nothing, the one behind it does.
    let hostile = files.join("hostile");
    std::fs::create_dir_all(&hostile).expect("a directory");
    for name in ["kept", "left"] {
        std::fs::write(hostile.join(name), "half\n").expect("a file");
    }
    let many = 300_000;
    let nested = "{".repeat(many) + &"}".repeat(many);
    for rule in ["{kept,x}".repeat(40), nested, format!("{{{}}}{}", "kept,".repeat(many), "y".repeat(many)), "[".repeat(many)] {
        std::fs::write(hostile.join(".ignore"), rule + "\nleft\n").expect("a file");
        assert_eq!(say(&mut Command::new(&exe), &["half"], b"", &hostile), ("kept:half\n".into(), String::new(), Some(0)));
    }
    // What is no file of an ordinary size has no rules: a pipe that nobody writes to, a device without an end, 17 MB.
    let set = |name: &str, what: &str| {
        let ran = Command::new("sh").args(["-c", &format!("rm -rf {name}; {what} {name}")]).current_dir(&hostile).status();
        assert!(ran.expect("start").success(), "{what} {name}");
    };
    set(".git", "mkdir -p x/info; echo left > x/info/exclude; echo 'gitdir: x' >");
    set("x/commondir", "mkfifo");
    for what in ["mkfifo", "ln -s /dev/zero", "ln -s x/commondir", "mkdir", "truncate -s 17825792"] {
        if what.starts_with("truncate") && cfg!(target_os = "macos") {
            continue;
        }
        for name in [".ignore", ".gitignore", ".rgignore"] {
            set(name, what);
        }
        let (out, _, status) = say(&mut Command::new(&exe), &["half"], b"", &hostile);
        assert_eq!((out.as_str(), status), ("kept:half\nleft:half\n", Some(0)), "{what}");
        for name in [".ignore", ".gitignore", ".rgignore"] {
            set(name, "rm -rf .ignore .gitignore .rgignore; : >");
        }
    }
    // A link to a file with rules counts, as elsewhere.
    set("rules", "echo left >");
    set(".ignore", "ln -s rules");
    assert_eq!(say(&mut Command::new(&exe), &["half"], b"", &hostile).0, "kept:half\n");

    let glob = "{a,b}".repeat(40);
    let (out, err, status) = say(&mut Command::new(&exe), &["-g", &glob, "half"], b"", &hostile);
    assert_eq!((out.as_str(), status), ("", Some(2)));
    assert_eq!(err, format!("vgrep: error parsing glob '{glob}': the braces stand for too many globs\n"));
    std::fs::write(hostile.join("pattern"), "[".repeat(many)).expect("a file");
    let (_, err, status) = say(&mut Command::new(&exe), &["-f", "pattern", "kept"], b"", &hostile);
    assert_eq!((status, err.contains("more than 250 classes in each other")), (Some(2), true), "{err}");

    // The match is the one that Perl finds; ripgrep 14.1 finds `foo` alone.
    assert_eq!(say(&mut Command::new(&exe), &["-o", "zz.*foo|fo+"], b"zz foo\n", &files).0, "zz foo\n");
}
