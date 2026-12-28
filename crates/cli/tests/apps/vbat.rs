use super::*;

#[test]
fn vbat_prints_what_bat_prints() {
    let (top, files) = place("vbat");
    let exe = top.path("vbat");
    build("vbat", &exe, &[]);
    compare("vbat", &files, false, 1, || Command::new(&exe));
    let module = top.path("vbat.wasm");
    build("vbat", &module, &["--target", "wasm"]);
    compare("vbat", &files, false, 6, || in_engine("node", &module));
}

#[cfg(unix)]
/// The marks that vbat puts before the lines of a file, a character for each line.
fn marks(exe: &Path, dir: &Path, name: &str) -> String {
    marks_of(&mut Command::new(exe), dir, name)
}

#[cfg(unix)]
fn marks_of(command: &mut Command, dir: &Path, name: &str) -> String {
    let args = ["--color=never", "--decorations=always", "--style=changes", "--wrap=never", name];
    let (out, err, status) = say(command, &args, b"", dir);
    assert_eq!((err.as_str(), status), ("", Some(0)), "{name}");
    out.lines().map(|l| l.chars().next().unwrap_or('?')).collect()
}

#[test]
#[cfg(unix)]
fn vbat_marks_what_git_has_not() {
    let (top, files) = place("vbat_git");
    let exe = top.path("vbat");
    build("vbat", &exe, &[]);
    let git = |dir: &Path, args: &[&str]| {
        let out = Command::new("git")
            .args(["-c", "user.name=a", "-c", "user.email=a", "-c", "core.autocrlf=false"])
            .args(args)
            .current_dir(dir)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("HOME", dir)
            .output()
            .expect("git");
        assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
    };
    let repo = files.join("repo");
    std::fs::create_dir_all(repo.join("a/b")).expect("a directory");
    git(&repo, &["init", "-q"]);
    let lines = |from: usize, to: usize| (from..to).map(|i| format!("line {i} of some text\n")).collect::<String>();
    let write = |name: &str, s: &str| std::fs::write(repo.join(name), s).expect("a file");
    // Versions that differ little, so that a pack has them as changes of each other.
    for k in 0..6 {
        write("a/b/c d", &format!("{}{}", lines(0, 400), lines(900, 900 + k)));
        write("a/x", &lines(k, 9));
        write("zero", "");
        git(&repo, &["add", "-A"]);
        git(&repo, &["commit", "-qm", "x"]);
    }
    let long = format!("{}new\n{}{}", lines(0, 3).replace("line 1 ", "other "), lines(3, 397), lines(400, 400));
    let check = |dir: &Path, what: &str| {
        std::fs::write(dir.join("a/b/c d"), &long).expect("a file");
        std::fs::write(dir.join("a/x"), lines(6, 9)).expect("a file");
        std::fs::write(dir.join("zero"), "a\nb\n").expect("a file");
        std::fs::write(dir.join("other"), "a\n").expect("a file");
        let expected = format!(" ~ +{}_", " ".repeat(393));
        assert_eq!(marks(&exe, dir, "a/b/c d"), expected, "{what}");
        assert_eq!(marks(&exe, &dir.join("a/b"), "../x"), "\u{203e}  ", "{what}");
        assert_eq!((marks(&exe, dir, "zero"), marks(&exe, dir, "other")), ("++".into(), " ".into()), "{what}");
    };
    check(&repo, "objects by themselves");
    git(&repo, &["update-index", "--index-version", "4"]);
    check(&repo, "index of version 4");
    git(&repo, &["gc", "-q", "--aggressive", "--prune=now"]);
    check(&repo, "a pack");
    git(&repo, &["-c", "repack.useDeltaBaseOffset=false", "repack", "-qadf"]);
    check(&repo, "a pack whose changes name what they change");
    let tree = files.join("tree");
    git(&repo, &["worktree", "add", "-q", tree.to_str().expect("a path")]);
    check(&tree, "a second worktree");
    git(&files, &["clone", "-q", "--shared", "repo", "shared"]);
    check(&files.join("shared"), "a clone without objects of its own");
    // Only the lines that have changed, and those around them.
    let args = [
        "--color=never",
        "--decorations=always",
        "--style=numbers,snip",
        "--terminal-width=60",
        "--diff-context=0",
        "-d",
        "a/b/c d",
        "other",
    ];
    let (out, _, _) = say(&mut Command::new(&exe), &args, b"", &repo);
    assert_eq!(out.lines().map(|l| l[..4].trim()).collect::<Vec<_>>(), ["2", "...", "4", "...", "398"]);
    // Damage: no marks, and no more than that.
    let git_dir = repo.join(".git");
    let packs = std::fs::read_dir(git_dir.join("objects/pack")).expect("packs").map(|e| e.expect("an entry").path());
    let index = std::fs::read(git_dir.join("index")).expect("the index");
    for path in packs.filter(|p| p.extension().is_some_and(|e| e == "idx" || e == "pack")).chain([git_dir.join("index")]) {
        let good = std::fs::read(&path).expect("a file");
        std::fs::remove_file(&path).expect("a file");
        for at in [0, 5, 9, 60, 200, 1030, 1100, good.len() / 2, good.len() - 30] {
            let mut bad = good.clone();
            for b in bad.iter_mut().skip(at).take(9) {
                *b ^= 0xff;
            }
            for s in [&bad[..], &good[..at.min(good.len())]] {
                std::fs::write(&path, s).expect("a file");
                assert_eq!(marks(&exe, &repo, "a/b/c d").chars().count(), 398);
            }
        }
        std::fs::write(&path, &good).expect("a file");
    }
    assert_eq!(std::fs::read(git_dir.join("index")).expect("the index"), index);
    check(&repo, "whole again");
    // An object that is a change of itself, by its name or by its place: 4000 times 4 MB if each step kept what it unpacks.
    let circle = files.join("circle");
    std::fs::create_dir_all(&circle).expect("a directory");
    git(&circle, &["init", "-q"]);
    std::fs::write(circle.join("f"), "a\n").expect("a file");
    git(&circle, &["add", "f"]);
    // The name of a file with `a` in it.
    let id = "78981922613b2afb6025042ff6bd878ac1994e85";
    let id: Vec<u8> = (0..20).map(|i| u8::from_str_radix(&id[2 * i..2 * i + 2], 16).expect("a byte")).collect();
    let objects = circle.join(".git/objects");
    std::fs::remove_dir_all(objects.join("78")).expect("the object");
    const SIZE: usize = 64 * 65535;
    let mut deflated = vec![0x78, 0x01];
    for block in 0..64 {
        deflated.extend([u8::from(block == 63), 0xff, 0xff, 0, 0]);
        deflated.resize(deflated.len() + 65535, 0);
    }
    // The directory is read once, and not at every step.
    for i in 0..2000 {
        std::fs::write(objects.join(format!("pack/another-file-with-a-long-name-{i}")), "").expect("a file");
    }
    for (kind, base) in [(7, &id[..]), (6, &[0][..])] {
        let mut object = vec![0x80 | (kind << 4) | (SIZE & 15) as u8];
        let mut rest = SIZE >> 4;
        while rest != 0 {
            object.push((rest & 127) as u8 | if rest < 128 { 0 } else { 128 });
            rest >>= 7;
        }
        let pack = [b"PACK\0\0\0\x02\0\0\0\x01", &object[..], base, &deflated, &[0; 24]].concat();
        let mut index = b"\xfftOc\0\0\0\x02".to_vec();
        index.extend((0..=255u8).flat_map(|b| [0, 0, 0, u8::from(id[0] <= b)]));
        index.extend([&id[..], &[0; 4], &[0, 0, 0, 12], &[0; 40]].concat());
        std::fs::write(objects.join("pack/pack-1.pack"), pack).expect("a pack");
        std::fs::write(objects.join("pack/pack-1.idx"), index).expect("an index");
        let mut capped = Command::new("sh");
        capped.args(["-c", "ulimit -v 200000 2>/dev/null; exec \"$0\" --decorations=always --color=never --style=changes f"]).arg(&exe);
        assert_eq!(say(&mut capped, &[], b"", &circle), ("  a\n".into(), String::new(), Some(0)));
    }
}

/// Numbers in a damaged repository that are larger than any file, or than any number: no marks, and the file is shown.
#[test]
#[cfg(unix)]
fn vbat_reads_numbers_that_are_too_large() {
    let (top, files) = place("vbat_numbers");
    let exe = top.path("vbat");
    build("vbat", &exe, &[]);
    std::fs::write(files.join("f"), "a\n").expect("a file");
    std::fs::create_dir_all(files.join(".git/objects/pack")).expect("a directory");
    let id = [7u8; 20];
    // An index with one file: 60 bytes about it, its flags and its name.
    let entry = |version: u8, name: &[u8]| [&b"DIRC\0\0\0"[..], &[version, 0, 0, 0, 1], &[0; 40], &id, &[0, 1], name, &[0; 40]].concat();
    let marks = |what: &str| {
        let (out, err, status) =
            say(&mut Command::new(&exe), &["--decorations=always", "--color=never", "--style=changes", "f"], b"", &files);
        assert_eq!((out.as_str(), err.as_str(), status), ("  a\n", "", Some(0)), "{what}");
    };
    // A pack with one object, which begins with these bytes, and where the index says that it is.
    let with_pack = |object: &[u8], at: [u8; 8]| {
        let mut index = b"\xfftOc\0\0\0\x02".to_vec();
        index.extend((0..=255u8).flat_map(|b| [0, 0, 0, u8::from(id[0] <= b)]));
        index.extend([&id[..], &[0; 4], &[0x80, 0, 0, 0], &at, &[0; 40]].concat());
        std::fs::write(files.join(".git/objects/pack/p.idx"), index).expect("an index");
        std::fs::write(files.join(".git/objects/pack/p.pack"), [b"PACK\0\0\0\x02\0\0\0\x01", object, &[0; 40]].concat()).expect("a pack");
    };
    std::fs::write(files.join(".git/index"), entry(2, b"f\0")).expect("an index");
    let text = b"\x32\x78\x01\x01\x02\x00\xfd\xffa\n\x01\x2d\0\x6c";
    for at in [[0xff; 8], [0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff], [0x80, 0, 0, 0, 0, 0, 0, 0], [0x10, 0, 0, 0, 0, 0, 0, 0]] {
        with_pack(text, at);
        marks(&format!("an object at {at:x?}"));
    }
    // The last is the number 2^56 - 1 after eight bytes, and goes on.
    let edge: [u8; 24] = std::array::from_fn(|i| if i < 7 { 0xfe } else { 0xff });
    for long in [[0xff; 24], [0x80; 24], edge] {
        with_pack(&[&[0x62][..], &long].concat(), 12u64.to_be_bytes());
        marks("a change of what is too far away");
        with_pack(&[&[0xe2][..], &long].concat(), 12u64.to_be_bytes());
        marks("a size without an end");
        std::fs::write(files.join(".git/index"), entry(4, &[&long[..], b"\x7ff\0"].concat())).expect("an index");
        marks("an index of version 4");
        std::fs::write(files.join(".git/index"), entry(2, b"f\0")).expect("an index");
    }
}

/// A pack of a few kilobytes that would be a text of 60 MB, or a long way to a small one: no marks, little memory and no wait.
#[test]
#[cfg(unix)]
fn vbat_makes_no_large_text_of_a_small_pack() {
    let (top, files) = place("vbat_small_pack");
    let exe = top.path("vbat");
    build("vbat", &exe, &[]);
    std::fs::create_dir_all(files.join(".git/objects/pack")).expect("a directory");
    let id = [7u8; 20];
    std::fs::write(files.join(".git/index"), [&b"DIRC\0\0\0\x02\0\0\0\x01"[..], &[0; 40], &id, b"\0\x01f\0", &[0; 40]].concat())
        .expect("an index");
    // The numbers of a pack, seven bits in a byte: the lowest first, and for places the highest.
    let number = |mut n: usize| {
        let mut out = Vec::new();
        while 127 < n {
            out.push((n & 127) as u8 | 128);
            n >>= 7;
        }
        out.push(n as u8);
        out
    };
    let place_of = |mut n: usize| {
        let mut out = vec![(n & 127) as u8];
        while 127 < n {
            n = (n >> 7) - 1;
            out.insert(0, (n & 127) as u8 | 128);
        }
        out
    };
    let head = |kind: u8, size: usize| {
        let first = kind << 4 | (size & 15) as u8;
        if size < 16 {
            vec![first]
        } else {
            [vec![first | 128], number(size >> 4)].concat()
        }
    };
    // A text that repeats its first `period` bytes, which are 1 or 80, as zlib has it: 258 bytes take 13 bits.
    let packed = |text: &[u8], period: usize| {
        let first = if text.len() < 60_000 { text.len() } else { period };
        let mut out = vec![0x78, 0x01, u8::from(first == text.len())];
        out.extend([&(first as u16).to_le_bytes()[..], &(!(first as u16)).to_le_bytes(), &text[..first]].concat());
        if first < text.len() {
            let (mut held, mut count) = (0u64, 0);
            let mut push = |bits: u64, n: u32, out: &mut Vec<u8>| {
                held |= bits << count;
                count += n;
                while 8 <= count {
                    out.push(held as u8);
                    held >>= 8;
                    count -= 8;
                }
            };
            // The codes stand with their highest bit first, and the other numbers with the lowest.
            let code = |c: u64, n: u32| c.reverse_bits() >> (64 - n);
            push(1 | 1 << 1, 3, &mut out);
            let mut at = first;
            while at + 258 <= text.len() {
                push(code(0b1100_0101, 8), 8, &mut out);
                if period == 1 {
                    push(0, 5, &mut out);
                } else {
                    push(code(12, 5) | 15 << 5, 10, &mut out);
                }
                at += 258;
            }
            for b in &text[at..] {
                push(code(0x30 + u64::from(*b), 8), 8, &mut out);
            }
            push(0, 7 + 7, &mut out);
        }
        out.extend(
            text.iter()
                .fold([1u32, 0], |[a, b], x| [(a + u32::from(*x)) % 65521, (b + a + u32::from(*x)) % 65521])
                .iter()
                .rev()
                .flat_map(|n| (*n as u16).to_be_bytes()),
        );
        out
    };
    // `text` as an object, and then `steps` changes that each copy all of the one before. The last is the file.
    let pack = |text: &[u8], steps: usize| {
        let (mut pack, mut at) = (b"PACK\0\0\0\x02\0\0\0\x01".to_vec(), 12);
        pack.extend([head(3, text.len()), packed(text, if text[0] == b'\n' { 1 } else { 80 })].concat());
        for _ in 0..steps {
            let mut change = [number(text.len()), number(text.len())].concat();
            for from in (0..text.len()).step_by(0xff_ffff) {
                let many = (text.len() - from).min(0xff_ffff) as u32;
                change.push(0xff);
                change.extend(&(from as u32).to_le_bytes());
                change.extend(&many.to_le_bytes()[..3]);
            }
            let here = pack.len();
            pack.extend([head(6, change.len()), place_of(here - at), packed(&change, 1)].concat());
            at = here;
        }
        let mut index = b"\xfftOc\0\0\0\x02".to_vec();
        index.extend((0..=255u8).flat_map(|b| [0, 0, 0, u8::from(id[0] <= b)]));
        index.extend([&id[..], &[0; 4], &(at as u32).to_be_bytes(), &[0; 40]].concat());
        std::fs::write(files.join(".git/objects/pack/p.idx"), index).expect("an index");
        pack.extend([0; 40]);
        std::fs::write(files.join(".git/objects/pack/p.pack"), pack).expect("a pack");
    };
    let line = [vec![b'x'; 79], b"\n".to_vec()].concat();
    let has_marks = |what: &str| {
        let mut capped = Command::new("sh");
        capped
            .args(["-c", "ulimit -v 400000 2>/dev/null; ulimit -t 20; exec \"$0\" --decorations=always --color=never --style=changes f"])
            .arg(&exe);
        let (out, err, status) = say(&mut capped, &[], b"", &files);
        assert_eq!((err.as_str(), status), ("", Some(0)), "{what}");
        let marked = out.lines().next().expect("a line").starts_with(['+', '~', '_', '\u{203e}']);
        assert!(marked || out.starts_with("  "), "{what}: {}", &out[..out.len().min(20)]);
        marked
    };
    let cases: [(&str, Vec<u8>, usize, bool); 10] = [
        ("a small text", line.repeat(10), 0, true),
        ("a long chain for a text of 1 MB", line.repeat(12_500), 250, true),
        ("a text of 60 MB", vec![b'\n'; 60_000_000], 0, false),
        ("changes of a text of 60 MB", vec![b'\n'; 60_000_000], 40, false),
        ("4,000 changes of a text of 8 MB", line.repeat(100_000), 4000, false),
        // 8,000,000 bytes, and as many and 16 more for each change: 536,001,056 bytes, and with one more 544,001,072. 512 MiB are 536,870,912.
        ("66 changes of a text of 8 MB", line.repeat(100_000), 66, true),
        ("67 changes of a text of 8 MB", line.repeat(100_000), 67, false),
        ("300,000 lines", vec![b'\n'; 300_000], 0, true),
        ("300,001 lines", vec![b'\n'; 300_001], 0, false),
        ("300,000 lines and one without an end", [vec![b'\n'; 300_000], b"x".to_vec()].concat(), 0, false),
    ];
    std::fs::write(files.join("f"), "a\n").expect("a file");
    for (what, text, steps, want) in cases {
        pack(&text, steps);
        assert_eq!(has_marks(what), want, "{what}");
    }
    // The other side: the file has more lines than are compared.
    pack(b"a\n", 0);
    std::fs::write(files.join("f"), "\n".repeat(300_001)).expect("a file");
    assert!(!has_marks("a file of 300,001 lines"));
    std::fs::write(files.join("f"), "\n".repeat(300_000) + "x").expect("a file");
    assert!(!has_marks("a file of 300,000 lines and one without an end"));
}

#[test]
#[cfg(unix)]
fn vbat_holds_out() {
    use std::io::Read;
    let (top, files) = place("vbat_hard");
    let exe = top.path("vbat");
    build("vbat", &exe, &[]);
    let say = |args: &[&str], input: &[u8]| say(&mut Command::new(&exe), args, input, &files);
    let all = ["--color=always", "--decorations=always", "--terminal-width=80"];
    // One line of 3 MB, broken into rows; many comments in each other; every byte.
    let (out, _, status) =
        say(&["--decorations=always", "--color=never", "--style=numbers", "--terminal-width=85"], "a".repeat(3_200_000).as_bytes());
    assert_eq!((out.lines().count(), status), (40_000, Some(0)));
    let deep = format!("{}{}\nx\n", "/*".repeat(300_000), "*/".repeat(300_000));
    assert_eq!(say(&[&all[..], &["-l", "rust", "--wrap=never"]].concat(), deep.as_bytes()).2, Some(0));
    let bytes = (1..=255).cycle().take(100_000).collect::<Vec<u8>>();
    for l in ["c", "python", "json", "markdown", "html", "diff", "vow", "sh", "sql"] {
        assert_eq!(say(&[&all[..], &["-l", l]].concat(), &bytes).2, Some(0), "{l}");
        // Without colours and decorations each byte is as it was.
        let (out, _, _) = say(&["--color=always", "-p", "-l", l], b"a \"b\" 'c' # /* d */ -- 1.5 f(x) <b>\n`q`\n");
        let mut plain = String::new();
        let mut rest = out.as_str();
        while let Some(i) = rest.find('\x1b') {
            plain.push_str(&rest[..i]);
            rest = &rest[i + rest[i..].find('m').expect("an end") + 1..];
        }
        assert_eq!(plain + rest, "a \"b\" 'c' # /* d */ -- 1.5 f(x) <b>\n`q`\n", "{l}");
    }
    // Into a pipe every file is as it is, zeros and all.
    std::fs::write(files.join("n\nl"), b"a\0\xff\r\n\nb").expect("a file");
    let out = Command::new(&exe).args(["n\nl", "n\nl"]).current_dir(&files).output().expect("start");
    assert_eq!(out.stdout, b"a\0\xff\r\n\nba\0\xff\r\n\nb");
    // A name cannot begin a line of its own.
    let (out, _, _) = say(&["--decorations=always", "--color=never", "--style=header", "n\nl"], b"");
    assert_eq!(out, "File: n?l   <BINARY>\n");
    // Whoever reads goes away: no message.
    let mut child = Command::new(&exe).args(["/dev/zero"]).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("start");
    child.stdout.take().expect("a pipe").read_exact(&mut [0; 10]).expect("some bytes");
    let out = child.wait_with_output().expect("an end");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    if cfg!(target_os = "linux") {
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a device");
        let out = Command::new(&exe).arg("n\nl").current_dir(&files).stdout(full).stderr(Stdio::piped()).output().expect("start");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "vbat: standard output: No space left on device\n");
        assert_eq!(out.status.code(), Some(1));
    }
}

/// The marks are those of the repository in which the file is. `PWD` can lead to another one, or be missing.
#[test]
#[cfg(unix)]
fn vbat_does_not_believe_pwd() {
    let (top, files) = place("vbat_pwd");
    let exe = top.path("vbat");
    build("vbat", &exe, &[]);
    // In each repository another line of the same file is new.
    for (repo, first) in [("one", "a\nc\n"), ("two", "b\nc\n")] {
        let dir = files.join(repo).join("sub");
        std::fs::create_dir_all(&dir).expect("a directory");
        std::fs::write(dir.join("f"), first).expect("a file");
        for args in [&["init", "-q"][..], &["add", "-A"]] {
            let out =
                Command::new("git").args(args).current_dir(files.join(repo)).env("GIT_CONFIG_NOSYSTEM", "1").env("HOME", &files).output();
            assert!(out.expect("git").status.success(), "{args:?}");
        }
        std::fs::write(dir.join("f"), "a\nb\nc\n").expect("a file");
    }
    let (one, two) = (files.join("one/sub"), files.join("two/sub"));
    std::os::unix::fs::symlink(&one, files.join("link")).expect("a link");
    // As in bat, a link to a file has the marks of that file.
    std::os::unix::fs::symlink(two.join("f"), one.join("far")).expect("a link");
    for dir in [&one, &files.join("link")] {
        for pwd in [Some(two.as_path()), Some(Path::new("/")), Some(Path::new("")), Some(dir), None] {
            let marked = |name: &str| {
                let mut command = Command::new(&exe);
                match pwd {
                    Some(pwd) => command.env("PWD", pwd),
                    None => command.env_remove("PWD"),
                };
                marks_of(&mut command, dir, name)
            };
            assert_eq!([marked("f"), marked("./f"), marked("../sub/f"), marked("far")], [" + ", " + ", " + ", "+  "], "{pwd:?}");
        }
    }
}
