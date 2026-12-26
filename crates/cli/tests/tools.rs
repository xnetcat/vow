//! `examples/tools`: larger programs.

mod common;
use common::*;

use std::path::Path;
use std::process::Command;

fn build(tool: &str, exe: &Path, options: &[&str]) {
    let source = root().join(format!("examples/tools/{tool}/{tool}.vow"));
    let out = vow(&[&["build", s(&source), "-o", s(exe)], options].concat());
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// All files under `dir`, with their contents.
fn tree(dir: &Path, name: &str, into: &mut Vec<(String, Vec<u8>)>) {
    for e in std::fs::read_dir(dir).expect("a directory") {
        let e = e.expect("an entry");
        let name = format!("{name}/{}", e.file_name().to_string_lossy());
        if e.file_type().expect("a kind").is_dir() {
            into.push((name.clone(), Vec::new()));
            tree(&e.path(), &name, into);
        } else {
            into.push((name, std::fs::read(e.path()).expect("a file")));
        }
    }
    into.sort();
}

/// The file `name` with the text `bad`, as it stands in a zip file, and what the directory at the end says of it if it begins at `at`.
fn zip_entry(name: &str, at: usize) -> [Vec<u8>; 2] {
    let n = (name.len() as u16).to_le_bytes();
    // Stored, no time, the checksum, 3 bytes twice, the length of the name.
    let about = [&[20, 0, 0, 0, 0, 0, 0, 0, 0, 0][..], &0x822b_39fbu32.to_le_bytes(), &[3, 0, 0, 0, 3, 0, 0, 0], &n, &[0, 0]].concat();
    let file = [b"PK\x03\x04", &about[..], name.as_bytes(), b"bad"].concat();
    let central = [b"PK\x01\x02\x14\x00", &about[..], &[0; 10], &(at as u32).to_le_bytes(), name.as_bytes()].concat();
    [file, central]
}

/// A zip file with a file `bad` for each of the names.
fn zip_of(names: &[&str]) -> Vec<u8> {
    let (mut files, mut central) = (Vec::new(), Vec::new());
    for name in names {
        let [file, about] = zip_entry(name, files.len());
        files.extend(file);
        central.extend(about);
    }
    let n = (names.len() as u16).to_le_bytes();
    let (size, at) = ((central.len() as u32).to_le_bytes(), (files.len() as u32).to_le_bytes());
    [&files[..], &central, b"PK\x05\x06\0\0\0\0", &n, &n, &size, &at, &[0, 0]].concat()
}

/// The file `name` with the text `bad`, as it stands in a tar file.
fn tar_entry(name: &str) -> Vec<u8> {
    let mut h = [0u8; 512];
    h[..name.len()].copy_from_slice(name.as_bytes());
    h[100..107].copy_from_slice(b"0000644");
    h[124..135].copy_from_slice(b"00000000003");
    h[148..156].copy_from_slice(b"        ");
    h[156] = b'0';
    let sum: u32 = h.iter().map(|x| u32::from(*x)).sum();
    h[148..155].copy_from_slice(format!("{sum:06o}\0").as_bytes());
    [&h[..], b"bad", &[0; 509]].concat()
}

#[test]
fn varc_packs_and_unpacks_a_directory() {
    let top = TempDir::new("varc");
    let exe = top.path("varc");
    build("varc", &exe, &[]);
    let from = top.path("from");
    std::fs::create_dir_all(from.join("a/b/empty")).expect("directories");
    std::fs::create_dir_all(from.join("n".repeat(120))).expect("a directory");
    std::fs::write(from.join("a/one"), "one").expect("a file");
    std::fs::write(from.join("a/b/none"), "").expect("a file");
    std::fs::write(from.join("a/b/512"), [7; 512]).expect("a file");
    std::fs::write(
        from.join("n".repeat(120)).join("ä b"),
        (0..700_000u32).flat_map(|i| (i.wrapping_mul(i) / 7).to_le_bytes()).collect::<Vec<_>>(),
    )
    .expect("a file");
    let mut want = Vec::new();
    tree(&from, "", &mut want);
    let run = |args: &[&str]| {
        let r = Command::new(&exe).args(args).current_dir(&top.0).output().expect("start");
        (r.status.code(), String::from_utf8_lossy(&r.stdout).into_owned(), String::from_utf8_lossy(&r.stderr).into_owned())
    };
    let silent = (Some(0), String::new(), String::new());
    for form in ["tar", "tar.gz", "tgz", "tar.zst", "tar.lz4", "zip"] {
        let (file, to) = (format!("x.{form}"), format!("to.{form}"));
        assert_eq!(run(&["pack", "from", &file]), silent, "{form}");
        // Twice: what is there is replaced.
        assert_eq!(run(&["unpack", &file, &to]), silent, "{form}");
        assert_eq!(run(&["unpack", &file, &to]), silent, "{form}");
        let mut got = Vec::new();
        tree(&top.path(&to), "", &mut got);
        assert!(got == want, "{form}: not the same files");
        let (status, list, _) = run(&["list", &file]);
        assert_eq!((status, list.lines().count()), (Some(0), want.len()), "{form}: {list}");
        // Half of it is an error, never a part that looks whole.
        let whole = std::fs::read(top.path(&file)).expect("an archive");
        std::fs::write(top.path(&format!("half.{form}")), &whole[..whole.len() / 2]).expect("a file");
        assert_eq!(run(&["unpack", &format!("half.{form}"), "half"]).0, Some(2), "{form}");
    }

    // xz files are only unpacked. This one was made with liblzma from a tar file with `in/one`.
    let xz = b"\xfd7zXZ\x00\x00\x04\xe6\xd6\xb4F\x02\x00!\x01\x08\x00\x00\x00\xd8\x0f#\x13\xe0'\xff\x00Y]\x004\x9b\x81\xe5z\x06\x06\xdc\xfe\xf8]\x86\x9e\xf1\x16`\xa0\xe9\\\xfa\xaa<\x10\xaa\x8a\x19\xa7\x89$\xd8hO\xe1\x8c8w\xd6\x05\xe8s3\xe0\x02{mz\x85:\x97\x9d\xf0\x8a4'\x8e\xdf\xb4\xacLm\xf8\xef\xec\x97\xb3O`f[:\xf5\xceKiv\x0e\xd7d\x04\xd1\xd5\xc7\x08\x8b\x14HI}\x00\x00\x00\x00\x00\x87}\xff\xc7\xe5\xc9\xde\xea\x00\x01u\x80P\x00\x00\x00\x9f\xf7Q\xe2\xb1\xc4g\xfb\x02\x00\x00\x00\x00\x04YZ";
    std::fs::write(top.path("x.tar.xz"), xz).expect("a file");
    assert_eq!(run(&["unpack", "x.tar.xz", "to.xz"]), silent);
    let mut got = Vec::new();
    tree(&top.path("to.xz"), "", &mut got);
    assert!(got.contains(&("/in/one".to_string(), b"one".to_vec())), "{got:?}");
    std::fs::write(top.path("half.tar.xz"), &xz[..xz.len() / 2]).expect("a file");
    assert_eq!(run(&["unpack", "half.tar.xz", "half"]).0, Some(2));
    assert_eq!(
        run(&["pack", "from", "y.tar.xz"]),
        (Some(2), String::new(), "varc: y.tar.xz: files of this kind are only unpacked\n".to_string())
    );

    // Names that lead out, in a tar file made here.
    let mut tar: Vec<u8> = ["../out", "/tmp/varc-out", "in/../../out", "fine", "link/in"].into_iter().flat_map(tar_entry).collect();
    tar.extend([0; 1024]);
    std::fs::write(top.path("out.tar"), &tar).expect("a file");
    std::fs::write(top.path("out3.tar"), [&tar[..4096], &[0; 1024]].concat()).expect("a file");
    let left = |n| format!("varc: {n}: leads out of the directory, left out\n");
    let all = left("../out") + &left("/tmp/varc-out") + &left("in/../../out");
    assert_eq!(run(&["unpack", "out3.tar", "to.out"]), (Some(1), String::new(), all.clone()));
    let mut got = Vec::new();
    tree(&top.path("to.out"), "", &mut got);
    assert_eq!(got, [("/fine".to_string(), b"bad".to_vec())]);
    assert!(!top.path("out").exists());
    // Links that somebody put there are replaced or refused, and never followed.
    #[cfg(unix)]
    {
        std::fs::create_dir(top.path("linked")).expect("a directory");
        std::os::unix::fs::symlink("../victim", top.path("linked/fine")).expect("a link");
        std::os::unix::fs::symlink("..", top.path("linked/link")).expect("a link");
        std::fs::write(top.path("victim"), "safe").expect("a file");
        assert_eq!(run(&["unpack", "out.tar", "linked"]), (Some(2), String::new(), all + "varc: link/in: not a directory\n"));
        assert_eq!(std::fs::read(top.path("victim")).expect("a file"), b"safe");
        assert_eq!(std::fs::read(top.path("linked/fine")).expect("a file"), b"bad");
        assert!(!top.path("in").exists());
    }
}

/// What Windows takes for a way out of the directory is left out on every system.
#[test]
fn varc_leaves_out_names_that_lead_out_on_windows() {
    let top = TempDir::new("varc-names");
    let exe = top.path("varc");
    build("varc", &exe, &[]);
    std::fs::create_dir_all(top.path("deep/er/in")).expect("directories");
    let bad = [
        r"..\evil",
        r"..\..\evil",
        r"sub/..\..\..\evil",
        r"in\evil",
        r"\evil",
        r"\\localhost\C$\evil",
        "C:/evil",
        "C:evil",
        "a/../C:/evil",
    ];
    let names: Vec<&str> = bad.into_iter().chain(["12-30/fine"]).collect();
    let tar: Vec<u8> = names.iter().flat_map(|n| tar_entry(n)).chain([0; 1024]).collect();
    std::fs::write(top.path("deep/er/x.tar"), tar).expect("a file");
    std::fs::write(top.path("deep/er/x.zip"), zip_of(&names)).expect("a file");
    let left: String = bad.iter().map(|n| format!("varc: {n}: leads out of the directory, left out\n")).collect();
    for (file, to) in [("x.tar", "in"), ("x.zip", "in2"), ("x.zip", "in")] {
        let r = Command::new(&exe).args(["unpack", file, to]).current_dir(top.path("deep/er")).output().expect("start");
        assert_eq!((r.status.code(), &*String::from_utf8_lossy(&r.stderr)), (Some(1), &left[..]), "{file}");
    }
    let mut got = Vec::new();
    tree(&top.path("deep"), "", &mut got);
    let got: Vec<&str> = got.iter().map(|(n, _)| &n[..]).collect();
    let fine = ["/er/in", "/er/in/12-30", "/er/in/12-30/fine", "/er/in2", "/er/in2/12-30", "/er/in2/12-30/fine"];
    assert_eq!(got, [&["/er"], &fine[..], &["/er/x.tar", "/er/x.zip"]].concat());
    assert!(!top.path("evil").exists() && !Path::new("C:/evil").exists());
    // A junction needs no rights on Windows. A name goes neither through it nor in its place.
    #[cfg(windows)]
    {
        std::fs::create_dir(top.path("j")).expect("a directory");
        std::fs::create_dir(top.path("victim")).expect("a directory");
        let made = Command::new("cmd").args(["/c", "mklink", "/J", r"j\there", "victim"]).current_dir(&top.0).output().expect("start");
        assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
        for (name, status, said) in [
            (r"there\through", 1, "varc: there\\through: leads out of the directory, left out\n"),
            ("there/through", 2, "varc: there/through: not a directory\n"),
            ("there", 2, "varc: there: is a directory\n"),
        ] {
            std::fs::write(top.path("j.tar"), [&tar_entry(name)[..], &[0; 1024]].concat()).expect("a file");
            std::fs::write(top.path("j.zip"), zip_of(&[name])).expect("a file");
            for file in ["j.tar", "j.zip"] {
                let r = Command::new(&exe).args(["unpack", file, "j"]).current_dir(&top.0).output().expect("start");
                assert_eq!((r.status.code(), &*String::from_utf8_lossy(&r.stderr)), (Some(status), said), "{file}: {name}");
                assert_eq!(std::fs::read_dir(top.path("victim")).expect("a list").count(), 0, "{file}: {name}");
            }
        }
    }
}

/// What is there stays until something complete takes its place, and nothing that was begun is left behind.
#[test]
fn varc_replaces_only_with_what_is_complete() {
    let top = TempDir::new("varc-old");
    let exe = top.path("varc");
    build("varc", &exe, &[]);
    let run = |args: &[&str]| {
        let r = Command::new(&exe).args(args).current_dir(&top.0).output().expect("start");
        (r.status.code(), String::from_utf8_lossy(&r.stdout).into_owned(), String::from_utf8_lossy(&r.stderr).into_owned())
    };
    let files = |dir: &str| {
        let mut all = Vec::new();
        tree(&top.path(dir), "", &mut all);
        all
    };
    let write = |name: &str, s: &[u8]| std::fs::write(top.path(name), s).expect("a file");
    std::fs::create_dir(top.path("from")).expect("a directory");
    std::fs::create_dir(top.path("to")).expect("a directory");
    let text: Vec<u8> = (0..60_000u32).flat_map(|i| (i.wrapping_mul(i) / 7).to_le_bytes()).collect();
    write("from/one", b"one");
    write("from/two", &text);
    let whole = [("/one".to_string(), b"one".to_vec()), ("/two".to_string(), text.clone())];

    // The archive lies in the directory that is packed: neither the old one nor the new one is in it.
    for form in ["tar", "tar.gz", "zip"] {
        let (file, to) = (format!("from/x.{form}"), format!("in.{form}"));
        assert_eq!(run(&["pack", "from", &file]), (Some(0), String::new(), String::new()));
        let said = format!("varc: {file}: is the archive itself, not packed\n");
        assert_eq!(run(&["pack", "from", &file]), (Some(0), String::new(), said));
        assert_eq!(run(&["unpack", &file, &to]).0, Some(0));
        assert_eq!(files(&to), whole, "{form}");
        std::fs::rename(top.path(&file), top.path(&format!("x.{form}"))).expect("rename");
    }

    // One byte of `two` is another one, or the file ends in it.
    let zip = std::fs::read(top.path("x.zip")).expect("an archive");
    let mut wrong = zip.clone();
    let at = zip.len() - 30_000;
    wrong[at] ^= 1;
    write("wrong.zip", &wrong);
    let tar = std::fs::read(top.path("x.tar")).expect("an archive");
    write("wrong.tar", &tar[..100_000]);
    for form in ["zip", "tar"] {
        write("to/two", b"old");
        assert_eq!(run(&["unpack", &format!("wrong.{form}"), "to"]).0, Some(2), "{form}");
        assert_eq!(files("to"), [("/one".to_string(), b"one".to_vec()), ("/two".to_string(), b"old".to_vec())], "{form}");
    }

    // The checksum of these comes after the files: it is an error, but `two` has its name by then. docs/LIBRARY.md says so.
    for form in ["tar.gz", "tar.zst", "tar.lz4"] {
        assert_eq!(run(&["pack", "in.zip", &format!("y.{form}")]).0, Some(0));
        let mut bytes = std::fs::read(top.path(&format!("y.{form}"))).expect("an archive");
        // The last bytes are the checksum, but for gzip, where the length follows.
        let at = bytes.len() - if form == "tar.gz" { 8 } else { 4 };
        bytes[at] ^= 1;
        write(&format!("wrong.{form}"), &bytes);
        write("to/two", b"old");
        assert_eq!(run(&["unpack", &format!("wrong.{form}"), "to"]).0, Some(2), "{form}");
        assert_eq!(files("to"), whole, "{form}");
    }

    // What is to be packed is not there, is a file, or cannot be read: nothing is written.
    std::fs::create_dir(top.path("closed")).expect("a directory");
    write("closed/one", b"one");
    let mut sources = vec![("typo", "no such file or directory"), ("from/one", "not a directory")];
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(top.path("closed"), std::fs::Permissions::from_mode(0o000)).expect("the mode");
        if std::fs::read_dir(top.path("closed")).is_err() {
            sources.push(("closed", "permission denied"));
        } else {
            eprintln!("skipped: this user can read every directory");
        }
    }
    for (from, why) in &sources {
        for form in ["tar", "tar.gz", "tar.zst", "zip"] {
            let (old, new) = (format!("kept.{form}"), format!("none.{form}"));
            write(&old, b"old");
            for file in [&old, &new] {
                assert_eq!(run(&["pack", from, file]), (Some(2), String::new(), format!("varc: {from}: {why}\n")), "{form}");
            }
            assert_eq!(std::fs::read(top.path(&old)).expect("a file"), b"old", "{from}, {form}");
            assert!(!top.path(&new).exists());
        }
    }
    // Inside of a directory it is left out.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = |name: &str, mode| std::fs::set_permissions(top.path(name), std::fs::Permissions::from_mode(mode)).expect("the mode");
        if sources.len() == 3 {
            std::fs::create_dir_all(top.path("outer/closed")).expect("directories");
            write("outer/one", b"one");
            mode("outer/closed", 0o000);
            let said = "varc: outer/closed: permission denied\n".to_string();
            assert_eq!(run(&["pack", "outer", "outer.tar"]), (Some(1), String::new(), said));
            assert_eq!(run(&["list", "outer.tar"]).1.lines().count(), 2);
            mode("outer/closed", 0o755);
        }
        mode("closed", 0o755);
    }

    // A name that is that of the directory itself, which is a link here.
    #[cfg(unix)]
    for name in [".", "a/.."] {
        std::fs::create_dir_all(top.path("real/a")).expect("a directory");
        std::os::unix::fs::symlink("real", top.path("link")).expect("a link");
        write("self.tar", &[&tar_entry(name)[..], &[0; 1024]].concat());
        assert_eq!(run(&["unpack", "self.tar", "link"]), (Some(2), String::new(), format!("varc: {name}: is a directory\n")));
        assert!(std::fs::symlink_metadata(top.path("link")).expect("a link").is_symlink());
        assert_eq!(files("real"), [("/a".to_string(), Vec::new())]);
        std::fs::remove_file(top.path("link")).expect("a link");
    }

    // Linux has files that cannot be read: how fast the network is that has no wire. An archive without them is none.
    let odd = "/sys/class/net/lo";
    if std::fs::File::open(format!("{odd}/speed")).is_ok() && std::fs::read(format!("{odd}/speed")).is_err() {
        for form in ["tar", "tar.zst", "zip"] {
            let file = format!("old.{form}");
            write(&file, b"old");
            let (status, _, said) = run(&["pack", odd, &file]);
            assert_eq!(status, Some(2), "{form}: {said}");
            assert!(said.ends_with(&format!("varc: {file}: not written, invalid argument\n")), "{form}: {said}");
            assert_eq!(std::fs::read(top.path(&file)).expect("a file"), b"old", "{form}");
            assert_eq!(run(&["pack", odd, &format!("new.{form}")]).0, Some(2));
            assert!(!top.path(&format!("new.{form}")).exists());
        }
    } else {
        eprintln!("skipped: there is no file here that opens and cannot be read");
    }
    let left: Vec<_> = files(".").into_iter().map(|f| f.0).filter(|n| n.contains(".part")).collect();
    assert!(left.is_empty(), "{left:?}");
}
