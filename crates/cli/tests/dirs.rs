//! `std/dir.vow`: what is below an open directory, whatever somebody else puts there.

mod outside;

use outside::*;

fn dirs() -> &'static Program {
    program("crates/cli/tests/dirs/dirs.vow")
}

/// What the program says about each of the lines: only the answers.
fn said(target: Target, dir: &Dir, at: &str, lines: &[&str]) -> Vec<String> {
    let ran = dirs().run(target, &[at], (lines.join("\n") + "\n").as_bytes(), &dir.0);
    assert_eq!(ran.status, Some(0), "{target:?}: {}", String::from_utf8_lossy(&ran.stderr));
    let text = ran.text().to_owned();
    let all: Vec<&str> = text.lines().collect();
    assert_eq!(all.len(), lines.len(), "{target:?}: {text}");
    all.iter().zip(lines).map(|(a, line)| a.strip_prefix(&format!("{line}: ")).unwrap_or_else(|| panic!("{a}")).to_owned()).collect()
}

/// Each line with its answer.
fn check(target: Target, dir: &Dir, at: &str, cases: &[(&str, &str)]) {
    let lines: Vec<&str> = cases.iter().map(|c| c.0).collect();
    let said = said(target, dir, at, &lines);
    // The WASI of Node lists no directory on Windows.
    let no_lists = cfg!(windows) && target == Target::Wasi;
    let wants = cases.iter().map(|(line, want)| if no_lists && line.starts_with("list|") { NOT_THERE } else { *want });
    let wrong: Vec<String> = said
        .iter()
        .zip(&lines)
        .zip(wants)
        .filter(|((got, _), want)| *got != want)
        .map(|((got, line), want)| format!("{line}: {got} and not {want}"))
        .collect();
    assert!(wrong.is_empty(), "{target:?}: {wrong:#?}");
}

const NOT_FOUND: &str = "2";
#[cfg(unix)]
const DENIED: &str = "13";
const EXISTS: &str = "17";
const NOT_DIRECTORY: &str = "20";
const IS_DIRECTORY: &str = "21";
const INVALID: &str = "22";
const NOT_THERE: &str = "38";
const NOT_EMPTY: &str = "39";

/// Every target runs, also after one that failed: a system that only CI has shows all its differences at once.
#[test]
fn files_and_directories_below_one() {
    let failed: Vec<Target> = WITH_WASI.into_iter().filter(|target| std::panic::catch_unwind(|| below_one(*target)).is_err()).collect();
    assert!(failed.is_empty(), "{failed:?}");
}

fn below_one(target: Target) {
    let dir = Dir::new("dirs");
    std::fs::create_dir(dir.path("top")).expect("a directory");
    std::fs::write(dir.path("out"), "out").expect("a file");
    check(
        target,
        &dir,
        "top",
        &[
            ("list|.", ""),
            ("about|.", "directory"),
            ("read|a", NOT_FOUND),
            ("read|a/b", NOT_FOUND),
            ("write|a/b/x|one", "ok"),
            ("list|a/b", "x,"),
            ("about|a/b/x", "3"),
            ("about|a/b", "directory"),
            ("write|a/b/x|two!", "ok"),
            ("read|a/b/x", "two!"),
            ("read|./a//b/../b/x", "two!"),
            ("new|a/b/x|three", EXISTS),
            ("new|a/b/y|three", "ok"),
            ("create|a/b/y", EXISTS),
            ("create|a/b/z", "ok"),
            ("drop|a/b/w", "ok"),
            ("list|a/b", "x,y,z,"),
            ("place|a/b/y|a/b/x", EXISTS),
            ("place|a/b/y|y", "ok"),
            ("rename|y|a/b/x", "ok"),
            ("read|a/b/x", "three"),
            ("place|none|other", NOT_FOUND),
            ("make|a/b", "ok"),
            ("make|m/n/o", "ok"),
            ("make|.", "ok"),
            ("make|a/b/x/c", NOT_DIRECTORY),
            ("write|a/b/x/c|no", NOT_DIRECTORY),
            ("read|a/b", IS_DIRECTORY),
            ("read|.", IS_DIRECTORY),
            ("write|.|no", IS_DIRECTORY),
            ("remove_dir|m/n", NOT_EMPTY),
            ("remove_dir|m/n/o", "ok"),
            ("remove_dir|a/b/x", NOT_DIRECTORY),
            ("remove_dir|.", INVALID),
            ("remove|a/b/z", "ok"),
            ("remove|a/b/z", NOT_FOUND),
            ("list|a/b", "x,"),
            // Nothing of this is a path in the directory.
            ("read|../out", INVALID),
            ("read|a/../../out", INVALID),
            ("write|/out|no", INVALID),
            ("rename|a/b/x|../in", INVALID),
            ("read|", INVALID),
            ("read|a\\b", INVALID),
            ("enter|a", "ok"),
            ("read|b/x", "three"),
            ("read|../out", INVALID),
            ("rename_new|top/a/b/x|top/x", "ok"),
            ("rename_new|top/x|out", EXISTS),
        ],
    );
    assert_eq!(std::fs::read(dir.path("out")).expect("a file"), b"out");
    assert_eq!(std::fs::read(dir.path("top/x")).expect("a file"), b"three");
    // WASI does not say that it is on Windows.
    if cfg!(windows) && target != Target::Wasi {
        check(target, &dir, "top", &[("rename_new|top\\x|.\\top\\w", "ok"), ("read|w", "three")]);
    }
}

/// Names of files in the making are not given, moved or written to, and other files that are called nearly so are files like all others.
#[test]
fn names_of_files_in_the_making() {
    for target in WITH_WASI {
        let dir = Dir::new("dir-names");
        std::fs::create_dir_all(dir.path("top/d")).expect("a directory");
        let mut cases: Vec<(String, &str)> = Vec::new();
        let kept = [
            ".vow-0.part",
            ".vow-0.new",
            ".VOW-12.Part",
            "d/.vow-77.pArt",
            "d/../.vow-0.new/.",
            ".vow-0.part.",
            ".vow-0.part. .",
            ".vow-0.part::$DATA",
            "d/.vow-0.part/",
            // What Windows can call one, too.
            "VOW-12~1.PAR",
            "d/vo3a9f~1.par",
            "Vow-1~10.Par",
        ];
        for name in kept {
            for (line, want) in [
                ("write|N|x", INVALID),
                ("new|N|x", "draft 22"),
                ("drop|N", "draft 22"),
                ("create|N", INVALID),
                ("append|N", INVALID),
                ("remove|N", NOT_FOUND),
                ("rename|N|d/x", INVALID),
                ("rename|d|N", INVALID),
                ("place|d|N", INVALID),
                ("place|N|d/x", INVALID),
                ("make|N", INVALID),
                ("write|N/x|x", INVALID),
                ("rename_new|top/d|top/N", INVALID),
                ("rename_new|top/N|top/x", INVALID),
                ("read|N", NOT_FOUND),
            ] {
                // `rename` of the system takes no `.` at the end of a path.
                let want = if line.starts_with("rename_new") && name.ends_with("/.") { NOT_FOUND } else { want };
                cases.push((line.replace('N', name), want));
            }
        }
        cases.push(("list|.".into(), "d,"));
        for name in [
            ".vow-0.par",
            ".vow.part",
            "vow-0.part",
            "x.vow-0.part",
            ".vow-0.partx",
            ".vow-new",
            ".part",
            "vow-12.par",
            "vow~1.txt",
            "avow-1~1.par",
        ] {
            cases.push((format!("write|{name}|{name}"), "ok"));
            cases.push((format!("read|{name}"), name));
            cases.push((format!("remove|{name}"), "ok"));
        }
        let mut cases: Vec<(&str, &str)> = cases.iter().map(|(line, want)| (&**line, *want)).collect();
        if cfg!(windows) {
            // What is no name there has an error of its own.
            cases.retain(|(line, _)| {
                !(line.starts_with("read") || line.starts_with("remove|")) || !(line.contains(':') || line.contains("part."))
            });
        }
        check(target, &dir, "top", &cases);
        // Somebody else puts another file in the place of the one that is made: it is not taken for it, and stays. Windows can refuse that for a file that is open.
        let swaps: &[_] = if cfg!(unix) { &[("swap|v|top/theirs", "2 theirs"), ("swap drop|v|top/theirs", "gone theirs")] } else { &[] };
        for &(line, want) in swaps {
            check(
                target,
                &dir,
                "top",
                &[
                    ("write|v|old", "ok"),
                    ("write|theirs|theirs", "ok"),
                    (line, want),
                    ("list|.", "d,v,"),
                    ("read|v", "old"),
                    ("remove|v", "ok"),
                ],
            );
        }
        // One that is there can be read, and is in the way of nobody.
        std::fs::write(dir.path("top/.vow-0.part"), "left").expect("a file");
        check(
            target,
            &dir,
            "top",
            &[
                ("write|x|y", "ok"),
                ("read|.vow-0.part", "left"),
                ("list|.", ".vow-0.part,d,x,"),
                ("remove|.vow-0.part", "ok"),
                ("list|.", "d,x,"),
            ],
        );
        if cfg!(unix) {
            check(target, &dir, "top", &[("removed|x", "ok 2"), ("read|x", "y"), ("list|.", "d,x,")]);
        }
    }
}

/// A file that replaces another one has its permissions, its group and its access list, and is for nobody else while it is made.
#[cfg(unix)]
#[test]
fn a_file_that_is_replaced_keeps_its_permissions() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Dir::new("dir-modes");
    let mode = |name: &str| dir.path(name).metadata().expect("metadata").permissions().mode() & 0o7777;
    let set = |name: &str, mode: u32| std::fs::set_permissions(dir.path(name), std::fs::Permissions::from_mode(mode)).expect("mode");
    std::fs::create_dir(dir.path("top")).expect("a directory");
    std::fs::write(dir.path("usual"), "").expect("a file");
    let usual = mode("usual");
    for target in WITH_WASI {
        for old in [0o600, 0o640, 0o644, 0o666, 0o755, 0o444, 0o6755] {
            for line in ["write|x|new", "late|x|top/none|top/none|top/none"] {
                let _ = std::fs::remove_file(dir.path("top/x"));
                std::fs::write(dir.path("top/x"), "old").expect("a file");
                set("top/x", old);
                check(target, &dir, "top", &[(line, "ok")]);
                // WASI has no permissions.
                if target != Target::Wasi {
                    assert_eq!(mode("top/x"), old & 0o777, "{target:?}: {line} {old:o}");
                }
            }
        }
        // A link that is replaced says nothing about the new file, and a name that is free neither.
        std::fs::remove_file(dir.path("top/x")).expect("remove");
        set("usual", 0o600);
        std::os::unix::fs::symlink("../usual", dir.path("top/x")).expect("a link");
        check(target, &dir, "top", &[("write|x|new", "ok"), ("write|y|new", "ok")]);
        assert_eq!((mode("top/x"), mode("top/y"), mode("usual")), (usual, usual, 0o600), "{target:?}");
    }
}

/// What comes out of an archive has the permissions of its entry, whatever was there.
#[cfg(unix)]
#[test]
fn a_file_of_an_archive_has_the_permissions_of_its_entry() {
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    let dir = Dir::new("dir-unpacked");
    let mode = |name: &str| dir.path(name).metadata().expect("metadata").permissions().mode() & 0o7777;
    std::fs::create_dir(dir.path("top")).expect("a directory");
    std::fs::OpenOptions::new().write(true).create_new(true).mode(0o777).open(dir.path("usual")).expect("a file");
    let mask = 0o777 & !mode("usual");
    for target in TARGETS {
        for old in [0o600, 0o644, 0o666, 0o755] {
            for entry in [0o600, 0o640, 0o644, 0o755] {
                for how in ["unpack", "unpack path"] {
                    let x = dir.path("top/x");
                    let _ = std::fs::remove_file(&x);
                    std::fs::write(&x, "old").expect("a file");
                    std::fs::set_permissions(&x, std::fs::Permissions::from_mode(old)).expect("mode");
                    check(target, &dir, "top", &[(&format!("{how}|x|{entry}"), "ok"), ("read|x", "out")]);
                    assert_eq!(mode("top/x"), entry & !mask, "{target:?}: {how} {entry:o} over {old:o}");
                }
            }
        }
    }
}

/// The group of the file, if this user is in a second one, and on Linux a list of which the group has less than the permissions say.
#[cfg(target_os = "linux")]
#[test]
fn a_file_that_is_replaced_keeps_its_group_and_its_list() {
    use std::os::unix::fs::{chown, MetadataExt};
    let dir = Dir::new("dir-rights");
    std::fs::create_dir(dir.path("top")).expect("a directory");
    let x = dir.path("top/x");
    std::fs::write(&x, "old").expect("a file");
    let first = x.metadata().expect("metadata").gid();
    let groups = String::from_utf8(std::process::Command::new("id").arg("-G").output().expect("id").stdout).expect("numbers");
    if let Some(other) = groups.split_whitespace().map(|g| g.parse::<u32>().expect("a number")).find(|g| *g != first) {
        chown(&x, None, Some(other)).expect("a group of this user");
        let before = x.metadata().expect("metadata").mode();
        // It has them before there is anything in it.
        let made = format!("ok {} {other} none", before & 0o777);
        check(Target::Native, &dir, "top", &[("write|x|new", "ok"), ("watch|x|new", &made)]);
        let m = x.metadata().expect("metadata");
        assert_eq!((m.gid(), m.mode()), (other, before));
    }
    let group = x.metadata().expect("metadata").gid();
    extern "C" {
        fn setxattr(path: *const i8, name: *const i8, value: *const u8, size: usize, flags: i32) -> i32;
        fn getxattr(path: *const i8, name: *const i8, value: *mut u8, size: usize) -> isize;
    }
    let path = std::ffi::CString::new(x.to_str().expect("text")).expect("a path");
    let name = c"system.posix_acl_access";
    let entries: [(u16, u16, u32); 5] = [(1, 6, u32::MAX), (2, 4, 65534), (4, 0, u32::MAX), (16, 4, u32::MAX), (32, 0, u32::MAX)];
    let entry = |(tag, may, who): (u16, u16, u32)| [&tag.to_le_bytes()[..], &may.to_le_bytes(), &who.to_le_bytes()].concat();
    let list = [2u32.to_le_bytes().to_vec(), entries.into_iter().flat_map(entry).collect()].concat();
    let give = |path: &std::ffi::CStr, name: &std::ffi::CStr, list: &[u8]| {
        // SAFETY: both names end with a zero byte, and the list has as many bytes as it says.
        let r = unsafe { setxattr(path.as_ptr().cast(), name.as_ptr().cast(), list.as_ptr(), list.len(), 0) };
        assert_eq!(r, 0, "{}", std::io::Error::last_os_error());
    };
    // The list that the directory has for new files is not for one that replaces a file without it.
    std::fs::set_permissions(&x, std::os::unix::fs::PermissionsExt::from_mode(0o640)).expect("mode");
    let top = std::ffi::CString::new(dir.path("top").to_str().expect("text")).expect("a path");
    give(&top, c"system.posix_acl_default", &list);
    check(Target::Native, &dir, "top", &[("watch|x|new", &format!("ok {} {group} none", 0o640))]);
    give(&path, name, &list);
    check(Target::Native, &dir, "top", &[("watch|x|new", &format!("ok {} {group} list", 0o640))]);
    check(Target::Native, &dir, "top", &[("write|x|newer", "ok"), ("read|x", "newer")]);
    let mut now = vec![0; 1024];
    // SAFETY: as above, and `now` has as many bytes as it says.
    let n = unsafe { getxattr(path.as_ptr().cast(), name.as_ptr().cast(), now.as_mut_ptr(), now.len()) };
    now.truncate(usize::try_from(n).unwrap_or(0));
    assert_eq!(now, list);
}

/// A group that this user cannot give to a file: nobody may do more with the new one than with the old one. It needs `sudo` without a password, which the machines
/// of CI have.
#[cfg(target_os = "linux")]
#[test]
fn a_file_of_a_group_that_cannot_be_kept() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let sudo = |args: &[&str]| std::process::Command::new("sudo").arg("-n").args(args).output().is_ok_and(|o| o.status.success());
    let dir = Dir::new("dir-group");
    if dir.0.metadata().expect("metadata").uid() == 0 || !sudo(&["true"]) {
        println!("NOT RUN: a_file_of_a_group_that_cannot_be_kept needs a user who is not root, and sudo without a password");
        return;
    }
    std::fs::create_dir(dir.path("top")).expect("a directory");
    let x = dir.path("top/x");
    for (old, new) in [(0o604, 0o600), (0o644, 0o604), (0o640, 0o600), (0o666, 0o606), (0o646, 0o604), (0o600, 0o600)] {
        let _ = std::fs::remove_file(&x);
        std::fs::write(&x, "old").expect("a file");
        std::fs::set_permissions(&x, PermissionsExt::from_mode(old)).expect("mode");
        assert!(sudo(&["chgrp", "0", x.to_str().expect("text")]));
        check(Target::Native, &dir, "top", &[("write|x|new", "ok")]);
        assert_eq!(x.metadata().expect("metadata").mode() & 0o7777, new, "{old:o}");
    }
}

/// On Windows only the list keeps others from a file, and the one that the directory gives can let everybody read it. A file whose list cannot be read is not replaced.
#[cfg(windows)]
#[test]
fn a_file_whose_list_cannot_be_read_stays() {
    let dir = Dir::new("dir-unread");
    std::fs::create_dir(dir.path("top")).expect("a directory");
    let x = dir.path("top/x");
    let (x_name, top_name) = (x.to_str().expect("text").to_owned(), dir.path("top").to_str().expect("text").to_owned());
    let icacls = |args: &[&str]| {
        let out = std::process::Command::new("icacls").args(args).output().expect("start");
        assert!(out.status.success(), "{args:?}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let user = std::env::var("USERNAME").expect("a user");
    icacls(&[&top_name, "/grant", "*S-1-1-0:(OI)(CI)R"]);
    std::fs::write(&x, "old").expect("a file");
    icacls(&[&x_name, "/inheritance:r", "/grant:r", &format!("{user}:(W,D)")]);
    let before = icacls(&[&x_name]);
    for target in [Target::Native, Target::Plain] {
        let got = said(target, &dir, "top", &["write|x|new", "list|."]);
        assert!(got[0] != "ok" && got[1] == "x,", "{target:?}: {got:?}");
        assert_eq!(icacls(&[&x_name]), before, "{target:?}");
    }
    icacls(&[&x_name, "/grant", &format!("{user}:F")]);
    assert_eq!(std::fs::read(&x).expect("a file"), b"old");
    // One that can be read is replaced, and nobody else gets anything from the directory.
    check(Target::Native, &dir, "top", &[("write|x|new", "ok"), ("read|x", "new")]);
    assert!(!icacls(&[&x_name]).contains("(I)"));
}

/// No link is followed below the directory, wherever it stands and whatever it leads to; what only names it is about the link itself.
#[cfg(unix)]
#[test]
fn links_below_a_directory() {
    use std::os::unix::fs::symlink;
    for target in WITH_WASI {
        let dir = Dir::new("dir-links");
        std::fs::create_dir_all(dir.path("top/real")).expect("a directory");
        std::fs::create_dir(dir.path("else")).expect("a directory");
        std::fs::write(dir.path("else/x"), "secret").expect("a file");
        std::fs::write(dir.path("top/real/x"), "mine").expect("a file");
        for (to, at) in [("../else", "out"), ("real", "in"), ("../else/x", "file"), ("nowhere", "gone"), ("loop", "loop")] {
            symlink(to, dir.path("top").join(at)).expect("a link");
        }
        let lines: Vec<String> = [
            "read|out/x",
            "write|out/x|no",
            "write|out/y|no",
            "new|out/y|no",
            "create|out/y",
            "append|out/x",
            "list|out",
            "make|out/d",
            "make|out",
            "remove|out/x",
            "remove_dir|out",
            "rename|out/x|x",
            "rename|real/x|out/y",
            "place|real/x|out/y",
            "about|out/x",
            "enter|out",
            "read|in/x",
            "write|in/y|no",
            "read|file",
            "append|file",
            "read|gone",
            "append|gone",
            "create|gone",
            "read|loop",
            "write|loop/x|no",
            "read|real/../out/x",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        let lines: Vec<&str> = lines.iter().map(|s| &**s).collect();
        for (line, got) in lines.iter().zip(said(target, &dir, "top", &lines)) {
            // The size of a file is a number, too.
            let good =
                if line.starts_with("about") { got == NOT_DIRECTORY } else { got.parse::<i64>().is_ok() || got.starts_with("draft ") };
            assert!(good, "{target:?}: {line}: {got}");
        }
        assert_eq!(std::fs::read(dir.path("else/x")).expect("a file"), b"secret");
        assert_eq!(std::fs::read_dir(dir.path("else")).expect("a list").count(), 1);
        assert!(!dir.path("top/nowhere").exists() && !dir.path("top/real/y").exists());
        check(
            target,
            &dir,
            "top",
            &[
                ("about|out", "link"),
                ("about|gone", "link"),
                ("list|.", "file,gone,in,loop,out,real,"),
                ("list|out", NOT_DIRECTORY),
                ("list|gone", NOT_DIRECTORY),
                ("rename|gone|real/gone", "ok"),
                ("remove|real/gone", "ok"),
                // Written over is the link and not the file.
                ("write|file|new", "ok"),
                ("read|file", "new"),
                ("remove|loop", "ok"),
                ("remove|out", "ok"),
                ("list|.", "file,in,real,"),
            ],
        );
        assert_eq!(std::fs::read(dir.path("else/x")).expect("a file"), b"secret");
        // The path of the directory itself is the program's own: links in it lead on.
        symlink("top", dir.path("other")).expect("a link");
        check(target, &dir, "other", &[("read|real/x", "mine"), ("enter|real", "ok"), ("read|x", "mine")]);
    }
}

/// A directory stays the one that was opened, and a draft ends where it began. `node:wasi` keeps the path of an open directory and not the directory, so
/// it is left out here, and so is Node outside of Linux.
#[cfg(unix)]
#[test]
fn a_directory_that_is_replaced() {
    let node: &[Target] = if cfg!(target_os = "linux") { &[Target::Wasm] } else { &[] };
    for &target in [Target::Native, Target::Plain].iter().chain(node) {
        let dir = Dir::new("dir-late");
        for (name, late, there) in [("a", "late", false), ("b", "late", true), ("c", "late new", false), ("d", "late new", true)] {
            std::fs::create_dir_all(dir.path(&format!("top/{name}"))).expect("a directory");
            if there {
                std::fs::write(dir.path(&format!("top/{name}/x")), "old").expect("a file");
            }
            std::fs::create_dir(dir.path(&format!("victim-{name}"))).expect("a directory");
            std::os::unix::fs::symlink(format!("../victim-{name}"), dir.path(&format!("link-{name}"))).expect("a link");
            let line = format!("{late}|{name}/x|top/{name}|top/{name}-was|link-{name}");
            let kept = !there || late == "late";
            check(target, &dir, "top", &[(&line, if kept { "ok" } else { EXISTS })]);
            assert!(dir.path(&format!("top/{name}")).is_symlink(), "{target:?}: {line}");
            assert_eq!(std::fs::read_dir(dir.path(&format!("victim-{name}"))).expect("a list").count(), 0, "{target:?}: {line}");
            let names: Vec<_> = std::fs::read_dir(dir.path(&format!("top/{name}-was")))
                .expect("a list")
                .map(|e| e.expect("an entry").file_name())
                .collect();
            assert_eq!(names, ["x"], "{target:?}: {line}");
            assert_eq!(std::fs::read(dir.path(&format!("top/{name}-was/x"))).expect("a file"), if kept { &b"late"[..] } else { b"old" });
        }
    }
}

/// Puts a link to `victim` in the place of the directory `at` and takes it away again, until `f` is done.
#[cfg(unix)]
fn while_swapped(dir: &Dir, at: &str, f: impl FnOnce()) {
    use std::sync::atomic::{AtomicBool, Ordering};
    let (at, away, link) = (dir.path(at), dir.path("away"), dir.path("link"));
    std::os::unix::fs::symlink(dir.path("victim"), &link).expect("a link");
    let over = AtomicBool::new(false);
    struct Over<'a>(&'a AtomicBool);
    impl Drop for Over<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::SeqCst);
        }
    }
    std::thread::scope(|s| {
        s.spawn(|| {
            while !over.load(Ordering::SeqCst) {
                // The program may have made a new directory there in the meantime: then this round changes nothing.
                if std::fs::rename(&at, &away).is_ok() {
                    let there = std::fs::rename(&link, &at).is_ok();
                    std::thread::yield_now();
                    if there {
                        std::fs::rename(&at, &link).expect("the link");
                    }
                    if std::fs::rename(&away, &at).is_err() {
                        std::fs::remove_dir_all(&away).expect("the directory");
                    }
                }
            }
        });
        let _over = Over(&over);
        f();
    });
}

/// Another process puts a link in the place of a directory again and again, and nothing arrives where that leads.
#[cfg(unix)]
#[test]
fn a_link_that_comes_and_goes() {
    let dir = Dir::new("dir-race");
    std::fs::create_dir_all(dir.path("top/a/b")).expect("a directory");
    std::fs::create_dir_all(dir.path("victim/b")).expect("a directory");
    while_swapped(&dir, "top/a", || {
        // Either thread can stand still for a while: until some files were written and some refused.
        let (mut tried, mut done) = (0, 0);
        for round in 0..1000 {
            let ran = dirs().run(Target::Native, &["top", "2000"], b"", &dir.0);
            tried += 2000;
            done += ran.text().trim().parse::<i64>().expect("a number");
            if 10 <= round && 0 < done && done < tried {
                return;
            }
        }
        panic!("{done} of {tried} files were written");
    });
    assert_eq!(std::fs::read_dir(dir.path("victim/b")).expect("a list").count(), 0);
    assert_eq!(std::fs::read_dir(dir.path("victim")).expect("a list").count(), 1);
}

/// The same with the files of an archive.
#[cfg(unix)]
#[test]
fn an_archive_and_a_link_that_comes_and_goes() {
    let dir = Dir::new("archive-race");
    std::fs::create_dir_all(dir.path("from/a/b")).expect("a directory");
    for i in 0..400 {
        std::fs::write(dir.path(&format!("from/a/b/{i}")), "text").expect("a file");
    }
    std::fs::create_dir_all(dir.path("victim/b")).expect("a directory");
    std::fs::create_dir_all(dir.path("to/a/b")).expect("a directory");
    let varc = program("examples/tools/varc/varc.vow");
    let ran = varc.run(Target::Native, &["pack", "from", "x.tar"], b"", &dir.0);
    assert_eq!(ran.status, Some(0), "{ran:?}");
    while_swapped(&dir, "to/a", || {
        for _ in 0..20 {
            varc.run(Target::Native, &["unpack", "x.tar", "to"], b"", &dir.0);
        }
    });
    assert_eq!(std::fs::read_dir(dir.path("victim/b")).expect("a list").count(), 0);
    assert_eq!(std::fs::read_dir(dir.path("victim")).expect("a list").count(), 1);
}

/// A pipe in the directory holds nobody up, and a directory that may be passed through but not be read is gone through.
#[cfg(unix)]
#[test]
fn what_is_no_file_and_what_cannot_be_read() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Dir::new("dir-odd");
    std::fs::create_dir_all(dir.path("top/dark")).expect("a directory");
    std::fs::write(dir.path("top/dark/x"), "seen").expect("a file");
    assert!(std::process::Command::new("mkfifo").arg(dir.path("top/pipe")).status().expect("mkfifo").success());
    std::fs::set_permissions(dir.path("top/dark"), std::fs::Permissions::from_mode(0o300)).expect("mode");
    for target in WITH_WASI {
        check(target, &dir, "top", &[("read|pipe", INVALID)]);
        // Linux, and macOS for a native program, open it as a directory to pass through, for which WASI and the host of a page on macOS have no word.
        let passes = cfg!(target_os = "linux") && target != Target::Wasi;
        if passes || cfg!(target_os = "macos") && matches!(target, Target::Native | Target::Plain) {
            check(target, &dir, "top", &[("write|dark/y|new", "ok"), ("read|dark/x", "seen")]);
            // Root may read every directory.
            if std::fs::read_dir(dir.path("top/dark")).is_err() {
                check(target, &dir, "top", &[("list|dark", DENIED)]);
            }
        }
    }
    std::fs::set_permissions(dir.path("top/dark"), std::fs::Permissions::from_mode(0o700)).expect("mode");
}

/// `dir.read_link_name` says what stands in a link, of a name in an open directory.
#[cfg(unix)]
#[test]
fn where_a_link_leads() {
    let dir = Dir::new("dir-leads");
    std::fs::create_dir_all(dir.path("top/in")).expect("a directory");
    std::fs::write(dir.path("top/in/f"), "seen").expect("a file");
    std::os::unix::fs::symlink("../there/\u{e9}", dir.path("top/in/l")).expect("a link");
    for target in WITH_WASI {
        check(target, &dir, "top", &[("leads|in/l", "../there/\u{e9}"), ("leads|in/f", INVALID), ("leads|in/none", NOT_FOUND)]);
    }
}

/// A page takes a link to a file of its directory for that file, also by way of another link, and none that leads out of it.
#[cfg(unix)]
#[test]
fn links_in_the_directory_of_a_page() {
    use std::os::unix::fs::symlink;
    let dir = Dir::new("page");
    std::fs::create_dir_all(dir.path("page/..1")).expect("a directory");
    std::fs::create_dir(dir.path("page/more")).expect("a directory");
    std::fs::write(dir.path("secret"), "secret").expect("a file");
    std::fs::write(dir.path("page/..1/index.html"), "<title>t</title><div id=\"app\"></div>").expect("a file");
    std::fs::write(dir.path("page/..1/a.js"), "a").expect("a file");
    for (to, at) in [
        ("..1", "page/..data"),
        ("..data/index.html", "page/index.html"),
        ("..data/a.js", "page/a.js"),
        ("more", "page/folder"),
        ("page", "other"),
        // The directory itself is one more directory.
        (".", "page/self"),
        ("../page", "page/again"),
    ] {
        symlink(to, dir.path(at)).expect("a link");
    }
    let site = |at: &str| program("crates/cli/tests/dirs/site.vow").run(Target::Native, &[at], b"", &dir.0).text().to_owned();
    assert_eq!(site("page"), "a.js: a\n");
    // Names that Windows would take for a way out are names like all others here.
    for odd in ["c:x.js", "x\\y.js"] {
        std::fs::write(dir.path("page").join(odd), "odd").expect("a file");
        assert_eq!(site("page"), if odd.starts_with('c') { "a.js: a\nc:x.js: odd\n" } else { "a.js: a\nx\\y.js: odd\n" });
        std::fs::remove_file(dir.path("page").join(odd)).expect("remove");
        // Also behind a link, in a directory with such a name.
        std::fs::create_dir(dir.path("page/more").join(odd)).expect("a directory");
        std::fs::write(dir.path("page/more").join(odd).join(odd), "behind").expect("a file");
        symlink(format!("more/{odd}/{odd}"), dir.path("page/z.js")).expect("a link");
        symlink(format!("more/{odd}"), dir.path("page/y")).expect("a link");
        assert_eq!(site("page"), "a.js: a\nz.js: behind\n", "{odd}");
        for link in ["z.js", "y"] {
            std::fs::remove_file(dir.path("page").join(link)).expect("remove");
        }
    }
    assert_eq!(site("other"), "a.js: a\n");
    assert_eq!(site("nothing"), "There is no index.html made by `vow build --target web`.\n");
    symlink("nowhere", dir.path("page/b.js")).expect("a link");
    assert_eq!(site("page"), "b.js: no such file or directory\n");
    for to in ["../secret", "../page-2", "..data/../../secret"] {
        std::fs::write(dir.path("page-2"), "beside").expect("a file");
        std::fs::remove_file(dir.path("page/b.js")).expect("remove");
        symlink(to, dir.path("page/b.js")).expect("a link");
        assert_eq!(site("page"), "b.js is a link that leads out of the directory\n", "{to}");
    }
}
