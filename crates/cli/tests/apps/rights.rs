//! Who may read a file is the same after a tool changed it: its access list, its owner and its group, its permissions, and its other attributes.
use super::*;

const PATCH: &str = "--- f\n+++ f\n@@ -1 +1 @@\n-a = 1\n+a = 2\n";
/// The tools that write a file again, each with what makes `a = 2` of the `a = 1` in `f`.
const TOOLS: [(&str, &[&str], &str); 4] = [
    ("vsed", &["-i", "s/1/2/", "f"], ""),
    ("vreplace", &["1", "2", "f"], ""),
    ("vtoml", &["set", "f", "a", "2"], ""),
    ("vdiff", &["--apply"], PATCH),
];

/// Builds the tools at the same time, and runs `test` with each of them.
fn with_tools(top: &TempDir, test: impl Fn(&str, &Path, &[&str], &str) + Sync) {
    std::thread::scope(|scope| {
        for (tool, args, input) in TOOLS {
            let (exe, test) = (top.path(&format!("{tool}.exe")), &test);
            scope.spawn(move || {
                build(tool, &exe, &[]);
                test(tool, &exe, args, input);
            });
        }
    });
}

fn names(dir: &Path) -> Vec<String> {
    let entries = std::fs::read_dir(dir).expect("a directory");
    let mut names: Vec<String> = entries.map(|e| e.expect("an entry").file_name().into_string().expect("text")).collect();
    names.sort();
    names
}

fn text(file: &Path) -> String {
    std::fs::read_to_string(file).expect("a text")
}

/// What a command of the system prints. It has to work.
#[cfg(not(target_os = "linux"))]
fn system(program: &str, args: &[&str]) -> String {
    let out = Command::new(program).args(args).output().expect("start");
    assert!(out.status.success(), "{program} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[cfg(target_os = "linux")]
mod linux {
    use super::*;
    use std::ffi::{c_char, c_int, c_void, CString};
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    extern "C" {
        fn setxattr(path: *const c_char, name: *const c_char, value: *const c_void, size: usize, flags: c_int) -> c_int;
        fn getxattr(path: *const c_char, name: *const c_char, value: *mut c_void, size: usize) -> isize;
        fn removexattr(path: *const c_char, name: *const c_char) -> c_int;
    }

    const LIST: &str = "system.posix_acl_access";

    fn c(text: &str) -> CString {
        CString::new(text).expect("no zero byte")
    }

    fn set(path: &Path, name: &str, value: &[u8]) {
        let r = unsafe { setxattr(c(s(path)).as_ptr(), c(name).as_ptr(), value.as_ptr().cast(), value.len(), 0) };
        assert_eq!(r, 0, "{name}: {}", std::io::Error::last_os_error());
    }

    fn get(path: &Path, name: &str) -> Option<Vec<u8>> {
        let mut value = vec![0; 65536];
        let n = unsafe { getxattr(c(s(path)).as_ptr(), c(name).as_ptr(), value.as_mut_ptr().cast(), value.len()) };
        value.truncate(usize::try_from(n).ok()?);
        Some(value)
    }

    fn mode(path: &Path, mode: u32) {
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).expect("permissions");
    }

    /// `user::rw-, user:65534:r--, group::GROUP, mask::r--, other::---`: with `group` 0 the bits of the group in the mode say more than it may do.
    fn list(own: u16, group: u16) -> Vec<u8> {
        let all = u32::MAX;
        let entries = [(1, own, all), (2, 4, 65534), (4, group, all), (16, 4, all), (32, 0, all)];
        let entry = |(tag, may, who): (u16, u16, u32)| [&tag.to_le_bytes()[..], &may.to_le_bytes(), &who.to_le_bytes()].concat();
        [2u32.to_le_bytes().to_vec(), entries.into_iter().flat_map(entry).collect()].concat()
    }

    /// Owner, group, mode, access list and an attribute.
    fn rights(path: &Path) -> (u32, u32, u32, Option<Vec<u8>>, Option<Vec<u8>>) {
        let m = path.metadata().expect("metadata");
        (m.uid(), m.gid(), m.mode() & 0o7777, get(path, LIST), get(path, "user.note"))
    }

    #[test]
    fn a_changed_file_keeps_its_rights() {
        let (top, files) = place("rights");
        with_tools(&top, |tool, exe, args, input| {
            let dir = files.join(tool);
            std::fs::create_dir(&dir).expect("a directory");
            let f = dir.join("f");
            let run = |args: &[&str]| say(&mut Command::new(exe), args, input.as_bytes(), &dir);
            let fine = (String::from(if tool == "vdiff" { "patching file f\n" } else { "" }), String::new(), Some(0));
            // Without and with a directory that gives every new file a list.
            for inherits in [false, true] {
                if inherits {
                    set(&dir, "system.posix_acl_default", &list(7, 4));
                }
                for (bits, own) in [(0o600, true), (0o640, false), (0o664, false), (0o6755, false), (0o444, false)] {
                    let _ = std::fs::remove_file(&f);
                    std::fs::write(&f, "a = 1\n").expect("a file");
                    set(&f, "user.note", b"\0of\xFFmine");
                    let _ = unsafe { removexattr(c(s(&f)).as_ptr(), c(LIST).as_ptr()) };
                    mode(&f, bits);
                    if own {
                        set(&f, LIST, &list(6, 0));
                    }
                    let before = rights(&f);
                    assert_eq!(before.3.is_some(), own, "{tool}");
                    assert_eq!(run(args), fine, "{tool} {bits:o}");
                    assert_eq!(text(&f), "a = 2\n", "{tool}");
                    assert_eq!(rights(&f), before, "{tool} {bits:o}, the directory has a list: {inherits}");
                    assert_eq!(names(&dir), ["f"], "{tool}");
                }
            }
            // A list that lets its owner only read, and an attribute, which only somebody who may write can set.
            let _ = std::fs::remove_file(&f);
            std::fs::write(&f, "a = 1\n").expect("a file");
            set(&f, "user.note", b"mine");
            set(&f, LIST, &list(4, 0));
            let before = rights(&f);
            assert_eq!(run(args), fine, "{tool}: a list that lets nobody write");
            assert_eq!((rights(&f), text(&f)), (before, "a = 2\n".into()), "{tool}");
            if tool == "vsed" {
                std::fs::write(&f, "a = 1\n").unwrap_or_else(|_| {
                    mode(&f, 0o600);
                    std::fs::write(&f, "a = 1\n").expect("a file");
                });
                set(&f, LIST, &list(6, 0));
                let before = rights(&f);
                assert_eq!(run(&["-i.old", "s/1/2/", "f"]).2, Some(0));
                assert_eq!((rights(&f), rights(&dir.join("f.old"))), (before.clone(), before));
                assert_eq!((text(&f), text(&dir.join("f.old"))), ("a = 2\n".into(), "a = 1\n".into()));
            }
        });
    }

    /// While the new file is written nobody can read it who could not read the old one.
    #[test]
    fn an_unfinished_file_is_not_for_others() {
        let (top, dir) = place("rights_early");
        let exe = top.path("vsed");
        build("vsed", &exe, &[]);
        let f = dir.join("f");
        set(&dir, "system.posix_acl_default", &list(7, 4));
        std::fs::write(&f, "one line and another\n".repeat(300_000)).expect("a file");
        set(&f, LIST, &list(6, 0));
        let want = rights(&f);
        let mut child = Command::new(&exe).args(["-i", "s/one/1/", "f"]).current_dir(&dir).spawn().expect("start");
        let mut seen = 0;
        while child.try_wait().expect("a child").is_none() {
            for name in names(&dir).iter().filter(|n| n.starts_with("sed")) {
                let new = dir.join(name);
                // One look: the mode is read before and after the list, and it may have its name no more.
                let Ok(first) = new.metadata() else { continue };
                let has = get(&new, LIST);
                let Ok(last) = new.metadata() else { continue };
                if first.mode() == last.mode() {
                    assert!(first.mode() & 0o077 == 0 || has == want.3, "{:o} {has:?}", first.mode());
                    seen += 1;
                }
            }
        }
        assert!(child.wait().expect("the end").success());
        assert!(0 < seen, "it was never seen");
        assert_eq!(rights(&f), want);
    }
}

/// A file of somebody else that everybody may write stays theirs, and what cannot stay as it is is not changed. It needs `sudo` without a password, which
/// the machines of CI have.
#[cfg(unix)]
#[test]
fn a_file_of_somebody_else() {
    use std::os::unix::fs::MetadataExt;
    let sudo = |args: &[&str]| Command::new("sudo").arg("-n").args(args).stderr(Stdio::null()).status().is_ok_and(|s| s.success());
    let (top, files) = place("rights_other");
    let own = files.metadata().expect("metadata").uid();
    if own == 0 || !sudo(&["true"]) {
        assert!(own == 0 || std::env::var_os("CI").is_none(), "CI has to run this, with sudo");
        eprintln!("not run: it needs a user who is not root, and sudo");
        return;
    }
    with_tools(&top, |tool, exe, args, input| {
        let dir = files.join(tool);
        std::fs::create_dir(&dir).expect("a directory");
        let f = dir.join("f");
        let run = |args: &[&str]| say(&mut Command::new(exe), args, input.as_bytes(), &dir);
        for (mode, changes) in [("666", true), ("646", true), ("644", false), ("4777", false), ("2777", false)] {
            let _ = std::fs::remove_file(&f);
            std::fs::write(&f, "a = 1\n").expect("a file");
            assert!(sudo(&["chown", "0:0", s(&f)]) && sudo(&["chmod", mode, s(&f)]));
            let look = || {
                let m = f.metadata().expect("metadata");
                (m.ino(), m.uid(), m.gid(), format!("{:o}", m.mode() & 0o7777))
            };
            let before = look();
            assert_eq!((before.1, before.2, &before.3[..]), (0, 0, mode));
            let (_, err, status) = run(args);
            assert_eq!(status == Some(0), changes, "{tool} {mode}: {err}");
            assert_eq!(err.contains("owner, access rights and attributes"), !changes, "{tool} {mode}: {err}");
            assert_eq!(text(&f), if changes { "a = 2\n" } else { "a = 1\n" }, "{tool} {mode}");
            assert_eq!(look(), before, "{tool} {mode}");
            assert_eq!(names(&dir), ["f"], "{tool} {mode}");
        }
        if tool == "vsed" {
            assert!(sudo(&["chmod", "666", s(&f)]));
            let (_, err, status) = run(&["-i.old", "s/1/2/", "f"]);
            assert_eq!((status, &text(&f)[..]), (Some(4), "a = 1\n"), "{err}");
            assert!(err.contains("a copy of it cannot have its owner"), "{err}");
        }
    });
}

/// The access lists of macOS, of the file and of the directory, and an attribute.
#[cfg(target_os = "macos")]
#[test]
fn a_changed_file_keeps_its_rights() {
    let (top, files) = place("rights");
    with_tools(&top, |tool, exe, args, input| {
        let dir = files.join(tool);
        std::fs::create_dir(&dir).expect("a directory");
        let f = dir.join("f");
        // The mode and the entries of the list, without the name.
        let rights = || {
            let shown = system("ls", &["-le", s(&f)]);
            let mut lines = shown.lines();
            let first = lines.next().expect("a line").split_whitespace().take(4).collect::<Vec<_>>().join(" ");
            // A `@` says that there are attributes, and hides that there is a list.
            [vec![first], lines.map(String::from).collect()].concat()
        };
        for inherits in [false, true] {
            if inherits {
                system("chmod", &["+a", "everyone allow read,file_inherit", s(&dir)]);
            }
            for own in [false, true] {
                let _ = std::fs::remove_file(&f);
                std::fs::write(&f, "a = 1\n").expect("a file");
                system("chmod", &["-N", s(&f)]);
                system("chmod", &["640", s(&f)]);
                system("xattr", &["-w", "user.note", "mine", s(&f)]);
                if own {
                    system("chmod", &["+a", "nobody allow read", s(&f)]);
                    system("chmod", &["+a", "nobody deny write", s(&f)]);
                }
                let before = rights();
                assert_eq!(before.len(), if own { 3 } else { 1 }, "{before:?}");
                let (_, err, status) = say(&mut Command::new(exe), args, input.as_bytes(), &dir);
                assert_eq!((status, &err[..]), (Some(0), ""), "{tool}");
                assert_eq!(text(&f), "a = 2\n", "{tool}");
                assert_eq!(rights(), before, "{tool}, the directory has a list: {inherits}");
                assert_eq!(system("xattr", &["-p", "user.note", s(&f)]), "mine\n", "{tool}");
                assert_eq!(names(&dir), ["f"], "{tool}");
            }
        }
    });
}

/// The DACL on Windows: one that the directory gave, and one of the file's own in a directory that everybody may read.
#[cfg(windows)]
#[test]
fn a_changed_file_keeps_its_rights() {
    let top = TempDir::new("rights");
    with_tools(&top, |tool, exe, args, input| {
        let dir = top.path(tool);
        std::fs::create_dir(&dir).expect("a directory");
        system("icacls", &[s(&dir), "/grant", "*S-1-1-0:(OI)(CI)R"]);
        let f = dir.join("f");
        let user = std::env::var("USERNAME").expect("a user");
        for own in [false, true] {
            let _ = std::fs::remove_file(&f);
            std::fs::write(&f, "a = 1\n").expect("a file");
            if own {
                system("icacls", &[s(&f), "/inheritance:r", "/grant:r", &format!("{user}:F"), "/grant", "*S-1-5-32-546:RX"]);
            }
            let before = system("icacls", &[s(&f)]);
            assert_eq!(before.contains("(I)"), !own, "{before}");
            let (_, err, status) = say(&mut Command::new(exe), args, input.as_bytes(), &dir);
            assert_eq!((status, &err[..]), (Some(0), ""), "{tool}");
            assert_eq!(text(&f), "a = 2\n", "{tool}");
            assert_eq!(system("icacls", &[s(&f)]), before, "{tool}, a list of its own: {own}");
            assert_eq!(names(&dir), ["f"], "{tool}");
        }
    });
}
