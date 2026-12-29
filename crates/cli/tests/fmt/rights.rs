//! Who may read a file is the same after `vow fmt`, `vow lint --fix` or `vow add` changed it: owner, group, access list, permissions and attributes.
use super::*;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::process::Command;
use std::time::Duration;
use vow_cli::replace::{create, rewrite, Ready};

const BEFORE: &str = "proc main()->i64{let x=1;let y=2;y}\n";

/// Each command that changes a file, and the file.
const COMMANDS: [(&[&str], &str); 4] = [
    (&["fmt", "a.vow"], "a.vow"),
    (&["lint", "a.vow", "--fix"], "a.vow"),
    (&["add", "other", "--path", "../other"], "vow.pkg"),
    (&["add", "other", "--path", "../other"], "vow.lock"),
];

/// A package `p`, and `other`, for the command.
fn start(top: &TempDir) -> PathBuf {
    let dir = top.path("p");
    for (p, name) in [(&dir, "p"), (&top.path("other"), "other")] {
        std::fs::create_dir_all(p).expect("a directory");
        std::fs::write(p.join("vow.pkg"), format!("package {name}\nversion 0.1.0\n")).expect("a file");
    }
    std::fs::write(dir.join("a.vow"), BEFORE).expect("a file");
    dir
}

fn run(dir: &Path, args: &[&str]) -> Out {
    run_cmd(Command::new(vow_bin()).args(args).current_dir(dir), Duration::from_secs(60))
}

fn mode(path: &Path, mode: u32) {
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).expect("permissions");
}

fn names(dir: &Path) -> Vec<String> {
    let entries = std::fs::read_dir(dir).expect("a directory");
    let mut names: Vec<String> = entries.map(|e| e.expect("an entry").file_name().into_string().expect("text")).collect();
    names.retain(|n| n != ".vow-cache");
    names.sort();
    names
}

/// Runs each command on a file that `make` prepares, and looks at the file with `rights` before and after.
fn kept<R: PartialEq + std::fmt::Debug>(
    tag: &str,
    prepare: impl Fn(&Path) + Sync,
    make: impl Fn(&Path) + Sync,
    rights: impl Fn(&Path) -> R + Sync,
) {
    let one = |(args, file): (&[&str], &str)| {
        let top = TempDir::new(tag);
        let dir = start(&top);
        prepare(&dir);
        let f = dir.join(file);
        if args[0] == "add" {
            assert_eq!(run(&dir, &["fetch"]).status, Some(0));
        }
        make(&f);
        let (text, before, all) = (read(&f), rights(&f), names(&dir));
        let o = run(&dir, args);
        assert_eq!(o.status, Some(0), "{args:?}: {}", o.stderr);
        assert_ne!(read(&f), text, "{args:?} changes {file}");
        assert_eq!(rights(&f), before, "{args:?}: {file}");
        assert_eq!(names(&dir), all, "{args:?}");
    };
    std::thread::scope(|scope| {
        for command in COMMANDS {
            let one = &one;
            scope.spawn(move || one(command));
        }
    });
}

#[test]
fn a_changed_file_keeps_its_permissions() {
    for bits in [0o600, 0o664, 0o6755] {
        kept("fmt-mode", |_| {}, |f| mode(f, bits), |f| f.metadata().expect("metadata").mode());
    }
}

/// The directory would let it be replaced, but whoever made it read-only wants it as it is.
#[test]
fn a_read_only_file_stays() {
    let top = TempDir::new("fmt-read-only");
    let dir = start(&top);
    let f = dir.join("a.vow");
    mode(&f, 0o444);
    // Whoever may write everything can write this one.
    if std::fs::OpenOptions::new().append(true).open(&f).is_ok() {
        return;
    }
    for args in [&["fmt", "a.vow"][..], &["fmt", "--light", "a.vow"], &["lint", "a.vow", "--fix"]] {
        let o = run(&dir, args);
        assert!(o.status == Some(2) && o.stderr.contains("cannot write a.vow"), "{args:?}: {}", o.stderr);
        assert_eq!(std::fs::read_to_string(&f).expect("it reads"), BEFORE, "{args:?}");
    }
    // To look at it is no change.
    assert_eq!(run(&dir, &["fmt", "--check", "a.vow"]).status, Some(1));
}

/// A file of another group that this user is in, if there is one.
#[test]
fn a_changed_file_keeps_its_group() {
    let groups = Command::new("id").arg("-G").output().expect("id").stdout;
    let own = std::env::temp_dir().metadata().expect("metadata").gid();
    let of = |f: &Path| f.metadata().expect("metadata").gid();
    let top = TempDir::new("fmt-group");
    std::fs::write(top.path("x"), "").expect("a file");
    let first = of(&top.path("x"));
    let groups = String::from_utf8(groups).expect("numbers");
    let Some(other) = groups.split_whitespace().map(|g| g.parse::<u32>().expect("a number")).find(|g| *g != first && *g != own) else {
        eprintln!("not run: this user has one group");
        return;
    };
    let make = |f: &Path| {
        std::os::unix::fs::chown(f, None, Some(other)).expect("a group of this user");
        mode(f, 0o640);
    };
    kept("fmt-group", |_| {}, make, |f| (of(f), f.metadata().expect("metadata").mode()));
}

/// A file with the text of somebody else, one that changed since it was read, and one that is there under the name in the meantime.
#[test]
fn a_file_that_changed_stays() {
    let top = TempDir::new("fmt-changed");
    let f = top.path("a");
    std::fs::write(&f, "theirs").expect("a file");
    assert!(rewrite(&f, b"mine", b"new").is_err());
    assert_eq!((read(&f), names(&top.0)), ("theirs".into(), vec!["a".into()]));
    let new = Ready::new(&f, b"theirs", b"new").expect("ready");
    std::fs::write(&f, "their next").expect("a file");
    assert!(new.place().is_err());
    let new = Ready::new(&f, b"their next", b"new").expect("ready");
    std::fs::write(top.path("b"), "their next").expect("a file");
    std::fs::rename(top.path("b"), &f).expect("rename");
    assert!(new.place().is_err());
    assert_eq!((read(&f), names(&top.0)), ("their next".into(), vec!["a".into()]));
    // One that is not placed leaves nothing.
    drop(Ready::new(&f, b"their next", b"new").expect("ready"));
    assert_eq!(names(&top.0), ["a"]);
}

/// With a limit for the size of files the command says so, and leaves the file and nothing else.
#[test]
fn a_write_that_fails_leaves_nothing() {
    let top = TempDir::new("fmt-limit");
    let dir = start(&top);
    let long = format!("proc main() {{ {} }}\n", "print_line(1);let x = 1;".repeat(400));
    std::fs::write(dir.join("a.vow"), &long).expect("a file");
    let all = names(&dir);
    for args in ["fmt a.vow", "lint a.vow --fix --no-cache"] {
        let mut sh = Command::new("sh");
        // Blocks of 512 bytes, or of 1024.
        sh.args(["-c", &format!("ulimit -f 2; exec '{}' {args}", vow_bin())]).current_dir(&dir).env("VOW_NO_CACHE", "1");
        let o = run_cmd(&mut sh, Duration::from_secs(60));
        assert_eq!(o.status, Some(2), "{args}: {}{}", o.stdout, o.stderr);
        assert!(o.stderr.contains("cannot write a.vow"), "{args}: {}", o.stderr);
        assert_eq!((read(&dir.join("a.vow")), names(&dir)), (long.clone(), all.clone()), "{args}");
    }
}

/// A file of somebody else that everybody may write stays theirs, and what cannot stay as it is is not changed. It needs `sudo` without a password, which
/// the machines of CI have.
#[test]
fn a_file_of_somebody_else() {
    let sudo = |args: &[&str]| {
        let quiet = std::process::Stdio::null;
        Command::new("sudo").arg("-n").args(args).stdout(quiet()).stderr(quiet()).status().is_ok_and(|s| s.success())
    };
    let top = TempDir::new("fmt-other");
    if top.0.metadata().expect("metadata").uid() == 0 || !sudo(&["true"]) {
        println!("NOT RUN: a_file_of_somebody_else needs a user who is not root, and sudo without a password");
        return;
    }
    let dir = start(&top);
    let f = dir.join("a.vow");
    for (bits, changes) in [("666", true), ("646", true), ("644", false), ("4777", false), ("2777", false)] {
        let _ = std::fs::remove_file(&f);
        std::fs::write(&f, BEFORE).expect("a file");
        assert!(sudo(&["chown", "0:0", s(&f)]) && sudo(&["chmod", bits, s(&f)]));
        let look = || {
            let m = f.metadata().expect("metadata");
            (m.ino(), m.uid(), m.gid(), format!("{:o}", m.mode() & 0o7777))
        };
        let (before, all) = (look(), names(&dir));
        let o = run(&dir, &["fmt", "a.vow"]);
        assert_eq!(o.status, Some(if changes { 0 } else { 2 }), "{bits}: {}", o.stderr);
        // One that only its owner may write is not even tried.
        let why = if bits == "644" { "denied" } else { "owner, access rights and attributes" };
        assert_eq!(o.stderr.contains(why), !changes, "{bits}: {}", o.stderr);
        assert_eq!(read(&f) == BEFORE, !changes, "{bits}");
        assert_eq!((look(), names(&dir)), (before, all), "{bits}");
    }
}

#[cfg(target_os = "linux")]
mod linux {
    use super::*;
    use std::ffi::{c_char, c_int, c_void, CString};

    extern "C" {
        fn setxattr(path: *const c_char, name: *const c_char, value: *const c_void, size: usize, flags: c_int) -> c_int;
        fn getxattr(path: *const c_char, name: *const c_char, value: *mut c_void, size: usize) -> isize;
        fn removexattr(path: *const c_char, name: *const c_char) -> c_int;
    }

    /// Watches a directory: the answer says which names were made in it until then.
    pub fn names_made_in(dir: &Path) -> impl FnOnce() -> Vec<String> {
        use std::io::Read;
        use std::os::fd::FromRawFd;
        extern "C" {
            fn inotify_init1(flags: i32) -> i32;
            fn inotify_add_watch(watch: i32, path: *const std::ffi::c_char, what: u32) -> i32;
        }
        let path = CString::new(s(dir)).expect("a path");
        // SAFETY: the path ends with a zero byte, and the number is that of a file that nobody else has. 2048: it does not wait. 256: a name is made.
        let mut watch = unsafe {
            let watch = inotify_init1(2048);
            assert!(0 <= watch && 0 <= inotify_add_watch(watch, path.as_ptr(), 256));
            std::fs::File::from_raw_fd(watch)
        };
        move || {
            let mut all = vec![0; 65536];
            let n = watch.read(&mut all).unwrap_or(0);
            let (mut names, mut at) = (Vec::new(), 0);
            while at < n {
                // Four numbers, of which the last is the length of the name with the zeros behind it.
                let long = u32::from_ne_bytes(all[at + 12..at + 16].try_into().expect("four bytes")) as usize;
                names.push(String::from_utf8_lossy(&all[at + 16..at + 16 + long]).trim_end_matches('\0').to_owned());
                at += 16 + long;
            }
            names
        }
    }

    const LIST: &str = "system.posix_acl_access";
    const GIVEN: &str = "system.posix_acl_default";

    fn c(text: &str) -> CString {
        CString::new(text).expect("no zero byte")
    }

    fn set(path: &Path, name: &str, value: &[u8]) {
        // SAFETY: both names end with a zero byte, and `value` has as many bytes as it says.
        let r = unsafe { setxattr(c(s(path)).as_ptr(), c(name).as_ptr(), value.as_ptr().cast(), value.len(), 0) };
        assert_eq!(r, 0, "{name}: {}", std::io::Error::last_os_error());
    }

    fn get(path: &Path, name: &str) -> Option<Vec<u8>> {
        let mut value = vec![0; 65536];
        // SAFETY: as above.
        let n = unsafe { getxattr(c(s(path)).as_ptr(), c(name).as_ptr(), value.as_mut_ptr().cast(), value.len()) };
        value.truncate(usize::try_from(n).ok()?);
        Some(value)
    }

    /// `user::OWN, user:65534:r--, group::GROUP, mask::r--, other::---`: with `group` 0 the bits of the group in the mode say more than it may do.
    fn list(own: u16, group: u16) -> Vec<u8> {
        let all = u32::MAX;
        let entries = [(1, own, all), (2, 4, 65534), (4, group, all), (16, 4, all), (32, 0, all)];
        let entry = |(tag, may, who): (u16, u16, u32)| [&tag.to_le_bytes()[..], &may.to_le_bytes(), &who.to_le_bytes()].concat();
        [2u32.to_le_bytes().to_vec(), entries.into_iter().flat_map(entry).collect()].concat()
    }

    fn rights(path: &Path) -> (u32, u32, u32, Option<Vec<u8>>, Option<Vec<u8>>) {
        let m = path.metadata().expect("metadata");
        (m.uid(), m.gid(), m.mode() & 0o7777, get(path, LIST), get(path, "user.note"))
    }

    #[test]
    fn a_changed_file_keeps_its_list_and_its_attributes() {
        let no_list = |f: &Path| {
            // SAFETY: both names end with a zero byte.
            unsafe { removexattr(c(s(f)).as_ptr(), c(LIST).as_ptr()) };
        };
        // Without and with a directory that gives every new file a list.
        for inherits in [false, true] {
            let prepare = |dir: &Path| {
                if inherits {
                    set(dir, GIVEN, &list(7, 4));
                }
            };
            let make = |own: Option<u16>| {
                move |f: &Path| {
                    set(f, "user.note", b"\0of\xFFmine");
                    no_list(f);
                    mode(f, 0o640);
                    if let Some(own) = own {
                        set(f, LIST, &list(own, 0));
                    }
                }
            };
            kept("fmt-list", prepare, make(None), rights);
            kept("fmt-list", prepare, make(Some(6)), rights);
        }
        // A list that lets its owner only read, and an attribute, which only somebody who may write can set. The commands leave such a file alone.
        let top = TempDir::new("fmt-list");
        let f = top.path("a.vow");
        std::fs::write(&f, BEFORE).expect("a file");
        set(&f, "user.note", b"mine");
        set(&f, LIST, &list(4, 0));
        let before = rights(&f);
        rewrite(&f, BEFORE.as_bytes(), b"new").expect("it is replaced");
        assert_eq!((read(&f).as_str(), rights(&f)), ("new", before));
    }

    /// The new file is for its owner alone until it has the list of the old one, and it has that before there is anything in it.
    #[test]
    fn an_unfinished_file_is_not_for_others() {
        use std::sync::atomic::{AtomicBool, Ordering};
        let top = TempDir::new("fmt-early");
        set(&top.0, GIVEN, &list(7, 4));
        let f = top.path("a");
        let old = "one\n".repeat(100_000);
        std::fs::write(&f, &old).expect("a file");
        set(&f, LIST, &list(6, 0));
        let want = rights(&f);
        let look = |name: &str| {
            let new = top.path(name);
            // It can be gone, or get its list between the two questions.
            let (list, m) = (get(&new, LIST), new.metadata());
            if let (Ok(m), Some(list)) = (m, list) {
                assert!(m.mode() & 0o077 == 0 || Some(&list) == want.3.as_ref() || get(&new, LIST) == want.3, "{:o} {list:?}", m.mode());
            }
        };
        let over = AtomicBool::new(false);
        /// The other thread ends also when this one fails, or nobody would hear of it.
        struct Ends<'a>(&'a AtomicBool);
        impl Drop for Ends<'_> {
            fn drop(&mut self) {
                self.0.store(true, Ordering::SeqCst);
            }
        }
        std::thread::scope(|scope| {
            let ends = Ends(&over);
            let watch = scope.spawn(|| {
                while !over.load(Ordering::SeqCst) {
                    names(&top.0).iter().filter(|n| *n != "a").for_each(|n| look(n));
                }
            });
            let mut now = old;
            for round in 0..20 {
                let next = format!("{round}\n{now}");
                let new = Ready::new(&f, now.as_bytes(), next.as_bytes()).expect("ready");
                let beside = names(&top.0).into_iter().find(|n| n != "a").expect("the new file");
                assert_eq!(rights(&top.path(&beside)), want, "complete, and not in its place yet");
                new.place().expect("place");
                now = next;
            }
            drop(ends);
            watch.join().expect("nobody else could read it");
        });
        assert_eq!((rights(&f), names(&top.0)), (want, vec!["a".into()]));
    }
}

/// The access lists of macOS, of the file and of the directory, and an attribute.
#[cfg(target_os = "macos")]
#[test]
fn a_changed_file_keeps_its_list_and_its_attributes() {
    let system = |program: &str, args: &[&str]| {
        let out = Command::new(program).args(args).output().expect("start");
        assert!(out.status.success(), "{program} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    // The mode and the entries of the list, without the name.
    let rights = |f: &Path| {
        let shown = system("ls", &["-le", s(f)]);
        let mut lines = shown.lines();
        let first = lines.next().expect("a line").split_whitespace().take(4).collect::<Vec<_>>().join(" ");
        ([vec![first], lines.map(String::from).collect()].concat(), system("xattr", &["-p", "user.note", s(f)]))
    };
    for inherits in [false, true] {
        for own in [false, true] {
            let prepare = |dir: &Path| {
                if inherits {
                    system("chmod", &["+a", "everyone allow read,file_inherit", s(dir)]);
                }
            };
            let make = |f: &Path| {
                system("chmod", &["-N", s(f)]);
                system("chmod", &["640", s(f)]);
                system("xattr", &["-w", "user.note", "mine", s(f)]);
                if own {
                    system("chmod", &["+a", "nobody allow read", s(f)]);
                    system("chmod", &["+a", "nobody deny write", s(f)]);
                }
                assert_eq!(rights(f).0.len(), if own { 3 } else { 1 });
            };
            kept("fmt-list", prepare, make, rights);
        }
    }
}

/// A `vow.lock` that was not there is made like the others, so what a kill leaves has one name.
#[test]
fn a_new_lock() {
    let top = TempDir::new("fmt-lock");
    let dir = start(&top);
    #[cfg(target_os = "linux")]
    let made = linux::names_made_in(&dir);
    let o = run(&dir, &["add", "other", "--path", "../other"]);
    assert_eq!(o.status, Some(0), "{}", o.stderr);
    #[cfg(target_os = "linux")]
    {
        let made = made();
        let made: Vec<&String> = made.iter().filter(|n| ![".vow-cache", "vow.lock"].contains(&n.as_str())).collect();
        assert_eq!(made.len(), 2, "{made:?}");
        assert!(made.iter().all(|n| n.starts_with(".vow-") && n.ends_with(".tmp")), "{made:?}");
    }
    assert_eq!(names(&dir), ["a.vow", "vow.lock", "vow.pkg"]);
    assert_eq!(dir.join("vow.lock").metadata().expect("metadata").mode() & 0o7777, 0o644);
    // One that is there stays.
    assert!(create(&dir.join("vow.lock"), b"other").is_err());
    assert!(read(&dir.join("vow.lock")).contains("other"));
    assert_eq!(names(&dir), ["a.vow", "vow.lock", "vow.pkg"]);
}

/// A file that comes to be there while a new one is written stays.
#[test]
fn a_file_that_appears_is_not_replaced() {
    let top = TempDir::new("fmt-appears");
    let f = top.path("new");
    let bytes = vec![b'x'; 8_000_000];
    std::thread::scope(|scope| {
        let theirs = scope.spawn(|| {
            for _ in 0..20_000 {
                if !names(&top.0).is_empty() {
                    return std::fs::OpenOptions::new().write(true).create_new(true).open(&f).is_ok();
                }
                std::thread::sleep(Duration::from_micros(200));
            }
            false
        });
        let ours = create(&f, &bytes);
        let theirs = theirs.join().expect("a thread");
        assert!(theirs && ours.is_err(), "theirs: {theirs}, ours: {ours:?}");
    });
    assert_eq!((std::fs::read(&f).expect("a file"), names(&top.0)), (Vec::new(), vec!["new".to_string()]));
}

/// A file of somebody else, which can only be written over, is cut off when that fails half way: `vow lint --fix` says so, and where the whole new text is.
#[cfg(target_os = "linux")]
#[test]
fn a_file_that_is_written_half() {
    extern "C" {
        fn prlimit(pid: i32, resource: i32, new: *const [u64; 2], old: *mut [u64; 2]) -> i32;
    }
    const FILE_SIZE: i32 = 1;
    let sudo = |args: &[&str]| Command::new("sudo").arg("-n").args(args).output().is_ok_and(|o| o.status.success());
    let top = TempDir::new("fmt-half");
    if top.0.metadata().expect("metadata").uid() == 0 || !sudo(&["true"]) {
        println!("NOT RUN: a_file_that_is_written_half needs a user who is not root, and sudo without a password");
        return;
    }
    let dir = start(&top);
    // The limit comes when the new text of `a.vow` is complete, and before that of the others is. They are shorter than it, and `a.vow` is longer.
    let long = format!("{}{BEFORE}", "// a line\n".repeat(200));
    let (f, others) = (dir.join("a.vow"), ["b.vow", "c.vow", "d.vow", "e.vow", "f.vow", "g.vow", "h.vow", "i.vow"]);
    let mut half = false;
    for _ in 0..50 {
        for name in names(&dir).iter().filter(|n| n.ends_with(".tmp") || n.ends_with(".vow")) {
            std::fs::remove_file(dir.join(name)).expect("to remove it");
        }
        std::fs::write(&f, &long).expect("a file");
        others.iter().for_each(|name| std::fs::write(dir.join(name), BEFORE).expect("a file"));
        mode(&f, 0o666);
        assert!(sudo(&["chown", "0:0", s(&f)]));
        let mut command = Command::new(vow_bin());
        command.args(["lint", "--fix", "a.vow"]).args(others).current_dir(&dir).stdout(std::process::Stdio::null());
        let mut child = command.stderr(std::process::Stdio::piped()).spawn().expect("start");
        let mut limited = false;
        while child.try_wait().expect("a child").is_none() {
            let is_whole = |n: &String| n.ends_with(".tmp") && dir.join(n).metadata().is_ok_and(|m| 1000 < m.len());
            if !limited && names(&dir).iter().any(is_whole) {
                // SAFETY: the limit is there to be read, and the old one is not asked for. The child was not waited for, so this is its number.
                unsafe { prlimit(child.id() as i32, FILE_SIZE, &[100, 100], std::ptr::null_mut()) };
                limited = true;
            }
        }
        // Not a file: the limit would be for that, too.
        let out = child.wait_with_output().expect("what it said");
        let (status, err) = (out.status.code(), String::from_utf8_lossy(&out.stderr));
        if f.metadata().expect("the file").len() != 100 {
            // The limit came too late or too early.
            assert!(status == Some(0) || read(&f) == long && err.contains("nothing was changed"), "{status:?}: {err}");
            continue;
        }
        let all = names(&dir);
        let whole = all.iter().find(|n| n.ends_with(".tmp")).unwrap_or_else(|| panic!("{all:?}: {err}"));
        assert!(err.contains("it is incomplete now, and the whole new content is in") && err.contains(whole.as_str()), "{err}");
        assert!(status == Some(2) && !err.contains("nothing was changed"), "{status:?}: {err}");
        assert!(read(&dir.join(whole)).starts_with(&read(&f)) && long.len() / 2 < read(&dir.join(whole)).len());
        half = true;
        break;
    }
    assert!(half, "the limit never came between the two");
}
