//! What loading a program asks of the disk. In a browser there is none: there the files are those
//! that the page gave ([`put`]), below the directory `/`.
//!
//! [`record`] keeps the questions and the answers, and [`same_answers`] asks again. What loading makes of a program
//! depends on nothing else of the disk, so with the same answers it is the same program.
//!
//! **Which file is read.** A path that a project gives can lead anywhere: a link is as easy to put into a repository as a file. So the
//! readers here find out where a path leads, judge that, and open what they judged: [`read_itself`] follows no link, and one that comes
//! into the way meanwhile is an error. A link leads only to a file whose name ends in `.vow` ([`is_source`]), for a diagnostic shows lines of
//! what is read, also when it is no source. With [`ONLY_IN_VAR`] none of them reads outside of that directory.

use std::path::{Component, Path, PathBuf};

/// The directory that programs are read from, for a `vow` that `vow mcp` starts. The library and packages from git are not on this disk, or are
/// checked against `vow.lock`; everything else has to be in here.
pub const ONLY_IN_VAR: &str = "VOW_ONLY_IN";

fn only_in() -> Option<PathBuf> {
    std::env::var_os(ONLY_IN_VAR).filter(|v| !v.is_empty()).map(PathBuf::from)
}

fn outside_of(only: &Path) -> String {
    format!("it is outside of {}, the directory of this server: start `vow mcp` in a directory that has both", only.display())
}

/// Whether `path` names a disk or a machine that `only` is not on. Asking Windows for `\\host\share\a` tells that host who asks, so
/// this comes before any question to the disk.
pub fn on_another_disk(path: &Path, only: &Path) -> bool {
    let first = path.components().next();
    matches!(first, Some(Component::Prefix(_))) && first != only.components().next()
}

/// Why the file or directory `path` may not be looked at, when it may not. It is asked before the disk says whether the file is there.
pub fn refused(path: &Path) -> Option<String> {
    let only = only_in()?;
    if on_another_disk(path, &only) {
        return Some(outside_of(&only));
    }
    let mut plain = PathBuf::new();
    for c in std::env::current_dir().unwrap_or_default().join(path).components() {
        match c {
            Component::ParentDir => drop(plain.pop()),
            Component::CurDir => {}
            c => plain.push(c),
        }
    }
    // Links are followed when there is something to follow.
    let inside = canonicalize(path).unwrap_or(plain).starts_with(&only);
    (!inside).then(|| outside_of(&only))
}

/// Whether a link may lead to the file `whole`, which has no link in its path: its name ends in `.vow`. It can be anywhere, for sources are
/// laid out as links by many tools.
pub fn is_source(whole: &Path) -> bool {
    whole.extension().is_some_and(|e| e == "vow")
}

/// Why it is not read otherwise.
pub const NO_SOURCE: &str = "it is a link to a file whose name does not end in `.vow`";

/// The text of the file `name` of the package in the directory `dir`, `vow.pkg` or `vow.lock`: the path that it has without links, and what
/// is in it. It belongs to the package only if it is in its directory, whatever a link of this name leads to.
pub fn read_of_package(dir: &Path, name: &str) -> std::io::Result<String> {
    find_of_package(dir, name).map(|(_, text)| text)
}

/// The same with that path, for who writes to the file afterwards.
pub fn find_of_package(dir: &Path, name: &str) -> std::io::Result<(PathBuf, String)> {
    let path = dir.join(name);
    if let Some(why) = refused(&path) {
        return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied, why));
    }
    let whole = canonicalize(&path)?;
    if !whole.starts_with(canonicalize(dir)?) {
        return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied, "it is a link that leads out of its directory"));
    }
    let text = text(read_itself(&whole)?)?;
    Ok((whole, text))
}

fn text(bytes: Vec<u8>) -> std::io::Result<String> {
    String::from_utf8(bytes).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidData, "not valid UTF-8"))
}

/// [`read`] as text.
pub fn read_to_string(path: impl AsRef<Path>) -> std::io::Result<String> {
    text(read(path)?)
}

/// The most bytes a source file may have, for every command (LANGUAGE.md 4.1).
pub const MAX_SOURCE: usize = 16 << 20;

#[cfg(not(target_arch = "wasm32"))]
mod real {
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::fs::File;
    use std::io::{Error, ErrorKind, Read, Result};
    use std::path::{Path, PathBuf};

    use vow_core::sha256::sha256;

    use super::MAX_SOURCE;

    /// A question to the disk, with its answer. An error is its text, which is what a message shows of it.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Asked {
        /// The SHA-256 of what [`read`] gave.
        Read(PathBuf, std::result::Result<[u8; 32], String>),
        Canonical(PathBuf, std::result::Result<PathBuf, String>),
        IsEntry(PathBuf, bool),
        /// The SHA-256 that the package in this directory of fetched packages has.
        Package(PathBuf, String),
    }

    /// What was asked since [`record`], and where each question is in it. `None`: something that cannot be asked again.
    struct Record(Option<Vec<Asked>>, HashMap<(u8, PathBuf), usize>);

    thread_local! {
        static RECORD: RefCell<Option<Record>> = const { RefCell::new(None) };
    }

    /// From now on keeps what this thread asks.
    pub fn record() {
        RECORD.with(|r| *r.borrow_mut() = Some(Record(Some(Vec::new()), HashMap::new())));
    }

    /// Ends [`record`]. `None` when something was asked that cannot be asked again, such as what comes out of a pipe, or got
    /// two answers: what was loaded then is of no one state of the disk.
    pub fn recorded() -> Option<Vec<Asked>> {
        RECORD.with(|r| r.borrow_mut().take())?.0
    }

    /// Adds a question to the record, if there is one.
    pub fn asked(question: impl FnOnce() -> Asked) {
        RECORD.with(|r| {
            let mut r = r.borrow_mut();
            let Some(Record(kept, known)) = r.as_mut() else { return };
            let Some(all) = kept else { return };
            let q = question();
            let which = match &q {
                Asked::Read(p, _) => (0, p.clone()),
                Asked::Canonical(p, _) => (1, p.clone()),
                Asked::IsEntry(p, _) => (2, p.clone()),
                Asked::Package(p, _) => (3, p.clone()),
            };
            let at = *known.entry(which).or_insert(all.len());
            match all.get(at) {
                None => all.push(q),
                Some(first) if *first == q => {}
                Some(_) => *kept = None,
            }
        });
    }

    /// What was asked cannot be asked again: there will be no record.
    pub fn not_again() {
        RECORD.with(|r| {
            if let Some(r) = r.borrow_mut().as_mut() {
                r.0 = None;
            }
        });
    }

    /// Whether the disk answers each of `asked` as it did then. `package` gives the SHA-256 of a fetched package.
    /// Nothing but regular files is read.
    pub fn same_answers(asked: &[Asked], package: impl Fn(&Path) -> Option<String>) -> bool {
        asked.iter().all(|q| match q {
            Asked::Read(p, then) => read_here(p).map(|b| sha256(&b)).map_err(|e| e.to_string()) == *then,
            Asked::Canonical(p, then) => canonical(p).map_err(|e| e.to_string()) == *then,
            Asked::IsEntry(p, then) => is_entry_here(p) == *then,
            Asked::Package(p, then) => package(p).as_ref() == Some(then),
        })
    }

    /// What `ask` says about `path`. While another file takes the place of one, Windows refuses that one for a moment, or says that there is
    /// none, and is asked again.
    fn settled<T>(path: &Path, ask: impl Fn() -> Result<T>) -> Result<T> {
        let mut again = if cfg!(windows) { 20 } else { 0 };
        loop {
            match ask() {
                // A file that is closed to us says the same, and goes on to. One that is missing mostly is, and nobody waits for it.
                Err(e)
                    if again > 0
                        && (e.raw_os_error() == Some(super::REFUSED) || e.kind() == ErrorKind::NotFound && was_changed_now(path)) =>
                {
                    std::thread::sleep(std::time::Duration::from_millis(1))
                }
                said => return said,
            }
            again -= 1;
        }
    }

    /// Whether something in the directory of `path` got its name, or lost it, in the last second.
    fn was_changed_now(path: &Path) -> bool {
        let dir = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let changed = std::fs::metadata(dir).and_then(|m| m.modified());
        changed.is_ok_and(|then| then.elapsed().is_ok_and(|t| t < std::time::Duration::from_secs(1)))
    }

    #[cfg(not(windows))]
    use std::fs::canonicalize as canonical;

    /// The canonical path, `C:\a` and not `\\?\C:\a` where both mean the same: people read it, and editors send the first.
    #[cfg(windows)]
    fn canonical(path: impl AsRef<Path>) -> Result<PathBuf> {
        settled(path.as_ref(), || {
            let canon = std::fs::canonicalize(&path)?;
            if super::is_deleted(&canon) {
                return Err(Error::from_raw_os_error(super::REFUSED));
            }
            let plain = canon.to_str().and_then(super::without_marker).map(Into::into);
            Ok(plain.unwrap_or(canon))
        })
    }

    pub fn canonicalize(path: impl AsRef<Path>) -> Result<PathBuf> {
        let found = canonical(&path);
        asked(|| Asked::Canonical(path.as_ref().into(), found.as_ref().map_err(|e| e.to_string()).cloned()));
        found
    }

    fn answered(path: &Path, found: Result<Vec<u8>>) -> Result<Vec<u8>> {
        asked(|| Asked::Read(path.into(), found.as_ref().map(|b| sha256(b)).map_err(|e| e.to_string())));
        found
    }

    /// The bytes of a source file, wherever a link in its place leads, if that is a source. It is a regular file: a device may have no end, and
    /// a pipe nobody who writes to it.
    pub fn read(path: impl AsRef<Path>) -> Result<Vec<u8>> {
        answered(path.as_ref(), read_here(path.as_ref()))
    }

    /// [`read`] for a path that [`canonicalize`] gave and that was judged: what is read is what is at this very path. When a link came
    /// into it since, that is an error.
    pub fn read_itself(whole: impl AsRef<Path>) -> Result<Vec<u8>> {
        answered(whole.as_ref(), itself(whole.as_ref()))
    }

    fn read_here(path: &Path) -> Result<Vec<u8>> {
        let whole = canonical(path)?;
        if !super::is_source(&whole) && path.file_name().is_some_and(|name| leads_on(path, name, &whole)) {
            return Err(Error::new(ErrorKind::PermissionDenied, super::NO_SOURCE));
        }
        itself(&whole)
    }

    /// Whether a link is in the place of the file `path`, which has this `name` and is `whole`.
    fn leads_on(path: &Path, name: &std::ffi::OsStr, whole: &Path) -> bool {
        // What has the name that was asked for is no link. That is seen in the answer, for the disk can say something else when it is asked again.
        let Ok(dir) = directory_of(path) else { return false };
        if dir.join(name) == *whole {
            return false;
        }
        // The disks of these systems have a file under more names than one: with other capitals, with `é` as one sign or as two, or cut short.
        let other_name = cfg!(any(windows, target_vendor = "apple"))
            && whole.parent() == Some(&*dir)
            && settled(path, || std::fs::symlink_metadata(path)).is_ok_and(|m| !m.is_symlink());
        !other_name
    }

    fn directory_of(path: &Path) -> Result<PathBuf> {
        canonical(path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new(".")))
    }

    fn itself(whole: &Path) -> Result<Vec<u8>> {
        settled(whole, || at_once(whole))
    }

    fn at_once(whole: &Path) -> Result<Vec<u8>> {
        if let Some(only) = super::only_in().filter(|only| !whole.starts_with(only)) {
            return Err(Error::new(ErrorKind::PermissionDenied, super::outside_of(&only)));
        }
        let regular = |m: std::fs::Metadata| {
            let kind = m.file_type();
            // What is wrong with a directory, reading it says.
            if kind.is_file() || kind.is_dir() {
                Ok(())
            } else {
                Err(Error::other("not a regular file"))
            }
        };
        // Before it is opened, which does something to some devices, and then the file that was opened.
        regular(std::fs::symlink_metadata(whole)?)?;
        let file = super::exact::open(whole).map_err(|e| match canonical(whole) {
            Ok(now) if now == whole => e,
            _ => Error::other("its path changed while it was read"),
        })?;
        regular(file.metadata()?)?;
        bytes(file)
    }

    /// [`read`] for a path that the command line names, which can be a pipe or a device: `mkfifo a`, `/dev/stdin`, and `<(..)` of a shell. The
    /// last two are links, to what this process has open, and such links are only in directories of the system. A link in any other
    /// directory is one that a project can have.
    pub fn read_named(path: impl AsRef<Path>) -> Result<Vec<u8>> {
        let path = path.as_ref();
        let stream = |m: std::fs::Metadata| !m.is_file() && !m.is_dir() && !m.is_symlink();
        let of_system = || directory_of(path).is_ok_and(|dir| is_of_system(&dir));
        if super::only_in().is_some() || !(std::fs::symlink_metadata(path).is_ok_and(stream) || of_system()) {
            return read(path);
        }
        // What a pipe gives, it gives once.
        not_again();
        File::open(path).and_then(bytes)
    }

    /// Whether `dir`, a path without links, is a directory of the system that has what this process has open. On macOS that is `/dev/fd`: what
    /// is there looks like the file that is open, and no path leads to it.
    fn is_of_system(dir: &Path) -> bool {
        cfg!(unix) && (dir == Path::new("/dev") || dir == Path::new("/dev/fd") || dir.starts_with("/proc"))
    }

    fn bytes(file: File) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        file.take(MAX_SOURCE as u64 + 1).read_to_end(&mut out)?;
        if out.len() > MAX_SOURCE {
            return Err(Error::other(format!("a source file has at most {} MiB", MAX_SOURCE >> 20)));
        }
        Ok(out)
    }

    /// Whether `path` is there and is no directory. A link counts wherever it leads.
    pub fn is_entry(path: &Path) -> bool {
        let is = is_entry_here(path);
        asked(|| Asked::IsEntry(path.into(), is));
        is
    }

    fn is_entry_here(path: &Path) -> bool {
        settled(path, || path.symlink_metadata()).is_ok_and(|m| !m.is_dir())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[cfg(unix)]
        #[test]
        fn what_a_process_has_open_is_of_the_system() {
            let of_system = |dir: &str| is_of_system(Path::new(dir));
            assert!(of_system("/dev") && of_system("/dev/fd") && of_system("/proc/7/fd"));
            assert!(!of_system("/dev/shm") && !of_system("/dev/fd/3") && !of_system("/home/dev"));
        }

        /// A file with another name on the disk than the one that was asked for is still the file, and a link is still a link.
        #[cfg(any(windows, target_vendor = "apple"))]
        #[test]
        fn a_name_with_other_capitals_is_no_link() {
            let dir = std::env::temp_dir().join(format!("vow-capitals-{}", std::process::id()));
            std::fs::create_dir_all(dir.join("Sub")).expect("mkdir");
            std::fs::write(dir.join("Sub/plain"), "own").expect("write");
            // A disk can tell them apart on these systems, too.
            let one = dir.join("sub/PLAIN").exists();
            if one {
                for name in ["Sub/PLAIN", "sub/plain", "SUB/Plain"] {
                    assert_eq!(read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}")), b"own");
                    assert_eq!(read_named(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}")), b"own");
                }
            }
            #[cfg(unix)]
            {
                std::os::unix::fs::symlink("plain", dir.join("Sub/link")).expect("link");
                assert_eq!(read(dir.join("Sub/link")).expect_err("a link").to_string(), crate::disk::NO_SOURCE);
                if one {
                    assert_eq!(read_named(dir.join("sub/LINK")).expect_err("a link").to_string(), crate::disk::NO_SOURCE);
                }
            }
            std::fs::remove_dir_all(&dir).expect("rm");
        }

        /// Windows says for a moment that a file is refused, or not there, while another one takes its place.
        #[cfg(windows)]
        #[test]
        fn what_is_said_for_a_moment_is_no_answer() {
            const GONE: i32 = 2;
            const REFUSED: i32 = super::super::REFUSED;
            let dir = std::env::temp_dir().join(format!("vow-moment-{}", std::process::id()));
            std::fs::create_dir_all(&dir).expect("mkdir");
            let told = |path: &Path, errors: &[i32]| {
                // The directory was changed now.
                std::fs::write(dir.join("other"), "").and_then(|()| std::fs::remove_file(dir.join("other"))).expect("a change");
                let left = std::cell::RefCell::new(errors.to_vec());
                let said = settled(path, || left.borrow_mut().pop().map_or(Ok("the file"), |e| Err(Error::from_raw_os_error(e))));
                said.map_err(|e| e.raw_os_error())
            };
            let file = dir.join("a.vow");
            assert_eq!(told(&file, &[GONE; 5]), Ok("the file"));
            assert_eq!(told(&file, &[GONE, REFUSED, GONE]), Ok("the file"));
            assert_eq!(told(&file, &[GONE; 30]), Err(Some(GONE)));
            assert_eq!(told(&file, &[REFUSED; 30]), Err(Some(REFUSED)));
            // Nothing changes there, so the first answer is it.
            assert_eq!(told(&dir.join("none").join("a.vow"), &[GONE]), Err(Some(GONE)));
            std::fs::remove_dir_all(&dir).expect("rm");
        }

        /// An editor writes a new file and gives it the name of the old one. Who reads meanwhile gets one of the two.
        #[test]
        fn a_file_that_is_replaced_meanwhile_is_read() {
            use std::sync::atomic::{AtomicBool, Ordering};
            let dir = std::env::temp_dir().join(format!("vow-replaced-{}", std::process::id()));
            std::fs::create_dir_all(&dir).expect("mkdir");
            let dir = canonicalize(&dir).expect("own");
            let file = dir.join("a.vow");
            std::fs::write(&file, "0").expect("write");
            let stop = AtomicBool::new(false);
            let mut wrong = std::collections::BTreeMap::new();
            std::thread::scope(|s| {
                s.spawn(|| {
                    for i in 0.. {
                        if stop.load(Ordering::Relaxed) {
                            break;
                        }
                        std::fs::write(dir.join("new"), (i % 2).to_string()).expect("write");
                        std::fs::rename(dir.join("new"), &file).expect("mv");
                    }
                });
                for _ in 0..5_000 {
                    let whole = canonicalize(&file).map_or_else(|e| e.to_string(), |p| p.display().to_string());
                    if whole != file.display().to_string() {
                        *wrong.entry(whole).or_insert(0) += 1;
                    }
                    for got in [read(&file), read_named(&file), read_itself(&file)] {
                        if !got.as_ref().is_ok_and(|b| b == b"0" || b == b"1") {
                            *wrong.entry(format!("{got:?}")).or_insert(0) += 1;
                        }
                    }
                }
                stop.store(true, Ordering::Relaxed);
            });
            assert!(wrong.is_empty(), "{wrong:#?}");
            std::fs::remove_dir_all(&dir).expect("rm");
        }

        /// Between the question where a path leads and reading it, somebody puts a link into it.
        #[cfg(unix)]
        #[test]
        fn a_path_that_was_judged_leads_nowhere_else() {
            use std::os::unix::fs::symlink;
            use std::sync::atomic::{AtomicBool, Ordering};
            let dir = std::env::temp_dir().join(format!("vow-itself-{}", std::process::id()));
            let own = dir.join("own");
            std::fs::create_dir_all(own.join("d")).expect("mkdir");
            std::fs::create_dir_all(dir.join("away")).expect("mkdir");
            let own = canonicalize(&own).expect("own");
            let file = own.join("d/a.vow");
            std::fs::write(&file, "own").expect("write");
            std::fs::write(dir.join("away/a.vow"), "away").expect("write");
            assert_eq!(read_itself(&file).expect("the file"), b"own");
            assert_eq!(read_itself(own.join("d")).expect_err("a directory").kind(), ErrorKind::IsADirectory);
            assert_eq!(read_itself(own.join("d/gone.vow")).expect_err("nothing").kind(), ErrorKind::NotFound);
            symlink("a.vow", own.join("d/link.vow")).expect("link");
            symlink("d", own.join("through")).expect("link");
            for link in ["d/link.vow", "through/a.vow"] {
                assert!(read_itself(own.join(link)).is_err(), "{link}");
                assert_eq!(read(own.join(link)).expect("where it leads"), b"own");
            }
            // The directory of the file turns into a link and back all the time.
            let stop = AtomicBool::new(false);
            let (mut good, mut bad) = (0, 0);
            std::thread::scope(|s| {
                s.spawn(|| {
                    let (d, real, link) = (own.join("d"), own.join("real"), own.join("link"));
                    symlink(dir.join("away"), &link).expect("link");
                    while !stop.load(Ordering::Relaxed) {
                        let swap = |from: &Path, to: &Path| std::fs::rename(from, to).expect("mv");
                        swap(&d, &real);
                        swap(&link, &d);
                        swap(&d, &link);
                        swap(&real, &d);
                    }
                });
                for _ in 0..20_000 {
                    match read_itself(&file) {
                        Ok(b) if b == b"own" => good += 1,
                        Ok(_) => break,
                        Err(_) => bad += 1,
                    }
                }
                stop.store(true, Ordering::Relaxed);
            });
            assert_eq!(good + bad, 20_000, "the file behind the link was read");
            eprintln!("read {good} times, and {bad} times the path had changed");
            std::fs::remove_dir_all(&dir).expect("rm");
        }

        /// A link in a project leads to a source or to nothing.
        #[cfg(unix)]
        #[test]
        fn a_link_leads_to_a_source() {
            use std::os::unix::fs::symlink;
            let dir = std::env::temp_dir().join(format!("vow-links-{}", std::process::id()));
            let own = dir.join("own");
            std::fs::create_dir_all(&own).expect("mkdir");
            for (name, text) in [("env", "secret"), ("other.vow", "source"), ("own/notes", "named")] {
                std::fs::write(dir.join(name), text).expect("write");
            }
            let links = [
                ("env.vow", "../env", None),
                ("far.vow", "env.vow", None),
                ("null.vow", "/dev/null", None),
                ("stdin.vow", "/dev/stdin", None),
                ("fd.vow", "/proc/self/fd/0", None),
                ("vow", "../env", None),
                ("gone.vow", "../gone.vow", None),
                ("other.vow", "../other.vow", Some("source")),
                ("other", "../other.vow", Some("source")),
            ];
            for (name, to, text) in links {
                let link = own.join(name);
                symlink(to, &link).expect("link");
                for (how, got) in [("read", read(&link)), ("read_named", read_named(&link))] {
                    assert_eq!(got.ok().as_deref(), text.map(str::as_bytes), "{how} {name}");
                }
            }
            // A file is what somebody named, whatever its name; so is one in a directory that is a link.
            symlink("own", dir.join("through")).expect("link");
            for name in ["own/notes", "own/../own/./notes", "through/notes"] {
                assert_eq!(read_named(dir.join(name)).expect(name), b"named");
            }
            assert_eq!(read_named(dir.join("own/..")).expect_err("a directory").kind(), ErrorKind::IsADirectory);
            assert!(read_named("/dev/null").is_ok());
            std::fs::remove_dir_all(&dir).expect("rm");
        }

        #[test]
        fn questions_are_asked_again() {
            let dir = std::env::temp_dir().join(format!("vow-asked-{}", std::process::id()));
            std::fs::create_dir_all(&dir).expect("mkdir");
            let (a, gone) = (dir.join("a.vow"), dir.join("gone.vow"));
            std::fs::write(&a, "one").expect("write");
            record();
            assert!(read(&a).is_ok() && read(&gone).is_err() && canonicalize(&a).is_ok() && !is_entry(&gone));
            assert!(read_named(&a).is_ok(), "asked twice, kept once");
            let asked = recorded().expect("all of it can be asked again");
            assert_eq!(asked.len(), 4);
            let same = || same_answers(&asked, |_| None);
            assert!(same());
            std::fs::write(&a, "two").expect("write");
            assert!(!same(), "another text");
            std::fs::write(&a, "one").expect("write");
            assert!(same());
            std::fs::write(&gone, "").expect("write");
            assert!(!same(), "a file that was not there");
            std::fs::remove_file(&gone).expect("rm");
            std::fs::rename(&a, dir.join("b.vow")).expect("mv");
            #[cfg(unix)]
            std::os::unix::fs::symlink("b.vow", &a).expect("link");
            #[cfg(windows)]
            std::os::windows::fs::symlink_file("b.vow", &a).expect("link");
            assert!(!same(), "the same text under another name");
            // Something changes while a program is loaded.
            let changes: [&dyn Fn(); 3] = [&|| _ = is_entry(&gone), &|| _ = read(&a), &|| _ = canonicalize(&a)];
            for (i, ask) in changes.iter().enumerate() {
                record();
                ask();
                ask();
                assert_eq!(recorded().map(|r| r.len()), Some(1), "{i}: asked twice, the same");
                record();
                ask();
                match i {
                    0 => std::fs::write(&gone, "").expect("write"),
                    1 => std::fs::write(&a, "three").expect("write"),
                    _ => std::fs::remove_file(&a).expect("rm"),
                }
                ask();
                assert_eq!(recorded(), None, "{i}: another answer");
            }
            record();
            #[cfg(unix)]
            assert!(read_named("/dev/null").is_ok() && recorded().is_none(), "a device");
            let _ = recorded();
            assert_eq!(recorded(), None, "nothing was recorded");
            std::fs::remove_dir_all(&dir).expect("rm");
        }
    }
}

/// Opens the file at a path without links, and nothing else.
#[cfg(any(target_os = "linux", target_os = "freebsd"))]
mod exact {
    use std::ffi::{c_char, c_int, CString};
    use std::fs::File;
    use std::io::{Error, Result};
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Component, Path};

    extern "C" {
        fn openat(dir: c_int, name: *const c_char, how: c_int, ...) -> c_int;
    }

    const ARM: bool = cfg!(any(target_arch = "aarch64", target_arch = "arm"));
    const FREEBSD: bool = cfg!(target_os = "freebsd");
    const O_NONBLOCK: c_int = if FREEBSD { 0x4 } else { 0o4_000 };
    const O_CLOEXEC: c_int = if FREEBSD { 0x10_0000 } else { 0o2_000_000 };
    /// A directory that is only passed through need not be readable.
    const O_PATH: c_int = if FREEBSD { 0x40_0000 } else { 0o10_000_000 };
    const O_DIRECTORY: c_int = match (FREEBSD, ARM) {
        (true, _) => 0x2_0000,
        (_, true) => 0o40_000,
        _ => 0o200_000,
    };
    const O_NOFOLLOW: c_int = match (FREEBSD, ARM) {
        (true, _) => 0x100,
        (_, true) => 0o100_000,
        _ => 0o400_000,
    };

    /// Each part of the path in the directory that the part before gave, so that no link is followed at any time.
    pub fn open(whole: &Path) -> Result<File> {
        let mut parts: Vec<_> = whole
            .components()
            .map(|c| match c {
                Component::RootDir => CString::new("/").map_err(Error::from),
                Component::Normal(name) => CString::new(name.as_bytes()).map_err(Error::from),
                _ => Err(Error::other("not a whole path")),
            })
            .collect::<Result<_>>()?;
        let last = parts.pop().ok_or_else(|| Error::other("not a whole path"))?;
        let mut at: Option<OwnedFd> = None;
        let mut step = |name: &CString, how: c_int| {
            // Without a directory it is the root, or relative to the working directory, which is as good.
            let dir = at.as_ref().map_or(-100, |d| d.as_raw_fd());
            // SAFETY: the name ends with a zero, the directory is open, and without O_CREAT there is no fourth argument.
            let new = unsafe { openat(dir, name.as_ptr(), how | O_NOFOLLOW | O_CLOEXEC) };
            if new < 0 {
                return Err(Error::last_os_error());
            }
            // SAFETY: it was just opened, and nobody else has it.
            at = Some(unsafe { OwnedFd::from_raw_fd(new) });
            Ok(())
        };
        for part in &parts {
            step(part, O_PATH | O_DIRECTORY)?;
        }
        // A pipe is not waited for.
        step(&last, O_NONBLOCK)?;
        at.map(File::from).ok_or_else(|| Error::other("not a whole path"))
    }
}

/// Opens the file at a path without links, and nothing else.
#[cfg(target_os = "macos")]
mod exact {
    use std::fs::File;
    use std::io::Result;
    use std::os::unix::fs::OpenOptionsExt;
    use std::path::Path;

    /// `O_NOFOLLOW_ANY`: a link anywhere in the path is an error. `O_NONBLOCK`: a pipe is not waited for.
    const NO_LINK: i32 = 0x2000_0000 | 0x4;

    pub fn open(whole: &Path) -> Result<File> {
        File::options().read(true).custom_flags(NO_LINK).open(whole)
    }
}

/// Opens the file at a path without links, and nothing else.
#[cfg(windows)]
mod exact {
    use std::ffi::c_void;
    use std::fs::File;
    use std::io::{Error, Result};
    use std::os::windows::ffi::OsStringExt;
    use std::os::windows::io::AsRawHandle;
    use std::path::{Path, PathBuf};

    #[link(name = "kernel32")]
    extern "system" {
        fn GetFinalPathNameByHandleW(file: *mut c_void, path: *mut u16, room: u32, how: u32) -> u32;
    }

    /// The path of the open file, as `std::fs::canonicalize` gives it.
    fn path_of(file: &File) -> Result<PathBuf> {
        let mut path = vec![0u16; 512];
        loop {
            let room = u32::try_from(path.len()).map_err(Error::other)?;
            // SAFETY: the handle is open, and the call writes at most `room` units, which `path` has.
            let n = unsafe { GetFinalPathNameByHandleW(file.as_raw_handle(), path.as_mut_ptr(), room, 0) } as usize;
            if n == 0 {
                return Err(Error::last_os_error());
            }
            // One that does not fit gives the room that it needs.
            if n < path.len() {
                return Ok(std::ffi::OsString::from_wide(&path[..n]).into());
            }
            path.resize(n + 1, 0);
        }
    }

    /// Links are followed here; the file that was opened says where it is.
    pub fn open(whole: &Path) -> Result<File> {
        let file = File::open(whole)?;
        let is = path_of(&file)?;
        let plain = is.to_str().and_then(super::without_marker).map(PathBuf::from);
        if is == whole || plain.as_deref() == Some(whole) {
            Ok(file)
        } else if super::is_deleted(&is) {
            Err(Error::from_raw_os_error(super::REFUSED))
        } else {
            Err(Error::other("its path changed while it was read"))
        }
    }
}

/// The files that a page gave. It is compiled for tests, too, so that they run without a browser.
#[cfg(any(target_arch = "wasm32", test))]
mod given {
    use std::cell::RefCell;
    use std::collections::BTreeMap;
    use std::io::{Error, ErrorKind, Result};
    use std::path::{Component, Path, PathBuf};

    thread_local! {
        static FILES: RefCell<BTreeMap<PathBuf, String>> = const { RefCell::new(BTreeMap::new()) };
    }

    /// As Linux says it, so that a diagnostic about a file is the same everywhere.
    fn missing() -> Error {
        Error::new(ErrorKind::NotFound, "No such file or directory (os error 2)")
    }

    /// `path` from the directory `/`, without `.` and `..`.
    fn absolute(path: &Path) -> PathBuf {
        let mut out = PathBuf::from("/");
        for c in path.components() {
            match c {
                Component::Normal(name) => out.push(name),
                Component::ParentDir => {
                    out.pop();
                }
                Component::RootDir | Component::CurDir | Component::Prefix(_) => {}
            }
        }
        out
    }

    /// Makes `files` all there is, by name.
    pub fn put(files: impl IntoIterator<Item = (String, String)>) {
        let files = files.into_iter().map(|(name, text)| (absolute(Path::new(&name)), text)).collect();
        FILES.with(|f| *f.borrow_mut() = files);
    }

    /// The path that identifies `path`, a file or a directory that is there.
    pub fn canonicalize(path: impl AsRef<Path>) -> Result<PathBuf> {
        let path = absolute(path.as_ref());
        let there = path == Path::new("/") || FILES.with(|f| f.borrow().keys().any(|k| k.starts_with(&path)));
        there.then_some(path).ok_or_else(missing)
    }

    pub fn read(path: impl AsRef<Path>) -> Result<Vec<u8>> {
        FILES.with(|f| f.borrow().get(&absolute(path.as_ref())).cloned()).map(String::into_bytes).ok_or_else(missing)
    }

    /// There are no links.
    pub use {read as read_itself, read as read_named};

    pub fn is_entry(path: &Path) -> bool {
        FILES.with(|f| f.borrow().contains_key(&absolute(path)))
    }
}

/// Nothing is recorded in a browser.
#[cfg(target_arch = "wasm32")]
pub fn not_again() {}

/// `ERROR_ACCESS_DENIED`, which Windows also says of a file that is being deleted.
#[cfg(not(target_arch = "wasm32"))]
const REFUSED: i32 = 5;

/// Whether the path of an open file says that it was deleted since, or that another one took its place. NTFS keeps such a file in a directory
/// of its own until nobody has it open, so its path says nothing of where the name leads that it was opened by.
#[cfg(any(windows, test))]
fn is_deleted(whole: &Path) -> bool {
    let mut names = whole.components().filter(|c| matches!(c, Component::Normal(_)));
    names.next().is_some_and(|c| c.as_os_str() == "$Extend") && names.next().is_some_and(|c| c.as_os_str() == "$Deleted")
}

/// The path without the `\\?\` of Windows, if it means the same: a disk, short enough, and no name that would be a device or
/// would be written another way.
#[cfg(any(windows, test))]
fn without_marker(path: &str) -> Option<&str> {
    let plain = path.strip_prefix(r"\\?\")?;
    let [disk, b':', b'\\', ..] = plain.as_bytes() else { return None };
    let same = |name: &str| {
        let stem = name.split('.').next().unwrap_or(name).trim_end();
        let device = |d: &str| stem.eq_ignore_ascii_case(d);
        let numbered =
            stem.chars().count() == 4 && stem.get(..3).is_some_and(|s| s.eq_ignore_ascii_case("com") || s.eq_ignore_ascii_case("lpt"));
        !numbered
            && !["con", "prn", "aux", "nul", "conin$", "conout$"].into_iter().any(device)
            && !name.ends_with(['.', ' '])
            && !name.contains('/')
    };
    (disk.is_ascii_alphabetic() && plain.encode_utf16().count() < 248 && plain[3..].split('\\').all(same)).then_some(plain)
}

#[cfg(target_arch = "wasm32")]
pub use given::{canonicalize, is_entry, put, read, read_itself, read_named};
#[cfg(not(target_arch = "wasm32"))]
pub use real::{asked, canonicalize, is_entry, not_again, read, read_itself, read_named, record, recorded, same_answers, Asked};

#[cfg(test)]
mod tests {
    #[test]
    fn a_windows_path_loses_its_marker_only_if_it_stays_the_same() {
        use super::without_marker;
        assert_eq!(without_marker(r"\\?\C:\a b\c.vow"), Some(r"C:\a b\c.vow"));
        assert_eq!(without_marker(r"\\?\C:\"), Some(r"C:\"));
        let long = format!(r"\\?\C:\{}", "a".repeat(300));
        for kept in [r"\\?\UNC\server\a", r"\\?\C:\nul.vow", r"\\?\C:\COM1\a", r"\\?\C:\a.\b", r"\\?\C:\a ", r"C:\a", &long] {
            assert_eq!(without_marker(kept), None, "{kept}");
        }
    }

    #[test]
    fn the_path_of_a_deleted_file_is_known() {
        let deleted = |p: &str| super::is_deleted(super::Path::new(p));
        assert!(deleted("/$Extend/$Deleted/0056000000000A8D3C1E"));
        assert!(!deleted("/a/$Extend/$Deleted/00") && !deleted("/$Extend/a.vow") && !deleted("/$Deleted") && !deleted("/"));
    }

    use super::given::*;
    use std::path::{Path, PathBuf};

    #[test]
    fn given_files_are_found_as_on_a_disk() {
        put([("main.vow".into(), "a".into()), ("lib/x.vow".into(), "b".into())]);
        for name in ["lib/x.vow", "./lib/x.vow", "lib/../lib/x.vow", "/lib/x.vow", "../lib/x.vow"] {
            assert_eq!(canonicalize(name).expect("a file"), PathBuf::from("/lib/x.vow"), "{name}");
            assert_eq!(read(name).expect("a file"), b"b");
            assert_eq!(read_named(name).expect("a file"), b"b");
            assert_eq!(read_itself(name).expect("a file"), b"b");
        }
        assert_eq!(canonicalize("lib").expect("a directory"), PathBuf::from("/lib"));
        assert_eq!(canonicalize("").expect("the directory"), PathBuf::from("/"));
        assert!(is_entry(Path::new("/main.vow")) && !is_entry(Path::new("/lib")) && !is_entry(Path::new("/x.vow")));
        for name in ["li", "lib/x", "x.vow"] {
            assert_eq!(canonicalize(name).expect_err("nothing").to_string(), "No such file or directory (os error 2)");
        }
        assert!(read("lib").is_err());
        put([]);
        assert!(read("main.vow").is_err());
    }
}
