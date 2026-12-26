//! What loading a program asks of the disk. In a browser there is none: there the files are those
//! that the page gave ([`put`]), below the directory `/`.
//!
//! [`record`] keeps the questions and the answers, and [`same_answers`] asks again. What loading makes of a program
//! depends on nothing else of the disk, so with the same answers it is the same program.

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

    #[cfg(not(windows))]
    use std::fs::canonicalize as canonical;

    /// The canonical path, `C:\a` and not `\\?\C:\a` where both mean the same: people read it, and editors send the first.
    #[cfg(windows)]
    fn canonical(path: impl AsRef<Path>) -> Result<PathBuf> {
        let canon = std::fs::canonicalize(path)?;
        let plain = canon.to_str().and_then(super::without_marker).map(Into::into);
        Ok(plain.unwrap_or(canon))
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

    /// The bytes of a source file that something else than the command line names. It is a regular
    /// file: a device may have no end, and a pipe nobody who writes to it.
    pub fn read(path: impl AsRef<Path>) -> Result<Vec<u8>> {
        answered(path.as_ref(), read_here(path.as_ref()))
    }

    fn read_here(path: &Path) -> Result<Vec<u8>> {
        let kind = std::fs::metadata(path)?.file_type();
        // What is wrong with a directory, reading it says.
        if !kind.is_file() && !kind.is_dir() {
            return Err(Error::other("not a regular file"));
        }
        bytes(path)
    }

    /// The bytes of the source file `path` that the command line names, which can be a pipe.
    pub fn read_named(path: impl AsRef<Path>) -> Result<Vec<u8>> {
        let path = path.as_ref();
        // What a pipe gives, it gives once.
        if std::fs::metadata(path).is_ok_and(|m| !m.is_file() && !m.is_dir()) {
            not_again();
        }
        answered(path, bytes(path))
    }

    fn bytes(path: &Path) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        File::open(path)?.take(MAX_SOURCE as u64 + 1).read_to_end(&mut out)?;
        if out.len() > MAX_SOURCE {
            return Err(Error::other(format!("a source file has at most {} MiB", MAX_SOURCE >> 20)));
        }
        Ok(out)
    }

    /// [`read`] as text.
    pub fn read_to_string(path: impl AsRef<Path>) -> Result<String> {
        String::from_utf8(read(path)?).map_err(|_| Error::new(ErrorKind::InvalidData, "not valid UTF-8"))
    }

    /// Whether `path` is there and is no directory. A link counts wherever it leads.
    pub fn is_entry(path: &Path) -> bool {
        let is = is_entry_here(path);
        asked(|| Asked::IsEntry(path.into(), is));
        is
    }

    fn is_entry_here(path: &Path) -> bool {
        path.symlink_metadata().is_ok_and(|m| !m.is_dir())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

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

    pub fn read_to_string(path: impl AsRef<Path>) -> Result<String> {
        FILES.with(|f| f.borrow().get(&absolute(path.as_ref())).cloned()).ok_or_else(missing)
    }

    pub fn read(path: impl AsRef<Path>) -> Result<Vec<u8>> {
        read_to_string(path).map(String::into_bytes)
    }

    pub use read as read_named;

    pub fn is_entry(path: &Path) -> bool {
        FILES.with(|f| f.borrow().contains_key(&absolute(path)))
    }
}

/// Nothing is recorded in a browser.
#[cfg(target_arch = "wasm32")]
pub fn not_again() {}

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
pub use given::{canonicalize, is_entry, put, read, read_named, read_to_string};
#[cfg(not(target_arch = "wasm32"))]
pub use real::{asked, canonicalize, is_entry, not_again, read, read_named, read_to_string, record, recorded, same_answers, Asked};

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

    use super::given::*;
    use std::path::{Path, PathBuf};

    #[test]
    fn given_files_are_found_as_on_a_disk() {
        put([("main.vow".into(), "a".into()), ("lib/x.vow".into(), "b".into())]);
        for name in ["lib/x.vow", "./lib/x.vow", "lib/../lib/x.vow", "/lib/x.vow", "../lib/x.vow"] {
            assert_eq!(canonicalize(name).expect("a file"), PathBuf::from("/lib/x.vow"), "{name}");
            assert_eq!(read_to_string(name).expect("a file"), "b");
            assert_eq!(read_named(name).expect("a file"), b"b");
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
