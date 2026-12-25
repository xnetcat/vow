//! What loading a program asks of the disk. In a browser there is none: there the files are those
//! that the page gave ([`put`]), below the directory `/`.

/// The most bytes a source file may have, for every command (LANGUAGE.md 4.1).
pub const MAX_SOURCE: usize = 16 << 20;

#[cfg(not(target_arch = "wasm32"))]
mod real {
    use std::fs::File;
    use std::io::{Error, ErrorKind, Read, Result};
    use std::path::Path;

    #[cfg(not(windows))]
    pub use std::fs::canonicalize;

    use super::MAX_SOURCE;

    /// The canonical path, `C:\a` and not `\\?\C:\a` where both mean the same: people read it, and editors send the first.
    #[cfg(windows)]
    pub fn canonicalize(path: impl AsRef<Path>) -> Result<std::path::PathBuf> {
        let canon = std::fs::canonicalize(path)?;
        let plain = canon.to_str().and_then(super::without_marker).map(Into::into);
        Ok(plain.unwrap_or(canon))
    }

    /// The bytes of a source file that something else than the command line names. It is a regular
    /// file: a device may have no end, and a pipe nobody who writes to it.
    pub fn read(path: impl AsRef<Path>) -> Result<Vec<u8>> {
        let kind = std::fs::metadata(&path)?.file_type();
        // What is wrong with a directory, reading it says.
        if !kind.is_file() && !kind.is_dir() {
            return Err(Error::other("not a regular file"));
        }
        read_named(path)
    }

    /// The bytes of the source file `path` that the command line names, which can be a pipe.
    pub fn read_named(path: impl AsRef<Path>) -> Result<Vec<u8>> {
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
        path.symlink_metadata().is_ok_and(|m| !m.is_dir())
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
pub use real::{canonicalize, is_entry, read, read_named, read_to_string};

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
