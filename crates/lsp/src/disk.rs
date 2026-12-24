//! What loading a program asks of the disk. In a browser there is none: there the files are those
//! that the page gave ([`put`]), below the directory `/`.

#[cfg(not(target_arch = "wasm32"))]
mod real {
    use std::path::Path;

    pub use std::fs::{canonicalize, read, read_to_string};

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

    pub fn is_entry(path: &Path) -> bool {
        FILES.with(|f| f.borrow().contains_key(&absolute(path)))
    }
}

#[cfg(target_arch = "wasm32")]
pub use given::{canonicalize, is_entry, put, read, read_to_string};
#[cfg(not(target_arch = "wasm32"))]
pub use real::{canonicalize, is_entry, read, read_to_string};

#[cfg(test)]
mod tests {
    use super::given::*;
    use std::path::{Path, PathBuf};

    #[test]
    fn given_files_are_found_as_on_a_disk() {
        put([("main.vow".into(), "a".into()), ("lib/x.vow".into(), "b".into())]);
        for name in ["lib/x.vow", "./lib/x.vow", "lib/../lib/x.vow", "/lib/x.vow", "../lib/x.vow"] {
            assert_eq!(canonicalize(name).expect("a file"), PathBuf::from("/lib/x.vow"), "{name}");
            assert_eq!(read_to_string(name).expect("a file"), "b");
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
