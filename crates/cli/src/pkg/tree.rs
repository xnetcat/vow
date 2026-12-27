//! The contents of a package: which files count, their SHA-256, and the cache of fetched
//! packages.
//!
//! **What counts.** Every regular file below the package directory, except anything named
//! `.git` or `.vow-cache` and every subdirectory that has its own `vow.pkg` (another
//! package). Empty directories and permissions do not count. A symbolic link or a special
//! file is not allowed, and neither is a name that is not UTF-8, has a control
//! character, or is `vow.pkg` in other capitals.
//!
//! **The hash** is the SHA-256 of `vow-package-1\n`, the number of files, and then for
//! each file, in ascending byte order of its path relative to the package directory
//! (with `/` between components): the length of the path, the path, the length of the
//! contents and the contents. Numbers are 8 bytes, little endian. Every part is preceded
//! by its length, so two different sets of files never give the same input.

use std::collections::BTreeMap;
use std::io::Read;
#[cfg(not(target_arch = "wasm32"))]
use std::io::Write;
use std::path::{Path, PathBuf};

use super::manifest::MANIFEST;
#[cfg(not(target_arch = "wasm32"))]
use crate::files::{set_mode, with_mode};
use vow_core::sha256::{hex, Sha256};

/// The most files and bytes a git package may have.
pub const MAX_FILES: usize = 20_000;
pub const MAX_BYTES: u64 = 64 << 20;

/// The files of a package by relative path.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tree(pub BTreeMap<String, Vec<u8>>);

/// The names that never belong to a package.
pub fn is_excluded_name(name: &str) -> bool {
    name.eq_ignore_ascii_case(".git") || name == ".vow-cache"
}

/// `path` as file systems compare it that take `A` for `a`, as those of Windows and macOS do: two paths with the same are one there.
/// `ı` stays, which they do not take for `i`.
pub fn folded(path: &str) -> String {
    if path.is_ascii() {
        return path.to_ascii_lowercase();
    }
    // `ẞ` is only `ß` in small letters, and `ß` only `SS` in capitals.
    let small = char::to_lowercase;
    let same = |c: char| if c == 'ı' { vec![c] } else { small(c).flat_map(char::to_uppercase).flat_map(small).collect() };
    path.chars().flat_map(same).collect()
}

/// Why `name` may not be one component of a path in a package.
pub fn component_error(name: &str) -> Option<&'static str> {
    if name.is_empty() || name == "." || name == ".." || name.contains('/') {
        return Some("is not a file name");
    }
    // There it would be the manifest of another package, whose files do not count.
    if name != MANIFEST && folded(name) == MANIFEST {
        return Some("differs from `vow.pkg` only in its capitals, which Windows and macOS take for the same name");
    }
    if cfg!(windows) && !fits_windows(name) {
        return Some("cannot be the name of a file on Windows");
    }
    name.chars().any(char::is_control).then_some("has a control character")
}

/// Whether Windows can have a file of this name, and takes it for that: `..\a` and `C:a` lead elsewhere, `NUL` and `com1.vow`
/// are devices, and a dot or a space at the end is dropped.
fn fits_windows(name: &str) -> bool {
    let stem = name.split('.').next().unwrap_or(name).trim_end().to_ascii_uppercase();
    let numbered = |p: &str| {
        stem.strip_prefix(p).is_some_and(|n| matches!(n, "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" | "¹" | "²" | "³"))
    };
    let device = matches!(stem.as_str(), "CON" | "PRN" | "AUX" | "NUL" | "CONIN$" | "CONOUT$") || numbered("COM") || numbered("LPT");
    !device && !name.contains(['\\', ':', '*', '?', '"', '<', '>', '|']) && !name.ends_with(['.', ' '])
}

impl Tree {
    pub fn hash(&self) -> String {
        let mut h = Sha256::new();
        h.update(b"vow-package-1\n");
        h.update(&(self.0.len() as u64).to_le_bytes());
        for (path, data) in &self.0 {
            h.update(&(path.len() as u64).to_le_bytes());
            h.update(path.as_bytes());
            h.update(&(data.len() as u64).to_le_bytes());
            h.update(data);
        }
        hex(&h.finish())
    }

    /// The files counted, for a diagnostic: the number, then each with its size.
    pub fn describe(&self) -> Vec<String> {
        const SHOWN: usize = 30;
        let mut out = vec![format!("the hash covers these {} file(s):", self.0.len())];
        out.extend(self.0.iter().take(SHOWN).map(|(p, d)| format!("  {p} ({} bytes)", d.len())));
        if self.0.len() > SHOWN {
            out.push(format!("  and {} more", self.0.len() - SHOWN));
        }
        out
    }

    /// Reads the package at `dir`.
    pub fn read(dir: &Path) -> Result<Tree, String> {
        let mut tree = Tree::default();
        let mut bytes = 0u64;
        let mut todo = vec![(dir.to_path_buf(), String::new())];
        while let Some((at, prefix)) = todo.pop() {
            let entries = std::fs::read_dir(&at).map_err(|e| format!("cannot read {}: {e}", at.display()))?;
            for entry in entries {
                let entry = entry.map_err(|e| format!("cannot read {}: {e}", at.display()))?;
                let path = entry.path();
                let Ok(name) = entry.file_name().into_string() else {
                    return Err(format!("{}: a file name that is not UTF-8", path.display()));
                };
                if is_excluded_name(&name) {
                    continue;
                }
                if let Some(e) = component_error(&name) {
                    return Err(format!("{}: the name {e}", path.display()));
                }
                let rel = format!("{prefix}{name}");
                let kind = entry.file_type().map_err(|e| format!("cannot read {}: {e}", path.display()))?;
                if kind.is_dir() {
                    // A nested package is one with a `vow.pkg` file, as `vow fetch` and
                    // the loader see it.
                    if !path.join(MANIFEST).symlink_metadata().is_ok_and(|m| m.is_file()) {
                        todo.push((path, format!("{rel}/")));
                    }
                } else if kind.is_file() {
                    let mut data = Vec::new();
                    std::fs::File::open(&path)
                        .and_then(|f| f.take(MAX_BYTES + 1).read_to_end(&mut data))
                        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
                    bytes += data.len() as u64;
                    if bytes > MAX_BYTES || tree.0.len() >= MAX_FILES {
                        return Err(format!("more than {MAX_FILES} files or {} MiB", MAX_BYTES >> 20));
                    }
                    tree.0.insert(rel, data);
                } else {
                    return Err(format!("{} is a symbolic link or a special file, which a fetched package may not have", path.display()));
                }
            }
        }
        Ok(tree)
    }
}

/// The environment variable naming the directory of fetched packages.
pub const PKG_DIR_VAR: &str = "VOW_PKG_DIR";

/// A variable that names a directory of the user, and where in it the packages are.
const USER_DIR: (&str, &str) = if cfg!(windows) { ("LOCALAPPDATA", r"vow\pkg") } else { ("HOME", ".cache/vow/pkg") };

/// `$VOW_PKG_DIR`, or `vow/pkg` in the user's cache directory.
pub fn cache_dir() -> Result<PathBuf, String> {
    let var = |name: &str| std::env::var_os(name).filter(|v| !v.is_empty()).map(PathBuf::from);
    let dir = var(PKG_DIR_VAR)
        .or_else(|| var("XDG_CACHE_HOME").filter(|d| d.is_absolute()).map(|d| d.join("vow/pkg")))
        .or_else(|| var(USER_DIR.0).map(|d| d.join(USER_DIR.1)))
        .ok_or_else(|| format!("neither {PKG_DIR_VAR} nor {} is set: no place for fetched packages", USER_DIR.0))?;
    std::path::absolute(&dir).map_err(|e| format!("{}: {e}", dir.display()))
}

/// A name in `parent` that no other process or thread is using.
pub fn temporary(parent: &Path) -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    parent.join(format!(".tmp-{}-{n}-{nanos}", std::process::id()))
}

/// Removes a directory of the cache, which is read-only.
#[cfg(not(target_arch = "wasm32"))]
pub fn remove_read_only(dir: &Path) -> std::io::Result<()> {
    let mut todo = vec![dir.to_path_buf()];
    while let Some(d) = todo.pop() {
        set_mode(&d, 0o755)?;
        for e in std::fs::read_dir(&d)? {
            let e = e?;
            if e.file_type()?.is_dir() {
                todo.push(e.path());
            } else if cfg!(windows) {
                // Elsewhere only the directory decides whether a file can be removed.
                set_mode(&e.path(), 0o644)?;
            }
        }
    }
    std::fs::remove_dir_all(dir)
}

/// Why `name` could not be made in an empty directory.
#[cfg(not(target_arch = "wasm32"))]
fn taken(name: &str, e: std::io::Error) -> std::io::Error {
    if e.kind() != std::io::ErrorKind::AlreadyExists {
        return e;
    }
    std::io::Error::other(format!("this disk takes `{name}` for the same name as that of another file or directory of the package"))
}

/// Writes `tree` with everything inside of `dir` read-only, but not `dir` itself: `store` renames it. Each file and each directory is made
/// new, so two names that this file system takes for one are an error, whatever its rules for names are.
#[cfg(not(target_arch = "wasm32"))]
fn write_tree(tree: &Tree, dir: &Path) -> std::io::Result<()> {
    std::fs::create_dir(dir)?;
    let mut dirs = std::collections::BTreeSet::new();
    for (rel, data) in &tree.0 {
        for (end, _) in rel.match_indices('/') {
            if dirs.insert(&rel[..end]) {
                std::fs::create_dir(dir.join(&rel[..end])).map_err(|e| taken(&rel[..end], e))?;
            }
        }
        let mut new = std::fs::OpenOptions::new();
        let mut f = with_mode(new.write(true).create_new(true), 0o444).open(dir.join(rel)).map_err(|e| taken(rel, e))?;
        f.write_all(data)?;
        f.sync_all()?;
    }
    for d in dirs.iter().rev() {
        set_mode(&dir.join(d), 0o555)?;
    }
    Ok(())
}

/// There is no cache in a browser.
#[cfg(target_arch = "wasm32")]
pub fn store(_cache: &Path, _tree: &Tree) -> Result<PathBuf, String> {
    Err("packages cannot be fetched here".into())
}

/// Puts `tree` into the cache at `cache/HASH`: written elsewhere and renamed into place,
/// read-only. An entry that is there with other contents is replaced.
#[cfg(not(target_arch = "wasm32"))]
pub fn store(cache: &Path, tree: &Tree) -> Result<PathBuf, String> {
    let dir = cache.join(tree.hash());
    let intact = |d: &Path| Tree::read(d).is_ok_and(|t| t == *tree);
    if intact(&dir) {
        return Ok(dir);
    }
    let fail = |e: std::io::Error| format!("cannot write {}: {e}", dir.display());
    std::fs::create_dir_all(cache).map_err(fail)?;
    if dir.symlink_metadata().is_ok() {
        remove_read_only(&dir).map_err(fail)?;
    }
    let tmp = temporary(cache);
    match write_tree(tree, &tmp).and_then(|()| std::fs::rename(&tmp, &dir)) {
        Ok(()) => {
            // Only now, as macOS renames no directory that is read-only. This keeps people from changing an entry by
            // mistake and nothing depends on it: whoever uses an entry compares its contents with the hash.
            let _ = set_mode(&dir, 0o555);
            Ok(dir)
        }
        Err(e) => {
            let _ = remove_read_only(&tmp);
            // Another process may have stored the same package first.
            if intact(&dir) {
                Ok(dir)
            } else {
                Err(fail(e))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_that_windows_takes_for_something_else() {
        for bad in [r"..\a", "a:b", "C:", "nul", "NUL.vow", "com1", "Lpt9.x.y", "aux .vow", "a.", "a ", "what?", "CONIN$", "COM¹.vow"] {
            assert!(!fits_windows(bad), "{bad}");
        }
        for good in ["a.vow", "vow.pkg", ".a", "com", "com10", "console.vow", "nulls", "a b", "ü"] {
            assert!(fits_windows(good), "{good}");
        }
    }

    #[test]
    fn a_manifest_has_one_way_to_be_written() {
        for bad in ["VOW.PKG", "Vow.pkg", "vow.PKG"] {
            assert!(component_error(bad).is_some_and(|e| e.contains("capitals")), "{bad}");
        }
        assert_eq!([MANIFEST, "vow.pkgs", "VOW_PKG"].map(component_error), [None; 3]);
    }

    fn tree(files: &[(&str, &str)]) -> Tree {
        Tree(files.iter().map(|(p, d)| (p.to_string(), d.as_bytes().to_vec())).collect())
    }

    #[test]
    fn names_that_are_one_elsewhere_are_folded_to_one() {
        for (a, b) in [("A", "a"), ("ẞ", "ß"), ("ẞ", "SS"), ("ß", "ss"), ("É", "é"), ("Σ", "ς"), ("K", "k")] {
            assert_eq!(folded(a), folded(b), "{a} {b}");
        }
        for (a, b) in [("ı", "i"), ("a", "b"), ("é", "e"), ("a/b", "ab")] {
            assert_ne!(folded(a), folded(b), "{a} {b}");
        }
    }

    /// Names that a file system takes for one are an error when they are written, which says the second of them.
    #[cfg(any(windows, target_os = "macos"))]
    #[test]
    fn two_names_that_are_one_here_are_not_stored() {
        let base = std::env::temp_dir().join(format!("vow-one-name-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(base.join("a")).expect("mkdir");
        if base.join("A").exists() {
            let mut pairs = vec![(["A.vow", "a.vow"], "a.vow"), (["D/a.vow", "d/b.vow"], "d")];
            if cfg!(target_os = "macos") {
                pairs.extend([(["e\u{301}.vow", "\u{e9}.vow"], "\u{e9}.vow"), (["e\u{301}/a.vow", "\u{e9}/b.vow"], "\u{e9}")]);
            }
            for ([one, two], second) in pairs {
                let said = store(&base.join("cache"), &tree(&[(one, "1"), (two, "2")])).expect_err(two);
                assert!(said.contains(&format!("takes `{second}` for the same name")), "{said}");
                assert_eq!(std::fs::read_dir(base.join("cache")).expect("dir").count(), 0, "nothing is left");
            }
        }
        std::fs::remove_dir_all(&base).expect("rm");
    }

    /// Moving bytes between a name and its contents, or between two files, changes the hash.
    #[test]
    fn no_two_trees_hash_the_same_input() {
        let trees = [
            tree(&[]),
            tree(&[("a", "")]),
            tree(&[("a", "b")]),
            tree(&[("ab", "")]),
            tree(&[("a", ""), ("b", "")]),
            tree(&[("a", "bc"), ("d", "")]),
            tree(&[("a", "b"), ("cd", "")]),
            tree(&[("a", "\u{1}\0\0\0\0\0\0\0b\0\0\0\0\0\0\0\0")]),
            tree(&[("a", ""), ("b", "\0")]),
        ];
        let hashes: std::collections::HashSet<String> = trees.iter().map(Tree::hash).collect();
        assert_eq!(hashes.len(), trees.len());
    }

    /// The hash of one small tree, computed with `sha256sum` over the input the module
    /// documentation describes: it must never change, or every lock breaks.
    #[test]
    fn the_format_is_fixed() {
        let mut input = b"vow-package-1\n".to_vec();
        input.extend(1u64.to_le_bytes());
        input.extend(7u64.to_le_bytes());
        input.extend(b"vow.pkg");
        input.extend(2u64.to_le_bytes());
        input.extend(b"hi");
        let mut h = Sha256::new();
        h.update(&input);
        assert_eq!(tree(&[("vow.pkg", "hi")]).hash(), hex(&h.finish()));
    }

    #[test]
    fn what_counts() {
        let base = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../../target/tmp/tree-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let put = |p: &str, d: &str| {
            let p = base.join(p);
            std::fs::create_dir_all(p.parent().expect("parent")).expect("mkdir");
            std::fs::write(p, d).expect("write");
        };
        for (p, d) in [
            ("vow.pkg", "m"),
            ("sub/a.vow", "a"),
            (".git/config", "g"),
            (".vow-cache/x", "c"),
            ("nested/vow.pkg", "n"),
            ("nested/b.vow", "b"),
            (".hidden", "h"),
        ] {
            put(p, d);
        }
        std::fs::create_dir_all(base.join("empty")).expect("mkdir");
        let t = Tree::read(&base).expect("reads");
        assert_eq!(t.0.keys().collect::<Vec<_>>(), [".hidden", "sub/a.vow", "vow.pkg"]);
        // A directory called `vow.pkg` does not make a package.
        put("odd/vow.pkg/x", "x");
        assert!(Tree::read(&base).expect("reads").0.contains_key("odd/vow.pkg/x"));
        std::fs::remove_dir_all(base.join("odd")).expect("rm");
        #[cfg(unix)]
        std::os::unix::fs::symlink("/etc/passwd", base.join("link")).expect("link");
        #[cfg(windows)]
        std::os::windows::fs::symlink_file(r"C:\Windows\win.ini", base.join("link")).expect("link");
        assert!(Tree::read(&base).expect_err("link").contains("symbolic link"));
        std::fs::remove_file(base.join("link")).expect("rm");

        let cache = base.join("nested/cache");
        let at = store(&cache, &t).expect("stores");
        assert_eq!(Tree::read(&at).expect("reads"), t);
        // Windows does not know it of a directory.
        for p in if cfg!(windows) { &["sub/a.vow"][..] } else { &["", "sub", "sub/a.vow"] } {
            assert!(std::fs::metadata(at.join(p)).expect("meta").permissions().readonly(), "{p}");
        }
        // A damaged entry is replaced.
        remove_read_only(&at).expect("rm");
        std::fs::create_dir_all(&at).expect("mkdir");
        std::fs::write(at.join("junk"), "junk").expect("write");
        assert_eq!(Tree::read(&store(&cache, &t).expect("stores")).expect("reads"), t);
        assert_eq!(std::fs::read_dir(&cache).expect("dir").count(), 1, "no temporary left");
        remove_read_only(&at).expect("rm");
        std::fs::remove_dir_all(&base).expect("rm");
    }
}
