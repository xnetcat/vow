//! The files of a commit, proved from its name. The name of a git object is the SHA-1 of what is in it: a commit has the name of its tree,
//! and a tree the names of the files and trees in it. So whoever has these objects can tell from the 40 digits in `vow.pkg` which
//! files belong to the package, whoever gave them the objects.
//!
//! `vow fetch` finds the files in this way, and keeps the objects in the cache as a record of what an address gave for a commit.
//! A build takes an entry of the cache only when such a record of the very address and commit proves its files.

use std::collections::{BTreeMap, HashMap};
use std::io::Read;
use std::path::{Path, PathBuf};

use super::manifest::MANIFEST;
use super::tree::{component_error, folded, is_excluded_name, Tree, MAX_FILES};
use vow_core::sha256::{hex, sha256};

/// The most names that are read in the trees of a commit, with those that do not belong to the package.
const MAX_ENTRIES: usize = 4 * MAX_FILES;
/// The most bytes of a commit and its trees.
const MAX_OBJECTS: usize = 32 << 20;
/// The longest path of a file, in bytes.
const MAX_PATH: usize = 4096;

/// SHA-1 (FIPS 180-4), which is how git names things. That two commits get the same name is possible with much work; `vow.lock` has the
/// SHA-256 of the files besides.
struct Sha1 {
    state: [u32; 5],
    block: Vec<u8>,
    length: u64,
}

impl Sha1 {
    fn new() -> Sha1 {
        Sha1 { state: [0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476, 0xc3d2_e1f0], block: Vec::with_capacity(64), length: 0 }
    }

    fn compress(state: &mut [u32; 5], block: &[u8]) {
        let mut w = [0u32; 80];
        for (w, b) in w.iter_mut().zip(block.as_chunks::<4>().0) {
            *w = u32::from_be_bytes(*b);
        }
        for i in 16..80 {
            w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        }
        let [mut a, mut b, mut c, mut d, mut e] = *state;
        for (i, w) in w.iter().enumerate() {
            let (f, k) = match i / 20 {
                0 => (b & c | !b & d, 0x5a82_7999),
                1 => (b ^ c ^ d, 0x6ed9_eba1),
                2 => (b & c | b & d | c & d, 0x8f1b_bcdc),
                _ => (b ^ c ^ d, 0xca62_c1d6_u32),
            };
            let next = a.rotate_left(5).wrapping_add(f).wrapping_add(e).wrapping_add(k).wrapping_add(*w);
            (e, d, c, b, a) = (d, c, b.rotate_left(30), a, next);
        }
        for (s, x) in state.iter_mut().zip([a, b, c, d, e]) {
            *s = s.wrapping_add(x);
        }
    }

    fn update(&mut self, mut data: &[u8]) {
        self.length = self.length.wrapping_add(data.len() as u64);
        if !self.block.is_empty() {
            let n = data.len().min(64 - self.block.len());
            self.block.extend_from_slice(&data[..n]);
            data = &data[n..];
            if self.block.len() < 64 {
                return;
            }
            Self::compress(&mut self.state, &self.block);
            self.block.clear();
        }
        let (whole, rest) = data.as_chunks::<64>();
        self.block.extend_from_slice(rest);
        whole.iter().for_each(|b| Self::compress(&mut self.state, b));
    }

    fn finish(mut self) -> [u8; 20] {
        let bits = self.length.wrapping_mul(8);
        self.update(&[0x80]);
        while self.block.len() != 56 {
            self.update(&[0]);
        }
        self.update(&bits.to_be_bytes());
        let mut out = [0; 20];
        for (o, s) in out.as_chunks_mut::<4>().0.iter_mut().zip(self.state) {
            *o = s.to_be_bytes();
        }
        out
    }
}

/// The name that git gives to an object of this kind with these contents.
pub fn name_of(kind: &str, data: &[u8]) -> String {
    let mut h = Sha1::new();
    h.update(format!("{kind} {}\0", data.len()).as_bytes());
    h.update(data);
    digits(&h.finish())
}

fn digits(name: &[u8]) -> String {
    name.iter().map(|b| format!("{b:02x}")).collect()
}

/// The commit and the trees that say which files it has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Objects {
    commit: Vec<u8>,
    /// By name.
    trees: BTreeMap<String, Vec<u8>>,
}

/// What an entry of a tree is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Is {
    File,
    Tree,
    Submodule,
    /// A symbolic link, or something that git does not write.
    Other,
}

/// A line of a tree.
struct Entry<'a> {
    is: Is,
    name: &'a str,
    object: String,
}

/// The entries of a tree: `MODE NAME\0` and the 20 bytes of the name of an object, each.
fn entries(mut tree: &[u8]) -> Result<Vec<Entry<'_>>, String> {
    let damaged = || "a tree of the commit is damaged".to_string();
    let mut out = Vec::new();
    while !tree.is_empty() {
        let end = tree.iter().position(|b| *b == 0).ok_or_else(damaged)?;
        let text = std::str::from_utf8(&tree[..end]).map_err(|_| "a file name that is not UTF-8".to_string())?;
        let (mode, name) = text.split_once(' ').ok_or_else(damaged)?;
        let object = tree.get(end + 1..end + 21).ok_or_else(damaged)?;
        // Old programs wrote `040000` and `100664`, too, which git reads as it reads `40000` and `100644`.
        let is = match u32::from_str_radix(mode, 8).map_err(|_| damaged())? & 0o170_000 {
            0o100_000 => Is::File,
            0o040_000 => Is::Tree,
            0o160_000 => Is::Submodule,
            _ => Is::Other,
        };
        out.push(Entry { is, name, object: digits(object) });
        tree = &tree[end + 21..];
    }
    Ok(out)
}

fn too_many() -> String {
    format!("more than {MAX_FILES} files")
}

/// The files of the package at commit `rev`, each with the name of its contents, and the objects that say so. `object` gives an object by its
/// name and kind, of at most so many bytes. A tree can name another one many times, so each name is counted as it is read, and what is
/// too much is not listed first.
pub fn files_of(
    rev: &str,
    mut object: impl FnMut(&str, &str, usize) -> Result<Vec<u8>, String>,
) -> Result<(Vec<(String, String)>, Objects), String> {
    let mut left = MAX_OBJECTS;
    let mut get = |name: &str, kind: &str| {
        let data = object(name, kind, left)?;
        if name_of(kind, &data) != name {
            return Err(format!("the {kind} {name} has other contents than its name says"));
        }
        left = left.checked_sub(data.len()).ok_or_else(too_many)?;
        Ok(data)
    };
    let commit = get(rev, "commit")?;
    let root = commit.strip_prefix(b"tree ").and_then(|c| c.get(..41)?.strip_suffix(b"\n"));
    let root = root.and_then(|n| std::str::from_utf8(n).ok()).ok_or_else(|| format!("the commit {rev} is damaged"))?.to_string();
    let mut trees: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let (mut files, mut seen, mut names) = (Vec::new(), 0, 0);
    // Each path of a file or a directory, by what it is where capitals do not count.
    let mut taken: HashMap<String, String> = HashMap::new();
    let mut todo = vec![(root, String::new())];
    while let Some((name, prefix)) = todo.pop() {
        if !trees.contains_key(&name) {
            let data = get(&name, "tree")?;
            trees.insert(name.clone(), data);
        }
        let found = entries(&trees[&name])?;
        seen += found.len();
        if seen > MAX_ENTRIES {
            return Err(too_many());
        }
        // Another package, whose files do not count ([`Tree::read`]).
        if !prefix.is_empty() && found.iter().any(|e| e.name == MANIFEST && e.is == Is::File) {
            continue;
        }
        for e in found {
            let path = format!("{prefix}{}", e.name);
            if let Some(why) = component_error(e.name) {
                return Err(format!("the path {path:?} {why}"));
            }
            names += path.len();
            if names > MAX_OBJECTS {
                return Err(too_many());
            }
            if path.len() > MAX_PATH {
                return Err(format!("a path of more than {MAX_PATH} bytes"));
            }
            // A submodule is not part of the package.
            if e.is == Is::Submodule || is_excluded_name(e.name) {
                continue;
            }
            if let Some(other) = taken.insert(folded(&path), path.clone()).filter(|other| *other != path) {
                return Err(format!(
                    "`{other}` and `{path}` differ only in their capitals, which Windows and macOS take for the same name"
                ));
            }
            match e.is {
                Is::Tree => todo.push((e.object, format!("{path}/"))),
                Is::File if files.len() >= MAX_FILES => return Err(too_many()),
                Is::File => files.push((path, e.object)),
                _ => return Err(format!("`{path}` is a symbolic link or a special file, which a package may not have")),
            }
        }
    }
    Ok((files, Objects { commit, trees }))
}

impl Objects {
    /// Whether `tree` has the files that the commit `rev` has, which is asked of nobody: the names of the objects prove it.
    fn prove(&self, rev: &str, tree: &Tree) -> Result<bool, String> {
        let none = || "an object of the commit is missing".to_string();
        let (files, _) = files_of(rev, |name, kind, _| match kind {
            "commit" => Ok(self.commit.clone()),
            _ => self.trees.get(name).cloned().ok_or_else(none),
        })?;
        let same = |(path, object): &(String, String)| tree.0.get(path).is_some_and(|data| name_of("blob", data) == *object);
        // As many, each there, and none twice.
        let paths: std::collections::BTreeSet<&str> = files.iter().map(|(p, _)| p.as_str()).collect();
        Ok(files.len() == tree.0.len() && paths.len() == files.len() && files.iter().all(same))
    }
}

/// What the cache knows about an address and a commit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Known {
    /// This commit was fetched from this address, and has these files.
    Proved,
    /// This commit was fetched from this address, and has other files.
    Other,
    /// Nothing, or what is there is damaged.
    Nothing,
}

const MARK: &str = "vow-commit-1";

/// The file with the record of a commit from an address, in the directory `from` of the cache.
fn place(cache: &Path, url: &str, rev: &str) -> PathBuf {
    cache.join("from").join(hex(&sha256(format!("{url}\n{rev}\n").as_bytes())))
}

/// Keeps that `url` gave the commit `rev`, with its objects.
#[cfg(not(target_arch = "wasm32"))]
pub fn keep(cache: &Path, url: &str, rev: &str, objects: &Objects) -> Result<(), String> {
    let path = place(cache, url, rev);
    let mut out = format!("{MARK}\n{url}\n{rev}\n").into_bytes();
    for o in std::iter::once(&objects.commit).chain(objects.trees.values()) {
        out.extend((o.len() as u64).to_le_bytes());
        out.extend(o);
    }
    let dir = path.parent().unwrap_or(cache);
    std::fs::create_dir_all(dir)
        .and_then(|()| crate::files::write_file(&path, &out, 0o644))
        .map_err(|e| format!("cannot write {}: {e}", path.display()))
}

/// The record of `url` and `rev`, if there is one.
fn kept(cache: &Path, url: &str, rev: &str) -> Option<Objects> {
    let path = place(cache, url, rev);
    if !path.symlink_metadata().is_ok_and(|m| m.is_file()) {
        return None;
    }
    // Eight bytes for each object, and no tree of a package is empty.
    let most = 2 * MAX_OBJECTS as u64;
    let mut data = Vec::new();
    std::fs::File::open(&path).ok()?.take(most).read_to_end(&mut data).ok()?;
    let mut rest = data.strip_prefix(format!("{MARK}\n{url}\n{rev}\n").as_bytes())?;
    let mut next = || {
        let (length, more) = rest.split_first_chunk::<8>()?;
        let (object, more) = more.split_at_checked(usize::try_from(u64::from_le_bytes(*length)).ok()?)?;
        rest = more;
        Some(object.to_vec())
    };
    let commit = next()?;
    let trees = std::iter::from_fn(next).map(|t| (name_of("tree", &t), t)).collect();
    Some(Objects { commit, trees })
}

/// What the cache knows about whether `tree` is the package at the commit `rev` of `url`. Somebody who can write to the cache can make it
/// forget, and say that another address had the commit; that a commit has files that it does not have, nobody can.
pub fn known(cache: &Path, url: &str, rev: &str, tree: &Tree) -> Known {
    match kept(cache, url, rev).map(|o| o.prove(rev, tree)) {
        Some(Ok(true)) => Known::Proved,
        Some(Ok(false)) => Known::Other,
        Some(Err(_)) | None => Known::Nothing,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha1_is_what_the_standard_says() {
        let of = |data: &[u8], cut: usize| {
            let mut h = Sha1::new();
            data.chunks(cut).for_each(|c| h.update(c));
            digits(&h.finish())
        };
        let million = vec![b'a'; 1_000_000];
        for (data, sum) in [
            (&b""[..], "da39a3ee5e6b4b0d3255bfef95601890afd80709"),
            (b"abc", "a9993e364706816aba3e25717850c26c9cd0d89d"),
            (b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", "84983e441c3bd26ebaae4aa1f95129e5e54670f1"),
            (&million, "34aa973cd4c4daa4f61eeb2bdbad27316534016f"),
        ] {
            for cut in [1, 55, 64, 65, 1000] {
                assert_eq!(of(data, cut), sum, "{cut}");
            }
        }
        // `git hash-object` of a file with `hi`, and of an empty tree.
        assert_eq!(name_of("blob", b"hi"), "32f95c0d1244a78b2be1bab8de17906fabb2c4a8");
        assert_eq!(name_of("tree", b""), "4b825dc642cb6eb9a060e54bf8d69288fbee4904");
    }

    fn entry(mode: &str, name: &str, object: &str) -> Vec<u8> {
        let mut e = format!("{mode} {name}\0").into_bytes();
        e.extend((0..20).map(|i| u8::from_str_radix(&object[2 * i..2 * i + 2], 16).expect("digits")));
        e
    }

    /// A store of objects with one commit, whose tree has these entries.
    #[derive(Default)]
    struct Store(BTreeMap<String, Vec<u8>>);

    impl Store {
        fn put(&mut self, kind: &str, data: Vec<u8>) -> String {
            let name = name_of(kind, &data);
            self.0.insert(name.clone(), data);
            name
        }

        fn commit(&mut self, entries: &[(&str, &str, &str)]) -> String {
            let tree = self.put("tree", entries.iter().flat_map(|(m, n, o)| entry(m, n, o)).collect());
            self.put("commit", format!("tree {tree}\nauthor x\n\nmessage\n").into_bytes())
        }

        fn files(&self, rev: &str) -> Result<(Vec<(String, String)>, Objects), String> {
            files_of(rev, |name, _, _| self.0.get(name).cloned().ok_or_else(|| "gone".into()))
        }
    }

    #[test]
    fn a_commit_proves_its_files_and_no_others() {
        let mut s = Store::default();
        let (pkg, a) = (s.put("blob", b"package a".to_vec()), s.put("blob", b"a".to_vec()));
        let sub = s.put("tree", entry("100644", "b.vow", &a));
        let nested = s.put("tree", [entry("120000", "link", &a), entry("100644", MANIFEST, &pkg)].concat());
        let rev = s.commit(&[
            ("40000", ".git", &sub),
            ("100775", "a.vow", &a),
            ("040000", "other", &nested),
            ("40000", "sub", &sub),
            ("160000", "module", &a),
            ("100644", MANIFEST, &pkg),
        ]);
        let (files, objects) = s.files(&rev).expect("a package");
        let mut paths: Vec<&str> = files.iter().map(|f| f.0.as_str()).collect();
        paths.sort_unstable();
        assert_eq!(paths, ["a.vow", "sub/b.vow", MANIFEST]);
        let tree = |files: &[(&str, &str)]| Tree(files.iter().map(|(p, d)| (p.to_string(), d.as_bytes().to_vec())).collect());
        let good = [("a.vow", "a"), ("sub/b.vow", "a"), (MANIFEST, "package a")];
        assert_eq!(objects.prove(&rev, &tree(&good)), Ok(true));
        assert_eq!(objects.prove(&rev, &tree(&good[1..])), Ok(false), "a file is missing");
        assert_eq!(objects.prove(&rev, &tree(&[&good[..], &[("c", "")]].concat())), Ok(false), "one more");
        assert_eq!(objects.prove(&rev, &tree(&[("a.vow", "b"), good[1], good[2]])), Ok(false), "other contents");
        // Objects of another commit, or none, prove nothing.
        let other = s.commit(&[("100644", MANIFEST, &pkg)]);
        assert!(objects.prove(&other, &tree(&good)).is_err());
        let mut less = objects.clone();
        less.trees.retain(|_, t| !t.starts_with(b"100644 b.vow"));
        assert!(less.prove(&rev, &tree(&good)).is_err());

        let cache = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../../target/tmp/commit-{}", std::process::id()));
        assert_eq!(known(&cache, "file:///a", &rev, &tree(&good)), Known::Nothing);
        keep(&cache, "file:///a", &rev, &objects).expect("writes");
        assert_eq!(known(&cache, "file:///a", &rev, &tree(&good)), Known::Proved);
        assert_eq!(known(&cache, "file:///a", &rev, &tree(&good[1..])), Known::Other);
        assert_eq!(known(&cache, "file:///b", &rev, &tree(&good)), Known::Nothing, "another address");
        assert_eq!(known(&cache, "file:///a", &other, &tree(&good)), Known::Nothing, "another commit");
        // The record of one commit in the place of another, one that is cut, and one with a byte changed.
        let (own, theirs) = (place(&cache, "file:///a", &rev), place(&cache, "file:///a", &other));
        let text = std::fs::read(&own).expect("the record");
        let moved = String::from_utf8_lossy(&text[..80]).replace(&rev, &other).into_bytes();
        std::fs::write(&theirs, [&moved[..80], &text[80..]].concat()).expect("write");
        assert_eq!(known(&cache, "file:///a", &other, &tree(&good)), Known::Nothing);
        for i in (0..text.len()).step_by(7) {
            std::fs::write(&own, &text[..i]).expect("write");
            assert_ne!(known(&cache, "file:///a", &rev, &tree(&good)), Known::Proved, "cut at {i}");
            let mut changed = text.clone();
            changed[i] ^= 1;
            std::fs::write(&own, &changed).expect("write");
            assert_ne!(known(&cache, "file:///a", &rev, &tree(&good)), Known::Proved, "changed at {i}");
        }
        std::fs::remove_dir_all(&cache).expect("rm");
    }

    #[test]
    fn two_names_that_are_one_elsewhere_are_refused() {
        let mut s = Store::default();
        let file = s.put("blob", b"a".to_vec());
        let sub = s.put("tree", entry("100644", "x.vow", &file));
        let same =
            [("D", "d"), ("a.vow", "A.vow"), ("\u{212a}.vow", "k.vow"), ("É", "é"), ("Straße", "STRASSE"), ("Maẞ", "maß"), ("σ", "ς")];
        for (a, b) in same {
            for modes in [["100644", "100644"], ["40000", "40000"], ["40000", "100644"]] {
                let object = |mode: &str| if mode == "40000" { &sub } else { &file }.clone();
                let rev = s.commit(&[(modes[0], a, &object(modes[0])), (modes[1], b, &object(modes[1])), ("100644", MANIFEST, &file)]);
                let said = s.files(&rev).expect_err(a);
                assert!(said.contains(&format!("`{a}` and `{b}` differ only in their capitals")), "{said}");
            }
        }
        for name in ["VOW.pkg", "vow.p\u{212a}g"] {
            let rev = s.commit(&[("100644", name, &file), ("100644", MANIFEST, &file)]);
            assert!(s.files(&rev).expect_err(name).contains("only in its capitals"), "{name}");
        }
        // The same name in two directories, and letters that no system takes for each other.
        let rev = s.commit(&[
            ("40000", "a", &sub),
            ("40000", "b", &sub),
            ("100644", "ı", &file),
            ("100644", "i", &file),
            ("100644", "ab", &file),
            ("160000", "AB", &file),
        ]);
        assert_eq!(s.files(&rev).map(|f| f.0.len()), Ok(5));
    }

    #[test]
    fn only_the_files_of_a_package_count() {
        let mut s = Store::default();
        let (file, sub) = (s.put("blob", b"a".to_vec()), s.put("tree", Vec::new()));
        let names: Vec<String> = (0..MAX_FILES).map(|i| format!("f{i:05}")).collect();
        let mut entries: Vec<_> = names.iter().map(|n| ("100644", n.as_str(), file.as_str())).collect();
        entries.extend([("40000", "sub", &*sub), ("160000", "submodule", &*file)]);
        let rev = s.commit(&entries);
        assert_eq!(s.files(&rev).map(|f| f.0.len()), Ok(MAX_FILES));
        entries.push(("100644", "z", &file));
        let rev = s.commit(&entries);
        assert_eq!(s.files(&rev).map(|f| f.0.len()), Err(too_many()));
    }

    #[test]
    fn a_tree_that_names_itself_many_times_is_given_up_early() {
        let mut s = Store::default();
        let blob = s.put("blob", b"x".to_vec());
        let mut tree = s.put("tree", (0..8).flat_map(|i| entry("100644", &format!("f{i}"), &blob)).collect());
        let mut empty = s.put("tree", Vec::new());
        for _ in 0..40 {
            tree = s.put("tree", (0..8).flat_map(|i| entry("40000", &format!("d{i}"), &tree)).collect());
            empty = s.put("tree", (0..8).flat_map(|i| entry("40000", &format!("d{i}"), &empty)).collect());
        }
        for t in [tree, empty] {
            let rev = s.commit(&[("40000", "sub", &t)]);
            let mut asked = 0;
            let all = files_of(&rev, |name, _, _| {
                asked += 1;
                s.0.get(name).cloned().ok_or_else(|| "gone".into())
            });
            assert_eq!(all.expect_err("too much"), too_many());
            assert!(asked < 50, "each tree is asked for once, not {asked} times");
        }
        // One that goes down and down.
        let mut deep = s.put("tree", entry("100644", "f", &blob));
        for _ in 0..3000 {
            deep = s.put("tree", entry("40000", "d", &deep));
        }
        let rev = s.commit(&[("40000", "sub", &deep)]);
        assert!(s.files(&rev).expect_err("too deep").contains("4096"));
    }
}
