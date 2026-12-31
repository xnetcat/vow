//! Directories of a cache, whom they belong to, and how large they may become.
//!
//! What is in a cache is believed, so nothing of it counts when others can write to it or to one of its directories:
//! [`open`] makes them for the user alone, and refuses what others can write to. Vow 0.1.0 made `.vow-cache` with the rights that all
//! new directories get, on many systems the group's too. Of a directory with this name others lose the right to write.
//! What they could put there before is no danger: it lacks the code that is described below, as does what came with a cloned
//! repository. Between that and the last use of an entry the directories are found by their names. So whoever can rename the cache itself has to be trusted: who can write to the
//! directory it is in, which for most is that of the program, or to one above.
//!
//! A [`Shelf`] is such a directory with one file per key: a mark that names the kind of entry, the key, the contents
//! and a code of all three that only the user's key makes (`key.rs`). What does not fit together counts as nothing. Files are written under
//! another name and renamed, so that who reads sees all of one or nothing. What came into a cache from elsewhere can be a link or a pipe:
//! [`regular`] opens neither, and nothing is done to a file before its code fits.
//!
//! [`tidy`] keeps the cache below [`MOST`]. Each use of an entry that has not been used for a day renews the time of its
//! file, and what was not used for longest goes first. A cache can be put anywhere, so files that no cache wrote stay.

use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

use vow_core::sha256::hex;

use crate::key::Key;

/// The most bytes that the files of a cache take on the disk, about.
pub const MOST: u64 = 512 << 20;
/// Larger entries are not read.
const MAX_FILE: u64 = 256 << 20;
/// An entry that was used counts as used now if its time is older than this.
const DAY: Duration = Duration::from_secs(24 * 60 * 60);
/// After how many bytes written a process looks after the size without being asked.
const OFTEN: u64 = 32 << 20;
/// Holds how much the entries take, about.
const SIZE: &str = ".vow-size";
/// What every entry starts with, of whatever kind and version.
const ENTRY: &[u8] = b"VOW";
/// What the names of the directories of a cache start with, now and in other versions. A number follows.
const KINDS: [&str; 7] = ["v", "tests-", "last-", "runs-", "units-", "said-", "code-"];

/// The name of a cache that nobody chose, so that nothing else is in it.
pub const USUAL: &str = ".vow-cache";

/// The directory `name` in the cache `cache`, and the key that its entries are written with. Both directories are made for their user
/// alone if they are not there, and closed to others if the cache has the [`USUAL`] name. An error, which says what it is about, when others can write
/// to one of them, when it is another user's or a link, or when there is no key. Then nothing is made in the cache.
pub fn open(cache: &Path, name: &str) -> io::Result<(PathBuf, Key)> {
    debug_assert!(is_ours(name), "{name}: nobody would remove old entries");
    // Without a `/` at the end, which would follow a link.
    let cache: PathBuf = cache.components().collect();
    let above = cache.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    fs::create_dir_all(above).map_err(|e| at(above, &e))?;
    let key = Key::mine(above)?;
    let dir = cache.join(name);
    for d in [&cache, &dir] {
        #[cfg(unix)]
        if cache.ends_with(USUAL) {
            close(d);
        }
        private(d)?;
    }
    Ok((dir, key))
}

/// Takes the right to write to the directory `dir` from others, if it is there, no link and this user's. [`private`] looks whether that worked.
#[cfg(unix)]
fn close(dir: &Path) {
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
    if !fs::symlink_metadata(dir).is_ok_and(|found| found.is_dir()) {
        return;
    }
    // By the open directory and not by its name, which others could give to a link meanwhile.
    let Ok(open) = File::options().read(true).custom_flags(CAREFUL).open(dir) else { return };
    let Ok(found) = open.metadata() else { return };
    if found.is_dir() && found.uid() == user() && found.mode() & 0o022 != 0 {
        let _ = open.set_permissions(fs::Permissions::from_mode(found.mode() & 0o7777 & !0o022));
    }
}

fn at(dir: &Path, e: &io::Error) -> io::Error {
    io::Error::new(e.kind(), format!("{}: {e}", dir.display()))
}

pub(crate) fn private(dir: &Path) -> io::Result<()> {
    #[cfg_attr(not(unix), allow(unused_mut))]
    let mut make = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut make, 0o700);
    match make.create(dir) {
        Err(e) if e.kind() != io::ErrorKind::AlreadyExists => return Err(at(dir, &e)),
        _ => {}
    }
    // Not `metadata`: a link of somebody else could lead to a directory of the user's that has other things in it.
    let found = fs::symlink_metadata(dir).map_err(|e| at(dir, &e))?;
    if !found.is_dir() {
        return Err(io::Error::other(format!("{} is not a directory", dir.display())));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if found.uid() != user() {
            return Err(io::Error::other(format!("{} belongs to another user", dir.display())));
        }
        if found.mode() & 0o022 != 0 {
            let dir = dir.display();
            return Err(io::Error::other(format!("others can write to {dir}; `chmod go-w {dir}` keeps them out")));
        }
    }
    Ok(())
}

/// The user this process acts for.
#[cfg(unix)]
pub(crate) fn user() -> u32 {
    extern "C" {
        fn geteuid() -> u32;
    }
    // SAFETY: the call has no arguments and always succeeds.
    unsafe { geteuid() }
}

/// A directory of entries of one kind.
#[derive(Clone, Debug)]
pub struct Shelf {
    dir: PathBuf,
    mark: [u8; 8],
    mine: Key,
}

impl Shelf {
    /// The directory `name` in the cache `cache`, whose entries start with `mark`.
    pub fn open(cache: &Path, name: &str, mark: &[u8; 8]) -> io::Result<Shelf> {
        let (dir, mine) = open(cache, name)?;
        Ok(Shelf { dir, mark: *mark, mine })
    }

    /// The file for `key`.
    pub fn path(&self, key: &[u8; 32]) -> PathBuf {
        self.dir.join(hex(key))
    }

    /// What was kept for `key`, if it is there and whole.
    pub fn get(&self, key: &[u8; 32]) -> Option<Vec<u8>> {
        let (mut file, used) = read(&self.path(key))?;
        let head = self.mark.len() + key.len();
        let end = file.len().checked_sub(32).filter(|end| *end >= head)?;
        let whole = file[..8] == self.mark && file[8..head] == *key && self.mine.fits(&file[end..], &[&file[..end]]);
        whole.then(|| {
            used.now();
            file.truncate(end);
            file.drain(..head);
            file
        })
    }

    /// Keeps `contents` for `key`. When that is not possible it is not kept, and nothing half written is left.
    pub fn put(&self, key: &[u8; 32], contents: &[u8]) -> bool {
        let file = [&self.mark[..], key, contents, &self.mine.code(&[&self.mark, key, contents])].concat();
        write(&self.dir, &self.path(key), &file).is_ok()
    }

    /// Forgets `key`.
    pub fn forget(&self, key: &[u8; 32]) {
        let _ = fs::remove_file(self.path(key));
    }
}

/// For `open`: a link is an error, and a pipe is not waited for (`O_NOFOLLOW | O_NONBLOCK`). 0 where the numbers are not known.
const CAREFUL: i32 = if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
    0o400_000 | 0o4_000
} else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
    0o100_000 | 0o4_000
} else if cfg!(any(target_os = "macos", target_os = "freebsd")) {
    0x100 | 0x4
} else {
    0
};

/// Opens `path` as `how` says, if it is a regular file itself.
pub(crate) fn regular(path: &Path, how: &mut fs::OpenOptions) -> io::Result<(File, fs::Metadata)> {
    let none = || io::Error::other("not a regular file");
    if CAREFUL == 0 && fs::symlink_metadata(path).is_ok_and(|m| !m.is_file()) {
        return Err(none());
    }
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::custom_flags(how, CAREFUL);
    let file = how.open(path)?;
    let found = file.metadata()?;
    if found.is_file() {
        Ok((file, found))
    } else {
        Err(none())
    }
}

/// An entry that was read and may be anything yet.
pub(crate) struct Used(Option<File>);

impl Used {
    /// It is an entry of this user, so it counts as used now.
    pub(crate) fn now(self) {
        if let Some(f) = self.0 {
            let _ = f.set_modified(SystemTime::now());
        }
    }
}

/// The bytes of the file of an entry. Nothing is changed before [`Used::now`].
pub(crate) fn read(path: &Path) -> Option<(Vec<u8>, Used)> {
    let mut how = File::options();
    how.read(true);
    // Who changes the time of a file has to say so when it is opened: GENERIC_READ and FILE_WRITE_ATTRIBUTES.
    #[cfg(windows)]
    std::os::windows::fs::OpenOptionsExt::access_mode(&mut how, 0x8000_0000 | 0x100);
    let (mut f, found) = regular(path, &mut how).ok()?;
    if found.len() > MAX_FILE {
        return None;
    }
    let mut bytes = Vec::with_capacity(usize::try_from(found.len()).ok()? + 1);
    Read::by_ref(&mut f).take(MAX_FILE + 1).read_to_end(&mut bytes).ok()?;
    let old = found.modified().is_ok_and(|t| t.elapsed().is_ok_and(|e| e > DAY));
    (bytes.len() as u64 <= MAX_FILE).then_some((bytes, Used(old.then_some(f))))
}

static WRITTEN: AtomicU64 = AtomicU64::new(0);
static NAMES: AtomicU64 = AtomicU64::new(0);

/// Replaces `path`, a file of the directory `dir`, by one with `bytes`. On error nothing is left behind but possibly the
/// old one.
pub(crate) fn write(dir: &Path, path: &Path, bytes: &[u8]) -> io::Result<()> {
    let n = NAMES.fetch_add(1, Ordering::Relaxed);
    let new = dir.join(format!(".tmp-{}-{n}", std::process::id()));
    let r = (|| {
        // Closed before it is renamed.
        File::create_new(&new)?.write_all(bytes)?;
        fs::rename(&new, path)
    })();
    if r.is_err() {
        let _ = fs::remove_file(&new);
        return r;
    }
    // A file takes whole blocks.
    let size = (bytes.len() as u64).div_ceil(4096) * 4096;
    if WRITTEN.fetch_add(size, Ordering::Relaxed) + size >= OFTEN {
        if let Some(cache) = dir.parent() {
            tidy(cache, MOST);
        }
    }
    Ok(())
}

/// Removes the entries of the cache `cache` that were not used for longest when it takes more than `most` bytes, until
/// it takes half of that. What it takes is counted when this process or one before it wrote so much that it can be over;
/// a process that wrote nothing does nothing here.
pub fn tidy(cache: &Path, most: u64) {
    let written = WRITTEN.swap(0, Ordering::Relaxed);
    if written == 0 {
        return;
    }
    let file = cache.join(SIZE);
    let there = fs::symlink_metadata(&file).ok();
    let text = regular(&file, File::options().read(true)).ok().and_then(|(f, _)| {
        let mut text = String::new();
        // No number is longer, and something else can be of any size.
        f.take(32).read_to_string(&mut text).ok().map(|_| text)
    });
    // Nothing depends on the number but when it is counted again.
    let before = text.as_ref().and_then(|t| t.trim().parse::<u64>().ok());
    let time = there.as_ref().and_then(|m| m.modified().ok()).filter(|t| t.elapsed().is_ok_and(|e| e < 7 * DAY));
    let now = before.filter(|_| time.is_some()).map(|b| b.saturating_add(written)).filter(|now| *now <= most);
    let counted = now.is_none();
    let now = now.unwrap_or_else(|| sweep(cache, most));
    // A file that is something else is not written over.
    if there.is_some() && before.is_none() && text.is_none_or(|t| !t.is_empty()) {
        return;
    }
    let written = regular(&file, File::options().write(true).create(true).truncate(false)).and_then(|(mut f, _)| {
        f.set_len(0)?;
        f.write_all(now.to_string().as_bytes()).map(|()| f)
    });
    if let (Ok(f), Some(time), false) = (written, time, counted) {
        // It stays as old as the last count.
        let _ = f.set_modified(time);
    }
}

/// Whether `name` is that of a directory of a cache.
pub fn is_ours(name: &str) -> bool {
    KINDS.iter().filter_map(|k| name.strip_prefix(k)).any(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// Whether a cache gives such a name to an entry: its key.
fn is_key(name: &str) -> bool {
    name.len() == 64 && name.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Whether a cache writes an entry under such a name first: numbers, in other versions after the key, or the other way round.
fn is_unfinished(name: &str) -> bool {
    let numbers = |s: &str| s.split('-').all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
    match name.strip_prefix(".tmp-") {
        Some(rest) => numbers(rest.split_once('-').filter(|(key, _)| is_key(key)).map_or(rest, |(_, r)| r)),
        None => name.split_once('.').is_some_and(|(key, rest)| is_key(key) && numbers(rest)),
    }
}

/// Counts what the entries take and removes old ones if that is more than `most`. Returns what is left.
fn sweep(cache: &Path, most: u64) -> u64 {
    let mut found: Vec<(SystemTime, u64, PathBuf)> = Vec::new();
    let mut total = 0u64;
    for dir in fs::read_dir(cache).into_iter().flatten().flatten() {
        let ours = dir.file_name().to_str().is_some_and(is_ours) && dir.file_type().is_ok_and(|t| t.is_dir());
        if !ours {
            continue;
        }
        for f in fs::read_dir(dir.path()).into_iter().flatten().flatten() {
            let name = f.file_name();
            let (entry, unfinished) = name.to_str().map_or((false, false), |n| (is_key(n), is_unfinished(n)));
            let Ok(m) = f.metadata() else { continue };
            if !m.is_file() || !(entry || unfinished) {
                continue;
            }
            #[cfg(unix)]
            let size = std::os::unix::fs::MetadataExt::blocks(&m) * 512;
            #[cfg(not(unix))]
            let size = m.len();
            // What a process that was stopped did not finish.
            if unfinished {
                if m.modified().is_ok_and(|t| t.elapsed().is_ok_and(|e| e > DAY)) {
                    let _ = fs::remove_file(f.path());
                }
                continue;
            }
            total += size;
            found.push((m.modified().unwrap_or(SystemTime::UNIX_EPOCH), size, f.path()));
        }
    }
    if total <= most {
        return total;
    }
    // Now some will go, so the names are not enough.
    found.retain(|(_, size, path)| {
        let mut start = [0; ENTRY.len()];
        let is = regular(path, File::options().read(true)).and_then(|(mut f, _)| f.read_exact(&mut start)).is_ok() && start == *ENTRY;
        total -= if is { 0 } else { *size };
        is
    });
    found.sort();
    for (_, size, path) in found {
        if total <= most / 2 {
            break;
        }
        if fs::remove_file(path).is_ok() {
            total -= size;
        }
    }
    total
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Dir(PathBuf);

    impl Dir {
        fn new(tag: &str) -> Dir {
            let d = std::env::temp_dir().join(format!("vow-shelf-{tag}-{}", std::process::id()));
            let _ = fs::remove_dir_all(&d);
            private(&d).expect("mkdir");
            Dir(d)
        }
    }

    impl Drop for Dir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn an_entry_that_is_damaged_or_in_the_place_of_another_is_none() {
        let d = Dir::new("damaged");
        let shelf = Shelf::open(&d.0, "runs-1", b"VOWTRY01").expect("opens");
        let (key, other) = ([7; 32], [8; 32]);
        for contents in [&b""[..], b"some contents"] {
            assert!(shelf.put(&key, contents));
            assert_eq!(shelf.get(&key).as_deref(), Some(contents));
            let file = fs::read(shelf.path(&key)).expect("the entry");
            for i in 0..file.len() {
                fs::write(shelf.path(&key), &file[..i]).expect("write");
                assert_eq!(shelf.get(&key), None, "cut at {i}");
                let mut changed = file.clone();
                changed[i] ^= 1;
                fs::write(shelf.path(&key), &changed).expect("write");
                assert_eq!(shelf.get(&key), None, "changed at {i}");
            }
            fs::write(shelf.path(&key), [&file[..], b"x"].concat()).expect("write");
            assert_eq!(shelf.get(&key), None, "longer");
            fs::write(shelf.path(&other), &file).expect("write");
            assert_eq!(shelf.get(&other), None, "under the name of another");
            let of_another_kind = Shelf::open(&d.0, "runs-1", b"VOWTRY02").expect("opens");
            fs::write(shelf.path(&key), &file).expect("write");
            assert_eq!(of_another_kind.get(&key), None);
        }
        shelf.forget(&key);
        assert_eq!(shelf.get(&key), None);
    }

    #[cfg(unix)]
    #[test]
    fn a_directory_that_others_can_write_to_is_refused() {
        use std::os::unix::fs::PermissionsExt;
        let d = Dir::new("others");
        let mode = |p: &Path, m| fs::set_permissions(p, fs::Permissions::from_mode(m)).expect("chmod");
        let open = || Shelf::open(&d.0, "runs-1", b"VOWTRY01");
        let shelf = open().expect("made");
        assert_eq!(fs::metadata(&shelf.dir).expect("there").permissions().mode() & 0o777, 0o700);
        for (m, good) in [(0o755, true), (0o775, false), (0o757, false), (0o777, false), (0o700, true)] {
            mode(&shelf.dir, m);
            assert_eq!(open().is_ok(), good, "{m:o}");
        }
        // The same for the cache itself, whose directories others could exchange.
        for (m, good) in [(0o755, true), (0o775, false), (0o757, false), (0o777, false), (0o1777, false), (0o700, true)] {
            mode(&d.0, m);
            assert_eq!(open().is_ok(), good, "{m:o} for the cache");
        }
        let link = d.0.with_extension("link");
        let _ = fs::remove_file(&link);
        std::os::unix::fs::symlink(&d.0, &link).expect("link");
        for path in [link.clone(), link.join("")] {
            assert!(Shelf::open(&path, "runs-1", b"VOWTRY01").is_err(), "a link to a cache: {}", path.display());
        }
        fs::remove_file(&link).expect("rm");
        fs::rename(&shelf.dir, d.0.join("elsewhere")).expect("mv");
        std::os::unix::fs::symlink("elsewhere", &shelf.dir).expect("link");
        assert!(open().is_err(), "a link");
        // `/` is another user's, unless this is root's own test.
        if user() != 0 {
            assert!(private(Path::new("/usr")).is_err());
        }
    }

    /// As Vow 0.1.0 left it where new directories are open to the group.
    #[cfg(unix)]
    #[test]
    fn a_cache_with_the_usual_name_is_closed_to_others() {
        use std::os::unix::fs::PermissionsExt;
        let d = Dir::new("usual");
        let set = |p: &Path, m| fs::set_permissions(p, fs::Permissions::from_mode(m)).expect("chmod");
        let mode = |p: &Path| fs::metadata(p).expect("there").permissions().mode() & 0o7777;
        let cache = d.0.join(USUAL);
        let (old, kind) = (cache.join("v1"), cache.join("runs-1"));
        [&cache, &old, &kind].iter().for_each(|p| fs::create_dir(p).expect("mkdir"));
        let open = |p: &Path| Shelf::open(p, "runs-1", b"VOWTRY01");
        for (before, after) in [(0o775, 0o755), (0o777, 0o755), (0o1777, 0o1755), (0o770, 0o750), (0o700, 0o700)] {
            [&cache, &old, &kind].iter().for_each(|p| set(p, before));
            let shelf = open(&cache).expect("opens");
            assert_eq!([&cache, &kind].map(|p| mode(p)), [after; 2], "{before:o}");
            // Of what this version does not use nothing is changed.
            assert_eq!(mode(&old), before);
            assert!(shelf.put(&[7; 32], b"some") && shelf.get(&[7; 32]).is_some());
        }
        set(&cache, 0o755);
        // What a link leads to is not touched, neither by the name of the cache nor by that of a directory in it.
        let other = d.0.join("other");
        fs::create_dir(&other).expect("mkdir");
        set(&other, 0o775);
        fs::remove_dir_all(&kind).expect("rm");
        std::os::unix::fs::symlink(&other, &kind).expect("link");
        assert!(open(&cache).is_err());
        let linked = d.0.join("linked").join(USUAL);
        fs::create_dir(linked.parent().expect("above")).expect("mkdir");
        std::os::unix::fs::symlink(&other, &linked).expect("link");
        assert!(open(&linked).is_err());
        assert_eq!(mode(&other), 0o775);
        // Somebody chose another name, and may share what is there.
        assert!(open(&other).is_err());
        assert_eq!(mode(&other), 0o775);
    }

    /// Entries of every kind count, those of other versions too.
    #[test]
    fn every_directory_of_a_cache_is_kept_small() {
        let d = Dir::new("kinds");
        for (k, kind) in KINDS.iter().enumerate() {
            let shelf = Shelf::open(&d.0, &format!("{kind}{k}"), b"VOWTRY01").expect("opens");
            assert!(shelf.put(&[1; 32], &[1; 10_000]));
        }
        assert!(sweep(&d.0, 1 << 20) >= 10_000 * KINDS.len() as u64);
        assert_eq!(sweep(&d.0, 0), 0, "all of it can go");
    }

    /// A cache may be told to be where other things are, whose names look like its own.
    #[test]
    fn files_that_no_cache_wrote_stay() {
        let d = Dir::new("foreign");
        let shelf = Shelf::open(&d.0, "units-1", b"VOWTRY01").expect("opens");
        let v1 = d.0.join("v1");
        fs::create_dir(&v1).expect("mkdir");
        let old =
            |p: &Path| File::options().write(true).open(p).and_then(|f| f.set_modified(SystemTime::now() - 30 * DAY)).expect("its time");
        let hash = hex(&[9; 32]);
        let names = ["holiday.mov", "size", ".tmp-draft", ".tmp-", ".tmp-1-x", "a.1-2", &hash, &hash[1..], &format!("{hash}.txt")];
        let mut foreign: Vec<PathBuf> = names.iter().flat_map(|n| [v1.join(n), shelf.dir.join(n), d.0.join(n)]).collect();
        // Below them nothing is looked at.
        fs::create_dir(v1.join("deep")).expect("mkdir");
        foreign.push(v1.join("deep").join(&hash));
        for f in &foreign {
            fs::write(f, vec![1; 100_000]).expect("write");
            old(f);
        }
        let ours = [hash.replace("09", "0a"), ".tmp-12-3".into(), format!(".tmp-{hash}-12-3"), format!("{hash}.12-3")];
        for f in ours.iter().map(|n| v1.join(n)) {
            fs::write(&f, [ENTRY, &[1; 10_000]].concat()).expect("write");
            old(&f);
        }
        assert!(shelf.put(&[1; 32], &[1; 10_000]));
        assert_eq!(sweep(&d.0, 0), 0, "nothing of ours is left");
        assert!(ours.iter().all(|n| !v1.join(n).exists()) && !shelf.path(&[1; 32]).exists());
        assert!(foreign.iter().all(|f| fs::read(f).is_ok_and(|b| b == vec![1; 100_000])));
    }

    /// The only test that counts here what was written: that is one number for the process.
    #[test]
    fn what_a_cache_takes_is_noted_in_a_file_of_its_own() {
        let d = Dir::new("counter");
        let shelf = Shelf::open(&d.0, "units-1", b"VOWTRY01").expect("opens");
        let file = d.0.join(SIZE);
        let count = || {
            assert!(shelf.put(&[1; 32], &[1; 10_000]));
            tidy(&d.0, 1 << 30);
            fs::read_to_string(&file)
        };
        let first: u64 = count().expect("made").parse().expect("a number");
        assert!(first >= 10_000);
        assert!(count().expect("there").parse::<u64>().expect("a number") > first, "added");
        fs::write(&file, "").expect("write");
        assert!(count().expect("there").parse::<u64>().is_ok(), "a process was stopped when it wrote it");
        fs::write(&file, "my notes").expect("write");
        assert_eq!(count().expect("there"), "my notes");
        let long = "1".repeat(1 << 20);
        fs::write(&file, &long).expect("write");
        assert!(count().expect("there") == long, "no number is so long");
        // A number that came with somebody else's files: it only says when to count.
        fs::write(&file, u64::MAX.to_string()).expect("write");
        assert!(count().expect("there").parse::<u64>().expect("a number") < 1 << 30, "counted again");
        assert!(shelf.get(&[1; 32]).is_some(), "nothing is removed for it");
        fs::remove_file(&file).expect("rm");
        fs::write(d.0.join("elsewhere"), "7").expect("write");
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("elsewhere", &file).expect("link");
            assert_eq!(count().expect("there"), "7", "a link is not followed");
            fs::remove_file(&file).expect("rm");
            pipe(&file);
            assert!(shelf.put(&[1; 32], &[1; 10_000]));
            tidy(&d.0, 1 << 30);
            assert!(!fs::symlink_metadata(&file).expect("there").is_file(), "a pipe is not waited for");
        }
    }

    #[test]
    fn what_was_not_used_for_longest_goes() {
        let d = Dir::new("old");
        let shelf = Shelf::open(&d.0, "units-1", b"VOWTRY01").expect("opens");
        let foreign = d.0.join("vx1");
        fs::create_dir(&foreign).expect("mkdir");
        fs::write(foreign.join("mine"), vec![0; 100_000]).expect("write");
        let age = |k: &[u8; 32], days: u32| {
            let f = File::options().write(true).open(shelf.path(k)).expect("the entry");
            f.set_modified(SystemTime::now() - DAY * days).expect("its time");
        };
        for k in 0..10u8 {
            assert!(shelf.put(&[k; 32], &[1; 10_000]));
            age(&[k; 32], 30 - u32::from(k));
        }
        assert!(shelf.get(&[0; 32]).is_some(), "used now");
        assert!(sweep(&d.0, 1 << 20) >= 100_000);
        assert!((0..10u8).all(|k| shelf.path(&[k; 32]).exists()), "there is room for all");
        let left = sweep(&d.0, 80_000);
        assert!(left <= 40_000, "{left}");
        let there: Vec<u8> = (0..10).filter(|k| shelf.path(&[*k; 32]).exists()).collect();
        assert!(there.contains(&0) && there.contains(&9) && !there.contains(&1), "{there:?}");
        assert!(foreign.join("mine").exists(), "a directory that is not of a cache");
    }

    #[cfg(unix)]
    fn pipe(at: &Path) {
        assert!(std::process::Command::new("mkfifo").arg(at).status().expect("mkfifo").success());
    }

    /// What came with somebody else's files can be a link or a pipe, or a file whose time says something.
    #[cfg(unix)]
    #[test]
    fn nothing_is_done_to_what_is_no_entry() {
        let d = Dir::new("strange");
        let shelf = Shelf::open(&d.0.join("cache"), "runs-1", b"VOWTRY01").expect("opens");
        let (key, long_ago) = ([7; 32], SystemTime::UNIX_EPOCH + 1_000 * DAY);
        let old = |p: &Path| File::options().write(true).open(p).and_then(|f| f.set_modified(long_ago)).expect("its time");
        let time = |p: &Path| fs::metadata(p).and_then(|m| m.modified()).expect("its time");
        assert!(shelf.put(&key, b"some contents"));
        let (at, good) = (shelf.path(&key), fs::read(shelf.path(&key)).expect("the entry"));
        // A link to a file of the user, also when that would be right.
        let outside = d.0.join("outside");
        for text in [&b"a letter"[..], &good] {
            fs::write(&outside, text).expect("write");
            old(&outside);
            fs::remove_file(&at).expect("rm");
            std::os::unix::fs::symlink(&outside, &at).expect("link");
            assert_eq!(shelf.get(&key), None);
            assert_eq!(time(&outside), long_ago);
        }
        // Another name of that file, with something that is no entry.
        fs::write(&outside, "a letter").expect("write");
        old(&outside);
        fs::remove_file(&at).expect("rm");
        fs::hard_link(&outside, &at).expect("link");
        assert_eq!(shelf.get(&key), None);
        assert_eq!(time(&outside), long_ago);
        // Only an entry counts as used.
        fs::remove_file(&at).expect("rm");
        fs::write(&at, &good).expect("write");
        old(&at);
        assert!(shelf.get(&key).is_some() && time(&at) > long_ago);
        // A pipe that nobody writes to.
        fs::remove_file(&at).expect("rm");
        pipe(&at);
        assert_eq!(shelf.get(&key), None);
        assert!(shelf.put(&key, b"some contents") && shelf.get(&key).is_some(), "a pipe is replaced");
    }
}
