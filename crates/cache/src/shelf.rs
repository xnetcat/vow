//! Directories of a cache, whom they belong to, and how large they may become.
//!
//! What is in a cache is believed, so a directory of it counts only when nobody but its user can write to it: it is
//! made that way ([`private`]), and one that others could have written to is refused. The directory above it does not
//! matter: whoever can write there can put another directory in the place of ours, but not one that is the user's.
//!
//! A [`Shelf`] is such a directory with one file per key: a mark that names the kind of entry, the key, the contents
//! and the SHA-256 of key and contents. What does not fit together counts as nothing. Files are written under
//! another name and renamed, so that who reads sees all of one or nothing.
//!
//! [`tidy`] keeps the cache below [`MOST`]. Each use of an entry that has not been used for a day renews the time of its
//! file, and what was not used for longest goes first.

use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

use vow_core::sha256::{hex, Sha256};

/// The most bytes that the files of a cache take on the disk, about.
pub const MOST: u64 = 512 << 20;
/// Larger entries are not read.
const MAX_FILE: u64 = 256 << 20;
/// An entry that was used counts as used now if its time is older than this.
const DAY: Duration = Duration::from_secs(24 * 60 * 60);
/// After how many bytes written a process looks after the size without being asked.
const OFTEN: u64 = 32 << 20;
/// Holds how much the entries take, about.
const SIZE: &str = "size";
/// What the names of the directories of a cache start with, now and in other versions. A number follows.
const KINDS: [&str; 4] = ["v", "tests-", "runs-", "units-"];

/// Makes the directory `dir`, for its user alone, unless it is there. An error when others can write to it, or it is
/// another user's.
pub fn private(dir: &Path) -> io::Result<()> {
    if let Some(above) = dir.parent() {
        fs::create_dir_all(above)?;
    }
    #[cfg_attr(not(unix), allow(unused_mut))]
    let mut make = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut make, 0o700);
    match make.create(dir) {
        Err(e) if e.kind() != io::ErrorKind::AlreadyExists => return Err(e),
        _ => {}
    }
    // Not `metadata`: a link of somebody else could lead to a directory of the user's that has other things in it.
    let found = fs::symlink_metadata(dir)?;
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
            return Err(io::Error::other(format!("others can write to {}", dir.display())));
        }
    }
    Ok(())
}

/// The user this process acts for.
#[cfg(unix)]
fn user() -> u32 {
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
}

impl Shelf {
    /// The directory `name` in the cache `cache`, whose entries start with `mark`.
    pub fn open(cache: &Path, name: &str, mark: &[u8; 8]) -> io::Result<Shelf> {
        let dir = cache.join(name);
        private(&dir)?;
        Ok(Shelf { dir, mark: *mark })
    }

    /// The file for `key`.
    pub fn path(&self, key: &[u8; 32]) -> PathBuf {
        self.dir.join(hex(key))
    }

    fn sum(key: &[u8; 32], contents: &[u8]) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(key);
        h.update(contents);
        h.finish()
    }

    /// What was kept for `key`, if it is there and whole.
    pub fn get(&self, key: &[u8; 32]) -> Option<Vec<u8>> {
        let mut file = read(&self.path(key))?;
        let head = self.mark.len() + key.len();
        let end = file.len().checked_sub(32).filter(|end| *end >= head)?;
        let whole = file[..8] == self.mark && file[8..head] == *key && file[end..] == Self::sum(key, &file[head..end]);
        whole.then(|| {
            file.truncate(end);
            file.drain(..head);
            file
        })
    }

    /// Keeps `contents` for `key`. When that is not possible it is not kept, and nothing half written is left.
    pub fn put(&self, key: &[u8; 32], contents: &[u8]) -> bool {
        let file = [&self.mark[..], key, contents, &Self::sum(key, contents)].concat();
        write(&self.dir, &self.path(key), &file).is_ok()
    }

    /// Forgets `key`.
    pub fn forget(&self, key: &[u8; 32]) {
        let _ = fs::remove_file(self.path(key));
    }
}

/// The bytes of an entry, which counts as used from now on.
pub(crate) fn read(path: &Path) -> Option<Vec<u8>> {
    let mut f = File::open(path).ok()?;
    let found = f.metadata().ok()?;
    if !found.is_file() || found.len() > MAX_FILE {
        return None;
    }
    if found.modified().is_ok_and(|t| t.elapsed().is_ok_and(|e| e > DAY)) {
        let _ = f.set_modified(SystemTime::now());
    }
    let mut bytes = Vec::with_capacity(usize::try_from(found.len()).ok()? + 1);
    Read::by_ref(&mut f).take(MAX_FILE + 1).read_to_end(&mut bytes).ok()?;
    (bytes.len() as u64 <= MAX_FILE).then_some(bytes)
}

static WRITTEN: AtomicU64 = AtomicU64::new(0);
static NAMES: AtomicU64 = AtomicU64::new(0);

/// Replaces `path`, a file of the directory `dir`, by one with `bytes`. On error nothing is left behind but possibly the
/// old one.
pub(crate) fn write(dir: &Path, path: &Path, bytes: &[u8]) -> io::Result<()> {
    let n = NAMES.fetch_add(1, Ordering::Relaxed);
    let new = dir.join(format!(".tmp-{}-{n}", std::process::id()));
    let r = (|| {
        let mut f = File::create_new(&new)?;
        f.write_all(bytes)?;
        drop(f);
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
    // Nothing depends on the number but when it is counted again.
    let before = fs::read_to_string(&file).ok().and_then(|t| t.trim().parse::<u64>().ok());
    let recent = fs::metadata(&file).and_then(|m| m.modified()).is_ok_and(|t| t.elapsed().is_ok_and(|e| e < 7 * DAY));
    let now = before.filter(|_| recent).map(|b| b.saturating_add(written)).filter(|now| *now <= most);
    let now = now.unwrap_or_else(|| sweep(cache, most));
    // One that stays is as old as the last count, which was then.
    if before.is_some() && recent && now <= most {
        let time = fs::metadata(&file).and_then(|m| m.modified());
        if fs::write(&file, now.to_string()).is_ok() {
            if let (Ok(time), Ok(f)) = (time, File::options().write(true).open(&file)) {
                let _ = f.set_modified(time);
            }
        }
    } else {
        let _ = fs::write(&file, now.to_string());
    }
}

/// Whether `name` is that of a directory of a cache.
fn is_ours(name: &str) -> bool {
    KINDS.iter().filter_map(|k| name.strip_prefix(k)).any(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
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
            let Ok(m) = f.metadata() else { continue };
            if !m.is_file() {
                continue;
            }
            #[cfg(unix)]
            let size = std::os::unix::fs::MetadataExt::blocks(&m) * 512;
            #[cfg(not(unix))]
            let size = m.len();
            // What a process that was stopped did not finish.
            let stale = f.file_name().to_str().is_some_and(|n| n.starts_with(".tmp-"))
                && m.modified().is_ok_and(|t| t.elapsed().is_ok_and(|e| e > DAY));
            if stale && fs::remove_file(f.path()).is_ok() {
                continue;
            }
            total += size;
            found.push((m.modified().unwrap_or(SystemTime::UNIX_EPOCH), size, f.path()));
        }
    }
    if total <= most {
        return total;
    }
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
            fs::create_dir_all(&d).expect("mkdir");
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
        // It does not matter who can write above it.
        mode(&d.0, 0o777);
        let open = || Shelf::open(&d.0, "runs-1", b"VOWTRY01");
        let shelf = open().expect("made");
        assert_eq!(fs::metadata(&shelf.dir).expect("there").permissions().mode() & 0o777, 0o700);
        for (m, good) in [(0o755, true), (0o775, false), (0o757, false), (0o777, false), (0o700, true)] {
            mode(&shelf.dir, m);
            assert_eq!(open().is_ok(), good, "{m:o}");
        }
        fs::rename(&shelf.dir, d.0.join("elsewhere")).expect("mv");
        std::os::unix::fs::symlink("elsewhere", &shelf.dir).expect("link");
        assert!(open().is_err(), "a link");
        // `/` is another user's, unless this is root's own test.
        if user() != 0 {
            assert!(private(Path::new("/usr")).is_err());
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
}
