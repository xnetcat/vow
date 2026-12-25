//! The on-disk store: one file per entry, `<dir>/<FORMAT_DIR>/<hex key>`.
//!
//! A file is `MAGIC`, then the payload, then the SHA-256 of the payload. The payload is
//! the entry's key, the hash of the globals that elaboration added (see
//! `CachedEnv::added_hash`) and the serialised elaborated declaration, so a file renamed
//! or copied under another key's name is rejected. Files are written under a unique
//! temporary name in the same directory and renamed into place, so a reader sees either
//! no file or a complete one; a file torn by a crash (rename without a data sync) fails
//! the checksum and is a miss.

use std::collections::BTreeSet;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, PoisonError, RwLock};

use vow_kernel::sha256;

use crate::pack::{self, Packs};

/// Subdirectory for this entry format. Bump together with `FORMAT_VERSION`.
pub(crate) const FORMAT_DIR: &str = "v10";
pub(crate) const MAGIC: &[u8; 8] = b"VOWCACH2";
/// Larger files are not read (and are a miss).
const MAX_FILE: u64 = 256 << 20;

const KEY: usize = 32;
const SUM: usize = 32;

/// A cache directory. Cheap to clone; may be shared by threads and processes.
#[derive(Clone, Debug)]
pub struct Cache {
    root: PathBuf,
    /// Instead of the directory: entries that are only read.
    packs: Option<Arc<RwLock<Packs>>>,
}

/// What a cache has for a key: the hash of the added globals and the serialised declaration.
pub(crate) enum Entry {
    /// An entry file that is intact and for this key.
    File(Vec<u8>),
    Packed([u8; 32], Arc<Vec<u8>>, Range<usize>),
}

impl Entry {
    pub(crate) fn parts(&self) -> Option<(&[u8; 32], &[u8])> {
        match self {
            Entry::File(file) => file.get(MAGIC.len() + KEY..file.len().checked_sub(SUM)?)?.split_first_chunk(),
            Entry::Packed(added, text, decl) => Some((added, text.get(decl.clone())?)),
        }
    }
}

pub(crate) fn hex(key: &[u8; 32]) -> String {
    key.iter().map(|b| format!("{b:02x}")).collect()
}

/// The bytes of an entry file holding `added` and `decl` (already serialised) under `key`.
pub(crate) fn encode_entry(key: &[u8; 32], added: &[u8; 32], decl: &[u8]) -> Vec<u8> {
    let mut payload = Vec::with_capacity(KEY + added.len() + decl.len());
    payload.extend_from_slice(key);
    payload.extend_from_slice(added);
    payload.extend_from_slice(decl);
    let sum = sha256(&payload);
    let mut out = Vec::with_capacity(MAGIC.len() + payload.len() + SUM);
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&payload);
    out.extend_from_slice(&sum);
    out
}

/// The hash of the added globals and the serialised declaration in an entry file, if the file
/// is intact and is for `key`.
pub(crate) fn decode_entry<'a>(file: &'a [u8], key: &[u8; 32]) -> Option<(&'a [u8; 32], &'a [u8])> {
    if file.len() < MAGIC.len() + KEY + SUM || &file[..MAGIC.len()] != MAGIC {
        return None;
    }
    let (payload, sum) = file[MAGIC.len()..].split_at(file.len() - MAGIC.len() - SUM);
    if sha256(payload) != sum || &payload[..KEY] != key {
        return None;
    }
    payload[KEY..].split_first_chunk()
}

/// In the place of the hash of the added globals, for an entry that holds a text and no declaration.
const TEXT: [u8; 32] = *b"a text, and not a declaration...";

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

impl Cache {
    /// Opens (creating if needed) the cache in `dir`. Entries go in a subdirectory named
    /// after the entry format, so incompatible formats never meet.
    pub fn open(dir: &Path) -> io::Result<Cache> {
        let root = dir.join(FORMAT_DIR);
        fs::create_dir_all(&root)?;
        Ok(Cache { root, packs: None })
    }

    /// The entries of the directory that are not in `packed` as one text, for [`Cache::add`]. They are in
    /// `packed` then. An entry that is not intact is an error.
    pub fn pack(&self, packed: &mut BTreeSet<PathBuf>) -> io::Result<Vec<u8>> {
        let mut names = Vec::new();
        for entry in fs::read_dir(&self.root)? {
            names.push(entry?.path());
        }
        names.retain(|n| packed.insert(n.clone()));
        names.sort();
        let files = names.iter().map(fs::read).collect::<io::Result<Vec<_>>>()?;
        let mut entries = Vec::new();
        for (name, file) in names.iter().zip(&files) {
            let key: Option<&[u8; 32]> = file.get(MAGIC.len()..).and_then(|f| f.first_chunk());
            let key = key.filter(|k| name.file_name().is_some_and(|n| *n == *hex(k)));
            let intact = key.and_then(|k| decode_entry(file, k).map(|(added, decl)| (k, added, decl)));
            entries.push(intact.ok_or_else(|| io::Error::other(format!("{} is not an intact entry", name.display())))?);
        }
        pack::pack(entries.into_iter()).ok_or_else(|| io::Error::other("an entry is too long"))
    }

    /// A cache whose entries are those that [`Cache::add`] gives it. Nothing is ever written to it.
    pub fn packed() -> Cache {
        Cache { root: PathBuf::new(), packs: Some(Arc::default()) }
    }

    /// Adds the entries of `pack`, which [`Cache::pack`] made, to a cache that is [`Cache::packed`] and to all
    /// its clones. They are trusted as a cache directory is, and only what is damaged by accident or made by other
    /// versions of the checkers is refused here.
    pub fn add(&self, pack: Vec<u8>) -> Result<(), &'static str> {
        let packs = self.packs.as_ref().ok_or("this cache is a directory")?;
        packs.write().unwrap_or_else(PoisonError::into_inner).add(pack)
    }

    /// The entry for `key`, if there is an intact one.
    pub(crate) fn entry(&self, key: &[u8; 32]) -> Option<Entry> {
        if let Some(packs) = &self.packs {
            let (added, text, decl) = packs.read().unwrap_or_else(PoisonError::into_inner).get(key)?;
            return Some(Entry::Packed(added, text, decl));
        }
        let file = self.read(key)?;
        decode_entry(&file, key)?;
        Some(Entry::File(file))
    }

    /// The text that [`Cache::keep_text`] kept under `key`. Who asks has to make a key that no declaration can have.
    pub fn text(&self, key: &[u8; 32]) -> Option<Vec<u8>> {
        self.entry(key)?.parts().filter(|(added, _)| **added == TEXT).map(|(_, text)| text.to_vec())
    }

    /// Keeps `text`, which follows from what `key` is the hash of. As with declarations, it is no matter if that fails.
    pub fn keep_text(&self, key: &[u8; 32], text: &[u8]) {
        let _ = self.write(key, &encode_entry(key, &TEXT, text));
    }

    /// The directory holding the entry files.
    pub fn entries_dir(&self) -> &Path {
        &self.root
    }

    pub(crate) fn entry_path(&self, key: &[u8; 32]) -> PathBuf {
        self.root.join(hex(key))
    }

    /// The raw bytes of the entry file for `key`, if it can be read.
    fn read(&self, key: &[u8; 32]) -> Option<Vec<u8>> {
        let f = File::open(self.entry_path(key)).ok()?;
        let mut bytes = Vec::new();
        f.take(MAX_FILE + 1).read_to_end(&mut bytes).ok()?;
        if bytes.len() as u64 > MAX_FILE {
            return None;
        }
        Some(bytes)
    }

    /// Atomically replaces the entry file for `key` with `bytes`. On error nothing is left
    /// behind but possibly the old entry.
    pub(crate) fn write(&self, key: &[u8; 32], bytes: &[u8]) -> io::Result<()> {
        if self.packs.is_some() {
            return Ok(());
        }
        let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let tmp = self.root.join(format!(".tmp-{}-{}-{n}", hex(key), std::process::id()));
        let r = (|| {
            let mut f = File::create_new(&tmp)?;
            f.write_all(bytes)?;
            drop(f);
            fs::rename(&tmp, self.entry_path(key))
        })();
        if r.is_err() {
            let _ = fs::remove_file(&tmp);
        }
        r
    }
}
