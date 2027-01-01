//! The on-disk store: one file per entry, `<dir>/<FORMAT_DIR>/<hex key>`.
//!
//! A file is `MAGIC`, then the payload, then the code of both that only the user's key makes (`key.rs`). The payload is
//! the entry's key, the hash of the globals that elaboration added (see
//! `CachedEnv::added_hash`) and of what was found by name, the questions for that (`sought.rs`) and the serialised elaborated declaration, so a file renamed
//! or copied under another key's name is rejected. Files are written under a unique
//! temporary name in the same directory and renamed into place, so a reader sees either
//! no file or a complete one; a file torn by a crash (rename without a data sync) fails
//! that and is a miss, as one of somebody else does.

use std::collections::BTreeSet;
use std::fs;
use std::io;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::{Arc, PoisonError, RwLock};

use crate::key::Key;
use crate::pack::{self, Packs};
use crate::shelf;

/// The number of the entry format and of how keys are made: a change of either is a new one.
macro_rules! format_number {
    () => {
        "26"
    };
}

/// Subdirectory for this entry format.
pub(crate) const FORMAT_DIR: &str = concat!("v", format_number!());
/// The same in every key.
pub(crate) const FORMAT_VERSION: &str = concat!("vow-cache/", format_number!());
pub(crate) const MAGIC: &[u8; 8] = b"VOWCACH3";
const KEY: usize = 32;
const SUM: usize = 32;

/// A cache directory. Cheap to clone; may be shared by threads and processes.
#[derive(Clone, Debug)]
pub struct Cache {
    root: PathBuf,
    /// Of the user that the directory belongs to.
    key: Option<Key>,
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
pub(crate) fn encode_entry(mine: &Key, key: &[u8; 32], added: &[u8; 32], decl: &[u8]) -> Vec<u8> {
    let mut payload = Vec::with_capacity(KEY + added.len() + decl.len());
    payload.extend_from_slice(key);
    payload.extend_from_slice(added);
    payload.extend_from_slice(decl);
    let code = mine.code(&[MAGIC, &payload]);
    let mut out = Vec::with_capacity(MAGIC.len() + payload.len() + SUM);
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&payload);
    out.extend_from_slice(&code);
    out
}

/// The hash of the added globals and the serialised declaration in an entry file, if the file
/// is intact, is for `key` and was written with the key `mine`.
pub(crate) fn decode_entry<'a>(mine: &Key, file: &'a [u8], key: &[u8; 32]) -> Option<(&'a [u8; 32], &'a [u8])> {
    if file.len() < MAGIC.len() + KEY + SUM || &file[..MAGIC.len()] != MAGIC {
        return None;
    }
    let (payload, code) = file[MAGIC.len()..].split_at(file.len() - MAGIC.len() - SUM);
    if !mine.fits(code, &[MAGIC, payload]) || &payload[..KEY] != key {
        return None;
    }
    payload[KEY..].split_first_chunk()
}

/// In the place of the hash of the added globals, for an entry that holds a text and no declaration.
const TEXT: [u8; 32] = *b"a text, and not a declaration...";

impl Cache {
    /// Opens (creating if needed) the cache in `dir`. Entries go in a subdirectory named
    /// after the entry format, so incompatible formats never meet. An error when others can write to it, or when the user
    /// has no key.
    pub fn open(dir: &Path) -> io::Result<Cache> {
        let (root, key) = shelf::open(dir, FORMAT_DIR)?;
        Ok(Cache { root, key: Some(key), packs: None })
    }

    /// The entries of the directory that are not in `packed` as one text, for [`Cache::add`]. They are in
    /// `packed` then. An entry that is not intact is an error.
    pub fn pack(&self, packed: &mut BTreeSet<PathBuf>) -> io::Result<Vec<u8>> {
        let mine = self.key.as_ref().ok_or_else(|| io::Error::other("this cache is packed"))?;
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
            let intact = key.and_then(|k| decode_entry(mine, file, k).map(|(added, decl)| (k, added, decl)));
            entries.push(intact.ok_or_else(|| io::Error::other(format!("{} is not an intact entry", name.display())))?);
        }
        pack::pack(entries.into_iter()).ok_or_else(|| io::Error::other("an entry is too long"))
    }

    /// A cache whose entries are those that [`Cache::add`] gives it. Nothing is ever written to it.
    pub fn packed() -> Cache {
        Cache { root: PathBuf::new(), key: None, packs: Some(Arc::default()) }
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
        let (file, used) = shelf::read(&self.entry_path(key))?;
        decode_entry(self.key.as_ref()?, &file, key)?;
        used.now();
        Some(Entry::File(file))
    }

    /// The text that [`Cache::keep_text`] kept under `key`. Who asks has to make a key that no declaration can have.
    pub fn text(&self, key: &[u8; 32]) -> Option<Vec<u8>> {
        self.entry(key)?.parts().filter(|(added, _)| **added == TEXT).map(|(_, text)| text.to_vec())
    }

    /// Keeps `text`, which follows from what `key` is the hash of. As with declarations, it is no matter if that fails.
    pub fn keep_text(&self, key: &[u8; 32], text: &[u8]) {
        self.keep(key, &TEXT, text);
    }

    /// The directory holding the entry files.
    pub fn entries_dir(&self) -> &Path {
        &self.root
    }

    pub(crate) fn entry_path(&self, key: &[u8; 32]) -> PathBuf {
        self.root.join(hex(key))
    }

    /// Atomically replaces the entry for `key`. On error nothing is left behind but possibly the old entry. `false` if that did not go;
    /// a cache that is packed keeps nothing.
    pub(crate) fn keep(&self, key: &[u8; 32], added: &[u8; 32], decl: &[u8]) -> bool {
        let Some(mine) = &self.key else { return true };
        shelf::write(&self.root, &self.entry_path(key), &encode_entry(mine, key, added, decl)).is_ok()
    }
}
