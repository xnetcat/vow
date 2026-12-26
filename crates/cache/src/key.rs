//! Who wrote an entry. Each has a code that only a holder of the user's key can make (HMAC-SHA256, RFC 2104) in the place of a checksum,
//! so that a cache that came with somebody else's files counts for nothing: it was not written with this key.
//!
//! The key is 32 random bytes in a file outside of every project, which is made when it is needed first and which only the
//! user can read ([`file`]). [`KEY_VAR`] can hold one instead, for machines that begin with an empty home each time.
//! Without a key there is no cache. Whoever can read the key can write entries.

use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use vow_core::sha256::{sha256, Sha256};

use crate::shelf::private;
#[cfg(unix)]
use crate::shelf::user;

/// The environment variable with a key as text, in the place of the file.
pub const KEY_VAR: &str = "VOW_CACHE_KEY";
/// The fewest characters of it.
const FEWEST: usize = 32;
const SIZE: usize = 32;

/// A key, as far as it is hashed already.
#[derive(Clone)]
pub struct Key {
    inner: Sha256,
    outer: Sha256,
}

impl std::fmt::Debug for Key {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("Key(..)")
    }
}

impl Key {
    fn new(secret: &[u8; SIZE]) -> Key {
        let padded = |with: u8| {
            let mut block = [with; 64];
            block.iter_mut().zip(secret).for_each(|(b, s)| *b ^= s);
            let mut h = Sha256::new();
            h.update(&block);
            h
        };
        Key { inner: padded(0x36), outer: padded(0x5c) }
    }

    /// The code of `parts`, one behind the other.
    pub(crate) fn code(&self, parts: &[&[u8]]) -> [u8; 32] {
        let (mut inner, mut outer) = (self.inner.clone(), self.outer.clone());
        parts.iter().for_each(|p| inner.update(p));
        outer.update(&inner.finish());
        outer.finish()
    }

    /// Whether `code` is that of `parts`. It takes as long wherever the first difference is.
    pub(crate) fn fits(&self, code: &[u8], parts: &[&[u8]]) -> bool {
        let right = self.code(parts);
        code.len() == right.len() && right.iter().zip(code).fold(0, |d, (a, b)| d | (a ^ b)) == 0
    }

    /// The key of this user, the same as long as the process runs. An error says why there is none.
    pub fn mine() -> io::Result<Key> {
        static MINE: OnceLock<Result<Key, String>> = OnceLock::new();
        let found = MINE.get_or_init(|| match std::env::var_os(KEY_VAR).filter(|v| !v.is_empty()) {
            Some(text) => of_text(text.as_encoded_bytes()),
            None => file().and_then(|f| of_file(&f)),
        });
        found.clone().map_err(io::Error::other)
    }
}

fn of_text(text: &[u8]) -> Result<Key, String> {
    if text.len() < FEWEST {
        return Err(format!("{KEY_VAR} has {} characters; a key has {FEWEST} or more, as `openssl rand -hex 32` makes them", text.len()));
    }
    Ok(Key::new(&sha256(text)))
}

/// Where the key of this user is, in the place for what programs remember on this system.
fn file() -> Result<PathBuf, String> {
    let named = |var: &str| std::env::var_os(var).map(PathBuf::from).filter(|p| p.is_absolute());
    let state = if cfg!(windows) {
        named("LOCALAPPDATA")
    } else {
        let below = if cfg!(target_os = "macos") { "Library/Application Support" } else { ".local/state" };
        named("XDG_STATE_HOME").or_else(|| Some(named("HOME")?.join(below)))
    };
    state.map(|s| s.join("vow").join("key")).ok_or_else(|| format!("no home directory is set to keep a key in, and no {KEY_VAR}"))
}

fn of_file(path: &Path) -> Result<Key, String> {
    let about = |e: io::Error| format!("no key at {}: {e}; {KEY_VAR} can have one", path.display());
    let dir = path.parent().unwrap_or(path);
    fs::create_dir_all(dir.parent().unwrap_or(dir)).and_then(|()| private(dir)).map_err(about)?;
    if let Some(secret) = read(path).map_err(about)? {
        return Ok(Key::new(&secret));
    }
    make(dir, path).map_err(about)?;
    // It may be the one of another process that was here first.
    read(path).map_err(about)?.map(|secret| Key::new(&secret)).ok_or_else(|| about(io::ErrorKind::NotFound.into()))
}

/// The key in the file `path`, if it is there. An error when it is no key, or not of this user alone.
fn read(path: &Path) -> io::Result<Option<[u8; SIZE]>> {
    let found = match fs::symlink_metadata(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        found => found?,
    };
    let refuse = |why: &str| Err(io::Error::other(format!("{why}; when it is deleted, the next run makes another")));
    if !found.is_file() || found.len() != SIZE as u64 {
        return refuse("this is no key");
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if found.uid() != user() || found.mode() & 0o077 != 0 {
            return refuse("it is not for its user alone");
        }
    }
    match fs::read(path)?.try_into() {
        Ok(secret) => Ok(Some(secret)),
        Err(_) => refuse("this is no key"),
    }
}

/// Makes a key as `path` in `dir`, unless there is one by now.
fn make(dir: &Path, path: &Path) -> io::Result<()> {
    let secret = random()?;
    let new = dir.join(format!(".new-{}", std::process::id()));
    // Of a process that had the number and was stopped here.
    let _ = fs::remove_file(&new);
    let mut options = fs::File::options();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let written = options.open(&new).and_then(|mut f| f.write_all(&secret).and_then(|()| f.sync_all()));
    // Not `rename`: that would replace the key of a process that was faster, which has written entries with it.
    let made = written.and_then(|()| match fs::hard_link(&new, path) {
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => Ok(()),
        // Some file systems have no links.
        Err(_) => fs::rename(&new, path),
        Ok(()) => Ok(()),
    });
    let _ = fs::remove_file(&new);
    made
}

/// Numbers of the system that nobody can guess.
fn random() -> io::Result<[u8; SIZE]> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileTypeExt;
        let mut source = fs::File::open("/dev/urandom")?;
        if !source.metadata()?.file_type().is_char_device() {
            return Err(io::Error::other("/dev/urandom is a file"));
        }
        let mut secret = [0; SIZE];
        source.read_exact(&mut secret)?;
        Ok(secret)
    }
    #[cfg(not(unix))]
    Err(io::Error::other("vow makes none on this system"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_core::sha256::hex;

    /// The first test cases of RFC 4231, whose keys are shorter: behind them are zeros.
    #[test]
    fn the_codes_are_those_of_the_standard() {
        let cases: [(&[u8], &[u8], &str); 3] = [
            (&[0x0b; 20], b"Hi There", "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"),
            (b"Jefe", b"what do ya want for nothing?", "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"),
            (&[0xaa; 20], &[0xdd; 50], "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"),
        ];
        for (key, data, code) in cases {
            let mut secret = [0; SIZE];
            secret[..key.len()].copy_from_slice(key);
            let key = Key::new(&secret);
            assert_eq!(hex(&key.code(&[data])), code);
            assert_eq!(hex(&key.code(&[&data[..3], &[], &data[3..]])), code);
            let right = key.code(&[data]);
            assert!(key.fits(&right, &[data]) && !key.fits(&right[1..], &[data]) && !key.fits(&[], &[data]));
            for i in 0..right.len() {
                let mut other = right;
                other[i] ^= 0x80;
                assert!(!key.fits(&other, &[data]), "{i}");
            }
        }
        assert_eq!(format!("{:?}", Key::new(&[7; SIZE])), "Key(..)");
    }
}
