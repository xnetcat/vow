//! `vow check`, `build` and `run` of a program that has not changed since the last time.
//!
//! What these commands say and make depends on the compiler, the options, and what loading the program asked the disk
//! (`disk::Asked`): which files there are, what is in them, and where links lead. So a finished run is kept as a list of
//! those questions with their answers, and what came out: the text, the exit status and the files that were built. It is
//! kept under the SHA-256 of all the rest. A later run with the same key asks the same questions again, without looking
//! at what is in the files, and says the same if it gets the same answers. Loading is deterministic, so with the same
//! answers it would ask the same questions and load the same program.
//!
//! The hashes are of what the run had read, not of what is in the files when it ends. A file that changed meanwhile
//! gives another answer the next time. When something was asked that cannot be asked again, such as what comes out of a
//! pipe, nothing is kept.
//!
//! The files that were built are entries of their own: of a program whose file is still there, only the hash is needed.
//! The directory is trusted as that of the proof cache is (`vow_cache::private`).

use std::path::{Path, PathBuf};

use vow_cache::Shelf;
use vow_core::sha256::sha256;

use crate::disk::{self, Asked};
use crate::pkg::tree::Tree;
use crate::remember::COMPILER;

type Hash = [u8; 32];

/// The directory for the entries in the cache directory, and what they start with. Another format gets another one.
const DIR: &str = "runs-1";
const MARK: &[u8; 8] = b"VOWRUNS1";
/// Larger files are built again each time.
const LARGEST: usize = 64 << 20;

/// What a run made, before any of it is shown or written.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ran {
    pub ok: bool,
    /// For standard output, without the end of the last line. Empty: nothing.
    pub out: String,
    pub err: String,
    /// The files of the program, which the output must not replace.
    pub inputs: Vec<PathBuf>,
    /// What was built: a name, which is empty for a single file, and the contents.
    pub files: Vec<(String, Vec<u8>)>,
}

/// A run that was found again.
pub struct Found {
    pub ok: bool,
    pub out: String,
    pub err: String,
    pub inputs: Vec<PathBuf>,
    pub files: Vec<Built>,
}

/// A file that was built, which is not read yet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Built {
    pub name: String,
    pub size: usize,
    hash: Hash,
}

/// Where the runs of one command are kept.
pub struct Again {
    shelf: Shelf,
    key: Hash,
}

fn put(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(bytes);
}

fn put_path(out: &mut Vec<u8>, path: &Path) {
    put(out, std::os::unix::ffi::OsStrExt::as_bytes(path.as_os_str()));
}

/// Reads what [`put`] wrote. Everything is `None` for bytes that are something else.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn bytes(&mut self) -> Option<&'a [u8]> {
        let n = self.number()?;
        let (bytes, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(bytes)
    }

    fn number(&mut self) -> Option<usize> {
        let (n, rest) = self.0.split_first_chunk::<8>()?;
        self.0 = rest;
        usize::try_from(u64::from_le_bytes(*n)).ok()
    }

    fn byte(&mut self) -> Option<u8> {
        let (b, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*b)
    }

    fn hash(&mut self) -> Option<Hash> {
        self.bytes()?.try_into().ok()
    }

    fn text(&mut self) -> Option<String> {
        String::from_utf8(self.bytes()?.to_vec()).ok()
    }

    fn path(&mut self) -> Option<PathBuf> {
        Some(<std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(self.bytes()?).into())
    }

    fn list<T>(&mut self, mut one: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let n = self.number()?;
        // Not reserved: the number may be anything.
        let mut out = Vec::new();
        for _ in 0..n {
            out.push(one(self)?);
        }
        Some(out)
    }
}

fn encode_question(out: &mut Vec<u8>, q: &Asked) {
    match q {
        Asked::Read(p, r) => {
            out.push(0);
            put_path(out, p);
            out.push(u8::from(r.is_ok()));
            put(out, r.as_ref().map_or_else(|e| e.as_bytes(), |h| h));
        }
        Asked::Canonical(p, r) => {
            out.push(1);
            put_path(out, p);
            out.push(u8::from(r.is_ok()));
            match r {
                Ok(to) => put_path(out, to),
                Err(e) => put(out, e.as_bytes()),
            }
        }
        Asked::IsEntry(p, is) => {
            out.push(2);
            put_path(out, p);
            out.push(u8::from(*is));
        }
        Asked::Package(p, hash) => {
            out.push(3);
            put_path(out, p);
            put(out, hash.as_bytes());
        }
    }
}

fn decode_question(r: &mut Reader) -> Option<Asked> {
    let kind = r.byte()?;
    let path = r.path()?;
    Some(match kind {
        0 => Asked::Read(path, if r.byte()? == 1 { Ok(r.hash()?) } else { Err(r.text()?) }),
        1 => Asked::Canonical(path, if r.byte()? == 1 { Ok(r.path()?) } else { Err(r.text()?) }),
        2 => Asked::IsEntry(path, r.byte()? == 1),
        3 => Asked::Package(path, r.text()?),
        _ => return None,
    })
}

fn encode(asked: &[Asked], ran: &Ran) -> Vec<u8> {
    let mut b = Vec::new();
    b.extend_from_slice(&(asked.len() as u64).to_le_bytes());
    asked.iter().for_each(|q| encode_question(&mut b, q));
    b.push(u8::from(ran.ok));
    put(&mut b, ran.out.as_bytes());
    put(&mut b, ran.err.as_bytes());
    b.extend_from_slice(&(ran.inputs.len() as u64).to_le_bytes());
    ran.inputs.iter().for_each(|p| put_path(&mut b, p));
    b.extend_from_slice(&(ran.files.len() as u64).to_le_bytes());
    for (name, bytes) in &ran.files {
        put(&mut b, name.as_bytes());
        b.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        put(&mut b, &sha256(bytes));
    }
    b
}

fn decode(bytes: &[u8]) -> Option<(Vec<Asked>, Found)> {
    let mut r = Reader(bytes);
    let asked = r.list(decode_question)?;
    let ok = r.byte()? == 1;
    let (out, err) = (r.text()?, r.text()?);
    let inputs = r.list(Reader::path)?;
    let files = r.list(|r| Some(Built { name: r.text()?, size: r.number()?, hash: r.hash()? }))?;
    r.0.is_empty().then_some((asked, Found { ok, out, err, inputs, files }))
}

impl Again {
    /// For the runs under the same `conditions`: the command, its options and the file as it was named. `None` when the
    /// cache cannot be used.
    pub fn open(cache: &Path, conditions: &[&[u8]]) -> Option<Again> {
        let shelf = crate::usable(Shelf::open(cache, DIR, MARK))?;
        let mut b = Vec::new();
        for part in [DIR, COMPILER] {
            put(&mut b, part.as_bytes());
        }
        // What names of files are relative to, where fetched packages are, and which files may be read at all.
        put_path(&mut b, &std::env::current_dir().ok()?);
        for name in [crate::pkg::tree::PKG_DIR_VAR, crate::load::ONLY_IN_VAR, "XDG_CACHE_HOME", "HOME"] {
            put_path(&mut b, Path::new(&std::env::var_os(name).unwrap_or_default()));
        }
        for part in conditions {
            put(&mut b, part);
        }
        Some(Again { shelf, key: sha256(&b) })
    }

    /// The last run, if the disk still gives the answers that it got.
    pub fn find(&self) -> Option<Found> {
        let (asked, found) = decode(&self.shelf.get(&self.key)?)?;
        let package = |dir: &Path| Tree::read(dir).ok().map(|t| t.hash());
        disk::same_answers(&asked, package).then_some(found)
    }

    fn file_key(&self, index: usize) -> Hash {
        let mut b = self.key.to_vec();
        b.extend_from_slice(&(index as u64).to_le_bytes());
        sha256(&b)
    }

    /// The contents of the file `index` of the run `found`. `None` if another run has replaced them, or they are
    /// damaged.
    pub fn contents(&self, found: &Found, index: usize) -> Option<Vec<u8>> {
        let bytes = self.shelf.get(&self.file_key(index))?;
        (sha256(&bytes) == found.files.get(index)?.hash).then_some(bytes)
    }

    /// Keeps the run that got the answers `asked`.
    pub fn keep(&self, asked: &[Asked], ran: &Ran) {
        if ran.files.iter().map(|(_, b)| b.len()).sum::<usize>() > LARGEST {
            return;
        }
        // The files first: a run is found only when they are there. That they are its own, their hashes say.
        if ran.files.iter().enumerate().all(|(i, (_, bytes))| self.shelf.put(&self.file_key(i), bytes)) {
            self.shelf.put(&self.key, &encode(asked, ran));
        }
    }
}

impl Built {
    /// Whether the file `path` has these contents and `mode` already, and could be written. Its time becomes now, as if it had
    /// been.
    pub fn is_at(&self, path: &Path, mode: u32) -> bool {
        use std::os::unix::fs::PermissionsExt;
        let fits = |m: std::fs::Metadata| m.is_file() && m.len() == self.size as u64 && m.permissions().mode() & 0o7777 == mode;
        // A link is replaced by a file, and not followed.
        path.symlink_metadata().is_ok_and(fits)
            && std::fs::read(path).is_ok_and(|b| sha256(&b) == self.hash)
            && std::fs::File::open(path).and_then(|f| f.set_modified(std::time::SystemTime::now())).is_ok()
            && crate::files::can_replace(path)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_run_is_read_as_it_was_written() {
        let asked = vec![
            Asked::Read("a.vow".into(), Ok([3; 32])),
            Asked::Read("b.vow".into(), Err("No such file".into())),
            Asked::Canonical("a.vow".into(), Ok("/x/a.vow".into())),
            Asked::Canonical("b.vow".into(), Err("No such file".into())),
            Asked::IsEntry("/x/vow.pkg".into(), false),
            Asked::Package("/p/00".into(), "00".into()),
        ];
        let ran = Ran {
            ok: true,
            out: "ok: 3 declarations".into(),
            err: "a note\n".into(),
            inputs: vec!["/x/a.vow".into()],
            files: vec![(String::new(), b"program".to_vec()), ("index.html".into(), Vec::new())],
        };
        let bytes = encode(&asked, &ran);
        let (again, found) = decode(&bytes).expect("is read");
        assert_eq!(again, asked);
        assert_eq!((found.ok, &found.out, &found.err, &found.inputs), (true, &ran.out, &ran.err, &ran.inputs));
        assert_eq!(found.files[0], Built { name: String::new(), size: 7, hash: sha256(b"program") });
        assert_eq!(found.files.len(), 2);
        // The checksum of the entry finds these first. Reading them must do no harm all the same.
        for i in 0..bytes.len() {
            assert!(decode(&bytes[..i]).is_none(), "cut at {i}");
            for bit in 0..8 {
                let mut other = bytes.clone();
                other[i] ^= 1 << bit;
                let _ = decode(&other);
            }
        }
    }
}
