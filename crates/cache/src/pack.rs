//! The entries of a cache directory in one text, for a compiler that has no disk (`crates/play`).
//!
//! A pack is `MAGIC`, the versions that made it ([`makers`]) and the entries. An entry is the first
//! half of its key, the hash of the globals that elaboration added (one byte 0 when there are none,
//! else 1 and the hash) and the serialised elaborated declaration. The versions and each
//! declaration have their length in front, 4 bytes, little endian.
//!
//! Half a key is enough. The entries are honest, so a wrong one is found only by who finds a second
//! declaration for half of a SHA-256 that is given, which takes 2^128 attempts.
//!
//! There are no checksums: a pack is trusted as a whole, so whoever loads one has to know that it is
//! the right one. `crates/play` compares its SHA-256 with the one it was built with.

use std::collections::HashMap;
use std::fmt;
use std::ops::Range;

use vow_kernel::sha256;

use crate::Hash;

const MAGIC: &[u8; 8] = b"VOWPACK1";
const HALF: usize = 16;

pub(crate) struct Pack {
    bytes: Vec<u8>,
    /// The hash of the added globals and the place of the declaration.
    entries: HashMap<[u8; HALF], (Hash, Range<usize>)>,
}

impl fmt::Debug for Pack {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Pack({} entries)", self.entries.len())
    }
}

/// What can use an entry: the format, and both checkers.
fn makers() -> String {
    format!("{}\n{}\n{}\n", crate::FORMAT_VERSION, vow_kernel::KERNEL_VERSION, crate::RECHECK_VERSION)
}

fn half(key: &Hash) -> [u8; HALF] {
    std::array::from_fn(|i| key[i])
}

fn put(out: &mut Vec<u8>, bytes: &[u8]) -> Option<()> {
    out.extend_from_slice(&u32::try_from(bytes.len()).ok()?.to_le_bytes());
    out.extend_from_slice(bytes);
    Some(())
}

/// The pack of `entries`: key, hash of the added globals, declaration. `None` when one is too long.
pub(crate) fn pack<'a>(entries: impl Iterator<Item = (&'a Hash, &'a Hash, &'a [u8])>) -> Option<Vec<u8>> {
    let mut out = MAGIC.to_vec();
    put(&mut out, makers().as_bytes())?;
    let none = sha256(&[]);
    for (key, added, decl) in entries {
        out.extend_from_slice(&half(key));
        out.push(u8::from(*added != none));
        if *added != none {
            out.extend_from_slice(added);
        }
        put(&mut out, decl)?;
    }
    Some(out)
}

/// Takes `n` bytes at `at`.
fn take(bytes: &[u8], at: &mut usize, n: usize) -> Option<Range<usize>> {
    let end = at.checked_add(n).filter(|end| *end <= bytes.len())?;
    Some(std::mem::replace(at, end)..end)
}

/// Takes bytes that have their length in front.
fn take_counted(bytes: &[u8], at: &mut usize) -> Option<Range<usize>> {
    let n = take(bytes, at, 4)?;
    let n = u32::from_le_bytes(bytes[n].try_into().ok()?);
    take(bytes, at, usize::try_from(n).ok()?)
}

impl Pack {
    /// Reads what [`pack`] made. An error when it is damaged or from other versions of the checkers,
    /// whose entries nothing would ever find.
    pub(crate) fn read(bytes: Vec<u8>) -> Result<Pack, &'static str> {
        const DAMAGED: &str = "the packed proofs are damaged";
        let mut at = 0;
        if take(&bytes, &mut at, MAGIC.len()).is_none_or(|r| bytes[r] != *MAGIC) {
            return Err(DAMAGED);
        }
        if bytes[take_counted(&bytes, &mut at).ok_or(DAMAGED)?] != *makers().as_bytes() {
            return Err("the packed proofs were made by another build of the compiler");
        }
        let none = sha256(&[]);
        let mut entries = HashMap::new();
        let mut entry = |at: &mut usize| {
            let key: [u8; HALF] = bytes[take(&bytes, at, HALF)?].try_into().ok()?;
            let added = match bytes[take(&bytes, at, 1)?] {
                [0] => none,
                [1] => bytes[take(&bytes, at, none.len())?].try_into().ok()?,
                _ => return None,
            };
            let decl = take_counted(&bytes, at)?;
            entries.insert(key, (added, decl)).is_none().then_some(())
        };
        while at < bytes.len() {
            entry(&mut at).ok_or(DAMAGED)?;
        }
        Ok(Pack { bytes, entries })
    }

    pub(crate) fn get(&self, key: &Hash) -> Option<(&Hash, &[u8])> {
        let (added, decl) = self.entries.get(&half(key))?;
        Some((added, &self.bytes[decl.clone()]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_pack_gives_back_what_is_in_it_and_nothing_else() {
        let (a, b, added) = (sha256(b"a"), sha256(b"b"), sha256(b"c"));
        let none = sha256(&[]);
        let entries = [(&a, &none, &b"one"[..]), (&b, &added, &b""[..])];
        let bytes = pack(entries.into_iter()).expect("a pack");
        let p = Pack::read(bytes.clone()).expect("reads");
        assert_eq!(p.get(&a), Some((&none, &b"one"[..])));
        assert_eq!(p.get(&b), Some((&added, &b""[..])));
        assert_eq!(p.get(&added), None);

        // Cut anywhere but behind an entry, it is refused.
        let good = (0..bytes.len()).filter(|n| Pack::read(bytes[..*n].to_vec()).is_ok()).count();
        assert_eq!(good, 2, "no entry, and one");
        // The same key twice, a byte too much, another start.
        assert!(Pack::read(pack([entries[0], entries[0]].into_iter()).expect("a pack")).is_err());
        assert!(Pack::read([&bytes[..], &[0]].concat()).is_err());
        assert!(Pack::read([&b"x"[..], &bytes[1..]].concat()).is_err() && Pack::read(Vec::new()).is_err());
    }

    /// One byte of the versions is another: the message says what is wrong.
    #[test]
    fn a_pack_of_another_build_is_refused() {
        let bytes = pack(std::iter::empty()).expect("a pack");
        for i in MAGIC.len() + 4..bytes.len() {
            let mut other = bytes.clone();
            other[i] ^= 1;
            assert_eq!(Pack::read(other).expect_err("another build"), "the packed proofs were made by another build of the compiler");
        }
    }
}
