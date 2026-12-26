//! The code that was made of a program, which is the same as long as what is left of the program for the code generator is:
//! a comment, a proof, a name of a variable or a declaration that nothing uses change none of it.
//!
//! The key of an entry is the SHA-256 over the compiler, the target, all options and the whole lowered program
//! (`vow_ir::Program`). It is taken with the `Hash` that Rust derives, so that no part of a program can be forgotten.

use std::hash::{Hash, Hasher};
use std::path::Path;

use vow_cache::Shelf;
use vow_core::sha256::Sha256;
use vow_ir::Program;

use crate::remember::COMPILER;
use crate::Target;

/// Another format gets another directory.
const DIR: &str = "code-1";
const MARK: &[u8; 8] = b"VOWCODE1";

pub struct Code {
    shelf: Shelf,
}

/// Gives all that is hashed to a SHA-256, many pieces at a time.
struct Bytes {
    sum: Sha256,
    waiting: Vec<u8>,
}

impl Hasher for Bytes {
    fn write(&mut self, bytes: &[u8]) {
        self.waiting.extend_from_slice(bytes);
        if self.waiting.len() >= 1 << 14 {
            self.sum.update(&self.waiting);
            self.waiting.clear();
        }
    }

    /// Nothing that is hashed here asks for this.
    fn finish(&self) -> u64 {
        0
    }
}

/// The key of what is made of `program`.
pub fn key(program: &Program, target: Target, options: &vow_backend::Options) -> [u8; 32] {
    let mut h = Bytes { sum: Sha256::new(), waiting: Vec::new() };
    (COMPILER, target.name(), format!("{options:?}")).hash(&mut h);
    program.hash(&mut h);
    h.sum.update(&h.waiting);
    h.sum.finish()
}

impl Code {
    /// What is kept in the cache directory `cache`. `None` when it cannot be used.
    pub fn open(cache: &Path) -> Option<Code> {
        crate::usable(Shelf::open(cache, DIR, MARK)).map(|shelf| Code { shelf })
    }

    /// What was kept for `key`, or else what `make` makes, which is kept.
    pub fn get_or<E>(&self, key: &[u8; 32], make: impl FnOnce() -> Result<Vec<u8>, E>) -> Result<Vec<u8>, E> {
        if let Some(bytes) = self.shelf.get(key) {
            return Ok(bytes);
        }
        let bytes = make()?;
        self.shelf.put(key, &bytes);
        Ok(bytes)
    }
}
