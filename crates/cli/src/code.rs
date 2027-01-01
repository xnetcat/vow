//! The code that was made of a program, which is the same as long as what is left of the program for the code generator is:
//! a comment, a proof, a name of a variable or a declaration that nothing uses change none of it.
//!
//! The key of an entry is the SHA-256 over the compiler, the target, all options and the whole lowered program
//! (`vow_ir::Program`). It is taken with the `Hash` that Rust derives, so that no part of a program can be forgotten.
//!
//! One part is left out: what the messages say with which the program ends itself, for they name a line, and a line that
//! is added above changes them all. They are in the data that the program starts with, which every emitter writes to its file as it
//! is. So an entry has the place of that data in the file, and who takes it writes the data of the program over it. Where
//! the data is not found, or found twice, the messages are in the key, too.

use std::hash::{Hash, Hasher};
use std::ops::Range;
use std::path::Path;

use vow_cache::Shelf;
use vow_core::sha256::Sha256;
use vow_ir::Program;

use crate::remember::COMPILER;
use crate::Target;

/// Another format gets another directory.
const DIR: &str = "code-2";
const MARK: &[u8; 8] = b"VOWCODE2";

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

/// The keys of what is made of `program`: without what its messages say, and with it.
struct Keys {
    without: [u8; 32],
    with: [u8; 32],
    /// The pieces of the data that have messages, and the same without what they say.
    pieces: Vec<(usize, Vec<u8>)>,
    messages: Vec<(usize, Range<usize>)>,
}

/// Takes what the messages say out of a piece of the data. How much room each has stays: other addresses depend on it.
fn silent(piece: usize, bytes: &mut [u8], messages: &[(usize, Range<usize>)]) {
    for (_, m) in messages.iter().filter(|(p, _)| *p == piece) {
        bytes[m.start..m.start + 8].fill(0);
        bytes[m.start + 16..m.end].fill(0);
    }
}

fn keys(program: &Program, target: Target, options: &vow_backend::Options) -> Keys {
    let messages = program.messages();
    // Every field has its name here, so that another one is not forgotten.
    let Program { types, funcs, main, imports, exports, data } = program;
    let mut pieces: Vec<(usize, Vec<u8>)> = Vec::new();
    for (k, (_, bytes)) in data.iter().enumerate().filter(|(k, _)| messages.iter().any(|(p, _)| p == k)) {
        let mut bytes = bytes.clone();
        silent(k, &mut bytes, &messages);
        pieces.push((k, bytes));
    }
    let mut h = Bytes { sum: Sha256::new(), waiting: Vec::new() };
    // What was counted so far makes no other code.
    let options = vow_backend::Options { counts: None, ..options.clone() };
    (COMPILER, target.name(), format!("{options:?}")).hash(&mut h);
    (types, funcs, main, imports, exports).hash(&mut h);
    for (k, (at, bytes)) in data.iter().enumerate() {
        let kept = pieces.iter().find(|(p, _)| *p == k).map_or(bytes, |(_, silent)| silent);
        (at, kept).hash(&mut h);
    }
    h.sum.update(&h.waiting);
    let without = h.sum.finish();
    let mut h = Bytes { sum: Sha256::new(), waiting: Vec::new() };
    (without, data).hash(&mut h);
    h.sum.update(&h.waiting);
    Keys { without, with: h.sum.finish(), pieces, messages }
}

/// Where `part` is in `file`, if it is there once.
fn once(file: &[u8], part: &[u8]) -> Option<usize> {
    let mut all = file.windows(part.len().max(1)).enumerate().filter(|(_, w)| *w == part).map(|(at, _)| at);
    all.next().filter(|_| all.next().is_none())
}

impl Code {
    /// What is kept in the cache directory `cache`. `None` when it cannot be used.
    pub fn open(cache: &Path) -> Option<Code> {
        crate::usable(Shelf::open(cache, DIR, MARK)).map(|shelf| Code { shelf })
    }

    /// What was kept of `program`, or else what `make` makes, which is kept if it says so.
    pub fn get_or<E>(
        &self,
        program: &Program,
        target: Target,
        options: &vow_backend::Options,
        make: impl FnOnce() -> Result<(Vec<u8>, bool), E>,
    ) -> Result<Vec<u8>, E> {
        let keys = keys(program, target, options);
        if let Some(bytes) = self.shelf.get(&keys.without).and_then(|entry| filled(entry, program, &keys, target)) {
            return Ok(bytes);
        }
        if let Some(bytes) = self.shelf.get(&keys.with) {
            return Ok(bytes);
        }
        let (bytes, may_be_kept) = make()?;
        if !may_be_kept {
            return Ok(bytes);
        }
        let places: Option<Vec<usize>> = keys.pieces.iter().map(|(k, _)| once(&bytes, &program.data[*k].1)).collect();
        match places {
            Some(places) => {
                let places: Vec<u8> = places.iter().flat_map(|at| (*at as u64).to_le_bytes()).collect();
                self.shelf.put(&keys.without, &[&places[..], &bytes].concat())
            }
            None => self.shelf.put(&keys.with, &bytes),
        };
        Ok(bytes)
    }
}

/// The file in an entry with the messages of `program`. `None` if the data of the program is not where the entry says.
fn filled(mut entry: Vec<u8>, program: &Program, keys: &Keys, target: Target) -> Option<Vec<u8>> {
    let mut file = entry.split_off(entry.len().min(8 * keys.pieces.len()));
    if entry.len() < 8 * keys.pieces.len() {
        return None;
    }
    let mut changed = false;
    for ((k, expected), at) in keys.pieces.iter().zip(entry.as_chunks::<8>().0) {
        let at = usize::try_from(u64::from_le_bytes(*at)).ok()?;
        let there = file.get_mut(at..at.checked_add(expected.len())?)?;
        let new = &program.data[*k].1;
        if there != &new[..] {
            silent(*k, there, &keys.messages);
            if there != &expected[..] {
                return None;
            }
            there.copy_from_slice(new);
            changed = true;
        }
    }
    if changed {
        vow_backend::data_changed(&mut file, target.backend())?;
    }
    Some(file)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_ir::{Expr, Func, FuncId, PrimOp, Ty};

    /// `1 + 2`, which ends with `message` if it does not fit. In front of that is another text.
    fn program(other: &str, message: &str) -> Program {
        let text = |s: &str| [&(s.len() as i64).to_le_bytes()[..], &40i64.to_le_bytes(), s.as_bytes(), &vec![0; 40 - s.len()]].concat();
        let body = Expr::Prim { op: PrimOp::AddOrStop, args: vec![Expr::Int(1), Expr::Int(2), Expr::Int(4096 + 56)] };
        let main = Func { name: "main".into(), params: 0, locals: vec![], ret: Ty::I64, body };
        let data = vec![(4096, [text(other), text(message)].concat())];
        Program { types: vec![], funcs: vec![main], main: FuncId(0), imports: vec![], exports: vec![], data }
    }

    /// What a program says is taken from the program itself, and only at the place where all the rest of its data is.
    #[test]
    fn an_entry_is_filled_with_the_messages_of_the_program() {
        let target = Target::LinuxX86_64;
        let keys = |p: &Program| keys(p, target, &vow_backend::Options::default());
        let (first, second) = (program("hello", "a.vow:9:1: no"), program("hello", "a.vow:10:1: no"));
        let file = |p: &Program| [b"code", &p.data[0].1[..], b"more"].concat();
        let entry = |at: u64| [&at.to_le_bytes()[..], &file(&first)].concat();
        let of = keys(&second);
        assert!(keys(&first).without == of.without && keys(&first).with != of.with);
        assert_eq!(once(&file(&first), &first.data[0].1), Some(4));
        assert_eq!(filled(entry(4), &second, &of, target), Some(file(&second)));
        assert_eq!(filled(entry(4), &first, &keys(&first), target), Some(file(&first)));
        // Another place, one outside of the file, and no place at all.
        for wrong in [entry(3), entry(5), entry(9), entry(u64::MAX), vec![4, 0, 0]] {
            assert_eq!(filled(wrong, &second, &of, target), None);
        }
        // Twice in the file: nobody knows which one the program reads.
        assert_eq!(once(&[file(&first), file(&first)].concat(), &first.data[0].1), None);
        // A text that is no message is a part of the program.
        assert!(keys(&program("hallo", "a.vow:9:1: no")).without != of.without);
    }

    /// Code with a function that nobody has compared is made each time, so that each build can say so.
    #[test]
    fn what_was_not_compared_is_not_kept() {
        let dir = std::env::temp_dir().join(format!("vow-code-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a directory");
        // One that is there already may be open to others, and then it is none.
        let code = Code::open(&dir.join("cache")).expect("a cache");
        let (p, options) = (program("hello", "a.vow:9:1: no"), vow_backend::Options::default());
        let mut made = 0;
        for (kept, times) in [(false, 1), (false, 2), (true, 3), (true, 3), (false, 3)] {
            let bytes = code.get_or(&p, Target::LinuxX86_64, &options, || {
                made += 1;
                Ok::<_, ()>((b"code".to_vec(), kept))
            });
            assert_eq!((bytes, made), (Ok(b"code".to_vec()), times));
        }
        std::fs::remove_dir_all(&dir).expect("it is there");
    }
}
