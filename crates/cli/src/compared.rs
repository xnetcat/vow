//! Which files were compared with what was checked for them (`statements.rs`), so that the next run compares only a file for
//! which the outcome can be another one.
//!
//! What the comparison of a file says depends on its text with what `derive` made in it, on its declarations, and on what it
//! asked about names of other files: their checked declarations and their statements. An entry is found under the hash of the
//! unit of the file (`vow_cache::Unit`), which covers the first three, and has the answers to all that was asked, as hashes. It counts
//! if every answer is the same now, also that there is no such name. Only a comparison that found no difference is kept.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

use vow_cache::{Shelf, Unit, Units};
use vow_core::sha256::sha256;
use vow_core::{Decl, Span};
use vow_kernel::Env;
use vow_syntax::Derived;

use crate::remember::{put, take, COMPILER};
use crate::statements::{by_file, Around, Said, Texts};
use crate::Source;

/// Another format gets another directory.
const DIR: &str = "said-2";
const MARK: &[u8; 8] = b"VOWSAID2";

type Hash = [u8; 32];
/// The hash of the checked declaration that has a name, and that of its statement in the text.
type Answer = (Option<Hash>, Option<Hash>);

/// A file of the program, all of whose declarations are checked.
pub struct Checked<'u> {
    pub number: u32,
    pub user: bool,
    pub unit: &'u Unit,
    /// It was parsed in this run, so what `derive` made in it is known.
    pub parsed: bool,
    pub around: Around,
}

#[derive(Debug, Default, PartialEq)]
struct Entry {
    said: Said,
    derived: Vec<Derived>,
    /// The hash of each statement of the file, by name.
    marks: Vec<(String, Hash)>,
    /// What was asked about other files.
    asked: Vec<(String, Answer)>,
}

fn put_list<T>(out: &mut Vec<u8>, all: &[T], mut one: impl FnMut(&mut Vec<u8>, &T)) {
    let mut list = Vec::new();
    all.iter().for_each(|x| one(&mut list, x));
    put(out, &list);
}

fn take_list<T>(from: &mut &[u8], mut one: impl FnMut(&mut &[u8]) -> Option<T>) -> Option<Vec<T>> {
    let mut list = take(from)?;
    let mut out = Vec::new();
    while !list.is_empty() {
        out.push(one(&mut list)?);
    }
    Some(out)
}

fn text(from: &mut &[u8]) -> Option<String> {
    String::from_utf8(take(from)?.to_vec()).ok()
}

fn hash(from: &mut &[u8]) -> Option<Hash> {
    take(from)?.try_into().ok()
}

fn maybe(from: &mut &[u8]) -> Option<Option<Hash>> {
    match take(from)? {
        [] => Some(None),
        h => Some(Some(h.try_into().ok()?)),
    }
}

impl Entry {
    fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for pairs in [&self.said.exports, &self.said.unread] {
            put_list(&mut out, pairs, |out, (a, b)| [a, b].iter().for_each(|s| put(out, s.as_bytes())));
        }
        put_list(&mut out, &self.derived, |out, d| {
            [&d.data, &d.word, &d.text].iter().for_each(|s| put(out, s.as_bytes()));
            put(out, &[d.span.start.to_le_bytes(), d.span.end.to_le_bytes()].concat());
        });
        put_list(&mut out, &self.marks, |out, (name, h)| {
            put(out, name.as_bytes());
            put(out, h);
        });
        put_list(&mut out, &self.asked, |out, (name, (decl, statement))| {
            put(out, name.as_bytes());
            [decl, statement].iter().for_each(|h| put(out, h.as_ref().map_or(&[][..], |h| h)));
        });
        out
    }

    /// `None` when `bytes` are something else. `file` is the number of the file now.
    fn decode(mut bytes: &[u8], file: u32) -> Option<Entry> {
        let from = &mut bytes;
        let pair = |from: &mut &[u8]| Some((text(from)?, text(from)?));
        let said = Said { exports: take_list(from, pair)?, unread: take_list(from, pair)? };
        let derived = take_list(from, |from| {
            let (data, word, text) = (text(from)?, text(from)?, text(from)?);
            let (start, end) = take(from)?.split_first_chunk::<4>()?;
            let span = Span { file, start: u32::from_le_bytes(*start), end: u32::from_le_bytes(end.try_into().ok()?) };
            Some(Derived { data, word, span, text, made: None, inner: Vec::new(), by: None, options: Vec::new() })
        })?;
        let marks = take_list(from, |from| Some((text(from)?, hash(from)?)))?;
        let asked = take_list(from, |from| Some((text(from)?, (maybe(from)?, maybe(from)?))))?;
        from.is_empty().then_some(Entry { said, derived, marks, asked })
    }
}

/// Compares what was checked for `files`, in their order, with `sources`, as far as that is not known in the cache directory
/// `dir`. `derived` is what `derive` made in the files that were parsed now, by file, and `parse` makes it for the others. `None` when
/// there is a difference to tell of, or something is missing: then `compare_all` is to say what.
pub fn compare(
    dir: &Path,
    sources: &[Source],
    files: &[Checked],
    units: &Units,
    env: &Env,
    mut derived: HashMap<u32, Vec<Derived>>,
    mut parse: impl FnMut(usize) -> Option<Vec<Derived>>,
) -> Option<Said> {
    let shelf = crate::usable(Shelf::open(dir, DIR, MARK))?;
    let (mut keys, mut entries, mut made) = (Vec::new(), Vec::new(), Vec::new());
    for (i, f) in files.iter().enumerate() {
        let key = sha256(&[DIR.as_bytes(), COMPILER.as_bytes(), f.unit.key(), f.unit.sum()].concat());
        let mut entry = shelf.get(&key).and_then(|b| Entry::decode(&b, f.number));
        made.push(match &mut entry {
            Some(e) => std::mem::take(&mut e.derived),
            None if f.parsed => derived.remove(&f.number).unwrap_or_default(),
            None => parse(i)?,
        });
        keys.push(key);
        entries.push(entry);
    }
    let around = files.iter().map(|f| (f.number, f.around.clone())).collect();
    let mut texts = Texts::new(sources, files.iter().filter(|f| f.user).map(|f| f.number), &around);
    for (i, f) in files.iter().enumerate().filter(|(i, _)| entries[*i].is_none()) {
        texts.read(f.number, &made[i]);
    }
    let marks: Vec<Vec<(String, Hash)>> = std::iter::zip(files, &mut entries)
        .map(|(f, e)| e.as_mut().map_or_else(|| texts.statements.marks(f.number), |e| std::mem::take(&mut e.marks)))
        .collect();
    // Where each name is.
    let index: HashMap<u32, usize> = files.iter().enumerate().map(|(i, f)| (f.number, i)).collect();
    let checked_now = files.iter().enumerate().filter(|(_, f)| !units.counts(f.unit));
    let checked_now: HashMap<&str, (usize, &Hash)> =
        checked_now.flat_map(|(i, f)| f.unit.bodies().map(move |(n, h)| (&**n, (i, h)))).collect();
    let find = |name: &str| -> Option<(usize, &Hash)> {
        checked_now.get(name).copied().or_else(|| units.body(name).and_then(|(file, h)| Some((*index.get(&file)?, h))))
    };
    let mark = |i: usize, name: &str| marks[i].binary_search_by(|(n, _)| n.as_str().cmp(name)).ok().map(|at| marks[i][at].1);
    // An interface and an instance have a statement and are no declaration.
    let place = |name: &str| find(name).map(|(i, _)| i).or_else(|| (0..files.len()).find(|i| mark(*i, name).is_some()));
    let answer = |name: &str| -> Answer { (find(name).map(|(_, body)| *body), place(name).and_then(|i| mark(i, name))) };

    let mut said: BTreeMap<u32, Said> = BTreeMap::new();
    for (i, f) in files.iter().enumerate() {
        let known = entries[i].take().filter(|e| e.asked.iter().all(|(name, was)| answer(name) == *was));
        let of = match known {
            Some(e) => e.said,
            None => {
                texts.read(f.number, &made[i]);
                let (of, asked) = loop {
                    let seen: RefCell<BTreeSet<String>> = RefCell::default();
                    let declared = |name: &str| -> Option<&Decl> {
                        if !seen.borrow().contains(name) {
                            seen.borrow_mut().insert(name.to_string());
                        }
                        env.decl(name)
                    };
                    let decls = f.unit.named().filter_map(|n| env.decl(n));
                    let of = texts.compare(f.number, decls, &declared);
                    let mut asked = texts.statements.asked();
                    asked.append(&mut seen.take());
                    // What it asked about a text that was not read has to be asked again, whatever came out.
                    let not_read: BTreeSet<usize> =
                        asked.iter().filter_map(|n| place(n)).filter(|j| !texts.has(files[*j].number)).collect();
                    if not_read.is_empty() {
                        if !texts.statements.missing_of(&declared, |file| file == f.number).is_empty() {
                            return None;
                        }
                        break (of.ok()?, asked);
                    }
                    not_read.into_iter().for_each(|j| texts.read(files[j].number, &made[j]));
                };
                let foreign = asked.into_iter().filter(|n| place(n) != Some(i));
                let asked = foreign.map(|n| (n.clone(), answer(&n))).collect();
                let entry = Entry { said: of, derived: made[i].clone(), marks: marks[i].clone(), asked };
                shelf.put(&keys[i], &entry.encode());
                entry.said
            }
        };
        if f.user {
            said.insert(f.number, of);
        }
    }
    let mut out = Said::default();
    said.into_values().for_each(|of| out.add(of));
    Some(out)
}

/// The texts that `derive` made, by file. Those in a text stand after it.
pub fn made<'d>(derived: impl Iterator<Item = &'d Derived>) -> HashMap<u32, Vec<Derived>> {
    let alone = |d: &Derived| Derived { made: None, inner: Vec::new(), by: None, options: Vec::new(), ..d.clone() };
    by_file(derived.flat_map(Derived::all)).into_iter().map(|(file, all)| (file, all.into_iter().map(alone).collect())).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_entry_is_read_as_it_was_written_and_not_when_it_is_cut() {
        let pair = |a: &str, b: &str| (a.to_string(), b.to_string());
        let span = Span { file: 3, start: 4, end: 9 };
        let entry = Entry {
            said: Said { exports: vec![pair("a", "export proc a()")], unread: vec![pair("b", "why"), pair("c", "")] },
            derived: vec![Derived {
                data: "T".into(),
                word: "eq".into(),
                span,
                text: "fn T.eq".into(),
                made: None,
                inner: Vec::new(),
                by: None,
                options: Vec::new(),
            }],
            marks: vec![("a".into(), [1; 32])],
            asked: vec![("x".into(), (None, None)), ("y".into(), (Some([2; 32]), None)), ("z".into(), (Some([3; 32]), Some([4; 32])))],
        };
        let bytes = entry.encode();
        assert_eq!(Entry::decode(&bytes, 3), Some(entry));
        for n in 0..bytes.len() {
            assert_eq!(Entry::decode(&bytes[..n], 3), None, "cut at {n}");
        }
        assert_eq!(Entry::decode(&[&bytes[..], &[0]].concat(), 3), None);
    }
}
