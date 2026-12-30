//! The results of tests that passed, which `vow test` remembers so that it runs a test again only
//! when that can end differently (LANGUAGE.md 10).
//!
//! A test that reaches nothing outside its program (`effects.rs`) ends the same way each time, as
//! long as the program is the same and runs under the same conditions. So the key of an entry is the
//! SHA-256 over
//!
//! - this version of the compiler with its library: a fingerprint of all its sources (`build.rs`);
//! - what the program is built for, the options, and the limits it runs under;
//! - the name of the test and every declaration that it reaches, by name and content: types, proofs
//!   and ghost code, too, and the declarations of the library;
//! - every `extern proc`, because two that do not fit together are an error in any program.
//!
//! Nothing else goes into the program of a test but the lines in what it says when a sum does not fit, and a test
//! that says so did not pass. So two tests with the same key have the same program, except for these lines.
//! `crates/cli/tests/remembered.rs` changes programs in many places and compares the keys with
//! the executables.
//!
//! A hash of `std/hash.vow` depends on a secret that is another one in each process. In the
//! tables of the library that changes nothing a program can see, but a test that has such a number in
//! its hands can end differently, so it always runs ([`hashes`]).
//!
//! An entry is a file of a [`Shelf`]: one that is damaged or half written is none.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::rc::Rc;

use vow_cache::Shelf;
use vow_core::sha256::sha256;
use vow_core::{Decl, FnDecl, Link, Name, Term};

use crate::effects::{function, mentions, Effects, Kind, Kinds, Mention, ANSWERS};
use crate::{load, Checked};

/// The compiler this is, its library included.
pub const COMPILER: &str = env!("VOW_COMPILER_FINGERPRINT");

/// The directory for the entries in the cache directory. Another format gets another one.
const DIR: &str = "tests-1";
const MAGIC: &[u8; 8] = b"VOWTEST1";
/// The directory for what each test ran with the last time.
const LAST_DIR: &str = "last-1";
/// Starts an entry there.
const LAST: &[u8; 8] = b"VOWLAST1";

pub type Key = [u8; 32];

/// Says what the processor can do.
const MACHINE: &str = "hard.processor_once";

/// What is kept of a test that passed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Passed {
    pub stdout: String,
    pub stderr: String,
    /// Of a test with parameters: how many cases were run, how many had no values, and how many values
    /// were refused.
    pub cases: Option<[u64; 3]>,
}

/// Bytes with their length before them, so that no two lists of texts give the same bytes.
pub(crate) fn put(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(bytes);
}

pub(crate) fn take<'a>(from: &mut &'a [u8]) -> Option<&'a [u8]> {
    let (n, rest) = from.split_first_chunk::<8>()?;
    let (bytes, rest) = rest.split_at_checked(usize::try_from(u64::from_le_bytes(*n)).ok()?)?;
    *from = rest;
    Some(bytes)
}

impl Passed {
    fn encode(&self) -> Vec<u8> {
        let mut payload = Vec::new();
        put(&mut payload, self.stdout.as_bytes());
        put(&mut payload, self.stderr.as_bytes());
        let cases = self.cases.map_or(Vec::new(), |c| c.map(u64::to_le_bytes).concat());
        put(&mut payload, &cases);
        payload
    }

    fn decode(mut rest: &[u8]) -> Option<Passed> {
        let mut text = || String::from_utf8(take(&mut rest)?.to_vec()).ok();
        let (stdout, stderr) = (text()?, text()?);
        let cases = match take(&mut rest)? {
            [] => None,
            c => {
                let c: &[u8; 24] = c.try_into().ok()?;
                let n = |i: usize| c[8 * i..].first_chunk().map(|b| u64::from_le_bytes(*b));
                Some([n(0)?, n(1)?, n(2)?])
            }
        };
        rest.is_empty().then_some(Passed { stdout, stderr, cases })
    }
}

/// Why the result of a test is not remembered, whatever changes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Always {
    /// It reaches the system: these kinds, but for those that do no harm.
    Reaches(Kinds),
    /// It asks the system something that no kind is about ([`ANSWERS`]).
    System,
    /// It can have a hash in its hands.
    Hashes,
    /// It reaches a declaration that was not checked.
    Unchecked,
}

/// What the result of a test holds for.
pub struct Under {
    pub key: Key,
    /// The same in parts, for [`Store::since`]: the conditions, and each declaration with the start of its hash.
    parts: Vec<u8>,
}

/// What is different since a test ran the last time.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Since {
    /// It never ran here.
    New,
    /// It failed.
    Failed,
    /// The compiler, the target, the options or the limits.
    Conditions,
    /// These declarations: changed, new in what it reaches, or no longer reached.
    Changed(Vec<String>),
    /// Nothing, but its result is not there any more.
    Nothing,
}

/// The bytes of a hash that [`Under::parts`] has.
const SHORT: usize = 8;

/// The conditions, and the start of the hash of each declaration by its name.
type Parts<'a> = (&'a [u8], BTreeMap<&'a [u8], &'a [u8]>);

fn parts_of(parts: &[u8]) -> Option<Parts<'_>> {
    let mut rest = parts;
    let conditions = take(&mut rest)?;
    let mut decls = BTreeMap::new();
    while !rest.is_empty() {
        let name = take(&mut rest)?;
        let (hash, after) = rest.split_at_checked(SHORT)?;
        decls.insert(name, hash);
        rest = after;
    }
    Some((conditions, decls))
}

fn since(old: &[u8], new: &[u8]) -> Option<Since> {
    let ((was, before), (is, now)) = (parts_of(old)?, parts_of(new)?);
    if was != is {
        return Some(Since::Conditions);
    }
    let text = |n: &[u8]| String::from_utf8_lossy(n).into_owned();
    let mut names: Vec<String> = now.iter().filter(|(n, h)| before.get(*n) != Some(h)).map(|(n, _)| text(n)).collect();
    names.extend(before.keys().filter(|n| !now.contains_key(*n)).map(|n| text(n)));
    Some(if names.is_empty() { Since::Nothing } else { Since::Changed(names) })
}

/// The entries on disk: of the tests that passed, and of the last runs.
pub struct Store {
    passed: Shelf,
    last: Shelf,
}

/// The name of the entry about the last run of a test.
fn last(file: &Path, name: &str) -> Key {
    let mut b = Vec::new();
    for part in [LAST, file.as_os_str().as_encoded_bytes(), name.as_bytes()] {
        put(&mut b, part);
    }
    sha256(&b)
}

impl Store {
    /// `None` when the directory cannot be used: then every test runs.
    pub fn open(cache: &Path) -> Option<Store> {
        let open = |dir, mark| crate::usable(Shelf::open(cache, dir, mark));
        Some(Store { passed: open(DIR, MAGIC)?, last: open(LAST_DIR, LAST)? })
    }

    pub fn get(&self, key: &Key) -> Option<Passed> {
        Passed::decode(&self.passed.get(key)?)
    }

    /// A test that cannot be remembered just runs again, so errors do not matter.
    pub fn put(&self, key: &Key, passed: &Passed) {
        self.passed.put(key, &passed.encode());
    }

    /// What is different from the last run of the test `name` of `file`. It only explains: whether a test runs is
    /// up to [`Store::get`].
    pub fn since(&self, file: &Path, name: &str, under: &Under) -> Since {
        let Some(kept) = self.last.get(&last(file, name)) else { return Since::New };
        match kept.split_first() {
            Some((1, _)) => Since::Failed,
            Some((_, parts)) => since(parts, &under.parts).unwrap_or(Since::New),
            None => Since::New,
        }
    }

    /// Writes down what the test ran with.
    pub fn ran(&self, file: &Path, name: &str, under: &Under, failed: bool) {
        self.last.put(&last(file, name), &[&[u8::from(failed)][..], &under.parts].concat());
    }

    /// A test that passed once and now failed is not to be believed.
    pub fn forget(&self, key: &Key) {
        self.passed.forget(key);
    }
}

/// Functions of the library whose result has a number in it that depends on the secret of the process, by
/// the start of their names. A test looks through the library for others.
pub const HASHES: &[&str] = &[
    "hash.",
    "table.secret",
    "table.mix",
    "table.sip",
    "table.hash_",
    "table.probe",
    "table.slot_of",
    "ui.slot",
    "html.key_text",
    "draw.home",
    "dom.hash",
];

/// Whether the function `n` of the library is one of [`HASHES`], or gives the hash of a key: `i64.table.Key.hash`.
pub fn gives_hash(n: &str) -> bool {
    HASHES.iter().any(|h| n.starts_with(h)) || n.ends_with(".table.Key.hash")
}

/// Types of the library in whose values such a number is, besides `table.Table`: whoever opens one can read it.
pub const HOLDERS: &[&str] = &["draw.Kid", "draw.Local", "draw.Back", "dom.Out", "parts.Page", "parts.Entry"];

/// What a function of the user does with hashes.
#[derive(PartialEq)]
enum Hashes {
    Nothing,
    /// It gives a function that makes them to `std/model.vow`, which keeps them to itself.
    Lends,
    /// It can have one in its hands.
    Holds,
}

/// Whether the user, and not `derive`, wrote the function.
fn written(effects: &Effects, checked: &Checked, f: &FnDecl) -> bool {
    !effects.is_library(f.span.file) && !checked.derived.contains(&f.name)
}

fn hashes(effects: &Effects, checked: &Checked, name: &Name) -> Hashes {
    let env = checked.checker.env();
    let of = |n: &str| env.decl(n).and_then(|d| function(d, n));
    let Some(f) = of(name).filter(|f| !effects.is_library(f.span.file)) else { return Hashes::Nothing };
    // A derived hash is made of others and does nothing else with them.
    if name.ends_with(".hash") && !written(effects, checked, f) {
        return Hashes::Nothing;
    }
    let makes_one = |n: &str| match of(n) {
        Some(g) if !effects.is_library(g.span.file) => n.ends_with(".hash"),
        _ => gives_hash(n),
    };
    let global = |t: &Term| match t {
        Term::Global { name, .. } => Some(name.clone()),
        _ => None,
    };
    let compares = |t: &Term| {
        global(t).is_some_and(|n| of(&n).is_some_and(|g| !written(effects, checked, g)) && (n.ends_with(".eq") || &*n == "table.same"))
    };
    // Each argument is mentioned once more, by itself.
    let (mut made, mut lent) = (0, 0);
    let mut slots = false;
    mentions(f, &mut |what, _| match what {
        Mention::Global(n, args) => {
            made += i32::from(makes_one(n));
            if n.starts_with("model.") && of(n).is_some_and(|g| effects.is_library(g.span.file)) {
                lent += args.windows(2).filter(|a| compares(a[0]) && global(a[1]).is_some_and(|n| makes_one(&n))).count() as i32;
            }
        }
        Mention::Opened(ty, arms, with) if &**ty == "table.Table" => {
            // The access to one of the other fields: `keys`, `values`, `index` and a proof are its fields.
            let other = |t: &Term| matches!(t, Term::Var { idx, .. } if matches!(idx, 2 | 3));
            slots |= with || !arms.iter().all(|a| other(&a.body));
        }
        Mention::Opened(ty, ..) => slots |= HOLDERS.contains(&&**ty),
        Mention::Threads(_) => {}
    });
    match (made - lent, lent) {
        (0, 0) if !slots => Hashes::Nothing,
        (0, _) if !slots => Hashes::Lends,
        _ => Hashes::Holds,
    }
}

/// The hash of a declaration, and what it mentions.
type Content = Rc<(Key, Vec<Name>)>;

/// The declarations of a program.
pub struct Contents<'a> {
    checked: &'a Checked,
    effects: Effects<'a>,
    known: RefCell<HashMap<Name, Content>>,
}

impl<'a> Contents<'a> {
    pub fn new(checked: &'a Checked, loaded: &'a load::Loaded) -> Contents<'a> {
        Contents { checked, effects: Effects::new(checked, loaded), known: RefCell::default() }
    }

    fn is_library(&self, name: &Name) -> bool {
        self.checked.checker.env().decl(name).is_some_and(|d| self.effects.is_library(d.span().file))
    }

    fn content(&self, d: &Decl) -> Content {
        if let Some(c) = self.known.borrow().get(d.name()) {
            return c.clone();
        }
        let c = Rc::new((vow_kernel::decl_hash(d, &|_| None), vow_kernel::deps(d)));
        self.known.borrow_mut().insert(d.name().clone(), c.clone());
        c
    }

    /// The names and hashes of all that `entry` reaches, itself included. `None` if one of them is
    /// not known.
    fn reached(&self, entry: &str) -> Option<BTreeMap<Name, Key>> {
        let env = self.checked.checker.env();
        let mut found = BTreeMap::new();
        let mut seen: BTreeSet<Name> = BTreeSet::new();
        let mut todo: Vec<Name> = vec![entry.into()];
        while let Some(n) = todo.pop() {
            if !env.is_checked(&n) {
                return None;
            }
            // A builtin of the kernel, whose name says it all, or a declaration that has the name.
            let Some(d) = env.decl(&n) else { continue };
            if seen.insert(d.name().clone()) {
                let c = self.content(d);
                found.insert(d.name().clone(), c.0);
                todo.extend(c.1.iter().filter(|n| !seen.contains(*n)).cloned());
            }
        }
        Some(found)
    }

    /// Whether a program that calls `entry` can have threads. One that does is built differently in every part.
    pub fn threads(&self, entry: &str) -> bool {
        self.effects.reach(&[Name::from(entry)], &|_, _| false).kinds().has(Kind::Threads)
    }

    /// The key for the test whose program calls `entry`, or why it has to run each time. `serves`: it has
    /// parameters, and `entry` answers the requests of `vow test`. `conditions` is everything else
    /// that the result depends on.
    pub fn key(&self, entry: &str, serves: bool, conditions: &str) -> Result<Under, Always> {
        let start = Name::from(entry);
        let serve = |by: &str, n: &str| serves && by == entry && n == "gen.serve";
        let r = self.effects.reach(&[start], &serve);
        let harmless = Kinds::of(&[Kind::Output, Kind::Wait]);
        if r.kinds().with(harmless) != harmless {
            return Err(Always::Reaches(r.kinds().without(harmless)));
        }
        // Which way the library computes a sum depends on the processor, and the sum does not. A user who asks for it can do anything with it.
        let env = self.checked.checker.env();
        let asks = |by: &Name, n: &Name| {
            ANSWERS.contains(&&**n) && (&**n != MACHINE || !self.is_library(by)) || n.starts_with("hard.") && !self.is_library(by)
        };
        if r.procs.iter().any(|by| env.decl(by).is_some_and(|d| self.content(d).1.iter().any(|n| asks(by, n)))) {
            return Err(Always::System);
        }
        let mut lends = false;
        for n in &r.procs {
            match hashes(&self.effects, self.checked, n) {
                Hashes::Nothing => {}
                Hashes::Lends => lends = true,
                Hashes::Holds => return Err(Always::Hashes),
            }
        }
        // What the library does with hashes depends on them if values that are equal have different ones.
        // What `derive` makes sees to that, but not what a user wrote for a field.
        let fits = |n: &Name| {
            let f = env.decl(n).and_then(|d| function(d, n));
            !(n.ends_with(".eq") || n.ends_with(".hash")) || !f.is_some_and(|f| written(&self.effects, self.checked, f))
        };
        if lends && !r.procs.iter().all(fits) {
            return Err(Always::Hashes);
        }
        let mut b = Vec::new();
        for part in [DIR, COMPILER, std::env::consts::OS, std::env::consts::ARCH, conditions, entry] {
            put(&mut b, part.as_bytes());
        }
        let imported = |d: &&Decl| matches!(d, Decl::Extern(e) if e.link != Link::Builtin);
        let imports: Vec<&Decl> = self.checked.checker.env().decls().into_iter().filter(imported).collect();
        put(&mut b, &(imports.len() as u64).to_le_bytes());
        for d in imports {
            put(&mut b, &self.content(d).0);
        }
        let mut parts = Vec::new();
        put(&mut parts, &sha256(&b));
        for (name, hash) in self.reached(entry).ok_or(Always::Unchecked)? {
            put(&mut b, name.as_bytes());
            put(&mut b, &hash);
            put(&mut parts, name.as_bytes());
            parts.extend_from_slice(&hash[..SHORT]);
        }
        Ok(Under { key: sha256(&b), parts })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_changed_is_named() {
        let under = |conditions: &str, decls: &[(&str, u8)]| {
            let mut parts = Vec::new();
            put(&mut parts, conditions.as_bytes());
            for (n, h) in decls {
                put(&mut parts, n.as_bytes());
                parts.extend_from_slice(&[*h; SHORT]);
            }
            Under { key: [0; 32], parts }
        };
        let old = under("x", &[("a", 1), ("b", 2), ("c", 3)]);
        assert_eq!(since(&old.parts, &old.parts), Some(Since::Nothing));
        assert_eq!(since(&old.parts, &under("y", &[("a", 1)]).parts), Some(Since::Conditions));
        let changed = |n: &[&str]| Some(Since::Changed(n.iter().map(|s| s.to_string()).collect()));
        assert_eq!(since(&old.parts, &under("x", &[("a", 1), ("b", 9), ("c", 3)]).parts), changed(&["b"]));
        assert_eq!(since(&old.parts, &under("x", &[("a", 1), ("c", 3), ("d", 4)]).parts), changed(&["d", "b"]));
        for cut in 1..old.parts.len() {
            // Whatever is left says something or nothing; it does not panic.
            let _ = since(&old.parts[..cut], &old.parts);
        }
    }

    #[test]
    fn an_entry_that_is_damaged_is_none() {
        for cases in [None, Some([200, 3, u64::MAX])] {
            let p = Passed { stdout: "a\n".into(), stderr: String::new(), cases };
            let bytes = p.encode();
            assert_eq!(Passed::decode(&bytes), Some(p));
            for i in 0..bytes.len() {
                assert_eq!(Passed::decode(&bytes[..i]), None, "cut at {i}");
            }
            assert_eq!(Passed::decode(&[&bytes[..], b"x"].concat()), None);
        }
    }
}
