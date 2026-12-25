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
//! An entry is a file in the cache directory, written like those of the proof cache
//! (`crates/cache/src/store.rs`) under a name of its own first, with a checksum: one that is damaged
//! or half written is none. Like the proof cache, the directory is trusted.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use vow_core::sha256::{hex, sha256};
use vow_core::{Decl, FnDecl, Link, Name, Term};

use crate::effects::{function, mentions, Effects, Kind, Kinds, Mention};
use crate::{load, Checked};

/// The compiler this is, its library included.
pub const COMPILER: &str = env!("VOW_COMPILER_FINGERPRINT");

/// The directory for the entries in the cache directory. Another format gets another one.
const DIR: &str = "tests-1";
const MAGIC: &[u8; 8] = b"VOWTEST1";
/// Larger files are not read. Of each stream 64 KiB are kept.
const MAX_FILE: u64 = 1 << 20;

pub type Key = [u8; 32];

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
fn put(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(bytes);
}

fn take<'a>(from: &mut &'a [u8]) -> Option<&'a [u8]> {
    let (n, rest) = from.split_first_chunk::<8>()?;
    let (bytes, rest) = rest.split_at_checked(usize::try_from(u64::from_le_bytes(*n)).ok()?)?;
    *from = rest;
    Some(bytes)
}

impl Passed {
    fn encode(&self, key: &Key) -> Vec<u8> {
        let mut payload = key.to_vec();
        put(&mut payload, self.stdout.as_bytes());
        put(&mut payload, self.stderr.as_bytes());
        let cases = self.cases.map_or(Vec::new(), |c| c.map(u64::to_le_bytes).concat());
        put(&mut payload, &cases);
        [&MAGIC[..], &payload, &sha256(&payload)].concat()
    }

    fn decode(file: &[u8], key: &Key) -> Option<Passed> {
        let (payload, sum) = file.strip_prefix(MAGIC)?.split_last_chunk::<32>()?;
        if sha256(payload) != *sum {
            return None;
        }
        let mut rest = payload.strip_prefix(key)?;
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

/// The entries on disk.
pub struct Store(PathBuf);

static WRITTEN: AtomicU64 = AtomicU64::new(0);

impl Store {
    /// `None` when the directory cannot be used: then every test runs.
    pub fn open(cache: &Path) -> Option<Store> {
        let dir = cache.join(DIR);
        std::fs::create_dir_all(&dir).ok()?;
        Some(Store(dir))
    }

    fn path(&self, key: &Key) -> PathBuf {
        self.0.join(hex(key))
    }

    pub fn get(&self, key: &Key) -> Option<Passed> {
        use std::io::Read;
        let mut bytes = Vec::new();
        let file = std::fs::File::open(self.path(key)).ok()?;
        file.take(MAX_FILE + 1).read_to_end(&mut bytes).ok()?;
        Passed::decode(&bytes, key)
    }

    /// A test that cannot be remembered just runs again, so errors do not matter.
    pub fn put(&self, key: &Key, passed: &Passed) {
        let n = WRITTEN.fetch_add(1, Ordering::Relaxed);
        let path = self.path(key);
        let new = path.with_extension(format!("{}-{n}", std::process::id()));
        if std::fs::write(&new, passed.encode(key)).and_then(|()| std::fs::rename(&new, &path)).is_err() {
            let _ = std::fs::remove_file(&new);
        }
    }

    /// A test that passed once and now failed is not to be believed.
    pub fn forget(&self, key: &Key) {
        let _ = std::fs::remove_file(self.path(key));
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

/// Types of the library in whose values such a number is, besides `table.Table`: whoever opens one can read it.
pub const HOLDERS: &[&str] = &["draw.Kid", "draw.Local", "draw.Back", "dom.Out"];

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
        _ => HASHES.iter().any(|h| n.starts_with(h)),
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

    /// The key for the test whose program calls `entry`, or `None` if it has to run each time. `serves`: it has
    /// parameters, and `entry` answers the requests of `vow test`. `conditions` is everything else
    /// that the result depends on.
    pub fn key(&self, entry: &str, serves: bool, conditions: &str) -> Option<Key> {
        let start = Name::from(entry);
        let serve = |by: &str, n: &str| serves && by == entry && n == "gen.serve";
        let r = self.effects.reach(&[start], &serve);
        let harmless = Kinds::of(&[Kind::Output, Kind::Wait]);
        if r.kinds().with(harmless) != harmless {
            return None;
        }
        let mut lends = false;
        for n in &r.procs {
            match hashes(&self.effects, self.checked, n) {
                Hashes::Nothing => {}
                Hashes::Lends => lends = true,
                Hashes::Holds => return None,
            }
        }
        // What the library does with hashes depends on them if values that are equal have different ones.
        // What `derive` makes sees to that, but not what a user wrote for a field.
        let env = self.checked.checker.env();
        let fits = |n: &Name| {
            let f = env.decl(n).and_then(|d| function(d, n));
            !(n.ends_with(".eq") || n.ends_with(".hash")) || !f.is_some_and(|f| written(&self.effects, self.checked, f))
        };
        if lends && !r.procs.iter().all(fits) {
            return None;
        }
        let mut b = Vec::new();
        for part in [DIR, COMPILER, std::env::consts::OS, std::env::consts::ARCH, conditions, entry] {
            put(&mut b, part.as_bytes());
        }
        let imported = |d: &&Decl| matches!(d, Decl::Extern(e) if matches!(e.link, Link::Import { .. }));
        let imports: Vec<&Decl> = self.checked.checker.env().decls().into_iter().filter(imported).collect();
        put(&mut b, &(imports.len() as u64).to_le_bytes());
        for d in imports {
            put(&mut b, &self.content(d).0);
        }
        for (name, hash) in self.reached(entry)? {
            put(&mut b, name.as_bytes());
            put(&mut b, &hash);
        }
        Some(sha256(&b))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_entry_that_is_damaged_is_none() {
        let key = [7; 32];
        for cases in [None, Some([200, 3, u64::MAX])] {
            let p = Passed { stdout: "a\n".into(), stderr: String::new(), cases };
            let file = p.encode(&key);
            assert_eq!(Passed::decode(&file, &key), Some(p));
            assert_eq!(Passed::decode(&file, &[8; 32]), None);
            for i in 0..file.len() {
                assert_eq!(Passed::decode(&file[..i], &key), None, "cut at {i}");
                let mut other = file.clone();
                other[i] ^= 1;
                assert_eq!(Passed::decode(&other, &key), None, "changed at {i}");
            }
            assert_eq!(Passed::decode(&[&file[..], b"x"].concat(), &key), None);
        }
    }
}
