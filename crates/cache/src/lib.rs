//! The proof cache of Vow: lets a run skip type-checking declarations whose check result
//! is already known from an earlier run.
//!
//! # How it works
//!
//! Every declaration that checked completely gets a *semantic hash*: the kernel's
//! [`vow_kernel::decl_hash`] of its elaborated form, chained through the semantic hashes
//! of its dependencies (a builtin's is fixed, derived from its name and
//! [`vow_kernel::KERNEL_VERSION`]). It ignores spans and binder names; the names of a constructor's fields
//! count, because `x.f` finds a field by its name.
//!
//! The *cache key* of a declaration about to be checked is SHA-256 over the cache format
//! version, `KERNEL_VERSION`, the verification mode (the kernel alone, or the kernel and
//! the second checker with its [`SecondChecker::fingerprint`], for `vow-recheck` the
//! [`RECHECK_VERSION`] derived from its source), the full serialisation of the declaration as parsed (binder
//! names included, spans relative to the declaration's own start, file number excluded),
//! and the name and semantic hash of each dependency in sorted order. The dependencies are
//! the globals the declaration names plus `Str` when it contains a string literal (whose
//! type the kernel takes from the declaration of `Str`). A dependency on the lemma
//! `f.unfold` that the kernel derives for a `decreases` function `f` resolves to `f`'s
//! semantic hash, as a constructor resolves to its data type's. So editing a
//! declaration changes its key; changing what a dependency means changes its dependents'
//! keys; whitespace or comments inside a declaration change only that declaration's key;
//! moving a declaration or editing text before it changes no key.
//!
//! An entry holds the elaborated declaration with binder names and relative spans. On a
//! hit the spans are placed at the current declaration's position and file, and the
//! declaration is registered with [`vow_kernel::Env::assume_decl`] (and, with a second
//! checker, with [`SecondChecker::assume`]) instead of being checked. Only successful
//! checks are stored, and a declaration is neither looked up nor stored when a
//! dependency has no semantic hash (it failed, or depends on a failure).
//!
//! The semantic hash of a `proc`, and of the members of a `rec` group, leaves out its body: a
//! proc never computes in a type, so what uses it depends on its type only (`meaning`), and on whether it ends. The kernel
//! found that in the body and wrote it into the declaration, where the hash has it.
//!
//! # Units
//!
//! [`Units`] keep all declarations of a file together, so that a file which did not change is neither
//! parsed nor hashed again. A unit counts under the same condition as the entries of its declarations: what
//! they use from other files means what it meant then. Its declarations are read when somebody
//! asks for them ([`Later`]).
//!
//! # Two checkers
//!
//! With a second checker ([`CachedEnv::with_recheck`]), every declaration the kernel
//! accepts is given in its elaborated form to the second checker before it is returned as
//! accepted and before anything is stored; a declaration either rejects (or gives up on)
//! is an error, is not stored and gets no semantic hash, so nothing that depends on it is
//! stored either. A declaration the kernel accepted only against a dependency that failed
//! one of the checkers is not given to the second checker (which does not know that
//! dependency) and is not counted as re-checked. Because the mode is part of the key, an
//! entry stored with the kernel alone is never reused as verified by both, and an entry
//! stored by another version of the second checker is never reused. Linear ownership is
//! checked by its own checker inside the kernel only; the second checker does not
//! re-check it.
//!
//! The kernel copies some spans and binder names *from a dependency* into the annotations
//! it fills in (for example the arms of a stuck `match` in an inferred motive). Such a
//! span is stored relative to the dependency it lies in and placed at that dependency's
//! current position on a hit, so moving declarations around keeps them exact. They have
//! no meaning, so they are not in the key: after whitespace edits or binder renames
//! *inside* a dependency, a reused declaration may show the dependency's old offsets or
//! names in those annotations.
//!
//! # Trust
//!
//! **The cache directory is part of the trusted base.** An entry is believed: it is
//! registered without being type-checked. The SHA-256 at the end of each file detects
//! accidents (truncation, bit flips, torn writes, a file copied under another key's
//! name), not forgeries: anyone who can write to the directory can make any statement
//! "proved". Do not share a cache directory with untrusted parties, and re-verify with a
//! cold run (`--no-cache` in the CLI, or [`CachedEnv::new`] with `None`) when it matters.
//!
//! A reused declaration is as trustworthy as a checked one provided that (1) the entry
//! was written by this code from a successful `check_decl` under the same
//! `KERNEL_VERSION` and verification mode (so, with a second checker, after both
//! checkers accepted it), and (2) checking a declaration depends only on the declaration and
//! the meaning of the globals it mentions, which the key captures, and on the lemmas that
//! `auto` found by their name. Those are named in the elaborated declaration only, so an entry
//! also holds a hash of the globals that the elaboration added, of their meaning and of whether
//! they are in the file of the declaration or in that of what they are about (only there does
//! `auto` find a lemma, and a text with values the function `D.show` of a type `D`); when it
//! differs from what the program declares now, the entry is a miss. A lemma that is new cannot
//! make an accepted declaration wrong, but `auto` tries it within fixed limits and may miss the proof that
//! it found before. So an entry holds what was looked for by name, too, and is a miss when something else is
//! found now (`sought.rs`): the cache never decides whether a program is accepted. A new function `T.free`
//! changes what a declaration means: a `?` that freed the parts of a `T` calls it from then on. So a declaration with a `?`
//! depends on all of these functions that there are.
//!
//! # Robustness
//!
//! Unreadable, truncated or corrupt files, wrong magic, files without the code of the user's key (`key.rs`), payloads that fail to
//! deserialise and entries `assume_decl` refuses are all misses: the declaration is
//! checked and the entry rewritten. Write errors are ignored (the cache is an
//! optimisation); writes go through a temporary file and a rename, so they never leave a
//! torn entry under a real name. The deserialiser never panics, never allocates more
//! than its input justifies and bounds nesting depth.

mod ahead;
mod key;
mod memory;
mod pack;
mod ser;
mod shelf;
mod sought;
mod stack;
mod store;
mod unit;
#[cfg(windows)]
mod windows;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

use vow_core::builtins::{BUILTINS, UNFOLD_SUFFIX};
use vow_core::later::Later;
use vow_core::{Decl, Diag, FnDecl, FnKind, Name, RecDecl, Span, Term};
use vow_kernel::{decl_hash, sha256, Env, Questions, KERNEL_VERSION};

pub use ahead::{Coming, Maker};
pub use key::KEY_VAR;
pub use memory::{about, Memory};
pub use shelf::{tidy, Shelf, MOST, USUAL};
pub use store::Cache;
use store::FORMAT_VERSION;
pub use unit::{Contents, Damaged, Folder, Is, Unit, Units};

/// The version of `vow-recheck` this crate is built with: a fingerprint of its source.
pub const RECHECK_VERSION: &str = concat!("vow-recheck/", env!("VOW_RECHECK_FINGERPRINT"));

/// The independent checker a [`CachedEnv`] runs on every declaration the kernel accepts.
/// `vow_recheck::Rechecker` implements it; tests substitute others.
pub trait SecondChecker {
    /// Identifies this checker's version; part of every cache key. Two checkers with the
    /// same fingerprint must give the same verdicts.
    fn fingerprint(&self) -> &str;
    /// Re-verifies an elaborated declaration the kernel has just accepted; on success it
    /// is added. Same contract as `vow_recheck::Rechecker::add`.
    fn check(&mut self, elaborated: &Decl) -> Result<(), Vec<Diag>>;
    /// Registers, without checking, an elaborated declaration both checkers verified when
    /// it was stored. Same contract as `vow_recheck::Rechecker::assume`.
    fn assume(&mut self, elaborated: &Decl) -> Result<(), Vec<Diag>>;
    /// Registers, without checking, the declarations of `later` before all others, each when it is first needed. Same
    /// contract as `vow_recheck::Rechecker::assume_later`. `false`, and nothing has changed, when it cannot do that.
    fn assume_later(&mut self, _later: Rc<dyn Later>) -> bool {
        false
    }
    /// The declarations that this checker takes without a proof, as `vow_recheck::Rechecker::assumptions` says them.
    fn assumptions(&self) -> Vec<String> {
        Vec::new()
    }
    /// What makes a checker like this one, that has verified nothing. `None`: then no other thread checks ([`CachedEnv::work_with`]).
    fn maker(&self) -> Option<Maker> {
        None
    }
    /// A checker that has verified the same declarations. `None` when it cannot be copied:
    /// only [`CachedEnv::copy`] needs that.
    fn copy(&self) -> Option<Box<dyn SecondChecker>> {
        None
    }
}

impl SecondChecker for vow_recheck::Rechecker {
    fn fingerprint(&self) -> &str {
        RECHECK_VERSION
    }

    fn check(&mut self, elaborated: &Decl) -> Result<(), Vec<Diag>> {
        self.add(elaborated)
    }

    fn assume(&mut self, elaborated: &Decl) -> Result<(), Vec<Diag>> {
        vow_recheck::Rechecker::assume(self, elaborated)
    }

    fn assume_later(&mut self, later: Rc<dyn Later>) -> bool {
        vow_recheck::Rechecker::assume_later(self, later);
        true
    }

    fn assumptions(&self) -> Vec<String> {
        vow_recheck::Rechecker::assumptions(self)
    }

    fn maker(&self) -> Option<Maker> {
        Some(std::sync::Arc::new(|| Box::new(vow_recheck::Rechecker::new())))
    }

    fn copy(&self) -> Option<Box<dyn SecondChecker>> {
        Some(Box::new(self.clone()))
    }
}

/// Whether a second-checker diagnostic code means it gave up (not verified) rather than
/// found an error.
pub fn gave_up(code: &str) -> bool {
    code == vow_recheck::codes::E_TOO_DEEP || code == vow_recheck::codes::E_GAVE_UP
}

/// The verification mode as it enters cache keys.
fn mode(second: Option<&dyn SecondChecker>) -> String {
    match second {
        None => "kernel".into(),
        Some(s) => format!("kernel+second:{}", s.fingerprint()),
    }
}

pub(crate) type Hash = [u8; 32];

/// The hash of `decls` as written, in order: the names in them count, their layout and comments do not.
/// It is the same whether they check or not, and says nothing about that. Another version of the compiler may
/// give another one.
pub fn content_hash<'a>(decls: impl IntoIterator<Item = &'a Decl>) -> [u8; 32] {
    let hashes: Vec<Hash> = decls.into_iter().map(|d| memory::text_hash(d).0).collect();
    sha256(hashes.as_flattened())
}

/// The fixed semantic hash of a builtin global.
fn builtin_hash(name: &str) -> Hash {
    let mut b = Vec::new();
    for s in [FORMAT_VERSION, "builtin", KERNEL_VERSION, name] {
        b.extend_from_slice(&(s.len() as u64).to_le_bytes());
        b.extend_from_slice(s.as_bytes());
    }
    sha256(&b)
}

fn is_builtin(name: &str) -> bool {
    BUILTINS.iter().any(|(n, _)| *n == name)
}

/// Terms nested at most this deep are serialised and deserialised on the caller's stack;
/// deeper ones on a big stack (spawning a thread costs more than the work it protects).
const INLINE_DEPTH: usize = 1000;

/// Runs `f`, which recurses over the terms of `d`, on a stack big enough for them.
fn on_stack_for<R>(d: &Decl, f: impl FnOnce() -> R) -> R {
    if ser::decl_nesting(d) <= INLINE_DEPTH {
        f()
    } else {
        stack::on_big_stack(f)
    }
}

/// The cache key of `decl` (as parsed), given its dependencies' semantic hashes.
fn cache_key(decl: &Decl, deps: &[(Name, Hash)], mode: &str) -> Hash {
    let mut b = Vec::new();
    let mut w = ser::W::new(&mut b, ser::Base::of(decl.span()), None);
    w.str(FORMAT_VERSION);
    w.str(KERNEL_VERSION);
    w.str(mode);
    w.decl(decl);
    w.u32(u32::try_from(deps.len()).unwrap_or(u32::MAX));
    for (name, h) in deps {
        w.str(name);
        w.out.extend_from_slice(h);
    }
    sha256(&b)
}

/// The semantic hash of a recorded declaration. It is computed only when a dependent
/// needs it: each `decl_hash` call costs a kernel thread, and most declarations (the
/// theorems at the leaves) are never depended on.
#[derive(Clone)]
enum Sem {
    Done(Hash),
    Pending(Rc<Decl>),
    /// A name whose meaning is another declaration's: a constructor (its data type) or
    /// the derived lemma `f.unfold` (the function `f`).
    Alias(Name),
}

/// A kernel environment that consults a [`Cache`] before checking each declaration, and
/// optionally runs a [`SecondChecker`] on every declaration the kernel accepts.
pub struct CachedEnv {
    env: Env,
    cache: Option<Cache>,
    second: Option<Box<dyn SecondChecker>>,
    /// The verification mode, as it enters cache keys.
    mode: String,
    /// Names (constructors and derived lemmas included) the kernel accepted but the
    /// second checker did not verify: it rejected them, or they depend on such a name.
    unverified: HashSet<Name>,
    rechecked: usize,
    /// Semantic hashes of the declarations that checked completely and whose
    /// dependencies all have one, by global name (constructors share their type's).
    sem: HashMap<Name, Sem>,
    /// The spans of those declarations, by `(file, start)`, to anchor spans copied from
    /// them: `(end, name)`.
    spans: BTreeMap<(u32, u32), (u32, Name)>,
    reused: usize,
    checked: usize,
    /// How many were written to the cache directory.
    stored: usize,
    /// The results kept in memory, when there is a [`Memory`].
    recall: Option<memory::Recall>,
    /// Whether results are written to the cache directory.
    write: bool,
    /// The functions declared so far that a `?` finds by the type of what it frees.
    frees: Vec<Name>,
    /// What is known of whole files ([`unit`]).
    units: Option<Rc<Units>>,
    /// What was declared here and passed the kernel, as a search finds it.
    here: sought::Here,
    /// What the check of the last declaration looked for by name, now or when its entry was written.
    last: Questions,
    /// The same for all declarations of each file, for its unit.
    asked: BTreeMap<u32, Questions>,
    /// Those that check on other threads what comes next.
    ahead: Option<ahead::Ahead>,
    /// See [`CachedEnv::accepted`].
    accepted: (usize, usize),
}

/// What of `elab` can matter to those that mention it: of a proc, only its signature and whether it ends (`FnDecl::ends`, as the kernel found
/// it). A proc never unfolds, so both checkers see of one that is called what these say, and nothing else.
fn meaning(elab: &Decl) -> Decl {
    let short = |f: &FnDecl| FnDecl { body: Rc::new(Term::Type { level: 0, span: Span::NONE }), ..f.clone() };
    match elab {
        Decl::Fn(f) if f.kind == FnKind::Proc => Decl::Fn(short(f)),
        Decl::Rec(r) if r.members().all(|f| f.kind == FnKind::Proc) => {
            Decl::Rec(RecDecl { first: short(&r.first), rest: r.rest.iter().map(short).collect(), span: r.span })
        }
        _ => elab.clone(),
    }
}

/// Whether `name` is that of a function that a `?` may find by a type (`vow_core::passing::free`; those
/// of the library with other names are declared together with their types).
pub fn frees(name: &str) -> bool {
    name.ends_with(".free") || name.ends_with(".free_with")
}

impl CachedEnv {
    /// Checks with the kernel alone. `None` disables caching entirely: every declaration
    /// is checked.
    pub fn new(cache: Option<Cache>) -> CachedEnv {
        CachedEnv::with_second_checker(cache, None)
    }

    /// Checks every declaration with the kernel and then with `vow_recheck::Rechecker`.
    pub fn with_recheck(cache: Option<Cache>) -> CachedEnv {
        CachedEnv::with_second_checker(cache, Some(Box::new(vow_recheck::Rechecker::new())))
    }

    /// Checks every declaration with the kernel and then with `second`, if any.
    pub fn with_second_checker(cache: Option<Cache>, second: Option<Box<dyn SecondChecker>>) -> CachedEnv {
        CachedEnv {
            env: Env::new(),
            cache,
            mode: mode(second.as_deref()),
            second,
            unverified: HashSet::new(),
            rechecked: 0,
            sem: HashMap::new(),
            spans: BTreeMap::new(),
            reused: 0,
            checked: 0,
            stored: 0,
            recall: None,
            write: true,
            frees: Vec::new(),
            units: None,
            here: BTreeMap::new(),
            last: Questions::new(),
            asked: BTreeMap::new(),
            ahead: None,
            accepted: (0, 0),
        }
    }

    /// Same contract as `vow_kernel::Env::check_decl`, except that with a second checker a
    /// declaration the kernel accepts and the second checker rejects is an error (it stays
    /// in the kernel's environment, but nothing that depends on it is re-checked or
    /// stored).
    pub fn check_decl(&mut self, decl: &Decl) -> Result<Decl, Vec<Diag>> {
        let result = match self.recall {
            Some(_) => self.check_remembered(decl),
            None => self.check_or_load(decl),
        };
        self.frees.extend(decl.names().filter(|n| frees(n)).cloned());
        if self.cache.is_some() || self.recall.is_some() {
            match &result {
                Ok(elab) => self.found_from_now_on(elab),
                // The second checker refused what the kernel has now, and finds.
                Err(_) if decl.names().any(|n| self.env.is_checked(n)) => self.found_from_now_on(decl),
                Err(_) => {}
            }
            let last = std::mem::take(&mut self.last);
            if self.units.is_some() {
                sought::join(self.asked.entry(decl.span().file).or_default(), &last);
            }
        }
        result
    }

    /// See [`Env::place`].
    pub fn place(&mut self, checked: &Decl, at: Span) {
        self.env.place(checked, at);
        if let Some(ahead) = &mut self.ahead {
            ahead.placed(at);
        }
    }

    /// What the outcome of checking `decl` depends on beside the globals it names: what its literals
    /// are, and what a `?` in it can find.
    fn unnamed_deps(&self, decl: &Decl) -> Vec<Name> {
        let mut names = ser::implicit_deps(decl);
        if ser::passes_on(decl) {
            names.extend(self.frees.iter().chain(self.units.iter().flat_map(|u| u.frees())).cloned());
        }
        names.retain(|n| decl.names().all(|own| own != n));
        names
    }

    /// Whether a second checker runs.
    pub fn rechecks(&self) -> bool {
        self.second.is_some()
    }

    /// See [`SecondChecker::assumptions`]. Nothing without a second checker.
    pub fn assumptions(&self) -> Vec<String> {
        self.second.as_ref().map(|s| s.assumptions()).unwrap_or_default()
    }

    /// Number of declarations the second checker has verified so far (not counting those
    /// reused from the cache).
    pub fn rechecked(&self) -> usize {
        self.rechecked
    }

    /// How many declarations the kernel accepted, and how many the second checker, if there is one. Counted where each says so, on
    /// whatever thread, or where the cache says that it did. A program is right only if this is the number of its declarations.
    pub fn accepted(&self) -> (usize, Option<usize>) {
        (self.accepted.0, self.second.is_some().then_some(self.accepted.1))
    }

    /// `count` declarations were accepted by the kernel, and by the second checker if `second`.
    fn accepts(&mut self, count: usize, second: bool) {
        self.accepted.0 += count;
        self.accepted.1 += if second { count } else { 0 };
    }

    pub fn env(&self) -> &Env {
        &self.env
    }

    /// The cache on disk that it uses, if any.
    pub fn cache(&self) -> Option<&Cache> {
        self.cache.as_ref()
    }

    /// Number of declarations taken from the cache so far.
    pub fn reused(&self) -> usize {
        self.reused
    }

    /// Number of declarations that are in the cache directory now.
    pub fn kept(&self) -> usize {
        self.reused + self.stored
    }

    /// Number of declarations checked by the kernel so far.
    pub fn checked(&self) -> usize {
        self.checked
    }

    /// The name whose `sem` entry holds `name`'s hash.
    fn owner(&self, name: &str) -> Name {
        match self.sem.get(name) {
            Some(Sem::Alias(d)) => d.clone(),
            _ => name.into(),
        }
    }

    /// The semantic hash of `name` if already computed (or a builtin).
    fn done_hash(&self, name: &str) -> Option<Hash> {
        match self.sem.get(&*self.owner(name)) {
            Some(Sem::Done(h)) => Some(*h),
            Some(_) => None,
            None => self.units.as_ref().and_then(|u| u.sem(name)).or_else(|| is_builtin(name).then(|| builtin_hash(name))),
        }
    }

    /// The semantic hash of `name`, computing it (and any pending hashes it needs, in
    /// dependency order, without recursion) if needed. `None` when `name` has none.
    fn dep_hash(&mut self, name: &str) -> Option<Hash> {
        let mut todo = vec![self.owner(name)];
        while let Some(n) = todo.last().cloned() {
            let d = match self.sem.get(&n) {
                Some(Sem::Pending(d)) => d.clone(),
                _ => {
                    todo.pop();
                    continue;
                }
            };
            let missing: Vec<Name> = ser::deps(&d)
                .iter()
                .chain(&ser::implicit_deps(&d))
                .map(|x| self.owner(x))
                .filter(|x| matches!(self.sem.get(x), Some(Sem::Pending(_))))
                .collect();
            if missing.is_empty() {
                let h = self.semantic_hash(&d);
                self.sem.insert(n, Sem::Done(h));
                todo.pop();
            } else {
                todo.extend(missing);
            }
        }
        self.done_hash(name)
    }

    /// The kernel's hash of `d` (whose dependencies' hashes are all computed), chained with
    /// the hashes of its implicit dependencies, which the kernel's hash does not cover.
    fn semantic_hash(&self, d: &Decl) -> Hash {
        let h = decl_hash(d, &|x| self.done_hash(x));
        let implicit = ser::implicit_deps(d);
        if implicit.is_empty() {
            return h;
        }
        let mut b = h.to_vec();
        for n in &implicit {
            b.extend_from_slice(&(n.len() as u64).to_le_bytes());
            b.extend_from_slice(n.as_bytes());
            match self.done_hash(n) {
                Some(x) => {
                    b.push(1);
                    b.extend_from_slice(&x);
                }
                None => b.push(0),
            }
        }
        sha256(&b)
    }

    /// The dependencies of `decl` (named and implicit, sorted and deduplicated) with their
    /// semantic hashes, or `None` if one has none.
    fn dep_hashes(&mut self, decl: &Decl) -> Option<Vec<(Name, Hash)>> {
        let mut names = ser::deps(decl);
        names.extend(self.unnamed_deps(decl));
        names.sort();
        names.dedup();
        names.into_iter().map(|d| self.dep_hash(&d).map(|h| (d, h))).collect()
    }

    /// What identifies the outcome of checking `decl` here, up to the places in it: the declaration and what it depends
    /// on. `None` when that has not all been checked.
    pub fn key(&mut self, decl: &Decl) -> Option<[u8; 32]> {
        let deps = self.dep_hashes(decl)?;
        Some(on_stack_for(decl, || cache_key(decl, &deps, &self.mode)))
    }

    /// Where `name` is, as far as that matters for whether the kernel finds it by its name for a goal in the file `file`: whether it
    /// is declared there, and in the file of each of what it is about. `None` if that is not known.
    fn law_place(&self, name: &str, file: u32) -> Option<Vec<u8>> {
        let Some(at) = self.span_of(name) else { return Some(vec![0]) };
        let mut place = vec![1 + u8::from(at.file == file)];
        // One in the file itself is found wherever the others are.
        if at.file != file {
            place.extend(memory::beside(name, at.file, || self.env.decl(name), |n| self.span_of(n).map(|s| s.file))?);
        }
        Some(place)
    }

    /// The position of the declaration that has `name`.
    fn span_of(&self, name: &str) -> Option<Span> {
        self.units.as_ref().and_then(|u| u.span(name)).or_else(|| self.env.decl(name).map(|d| d.span()))
    }

    /// The hash of the globals that `elab` names and its source, which names `deps`, does not:
    /// the lemmas that `auto` found, for the most part. `None` if one has no semantic hash.
    fn added_hash(&mut self, elab: &Decl, deps: &[(Name, Hash)]) -> Option<Hash> {
        let mut b = Vec::new();
        for n in ser::deps(elab) {
            if deps.binary_search_by(|(d, _)| d.cmp(&n)).is_err() {
                b.extend_from_slice(&(n.len() as u64).to_le_bytes());
                b.extend_from_slice(n.as_bytes());
                b.extend(self.law_place(&n, elab.span().file)?);
                b.extend_from_slice(&self.dep_hash(&n)?);
            }
        }
        Some(sha256(&b))
    }

    /// What an entry of a declaration in `file` holds in place of the hash `added` of the added globals: that, and the answers to
    /// `asked` now. `None` if something in them did not check.
    fn found_hash(&mut self, added: Hash, file: u32, asked: &Questions) -> Option<Hash> {
        let (answers, sure) = self.answers(asked, file, false);
        sure.then(|| if answers == sought::NOTHING { added } else { sha256(&[added, answers].concat()) })
    }

    /// [`CachedEnv::check_decl`] without the memory.
    fn check_or_load(&mut self, decl: &Decl) -> Result<Decl, Vec<Diag>> {
        let result = self.found_or_checked(decl);
        match (&result, &mut self.ahead) {
            (Ok(elab), Some(ahead)) => ahead.accepted(elab),
            // What comes after an error is checked here.
            (Err(_), _) => self.ahead = None,
            _ => {}
        }
        result
    }

    fn found_or_checked(&mut self, decl: &Decl) -> Result<Decl, Vec<Diag>> {
        let mut dep_hashes = if self.cache.is_some() || self.recall.is_some() { self.dep_hashes(decl) } else { None };
        let key = dep_hashes.as_ref().map(|ds| on_stack_for(decl, || cache_key(decl, ds, &self.mode)));
        if let (Some(key), Some(deps)) = (&key, &dep_hashes) {
            match self.lookup(key, decl, deps) {
                Some(Ok(elab)) => {
                    self.reused += 1;
                    self.accepts(1, self.second.is_some());
                    if let Some(ahead) = &mut self.ahead {
                        ahead.was_known(decl);
                    }
                    self.record(&elab);
                    return Ok(elab);
                }
                Some(Err(ds)) => return Err(ds),
                None => {}
            }
        }
        self.checked += 1;
        let elab = match self.known(decl) {
            ahead::Known::Checked(known) => {
                let (elab, asked) = *known;
                self.last = asked;
                self.rechecked += usize::from(self.second.is_some());
                self.accepts(1, self.second.is_some());
                elab
            }
            ahead::Known::Nothing => match self.check_here(decl)? {
                (elab, true) => elab,
                (elab, false) => return Ok(elab),
            },
            // Something is wrong with the compiler, and it says so. Here it is checked for the sake of those that need it.
            ahead::Known::Lost => {
                let (elab, _) = self.check_here(decl)?;
                self.mark_unverified(&elab);
                return Err(vec![CachedEnv::lost(decl)]);
            }
        };
        let last = std::mem::take(&mut self.last);
        let added = dep_hashes.take().and_then(|ds| self.added_hash(&elab, &ds));
        let found = added.and_then(|added| self.found_hash(added, elab.span().file, &last));
        self.last = last;
        if added.is_some() {
            self.record(&elab);
        }
        if let (Some(cache), Some(key), Some(added)) =
            (self.cache.as_ref().filter(|_| self.write && self.damaged().is_none()), &key, &found)
        {
            let anchor = |s: Span| self.anchor(s);
            let mut asked = unit::Writer::default();
            sought::write(&self.last, &mut asked);
            let decl = on_stack_for(&elab, || ser::encode_decl(&elab, Some(&anchor)));
            let decl = [asked.0, decl].concat();
            // The cache is an optimisation: a failed write only costs a later miss.
            self.stored += usize::from(cache.keep(key, added, &decl));
        }
        Ok(elab)
    }

    /// Checks `decl` with the kernel and the second checker on this thread. `false`: only with the kernel, since the second one
    /// does not have what it depends on, and there is an error already.
    fn check_here(&mut self, decl: &Decl) -> Result<(Decl, bool), Vec<Diag>> {
        let checked = self.env.check_decl(decl);
        self.last = self.env.sought();
        let elab = checked?;
        if self.second.is_some() {
            if self.has_unverified_dep(decl) || self.has_unverified_dep(&elab) {
                // The kernel accepted it against a dependency the second checker does not
                // have; that dependency's own error is reported. Not re-checked, not
                // recorded, not stored (it has no semantic hash: `dep_hashes` is `None`).
                self.mark_unverified(&elab);
                self.accepts(1, false);
                return Ok((elab, false));
            }
            if let Some(second) = self.second.as_mut() {
                if let Err(ds) = second.check(&elab) {
                    self.mark_unverified(&elab);
                    return Err(disagreement(decl.name(), ds));
                }
            }
            self.rechecked += 1;
        }
        self.accepts(1, self.second.is_some());
        Ok((elab, true))
    }

    /// A dependency of `decl` the second checker does not have: one that failed in the
    /// kernel (registered there by its signature only) or that the second checker did
    /// not verify.
    fn has_unverified_dep(&self, decl: &Decl) -> bool {
        if self.unverified.is_empty() && !self.env.has_errors() {
            return false;
        }
        let mut deps = ser::deps(decl);
        deps.extend(ser::implicit_deps(decl).into_iter().filter(|n| n != decl.name()));
        deps.iter().any(|d| !self.env.is_checked(d) || self.unverified.contains(d))
    }

    /// Records that the second checker does not have `elab` (or its constructors or
    /// derived lemma).
    fn mark_unverified(&mut self, elab: &Decl) {
        self.unverified.extend(elab.names().cloned());
        match elab {
            Decl::Data(d) => self.unverified.extend(d.ctors.iter().map(|c| Name::from(format!("{}.{}", d.name, c.name)))),
            Decl::Fn(_) | Decl::Rec(_) => {
                let measured = elab.fns().filter(|f| f.has_unfold());
                self.unverified.extend(measured.map(|f| Name::from(format!("{}{UNFOLD_SUFFIX}", f.name))));
            }
            _ => {}
        }
    }

    /// The cached elaborated declaration for `key`, rebased onto `decl`'s position and
    /// registered in the environment (and with the second checker); `None` (with the
    /// environment unchanged) on a miss. An error when the kernel took the entry and the
    /// second checker refused it, which a correct cache never causes.
    fn lookup(&mut self, key: &Hash, decl: &Decl, deps: &[(Name, Hash)]) -> Option<Result<Decl, Vec<Diag>>> {
        let cache = self.cache.as_ref()?;
        // A redeclaration may hit too; `assume_decl` refuses it and the kernel reports it.
        let entry = cache.entry(key)?;
        let (&added, bytes) = entry.parts()?;
        let mut rest = unit::Reader(bytes);
        let asked = sought::read(&mut rest)?;
        let bytes = rest.0;
        let resolve = |name: &str| self.span_of(name);
        let (base, resolve) = (decl.span(), Some(&resolve as ser::Resolver));
        let (elab, deep) = match ser::decode_decl(bytes, base, resolve, INLINE_DEPTH) {
            Ok(d) => (d, false),
            Err(ser::Bad::TooDeep) => (stack::on_big_stack(|| ser::decode_decl(bytes, base, resolve, ser::MAX_DEPTH)).ok()?, true),
            Err(ser::Bad::Malformed) => return None,
        };
        let fits = elab.names().eq(decl.names())
            && elab.span() == decl.span()
            && self.added_hash(&elab, deps).and_then(|a| self.found_hash(a, elab.span().file, &asked)) == Some(added);
        if fits && self.env.assume_decl(&elab).is_ok() {
            if let Some(second) = self.second.as_mut() {
                if let Err(ds) = second.assume(&elab) {
                    self.mark_unverified(&elab);
                    let ds = ds.into_iter().map(|d| {
                        d.note(format!(
                            "the proof cache entry for `{}` was taken by the kernel but refused by the second checker; \
                             delete the cache directory and check again, and report this as a compiler bug",
                            decl.name()
                        ))
                    });
                    return Some(Err(ds.collect()));
                }
            }
            self.last = asked;
            return Some(Ok(elab));
        }
        if deep {
            stack::on_big_stack(move || drop(elab));
        }
        None
    }

    /// The recorded declaration whose span contains `s`, with its span.
    fn anchor(&self, s: Span) -> Option<(Name, Span)> {
        if s == Span::NONE {
            return None;
        }
        let Some((&(file, start), (end, name))) = self.spans.range((s.file, 0)..=(s.file, s.start)).next_back() else {
            return self.units.as_ref()?.anchor(s);
        };
        (file == s.file && s.start <= s.end && s.end <= *end).then(|| (name.clone(), Span { file, start, end: *end }))
    }

    /// Records a declaration just added to the environment, whose dependencies all have
    /// semantic hashes: its hash (computed lazily) and its span.
    fn record(&mut self, elab: &Decl) {
        if let Some(units) = &self.units {
            units.checked(elab);
        }
        for (name, span) in elab.named() {
            if span != Span::NONE {
                self.spans.insert((span.file, span.start), (span.end, name.clone()));
            }
        }
        match elab {
            Decl::Data(d) => {
                for c in &d.ctors {
                    self.sem.insert(format!("{}.{}", d.name, c.name).into(), Sem::Alias(d.name.clone()));
                }
            }
            Decl::Fn(f) if self.env.is_derived(&format!("{}{UNFOLD_SUFFIX}", f.name)) => {
                self.sem.insert(format!("{}{UNFOLD_SUFFIX}", f.name).into(), Sem::Alias(f.name.clone()));
            }
            // A group has one meaning, so whoever uses a member depends on all of them.
            Decl::Rec(r) => {
                for f in &r.rest {
                    self.sem.insert(f.name.clone(), Sem::Alias(r.first.name.clone()));
                }
                for f in r.members().filter(|f| f.has_unfold()) {
                    self.sem.insert(format!("{}{UNFOLD_SUFFIX}", f.name).into(), Sem::Alias(r.first.name.clone()));
                }
            }
            _ => {}
        }
        self.sem.insert(elab.name().clone(), Sem::Pending(Rc::new(meaning(elab))));
    }
}

impl CachedEnv {
    /// The cache key `decl` would be looked up under in the current environment, or
    /// `None` when a dependency has no semantic hash. For tests and tools.
    /// Always `None` when caching is disabled.
    #[doc(hidden)]
    pub fn key_for(&mut self, decl: &Decl) -> Option<[u8; 32]> {
        self.cache.as_ref()?;
        let ds = self.dep_hashes(decl)?;
        Some(on_stack_for(decl, || cache_key(decl, &ds, &self.mode)))
    }

    /// The semantic hash of a declaration that checked completely, by name; `None` when
    /// it has none (always with caching disabled). For tests and tools.
    #[doc(hidden)]
    pub fn semantic_hash_of(&mut self, name: &str) -> Option<[u8; 32]> {
        self.dep_hash(name)
    }
}

/// The second checker's diagnostics for `name`, which the kernel accepted, with a note
/// saying so.
fn disagreement(name: &Name, ds: Vec<Diag>) -> Vec<Diag> {
    ds.into_iter()
        .map(|d| {
            let note = if gave_up(d.code) {
                format!(
                    "the kernel accepted `{name}`, but the second checker gave up on it, so the two checkers disagree \
                     and `{name}` is not verified; simplify or split it"
                )
            } else {
                format!(
                    "the kernel accepted `{name}`, but the second checker rejected it: the two checkers disagree. \
                     This is a compiler bug; please report it with this program"
                )
            };
            d.note(note).note(format!("declarations that depend on `{name}` are not re-checked"))
        })
        .collect()
}

/// Entry points into the serialisation, for tests and fuzzing. Not a stable interface.
#[doc(hidden)]
pub mod testing {
    use vow_core::{Decl, Span};

    pub use crate::shelf::is_ours;

    fn mine() -> crate::key::Key {
        crate::key::Key::mine(std::path::Path::new(".")).expect("a key")
    }

    /// Of an entry that added nothing and asked nothing.
    fn nothing_found() -> [u8; 32] {
        vow_kernel::sha256(&[])
    }

    /// The full serialisation of `d`, spans relative to `d`'s own span.
    pub fn encode_decl(d: &Decl) -> Vec<u8> {
        crate::stack::on_big_stack(|| crate::ser::encode_decl(d, None))
    }

    /// Reads [`encode_decl`] output, placing relative spans at `base`.
    pub fn decode_decl(bytes: &[u8], base: Span) -> Option<Decl> {
        crate::stack::on_big_stack(|| crate::ser::decode_decl(bytes, base, None, crate::ser::MAX_DEPTH).ok())
    }

    /// The bytes of an entry file holding `d`, which names no more globals than its source,
    /// under `key`.
    pub fn encode_entry(key: &[u8; 32], d: &Decl) -> Vec<u8> {
        crate::store::encode_entry(&mine(), key, &nothing_found(), &[&[0; 4][..], &encode_decl(d)].concat())
    }

    /// The dependencies of `d` as the cache computes them (equal to `vow_kernel::deps`).
    pub fn deps(d: &Decl) -> Vec<vow_core::Name> {
        crate::ser::deps(d)
    }

    /// The bytes of an entry file with an arbitrary payload in the place of a declaration.
    pub fn encode_entry_raw(key: &[u8; 32], payload: &[u8]) -> Vec<u8> {
        crate::store::encode_entry(&mine(), key, &nothing_found(), &[&[0; 4][..], payload].concat())
    }

    /// The declaration in an entry file, as the loader reads it.
    pub fn decode_entry(file: &[u8], key: &[u8; 32], base: Span) -> Option<Decl> {
        crate::stack::on_big_stack(|| {
            let (_, bytes) = crate::store::decode_entry(&mine(), file, key)?;
            let mut rest = crate::unit::Reader(bytes);
            crate::sought::read(&mut rest)?;
            crate::ser::decode_decl(rest.0, base, None, crate::ser::MAX_DEPTH).ok()
        })
    }

    /// The file name of the entry for `key` inside [`crate::Cache::entries_dir`].
    pub fn entry_file_name(key: &[u8; 32]) -> String {
        crate::store::hex(key)
    }
}
