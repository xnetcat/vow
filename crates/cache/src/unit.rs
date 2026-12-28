//! What is known of a whole source file whose declarations all checked, in one file of the cache directory: a *unit*.
//!
//! With the entries of single declarations (`store`), a program in which one thing changed still has to be parsed, and
//! each entry read, hashed and registered. A unit says at once that every declaration of a file would be found there.
//!
//! # When a unit counts
//!
//! It is found under a hash of what decides how the text is parsed ([`crate::CachedEnv::unit_key`] and `vow_cli::units`): the text,
//! the compiler, and what the imported files add to the names. Then each declaration in it is the same as when the unit was
//! written. It counts only if, beside that,
//!
//! - every global of another file that a declaration mentions, as written or as elaborated, has the semantic hash it had
//!   then, and those that elaboration found by name are in the same files as what they are about;
//! - what the checks looked for by name about something in another file has the same answers (`sought.rs`);
//! - if a `?` stands in the file, the functions `T.free` declared before are the same, with the same hashes.
//!
//! That is what the keys of the entries of all its declarations depend on, so a unit is good exactly when all of them would be. The
//! semantic hashes of the file's own declarations follow from the same, and are in the unit.
//!
//! # How it is read
//!
//! The first part, with a checksum of its own, has the names, the hashes and where the elaborated declarations are; each of
//! these has its own checksum, and is read when a checker first asks for it ([`Later`]). One that is damaged is noticed then.
//! The caller has to ask [`Units::damaged`] and, if so, check without units.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

use vow_core::later::{brings, Later};
use vow_core::{Decl, Link, Name, Span};
use vow_kernel::{sha256, Questions};

use crate::key::Key;
use crate::{frees, on_stack_for, ser, shelf, sought, stack, CachedEnv, Hash, INLINE_DEPTH};

const MAGIC: &[u8; 8] = b"VOWUNIT2";

/// The subdirectory for units (`shelf::KINDS`).
const UNITS: &str = "units-2";

#[derive(Default)]
pub(crate) struct Writer(pub Vec<u8>);

impl Writer {
    pub fn u32(&mut self, n: usize) {
        self.0.extend_from_slice(&u32::try_from(n).unwrap_or(u32::MAX).to_le_bytes());
    }

    pub fn bytes(&mut self, b: &[u8]) {
        self.u32(b.len());
        self.0.extend_from_slice(b);
    }

    fn span(&mut self, s: Span) {
        self.0.extend_from_slice(&s.start.to_le_bytes());
        self.0.extend_from_slice(&s.end.to_le_bytes());
    }

    fn list<T>(&mut self, all: &[T], mut one: impl FnMut(&mut Self, &T)) {
        self.u32(all.len());
        for x in all {
            one(self, x);
        }
    }
}

pub(crate) struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(head)
    }

    pub fn u8(&mut self) -> Option<u8> {
        self.take(1).map(|b| b[0])
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }

    fn hash(&mut self) -> Option<Hash> {
        self.take(32)?.try_into().ok()
    }

    fn bytes(&mut self) -> Option<&'a [u8]> {
        let n = self.u32()? as usize;
        self.take(n)
    }

    pub fn name(&mut self) -> Option<Name> {
        std::str::from_utf8(self.bytes()?).ok().map(Name::from)
    }

    pub fn list<T>(&mut self, mut one: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let n = self.u32()? as usize;
        // Each takes a byte at least, so a length that is wrong takes no memory.
        if n > self.0.len() {
            return None;
        }
        (0..n).map(|_| one(self)).collect()
    }
}

/// What a declaration is for those who look at a whole program.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Is {
    Axiom,
    /// A function of the host.
    Extern,
    /// A function of C, which nothing checks.
    OfC,
    /// A function of the compiler.
    Builtin,
    /// A type of the compiler or of C, of which nothing else is known.
    Opaque,
    Export,
    Other,
}

impl Is {
    pub fn of(d: &Decl) -> Is {
        match d {
            Decl::Axiom(_) => Is::Axiom,
            Decl::Extern(e) if matches!(e.link, Link::Import { .. }) => Is::Extern,
            Decl::Extern(e) if matches!(e.link, Link::C(_)) => Is::OfC,
            Decl::Extern(_) => Is::Builtin,
            Decl::TypeConst(_) => Is::Opaque,
            _ if d.fns().any(|f| f.export || f.compile) => Is::Export,
            _ => Is::Other,
        }
    }

    /// Whether it says something without a proof ([`Later::assumed`]).
    pub(crate) fn assumed(self) -> bool {
        matches!(self, Is::Axiom | Is::Extern | Is::OfC | Is::Builtin | Is::Opaque)
    }

    /// Whether the host sees it ([`Later::linked`]).
    pub(crate) fn linked(self) -> bool {
        matches!(self, Is::Extern | Is::OfC | Is::Builtin | Is::Export)
    }

    const ALL: [Is; 7] = [Is::Axiom, Is::Extern, Is::Builtin, Is::Opaque, Is::Export, Is::Other, Is::OfC];
}

struct Known {
    is: Is,
    /// `derive` wrote it.
    derived: bool,
    /// What it brings ([`brings`]), with the position of the declaration that has the name.
    names: Vec<(Name, Span)>,
    /// How many of `names` are of declarations, not of constructors or lemmas.
    named: usize,
    sem: Hash,
    /// Which of `names` a search may take for lemmas, and what their statements mean (`sought.rs`).
    states: Vec<(usize, Hash)>,
    /// Which of [`Unit::laws`] it depends on.
    laws: Vec<u32>,
    /// Its position. That of a group is not the one of its first member.
    span: Span,
    /// Where its elaborated form is, and the hash of that. The form has all positions relative to `span`.
    at: (usize, usize),
    sum: Hash,
}

/// The bytes of a unit, its key and the number of its file: what [`Unit::read`] needs.
pub(crate) type Source = (Arc<Vec<u8>>, Hash, u32);

/// What a program gets from a file, as a unit has it.
pub struct Unit {
    key: Hash,
    /// The checksum of the first part.
    sum: Hash,
    file: u32,
    /// What the file adds to the names a parser knows (`vow_syntax::Globals::part`); `None` when that cannot be written down.
    pub part: Option<Vec<u8>>,
    /// The names that parsing it declares, beyond those of its declarations.
    pub taken: Vec<Name>,
    pub constants: Vec<Name>,
    /// The names of other files, with their semantic hashes.
    needs: Vec<(Name, Hash)>,
    /// Those that elaboration found by name, and where they were.
    found: Vec<(Name, Vec<u8>)>,
    /// The hash of the functions that a `?` in the file may have found.
    frees: Option<Hash>,
    /// What was looked for by name about what is in other files, and the hash of what was found there.
    asked: Questions,
    answers: Hash,
    laws: Vec<Name>,
    decls: Vec<Known>,
    /// The file, whose elaborated declarations are not looked at yet.
    bytes: Arc<Vec<u8>>,
}

/// What a unit is written from.
pub struct Contents<'a> {
    pub file: u32,
    pub part: Option<Vec<u8>>,
    pub taken: Vec<Name>,
    pub constants: Vec<Name>,
    /// The names of what `derive` wrote, here and elsewhere.
    pub derived: &'a HashSet<Name>,
    /// Each declaration as parsed and as elaborated, with the axioms of the library that it depends on.
    pub decls: &'a [(Decl, Decl, Rc<[Name]>)],
}

impl Unit {
    /// Reads what is under `key`, for a file that has the number `file` now. `None` when that is damaged or something else.
    pub fn read(bytes: impl Into<Arc<Vec<u8>>>, key: &Hash, file: u32) -> Option<Unit> {
        let bytes = bytes.into();
        let mut r = Reader(&bytes);
        if r.take(MAGIC.len())? != MAGIC || r.take(32)? != key {
            return None;
        }
        let sum = r.hash()?;
        let first = r.bytes()?;
        if sha256(&[&key[..], first].concat()) != sum {
            return None;
        }
        let mut at = bytes.len() - r.0.len();
        let mut r = Reader(first);
        let part = if r.u8()? == 1 { Some(r.bytes()?.to_vec()) } else { None };
        let taken = r.list(Reader::name)?;
        let constants = r.list(Reader::name)?;
        let needs = r.list(|r| Some((r.name()?, r.hash()?)))?;
        let found = r.list(|r| Some((r.name()?, r.bytes()?.to_vec())))?;
        let frees = if r.u8()? == 1 { Some(r.hash()?) } else { None };
        let (asked, answers) = (sought::read(&mut r)?, r.hash()?);
        let laws = r.list(Reader::name)?;
        let decls = r.list(|r| {
            let is = *Is::ALL.get(usize::from(r.u8()?))?;
            let derived = r.u8()? == 1;
            let names = r.list(|r| Some((r.name()?, Span { file, start: r.u32()?, end: r.u32()? })))?;
            let named = r.u32()? as usize;
            let span = Span { file, start: r.u32()?, end: r.u32()? };
            let sem = r.hash()?;
            let states = r.list(|r| Some((r.u32()? as usize, r.hash()?)))?;
            let which = r.list(Reader::u32)?;
            let size = r.u32()? as usize;
            let known =
                Known { is, derived, named: named.min(names.len()), names, sem, states, laws: which, span, at: (at, size), sum: r.hash()? };
            at = at.checked_add(size)?;
            Some(known)
        })?;
        if !r.0.is_empty()
            || decls.iter().any(|d| {
                d.names.is_empty() || d.laws.iter().any(|l| *l as usize >= laws.len()) || d.states.iter().any(|(n, _)| *n >= d.names.len())
            })
        {
            return None;
        }
        Some(Unit { key: *key, sum, file, part, taken, constants, needs, found, frees, asked, answers, laws, decls, bytes })
    }

    /// What [`Unit::read`] makes this unit from.
    pub(crate) fn source(&self) -> Source {
        (self.bytes.clone(), self.key, self.file)
    }

    pub fn key(&self) -> &[u8] {
        &self.key
    }

    /// The hash of all that it says: of its declarations, elaborated, and of what they need.
    pub fn sum(&self) -> &[u8] {
        &self.sum
    }

    /// The names of its declarations in their order, of a group that of its first member.
    pub fn declared(&self) -> impl Iterator<Item = &Name> {
        self.decls.iter().map(|d| &d.names[0].0)
    }

    /// The same with those of every member of a group.
    pub fn named(&self) -> impl Iterator<Item = &Name> {
        self.decls.iter().flat_map(|d| &d.names[..d.named]).map(|(n, _)| n)
    }

    /// Each name with the hash of the elaborated declaration that brings it, names of variables and places in it included.
    pub fn bodies(&self) -> impl Iterator<Item = (&Name, &Hash)> {
        self.decls.iter().flat_map(|d| d.names.iter().map(|(n, _)| (n, &d.sum)))
    }

    /// The number of its declarations.
    pub fn declarations(&self) -> usize {
        self.decls.len()
    }

    /// The names of the declarations that are `is`, in the order of the file.
    pub fn those(&self, is: Is) -> impl Iterator<Item = &Name> {
        self.decls.iter().filter(move |d| d.is == is).flat_map(|d| d.names.first()).map(|(n, _)| n)
    }

    /// The names of the declarations that `derive` wrote.
    pub fn derived(&self) -> impl Iterator<Item = &Name> {
        self.decls.iter().filter(|d| d.derived).flat_map(|d| &d.names[..d.named]).map(|(n, _)| n)
    }

    /// The axioms of the library that its declarations depend on.
    pub fn laws(&self) -> impl Iterator<Item = &Name> {
        self.decls.iter().flat_map(|d| &d.laws).map(|l| &self.laws[*l as usize])
    }

    /// All names that nothing else in the program may have.
    pub fn names(&self) -> impl Iterator<Item = &Name> {
        self.decls.iter().flat_map(|d| d.names.iter().map(|(n, _)| n)).chain(&self.taken)
    }
}

/// A declaration that cannot be read.
#[derive(Clone, Debug)]
pub struct Damaged {
    pub name: Name,
    /// The key of its unit.
    pub unit: Hash,
}

/// The units of a program, in its order. Those that count ([`CachedEnv::take_unit`]) are the declarations that were
/// checked before.
pub struct Units {
    units: Vec<Unit>,
    counts: Vec<Cell<bool>>,
    /// The place of each name, its unit and its declaration there.
    names: HashMap<Name, (usize, usize, usize)>,
    /// By place, the unit and the declaration.
    places: Vec<(usize, usize)>,
    /// The names that a search may find by their start, sorted: each with its unit and whether it may be a lemma.
    heads: OnceCell<Vec<(Name, usize, bool)>>,
    /// By unit and declaration.
    read: Vec<Vec<OnceCell<Option<Rc<Decl>>>>>,
    /// The positions of what was checked now, which what is read can refer to.
    now: RefCell<HashMap<Name, Span>>,
    damaged: RefCell<Option<Damaged>>,
}

impl Units {
    /// `None` when two of them have the same name: something is to be said about that.
    pub fn new(units: Vec<Unit>) -> Option<Units> {
        let size = units.iter().flat_map(|u| &u.decls).map(|d| d.names.len()).sum();
        let (mut names, mut places) = (HashMap::with_capacity(size), Vec::with_capacity(size));
        for (u, unit) in units.iter().enumerate() {
            for (d, known) in unit.decls.iter().enumerate() {
                for (name, _) in &known.names {
                    if names.insert(name.clone(), (places.len(), u, d)).is_some() {
                        return None;
                    }
                    places.push((u, d));
                }
            }
        }
        let counts = units.iter().map(|_| Cell::new(false)).collect();
        let read = units.iter().map(|u| u.decls.iter().map(|_| OnceCell::new()).collect()).collect();
        Some(Units { units, counts, names, places, heads: OnceCell::new(), read, now: RefCell::default(), damaged: RefCell::default() })
    }

    pub fn unit(&self, i: usize) -> &Unit {
        &self.units[i]
    }

    pub fn all(&self) -> &[Unit] {
        &self.units
    }

    /// For a copy of units that were taken elsewhere ([`CachedEnv::take_unit`]): from now on those count for which `which` says so.
    pub(crate) fn count(&self, which: impl Fn(usize) -> bool) {
        self.counts.iter().enumerate().for_each(|(i, counts)| counts.set(which(i)));
    }

    /// The file of the unit that has `name`.
    pub fn file_of(&self, name: &str) -> Option<u32> {
        self.known(name).map(|(unit, _)| unit.file)
    }

    /// The declarations of the unit `i`, which counts, as they were checked. One that is damaged is missing.
    pub fn decls_of(&self, i: usize) -> impl Iterator<Item = Rc<Decl>> + '_ {
        self.units[i].declared().filter_map(|n| self.decl(self.place(n)?))
    }

    /// Whether some unit has `name`, counting or not.
    pub fn has(&self, name: &str) -> bool {
        self.names.contains_key(name)
    }

    /// The declaration that was asked for and could not be read, if there is one. Then the outcome of all that was checked
    /// since is worth nothing.
    pub fn damaged(&self) -> Option<Damaged> {
        self.damaged.borrow().clone()
    }

    fn is_damaged(&self, place: usize) {
        let of = |(u, d): &(usize, usize)| Damaged { name: self.units[*u].decls[*d].names[0].0.clone(), unit: self.units[*u].key };
        *self.damaged.borrow_mut() = self.places.get(place).map(of);
    }

    fn known(&self, name: &str) -> Option<(&Unit, &Known)> {
        let &(_, u, d) = self.names.get(name).filter(|(_, u, _)| self.counts[*u].get())?;
        let unit = &self.units[u];
        Some((unit, &unit.decls[d]))
    }

    /// Whether `unit` is one of these and counts.
    pub fn counts(&self, unit: &Unit) -> bool {
        self.counting().any(|u| std::ptr::eq(u, unit))
    }

    /// The number of the file that has `name`, and the hash of its elaborated declaration ([`Unit::bodies`]).
    pub fn body(&self, name: &str) -> Option<(u32, &Hash)> {
        self.known(name).map(|(unit, d)| (unit.file, &d.sum))
    }

    /// The semantic hash of `name`.
    pub(crate) fn sem(&self, name: &str) -> Option<Hash> {
        self.known(name).map(|(_, d)| d.sem)
    }

    /// What `name` says to a search (`sought.rs`).
    pub(crate) fn says(&self, name: &str) -> Option<Hash> {
        let (_, d) = self.known(name)?;
        let states = d.states.iter().find(|(n, _)| *d.names[*n].0 == *name);
        Some(states.map_or(d.sem, |(_, h)| *h))
    }

    /// The names `f_..` of the units that count, each with whether it may be a lemma.
    pub(crate) fn names_about(&self, f: &str) -> impl Iterator<Item = (Name, bool)> + '_ {
        let all = self.heads.get_or_init(|| {
            let mut all = Vec::new();
            for (u, unit) in self.units.iter().enumerate() {
                for d in &unit.decls {
                    let names = d.names[..d.named].iter().enumerate().filter(|(_, (n, _))| sought::has_head(n));
                    all.extend(names.map(|(i, (n, _))| (n.clone(), u, d.states.iter().any(|(s, _)| *s == i))));
                }
            }
            all.sort_unstable();
            all
        });
        let (start, len) = (format!("{f}_"), f.len());
        let first = all.partition_point(|(n, ..)| **n < *start);
        let those = all[first..].iter().take_while(move |(n, ..)| n.starts_with(&start));
        those.filter(move |(n, u, _)| self.counts[*u].get() && sought::has_head_of(n, len)).map(|(n, _, lemma)| (n.clone(), *lemma))
    }

    /// The position of the declaration that has `name`, in a unit that counts or checked now.
    pub(crate) fn span(&self, name: &str) -> Option<Span> {
        if let Some(s) = self.now.borrow().get(name) {
            return Some(*s);
        }
        self.known(name)?.1.names.iter().find(|(n, _)| **n == *name).map(|(_, s)| *s)
    }

    /// `d` was checked and is there now.
    pub(crate) fn checked(&self, d: &Decl) {
        self.now.borrow_mut().extend(positions(d));
    }

    /// The axioms of the library that `name` depends on.
    pub fn laws_of(&self, name: &str) -> Option<impl Iterator<Item = &Name>> {
        self.known(name).map(|(unit, d)| d.laws.iter().map(|l| &unit.laws[*l as usize]))
    }

    /// The units that count.
    fn counting(&self) -> impl Iterator<Item = &Unit> {
        self.units.iter().zip(&self.counts).filter(|(_, c)| c.get()).map(|(u, _)| u)
    }

    /// The functions that a `?` finds by a type.
    pub(crate) fn frees(&self) -> impl Iterator<Item = &Name> {
        self.counting().flat_map(|u| &u.decls).flat_map(|d| &d.names[..d.named]).map(|(n, _)| n).filter(|n| frees(n))
    }

    /// The declaration that starts last before `s` in its file, and contains it.
    pub(crate) fn anchor(&self, s: Span) -> Option<(Name, Span)> {
        let unit = self.counting().find(|u| u.file == s.file)?;
        let named = unit.decls.iter().flat_map(|d| &d.names[..d.named]);
        let (name, span) = named.filter(|(_, at)| *at != Span::NONE && at.start <= s.start).max_by_key(|(_, at)| at.start)?;
        (s.start <= s.end && s.end <= span.end).then(|| (name.clone(), *span))
    }

    fn decode(&self, u: usize, d: usize) -> Option<Decl> {
        let (unit, known) = (&self.units[u], &self.units[u].decls[d]);
        let (at, size) = known.at;
        let bytes = unit.bytes.get(at..at.checked_add(size)?)?;
        if sha256(bytes) != known.sum {
            return None;
        }
        let (base, resolve) = (known.span, |name: &str| self.span(name));
        let decl = match ser::decode_decl(bytes, base, Some(&resolve), INLINE_DEPTH) {
            Err(ser::Bad::TooDeep) => stack::on_big_stack(|| ser::decode_decl(bytes, base, Some(&resolve), ser::MAX_DEPTH)).ok()?,
            other => other.ok()?,
        };
        brings(&decl).iter().eq(known.names.iter().map(|(n, _)| n)).then_some(decl)
    }
}

impl Later for Units {
    fn place(&self, name: &str) -> Option<usize> {
        self.names.get(name).filter(|(_, u, _)| self.counts[*u].get()).map(|(p, ..)| *p)
    }

    fn places(&self) -> usize {
        self.places.len()
    }

    fn decl(&self, place: usize) -> Option<Rc<Decl>> {
        let &(u, d) = self.places.get(place)?;
        let decl = self.read[u][d].get_or_init(|| self.decode(u, d).map(Rc::new)).clone();
        if decl.is_none() {
            self.is_damaged(place);
        }
        decl
    }

    fn refused(&self, place: usize) {
        self.is_damaged(place);
    }

    fn names(&self) -> Vec<&Name> {
        self.counting().flat_map(|u| &u.decls).flat_map(|d| &d.names[..d.named]).map(|(n, _)| n).collect()
    }

    fn axioms(&self) -> Vec<&Name> {
        self.counting().flat_map(|u| u.those(Is::Axiom)).collect()
    }

    fn assumed(&self) -> Vec<&Name> {
        self.counting().flat_map(|u| &u.decls).filter(|d| d.is.assumed()).map(|d| &d.names[0].0).collect()
    }

    fn linked(&self) -> Vec<&Name> {
        let linked = self.counting().flat_map(|u| &u.decls).filter(|d| d.is.linked());
        linked.flat_map(|d| &d.names[..d.named]).map(|(n, _)| n).collect()
    }
}

/// The position of the declaration that has each name of [`brings`], in the same order.
fn positions(d: &Decl) -> Vec<(Name, Span)> {
    let whole = d.span();
    let lemma =
        |n: &Name| d.fns().find(|f| f.has_unfold() && n.strip_prefix(&*f.name).is_some_and(|r| r == vow_core::builtins::UNFOLD_SUFFIX));
    let of = |n: &Name| d.named().find(|(m, _)| *m == n).map(|(_, s)| s).or_else(|| lemma(n).map(|f| f.span)).unwrap_or(whole);
    brings(d).into_iter().map(|n| (n.clone(), of(&n))).collect()
}

impl CachedEnv {
    /// Starts with what `units` has, as far as [`CachedEnv::take_unit`] then takes it. `false`, and nothing has
    /// changed, when that is not possible: for an environment that has declarations already or a memory, or without a cache.
    pub fn start_with(&mut self, units: &Rc<Units>) -> bool {
        if self.cache.is_none() || self.recall.is_some() || !self.sem.is_empty() || self.units.is_some() || self.checked > 0 {
            return false;
        }
        if self.second.as_mut().is_some_and(|s| !s.assume_later(units.clone())) {
            return false;
        }
        self.env.assume_later(units.clone());
        self.units = Some(units.clone());
        true
    }

    /// Takes all declarations of the unit `i` as checked, if everything that they depend on is as it was when they were.
    /// Every file that comes before in the program has to be there. `false` if not: then they are to be checked.
    pub fn take_unit(&mut self, i: usize) -> bool {
        let Some(units) = self.units.clone() else { return false };
        let unit = units.unit(i);
        let same = unit.needs.iter().all(|(n, h)| self.dep_hash(n) == Some(*h))
            && unit.frees.is_none_or(|h| self.all_frees() == Some(h))
            && unit.found.iter().all(|(n, place)| self.law_place(n, unit.file).as_ref() == Some(place))
            && self.answers(&unit.asked, unit.file, true) == (unit.answers, true);
        if same {
            units.counts[i].set(true);
            self.reused += unit.decls.len();
            self.accepts(unit.decls.len(), self.second.is_some());
        } else if let Some(ahead) = &mut self.ahead {
            // Those that work ahead took it for one that counts.
            ahead.stop();
        }
        same
    }

    /// The hash of the functions that a `?` can find by a type, with what they mean.
    fn all_frees(&mut self) -> Option<Hash> {
        let mut names: Vec<Name> = self.frees.iter().chain(self.units.iter().flat_map(|u| u.frees())).cloned().collect();
        names.sort();
        names.dedup();
        let mut b = Writer::default();
        for n in &names {
            b.bytes(n.as_bytes());
            b.0.extend_from_slice(&self.dep_hash(n)?);
        }
        Some(sha256(&b.0))
    }

    /// The hash of the functions that a `?` in a file with `decls` finds if the file is the next: for [`CachedEnv::unit`].
    pub fn before_file(&mut self, decls: &[Decl]) -> Option<[u8; 32]> {
        decls.iter().any(ser::passes_on).then(|| self.all_frees())?
    }

    /// The unit of a file whose declarations were all checked here, one after the other, the last ones so far. `before`
    /// is what [`CachedEnv::before_file`] said before them. `None` when one of them has no semantic hash: it did not check.
    pub fn unit(&mut self, key: &Hash, c: Contents, before: Option<Hash>) -> Option<Vec<u8>> {
        if self.damaged().is_some() {
            return None;
        }
        let own: HashSet<Name> = c.decls.iter().flat_map(|(_, elab, _)| brings(elab)).collect();
        let (mut needs, mut found) = (BTreeMap::new(), BTreeMap::new());
        let mut passes_on = false;
        let mut laws: Vec<Name> = c.decls.iter().flat_map(|(_, _, laws)| laws.iter().cloned()).collect();
        laws.sort();
        laws.dedup();
        let (mut decls, mut bodies) = (Writer::default(), Vec::new());
        decls.u32(c.decls.len());
        for (decl, elab, depends) in c.decls {
            passes_on |= ser::passes_on(decl);
            let mut written = ser::deps(decl);
            written.extend(ser::implicit_deps(decl));
            let (elaborated, implicit) = (ser::deps(elab), ser::implicit_deps(elab));
            for n in elaborated.iter().filter(|n| !own.contains(*n) && !written.contains(n)) {
                if !found.contains_key(n) {
                    found.insert(n.clone(), self.law_place(n, c.file)?);
                }
            }
            for n in written.into_iter().chain(elaborated).chain(implicit) {
                if !own.contains(&n) && !needs.contains_key(&n) {
                    let hash = self.dep_hash(&n)?;
                    needs.insert(n, hash);
                }
            }
            let anchor = |s: Span| self.anchor(s);
            let body = on_stack_for(elab, || ser::encode_decl(elab, Some(&anchor)));
            let is = Is::of(elab);
            decls.0.push(Is::ALL.iter().position(|k| *k == is)? as u8);
            decls.0.push(u8::from(c.derived.contains(elab.name())));
            decls.list(&positions(elab), |w, (n, s)| {
                w.bytes(n.as_bytes());
                w.span(*s);
            });
            decls.u32(elab.names().count());
            decls.span(elab.span());
            let sem = self.dep_hash(elab.name())?;
            decls.0.extend_from_slice(&sem);
            let mut states = Vec::new();
            for (i, name) in elab.names().enumerate() {
                if let Some((h, sure)) = self.as_lemma(name) {
                    states.push((i, sure.then_some(h)?));
                }
            }
            decls.list(&states, |w, (i, h)| {
                w.u32(*i);
                w.0.extend_from_slice(h);
            });
            let which: Vec<usize> = depends.iter().filter_map(|n| laws.binary_search(n).ok()).collect();
            decls.list(&which, |w, l| w.u32(*l));
            decls.u32(body.len());
            decls.0.extend_from_slice(&sha256(&body));
            bodies.extend(body);
        }
        let mut w = Writer::default();
        w.0.push(u8::from(c.part.is_some()));
        if let Some(part) = &c.part {
            w.bytes(part);
        }
        for names in [&c.taken, &c.constants] {
            w.list(names, |w, n| w.bytes(n.as_bytes()));
        }
        w.list(&needs.into_iter().collect::<Vec<_>>(), |w, (n, h)| {
            w.bytes(n.as_bytes());
            w.0.extend_from_slice(h);
        });
        w.list(&found.into_iter().collect::<Vec<_>>(), |w, (n, place)| {
            w.bytes(n.as_bytes());
            w.bytes(place);
        });
        w.0.push(u8::from(passes_on));
        if passes_on {
            w.0.extend_from_slice(&before?);
        }
        // What is about something in this file is in this file, and so in the text.
        let mut asked = self.asked.remove(&c.file).unwrap_or_default();
        asked.retain(|of, _| !own.contains(of));
        let (answers, sure) = self.answers(&asked, c.file, true);
        if !sure {
            return None;
        }
        sought::write(&asked, &mut w);
        w.0.extend_from_slice(&answers);
        w.list(&laws, |w, n| w.bytes(n.as_bytes()));
        w.0.extend(decls.0);
        let mut out = Writer(MAGIC.to_vec());
        out.0.extend_from_slice(key);
        out.0.extend_from_slice(&sha256(&[&key[..], &w.0].concat()));
        out.bytes(&w.0);
        out.0.extend(bodies);
        Some(out.0)
    }

    /// See [`Units::damaged`].
    pub fn damaged(&self) -> Option<Damaged> {
        self.units.as_ref()?.damaged()
    }

    /// The part of the key of a unit that these checkers decide.
    pub fn unit_key(&self) -> String {
        format!("{} {} {}", String::from_utf8_lossy(MAGIC), vow_kernel::KERNEL_VERSION, self.mode)
    }
}

/// The directory of units in a cache directory.
pub struct Folder {
    dir: PathBuf,
    mine: Key,
}

/// What the code of the user's key is made of: the magic, the key and the checksum of the first part, which has those of all others,
/// and how long the unit is, so that nothing can be put behind them. `None` for what is too short to be a unit.
const SIGNED: usize = 8 + 32 + 32;

fn signed(unit: &[u8]) -> Option<([u8; 8], &[u8])> {
    Some(((unit.len() as u64).to_le_bytes(), unit.get(..SIGNED)?))
}

impl Folder {
    /// An error when there is no directory that only its owner can write to, or no key.
    pub fn open(cache: &Path) -> io::Result<Folder> {
        let (dir, mine) = shelf::open(cache, UNITS)?;
        Ok(Folder { dir, mine })
    }

    fn path(&self, key: &Hash) -> PathBuf {
        self.dir.join(crate::store::hex(key))
    }

    /// The unit under `key` for a file with the number `file`, if there is one that is not damaged.
    pub fn get(&self, key: &Hash, file: u32) -> Option<Unit> {
        let (bytes, used) = self.signed(key)?;
        let unit = Unit::read(bytes, key, file)?;
        used.now();
        Some(unit)
    }

    /// The bytes of a unit with the code of the user's key.
    fn signed(&self, key: &Hash) -> Option<(Vec<u8>, shelf::Used)> {
        let (mut bytes, used) = shelf::read(&self.path(key))?;
        let (unit, code) = bytes.split_last_chunk::<32>()?;
        let (long, start) = signed(unit)?;
        if !self.mine.fits(code, &[&long, start]) {
            return None;
        }
        bytes.truncate(bytes.len() - 32);
        Some((bytes, used))
    }

    /// Removes the unit under `key`.
    pub fn forget(&self, key: &Hash) {
        let _ = std::fs::remove_file(self.path(key));
    }

    /// Keeps what [`CachedEnv::unit`] made. That it cannot be written costs time later and nothing else.
    pub fn put(&self, key: &Hash, unit: &[u8]) -> bool {
        let Some((long, start)) = signed(unit) else { return false };
        shelf::write(&self.dir, &self.path(key), &[unit, &self.mine.code(&[&long, start])].concat()).is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The code is of the first part and the length, and that has the hashes of all behind it.
    #[test]
    fn nothing_is_put_behind_a_unit() {
        let cache = std::env::temp_dir().join(format!("vow-unit-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&cache);
        let folder = Folder::open(&cache).expect("opens");
        let (key, unit) = ([3; 32], [5; SIGNED + 10]);
        assert!(folder.put(&key, &unit) && !folder.put(&[4; 32], &unit[..SIGNED - 1]));
        let read = || folder.signed(&key).map(|(bytes, _)| bytes);
        assert_eq!(read().as_deref(), Some(&unit[..]));
        let file = std::fs::read(folder.path(&key)).expect("the file");
        let (inside, code) = file.split_at(file.len() - 32);
        for other in [[inside, b"x", code].concat(), [inside, code, b"x"].concat(), [&inside[..SIGNED + 9], code].concat(), code.to_vec()] {
            std::fs::write(folder.path(&key), other).expect("write");
            assert_eq!(read(), None);
        }
        std::fs::remove_dir_all(&cache).expect("rm");
    }
}
