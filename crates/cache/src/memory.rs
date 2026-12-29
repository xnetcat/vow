//! Results kept in memory, for a process that checks almost the same text again and again
//! (`vow lsp`). Off unless [`CachedEnv::with_memory`] turns it on.
//!
//! The cache directory holds only declarations that checked, whose dependencies all did. While
//! a program is being written most states of it are not like that, so the memory also holds
//!
//! - **failures**: the diagnostics of a declaration, placed at its current position. They are
//!   reused only while the same laws are declared, because `auto` finds those by name;
//! - **what depends on a failure**. The kernel accepts such a declaration only by checking it,
//!   so its result is given back without registering it, and it is *owed*: before a
//!   declaration that is not in the memory is checked, those it needs are registered by
//!   checking them. A failure is registered by its signature, as after a full check.
//!
//! A name of the second and third kind is *unsure*: it has a revision instead of a semantic
//! hash, and nothing that mentions one is read from or written to the cache directory.
//!
//! A diagnostic can show any name in what a declaration mentions, transitively. The semantic
//! hashes leave out the names of variables, so the keys of the memory have the hash of all that
//! text beside them (its layout does not matter).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_core::builtins::{FLOAT_PUSH, INDEXED, STD_APPEND, STD_PUSH_I64, STD_SHOW_BOOL, STR_CONCAT};
use vow_core::later::brings;
use vow_core::{Decl, Diag, FnDecl, Name, RecDecl, Span, Term};
use vow_kernel::{sha256, Questions};

use crate::{on_stack_for, ser, stack, CachedEnv, Hash, Sem, INLINE_DEPTH};

/// What the kernel adds to a name to look for another one that no declaration mentions: the laws of
/// `auto` (LANGUAGE.md 8.2), which are `f_nonneg`, or `f_g` for `f(g(..))`, `D.ext` and the functions that
/// `$"..{x}.."`, `a == b`, `a[i]` and `for x in a` find by a type (3.7), and `f.says`, the message of the condition `f`. All of them are called laws here.
const BEHIND_A_TYPE: [&str; 6] = [".len_nonneg", ".show", ".says", ".eq", ".at", ".len"];
const EXT: &str = ".ext";
const BY_TYPE: [&str; 5] = [STD_PUSH_I64, STD_APPEND, STD_SHOW_BOOL, FLOAT_PUSH, STR_CONCAT];

/// What `name` is about if it is a law or a function that is found by its name: each of these that is
/// declared.
pub fn about(name: &str) -> impl Iterator<Item = &str> {
    let last = name.rfind('.').map_or(0, |i| i + 1);
    // `vec.ext` is about `vec.Vec`, so it counts as one about itself.
    let itself = name.ends_with(EXT).then_some(name);
    let functions = name[last..].match_indices('_').map(move |(i, _)| &name[..last + i]);
    functions.chain(itself).chain(BEHIND_A_TYPE.iter().filter_map(move |s| name.strip_suffix(s)))
}

/// For each of the names that the law `name` is about, whether the file `of` that name is the law's, `here`: the kernel takes
/// `f_g` for a law about `f` from there, and which of the names it was found by is not known. `D.ext` and `m.ext` are about the type of
/// the equation that their declaration states; `None` if it does not state one.
pub(crate) fn beside<'a>(
    name: &str,
    here: u32,
    decl: impl FnOnce() -> Option<&'a Decl>,
    of: impl Fn(&str) -> Option<u32>,
) -> Option<Vec<u8>> {
    let near = |n: &str| u8::from(of(n) == Some(here));
    if !name.ends_with(EXT) {
        return Some(about(name).map(near).collect());
    }
    let mut says = match decl()? {
        Decl::Fn(f) => &f.ret,
        Decl::Axiom(a) => &a.ty,
        _ => return None,
    };
    while let Term::Pi { cod, .. } = &**says {
        says = cod;
    }
    let Term::Eq { ty, .. } = &**says else { return None };
    let mut head = ty;
    while let Term::App { fun, .. } = &**head {
        head = fun;
    }
    let Term::Global { name, .. } = &**head else { return None };
    Some(vec![near(name)])
}

/// The results of earlier checks, shared by every [`CachedEnv`] they are given to.
#[derive(Clone)]
pub struct Memory(Rc<RefCell<Store>>);

struct Store {
    kept: HashMap<Hash, Kept>,
    /// The size of `kept`, about, and the most it may be.
    bytes: usize,
    limit: usize,
    /// Counts the uses, to find what was not used for long.
    clock: u64,
}

struct Kept {
    outcome: Outcome,
    size: usize,
    used: u64,
}

#[derive(Clone)]
enum Outcome {
    /// It checked: its elaborated form, the globals that its elaboration added, which
    /// must still have the revisions that `added` is the hash of, with the answers to what it asked, and its semantic hash,
    /// unless something it depends on failed.
    Checked { elab: Rc<[u8]>, names: Rc<[Name]>, asked: Rc<Questions>, added: Hash, sem: Option<Hash> },
    /// It failed: the diagnostics relative to its position, the laws there were, and the names
    /// that the kernel registered by their signatures: of a group, those whose signature is right.
    Failed { diags: Rc<[Diag]>, laws: Hash, registered: Rc<[Name]> },
}

impl Memory {
    /// A memory that holds about `limit` bytes at most: when it is full, the half that was not
    /// used for the longest time goes.
    pub fn new(limit: usize) -> Memory {
        Memory(Rc::new(RefCell::new(Store { kept: HashMap::new(), bytes: 0, limit, clock: 0 })))
    }

    /// About how many bytes it holds.
    pub fn size(&self) -> usize {
        self.0.borrow().bytes
    }

    fn get(&self, key: &Hash) -> Option<Outcome> {
        let mut store = self.0.borrow_mut();
        store.clock += 1;
        let now = store.clock;
        let kept = store.kept.get_mut(key)?;
        kept.used = now;
        Some(kept.outcome.clone())
    }

    fn put(&self, key: Hash, outcome: Outcome) {
        let mut store = self.0.borrow_mut();
        store.clock += 1;
        let size = 200
            + match &outcome {
                Outcome::Checked { elab, names, asked, .. } => {
                    elab.len() + 40 * names.len() + asked.values().map(|a| 100 + 50 * a.names.len()).sum::<usize>()
                }
                Outcome::Failed { diags, .. } => {
                    diags.iter().map(|d| 100 + d.message.len() + d.notes.iter().map(|n| 24 + n.len()).sum::<usize>()).sum()
                }
            };
        let used = store.clock;
        if let Some(old) = store.kept.insert(key, Kept { outcome, size, used }) {
            store.bytes -= old.size;
        }
        store.bytes += size;
        if store.bytes > store.limit {
            let mut uses: Vec<u64> = store.kept.values().map(|k| k.used).collect();
            uses.sort_unstable();
            let middle = uses[uses.len() / 2];
            store.kept.retain(|_, k| k.used >= middle);
            store.bytes = store.kept.values().map(|k| k.size).sum();
        }
    }
}

/// The part of a [`CachedEnv`] that goes with a memory.
#[derive(Clone)]
pub(crate) struct Recall {
    memory: Memory,
    /// The revisions of the names that are unsure.
    unsure: HashMap<Name, Hash>,
    /// The declarations that the environment does not have yet, in order, and which one a
    /// name belongs to.
    owed: Vec<Option<Rc<Decl>>>,
    owed_names: HashMap<Name, usize>,
    /// The hash of the text of each declaration and of all that it mentions, by name.
    texts: HashMap<Name, Hash>,
    /// The file of each declaration, by name.
    files: HashMap<Name, u32>,
    /// The declarations that `auto` can find by their name: the file and the text of each, and what `beside` says.
    laws: Vec<(Name, u32, Hash, Option<Vec<u8>>)>,
}

impl Recall {
    /// The file of the declaration that has `name`.
    pub(crate) fn file(&self, name: &str) -> Option<u32> {
        self.files.get(name).copied()
    }
}

/// Appends `h` and what it belongs to.
fn entry(out: &mut Vec<u8>, name: &str, h: &Hash) {
    out.extend_from_slice(&(name.len() as u64).to_le_bytes());
    out.extend_from_slice(name.as_bytes());
    out.extend_from_slice(h);
}

/// `d` as the kernel has it after its body failed to check: a `fn` or `proc` whose body is a
/// hole, which the kernel registers by its signature too, or a group of such. Others are
/// registered by checking them again.
fn signature(d: &Decl) -> Decl {
    let short = |f: &FnDecl| FnDecl { body: Rc::new(Term::Hole { span: Span::NONE }), ..f.clone() };
    match d {
        Decl::Fn(f) => Decl::Fn(short(f)),
        Decl::Rec(r) => Decl::Rec(RecDecl { first: short(&r.first), rest: r.rest.iter().map(short).collect(), span: r.span }),
        _ => d.clone(),
    }
}

/// The hash of `d` as written but for its layout, and that of its layout: the positions relative
/// to its start.
pub(crate) fn text_hash(d: &Decl) -> (Hash, Hash) {
    let (text, layout) = on_stack_for(d, || ser::encode_apart(d));
    (sha256(&text), sha256(&layout))
}

/// `note` with every byte range `START..END` in it changed by `f`; `None` when `f` refuses one.
/// Only notes of the ownership checker (`E25xx`) have such ranges.
fn map_ranges(note: &str, f: &dyn Fn(u32, u32) -> Option<(u32, u32)>) -> Option<String> {
    let b = note.as_bytes();
    let digits = |from: usize| (from..b.len()).take_while(|&i| b[i].is_ascii_digit()).count();
    let mut out = String::new();
    let mut i = 0;
    while i < b.len() {
        let part_of_word = i > 0 && (b[i - 1].is_ascii_alphanumeric() || matches!(b[i - 1], b'_' | b'.'));
        let n = if part_of_word { 0 } else { digits(i) };
        if n > 0 && b[i + n..].starts_with(b"..") {
            let m = digits(i + n + 2);
            if let (Ok(start), Ok(end)) = (note[i..i + n].parse(), note[i + n + 2..i + n + 2 + m].parse()) {
                let (start, end) = f(start, end)?;
                out.push_str(&format!("{start}..{end}"));
                i += n + 2 + m;
                continue;
            }
        }
        let len = note[i..].chars().next().map_or(1, char::len_utf8);
        out.push_str(&note[i..i + len]);
        i += len;
    }
    Some(out)
}

/// `ds` with positions relative to `base`, the span of the declaration they are about. `None`
/// when one points somewhere else.
fn detach(ds: &[Diag], base: Span) -> Option<Rc<[Diag]>> {
    let relative =
        |start: u32, end: u32| (base.start <= start && start <= end && end <= base.end).then(|| (start - base.start, end - base.start));
    let one = |d: &Diag| {
        let to = |s: Span| match s {
            Span::NONE => Some(s),
            s if s.file == base.file => relative(s.start, s.end).map(|(start, end)| Span { file: 0, start, end }),
            _ => None,
        };
        let ranges = d.code.starts_with("E25");
        let notes = d.notes.iter().map(|n| if ranges { map_ranges(n, &relative) } else { Some(n.clone()) });
        Diag { notes: notes.collect::<Option<_>>()?, ..d.clone() }.moved(to)
    };
    ds.iter().map(one).collect()
}

/// The opposite of [`detach`].
fn attach(ds: &[Diag], base: Span) -> Vec<Diag> {
    let place = |start: u32, end: u32| Some((base.start + start, base.start + end));
    let to = |s: Span| match s {
        Span::NONE => Some(s),
        s => place(s.start, s.end).map(|(start, end)| Span { file: base.file, start, end }),
    };
    let one = |d: &Diag| {
        let ranges = d.code.starts_with("E25");
        let notes = d.notes.iter().map(|n| if ranges { map_ranges(n, &place).unwrap_or_default() } else { n.clone() });
        Diag { notes: notes.collect(), ..d.clone() }.moved(to)
    };
    ds.iter().filter_map(one).collect()
}

impl CachedEnv {
    /// Uses and fills `memory`. For an environment that has nothing yet.
    pub fn with_memory(mut self, memory: &Memory) -> CachedEnv {
        self.recall = Some(Recall {
            memory: memory.clone(),
            unsure: HashMap::new(),
            owed: Vec::new(),
            owed_names: HashMap::new(),
            texts: HashMap::new(),
            files: HashMap::new(),
            laws: Vec::new(),
        });
        self
    }

    /// A copy that goes on from the same state, which costs its tables, not the terms in them.
    /// `None` when the second checker cannot be copied.
    pub fn copy(&self) -> Option<CachedEnv> {
        let second = match &self.second {
            Some(s) => Some(s.copy()?),
            None => None,
        };
        Some(CachedEnv {
            env: self.env.clone(),
            cache: self.cache.clone(),
            second,
            mode: self.mode.clone(),
            unverified: self.unverified.clone(),
            rechecked: self.rechecked,
            sem: self.sem.clone(),
            spans: self.spans.clone(),
            reused: self.reused,
            stored: self.stored,
            checked: self.checked,
            recall: self.recall.clone(),
            write: self.write,
            frees: self.frees.clone(),
            units: self.units.clone(),
            here: self.here.clone(),
            last: self.last.clone(),
            asked: self.asked.clone(),
            ahead: None,
            accepted: self.accepted,
        })
    }

    /// Whether results are written to the cache directory. They are by default. A text that
    /// nobody saved is not worth a file.
    pub fn write_results(&mut self, yes: bool) {
        self.write = yes;
    }

    /// The revision of `name` for the keys of the memory, and whether that is its semantic
    /// hash. A name that nothing declares has one too.
    pub(crate) fn revision(&mut self, name: &str) -> (Hash, bool) {
        if let Some(h) = self.recall.as_ref().and_then(|r| r.unsure.get(name)) {
            return (*h, false);
        }
        match self.dep_hash(name) {
            Some(h) => (h, true),
            None => ([0; 32], false),
        }
    }

    /// The hash of the revisions of `names`, and whether all are sure.
    fn revisions(&mut self, names: &[Name]) -> (Hash, bool) {
        let mut sure = true;
        let mut b = Vec::new();
        for n in names {
            let (h, s) = self.revision(n);
            sure &= s;
            entry(&mut b, n, &h);
        }
        (sha256(&b), sure)
    }

    /// The hash of the revisions of `names`, which the elaboration of `decl` added, of where they are, and of the answers to `asked`.
    fn added(&mut self, names: &[Name], asked: &Questions, decl: &Decl) -> Option<Hash> {
        let mut b = self.revisions(names).0.to_vec();
        b.extend(self.answers(asked, decl.span().file, false).0);
        for n in names {
            b.extend(self.law_place(n, decl.span().file)?);
        }
        Some(sha256(&b))
    }

    /// Checks `decl`, or takes its result from the memory.
    pub(crate) fn check_remembered(&mut self, decl: &Decl) -> Result<Decl, Vec<Diag>> {
        let mut names = ser::deps(decl);
        names.extend(self.unnamed_deps(decl));
        names.sort();
        names.dedup();
        let (deps, _) = self.revisions(&names);
        let (own, layout) = text_hash(decl);
        let text = self.whole_text(&own, &names);
        let mut b = Vec::new();
        entry(&mut b, &self.mode, &text);
        b.extend_from_slice(&layout);
        b.extend_from_slice(&deps);
        let key = sha256(&b);
        let Some(memory) = self.recall.as_ref().map(|r| r.memory.clone()) else { return self.check_or_load(decl) };

        match memory.get(&key) {
            Some(Outcome::Checked { elab, names: added_names, asked, added, sem }) => {
                if self.added(&added_names, &asked, decl) == Some(added) {
                    if let Some(elab) = self.take_over(decl, &elab, sem) {
                        self.know(decl, text, if sem.is_some() { None } else { Some((decl.clone(), key)) });
                        self.last = (*asked).clone();
                        self.accepts(1, self.second.is_some());
                        return Ok(elab);
                    }
                }
            }
            Some(Outcome::Failed { diags, laws, registered }) if self.laws(decl) == Some(laws) => {
                self.fail(decl, text, &registered, true);
                return Err(attach(&diags, decl.span()));
            }
            _ => {}
        }

        self.settle(decl, &names);
        let result = self.check_or_load(decl);
        // Else a failure would be remembered when such a name is there again.
        let unknown = || self.last.values().flat_map(|a| &a.names).find(|n| about(n).next().is_none());
        debug_assert!(unknown().is_none(), "the kernel looks for `{:?}` by its name, and `about` does not say so", unknown());
        match &result {
            Ok(elab) => {
                let sure = self.sem.contains_key(&**decl.name());
                let mut added_names = ser::deps(elab);
                added_names.retain(|n| names.binary_search(n).is_err());
                let sem = if sure { self.dep_hash(decl.name()) } else { None };
                let asked = Rc::new(self.last.clone());
                let added = self.added(&added_names, &asked, decl);
                let anchor = |s: Span| self.anchor(s);
                let bytes = on_stack_for(elab, || ser::encode_decl(elab, Some(&anchor)));
                if let Some(added) = added {
                    memory.put(key, Outcome::Checked { elab: bytes.into(), names: added_names.into(), asked, added, sem });
                }
                if !sure {
                    self.unsure(decl, key);
                }
                self.know(decl, text, None);
            }
            Err(ds) => {
                // Something the kernel accepted and the second checker did not is there.
                let registered: Rc<[Name]> = decl.names().filter(|n| self.env.global_type(n).is_some()).cloned().collect();
                if !decl.names().any(|n| self.env.is_checked(n)) {
                    if let (Some(diags), Some(laws)) = (detach(ds, decl.span()), self.laws(decl)) {
                        memory.put(key, Outcome::Failed { diags, laws, registered: registered.clone() });
                    }
                }
                self.fail(decl, text, &registered, false);
            }
        }
        result
    }

    /// Makes the environment have everything that checking `decl` needs, as far as the program
    /// declares it. (Without a memory it always does.)
    pub fn settle_for(&mut self, decl: &Decl) {
        let mut names = ser::deps(decl);
        names.extend(self.unnamed_deps(decl));
        self.settle(decl, &names);
    }

    /// Registers what is owed and `decl`, which mentions `names`, needs: these, what they
    /// mention, and the laws.
    fn settle(&mut self, decl: &Decl, names: &[Name]) {
        let Some(recall) = &self.recall else { return };
        if recall.owed_names.is_empty() {
            return;
        }
        let mut needed: HashSet<usize> = HashSet::new();
        let laws = recall.laws.iter().map(|(n, ..)| n);
        let mut todo: Vec<Name> = names.iter().chain(laws).filter(|n| decl.names().all(|own| own != *n)).cloned().collect();
        while let Some(n) = todo.pop() {
            let Some(&i) = recall.owed_names.get(&n) else { continue };
            if needed.insert(i) {
                todo.extend(recall.owed[i].iter().flat_map(|d| ser::deps(d)));
            }
        }
        let mut order: Vec<usize> = needed.into_iter().collect();
        order.sort_unstable();
        for i in order {
            let Some(d) = self.recall.as_mut().and_then(|r| r.owed[i].take()) else { continue };
            if let Some(r) = &mut self.recall {
                for n in brings(&d) {
                    r.owed_names.remove(&n);
                }
            }
            if let Ok(elab) = self.env.check_decl(&d) {
                if self.second.is_some() {
                    self.mark_unverified(&elab);
                }
            }
        }
    }

    /// The hash of a text with the hash `own` that mentions `names`, and of theirs.
    fn whole_text(&self, own: &Hash, names: &[Name]) -> Hash {
        let mut b = own.to_vec();
        for n in names {
            entry(&mut b, n, self.recall.as_ref().and_then(|r| r.texts.get(n)).unwrap_or(&[0; 32]));
        }
        sha256(&b)
    }

    /// The hash of the laws that `auto` finds when it checks `decl`: which are in its file matters, and which in the files of what they
    /// are about. `None` if that is not known of one.
    fn laws(&self, decl: &Decl) -> Option<Hash> {
        let mut b = Vec::new();
        for (name, file, h, beside) in self.recall.iter().flat_map(|r| &r.laws) {
            b.push(u8::from(*file == decl.span().file));
            b.extend(beside.as_ref()?);
            entry(&mut b, name, h);
        }
        Some(sha256(&b))
    }

    /// The elaborated declaration `bytes` at the position of `decl`, registered when it has the
    /// semantic hash `sem`. `None` when that is refused, which only a collision could cause.
    fn take_over(&mut self, decl: &Decl, bytes: &[u8], sem: Option<Hash>) -> Option<Decl> {
        let env = &self.env;
        let resolve = |name: &str| env.decl(name).map(|d| d.span());
        let (base, resolve) = (decl.span(), Some(&resolve as ser::Resolver));
        let elab = match ser::decode_decl(bytes, base, resolve, INLINE_DEPTH) {
            Err(ser::Bad::TooDeep) => stack::on_big_stack(|| ser::decode_decl(bytes, base, resolve, ser::MAX_DEPTH)).ok()?,
            r => r.ok()?,
        };
        if !elab.names().eq(decl.names()) {
            return None;
        }
        if let Some(h) = sem {
            self.env.assume_decl(&elab).ok()?;
            if let Some(second) = self.second.as_mut() {
                second.assume(&elab).ok()?;
            }
            self.record(&elab);
            self.sem.insert(elab.name().clone(), Sem::Done(h));
        }
        Some(elab)
    }

    /// Remembers the text of `decl`. With `owed` the environment does not have it.
    fn know(&mut self, decl: &Decl, text: Hash, owed: Option<(Decl, Hash)>) {
        if let Some((d, key)) = owed {
            self.unsure(decl, key);
            self.owe(d);
        }
        let Some(r) = &mut self.recall else { return };
        let declared_there = |n: &str| decl.names().any(|own| &**own == n) || r.texts.contains_key(n) || self.env.global_type(n).is_some();
        let is_law = |n: &str| about(n).any(declared_there) || BY_TYPE.contains(&n) || INDEXED.iter().any(|(_, f)| *f == n);
        // A member of an instance is found by the type, too.
        let of_instance = |n: &str| decl.fns().any(|f| *f.name == *n && f.member.as_ref().is_some_and(|m| m.of.is_some()));
        let laws: Vec<Name> = decl.names().filter(|n| is_law(n) || of_instance(n)).cloned().collect();
        let file = decl.span().file;
        for n in brings(decl) {
            r.files.insert(n, file);
        }
        r.laws.extend(laws.into_iter().map(|n| {
            let beside = beside(&n, file, || Some(decl), |of| r.files.get(of).copied());
            (n, file, text, beside)
        }));
        for n in brings(decl) {
            r.texts.insert(n, text);
        }
    }

    fn owe(&mut self, d: Decl) {
        if let Some(r) = &mut self.recall {
            for n in brings(&d) {
                r.owed_names.insert(n, r.owed.len());
            }
            r.owed.push(Some(Rc::new(d)));
        }
    }

    fn unsure(&mut self, decl: &Decl, revision: Hash) {
        if let Some(r) = &mut self.recall {
            // A second declaration of a name does not replace the first.
            for n in brings(decl).into_iter().filter(|n| !self.sem.contains_key(n)) {
                r.unsure.entry(n).or_insert(revision);
            }
        }
    }

    /// `decl` failed: what mentions it depends on its signature. With `owed` the environment does
    /// not have the names that are `registered` yet.
    fn fail(&mut self, decl: &Decl, text: Hash, registered: &[Name], owed: bool) {
        let twice = self.recall.as_ref().is_some_and(|r| decl.names().any(|n| r.texts.contains_key(n)));
        if twice {
            // The first declaration counts.
            return;
        }
        let short = signature(decl);
        let (own, _) = text_hash(&short);
        let mut names = ser::deps(&short);
        names.extend(ser::implicit_deps(&short));
        let mut b = self.whole_text(&own, &names).to_vec();
        for n in registered {
            entry(&mut b, n, &[1; 32]);
        }
        self.unsure(decl, sha256(&b));
        if owed && !registered.is_empty() {
            self.owe(short);
        }
        self.know(decl, text, None);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagnostics_move_with_their_declaration() {
        let at = |start, end| Span { file: 3, start, end };
        let d = Diag::new("E2502", at(110, 112), "m").note("first consumed here: 105..106").note("in arm `x1..2`");
        let kept = detach(std::slice::from_ref(&d), at(100, 200)).unwrap();
        assert_eq!(kept[0].notes[0], "first consumed here: 5..6");
        assert_eq!(attach(&kept, at(100, 200)), vec![d.clone()]);
        let moved = attach(&kept, Span { file: 7, start: 40, end: 140 });
        assert_eq!(moved[0].span, Span { file: 7, start: 50, end: 52 });
        assert_eq!(moved[0].notes, vec!["first consumed here: 45..46".to_string(), "in arm `x1..2`".into()]);
        // Other diagnostics can have such text in a goal or a string.
        let k = Diag::new("E2002", at(110, 112), "m").note("expected: 0..255");
        assert_eq!(detach(std::slice::from_ref(&k), at(100, 200)).unwrap()[0].notes, k.notes);
        // What points outside of the declaration cannot be placed again.
        assert!(detach(&[Diag::new("E2502", at(110, 112), "m").note("here: 5..6")], at(100, 200)).is_none());
        assert!(detach(&[Diag::new("E2002", at(90, 95), "m")], at(100, 200)).is_none());
        // The argument that a message is about moves, too.
        let about = |argument| {
            let inside = vow_core::Inside { text: b"ab".to_vec(), from: 0, to: 1, argument: Some(argument) };
            Diag { inside: Some(Box::new(inside)), ..Diag::new("E2035", at(110, 112), "m") }
        };
        let kept = detach(&[about(at(104, 108))], at(100, 200)).unwrap();
        let place = |d: &Diag| d.inside.as_ref().and_then(|i| i.argument);
        assert_eq!(place(&attach(&kept, Span { file: 7, start: 40, end: 140 })[0]), Some(Span { file: 7, start: 44, end: 48 }));
        assert!(detach(&[about(at(90, 95))], at(100, 200)).is_none());
        let none = Diag::new("E2002", Span::NONE, "m");
        assert_eq!(attach(&detach(std::slice::from_ref(&none), at(100, 200)).unwrap(), at(5, 9)), vec![none]);
    }
}
