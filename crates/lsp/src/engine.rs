//! Checking what an editor has open, again and again, as fast as the changes allow.
//!
//! Every open file is a *root*: its diagnostics are those of `vow check FILE`, computed from the
//! open texts. A root is checked in a *pass*, one declaration at a time ([`Engine::step`]), so
//! that the caller can look for messages in between; when a text changes, the pass starts over.
//!
//! Three things make a pass short:
//! - After each file there is a [`Stage`]: what the front end and both checkers know then. Its
//!   key covers the texts of all files so far, so a pass starts after the last file that nothing
//!   changed before, in most cases with the root itself. Roots share their stages.
//! - The results of single declarations stay in memory (`vow_cache::Memory`). A declaration
//!   that was moved, or whose neighbours changed, is taken over.
//! - The driver loads a program again only when an import changed or a file on disk.
//!
//! **With front-end errors** `vow check` does not run the checkers. Here they run on the
//! declarations that do not depend on a broken one, so the errors in the rest of the file do
//! not vanish while one declaration is being written. Those are the only diagnostics that
//! `vow check` would not give at that moment.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::rc::{Rc, Weak};
use std::time::SystemTime;

use vow_cache::{Cache, CachedEnv, Memory};
use vow_core::builtins::UNFOLD_SUFFIX;
use vow_core::rewrite::Found;
use vow_core::{Decl, Diag, Name, Overflow, Span};
use vow_kernel::{sha256, Look, Proofs};
use vow_syntax::{
    import_section, names_operators, parse_file_partly, Budget, DeriveFile, Derived, Derives, Globals, ParseOptions, DERIVE_MODULE,
};

use crate::disk;
use crate::host::{Host, Program, Rules};
use crate::{outline, said};

/// How many declarations [`Engine::found`] keeps its answers for.
const MAX_FOUND: usize = 2000;

/// The bytes of results that stay in memory.
const MEMORY: usize = 128 << 20;

type Hash = [u8; 32];

/// The files of the session: a number for each canonical path, for good, so that roots can share
/// what is known about a file.
#[derive(Default)]
struct Files {
    paths: Vec<PathBuf>,
    numbers: HashMap<PathBuf, u32>,
}

impl Files {
    fn number(&mut self, path: &Path) -> u32 {
        if let Some(n) = self.numbers.get(path) {
            return *n;
        }
        let n = self.paths.len() as u32;
        self.paths.push(path.to_path_buf());
        self.numbers.insert(path.to_path_buf(), n);
        n
    }
}

/// A file that the editor has open.
struct Document {
    /// As diagnostics name it.
    shown: String,
    text: Rc<str>,
    /// Whether this is what the disk has.
    saved: bool,
    root: Root,
}

#[derive(Default)]
struct Root {
    loaded: Option<Rc<Loaded>>,
    /// The last pass that was finished.
    analysis: Option<Rc<Analysis>>,
    pass: Option<Pass>,
    /// Whether something changed since the last pass began.
    stale: bool,
    /// Whether [`Engine::compare`] has looked at the analysis.
    compared: bool,
}

/// A file of a loaded program, with the session's number.
#[derive(Clone)]
pub struct LoadedFile {
    pub file: u32,
    pub path: String,
    pub text: Rc<str>,
    pub library: bool,
    hash: Hash,
    overflow: Overflow,
    package: String,
    /// The files whose names it can use, besides its own.
    pub visible: Vec<u32>,
    /// Its age and size, when the text comes from the disk.
    stamp: Option<(SystemTime, u64)>,
    /// Whether nobody edits it, see [`crate::host::ProgramFile`].
    pub fixed: bool,
    /// Whether it is a text that somebody thinks of, and that neither the disk nor an editor has.
    supposed: bool,
}

/// A program with the session's file numbers.
pub struct Loaded {
    program: Program,
    /// By the driver's number, from `program.first`.
    pub files: Vec<LoadedFile>,
}

impl Loaded {
    /// The file that was loaded, the first one.
    pub fn root(&self) -> Option<&LoadedFile> {
        self.files.first()
    }

    /// What runs the `derive`s that `file` can use. `None` when it can use none.
    fn derives(&self, file: &LoadedFile, host: &dyn Host, cache: Option<Cache>, budget: &Rc<Budget>) -> Option<Rc<dyn Derives>> {
        self.can_derive(file).then(|| {
            let of = |f: &LoadedFile| DeriveFile {
                number: f.file,
                path: f.path.clone(),
                text: f.text.clone(),
                library: f.library,
                overflow: f.overflow,
                sees: f.visible.clone(),
            };
            host.derives(self.order().map(of).collect(), cache, budget.clone())
        })
    }

    /// Whether `file` can use a `derive` of the program.
    fn can_derive(&self, file: &LoadedFile) -> bool {
        let module = self.files.iter().find(|f| f.library && f.path == DERIVE_MODULE);
        module.is_some_and(|m| file.visible.contains(&m.file))
    }

    fn index(&self, number: u32) -> usize {
        (number - self.program.first) as usize
    }

    /// The files in the order in which they are checked.
    fn order(&self) -> impl Iterator<Item = &LoadedFile> {
        self.program.order.iter().map(|n| &self.files[self.index(*n)])
    }

    /// Why the program is not whole: the first thing that went wrong while loading it, and where.
    pub fn trouble(&self) -> Option<String> {
        let d = self.program.diags.first()?;
        let file = d.span.file.checked_sub(self.program.first).and_then(|i| self.files.get(i as usize));
        Some(match file {
            Some(f) => format!("{}:{}: {}", f.path, crate::text::line_and_column(&f.text, d.span.start as usize).0, d.message),
            None => d.message.clone(),
        })
    }

    /// The name of the package of `file`, if it is in one.
    pub fn package(&self, file: u32) -> Option<String> {
        self.program.rules.package(self.number(file)?)
    }

    /// The driver's number of the session's `file`.
    fn number(&self, file: u32) -> Option<u32> {
        self.files.iter().position(|f| f.file == file).map(|i| self.program.first + i as u32)
    }

    /// `d` of the driver, with the session's number.
    fn ours(&self, d: &Diag) -> Diag {
        let own = |s: Span| {
            let file = s.file.checked_sub(self.program.first).and_then(|i| self.files.get(i as usize));
            Some(file.map_or(s, |f| Span { file: f.file, ..s }))
        };
        d.clone().moved(own).unwrap_or_else(|| d.clone())
    }
}

/// What a byte of a declaration counts for beside the steps of the kernel: it is read, checked twice and kept.
const STEPS_OF_A_BYTE: u64 = 20;

/// What is known after some files.
struct State {
    globals: Globals,
    checker: CachedEnv,
    /// The names that were given to the checkers. Another name of a declaration belongs to a
    /// broken one, or to one that depends on such.
    given: HashSet<Name>,
    /// Whether there was an error of the front end so far.
    broken: bool,
    /// Whether a law may be missing because its declaration is broken: `auto` finds laws by name. So
    /// does a `?` the functions that free something.
    broken_law: bool,
    broken_free: bool,
}

impl State {
    fn copy(&self) -> State {
        State {
            globals: self.globals.clone(),
            checker: copy(&self.checker),
            given: self.given.clone(),
            broken: self.broken,
            broken_law: self.broken_law,
            broken_free: self.broken_free,
        }
    }
}

/// A declaration with its result.
#[derive(Debug)]
pub struct Checked {
    pub decl: Rc<Decl>,
    /// Its elaborated form, when it checked.
    pub elab: Option<Rc<Decl>>,
    pub diags: Vec<Diag>,
    /// Whether it was not given to the checkers, because it depends on a broken declaration.
    pub skipped: bool,
}

/// What a file has.
pub struct Report {
    pub file: u32,
    pub text: Rc<str>,
    /// The declarations that the front end accepts.
    pub decls: Vec<Checked>,
    /// What each `derive` stands for. Its declarations are among `decls`, right behind the type, and
    /// their places are that of the word.
    pub derived: Rc<[Derived]>,
    /// The front end's diagnostics.
    front: Vec<Diag>,
    /// The files that declare the names in question in `front`.
    declared_in: Vec<(String, u32)>,
}

/// A file that was checked, after all those before it.
pub struct Stage {
    key: Hash,
    pub report: Report,
    /// Only where a pass may start: it is not small.
    state: RefCell<Option<State>>,
}

/// A finished pass.
pub struct Analysis {
    pub loaded: Rc<Loaded>,
    /// One for each file, in order; the root is the last.
    pub stages: Vec<Rc<Stage>>,
    /// Everything there is to report, with the session's file numbers. The root's own number
    /// stands for a diagnostic without a place.
    pub diags: Vec<Diag>,
    /// How many of `diags`, from the first one on, `vow check` gives, too.
    pub as_check: usize,
    /// Whether every file could be read and the front end has nothing against any of them: what
    /// is reported is about declarations. Otherwise `vow check` checks nothing.
    pub accepted: bool,
}

/// What the front end makes of a file.
pub struct Front {
    pub file: u32,
    /// The declarations that it accepts.
    pub decls: Vec<Decl>,
    pub derived: Vec<Derived>,
    pub diags: Vec<Diag>,
}

struct Pass {
    loaded: Rc<Loaded>,
    keys: Vec<Hash>,
    stages: Vec<Rc<Stage>>,
    current: Option<Current>,
}

/// A file that is being checked.
struct Current {
    state: State,
    todo: std::vec::IntoIter<Decl>,
    /// The types that did not check. What is derived for one of these would only repeat its error.
    refused: HashSet<Name>,
    report: Report,
}

/// What a step did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// There is nothing to do.
    Idle,
    Worked,
}

pub struct Engine {
    host: Box<dyn Host>,
    files: Files,
    open: HashMap<PathBuf, Document>,
    /// The open files in the order in which they are checked: what changed last comes first.
    order: Vec<PathBuf>,
    memory: Memory,
    cache: Option<Cache>,
    recheck: bool,
    /// What every program starts with, and how many declarations that is.
    prelude: Option<Rc<State>>,
    prelude_size: usize,
    stages: HashMap<Hash, Weak<Stage>>,
    /// Those whose declarations say what their file says.
    agreed: HashSet<Hash>,
    /// See [`Engine::compared`].
    compared: usize,
    /// The texts of declarations that cannot be checked, because that panicked or for a reason
    /// that [`Engine::refuse`] was given: the code and the message of the diagnostic.
    refused: HashMap<String, (&'static str, String)>,
    /// The state before a declaration that was looked at: the next look is often at the same.
    looked: Option<Looked>,
    /// What [`Engine::proofs`] found the last time, by what it depends on, and where the declaration started then.
    proofs: HashMap<Hash, (u32, Rc<Proofs>)>,
    /// The same for [`Engine::found`].
    found: HashMap<Hash, (u32, Rc<[Found]>)>,
    /// The open files with a new analysis that nobody took yet.
    finished: Vec<PathBuf>,
    /// The texts of library modules, by file: all programs share them.
    modules: HashMap<u32, (Rc<str>, Hash)>,
    /// The texts of other files that some program has, by their hashes.
    texts: HashMap<Hash, Weak<str>>,
    /// The names that are known after the library modules of the last programs that
    /// [`Engine::front`] looked at.
    module_names: Vec<(Vec<u32>, Globals)>,
    /// The library modules that [`Engine::root_stage`] needed so far, each after what it
    /// imports, and what is known of them.
    library: (Vec<LoadedFile>, Vec<Rc<Stage>>),
    /// The check of a declaration with this name panics, or with `text WORD` the front end at a
    /// file with that word. For tests.
    pub panic_on: Option<String>,
    /// What the `derive`s of a program may do in one pass or for one answer.
    budget: Rc<Budget>,
    /// Asked while one of them runs.
    give_up_when: Option<vow_syntax::Stop>,
    /// Whether that ended something since [`Engine::take_given_up`].
    given_up: bool,
    /// See [`Engine::effort`].
    effort: Rc<Cell<u64>>,
}

/// The declarations of a text, what was derived in it, and what is wrong.
type Parsed = (Vec<Rc<Decl>>, Rc<[Derived]>, Vec<Diag>);

struct Looked {
    base: Hash,
    text: Rc<str>,
    /// `text`, or that with holes for unknown names, with the errors of the front end in it.
    used: Rc<str>,
    front: Vec<Diag>,
    decls: Vec<Rc<Decl>>,
    /// Behind these words stands text that is not in the file.
    derived: Rc<[Derived]>,
    /// What is known before the first of `decls`, and after the first `done` of them.
    start: CachedEnv,
    checker: CachedEnv,
    done: usize,
}

impl Looked {
    /// The declaration around `at`.
    fn index(&self, at: Span) -> Option<usize> {
        let written = |s: Span| self.derived.iter().all(|d| d.span != s);
        self.decls.iter().map(|d| d.span()).position(|s| s.start <= at.start && at.end <= s.end && written(s))
    }

    /// The declaration around `at` is not there, because of errors in it. The text with a hole for
    /// every name in it that is unknown, each as long as the name, if there are such.
    fn with_holes(&self, at: Span) -> Option<Rc<str>> {
        let tokens = vow_syntax::tokens(&self.used);
        let around = |s: &Range<usize>| s.start <= at.start as usize && at.end as usize <= s.end;
        // One wrong name in a group is in the way of all its procs.
        let item = outline::items(&tokens).into_iter().map(|i| i.group.unwrap_or(i.span)).find(around)?;
        let mut text = self.used.to_string();
        for d in &self.front {
            let name = d.span.start as usize..d.span.end as usize;
            let unknown = d.code == vow_syntax::codes::UNKNOWN_NAME || d.code == vow_syntax::codes::NOT_VISIBLE;
            if unknown && !name.is_empty() && item.start <= name.start && name.end <= item.end && text.get(name.clone()).is_some() {
                text.replace_range(name.clone(), &format!("{:1$}", "?", name.len()));
            }
        }
        (text != *self.used).then(|| text.into())
    }
}

/// A copy of `checker`. Both checkers can be copied.
fn copy(checker: &CachedEnv) -> CachedEnv {
    checker.copy().expect("vow-recheck can be copied")
}

/// The identity of a file: its canonical path, or that of its directory and its name when there
/// is no such file, or its absolute path when there is no such directory either.
pub fn identity(path: &Path) -> PathBuf {
    if let Ok(p) = disk::canonicalize(path) {
        return p;
    }
    let dir = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
    match (disk::canonicalize(dir), path.file_name()) {
        (Ok(d), Some(name)) => d.join(name),
        _ => std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf()),
    }
}

fn stamp(path: &Path) -> Option<(SystemTime, u64)> {
    let m = std::fs::metadata(path).ok()?;
    Some((m.modified().ok()?, m.len()))
}

/// The first name between backquotes in `message`.
fn quoted(message: &str) -> Option<&str> {
    message.split('`').nth(1)
}

/// The names that `d` declares.
pub fn declared(d: &Decl) -> Vec<Name> {
    let mut out: Vec<Name> = d.names().cloned().collect();
    if let Decl::Data(d) = d {
        out.extend(d.ctors.iter().map(|c| Name::from(format!("{}.{}", d.name, c.name))));
    }
    out.extend(d.fns().filter(|f| f.has_unfold()).map(|f| Name::from(format!("{}{UNFOLD_SUFFIX}", f.name))));
    out
}

/// What identifies `decl`, of the file of `report`, however the file around it changes: its text.
fn key(decl: &Decl, report: &Report) -> String {
    let span = decl.span();
    match report.derived.iter().find(|d| d.span == span) {
        Some(d) => format!("{} in {}", decl.name(), d.text),
        None => report.text.get(span.start as usize..span.end as usize).unwrap_or_default().to_string(),
    }
}

impl Engine {
    /// `cache` is the directory of the proof cache, if there is one. Without `recheck` the second
    /// checker does not run.
    pub fn new(host: Box<dyn Host>, cache: Option<&Path>, recheck: bool) -> Engine {
        let mut files = Files::default();
        for (path, _) in host.prelude() {
            files.number(Path::new(path));
        }
        Engine {
            host,
            files,
            open: HashMap::new(),
            order: Vec::new(),
            memory: Memory::new(MEMORY),
            cache: cache.and_then(|d| Cache::open(d).ok()),
            recheck,
            prelude: None,
            prelude_size: 0,
            stages: HashMap::new(),
            agreed: HashSet::new(),
            compared: 0,
            refused: HashMap::new(),
            looked: None,
            proofs: HashMap::new(),
            found: HashMap::new(),
            finished: Vec::new(),
            modules: HashMap::new(),
            texts: HashMap::new(),
            module_names: Vec::new(),
            library: (Vec::new(), Vec::new()),
            panic_on: None,
            budget: Budget::in_editor(None),
            effort: Rc::default(),
            give_up_when: None,
            given_up: false,
        }
    }

    /// Asks `stop` every few milliseconds while a `derive` of a program runs. When it says so, a step ends without a result and is
    /// done again later, and an answer is worth nothing: see [`Engine::take_given_up`].
    pub fn give_up_when(&mut self, stop: vow_syntax::Stop) {
        self.give_up_when = Some(stop);
        self.new_budget();
    }

    /// Whether something was given up since the last call.
    pub fn take_given_up(&mut self) -> bool {
        std::mem::take(&mut self.given_up)
    }

    fn new_budget(&mut self) {
        self.budget = Budget::in_editor(self.give_up_when.clone());
    }

    /// Whether what was just made of a file is worth nothing, because a `derive` in it was stopped.
    fn gave_up(&mut self) -> bool {
        let gave_up = self.budget.gave_up();
        if gave_up {
            self.given_up = true;
            self.new_budget();
        }
        gave_up
    }

    /// Uses the proof cache in `cache` from now on, or none. If that one cannot be used, says why.
    pub fn set_cache(&mut self, cache: Option<&Path>) -> Result<(), String> {
        let opened = cache.map(|d| Cache::open(d).map_err(|e| format!("the cache cannot be used: {e}"))).transpose();
        let (cache, said) = opened.map_or_else(|e| (None, Err(e)), |c| (c, Ok(())));
        self.set_results(cache);
        said
    }

    /// [`Engine::set_cache`] with a cache that is open.
    pub fn set_results(&mut self, cache: Option<Cache>) {
        self.cache = cache;
        self.prelude = None;
        self.stages.clear();
        self.library = (Vec::new(), Vec::new());
        self.looked = None;
        self.changed(true);
    }

    /// The work of all checks so far, in steps of the kernel. It grows while a check runs, for who wants to end one that takes too much.
    pub fn effort(&self) -> Rc<Cell<u64>> {
        self.effort.clone()
    }

    pub fn host(&self) -> &dyn Host {
        &*self.host
    }

    /// The program that the pass under way for the open file `path` is about, or that of its last analysis.
    pub fn loaded(&self, path: &Path) -> Option<&Rc<Loaded>> {
        let root = &self.open.get(path)?.root;
        root.pass.as_ref().map(|p| &p.loaded).or_else(|| root.analysis.as_ref().map(|a| &a.loaded))
    }

    /// The declaration that the next step of the open file `path` checks, if it checks one: what
    /// identifies it for [`Engine::refuse`], and the declaration.
    pub fn next(&self, path: &Path) -> Option<(String, &Decl)> {
        let root = &self.open.get(path)?.root;
        let current = root.pass.as_ref().filter(|_| !root.stale)?.current.as_ref()?;
        let decl = current.todo.as_slice().first()?;
        Some((key(decl, &current.report), decl))
    }

    /// Does not check the declaration that [`Engine::next`] calls `key`, now or later: it has this
    /// diagnostic. It is for one whose check ended the process, or what stands for one.
    pub fn refuse(&mut self, key: String, code: &'static str, message: String) {
        self.refused.insert(key, (code, message));
    }

    /// The checkers as the last finished analysis of the open file `path` left them. `None` when
    /// something is pending.
    pub fn checkers(&self, path: &Path) -> Option<CachedEnv> {
        let last = self.analysis(path).filter(|_| !self.is_pending(path))?.stages.last()?;
        let state = last.state.borrow();
        state.as_ref().map(|s| copy(&s.checker))
    }

    /// The canonical path of `file`.
    pub fn path(&self, file: u32) -> Option<&Path> {
        self.files.paths.get(file as usize).map(PathBuf::as_path)
    }

    /// The number of the file with the canonical path `path`.
    pub fn file(&mut self, path: &Path) -> u32 {
        self.files.number(path)
    }

    pub fn is_open(&self, path: &Path) -> bool {
        self.open.contains_key(path)
    }

    /// The text of the open file `path`.
    pub fn text(&self, path: &Path) -> Option<&Rc<str>> {
        self.open.get(path).map(|d| &d.text)
    }

    /// The canonical paths of the open files.
    pub fn open_files(&self) -> Vec<PathBuf> {
        let mut out = self.order.clone();
        out.sort();
        out
    }

    /// Gives the file `path` the text `text`: opens it, or changes it. `shown` is how diagnostics
    /// name it, a path to the same file.
    pub fn set_text(&mut self, path: &Path, shown: &str, text: Rc<str>) {
        let saved = !self.open.contains_key(path) && disk::read(path).is_ok_and(|b| b == text.as_bytes());
        match self.open.get_mut(path) {
            Some(d) if d.text == text => return,
            Some(d) => (d.text, d.saved) = (text, false),
            None => {
                let document = Document { shown: shown.to_string(), text, saved, root: Root::default() };
                self.open.insert(path.to_path_buf(), document);
            }
        }
        self.order.retain(|p| p != path);
        self.order.insert(0, path.to_path_buf());
        self.changed(false);
    }

    /// The file `path` was written to disk as it is open.
    pub fn saved(&mut self, path: &Path) {
        if let Some(d) = self.open.get_mut(path) {
            d.saved = true;
        }
        self.changed(true);
    }

    pub fn close(&mut self, path: &Path) {
        self.open.remove(path);
        self.order.retain(|p| p != path);
        self.changed(false);
    }

    /// Something changed: every root is looked at again. With `load`, their programs are loaded
    /// again: something on disk changed.
    pub fn changed(&mut self, load: bool) {
        for d in self.open.values_mut() {
            d.root.stale = true;
            if load {
                d.root.loaded = None;
            }
        }
    }

    /// Whether there is something to do for the open file `path`.
    pub fn is_pending(&self, path: &Path) -> bool {
        self.open.get(path).is_some_and(|d| d.root.stale || d.root.pass.is_some() || d.root.analysis.is_none())
    }

    /// The last finished analysis of the open file `path`. It is out of date when something
    /// `is_pending`.
    pub fn analysis(&self, path: &Path) -> Option<&Rc<Analysis>> {
        self.open.get(path)?.root.analysis.as_ref()
    }

    /// Does a small piece of what there is to do: at most one declaration is checked.
    pub fn step(&mut self) -> Step {
        let Some(path) = self.order.iter().find(|p| self.is_pending(p)).cloned() else { return Step::Idle };
        self.step_root(&path)
    }

    /// The open files with an analysis that is new since the last call. Requests finish analyses
    /// too.
    pub fn take_finished(&mut self) -> Vec<PathBuf> {
        std::mem::take(&mut self.finished)
    }

    /// [`Engine::step`] for the open file `path`.
    pub fn step_root(&mut self, path: &Path) -> Step {
        if !self.is_pending(path) {
            return Step::Idle;
        }
        let done = catch_unwind(AssertUnwindSafe(|| self.work(path)));
        done.unwrap_or_else(|_| self.give_up(path))
    }

    /// Something other than a check panicked, such as the front end. The file has that as its only
    /// diagnostic until a text changes.
    fn give_up(&mut self, path: &Path) -> Step {
        let loaded = catch_unwind(AssertUnwindSafe(|| self.load(path)));
        let loaded = loaded.unwrap_or_else(|_| {
            let shown = self.open.get(path).map(|d| d.shown.clone()).unwrap_or_default();
            self.read(&shown, "", &HashMap::new())
        });
        let span = Span { file: self.files.number(path), start: 0, end: 0 };
        let diags = vec![Diag::new(vow_kernel::codes::E_INTERNAL, span, "internal error: looking at this file failed")];
        if let Some(d) = self.open.get_mut(path) {
            (d.root.stale, d.root.pass) = (false, None);
            d.root.analysis = Some(Rc::new(Analysis { loaded, stages: Vec::new(), as_check: diags.len(), accepted: false, diags }));
        }
        self.finished.push(path.to_path_buf());
        Step::Worked
    }

    fn work(&mut self, path: &Path) -> Step {
        let Some(document) = self.open.get_mut(path) else { return Step::Idle };
        let root = &mut document.root;
        if root.stale || root.pass.is_none() {
            root.stale = false;
            root.pass = None;
            return self.begin(path);
        }
        let Some(mut pass) = document.root.pass.take() else { return Step::Idle };
        match self.advance(&mut pass) {
            Ok(false) => {
                if let Some(d) = self.open.get_mut(path) {
                    d.root.pass = Some(pass);
                }
                Step::Worked
            }
            Ok(true) => self.finish(path, pass),
            // A check panicked and is noted: the pass starts over without it.
            Err(()) => {
                if let Some(d) = self.open.get_mut(path) {
                    d.root.stale = true;
                }
                Step::Worked
            }
        }
    }

    /// Starts a pass: loads the program if that is necessary, and finds the stages that are still
    /// good.
    fn begin(&mut self, path: &Path) -> Step {
        self.new_budget();
        let loaded = self.load(path);
        let pass = self.pass(loaded);
        if let Some(d) = self.open.get_mut(path) {
            d.root.pass = Some(pass);
        }
        Step::Worked
    }

    /// The start of a pass over `loaded`: the stages that are still good.
    fn pass(&self, loaded: Rc<Loaded>) -> Pass {
        let mut keys = Vec::with_capacity(loaded.files.len());
        let mut key = [0; 32];
        for f in loaded.order() {
            let mut b = key.to_vec();
            b.extend_from_slice(&f.hash);
            b.extend_from_slice(&f.file.to_le_bytes());
            b.push(u8::from(f.library));
            b.push(f.overflow as u8);
            for v in &f.visible {
                b.extend_from_slice(&v.to_le_bytes());
            }
            key = sha256(&b);
            keys.push(key);
        }
        let mut stages: Vec<Rc<Stage>> = keys.iter().map_while(|k| self.stages.get(k)?.upgrade()).collect();
        // The pass goes on from a state, and ends with one.
        while stages.last().is_some_and(|s| s.state.borrow().is_none()) {
            stages.pop();
        }
        Pass { loaded, keys, stages, current: None }
    }

    /// Checks `files`, each of which comes after what it imports. `None` when `stop` said so.
    fn run(&mut self, files: Vec<LoadedFile>, rules: &Rc<dyn Rules>, stop: &dyn Fn() -> bool) -> Option<Vec<Rc<Stage>>> {
        let order = (0..files.len() as u32).collect();
        let program = Program { first: 0, files: Vec::new(), order, diags: Vec::new(), rules: rules.clone() };
        let mut pass = self.pass(Rc::new(Loaded { program, files }));
        self.new_budget();
        while !stop() {
            match self.advance(&mut pass) {
                Ok(true) => return Some(pass.stages),
                Ok(false) => {}
                Err(()) => pass = self.pass(pass.loaded),
            }
        }
        None
    }

    /// The root of `loaded` with its declarations, without the diagnostics of the program; none
    /// of its files has to be open. For looking at many programs one after the other: a module of
    /// the library never imports a user's file, and what a file does not import is hidden from
    /// it, so all programs are checked behind the same modules, and these only once. `None` when
    /// `stop` said so, or when that does not work, because of an error of the front end, such as
    /// a name of the program that a module has too that it does not import.
    pub fn root_stage(&mut self, loaded: &Loaded, stop: &dyn Fn() -> bool) -> Option<Rc<Stage>> {
        self.behind_library(loaded, stop)?.pop()
    }

    /// What the checkers make of the files of `loaded` that are not the library's. `None` when `stop`
    /// said so.
    pub fn results(&mut self, loaded: &Rc<Loaded>, stop: &dyn Fn() -> bool) -> Option<Vec<Rc<Stage>>> {
        let open = loaded.root().is_some_and(|f| self.path(f.file).is_some_and(|p| self.is_open(p)));
        // An open file was looked at in the order of its own program.
        if let Some(stages) = if open { None } else { self.behind_library(loaded, stop) } {
            return Some(stages);
        }
        let mut stages = self.run(loaded.order().cloned().collect(), &loaded.program.rules, stop)?;
        stages.retain(|s| loaded.files.iter().any(|f| f.file == s.report.file && !f.library));
        Some(stages)
    }

    /// The files of `loaded` that are not the library's, checked behind the modules that all programs
    /// share, as [`Engine::root_stage`] says.
    fn behind_library(&mut self, loaded: &Loaded, stop: &dyn Fn() -> bool) -> Option<Vec<Rc<Stage>>> {
        let rules = &loaded.program.rules;
        let mut files = self.library.0.clone();
        let new = loaded.order().filter(|f| f.library && files.iter().all(|k| k.file != f.file)).cloned();
        let new: Vec<LoadedFile> = new.collect();
        if !new.is_empty() {
            files.extend(new);
            self.library = (files.clone(), self.run(files.clone(), rules, stop)?);
        }
        // Programs start behind the last one. The states of the others are for open files.
        for s in self.library.1.iter().rev().skip(1).filter(|s| Rc::strong_count(s) == 1) {
            s.state.replace(None);
        }
        let library = files.len();
        files.extend(loaded.order().filter(|f| !f.library).cloned());
        let stages = self.run(files, rules, stop)?.split_off(library);
        stages.iter().all(|s| s.report.front.is_empty()).then_some(stages)
    }

    /// The program of the open file `path`, loaded again only when that is necessary.
    fn load(&mut self, path: &Path) -> Rc<Loaded> {
        let now = |file: &LoadedFile, paths: &[PathBuf]| -> Option<Option<Rc<str>>> {
            let canon = &paths[file.file as usize];
            match self.open.get(canon) {
                _ if file.fixed => Some(None),
                Some(d) if Rc::ptr_eq(&d.text, &file.text) || d.text == file.text => Some(None),
                Some(d) => {
                    let same = import_section(&d.text) == import_section(&file.text)
                        && names_operators(&d.text, file.library).is_some() == names_operators(&file.text, file.library).is_some();
                    same.then(|| Some(d.text.clone()))
                }
                // It was open, or it changed on disk.
                None if file.stamp.is_some() && file.stamp == stamp(canon) => Some(None),
                None => None,
            }
        };
        let known = self.open.get(path).and_then(|d| d.root.loaded.clone()).filter(|l| l.program.diags.is_empty());
        if let Some(old) = known {
            let texts: Option<Vec<_>> = old.files.iter().map(|f| now(f, &self.files.paths)).collect();
            if let Some(texts) = texts {
                if texts.iter().all(Option::is_none) {
                    return old;
                }
                return self.with_texts(path, old, texts);
            }
        }
        let (shown, text) = match self.open.get(path) {
            Some(d) => (d.shown.clone(), d.text.clone()),
            None => (String::new(), Rc::from("")),
        };
        let loaded = self.read(&shown, &text, &HashMap::new());
        if let Some(d) = self.open.get_mut(path) {
            d.root.loaded = Some(loaded.clone());
        }
        loaded
    }

    /// The program whose root is `shown` with the contents `text`. `others` are the texts of other
    /// files, by canonical path; for the rest an open file's text counts, then the disk.
    pub fn read(&mut self, shown: &str, text: &str, others: &HashMap<PathBuf, Rc<str>>) -> Rc<Loaded> {
        let open = |p: &Path| others.get(p).or_else(|| self.open.get(p).map(|d| &d.text)).map(|t| t.to_string());
        let mut program = self.host.load(shown, text, &open);
        let numbers: Vec<u32> = program.files.iter().map(|f| self.files.number(&f.canon)).collect();
        let prelude = 0..self.host.prelude().len() as u32;
        let (modules, texts) = (&mut self.modules, &mut self.texts);
        texts.retain(|_, t| t.strong_count() > 0);
        let files = program.files.iter().zip(&numbers).map(|(f, n)| {
            let mut visible: Vec<u32> = f.imports.iter().map(|i| numbers[(i - program.first) as usize]).chain(prelude.clone()).collect();
            visible.sort_unstable();
            let open = self.open.get(&f.canon);
            let same = open.filter(|d| *d.text == *f.text);
            // What is known about a text goes by the text itself, so that there is to be one of it.
            let mut new = || {
                let hash = sha256(f.text.as_bytes());
                let known = same.map(|d| d.text.clone()).or_else(|| texts.get(&hash)?.upgrade());
                let text = known.unwrap_or_else(|| Rc::from(f.text.as_str()));
                texts.insert(hash, Rc::downgrade(&text));
                (text, hash)
            };
            let (text, hash) = if f.library { modules.entry(*n).or_insert_with(new).clone() } else { new() };
            let supposed = !f.fixed && others.contains_key(&f.canon);
            LoadedFile {
                file: *n,
                path: f.path.clone(),
                text,
                library: f.library,
                hash,
                overflow: f.overflow,
                package: f.package.clone(),
                visible,
                stamp: if f.fixed || open.is_some() || supposed { None } else { stamp(&f.canon) },
                fixed: f.fixed,
                supposed,
            }
        });
        let files = files.collect();
        // They are in `files` now.
        program.files.clear();
        Rc::new(Loaded { files, program })
    }

    /// The program of the open file `path` with the current texts.
    pub fn program(&mut self, path: &Path) -> Option<Rc<Loaded>> {
        self.is_open(path).then(|| self.load(path))
    }

    /// What the front end makes of the files of `loaded` that are not the library's, in order, and of
    /// the root in any case. With `tests` it writes what `vow test` needs to run the tests in them.
    pub fn front(&mut self, loaded: &Loaded, tests: bool) -> Vec<Front> {
        let root = loaded.root().map(|f| f.file);
        // A module never imports a file of the program, so the order of the two does not matter.
        let (library, own): (Vec<&LoadedFile>, Vec<&LoadedFile>) = loaded.order().partition(|f| f.library && Some(f.file) != root);
        let mut globals = self.after_modules(&library);
        self.new_budget();
        let files = own.into_iter().map(|file| {
            if tests {
                globals.run_tests_of(file.file);
            }
            let visible: HashSet<u32> = file.visible.iter().copied().collect();
            let options = ParseOptions { allow_builtin: file.library, visible: Some(&visible) };
            globals.run_derives_with(loaded.derives(file, &*self.host, self.cache.clone(), &self.budget));
            let mut derived = Vec::new();
            globals.set_overflow(file.file, file.overflow);
            let (decls, diags) = parse_file_partly(&mut globals, file.file, &file.text, &options, &mut Vec::new(), &mut derived);
            Front { file: file.file, decls, derived, diags }
        });
        let files = files.collect();
        self.gave_up();
        files
    }

    /// The names that are known after the modules `library`.
    fn after_modules(&mut self, library: &[&LoadedFile]) -> Globals {
        const KEPT: usize = 4;
        let key: Vec<u32> = library.iter().map(|f| f.file).collect();
        if let Some(i) = self.module_names.iter().position(|(k, _)| *k == key) {
            let known = self.module_names.remove(i);
            self.module_names.push(known);
        } else {
            let mut globals = self.prelude().globals.clone();
            for file in library {
                let visible: HashSet<u32> = file.visible.iter().copied().collect();
                let options = ParseOptions { allow_builtin: true, visible: Some(&visible) };
                globals.set_overflow(file.file, file.overflow);
                let _ = parse_file_partly(&mut globals, file.file, &file.text, &options, &mut Vec::new(), &mut Vec::new());
            }
            if self.module_names.len() == KEPT {
                self.module_names.remove(0);
            }
            self.module_names.push((key, globals));
        }
        self.module_names.last().map(|(_, g)| g.clone()).unwrap_or_else(Globals::with_builtins)
    }

    /// `old` with other texts, which import the same.
    fn with_texts(&mut self, path: &Path, old: Rc<Loaded>, texts: Vec<Option<Rc<str>>>) -> Rc<Loaded> {
        // Only the texts change, and `rules` does not look at them.
        let Some(d) = self.open.get_mut(path) else { return old };
        d.root.loaded = None;
        d.root.pass = None;
        let mut files: Vec<LoadedFile> = Vec::with_capacity(old.files.len());
        for (f, text) in old.files.iter().zip(texts) {
            let hash = text.as_ref().map_or(f.hash, |t| sha256(t.as_bytes()));
            // The text of an editor is not that of the disk.
            let stamp = f.stamp.filter(|_| text.is_none());
            let text = text.unwrap_or_else(|| f.text.clone());
            files.push(LoadedFile {
                path: f.path.clone(),
                text,
                hash,
                package: f.package.clone(),
                visible: f.visible.clone(),
                stamp,
                ..*f
            });
        }
        let program = Program {
            first: old.program.first,
            files: Vec::new(),
            order: old.program.order.clone(),
            diags: Vec::new(),
            rules: old.program.rules.clone(),
        };
        let loaded = Rc::new(Loaded { program, files });
        d.root.loaded = Some(loaded.clone());
        loaded
    }

    /// How many declarations come before every program. 0 before the first program was checked.
    pub fn prelude_size(&self) -> usize {
        self.prelude_size
    }

    /// The state that every program starts with.
    fn prelude(&mut self) -> Rc<State> {
        if let Some(s) = &self.prelude {
            return s.clone();
        }
        let second = self.recheck.then(|| Box::new(vow_recheck::Rechecker::new()) as Box<dyn vow_cache::SecondChecker>);
        let checker = CachedEnv::with_second_checker(self.cache.clone(), second).with_memory(&self.memory);
        self.prelude_size = 0;
        let mut state = State {
            globals: Globals::with_builtins(),
            checker,
            given: HashSet::new(),
            broken: false,
            broken_law: false,
            broken_free: false,
        };
        for (i, (path, text)) in self.host.prelude().iter().enumerate() {
            let options = ParseOptions { allow_builtin: true, visible: None };
            state.globals.set_overflow(i as u32, self.host.prelude_overflow(path));
            let (decls, _) = parse_file_partly(&mut state.globals, i as u32, text, &options, &mut Vec::new(), &mut Vec::new());
            self.prelude_size += decls.len();
            for d in &decls {
                let _ = state.checker.check_decl(d);
                state.given.extend(declared(d));
            }
        }
        // Every name under this belongs to the library.
        state.globals.reserve_prefix(self.host.reserved());
        state.globals.reserve_names(self.host.library_names());
        let state = Rc::new(state);
        self.prelude = Some(state.clone());
        state
    }

    /// Goes on with a pass. `Ok(true)` when it is complete, `Err` when a check panicked.
    fn advance(&mut self, pass: &mut Pass) -> Result<bool, ()> {
        let Some(mut current) = pass.current.take() else {
            if pass.stages.len() == pass.keys.len() {
                return Ok(true);
            }
            let state = match pass.stages.last() {
                Some(s) => s.state.borrow().as_ref().map(State::copy),
                None => Some(self.prelude().copy()),
            };
            let (Some(state), Some(file)) = (state, pass.loaded.order().nth(pass.stages.len())) else { return Err(()) };
            let current = self.open_file(state, &pass.loaded, file);
            pass.current = if self.gave_up() { None } else { Some(current) };
            return Ok(false);
        };
        if let Some(decl) = current.todo.next() {
            let checked = self.check(&mut current, decl);
            // After a panic the checker may be in any state.
            current.report.decls.push(checked?);
            pass.current = Some(current);
            return Ok(false);
        }
        // The file is complete.
        let next = pass.loaded.order().nth(pass.stages.len() + 1);
        // Passes start before an open file, because that is what changes.
        let starts = next.is_some_and(|f| self.files.paths.get(f.file as usize).is_some_and(|p| self.open.contains_key(p)));
        let Current { state, report, .. } = current;
        let key = pass.keys[pass.stages.len()];
        if let Some(next) = next {
            // The next file goes on from here.
            // One that was given up starts there, too.
            let kept = (starts || pass.loaded.can_derive(next)).then(|| state.copy());
            pass.stages.push(self.stage(key, report, kept));
            let next = self.open_file(state, &pass.loaded, next);
            pass.current = if self.gave_up() { None } else { Some(next) };
            return Ok(false);
        }
        pass.stages.push(self.stage(key, report, Some(state)));
        Ok(true)
    }

    /// The stage with this key. One that is in use stays the one that passes find, for a second
    /// one would hide it, and then be gone with the file that it was made for.
    fn stage(&mut self, key: Hash, report: Report, state: Option<State>) -> Rc<Stage> {
        if let Some(known) = self.stages.get(&key).and_then(Weak::upgrade) {
            if state.is_some() {
                known.state.replace(state);
            }
            return known;
        }
        let stage = Rc::new(Stage { key, report, state: RefCell::new(state) });
        // Another time there may be enough for the `derive`s in it.
        if !self.budget.is_short() {
            self.stages.insert(key, Rc::downgrade(&stage));
        }
        stage
    }

    /// Parses `file`, to be checked from `state`.
    fn open_file(&self, mut state: State, loaded: &Loaded, file: &LoadedFile) -> Current {
        let asked = self.panic_on.as_deref().and_then(|p| p.strip_prefix("text "));
        assert!(!asked.is_some_and(|p| file.text.contains(p)), "a test asked for a panic");
        let visible: HashSet<u32> = file.visible.iter().copied().collect();
        let options = ParseOptions { allow_builtin: file.library, visible: Some(&visible) };
        state.globals.run_derives_with(loaded.derives(file, &*self.host, self.cache.clone(), &self.budget));
        let mut derived = Vec::new();
        state.globals.set_overflow(file.file, file.overflow);
        let at = self.files.paths.get(file.file as usize).filter(|_| !file.library);
        if let Some(module) = at.and_then(|p| self.host.edited(p, &file.text)) {
            state.globals.is_at(file.file, module);
        }
        let (decls, front) = parse_file_partly(&mut state.globals, file.file, &file.text, &options, &mut Vec::new(), &mut derived);
        let named = front.iter().filter_map(|d| quoted(&d.message));
        let declared_in = named.filter_map(|n| Some((n.to_string(), state.globals.file_of(n)?))).collect();
        if !front.is_empty() {
            state.broken = true;
            let good: HashSet<&str> = decls.iter().flat_map(Decl::names).map(|n| &**n).collect();
            let names = outline::names(&file.text);
            let lost = |n: &&String| !good.contains(n.as_str());
            let known = |n: &str| state.globals.kind(n).is_some() || names.iter().any(|o| o == n);
            state.broken_law |= names.iter().filter(lost).any(|n| vow_cache::about(n).any(known));
            state.broken_free |= names.iter().filter(lost).any(|n| vow_cache::frees(n));
        }
        // A text that nobody saved is not worth a place on disk.
        let path = self.files.paths.get(file.file as usize);
        state.checker.write_results(!file.supposed && path.and_then(|p| self.open.get(p)).is_none_or(|d| d.saved));
        let report = Report { file: file.file, text: file.text.clone(), decls: Vec::new(), derived: derived.into(), front, declared_in };
        Current { state, todo: decls.into_iter(), refused: HashSet::new(), report }
    }

    fn check(&mut self, current: &mut Current, decl: Decl) -> Result<Checked, ()> {
        let State { globals, checker, given, broken, broken_law, broken_free } = &mut current.state;
        let decl = Rc::new(decl);
        let from = current.report.derived.iter().find(|d| d.span == decl.span());
        if from.is_some_and(|d| current.refused.contains(&*d.data)) {
            return Ok(Checked { decl, elab: None, diags: Vec::new(), skipped: true });
        }
        // A name that some file declares and that the checkers never saw.
        let missing = |n: &Name| !given.contains(n) && globals.file_of(n).is_some();
        if *broken && vow_kernel::deps(&decl).iter().any(missing) {
            return Ok(Checked { decl, elab: None, diags: Vec::new(), skipped: true });
        }
        let span = decl.span();
        let text = key(&decl, &current.report);
        if let Some((code, message)) = self.refused.get(&text) {
            *broken = true;
            let d = Diag::new(code, span, message.clone());
            return Ok(Checked { decl, elab: None, diags: vec![d], skipped: true });
        }
        let asked = decl.names().any(|n| self.panic_on.as_deref() == Some(&**n));
        let before = checker.checked();
        let result = catch_unwind(AssertUnwindSafe(|| {
            assert!(!asked, "a test asked for a panic");
            vow_syntax::check_made(&decl, from, checker, CachedEnv::check_decl, CachedEnv::place)
        }));
        let steps = if checker.checked() > before { checker.env().steps() } else { 0 };
        self.effort.set(self.effort.get() + steps + STEPS_OF_A_BYTE * u64::from(span.end.saturating_sub(span.start)));
        let Ok(result) = result else {
            let message = format!("internal error: checking `{}` failed", decl.name());
            self.refuse(text, vow_kernel::codes::E_INTERNAL, message);
            return Err(());
        };
        given.extend(declared(&decl));
        Ok(match result {
            Ok(elab) => Checked { decl, elab: Some(Rc::new(elab)), diags: Vec::new(), skipped: false },
            Err(mut diags) => {
                use vow_kernel::codes::{E_AUTO_UNPROVED, E_DECREASES_UNPROVED, E_TRY_NOT_FREED};
                if *broken_law {
                    diags.retain(|d| d.code != E_AUTO_UNPROVED && d.code != E_DECREASES_UNPROVED);
                }
                if *broken_free {
                    diags.retain(|d| d.code != E_TRY_NOT_FREED);
                }
                if let Decl::Data(d) = &*decl {
                    current.refused.insert(d.name.clone());
                }
                let mut diags = vow_lower::explain_levels(checker.env(), &decl, diags);
                if let Some(note) = globals.member_note(decl.name()) {
                    diags = diags.into_iter().map(|d| d.note(note)).collect();
                }
                Checked { decl, elab: None, diags, skipped: false }
            }
        })
    }

    /// An open file whose program has no error and was not compared with its text yet, when nothing else is to do.
    pub fn uncompared(&self) -> Option<PathBuf> {
        self.order.iter().find(|p| self.recheck && !self.is_pending(p) && self.is_open_for_comparison(p)).cloned()
    }

    fn is_open_for_comparison(&self, path: &Path) -> bool {
        self.open.get(path).is_some_and(|d| !d.root.compared && d.root.analysis.as_ref().is_some_and(|a| a.accepted && a.diags.is_empty()))
    }

    /// Compares what was checked for the program of the open file `path` with its text (docs/LANGUAGE.md 9.6). A difference is a new
    /// analysis with errors. It is no part of a pass because it reads all files of the program, so that nobody waits for it at each key.
    pub fn compare(&mut self, path: &Path) {
        if !self.recheck || self.is_pending(path) || !self.is_open_for_comparison(path) {
            return;
        }
        if catch_unwind(AssertUnwindSafe(|| self.compare_with_text(path))).is_err() {
            self.give_up(path);
        }
        if let Some(d) = self.open.get_mut(path) {
            d.root.compared = true;
        }
    }

    fn compare_with_text(&mut self, path: &Path) {
        let Some(analysis) = self.analysis(path).cloned() else { return };
        let (loaded, stages) = (analysis.loaded.clone(), analysis.stages.clone());
        let Some(state) = self.state_after(&loaded, &stages, stages.len()) else { return };
        let diags = self.differences(&loaded, &stages, state.checker.env());
        if diags.is_empty() {
            return;
        }
        if let Some(d) = self.open.get_mut(path) {
            d.root.analysis = Some(Rc::new(Analysis { loaded, stages, as_check: diags.len(), accepted: true, diags }));
        }
        self.finished.push(path.to_path_buf());
    }

    /// How often a file was compared with what was checked for it (docs/LANGUAGE.md 9.6).
    pub fn compared(&self) -> usize {
        self.compared
    }

    /// The differences between the program's own files and what was checked for them. A file is compared once for the state that it was checked in.
    fn differences(&mut self, loaded: &Loaded, stages: &[Rc<Stage>], env: &vow_kernel::Env) -> Vec<Diag> {
        let prelude = self.host.prelude().iter().enumerate().map(|(i, (path, text))| said::File {
            number: i as u32,
            text,
            library: true,
            overflow: self.host.prelude_overflow(path),
            visible: &[],
            derived: &[],
            decls: Vec::new(),
        });
        let own = loaded.order().zip(stages).map(|(f, stage)| {
            let is_new = !f.library && !self.agreed.contains(&stage.key);
            said::File {
                number: f.file,
                text: &stage.report.text,
                library: f.library,
                overflow: f.overflow,
                visible: &f.visible,
                derived: &stage.report.derived,
                decls: if is_new { stage.report.decls.iter().map(|c| &*c.decl).collect() } else { Vec::new() },
            }
        });
        let files: Vec<said::File> = prelude.chain(own).collect();
        if files.iter().all(|f| f.decls.is_empty()) {
            return Vec::new();
        }
        self.compared += files.iter().filter(|f| !f.decls.is_empty()).count();
        let wrong = said::differences(&files, &|n| env.decl(n));
        if wrong.is_empty() {
            let known = &self.stages;
            self.agreed.retain(|key| known.get(key).is_some_and(|s| s.strong_count() > 0));
            self.agreed.extend(stages.iter().map(|s| s.key));
        }
        wrong
    }

    /// Puts together what a complete pass found.
    fn finish(&mut self, path: &Path, pass: Pass) -> Step {
        let Pass { loaded, stages, .. } = pass;
        let program = &loaded.program;
        let mut diags: Vec<Diag> = program.diags.iter().map(|d| loaded.ours(d)).collect();
        let partly = !diags.is_empty();
        let loading = diags.len();
        for (n, stage) in program.order.iter().zip(&stages) {
            let r = &stage.report;
            let file_of = |name: &str| {
                let (_, file) = r.declared_in.iter().find(|(n, _)| n == name)?;
                loaded.number(*file)
            };
            for d in &r.front {
                // What is in a file that could not be loaded is not known, and an error in the
                // imports was found when they were loaded.
                if partly && (!d.code.starts_with("E0") || diags.iter().any(|o| o.code == d.code && o.span == d.span)) {
                    continue;
                }
                let theirs = Diag { span: Span { file: *n, ..d.span }, ..d.clone() };
                diags.push(loaded.ours(&program.rules.explain(theirs, &file_of)));
            }
            if r.front.is_empty() && !partly {
                let misplaced = r.decls.iter().flat_map(|c| program.rules.misplaced(*n, &c.decl));
                diags.extend(misplaced);
            }
        }
        let front = diags.len();
        // What a field lacks for `by derive` is said once, and not for each function and law again.
        for d in stages.iter().flat_map(|s| &s.report.decls).flat_map(|c| &c.diags) {
            if !diags.iter().any(|o| (o.code, o.span, &o.message) == (d.code, d.span, &d.message)) {
                diags.push(d.clone());
            }
        }
        if diags.is_empty() {
            if let Some(state) = stages.last().and_then(|s| s.state.borrow().as_ref().map(|s| s.checker.env().clone())) {
                // The same call as in `vow check`.
                let own = loaded.files.iter().filter(|f| !f.library).map(|f| f.file).collect();
                let packages = loaded.files.iter().filter(|f| !f.library).map(|f| (f.file, f.package.clone())).collect();
                let given = vow_lower::Given { env: &state, own: Some(&own), packages: Some(&packages), at: None, c_long: 8 };
                diags = vow_lower::check_whole(given, None);
                if diags.is_empty() {
                    let derived: Vec<&Derived> = stages.iter().flat_map(|s| &*s.report.derived).collect();
                    diags = program.rules.limits(&state, &|file| loaded.number(file), &derived);
                }
            }
        }
        let as_check = if partly {
            loading
        } else if front > 0 {
            front
        } else {
            diags.len()
        };
        for d in diags.iter_mut().filter(|d| d.inside.is_some()) {
            let theirs = d.clone().moved(|s| Some(loaded.number(s.file).map_or(s, |file| Span { file, ..s })));
            let files: Vec<(&str, &str)> = loaded.files.iter().map(|f| (&*f.path, &*f.text)).collect();
            *d = loaded.ours(&program.rules.point(theirs.unwrap_or_else(|| d.clone()), &files));
        }
        let root = self.files.number(path);
        for d in diags.iter_mut().filter(|d| d.span == Span::NONE) {
            d.span = Span { file: root, start: 0, end: 0 };
        }
        self.stages.retain(|_, s| s.strong_count() > 0);
        if let Some(d) = self.open.get_mut(path) {
            d.root.analysis = Some(Rc::new(Analysis { loaded, stages, diags, as_check, accepted: front == 0 }));
            d.root.compared = false;
        }
        self.finished.push(path.to_path_buf());
        Step::Worked
    }

    /// Finishes the pass of the open file `path`, unless `stop` says so between two steps.
    pub fn complete(&mut self, path: &Path, stop: &dyn Fn() -> bool) -> Option<Rc<Analysis>> {
        while self.is_pending(path) {
            if stop() {
                return None;
            }
            self.step_root(path);
        }
        self.analysis(path).cloned()
    }

    /// What the checker knows at `at`, bytes of `text`, which stands for the text of the open
    /// file `path`: that itself, or one changed to make sense. `None` when nothing is known there,
    /// or `stop` said so.
    pub fn look(&mut self, path: &Path, text: &Rc<str>, at: std::ops::Range<usize>, stop: &dyn Fn() -> bool) -> Option<Look> {
        // Everything before the root's own file.
        loop {
            if stop() {
                return None;
            }
            let root = &self.open.get(path)?.root;
            if root.stale || (root.pass.is_none() && root.analysis.is_none()) {
                self.step_root(path);
                continue;
            }
            match &root.pass {
                Some(p) if p.stages.len() + 1 < p.keys.len() => self.step_root(path),
                _ => break,
            };
        }
        let root = &self.open.get(path)?.root;
        let (loaded, stages) = match (&root.pass, &root.analysis) {
            (Some(p), _) => (p.loaded.clone(), &p.stages),
            (None, Some(a)) => (a.loaded.clone(), &a.stages),
            _ => return None,
        };
        let before = loaded.program.order.len().checked_sub(1)?;
        let own = loaded.order().nth(before)?;
        let base = before.checked_sub(1).and_then(|i| stages.get(i)).map_or([0; 32], |s| s.key);
        // The front end was here before, if this is the text of the last analysis.
        let known = stages.get(before).filter(|s| *s.report.text == **text);
        let known =
            known.map(|s| &s.report).map(|r| (r.decls.iter().map(|c| c.decl.clone()).collect(), r.derived.clone(), r.front.clone()));
        let stages = stages[..before.min(stages.len())].to_vec();

        let mut looked = match self.looked.take().filter(|l| l.base == base && l.text == *text) {
            Some(l) => l,
            None => {
                let state = self.state_after(&loaded, &stages, before)?;
                self.new_budget();
                let ((decls, derived, front), mut start) = match known {
                    Some(front) => (front, state.checker),
                    None => self.front_of(state, &loaded, own, text),
                };
                if self.gave_up() {
                    return None;
                }
                start.write_results(false);
                Looked { base, text: text.clone(), used: text.clone(), front, decls, derived, checker: copy(&start), start, done: 0 }
            }
        };
        let span = Span { file: own.file, start: at.start as u32, end: at.end as u32 };
        let mut index = looked.index(span);
        // Behind names that nobody declares there can be others.
        for _ in 0..3 {
            if index.is_some() || stop() {
                break;
            }
            let Some(used) = looked.with_holes(span) else { break };
            let state = self.state_after(&loaded, &stages, before)?;
            ((looked.decls, looked.derived, looked.front), _) = self.front_of(state, &loaded, own, &used);
            if self.gave_up() {
                return None;
            }
            (looked.used, looked.checker, looked.done) = (used, copy(&looked.start), 0);
            index = looked.index(span);
        }
        let mut seen = None;
        if let Some(index) = index {
            if looked.done > index {
                // The declaration must not be there yet.
                (looked.checker, looked.done) = (copy(&looked.start), 0);
            }
            while looked.done < index && !stop() {
                let _ = looked.checker.check_decl(&looked.decls[looked.done]);
                looked.done += 1;
            }
            if looked.done == index {
                let decl = &looked.decls[index];
                looked.checker.settle_for(decl);
                seen = looked.checker.env().look(decl, span);
            }
        }
        self.looked = Some(looked);
        seen
    }

    /// What was proved in the declarations that check, in the files of the open program that are not the library's. For
    /// what a `derive` stands for nothing is told. Empty while something is pending, see [`Engine::complete`].
    pub fn proofs(&mut self, path: &Path) -> Vec<Proofs> {
        let Some(analysis) = self.analysis(path).filter(|_| !self.is_pending(path)).cloned() else { return Vec::new() };
        let (mut found, mut kept) = (Vec::new(), HashMap::new());
        for (i, stage) in analysis.stages.iter().enumerate() {
            let report = &stage.report;
            if analysis.loaded.files.iter().any(|f| f.file == report.file && f.library) {
                continue;
            }
            let Some(state) = self.state_after(&analysis.loaded, &analysis.stages, i) else { continue };
            let mut checker = state.checker;
            checker.write_results(false);
            for c in &report.decls {
                let span = c.decl.span();
                let written = report.derived.iter().all(|d| d.span != span);
                if written && c.elab.is_some() && c.diags.is_empty() {
                    // The places in it are part of the outcome here, so its text counts.
                    let text = report.text.get(span.start as usize..span.end as usize).unwrap_or_default();
                    let key = checker.key(&c.decl).map(|k| sha256(&[&k, text.as_bytes()].concat()));
                    let known = key.and_then(|k| self.proofs.get(&k)).cloned();
                    let (start, proofs) = known.unwrap_or_else(|| {
                        checker.settle_for(&c.decl);
                        (span.start, Rc::new(checker.env().proofs(&c.decl)))
                    });
                    found.push(proofs.moved(span.file, i64::from(span.start) - i64::from(start)));
                    kept.extend(key.map(|k| (k, (start, proofs))));
                }
                // Those that the checkers did not get may be there because they end everything.
                if !c.skipped {
                    let _ = checker.check_decl(&c.decl);
                }
            }
        }
        self.proofs = kept;
        found
    }

    /// What the declarations of the open file `path` that check leave out and the kernel finds, as far as they have bytes of
    /// `within`. `None` when `stop` said so.
    pub fn found(&mut self, path: &Path, within: std::ops::Range<usize>, stop: &dyn Fn() -> bool) -> Option<Vec<Found>> {
        let analysis = self.complete(path, stop)?;
        let (Some(report), Some(before)) = (analysis.stages.last().map(|s| &s.report), analysis.stages.len().checked_sub(1)) else {
            return Some(Vec::new());
        };
        let around = |d: &Decl| (d.span().start as usize) < within.end && within.start < d.span().end as usize;
        let wanted = |c: &Checked| c.elab.is_some() && around(&c.decl) && report.derived.iter().all(|d| d.span != c.decl.span());
        let Some(last) = report.decls.iter().rposition(wanted) else { return Some(Vec::new()) };
        let Some(state) = self.state_after(&analysis.loaded, &analysis.stages, before) else { return Some(Vec::new()) };
        let mut checker = state.checker;
        checker.write_results(false);
        if self.found.len() > MAX_FOUND {
            self.found.clear();
        }
        let mut out = Vec::new();
        for c in &report.decls[..=last] {
            if stop() {
                return None;
            }
            if wanted(c) {
                let span = c.decl.span();
                // The places in it are part of the outcome, as in [`Engine::proofs`].
                let text = report.text.get(span.start as usize..span.end as usize).unwrap_or_default();
                let key = checker.key(&c.decl).map(|k| sha256(&[&k, text.as_bytes()].concat()));
                let known = key.and_then(|k| self.found.get(&k)).cloned();
                let (start, found) = known.unwrap_or_else(|| {
                    checker.settle_for(&c.decl);
                    (span.start, checker.env().found(&c.decl).into())
                });
                let moved = |at: u32| at.wrapping_sub(start).wrapping_add(span.start);
                out.extend(
                    found
                        .iter()
                        .filter(|f| f.at != Span::NONE)
                        .map(|f| Found { at: Span { file: span.file, start: moved(f.at.start), end: moved(f.at.end) }, ..f.clone() }),
                );
                self.found.extend(key.map(|k| (k, (start, found))));
            }
            if !c.skipped {
                let _ = checker.check_decl(&c.decl);
            }
        }
        Some(out)
    }

    /// What is wrong with each declaration of `text` that begins in one of `places`, also behind the first thing, if `text` were that of the
    /// open file `path`. `None` when the front end has something against it, or `stop` said so.
    pub fn refusals(&mut self, path: &Path, text: &Rc<str>, places: &[Range<usize>], stop: &dyn Fn() -> bool) -> Option<Vec<Diag>> {
        let analysis = self.complete(path, stop)?;
        let loaded = &analysis.loaded;
        let state = self.state_after(loaded, &analysis.stages, analysis.stages.len().checked_sub(1)?)?;
        let ((decls, _, front), mut checker) = self.front_of(state, loaded, loaded.root()?, text);
        if !front.is_empty() {
            return None;
        }
        checker.write_results(false);
        let mut out = Vec::new();
        for d in decls {
            if stop() {
                return None;
            }
            let steps = if places.iter().any(|p| p.contains(&(d.span().start as usize))) {
                checker.settle_for(&d);
                let (wrong, took) = checker.env().refusals(&d);
                out.extend(wrong);
                took
            } else {
                let before = checker.checked();
                let _ = checker.check_decl(&d);
                // Mostly the cache has it, and it costs nothing.
                if checker.checked() > before {
                    checker.env().steps()
                } else {
                    0
                }
            };
            self.effort.set(self.effort.get() + steps + STEPS_OF_A_BYTE * u64::from(d.span().end.saturating_sub(d.span().start)));
        }
        Some(out)
    }

    /// What every `derive` stands for in `file`, with this text, of the program of the open file
    /// `path`. `None` when the program does not have it, or `stop` said so.
    pub fn derived(&mut self, path: &Path, file: u32, text: &Rc<str>, stop: &dyn Fn() -> bool) -> Option<Rc<[Derived]>> {
        let of = |r: &Report| (r.file == file && r.text == *text).then(|| r.derived.clone());
        while !stop() {
            let root = &self.open.get(path)?.root;
            if !root.stale {
                let stages = root.pass.iter().flat_map(|p| &p.stages).chain(root.analysis.iter().flat_map(|a| &a.stages));
                let current = root.pass.iter().filter_map(|p| p.current.as_ref()).map(|c| &c.report);
                if let Some(found) = stages.map(|s| &s.report).chain(current).find_map(of) {
                    return Some(found);
                }
            }
            if !self.is_pending(path) {
                return None;
            }
            self.step_root(path);
        }
        None
    }

    /// [`Engine::derived`] as far as it is known without any work, for some text that `file` had.
    pub fn derived_before(&self, path: &Path, file: u32) -> Option<Rc<[Derived]>> {
        let root = &self.open.get(path)?.root;
        let stages = root.pass.iter().flat_map(|p| &p.stages).chain(root.analysis.iter().flat_map(|a| &a.stages));
        let current = root.pass.iter().filter_map(|p| p.current.as_ref()).map(|c| &c.report);
        current.chain(stages.map(|s| &s.report)).find(|r| r.file == file).map(|r| r.derived.clone())
    }

    /// What the front end makes of `text` in the place of the text of `file`.
    fn front_of(&self, state: State, loaded: &Loaded, file: &LoadedFile, text: &Rc<str>) -> (Parsed, CachedEnv) {
        let file =
            LoadedFile { text: text.clone(), path: String::new(), package: file.package.clone(), visible: file.visible.clone(), ..*file };
        let current = self.open_file(state, loaded, &file);
        ((current.todo.map(Rc::new).collect(), current.report.derived, current.report.front), current.state.checker)
    }

    /// The state after the first `count` files of `loaded`, for which `stages` were made.
    fn state_after(&mut self, loaded: &Loaded, stages: &[Rc<Stage>], count: usize) -> Option<State> {
        let mut from = stages.len().min(count);
        while from > 0 && stages[from - 1].state.borrow().is_none() {
            from -= 1;
        }
        let known = from.checked_sub(1).and_then(|i| stages[i].state.borrow().as_ref().map(State::copy));
        let mut state = known.unwrap_or_else(|| self.prelude().copy());
        for file in loaded.order().take(count).skip(from) {
            let mut current = self.open_file(state, loaded, file);
            while let Some(d) = current.todo.next() {
                self.check(&mut current, d).ok()?;
            }
            state = current.state;
        }
        Some(state)
    }
}
