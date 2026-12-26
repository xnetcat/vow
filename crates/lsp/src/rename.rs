//! Renaming. The program does the same afterwards, and this is not argued but compared:
//!
//! 1. The changes are the name where it is declared and everywhere it is written, in every file of the
//!    workspace. What belongs to it by its name goes along ([`Session::together`]): the laws of
//!    a function, what is written by hand for a type, the operations of a `provide S = m`.
//! 2. What the front end makes of every program that has one of the changed declarations, edited or
//!    not, must be the same with the changes, but for the new names.
//! 3. The checkers look for some names that nobody wrote ([`By`]). When the changes make them find
//!    another one, or none, every such program is checked with and without the changes, and what
//!    comes out must be the same too. That takes longer, and most names are none of these.
//!
//! What somebody outside of the program knows (`main`, a test, an `export`, the first part of the names of
//! a package) keeps its name.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use vow_core::builtins::{SPECIAL_EQ, UNFOLD_SUFFIX};
use vow_core::passing::SUCCESSES;
use vow_core::shown::written;
use vow_core::{Decl, Term, TermRef};
use vow_syntax::{Derived, Tok, DERIVE_WORDS, RESULT};

use crate::edits::Edits;
use crate::engine::{declared, Front, Loaded, Report};
use crate::names::{derived, Binder, Names, Role, Site, SiteKind};
use crate::outline::{self, Item, Kind};
use crate::program::{children, Reference, Renaming, Target, View};
use crate::session::{Candidate, Session, Stop, Stopped};

/// Why there is no answer.
#[derive(Debug, PartialEq, Eq)]
pub enum Refused {
    Stopped,
    Because(String),
}

impl From<Stopped> for Refused {
    fn from(_: Stopped) -> Refused {
        Refused::Stopped
    }
}

fn because<T>(why: impl Into<String>) -> Result<T, Refused> {
    Err(Refused::Because(why.into()))
}

/// The changes to one file.
pub struct FileEdits {
    pub canon: PathBuf,
    pub names: Rc<Names>,
    pub edits: Edits,
}

impl FileEdits {
    pub fn apply(&self) -> String {
        let mut out = self.names.text.to_string();
        for (range, new) in self.edits.iter().rev() {
            out.replace_range(range.clone(), new);
        }
        out
    }
}

/// The changes to all files, while they are being collected.
#[derive(Default)]
struct Collected(BTreeMap<PathBuf, FileEdits>);

impl Collected {
    fn add(&mut self, canon: &Path, names: &Rc<Names>, at: Range<usize>, new: &str) {
        let file = self.0.entry(canon.to_path_buf()).or_insert_with(|| FileEdits {
            canon: canon.to_path_buf(),
            names: names.clone(),
            edits: Vec::new(),
        });
        file.edits.push((at, new.to_string()));
    }

    fn done(self) -> Vec<FileEdits> {
        let mut edits: Vec<FileEdits> = self.0.into_values().collect();
        for f in &mut edits {
            f.edits.sort_by_key(|e| e.0.start);
            f.edits.dedup();
        }
        edits
    }
}

/// What the name of a law adds to that of the function or type that it is about. `auto` finds
/// laws in this way.
const LAWS: [&str; 5] = ["_nonneg", "_lo", "_hi", "_is", ".len_nonneg"];

/// Which of `names` are laws, and what they are about.
fn laws(names: &BTreeSet<&str>) -> BTreeSet<(String, String)> {
    let pairs = names.iter().flat_map(|n| LAWS.iter().filter_map(move |s| Some((n.to_string(), n.strip_suffix(s)?.to_string()))));
    pairs.filter(|(_, of)| names.contains(&**of)).collect()
}

/// Who finds a declaration that nobody names there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum By {
    /// `auto` finds the law `f_g` for an unknown `f(.., g(..))`: the law, `f` and `g`.
    Auto,
    /// `?` finds `T.free` or `T.free_with` for a `T` that is alive: the function and the type.
    Passing,
    /// `$"..{x}.."` finds `T.show`.
    Text,
    /// `vow test` finds `T.gen` for the parameters of a test.
    Test,
    /// `?` takes the constructor `ok` or `some` for a success, and passes any other one on as the one of the same
    /// name of the result: the constructor, and one of another type.
    Constructor,
    /// The compiler has names of the library in it.
    Library,
}

/// A declaration and what it is found for.
type Link = (By, Vec<String>);

fn is_exported(names: &Names, site: &Site) -> bool {
    !site.kind.is_member() && names.tokens[names.items[site.item].tokens.start].tok == Tok::Export
}

fn last(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

fn first(name: &str) -> &str {
    name.split('.').next().unwrap_or(name)
}

/// What a declaration is, for those who find it by its name.
#[derive(Clone, Copy)]
struct Form {
    kind: SiteKind,
    /// Whether it may prove something, as a law does.
    proves: bool,
}

/// What is known of a name that a program declares.
struct Known {
    kind: SiteKind,
    /// Whether it may prove something: whether its result is anything else than a type that is declared.
    proves: bool,
    /// Whether nobody edits the file, and whether that is because it is the library's.
    fixed: bool,
    library: bool,
    exported: bool,
    /// The package of the file.
    package: Option<String>,
    /// The files that declare it, each in some program.
    files: Vec<PathBuf>,
}

impl Known {
    fn form(&self) -> Form {
        Form { kind: self.kind, proves: self.proves }
    }
}

type Declared = HashMap<String, Known>;

/// The declarations of all files of `programs`, but those that `derive` may write or not. `twice` gets the names that the program and
/// a module of the library declare; what is known of one is about the program's.
fn known(programs: &[Candidate], twice: &mut HashSet<String>) -> Declared {
    let mut out = Declared::new();
    let mut done: HashSet<(&Path, Option<(&str, &str)>)> = HashSet::new();
    let mut results: Vec<(&str, Option<String>)> = Vec::new();
    for p in programs {
        let own = p.view.files.iter().filter(|f| !f.library).flat_map(|f| &f.names.sites);
        let own: HashSet<&str> = own.map(|s| &*s.name).collect();
        for f in p.view.files.iter().filter(|f| done.insert((&f.canon, f.made.as_ref().map(|m| (&*m.data, &*m.word))))) {
            let package = p.loaded.package(f.file);
            for s in f.names.sites.iter().filter(|s| s.kind != SiteKind::Derived { certain: false }) {
                // The program has one of its own by that name, and nobody who sees that one can mean this one.
                if f.library && own.contains(&*s.name) {
                    twice.insert(s.name.clone());
                    continue;
                }
                let exported = is_exported(&f.names, s);
                // Nobody writes there what a `derive` made.
                let kind = if f.made.is_some() { SiteKind::Derived { certain: true } } else { s.kind };
                let new = || Known { kind, proves: false, fixed: false, library: false, exported: false, package: None, files: Vec::new() };
                let k = out.entry(s.name.clone()).or_insert_with(new);
                k.fixed |= f.fixed;
                k.library |= f.library;
                k.exported |= exported;
                if matches!(s.kind, SiteKind::Fn | SiteKind::Axiom) && last(&s.name).contains('_') {
                    results.push((&s.name, f.names.plain_result(s.item)));
                }
                k.package = k.package.take().or_else(|| package.clone());
                k.files.push(f.canon.clone());
            }
        }
    }
    for (name, result) in results {
        let is_type = |t: &str| match out.get(t) {
            Some(k) => k.kind == SiteKind::Type,
            None => t != SPECIAL_EQ && programs.iter().any(|p| p.view.primitive(t).is_some()),
        };
        let proves = !result.is_some_and(|t| is_type(&t));
        if let Some(k) = out.get_mut(name) {
            k.proves |= proves;
        }
    }
    out
}

/// What is found by its name among `names`, as far as one of `touched` is part of it.
fn links(names: &HashMap<&str, Form>, touched: &HashSet<&str>) -> BTreeSet<Link> {
    let mut out = BTreeSet::new();
    let mut add = |by: By, parts: &[&str]| {
        if parts.iter().any(|p| touched.contains(p)) {
            out.insert((by, parts.iter().map(|p| p.to_string()).collect()));
        }
    };
    let mut by_last: HashMap<&str, Vec<&str>> = HashMap::new();
    for (n, form) in names {
        if !matches!(form.kind, SiteKind::Type | SiteKind::Service | SiteKind::Interface | SiteKind::Operation) {
            by_last.entry(last(n)).or_default().push(n);
        }
    }
    let constructor = |n: &str| names.get(n).is_some_and(|f| f.kind == SiteKind::Constructor);
    let successful: HashSet<&str> =
        names.keys().filter(|n| constructor(n) && SUCCESSES.contains(&last(n))).filter_map(|n| Some(n.rsplit_once('.')?.0)).collect();
    for (name, form) in names {
        match form.kind {
            SiteKind::Type => {
                for (function, by) in [("free", By::Passing), ("free_with", By::Passing), ("show", By::Text), ("gen", By::Test)] {
                    let function = format!("{name}.{function}");
                    if names.contains_key(&*function) {
                        add(by, &[&function, name]);
                    }
                }
            }
            SiteKind::Constructor => {
                let (ty, own) = name.rsplit_once('.').unwrap_or(("", name));
                if SUCCESSES.contains(&own) {
                    add(By::Constructor, &[name]);
                } else if successful.contains(ty) {
                    by_last[own].iter().filter(|o| *o != name && constructor(o)).for_each(|o| add(By::Constructor, &[name, o]));
                }
            }
            _ if !form.proves => {}
            _ => {
                let start = name.len() - last(name).len();
                for (i, _) in last(name).match_indices('_') {
                    let (of, inner) = (&name[..start + i], &name[start + i + 1..]);
                    if names.contains_key(of) {
                        by_last.get(inner).into_iter().flatten().for_each(|g| add(By::Auto, &[name, of, g]));
                    }
                }
            }
        }
    }
    out
}

/// What a link says, of the one of `was` and `is` that is there.
fn told((by, parts): &Link) -> String {
    let name = &parts[0];
    match by {
        By::Auto => format!("`auto` finds `{name}` as a law of `{}` by its name", parts[1]),
        By::Passing => format!("`?` finds `{name}` by its name"),
        By::Text => format!("a text with values finds `{name}` by its name"),
        By::Test => format!("`vow test` finds `{name}` by its name"),
        By::Constructor => format!("`?` goes by the names of constructors such as `{name}`"),
        By::Library => format!("the compiler knows names such as `{name}` of the library"),
    }
}

/// Whether `decl` says something about `f(.., g(..))` for all its parameters, as a law does.
fn is_law_of(decl: &Decl, f: &str, g: &str) -> bool {
    let mut ty: &TermRef = match decl {
        Decl::Axiom(a) => &a.ty,
        Decl::Fn(d) => &d.ret,
        _ => return false,
    };
    while let Term::Pi { cod, .. } = &**ty {
        ty = cod;
    }
    let head = |mut t: &TermRef, name: &str| {
        while let Term::App { fun, .. } = &**t {
            t = fun;
        }
        matches!(&**t, Term::Global { name: n, .. } if **n == *name)
    };
    let mut open = if matches!(&**ty, Term::Eq { .. }) { vec![ty.clone()] } else { Vec::new() };
    while let Some(t) = open.pop() {
        if matches!(&*t, Term::App { arg, .. } if head(&t, f) && head(arg, g)) {
            return true;
        }
        open.extend(children(&t));
    }
    false
}

/// What the function with the body of a member has behind its name (LANGUAGE.md 5.14).
const DEFAULT: &str = ".default";

/// A program that is compared, and what the front end makes of it before the changes.
struct Compared {
    root: PathBuf,
    loaded: Rc<Loaded>,
    before: Vec<Front>,
}

impl Session {
    /// The one declaration that is named at `at`, if it can get another name.
    fn renamable(&mut self, path: &Path, at: usize, stop: Stop) -> Result<(View, Reference, Target), Refused> {
        let Some((view, found)) = self.named(path, at, stop)? else { return because("there is no name here that can be changed") };
        let name = &view.root().names.text[found.at.clone()];
        if let Some(s) = found.targets.iter().filter_map(|t| view.site(*t)).find(|s| matches!(s.kind, SiteKind::Derived { .. })) {
            return because(format!("`derive` writes `{}`: its name comes from the type", s.name));
        }
        if let Some(m) = found.targets.iter().find_map(|t| view.made(*t)) {
            return because(format!("`derive ({})` of `{}` writes `{name}`: its name comes from there", m.word, m.data));
        }
        let target = match found.targets.as_slice() {
            [t] => *t,
            [] => return because(format!("it is not known what `{name}` means here")),
            _ => return because(format!("`{name}` can mean several things here: the declaration around it must check first")),
        };
        let file = view.place(target).0;
        if file.fixed {
            return because(format!("`{name}` belongs to {}", owner(file.library)));
        }
        Ok((view, found, target))
    }

    /// The bytes of the name at `at`, if it can be renamed.
    pub fn prepare_rename(&mut self, path: &Path, at: usize, stop: Stop) -> Result<Range<usize>, Refused> {
        let (view, found, target) = self.renamable(path, at, stop)?;
        if let Some(why) = view.site(target).and_then(|s| fixed_name(&s.name, is_exported(&view.place(target).0.names, s))) {
            return because(why);
        }
        Ok(found.at)
    }

    /// The changes that give what is named at `at` the name `new`. The program means the same
    /// afterwards, as the comment of the module says.
    pub fn rename(&mut self, path: &Path, at: usize, new: &str, stop: Stop) -> Result<Vec<FileEdits>, Refused> {
        let (view, _, target) = self.renamable(path, at, stop)?;
        let tokens = vow_syntax::tokens(new);
        let whole =
            outline::path(&tokens, 0).filter(|(path, at, next)| path == new && at.len() == new.len() && tokens[*next].tok == Tok::Eof);
        let dotted = view.site(target).is_some_and(|s| !s.kind.is_member());
        if whole.is_none() || new.split('.').any(|p| p == "_") || (!dotted && new.contains('.')) {
            let what = if dotted { "a name, or several with dots between them" } else { "a name without dots" };
            return because(format!("`{new}` is no name: expected {what} that is no keyword"));
        }
        let (file, place) = view.place(target);
        if file.names.text[place.clone()] == *new {
            return Ok(Vec::new());
        }
        let Some(own) = self.candidate(path, stop)? else { return because("the file is not open") };
        match view.binder(target) {
            Some(b) if !b.role.is_field() && !is_named_in_calls(&view, target) => {
                let root = view.root();
                let mut edits = Collected::default();
                edits.add(&root.canon, &root.names, b.at.clone(), new);
                for (at, _) in self.uses(&own, view.root, &[target], stop)? {
                    edits.add(&root.canon, &root.names, at, new);
                }
                let edits = edits.done();
                let compared = [Compared { before: self.engine.front(&own.loaded, false), root: own.root, loaded: own.loaded }];
                self.same_front(&compared, &edits, &mut Renaming::default(), new, stop)?;
                Ok(edits)
            }
            _ => self.rename_declared(&view, target, own, new, stop),
        }
    }

    /// [`Session::rename`] for what other files can name: a global, a constructor, an operation or a
    /// field.
    fn rename_declared(&mut self, view: &View, target: Target, own: Candidate, new: &str, stop: Stop) -> Result<Vec<FileEdits>, Refused> {
        let (file, place) = view.place(target);
        let old = file.names.text[place].to_string();
        let mut renaming = Renaming::default();
        // The names of all declarations that change, and what they are called then.
        let mut changes: Vec<(String, String)> = Vec::new();
        match (view.site(target), view.binder(target)) {
            (Some(s), _) if s.kind.is_member() => {
                let owner = s.name.rsplit_once('.').map_or("", |n| n.0);
                changes.push((s.name.clone(), format!("{owner}.{new}")));
                if s.kind == SiteKind::Constructor {
                    renaming.constructor = Some((old.clone(), new.to_string()));
                }
            }
            (Some(s), _) => changes.push((s.name.clone(), new.to_string())),
            (None, Some(b)) if b.role == Role::Parameter => {
                let taken = |s: usize| {
                    file.names.parameter(s, &old).is_some_and(|p| file.names.binders[p].at == b.at)
                        && file.names.parameter(s, new).is_some()
                };
                if (0..file.names.sites.len()).any(taken) {
                    return because(format!("there is a parameter `{new}` beside it"));
                }
            }
            (None, Some(field)) => {
                if file.names.binders.iter().any(|b| b.role == field.role && b.name == new) {
                    return because(format!("there is a field `{new}` beside it"));
                }
                renaming.field = Some((old.clone(), new.to_string()));
            }
            (None, None) => return because("there is no name here that can be changed"),
        }

        let own_root = own.root.clone();
        let mut declaring = HashSet::from([file.canon.clone()]);
        let mut fronts: HashMap<PathBuf, Vec<Front>> = HashMap::new();
        let mut own = Some(own);
        // What goes along can be declared in a file that other programs have.
        let (programs, compared, known) = loop {
            let own = match own.take() {
                Some(own) => Some(own),
                None => self.candidate(&own_root, stop)?,
            };
            let own = match own {
                Some(own) => own,
                None => return because("the file is not open"),
            };
            let words: Vec<String> = changes.iter().map(|c| last(&c.0)).chain([last(&old)]).map(str::to_string).collect();
            let reached = self.reached(own, &declaring, &words, true, stop)?;
            let known = known(&reached.programs, &mut renaming.twice);
            if let Some((name, new)) = changes.first() {
                if let Some(why) = known.get(name).and_then(|k| known_outside(name, new, k)) {
                    return because(why);
                }
            }
            if let Some(u) = reached.uncovered.first() {
                return because(format!("`{}` may use this name, and its program does not load: {}", u.file.display(), u.why));
            }
            let mut compared = Vec::new();
            for p in largest(&reached.programs) {
                if stop() {
                    return Err(Refused::Stopped);
                }
                let before = fronts.remove(&p.root).unwrap_or_else(|| self.engine.front(&p.loaded, false));
                compared.push(Compared { root: p.root.clone(), loaded: p.loaded.clone(), before });
            }
            let count = changes.len();
            together(&mut changes, &known, &reached.programs, &compared)?;
            let new_files: Vec<PathBuf> =
                changes[count..].iter().filter_map(|c| known.get(&c.0)).flat_map(|k| k.files.iter().cloned()).collect();
            let mut more = false;
            for f in new_files {
                more |= declaring.insert(f);
            }
            if !more {
                break (reached.programs, compared, known);
            }
            fronts.extend(compared.into_iter().map(|c| (c.root, c.before)));
        };

        for (old, new) in &changes {
            renaming.globals.insert(old.clone(), new.clone());
            // A type takes its constructors along, and what is derived; a service its operations.
            // What has a longer name is of another type: `T.other.eq` is not of `T`.
            let of_it = |n: &str| n.rsplit_once('.').is_some_and(|(owner, _)| owner == old);
            let owned = known.iter().filter(|(n, k)| of_it(n) && (k.kind.is_member() || matches!(k.kind, SiteKind::Derived { .. })));
            for (name, _) in owned {
                renaming.globals.entry(name.clone()).or_insert_with(|| format!("{new}{}", &name[old.len()..]));
            }
            renaming.globals.insert(format!("{old}{UNFOLD_SUFFIX}"), format!("{new}{UNFOLD_SUFFIX}"));
            // The type of what a function of C gives is declared with it, and no text has it.
            let results = format!("{old}.{RESULT}");
            let declared = || compared.iter().flat_map(|c| &c.before).flat_map(|f| &f.decls).any(|d| written(d.name()) == *results);
            if !known.contains_key(&results) && declared() {
                renaming.globals.insert(results.clone(), format!("{new}.{RESULT}"));
            }
        }
        if let Some(taken) = renaming.globals.values().find(|n| known.contains_key(*n) && !renaming.globals.contains_key(*n)) {
            return because(format!("`{taken}` is declared already"));
        }
        let after = |n: &str| renaming.globals.get(n).map_or(n, String::as_str).to_string();
        let names: BTreeSet<&str> = known.keys().map(String::as_str).collect();
        let new_names: Vec<(String, Form)> = known.iter().map(|(n, k)| (after(n), k.form())).collect();
        let moved: BTreeSet<_> = laws(&names).iter().map(|(l, of)| (after(l), after(of))).collect();
        if let Some((law, of)) = moved.symmetric_difference(&laws(&new_names.iter().map(|n| &*n.0).collect())).next() {
            return because(format!(
                "`auto` finds `{law}` as a law of `{of}` by its name, and the change would add or take away such a law"
            ));
        }
        let found = self.found_otherwise(&known, &new_names, &renaming);

        let edits = self.edits_of(&programs, view, target, &changes, &known, new, stop)?;
        drop(programs);
        let with =
            self.same_front(&compared, &edits, &mut renaming, new, stop).map_err(|e| match (e, found_by_front(&changes, &known)) {
                (Refused::Because(why), Some(found)) => Refused::Because(format!("{found}: {why}")),
                (e, _) => e,
            })?;
        if let Some(link) = found {
            self.same_results(&compared, &with, &link, &renaming, stop)?;
        }
        Ok(edits)
    }

    /// Something that is found by its name before the changes and not with them, or the other way
    /// round. `after` are the names with the changes.
    fn found_otherwise(&self, known: &Declared, after: &[(String, Form)], renaming: &Renaming) -> Option<Link> {
        let new = |n: &String| renaming.globals.get(n).unwrap_or(n).clone();
        let before = links(&known.iter().map(|(n, k)| (&**n, k.form())).collect(), &renaming.globals.keys().map(String::as_str).collect());
        let after = links(&after.iter().map(|(n, k)| (&**n, *k)).collect(), &renaming.globals.values().map(String::as_str).collect());
        let moved: BTreeSet<Link> = before.iter().map(|(by, parts)| (*by, parts.iter().map(new).collect())).collect();
        if let Some(lost) = before.iter().find(|(by, parts)| !after.contains(&(*by, parts.iter().map(new).collect()))) {
            return Some(lost.clone());
        }
        if let Some(found) = after.into_iter().find(|l| !moved.contains(l)) {
            return Some(found);
        }
        let host = self.engine.host();
        let modules: HashSet<&str> = host.modules().iter().map(|(file, _)| file.strip_suffix(".vow").unwrap_or(file)).collect();
        let library = |n: &&String| modules.contains(first(n)) || known.iter().any(|(k, of)| of.library && first(k) == first(n));
        let mut changed: Vec<&String> = renaming.globals.iter().flat_map(|(old, new)| [old, new]).collect();
        changed.sort();
        changed.into_iter().find(library).map(|n| (By::Library, vec![n.clone()]))
    }

    /// The places of the names that change, in all files.
    #[allow(clippy::too_many_arguments)]
    fn edits_of(
        &mut self,
        programs: &[Candidate],
        view: &View,
        target: Target,
        changes: &[(String, String)],
        known: &Declared,
        new: &str,
        stop: Stop,
    ) -> Result<Vec<FileEdits>, Refused> {
        let declaring = &view.place(target).0.canon;
        let mut edits = Collected::default();
        let mut done: HashSet<PathBuf> = HashSet::new();
        for (i, candidate) in programs.iter().enumerate() {
            let program = &candidate.view;
            // The declarations that change, in this program.
            let mut targets: Vec<(Target, &str)> = Vec::new();
            if let Target::Binder(_, b) = target {
                targets.extend(program.files.iter().position(|f| f.canon == *declaring).map(|there| (Target::Binder(there, b), new)));
            }
            for (old, now) in changes {
                let written = if known.get(old).is_some_and(|k| k.kind.is_member()) { last(now) } else { now };
                let sites = program.files.iter().enumerate().filter_map(|(f, v)| Some(Target::Site(f, v.names.declared_index(old)?)));
                targets.extend(sites.map(|t| (t, written)));
            }
            let files = if i == 0 { program.written() } else { program.root..program.root + 1 };
            for f in files.filter(|f| !program.files[*f].fixed) {
                let file = &program.files[f];
                if !done.insert(file.canon.clone()) {
                    continue;
                }
                for (target, now) in &targets {
                    if matches!(target, Target::Site(t, _) | Target::Binder(t, _) if *t == f) {
                        edits.add(&file.canon, &file.names, program.place(*target).1, now);
                    }
                    for (at, certain) in self.uses(candidate, f, &[*target], stop)? {
                        if !certain {
                            let line = file.names.text[..at.start].matches('\n').count() + 1;
                            let place = format!("line {line} of {}", file.canon.display());
                            return because(format!("it is not certain whether `{}` in {place} is this one", &file.names.text[at]));
                        }
                        edits.add(&file.canon, &file.names, at, now);
                    }
                }
            }
        }
        Ok(edits.done())
    }

    /// Refuses `edits` if the front end makes something else of the programs `compared` with them, but
    /// for the new names. The programs with the edits.
    fn same_front(
        &mut self,
        compared: &[Compared],
        edits: &[FileEdits],
        renaming: &mut Renaming,
        new: &str,
        stop: Stop,
    ) -> Result<Vec<Rc<Loaded>>, Refused> {
        let texts: HashMap<PathBuf, Rc<str>> = edits.iter().map(|f| (f.canon.clone(), Rc::from(f.apply()))).collect();
        let mut out = Vec::new();
        let mut done: HashSet<u32> = HashSet::new();
        for p in compared {
            if stop() {
                return Err(Refused::Stopped);
            }
            let Some(root) = p.loaded.root() else { return because("the program does not load") };
            let text = texts.get(&p.root).unwrap_or(&root.text).clone();
            let with = self.engine.read(&p.root.to_string_lossy(), &text, &texts);
            let after = self.engine.front(&with, false);
            if p.before.len() != after.len() {
                return because("the program does not load");
            }
            // The helpers of what is derived have the name of the type too.
            for (d, w) in p.before.iter().flat_map(|f| f.decls.iter().filter_map(|d| Some((d, derived_by(f, d)?)))) {
                let Some(now) = renaming.globals.get(&w.data).cloned() else { continue };
                for n in declared(d) {
                    let n = written(&n);
                    if let Some(rest) = n.strip_prefix(&w.data) {
                        renaming.globals.entry(n.to_string()).or_insert_with(|| format!("{now}{rest}"));
                    }
                }
            }
            // So have the functions of an instance, and those of its interface.
            for f in p.before.iter().flat_map(|f| &f.decls).flat_map(|d| d.fns()) {
                let after = |n: &str| renaming.globals.get(n).cloned().unwrap_or_else(|| n.to_string());
                let now = match (&f.member, f.name.strip_suffix(DEFAULT)) {
                    (Some(vow_core::MemberOf { of: Some(of), member }), _) => format!("{}.{}", after(of), after(member)),
                    (_, Some(m)) if renaming.globals.contains_key(m) => format!("{}{DEFAULT}", after(m)),
                    _ => continue,
                };
                if *now != *f.name {
                    renaming.globals.entry(f.name.to_string()).or_insert(now);
                }
            }
            for (a, b) in p.before.iter().zip(&after) {
                if done.insert(a.file) {
                    let canon = self.engine.path(a.file).unwrap_or(Path::new(""));
                    let changed = edits.iter().find(|e| e.canon == canon);
                    same_file(a, b, changed, renaming, new, canon)?;
                }
            }
            out.push(with);
        }
        Ok(out)
    }

    /// Refuses if the checkers make something else of the programs `with` the edits than of `compared`,
    /// but for the new names: `link` is found otherwise.
    fn same_results(
        &mut self,
        compared: &[Compared],
        with: &[Rc<Loaded>],
        link: &Link,
        renaming: &Renaming,
        stop: Stop,
    ) -> Result<(), Refused> {
        let refuse = |what: String| because(format!("{}: with the change {what}", told(link)));
        for (p, with) in compared.iter().zip(with) {
            let before = self.engine.results(&p.loaded, stop).ok_or(Refused::Stopped)?;
            let after = self.engine.results(with, stop).ok_or(Refused::Stopped)?;
            for a in &before {
                let place = self.engine.path(a.report.file).unwrap_or(Path::new("")).display().to_string();
                let Some(b) = after.iter().find(|b| b.report.file == a.report.file) else {
                    return refuse(format!("`{place}` does not load"));
                };
                if let Some(what) = other_result(&a.report, &b.report, renaming) {
                    return refuse(format!("{what}, in `{place}`"));
                }
            }
            if link.0 == By::Test {
                let codes = |f: &Front| f.diags.iter().map(|d| d.code).collect::<Vec<_>>();
                let (before, after) = (self.engine.front(&p.loaded, true), self.engine.front(with, true));
                if let Some((_, b)) = before.iter().zip(&after).find(|(a, b)| codes(a) != codes(b)) {
                    return refuse(match b.diags.first() {
                        Some(d) => format!("a test cannot run: {}", d.message),
                        None => "a test would run that does not now".to_string(),
                    });
                }
            }
        }
        Ok(())
    }
}

/// Whether calls can write the name of `target` before an argument: of a parameter of a declaration.
fn is_named_in_calls(view: &View, target: Target) -> bool {
    let Target::Binder(f, b) = target else { return false };
    let names = &view.files[f].names;
    let Binder { name, role: Role::Parameter, .. } = &names.binders[b] else { return false };
    (0..names.sites.len()).any(|s| names.parameter(s, name) == Some(b))
}

/// Those of `programs` that no other one has as a part. What a declaration means in one of the others it
/// means there too.
fn largest(programs: &[Candidate]) -> Vec<&Candidate> {
    let mut all: Vec<&Candidate> = programs.iter().collect();
    all.sort_by_key(|p| std::cmp::Reverse(p.view.files.len()));
    let mut covered: HashSet<&Path> = HashSet::new();
    all.retain(|p| {
        let own = !covered.contains(&*p.root);
        if own {
            covered.extend(p.view.files.iter().map(|f| &*f.canon));
        }
        own
    });
    all
}

fn owner(library: bool) -> &'static str {
    if library {
        "the standard library"
    } else {
        "a package that was fetched"
    }
}

/// Why `name` cannot get any other name.
fn fixed_name(name: &str, exported: bool) -> Option<String> {
    if name == "main" {
        return Some("a program starts at `main`: it cannot have another name".to_string());
    }
    exported.then(|| format!("`{name}` is exported: it is called from outside by this name"))
}

/// Why the declaration `old` cannot be called `new`, for who knows it outside of the program.
fn known_outside(old: &str, new: &str, known: &Known) -> Option<String> {
    let test = |n: &str| first(n) == "test";
    if let Some(why) = fixed_name(old, known.exported) {
        return Some(why);
    }
    if old.starts_with(vow_syntax::BENCH) {
        return Some("the name of a measurement is a text: change it there".to_string());
    }
    if new == "main" {
        return Some("a program starts at `main`: nothing else can get that name".to_string());
    }
    if test(old) != test(new) {
        let (which, what) = if test(old) { (old, "would be a test no longer") } else { (new, "would be a test") };
        return Some(format!("what is called `test.*` is run by `vow test`, and `{which}` {what}"));
    }
    match &known.package {
        Some(p) if first(old) == p && first(new) != p => {
            Some(format!("`{old}` belongs to package `{p}`: every name that it declares for others is `{p}` or starts with `{p}.`"))
        }
        _ => None,
    }
}

/// Adds to `changes` what goes along with them by its name: the laws of a function, what is written by
/// hand for a type, and the operations of a service with those of a module that provides it.
fn together(changes: &mut Vec<(String, String)>, known: &Declared, programs: &[Candidate], compared: &[Compared]) -> Result<(), Refused> {
    let provided: BTreeSet<&(String, String)> = programs.iter().flat_map(|p| p.view.files.iter().flat_map(|f| &f.names.provided)).collect();
    let forms: HashMap<&str, Form> = known.iter().map(|(n, k)| (&**n, k.form())).collect();
    let kind = |n: &str| forms.get(n).map(|f| f.kind);
    let mut i = 0;
    while let Some((old, new)) = changes.get(i).cloned() {
        i += 1;
        let Some(own) = kind(&old) else { continue };
        let now = |n: &str| changes.iter().find(|c| c.0 == n).map_or(n, |c| &*c.1).to_string();
        // Each with the sentence that says why.
        let mut more: Vec<(String, String, String)> = Vec::new();
        if !own.is_member() {
            for s in LAWS {
                more.push((format!("{old}{s}"), format!("{new}{s}"), format!("`auto` finds `{old}{s}` as a law of `{old}` by its name")));
            }
        }
        for link in links(&forms, &HashSet::from([&*old])) {
            let (By::Auto, [law, f, g]) = (link.0, link.1.as_slice()) else { continue };
            let decl = compared.iter().flat_map(|c| &c.before).flat_map(|f| &f.decls).find(|d| **d.name() == **law);
            if *law != old && decl.is_some_and(|d| is_law_of(d, f, g)) {
                more.push((law.clone(), format!("{}_{}", now(f), last(&now(g))), told(&link)));
            }
        }
        if own == SiteKind::Type {
            for (function, _) in DERIVE_WORDS.iter().flat_map(|w| derived(w)) {
                let of = format!("{old}.{function}");
                if kind(&of).is_some_and(|k| !matches!(k, SiteKind::Derived { .. } | SiteKind::Constructor)) {
                    more.push((of.clone(), format!("{new}.{function}"), format!("`{of}` is found by the name of its type")));
                }
            }
        }
        for (service, module) in &provided {
            let why = |op: &str| format!("`provide {service} = {module}` finds `{module}.{op}` by its name");
            if let Some(op) = old.strip_prefix(&format!("{service}.")).filter(|_| own == SiteKind::Operation) {
                more.push((format!("{module}.{op}"), format!("{module}.{}", last(&new)), why(op)));
            }
            let op = old.strip_prefix(&format!("{module}.")).filter(|op| kind(&format!("{service}.{op}")) == Some(SiteKind::Operation));
            if let Some(op) = op {
                if new.rsplit_once('.').is_none_or(|(m, _)| m != module) {
                    return because(format!("{}, so it can only become another `{module}.*`", why(op)));
                }
                more.push((format!("{service}.{op}"), format!("{service}.{}", last(&new)), why(op)));
            }
        }
        for (name, new, why) in more {
            let Some(k) = known.get(&name).filter(|_| name != new) else { continue };
            if let Some((_, other)) = changes.iter().find(|c| c.0 == name) {
                if *other != new {
                    return because(format!("{why}, and it would have to be both `{new}` and `{other}`"));
                }
                continue;
            }
            let no = if k.fixed { Some(format!("`{name}` belongs to {}", owner(k.library))) } else { known_outside(&name, &new, k) };
            if let Some(no) = no {
                return because(format!("{why}, so it would become `{new}`, but {no}"));
            }
            changes.push((name, new));
        }
    }
    Ok(())
}

/// What the front end finds by its name among what changes, and it alone: for a type somewhere else that derives
/// the same.
fn found_by_front(changes: &[(String, String)], known: &Declared) -> Option<String> {
    changes.iter().flat_map(|(old, new)| [old, new]).find_map(|name| {
        let (ty, function) = name.rsplit_once('.')?;
        known.get(ty).filter(|k| k.kind == SiteKind::Type)?;
        let word = DERIVE_WORDS.iter().find(|w| derived(w).iter().any(|(f, _)| *f == function))?;
        Some(format!("`derive ({word})` finds `{name}` by its name"))
    })
}

/// The word of a `derive` that stands for `d`, a declaration of `front`.
fn derived_by<'f>(front: &'f Front, d: &Decl) -> Option<&'f Derived> {
    front.derived.iter().find(|w| w.span == d.span())
}

/// Refuses if `after` is not `before` with the new names. `changed` are the changes in the file.
fn same_file(
    before: &Front,
    after: &Front,
    changed: Option<&FileEdits>,
    renaming: &Renaming,
    new: &str,
    file: &Path,
) -> Result<(), Refused> {
    let within = |d: &Decl, at: &Range<usize>| d.span().start as usize <= at.start && at.end <= d.span().end as usize;
    // The head of an interface or of an instance is part of no declaration that is checked.
    let in_head = |f: &FileEdits, at: &Range<usize>| {
        let is = |i: &&Item| matches!(i.kind, Kind::Interface | Kind::Instance) && i.span.start <= at.start && at.end <= i.span.end;
        let wrong = |i: &Item| before.diags.iter().any(|d| i.span.contains(&(d.span.start as usize)));
        f.names.items.iter().find(is).is_some_and(|i| !wrong(i))
    };
    for (f, at) in changed.iter().flat_map(|f| f.edits.iter().map(move |e| (f, &e.0))) {
        if !before.decls.iter().any(|d| within(d, at)) && !in_head(f, at) {
            return because("there is an error in a declaration that would change; the names in it are not certain");
        }
    }
    let told: Vec<&str> = before.diags.iter().map(|d| d.code).collect();
    let file = file.display();
    if let Some(d) = after.diags.iter().find(|d| !told.contains(&d.code)) {
        return because(format!("with the name `{new}` there is an error in `{file}`: {}", d.message));
    }
    let same = before.decls.len() == after.decls.len() && before.diags.len() == after.diags.len();
    let changed = before.decls.iter().zip(&after.decls).find(|(a, b)| !renaming.same(a, b, derived_by(before, a).is_some()));
    // Its names can come from those of constructors and fields.
    let made = changed.and_then(|(a, b)| {
        let word = derived_by(before, a).filter(|w| w.by.is_some())?;
        let other = a.names().zip(b.names()).find(|(a, b)| !renaming.global(a, b))?;
        Some(format!("`derive ({})` of `{}` would write `{}` instead of `{}`", word.word, word.data, written(other.1), written(other.0)))
    });
    if let Some(why) = made {
        return because(format!("with the name `{new}` {why}"));
    }
    match changed {
        Some((d, _)) => {
            because(format!("`{new}` means something else in `{}` in `{file}`, and the change would mix them up", written(d.name())))
        }
        None if !same => because(format!("with the name `{new}` what `{file}` declares would not be the same")),
        None => Ok(()),
    }
}

/// How `after`, what the checkers make of a file with new names, differs from `before`.
fn other_result(before: &Report, after: &Report, renaming: &Renaming) -> Option<String> {
    for (a, b) in before.decls.iter().zip(&after.decls) {
        let name = written(a.decl.name());
        let codes = |d: &[vow_core::Diag]| d.iter().map(|d| d.code).collect::<Vec<_>>();
        let (was, is) = (codes(&a.diags), codes(&b.diags));
        if was != is {
            let new = b.diags.iter().find(|d| !was.contains(&d.code));
            return Some(match new {
                Some(d) => format!("`{name}` is wrong: {}", d.message),
                None => format!("other things are wrong in `{name}`"),
            });
        }
        let derived = before.derived.iter().any(|w| w.span == a.decl.span());
        let same = match (&a.elab, &b.elab) {
            (Some(a), Some(b)) => renaming.same(a, b, derived),
            (None, None) => a.skipped == b.skipped,
            _ => false,
        };
        if !same {
            return Some(format!("`{name}` does something else"));
        }
    }
    (before.decls.len() != after.decls.len()).then(|| "other things are declared".to_string())
}
