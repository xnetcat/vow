//! Checking a program of which most is known: file by file, where a file that was checked before, with the same text
//! and after the same declarations, is not even parsed (`vow_cache::Units`).
//!
//! What is said about a program is the same as [`crate::check_loaded`] says. In what seldom happens, this gives up and
//! leaves it to that: when a file does not parse, when two files declare one name, when a unit turns out to be damaged
//! and when a file calls C and may not.
//!
//! The key of a unit ([`Known::key`]) covers all that parsing a file depends on: the text, the compiler, whether the file is
//! the library's or a package's, what its `vow.pkg` says about sums that do not fit, and what the files it imports add to the names (`vow_syntax::Globals::part`), directly or
//! by what they import. Names of other files do not count: they are not visible, and could only change what an error says.
//!
//! What a `derive` of the program makes depends on all of the file with its function and on what that imports. So a file with
//! such a word is parsed in every run, and what the function made belongs to its text. The function itself runs only if its
//! answer is not known (`crate::derives`), but it costs its steps in every run, so that a program has too many of them with a
//! cache if it has too many without.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::rc::Rc;

use vow_cache::{Cache, CachedEnv, Coming, Contents, Folder, Is, Unit, Units};
use vow_core::later::brings;
use vow_core::sha256::sha256;
use vow_core::{Decl, Name, Overflow, Span};
use vow_syntax::{derives_by_function, parse_file_expanding, Derived, Derives, Globals, ParseOptions, DERIVE_MODULE};

use crate::derives::Runner;
use crate::effects::{check_limits, made_by, Effects, MadeBy};
use crate::foreign::{assumed, undeclared, Assumed};
use crate::library_names::LIBRARY_NAMES;
use crate::load::Loaded;
use crate::remember::COMPILER;
use crate::statements::{Around, Said};
use crate::{
    assumption, compared, library_overflow, outside_package, point_inside, record_assumptions, Checked, Checking, PackageAssumptions,
    Source, STD_FILES, STD_PREFIX,
};

type Hash = [u8; 32];

/// A file of the program, the library's own two included.
struct File<'a> {
    number: u32,
    text: &'a str,
    /// It may have `builtin` declarations, and nobody but the compiler can change it.
    library: bool,
    package: Option<&'a crate::load::FilePackage>,
    /// What `+`, `-` and `*` do in it when a result may not be an `i64`.
    overflow: Overflow,
    /// Which of the files before it imports, by index. All see the first two.
    imports: Vec<usize>,
    root: bool,
    /// What stands for the text: its hash, or the name of a file of the library.
    text_hash: Hash,
    /// It sees `derive.Data`, so that it may have the function for a `derive`.
    sees_derive: bool,
    /// A `derive` of the program can be in it.
    derives: bool,
}

/// What is known of a file before anything is checked.
struct Known {
    key: Hash,
    /// The hash of what the file and those it imports add to the names.
    names: Hash,
    is: State,
}

enum State {
    /// The number of its unit, which may count.
    Unit(usize),
    Parsed(Vec<Decl>, Vec<Derived>),
}

/// The names that parsing knows, which are filled only as far as a file that is parsed needs them.
struct Names<'a> {
    files: &'a [File<'a>],
    globals: Globals,
    /// The files whose names are in `globals`.
    there: Vec<bool>,
}

fn hash(parts: &[&[u8]]) -> Hash {
    let mut b = Vec::new();
    for p in parts {
        b.extend_from_slice(&(p.len() as u64).to_le_bytes());
        b.extend_from_slice(p);
    }
    sha256(&b)
}

fn files(loaded: &Loaded) -> Vec<File<'_>> {
    let mut out: Vec<File> = Vec::new();
    for (i, (path, text)) in STD_FILES.iter().enumerate() {
        let text_hash = hash(&[b"library", path.as_bytes()]);
        let imports = (0..i).collect();
        out.push(File {
            number: i as u32,
            text,
            library: true,
            package: None,
            overflow: library_overflow(path),
            imports,
            root: false,
            text_hash,
            sees_derive: false,
            derives: false,
        });
    }
    let mut index: HashMap<u32, usize> = HashMap::new();
    // Those that see `derive.Data`.
    let mut sees: HashSet<usize> = HashSet::new();
    for number in &loaded.order {
        let Some(f) = loaded.file(*number) else { continue };
        index.insert(*number, out.len());
        let text_hash = if f.library { hash(&[b"library", f.path.as_bytes()]) } else { hash(&[b"text", f.text.as_bytes()]) };
        let imports: Vec<usize> = (0..STD_FILES.len()).chain(f.imports.iter().filter_map(|i| index.get(i).copied())).collect();
        if (f.library && f.path == DERIVE_MODULE) || imports.iter().any(|i| sees.contains(i)) {
            sees.insert(out.len());
        }
        let sees_derive = sees.contains(&out.len());
        let derives = sees_derive && derives_by_function(&f.text);
        let root = *number == loaded.first_file;
        let (library, package) = (f.library, f.package.as_ref());
        out.push(File {
            number: *number,
            text: &f.text,
            library,
            package,
            overflow: f.overflow(),
            imports,
            root,
            text_hash,
            sees_derive,
            derives,
        });
    }
    out
}

impl<'a> Names<'a> {
    fn new(files: &'a [File<'a>], runner: &Option<Rc<dyn Derives>>) -> Names<'a> {
        let mut globals = Globals::with_builtins();
        globals.run_derives_with(runner.clone());
        for f in files {
            globals.set_overflow(f.number, f.overflow);
        }
        Names { files, globals, there: vec![false; files.len()] }
    }

    /// All that the file `i` sees, itself left out, in the order of the program.
    fn seen_by(&self, i: usize) -> BTreeSet<usize> {
        let mut seen = BTreeSet::new();
        let mut todo = self.files[i].imports.clone();
        while let Some(j) = todo.pop() {
            if seen.insert(j) {
                todo.extend(&self.files[j].imports);
            }
        }
        seen
    }

    /// Parses the file `i`. `None` if there is something to say about it.
    fn parse(&mut self, i: usize, units: &dyn Fn(usize) -> Option<Vec<u8>>) -> Option<(Vec<Decl>, Vec<Derived>)> {
        let seen = self.seen_by(i);
        for j in &seen {
            if !self.there[*j] {
                match units(*j) {
                    Some(part) => {
                        let number = self.files[*j].number;
                        self.globals.add_part(number, &part)?;
                        if self.files[*j].sees_derive {
                            self.globals.sees(number, &self.visible(&self.seen_by(*j)));
                        }
                    }
                    None => drop(self.parse_alone(*j, &self.seen_by(*j))?),
                }
                self.there[*j] = true;
            }
        }
        if self.there[i] {
            self.globals.forget(self.files[i].number);
        }
        self.there[i] = true;
        self.parse_alone(i, &seen)
    }

    fn visible(&self, seen: &BTreeSet<usize>) -> HashSet<u32> {
        seen.iter().map(|j| self.files[*j].number).collect()
    }

    /// Parses the file `i`, which sees `seen`, all of which is there.
    fn parse_alone(&mut self, i: usize, seen: &BTreeSet<usize>) -> Option<(Vec<Decl>, Vec<Derived>)> {
        let f = &self.files[i];
        let visible = self.visible(seen);
        if i >= STD_FILES.len() {
            self.globals.reserve_prefix(STD_PREFIX);
            self.globals.reserve_names(LIBRARY_NAMES);
        }
        let options = ParseOptions { allow_builtin: f.library, visible: Some(&visible) };
        let (decls, derived) = parse_file_expanding(&mut self.globals, f.number, f.text, &options).ok()?;
        let outside = f.package.filter(|_| !f.root);
        let fits = outside.is_none_or(|p| decls.iter().flat_map(Decl::named).all(|(n, at)| outside_package(p, n, at).is_none()));
        fits.then_some((decls, derived))
    }
}

/// The axioms of the library that the declarations depend on, by name, for those that were checked now.
struct Laws<'a> {
    files: &'a [File<'a>],
    units: Rc<Units>,
    now: HashMap<Name, Rc<[Name]>>,
}

impl Laws<'_> {
    /// Those that `d` depends on, through the library. What it mentions of the user's files is for those to say.
    fn of(&mut self, d: &Decl, library: bool) -> Rc<[Name]> {
        let mut all: BTreeSet<Name> = BTreeSet::new();
        if library && matches!(d, Decl::Axiom(_)) {
            all.insert(d.name().clone());
        }
        for n in vow_kernel::deps(d) {
            if let Some(laws) = self.now.get(&n) {
                all.extend(laws.iter().cloned());
            } else if self.units.file_of(&n).is_some_and(|f| self.files.iter().any(|x| x.number == f && x.library)) {
                all.extend(self.units.laws_of(&n).into_iter().flatten().cloned());
            }
        }
        let all: Rc<[Name]> = all.into_iter().collect();
        if library {
            self.now.extend(brings(d).into_iter().map(|n| (n, all.clone())));
        }
        all
    }
}

/// What the checker will get for the declarations `decls` of the file `i`, of which `derive` made `derived`.
fn coming(i: usize, decls: &[Decl], derived: &[Derived], known: &[Known]) -> Vec<Coming> {
    // Those of the files before it, whose numbers go up.
    let units = known[..i].iter().filter_map(|k| if let State::Unit(u) = k.is { u.checked_add(1) } else { None }).max().unwrap_or(0);
    let from: HashMap<Span, &Derived> = derived.iter().map(|d| (d.span, d)).collect();
    decls.iter().map(|d| crate::coming(d, from.get(&d.span()).copied(), units)).collect()
}

/// Some of the user's declarations, in the order of the program.
enum Own {
    /// Checked now.
    Now(Vec<Decl>),
    /// Those of a unit, which most commands never look at.
    Kept(usize),
}

/// Checks `loaded` with the units in the cache directory `dir`, and keeps new ones there. An error when this cannot say what
/// there is to say: why. Nothing has been said then.
pub fn check(dir: &Path, loaded: &Loaded, recheck: bool) -> Result<Checked, String> {
    if !loaded.diags.is_empty() {
        return Err("a file is missing".into());
    }
    const NO_CACHE: &str = "there is no cache";
    const TWICE: &str = "two files declare one name";
    const NOT_PARSED: &str = "a file does not parse";
    let cache = crate::usable(Cache::open(dir)).ok_or(NO_CACHE)?;
    let folder = crate::usable(Folder::open(dir)).ok_or(NO_CACHE)?;
    let mut checker = if recheck { CachedEnv::with_recheck(Some(cache)) } else { CachedEnv::new(Some(cache)) };
    let files = files(loaded);
    checker.work_with(crate::processors::workers());
    let kept = checker.cache().cloned();
    let runner = files.iter().any(|f| f.derives).then(|| Runner::of(loaded, || kept)).flatten();
    let mut names = Names::new(&files, &runner);
    let mut made_here = MadeBy::new();
    let mut checking = Checking::default();

    // What is known, and the names of what is not.
    let by_checkers = checker.unit_key();
    let mut known: Vec<Known> = Vec::new();
    let mut units: Vec<Unit> = Vec::new();
    for (i, f) in files.iter().enumerate() {
        let before: Vec<u8> = f.imports.iter().flat_map(|j| known[*j].names).collect();
        let package = f.package.map_or(String::new(), |p| format!("{} {}", p.dependency, p.name));
        let kind = [u8::from(f.library), u8::from(f.root), u8::from(f.package.is_some()), f.overflow as u8];
        let mut parsed = None;
        let mut text = f.text_hash;
        if f.derives {
            let (decls, derived) = names.parse(i, &|j| part_of(&known, &units, j)).ok_or(NOT_PARSED)?;
            made_here.extend(made_by(&derived));
            let made: Vec<&[u8]> =
                derived.iter().flat_map(Derived::all).flat_map(|d| [&d.data, &d.word, &d.text]).map(|s| s.as_bytes()).collect();
            text = hash(&[&text, &hash(&made)]);
            parsed = Some((decls, derived));
        }
        let key = hash(&[by_checkers.as_bytes(), COMPILER.as_bytes(), &kind, package.as_bytes(), &text, &before]);
        let (part, is) = match folder.get(&key, f.number) {
            Some(unit) => {
                checking.derived(parsed.map_or(Vec::new(), |(_, derived)| derived));
                units.push(unit);
                (units[units.len() - 1].part.clone(), State::Unit(units.len() - 1))
            }
            None => {
                let part = |j: usize| part_of(&known, &units, j);
                let (decls, derived) = parsed.or_else(|| names.parse(i, &part)).ok_or(NOT_PARSED)?;
                (names.globals.part(f.number), State::Parsed(decls, derived))
            }
        };
        let own = part.map_or(text, |p| sha256(&p));
        known.push(Known { key, names: hash(&[&own, &before]), is });
    }
    let units = Rc::new(Units::new(units).ok_or(TWICE)?);
    if clash(&files, &known, &units, &names.globals) {
        return Err(TWICE.into());
    }
    if !checker.start_with(&units) {
        return Err("the checkers cannot start with something".into());
    }

    // The units of the files that are checked now.
    let mut fresh: Vec<Option<Unit>> = files.iter().map(|_| None).collect();
    let mut taken = vec![None; files.len()];
    let mut packages: BTreeMap<String, PackageAssumptions> = BTreeMap::new();
    let mut foreign = Vec::new();
    let mut own: Vec<Own> = Vec::new();
    let mut laws = Laws { files: &files, units: units.clone(), now: HashMap::new() };
    let (mut axioms, mut library_axioms, mut used) = (Vec::new(), Vec::new(), HashSet::new());
    for i in 0..files.len() {
        let f = &files[i];
        let dependency = f.package.filter(|p| p.dependency);
        let its_axioms: &mut Vec<Name> = if f.library { &mut library_axioms } else { &mut axioms };
        if let State::Unit(u) = known[i].is {
            let unit = units.unit(u);
            if checker.take_unit(u) {
                taken[i] = Some(u);
                checking.declarations += unit.declarations();
                its_axioms.extend(unit.those(Is::Axiom).cloned());
                // Those of the library too: its windows call C.
                let of_c: Vec<Decl> = unit.those(Is::OfC).filter_map(|n| checker.env().decl(n)).cloned().collect();
                foreign.extend(calls_c(loaded, f.number, &of_c)?);
                if !f.library {
                    used.extend(unit.laws().cloned());
                    checking.made.extend(unit.derived().cloned());
                    own.push(Own::Now(std::mem::take(&mut checking.user_decls)));
                    own.push(Own::Kept(u));
                }
                if let Some(p) = dependency {
                    record_assumptions(&mut packages, &p.name, unit.those(Is::Axiom).map(|n| (true, n)));
                    record_assumptions(&mut packages, &p.name, unit.those(Is::Extern).map(|n| (false, n)));
                }
                continue;
            }
            // Something that it depends on has another meaning now. The text says the same as before.
            let part = |j: usize| part_of(&known, units.all(), j);
            let (decls, derived) = names.parse(i, &part).ok_or(NOT_PARSED)?;
            known[i].is = State::Parsed(decls, derived);
        }
        let State::Parsed(decls, derived) = std::mem::replace(&mut known[i].is, State::Unit(usize::MAX)) else { continue };
        if let Some(p) = dependency {
            record_assumptions(&mut packages, &p.name, decls.iter().filter_map(assumption));
        }
        foreign.extend(calls_c(loaded, f.number, &decls)?);
        let before = checker.before_file(&decls);
        if !checker.expects() {
            // This file, and those behind it that will be checked too.
            let of = |j: usize| match &known[j].is {
                State::Parsed(decls, derived) => coming(j, decls, derived, &known),
                State::Unit(_) => Vec::new(),
            };
            let mut all = coming(i, &decls, &derived, &known);
            all.extend((i + 1..files.len()).flat_map(of));
            checker.expect(all);
        }
        checking.derived(derived);
        checking.members.extend(decls.iter().flat_map(Decl::names).filter_map(|n| {
            let note = names.globals.member_note(n)?;
            Some((n.to_string(), Some(note.to_string())))
        }));
        let size = decls.len();
        let mut checked = Vec::with_capacity(size);
        for decl in decls {
            let elab = checking.check(&mut checker, !f.library, &decl);
            let its_laws = laws.of(elab.as_ref().unwrap_or(&decl), f.library);
            if !f.library {
                used.extend(its_laws.iter().cloned());
            }
            if let Some(elab) = elab {
                if matches!(elab, Decl::Axiom(_)) {
                    its_axioms.push(elab.name().clone());
                }
                checked.push((decl, elab, its_laws));
            }
        }
        if checked.len() == size && units.damaged().is_none() {
            let brought: HashSet<Name> = checked.iter().flat_map(|(_, e, _)| brings(e)).collect();
            let taken = names.globals.declared_in(f.number).filter(|n| !brought.contains(*n)).map(Name::from).collect();
            let constants = names.globals.constants_of(f.number).into_iter().map(Name::from).collect();
            let part = names.globals.part(f.number);
            let contents = Contents { file: f.number, part, taken, constants, derived: &checking.made, decls: &checked };
            if let Some(unit) = checker.unit(&known[i].key, contents, before) {
                folder.put(&known[i].key, &unit);
                fresh[i] = Unit::read(unit, &known[i].key, f.number);
            }
        }
    }
    let Checking { mut diags, declarations, user_decls, made, from: derived, .. } = checking;
    if diags.is_empty() {
        diags.extend(crate::not_all_checked(&checker, declarations));
    }
    let mut sources: Vec<Source> = STD_FILES.iter().map(|(path, text)| Source { path: path.to_string(), text: text.to_string() }).collect();
    sources.extend(loaded.files.iter().map(|f| Source { path: f.path.clone(), text: f.text.clone() }));
    let mut said = Said::default();
    if diags.is_empty() && recheck {
        const NOT_COMPARED: &str = "a file is not known to say what was checked";
        let of = |(i, f): (usize, &File)| {
            let unit = fresh[i].as_ref().or_else(|| taken[i].map(|u| units.unit(u)))?;
            let imports = names.seen_by(i).into_iter().map(|j| files[j].number).collect();
            let around = Around { overflow: f.overflow, imports };
            Some(compared::Checked { number: f.number, user: !f.library, unit, parsed: fresh[i].is_some() || f.derives, around })
        };
        let all = files.iter().enumerate().map(of);
        let all: Vec<compared::Checked> = all.collect::<Option<_>>().ok_or(NOT_COMPARED)?;
        // With names of its own: here all files are parsed, and one of the library would be told that its names are taken.
        let part = |j: usize| units.unit(taken[j]?).part.clone();
        let parse = |i: usize| {
            let (_, derived) = Names::new(&files, &runner).parse(i, &part)?;
            compared::made(derived.iter()).into_values().next().or(Some(Vec::new()))
        };
        let derived = compared::made(derived.values());
        said = compared::compare(dir, &sources, &all, &units, checker.env(), derived, parse).ok_or(NOT_COMPARED)?;
    }
    point_inside(&mut diags, &sources);
    let own_files: HashSet<u32> = files.iter().filter(|f| !f.library).map(|f| f.number).collect();
    if diags.is_empty() {
        diags.extend(crate::check_whole(checker.env(), &own_files, &loaded.packages(), loaded.is_window()));
    }
    let replaced = if diags.is_empty() { vow_lower::replacements(checker.env(), &loaded.packages()) } else { Vec::new() };
    if let Some(d) = units.damaged() {
        folder.forget(&d.unit);
        return Err(format!("what is kept of `{}` is damaged", d.name));
    }
    own.push(Own::Now(user_decls));
    let all = move || {
        let one = |part| match part {
            Own::Now(decls) => decls,
            Own::Kept(u) => units.decls_of(u).map(Rc::unwrap_or_clone).collect(),
        };
        own.into_iter().flat_map(one).collect()
    };
    let text = |names: Vec<Name>| names.iter().map(|n| n.to_string()).collect::<Vec<_>>();
    library_axioms.retain(|a| used.contains(a));
    let mut checked = Checked {
        checker: Box::new(checker),
        sources,
        diags,
        declarations,
        axioms: text(axioms),
        laws: text(library_axioms),
        user_decls: crate::UserDecls::new(Box::new(all)),
        own_files,
        packages: packages.into_values().collect(),
        replaced,
        derived: made,
        made_by: made_here,
        foreign,
        libraries: loaded.ffi.clone(),
        code: None,
        said,
    };
    // What is reached is read from the units, and what is damaged there [`damaged`] says.
    if checked.ok() {
        checked.diags = check_limits(&Effects::new(&checked, loaded));
        // As in `check_loaded`.
        if !checked.ok() {
            checked.replaced.clear();
        }
    }
    Ok(checked)
}

/// The functions of C among `decls`, of the file `number`. Whether it may have any is in the manifest, which no unit knows.
fn calls_c(loaded: &Loaded, number: u32, decls: &[Decl]) -> Result<Vec<Assumed>, String> {
    let Some(f) = loaded.file(number) else { return Ok(Vec::new()) };
    let calls = assumed(f, decls);
    match calls.first().and_then(|c| undeclared(f, c, &loaded.ffi)) {
        Some(d) => Err(d.message),
        None => Ok(calls),
    }
}

/// Whether something that `checked` needed later, as for its code, was damaged. Then it is worth nothing, and the unit with
/// it is removed.
pub fn damaged(dir: &Path, checked: &Checked) -> bool {
    let Some(d) = checked.checker.damaged() else { return false };
    if let Ok(folder) = Folder::open(dir) {
        folder.forget(&d.unit);
    }
    true
}

/// What the file `j` adds to the names, if its unit says it.
fn part_of<U: std::borrow::Borrow<Unit>>(known: &[Known], units: &[U], j: usize) -> Option<Vec<u8>> {
    match known.get(j)?.is {
        State::Unit(u) => units.get(u)?.borrow().part.clone(),
        State::Parsed(..) => None,
    }
}

/// Whether two files declare one name, or constants that are in each other's way.
fn clash(files: &[File], known: &[Known], units: &Units, globals: &Globals) -> bool {
    let mut seen: HashSet<Name> = HashSet::new();
    let mut constants: Vec<Name> = Vec::new();
    for (f, k) in files.iter().zip(known) {
        match &k.is {
            State::Unit(u) => {
                let unit = units.unit(*u);
                if unit.taken.iter().any(|n| units.has(n) || !seen.insert(n.clone())) {
                    return true;
                }
                constants.extend(unit.constants.iter().cloned());
            }
            State::Parsed(decls, _) => {
                let own: HashSet<Name> = decls.iter().flat_map(brings).chain(globals.declared_in(f.number).map(Name::from)).collect();
                if own.into_iter().any(|n| units.has(&n) || !seen.insert(n)) {
                    return true;
                }
                constants.extend(globals.constants_of(f.number).into_iter().map(Name::from));
            }
        }
    }
    Globals::constants_overlap(constants.iter().map(|n| &**n))
}
