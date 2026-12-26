//! Names of a program that a module of the library has too, where no file of the program imports that module: `path.join` in a
//! program that imports only `std/fs.vow`, which imports `std/path.vow` for itself (docs/LANGUAGE.md 4.1).
//!
//! In a core term each global has one name. So such a declaration is called `path%own.join` there, which no text can say, and
//! what is declared under it is, too: `T%own.eq`. While a file is parsed that sees the declaration, [`Globals`] has it under the
//! name that the file writes, and the library's under another one that nothing looks up. All that a file writes, and all that is
//! said about it, has the names of the text.
//!
//! The function that an instance stands for has two names in its own, that of the type and that of the member, and each of them has the
//! mark if it is kept apart: `Seat%own.std.Ord.le`, `i64.path%own.Rank.le`. The checkers put it together in the same way.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_core::shown::{marked, OWN};
use vow_core::Name;

use crate::{lexer, parser, resolve, Globals};

/// What stands in the name of a declaration of the library that the file being parsed has one of its own for.
const COVERED: &str = "%covered";

/// The names of the program that a file sees and that are kept apart from those of the library.
pub type Apart = Rc<HashSet<String>>;

/// A file of a program, for [`apart`].
#[derive(Clone, Copy, Debug)]
pub struct ProgramFile<'a> {
    pub number: u32,
    pub text: &'a str,
    pub path: &'a str,
    /// Whether it is a module of the library. Its path ends like that of its import, as `fs.vow` or `crypto/hmac.vow`.
    pub library: bool,
    /// The files that it imports itself.
    pub imports: &'a [u32],
}

/// Whether `inner` is `outer` or declared under it.
fn is_under(inner: &str, outer: &str) -> bool {
    inner.strip_prefix(outer).is_some_and(|r| r.is_empty() || r.starts_with('.'))
}

fn first(name: &str) -> &str {
    name.split('.').next().unwrap_or(name)
}

/// The names that `text` declares, without those that a `derive` makes.
fn declared(text: &str) -> Vec<String> {
    let mut diags = Vec::new();
    let tokens = lexer::lex(0, text, &mut diags);
    parser::parse(&tokens, &mut diags).iter().flat_map(resolve::declared).collect()
}

/// Whether `text` has `word` with nothing of a name around it.
fn has_word(text: &str, word: &str) -> bool {
    let in_name = |b: Option<&u8>| b.is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
    let bytes = text.as_bytes();
    text.match_indices(word).any(|(i, _)| !in_name(i.checked_sub(1).and_then(|n| bytes.get(n))) && !in_name(bytes.get(i + word.len())))
}

/// For each file of the program that sees such names, which they are. A name that a file declares is one if a loaded module of the
/// library has it, and neither the file nor one that sees it imports the module; and so are then all names of the program with its
/// first part. The modules that every program has are not among `files`.
pub fn apart(files: &[ProgramFile]) -> HashMap<u32, Apart> {
    let by_number: HashMap<u32, &ProgramFile> = files.iter().map(|f| (f.number, f)).collect();
    let sees = |from: &ProgramFile| {
        let (mut seen, mut todo) = (HashSet::from([from.number]), vec![from.number]);
        while let Some(f) = todo.pop() {
            for i in by_number.get(&f).map_or(&[][..], |f| f.imports) {
                if seen.insert(*i) {
                    todo.push(*i);
                }
            }
        }
        seen
    };
    let own: Vec<&ProgramFile> = files.iter().filter(|f| !f.library).collect();
    // A module declares only names under its own, or under that of its directory.
    let modules: Vec<_> = files.iter().filter(|f| f.library).map(|f| (f, f.path.trim_end_matches(".vow").split('/'))).collect();
    let maybe = |f: &ProgramFile| -> Vec<&ProgramFile> {
        modules.iter().filter(|(_, words)| words.clone().any(|w| has_word(f.text, w))).map(|(m, _)| *m).collect()
    };
    let maybe: Vec<(&ProgramFile, Vec<&ProgramFile>)> = own.iter().map(|f| (*f, maybe(f))).collect();
    if maybe.iter().all(|(f, modules)| modules.iter().all(|m| f.imports.contains(&m.number))) {
        return HashMap::new();
    }
    let seen: Vec<(&ProgramFile, HashSet<u32>)> = own.iter().map(|f| (*f, sees(f))).collect();
    let mut found: Vec<(u32, String)> = Vec::new();
    let mut of_modules: HashMap<u32, HashSet<String>> = HashMap::new();
    for (f, mut hidden) in maybe {
        hidden.retain(|m| !seen.iter().any(|(by, seen)| seen.contains(&f.number) && by.imports.contains(&m.number)));
        if hidden.is_empty() {
            continue;
        }
        for name in declared(f.text) {
            let mut clashes =
                |m: &ProgramFile| of_modules.entry(m.number).or_insert_with(|| declared(m.text).into_iter().collect()).contains(&name);
            if hidden.iter().any(|m| clashes(m)) {
                found.push((f.number, name));
            }
        }
    }
    if found.is_empty() {
        return HashMap::new();
    }
    // The checkers find some laws by their names: that of `path.len` for `path.name` is `path.len_name`. So all that the program
    // declares with the same first part goes along.
    let firsts: HashSet<String> = found.iter().map(|(_, n)| first(n).to_string()).collect();
    for f in &own {
        let under = declared(f.text).into_iter().filter(|n| firsts.contains(first(n)));
        let more: Vec<_> = under.map(|n| (f.number, n)).collect();
        found.extend(more);
    }
    let all = seen.iter().map(|(f, seen)| {
        let names: HashSet<String> = found.iter().filter(|(by, _)| seen.contains(by)).map(|(_, n)| n.clone()).collect();
        (f.number, Rc::new(names))
    });
    all.filter(|(_, names)| !names.is_empty()).collect()
}

/// Whether `name` is one of `apart`, or under one.
fn is_apart(apart: &HashSet<String>, name: &str) -> bool {
    ends(name).any(|i| apart.contains(&name[..i]))
}

/// Where the names end under which `name` stands, the shortest first, and its own.
fn ends(name: &str) -> impl Iterator<Item = usize> + '_ {
    name.match_indices('.').map(|(i, _)| i).chain([name.len()])
}

/// Whether no file writes `name`: it is that of a global that another one covers.
pub(crate) fn is_marked(name: &str) -> bool {
    name.contains(OWN) || name.contains(COVERED)
}

impl Globals {
    /// The name in core terms of a declaration of the file being parsed.
    pub(crate) fn own_name(&self, name: &str) -> Name {
        match self.is_apart(name) {
            true => self.marked_own(name).into(),
            false => name.into(),
        }
    }

    /// `name`, which is kept apart, with the mark.
    fn marked_own(&self, name: &str) -> String {
        match self.instance_function(name) {
            Some((of, member)) => format!("{}.{}{}", self.own_name(of), self.own_name(member), &name[of.len() + 1 + member.len()..]),
            None => marked(name, OWN),
        }
    }

    /// The type and the member of the function of an instance that `name` is, or is declared under.
    fn instance_function(&self, name: &str) -> Option<(&str, &str)> {
        let (of, member) = ends(name).find_map(|i| self.instance_functions.get(&name[..i]))?;
        Some((of, member))
    }

    /// Remembers that the function `name` is `member` of `of`.
    pub(crate) fn insert_instance_function(&mut self, name: String, of: &str, member: &str) {
        self.instance_functions.insert(name, (of.into(), member.into()));
    }

    /// The name in core terms of what the file being parsed calls `name`. `%.NAME` is that name already.
    pub(crate) fn core_name<'n>(&self, name: &'n str) -> Cow<'n, str> {
        if let Some(core) = name.strip_prefix("%.") {
            return core.into();
        }
        match (self.is_apart(name), self.is_library(name)) {
            (true, false) => return self.marked_own(name).into(),
            (true, true) => self.meant.borrow_mut().insert(name.to_string()),
            (false, _) => false,
        };
        name.into()
    }

    fn is_apart(&self, name: &str) -> bool {
        self.apart.as_deref().is_some_and(|a| self.is_apart_in(a, name))
    }

    fn is_apart_in(&self, apart: &HashSet<String>, name: &str) -> bool {
        is_apart(apart, name) || self.instance_function(name).is_some_and(|(_, member)| is_apart(apart, member))
    }

    /// Whether what the file being parsed calls `name` is a declaration of the library.
    fn is_library(&self, name: &str) -> bool {
        matches!(self.map.get(name), Some((_, f)) if f.is_none_or(|f| self.library.contains(&f)))
    }

    /// Whether the file being parsed may declare `name` although a module of the library does. A `derive` declares names that
    /// [`Globals::enter`] does not know of; then nothing above may have meant that of the library.
    pub(crate) fn may_cover(&self, name: &str) -> bool {
        self.is_apart(name) && self.is_library(name) && !self.meant.borrow().contains(name)
    }

    /// `name` of the library and what is declared under it: its constructors, what a `derive` makes, the law of a function that
    /// calls itself. They are its own, so they go where it goes.
    fn all_of(&self, name: &str) -> Vec<String> {
        self.map.keys().filter(|n| is_under(n, name) && self.is_library(n)).cloned().collect()
    }

    /// Under which name [`Globals`] has the global that core terms call `name`, while a file is parsed.
    pub(crate) fn name_here<'n>(&self, name: &'n str) -> Cow<'n, str> {
        match name.contains(OWN) {
            true => {
                let written = name.replace(OWN, "");
                match self.is_apart(&written) {
                    true => written.into(),
                    false => name.into(),
                }
            }
            false if self.apart.is_some() => {
                let covered = marked(name, COVERED);
                match self.map.contains_key(&covered) {
                    true => covered.into(),
                    false => name.into(),
                }
            }
            false => name.into(),
        }
    }

    /// Under which name [`Globals`] has what a text calls `name`, or `%.NAME`.
    pub(crate) fn absolute_here<'n>(&self, name: &'n str) -> Cow<'n, str> {
        name.strip_prefix("%.").map_or(name.into(), |core| self.name_here(core))
    }

    /// `name`, a parameter `T.Ord.le` that stands for a member of an interface, with the name of the member in core terms.
    pub(crate) fn core_given<'n>(&self, name: &'n str) -> Cow<'n, str> {
        match name.split_once('.').filter(|_| self.apart.is_some() && crate::interfaces::is_given(name)) {
            Some((of, member)) => format!("{of}.{}", self.core_name(member)).into(),
            None => name.into(),
        }
    }

    /// From now on, these names are kept apart from those of the library: what [`apart`] says of the files of the program.
    pub fn keep_apart(&mut self, names: HashMap<u32, Apart>) {
        self.kept_apart = names;
    }

    /// Starts to parse `file`. [`Globals::leave`] ends it.
    pub(crate) fn enter(&mut self, file: u32) {
        self.apart = self.kept_apart.get(&file).cloned();
        let Some(apart) = self.apart.clone() else { return };
        self.meant.borrow_mut().clear();
        let mut covered: Vec<String> = apart.iter().filter(|n| self.is_library(n)).flat_map(|n| self.all_of(n)).collect();
        let mut own = Vec::new();
        for core in self.map.keys().filter(|n| n.contains(OWN)) {
            let here = self.name_here(core).into_owned();
            if here != *core {
                covered.extend(self.is_library(&here).then(|| self.all_of(&here)).into_iter().flatten());
                own.push((core.clone(), here));
            }
        }
        covered.sort_unstable();
        covered.dedup();
        self.rename(covered.into_iter().map(|n| (n.clone(), marked(&n, COVERED))).collect());
        self.rename(own);
    }

    /// Makes room for a declaration `name` of the file being parsed.
    pub(crate) fn cover(&mut self, name: &str) {
        if self.may_cover(name) {
            self.rename(self.all_of(name).into_iter().map(|n| (n.clone(), marked(&n, COVERED))).collect());
        }
    }

    pub(crate) fn leave(&mut self) {
        if self.apart.is_none() {
            return;
        }
        let own = self.map.keys().filter(|n| !n.contains('%') && self.is_apart(n) && !self.is_library(n));
        self.rename(own.map(|n| (n.clone(), self.marked_own(n))).collect());
        let covered = self.map.keys().filter_map(|n| Some((n.clone(), n.split_once(COVERED)?)));
        self.rename(covered.map(|(n, (of, rest))| (n.clone(), format!("{of}{rest}"))).collect());
        self.apart = None;
    }

    /// The name in core terms of what `file` calls `name`, when no file is being parsed.
    pub fn core_name_in(&self, name: &str, file: u32) -> String {
        let Some(apart) = self.kept_apart.get(&file).filter(|a| self.is_apart_in(a, name)) else { return name.to_string() };
        let mark = |n: &str| if is_apart(apart, n) { marked(n, OWN) } else { n.to_string() };
        let own = match self.instance_function(name) {
            Some((of, member)) => format!("{}.{}{}", mark(of), mark(member), &name[of.len() + 1 + member.len()..]),
            None => mark(name),
        };
        if self.map.contains_key(&own) {
            own
        } else {
            name.to_string()
        }
    }

    /// The file that declares what `file` calls `name`.
    pub fn file_of_in(&self, name: &str, file: u32) -> Option<u32> {
        self.file_of(&self.core_name_in(name, file))
    }

    /// Gives globals other names: the old one and the new one of each.
    fn rename(&mut self, changed: Vec<(String, String)>) {
        fn table<T>(all: &mut HashMap<String, T>, changed: &[(String, String)]) {
            // All are out before the first one is in, for one can get the name that another one had.
            let out: Vec<_> = changed.iter().filter_map(|(old, new)| Some((new.clone(), all.remove(old)?))).collect();
            all.extend(out);
        }
        table(&mut self.map, &changed);
        table(&mut self.implied, &changed);
        table(&mut self.names, &changed);
        table(&mut self.types, &changed);
        table(&mut self.services, &changed);
        table(&mut self.operations, &changed);
        table(&mut self.needs, &changed);
        table(&mut self.foreign, &changed);
        table(&mut self.bounds, &changed);
        table(&mut self.members, &changed);
        let types: HashMap<&String, &String> = changed.iter().map(|(old, new)| (old, new)).collect();
        let instances = std::mem::take(&mut self.instances);
        let new = |(interface, of): (String, String)| (interface, types.get(&of).map_or(of, |new| new.to_string()));
        self.instances = instances.into_iter().map(|(key, d)| (new(key), d)).collect();
        let out: Vec<_> = changed.iter().filter(|(old, _)| self.constants.remove(old)).map(|(_, new)| new.clone()).collect();
        self.constants.extend(out);
    }
}
