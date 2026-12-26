//! The declarations of a program in the names that one of its files has for them.
//!
//! A program can declare a name that a module of the library has too, if it does not import the module (docs/LANGUAGE.md 4.1).
//! Such a declaration is `path%own.join` in the core terms ([`OWN`]). In a file that sees it, `path.join` is this one, and that
//! of the library has no name there; in all others `path.join` is that of the library. What a file sees is known from its imports,
//! and which declarations there are from what was checked, so that nothing here depends on what the front end took a name for.

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use vow_core::builtins::UNFOLD_SUFFIX;
use vow_core::rename::Rename;
use vow_core::shown::{marked, OWN};
use vow_core::{Decl, Name, Span};

use crate::statement::Statements;

/// What stands in a name that a file cannot say. No name in a text has a `%`.
const COVERED: &str = "%covered";

/// The text of a file, and what `derive` writes in it at the place of each word.
pub struct Text<'s> {
    pub file: u32,
    pub text: &'s str,
    pub derived: Vec<(Span, &'s str)>,
}

/// The checked declarations of a program that has names of its own beside those of the library.
pub struct Views<'d> {
    decls: Vec<&'d Decl>,
    /// By the name of each declaration, its file.
    files: HashMap<&'d str, u32>,
    /// The files of the library.
    library: &'d dyn Fn(u32) -> bool,
}

/// Those of them, in their names in core terms, that a file sees.
pub type Seen = BTreeSet<String>;

impl<'d> Views<'d> {
    /// `None` if there are no such names.
    pub fn new(decls: Vec<&'d Decl>, library: &'d dyn Fn(u32) -> bool) -> Option<Views<'d>> {
        let files: HashMap<&str, u32> = decls.iter().flat_map(|d| d.named()).map(|(n, span)| (&**n, span.file)).collect();
        files.keys().any(|n| n.contains(OWN)).then_some(Views { decls, files, library })
    }

    /// The names that a file sees which sees the files `sees`, itself among them.
    pub fn seen(&self, sees: &dyn Fn(u32) -> bool) -> Seen {
        self.files.iter().filter(|(n, f)| n.contains(OWN) && sees(**f)).map(|(n, _)| n.to_string()).collect()
    }

    /// What a file that sees `seen` calls the global `name`, if that is another name.
    fn name(&self, seen: &Seen, name: &str) -> Option<Name> {
        let ends = |n: &str| n.match_indices('.').map(|(i, _)| i).chain([n.len()]).collect::<Vec<_>>();
        if name.contains(OWN) {
            // A constructor or a law goes with its declaration.
            return ends(name).into_iter().any(|i| seen.contains(&name[..i])).then(|| name.replace(OWN, "").into());
        }
        let covered = |i: usize| self.files.contains_key(&name[..i]) && seen.contains(&marked(&name[..i], OWN));
        ends(name).into_iter().any(covered).then(|| marked(name, COVERED).into())
    }

    /// All declarations as a file that sees `seen` calls them, by their names there and those of what is declared with them:
    /// constructors, the members of a group, and the law of each function that counts down.
    pub fn declared(&self, seen: &Seen) -> HashMap<String, Rc<Decl>> {
        let new = |n: &str| self.name(seen, n);
        let mut rename = Rename::new(&new);
        let mut all = HashMap::new();
        for d in &self.decls {
            let d = Rc::new(rename.decl(d));
            let mut names: Vec<String> = d.names().map(|n| n.to_string()).collect();
            names.extend(d.fns().filter(|f| f.has_unfold()).map(|f| format!("{}{UNFOLD_SUFFIX}", f.name)));
            if let Decl::Data(data) = &*d {
                names.extend(data.ctors.iter().map(|c| format!("{}.{}", d.name(), c.name)));
            }
            for name in names {
                all.insert(name, d.clone());
            }
        }
        all
    }

    /// The statements of `files` as a file that sees `seen` can mean them.
    pub fn statements<'s>(&self, seen: &Seen, files: &[Text<'s>]) -> Statements<'s> {
        let read = |library: bool| {
            let mut all = Statements::default();
            for f in files.iter().filter(|f| (self.library)(f.file) == library) {
                all.read(f.file, f.text);
                f.derived.iter().for_each(|(span, text)| all.read_derived(*span, text));
            }
            all
        };
        let mut all = read(true);
        all.cover(read(false), &|name| match self.own(name) {
            Some(core) => seen.contains(core).then_some(true),
            None => Some(false),
        });
        all
    }

    /// A declaration with a name of the program's own that the statement `name` of a file of the program stands for: itself, or the
    /// function of a member of an interface or an instance.
    fn own(&self, name: &str) -> Option<&str> {
        let core = marked(name, OWN);
        let all = || self.files.keys().copied().filter(|n| n.contains(OWN));
        let is_under = |n: &str, of: &str| n.strip_prefix(of).is_some_and(|rest| rest.starts_with('.'));
        if let Some((core, _)) = self.files.get_key_value(&*core) {
            return Some(core);
        }
        match name.strip_prefix("instance ").and_then(|i| i.strip_suffix(')')?.split_once('(')) {
            Some((interface, of)) => all().find(|n| is_under(&n.replace(OWN, ""), &format!("{of}.{interface}"))),
            None => all().find(|n| is_under(n, &core)),
        }
    }
}
