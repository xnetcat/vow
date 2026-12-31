//! What a program was checked for against what its files say (docs/LANGUAGE.md 9.6): the driver of
//! [`vow_recheck::statement`].

use std::collections::{BTreeMap, HashMap, HashSet};

use vow_core::{Decl, Diag, Overflow, Span};
use vow_recheck::statement::{words, Declared, Statements};
use vow_syntax::Derived;

use crate::library_names::LIBRARY_NAMES;
use crate::{Parsed, Source};

/// What the comparison has to tell about the user's files besides its errors.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Said {
    /// Each `export`, with its statement in the words of its file.
    pub exports: Vec<(String, String)>,
    /// What was not compared: declarations whose statements the second reader does not understand, with the reason, and
    /// parts of statements.
    pub unread: Vec<(String, String)>,
}

impl Said {
    /// Adds what is to be told about the next file.
    pub(crate) fn add(&mut self, of: Said) {
        self.exports.extend(of.exports);
        self.unread.extend(of.unread);
    }
}

/// What a file does not say itself, but its package and what was loaded: what its sums do (5.13), and the files that it imports,
/// directly or not (4.1).
#[derive(Clone, Debug, Default)]
pub struct Around {
    pub overflow: Overflow,
    pub imports: Vec<u32>,
}

/// The texts of a program, read by the second reader.
pub(crate) struct Texts<'s> {
    sources: &'s [Source],
    /// The files of the program, but for one that has the text of a file of the library.
    program: HashSet<u32>,
    pub statements: Statements<'s>,
    read: HashSet<u32>,
}

impl<'s> Texts<'s> {
    /// `program`: the files that are none of the library.
    pub fn new(sources: &'s [Source], program: impl Iterator<Item = u32>, around: &HashMap<u32, Around>) -> Texts<'s> {
        let copy = |f: &u32| sources.get(*f as usize).is_some_and(|s| (LIBRARY_NAMES.is_text)(&s.text));
        let mut statements = Statements::default();
        for (file, a) in around {
            statements.overflows(*file, a.overflow);
            statements.imports(*file, a.imports.iter().copied());
        }
        Texts { sources, program: program.filter(|f| !copy(f)).collect(), statements, read: HashSet::new() }
    }

    /// Reads the file number `file`, and what `derive` made in it, unless it was.
    pub fn read(&mut self, file: u32, derived: impl IntoIterator<Item = &'s Derived>) {
        let Some(source) = self.sources.get(file as usize).filter(|_| self.read.insert(file)) else { return };
        match self.program.contains(&file) {
            true => self.statements.read_program(file, &source.text),
            false => self.statements.read(file, &source.text),
        }
        for d in derived {
            self.statements.read_derived(d.span, &d.text);
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub fn has(&self, file: u32) -> bool {
        self.read.contains(&file)
    }

    /// Compares `decls`, all declarations of the file number `file` as they were checked, with its text: the differences, or
    /// what is to be told. This starts with nothing that was learned of other files ([`Statements::start`]).
    pub fn compare<'d>(&'d self, file: u32, decls: impl Iterator<Item = &'d Decl>, declared: Declared<'d>) -> Result<Said, Vec<Diag>> {
        self.statements.start();
        let (mut unsure, mut wrong) = (Vec::new(), Vec::new());
        for d in decls {
            match self.statements.compare(d, declared) {
                Ok(more) => unsure.extend(more),
                Err(more) => wrong.extend(more),
            }
        }
        if !wrong.is_empty() {
            return Err(wrong);
        }
        let spans = self.statements.exports().filter_map(|n| Some((n, self.statements.written(n)?)));
        let mut exports: Vec<_> = spans.filter(|(_, s)| s.file == file).collect();
        exports.sort_by_key(|(_, s)| s.start);
        let unread = self.statements.unread().iter().filter(|u| u.span.file == file).chain(&unsure);
        Ok(Said {
            exports: exports.into_iter().map(|(n, s)| (n.to_string(), words(self.text(s)))).collect(),
            unread: unread.map(|u| (u.name.clone(), u.what.clone())).collect(),
        })
    }

    fn text(&self, span: Span) -> &'s str {
        self.sources.get(span.file as usize).and_then(|s| s.text.get(span.start as usize..span.end as usize)).unwrap_or_default()
    }
}

/// Every text of a program that was parsed, read as `vow check` reads it: those of its files and those that `derive` made.
pub fn read_all(parsed: &Parsed) -> Statements<'_> {
    let mut texts = Texts::new(&parsed.sources, parsed.files.iter().filter(|(_, user)| *user).map(|(f, _)| *f), &parsed.around);
    let derived = by_file(parsed.derived.iter().flat_map(Derived::all));
    for (file, _) in &parsed.files {
        texts.read(*file, derived.get(file).into_iter().flatten().copied());
    }
    texts.statements
}

/// `derived` by file, in the order of the text.
pub(crate) fn by_file<'d>(derived: impl Iterator<Item = &'d Derived>) -> BTreeMap<u32, Vec<&'d Derived>> {
    let mut out: BTreeMap<u32, Vec<&Derived>> = BTreeMap::new();
    for d in derived {
        out.entry(d.span.file).or_default().push(d);
    }
    out.values_mut().for_each(|all| all.sort_by_key(|d| (d.span.start, d.span.end)));
    out
}

/// Compares a whole program: `decls` in the order in which they were checked. `files` are those that hold declarations, each with
/// whether it is the user's, and `around` what is known of each.
pub(crate) fn compare_all<'d>(
    (sources, around): (&[Source], &HashMap<u32, Around>),
    derived: impl Iterator<Item = &'d Derived>,
    files: &[(u32, bool)],
    decls: &[(bool, Decl)],
    declared: &dyn Fn(&str) -> Option<&'d Decl>,
) -> Result<Said, Vec<Diag>> {
    let derived = by_file(derived);
    let mut texts = Texts::new(sources, files.iter().filter(|(_, user)| *user).map(|(f, _)| *f), around);
    let mut files: Vec<(u32, bool, Vec<&Decl>)> = files.iter().map(|(file, user)| (*file, *user, Vec::new())).collect();
    for (file, ..) in &files {
        texts.read(*file, derived.get(file).into_iter().flatten().copied());
    }
    for (user, d) in decls {
        let file = d.span().file;
        let known = files.iter().rposition(|(f, ..)| *f == file).unwrap_or_else(|| {
            files.push((file, *user, Vec::new()));
            files.len() - 1
        });
        // Each member of a group is a declaration of its own.
        files[known].2.extend(d.names().filter_map(|n| declared(n)));
    }
    let (mut said, mut wrong) = (BTreeMap::new(), Vec::new());
    for (file, user, decls) in files {
        match texts.compare(file, decls.into_iter(), &|n| declared(n)) {
            Ok(of) if user => drop(said.insert(file, of)),
            Ok(_) => {}
            Err(diags) => wrong.extend(diags),
        }
    }
    wrong.extend(texts.statements.missing(&|n| declared(n)));
    if !wrong.is_empty() {
        return Err(wrong);
    }
    let mut out = Said::default();
    said.into_values().for_each(|of| out.add(of));
    Ok(out)
}

#[cfg(test)]
mod tests {

    use super::*;
    use crate::{load, new_checker, parse_loaded, FIRST_USER_FILE};

    /// Checks `text`, and compares it with `said`, which has as many bytes. The codes of the errors.
    fn compared(text: &str, said: &str) -> Vec<&'static str> {
        assert_eq!(text.len(), said.len());
        let loaded = load::load_open("a.vow", Some(text.to_string()), FIRST_USER_FILE, &|_| None).expect("loads");
        let mut parsed = parse_loaded(&loaded);
        // Whatever the front end finds: the second checker does not depend on that.
        parsed.diags.clear();
        assert!(parsed.decls.iter().any(|(user, _)| *user), "nothing is left to compare");
        let mut checker = new_checker(false, true);
        for (_, d) in &parsed.decls {
            checker.check_decl(d).unwrap_or_else(|e| panic!("{e:?}"));
        }
        parsed.sources[loaded.first_file as usize].text = said.into();
        let derived = parsed.derived.iter().flat_map(Derived::all);
        match compare_all((&parsed.sources, &parsed.around), derived, &parsed.files, &parsed.decls, &|n| checker.env().decl(n)) {
            Ok(_) => Vec::new(),
            Err(diags) => diags.iter().map(|d| d.code).collect(),
        }
    }

    /// Only the first member of a group was compared.
    #[test]
    fn every_member_of_a_group_is_compared() {
        let text = "rec {\n  proc even(n: i64) -> Bool { if n <= 0 { true } else { odd(n - 1) } }\n  \
                    proc odd(n: i64) -> Bool { if n <= 0 { false } else { even(n - 1) } }\n}\n";
        assert_eq!(compared(text, text), [""; 0]);
        for (old, new) in [("even(n: i64)", "even(n: Str)"), ("odd(n: i64)", "odd(n: Str)")] {
            assert_eq!(compared(text, &text.replace(old, new)), ["E4109"], "{new}");
        }
    }
}
