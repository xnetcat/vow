//! What a program was checked for against what its files say (docs/LANGUAGE.md 9.6): the driver of
//! [`vow_recheck::statement`].

use std::collections::{BTreeMap, HashSet};

use vow_core::{Decl, Diag, Span};
use vow_recheck::statement::{words, Declared, Statements};
use vow_syntax::Derived;

use crate::Source;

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

/// The texts of a program, read by the second reader.
pub(crate) struct Texts<'s> {
    sources: &'s [Source],
    pub statements: Statements<'s>,
    read: HashSet<u32>,
}

impl<'s> Texts<'s> {
    pub fn new(sources: &'s [Source]) -> Texts<'s> {
        Texts { sources, statements: Statements::default(), read: HashSet::new() }
    }

    /// Reads the file number `file`, and what `derive` made in it, unless it was.
    pub fn read(&mut self, file: u32, derived: impl IntoIterator<Item = &'s Derived>) {
        let Some(source) = self.sources.get(file as usize).filter(|_| self.read.insert(file)) else { return };
        self.statements.read(file, &source.text);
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

/// `derived` by file, in the order of the text.
pub(crate) fn by_file<'d>(derived: impl Iterator<Item = &'d Derived>) -> BTreeMap<u32, Vec<&'d Derived>> {
    let mut out: BTreeMap<u32, Vec<&Derived>> = BTreeMap::new();
    for d in derived {
        out.entry(d.span.file).or_default().push(d);
    }
    out.values_mut().for_each(|all| all.sort_by_key(|d| (d.span.start, d.span.end)));
    out
}

/// Compares a whole program: `decls` with whether they are the user's, in the order in which they were checked.
pub(crate) fn compare_all<'d>(
    sources: &[Source],
    derived: impl Iterator<Item = &'d Derived>,
    decls: &[(bool, Decl)],
    declared: &dyn Fn(&str) -> Option<&'d Decl>,
) -> Result<Said, Vec<Diag>> {
    let derived = by_file(derived);
    let mut texts = Texts::new(sources);
    for file in (0..).take(sources.len()) {
        texts.read(file, derived.get(&file).into_iter().flatten().copied());
    }
    let mut files: Vec<(u32, bool, Vec<&Decl>)> = Vec::new();
    for (user, d) in decls {
        let file = d.span().file;
        let known = files.iter().rposition(|(f, ..)| *f == file).unwrap_or_else(|| {
            files.push((file, *user, Vec::new()));
            files.len() - 1
        });
        files[known].2.extend(declared(d.name()));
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
