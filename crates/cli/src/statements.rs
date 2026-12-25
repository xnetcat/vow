//! What a program was checked for against what its files say (docs/LANGUAGE.md 9.6): the driver of
//! [`vow_recheck::statement`].

use vow_core::{Decl, Diag, Span};
use vow_recheck::statement::{words, Declared, Statements, Unread};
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

/// The texts of a program, read by the second reader.
pub(crate) struct Texts<'s> {
    sources: &'s [Source],
    statements: Statements<'s>,
    /// The parts of statements that could not be compared.
    unsure: Vec<Unread>,
}

impl<'s> Texts<'s> {
    pub fn new(sources: &'s [Source], derived: impl Iterator<Item = &'s Derived>) -> Texts<'s> {
        let mut statements = Statements::default();
        for (file, s) in (0..).zip(sources) {
            statements.read(file, &s.text);
        }
        for d in derived {
            statements.read_derived(d.span, &d.text);
        }
        Texts { sources, statements, unsure: Vec::new() }
    }

    /// The differences between `decls`, all of them as they were checked, and the texts.
    pub fn compare<'d>(&'d mut self, decls: impl Iterator<Item = &'d Decl>, declared: Declared<'d>) -> Vec<Diag> {
        let mut out = Vec::new();
        for d in decls {
            match self.statements.compare(d, declared) {
                Ok(unsure) => self.unsure.extend(unsure),
                Err(wrong) => out.extend(wrong),
            }
        }
        out.extend(self.statements.missing(declared));
        out
    }

    fn text(&self, span: Span) -> &'s str {
        self.sources.get(span.file as usize).and_then(|s| s.text.get(span.start as usize..span.end as usize)).unwrap_or_default()
    }

    /// `own` says whether a file is the user's.
    pub fn said(&self, own: impl Fn(u32) -> bool) -> Said {
        let spans = self.statements.exports().filter_map(|n| Some((n, self.statements.written(n)?)));
        let mut exports: Vec<_> = spans.filter(|(_, s)| own(s.file)).collect();
        exports.sort_by_key(|(_, s)| (s.file, s.start));
        Said {
            exports: exports.into_iter().map(|(n, s)| (n.to_string(), words(self.text(s)))).collect(),
            unread: self
                .statements
                .unread()
                .iter()
                .chain(&self.unsure)
                .filter(|u| own(u.span.file))
                .map(|u| (u.name.clone(), u.what.clone()))
                .collect(),
        }
    }
}
