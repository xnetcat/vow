//! What a program was checked for against what its files say (docs/LANGUAGE.md 9.6): the driver of
//! [`vow_recheck::statement`].

use std::collections::{BTreeMap, HashMap, HashSet};

use vow_core::{Decl, Diag, Span};
use vow_recheck::statement::{words, Declared, Statements};
use vow_recheck::view::{Seen, Text, Views};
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

/// Which files each file of a program sees, for one that has names which a module of the library has, too.
pub(crate) type Sees = HashMap<u32, HashSet<u32>>;

/// Compares a whole program: `decls` with whether they are the user's, in the order in which they were checked. `sees` says of the
/// user's files what they see, if a name of the program is kept apart from one of the library.
pub(crate) fn compare_all<'d>(
    sources: &[Source],
    derived: impl Iterator<Item = &'d Derived>,
    decls: &[(bool, Decl)],
    declared: &dyn Fn(&str) -> Option<&'d Decl>,
    sees: &Sees,
) -> Result<Said, Vec<Diag>> {
    let derived = by_file(derived);
    let library = |f: u32| !sees.contains_key(&f);
    if let Some(views) = Views::new(decls.iter().flat_map(|(_, d)| d.names()).filter_map(|n| declared(n)).collect(), &library) {
        return compare_apart(sources, &derived, decls, &views, sees);
    }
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

/// [`compare_all`] for a program with names that the library has, too. The files that see the same ones of these are compared
/// with the declarations in the names that they have for them.
fn compare_apart(
    sources: &[Source],
    derived: &BTreeMap<u32, Vec<&Derived>>,
    decls: &[(bool, Decl)],
    views: &Views,
    sees: &Sees,
) -> Result<Said, Vec<Diag>> {
    let files: BTreeMap<u32, bool> = decls.iter().map(|(user, d)| (d.span().file, *user)).collect();
    let mut alike: BTreeMap<Seen, Vec<(u32, bool)>> = BTreeMap::new();
    for (file, user) in files {
        let seen = views.seen(&|f| f == file || sees.get(&file).is_some_and(|s| s.contains(&f)));
        alike.entry(seen).or_default().push((file, user));
    }
    let of = |(file, source)| {
        let source: &Source = source;
        let derived = derived.get(&file).into_iter().flatten().map(|d| (d.span, d.text.as_str())).collect();
        Text { file, text: &source.text, derived }
    };
    let read: Vec<Text> = (0..).zip(sources).map(of).collect();
    let (mut said, mut wrong) = (BTreeMap::new(), Vec::new());
    for (seen, files) in alike {
        let named = views.declared(&seen);
        let declared = |n: &str| named.get(n).map(|d| &**d);
        let texts = Texts { sources, statements: views.statements(&seen, &read), read: HashSet::new() };
        for (file, user) in &files {
            // It is there under the names of its constructors, too.
            let its = named.iter().filter(|(n, d)| d.span().file == *file && ***n == **d.name()).map(|(_, d)| &**d);
            match texts.compare(*file, its, &declared) {
                Ok(of) if *user => drop(said.insert(*file, of)),
                Ok(_) => {}
                Err(diags) => wrong.extend(diags),
            }
        }
        wrong.extend(texts.statements.missing_of(&declared, |f| files.iter().any(|(of, _)| *of == f)));
    }
    wrong.sort_by_key(|d| (d.span.file, d.span.start));
    if !wrong.is_empty() {
        return Err(wrong);
    }
    let mut out = Said::default();
    said.into_values().for_each(|of| out.add(of));
    Ok(out)
}

#[cfg(test)]
mod tests {
    use vow_core::rename::Rename;
    use vow_core::Name;

    use super::*;
    use crate::{load, new_checker, parse_loaded, FIRST_USER_FILE};

    /// Checks `text`, changes what was checked, and compares it with `said`, which has as many bytes. The codes of the errors.
    fn compared(text: &str, said: &str, change: &dyn Fn(&Decl) -> Decl) -> Vec<&'static str> {
        assert_eq!(text.len(), said.len());
        let loaded = load::load_open("a.vow", Some(text.to_string()), FIRST_USER_FILE, &|_| None).expect("loads");
        let mut parsed = parse_loaded(&loaded);
        assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
        let mut checker = new_checker(false, true);
        let mut checked: HashMap<String, Decl> = HashMap::new();
        for (user, d) in &parsed.decls {
            let d = checker.check_decl(d).unwrap_or_else(|e| panic!("{e:?}"));
            let d = if *user { change(&d) } else { d };
            for n in d.names() {
                checked.insert(n.to_string(), d.clone());
            }
            if let Decl::Data(data) = &d {
                checked.extend(data.ctors.iter().map(|c| (format!("{}.{}", data.name, c.name), d.clone())));
            }
        }
        parsed.sources[loaded.first_file as usize].text = said.into();
        let declared = |n: &str| {
            let whole = checked.get(n)?;
            // A member of a group is a declaration of its own.
            checker.env().decl(n).filter(|_| matches!(whole, Decl::Rec(_))).or(Some(whole))
        };
        match compare_all(&parsed.sources, parsed.derived.iter().flat_map(Derived::all), &parsed.decls, &declared, &parsed.sees) {
            Ok(_) => Vec::new(),
            Err(diags) => diags.iter().map(|d| d.code).collect(),
        }
    }

    /// Only the first member of a group was compared.
    #[test]
    fn every_member_of_a_group_is_compared() {
        let text = "rec {\n  proc even(n: i64) -> Bool { if n <= 0 { true } else { odd(n - 1) } }\n  \
                    proc odd(n: i64) -> Bool { if n <= 0 { false } else { even(n - 1) } }\n}\n";
        let same = |d: &Decl| d.clone();
        assert_eq!(compared(text, text, &same), [""; 0]);
        for (old, new) in [("even(n: i64)", "even(n: Str)"), ("odd(n: i64)", "odd(n: Str)")] {
            assert_eq!(compared(text, &text.replace(old, new), &same), ["E4109"], "{new}");
        }
        // The same beside a name that the library has, too.
        let beside = format!("import \"std/deque.vow\";\nfn vec.len(n: i64) -> i64 {{ n }}\n{text}");
        assert_eq!(compared(&beside, &beside, &same), [""; 0]);
        assert_eq!(compared(&beside, &beside.replace("odd(n: i64)", "odd(n: Str)"), &same), ["E4109"]);
    }

    /// If the front end took a name for the declaration of the library, the second reader does not.
    #[test]
    fn which_of_two_declarations_a_name_means_is_read_again() {
        let text = "import \"std/deque.vow\";\ntype vec.Slot(T: Own) : Own { some(x: T), none }\n\
                    fn f(ref x: vec.Slot(i64)) -> i64 { 0 }\n";
        assert_eq!(compared(text, text, &|d| d.clone()), [""; 0]);
        let of_library = |name: &str| (name == "vec%own.Slot").then(|| Name::from("vec.Slot"));
        let swapped = |d: &Decl| if &**d.name() == "f" { Rename::new(&of_library).decl(d) } else { d.clone() };
        assert_eq!(compared(text, text, &swapped), ["E4109"]);
        // And the declaration itself.
        assert_eq!(compared(text, &text.replace("some(x: T), none", "some(x: T), nope"), &|d| d.clone()), ["E4109"]);
        assert_eq!(compared(text, &text.replace("vec.Slot(T: Own) ", "vec.Slut(T: Own) "), &|d| d.clone()).first(), Some(&"E4110"));
    }
}
