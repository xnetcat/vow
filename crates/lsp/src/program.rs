//! What a name in one file means in the program: the file and the place that declare it.

use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::path::PathBuf;
use std::rc::Rc;

use vow_core::shown::{written, OWN};
use vow_core::{Decl, FnDecl, Name, Span, Term, TermRef};
use vow_syntax::Derived;

use crate::names::{Binder, Names, Role, Site, SiteKind, Use, UseKind};

/// A file of a program with its names.
pub struct FileView {
    /// The session's number.
    pub file: u32,
    pub canon: PathBuf,
    pub library: bool,
    /// Whether nobody edits it.
    pub fixed: bool,
    /// The files whose names it can use, besides its own.
    pub visible: Vec<u32>,
    pub names: Rc<Names>,
    /// When this is no file, but what a `derive` of the program made in one.
    pub made: Option<Made>,
}

/// Where a text is from that a function of the program made. Everything in it is declared at a word of a `derive`.
pub struct Made {
    /// The file with the type, by its place in [`View::files`], the declaration of the type in it, and the bytes of the word.
    pub host: usize,
    pub item: usize,
    pub at: Range<usize>,
    /// What the file stands for, and which of these this is a part of.
    pub all: Rc<[Derived]>,
    pub index: usize,
    /// The word and the type that it is for.
    pub word: String,
    pub data: String,
}

impl Made {
    /// What the words of the language in the text stand for.
    pub fn inner(&self) -> &[Derived] {
        &self.all[self.index].inner
    }
}

/// The files of a program, the prelude first and then the root. What was made in them comes after them.
pub struct View {
    pub files: Vec<FileView>,
    /// The builtins that no file declares, and their types.
    pub primitives: Rc<Vec<(String, String)>>,
    /// The place of the root in `files`.
    pub root: usize,
}

/// A place that declares something: a file, by its place in [`View::files`], and in it a
/// global (by index in [`Names::sites`]) or a variable or field (in [`Names::binders`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Target {
    Site(usize, usize),
    Binder(usize, usize),
}

impl View {
    /// The type of the builtin `name`, if no file declares it.
    pub fn primitive(&self, name: &str) -> Option<&str> {
        self.primitives.iter().find(|p| p.0 == name).map(|p| p.1.as_str())
    }

    pub fn root(&self) -> &FileView {
        &self.files[self.root]
    }

    pub fn position(&self, file: u32) -> Option<usize> {
        self.files.iter().position(|f| f.file == file)
    }

    /// Whether names of file `other` can be used in file `from`.
    fn sees(&self, from: usize, other: usize) -> bool {
        self.files[from].file == self.files[other].file || self.files[from].visible.contains(&self.files[other].file)
    }

    /// The files whose names can be used in `from`, the library's last: the program can have a name that one of its modules has, too
    /// (docs/LANGUAGE.md 4.1), and the name means the first one.
    pub fn visible(&self, from: usize) -> impl Iterator<Item = usize> + '_ {
        let of = move |library: bool| (0..self.files.len()).filter(move |f| self.files[*f].library == library && self.sees(from, *f));
        of(false).chain(of(true))
    }

    pub fn site(&self, target: Target) -> Option<&Site> {
        match target {
            Target::Site(f, s) => self.files.get(f)?.names.sites.get(s),
            Target::Binder(..) => None,
        }
    }

    pub fn binder(&self, target: Target) -> Option<&Binder> {
        match target {
            Target::Binder(f, b) => self.files.get(f)?.names.binders.get(b),
            Target::Site(..) => None,
        }
    }

    /// The places in `files` of those that are files.
    pub fn written(&self) -> Range<usize> {
        0..self.files.iter().position(|f| f.made.is_some()).unwrap_or(self.files.len())
    }

    /// The text that declares `target`, which a `derive` can have made.
    pub fn text_of(&self, target: Target) -> &FileView {
        let (Target::Site(f, _) | Target::Binder(f, _)) = target;
        &self.files[f]
    }

    /// Where `target` comes from, if a `derive` of the program made it.
    pub fn made(&self, target: Target) -> Option<&Made> {
        self.text_of(target).made.as_ref()
    }

    /// What `target` of this view is in `other`, a view of a program with the same file.
    pub fn same_in(&self, target: Target, other: &View) -> Option<Target> {
        let own = self.text_of(target);
        let same = |f: &FileView| match (&own.made, &f.made) {
            (None, None) => true,
            (Some(a), Some(b)) => a.at == b.at && a.word == b.word && a.data == b.data && own.names.text == f.names.text,
            _ => false,
        };
        let file = other.files.iter().position(|f| f.canon == own.canon && same(f))?;
        Some(match target {
            Target::Site(_, s) => Target::Site(file, s),
            Target::Binder(_, b) => Target::Binder(file, b),
        })
    }

    /// The file of `target` and the bytes of the name there: of the word in a `derive` that stands for it, if it was made.
    pub fn place(&self, target: Target) -> (&FileView, Range<usize>) {
        if let Some(made) = self.made(target) {
            return (&self.files[made.host], made.at.clone());
        }
        match target {
            Target::Site(f, s) => (&self.files[f], self.files[f].names.sites[s].at.clone()),
            Target::Binder(f, b) => (&self.files[f], self.files[f].names.binders[b].at.clone()),
        }
    }

    /// The declaration of the global `name` for a use in the file `from`. `f.unfold` is declared
    /// with `f`, and `p.Result` with the function `p` of C.
    pub fn global(&self, from: usize, name: &str) -> Option<Target> {
        let find = |name: &str| {
            let mut unsure = None;
            for f in self.visible(from) {
                let names = &self.files[f].names;
                let Some(s) = names.declared_index(name) else { continue };
                if names.sites[s].kind != (SiteKind::Derived { certain: false }) {
                    return Some(Target::Site(f, s));
                }
                unsure = unsure.or(Some(Target::Site(f, s)));
            }
            unsure
        };
        find(name)
            .or_else(|| {
                let f = find(name.strip_suffix(vow_core::builtins::UNFOLD_SUFFIX)?)?;
                matches!(self.site(f)?.kind, SiteKind::Fn | SiteKind::Derived { .. }).then_some(f)
            })
            .or_else(|| {
                let ty = name.strip_suffix(vow_syntax::GOT).and_then(|n| n.strip_suffix('.')).unwrap_or(name);
                self.of_c(find(ty.strip_suffix(vow_syntax::RESULT)?.strip_suffix('.')?)?)
            })
    }

    /// `target` if it is a function of C.
    fn of_c(&self, target: Target) -> Option<Target> {
        let Target::Site(f, s) = target else { return None };
        let names = &self.files[f].names;
        (names.sites[s].kind == SiteKind::Proc && names.is_c(names.sites[s].item)).then_some(target)
    }

    /// The function of C that gives what `part` of `u` in file `from` names and no text declares: the constructor `got`
    /// of its results, and their field `result`.
    pub fn results_of(&self, from: usize, u: &Use, part: usize, types: &Types) -> Option<Target> {
        let last = u.parts.len() - 1;
        let name = &self.files[from].names.text[u.parts[part].clone()];
        let of = match u.kind {
            UseKind::Constructor if name == vow_syntax::GOT => types.of_arm(&u.at(), name),
            _ if name != vow_syntax::RETURNED => return None,
            UseKind::Path { .. } if part > 0 => types.of_field(&u.at(), last - part),
            UseKind::Field => types.of_field_after(&u.at()),
            UseKind::Changed { whole, .. } => types.of_changed(whole),
            _ => return None,
        };
        of.iter().find_map(|t| self.of_c(self.global(from, written(t).strip_suffix(vow_syntax::RESULT)?.strip_suffix('.')?)?))
    }

    /// Whether only the types tell what `found` in file `from` refers to: it can mean several things, or it is a field
    /// `result`, which the results of C have without a declaration.
    pub fn is_open(&self, from: usize, found: &Reference) -> bool {
        let field = || found.targets.iter().any(|t| self.binder(*t).is_some_and(|b| b.role.is_field()));
        found.targets.len() > 1 || self.files[from].names.text[found.at.clone()] == *vow_syntax::RETURNED && field()
    }

    /// The function of C whose results are the type `data`: its file and its site.
    pub fn giver(&self, data: &str) -> Option<(usize, usize)> {
        let name = data.strip_suffix(vow_syntax::RESULT)?.strip_suffix('.')?;
        (0..self.files.len()).find_map(|f| match self.of_c(Target::Site(f, self.files[f].names.declared_index(name)?))? {
            Target::Site(f, s) => Some((f, s)),
            Target::Binder(..) => None,
        })
    }

    /// The proc of the library behind `print` and `print_line`, where nothing has that name
    /// (LANGUAGE.md 3.7).
    pub fn printing(&self, from: usize, name: &str) -> Option<Target> {
        let unknown = matches!(name, "print" | "print_line") && self.global(from, name).is_none();
        self.global(from, vow_core::builtins::STD_PRINT).filter(|_| unknown)
    }

    /// The fields or constructors named `name` that `types` say a place in file `from` can mean;
    /// without types, those of every type that can be used there.
    fn members(&self, from: usize, name: &str, types: &[Name], kind: &UseKind) -> Vec<Target> {
        let mut out = Vec::new();
        for f in self.visible(from) {
            let names = &self.files[f].names;
            // The results of a function of C, whose type no text declares.
            for (b, of) in names.binders.iter().enumerate().filter(|(_, b)| kind != &UseKind::Constructor && b.name == name) {
                let Role::Result(item) = of.role else { continue };
                let Some((proc, _)) = &names.items[item].name else { continue };
                let meant = |t: &Name| written(t).strip_suffix(vow_syntax::RESULT).and_then(|t| t.strip_suffix('.')) == Some(proc);
                if types.is_empty() || types.iter().any(meant) {
                    out.push(Target::Binder(f, b));
                }
            }
            for (i, s) in names.sites.iter().enumerate().filter(|(_, s)| s.kind == SiteKind::Constructor) {
                let Some((ty, ctor)) = s.name.rsplit_once('.') else { continue };
                if !types.is_empty() && !types.iter().any(|t| is_called(t, ty, self.files[f].library)) {
                    continue;
                }
                if kind == &UseKind::Constructor {
                    if ctor == name {
                        out.push(Target::Site(f, i));
                    }
                    continue;
                }
                // `x.f` needs a type with one constructor.
                if names.sites.iter().filter(|o| o.kind == SiteKind::Constructor && o.item == s.item).count() == 1 {
                    let field = names.binders.iter().position(|b| b.role == Role::Field(i) && b.name == name);
                    out.extend(field.map(|b| Target::Binder(f, b)));
                }
            }
        }
        out
    }

    /// The constant that `path` in file `from` starts with, before the names of fields, and how many
    /// parts its name has.
    pub fn constant(&self, from: usize, path: &str) -> Option<(usize, Target)> {
        path.rmatch_indices('.').find_map(|(end, _)| {
            let target = self.global(from, &path[..end])?;
            let is = self.site(target).is_some_and(|s| s.kind == SiteKind::Const && s.name == path[..end]);
            is.then(|| (path[..end].matches('.').count() + 1, target))
        })
    }

    /// The global that the whole of `path` in file `from` is. `variable` is where the path stands if its first part is one, which hides
    /// a name without a dot, a constant, and what the file has not declared there: `x.f` is the field then, and so it is behind a
    /// shorter constant.
    pub fn whole(&self, from: usize, path: &str, variable: Option<usize>) -> Option<Target> {
        if variable.is_some() && !path.contains('.') {
            return None;
        }
        let target = self.global(from, path)?;
        if let (Some(at), Target::Site(f, s)) = (variable, target) {
            if f == from && self.files[f].names.is_later(s, at) {
                return None;
            }
        }
        let constant = self.site(target).is_some_and(|s| s.kind == SiteKind::Const && s.name == path);
        (!constant || !(variable.is_some() || self.constant(from, path).is_some())).then_some(target)
    }

    /// The type, the interface and the member that `path` in file `from` names when it is the function of an instance,
    /// `Seat.Rank.le`, each with the number of the part after it. No text declares such a name.
    pub fn of_instance(&self, from: usize, path: &str) -> Option<[(usize, Option<Target>); 3]> {
        let (whole, _) = path.rsplit_once('.')?;
        let parts = |end: usize| path[..end].matches('.').count() + 1;
        whole.match_indices('.').find_map(|(i, _)| {
            let (of, interface) = (&whole[..i], &whole[i + 1..]);
            let is = |(i, d): &(String, String)| i == interface && d == of;
            if !self.visible(from).any(|f| self.files[f].names.instances.iter().any(is)) {
                return None;
            }
            let member = self.global(from, &path[i + 1..]).filter(|t| self.site(*t).is_some_and(|s| s.kind == SiteKind::Operation))?;
            Some([(parts(i), self.global(from, of)), (parts(whole.len()), self.global(from, interface)), (parts(path.len()), Some(member))])
        })
    }

    /// How many parts the name of the type has that `path` in file `from` starts with, when nothing is known of the rest but that
    /// a `derive` of the program may make it, and the type.
    pub fn promised(&self, from: usize, path: &str) -> Option<(usize, Target)> {
        path.rmatch_indices('.').find_map(|(end, _)| {
            let target = self.global(from, &path[..end])?;
            let Target::Site(f, s) = target else { return None };
            self.files[f].names.is_made_for(s).then(|| (path[..end].matches('.').count() + 1, target))
        })
    }

    /// Adds that the first `end` parts of `u` in file `from` name `target`. What was made for a type begins with that type, which is
    /// a name of its own.
    fn part(&self, from: usize, u: &Use, end: usize, target: Target, out: &mut Vec<Reference>) {
        let owner = self.made(target).map(|m| (m.data.matches('.').count() + 1, self.global(from, &m.data)));
        let start = match owner {
            Some((n, ty)) if n < end => {
                if let Some(ty) = ty {
                    self.part(from, u, n, ty, out);
                }
                n
            }
            _ => 0,
        };
        out.push(Reference { at: u.parts[start].start..u.parts[end - 1].end, targets: vec![target] });
    }

    /// What the use `u` in file `from` refers to, part by part. `types` are those of the
    /// declaration around it, if that checked.
    pub fn refers(&self, from: usize, u: &Use, types: Option<&Types>) -> Vec<Reference> {
        let last = u.parts.len() - 1;
        let text = |part: usize| &self.files[from].names.text[u.parts[part].clone()];
        let one = |at: Range<usize>, target: Target| Reference { at, targets: vec![target] };
        // `T.c` and `f.unfold` say two things.
        let owner = |out: &mut Vec<Reference>| {
            if let Some(t) = u.path.rsplit_once('.').and_then(|(t, _)| self.global(from, t)) {
                self.part(from, u, last, t, out);
            }
        };
        let mut out = Vec::new();
        match &u.kind {
            UseKind::Path { variable } => {
                let whole = self.whole(from, &u.path, variable.map(|_| u.at().start));
                if let Some(g) = whole {
                    let site = self.site(g);
                    let own = site.map_or(last + 1, |s| s.name.split('.').count().min(last + 1));
                    if last > 0 && site.is_some_and(|s| s.kind.is_member()) {
                        owner(&mut out);
                        out.push(one(u.parts[last].clone(), g));
                    } else if let Some(s) = site.filter(|s| own > 1 && matches!(s.kind, SiteKind::Derived { .. })) {
                        // The type, and what is derived for it.
                        let ty = s.name.rsplit_once('.').and_then(|(t, _)| self.global(from, t));
                        if let Some(t) = ty {
                            self.part(from, u, own - 1, t, &mut out);
                        }
                        out.push(one(u.parts[own - 1].clone(), g));
                    } else {
                        self.part(from, u, own, g, &mut out);
                    }
                } else if let Some(v) = variable {
                    out.push(one(u.parts[0].clone(), Target::Binder(from, *v)));
                    for part in 1..=last {
                        let types = types.map(|t| t.of_field(&u.at(), last - part)).unwrap_or_default();
                        out.push(Reference { at: u.parts[part].clone(), targets: self.members(from, text(part), &types, &UseKind::Field) });
                    }
                } else if let Some((n, constant)) = self.constant(from, &u.path) {
                    out.push(one(u.parts[0].start..u.parts[n - 1].end, constant));
                    for part in n..=last {
                        let types = types.map(|t| t.of_field(&u.at(), last - part)).unwrap_or_default();
                        out.push(Reference { at: u.parts[part].clone(), targets: self.members(from, text(part), &types, &UseKind::Field) });
                    }
                } else if last > 0 && self.files[from].names.words.contains(&u.parts[0]) {
                    // `self.f` in the condition of a refinement, where `self` is a word.
                    for part in 1..=last {
                        let types = types.map(|t| t.of_field(&u.at(), last - part)).unwrap_or_default();
                        out.push(Reference { at: u.parts[part].clone(), targets: self.members(from, text(part), &types, &UseKind::Field) });
                    }
                } else if let Some(all) = self.of_instance(from, &u.path) {
                    let mut start = 0;
                    for (end, target) in all {
                        out.extend(target.map(|t| one(u.parts[start].start..u.parts[end - 1].end, t)));
                        start = end;
                    }
                } else if let Some(p) = self.printing(from, &u.path) {
                    out.push(one(u.at(), p));
                } else if let Some((n, ty)) = self.promised(from, &u.path) {
                    self.part(from, u, n, ty, &mut out);
                }
            }
            UseKind::Field => {
                let types = types.map(|t| t.of_field_after(&u.at())).unwrap_or_default();
                out.push(Reference { at: u.at(), targets: self.members(from, &u.path, &types, &u.kind) });
            }
            UseKind::Changed { whole, .. } => {
                let types = types.map(|t| t.of_changed(*whole)).unwrap_or_default();
                out.push(Reference { at: u.at(), targets: self.members(from, &u.path, &types, &UseKind::Field) });
            }
            UseKind::Argument { of } => {
                let parameter = self.global(from, of).and_then(|t| match t {
                    Target::Site(f, s) => Some(Target::Binder(f, self.files[f].names.parameter(s, &u.path)?)),
                    Target::Binder(..) => None,
                });
                out.extend(parameter.map(|t| one(u.at(), t)));
            }
            UseKind::Operation => out.extend(self.global(from, &u.path).map(|t| one(u.at(), t))),
            UseKind::Constructor => {
                if last > 0 {
                    owner(&mut out);
                }
                let types = types.map(|t| t.of_arm(&u.at(), text(last))).unwrap_or_default();
                out.push(Reference { at: u.parts[last].clone(), targets: self.members(from, text(last), &types, &u.kind) });
            }
        }
        out
    }
}

/// Whether the type `core` of a term is the one that a file declares as `name`.
fn is_called(core: &str, name: &str, library: bool) -> bool {
    match core.contains(OWN) {
        true => !library && written(core) == name,
        false => core == name,
    }
}

/// A piece of the text and what it names: with more than one target, one of them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reference {
    pub at: Range<usize>,
    pub targets: Vec<Target>,
}

/// The constructor and the place of each arm of a match.
type Arms = Vec<(Name, Span)>;

/// The types that the kernel found for the matches of a declaration.
pub struct Types {
    /// The place, the type and the arms of each, outer ones first. `x.f` is a match too.
    matches: Vec<(Span, Name, Arms)>,
    /// The type and the end of each `x with { .. }`, whose span only the constructor in it has.
    changed: Vec<(usize, Name)>,
}

fn data_name(mut t: &Term) -> Option<Name> {
    loop {
        match t {
            Term::App { fun, .. } => t = fun,
            Term::Global { name, .. } => return Some(name.clone()),
            _ => return None,
        }
    }
}

impl Types {
    /// The types in `decl`, an elaborated declaration.
    pub fn of(decl: &Decl) -> Types {
        let (mut matches, mut changed) = (Vec::new(), Vec::new());
        let mut open: Vec<TermRef> = roots(decl);
        open.reverse();
        while let Some(t) = open.pop() {
            if let Term::Match { scrut_ty: Some(ty), arms, span, .. } = &*t {
                if let Some(data) = data_name(ty) {
                    matches.push((*span, data, arms.iter().map(|a| (a.ctor.clone(), a.span)).collect()));
                }
            }
            if let Term::App { fun, span, .. } = &*t {
                let head = std::iter::successors(Some(fun), |f| if let Term::App { fun, .. } = &***f { Some(fun) } else { None }).last();
                match head.map(|h| &**h) {
                    Some(Term::Global { name, span: of }) if of == span => {
                        changed.extend(name.rsplit_once('.').map(|(data, _)| (span.end as usize, Name::from(data))));
                    }
                    _ => {}
                }
            }
            open.extend(children(&t).into_iter().rev());
        }
        Types { matches, changed }
    }

    /// The type of the value whose field is taken last but `back` in the path at `at`.
    fn of_field(&self, at: &Range<usize>, back: usize) -> Vec<Name> {
        let same = |s: &Span| (s.start as usize..s.end as usize) == *at;
        self.matches.iter().filter(|m| same(&m.0) && m.2.len() == 1).nth(back).map(|m| m.1.clone()).into_iter().collect()
    }

    /// The type of the `x with { .. }` that ends at `whole`.
    fn of_changed(&self, whole: usize) -> Vec<Name> {
        let mut out: Vec<Name> = self.changed.iter().filter(|c| c.0 == whole).map(|c| c.1.clone()).collect();
        out.dedup();
        out
    }

    /// The type of the value whose field is at `at`.
    fn of_field_after(&self, at: &Range<usize>) -> Vec<Name> {
        let ends = |s: &Span| s.end as usize == at.end && (s.start as usize) < at.start;
        let mut out: Vec<Name> = self.matches.iter().filter(|m| ends(&m.0) && m.2.len() == 1).map(|m| m.1.clone()).collect();
        out.dedup();
        out
    }

    /// The types with an arm for `ctor` whose pattern is around `at`: those of the innermost arm.
    fn of_arm(&self, at: &Range<usize>, ctor: &str) -> Vec<Name> {
        let around = |s: &Span| s.start as usize <= at.start && at.end <= s.end as usize;
        let mut found: Vec<(u32, &Name)> = Vec::new();
        for (_, data, arms) in &self.matches {
            found.extend(arms.iter().filter(|(c, s)| **c == *ctor && around(s)).map(|(_, s)| (s.end - s.start, data)));
        }
        let least = found.iter().map(|f| f.0).min();
        let mut out: Vec<Name> = found.into_iter().filter(|f| Some(f.0) == least).map(|f| f.1.clone()).collect();
        out.sort();
        out.dedup();
        out
    }
}

/// The terms of a declaration, in the order of the text. None for a form not known here.
fn roots(d: &Decl) -> Vec<TermRef> {
    let types = |ps: &[vow_core::Param]| ps.iter().map(|p| p.ty.clone()).collect::<Vec<_>>();
    match d {
        Decl::Data(d) => types(&d.params).into_iter().chain(d.ctors.iter().flat_map(|c| types(&c.fields))).collect(),
        Decl::Fn(_) | Decl::Rec(_) => {
            let of = |f: &FnDecl| {
                types(&f.params).into_iter().chain([f.ret.clone()]).chain(f.decreases.clone()).chain([f.body.clone()]).collect::<Vec<_>>()
            };
            d.fns().flat_map(of).collect()
        }
        Decl::Extern(e) => types(&e.params).into_iter().chain([e.ret.clone()]).collect(),
        Decl::TypeConst(t) => types(&t.params),
        Decl::Axiom(a) => vec![a.ty.clone()],
    }
}

/// The terms directly in `t`, but not the type that the kernel found for what is matched on.
pub(crate) fn children(t: &Term) -> Vec<TermRef> {
    match t {
        Term::Var { .. }
        | Term::Global { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::LeftOut { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => Vec::new(),
        Term::Pi { dom: a, cod: b, .. } | Term::Lam { dom: a, body: b, .. } | Term::App { fun: a, arg: b, .. } => {
            vec![a.clone(), b.clone()]
        }
        Term::Let { ty, val, body, .. } => ty.iter().chain([val, body]).cloned().collect(),
        Term::Eq { ty, lhs, rhs, .. } => vec![ty.clone(), lhs.clone(), rhs.clone()],
        Term::Refl { ty, val, .. } => vec![ty.clone(), val.clone()],
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => [ty, lhs, rhs, motive, proof, base].map(Rc::clone).to_vec(),
        Term::Match { scrut, motive, arms, .. } => {
            [scrut].into_iter().chain(motive.as_ref().map(|m| &m.body)).chain(arms.iter().map(|a| &a.body)).cloned().collect()
        }
        Term::Loop { vars, ret, ends, body, .. } => {
            let vars = vars.iter().flat_map(|v| [v.ty.clone(), v.init.clone()]);
            vars.chain([ret.clone()]).chain(ends.measure().cloned()).chain([body.clone()]).collect()
        }
        Term::Continue { args, .. } => args.clone(),
        Term::Break { value: x, .. } | Term::Field { scrut: x, .. } => vec![x.clone()],
        Term::ByType { args, .. } => args.to_vec(),
    }
}

/// New names of globals, and of the constructors and fields of one type.
#[derive(Default)]
pub struct Renaming {
    pub globals: HashMap<String, String>,
    /// The names that the program and a module of the library declare.
    pub twice: HashSet<String>,
    /// A constructor's name, old and new.
    pub constructor: Option<(String, String)>,
    pub field: Option<(String, String)>,
}

fn renamed(by: &Option<(String, String)>, old: &str, new: &str) -> bool {
    old == new || by.as_ref().is_some_and(|(o, n)| o == old && n == new)
}

impl Renaming {
    /// Whether the global `old` of a term is `new` afterwards. The names of a rename are those of the text; which of two declarations
    /// one means, [`OWN`] says in the term. Where there is only one, it can have the mark before and not afterwards, as another one
    /// that had to be kept apart from the library has got its new name.
    pub fn global(&self, old: &str, new: &str) -> bool {
        let twice = |n: &str| n.match_indices('.').map(|(i, _)| i).chain([n.len()]).any(|i| self.twice.contains(&n[..i]));
        let (was, is) = (written(old), written(new));
        let library = twice(&was) && !old.contains(OWN);
        let to = self.globals.get(&*was).filter(|_| !library).map_or(&*was, String::as_str);
        to == is && (!twice(to) || library != new.contains(OWN))
    }

    /// Whether `new` is `old` with the new names, whatever its variables are called. In a `derived`
    /// one the names of types, constructors and fields are in strings too, which it shows or reads.
    pub fn same(&self, old: &Decl, new: &Decl, derived: bool) -> bool {
        let head = |d: &Decl| match d {
            Decl::Data(d) => format!("{:?} {:?}", d.sort, mults(&d.params)),
            Decl::Fn(_) | Decl::Rec(_) => {
                d.fns().map(|f| format!("{:?} {:?} {} {};", f.kind, mults(&f.params), f.export, f.constant)).collect()
            }
            Decl::Extern(e) => format!("{:?} {:?} {:?}", e.kind, mults(&e.params), e.link),
            Decl::TypeConst(t) => format!("{:?} {:?}", t.sort, mults(&t.params)),
            Decl::Axiom(_) => String::new(),
        };
        if std::mem::discriminant(old) != std::mem::discriminant(new)
            || head(old) != head(new)
            || old.names().zip(new.names()).any(|(a, b)| !self.global(a, b))
            || old.fns().zip(new.fns()).any(|(a, b)| match (&a.member, &b.member) {
                (Some(a), Some(b)) => {
                    a.of.is_some() != b.of.is_some()
                        || a.of.iter().zip(&b.of).any(|(a, b)| !self.global(a, b))
                        || !self.global(&a.member, &b.member)
                }
                (a, b) => a.is_some() != b.is_some(),
            })
        {
            return false;
        }
        if let (Decl::Data(a), Decl::Data(b)) = (old, new) {
            let fields = |a: &[vow_core::Param], b: &[vow_core::Param]| {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.mult == b.mult && renamed(&self.field, &a.name, &b.name))
            };
            let ctors = a.ctors.iter().zip(&b.ctors);
            if a.ctors.len() != b.ctors.len()
                || !ctors.into_iter().all(|(a, b)| renamed(&self.constructor, &a.name, &b.name) && fields(&a.fields, &b.fields))
            {
                return false;
            }
        }
        let (a, b) = (roots(old), roots(new));
        let mut open: Vec<(TermRef, TermRef)> = a.iter().cloned().zip(b.iter().cloned()).collect();
        if a.len() != b.len() {
            return false;
        }
        // The kernel uses a term in several places without copying it.
        let mut seen: HashSet<(*const Term, *const Term)> = HashSet::new();
        while let Some((a, b)) = open.pop() {
            if Rc::strong_count(&a) > 1 && !seen.insert((Rc::as_ptr(&a), Rc::as_ptr(&b))) {
                continue;
            }
            let (x, y) = (children(&a), children(&b));
            if x.len() != y.len() || !(self.same_head(&a, &b) || derived && self.same_words(&a, &b)) {
                return false;
            }
            open.extend(x.into_iter().zip(y));
            if let (Term::Match { scrut_ty: Some(a), .. }, Term::Match { scrut_ty: Some(b), .. }) = (&*a, &*b) {
                open.push((a.clone(), b.clone()));
            }
        }
        true
    }

    /// Whether `a` and `b` are the last parts of a global and its new name. In a text the parts of a name are words.
    fn last_of(&self, a: &str, b: &str) -> bool {
        let last = |n: &str| n.rsplit('.').next().map(str::to_string);
        self.globals.iter().any(|(old, new)| last(old).as_deref() == Some(a) && last(new).as_deref() == Some(b))
    }

    /// Whether two strings are the same but for the names in them.
    fn same_words(&self, a: &Term, b: &Term) -> bool {
        let (Term::Str { bytes: a, .. }, Term::Str { bytes: b, .. }) = (a, b) else { return false };
        let (Ok(a), Ok(b)) = (std::str::from_utf8(a), std::str::from_utf8(b)) else { return false };
        let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let between = |s: &str| s.replace(word, "");
        let words = |s: &str| s.split(|c| !word(c)).map(str::to_string).collect::<Vec<_>>();
        let (x, y) = (words(a), words(b));
        between(a) == between(b)
            && x.len() == y.len()
            && x.iter().zip(&y).all(|(a, b)| renamed(&self.constructor, a, b) || renamed(&self.field, a, b) || self.last_of(a, b))
    }

    /// Whether two terms are the same but for the terms in them.
    fn same_head(&self, a: &Term, b: &Term) -> bool {
        match (a, b) {
            (Term::Var { idx: a, .. }, Term::Var { idx: b, .. }) => a == b,
            (Term::Global { name: a, .. }, Term::Global { name: b, .. }) => self.global(a, b),
            (Term::Type { level: a, .. }, Term::Type { level: b, .. }) => a == b,
            (Term::Int { value: a, .. }, Term::Int { value: b, .. }) => a == b,
            (Term::Str { bytes: a, .. }, Term::Str { bytes: b, .. }) => a == b,
            (Term::Float { bits: a, .. }, Term::Float { bits: b, .. }) => a == b,
            (Term::Pi { mult: a, .. }, Term::Pi { mult: b, .. }) | (Term::Lam { mult: a, .. }, Term::Lam { mult: b, .. }) => a == b,
            (Term::Let { mult: a, ty: t, run: r, .. }, Term::Let { mult: b, ty: u, run: s, .. }) => {
                a == b && t.is_some() == u.is_some() && r == s
            }
            (
                Term::Match { eq_name: p, motive: m, arms: x, scrut_ty: t, borrow: r, .. },
                Term::Match { eq_name: q, motive: n, arms: y, scrut_ty: u, borrow: s, .. },
            ) => {
                let same = |(a, b): (&vow_core::Arm, &vow_core::Arm)| {
                    renamed(&self.constructor, &a.ctor, &b.ctor) && a.binders.len() == b.binders.len() && a.mults == b.mults
                };
                let arms = x.len() == y.len() && x.iter().zip(y).all(same);
                arms && p.is_some() == q.is_some() && m.is_some() == n.is_some() && t.is_some() == u.is_some() && r == s
            }
            (Term::Loop { vars: a, .. }, Term::Loop { vars: b, .. }) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.mult == b.mult)
            }
            // The member of an interface has a dot in its name.
            (Term::Field { field: a, .. }, Term::Field { field: b, .. }) if a.contains('.') => self.global(a, b),
            (Term::Field { field: a, .. }, Term::Field { field: b, .. }) => renamed(&self.field, a, b),
            (Term::ByType { form: a, .. }, Term::ByType { form: b, .. }) => a == b,
            (Term::App { .. }, Term::App { .. })
            | (Term::Eq { .. }, Term::Eq { .. })
            | (Term::Refl { .. }, Term::Refl { .. })
            | (Term::EqElim { .. }, Term::EqElim { .. })
            | (Term::Hole { .. }, Term::Hole { .. })
            | (Term::LeftOut { .. }, Term::LeftOut { .. })
            | (Term::Own { .. }, Term::Own { .. })
            | (Term::Auto { .. }, Term::Auto { .. })
            | (Term::Continue { .. }, Term::Continue { .. })
            | (Term::Break { .. }, Term::Break { .. }) => true,
            _ => false,
        }
    }
}

fn mults(ps: &[vow_core::Param]) -> Vec<vow_core::Mult> {
    ps.iter().map(|p| p.mult).collect()
}
