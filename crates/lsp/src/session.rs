//! What a session knows, in terms of files and bytes: the answers that the server gives to an
//! editor and `vow query` to an agent.

use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use vow_core::Decl;
use vow_kernel::{Look, Variable};
use vow_syntax::{Derived, Tok, Token, DERIVE_WORDS, RETURNED};

use crate::engine::{Engine, Loaded, Stage};
use crate::names::{Binder, Names, Role, Site, SiteKind, Use, UseKind};
use crate::outline::{path, range, Kind};
use crate::program::{FileView, Made, Reference, Target, Types, View};
use crate::reach::Uncovered;
use crate::text::Lines;

/// The files of a workspace that are looked at.
pub(crate) const MAX_FILES: usize = 10_000;

/// The names of what a word of a `derive` wrote that are listed at it.
const MAX_NAMES: usize = 12;

/// The request was cancelled, or a text changed before there was an answer.
#[derive(Debug, PartialEq, Eq)]
pub struct Stopped;

/// A program of the workspace.
pub struct Candidate {
    pub root: PathBuf,
    pub view: View,
    pub loaded: Rc<Loaded>,
}

pub type Stop<'a> = &'a dyn Fn() -> bool;

/// A piece of a file.
#[derive(Clone)]
pub struct Place {
    pub canon: PathBuf,
    pub names: Rc<Names>,
    pub range: Range<usize>,
}

pub struct Hover {
    pub range: Range<usize>,
    /// In the notation of the language: `x: T`, a goal, or a declaration.
    pub code: String,
    /// Whether it is a declaration.
    pub declaration: bool,
    pub comment: String,
}

/// A declaration for a list. Constructors and what is derived are the children of a type.
pub struct Symbol {
    pub name: String,
    pub kind: SiteKind,
    /// How many constructors the type has.
    pub constructors: usize,
    pub signature: String,
    pub comment: String,
    pub at: Range<usize>,
    pub whole: Range<usize>,
    pub children: Vec<Symbol>,
}

pub struct Session {
    pub engine: Engine,
    /// The folders that the editor has open.
    pub folders: Vec<PathBuf>,
    prelude: Vec<(PathBuf, Rc<Names>)>,
    primitives: Rc<Vec<(String, String)>>,
    /// By the address of the text, which `Names` keeps alive.
    names: HashMap<*const u8, Rc<Names>>,
    /// The names in what the `derive`s of a program made in one file, by the address of that.
    made: HashMap<*const Derived, MadeTexts>,
    /// The lines of the text that was asked for last.
    lines: Option<(Rc<str>, Rc<Lines>)>,
}

/// What the `derive`s of a program made in one file: each text with its names, and which of `all` it is a part of.
type MadeTexts = (Rc<[Derived]>, Vec<(usize, String, String, Rc<Names>)>);

fn stopped<T>(found: Option<T>, stop: Stop) -> Result<Option<T>, Stopped> {
    if found.is_none() && stop() {
        return Err(Stopped);
    }
    Ok(found)
}

/// The operations of the module `module` that a `provide S = module` gives in the text of `names`.
/// Nothing declares such a name.
fn operations(view: &View, names: &Names, module: &str) -> Option<String> {
    let (service, _) = names.provided.iter().find(|(_, m)| m == module)?;
    let sites = view.visible(view.root).flat_map(|f| &view.files[f].names.sites).filter(|s| s.kind == SiteKind::Operation);
    let named = sites.filter_map(|s| s.name.strip_prefix(&**service)?.strip_prefix('.'));
    let written = named.filter_map(|op| {
        let target = view.global(view.root, &format!("{module}.{op}"))?;
        Some(view.text_of(target).names.signature(view.site(target)?.item).to_string())
    });
    let all: Vec<String> = written.collect();
    (!all.is_empty()).then(|| all.join("\n"))
}

/// What the word of a `derive` at the bytes `at` of the root wrote, if it is a function of the program.
fn made_at(view: &View, at: &Range<usize>) -> Option<String> {
    let texts = view.files.iter().filter(|f| f.made.as_ref().is_some_and(|m| m.host == view.root && m.at == *at));
    let names: Vec<String> = texts.flat_map(|f| &f.names.items).filter_map(|i| Some(format!("`{}`", i.name.as_ref()?.0))).collect();
    let more = if names.len() > MAX_NAMES { format!(" and {} more", names.len() - MAX_NAMES) } else { String::new() };
    (!names.is_empty()).then(|| format!("It wrote {}{more}.", names[..names.len().min(MAX_NAMES)].join(", ")))
}

/// The types in the declaration around byte `at` of the file of `stage`, if it checked.
fn types_in(stage: &Stage, at: usize) -> Option<Types> {
    let around = |d: &Decl| d.span().start as usize <= at && at <= d.span().end as usize;
    let decl = stage.report.decls.iter().filter_map(|c| c.elab.as_ref()).find(|d| around(d))?;
    Some(Types::of(decl))
}

/// The declarations that `texts` have for the type `data`: each name, and the declaration without
/// its body in one line.
pub fn written(texts: &[Derived], data: &str) -> Vec<(String, String)> {
    let names = texts.iter().filter(|d| d.data == data).map(|d| Names::of(d.text.as_str().into()));
    names
        .flat_map(|n| {
            n.items.iter().enumerate().filter_map(|(i, item)| Some((item.name.clone()?.0, one_line(n.signature(i))))).collect::<Vec<_>>()
        })
        .collect()
}

/// `text` in one line.
pub fn one_line(text: &str) -> String {
    text.lines()
        .map(|l| l.split("//").next().unwrap_or(l))
        .flat_map(str::split_whitespace)
        .collect::<Vec<_>>()
        .join(" ")
        .replace("( ", "(")
        .replace(", )", ")")
        .replace(", }", " }")
}

/// The bytes of `Rank(Seat)` in the instance `span` of `text`, when it is written that far.
fn head_of_instance(text: &str, span: &Range<usize>) -> Option<Range<usize>> {
    let tokens = vow_syntax::tokens(&text[span.clone()]);
    let (_, name, mut i) = path(&tokens, 1)?;
    let mut depth = 0;
    loop {
        match tokens.get(i)?.tok {
            Tok::LParen => depth += 1,
            Tok::RParen => depth -= 1,
            Tok::Eof | Tok::LBrace => return None,
            _ => {}
        }
        if depth == 0 {
            return Some(span.start + name.start..span.start + range(&tokens[i]).end);
        }
        i += 1;
    }
}

impl Session {
    pub fn new(engine: Engine) -> Session {
        let prelude = engine.host().prelude().iter().map(|(path, text)| (PathBuf::from(path), Rc::new(Names::of(Rc::from(*text)))));
        let prelude = prelude.collect();
        let primitives = Rc::new(vow_kernel::Env::primitives());
        Session { engine, folders: Vec::new(), prelude, primitives, names: HashMap::new(), made: HashMap::new(), lines: None }
    }

    pub fn names(&mut self, text: &Rc<str>) -> Rc<Names> {
        if let Some(n) = self.names.get(&text.as_ptr()).filter(|n| Rc::ptr_eq(&n.text, text)) {
            return n.clone();
        }
        // A text that nobody else has, such as that before the last keystroke, is never asked for
        // again. The tables of a file are many times larger than the file.
        self.names.retain(|_, n| Rc::strong_count(&n.text) > 1);
        let names = Rc::new(Names::of(text.clone()));
        self.names.insert(text.as_ptr(), names.clone());
        names
    }

    pub fn lines(&mut self, text: &Rc<str>) -> Rc<Lines> {
        if let Some((_, lines)) = self.lines.as_ref().filter(|(t, _)| Rc::ptr_eq(t, text)) {
            return lines.clone();
        }
        let lines = Rc::new(Lines::new(text));
        self.lines = Some((text.clone(), lines.clone()));
        lines
    }

    /// The names in what `all`, the `derive`s in one file, stand for, as far as functions of the program made it.
    fn made_texts(&mut self, all: &Rc<[Derived]>) -> &[(usize, String, String, Rc<Names>)] {
        let key = all.as_ptr();
        if !self.made.contains_key(&key) {
            // The key is the address of something that nobody else has.
            self.made.retain(|_, (kept, _)| Rc::strong_count(kept) > 1);
            let each = all.iter().enumerate().flat_map(|(i, d)| d.all().map(move |t| (i, t)));
            let made = each.filter(|(_, t)| !DERIVE_WORDS.contains(&t.word.as_str()));
            let texts = made.map(|(i, t)| (i, t.word.clone(), t.data.clone(), Rc::new(Names::of(t.text.as_str().into())))).collect();
            self.made.insert(key, (all.clone(), texts));
        }
        self.made.get(&key).map_or(&[], |m| &m.1)
    }

    /// The files of `loaded` with their names, and after them what `derived` says that the `derive`s in a file stand for.
    pub fn view_of(&mut self, loaded: &Loaded, derived: &[(u32, Rc<[Derived]>)]) -> View {
        let all: Vec<u32> = (0..self.prelude.len() as u32).collect();
        let prelude = self.prelude.iter().enumerate().map(|(i, (canon, names))| FileView {
            file: i as u32,
            canon: canon.clone(),
            library: true,
            fixed: true,
            visible: all.clone(),
            names: names.clone(),
            made: None,
        });
        let mut files: Vec<FileView> = prelude.collect();
        for f in &loaded.files {
            files.push(FileView {
                file: f.file,
                canon: self.engine.path(f.file).unwrap_or(Path::new("")).to_path_buf(),
                library: f.library,
                fixed: f.fixed,
                visible: f.visible.clone(),
                names: self.names(&f.text),
                made: None,
            });
        }
        let mut view = View { files, primitives: self.primitives.clone(), root: all.len() };
        for f in 0..view.files.len() {
            let names = view.files[f].names.clone();
            let elsewhere = |n: &str| matches!(view.whole(f, n, n.contains('.').then_some(0)), Some(Target::Site(g, _)) if g != f);
            let member = |n: &str| view.global(f, n).and_then(|t| view.site(t)).is_some_and(|s| s.kind == SiteKind::Operation);
            view.files[f].names = names.among(elsewhere, member);
        }
        for (file, derived) in derived {
            let Some(host) = view.position(*file) else { continue };
            for (index, word, data, names) in self.made_texts(derived) {
                // The text can have changed since.
                let own = &view.files[host];
                let Some((item, at)) = own.names.word_of(&derived[*index].data, &derived[*index].word) else { continue };
                let made = Made { host, item, at, all: derived.clone(), index: *index, word: word.clone(), data: data.clone() };
                let (canon, visible) = (own.canon.clone(), own.visible.clone());
                let (library, fixed) = (own.library, own.fixed);
                view.files.push(FileView { file: *file, canon, library, fixed, visible, names: names.clone(), made: Some(made) });
            }
        }
        view
    }

    /// The files of `loaded` with a `derive` that is a function of the program.
    fn with_made(&mut self, loaded: &Loaded) -> Vec<(u32, Rc<str>)> {
        loaded.files.iter().filter(|f| self.names(&f.text).has_made()).map(|f| (f.file, f.text.clone())).collect()
    }

    /// The program of the open file `path`, with what is known by now of what its `derive`s make.
    pub fn view(&mut self, path: &Path) -> Option<View> {
        let loaded = self.engine.program(path)?;
        if loaded.files.is_empty() {
            return None;
        }
        let files = self.with_made(&loaded);
        let made: Vec<_> = files.iter().filter_map(|(f, _)| Some((*f, self.engine.derived_before(path, *f)?))).collect();
        Some(self.view_of(&loaded, &made))
    }

    /// [`Session::view`], after the `derive`s in the files that it imports have run, and with `own` those in the file itself, too.
    pub fn settled(&mut self, path: &Path, own: bool, stop: Stop) -> Result<Option<View>, Stopped> {
        let Some(loaded) = self.engine.program(path) else { return Ok(None) };
        let root = loaded.root().map(|f| f.file);
        for (file, text) in self.with_made(&loaded) {
            if (own || Some(file) != root) && self.engine.derived(path, file, &text, stop).is_none() && stop() {
                return Err(Stopped);
            }
        }
        Ok(self.view(path))
    }

    /// The program `loaded`, which no editor has open, with what its `derive`s make.
    pub fn view_alone(&mut self, loaded: &Loaded) -> View {
        let made = if self.with_made(loaded).is_empty() {
            Vec::new()
        } else {
            self.engine.front(loaded, false).into_iter().map(|f| (f.file, f.derived.into())).collect()
        };
        self.view_of(loaded, &made)
    }

    pub fn place(&self, view: &View, target: Target) -> Place {
        let (file, range) = view.place(target);
        Place { canon: file.canon.clone(), names: file.names.clone(), range }
    }

    /// The types in the declaration around byte `at` of `file`, in the program of the open file
    /// `path`, if it checked.
    pub fn types(&mut self, path: &Path, file: &FileView, at: usize, stop: Stop) -> Result<Option<Types>, Stopped> {
        let analysis = self.engine.complete(path, stop).ok_or(Stopped)?;
        let stage = analysis.stages.iter().find(|s| s.report.file == file.file && s.report.text == file.names.text);
        Ok(stage.and_then(|s| types_in(s, at)))
    }

    /// What is named at byte `at` of the open file `path`.
    pub fn named(&mut self, path: &Path, at: usize, stop: Stop) -> Result<Option<(View, Reference)>, Stopped> {
        let Some(mut view) = self.view(path) else { return Ok(None) };
        // What was made is waited for where it can matter.
        let sure = |v: &View| {
            let Some((u, _)) = v.root().names.use_at(at) else { return true };
            let found = v.refers(v.root, u, None).into_iter().rfind(|r| r.at.start <= at && at <= r.at.end);
            found.is_some_and(|r| r.targets.len() == 1 && !v.is_open(v.root, &r) && v.made(r.targets[0]).is_none())
        };
        if view.files.iter().any(|f| f.names.has_made()) && !sure(&view) {
            let Some(settled) = self.settled(path, true, stop)? else { return Ok(None) };
            view = settled;
        }
        let root = view.root();
        let around = |r: &Range<usize>| r.start <= at && at <= r.end;
        let at_root = |t| view.place(t).1;
        let sites = (0..root.names.sites.len()).map(|i| Target::Site(view.root, i));
        let binders = (0..root.names.binders.len()).map(|i| Target::Binder(view.root, i));
        if let Some(t) = sites.clone().chain(binders).find(|t| around(&at_root(*t))) {
            // A word of a `derive` clause declares several.
            let same = sites.filter(|s| *s != t && at_root(*s) == at_root(t));
            let reference = Reference { at: at_root(t), targets: [t].into_iter().chain(same).collect() };
            return Ok(Some((view, reference)));
        }
        let Some((u, _)) = root.names.use_at(at) else { return Ok(None) };
        let find = |types: Option<&Types>| view.refers(view.root, u, types).into_iter().rfind(|r| around(&r.at));
        let mut found = find(None);
        if found.as_ref().is_some_and(|r| view.is_open(view.root, r)) {
            if let Some(types) = self.types(path, root, at, stop)? {
                found = find(Some(&types));
            }
        }
        Ok(found.map(|r| (view, r)))
    }

    /// What the checker knows at `at` of the open file `path`.
    pub fn look(&mut self, path: &Path, at: Range<usize>, stop: Stop) -> Result<Option<Look>, Stopped> {
        let Some(text) = self.engine.text(path).cloned() else { return Ok(None) };
        stopped(self.engine.look(path, &text, at, stop), stop)
    }

    /// The variable `binder` of the open file `path` with its type.
    fn variable(&mut self, path: &Path, names: &Names, binder: &Binder, stop: Stop) -> Result<Option<Variable>, Stopped> {
        // Where it comes into scope, and where it is used, if nothing is known there.
        let first = names.tokens.partition_point(|t| range(t).start < binder.scope.start);
        let mut places: Vec<Range<usize>> = Vec::new();
        if matches!(binder.role, Role::Parameter | Role::Proof) {
            // The header goes on behind it: in the body, the first branch or the first arm.
            let within: Vec<&Token> = names.tokens[first..].iter().take_while(|t| range(t).end <= binder.scope.end).collect();
            let mut depth = 0;
            let body = within.iter().position(|t| {
                match t.tok {
                    Tok::LParen => depth += 1,
                    Tok::RParen => depth -= 1,
                    _ => {}
                }
                t.tok == Tok::LBrace && depth <= 0
            });
            if let Some(b) = body {
                let arms = binder.role == Role::Proof && names.matches.iter().any(|m| m.arms.start == range(within[b]).start);
                let start = if arms { within.iter().position(|t| t.tok == Tok::FatArrow) } else { Some(b) };
                places.extend(start.and_then(|s| within.get(s + 1)).map(|t| range(t)));
            }
        }
        if binder.role != Role::Proof {
            places.extend(names.tokens.get(first).map(range));
        }
        let uses = names.uses.iter().filter(|u| matches!(u.kind, UseKind::Path { variable: Some(v) } if names.binders[v].at == binder.at));
        places.extend(uses.take(1).map(|u| u.parts[0].clone()));
        for at in places {
            let look = self.look(path, at, stop)?;
            if let Some(v) = look.and_then(|l| l.scope.into_iter().rfind(|v| v.written == binder.name)) {
                return Ok(Some(v));
            }
        }
        Ok(None)
    }

    /// The function of C that gives what is named at byte `at` and no text declares, and the bytes of that name.
    fn results_of_c(&mut self, path: &Path, at: usize, stop: Stop) -> Result<Option<(View, Reference)>, Stopped> {
        let Some(view) = self.view(path) else { return Ok(None) };
        let names = view.root().names.clone();
        let Some((u, part)) = names.use_at(at) else { return Ok(None) };
        let types = self.types(path, view.root(), at, stop)?;
        let found = types.and_then(|t| view.results_of(view.root, u, part, &t));
        Ok(found.map(|t| (view, Reference { at: u.parts[part].clone(), targets: vec![t] })))
    }

    /// The type of the variable or field that is used at byte `at`.
    fn type_at(&mut self, path: &Path, names: &Names, at: usize, stop: Stop) -> Result<Option<String>, Stopped> {
        let Some((u, part)) = names.use_at(at).filter(|(u, _)| !matches!(u.kind, UseKind::Changed { .. })) else { return Ok(None) };
        let look = self.look(path, u.at(), stop)?;
        let ty = look.and_then(|l| if u.kind == UseKind::Field { l.types.last().cloned() } else { l.types.get(part).cloned() });
        Ok(ty.map(|t| t.text))
    }

    pub fn hover(&mut self, path: &Path, at: usize, stop: Stop) -> Result<Option<Hover>, Stopped> {
        let Some(names) = self.engine.text(path).cloned().map(|t| self.names(&t)) else { return Ok(None) };
        let hole = names.tokens.iter().position(|t| matches!(t.tok, Tok::Question | Tok::Auto) && range(t).contains(&at));
        if let Some(i) = hole {
            let place = range(&names.tokens[i]);
            let look = self.look(path, place.clone(), stop)?;
            // One that passes a failure on: what it does then.
            let code = look.and_then(|l| {
                if vow_syntax::passes_on(&names.tokens, i) {
                    (!l.passed.is_empty()).then(|| l.passed.join("\n"))
                } else {
                    goal(&l)
                }
            });
            return Ok(code.map(|code| Hover { range: place, code, declaration: false, comment: String::new() }));
        }
        let Some((view, found)) = self.named(path, at, stop)? else {
            let own = names.use_at(at).filter(|(u, _)| matches!(u.kind, UseKind::Path { variable: None }));
            if let Some((u, meaning)) = own.and_then(|(u, _)| Some((u, names.c_word(u)?))) {
                return Ok(Some(Hover { range: u.at(), code: u.path.clone(), declaration: false, comment: format!("{meaning}.") }));
            }
            if let Some((range, site)) = names.itself(at) {
                let code = format!("self: {}", names.refined(site.item).unwrap_or_default());
                let comment = format!("The value that the condition of `{}` is about.", site.name);
                return Ok(Some(Hover { range, code, declaration: false, comment }));
            }
            let typed = own.zip(self.view(path)).and_then(|((u, _), v)| {
                let primitive = v.primitive(&u.path).map(|t| format!("{}: {t}", u.path));
                Some((u.at(), primitive.or_else(|| operations(&v, &names, &u.path))?))
            });
            return Ok(typed.map(|(range, code)| Hover { range, code, declaration: false, comment: String::new() }));
        };
        let undeclared = found.targets.is_empty();
        let (view, found) = if undeclared { self.results_of_c(path, at, stop)?.unwrap_or((view, found)) } else { (view, found) };
        let Some(target) = found.targets.first().copied() else { return Ok(None) };
        let typed = |code: String| Ok(Some(Hover { range: found.at.clone(), code, declaration: false, comment: String::new() }));
        if undeclared && names.text[found.at.clone()] == *RETURNED {
            if let Some(ty) = self.type_at(path, &names, at, stop)? {
                return typed(format!("{RETURNED}: {ty}"));
            }
        }
        if let Some(site) = view.site(target) {
            let file = view.text_of(target);
            if let SiteKind::Derived { .. } = site.kind {
                let texts = if file.made.is_some() { None } else { self.engine.derived(path, file.file, &file.names.text, stop) };
                if texts.is_none() && file.made.is_none() && stop() {
                    return Err(Stopped);
                }
                let data = site.name.rsplit_once('.').map_or("", |n| n.0);
                let texts = file.made.as_ref().map(Made::inner).or(texts.as_deref());
                let written = written(texts.unwrap_or_default(), data);
                let meant = found
                    .targets
                    .iter()
                    .filter_map(|t| view.site(*t))
                    .filter_map(|s| Some(written.iter().find(|w| w.0 == s.name)?.1.clone()));
                let code = meant.collect::<Vec<_>>().join("\n");
                let comment = format!("Written by `derive ({})` of `{data}`.", &file.names.text[site.at.clone()]);
                return Ok((!code.is_empty()).then(|| Hover { range: found.at.clone(), code, declaration: true, comment }));
            }
            let item = &file.names.items[site.item];
            let mut comment = file.names.comment_above(item.span.start);
            let more = match &file.made {
                Some(made) => Some(format!("Written by `derive ({})` of `{}`.", made.word, made.data)),
                None => made_at(&view, &found.at),
            };
            if let Some(more) = more {
                comment = if comment.is_empty() { more } else { format!("{comment}\n\n{more}") };
            }
            let code =
                if site.kind == SiteKind::Operation { file.names.declaration(site) } else { file.names.signature(site.item).to_string() };
            return Ok(Some(Hover { range: found.at.clone(), code, declaration: true, comment }));
        }
        let Some(binder) = view.binder(target) else { return Ok(None) };
        let written = &names.text[found.at.clone()];
        // The type at a use can be more special than that of the declaration.
        if let Some(ty) = self.type_at(path, &names, at, stop)? {
            return typed(format!("{written}: {ty}"));
        }
        if let Role::Field(site) = binder.role {
            let file = view.text_of(target);
            return typed(one_line(&file.names.text[file.names.sites[site].whole.clone()]));
        }
        if binder.role == Role::Parameter && view.made(target).is_some() {
            return typed(format!("{written}: {}", view.text_of(target).names.typed(binder.at.end)));
        }
        if let Role::Result(item) = binder.role {
            let file = view.text_of(target);
            let ty = file.names.results(item).into_iter().find(|r| r.0 == binder.name).map(|r| r.1);
            return typed(format!("{written}: {}", ty.unwrap_or_default()));
        }
        match self.variable(path, &names, binder, stop)? {
            Some(v) => typed(Variable { name: v.written.clone(), ..v }.to_string()),
            None => Ok(None),
        }
    }

    pub fn definition(&mut self, path: &Path, at: usize, stop: Stop) -> Result<Vec<Place>, Stopped> {
        let Some(view) = self.view(path) else { return Ok(Vec::new()) };
        if let Some((import, _)) = view.root().names.imports.iter().find(|(_, r)| r.contains(&at)) {
            let file = self.imported(&view, path, import);
            return Ok(file.map(|f| Place { canon: f.canon.clone(), names: f.names.clone(), range: 0..0 }).into_iter().collect());
        }
        let Some((view, found)) = self.named(path, at, stop)? else {
            // `self` in the condition of a type stands for a value of the type.
            let root = view.root();
            let place = |(_, site): (_, &Site)| Place { canon: root.canon.clone(), names: root.names.clone(), range: site.at.clone() };
            return Ok(root.names.itself(at).map(place).into_iter().collect());
        };
        let (view, found) =
            if found.targets.is_empty() { self.results_of_c(path, at, stop)?.unwrap_or((view, found)) } else { (view, found) };
        let mut places: Vec<Place> = found.targets.iter().map(|t| self.place(&view, *t)).collect();
        places.dedup_by(|a, b| a.canon == b.canon && a.range == b.range);
        Ok(places)
    }

    /// The file that `import` in the file `path` means.
    fn imported<'v>(&self, view: &'v View, path: &Path, import: &str) -> Option<&'v FileView> {
        let mut files = view.files.iter();
        if let Some(rest) = import.strip_prefix("pkg:").and_then(|p| Some(p.split_once('/')?.1)) {
            return files.find(|f| f.canon.ends_with(rest) && f.canon != path);
        }
        let own = crate::engine::identity(&path.parent()?.join(import));
        files.find(|f| f.canon == own).or_else(|| {
            let module = import.strip_prefix("std/")?;
            view.files.iter().find(|f| f.library && f.canon.ends_with(module))
        })
    }

    /// The files of the workspace, in order.
    pub fn workspace(&self) -> Vec<PathBuf> {
        let mut out = Vec::new();
        let mut dirs = self.folders.clone();
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
                let name = entry.file_name();
                let name = name.to_string_lossy();
                // Links to directories can lead in circles.
                let Ok(kind) = entry.file_type() else { continue };
                if kind.is_dir() && !name.starts_with('.') && name != "target" && name != "node_modules" {
                    dirs.push(entry.path());
                } else if name.ends_with(".vow") && out.len() < MAX_FILES {
                    let file = crate::engine::identity(&entry.path());
                    // A link can lead to anything, and out of the workspace.
                    let ours = kind.is_file() || kind.is_symlink() && file.is_file() && self.folders.iter().any(|f| file.starts_with(f));
                    out.extend(ours.then_some(file));
                }
            }
        }
        out.extend(self.engine.open_files());
        out.sort();
        out.dedup();
        out
    }

    /// The text of `path`: as it is open, or on disk.
    pub fn text(&self, path: &Path) -> Option<Rc<str>> {
        match self.engine.text(path) {
            Some(t) => Some(t.clone()),
            None => crate::disk::read_to_string(path).ok().map(Rc::from),
        }
    }

    /// The program of the open file `path`, with all that its `derive`s make.
    pub fn candidate(&mut self, path: &Path, stop: Stop) -> Result<Option<Candidate>, Stopped> {
        let Some(view) = self.settled(path, true, stop)? else { return Ok(None) };
        Ok(self.engine.program(path).map(|loaded| Candidate { root: path.to_path_buf(), view, loaded }))
    }

    /// The uses in file `file` of `program` that refer to one of `targets`, and whether that is certain.
    /// The file is the root, unless the program is open.
    pub fn uses(&mut self, program: &Candidate, file: usize, targets: &[Target], stop: Stop) -> Result<Vec<(Range<usize>, bool)>, Stopped> {
        let (path, view) = (&*program.root, &program.view);
        let names = &view.files[file].names;
        let refers = |u: &Use, types: Option<&Types>| {
            let mut found = view.refers(file, u, types);
            found.retain(|r| r.targets.iter().any(|t| targets.contains(t)));
            found
        };
        let certain = |r: Reference, typed: bool| {
            let certain = if typed { r.targets.len() == 1 } else { !view.is_open(file, &r) };
            (r.at, certain)
        };
        let (mut out, mut open) = (Vec::new(), Vec::new());
        for u in &names.uses {
            let found = refers(u, None);
            if found.iter().any(|r| view.is_open(file, r)) {
                open.push(u);
            } else {
                out.extend(found.into_iter().map(|r| certain(r, false)));
            }
        }
        if open.is_empty() {
            return Ok(out);
        }
        // Only a member needs types, and the types of the declaration it is in.
        let stage = if self.engine.is_open(path) { None } else { self.engine.root_stage(&program.loaded, stop) };
        if stage.is_none() && stop() {
            return Err(Stopped);
        }
        let mut types: HashMap<usize, Option<Types>> = HashMap::new();
        let look = |session: &mut Session| {
            for u in open {
                let at = u.at().start;
                let item = names.item_at(at).unwrap_or_default();
                if let std::collections::hash_map::Entry::Vacant(e) = types.entry(item) {
                    e.insert(match &stage {
                        Some(s) => types_in(s, at),
                        None => session.types(path, &view.files[file], at, stop)?,
                    });
                }
                out.extend(refers(u, types[&item].as_ref()).into_iter().map(|r| certain(r, types[&item].is_some())));
            }
            Ok(())
        };
        if stage.is_some() {
            look(self)?;
        } else {
            self.while_open(path, look)?;
        }
        out.sort_by_key(|(r, _)| r.start);
        Ok(out)
    }

    /// Does `f` with `path` open. One that no editor has open is closed afterwards.
    fn while_open<T>(&mut self, path: &Path, f: impl FnOnce(&mut Session) -> T) -> T {
        let ours = if self.engine.is_open(path) { None } else { self.text(path) };
        let Some(text) = ours else { return f(self) };
        self.engine.set_text(path, &path.to_string_lossy(), text);
        // Nor does it stay open when something panics.
        let done = catch_unwind(AssertUnwindSafe(|| f(self)));
        self.engine.close(path);
        done.unwrap_or_else(|panic| resume_unwind(panic))
    }

    /// Where what is named at `at` is used in the workspace, and the files that may use it and
    /// whose programs do not load.
    pub fn references(&mut self, path: &Path, at: usize, declaration: bool, stop: Stop) -> Result<(Vec<Place>, Vec<Uncovered>), Stopped> {
        let (mut out, mut uncovered) = (Vec::new(), Vec::new());
        let Some((view, found)) = self.named(path, at, stop)? else { return Ok((out, uncovered)) };
        if declaration {
            out.extend(found.targets.iter().map(|t| self.place(&view, *t)));
        }
        let Some(own) = self.candidate(path, stop)? else { return Ok((out, uncovered)) };
        let local = |t: &Target| view.binder(*t).is_some_and(|b| !b.role.is_field());
        let (local, global): (Vec<Target>, Vec<Target>) = found.targets.iter().partition(|t| local(t));
        if !local.is_empty() {
            let uses = self.uses(&own, view.root, &local, stop)?;
            out.extend(uses.into_iter().map(|(range, _)| Place { canon: path.to_path_buf(), names: view.root().names.clone(), range }));
        }
        if !global.is_empty() {
            let name = |t: &Target| view.site(*t).map(|s| &s.name).or(view.binder(*t).map(|b| &b.name));
            let words: Vec<String> = global.iter().filter_map(name).filter_map(|n| Some(n.rsplit('.').next()?.to_string())).collect();
            let declaring: HashSet<PathBuf> = global.iter().map(|t| view.place(*t).0.canon.clone()).collect();
            let mut done: HashSet<PathBuf> = HashSet::new();
            // One search for all: a name that the types do not decide can have many.
            let reached = self.reached(own, &declaring, &words, false, stop)?;
            uncovered = reached.uncovered;
            for (i, program) in reached.programs.into_iter().enumerate() {
                let other = &program.view;
                let targets: Vec<Target> = global.iter().filter_map(|t| view.same_in(*t, other)).collect();
                let files = if i == 0 { other.written() } else { other.root..other.root + 1 };
                for f in files {
                    if !done.insert(other.files[f].canon.clone()) {
                        continue;
                    }
                    let uses = self.uses(&program, f, &targets, stop)?;
                    let file = &other.files[f];
                    out.extend(uses.into_iter().map(|(range, _)| Place { canon: file.canon.clone(), names: file.names.clone(), range }));
                }
            }
        }
        out.sort_by(|a, b| (&a.canon, a.range.start).cmp(&(&b.canon, b.range.start)));
        out.dedup_by(|a, b| a.canon == b.canon && a.range == b.range);
        Ok((out, uncovered))
    }

    /// The declarations of a text.
    pub fn symbols(names: &Names) -> Vec<Symbol> {
        let mut out: Vec<Symbol> = Vec::new();
        for site in &names.sites {
            let member = site.kind.is_member();
            let derived = matches!(site.kind, SiteKind::Derived { .. });
            if site.kind == (SiteKind::Derived { certain: false }) {
                continue;
            }
            let signature = if derived { "derive".to_string() } else { names.declaration(site) };
            let symbol = Symbol {
                name: site.name.clone(),
                kind: site.kind,
                constructors: 0,
                signature: one_line(&signature),
                comment: if member || derived { String::new() } else { names.comment_above(site.whole.start) },
                at: site.at.clone(),
                whole: site.whole.clone(),
                children: Vec::new(),
            };
            match out.last_mut() {
                Some(ty) if member || derived => {
                    ty.constructors += usize::from(site.kind == SiteKind::Constructor);
                    ty.children.push(symbol);
                }
                _ => out.push(symbol),
            }
        }
        // An instance declares no name of its own. It is listed as what it is for, `Rank(Seat)`.
        for item in names.items.iter().filter(|i| i.kind == Kind::Instance) {
            let Some(at) = head_of_instance(&names.text, &item.span) else { continue };
            out.push(Symbol {
                name: names.text[at.clone()].to_string(),
                kind: SiteKind::Interface,
                constructors: 0,
                signature: one_line(&names.text[item.span.start..at.end]),
                comment: names.comment_above(item.span.start),
                at,
                whole: item.span.clone(),
                children: Vec::new(),
            });
        }
        out.sort_by_key(|s| s.whole.start);
        out
    }

    /// What every `derive` in `text`, which is that of the file `shown`, stands for, as far as the
    /// front end understands it.
    pub fn derived_in(&mut self, shown: &str, text: &str) -> Vec<Derived> {
        let loaded = self.engine.read(shown, text, &HashMap::new());
        self.engine.front(&loaded, false).pop().map(|f| f.derived).unwrap_or_default()
    }

    /// The declarations of the workspace whose names contain the letters of `query` in order.
    pub fn workspace_symbols(&mut self, query: &str, limit: usize, stop: Stop) -> Result<Vec<(Symbol, Place)>, Stopped> {
        let matches = |name: &str| {
            let mut name = name.chars().flat_map(char::to_lowercase);
            query.chars().filter(|c| !c.is_whitespace()).flat_map(char::to_lowercase).all(|c| name.any(|n| n == c))
        };
        let mut out = Vec::new();
        for canon in self.workspace() {
            if stop() {
                return Err(Stopped);
            }
            let Some(text) = self.text(&canon) else { continue };
            let names = Rc::new(Names::of(text));
            for s in Session::symbols(&names).into_iter().flat_map(|mut s| std::mem::take(&mut s.children).into_iter().chain([s])) {
                if matches(&s.name) {
                    let place = Place { canon: canon.clone(), names: names.clone(), range: s.at.clone() };
                    out.push((s, place));
                }
                if out.len() == limit {
                    return Ok(out);
                }
            }
        }
        Ok(out)
    }
}

/// The goal and the variables in scope, as the diagnostic of a hole lists them.
pub fn goal(look: &Look) -> Option<String> {
    let goal = format!("goal: {}", look.goal.as_ref()?.text);
    Some([goal].into_iter().chain(look.scope.iter().filter(|v| v.listed).map(Variable::to_string)).collect::<Vec<_>>().join("\n"))
}
