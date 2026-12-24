//! Changes to the text: renaming, and what fixes a diagnostic for certain.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use vow_core::Decl;
use vow_syntax::{codes, Tok};

use crate::complete::constructors;
use crate::engine::{declared, Front};
use crate::names::{Match, Names, Role, Site, SiteKind};
use crate::outline::{self, range};
use crate::program::{Reference, Renaming, Target, View};
use crate::session::{Session, Stop, Stopped};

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

/// Pieces of a text and what replaces them, in the order of the text.
pub type Edits = Vec<(Range<usize>, String)>;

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

/// A change that fixes a diagnostic.
pub struct Action {
    pub title: String,
    /// The diagnostic, by its index in the analysis.
    pub diag: usize,
    pub edits: Edits,
}

/// What the name of a law adds to that of the function or type that it is about. `auto` finds
/// laws in this way.
const LAWS: [&str; 5] = ["_nonneg", "_lo", "_hi", "_is", ".len_nonneg"];

/// Which of `names` are laws, and what they are about.
fn laws(names: &BTreeSet<String>) -> BTreeSet<(String, String)> {
    let pairs = names.iter().flat_map(|n| LAWS.iter().filter_map(move |s| Some((n.clone(), n.strip_suffix(s)?.to_string()))));
    pairs.filter(|(_, of)| names.contains(of)).collect()
}

impl Session {
    /// The one declaration that is named at `at`, if it can get another name.
    fn renamable(&mut self, path: &Path, at: usize, stop: Stop) -> Result<(View, Reference, Target), Refused> {
        let Some((view, found)) = self.named(path, at, stop)? else { return because("there is no name here that can be changed") };
        let name = &view.root().names.text[found.at.clone()];
        if let Some(s) = found.targets.iter().filter_map(|t| view.site(*t)).find(|s| matches!(s.kind, SiteKind::Derived { .. })) {
            return because(format!("`derive` writes `{}`: its name comes from the type", s.name));
        }
        let target = match found.targets.as_slice() {
            [t] => *t,
            [] => return because(format!("it is not known what `{name}` means here")),
            _ => return because(format!("`{name}` can mean several things here: the declaration around it must check first")),
        };
        let file = view.place(target).0;
        if file.fixed {
            let of = if file.library { "the standard library" } else { "a package that was fetched" };
            return because(format!("`{name}` belongs to {of}"));
        }
        Ok((view, found, target))
    }

    /// The bytes of the name at `at`, if it can be renamed.
    pub fn prepare_rename(&mut self, path: &Path, at: usize, stop: Stop) -> Result<Range<usize>, Refused> {
        Ok(self.renamable(path, at, stop)?.1.at)
    }

    /// The changes that give what is named at `at` the name `new`. The program means the same
    /// afterwards: this compares what the compiler makes of it before and after.
    pub fn rename(&mut self, path: &Path, at: usize, new: &str, stop: Stop) -> Result<Vec<FileEdits>, Refused> {
        let (view, _, target) = self.renamable(path, at, stop)?;
        let tokens = vow_syntax::tokens(new);
        let whole = outline::path(&tokens, 0).filter(|(path, at, next)| path == new && at.len() == new.len() && tokens[*next].tok == Tok::Eof);
        let site = view.site(target).cloned();
        let dotted = site.as_ref().is_some_and(|s| !s.kind.is_member());
        if whole.is_none() || new.split('.').any(|p| p == "_") || (!dotted && new.contains('.')) {
            let what = if dotted { "a name, or several with dots between them" } else { "a name without dots" };
            return because(format!("`{new}` is no name: expected {what} that is no keyword"));
        }
        let (file, place) = view.place(target);
        let old = file.names.text[place.clone()].to_string();
        if old == new {
            return Ok(Vec::new());
        }

        let mut renaming = Renaming::default();
        let mut edits: BTreeMap<PathBuf, FileEdits> = BTreeMap::new();
        let mut add = |canon: &Path, names: &Rc<Names>, at: Range<usize>, new: &str| {
            let file = edits.entry(canon.to_path_buf()).or_insert_with(|| FileEdits { canon: canon.to_path_buf(), names: names.clone(), edits: Vec::new() });
            file.edits.push((at, new.to_string()));
        };
        if let Some(b) = view.binder(target).filter(|b| !matches!(b.role, Role::Field(_))) {
            let root = view.root();
            add(&root.canon, &root.names, b.at.clone(), new);
            let Some(own) = self.candidate(path) else { return because("the file is not open") };
            for (at, _) in self.uses(&own, view.root, &[target], stop)? {
                add(&root.canon, &root.names, at, new);
            }
        } else {
            let declaring = file.canon.clone();
            let last = |name: &str| name.rsplit('.').next().unwrap_or(name).to_string();
            // The names of all declarations that change, and what they are called then.
            let mut changes: Vec<(String, String)> = Vec::new();
            match (&site, view.binder(target)) {
                (Some(s), _) if s.kind.is_member() => {
                    let owner = s.name.rsplit_once('.').map_or("", |n| n.0);
                    changes.push((s.name.clone(), format!("{owner}.{new}")));
                    if s.kind == SiteKind::Constructor {
                        renaming.constructor = Some((old.clone(), new.to_string()));
                    }
                }
                (Some(s), _) => changes.push((s.name.clone(), new.to_string())),
                (None, Some(field)) => {
                    let twice = file.names.binders.iter().any(|b| b.role == field.role && b.name == new);
                    if twice {
                        return because(format!("there is a field `{new}` beside it"));
                    }
                    renaming.field = Some((old.clone(), new.to_string()));
                }
                (None, None) => return because("there is no name here that can be changed"),
            }
            let Some(again) = self.candidate(path) else { return because("the file is not open") };
            let programs = self.programs(again, &[target], &[&last(&old), &last(new)], stop)?;
            let mut names: BTreeSet<String> = BTreeSet::new();
            for p in &programs {
                let there = |s: &&Site| s.kind != SiteKind::Derived { certain: false };
                names.extend(p.view.files.iter().flat_map(|f| f.names.sites.iter().filter(there).map(|s| s.name.clone())));
            }
            if dotted {
                // What `auto` finds by the name goes along with it.
                for suffix in LAWS.iter().filter(|s| names.contains(&format!("{old}{s}"))) {
                    changes.push((format!("{old}{suffix}"), format!("{new}{suffix}")));
                }
            }
            for (old, new) in &changes {
                renaming.globals.insert(old.clone(), new.clone());
                // A type takes its constructors along, and what is derived; a service its operations.
                for name in names.iter().filter(|n| n.starts_with(&format!("{old}."))) {
                    let owned = |p: &View| p.files.iter().any(|f| f.names.sites.iter().any(|s| s.name == *name && (s.kind.is_member() || matches!(s.kind, SiteKind::Derived { .. }))));
                    if programs.iter().any(|p| owned(&p.view)) {
                        renaming.globals.insert(name.clone(), format!("{new}{}", &name[old.len()..]));
                    }
                }
                let unfold = vow_core::builtins::UNFOLD_SUFFIX;
                renaming.globals.insert(format!("{old}{unfold}"), format!("{new}{unfold}"));
            }
            let after = |n: &String| renaming.globals.get(n).unwrap_or(n).clone();
            if let Some(taken) = renaming.globals.values().find(|n| names.contains(*n) && !renaming.globals.contains_key(*n)) {
                return because(format!("`{taken}` is declared already"));
            }
            let (before, now) = (laws(&names), laws(&names.iter().map(after).collect()));
            let moved: BTreeSet<_> = before.iter().map(|(l, of)| (after(l), after(of))).collect();
            if let Some((law, of)) = moved.symmetric_difference(&now).next() {
                return because(format!("`auto` finds `{law}` as a law of `{of}` by its name, and the change would add or take away such a law"));
            }

            let mut done: HashSet<PathBuf> = HashSet::new();
            for (i, candidate) in programs.iter().enumerate() {
                let program = &candidate.view;
                let Some(there) = program.files.iter().position(|f| f.canon == declaring) else { continue };
                // The declarations that change, in this program.
                let mut targets: Vec<(Target, String)> = Vec::new();
                match target {
                    Target::Binder(_, b) => targets.push((Target::Binder(there, b), new.to_string())),
                    Target::Site(..) => {
                        for (old, now) in &changes {
                            let sites = program.files.iter().enumerate().filter_map(|(f, v)| Some(Target::Site(f, v.names.declared_index(old)?)));
                            targets.extend(sites.map(|t| (t, if dotted { now.clone() } else { new.to_string() })));
                        }
                    }
                }
                let files = if i == 0 { 0..program.files.len() } else { program.root..program.root + 1 };
                for f in files.filter(|f| !program.files[*f].fixed) {
                    let file = &program.files[f];
                    if !done.insert(file.canon.clone()) {
                        continue;
                    }
                    for (target, now) in &targets {
                        if matches!(target, Target::Site(t, _) | Target::Binder(t, _) if *t == f) {
                            add(&file.canon, &file.names, program.place(*target).1, now);
                        }
                        for (at, certain) in self.uses(candidate, f, &[*target], stop)? {
                            if !certain {
                                let line = file.names.text[..at.start].matches('\n').count() + 1;
                                let place = format!("line {line} of {}", file.canon.display());
                                return because(format!("it is not certain whether `{}` in {place} is this one", &file.names.text[at]));
                            }
                            add(&file.canon, &file.names, at, now);
                        }
                    }
                }
            }
        }
        let mut edits: Vec<FileEdits> = edits.into_values().collect();
        for f in &mut edits {
            f.edits.sort_by_key(|e| e.0.start);
            f.edits.dedup();
        }
        self.means_the_same(&edits, &mut renaming, new, stop)?;
        Ok(edits)
    }

    /// Refuses `edits` if the front end makes something else of the program with them, but for the
    /// new names.
    fn means_the_same(&mut self, edits: &[FileEdits], renaming: &mut Renaming, new: &str, stop: Stop) -> Result<(), Refused> {
        let texts: HashMap<PathBuf, Rc<str>> = edits.iter().map(|f| (f.canon.clone(), Rc::from(f.apply()))).collect();
        let mut compared: HashSet<u32> = HashSet::new();
        for f in edits {
            if compared.contains(&self.engine.file(&f.canon)) {
                continue;
            }
            if stop() {
                return Err(Refused::Stopped);
            }
            let shown = f.canon.to_string_lossy();
            let before = self.engine.read(&shown, &f.names.text, &HashMap::new());
            let after = self.engine.read(&shown, &texts[&f.canon], &texts);
            let (before, after) = (self.engine.front(&before), self.engine.front(&after));
            if before.len() != after.len() {
                return because("the program does not load");
            }
            // The helpers of what is derived have the name of the type too.
            for d in before.iter().flat_map(|f| f.decls.iter().filter(|d| is_derived(f, d))).flat_map(declared) {
                let ty = renaming.globals.iter().find(|(old, _)| d.strip_prefix(old.as_str()).is_some_and(|rest| rest.starts_with('.')));
                if let Some((old, now)) = ty.filter(|_| !renaming.globals.contains_key(&*d)) {
                    let now = format!("{now}{}", &d[old.len()..]);
                    renaming.globals.insert(d.to_string(), now);
                }
            }
            for (a, b) in before.iter().zip(&after) {
                if compared.insert(a.file) {
                    let changed = edits.iter().find(|e| self.engine.path(a.file) == Some(&e.canon));
                    same_file(a, b, changed, renaming, new)?;
                }
            }
        }
        Ok(())
    }

    /// The changes that are certain to fix a diagnostic of the open file `path` in `at`.
    pub fn actions(&mut self, path: &Path, at: Range<usize>, stop: Stop) -> Result<Vec<Action>, Stopped> {
        let analysis = self.engine.complete(path, stop).ok_or(Stopped)?;
        let Some(view) = self.view(path) else { return Ok(Vec::new()) };
        let (own, names) = (view.root().file, view.root().names.clone());
        let mut out: Vec<Action> = Vec::new();
        for (i, d) in analysis.diags.iter().enumerate() {
            let place = d.span.start as usize..d.span.end as usize;
            if d.span.file != own || place.end < at.start || at.end < place.start {
                continue;
            }
            let action = if d.code == vow_kernel::codes::E_MISSING_ARM {
                let found = names.matches.iter().find(|m| m.head.start == place.start);
                match found {
                    Some(m) => self.missing_arms(path, &view, m, stop)?,
                    None => None,
                }
            } else if [codes::UNKNOWN_NAME, codes::NOT_VISIBLE, codes::DERIVE_FUNCTION].contains(&d.code) {
                let told = d.notes.iter().find_map(|n| Some(n.split_once("add `import \"")?.1.split_once('"')?.0.to_string()));
                let import = match told {
                    Some(i) => Some(i),
                    // The place is a field, and not the name in question.
                    None if d.code == codes::DERIVE_FUNCTION => None,
                    None => self.import_of(path, &names.text[place.clone()], stop)?,
                };
                import.map(|i| (format!("Import {i}"), vec![new_import(&names, &i)]))
            } else if [codes::PATTERN_PATH, codes::EMPTY_ARGS, codes::ZERO_PARAM_CALL].contains(&d.code) {
                respelled(&d.message, &names.text[place.clone()]).map(|new| (format!("Write `{new}`"), vec![(place, new.to_string())]))
            } else {
                None
            };
            if let Some((title, edits)) = action {
                if out.iter().all(|a| a.edits != edits) {
                    out.push(Action { title, diag: i, edits });
                }
            }
        }
        Ok(out)
    }

    /// The arms that `m` lacks, each with a hole.
    fn missing_arms(&mut self, path: &Path, view: &View, m: &Match, stop: Stop) -> Result<Option<(String, Edits)>, Stopped> {
        let look = self.look(path, m.value.clone(), stop)?;
        let Some(data) = look.and_then(|l| l.types.last().and_then(|t| t.data.clone())) else { return Ok(None) };
        let missing = constructors(view, &data).into_iter().filter(|(name, _)| !m.covered.contains(name));
        let missing: Vec<String> = missing.map(|(_, c)| format!("{} => ?", c.label)).collect();
        // What is missing can also be the constructor of a field.
        if missing.is_empty() || m.covered.iter().any(|c| c == "_") {
            return Ok(None);
        }
        let title = if missing.len() == 1 { "Add the missing arm" } else { "Add the missing arms" };
        let text = &*view.root().names.text;
        let edit = if m.arms.is_empty() {
            (m.arms.clone(), format!(" else {{ {} }}", missing.join(", ")))
        } else {
            let inside = &text[m.arms.start + 1..m.arms.end - 1];
            let tokens = vow_syntax::tokens(inside);
            let last = tokens.iter().rev().find(|t| t.tok != Tok::Eof);
            let end = m.arms.start + 1 + last.map_or(0, |t| range(t).end);
            let comma = if last.is_none_or(|t| t.tok == Tok::Comma) { "" } else { "," };
            let indent = |at: usize| {
                let line = &text[text[..at].rfind('\n').map_or(0, |i| i + 1)..];
                &line[..line.len() - line.trim_start_matches([' ', '\t']).len()]
            };
            if inside.contains('\n') || last.is_none() {
                let own = match tokens.first().filter(|t| t.tok != Tok::Eof) {
                    Some(t) => indent(m.arms.start + 1 + range(t).start).to_string(),
                    None => format!("{}  ", indent(m.arms.start)),
                };
                let arms: String = missing.iter().map(|a| format!("\n{own}{a},")).collect();
                let close = if text[end..m.arms.end].contains('\n') { String::new() } else { format!("\n{}", indent(m.arms.start)) };
                (end..end, format!("{comma}{arms}{close}"))
            } else {
                (end..end, format!("{comma} {}", missing.join(", ")))
            }
        };
        Ok(Some((title.to_string(), vec![edit])))
    }

    /// How the file `path` imports the only other file of the workspace that declares `name`.
    fn import_of(&mut self, path: &Path, name: &str, stop: Stop) -> Result<Option<String>, Stopped> {
        let mut found = None;
        let last = name.rsplit('.').next().unwrap_or(name);
        for file in self.workspace() {
            if stop() {
                return Err(Stopped);
            }
            let Some(text) = self.text(&file).filter(|t| file != path && t.contains(last)) else { continue };
            if outline::names(&text).iter().all(|n| n != name) {
                continue;
            }
            // Two of them, or one that imports this file, are no certain answer; nor is one of
            // another package.
            let loaded = self.engine.read(&file.to_string_lossy(), &text, &HashMap::new());
            let circle = loaded.files.iter().any(|f| self.engine.path(f.file) == Some(path));
            if found.is_some() || circle || package(&file) != package(path) {
                return Ok(None);
            }
            found = Some(file);
        }
        Ok(found.and_then(|f| relative(path.parent()?, &f)))
    }
}

/// The directory of the package that `file` belongs to.
fn package(file: &Path) -> Option<&Path> {
    file.ancestors().skip(1).find(|d| d.join("vow.pkg").is_file())
}

/// The path from `dir` to `file` with `/` between its parts.
fn relative(dir: &Path, file: &Path) -> Option<String> {
    let (mut a, mut b) = (dir.components().peekable(), file.components().peekable());
    while a.peek().is_some() && a.peek() == b.peek() {
        a.next();
        b.next();
    }
    let up = a.map(|_| Some(".."));
    let parts: Option<Vec<&str>> = up.chain(b.map(|c| c.as_os_str().to_str())).collect();
    Some(parts?.join("/"))
}

/// Whether a `derive` stands for `d`, a declaration of `front`.
fn is_derived(front: &Front, d: &Decl) -> bool {
    front.derived.iter().any(|w| w.span == d.span())
}

/// Refuses if `after` is not `before` with the new names. `changed` are the changes in the file.
fn same_file(before: &Front, after: &Front, changed: Option<&FileEdits>, renaming: &Renaming, new: &str) -> Result<(), Refused> {
    let within = |d: &Decl, at: &Range<usize>| d.span().start as usize <= at.start && at.end <= d.span().end as usize;
    for (at, _) in changed.iter().flat_map(|f| &f.edits) {
        if !before.decls.iter().any(|d| within(d, at)) {
            return because("there is an error in a declaration that would change; the names in it are not certain");
        }
    }
    let told: Vec<&str> = before.diags.iter().map(|d| d.code).collect();
    if let Some(d) = after.diags.iter().find(|d| !told.contains(&d.code)) {
        return because(format!("with the name `{new}` there is an error: {}", d.message));
    }
    let same = before.decls.len() == after.decls.len() && before.diags.len() == after.diags.len();
    let changed = before.decls.iter().zip(&after.decls).find(|(a, b)| !renaming.same(a, b, is_derived(before, a)));
    match changed {
        Some((d, _)) => because(format!("`{new}` means something else in `{}`, and the change would mix them up", d.name())),
        None if !same => because(format!("with the name `{new}` the program would not be the same")),
        None => Ok(()),
    }
}

/// The correct spelling, when `message` says `` expected `A`, found `B` `` and `found` is `B`.
fn respelled<'m>(message: &'m str, found: &str) -> Option<&'m str> {
    let rest = message.split_once("expected `")?.1;
    let (new, rest) = rest.split_once('`')?;
    let old = rest.strip_prefix(", found `")?.strip_suffix('`')?;
    (old == found).then_some(new)
}

/// The change that adds `import`: after the other imports, or before the first declaration.
fn new_import(names: &Names, import: &str) -> (Range<usize>, String) {
    let text = &*names.text;
    let newline = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let line = format!("import \"{import}\";");
    if let Some((_, last)) = names.imports.last() {
        let end = names.tokens.iter().find(|t| range(t).start >= last.end && t.tok == Tok::Semi).map_or(last.end, |t| range(t).end);
        return (end..end, format!("{newline}{line}"));
    }
    let Some(first) = names.items.first() else { return (0..0, format!("{line}{newline}")) };
    // Above the comment of the declaration, and below that of the file.
    let mut at = text[..first.span.start].rfind('\n').map_or(0, |i| i + 1);
    while let Some(before) = text[..at].strip_suffix('\n') {
        let start = before.rfind('\n').map_or(0, |i| i + 1);
        if !before[start..].trim_start().starts_with("//") {
            break;
        }
        at = start;
    }
    (at..at, format!("{line}{newline}{newline}"))
}
