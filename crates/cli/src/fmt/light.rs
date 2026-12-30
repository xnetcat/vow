//! The two ways to write one program (LANGUAGE.md 3.7): `vow fmt --light` puts a short form
//! wherever a long one says no more, and `vow expand` writes short forms in full.
//!
//! The parser proposes changes ([`vow_syntax::Wanted`]). Here a declaration is changed only as
//! far as the kernel elaborates it to the same core term as before: that is compared for every
//! change, and so are the comments: a proposal that is wrong costs time and nothing else.

use std::collections::HashSet;

use vow_core::rewrite::{apply, Change, Found, Piece, Slot};
use vow_core::{Decl, Diag, Span};
use vow_kernel::{decl_hash, sha256, Env};
use vow_syntax::comments::keeps_comments;
use vow_syntax::{item_spans, parse_file, parse_file_changing, parse_file_expanding, Globals, ParseOptions, Wanted};

use super::FormatError;
use crate::{derives, disk_cache, library_overflow, load, new_checker, FIRST_USER_FILE, STD_FILES, STD_PREFIX};

/// How often short forms are looked for in what the last time made.
pub(super) const MOST_TIMES: usize = 20;

/// What the declarations of a file see: everything before them.
#[derive(Clone)]
pub struct Before {
    globals: Globals,
    env: Env,
    file: u32,
    visible: HashSet<u32>,
    allow_builtin: bool,
}

/// The names of declarations with the hashes of their core terms, which do not depend on places,
/// on the names of variables or on other declarations.
pub type Meaning = Vec<(String, [u8; 32])>;

impl Before {
    /// What the root file `path` with the text `src` sees of the library and its imports.
    pub fn new(path: &str, src: &str, open: load::Open) -> Result<Before, Vec<Diag>> {
        let loaded = load::load_open(path, Some(src.to_string()), FIRST_USER_FILE, open).map_err(|_| Vec::new())?;
        Before::of(&loaded)
    }

    /// The same for the file `module` of the library itself, like `crypto/sha2.vow`, which may
    /// declare builtins.
    pub fn library(module: &str, src: &str) -> Result<Before, Vec<Diag>> {
        let first = STD_FILES.iter().position(|(path, _)| path.strip_prefix("<std>/") == Some(module));
        let loaded = load::load_module(module, src.to_string(), FIRST_USER_FILE);
        Before::around(&loaded, first.unwrap_or(STD_FILES.len()), true)
    }

    /// The same for the root file of `loaded`.
    pub fn of(loaded: &load::Loaded) -> Result<Before, Vec<Diag>> {
        Before::around(loaded, STD_FILES.len(), false)
    }

    /// The first `always` files that every program sees, and what the root file of `loaded` imports.
    fn around(loaded: &load::Loaded, always: usize, allow_builtin: bool) -> Result<Before, Vec<Diag>> {
        if !loaded.diags.is_empty() {
            return Err(loaded.diags.clone());
        }
        let mut globals = Globals::with_builtins();
        globals.run_derives_with(derives::Runner::of(loaded, disk_cache));
        let mut decls = Vec::new();
        for (i, (path, text)) in STD_FILES.iter().enumerate().take(always) {
            globals.set_overflow(i as u32, library_overflow(path));
            decls.extend(parse_file(&mut globals, i as u32, text, &ParseOptions { allow_builtin: true, visible: None })?);
        }
        if always == STD_FILES.len() {
            globals.reserve_prefix(STD_PREFIX);
        }
        let file = loaded.first_file;
        let sees = |n: u32| (0..FIRST_USER_FILE).chain(loaded.transitive_imports(n)).collect::<HashSet<u32>>();
        for n in loaded.order.iter().filter(|n| **n != file) {
            let Some(f) = loaded.file(*n) else { continue };
            globals.set_overflow(*n, f.overflow());
            decls.extend(parse_file(&mut globals, *n, &f.text, &ParseOptions { allow_builtin: f.library, visible: Some(&sees(*n)) })?);
        }
        if let Some(f) = loaded.file(file) {
            globals.set_overflow(file, f.overflow());
        }
        let mut checker = new_checker(false, true);
        for d in &decls {
            checker.check_decl(d)?;
        }
        Ok(Before { globals, env: checker.env().clone(), file, visible: sees(file), allow_builtin })
    }

    fn options(&self) -> ParseOptions<'_> {
        ParseOptions { allow_builtin: self.allow_builtin, visible: Some(&self.visible) }
    }

    fn parse(&self, text: &str) -> Result<Vec<Decl>, Vec<Diag>> {
        parse_file(&mut self.globals.clone(), self.file, text, &self.options())
    }

    /// What `text`, declarations that come next, means.
    pub fn meaning(&self, text: &str) -> Result<Meaning, Vec<Diag>> {
        self.clone().add(text)
    }

    /// Adds the declarations of `text` and returns what they mean.
    pub fn add(&mut self, text: &str) -> Result<Meaning, Vec<Diag>> {
        let options = ParseOptions { allow_builtin: self.allow_builtin, visible: Some(&self.visible) };
        let decls = parse_file(&mut self.globals, self.file, text, &options)?;
        let named = |n: &str| Some(sha256(n.as_bytes()));
        decls.iter().map(|d| self.env.check_decl(d).map(|d| (d.name().to_string(), decl_hash(&d, &named)))).collect()
    }

    fn changes(&self, text: &str, wanted: Wanted) -> Result<(Vec<Decl>, Vec<Change>), Vec<Diag>> {
        parse_file_changing(&mut self.globals.clone(), self.file, text, &self.options(), wanted)
    }

    /// `text`, one declaration, with every short form that leaves its `meaning` the same. One can make room for another: around
    /// an `in` that was two comparisons no brackets are needed. So this goes on until there is nothing more to do.
    fn shorter(&self, text: &str, meaning: &Meaning) -> Result<String, Vec<Diag>> {
        let mut text = text.to_string();
        // Each time something gets shorter, so it ends long before this.
        for _ in 0..MOST_TIMES {
            let new = self.shorter_once(&text, meaning)?;
            if new == text {
                break;
            }
            text = new;
        }
        Ok(text)
    }

    fn shorter_once(&self, text: &str, meaning: &Meaning) -> Result<String, Vec<Diag>> {
        let mut text = text.to_string();
        // The types of a lambda can say what the arguments before it are, so they go last.
        for wanted in [Wanted::Forms, Wanted::Arguments, Wanted::Parameters] {
            let (_, changes) = self.changes(&text, wanted)?;
            let with = |picked: &[usize]| {
                let picked: Vec<&Change> = picked.iter().filter_map(|i| changes.get(*i)).collect();
                let new = apply(&text, whole(&text, self.file), &picked, &|_, _| None)?;
                (keeps_comments(&text, &new, &[]) && self.meaning(&new).is_ok_and(|m| m == *meaning)).then_some(new)
            };
            if let Some((_, new)) = most(Vec::new(), (0..changes.len()).collect(), &with) {
                text = new;
            }
        }
        Ok(text)
    }

    /// Whether `text` is a type that a function after its `derive` gets. That may say a part of the text, such as a condition or
    /// a comment, which then stays as it is.
    fn gives_its_text(&self, text: &str) -> bool {
        parse_file_expanding(&mut self.globals.clone(), self.file, text, &self.options())
            .is_ok_and(|(_, derived)| derived.iter().any(|d| d.made.is_some()))
    }

    /// `text`, one declaration below the comment `above`, without a short form and without comments (but see [`Before::gives_its_text`]),
    /// and whether it means the same: see [`Longer::text`]. `None` when it has no short form.
    fn longer(&self, above: &str, text: &str) -> Result<Option<(String, bool)>, Vec<Diag>> {
        let below = |text: &str| self.meaning(&format!("{above}{text}"));
        // What a comment says can be in what such a `derive` makes, and `derive (schema)` reads the comments of a type.
        let reads = self.gives_its_text(text);
        let bare = without_comments(text);
        let kept = reads || bare != text && text.starts_with("type") && below(&bare).ok() != below(text).ok();
        let text = if kept { text } else { &bare };
        let (decls, mut changes) = self.changes(text, Wanted::Full)?;
        let mut env = self.env.clone();
        let mut found = Vec::new();
        for d in &decls {
            found.extend(env.found(d));
            env.check_decl(d)?;
        }
        into_refinements(&mut changes, &found);
        let known = |at: Span, slot| found.iter().find(|f| f.at == at && f.slot == slot).map(|f| f.text.clone());
        let with = |picked: &[usize]| {
            let picked: Vec<&Change> = picked.iter().filter_map(|i| changes.get(*i)).collect();
            apply(text, whole(text, self.file), &picked, &known)
        };
        let means = |long: &str, m: &Meaning| {
            // A refinement also has a function `T.check`, which its type in full does not say.
            let rest = |n: &Meaning| m.iter().filter(|d| !d.0.ends_with(".check") || n.contains(d)).eq(n.iter());
            below(long).is_ok_and(|n| rest(&n))
        };
        let meaning = below(text)?;
        let (may_stay, always): (Vec<usize>, Vec<usize>) = (0..changes.len()).partition(|i| changes[*i].may_stay);
        let all: Vec<usize> = (0..changes.len()).collect();
        let same = |long: &String| means(long, &meaning);
        let mut long = with(&all).filter(same);
        if long.is_none() && reads {
            long = Some(most(Vec::new(), all.clone(), &|picked| with(picked).filter(same)).map_or(text.to_string(), |m| m.1));
        }
        let (long, exact) = match long {
            Some(long) => (long, true),
            None => {
                let base = with(&always).ok_or_else(Vec::new)?;
                let exact = means(&base, &meaning);
                // A hidden variable has another name in the text, so that is not the program. What can be added to it is.
                let meaning = if exact { Ok(meaning) } else { below(&base) };
                let more = meaning.ok().and_then(|m| most(always, may_stay, &|picked| with(picked).filter(|long| means(long, &m))));
                (more.map_or(base, |m| m.1), exact)
            }
        };
        // A `with` in the field of another one is another text once the outer one is written out: that takes a second time.
        let fewer = exact
            && long != *text
            && self.changes(&long, Wanted::Full).is_ok_and(|(_, left)| !left.is_empty() && left.len() < changes.len());
        let long = match fewer.then(|| self.longer(above, &long)) {
            Some(Ok(Some((longer, true)))) => longer,
            _ => long,
        };
        // `a == b` between numbers is what it says.
        Ok((long != *text).then_some((long, exact)))
    }
}

/// Adds what makes a value of a refinement type where one of its base type stands (LANGUAGE.md 5.11). The parser does not
/// know these places. Each belongs around the changes in it and into those around it.
fn into_refinements(changes: &mut Vec<Change>, found: &[Found]) {
    let mut seen: Vec<Span> = Vec::new();
    for f in found.iter().filter(|f| f.slot == Slot::Refines && f.at.start < f.at.end) {
        if seen.contains(&f.at) {
            continue;
        }
        seen.push(f.at);
        let mut change = Change { may_stay: true, ..Change::default() };
        change.before(f.at.start, f.at.file, vec![Piece::Text(f.text.clone())]);
        change.after_all(f.at, vec![Piece::Found(f.at, Slot::Refined)]);
        let inside = |c: &Change| c.edits.iter().all(|e| f.at.start <= e.span.start && e.span.end <= f.at.end);
        let at = changes.iter().rposition(inside).map_or(0, |i| i + 1);
        changes.insert(at, change);
    }
}

/// As many of `more` beside `made` as `with` makes a text of, and that text: all at once, and then the halves of what
/// is not possible at once.
fn most(mut made: Vec<usize>, more: Vec<usize>, with: &dyn Fn(&[usize]) -> Option<String>) -> Option<(Vec<usize>, String)> {
    let mut best = None;
    let mut open = vec![more];
    while let Some(mut some) = open.pop() {
        if some.is_empty() {
            continue;
        }
        let mut all: Vec<usize> = made.iter().chain(&some).copied().collect();
        all.sort_unstable();
        if let Some(new) = with(&all) {
            (made, best) = (all, Some(new));
        } else if some.len() > 1 {
            let rest = some.split_off(some.len() / 2);
            open.extend([rest, some]);
        }
    }
    best.map(|text| (made, text))
}

/// A declaration without its short forms.
pub struct Longer {
    pub name: String,
    /// The text without comments, unless they are part of what it means, and whether it means the same as the short one. It does not when
    /// something it has to name is hidden by another variable of that name: then it has a number
    /// after its name. `None` when the declaration does not check.
    pub text: Option<(String, bool)>,
    /// The place in the file of what it is the text of.
    pub span: Span,
}

/// Where the lines of comment directly above the declaration at `at` begin, or `at`: `derive (schema)` reads them.
fn with_comment(src: &str, at: usize) -> usize {
    let line = |end: usize| src[..end].rfind('\n').map_or(0, |i| i + 1);
    let mut from = line(at);
    if !src[from..at].trim().is_empty() {
        return at;
    }
    while from > 0 && src[line(from - 1)..from].trim_start().starts_with("//") {
        from = line(from - 1);
    }
    if src[from..at].trim().is_empty() {
        at
    } else {
        from
    }
}

fn without_comments(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut end = 0;
    for t in vow_syntax::tokens(text) {
        for (n, line) in text[end..t.span.start as usize].split_inclusive('\n').enumerate() {
            match line.find("//") {
                None => out.push_str(line),
                // Nothing else is on the line.
                Some(_) if n > 0 => {}
                Some(at) => {
                    out.push_str(line[..at].trim_end());
                    out.push('\n');
                }
            }
        }
        end = t.span.end as usize;
        out.push_str(&text[t.span.start as usize..end]);
    }
    out
}

fn whole(text: &str, file: u32) -> Span {
    Span::new(file, 0, u32::try_from(text.len()).unwrap_or(u32::MAX))
}

/// `src`, the text of the file `path`, with short forms. It has to be a program that checks.
pub fn lighten(path: &str, src: &str, open: load::Open) -> Result<String, FormatError> {
    Before::new(path, src, open).map_err(FormatError::Syntax).and_then(|before| lighten_from(before, src)).map_err(|e| match e {
        // The file is the only one that is shown.
        FormatError::Syntax(ds) => FormatError::Syntax(ds.into_iter().map(shown).collect()),
        e => e,
    })
}

/// `d` as a diagnostic of file 0 if it is in the root file.
fn shown(mut d: Diag) -> Diag {
    d.span.file = if d.span.file == FIRST_USER_FILE { 0 } else { u32::MAX };
    d
}

/// [`lighten`] for a file that sees `start`.
pub fn lighten_from(start: Before, src: &str) -> Result<String, FormatError> {
    let items = item_spans(start.file, src).map_err(FormatError::Syntax)?;
    let (mut before, mut wanted) = (start.clone(), Meaning::new());
    let mut out = String::with_capacity(src.len());
    let mut from = 0;
    for item in &items {
        let (a, b) = (with_comment(src, item.start as usize), item.end as usize);
        let text = &src[a..b];
        // A diagnostic is about a place in the declaration.
        let moved = |ds: Vec<Diag>| FormatError::Syntax(ds.into_iter().map(|d| shifted(d, start.file, a as u32)).collect());
        out.push_str(&src[from..a]);
        let mut after = before.clone();
        let meaning = after.add(text).map_err(moved)?;
        out.push_str(&before.shorter(text, &meaning).map_err(moved)?);
        wanted.extend(meaning);
        before = after;
        from = b;
    }
    out.push_str(&src[from..]);
    // Once more as one file: a declaration can hide a name from those before it.
    if out != src {
        let made = start.meaning(&out).map_err(|ds| {
            let what = ds.first().map(|d| format!(": {}", d.message)).unwrap_or_default();
            FormatError::Unfaithful(format!("with short forms it does not check{what}"))
        })?;
        let other = |wanted: &Meaning| wanted.iter().enumerate().find(|(i, m)| made.get(*i) != Some(m)).map(|(_, (name, _))| name.clone());
        // A word of `derive` may read the comment above a type, which is not in the text of the declaration alone.
        if let Some(name) = other(&wanted).and_then(|name| start.meaning(src).map_or(Some(name), |m| other(&m))) {
            return Err(FormatError::Unfaithful(format!("the short forms change `{name}`")));
        }
    }
    Ok(out)
}

fn shifted(mut d: Diag, file: u32, by: u32) -> Diag {
    if d.span.file == file {
        d.span = Span::new(file, d.span.start + by, d.span.end + by);
    }
    d
}

/// The declarations of `src` that use short forms, without them.
pub fn in_full(mut before: Before, src: &str) -> Result<Vec<Longer>, Vec<Diag>> {
    let mut out = Vec::new();
    for item in item_spans(before.file, src)? {
        let (above, text) = src[with_comment(src, item.start as usize)..item.end as usize]
            .split_at(item.start as usize - with_comment(src, item.start as usize));
        let name = || before.parse(text).ok().and_then(|d| d.first().map(|d| d.name().to_string())).unwrap_or_default();
        match before.longer(above, text) {
            Ok(None) => {}
            Ok(text) => out.push(Longer { name: name(), text, span: item }),
            Err(_) => out.push(Longer { name: name(), text: None, span: item }),
        }
        // The names are known to what comes after it even if it does not check.
        let _ = before.add(text);
    }
    Ok(out)
}
