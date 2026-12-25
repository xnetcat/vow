//! What a `derive` of the program makes (docs/LANGUAGE.md 5.8 and docs/DERIVE.md): `derive (cli)` calls `cli.derive`, a
//! function in Vow, while the program is parsed. It gets the type as data ([`crate::derive::given`]) and gives a text of
//! declarations, which goes the way of all others. So nothing here is trusted: a `derive` that is wrong makes a program
//! that does not check, or one that does something else, but it cannot make a proof.
//!
//! This crate cannot run anything. The driver gives it something that can: [`Derives`].
//!
//! The tokens of the text have positions in the text, in a file with the number [`MADE_FILE`], and the declarations are
//! resolved with these. Then they get the position of the word, as those of the built-in words have it. The first ones are
//! kept and are those that are checked ([`check_made`]), so that an error can tell the line.

use std::collections::HashSet;
use std::rc::Rc;

use vow_core::builtins::GlobalKind;
use vow_core::{Decl, Diag, Span};

use crate::ast::{self, Ident, Place};
use crate::derive::{given, place, WORDS};
use crate::lexer::Tok;
use crate::notes::Noted;
use crate::parser::{self, Item};
use crate::resolve::{resolve_items, File};
use crate::similar::similar;
use crate::{codes, lexer, Derived, Globals, Lookup, Vis};

/// The file number of what a `derive` of the program made. No file has it, and no diagnostic that leaves this crate.
pub const MADE_FILE: u32 = u32::MAX - 1;

/// The module that every file with a `derive` in it imports.
pub const DERIVE_MODULE: &str = "<std>/derive.vow";

/// The most bytes that one `derive` may make for one type.
pub const MOST_MADE: usize = 1 << 20;

/// Runs functions of the program while it is parsed.
pub trait Derives {
    /// The answer of `derive.start` in `std/derive.vow` for the call.
    fn run(&self, call: &DeriveCall) -> Result<String, Vec<Diag>>;
}

/// A file of a program, for what runs a `derive`.
#[derive(Clone)]
pub struct DeriveFile {
    pub number: u32,
    pub path: String,
    pub text: Rc<str>,
    pub library: bool,
    /// The files that it sees, besides those that every program has.
    pub sees: Vec<u32>,
}

/// `function(type)`, for a word of a `derive`.
pub struct DeriveCall<'a> {
    pub function: &'a str,
    /// The file that declares it.
    pub file: u32,
    /// The type, as `derive.start` reads it.
    pub given: &'a str,
    /// The word, for diagnostics.
    pub span: Span,
}

/// [`Derives`] in [`Globals`], which can be printed.
#[derive(Clone, Default)]
pub(crate) struct Runner(pub Option<Rc<dyn Derives>>);

impl std::fmt::Debug for Runner {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(if self.0.is_some() { "Runner" } else { "no Runner" })
    }
}

/// The declarations of a text with their positions in it. The text says all about them.
#[derive(Clone, Debug)]
pub struct InPlace(pub(crate) Rc<[Decl]>);

impl PartialEq for InPlace {
    fn eq(&self, _: &InPlace) -> bool {
        true
    }
}

impl Eq for InPlace {}

/// The function that the word `word` after `derive` stands for.
pub fn function(word: &str) -> String {
    if word.contains('.') {
        word.to_string()
    } else {
        format!("{word}.derive")
    }
}

/// Whether `word` is one that the compiler knows.
pub(crate) fn is_built_in(word: &str) -> bool {
    WORDS.contains(&word)
}

/// What came of one word.
pub(crate) struct Made {
    pub decls: Vec<Decl>,
    pub derived: Derived,
    /// The options that it read.
    pub options: Vec<String>,
}

/// What the word `word` makes for `d`, a type as the parser gives it.
pub(crate) fn make(globals: &mut Globals, d: &ast::Decl, word: &Ident, file: File, diags: &mut Vec<Diag>) -> Option<Made> {
    let ast::Decl::Data { name, .. } = d else { return None };
    let (vis, before) = (file.vis, diags.len());
    let function = function(&word.name);
    let from = match find(globals, &function, word, vis) {
        Ok(f) => f,
        Err(e) => {
            diags.push(e);
            return None;
        }
    };
    if globals.kind(crate::DERIVE_TYPE).is_none() {
        diags.push(Diag::new(codes::DERIVE_NOT_ONE, word.span, not_one(&function)));
        return None;
    }
    let Some(runner) = globals.derives.0.clone() else {
        let message = format!("cannot derive `{}`: a `derive` of the program does not run here", word.name);
        diags.push(Diag::new(codes::DERIVE_RUN, word.span, message));
        return None;
    };
    let given = given(d, &word.name, file.src, globals, vis);
    let answer = match runner.run(&DeriveCall { function: &function, file: from, given: &given, span: word.span }) {
        Ok(a) => a,
        Err(e) => {
            diags.extend(e);
            return None;
        }
    };
    let (head, text) = answer.split_once('\n').unwrap_or((&answer, ""));
    if let Some(at) = head.strip_prefix('!') {
        let span = at.parse().ok().and_then(|at| place(d, at)).unwrap_or(word.span);
        let message = format!("cannot derive `{}` for `{}`: {}", word.name, name.name, text.trim_end().replace('\n', " "));
        diags.push(Diag::new(codes::DERIVE_REFUSED, span, message));
        return None;
    }
    if text.len() > MOST_MADE {
        let message = format!("`derive ({})` made {} bytes for `{}`: expected at most {MOST_MADE}", word.name, text.len(), name.name);
        diags.push(Diag::new(codes::DERIVE_RUN, word.span, message));
        return None;
    }
    let of = Of { word: &word.name, span: word.span, data: &name.name, text };
    // It sees what its own file sees, too. A name means the same everywhere, so nothing is mistaken for something else.
    let its: HashSet<u32> = globals.sees.get(&from).into_iter().flat_map(|s| s.iter().copied()).chain([from]).collect();
    let seen: Option<HashSet<u32>> = vis.visible.map(|v| v.union(&its).copied().collect());
    let vis = Vis { file: vis.file, visible: seen.as_ref() };
    let decls = declarations(globals, &of, vis, its, diags);
    for x in &mut diags[before..] {
        *x = of.placed(std::mem::replace(x, Diag::new("", Span::NONE, "")));
    }
    let options = head.trim_start_matches('+').split_whitespace().map(str::to_string).collect();
    let moved = decls.iter().map(|d| vow_core::place::at(d, word.span)).collect();
    let made = Some(InPlace(decls.into()));
    let derived = Derived { data: name.name.clone(), word: word.name.clone(), span: word.span, text: text.to_string(), made };
    Some(Made { decls: moved, derived, options })
}

/// The file of the function that `word` names.
fn find(globals: &Globals, function: &str, word: &Ident, vis: Vis) -> Result<u32, Diag> {
    let refuse = |code, what: String| Err(Diag::new(code, word.span, what));
    match globals.lookup(function, vis) {
        Lookup::Found(GlobalKind::Fn { params: 1 } | GlobalKind::Proc { params: 1 }) => {}
        Lookup::Found(_) => return refuse(codes::DERIVE_NOT_ONE, not_one(function)),
        Lookup::Hidden | Lookup::Missing => {
            let near = similar(&word.name, WORDS.into_iter());
            let d = Diag::new(
                codes::DERIVE_WORD,
                word.span,
                format!("cannot derive `{}`: expected a built-in word or a function that this file sees, found no `{function}`", word.name),
            );
            let d = near.first().map_or(d.clone(), |n| d.note(format!("did you mean `{n}`?")));
            return Err(d.note(words_note()));
        }
    }
    match globals.file_of(function) {
        Some(f) if f != vis.file => Ok(f),
        _ => {
            let message = format!("`{function}` is declared in this file: a `derive` runs before its file is read to the end");
            Err(Diag::new(codes::DERIVE_NOT_ONE, word.span, message).note("put it in a file of its own and import that"))
        }
    }
}

/// What is wrong with a function that cannot be used after `derive`.
pub fn not_one(function: &str) -> String {
    format!("`{function}` is no `derive`: expected `fn {function}(ref d: derive.Data) -> derive.Made`, or a `proc`")
}

/// The words there are.
pub(crate) fn words_note() -> String {
    let words = WORDS.map(|w| format!("`{w}`")).join(", ");
    format!("the words are {words}; any other names a function of an imported file, as `cli` names `cli.derive`")
}

/// A text and where it is from.
struct Of<'a> {
    word: &'a str,
    span: Span,
    data: &'a str,
    text: &'a str,
}

impl Of<'_> {
    fn placed(&self, d: Diag) -> Diag {
        placed(d, self.word, self.data, self.span, self.text)
    }
}

/// `d`, which may point into `text`, at the word instead, with the line that it is about.
fn placed(mut d: Diag, word: &str, data: &str, at: Span, text: &str) -> Diag {
    if d.span.file != MADE_FILE {
        return d;
    }
    let start = (d.span.start as usize).min(text.len());
    let line = text.as_bytes()[..start].iter().filter(|b| **b == b'\n').count();
    let shown = text.lines().nth(line).unwrap_or("").trim();
    d.span = at;
    d.notes.insert(0, format!("in line {} of what `derive ({word})` made for `{data}`: {}", line + 1, cut(shown)));
    d.notes.push("`vow expand` prints all of it".into());
    d
}

/// The first 160 characters of `line`.
fn cut(line: &str) -> String {
    const MOST: usize = 160;
    match line.char_indices().nth(MOST) {
        Some((end, _)) => format!("{} ..", &line[..end]),
        None => line.to_string(),
    }
}

/// Checks `decl` with `check`. When it is one of `from`, which a `derive` of the program made, `check` gets it with its
/// positions in the made text, and an error says which line it is.
pub fn check_made(decl: &Decl, from: Option<&Derived>, check: impl FnOnce(&Decl) -> Result<Decl, Vec<Diag>>) -> Result<Decl, Vec<Diag>> {
    let exact = from.and_then(|f| f.made.as_ref()?.0.iter().find(|d| d.name() == decl.name()));
    let told = |d: Diag| match from {
        Some(f) if d.span.file == MADE_FILE => placed(d, &f.word, &f.data, f.span, &f.text),
        // Nothing else has a position in such a text to show.
        None if d.span.file == MADE_FILE => Diag { span: decl.span(), ..d },
        Some(f) => d.note(crate::derived_note(&f.word)),
        None => d,
    };
    match (check(exact.unwrap_or(decl)), exact) {
        (Ok(d), Some(_)) => Ok(vow_core::place::at(&d, decl.span())),
        (Ok(d), None) => Ok(d),
        (Err(found), _) => Err(found.into_iter().map(told).collect()),
    }
}

/// The declarations of the text. `its` are the files that the `derive` sees.
fn declarations(globals: &mut Globals, of: &Of, vis: Vis, its: HashSet<u32>, diags: &mut Vec<Diag>) -> Vec<Decl> {
    let before = diags.len();
    let tokens = lexer::lex(MADE_FILE, of.text, diags);
    if let Some(t) = tokens.first().filter(|t| t.tok == Tok::Import) {
        let note = "it sees what the file of the `derive` sees: import it there";
        diags.push(Diag::new(codes::DERIVE_MADE, t.span, "a `derive` cannot import anything").note(note));
        return Vec::new();
    }
    let items = parser::parse(&tokens, diags);
    for i in &items {
        match i {
            Item::Decl(d) => allowed(of, d, diags),
            Item::Group(members, _) => members.iter().for_each(|d| allowed(of, d, diags)),
            Item::Failed(_) => {}
        }
    }
    if diags.len() > before {
        return Vec::new();
    }
    let was = globals.making.replace(Rc::new(its));
    let tested = globals.tested.take();
    let out =
        resolve_items(globals, items, File { src: of.text, vis, allow_builtin: false }, &mut Noted::default(), &mut Vec::new(), diags);
    (globals.making, globals.tested) = (was, tested);
    out
}

/// Reports what a `derive` may not declare: names that are not below that of the type, which could clash with others or be
/// taken for them, and what would be believed or would show something to the outside without a word in the program.
fn allowed(of: &Of, d: &ast::Decl, diags: &mut Vec<Diag>) {
    let (name, what) = match d {
        ast::Decl::Axiom { name, .. } => (name, Some("an `axiom`")),
        ast::Decl::Extern { name, .. } => (name, Some("an `extern` or a `builtin`")),
        ast::Decl::TypeConst { name, .. } => (name, Some("a `builtin`")),
        ast::Decl::Fn { name, export, .. } => (name, export.then_some("an `export`")),
        ast::Decl::Data { name, derives, .. } => {
            if let Some(w) = derives.iter().find(|w| !is_built_in(&w.name)) {
                let message = format!("`derive ({})` in what a `derive` made: only the built-in words are possible there", w.name);
                diags.push(Diag::new(codes::DERIVE_MADE, w.span, message));
            }
            (name, None)
        }
        ast::Decl::Service { name, .. } => (name, None),
    };
    let below = name.name.strip_prefix(of.data).is_some_and(|rest| rest.starts_with('.'));
    if let Some(what) = what {
        diags.push(Diag::new(codes::DERIVE_MADE, name.span, format!("a `derive` cannot make {what}: `{}`", name.name)));
    } else if !below {
        let message = format!("a `derive` for `{0}` can only declare names that start with `{0}.`, found `{1}`", of.data, name.name);
        diags.push(Diag::new(codes::DERIVE_MADE, name.span, message));
    }
}

/// Reports the options of `d` that nobody read. Each of `read` is a word and an option of it with the part that it stands
/// behind, as in `field.name`.
pub(crate) fn unread(d: &ast::Decl, read: &[(String, String)], diags: &mut Vec<Diag>) {
    let ast::Decl::Data { attrs, derives, .. } = d else { return };
    let of = |part: &str, n: &str| {
        let (word, option) = n.split_once('.').map_or((None, n), |(w, o)| (Some(w), o));
        let is = |r: &str| r.split_once('.') == Some((part, option));
        read.iter().any(|(w, r)| word.is_none_or(|x| w.split('.').next() == Some(x)) && is(r))
    };
    for (i, a) in attrs.iter().enumerate() {
        let name = a.name.name.as_str();
        let (part, called) = match a.on {
            Place::Type => ("type", "a type"),
            Place::Ctor(_) => ("ctor", "a constructor"),
            Place::Field(..) => ("field", "a field"),
        };
        if attrs[..i].iter().any(|b| b.on == a.on && b.name.name == name) {
            diags.push(Diag::new(codes::DERIVE_OPTION, a.span, format!("the option `@{name}` is there twice")));
        } else if !of(part, name) {
            let message = match derives.is_empty() {
                true => format!("nothing reads the option `@{name}`: the type has no `derive`"),
                false => format!("nothing reads the option `@{name}` behind {called}: no word of this `derive` has it there"),
            };
            let mut known: Vec<&str> = read.iter().filter_map(|(_, r)| Some(r.split_once('.').filter(|(p, _)| *p == part)?.1)).collect();
            known.sort_unstable();
            known.dedup();
            let near = similar(name, known.iter().copied());
            let note = match (near.first(), known.is_empty()) {
                (Some(n), _) => format!("did you mean `@{n}`?"),
                (None, true) => format!("its words read no options behind {called}"),
                (None, false) => {
                    format!("behind {called} there are {}", known.iter().map(|o| format!("`@{o}`")).collect::<Vec<_>>().join(", "))
                }
            };
            let d = Diag::new(codes::DERIVE_OPTION, a.span, message);
            diags.push(if derives.is_empty() { d } else { d.note(note) });
        }
    }
}
