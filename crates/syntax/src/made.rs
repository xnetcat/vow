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

use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use std::ops::Range;
use std::rc::Rc;
use std::sync::Arc;

use vow_core::builtins::GlobalKind;
use vow_core::{lines, Decl, Diag, Overflow, Span};

use crate::ast::{self, Ident, Place};
use crate::derive::{given, place, plain as as_given, WORDS};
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

/// The steps that all `derive`s of a program have together: calls, rounds of loops and primitive operations, so that copying costs
/// what it takes.
pub const MOST_STEPS: u64 = 100_000_000;

/// The same in an editor, where somebody waits: about a second.
pub const MOST_STEPS_IN_EDITOR: u64 = 15_000_000;

/// Says whether to give up, asked every few milliseconds.
pub type Stop = Arc<dyn Fn() -> bool + Send + Sync>;

/// What the `derive`s of a program may still do together.
pub struct Budget {
    /// What an answer costs that is known. For a program it costs the same as when it was found, so that a program is not refused
    /// without the cache that is good with it. An editor pays for its work only.
    pub known_is_free: bool,
    pub most: u64,
    left: Cell<u64>,
    /// What was paid for already, by a hash of the question.
    paid: RefCell<HashSet<[u8; 32]>>,
    pub stop: Option<Stop>,
    stopped: Cell<bool>,
}

impl Budget {
    pub fn new() -> Rc<Budget> {
        Budget::with(MOST_STEPS, false, None)
    }

    pub fn in_editor(stop: Option<Stop>) -> Rc<Budget> {
        Budget::with(MOST_STEPS_IN_EDITOR, true, stop)
    }

    fn with(most: u64, known_is_free: bool, stop: Option<Stop>) -> Rc<Budget> {
        Rc::new(Budget { known_is_free, most, left: Cell::new(most), paid: RefCell::default(), stop, stopped: Cell::new(false) })
    }

    pub fn left(&self) -> u64 {
        self.left.get()
    }

    /// Takes the steps that the question `key` cost, once. Whether there were more than these.
    pub fn pay(&self, key: [u8; 32], steps: u64) -> bool {
        if !self.paid.borrow_mut().insert(key) {
            return true;
        }
        let left = self.left.get();
        self.left.set(left.saturating_sub(steps));
        steps < left
    }

    /// `stop` said so in the middle of something, whose result is worth nothing.
    pub fn give_up(&self) {
        self.stopped.set(true);
    }

    pub fn gave_up(&self) -> bool {
        self.stopped.get()
    }

    /// Whether what was found out with it may be another result with more steps or without a stop.
    pub fn is_short(&self) -> bool {
        self.left.get() == 0 || self.stopped.get()
    }
}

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
    /// What `+`, `-` and `*` do in it when a result does not fit.
    pub overflow: Overflow,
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

/// What is known while the text of a `derive` is resolved.
#[derive(Clone, Debug)]
pub(crate) struct Making {
    /// The files that the `derive` sees.
    pub its: HashSet<u32>,
    /// The names in the expressions and conditions of the type that mean something outside of it.
    pub meant: HashSet<String>,
    /// The paths in the type that read a field of a field ([`crate::derive::field_paths`]).
    pub fields: HashSet<String>,
    /// Where the conditions of the type are in the text, or parts of them, and the fields that they are about.
    conditions: Vec<(std::ops::Range<usize>, Rc<HashSet<String>>)>,
    pub data: String,
}

impl Making {
    /// Whether `path` at `span` of the text is a field in a condition of the type: there it means the field.
    pub fn is_field(&self, path: &str, span: Span) -> bool {
        let first = path.split('.').next().unwrap_or(path);
        let inside = |r: &std::ops::Range<usize>| r.start <= span.start as usize && span.end as usize <= r.end;
        self.conditions.iter().any(|(r, fields)| inside(r) && fields.contains(first))
    }
}

/// The places in `text` where a condition of `d` stands, or a part of one between its `&&`. Nothing of an option counts as one.
fn conditions(d: &ast::Decl, src: &str, text: &str) -> Vec<(std::ops::Range<usize>, Rc<HashSet<String>>)> {
    let ast::Decl::Data { ctors, attrs, .. } = d else { return Vec::new() };
    let options: Vec<String> = attrs.iter().flat_map(|a| &a.args).map(|e| as_given(src, e.span)).collect();
    let mut found = Vec::new();
    for c in ctors {
        let Some(fact) = ast::condition(&c.fields) else { continue };
        let fact = as_given(src, fact.ty.span);
        let (mut parts, mut start, mut depth) = (vec![fact.as_str()], 0, 0usize);
        for t in lexer::lex(0, &fact, &mut Vec::new()) {
            match t.tok {
                Tok::LParen | Tok::LBrace | Tok::LBracket => depth += 1,
                Tok::RParen | Tok::RBrace | Tok::RBracket => depth = depth.saturating_sub(1),
                Tok::AndAnd if depth == 0 => {
                    parts.push(fact[start..t.span.start as usize].trim());
                    start = t.span.end as usize;
                }
                _ => {}
            }
        }
        parts.push(fact[start..].trim());
        let fields = Rc::new(c.fields.iter().map(|f| f.name.name.clone()).collect::<HashSet<_>>());
        for part in parts.into_iter().filter(|p| !p.is_empty() && options.iter().all(|o| !o.contains(p))) {
            found.extend(text.match_indices(part).map(|(i, _)| (i..i + part.len(), fields.clone())));
        }
    }
    found
}

/// Every name in the text at `span` with all its parts, as `a.b` in `a.b(c)`, but not that of a field behind something else.
pub(crate) fn names_in(src: &str, span: Span, out: &mut Vec<String>) {
    let text = src.get(span.start as usize..span.end as usize).unwrap_or("");
    let tokens = lexer::lex(0, text, &mut Vec::new());
    let word = |i: usize| match tokens.get(i).map(|t| &t.tok) {
        Some(Tok::Ident(n)) => Some(n.as_str()),
        _ => None,
    };
    let dot = |i: usize| tokens.get(i).is_some_and(|t| t.tok == Tok::Dot);
    let mut i = 0;
    while i < tokens.len() {
        let Some(first) = word(i).filter(|_| i == 0 || !dot(i - 1)) else {
            i += 1;
            continue;
        };
        let mut path = first.to_string();
        i += 1;
        while let Some(n) = word(i + 1).filter(|_| dot(i)) {
            path = format!("{path}.{n}");
            i += 2;
        }
        out.push(path);
    }
}

/// The names that the user's parts of `d` mean outside of it: in the arguments of its options, in its conditions and in its types.
/// In a text that has such a part, a variable must not have one of these names. `head` says which options the `derive` reads.
fn meant(d: &ast::Decl, word: &str, head: &str, src: &str, globals: &Globals, vis: Vis) -> HashSet<String> {
    let ast::Decl::Data { params, ctors, attrs, .. } = d else { return HashSet::new() };
    let mut found = Vec::new();
    let word = word.split('.').next().unwrap_or(word);
    let read: HashSet<&str> = head.split_whitespace().filter_map(|o| o.split_once('.')?.1.split('(').next()).collect();
    let of_word = |a: &&ast::Attr| {
        let (of, name) = a.name.name.split_once('.').unwrap_or((word, &a.name.name));
        of == word && read.contains(name)
    };
    for e in attrs.iter().filter(of_word).flat_map(|a| &a.args) {
        names_in(src, e.span, &mut found);
    }
    for p in params {
        names_in(src, p.ty.span, &mut found);
    }
    for c in ctors {
        let mut own = Vec::new();
        c.fields.iter().for_each(|f| names_in(src, f.ty.span, &mut own));
        // A field is a variable there.
        found.extend(own.into_iter().filter(|n| c.fields.iter().all(|f| f.name.name != n.split('.').next().unwrap_or(n))));
    }
    let global = |n: &String| {
        let first = n.split('.').next().unwrap_or(n);
        let ends = n.match_indices('.').map(|(i, _)| i).chain([n.len()]);
        params.iter().all(|p| p.name.name != first) && ends.into_iter().any(|i| globals.visible_kind(&n[..i], vis).is_some())
    };
    found.into_iter().filter(global).collect()
}

/// `s`, which a `derive` says, for a message: without what a terminal would obey, and not too long.
fn plain(s: &str) -> String {
    let hides = |c: char| c.is_control() || matches!(c, '\u{200e}'..='\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2066}'..='\u{2069}');
    let shown: String = s.chars().map(|c| if hides(c) { ' ' } else { c }).collect();
    cut(shown.trim(), 1000)
}

/// What came of one word.
pub(crate) struct Made {
    pub decls: Vec<Decl>,
    pub derived: Derived,
    /// The options that it read.
    pub options: Vec<String>,
}

/// What the word `word` makes for `d`, a type as the parser gives it. `fields`: see [`Making`].
pub(crate) fn make(
    globals: &mut Globals,
    d: &ast::Decl,
    word: &Ident,
    fields: &HashSet<String>,
    file: File,
    diags: &mut Vec<Diag>,
) -> Option<Made> {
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
        let message = format!("cannot derive `{}` for `{}`: {}", word.name, name.name, plain(text));
        diags.push(Diag::new(codes::DERIVE_REFUSED, span, message));
        return None;
    }
    if text.len() > MOST_MADE {
        let message = format!("`derive ({})` made {} bytes for `{}`: expected at most {MOST_MADE}", word.name, text.len(), name.name);
        diags.push(Diag::new(codes::DERIVE_RUN, word.span, message));
        return None;
    }
    let options_there = options_in(d, file.src, text);
    let of = Of { word: &word.name, span: word.span, data: &name.name, text, options: &options_there };
    // It sees what its own file sees, too. A name means the same everywhere, so nothing is mistaken for something else.
    let its: HashSet<u32> = globals.sees.get(&from).into_iter().flat_map(|s| s.iter().copied()).chain([from]).collect();
    let seen: Option<HashSet<u32>> = vis.visible.map(|v| v.union(&its).copied().collect());
    let vis = Vis { file: vis.file, visible: seen.as_ref() };
    let meant = meant(d, &word.name, head, file.src, globals, file.vis);
    let conditions = if meant.is_empty() && fields.is_empty() { Vec::new() } else { conditions(d, file.src, text) };
    let making = Making { its, meant, fields: fields.clone(), conditions, data: name.name.clone() };
    let mut inner = Vec::new();
    let decls = declarations(globals, &of, vis, making, &mut inner, diags);
    for x in &mut diags[before..] {
        *x = of.placed(std::mem::replace(x, Diag::new("", Span::NONE, "")));
    }
    let options = head.trim_start_matches('+').split_whitespace().map(plain).collect();
    let moved = decls.iter().map(|d| vow_core::place::at(d, word.span)).collect();
    let exact = |ds: &[Decl], by| InPlace(ds.iter().map(|d| vow_core::place::in_file(d, MADE_FILE, word.span.file, by)).collect());
    let made = Some(exact(&decls, MADE_AT));
    for i in &mut inner {
        i.span = word.span;
        // They are that far on already.
        i.made = i.made.take().map(|m| exact(&m.0, 0));
    }
    let by = Some((function, from));
    let derived = Derived {
        data: name.name.clone(),
        word: word.name.clone(),
        span: word.span,
        text: text.to_string(),
        made,
        inner,
        by,
        options: options_there,
    };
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
    options: &'a [(Range<u32>, Span)],
}

impl Of<'_> {
    fn placed(&self, d: Diag) -> Diag {
        placed(d, self)
    }
}

/// The places in `text`, which a `derive` made for `d`, with a value of an option of `d`, each word on its own, and where the
/// value is written. Where it cannot be told which option a place is from, or whether it is from one, it is left out.
fn options_in(d: &ast::Decl, src: &str, text: &str) -> Vec<(Range<u32>, Span)> {
    let ast::Decl::Data { attrs, .. } = d else { return Vec::new() };
    let words = |text: &str, at: u32| -> Vec<(Tok, Range<u32>)> {
        let all = lexer::lex(0, text, &mut Vec::new()).into_iter().filter(|t| t.tok != Tok::Eof);
        all.map(|t| (t.tok, t.span.start + at..t.span.end + at)).collect()
    };
    let same = |a: &[(Tok, Range<u32>)], b: &[(Tok, Range<u32>)]| a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.0 == y.0);
    let args = attrs.iter().flat_map(|a| &a.args).map(|e| (e, src.get(e.span.start as usize..e.span.end as usize).unwrap_or("")));
    let args: Vec<_> = args.map(|(e, text)| (e.span.file, words(text, e.span.start))).filter(|(_, w)| !w.is_empty()).collect();
    if args.is_empty() {
        return Vec::new();
    }
    let made = words(text, 0);
    let mut out = Vec::new();
    for (k, (file, arg)) in args.iter().enumerate() {
        let alike: Vec<usize> = (0..args.len()).filter(|i| same(&args[*i].1, arg)).collect();
        let places: Vec<_> = made.windows(arg.len()).filter(|w| same(w, arg)).collect();
        let mine = match alike.iter().position(|i| *i == k) {
            Some(nth) if places.len() == alike.len() => &places[nth..=nth],
            // A literal can stand there for other reasons.
            _ if alike.len() == 1 && arg.iter().any(|(t, _)| matches!(t, Tok::Ident(_))) => &places[..],
            _ => &[],
        };
        for place in mine {
            out.extend(place.iter().zip(arg).map(|((_, there), (_, here))| (there.clone(), Span::new(*file, here.start, here.end))));
        }
    }
    out.sort_by_key(|(there, _)| there.start);
    out
}

/// `d`, which may point into the text of `of`, at the word instead, or at the option that the place is from, with the line that it
/// is about.
fn placed(mut d: Diag, of: &Of) -> Diag {
    if d.span.file != MADE_FILE {
        return d;
    }
    let Of { word, data, text, .. } = of;
    let written = |at: u32| of.options.iter().find(|(there, _)| there.contains(&at)).map(|(_, here)| *here);
    let option = written(d.span.start).zip(written(d.span.end.max(d.span.start + 1) - 1)).filter(|(a, b)| a.start <= b.start);
    let at = option.map_or(of.span, |(a, b)| a.to(b));
    let line = lines::line_of(text, d.span.start as usize).0;
    let shown = lines::line(text, line).map_or("", |(_, l)| l.trim());
    d.span = at;
    d.inside = None;
    d.notes.insert(0, format!("in line {} of what `derive ({word})` made for `{data}`: {}", line, cut(&plain(shown), 160)));
    d.notes.push("`vow expand` prints all of it".into());
    d
}

/// Where the positions in a made text begin, for the checkers. They are in the file with the `derive`, so that whoever asks in which file a
/// declaration is gets that one, behind the end of any text.
const MADE_AT: u32 = 1 << 31;

/// `s`, if it is such a position in `file`, in the made text.
fn from_made(s: Span, file: u32) -> Span {
    match s.file == file && s.start >= MADE_AT {
        true => Span::new(MADE_FILE, s.start - MADE_AT, s.end.max(MADE_AT) - MADE_AT),
        false => s,
    }
}

/// `note` with a line and a column for each `START..END` that is a place in the made text `text`.
fn with_lines(note: &str, text: &str) -> String {
    let words = note.split_inclusive(|c: char| !c.is_ascii_digit() && c != '.');
    let one = |word: &str| {
        let range = word.trim_end_matches(|c: char| !c.is_ascii_digit());
        let start = range.split_once("..")?.0.parse::<u32>().ok()?.checked_sub(MADE_AT)?;
        let (line, column) = lines::position(text, start as usize);
        Some(format!("line {line}, column {column} of what was made{}", &word[range.len()..]))
    };
    words.map(|w| one(w).unwrap_or_else(|| w.to_string())).collect()
}

/// The first `most` characters of `line`.
fn cut(line: &str, most: usize) -> String {
    match line.char_indices().nth(most) {
        Some((end, _)) => format!("{} ..", &line[..end]),
        None => line.to_string(),
    }
}

/// The form in which `decl` is checked, and where it is put after that, if `derive` made it: see [`check_made`].
pub fn as_checked<'a>(decl: &'a Decl, from: Option<&'a Derived>) -> (&'a Decl, Option<Span>) {
    match from.and_then(|f| f.made.as_ref()?.0.iter().find(|d| d.name() == decl.name())) {
        Some(exact) => (exact, Some(decl.span())),
        None => (decl, None),
    }
}

/// Checks `decl` with `check`. When it is one of `from`, which a `derive` of the program made, `check` gets it with its
/// positions in the made text, and an error says which line it is. What `checker` keeps of it has them too, until `place` puts it at the
/// `derive`, where the rest of the program finds it. So it does not matter whether it was checked or known.
pub fn check_made<C: ?Sized>(
    decl: &Decl,
    from: Option<&Derived>,
    checker: &mut C,
    check: impl FnOnce(&mut C, &Decl) -> Result<Decl, Vec<Diag>>,
    place: impl FnOnce(&mut C, &Decl, Span),
) -> Result<Decl, Vec<Diag>> {
    let (exact, at) = as_checked(decl, from);
    let told = |mut d: Diag| {
        d.span = from_made(d.span, decl.span().file);
        match from {
            Some(f) if d.span.file == MADE_FILE => {
                d.notes.iter_mut().for_each(|n| *n = with_lines(n, &f.text));
                placed(d, &Of { word: &f.word, span: f.span, data: &f.data, text: &f.text, options: &f.options })
            }
            Some(f) => d.note(crate::derived_note(&f.word)),
            None => d,
        }
    };
    match (check(checker, exact), at) {
        (Ok(d), Some(at)) => {
            place(checker, &d, at);
            Ok(vow_core::place::at(&d, at))
        }
        (Ok(d), None) => Ok(d),
        (Err(found), _) => Err(found.into_iter().map(told).collect()),
    }
}

/// The declarations of the text. What the words in it stand for goes to `inner`.
fn declarations(globals: &mut Globals, of: &Of, vis: Vis, making: Making, inner: &mut Vec<Derived>, diags: &mut Vec<Diag>) -> Vec<Decl> {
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
    let was = globals.making.replace(Rc::new(making));
    let tested = globals.tested.take();
    let out =
        resolve_items(globals, items, File { src: of.text, vis, allow_builtin: false, own: None }, &mut Noted::default(), inner, diags);
    (globals.making, globals.tested) = (was, tested);
    out
}

/// Reports what a `derive` may not declare: names that are not below that of the type, which could clash with others or be
/// taken for them, and what would be believed, would show something to the outside or would change what another function
/// runs without a word in the program.
fn allowed(of: &Of, d: &ast::Decl, diags: &mut Vec<Diag>) {
    let (name, what) = match d {
        ast::Decl::Axiom { name, .. } => (name, Some("an `axiom`")),
        ast::Decl::Extern { name, .. } => (name, Some("an `extern` or a `builtin`")),
        ast::Decl::Foreign { name, .. } => (name, Some("an `extern \"C\"`")),
        ast::Decl::TypeConst { name, .. } => (name, Some("a `builtin`")),
        // Which function runs in the place of another is for the package that declares it to say, and not for who made this text.
        ast::Decl::Fn { name, compile: true, .. } => (name, Some("a `compile fn`")),
        ast::Decl::Fn { name, export, .. } => (name, export.then_some("an `export`")),
        ast::Decl::Data { name, derives, .. } => {
            if let Some(w) = derives.iter().find(|w| !is_built_in(&w.name)) {
                let message = format!("`derive ({})` in what a `derive` made: only the built-in words are possible there", w.name);
                diags.push(Diag::new(codes::DERIVE_MADE, w.span, message));
            }
            (name, None)
        }
        ast::Decl::Service { name, .. } => (name, None),
        ast::Decl::Interface { name, .. } => (name, Some("an `interface`")),
        ast::Decl::Instance(i) => (&i.interface, Some("an `instance`")),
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
