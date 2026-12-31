//! A reader of declarations: what a file says. Written from docs/LANGUAGE.md 2 to 5; it shares nothing with
//! `vow-syntax`. [`crate::statement`] compares what it reads with the core terms that were checked.
//!
//! It reads the expressions of 3.2. Those that only a body can have, such as a loop, are in [`crate::forms`]. In a
//! statement they are [`Unread`], which is reported and never taken for equal.

use std::rc::Rc;

use vow_core::builtins::{REFINED, REFINED_VALUE};
use vow_core::{Ends, Mult, Span};

use crate::foreign::{structure, Procedure};
use crate::forms::{BodyText, Pattern, Runs};
use crate::interfaces::instance_name;
use crate::text;

/// An expression as it is written.
#[derive(Clone, Debug)]
pub(crate) enum Expr<'s> {
    /// `a.b.c`: a variable with fields, or a global.
    Name(Vec<&'s str>),
    /// `[a, b]`, in the value of a constant.
    List(Vec<Expr<'s>>),
    Int(i64, At),
    Float(f64, At),
    Text(Vec<u8>, At),
    Type(u32),
    Own,
    Auto,
    Call(Box<Expr<'s>>, Vec<Expr<'s>>),
    /// `name = value`, an argument of a call (3.7).
    Named(&'s str, Box<Expr<'s>>),
    /// A field of what is no name.
    Field(Box<Expr<'s>>, &'s str),
    At(Box<Expr<'s>>, Box<Expr<'s>>),
    /// An operator of 3.3 between two operands.
    Two(&'s str, Box<Expr<'s>>, Box<Expr<'s>>),
    /// `(b && c)` or `{ b && c }` as the last operand of `a && ..`, or the same with `||`: one operand, and not two (7.3).
    Apart(Box<Expr<'s>>),
    /// `value in lo..hi`, or with `..=` when `closed`.
    Within {
        value: Box<Expr<'s>>,
        lo: Box<Expr<'s>>,
        hi: Box<Expr<'s>>,
        closed: bool,
    },
    /// `value in "+-"`
    Among(Box<Expr<'s>>, Vec<u8>),
    /// `value with { f = new }`
    With(Box<Expr<'s>>, Vec<(&'s str, Expr<'s>)>),
    Not(Box<Expr<'s>>),
    Minus(Box<Expr<'s>>),
    Arrow(Vec<Param<'s>>, Box<Expr<'s>>),
    /// A proc type; without a result it is `Unit`.
    Proc(Vec<Param<'s>>, Option<Box<Expr<'s>>>),
    Lambda(Vec<Binder<'s>>, Box<Expr<'s>>),
    Let {
        ghost: bool,
        name: &'s str,
        ty: Option<Box<Expr<'s>>>,
        val: Box<Expr<'s>>,
        body: Box<Expr<'s>>,
    },
    If {
        cond: Box<Expr<'s>>,
        with: Option<&'s str>,
        yes: Box<Expr<'s>>,
        no: Box<Expr<'s>>,
    },
    Match {
        on: Box<Expr<'s>>,
        with: Option<&'s str>,
        returns: Option<(Option<&'s str>, Box<Expr<'s>>)>,
        arms: Vec<Arm<'s>>,
    },
    /// The value of a block that ends with a statement, and of an `else` that is left out.
    Unit,
    /// One that only a body has.
    Runs(Box<Runs<'s>>),
}

/// Where a literal starts, as a place in its text. It says nothing about the literal, so it is not in what `Debug` shows.
#[derive(Clone, Copy)]
pub(crate) struct At(pub usize);

impl std::fmt::Debug for At {
    fn fmt(&self, _: &mut std::fmt::Formatter) -> std::fmt::Result {
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Param<'s> {
    /// As it is written: `Many` for one without a word.
    pub mult: Mult,
    pub name: &'s str,
    pub ty: Expr<'s>,
    /// Whether it stands behind `where`.
    pub condition: bool,
    /// The name after `by`: a call that leaves the argument out takes this function of the instance (5.14).
    pub by: Option<String>,
}

#[derive(Clone, Debug)]
pub(crate) struct Binder<'s> {
    pub mult: Mult,
    pub name: &'s str,
    pub ty: Option<Expr<'s>>,
}

/// `c(x, y) => body`; without a constructor it is `_`.
#[derive(Clone, Debug)]
pub(crate) struct Arm<'s> {
    pub ctor: Option<&'s str>,
    pub fields: Vec<&'s str>,
    /// Of an arm in a body the whole pattern, if it is more than that.
    pub pattern: Option<Pattern<'s>>,
    pub body: Expr<'s>,
}

/// What stands where the body of a function would be.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Link {
    Body,
    Builtin,
    Host(Vec<u8>, Vec<u8>),
}

#[derive(Clone, Debug)]
pub(crate) struct Function<'s> {
    pub is_proc: bool,
    pub export: bool,
    pub compile: bool,
    /// The conditions of `where` are the last.
    pub params: Vec<Param<'s>>,
    pub ret: Option<Expr<'s>>,
    /// `-> ref T`, with the names of `-> ref(a, b) T`.
    pub lends: Option<Vec<&'s str>>,
    pub needs: Vec<(String, Vec<Expr<'s>>)>,
    /// Of a proc the measure after `ends by`.
    pub decreases: Option<Expr<'s>>,
    pub ends: Ends,
    pub link: Link,
}

/// An operation of a service.
#[derive(Clone, Debug)]
pub(crate) struct Operation<'s> {
    pub name: &'s str,
    pub params: Vec<Param<'s>>,
    pub ret: Option<Expr<'s>>,
    /// The proc after `=`.
    pub real: Option<String>,
}

/// `T: Name` behind `where` (5.14).
#[derive(Clone, Debug)]
pub(crate) struct Asked<'s> {
    pub of: &'s str,
    pub interface: String,
}

#[derive(Clone, Debug)]
pub(crate) struct Interface<'s> {
    pub param: Param<'s>,
    /// The interfaces that it asks for.
    pub asks: Vec<Asked<'s>>,
    pub members: Vec<Member<'s>>,
}

/// `fn name(params) -> ret;` or `law ..` in an interface.
#[derive(Clone, Debug)]
pub(crate) struct Member<'s> {
    pub law: bool,
    pub name: &'s str,
    /// Those of a law are ghost.
    pub params: Vec<Param<'s>>,
    pub ret: Expr<'s>,
    /// Whether it has a body, for instances without it.
    pub default: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct Instance<'s> {
    pub interface: String,
    /// The name of the type.
    pub of: String,
    pub params: Vec<Param<'s>>,
    /// The type with its parameters.
    pub whole: Expr<'s>,
    pub asks: Vec<Asked<'s>>,
    /// None of them with `by derive`.
    pub members: Vec<Given<'s>>,
    pub derived: bool,
}

/// `fn name(x, y) { .. }` or `law ..` in an instance.
#[derive(Clone, Debug)]
pub(crate) struct Given<'s> {
    pub law: bool,
    pub name: &'s str,
    pub params: Vec<&'s str>,
    pub decreases: Option<Expr<'s>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sort {
    Type(u32),
    Own,
}

#[derive(Clone, Debug)]
pub(crate) enum Says<'s> {
    Function(Function<'s>),
    Data {
        params: Vec<Param<'s>>,
        sort: Sort,
        ctors: Vec<(&'s str, Vec<Param<'s>>)>,
        /// The fields as C has them, of a struct in `extern "C"`.
        of_c: Option<Vec<Param<'s>>>,
    },
    /// `extern "C" type NAME;`
    Opaque,
    /// `extern "C" proc`
    Procedure(Procedure<'s>),
    BuiltinType {
        params: Vec<Param<'s>>,
        sort: Sort,
    },
    Axiom(Expr<'s>),
    Constant {
        ty: Expr<'s>,
        value: Expr<'s>,
        /// Whether a list `[a, b]` is in the value.
        listed: bool,
    },
    Service {
        params: Vec<Param<'s>>,
        ops: Vec<Operation<'s>>,
    },
    Interface(Interface<'s>),
    Instance(Instance<'s>),
}

#[derive(Clone, Debug)]
pub(crate) struct Statement<'s> {
    pub name: String,
    pub says: Says<'s>,
    /// The bodies in it, which are read when they are compared.
    pub bodies: Vec<BodyText<'s>>,
    /// The whole text with its words, for these.
    pub whole: (&'s str, Rc<Vec<Token<'s>>>),
    /// From its first word to the end of what it says, or the word of a `derive`.
    pub span: Span,
    /// A `derive` wrote it.
    pub derived: bool,
    /// Where the group (5.9) starts that it is in.
    pub group: Option<usize>,
}

/// A declaration that this reader does not understand.
#[derive(Clone, Debug)]
pub struct Unread {
    /// Where the reader stopped.
    pub span: Span,
    /// The name of the declaration, as far as it was read.
    pub name: String,
    /// The form that it does not know.
    pub what: String,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Tok<'s> {
    Word(&'s str),
    /// Up to 2^63, the absolute value of the smallest number.
    Int(u64),
    Float(f64),
    Text(Vec<u8>),
    /// A text with values.
    Values,
    Sign(&'s str),
    /// What is no token of the language.
    Other,
    End,
}

#[derive(Debug)]
pub(crate) struct Token<'s> {
    pub tok: Tok<'s>,
    pub start: usize,
    pub end: usize,
}

/// Longer ones first.
const SIGNS: [&str; 42] = [
    "==.", "!=.", "<=.", ">=.", "..=", "..", "->", "=>", "==", "!=", "<=", ">=", "<.", ">.", "+.", "-.", "*.", "/.", "+%", "-%", "*%",
    "&&", "||", "(", ")", "[", "]", "{", "}", ",", ";", ":", ".", "=", "<", ">", "+", "-", "*", "!", "?", "@",
];

/// The number that starts at `at`, and where it ends.
fn number(text: &str, at: usize) -> (Tok<'_>, usize) {
    let src = text.as_bytes();
    let run = |mut i: usize, f: &dyn Fn(u8) -> bool| {
        while src.get(i).is_some_and(|c| f(*c) || *c == b'_') {
            i += 1;
        }
        i
    };
    let digits = |a: usize, b: usize| text[a..b].replace('_', "");
    let int = |s: &str, radix: u32| u64::from_str_radix(s, radix).ok().filter(|n| *n <= 1 << 63).map_or(Tok::Other, Tok::Int);
    if text[at..].starts_with("0x") {
        let end = run(at + 2, &|c| c.is_ascii_hexdigit());
        return (int(&digits(at + 2, end), 16), end);
    }
    let decimal = |c: u8| c.is_ascii_digit();
    let mut end = run(at, &decimal);
    if src.get(end) != Some(&b'.') || !src.get(end + 1).is_some_and(u8::is_ascii_digit) {
        return (int(&digits(at, end), 10), end);
    }
    end = run(end + 1, &decimal);
    if matches!(src.get(end), Some(b'e' | b'E')) {
        let sign = usize::from(matches!(src.get(end + 1), Some(b'+' | b'-')));
        if src.get(end + 1 + sign).is_some_and(u8::is_ascii_digit) {
            end = run(end + 1 + sign, &decimal);
        }
    }
    (digits(at, end).parse().map_or(Tok::Other, Tok::Float), end)
}

fn tokens(text: &str) -> Vec<Token<'_>> {
    let src = text.as_bytes();
    let mut out = Vec::with_capacity(src.len() / 4);
    let mut i = 0;
    while let Some(&c) = src.get(i) {
        let start = i;
        let word = |c: u8| c == b'_' || c.is_ascii_alphanumeric();
        let tok = match c {
            b' ' | b'\n' | b'\t' | b'\r' => {
                i += 1;
                continue;
            }
            b'/' if src.get(i + 1) == Some(&b'/') => {
                while i < src.len() && (!matches!(src[i], b'\n' | b'\r') || !text::ends_line(src, i)) {
                    i += 1;
                }
                continue;
            }
            b'r' if text::hashes(src, i + 1).is_some() => match text::hashes(src, i + 1).and_then(|n| text::raw(text, i, n)) {
                Some((bytes, end)) => {
                    i = end;
                    Tok::Text(bytes)
                }
                None => Tok::Other,
            },
            b'"' => match if text::has_lines(src, i) { text::lines(text, i, 0, false) } else { text::literal(text, i) } {
                Some((bytes, end)) => {
                    i = end;
                    Tok::Text(bytes)
                }
                None => Tok::Other,
            },
            b'\'' => match text::literal(text, i) {
                Some((bytes, end)) if bytes.len() == 1 => {
                    i = end;
                    Tok::Int(bytes[0].into())
                }
                _ => Tok::Other,
            },
            b'$' if src.get(i + 1) == Some(&b'"') => match text::end_of_values(text, i + 1) {
                Some(end) => {
                    i = end;
                    Tok::Values
                }
                None => Tok::Other,
            },
            c if c.is_ascii_digit() => {
                let (tok, end) = number(text, i);
                i = end;
                tok
            }
            c if word(c) => {
                while src.get(i).is_some_and(|c| word(*c)) {
                    i += 1;
                }
                Tok::Word(&text[start..i])
            }
            // No longer one starts with these.
            b'(' | b')' | b'[' | b']' | b'{' | b'}' | b',' | b';' | b':' => {
                i += 1;
                Tok::Sign(&text[start..i])
            }
            _ => match SIGNS.iter().find(|s| s.as_bytes()[0] == c && src[i..].starts_with(s.as_bytes())) {
                Some(s) => {
                    i += s.len();
                    Tok::Sign(s)
                }
                None => Tok::Other,
            },
        };
        if tok == Tok::Other && i == start {
            i += 1;
        }
        out.push(Token { tok, start, end: i });
    }
    out.push(Token { tok: Tok::End, start: src.len(), end: src.len() });
    out
}

/// Deeper expressions in a statement are not read (LANGUAGE.md 3.8 has the same limit).
const DEEPEST: u32 = 256;

/// The most operators, calls and other parts of an expression on one path from its root. What the parser accepts has fewer; this keeps
/// the recursion over an expression within a large stack. Parts beside each other do not count together, so a statement can be as long
/// as it likes.
const LONGEST: u32 = 20_000;

pub(crate) struct Reader<'s> {
    of: Origin,
    pub text: &'s str,
    /// Where `text` starts in its file.
    pub from: usize,
    pub toks: Rc<Vec<Token<'s>>>,
    pub at: usize,
    /// What is read is a body, which has more forms.
    pub body: bool,
    /// The bodies of the declaration that is read.
    bodies: Vec<BodyText<'s>>,
    depth: u32,
    /// The parts around the one that is read.
    above: u32,
    /// The most parts on a path through what was read since `part` began.
    reach: u32,
    /// Whether there was a list in the constant that is read.
    listed: bool,
    /// The name of the declaration that is being read.
    name: String,
}

pub(crate) type R<T> = Result<T, Unread>;

/// Where a text is from.
#[derive(Clone, Copy)]
pub(crate) enum Origin {
    /// The file with this number.
    File(u32),
    /// What `derive` writes for the word at this place, which is the place of all of it.
    Derive(Span),
}

/// The words of `text` with one space where there is any, and without its comments.
pub fn words(text: &str) -> String {
    let (mut out, mut end) = (String::new(), 0);
    for t in tokens(text).iter().filter(|t| t.tok != Tok::End) {
        if t.start > end && !out.is_empty() {
            out.push(' ');
        }
        out.push_str(text.get(t.start..t.end).unwrap_or_default());
        end = t.end;
    }
    out
}

/// What the declarations of `text` say, in their order.
pub(crate) fn statements(of: Origin, text: &str) -> (Vec<Statement<'_>>, Vec<Unread>) {
    if let Some((at, what)) = text::not_as_shown(text) {
        let n = |x: usize| u32::try_from(x).unwrap_or(u32::MAX);
        let span = match of {
            Origin::File(file) => Span { file, start: n(at), end: n(at + 1) },
            Origin::Derive(span) => span,
        };
        // Nothing of it is compared, so that a declaration of the file has no statement (E4110).
        return (Vec::new(), vec![Unread { span, name: String::new(), what: what.to_string() }]);
    }
    let mut r = Reader::new(of, text, 0, String::new());
    let (mut out, mut unread) = (Vec::new(), Vec::new());
    let mut group = None;
    while *r.peek() != Tok::End {
        if group.is_some() && r.sign("}") {
            group = None;
            continue;
        }
        if group.is_none() && r.is_word("rec") && r.sign_after("{") {
            group = Some(r.at);
            r.at += 2;
            continue;
        }
        let from = r.at;
        match r.declaration() {
            Ok(Some(s)) => out.push(Statement { group, ..s }),
            Ok(None) => {}
            Err(e) => {
                unread.push(e);
                r.depth = 0;
                r.next_declaration(from);
            }
        }
    }
    (out, unread)
}

impl<'s> Reader<'s> {
    pub(crate) fn new(of: Origin, text: &'s str, from: usize, name: String) -> Self {
        Self::at(of, (text, from), (Rc::new(tokens(text)), 0), name)
    }

    /// Starts at the word number `at` of `toks`, the words of `text`.
    pub(crate) fn at(of: Origin, (text, from): (&'s str, usize), (toks, at): (Rc<Vec<Token<'s>>>, usize), name: String) -> Self {
        Reader { of, text, from, toks, at, body: false, bodies: Vec::new(), depth: 0, above: 0, reach: 0, listed: false, name }
    }

    pub(crate) fn peek(&self) -> &Tok<'s> {
        &self.toks[self.at].tok
    }

    pub(crate) fn origin(&self) -> Origin {
        self.of
    }

    pub(crate) fn name(&self) -> String {
        self.name.clone()
    }

    /// Goes on as deep as `outer` is.
    pub(crate) fn deep_as(&mut self, outer: &Self) {
        (self.depth, self.above, self.reach) = (outer.depth, outer.above, outer.above);
    }

    /// Counts `n` parts that stand in each other around what was read.
    pub(crate) fn adds(&mut self, n: usize) -> R<()> {
        self.reach = self.reach.saturating_add(u32::try_from(n).unwrap_or(u32::MAX));
        self.within(self.reach)
    }

    fn derives(&self) -> bool {
        matches!(self.of, Origin::Derive(_))
    }

    fn span(&self, from: usize) -> Span {
        let file = match self.of {
            Origin::File(n) => n,
            Origin::Derive(span) => return span,
        };
        let to = self.at.max(from + 1) - 1;
        let n = |x: usize| u32::try_from(self.from + x).unwrap_or(u32::MAX);
        Span { file, start: n(self.toks[from].start), end: n(self.toks[to].end) }
    }

    pub(crate) fn unread<T>(&self, what: &str) -> R<T> {
        Err(Unread { span: self.span(self.at), name: self.name.clone(), what: what.to_string() })
    }

    pub(crate) fn is_sign(&self, s: &str) -> bool {
        matches!(self.peek(), Tok::Sign(x) if *x == s)
    }

    pub(crate) fn sign_after(&self, s: &str) -> bool {
        matches!(self.toks.get(self.at + 1), Some(Token { tok: Tok::Sign(x), .. }) if *x == s)
    }

    pub(crate) fn is_word(&self, w: &str) -> bool {
        matches!(self.peek(), Tok::Word(x) if *x == w)
    }

    pub(crate) fn sign(&mut self, s: &str) -> bool {
        let is = self.is_sign(s);
        self.at += usize::from(is);
        is
    }

    pub(crate) fn word(&mut self, w: &str) -> bool {
        let is = self.is_word(w);
        self.at += usize::from(is);
        is
    }

    pub(crate) fn need(&mut self, s: &str) -> R<()> {
        if self.sign(s) {
            Ok(())
        } else {
            self.unread(&format!("something else than `{s}`"))
        }
    }

    pub(crate) fn identifier(&mut self) -> R<&'s str> {
        match self.peek() {
            Tok::Word(w) => {
                let w = *w;
                self.at += 1;
                Ok(w)
            }
            _ => self.unread("something else than a name"),
        }
    }

    pub(crate) fn path(&mut self) -> R<Vec<&'s str>> {
        let mut path = vec![self.identifier()?];
        while self.is_sign(".") && matches!(self.toks.get(self.at + 1), Some(Token { tok: Tok::Word(_), .. })) {
            self.at += 1;
            path.push(self.identifier()?);
        }
        Ok(path)
    }

    fn text(&mut self) -> R<Vec<u8>> {
        match self.peek() {
            Tok::Text(b) => {
                let b = b.clone();
                self.at += 1;
                Ok(b)
            }
            _ => self.unread("something else than a string"),
        }
    }

    /// Items up to `close`, with commas between them.
    pub(crate) fn list<T>(&mut self, close: &str, mut item: impl FnMut(&mut Self) -> R<T>) -> R<Vec<T>> {
        let mut out = Vec::new();
        while !self.sign(close) {
            out.push(item(self)?);
            if !self.sign(",") {
                self.need(close)?;
                break;
            }
        }
        Ok(out)
    }

    /// Past the bracket that is opened here and everything in it.
    pub(crate) fn skip(&mut self) -> R<()> {
        let mut depth = 0u32;
        loop {
            match self.peek() {
                Tok::Sign("(" | "[" | "{") => depth += 1,
                Tok::Sign(")" | "]" | "}") => depth -= 1,
                Tok::End => return self.unread("a bracket that is not closed"),
                _ => {}
            }
            self.at += 1;
            if depth == 0 {
                return Ok(());
            }
        }
    }

    /// After a declaration that starts at `from` and is not understood, to the next that follows an end.
    fn next_declaration(&mut self, from: usize) {
        const FIRST: [&str; 13] =
            ["fn", "proc", "type", "const", "axiom", "builtin", "extern", "export", "import", "service", "rec", "interface", "instance"];
        self.at = from;
        let mut depth = 0i32;
        while *self.peek() != Tok::End {
            let end = self.at > from
                && match &self.toks[self.at - 1].tok {
                    Tok::Sign("}" | ";" | ")") => true,
                    // `extern "C" proc`
                    Tok::Text(_) if self.at >= 2 && self.toks[self.at - 2].tok == Tok::Word("extern") => false,
                    // The condition of a refinement can end with anything. In it no name stands behind these words.
                    Tok::Word("if" | "match" | "in" | "export" | "extern" | "builtin") | Tok::Sign(_) => false,
                    _ => match self.toks.get(self.at + 1).map(|t| &t.tok) {
                        Some(Tok::Word(w)) => !matches!(*w, "in" | "with" | "as" | "returns" | "where" | "derive"),
                        Some(Tok::Sign("{")) => self.is_word("rec"),
                        _ => false,
                    },
                };
            let bench = self.is_word("bench") && matches!(self.toks.get(self.at + 1).map(|t| &t.tok), Some(Tok::Text(_)));
            if depth == 0 && end && (bench || self.at_compile() || matches!(self.peek(), Tok::Word(w) if FIRST.contains(w))) {
                return;
            }
            match self.peek() {
                Tok::Sign("(" | "[" | "{") => depth += 1,
                Tok::Sign(")" | "]" | "}") => depth -= 1,
                _ => {}
            }
            self.at += 1;
        }
    }

    // ----- declarations -------------------------------------------------------------

    /// Before `compile fn`. Alone the word is a name.
    fn at_compile(&self) -> bool {
        self.is_word("compile") && matches!(self.toks.get(self.at + 1).map(|t| &t.tok), Some(Tok::Word("fn")))
    }

    fn declaration(&mut self) -> R<Option<Statement<'s>>> {
        let from = self.at;
        self.name.clear();
        self.bodies.clear();
        (self.above, self.reach) = (0, 0);
        if self.word("import") {
            self.text()?;
            self.need(";")?;
            return Ok(None);
        }
        let export = self.word("export");
        let compile = !export && self.at_compile();
        self.at += usize::from(compile);
        let word = self.identifier()?;
        let (name, says) = match word {
            "fn" | "proc" => {
                let name = self.named()?;
                let f = Function { compile, ..self.function(word == "proc", export)? };
                let span = self.span(from);
                self.skip_body("")?;
                return Ok(Some(self.stated(name, Says::Function(f), span)));
            }
            // `bench "name" { .. }` is a proc with this name (docs/TOOLS.md).
            "bench" => {
                let text = self.text()?;
                self.name = format!("bench \"{}\"", String::from_utf8_lossy(&text));
                let ret = Some(Expr::Name(vec!["Bool"]));
                let f = Function {
                    is_proc: true,
                    export,
                    compile: false,
                    params: Vec::new(),
                    ret,
                    lends: None,
                    needs: Vec::new(),
                    decreases: None,
                    ends: Ends::Unsaid,
                    link: Link::Body,
                };
                let (name, span) = (self.name.clone(), self.span(from));
                self.skip_body("")?;
                return Ok(Some(self.stated(name, Says::Function(f), span)));
            }
            "type" => {
                let name = self.named()?;
                (name, self.data()?)
            }
            "service" => {
                let name = self.named()?;
                let params = self.params_if_any()?;
                self.need("{")?;
                (name, Says::Service { params, ops: self.list("}", Self::operation)? })
            }
            "interface" => {
                let name = self.named()?;
                (name, Says::Interface(self.interface()?))
            }
            "instance" => {
                let i = self.instance()?;
                (instance_name(&i.interface, &i.of), Says::Instance(i))
            }
            "const" => {
                let name = self.named()?;
                self.need(":")?;
                let mut ty = self.expr()?;
                self.need("=")?;
                self.listed = false;
                let value = self.expr()?;
                counted(&mut ty, &value);
                self.need(";")?;
                (name, Says::Constant { ty, value, listed: self.listed })
            }
            "axiom" => {
                let name = self.named()?;
                self.need(":")?;
                let ty = self.expr()?;
                self.need(";")?;
                (name, Says::Axiom(ty))
            }
            "extern" if matches!(self.peek(), Tok::Text(b) if b == b"C") => {
                self.at += 1;
                self.foreign()?
            }
            "extern" => {
                if !self.word("proc") {
                    return self.unread("an `extern` that is no proc");
                }
                let name = self.named()?;
                let mut f = self.function(true, false)?;
                self.need("=")?;
                f.link = Link::Host(self.text()?, self.text()?);
                self.need(";")?;
                (name, Says::Function(f))
            }
            "builtin" => {
                let word = self.identifier()?;
                let name = self.named()?;
                let says = if word == "type" {
                    let params = self.params_if_any()?;
                    self.need(":")?;
                    Says::BuiltinType { params, sort: self.sort()? }
                } else {
                    let mut f = self.function(word == "proc", false)?;
                    f.link = Link::Builtin;
                    Says::Function(f)
                };
                self.need(";")?;
                (name, says)
            }
            _ => {
                self.at = from;
                return self.unread("no declaration");
            }
        };
        let span = self.span(from);
        Ok(Some(self.stated(name, says, span)))
    }

    fn stated(&mut self, name: String, says: Says<'s>, span: Span) -> Statement<'s> {
        Statement {
            name,
            says,
            bodies: std::mem::take(&mut self.bodies),
            whole: (self.text, self.toks.clone()),
            span,
            derived: self.derives(),
            group: None,
        }
    }

    /// After `extern "C"` (docs/FFI.md).
    fn foreign(&mut self) -> R<(String, Says<'s>)> {
        if self.word("type") {
            let name = self.named()?;
            if self.sign(";") {
                return Ok((name, Says::Opaque));
            }
            let mut says = self.data()?;
            let Says::Data { ctors, of_c, .. } = &mut says else { return self.unread("something else than a struct of C") };
            let [(_, fields)] = ctors.as_mut_slice() else { return self.unread("a struct of C with more than one constructor") };
            let written = std::mem::take(fields);
            *fields = structure(&written);
            *of_c = Some(written);
            return Ok((name, says));
        }
        if !self.word("proc") {
            return self.unread("an `extern \"C\"` that is no type and no proc");
        }
        let name = self.named()?;
        self.need("(")?;
        let params = self.list(")", Self::param)?;
        let gives = if self.sign("->") { Some(self.expr()?) } else { None };
        let mut conditions = Vec::new();
        self.conditions(&mut conditions)?;
        self.need("=")?;
        let of = (self.text()?, self.text()?);
        self.need(";")?;
        Ok((name, Says::Procedure(Procedure::new(params, gives, conditions, of))))
    }

    fn named(&mut self) -> R<String> {
        self.name = self.path()?.join(".");
        Ok(self.name.clone())
    }

    /// Past the body of the function, or of the member `of` of an interface or an instance.
    fn skip_body(&mut self, of: &'s str) -> R<()> {
        if !self.is_sign("{") {
            return self.unread("a function without a body");
        }
        let (first, from) = (self.at, self.toks[self.at].start);
        self.skip()?;
        let text = &self.text[from..self.toks[self.at - 1].end];
        self.bodies.push(BodyText { of, text, from: self.from + from, first });
        Ok(())
    }

    /// The `(a, b)` of `-> ref(a, b) T`. In `-> ref (T)` the parentheses belong to the type: it ends there.
    fn lenders(&mut self) -> R<Vec<&'s str>> {
        let start = self.at;
        if self.sign("(") {
            let mut names = Vec::new();
            while let Tok::Word(w) = *self.peek() {
                names.push(w);
                self.at += 1;
                if !self.sign(",") {
                    break;
                }
            }
            let ends = matches!(self.peek(), Tok::Sign(")")) && self.sign(")");
            let more = match *self.peek() {
                Tok::Word(w) => !matches!(w, "where" | "needs" | "decreases"),
                Tok::Sign(s) => s == "(",
                _ => false,
            };
            if ends && more && !names.is_empty() {
                return Ok(names);
            }
            self.at = start;
        }
        Ok(Vec::new())
    }

    fn function(&mut self, is_proc: bool, export: bool) -> R<Function<'s>> {
        self.need("(")?;
        let mut params = self.list(")", Self::own_param)?;
        let arrow = self.sign("->");
        let lends = if arrow && self.word("ref") { Some(self.lenders()?) } else { None };
        let ret = if arrow { Some(self.expr()?) } else { None };
        self.conditions(&mut params)?;
        let decreases = if self.word("decreases") { Some(self.expr()?) } else { None };
        let mut needs = Vec::new();
        if self.word("needs") {
            loop {
                let name = self.path()?.join(".");
                let args = if self.sign("(") { self.list(")", Self::expr)? } else { Vec::new() };
                needs.push((name, args));
                if !self.sign(",") {
                    break;
                }
            }
        }
        let mut ends = Ends::Unsaid;
        let mut decreases = decreases;
        if is_proc && self.word("forever") {
            ends = Ends::Forever;
        } else if is_proc && self.word("ends") {
            ends = Ends::Always;
            if self.word("by") {
                decreases = Some(self.expr()?);
            }
        }
        Ok(Function { is_proc, export, compile: false, params, ret, lends, needs, decreases, ends, link: Link::Body })
    }

    /// `where lo: a, b`: ghost parameters.
    pub(crate) fn conditions(&mut self, params: &mut Vec<Param<'s>>) -> R<()> {
        if self.word("where") {
            params.push(self.condition()?);
            while self.sign(",") && !self.after_conditions() {
                params.push(self.condition()?);
            }
        }
        Ok(())
    }

    /// Whether what stands here follows on conditions that end with a comma. `ends`, `forever` and `by` can be the names of variables.
    fn after_conditions(&self) -> bool {
        let next = self.toks.get(self.at + 1).map(|t| &t.tok);
        match self.peek() {
            Tok::Sign("{" | ";" | "=") | Tok::Word("decreases" | "needs") => true,
            Tok::Word("ends") => matches!(next, Some(Tok::Word("by") | Tok::Sign("{"))),
            Tok::Word("forever") => matches!(next, Some(Tok::Sign("{"))),
            // `instance .. by derive`.
            Tok::Word("by") => matches!(next, Some(Tok::Word("derive"))),
            _ => false,
        }
    }

    pub(crate) fn condition(&mut self) -> R<Param<'s>> {
        let name = if self.sign_after(":") {
            let name = self.identifier()?;
            self.at += 1;
            name
        } else {
            "_"
        };
        Ok(Param { mult: Mult::Ghost, name, ty: self.expr()?, condition: true, by: None })
    }

    pub(crate) fn mult(&mut self) -> Mult {
        if self.word("ghost") {
            Mult::Ghost
        } else if self.word("ref") {
            Mult::Ref
        } else {
            Mult::Many
        }
    }

    fn param(&mut self) -> R<Param<'s>> {
        let mult = self.mult();
        let name = self.identifier()?;
        self.need(":")?;
        Ok(Param { mult, name, ty: self.expr()?, condition: false, by: None })
    }

    /// A parameter of a declaration, which can have a `by`.
    fn own_param(&mut self) -> R<Param<'s>> {
        let mut param = self.param()?;
        if self.word("by") {
            param.by = Some(self.path()?.join("."));
        }
        Ok(param)
    }

    fn params_if_any(&mut self) -> R<Vec<Param<'s>>> {
        if self.sign("(") {
            self.list(")", Self::own_param)
        } else {
            Ok(Vec::new())
        }
    }

    fn sort(&mut self) -> R<Sort> {
        match self.primary()? {
            Expr::Type(n) => Ok(Sort::Type(n)),
            Expr::Own => Ok(Sort::Own),
            _ => self.unread("something else than a sort"),
        }
    }

    /// The options for `derive`, `@name(..)`, behind a field, a constructor or a type (5.8). They say nothing about the type.
    fn options(&mut self) -> R<()> {
        while self.sign("@") {
            self.path()?;
            if self.is_sign("(") {
                self.skip()?;
            }
        }
        Ok(())
    }

    fn field(&mut self) -> R<Param<'s>> {
        let field = self.param()?;
        self.options()?;
        Ok(field)
    }

    fn data(&mut self) -> R<Says<'s>> {
        let params = self.params_if_any()?;
        let sort = if self.sign(":") { self.sort()? } else { Sort::Type(0) };
        let ctors = if self.sign("=") {
            // A refinement is the type `{ of(self: base) where condition }` (5.11).
            let base = Param { mult: Mult::Many, name: REFINED_VALUE, ty: self.expr()?, condition: false, by: None };
            if !self.word("where") {
                return self.unread("a refinement without a condition");
            }
            let fields = vec![base, self.condition()?];
            self.sign(";");
            vec![(REFINED, fields)]
        } else {
            self.need("{")?;
            self.list("}", |r| {
                let name = r.identifier()?;
                let mut fields = if r.sign("(") { r.list(")", Self::field)? } else { Vec::new() };
                r.options()?;
                if r.word("where") {
                    fields.push(r.condition()?);
                }
                Ok((name, fields))
            })?
        };
        self.options()?;
        if self.is_word("derive") && self.sign_after("(") {
            self.at += 1;
            self.skip()?;
        }
        Ok(Says::Data { params, sort, ctors, of_c: None })
    }

    /// The conditions of an interface or an instance, which are all of the form `T: Name`.
    fn asks(&mut self) -> R<Vec<Asked<'s>>> {
        let mut out = Vec::new();
        if self.word("where") {
            loop {
                let of = self.identifier()?;
                self.need(":")?;
                out.push(Asked { of, interface: self.path()?.join(".") });
                if !self.sign(",") || self.after_conditions() {
                    break;
                }
            }
        }
        Ok(out)
    }

    /// `fn` or `law` before a member. Whether it is a law.
    fn is_law(&mut self) -> R<bool> {
        match self.identifier()? {
            "law" => Ok(true),
            "fn" => Ok(false),
            _ => self.unread("something else than a member"),
        }
    }

    fn interface(&mut self) -> R<Interface<'s>> {
        self.need("(")?;
        let mut params = self.list(")", Self::param)?;
        let (Some(param), true) = (params.pop(), params.is_empty()) else {
            return self.unread("an interface with other parameters than one");
        };
        let asks = self.asks()?;
        if asks.iter().any(|a| a.of != param.name) {
            return self.unread("a condition of an interface about something else");
        }
        self.need("{")?;
        let mut members = Vec::new();
        while !self.sign("}") {
            let law = self.is_law()?;
            let name = self.identifier()?;
            self.need("(")?;
            let mut params = self.list(")", Self::param)?;
            self.need("->")?;
            let ret = self.expr()?;
            self.conditions(&mut params)?;
            if law {
                params.iter_mut().for_each(|p| p.mult = Mult::Ghost);
            }
            let default = self.is_sign("{");
            if default {
                self.skip_body(name)?;
            } else {
                self.need(";")?;
            }
            members.push(Member { law, name, params, ret, default });
        }
        Ok(Interface { param, asks, members })
    }

    fn instance(&mut self) -> R<Instance<'s>> {
        let interface = self.path()?.join(".");
        self.name = format!("instance {interface}");
        self.need("(")?;
        let of = self.path()?;
        let params = self.params_if_any()?;
        self.sign(",");
        self.need(")")?;
        let whole = match params.is_empty() {
            true => Expr::Name(of.clone()),
            false => Expr::Call(Box::new(Expr::Name(of.clone())), params.iter().map(|p| Expr::Name(vec![p.name])).collect()),
        };
        let of = of.join(".");
        self.name = instance_name(&interface, &of);
        let asks = self.asks()?;
        let mut members = Vec::new();
        let derived = self.word("by");
        if derived {
            if !self.word("derive") {
                return self.unread("something else than `derive`");
            }
            self.sign(";");
        } else {
            self.need("{")?;
            while !self.sign("}") {
                let law = self.is_law()?;
                let name = self.identifier()?;
                self.need("(")?;
                let params = self.list(")", Self::identifier)?;
                let decreases = if self.word("decreases") { Some(self.expr()?) } else { None };
                self.skip_body(name)?;
                members.push(Given { law, name, params, decreases });
            }
        }
        Ok(Instance { interface, of, params, whole, asks, members, derived })
    }

    fn operation(&mut self) -> R<Operation<'s>> {
        let name = self.identifier()?;
        self.need("(")?;
        let mut params = self.list(")", Self::param)?;
        let ret = if self.sign("->") { Some(self.expr()?) } else { None };
        if self.word("where") {
            params.push(self.condition()?);
        }
        let real = if self.sign("=") { Some(self.path()?.join(".")) } else { None };
        Ok(Operation { name, params, ret, real })
    }

    // ----- expressions --------------------------------------------------------------

    pub(crate) fn expr(&mut self) -> R<Expr<'s>> {
        self.depth += 1;
        if self.depth > DEEPEST {
            return self.unread("an expression that is nested too deep");
        }
        let e = self.part(Self::expr_at_depth);
        self.depth -= 1;
        e
    }

    /// Reads one of several parts that stand beside each other.
    fn part<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let beside = std::mem::replace(&mut self.reach, self.above);
        let r = f(self);
        self.reach = self.reach.max(beside);
        r
    }

    /// Reads a part that is one deeper than what is read now.
    pub(crate) fn below<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.above += 1;
        self.within(self.above)?;
        let r = self.part(f);
        self.above -= 1;
        r
    }

    /// Whether the `(` here starts the parameters of a function type.
    fn dependent(&self) -> bool {
        let tok = |i: usize| self.toks.get(self.at + i).map(|t| &t.tok);
        let named = |i: usize| matches!((tok(i), tok(i + 1)), (Some(Tok::Word(_)), Some(Tok::Sign(":"))));
        named(1) || (matches!(tok(1), Some(Tok::Word("ghost" | "ref"))) && named(2))
    }

    fn expr_at_depth(&mut self) -> R<Expr<'s>> {
        if self.is_sign("(") && self.dependent() {
            self.at += 1;
            let params = self.list(")", Self::param)?;
            self.need("->")?;
            return Ok(Expr::Arrow(params, Box::new(self.expr()?)));
        }
        if self.is_word("proc") && self.sign_after("(") {
            self.at += 2;
            let binders = self.list(")", Self::binder)?;
            if self.sign("=>") {
                return Ok(Expr::Lambda(binders, Box::new(self.expr()?)));
            }
            let mut params = Vec::new();
            for b in binders {
                let Some(ty) = b.ty else { return self.unread("a parameter without a type") };
                params.push(Param { mult: b.mult, name: b.name, ty, condition: false, by: None });
            }
            let ret = if self.sign("->") { Some(Box::new(self.expr()?)) } else { None };
            if self.word("where") {
                params.push(self.condition()?);
            }
            return Ok(Expr::Proc(params, ret));
        }
        let e = self.or()?;
        if self.sign("->") {
            let to = self.expr()?;
            return Ok(Expr::Arrow(vec![Param { mult: Mult::Many, name: "_", ty: e, condition: false, by: None }], Box::new(to)));
        }
        Ok(e)
    }

    fn binder(&mut self) -> R<Binder<'s>> {
        let mult = self.mult();
        let name = self.identifier()?;
        let ty = if self.sign(":") { Some(self.expr()?) } else { None };
        Ok(Binder { mult, name, ty })
    }

    /// Counts a part around all that `part` has read.
    fn link(&mut self) -> R<()> {
        self.reach += 1;
        self.within(self.reach)
    }

    fn within(&self, parts: u32) -> R<()> {
        if parts > LONGEST {
            return self.unread("an expression with too many operators");
        }
        Ok(())
    }

    /// The operator here, if it is one of `ops`.
    fn operator(&mut self, ops: &[&str]) -> Option<&'s str> {
        match self.peek() {
            Tok::Sign(s) if ops.contains(s) => {
                let s = *s;
                self.at += 1;
                Some(s)
            }
            _ => None,
        }
    }

    fn or(&mut self) -> R<Expr<'s>> {
        self.joined("||", Self::and).map(|(e, _)| e)
    }

    fn and(&mut self) -> R<Expr<'s>> {
        self.joined("&&", Self::comparison).map(|(e, _)| e)
    }

    /// Operands of `op`, and whether there was more than one.
    fn joined(&mut self, op: &str, operand: fn(&mut Self) -> R<Expr<'s>>) -> R<(Expr<'s>, bool)> {
        let a = operand(self)?;
        let Some(op) = self.operator(&[op]) else { return Ok((a, false)) };
        self.link()?;
        let (b, goes_on) = self.below(|r| r.joined(op, operand))?;
        let is_apart = !goes_on && matches!(&b, Expr::Two(of, ..) if *of == op);
        let b = if is_apart { Expr::Apart(Box::new(b)) } else { b };
        Ok((Expr::Two(op, Box::new(a), Box::new(b)), true))
    }

    fn comparison(&mut self) -> R<Expr<'s>> {
        let a = self.sum()?;
        if self.word("in") {
            if let Tok::Text(bytes) = self.peek() {
                let bytes = bytes.clone();
                self.at += 1;
                return Ok(Expr::Among(Box::new(a), bytes));
            }
            let lo = Box::new(self.part(Self::sum)?);
            let closed = !self.sign("..");
            if closed {
                self.need("..=")?;
            }
            return Ok(Expr::Within { value: Box::new(a), lo, hi: Box::new(self.part(Self::sum)?), closed });
        }
        match self.operator(&["==", "!=", "<", "<=", ">", ">=", "==.", "!=.", "<.", "<=.", ">.", ">=."]) {
            Some(op) => Ok(Expr::Two(op, Box::new(a), Box::new(self.part(Self::sum)?))),
            None => Ok(a),
        }
    }

    pub(crate) fn sum(&mut self) -> R<Expr<'s>> {
        let mut a = self.product()?;
        while let Some(op) = self.operator(&["+", "-", "+%", "-%", "+.", "-."]) {
            a = Expr::Two(op, Box::new(a), Box::new(self.part(Self::product)?));
            self.link()?;
        }
        Ok(a)
    }

    fn product(&mut self) -> R<Expr<'s>> {
        let mut a = self.unary()?;
        while let Some(op) = self.operator(&["*", "*%", "*.", "/."]) {
            a = Expr::Two(op, Box::new(a), Box::new(self.part(Self::unary)?));
            self.link()?;
        }
        Ok(a)
    }

    fn unary(&mut self) -> R<Expr<'s>> {
        let mut signs = Vec::new();
        while let Some(op) = self.operator(&["!", "-"]) {
            self.link()?;
            signs.push(op);
        }
        // The smallest number is the only one whose digits need their sign.
        let mut e = if signs.last() == Some(&"-") && *self.peek() == Tok::Int(1 << 63) {
            self.at += 1;
            Expr::Int(i64::MIN, At(self.from + self.toks[self.at - 2].start))
        } else {
            self.postfix()?
        };
        for op in signs.into_iter().rev() {
            e = if op == "!" { Expr::Not(Box::new(e)) } else { Expr::Minus(Box::new(e)) };
        }
        Ok(e)
    }

    fn postfix(&mut self) -> R<Expr<'s>> {
        let mut e = self.primary()?;
        loop {
            self.link()?;
            if self.sign("(") {
                let args = self.list(")", Self::argument)?;
                e = Expr::Call(Box::new(e), args);
            } else if self.sign("[") {
                let i = self.expr()?;
                self.need("]")?;
                e = Expr::At(Box::new(e), Box::new(i));
            } else if self.sign(".") {
                e = Expr::Field(Box::new(e), self.identifier()?);
            } else if self.is_word("with") && self.sign_after("{") {
                self.at += 2;
                let new = self.list("}", |r| {
                    let field = r.identifier()?;
                    r.need("=")?;
                    Ok((field, r.expr()?))
                })?;
                e = Expr::With(Box::new(e), new);
            } else if self.is_sign("?") {
                if !self.body {
                    return self.unread("a `?`");
                }
                self.at += 1;
                e = Expr::Runs(Box::new(Runs::Try(e)));
            } else {
                return Ok(e);
            }
        }
    }

    /// `value` or `name = value`
    pub(crate) fn argument(&mut self) -> R<Expr<'s>> {
        if !matches!(self.peek(), Tok::Word(_)) || !self.sign_after("=") {
            return self.expr();
        }
        let name = self.identifier()?;
        self.at += 1;
        Ok(Expr::Named(name, Box::new(self.expr()?)))
    }

    fn primary(&mut self) -> R<Expr<'s>> {
        if self.body {
            if let Some(e) = self.form()? {
                return Ok(e);
            }
        }
        let at = At(self.from + self.toks[self.at].start);
        let e = match self.peek() {
            Tok::Int(n) => match i64::try_from(*n) {
                Ok(n) => Expr::Int(n, at),
                Err(_) => return self.unread("a number over 9223372036854775807"),
            },
            Tok::Float(x) => Expr::Float(*x, at),
            Tok::Text(b) => Expr::Text(b.clone(), at),
            Tok::Values => return self.unread("a text with values"),
            Tok::Sign("(") => {
                self.at += 1;
                let e = self.expr()?;
                self.need(")")?;
                return Ok(e);
            }
            Tok::Sign("{") => return self.block(),
            Tok::Sign("[") => {
                self.at += 1;
                self.listed = true;
                return Ok(Expr::List(self.list("]", Self::expr)?));
            }
            Tok::Word(w) => match *w {
                "Type" => {
                    self.at += 1;
                    if !self.sign("(") {
                        return Ok(Expr::Type(0));
                    }
                    let Tok::Int(n) = *self.peek() else { return self.unread("a universe that is no number") };
                    self.at += 1;
                    self.need(")")?;
                    return Ok(Expr::Type(u32::try_from(n).unwrap_or(u32::MAX)));
                }
                "Own" => Expr::Own,
                "auto" => Expr::Auto,
                "if" => return self.choice(),
                "match" => return self.cases(),
                "fn" => {
                    self.at += 1;
                    self.need("(")?;
                    let binders = self.list(")", Self::binder)?;
                    self.need("=>")?;
                    return Ok(Expr::Lambda(binders, Box::new(self.expr()?)));
                }
                "loop" | "continue" | "break" | "provide" => return self.unread("a loop or a `provide`"),
                _ => return Ok(Expr::Name(self.path()?)),
            },
            _ => return self.unread("something else than an expression"),
        };
        self.at += 1;
        Ok(e)
    }

    /// `{ let x = a; b }`
    pub(crate) fn block(&mut self) -> R<Expr<'s>> {
        if self.body {
            return self.sequence(false);
        }
        self.need("{")?;
        let mut lets = Vec::new();
        let last = loop {
            if self.sign("}") {
                break Expr::Unit;
            }
            if self.is_word("par") || self.is_word("spawn") {
                return self.unread("a thread");
            }
            let ghost = self.is_word("ghost");
            if ghost {
                self.at += 1;
            }
            if self.word("let") {
                let name = self.identifier()?;
                if self.is_sign("(") {
                    return self.unread("a `let` with a pattern");
                }
                let ty = if self.sign(":") { Some(Box::new(self.expr()?)) } else { None };
                self.need("=")?;
                let val = Box::new(self.expr()?);
                self.need(";")?;
                lets.push((ghost, name, ty, val));
                continue;
            }
            let e = self.expr()?;
            if self.sign("}") {
                break e;
            }
            let block = matches!(self.toks[self.at - 1].tok, Tok::Sign("}"));
            if !self.sign(";") && !block {
                return self.unread("something else than the end of a statement");
            }
            lets.push((false, "_", None, Box::new(e)));
        };
        self.adds(lets.len())?;
        let wrap = |body: Expr<'s>, (ghost, name, ty, val)| Expr::Let { ghost, name, ty, val, body: Box::new(body) };
        Ok(lets.into_iter().rev().fold(last, wrap))
    }

    fn choice(&mut self) -> R<Expr<'s>> {
        self.at += 1;
        let cond = Box::new(self.expr()?);
        let with = if self.word("with") { Some(self.identifier()?) } else { None };
        let yes = Box::new(self.below(Self::block)?);
        let no = Box::new(match (self.word("else"), self.is_word("if")) {
            (false, _) => Expr::Unit,
            (true, true) => self.below(Self::choice)?,
            (true, false) => self.below(Self::block)?,
        });
        Ok(Expr::If { cond, with, yes, no })
    }

    fn cases(&mut self) -> R<Expr<'s>> {
        self.at += 1;
        // Whether it takes an owned value apart is nothing that a statement could say.
        self.word("ref");
        let on = Box::new(self.expr()?);
        let named = if self.word("as") { Some(self.identifier()?) } else { None };
        let with = if self.word("with") { Some(self.identifier()?) } else { None };
        let returns = if self.word("returns") { Some((named, Box::new(self.expr()?))) } else { None };
        if self.body {
            let arms = self.arms()?;
            return Ok(Expr::Match { on, with, returns, arms });
        }
        self.need("{")?;
        let mut arms = Vec::new();
        while !self.sign("}") {
            let ctor = match self.peek() {
                Tok::Word("_") => None,
                Tok::Word(w) => Some(*w),
                _ => return self.unread("a pattern for a number or a string"),
            };
            self.at += 1;
            let mut fields = Vec::new();
            if self.sign("(") {
                fields = self.list(")", |r| {
                    let name = r.identifier()?;
                    if r.is_sign("(") || matches!(name, "true" | "false") {
                        return r.unread("a pattern in a pattern");
                    }
                    Ok(name)
                })?;
            }
            self.need("=>")?;
            arms.push(Arm { ctor, fields, pattern: None, body: self.expr()? });
            let block = matches!(self.toks[self.at - 1].tok, Tok::Sign("}"));
            if !self.sign(",") && !block && !self.is_sign("}") {
                return self.unread("something else than the end of an arm");
            }
        }
        Ok(Expr::Match { on, with, returns, arms })
    }
}

/// `n` for the `_` in `vec.Table(T, _)` and `Array(T, _)`, the types of the list `value` of `n` elements (3.7). For one in `T` the first
/// element that is a list counts, and one that is written in another way does not.
fn counted(ty: &mut Expr, value: &Expr) {
    let (Expr::Call(f, args), Expr::List(elements)) = (unnamed(ty), value) else { return };
    let Expr::Name(path) = &**f else { return };
    let of = match (path.as_slice(), args.as_mut_slice()) {
        (["vec", "Table"] | ["Array"], [of, count]) => {
            let count = unnamed(count);
            if matches!(count, Expr::Name(p) if p.as_slice() == ["_"]) {
                *count = Expr::Int(i64::try_from(elements.len()).unwrap_or(i64::MAX), At(0));
            }
            of
        }
        (["vec", "Vec"], [of]) => of,
        _ => return,
    };
    elements.iter().for_each(|e| counted(of, e));
}

/// `e` for the argument `x = e`.
fn unnamed<'e, 's>(e: &'e mut Expr<'s>) -> &'e mut Expr<'s> {
    match e {
        Expr::Named(_, e) => e,
        e => e,
    }
}

/// Gives `f` each name with its fields that is in `e`.
pub(crate) fn names(e: &Expr, f: &mut dyn FnMut(&[&str])) {
    let params = |ps: &[Param], f: &mut dyn FnMut(&[&str])| ps.iter().for_each(|p| names(&p.ty, f));
    match e {
        Expr::Name(path) => f(path),
        Expr::Int(..) | Expr::Float(..) | Expr::Text(..) | Expr::Type(_) | Expr::Own | Expr::Auto | Expr::Unit => {}
        Expr::Call(g, args) => {
            names(g, f);
            args.iter().for_each(|a| names(a, f));
        }
        Expr::List(elements) => elements.iter().for_each(|e| names(e, f)),
        Expr::Named(_, a) | Expr::Field(a, _) | Expr::Not(a) | Expr::Minus(a) | Expr::Apart(a) => names(a, f),
        Expr::At(a, b) | Expr::Two(_, a, b) => {
            names(a, f);
            names(b, f);
        }
        Expr::Among(a, _) => names(a, f),
        Expr::Within { value, lo, hi, .. } => [value, lo, hi].into_iter().for_each(|e| names(e, f)),
        Expr::With(value, new) => {
            names(value, f);
            new.iter().for_each(|(_, e)| names(e, f));
        }
        Expr::Arrow(ps, to) => {
            params(ps, f);
            names(to, f);
        }
        Expr::Proc(ps, to) => {
            params(ps, f);
            to.iter().for_each(|to| names(to, f));
        }
        Expr::Lambda(binders, body) => {
            binders.iter().filter_map(|b| b.ty.as_ref()).for_each(|ty| names(ty, f));
            names(body, f);
        }
        Expr::Let { ty, val, body, .. } => {
            ty.iter().for_each(|ty| names(ty, f));
            names(val, f);
            names(body, f);
        }
        Expr::If { cond, yes, no, .. } => [cond, yes, no].into_iter().for_each(|e| names(e, f)),
        Expr::Match { on, returns, arms, .. } => {
            names(on, f);
            returns.iter().for_each(|(_, ty)| names(ty, f));
            arms.iter().for_each(|a| names(&a.body, f));
        }
        Expr::Runs(form) => form.parts(&mut |e| names(e, f)),
    }
}
