//! Source spans and diagnostics.

/// A byte range in a source file. `file` indexes the driver's list of sources.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Span {
    pub file: u32,
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub const NONE: Span = Span { file: u32::MAX, start: 0, end: 0 };

    pub fn new(file: u32, start: u32, end: u32) -> Span {
        Span { file, start, end }
    }

    /// The smallest span covering both. `NONE` is the identity.
    pub fn to(self, other: Span) -> Span {
        if self == Span::NONE {
            return other;
        }
        if other == Span::NONE || other.file != self.file {
            return self;
        }
        Span { file: self.file, start: self.start.min(other.start), end: self.end.max(other.end) }
    }
}

/// One error. Codes are stable: `E0xxx` lexer and parser, `E1xxx` name resolution and
/// desugaring, `E2xxx` kernel, `E3xxx` lowering and code generation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diag {
    pub code: &'static str,
    /// One line, no trailing period, no source text.
    pub message: String,
    pub span: Span,
    /// Extra lines such as `expected: ...`, `actual: ...`, or a hole's goal and context.
    pub notes: Vec<String>,
    /// Values for which a goal is false, each a term and its value, as a note says it: for programs that
    /// show diagnostics in a way of their own.
    pub values: Vec<(String, String)>,
    /// The part of a string of the program that this is about. [`Diag::span`] points at what uses the string until the driver,
    /// which has the sources, finds the literal.
    pub inside: Option<Box<Inside>>,
}

/// What to do about a declaration that takes a checker more steps than it has.
pub const WHEN_IT_IS_TOO_MUCH: [&str; 2] = [
    "hint: put a large value that depends on no argument, such as the schema of a database, into a `fn` without parameters: it is computed once",
    "hint: write what is left as several declarations, a long function as shorter ones and a long query as two: each declaration has all the steps",
];

/// The bytes `from..to` of the string `text`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inside {
    pub text: Vec<u8>,
    pub from: usize,
    pub to: usize,
    /// The argument that has this text as its value, if there is one.
    pub argument: Option<Span>,
}

impl Diag {
    /// With `to` of each place; `None` when one has no other place.
    pub fn moved(mut self, to: impl Fn(Span) -> Option<Span>) -> Option<Diag> {
        self.span = to(self.span)?;
        if let Some(at) = self.inside.as_mut().and_then(|i| i.argument.as_mut()) {
            *at = to(*at)?;
        }
        Some(self)
    }

    pub fn new(code: &'static str, span: Span, message: impl Into<String>) -> Diag {
        Diag { code, message: message.into(), span, notes: Vec::new(), values: Vec::new(), inside: None }
    }

    pub fn note(mut self, note: impl Into<String>) -> Diag {
        self.notes.push(note.into());
        self
    }
}
