//! The lexer. See `docs/LANGUAGE.md` sections 2 and 3.

use crate::codes;
use crate::habits;
use crate::lines::{self, Lines};
use vow_core::lines::{end as line_end, ends, hides};
use vow_core::{Diag, Span};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    Ident(String),
    /// A decimal literal. `None` when it does not fit in `u64`; the parser reports it.
    Int(Option<u64>),
    /// A string literal with its escapes decoded.
    Str(Vec<u8>),
    /// A float literal without its sign: the bits of the nearest `f64`, never an infinity.
    Float(u64),
    // Keywords.
    Type,
    Fn,
    Proc,
    Axiom,
    Ghost,
    Let,
    Match,
    With,
    As,
    Returns,
    If,
    Else,
    True,
    False,
    /// The keyword `Type`.
    Universe,
    /// The keyword `Own`.
    Own,
    Ref,
    Loop,
    Continue,
    Break,
    Auto,
    Import,
    Extern,
    Export,
    Builtin,
    Decreases,
    // Punctuation.
    LParen,
    RParen,
    LBrace,
    RBrace,
    Comma,
    Semi,
    Colon,
    Dot,
    Arrow,
    FatArrow,
    Assign,
    EqEq,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Star,
    Question,
    // The operators on `f64`.
    PlusDot,
    /// `+%`, `-%` and `*%`, which wrap around.
    PlusWraps,
    MinusWraps,
    StarWraps,
    MinusDot,
    StarDot,
    SlashDot,
    EqEqDot,
    LtDot,
    LeDot,
    GtDot,
    GeDot,
    // The operators on `Bool`, and "not equal".
    AndAnd,
    OrOr,
    Bang,
    NotEq,
    NotEqDot,
    // `a[i]`.
    LBracket,
    RBracket,
    // The range after `in`.
    DotDot,
    DotDotEq,
    /// Before the name of an option of a `derive`: `@default(8080)`.
    At,
    /// The parts of a text with values, `$"a {x} b {y} c"`: up to its first `{`, from a `}` to
    /// the next `{` and from the last `}`, with the escapes decoded. The tokens of the values
    /// are between them. A text without values is a `Str`.
    TextOpen(Vec<u8>),
    TextNext(Vec<u8>),
    TextClose(Vec<u8>),
    /// A lexing error that has already been reported.
    Error,
    Eof,
}

impl Tok {
    /// How the token is named in "found ..." messages.
    pub fn describe(&self) -> String {
        let p = |s: &str| format!("`{s}`");
        match self {
            Tok::Ident(name) => format!("identifier `{name}`"),
            Tok::Int(_) => "an integer literal".to_string(),
            Tok::Str(_) => "a string literal".to_string(),
            Tok::Float(_) => "a float literal".to_string(),
            Tok::Type => "keyword `type`".to_string(),
            Tok::Fn => "keyword `fn`".to_string(),
            Tok::Proc => "keyword `proc`".to_string(),
            Tok::Axiom => "keyword `axiom`".to_string(),
            Tok::Ghost => "keyword `ghost`".to_string(),
            Tok::Let => "keyword `let`".to_string(),
            Tok::Match => "keyword `match`".to_string(),
            Tok::With => "keyword `with`".to_string(),
            Tok::As => "keyword `as`".to_string(),
            Tok::Returns => "keyword `returns`".to_string(),
            Tok::If => "keyword `if`".to_string(),
            Tok::Else => "keyword `else`".to_string(),
            Tok::True => "keyword `true`".to_string(),
            Tok::False => "keyword `false`".to_string(),
            Tok::Universe => "keyword `Type`".to_string(),
            Tok::Own => "keyword `Own`".to_string(),
            Tok::Ref => "keyword `ref`".to_string(),
            Tok::Loop => "keyword `loop`".to_string(),
            Tok::Continue => "keyword `continue`".to_string(),
            Tok::Break => "keyword `break`".to_string(),
            Tok::Auto => "keyword `auto`".to_string(),
            Tok::Import => "keyword `import`".to_string(),
            Tok::Extern => "keyword `extern`".to_string(),
            Tok::Export => "keyword `export`".to_string(),
            Tok::Builtin => "keyword `builtin`".to_string(),
            Tok::Decreases => "keyword `decreases`".to_string(),
            Tok::LParen => p("("),
            Tok::RParen => p(")"),
            Tok::LBrace => p("{"),
            Tok::RBrace => p("}"),
            Tok::Comma => p(","),
            Tok::Semi => p(";"),
            Tok::Colon => p(":"),
            Tok::Dot => p("."),
            Tok::Arrow => p("->"),
            Tok::FatArrow => p("=>"),
            Tok::Assign => p("="),
            Tok::EqEq => p("=="),
            Tok::Lt => p("<"),
            Tok::Le => p("<="),
            Tok::Gt => p(">"),
            Tok::Ge => p(">="),
            Tok::Plus => p("+"),
            Tok::Minus => p("-"),
            Tok::Star => p("*"),
            Tok::Question => p("?"),
            Tok::PlusWraps => p("+%"),
            Tok::MinusWraps => p("-%"),
            Tok::StarWraps => p("*%"),
            Tok::PlusDot => p("+."),
            Tok::MinusDot => p("-."),
            Tok::StarDot => p("*."),
            Tok::SlashDot => p("/."),
            Tok::EqEqDot => p("==."),
            Tok::LtDot => p("<."),
            Tok::LeDot => p("<=."),
            Tok::GtDot => p(">."),
            Tok::GeDot => p(">=."),
            Tok::AndAnd => p("&&"),
            Tok::OrOr => p("||"),
            Tok::Bang => p("!"),
            Tok::NotEq => p("!="),
            Tok::NotEqDot => p("!=."),
            Tok::LBracket => p("["),
            Tok::RBracket => p("]"),
            Tok::DotDot => p(".."),
            Tok::DotDotEq => p("..="),
            Tok::At => p("@"),
            Tok::TextOpen(_) => "a text with values `$\"..`".to_string(),
            Tok::TextNext(_) | Tok::TextClose(_) => "`}`, the end of the value".to_string(),
            Tok::Error => "an invalid token".to_string(),
            Tok::Eof => "end of file".to_string(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
}

pub(crate) fn pos(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}

fn keyword(s: &str) -> Option<Tok> {
    Some(match s {
        "type" => Tok::Type,
        "fn" => Tok::Fn,
        "proc" => Tok::Proc,
        "axiom" => Tok::Axiom,
        "ghost" => Tok::Ghost,
        "let" => Tok::Let,
        "match" => Tok::Match,
        "with" => Tok::With,
        "as" => Tok::As,
        "returns" => Tok::Returns,
        "if" => Tok::If,
        "else" => Tok::Else,
        "true" => Tok::True,
        "false" => Tok::False,
        "Type" => Tok::Universe,
        "Own" => Tok::Own,
        "ref" => Tok::Ref,
        "loop" => Tok::Loop,
        "continue" => Tok::Continue,
        "break" => Tok::Break,
        "auto" => Tok::Auto,
        "import" => Tok::Import,
        "extern" => Tok::Extern,
        "export" => Tok::Export,
        "builtin" => Tok::Builtin,
        "decreases" => Tok::Decreases,
        _ => return None,
    })
}

/// Whether the token at `i` is a `?` that passes a failure on: it stands directly behind a value. Any
/// other one is a hole. The parser tells them apart by the expression before it.
pub fn passes_on(toks: &[Token], i: usize) -> bool {
    use Tok::*;
    let (Some(t), Some(before)) = (toks.get(i), i.checked_sub(1).map(|i| &toks[i])) else { return false };
    let value = matches!(
        before.tok,
        Ident(_) | Int(_) | Float(_) | Str(_) | TextClose(_) | True | False | Auto | Question | Own | Universe | RParen | RBracket | RBrace
    );
    t.tok == Question && value && before.span.end == t.span.start
}

/// A value of a text around a place.
struct Value {
    /// Where the text starts.
    text: usize,
    /// How many `{` are open in the value.
    open: usize,
    /// The lines of the text when it has several.
    lines: Option<Lines>,
}

/// Splits `src` into tokens. The result always ends with `Eof`. Lexing errors are pushed
/// to `diags` and leave a `Tok::Error` in the stream.
pub fn lex(file: u32, src: &str, diags: &mut Vec<Diag>) -> Vec<Token> {
    let bytes = src.as_bytes();
    let mut out = Vec::new();
    unseen(file, src, diags);
    // A mark of the byte order was reported with the characters that nobody sees.
    let mut i = if src.starts_with(MARK) { MARK.len_utf8() } else { 0 };
    // The values of texts around the place, outermost first.
    let mut values: Vec<Value> = Vec::new();
    while i < bytes.len() {
        let start = i;
        let b = bytes[i];
        let tok = match b {
            _ if !values.is_empty() && ends(bytes, i) => {
                // Only once: without its end nothing after it means what it seems to.
                let text = values.first().map_or(start, |v| v.text);
                let end = values.first().and_then(|v| v.lines).map(|l| l.close);
                values.clear();
                if b == b'\n' {
                    diags.push(Diag::new(
                        codes::NEWLINE_IN_STRING,
                        Span::new(file, pos(text), pos(i)),
                        "line break in a value of a text: expected its `}` and the closing `\"` on the same line, found a line break",
                    ));
                }
                i = end.unwrap_or(i + 1);
                Tok::Error
            }
            b' ' | b'\t' | b'\n' | b'\r' => {
                i += 1;
                continue;
            }
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                i = line_end(bytes, i);
                continue;
            }
            b'r' if lines::hashes(bytes, i + 1).is_some() => {
                let (tok, end) = lines::raw(file, src, start, lines::hashes(bytes, i + 1).unwrap_or(0), None, diags);
                i = end;
                tok
            }
            b'A'..=b'Z' | b'a'..=b'z' | b'_' => {
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let text = &src[start..i];
                keyword(text).unwrap_or_else(|| Tok::Ident(text.to_string()))
            }
            quote @ (b'"' | b'\'' | b'$') if quote != b'$' || bytes.get(i + 1) == Some(&b'"') => {
                let what = match quote {
                    b'"' => Literal::Str,
                    b'$' => Literal::Text { first: true },
                    _ => Literal::Byte,
                };
                let quotes = if quote == b'$' { i + 1 } else { i };
                let several =
                    lines::starts(bytes, quotes).then(|| Lines::find(file, src, (start, quotes + 3), 0, (false, quote == b'$'), diags));
                let (tok, end, value) = match several {
                    Some(Err(end)) => (Tok::Error, end, false),
                    Some(Ok(l)) => quoted(file, src, start, what, Some(l), None, diags),
                    None => quoted(file, src, start, what, None, None, diags),
                };
                i = end;
                if value {
                    values.push(Value { text: start, open: 0, lines: several.and_then(Result::ok) });
                }
                tok
            }
            b'}' if values.last().is_some_and(|v| v.open == 0) => {
                let lines = values.last().and_then(|v| v.lines);
                let (tok, end, value) = quoted(file, src, start, Literal::Text { first: false }, lines, None, diags);
                i = end;
                if !value {
                    values.pop();
                }
                tok
            }
            b'0' if bytes.get(i + 1) == Some(&b'x') => {
                while bytes.get(i).is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_') {
                    i += 1;
                }
                hexadecimal(file, src, start, i, diags)
            }
            b'0'..=b'9' if float_end(bytes, start) > start => {
                i = float_end(bytes, start);
                float(file, src, start, i, diags)
            }
            b'.' if bytes.get(i + 1) == Some(&b'.') => {
                while bytes.get(i) == Some(&b'.') {
                    i += 1;
                }
                if i > start + 2 {
                    diags.push(Diag::new(
                        codes::UNEXPECTED_CHAR,
                        Span::new(file, pos(start), pos(i)),
                        format!("expected `..`, or `..=` for a range with its last number, found `{}`", &src[start..i]),
                    ));
                    Tok::Error
                } else if bytes.get(i) == Some(&b'=') && bytes.get(i + 1) != Some(&b'=') {
                    i += 1;
                    Tok::DotDotEq
                } else {
                    Tok::DotDot
                }
            }
            // `.5`: a digit never follows a `.` elsewhere.
            b'.' if bytes.get(i + 1).is_some_and(u8::is_ascii_digit) => {
                i = float_end(bytes, start);
                float(file, src, start, i, diags)
            }
            b'0'..=b'9' => {
                while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
                let text = &src[start..i];
                if text.ends_with('_') || text.contains("__") {
                    diags.push(Diag::new(
                        codes::MALFORMED_INT,
                        Span::new(file, pos(start), pos(i)),
                        format!("malformed integer literal: expected `_` only between two digits, found `{text}`"),
                    ));
                    Tok::Error
                } else {
                    let mut value: Option<u64> = Some(0);
                    for d in text.bytes().filter(|d| d.is_ascii_digit()) {
                        value = value.and_then(|v| v.checked_mul(10)).and_then(|v| v.checked_add(u64::from(d - b'0')));
                    }
                    Tok::Int(value)
                }
            }
            _ => {
                if let Some((tok, len)) = long_operator(&bytes[i..]) {
                    out.push(Token { tok, span: Span::new(file, pos(i), pos(i + len)) });
                    i += len;
                    continue;
                }
                let two = |second: u8, yes: Tok, no: Tok, i: &mut usize| {
                    if bytes.get(*i + 1) == Some(&second) {
                        *i += 2;
                        yes
                    } else {
                        *i += 1;
                        no
                    }
                };
                match b {
                    b'(' => {
                        i += 1;
                        Tok::LParen
                    }
                    b')' => {
                        i += 1;
                        Tok::RParen
                    }
                    b'{' => {
                        i += 1;
                        if let Some(v) = values.last_mut() {
                            v.open += 1;
                        }
                        Tok::LBrace
                    }
                    b'}' => {
                        i += 1;
                        if let Some(v) = values.last_mut() {
                            v.open -= 1;
                        }
                        Tok::RBrace
                    }
                    b'[' => {
                        i += 1;
                        Tok::LBracket
                    }
                    b']' => {
                        i += 1;
                        Tok::RBracket
                    }
                    b',' => {
                        i += 1;
                        Tok::Comma
                    }
                    b';' => {
                        i += 1;
                        Tok::Semi
                    }
                    b':' => {
                        i += 1;
                        Tok::Colon
                    }
                    b'.' => {
                        i += 1;
                        Tok::Dot
                    }
                    b'+' => {
                        i += 1;
                        Tok::Plus
                    }
                    b'*' => {
                        i += 1;
                        Tok::Star
                    }
                    b'?' => {
                        i += 1;
                        Tok::Question
                    }
                    b'@' => {
                        i += 1;
                        Tok::At
                    }
                    b'!' => two(b'=', Tok::NotEq, Tok::Bang, &mut i),
                    b'&' if bytes.get(i + 1) == Some(&b'&') => {
                        i += 2;
                        Tok::AndAnd
                    }
                    b'|' if bytes.get(i + 1) == Some(&b'|') => {
                        i += 2;
                        Tok::OrOr
                    }
                    b'-' => two(b'>', Tok::Arrow, Tok::Minus, &mut i),
                    b'<' => two(b'=', Tok::Le, Tok::Lt, &mut i),
                    b'>' => two(b'=', Tok::Ge, Tok::Gt, &mut i),
                    b'=' => {
                        if bytes.get(i + 1) == Some(&b'=') {
                            i += 2;
                            Tok::EqEq
                        } else {
                            two(b'>', Tok::FatArrow, Tok::Assign, &mut i)
                        }
                    }
                    _ => {
                        // `i` is always on a character boundary here: every other branch
                        // advances over ASCII bytes or to a newline.
                        let c = src.get(i..).and_then(|s| s.chars().next()).unwrap_or('\u{FFFD}');
                        i += c.len_utf8().max(1);
                        // `unseen` has told of these.
                        if hides(c) {
                            continue;
                        }
                        let instead = habits::instead_of_char(c);
                        diags.push(Diag::new(
                            codes::UNEXPECTED_CHAR,
                            Span::new(file, pos(start), pos(i)),
                            format!("unexpected character: expected a token, found {c:?}{instead}"),
                        ));
                        Tok::Error
                    }
                }
            }
        };
        out.push(Token { tok, span: Span::new(file, pos(start), pos(i)) });
    }
    out.push(Token { tok: Tok::Eof, span: Span::new(file, pos(bytes.len()), pos(bytes.len())) });
    out
}

/// The mark of the byte order, which some editors write at the start of a file.
const MARK: char = '\u{feff}';

/// Reports the characters of `src`, in comments and texts too, with which an editor shows something else than what is read:
/// a carriage return that ends a line without a line feed, those of [`hides`], and a mark of the byte order at the start.
fn unseen(file: u32, src: &str, diags: &mut Vec<Diag>) {
    /// More are most likely the same mistake.
    const MOST: usize = 20;
    let bytes = src.as_bytes();
    let mut bad = |i: usize, c: char, what: String| {
        diags.push(Diag::new(codes::UNEXPECTED_CHAR, Span::new(file, pos(i), pos(i + c.len_utf8())), what));
    };
    if src.starts_with(MARK) {
        bad(0, MARK, "a byte order mark (U+FEFF) at the start of the text: expected UTF-8 without one, found the bytes `ef bb bf`; save the file as \"UTF-8\", not as \"UTF-8 with BOM\"".into());
    }
    // Most blocks have none of these bytes, and this looks at a block at once.
    let odd = |b: u8| (b < b' ') & (b != b'\n') & (b != b'\t') | (b == 0x7f) | (b == 0xc2) | (b == 0xe2);
    let blocks = bytes.chunks(64).enumerate().filter(|(_, b)| b.iter().fold(false, |any, b| any | odd(*b)));
    let places = blocks.flat_map(|(n, b)| (64 * n..).take(b.len())).filter_map(|i| match bytes[i] {
        b'\r' => ends(bytes, i).then_some((i, '\r')),
        b if odd(b) => src.get(i..)?.chars().next().filter(|c| hides(*c)).map(|c| (i, c)),
        _ => None,
    });
    let mut returns = false;
    for (i, c) in places.take(MOST) {
        if c != '\r' {
            let does = match c {
                '\u{b}' | '\u{c}' | '\u{85}' | '\u{2028}' | '\u{2029}' => "some editors show as the end of a line",
                c if c.is_control() => "a terminal may take for an order",
                _ => "changes the direction of the text after it on the screen",
            };
            let number = u32::from(c);
            bad(i, c, format!("a character that nobody sees and that {does}: expected none in a program, found U+{number:04X}; in a text write `\\u{{{number:x}}}`"));
        } else if !std::mem::replace(&mut returns, true) {
            // Once: a file has it at the end of each line or of none.
            bad(
                i,
                c,
                "a carriage return without a line feed: expected LF or CR LF at the end of a line, found CR; in a text write `\\r`".into(),
            );
        }
    }
}

/// The number `src[start..end]`, which starts with `0x`.
fn hexadecimal(file: u32, src: &str, start: usize, end: usize, diags: &mut Vec<Diag>) -> Tok {
    let text = &src[start..end];
    let digits = text.get(2..).unwrap_or("");
    let hex = |c: char| c.is_ascii_hexdigit();
    if !digits.starts_with(hex) || !digits.ends_with(hex) || digits.contains("__") || !digits.chars().all(|c| hex(c) || c == '_') {
        diags.push(Diag::new(
            codes::MALFORMED_INT,
            Span::new(file, pos(start), pos(end)),
            format!("malformed integer literal: expected hexadecimal digits after `0x`, and `_` only between two digits, found `{text}`"),
        ));
        return Tok::Error;
    }
    let digits: String = digits.chars().filter(|c| *c != '_').collect();
    Tok::Int(u64::from_str_radix(&digits, 16).ok())
}

/// The operator on `f64`, or the one on `i64` that wraps, that `rest` starts with, and its length. No valid program has a
/// `.` or a `%` right after an integer operator, so none changes its meaning.
fn long_operator(rest: &[u8]) -> Option<(Tok, usize)> {
    const OPERATORS: [(&[u8], Tok); 13] = [
        (b"+%", Tok::PlusWraps),
        (b"-%", Tok::MinusWraps),
        (b"*%", Tok::StarWraps),
        (b"==.", Tok::EqEqDot),
        (b"!=.", Tok::NotEqDot),
        (b"<=.", Tok::LeDot),
        (b">=.", Tok::GeDot),
        (b"+.", Tok::PlusDot),
        (b"-.", Tok::MinusDot),
        (b"*.", Tok::StarDot),
        (b"/.", Tok::SlashDot),
        (b"<.", Tok::LtDot),
        (b">.", Tok::GtDot),
    ];
    OPERATORS.into_iter().find(|(text, _)| rest.starts_with(text)).map(|(text, tok)| (tok, text.len()))
}

/// The end of the float literal, or of what was meant as one, that starts at `start`: a
/// run of digits and `_`, then a `.` and another run, then an exponent. `start` itself
/// when there is only a run of digits: an integer literal.
fn float_end(bytes: &[u8], start: usize) -> usize {
    let run = |mut i: usize| {
        while bytes.get(i).is_some_and(|b| b.is_ascii_digit() || *b == b'_') {
            i += 1;
        }
        i
    };
    let whole = run(start);
    let mut end = whole;
    if bytes.get(end) == Some(&b'.') && bytes.get(end + 1) != Some(&b'.') {
        end = run(end + 1);
    }
    if matches!(bytes.get(end), Some(b'e' | b'E')) {
        let sign = usize::from(matches!(bytes.get(end + 1), Some(b'+' | b'-')));
        let digits = end + 1 + sign;
        // `1.0e` is a float without its exponent's digits; `1e` is not a float at all.
        if bytes.get(digits).is_some_and(u8::is_ascii_digit) || end > whole {
            end = run(digits);
        }
    }
    if end == whole {
        start
    } else {
        end
    }
}

/// The float literal `src[start..end]`: the `f64` nearest to the decimal number written,
/// ties to even, whatever its length.
fn float(file: u32, src: &str, start: usize, end: usize, diags: &mut Vec<Diag>) -> Tok {
    let text = &src[start..end];
    let span = Span::new(file, pos(start), pos(end));
    let (mantissa, exponent) = match text.split_once(['e', 'E']) {
        Some((m, e)) => (m, Some(e.strip_prefix(['+', '-']).unwrap_or(e))),
        None => (text, None),
    };
    let digits = |run: &str| run.starts_with(|c: char| c.is_ascii_digit()) && !run.ends_with('_') && !run.contains("__");
    let ok = mantissa.split_once('.').is_some_and(|(a, b)| digits(a) && digits(b)) && exponent.is_none_or(digits);
    if !ok {
        diags.push(Diag::new(
            codes::MALFORMED_FLOAT,
            span,
            format!(
                "malformed float literal: expected digits on both sides of a decimal point and in the exponent, \
                 as in `1.0` or `2.5e-3`, found `{text}`"
            ),
        ));
        return Tok::Error;
    }
    let plain: String = text.chars().filter(|c| *c != '_').collect();
    // The standard library's conversion is correctly rounded for every input.
    match plain.parse::<f64>() {
        Ok(x) if x.is_finite() => Tok::Float(x.to_bits()),
        _ => {
            diags.push(Diag::new(
                codes::FLOAT_OUT_OF_RANGE,
                span,
                "float literal out of range: expected a number that rounds to at most \
                 1.7976931348623157e308, found a larger literal",
            ));
            Tok::Error
        }
    }
}

/// Reads the `{HEX}` at `at` of the escape `\u{HEX}`: one to six hex digits in braces. Returns
/// the number, `None` when it is not of this form, and the position after what was read.
fn character(bytes: &[u8], at: usize) -> (Option<u32>, usize) {
    if bytes.get(at) != Some(&b'{') {
        return (None, at);
    }
    let digits = bytes.get(at + 1..).unwrap_or(&[]).iter().take_while(|c| c.is_ascii_hexdigit()).count();
    let end = at + 1 + digits;
    if bytes.get(end) != Some(&b'}') {
        return (None, end);
    }
    let text = bytes.get(at + 1..end).and_then(|d| std::str::from_utf8(d).ok()).filter(|d| (1..=6).contains(&d.len()));
    (text.and_then(|d| u32::from_str_radix(d, 16).ok()), end + 1)
}

/// Where the bytes of the string literal at `at` in `src` come from: for some of them, in order, how many bytes stand before it in the
/// value, and where in `src` it goes on. `None` for a literal that is wrong, or is no string.
pub(crate) fn places(file: u32, src: &str, at: usize) -> Option<Vec<(usize, usize)>> {
    let (bytes, mut places, mut diags) = (src.as_bytes(), Vec::new(), Vec::new());
    let end = match *bytes.get(at)? {
        b'r' => lines::raw(file, src, at, lines::hashes(bytes, at + 1)?, Some(&mut places), &mut diags).1,
        b'"' => {
            let lines = lines::starts(bytes, at).then(|| Lines::find(file, src, (at, at + 3), 0, (false, false), &mut diags));
            quoted(file, src, at, Literal::Str, lines.transpose().ok()?, Some(&mut places), &mut diags).1
        }
        _ => return None,
    };
    (diags.is_empty() && end > at).then_some(places)
}

/// What stands in quotes: a string in `"`, in `'` one byte, which is a number, or a part of a
/// text with values: the first one starts with `$"` and each other one with the `}` before it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Literal {
    Str,
    Byte,
    Text { first: bool },
}

/// Lexes the literal at `start`. Returns the token, the position just after it and whether a
/// value of a text follows: it ends after its closing quote, after the `{` of the value, or at
/// the line break or end of file that cut it short. Every problem is reported; a literal with
/// any problem becomes `Tok::Error`. With `lines` it is one over several lines, or a part of it.
/// `places` gets for each step how long the value is and where the literal goes on.
fn quoted(
    file: u32,
    src: &str,
    start: usize,
    literal: Literal,
    lines: Option<Lines>,
    mut places: Option<&mut Vec<(usize, usize)>>,
    diags: &mut Vec<Diag>,
) -> (Tok, usize, bool) {
    let (what, q) = if literal == Literal::Byte { ("byte", '\'') } else { ("string", '"') };
    let quote = q as u8;
    let bytes = src.as_bytes();
    let mut out = Vec::new();
    let mut ok = true;
    let mut value = false;
    let mut i = start + if literal == (Literal::Text { first: true }) { 2 } else { 1 };
    if let (Some(l), true) = (&lines, literal != Literal::Text { first: false }) {
        (i, ok) = l.first(file, src, diags);
    }
    loop {
        if let Some(places) = &mut places {
            places.push((out.len(), i));
        }
        if let Some(l) = &lines {
            if i >= l.end {
                i = l.close;
                break;
            }
            // `\` at the end of a line joins it with the next one.
            let joined = bytes.get(i) == Some(&b'\\');
            if let Some(at) = l.line_feed(bytes, i + usize::from(joined)) {
                if at < l.end && !joined {
                    out.push(b'\n');
                }
                let (next, good) = l.after(file, src, at, diags);
                (i, ok) = (next, ok && good);
                continue;
            }
        }
        let Some(&b) = bytes.get(i) else {
            diags.push(Diag::new(
                codes::UNTERMINATED_STRING,
                Span::new(file, pos(start), pos(i)),
                format!("unterminated {what} literal: expected a closing `{q}`, found end of file"),
            ));
            return (Tok::Error, i, false);
        };
        match b {
            b if b == quote && lines.is_none() => {
                i += 1;
                break;
            }
            // The carriage return was reported.
            b'\r' if ends(bytes, i) => return (Tok::Error, i, false),
            b'\n' => {
                diags.push(Diag::new(
                    codes::NEWLINE_IN_STRING,
                    Span::new(file, pos(start), pos(i)),
                    format!(
                        "line break in {what} literal: expected a closing `{q}` on the same line, \
                         found a line break (write `\\n` for a newline byte{})",
                        if q == '"' { ", or a string over several lines between two `\"\"\"`" } else { "" }
                    ),
                ));
                return (Tok::Error, i, false);
            }
            b'{' | b'}' if matches!(literal, Literal::Text { .. }) => {
                if bytes.get(i + 1) == Some(&b) {
                    out.push(b);
                    i += 2;
                    continue;
                }
                i += 1;
                if b == b'{' {
                    value = true;
                    break;
                }
                ok = false;
                diags.push(
                    Diag::new(
                        codes::TEXT_BRACE,
                        Span::new(file, pos(i - 1), pos(i)),
                        "a `}` in a text with values that ends no value: expected `}}`, found `}`",
                    )
                    .note("hint: in `$\"..\"` the value of `x` is `{x}`, and `{{` and `}}` are a brace"),
                );
            }
            b'\\' => {
                let esc = i;
                let decoded = match bytes.get(i + 1) {
                    // Reported as an unterminated literal or a line break on the next turn.
                    None | Some(b'\n') => {
                        i += 1;
                        continue;
                    }
                    Some(b'n') => Some(b'\n'),
                    Some(b't') => Some(b'\t'),
                    Some(b'r') => Some(b'\r'),
                    Some(b'0') => Some(0),
                    Some(b'\\') => Some(b'\\'),
                    Some(&c) if c == quote => Some(c),
                    Some(b'x') => {
                        let hex = |k: usize| bytes.get(k).and_then(|c| (*c as char).to_digit(16));
                        match (hex(i + 2), hex(i + 3)) {
                            (Some(h), Some(l)) => {
                                i += 4;
                                out.push((h * 16 + l) as u8);
                                continue;
                            }
                            (Some(_), None) => {
                                i += 3;
                                None
                            }
                            _ => {
                                i += 2;
                                None
                            }
                        }
                    }
                    Some(b'u') => {
                        let (number, end) = character(bytes, i + 2);
                        i = end;
                        match number.map(char::from_u32) {
                            Some(Some(c)) => {
                                out.extend(c.encode_utf8(&mut [0; 4]).as_bytes());
                                continue;
                            }
                            Some(None) => {
                                ok = false;
                                diags.push(Diag::new(
                                    codes::BAD_ESCAPE,
                                    Span::new(file, pos(esc), pos(i)),
                                    format!(
                                        "no character has this number: expected at most `10ffff` and not `d800` to `dfff`, \
                                         which are halves of UTF-16 pairs, found `{}`",
                                        src.get(esc..i).unwrap_or("\\u")
                                    ),
                                ));
                                continue;
                            }
                            None => None,
                        }
                    }
                    Some(_) => {
                        // Step over one whole character so `i` stays on a boundary.
                        let c = src.get(i + 1..).and_then(|s| s.chars().next()).unwrap_or('?');
                        i += 1 + c.len_utf8();
                        None
                    }
                };
                match decoded {
                    Some(d) => {
                        out.push(d);
                        i += 2;
                    }
                    None => {
                        ok = false;
                        // Control characters are shown escaped so the message stays one line.
                        let text: String = src
                            .get(esc..i)
                            .unwrap_or("\\")
                            .chars()
                            .flat_map(|c| {
                                let s: Vec<char> = if c.is_control() { c.escape_default().collect() } else { vec![c] };
                                s
                            })
                            .collect();
                        diags.push(Diag::new(
                            codes::BAD_ESCAPE,
                            Span::new(file, pos(esc), pos(i)),
                            format!(
                                "invalid escape in {what} literal: expected one of `\\n`, `\\t`, \
                                 `\\r`, `\\0`, `\\\\`, `\\{q}`, `\\x` and two hex digits, or `\\u{{` and up to six \
                                 hex digits and `}}`, found `{text}`"
                            ),
                        ));
                    }
                }
            }
            _ => {
                out.push(b);
                i += 1;
            }
        }
    }
    if ok && quote == b'\'' {
        if let [b] = out.as_slice() {
            return (Tok::Int(Some(u64::from(*b))), i, false);
        }
        ok = false;
        diags.push(Diag::new(
            codes::NOT_ONE_BYTE,
            Span::new(file, pos(start), pos(i)),
            format!(
                "a literal in single quotes is the number of one byte: expected one byte, found {}; a string stands in double quotes",
                out.len()
            ),
        ));
    }
    let tok = match (literal, value) {
        _ if !ok => Tok::Error,
        (Literal::Text { first: true }, true) => Tok::TextOpen(out),
        (Literal::Text { .. }, true) => Tok::TextNext(out),
        (Literal::Text { first: false }, false) => Tok::TextClose(out),
        _ => Tok::Str(out),
    };
    (tok, i, value)
}
