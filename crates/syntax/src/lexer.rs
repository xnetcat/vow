//! The lexer. See `docs/LANGUAGE.md` sections 2 and 9.1.

use crate::codes;
use vow_core::{Diag, Span};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    Ident(String),
    /// A decimal literal. `None` when it does not fit in `u64`; the parser reports it.
    Int(Option<u64>),
    /// A string literal with its escapes decoded.
    Str(Vec<u8>),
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

fn pos(i: usize) -> u32 {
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

/// Splits `src` into tokens. The result always ends with `Eof`. Lexing errors are pushed
/// to `diags` and leave a `Tok::Error` in the stream.
pub fn lex(file: u32, src: &str, diags: &mut Vec<Diag>) -> Vec<Token> {
    let bytes = src.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let start = i;
        let b = bytes[i];
        let tok = match b {
            b' ' | b'\t' | b'\n' | b'\r' => {
                i += 1;
                continue;
            }
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'A'..=b'Z' | b'a'..=b'z' | b'_' => {
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let text = &src[start..i];
                keyword(text).unwrap_or_else(|| Tok::Ident(text.to_string()))
            }
            b'"' => {
                let (tok, end) = string(file, src, start, diags);
                i = end;
                tok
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
                        value = value
                            .and_then(|v| v.checked_mul(10))
                            .and_then(|v| v.checked_add(u64::from(d - b'0')));
                    }
                    Tok::Int(value)
                }
            }
            _ => {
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
                        Tok::LBrace
                    }
                    b'}' => {
                        i += 1;
                        Tok::RBrace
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
                        let c = src
                            .get(i..)
                            .and_then(|s| s.chars().next())
                            .unwrap_or('\u{FFFD}');
                        i += c.len_utf8().max(1);
                        diags.push(Diag::new(
                            codes::UNEXPECTED_CHAR,
                            Span::new(file, pos(start), pos(i)),
                            format!("unexpected character: expected a token, found {c:?}"),
                        ));
                        Tok::Error
                    }
                }
            }
        };
        out.push(Token {
            tok,
            span: Span::new(file, pos(start), pos(i)),
        });
    }
    out.push(Token {
        tok: Tok::Eof,
        span: Span::new(file, pos(bytes.len()), pos(bytes.len())),
    });
    out
}

/// Lexes the string literal whose opening `"` is at `start`. Returns the token and the
/// position just after the literal: after its closing `"`, or at the line break or end of
/// file that cut it short. Every problem is reported; a literal with any problem becomes
/// `Tok::Error`.
fn string(file: u32, src: &str, start: usize, diags: &mut Vec<Diag>) -> (Tok, usize) {
    let bytes = src.as_bytes();
    let mut out = Vec::new();
    let mut ok = true;
    let mut i = start + 1;
    loop {
        let Some(&b) = bytes.get(i) else {
            diags.push(Diag::new(
                codes::UNTERMINATED_STRING,
                Span::new(file, pos(start), pos(i)),
                "unterminated string literal: expected a closing `\"`, found end of file",
            ));
            return (Tok::Error, i);
        };
        match b {
            b'"' => {
                i += 1;
                break;
            }
            b'\n' => {
                diags.push(Diag::new(
                    codes::NEWLINE_IN_STRING,
                    Span::new(file, pos(start), pos(i)),
                    "line break in string literal: expected a closing `\"` on the same line, \
                     found a line break (write `\\n` for a newline byte)",
                ));
                return (Tok::Error, i);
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
                    Some(b'"') => Some(b'"'),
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
                    Some(_) => {
                        // Step over one whole character so `i` stays on a boundary.
                        let c = src
                            .get(i + 1..)
                            .and_then(|s| s.chars().next())
                            .unwrap_or('?');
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
                                let s: Vec<char> = if c.is_control() {
                                    c.escape_default().collect()
                                } else {
                                    vec![c]
                                };
                                s
                            })
                            .collect();
                        diags.push(Diag::new(
                            codes::BAD_ESCAPE,
                            Span::new(file, pos(esc), pos(i)),
                            format!(
                                "invalid escape in string literal: expected one of `\\n`, `\\t`, \
                                 `\\r`, `\\0`, `\\\\`, `\\\"` or `\\x` and two hex digits, found `{text}`"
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
    (if ok { Tok::Str(out) } else { Tok::Error }, i)
}
