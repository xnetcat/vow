//! Where a part of a string stands in the program, for a message about it.

use vow_core::Span;

use crate::lexer::{lex, places, pos, Tok, Token};

/// The tokens of a file, to look for the literal that an argument of a call has as its value.
pub struct Literals<'a> {
    file: u32,
    src: &'a str,
    tokens: Vec<Token>,
}

impl<'a> Literals<'a> {
    pub fn new(file: u32, src: &'a str) -> Literals<'a> {
        Literals { file, src, tokens: lex(file, src, &mut Vec::new()) }
    }

    /// Where the bytes `part` of `text` stand in a literal of the argument at `argument`, which has the value `text`.
    pub fn within(&self, argument: Span, text: &[u8], part: (usize, usize)) -> Option<Span> {
        let own = |t: &&Token| argument.start <= t.span.start && t.span.end <= argument.end;
        self.part(self.tokens.iter().filter(own).find(|t| is(t, text))?, part)
    }

    /// The name that stands at `argument` alone, such as `q`, `shop.QUERY` or `shop.query()`.
    pub fn name(&self, argument: Span) -> Option<String> {
        let at = self.tokens.iter().position(|t| t.span.start == argument.start)?;
        let (name, mut n) = self.path(at)?;
        let called = self.tokens.get(at + n..at + n + 2).is_some_and(|t| t[0].tok == Tok::LParen && t[1].tok == Tok::RParen);
        n += if called { 2 } else { 0 };
        (self.tokens[at + n - 1].span.end >= argument.end).then_some(name)
    }

    /// The same in the literal that `name` stands for: in the last `let name = ".."` before `near`, if that is given, or else in a
    /// `const name: Str = ".."` or `fn name() -> Str { ".." }`.
    pub fn of_name(&self, name: &str, near: Option<Span>, text: &[u8], part: (usize, usize)) -> Option<Span> {
        let named = |at: usize| self.path(at).filter(|(n, _)| n == name).map(|(_, n)| at + n);
        // The token at which the value starts: the one after the first `opens`.
        let value = |from: usize, opens: &Tok| {
            let at = from + self.tokens.get(from..)?.iter().take(LONGEST_TYPE).position(|t| t.tok == *opens)?;
            self.tokens.get(at + 1).filter(|t| is(t, text))
        };
        let local = near.and_then(|near| {
            let before = self.tokens.iter().take_while(|t| t.span.end <= near.start).count();
            let lets = (0..before).rev().filter(|i| self.tokens[*i].tok == Tok::Let);
            lets.filter_map(|i| named(i + 1)).next().map(|from| value(from, &Tok::Assign))
        });
        if let Some(local) = local {
            return self.part(local?, part);
        }
        let global = self.tokens.iter().enumerate().find_map(|(i, t)| match &t.tok {
            Tok::Fn => value(named(i + 1)?, &Tok::LBrace),
            Tok::Ident(word) if word == "const" => value(named(i + 1)?, &Tok::Assign),
            _ => None,
        });
        self.part(global?, part)
    }

    /// The name that starts at the token `at`, and how many tokens it has.
    fn path(&self, at: usize) -> Option<(String, usize)> {
        let word = |i: usize| match &self.tokens.get(i)?.tok {
            Tok::Ident(w) => Some(w.as_str()),
            _ => None,
        };
        let (mut name, mut n) = (word(at)?.to_string(), 1);
        while let (Some(Tok::Dot), Some(w)) = (self.tokens.get(at + n).map(|t| &t.tok), word(at + n + 1)) {
            name = format!("{name}.{w}");
            n += 2;
        }
        Some((name, n))
    }

    fn part(&self, literal: &Token, (from, to): (usize, usize)) -> Option<Span> {
        let places = places(self.file, self.src, literal.span.start as usize)?;
        let place = |k: usize| places.iter().rev().find(|(n, _)| *n <= k).map(|(n, i)| i + (k - n));
        // An empty text has no byte; then it is the closing quote.
        let start = place(from).unwrap_or(literal.span.end as usize - 1);
        // A fault may span lines, and at the end of a text there is nothing to point at but its quotes.
        let end = if to > from { place(to - 1)? + 1 } else { start + 1 };
        Some(Span::new(self.file, pos(start), pos(end)))
    }
}

/// How many tokens stand between a name and its value at most, those of the type.
const LONGEST_TYPE: usize = 16;

fn is(t: &Token, text: &[u8]) -> bool {
    matches!(&t.tok, Tok::Str(s) if s[..] == *text)
}
