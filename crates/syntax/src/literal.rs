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

    /// The same in the literal that `name` stands for: in a `let name = ".."` that is in scope at `near`, if that is given, or else in a
    /// `const name: Str = ".."` or `fn name() -> Str { ".." }`.
    pub fn of_name(&self, name: &str, near: Option<Span>, text: &[u8], part: (usize, usize)) -> Named {
        let bound = near.and_then(|near| self.local(name, near)).or_else(|| {
            self.tokens.iter().enumerate().find_map(|(i, t)| match &t.tok {
                Tok::Fn => self.value(self.named(i + 1, name)?, &Tok::LBrace),
                Tok::Ident(word) if word == "const" => self.value(self.named(i + 1, name)?, &Tok::Assign),
                _ => None,
            })
        });
        let Some(value) = bound else { return Named::Nothing };
        value.filter(|t| is(t, text)).and_then(|t| self.part(t, part)).map_or(Named::Computed, Named::At)
    }

    /// The place behind `name`, if it stands at the token `at`.
    fn named(&self, at: usize, name: &str) -> Option<usize> {
        self.path(at).filter(|(n, _)| n == name).map(|(_, n)| at + n)
    }

    /// What `name`, which ends before the token `from`, is bound to: the token at which its value starts, the one after the first `opens`,
    /// or nothing when no value stands there.
    #[allow(clippy::option_option)]
    fn value(&self, from: usize, opens: &Tok) -> Option<Option<&Token>> {
        let at = self.tokens.get(from..)?.iter().take(LONGEST_TYPE).position(|t| t.tok == *opens);
        Some(at.and_then(|at| self.tokens.get(from + at + 1)))
    }

    /// What `name` is bound to by what is in scope at `near`: a `let` before it, a parameter, or a name in a pattern. It goes back from
    /// `near`, over the blocks that end before it, to the beginning of the declaration.
    #[allow(clippy::option_option)]
    fn local(&self, name: &str, near: Span) -> Option<Option<&Token>> {
        let before = self.tokens.iter().take_while(|t| t.span.end <= near.start).count();
        // How many blocks are open around `near`, and how many are closed between it and the token `i`.
        let mut around = self.tokens[..before].iter().fold(0_usize, |n, t| match t.tok {
            Tok::LBrace => n + 1,
            Tok::RBrace => n.saturating_sub(1),
            _ => n,
        });
        let mut closed = 0_usize;
        // Whether a statement ended since: a name is not in scope in the value that it gets.
        let mut ended = false;
        for i in (0..before).rev() {
            match &self.tokens[i].tok {
                Tok::RBrace | Tok::Semi if around == 0 => return None,
                Tok::RBrace => closed += 1,
                Tok::LBrace if closed > 0 => closed -= 1,
                Tok::LBrace => (around, ended) = (around.saturating_sub(1), false),
                _ if closed > 0 => {}
                Tok::Semi => ended = true,
                Tok::Let if ended => {
                    if let Some(from) = self.named(i + 1, name) {
                        return self.value(from, &Tok::Assign);
                    }
                }
                Tok::Ident(w) if w == name && self.binds(i) => return Some(None),
                _ => {}
            }
        }
        None
    }

    /// Whether the name at the token `at` is one that a parameter, a `for` or a pattern gives to a value, and that is not known here.
    fn binds(&self, at: usize) -> bool {
        let tok = |i: usize| self.tokens.get(i).map(|t| &t.tok);
        let before = at.checked_sub(1).and_then(tok);
        if matches!(before, Some(Tok::Dot)) || matches!(tok(at + 1), Some(Tok::Dot | Tok::LParen)) {
            return false;
        }
        // `q: Str`, but not the `let` of a statement that is not over: its name is not there yet.
        if matches!(tok(at + 1), Some(Tok::Colon)) {
            return !matches!(before, Some(Tok::Let));
        }
        if matches!(before, Some(Tok::Ident(w)) if w == "for") {
            return true;
        }
        // `q =>`, `some(q) =>` and `let p(q, _) = ..;`: up to the sign stand names and commas, and the last bracket closes those around `q`.
        let (mut deep, mut least, mut last) = (0, 0, false);
        for t in &self.tokens[at + 1..] {
            match t.tok {
                Tok::LParen => (deep, last) = (deep + 1, false),
                Tok::RParen => {
                    deep -= 1;
                    (least, last) = (least.min(deep), deep < least);
                }
                Tok::Ident(_) | Tok::Comma | Tok::Dot => last = false,
                Tok::FatArrow => return last || std::ptr::eq(t, &self.tokens[at + 1]),
                Tok::Assign => return last,
                _ => return false,
            }
        }
        false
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
        // At the end of a text there is nothing to point at but its quotes.
        let start = place(from).unwrap_or(literal.span.end as usize - 1);
        // Where the byte before ends: at the first place of the next one, as a line that is joined with it begins further on.
        let behind = |k: usize| places.iter().find(|(n, _)| *n == k).map(|(_, i)| *i).or_else(|| place(k));
        let end = if to > from { behind(to)? } else { start + 1 };
        Some(Span::new(self.file, pos(start), pos(end)))
    }
}

/// What a name stands for, to somebody who looks for a literal with a certain text.
pub enum Named {
    /// This part of the literal.
    At(Span),
    /// Something else, or a value that is no literal.
    Computed,
    /// The name is not declared here.
    Nothing,
}

/// How many tokens stand between a name and its value at most, those of the type.
const LONGEST_TYPE: usize = 16;

fn is(t: &Token, text: &[u8]) -> bool {
    matches!(&t.tok, Tok::Str(s) if s[..] == *text)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What stands at the place that `of_name` finds for the last `q` of `src`, `-` for a value that is not known, and nothing for a name
    /// that is not there.
    fn found(src: &str) -> String {
        let at = src.rfind("(q)").expect("a call") + 1;
        match Literals::new(0, src).of_name("q", Some(Span::new(0, pos(at), pos(at + 1))), b"abc", (0, 3)) {
            Named::At(s) => format!("{}:{}", s.start, &src[s.start as usize..s.end as usize]),
            Named::Computed => "-".into(),
            Named::Nothing => String::new(),
        }
    }

    #[test]
    fn a_name_is_looked_for_where_it_is_in_scope() {
        let there = "const q: Str = \"abc\";\n";
        let global = "16:abc";
        for (src, want) in [
            // In scope: the last one before, also around the block, and shadowed by one more.
            ("proc a() { let q = \"abc\"; f(q) }", "20:abc"),
            ("proc a() { let q: Str = \"abc\"; if b { f(q) } else { 0 } }", "25:abc"),
            ("proc a() { let q = \"abd\"; let q = \"abc\"; f(q) }", "35:abc"),
            ("proc a() { let q = \"abc\"; let r = f(1, q = q); g(q) }", "20:abc"),
            ("proc a() { let q = \"abc\"; match n { x => f(q), some(y) => f(q) } }", "20:abc"),
            // Not in scope: of another function, of a block that is over, and the one that gets the value.
            ("proc a() { let q = \"abc\"; f(q) }\nproc b() { f(q) }", ""),
            ("proc a() { let r = { let q = \"abc\"; q }; f(q) }", ""),
            ("proc a(q: Str) { 0 }\nproc b() { f(q) }", ""),
            ("proc a() { let q = \"abc\"; let q = f(q); }", "20:abc"),
            ("proc a() { let q = \"abc\"; let q = { let r = 1; f(q) }; }", "20:abc"),
            // In scope and not known.
            ("proc a() { let q = \"abc\"; let q = g(); f(q) }", "-"),
            ("proc a() { let q = \"abd\"; f(q) }", "-"),
            ("proc a(ref q: Str) { f(q) }", "-"),
            ("proc a() { let f = fn(q: Str) => f(q); 0 }", "-"),
            ("proc a() { let p(_, q) = r; f(q) }", "-"),
            ("proc a() { match r { some(p(q, _)) => f(q), none => 0 } }", "-"),
            ("proc a() { match r { q => f(q) } }", "-"),
            ("proc a() { for q in r { f(q) } }", "-"),
        ] {
            assert_eq!(found(src), want, "{src}");
            // A constant of this name is what remains, and only then.
            let shifted = match want.split_once(':') {
                Some((at, of)) => format!("{}:{of}", at.parse::<usize>().expect("a place") + there.len()),
                None if want.is_empty() => global.into(),
                None => want.into(),
            };
            assert_eq!(found(&format!("{there}{src}")), shifted, "{there}{src}");
        }
        assert_eq!(found("const q: Str = g();\nproc a() { f(q) }"), "-");
    }

    /// Each part of each literal is where its letters stand, with an escape or a line that goes on before, in and behind it.
    #[test]
    fn a_part_ends_where_its_last_letter_ends() {
        for (src, text, places) in [
            (r#""a\u{6d}""#, "am", &[(0, 1, "a"), (0, 2, "a\\u{6d}"), (1, 2, "\\u{6d}")][..]),
            (r#""\x61b\tc""#, "ab\tc", &[(0, 1, "\\x61"), (1, 2, "b"), (0, 3, "\\x61b\\t"), (3, 4, "c")]),
            ("\"\"\"\n  a\\u{6d}\n  \"\"\"", "am", &[(0, 2, "a\\u{6d}"), (1, 2, "\\u{6d}")]),
            ("\"\"\"\n  a\\u{6d}\n  b\\x6d\n  \"\"\"", "am\nbm", &[(0, 2, "a\\u{6d}"), (3, 5, "b\\x6d"), (3, 4, "b")]),
            ("\"\"\"\n  ab \\\n  cd\n  \"\"\"", "ab cd", &[(0, 3, "ab "), (3, 5, "cd"), (0, 2, "ab")]),
            ("r\"\"\"\n  a\\n\n  bc\n  \"\"\"", "a\\n\nbc", &[(0, 3, "a\\n"), (4, 6, "bc")]),
            ("r#\"ab\"c\"#", "ab\"c", &[(0, 4, "ab\"c"), (3, 4, "c")]),
        ] {
            let all = Literals::new(0, src);
            for (from, to, want) in places {
                let at = all.within(Span::new(0, 0, pos(src.len())), text.as_bytes(), (*from, *to)).unwrap_or_else(|| panic!("{src}"));
                assert_eq!(&src[at.start as usize..at.end as usize], *want, "{from}..{to} of {src}");
            }
        }
    }
}
