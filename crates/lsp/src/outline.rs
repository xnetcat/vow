//! The declarations of a text, found by their first tokens alone, so that a broken one does not
//! hide the others. The parser finds the start of the next declaration after an error in the
//! same way. Tokens that belong to no form known here stay with the declaration before them.

use std::ops::Range;

use vow_syntax::{Tok, Token};

/// What a declaration declares.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Type,
    Fn,
    Proc,
    Axiom,
}

impl Kind {
    pub fn keyword(self) -> &'static str {
        match self {
            Kind::Type => "type",
            Kind::Fn => "fn",
            Kind::Proc => "proc",
            Kind::Axiom => "axiom",
        }
    }
}

/// A declaration, whole or not.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub kind: Kind,
    /// Its name and where that is, when it has one.
    pub name: Option<(String, Range<usize>)>,
    /// Its tokens, by index, and the first of them after the name.
    pub tokens: Range<usize>,
    pub rest: usize,
    /// Its bytes.
    pub span: Range<usize>,
}

/// The bytes of a token.
pub fn range(t: &Token) -> Range<usize> {
    t.span.start as usize..t.span.end as usize
}

/// A dotted name at token `i`: the name, its bytes, and the token after it. A final dot does not
/// belong to it.
pub fn path(tokens: &[Token], mut i: usize) -> Option<(String, Range<usize>, usize)> {
    let Some(Token { tok: Tok::Ident(first), span }) = tokens.get(i) else { return None };
    let (mut name, mut end) = (first.clone(), span.end as usize);
    i += 1;
    while let (Some(Tok::Dot), Some(Token { tok: Tok::Ident(n), span })) = (tokens.get(i).map(|t| &t.tok), tokens.get(i + 1)) {
        name.push('.');
        name.push_str(n);
        end = span.end as usize;
        i += 2;
    }
    Some((name, span.start as usize..end, i))
}

/// The kind of the declaration that starts at token `i`, and the token of its keyword.
fn start(tokens: &[Token], i: usize) -> Option<(Kind, usize)> {
    let kind = |i: usize| match tokens.get(i).map(|t| &t.tok) {
        Some(Tok::Type) => Some(Kind::Type),
        Some(Tok::Axiom) => Some(Kind::Axiom),
        Some(Tok::Fn) => Some(Kind::Fn),
        Some(Tok::Proc) => Some(Kind::Proc),
        _ => None,
    };
    match tokens[i].tok {
        // A keyword without the rest is a declaration that is being written.
        Tok::Export | Tok::Extern | Tok::Builtin => Some(kind(i + 1).map_or((Kind::Fn, i), |k| (k, i + 1))),
        Tok::Type | Tok::Axiom => kind(i).map(|k| (k, i)),
        Tok::Fn | Tok::Proc if matches!(tokens.get(i + 1).map(|t| &t.tok), Some(Tok::Ident(_))) => kind(i).map(|k| (k, i)),
        _ => None,
    }
}

/// The declarations among `tokens`, in order.
pub fn items(tokens: &[Token]) -> Vec<Item> {
    let mut out: Vec<Item> = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let Some((kind, keyword)) = start(tokens, i) else {
            // An import ends a declaration, wherever it is.
            let import = tokens[i].tok == Tok::Import && matches!(tokens.get(i + 1).map(|t| &t.tok), Some(Tok::Str(_)));
            if let (false, Some(last)) = (import || tokens[i].tok == Tok::Eof, out.last_mut()) {
                if last.tokens.end == i {
                    last.tokens.end = i + 1;
                    last.span.end = range(&tokens[i]).end;
                }
            }
            i += 1;
            continue;
        };
        let name = path(tokens, keyword + 1);
        let rest = name.as_ref().map_or(keyword + 1, |n| n.2);
        let from = range(&tokens[i]).start;
        let to = range(&tokens[rest - 1]).end;
        out.push(Item { kind, name: name.map(|(n, at, _)| (n, at)), tokens: i..rest, rest, span: from..to });
        i = rest;
    }
    out
}

/// The names of the declarations of `text`.
pub fn names(text: &str) -> Vec<String> {
    items(&vow_syntax::tokens(text)).into_iter().filter_map(|i| i.name.map(|n| n.0)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_broken_declaration_does_not_hide_the_next() {
        let text = "import \"a.vow\";\nfn a.b(x: i64) -> { fn(y: i64) => y\nexport fn c() -> i64 { 1 } derive x;\ntype\nbuiltin type D: Own;\nextern proc e. f\nproc";
        let found: Vec<_> = items(&vow_syntax::tokens(text))
            .into_iter()
            .map(|i| (i.kind, i.name.map(|n| n.0).unwrap_or_default(), text[i.span].to_string()))
            .collect();
        let want = [
            (Kind::Fn, "a.b", "fn a.b(x: i64) -> { fn(y: i64) => y"),
            (Kind::Fn, "c", "export fn c() -> i64 { 1 } derive x;"),
            (Kind::Type, "", "type"),
            (Kind::Type, "D", "builtin type D: Own;"),
            (Kind::Proc, "e.f", "extern proc e. f\nproc"),
        ];
        assert_eq!(found, want.map(|(k, n, t)| (k, n.to_string(), t.to_string())));
    }
}
