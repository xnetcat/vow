//! What each word of a text is, for editors that show it in colours.

use std::ops::Range;

use vow_syntax::Tok;

use crate::names::{Role, SiteKind, UseKind};
use crate::outline::range;
use crate::program::View;

/// What a word can be, with the protocol's name for it. The number of a kind is its place here.
pub const KINDS: [(Kind, &str); 13] = [
    (Kind::Module, "namespace"),
    (Kind::Type, "type"),
    (Kind::Constructor, "enumMember"),
    (Kind::Function, "function"),
    (Kind::Parameter, "parameter"),
    (Kind::Variable, "variable"),
    (Kind::Field, "property"),
    (Kind::Keyword, "keyword"),
    (Kind::Comment, "comment"),
    (Kind::Str, "string"),
    (Kind::Number, "number"),
    (Kind::Operator, "operator"),
    (Kind::Hole, "macro"),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Module,
    Type,
    Constructor,
    Function,
    Parameter,
    Variable,
    Field,
    Keyword,
    Comment,
    Str,
    Number,
    Operator,
    /// `?`, a hole.
    Hole,
}

/// A word: its bytes, what it is, and whether it is declared here.
pub type Word = (Range<usize>, Kind, bool);

fn of_site(kind: SiteKind) -> Kind {
    match kind {
        SiteKind::Type => Kind::Type,
        SiteKind::Fn | SiteKind::Proc | SiteKind::Axiom | SiteKind::Derived { .. } | SiteKind::Operation => Kind::Function,
        SiteKind::Const => Kind::Variable,
        // What it is to its operations.
        SiteKind::Service | SiteKind::Interface => Kind::Module,
        SiteKind::Constructor => Kind::Constructor,
    }
}

/// The words of the root of `view` in the order of the text.
pub fn words(view: &View) -> Vec<Word> {
    let names = &view.root().names;
    let mut out: Vec<Word> = Vec::with_capacity(names.tokens.len());
    let mut end = 0;
    for (i, t) in names.tokens.iter().enumerate() {
        let at = range(t);
        // Comments are between the tokens.
        let mut from = end;
        while let Some(start) = names.text.get(from..at.start).and_then(|gap| gap.find("//")).map(|s| from + s) {
            from = names.text[start..at.start].find('\n').map_or(at.start, |n| start + n);
            out.push((start..start + names.text[start..from].trim_end().len(), Kind::Comment, false));
        }
        end = at.end.max(end);
        let next = |tok: &Tok| names.tokens.get(i + 1).is_some_and(|n| n.tok == *tok);
        let kind = match &t.tok {
            // Names come below; these are words of the language only at one place.
            Tok::Ident(w) if w == "derive" && names.clauses.iter().any(|c| c.keyword == at) => Kind::Keyword,
            // An option.
            Tok::Ident(_) if i > 0 && names.tokens[i - 1].tok == Tok::At => Kind::Operator,
            Tok::Ident(_) if names.wheres.binary_search_by_key(&at.start, |w| w.start).is_ok() => Kind::Keyword,
            Tok::Ident(w) if w == "rec" && names.items.iter().any(|i| i.group.as_ref().is_some_and(|g| g.start == at.start)) => {
                Kind::Keyword
            }
            Tok::Ident(w)
                if ["service", "interface", "instance", "const"].contains(&&**w)
                    && names.items.iter().any(|i| i.kind.keyword() == w && i.span.start == at.start) =>
            {
                Kind::Keyword
            }
            Tok::Ident(w)
                if ["needs", "provide", "for", "in", "self", "law", "by", "derive", "ends", "forever"].contains(&&**w)
                    && names.words.contains(&at) =>
            {
                Kind::Keyword
            }
            Tok::Ident(w) if w == "compile" && names.tokens.get(i + 1).map(|n| &n.tok) == Some(&Tok::Fn) => Kind::Keyword,
            Tok::Ident(w) if w == "bench" && matches!(names.tokens.get(i + 1).map(|n| &n.tok), Some(Tok::Str(_))) => Kind::Keyword,
            Tok::Ident(w) if w == "par" && next(&Tok::Let) => Kind::Keyword,
            Tok::Ident(w) if w == "spawn" && matches!(names.tokens.get(i + 1).map(|n| &n.tok), Some(Tok::Ident(_))) => Kind::Keyword,
            Tok::Ident(_) | Tok::Error | Tok::Eof => continue,
            Tok::LParen | Tok::RParen | Tok::LBrace | Tok::RBrace | Tok::LBracket | Tok::RBracket => continue,
            Tok::Comma | Tok::Semi | Tok::Colon | Tok::Dot => continue,
            Tok::Int(_) | Tok::Float(_) => Kind::Number,
            Tok::Str(_) | Tok::TextOpen(_) | Tok::TextNext(_) | Tok::TextClose(_) => Kind::Str,
            Tok::Question if vow_syntax::passes_on(&names.tokens, i) => Kind::Operator,
            Tok::Question => Kind::Hole,
            _ if names.text[at.clone()].starts_with(|c: char| c.is_ascii_alphabetic()) => Kind::Keyword,
            _ => Kind::Operator,
        };
        out.push((at, kind, false));
    }
    // The name of a measurement is a text.
    for s in names.sites.iter().filter(|s| !names.text[s.at.clone()].starts_with('"')) {
        let start = names.text[s.at.clone()].rfind('.').map_or(s.at.start, |d| s.at.start + d + 1);
        if start > s.at.start {
            out.push((s.at.start..start - 1, Kind::Module, false));
        }
        out.push((start..s.at.end, of_site(s.kind), true));
    }
    let of_binder = |role: Role| match role {
        Role::Parameter | Role::Result(_) => Kind::Parameter,
        Role::Field(_) => Kind::Field,
        Role::Variable | Role::Pattern | Role::Proof => Kind::Variable,
    };
    out.extend(names.binders.iter().map(|b| (b.at.clone(), of_binder(b.role), true)));
    for u in &names.uses {
        let last = u.parts.len() - 1;
        let before = |kind: Kind| u.parts[..last].iter().map(move |p| (p.clone(), kind, false));
        match u.kind {
            UseKind::Argument { .. } => out.push((u.at(), Kind::Parameter, false)),
            UseKind::Field | UseKind::Changed { .. } => out.push((u.at(), Kind::Field, false)),
            UseKind::Operation => out.push((u.at(), Kind::Function, false)),
            UseKind::Constructor => {
                out.extend(before(Kind::Type));
                out.push((u.parts[last].clone(), Kind::Constructor, false));
            }
            UseKind::Path { variable } => {
                let whole = view.whole(view.root, &u.path, variable.map(|_| u.at().start));
                match (whole.and_then(|t| view.site(t)), variable) {
                    (Some(s), _) => {
                        let owner = if s.kind == SiteKind::Constructor { Kind::Type } else { Kind::Module };
                        out.extend(before(owner));
                        out.push((u.parts[last].clone(), of_site(s.kind), false));
                    }
                    (None, Some(v)) => {
                        out.push((u.parts[0].clone(), of_binder(names.binders[v].role), false));
                        out.extend(u.parts[1..].iter().map(|p| (p.clone(), Kind::Field, false)));
                    }
                    // `Eq`, `i64` and such, which nothing declares; or a mistake.
                    (None, None) => {
                        if let Some((n, _)) = view.constant(view.root, &u.path) {
                            out.extend((n > 1).then(|| (u.parts[0].start..u.parts[n - 2].end, Kind::Module, false)));
                            out.push((u.parts[n - 1].clone(), Kind::Variable, false));
                            out.extend(u.parts[n..].iter().map(|p| (p.clone(), Kind::Field, false)));
                        } else if view.of_instance(view.root, &u.path).is_some() {
                            out.extend(before(Kind::Type));
                            out.push((u.parts[last].clone(), Kind::Function, false));
                        } else if view.printing(view.root, &u.path).is_some() {
                            out.push((u.at(), Kind::Function, false));
                        } else if names.c_word(u).is_some() {
                            out.extend(before(Kind::Module));
                            out.push((u.parts[last].clone(), Kind::Type, false));
                        } else if view.promised(view.root, &u.path).is_some() {
                            // It is not known yet, and nearly all that a `derive` makes are functions.
                            out.extend(before(Kind::Module));
                            out.push((u.parts[last].clone(), Kind::Function, false));
                        }
                    }
                }
            }
        }
    }
    out.sort_by_key(|w| (w.0.start, w.0.end));
    // Broken text can give two names to one place.
    out.dedup_by(|b, a| b.0.start < a.0.end);
    out.retain(|w| !w.0.is_empty());
    out
}
