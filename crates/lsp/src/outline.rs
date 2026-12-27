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
    Service,
    Interface,
    /// It has no name of its own: the item has none.
    Instance,
    /// `bench "name" { .. }`, whose name is `bench "name"`, at the text.
    Bench,
    Const,
}

impl Kind {
    pub fn keyword(self) -> &'static str {
        match self {
            Kind::Type => "type",
            Kind::Fn => "fn",
            Kind::Proc => "proc",
            Kind::Axiom => "axiom",
            Kind::Service => "service",
            Kind::Interface => "interface",
            Kind::Instance => "instance",
            Kind::Bench => "bench",
            Kind::Const => "const",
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
    /// The bytes of the group `rec { .. }` that it belongs to, up to the end of the text when that
    /// is not closed.
    pub group: Option<Range<usize>>,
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
        // `extern "C" proc`, and `extern "C" type`.
        Tok::Extern if matches!(tokens.get(i + 1).map(|t| &t.tok), Some(Tok::Str(_))) => {
            Some(kind(i + 2).map_or((Kind::Fn, i + 1), |k| (k, i + 2)))
        }
        // A keyword without the rest is a declaration that is being written.
        Tok::Export | Tok::Extern | Tok::Builtin => Some(kind(i + 1).map_or((Kind::Fn, i), |k| (k, i + 1))),
        Tok::Type | Tok::Axiom => kind(i).map(|k| (k, i)),
        // `compile fn`
        Tok::Ident(ref w) if w == "compile" && tokens.get(i + 1).map(|t| &t.tok) == Some(&Tok::Fn) => Some((Kind::Fn, i + 1)),
        // These can be names elsewhere, but not before another one.
        Tok::Ident(ref w)
            if ["service", "interface", "instance"].contains(&w.as_str())
                && matches!(tokens.get(i + 1).map(|t| &t.tok), Some(Tok::Ident(_))) =>
        {
            Some((
                if w == "service" {
                    Kind::Service
                } else if w == "interface" {
                    Kind::Interface
                } else {
                    Kind::Instance
                },
                i,
            ))
        }
        Tok::Ident(ref w) if w == "bench" && matches!(tokens.get(i + 1).map(|t| &t.tok), Some(Tok::Str(_))) => Some((Kind::Bench, i)),
        // So can `const`.
        Tok::Ident(ref w) if w == "const" => {
            let (_, _, next) = path(tokens, i + 1)?;
            (tokens.get(next).map(|t| &t.tok) == Some(&Tok::Colon)).then_some((Kind::Const, i))
        }
        Tok::Fn | Tok::Proc if matches!(tokens.get(i + 1).map(|t| &t.tok), Some(Tok::Ident(_))) => kind(i).map(|k| (k, i)),
        _ => None,
    }
}

/// The end of the members of the interface or the instance whose words go on at token `i`: after its `}`, or where
/// something starts that is no member.
fn members_end(tokens: &[Token], i: usize) -> usize {
    let mut open = 0usize;
    for (j, t) in tokens.iter().enumerate().skip(i) {
        match t.tok {
            Tok::LBrace => open += 1,
            Tok::RBrace if open <= 1 => return j + 1,
            Tok::RBrace => open -= 1,
            Tok::Eof => return j,
            _ => match start(tokens, j) {
                Some((Kind::Fn, k)) if open > 0 && tokens[k].tok == Tok::Fn && k == j => {}
                Some(_) => return j,
                None => {}
            },
        }
    }
    tokens.len()
}

/// The last token of the group `rec { proc NAME ..` or `rec { fn NAME ..` at token `i`, if one starts there, and whether
/// that is its `}`. `rec` can be a name elsewhere, but no block starts like this.
fn group(tokens: &[Token], i: usize) -> Option<(usize, bool)> {
    let tok = |i: usize| tokens.get(i).map(|t| &t.tok);
    let member = matches!((tok(i + 2), tok(i + 3)), (Some(Tok::Export), _) | (Some(Tok::Proc | Tok::Fn), Some(Tok::Ident(_))));
    if !(member && matches!(tok(i), Some(Tok::Ident(w)) if w == "rec") && tok(i + 1) == Some(&Tok::LBrace)) {
        return None;
    }
    let first = start(tokens, i + 2)?.0;
    let mut open = 0usize;
    for j in i + 1..tokens.len() {
        match tokens[j].tok {
            Tok::LBrace => open += 1,
            Tok::RBrace if open == 1 => return Some((j, true)),
            Tok::RBrace => open -= 1,
            _ => match start(tokens, j) {
                // A member that is being written ends where the next one starts.
                Some((k, _)) if k == first => open = 1,
                // And the group before what cannot be in it.
                Some((_, k)) if tokens[k].tok != Tok::Export => return Some((j - 1, false)),
                _ => {}
            },
        }
    }
    Some((tokens.len() - 1, false))
}

/// Whether a value can end with `t`, so that a `{` after it is a body and not a block that is a value.
pub fn ends_value(t: &Tok) -> bool {
    match t {
        Tok::Ident(w) => w != "in" && w != "where",
        Tok::Int(_) | Tok::Float(_) | Tok::Str(_) | Tok::TextClose(_) | Tok::True | Tok::False | Tok::Question => true,
        Tok::RParen | Tok::RBracket | Tok::RBrace | Tok::Own | Tok::Universe | Tok::Auto => true,
        _ => false,
    }
}

/// The `{` with which the body of a function starts, among the `tokens` that follow its name. The types, the conditions and
/// the measure before it can have braces, too: those of an `if` or a `match`, and those of a block that is a value.
pub fn body(tokens: &[Token]) -> Option<usize> {
    let mut depth = 0usize;
    // How many `if`, `match` and `loop` still wait for their braces, and the braces where the type of the result should be.
    let (mut heads, mut untyped) = (0usize, None);
    for (i, t) in tokens.iter().enumerate() {
        match t.tok {
            Tok::RParen | Tok::RBrace => depth = depth.saturating_sub(1),
            Tok::LParen => depth += 1,
            Tok::LBrace => {
                depth += 1;
                if depth > 1 {
                    continue;
                }
                let before = i.checked_sub(1).map(|i| &tokens[i].tok);
                // Conditions can end with a comma.
                let word = |back: usize, w: &str| matches!(i.checked_sub(back).map(|i| &tokens[i].tok), Some(Tok::Ident(x)) if x == w);
                let measure = word(1, "by") && word(2, "ends");
                if measure || before.is_some_and(|b| *b != Tok::Comma && !ends_value(b)) {
                    untyped = untyped.or((before == Some(&Tok::Arrow)).then_some(i));
                } else if heads > 0 {
                    heads -= 1;
                } else {
                    return Some(i);
                }
            }
            Tok::If | Tok::Match | Tok::Loop if depth == 0 => heads += 1,
            Tok::Semi if depth == 0 => break,
            _ => {}
        }
    }
    untyped
}

/// The declarations among `tokens`, in order; the members of a group each for itself.
pub fn items(tokens: &[Token]) -> Vec<Item> {
    let mut out: Vec<Item> = Vec::new();
    let mut i = 0;
    // The group around token `i`, and its last token.
    let mut within: Option<(Range<usize>, (usize, bool))> = None;
    while i < tokens.len() {
        if within.as_ref().is_some_and(|w| w.1 .0 < i) {
            within = None;
        }
        if within.as_ref().is_some_and(|w| w.1 == (i, true)) {
            // It belongs to no member.
            i += 1;
            continue;
        }
        if let (None, Some(end)) = (&within, group(tokens, i)) {
            within = Some((range(&tokens[i]).start..range(&tokens[end.0]).end, end));
            i += 2;
            continue;
        }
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
        let name = match tokens.get(keyword + 1) {
            Some(t @ Token { tok: Tok::Str(text), .. }) if kind == Kind::Bench => {
                Some((format!("{}{}\"", vow_syntax::BENCH, String::from_utf8_lossy(text)), range(t), keyword + 2))
            }
            _ => path(tokens, keyword + 1).filter(|_| kind != Kind::Instance),
        };
        let rest = name.as_ref().map_or(keyword + 1, |n| n.2);
        let from = range(&tokens[i]).start;
        let to = range(&tokens[rest - 1]).end;
        let members = matches!(kind, Kind::Interface | Kind::Instance);
        let end = if members { members_end(tokens, rest).max(rest) } else { rest };
        out.push(Item {
            kind,
            name: name.map(|(n, at, _)| (n, at)),
            tokens: i..end,
            rest,
            span: from..range(&tokens[end - 1]).end.max(to),
            group: within.as_ref().map(|w| w.0.clone()),
        });
        i = end;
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
    fn the_body_of_a_function_is_not_the_first_brace() {
        for (header, rest) in [
            ("fn f(n: i64) -> i64", "{ if n < 0 { 0 } else { n } }"),
            ("fn f(n: i64) -> i64 decreases if n < 0 { 0 } else { n }", "{ n }"),
            ("fn f(n: i64) -> i64 decreases if n < 0 { 0 } else if n < 9 { 1 } else { n }", "{ match n { _ => 1 } }"),
            ("fn f(n: i64) -> i64 decreases if { let a = n; a < 0 } { 0 } else { n }", "{ n }"),
            ("fn f(n: i64) -> i64 decreases match n { 0 => 0, _ => n } + { let m = n; m }", "{ n }"),
            ("fn f(n: i64) -> i64 decreases g(if n < 0 { 0 } else { n })", "{ n }"),
            ("fn f(n: i64) -> if 0 < 1 { i64 } else { Bool }", "{ n }"),
            ("fn f(n: i64) -> { i64 }", "{ n }"),
            ("fn f(n: i64) -> i64 where n < 5, if n < 0 { false } else { true },", "{ n }"),
            ("proc f(n: i64) -> i64 needs Clock ends by if n < 0 { 0 } else { n }", "{ n }"),
            ("proc f(n: i64) -> i64 ends by { n }", "{ n }"),
            ("proc f(n: i64) -> i64 forever", "{ n }"),
            // One that is being written.
            ("fn f(n: i64) ->", "{ n }"),
            ("fn f(n: i64) -> i64 decreases if n < 0 { 0 } else { n }", ""),
            ("fn f(n: i64) -> i64 decreases if n < 0 { 0 } else {", ""),
            ("fn f(n: i64) -> i64 decreases if n < 0 { 0 } else { n }", "{ if n"),
        ] {
            let text = format!("{header} {rest}");
            let tokens = vow_syntax::tokens(&text);
            let item = items(&tokens).pop().expect("a function");
            let found = body(&tokens[item.rest..item.tokens.end]).map(|i| range(&tokens[item.rest + i]).start);
            assert_eq!(found, (!rest.is_empty()).then_some(header.len() + 1), "{text}");
            assert_eq!(crate::names::Names::of(text.as_str().into()).signature(0), header, "{text}");
        }
    }

    #[test]
    fn the_procs_of_a_group_are_declarations_of_their_own() {
        let shown = |text: &str| -> Vec<(String, String, String)> {
            let part = |r: Range<usize>| text[r].to_string();
            items(&vow_syntax::tokens(text))
                .into_iter()
                .map(|i| (i.name.map(|n| n.0).unwrap_or_default(), part(i.span), i.group.map(part).unwrap_or_default()))
                .collect()
        };
        let own = |(a, b, c): (&str, &str, &str)| (a.to_string(), b.to_string(), c.to_string());
        let group = "rec { proc a() -> i64 { b() } export proc b() -> i64 { match rec { x => 1 } } }";
        let text = format!("fn z() -> i64 {{ 1 }}\n{group}\nfn y() -> i64 {{ 2 }}");
        let want = [
            ("z", "fn z() -> i64 { 1 }", ""),
            ("a", "proc a() -> i64 { b() }", group),
            ("b", "export proc b() -> i64 { match rec { x => 1 } }", group),
            ("y", "fn y() -> i64 { 2 }", ""),
        ];
        assert_eq!(shown(&text), want.map(own));
        // One that is being written goes on to the end.
        let open = "rec { proc a() -> i64 { b() proc b(";
        assert_eq!(shown(open), [("a", "proc a() -> i64 { b()", open), ("b", "proc b(", open)].map(own));
        // Nor does it take what comes after the group.
        let open = "rec { proc a() -> i64 { if c { b() proc b() -> i64 { 1 } }";
        assert_eq!(
            shown(&format!("{open} proc c() -> i64 {{ 1 }}")),
            [("a", "proc a() -> i64 { if c { b()", open), ("b", "proc b() -> i64 { 1 }", open), ("c", "proc c() -> i64 { 1 }", "")]
                .map(own)
        );
        let open = "rec { proc a() -> i64 { b(";
        assert_eq!(
            shown(&format!("{open} fn c() -> i64 {{ 1 }}")),
            [("a", "proc a() -> i64 { b(", open), ("c", "fn c() -> i64 { 1 }", "")].map(own)
        );
        // `fn`s are members like procs, with what they decrease.
        let group = "rec { fn a(n: i64) -> i64 decreases n { b(n) } export fn b(n: i64) -> i64 decreases n { 1 } }";
        let want = [
            ("a", "fn a(n: i64) -> i64 decreases n { b(n) }", group),
            ("b", "export fn b(n: i64) -> i64 decreases n { 1 }", group),
            ("c", "fn c() -> i64 { 1 }", ""),
        ];
        assert_eq!(shown(&format!("{group} fn c() -> i64 {{ 1 }}")), want.map(own));
        let open = "rec { fn a() -> i64 { b( fn b() -> i64 { (fn(x: i64) => x)(1) }";
        assert_eq!(
            shown(&format!("{open} proc c() -> i64 {{ 1 }}")),
            [("a", "fn a() -> i64 { b(", open), ("b", "fn b() -> i64 { (fn(x: i64) => x)(1) }", open), ("c", "proc c() -> i64 { 1 }", "")]
                .map(own)
        );
        assert_eq!(shown("rec {").len() + shown("rec").len() + shown("rec { proc").len(), 0);
    }

    #[test]
    fn the_members_of_an_interface_are_no_declarations() {
        let shown = |text: &str| -> Vec<(Kind, String, String)> {
            let part = |r: Range<usize>| text[r].to_string();
            items(&vow_syntax::tokens(text)).into_iter().map(|i| (i.kind, i.name.map(|n| n.0).unwrap_or_default(), part(i.span))).collect()
        };
        let own = |(k, a, b): (Kind, &str, &str)| (k, a.to_string(), b.to_string());
        let (a, b) = ("interface a.I(T: Own) { fn f(x: T) -> T; law g(x: T) -> f(x) { auto } }", "instance a.I(i64) { fn f(x) { x } }");
        let by = "instance a.I(S) by derive";
        assert_eq!(
            shown(&format!("{a} fn c() -> i64 {{ 1 }} {b} {by} proc d() {{ }}")),
            [
                (Kind::Interface, "a.I", a),
                (Kind::Fn, "c", "fn c() -> i64 { 1 }"),
                (Kind::Instance, "", b),
                (Kind::Instance, "", by),
                (Kind::Proc, "d", "proc d() { }")
            ]
            .map(own)
        );
        // One that is being written ends where something else starts.
        let open = "interface a.I(T: Own) { fn f(x: T) -> ";
        assert_eq!(
            shown(&format!("{open}proc d() {{ }}")),
            [(Kind::Interface, "a.I", open.trim_end()), (Kind::Proc, "d", "proc d() { }")].map(own)
        );
    }

    #[test]
    fn a_measurement_is_a_declaration_and_its_word_a_name() {
        let text = "proc a(bench: i64) -> i64 { bench } bench \"b c\" { a(1) } proc c() { bench.each(f, \"x\") }";
        let got: Vec<_> = items(&vow_syntax::tokens(text)).into_iter().map(|i| (i.kind, i.name.unwrap().0, &text[i.span])).collect();
        let want = [
            (Kind::Proc, "a", "proc a(bench: i64) -> i64 { bench }"),
            (Kind::Bench, "bench \"b c\"", "bench \"b c\" { a(1) }"),
            (Kind::Proc, "c", "proc c() { bench.each(f, \"x\") }"),
        ];
        assert_eq!(got, want.map(|(k, n, s)| (k, n.to_string(), s)));
    }

    #[test]
    fn a_service_is_a_declaration_and_its_word_a_name() {
        let text = "proc a(service: i64) -> i64 needs b.S { service } service b.S { now() -> i64 = a } proc c() -> i64 { 1 } service";
        let found: Vec<_> = items(&vow_syntax::tokens(text)).into_iter().map(|i| (i.kind, text[i.span].to_string())).collect();
        let want = [
            (Kind::Proc, "proc a(service: i64) -> i64 needs b.S { service }"),
            (Kind::Service, "service b.S { now() -> i64 = a }"),
            (Kind::Proc, "proc c() -> i64 { 1 } service"),
        ];
        assert_eq!(found, want.map(|(k, t)| (k, t.to_string())));
    }

    #[test]
    fn what_c_declares_is_one_declaration_each() {
        let text = "extern \"C\" type a.T;\nextern \"C\"\ntype a.S { s(x: c.int) }\nextern \"C\" proc a.f(t: a.T) -> c.int = \"m\" \"f\";\nextern \"C\"\nfn g() -> i64 { 1 }\nextern \"C\"";
        let found: Vec<_> = items(&vow_syntax::tokens(text))
            .into_iter()
            .map(|i| (i.kind, i.name.map(|n| n.0).unwrap_or_default(), text[i.span].to_string()))
            .collect();
        let want = [
            (Kind::Type, "a.T", "extern \"C\" type a.T;"),
            (Kind::Type, "a.S", "extern \"C\"\ntype a.S { s(x: c.int) }"),
            (Kind::Proc, "a.f", "extern \"C\" proc a.f(t: a.T) -> c.int = \"m\" \"f\";"),
            (Kind::Fn, "g", "extern \"C\"\nfn g() -> i64 { 1 }"),
            (Kind::Fn, "", "extern \"C\""),
        ];
        assert_eq!(found, want.map(|(k, n, t)| (k, n.to_string(), t.to_string())));
    }

    #[test]
    fn a_constant_is_a_declaration_and_its_word_a_name() {
        let text = "const A: i64 = 1; fn f(const: i64) -> i64 { const } const b.C: vec.Table(i64, _) = [1, 2]; const x = 3";
        let found: Vec<_> = items(&vow_syntax::tokens(text)).into_iter().map(|i| (i.kind, text[i.span].to_string())).collect();
        let want = [
            (Kind::Const, "const A: i64 = 1;"),
            (Kind::Fn, "fn f(const: i64) -> i64 { const }"),
            (Kind::Const, "const b.C: vec.Table(i64, _) = [1, 2]; const x = 3"),
        ];
        assert_eq!(found, want.map(|(k, t)| (k, t.to_string())));
    }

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
