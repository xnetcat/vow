//! What a `derive` of the program gets of a type: its declaration as data (`derive.Data` of `std/derive.vow`), in a form
//! that `derive.start` there reads. Each part is a text after its length and a colon, a number is such a text, and a list
//! is its length and its parts.
//!
//! It says nothing about where the type stands in its file, so that what is made of it stays known when the text
//! before it changes. A place is a distance from the start of the declaration.

use vow_core::builtins::GlobalKind;
use vow_core::{Mult, Sort, Span};

use super::{head, param_sorts, wraps, Names, ParamSort};
use crate::ast::{self, Attr, Expr, ExprKind, Place};
use crate::lexer::{self, Tok};
use crate::{Globals, Vis};

#[derive(Default)]
struct Out(String);

impl Out {
    fn text(&mut self, s: &str) {
        self.0 += &format!("{}:{s}", s.len());
    }

    fn number(&mut self, n: impl std::fmt::Display) {
        self.text(&n.to_string());
    }

    fn list<T>(&mut self, items: &[T], mut each: impl FnMut(&mut Self, &T)) {
        self.number(items.len());
        items.iter().for_each(|i| each(self, i));
    }
}

/// `src` from `start` to `end` with one space where there is any, and without comments.
pub(crate) fn plain(src: &str, span: Span) -> String {
    let text = src.get(span.start as usize..span.end as usize).unwrap_or("");
    let (mut out, mut at) = (String::new(), 0);
    for t in lexer::lex(0, text, &mut Vec::new()) {
        if t.tok == Tok::Eof {
            break;
        }
        let (start, end) = (t.span.start as usize, t.span.end as usize);
        if at < start && at > 0 {
            out.push(' ');
        }
        out += &text[start..end];
        at = end;
    }
    out
}

/// The comment that belongs to what stands at `span`: in the lines right above it, when nothing else is in its line before
/// it, and behind it in its last line.
fn comment(src: &str, span: Span) -> String {
    let (before, after) = (src.get(..span.start as usize).unwrap_or(""), src.get(span.end as usize..).unwrap_or(""));
    let mut lines: Vec<&str> = Vec::new();
    let mut above = before.rsplit('\n');
    if above.next().is_some_and(|own| own.trim().is_empty()) {
        lines.extend(above.map_while(|l| l.trim().strip_prefix("//")));
        lines.reverse();
    }
    let rest = after.lines().next().unwrap_or("").trim_start_matches([',', ')', '}', ' ']);
    lines.extend(rest.strip_prefix("//"));
    lines.iter().map(|l| l.trim()).collect::<Vec<_>>().join("\n").trim().to_string()
}

struct Giver<'a> {
    src: &'a str,
    globals: &'a Globals,
    vis: Vis<'a>,
    data: &'a str,
    owned: bool,
    params: Vec<(&'a str, ParamSort)>,
    attrs: &'a [Attr],
    /// The word that all this is for, up to its first dot.
    word: &'a str,
    /// Where the declaration starts.
    from: u32,
    /// The types that the fields are written with.
    known: Vec<String>,
}

impl Giver<'_> {
    fn at(&self, span: Span) -> u32 {
        span.start.saturating_sub(self.from)
    }

    fn is_owned(&self, name: &str) -> bool {
        match self.params.iter().find(|p| p.0 == name) {
            Some((_, sort)) => *sort == ParamSort::Owned,
            None if name == self.data => self.owned,
            None => self.globals.type_info(name, self.vis).is_some_and(|i| i.linear),
        }
    }

    /// `derive.Term`: kind, text, name, whether a value of it is owned, arguments.
    fn term(&mut self, e: &Expr, out: &mut Out) {
        // Behind parentheses there is the same.
        let text = plain(self.src, e.span);
        let mut put = |kind: &str, name: &str| {
            out.text(kind);
            out.text(&text);
            out.text(name);
        };
        match &e.kind {
            ExprKind::Str(bytes) => put("text", &String::from_utf8_lossy(bytes)),
            ExprKind::Int(n) => put("number", &n.to_string()),
            ExprKind::Bool(b) => put("name", if *b { "true" } else { "false" }),
            _ => match head(e) {
                Some((name, args)) => {
                    put("name", name);
                    if self.globals.type_info(name, self.vis).is_some() && !self.known.iter().any(|k| k == name) {
                        self.known.push(name.to_string());
                    }
                    out.number(u8::from(self.is_owned(name)));
                    return out.list(&args, |out, a| self.term(a, out));
                }
                None => put("other", ""),
            },
        }
        out.number(0);
        out.number(0);
    }

    fn doc(&self, span: Span, on: Place) -> String {
        let last = self.attrs.iter().filter(|a| a.on == on).fold(span, |s, a| s.to(a.span));
        comment(self.src, last)
    }

    /// The options at `on` for this word: `@word.name` is `name`, and stands before those that are for all.
    fn attributes(&mut self, on: Place, out: &mut Out) {
        let mut own: Vec<(&str, &Attr)> = Vec::new();
        let mut all = Vec::new();
        for a in self.attrs.iter().filter(|a| a.on == on) {
            match a.name.name.split_once('.') {
                Some((word, name)) if word == self.word => own.push((name, a)),
                Some(_) => {}
                None => all.push((a.name.name.as_str(), a)),
            }
        }
        own.extend(all);
        out.list(&own, |out, (name, a)| {
            out.text(name);
            out.number(self.at(a.span));
            out.list(&a.args, |out, e| self.term(e, out));
        });
    }
}

/// `d` for the `derive` called `word`. `src` is the text of its file, and `d` is as the parser gives it.
pub(crate) fn given(d: &ast::Decl, word: &str, src: &str, globals: &Globals, vis: Vis) -> String {
    let ast::Decl::Data { name, params, sort, ctors, refines, attrs, span, .. } = d else { return String::new() };
    let sorts = param_sorts(params);
    let mut g = Giver {
        src,
        globals,
        vis,
        data: &name.name,
        owned: *sort == Sort::Own,
        params: params.iter().zip(&sorts).map(|(p, s)| (p.name.name.as_str(), *s)).collect(),
        attrs,
        word: word.split('.').next().unwrap_or(word),
        from: span.start,
        known: Vec::new(),
    };
    let mut out = Out::default();
    out.text(&name.name);
    out.number(u8::from(g.owned));
    out.number(u8::from(*refines));
    // What stands behind the last brace is not about the type, so only what is above it.
    out.text(&comment(src, Span { end: src.len() as u32, ..*span }));
    out.number(g.at(name.span));
    let with_sorts: Vec<_> = params.iter().zip(&sorts).collect();
    out.list(&with_sorts, |out, (p, sort)| {
        out.text(&p.name.name);
        out.text(match sort {
            ParamSort::Owned => "owned",
            ParamSort::Copied => "copied",
            ParamSort::Value => "value",
        });
        out.text(&plain(src, p.ty.span));
    });
    g.attributes(Place::Type, &mut out);
    let numbered: Vec<_> = ctors.iter().enumerate().collect();
    out.list(&numbered, |out, (i, c)| {
        out.text(&c.name.name);
        // The comment behind a constructor on one line is that of its last field, too: it is said once, here.
        let one_line = !src.get(c.span.start as usize..c.span.end as usize).unwrap_or("").contains('\n');
        out.text(&g.doc(c.span, Place::Ctor(*i)));
        out.number(g.at(c.name.span));
        g.attributes(Place::Ctor(*i), out);
        let fact = ast::condition(&c.fields);
        let fields: Vec<_> = c.fields[..c.fields.len() - usize::from(fact.is_some())].iter().enumerate().collect();
        out.list(&fields, |out, (j, f)| {
            out.text(&f.name.name);
            out.number(u8::from(f.mult == Mult::Ghost));
            out.text(&if one_line { String::new() } else { g.doc(f.span, Place::Field(*i, *j)) });
            out.number(g.at(f.name.span));
            g.term(&f.ty, out);
            g.attributes(Place::Field(*i, *j), out);
        });
        // Its text is for code that tests it.
        out.text(&fact.map_or(String::new(), |f| wraps::written(src, &f.ty, &Names::new(), true, &|_| false)));
        out.text(fact.filter(|f| f.name.name != "_").map_or("", |f| &f.name.name));
    });
    // What the types in it have. Those of the library are the same everywhere, so nothing is said of them.
    let mut known = std::mem::take(&mut g.known);
    known.retain(|n| n != g.data && !globals.file_of(n).is_none_or(|f| globals.library.contains(&f)));
    known.sort();
    out.list(&known, |out, n| {
        out.text(n);
        out.number(u8::from(globals.type_info(n, vis).is_some_and(|i| i.linear)));
        out.list(&functions(n, globals, vis), |out, f| out.text(f));
    });
    let own = functions(&name.name, globals, vis);
    out.list(&own, |out, f| out.text(f));
    out.0
}

/// The functions `data.*`, sorted, as `*`.
fn functions<'a>(data: &str, globals: &'a Globals, vis: Vis<'a>) -> Vec<&'a str> {
    let of = |n: &'a str| n.strip_prefix(data)?.strip_prefix('.').filter(|f| !f.contains('.'));
    let is_function = |n: &&str| matches!(globals.kind(n), Some(GlobalKind::Fn { .. } | GlobalKind::Proc { .. }));
    let mut found: Vec<&str> = globals.visible_names(vis).filter(is_function).filter_map(of).collect();
    found.sort_unstable();
    found
}

/// What stands `at` in `d`, for a message: the name of a field or a constructor, or an option.
pub(crate) fn place(d: &ast::Decl, at: u32) -> Option<Span> {
    let ast::Decl::Data { name, ctors, attrs, span, .. } = d else { return None };
    let names = ctors.iter().flat_map(|c| std::iter::once(c.name.span).chain(c.fields.iter().map(|f| f.name.span)));
    let mut all = std::iter::once(name.span).chain(names).chain(attrs.iter().map(|a| a.span));
    all.find(|s| Some(s.start) == span.start.checked_add(at))
}
