//! `vow query`: the facts of the language server for a program or an agent that has no editor.

use std::path::Path;
use std::rc::Rc;

use vow_core::shown::conditions;
use vow_core::{Mult, Span};
use vow_kernel::{Look, Variable};
use vow_syntax::{Derived, Tok};

use crate::json::Json;
use crate::names::{Names, SiteKind, UseKind};
use crate::outline::range;
use crate::session::{one_line, written, Session, Symbol};
use crate::text::{line_and_column, offset_of};

/// The characters of a term that are shown.
const MAX_TERM: usize = 120;

/// An answer in both forms.
pub struct Answer {
    pub json: Json,
    pub text: String,
}

fn place(text: &str, at: usize) -> (usize, usize) {
    line_and_column(text, at)
}

fn num(n: usize) -> Json {
    Json::Num(i64::try_from(n).unwrap_or(i64::MAX))
}

fn or_null(s: Option<&String>) -> Json {
    s.map_or(Json::Null, |s| Json::str(s.as_str()))
}

fn variable(v: &Variable) -> Json {
    let mult = match v.mult {
        Mult::Ghost => "ghost",
        Mult::Ref => "ref",
        Mult::Linear => "linear",
        Mult::Many => "many",
    };
    let name = if v.is_fact() { Json::Null } else { Json::str(v.name.as_str()) };
    Json::Obj(vec![("name", name), ("mult", Json::str(mult)), ("type", Json::str(v.ty.text.as_str()))])
}

/// What is known at `line` and `column`, counted as `vow check` prints them, of `path`, a file
/// that is open in `session`. `shown` is how the user calls it. An error says why nothing is
/// known.
pub fn at(session: &mut Session, path: &Path, shown: &str, line: usize, column: usize) -> Result<Answer, String> {
    let never = || false;
    let Some(text) = session.engine.text(path).cloned() else { return Err("the file is not open".into()) };
    let Some(offset) = offset_of(&text, line, column) else { return Err(format!("{shown} has no line {line} with a column {column}")) };
    let names = session.names(&text);
    // The word at the place, or one that ends there.
    let around =
        |end: usize| names.tokens.iter().filter(|t| t.tok != Tok::Eof).map(range).find(|r| r.start <= offset && offset < r.end + end);
    let Some(mut word) = around(0).or_else(|| around(1)) else { return Err("there is only space or a comment here".into()) };
    let of = names.use_at(offset).map(|(u, part)| (u.at(), part));
    if let Some((at, _)) = &of {
        word = at.clone();
    }
    // What a service stands for is not what its names mean.
    let given = matches!(names.use_at(offset), Some((u, _)) if u.kind == UseKind::Operation);
    let service = given
        || names.services.contains(&word)
        || names.sites.iter().any(|s| matches!(s.kind, SiteKind::Service | SiteKind::Interface | SiteKind::Operation) && s.at == word);
    let look = if service { None } else { session.look(path, word.clone(), &never).unwrap_or(None) };
    let hover = session.hover(path, offset, &never).unwrap_or(None);
    let declared = session.definition(path, offset, &never).unwrap_or_default();
    if look.is_none() && hover.is_none() {
        let analysis = session.engine.complete(path, &never);
        let own = session.engine.file(path);
        let broken = names.item_at(offset).map(|i| names.items[i].span.clone());
        let told = analysis.iter().flat_map(|a| &a.diags).find(|d| {
            d.span.file == own
                && d.span != Span::NONE
                && broken.as_ref().is_some_and(|b| b.start <= d.span.start as usize && d.span.start as usize <= b.end)
        });
        return Err(match told {
            Some(d) => {
                let (l, c) = place(&text, d.span.start as usize);
                format!("nothing is known here: the declaration has an error at {shown}:{l}:{c}: {}: {}", d.code, d.message)
            }
            None => "nothing is known here".into(),
        });
    }
    let step = of.as_ref().map(|o| o.1);
    let last = look.as_ref().map_or(0, |l| l.types.len().saturating_sub(1));
    // A path is several terms, and the goal is that of the whole.
    let part = step.filter(|s| *s < last);
    let ty = look.as_ref().and_then(|l| l.types.get(part.unwrap_or(last)).map(|t| t.text.clone()));
    let term = match &look {
        Some(l) if part.is_none() => text.get(l.span.start as usize..l.span.end as usize).unwrap_or_default(),
        Some(_) => text.get(word.start..names.use_at(offset).map_or(word.end, |(u, p)| u.parts[p].end)).unwrap_or_default(),
        None => hover.as_ref().and_then(|h| text.get(h.range.clone())).unwrap_or_default(),
    };
    let term = one_line(term);
    let short = term.char_indices().nth(MAX_TERM).map_or(term.clone(), |(i, _)| format!("{}..", &term[..i]));
    let (l, c) = place(&text, offset);
    let mut json = vec![("file", Json::str(shown)), ("line", num(l)), ("column", num(c)), ("term", Json::str(short.as_str()))];
    let mut out = format!("{shown}:{l}:{c}: `{short}`\n");
    if let Some(ty) = &ty {
        out.push_str(&format!("type: {}\n", conditions(ty)));
    }
    json.push(("type", or_null(ty.as_ref())));
    let goal = look.as_ref().filter(|_| part.is_none()).and_then(|l| l.goal.as_ref()).map(|g| g.text.clone());
    if let Some(goal) = &goal {
        out.push_str(&format!("goal: {}\n", conditions(goal)));
    }
    json.push(("goal", or_null(goal.as_ref())));
    let failure = look.as_ref().map(|l| &l.passed[..]).unwrap_or_default();
    if !failure.is_empty() {
        failure.iter().for_each(|arm| out.push_str(&format!("failure: {arm}\n")));
        json.push(("failure", Json::Arr(failure.iter().map(|arm| Json::str(arm.as_str())).collect())));
    }
    if let Some(h) = hover.filter(|h| h.declaration || ty.is_none() && goal.is_none()) {
        out.push_str(&format!("name: {}\n", h.code.replace('\n', "\n      ")));
        json.push(("name", Json::str(h.code.as_str())));
        if !h.comment.is_empty() {
            out.push_str(&format!("comment: {}\n", h.comment.replace('\n', "\n         ")));
            json.push(("comment", Json::str(h.comment.as_str())));
        }
    }
    let mut places = Vec::new();
    for d in declared.iter().take(20) {
        let (l, c) = place(&d.names.text, d.range.start);
        let file = if d.canon == path { shown.to_string() } else { d.canon.display().to_string() };
        // As an import calls it, and as `vow query` takes it.
        let file = file.strip_prefix("<std>/").map_or(file.clone(), |name| format!("std/{name}"));
        out.push_str(&format!("declared: {file}:{l}:{c}\n"));
        places.push(Json::Obj(vec![("file", Json::Str(file)), ("line", num(l)), ("column", num(c))]));
    }
    json.push(("declared", Json::Arr(places)));
    let mut scope = look.map(|l: Look| l.scope).unwrap_or_default();
    scope.retain(|v| v.listed);
    if !scope.is_empty() {
        out.push_str("scope:\n");
        for v in &scope {
            out.push_str(&format!("  {}\n", conditions(&v.to_string())));
        }
    }
    json.push(("scope", Json::Arr(scope.iter().map(variable).collect())));
    Ok(Answer { json: Json::Obj(json), text: out })
}

fn kind(s: &Symbol) -> &'static str {
    match s.kind {
        SiteKind::Type => "type",
        SiteKind::Fn => "fn",
        SiteKind::Proc => "proc",
        SiteKind::Axiom => "axiom",
        SiteKind::Const => "const",
        SiteKind::Constructor => "constructor",
        SiteKind::Derived { .. } => "derived",
        SiteKind::Service => "service",
        SiteKind::Interface if s.signature.starts_with("instance") => "instance",
        SiteKind::Interface => "interface",
        SiteKind::Operation => "operation",
    }
}

/// The declarations of `text`, which need not check. `derived` is what each `derive` in it stands
/// for.
pub fn symbols(shown: &str, text: &str, derived: &[Derived]) -> Answer {
    let names = Names::of(Rc::from(text));
    let all = Session::symbols(&names);
    let mut out = String::new();
    let mut items = Vec::new();
    for s in &all {
        if !s.comment.is_empty() {
            out.push_str(&format!("// {}\n", s.comment.replace('\n', "\n// ")));
        }
        let (line, column) = place(text, s.at.start);
        out.push_str(&format!("{line}: {}\n", s.signature));
        let mut item = vec![
            ("name", Json::str(s.name.as_str())),
            ("kind", Json::str(kind(s))),
            ("line", num(line)),
            ("column", num(column)),
            ("type", Json::str(s.signature.as_str())),
        ];
        if !s.comment.is_empty() {
            item.push(("comment", Json::str(s.comment.as_str())));
        }
        if s.kind == SiteKind::Type {
            let entry = |name: &str, at: usize, ty: &str| {
                let (line, column) = place(text, at);
                Json::Obj(vec![("name", Json::str(name)), ("line", num(line)), ("column", num(column)), ("type", Json::str(ty))])
            };
            let constructors = s.children.iter().filter(|c| c.kind == SiteKind::Constructor);
            item.push(("constructors", Json::Arr(constructors.map(|c| entry(&c.name, c.at.start, &c.signature)).collect())));
            // Only what is there, and no helpers.
            let functions = written(derived, &s.name);
            let sites = names
                .sites
                .iter()
                .filter(|x| matches!(x.kind, SiteKind::Derived { .. }) && names.items[x.item].name.as_ref().is_some_and(|n| n.0 == s.name));
            let functions: Vec<_> = sites.filter_map(|x| Some((x, &functions.iter().find(|f| f.0 == x.name)?.1))).collect();
            for (site, signature) in &functions {
                out.push_str(&format!("{}: {signature}  // derive\n", place(text, site.at.start).0));
            }
            if !functions.is_empty() {
                item.push(("derived", Json::Arr(functions.iter().map(|(x, signature)| entry(&x.name, x.at.start, signature)).collect())));
            }
        }
        items.push(Json::Obj(item));
    }
    Answer { json: Json::Obj(vec![("file", Json::str(shown)), ("symbols", Json::Arr(items))]), text: out }
}
