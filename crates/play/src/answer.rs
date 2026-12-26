//! The answers as JSON. `site/play/README.md` describes them for who uses them.

use vow_cli::json::Json;
use vow_cli::{render, Checked, Source};
use vow_core::shown::conditions;
use vow_core::{Diag, Span};
use vow_kernel::Proofs;
use vow_lsp::complete::{Completions, Kind};
use vow_lsp::engine::Analysis;
use vow_lsp::paint::{Word, KINDS};
use vow_lsp::session::Hover;

use crate::units::Units;
use crate::Files;

fn num(n: usize) -> Json {
    Json::Num(i64::try_from(n).unwrap_or(i64::MAX))
}

fn strings<'a>(all: impl IntoIterator<Item = &'a String>) -> Json {
    Json::Arr(all.into_iter().map(|s| Json::str(s.as_str())).collect())
}

/// The proposition of `goal`, a goal or a fact as the kernel writes it: `c` for `Eq(Bool, c, true)`.
pub fn plain(goal: &str) -> &str {
    goal.strip_prefix("Eq(Bool, ").and_then(|g| g.strip_suffix(", true)")).unwrap_or(goal)
}

/// The name and the statement of a note `fact: ..`. A name is a word, maybe with dots; the statement of
/// a fact without one starts with a call.
fn fact(note: &str) -> Json {
    let named =
        note.split_once(": ").filter(|(n, _)| !n.is_empty() && n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.'));
    let (name, text) = named.map_or((Json::Null, note), |(n, t)| (Json::str(n), t));
    Json::Obj(vec![("name", name), ("text", Json::str(plain(text)))])
}

/// A diagnostic: what `vow check --json` has, the place in units of UTF-16, and what the notes say
/// about a goal as data. A page shows the message to people, so conditions are short in it.
fn diagnostic(d: &Diag, sources: &[Source], root: &str) -> Json {
    let (path, pos) = render::locate(d, sources, root);
    let start = pos.map_or(render::Pos { line: 1, col: 1 }, |p| p.0);
    let source = sources.get(d.span.file as usize);
    let (from, to) = source.map_or((0, 0), |s| {
        let units = Units::new(&s.text);
        let from = units.unit(d.span.start as usize);
        (from, units.unit(d.span.end as usize).max(from))
    });
    let notes = render::notes(d, sources);
    let goal = notes.iter().find_map(|n| n.strip_prefix("goal: "));
    let facts = notes.iter().filter_map(|n| n.strip_prefix("fact: ")).map(fact).collect();
    let values =
        d.values.iter().map(|(name, value)| Json::Obj(vec![("name", Json::str(name.as_str())), ("value", Json::str(value.as_str()))]));
    Json::Obj(vec![
        ("code", Json::str(d.code)),
        ("message", Json::Str(render::bounded(conditions(&d.message)))),
        ("file", Json::str(path)),
        ("from", num(from)),
        ("to", num(to)),
        ("line", num(start.line)),
        ("col", num(start.col)),
        ("goal", goal.map_or(Json::Null, |g| Json::str(plain(g)))),
        ("facts", Json::Arr(facts)),
        ("counterexample", if d.values.is_empty() { Json::Null } else { Json::Arr(values.collect()) }),
        ("notes", strings(&notes)),
        ("text", Json::Str(render::human(d, sources, root))),
    ])
}

fn diagnostics(diags: &[Diag], sources: &[Source], root: &str) -> Json {
    Json::Arr(diags.iter().map(|d| diagnostic(d, sources, root)).collect())
}

/// What `check` says.
pub fn check(checked: &Checked, analysis: &Analysis, files: &Files) -> Json {
    let user = |file: u32| analysis.loaded.files.iter().any(|f| f.file == file && !f.library);
    let own = || analysis.stages.iter().map(|s| &s.report).filter(|r| user(r.file)).flat_map(|r| &r.decls).map(|c| &*c.decl);
    // The declarations are known when the front end accepts all.
    let known = checked.declarations > 0;
    let hash = if known { Json::Str(vow_core::sha256::hex(&vow_cache::content_hash(own()))) } else { Json::Null };
    Json::Obj(vec![
        ("ok", Json::Bool(checked.diags.is_empty())),
        ("diagnostics", diagnostics(&checked.diags, &checked.sources, &files.root)),
        ("declarations", num(checked.declarations)),
        ("own", num(checked.user_decls.len())),
        ("laws", strings(&checked.laws)),
        ("axioms", strings(&checked.axioms)),
        ("hash", hash),
    ])
}

/// What was proved, in the order of the files and of the places in each: facts that `auto` found, and values that are used up.
pub fn proved(proofs: &[Proofs], analysis: &Analysis) -> Json {
    let mut all = Vec::new();
    for f in analysis.loaded.files.iter().filter(|f| !f.library) {
        let units = Units::new(&f.text);
        let of = |s: Span| (s.file == f.file).then_some(s);
        let mut add = |kind: &str, s: Span, goal: String, by: &Option<String>| {
            let (from, to) = (units.unit(s.start as usize), units.unit(s.end as usize));
            let entry = Json::Obj(vec![
                ("kind", Json::str(kind)),
                ("file", Json::str(f.path.as_str())),
                ("from", num(from)),
                ("to", num(to)),
                ("goal", Json::Str(goal)),
                ("by", by.as_deref().map_or(Json::Null, |by| Json::Str(conditions(by)))),
            ]);
            all.push(((f.file, from, to), entry));
        };
        for p in proofs {
            // That a sum fits is asked by the compiler, not by the program, unless it calls `i64.add_exact` itself.
            let own = |s: Span| f.text.get(s.start as usize..s.end as usize).is_some_and(|t| t.contains("_exact"));
            let of_sum = |by: &Option<String>| by.as_deref().is_some_and(|by| by.starts_with("`fits` of `i64.") && by.ends_with("_exact`"));
            for fact in p.facts.iter().filter(|p| of(p.span).is_some() && (own(p.span) || !of_sum(&p.by))) {
                add("fact", fact.span, plain(&fact.goal).to_string(), &fact.by);
            }
            for c in &p.consumed {
                // The last one in the text; the others are on other paths, and so is a `?` that frees it.
                let passed = |at: &Span| f.text.get(at.start as usize..at.end as usize) == Some("?");
                let Some((at, by)) = c.places.iter().rfind(|(at, _)| !passed(at)).filter(|(at, _)| of(*at).is_some()) else { continue };
                // What stands for something else in the program, such as `x.f`, is not at its end where that is written.
                if f.text.get(at.start as usize..at.end as usize) != Some(&c.name) {
                    continue;
                }
                let freed = by.as_deref().is_some_and(|by| by.ends_with(".drop`"));
                add("value", *at, format!("{} is {} once", c.name, if freed { "freed" } else { "used up" }), by);
            }
        }
    }
    all.sort_by_key(|(at, _)| *at);
    Json::Arr(all.into_iter().map(|(_, entry)| entry).collect())
}

/// A text, or why there is none. The diagnostics are about `source`.
pub fn text(made: Result<String, Vec<Diag>>, source: &str) -> Json {
    match made {
        Ok(text) => Json::Obj(vec![("ok", Json::Bool(true)), ("text", Json::Str(text)), ("diagnostics", Json::Arr(Vec::new()))]),
        Err(diags) => {
            // The only file has the number 0 here.
            let diags: Vec<Diag> = diags
                .into_iter()
                .map(|d| Diag { span: if d.span == Span::NONE { d.span } else { Span { file: 0, ..d.span } }, ..d })
                .collect();
            refused(&diags, &[Source { path: "main.vow".into(), text: source.into() }], "main.vow")
        }
    }
}

pub fn refused(diags: &[Diag], sources: &[Source], root: &str) -> Json {
    Json::Obj(vec![("ok", Json::Bool(false)), ("text", Json::Null), ("diagnostics", diagnostics(diags, sources, root))])
}

pub fn hover(h: &Hover, units: &Units) -> Json {
    Json::Obj(vec![
        ("from", num(units.unit(h.range.start))),
        ("to", num(units.unit(h.range.end))),
        ("code", Json::str(h.code.as_str())),
        ("declaration", Json::Bool(h.declaration)),
        ("comment", Json::str(h.comment.as_str())),
    ])
}

pub fn completions(c: &Completions, units: &Units) -> Json {
    use vow_lsp::names::SiteKind;
    let kind = |k: Kind| match k {
        Kind::Variable => "variable",
        Kind::Field => "field",
        Kind::Site(SiteKind::Type) => "type",
        Kind::Site(SiteKind::Constructor) => "constructor",
        Kind::Site(_) => "function",
        Kind::Module => "module",
        Kind::Word => "keyword",
    };
    let items = c.items.iter().map(|i| {
        Json::Obj(vec![
            ("label", Json::str(i.label.as_str())),
            ("kind", Json::str(kind(i.kind))),
            ("detail", Json::str(i.detail.as_str())),
            ("comment", Json::str(i.comment.as_str())),
        ])
    });
    Json::Obj(vec![("from", num(units.unit(c.range.start))), ("to", num(units.unit(c.range.end))), ("items", Json::Arr(items.collect()))])
}

pub fn paint(words: &[Word], units: &Units) -> Json {
    let words = words.iter().filter_map(|(range, kind, _)| {
        let (_, name) = KINDS.iter().find(|(k, _)| k == kind)?;
        Some(Json::Obj(vec![("from", num(units.unit(range.start))), ("to", num(units.unit(range.end))), ("kind", Json::str(*name))]))
    });
    Json::Arr(words.collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn facts_have_names_or_none() {
        let f = |note| fact(note).encode();
        assert_eq!(f("low: Eq(Bool, 0 <= n, true)"), r#"{"name":"low","text":"0 <= n"}"#);
        assert_eq!(f("Eq(Bool, f(a: b), true)"), r#"{"name":null,"text":"f(a: b)"}"#);
        assert_eq!(f("vec.len_lo: Eq(i64, a, b)"), r#"{"name":"vec.len_lo","text":"Eq(i64, a, b)"}"#);
        assert_eq!(plain("Eq(Bool, a, false)"), "Eq(Bool, a, false)");
    }
}
