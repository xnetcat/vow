//! The files that `vow doc` writes: a page for each module and one that lists them, a style sheet, and the names for the search. Nothing is loaded
//! from elsewhere, and the pages work from a disk.

use vow_lsp::outline::Kind;

use super::comment::{first_sentence, html as text, to_html};
use super::{Doc, Entry, Module, Piece, Target};
use crate::json::Json;

fn anchor(doc: &Doc, (m, e): Target, extension: &str) -> String {
    format!("{}.{extension}#{}", address(&doc.modules[m].name), address(&doc.modules[m].entries[e].name))
}

/// A name in an address: what has a meaning there is written as its bytes.
fn address(name: &str) -> String {
    let plain = |b: u8| b.is_ascii_alphanumeric() || b"._-".contains(&b);
    name.bytes().map(|b| if plain(b) { char::from(b).to_string() } else { format!("%{b:02X}") }).collect()
}

/// The module where a comment stands says what a name without one means.
fn find(doc: &Doc, module: &Module, name: &str) -> Option<Target> {
    doc.places.get(name).or_else(|| doc.places.get(&format!("{}.{name}", module.name))).copied()
}

fn page(doc: &Doc, title: &str, here: Option<usize>, main: &str) -> String {
    let item = |(i, m): (usize, &Module)| {
        let current = if here == Some(i) { " aria-current=\"page\"" } else { "" };
        format!("<li><a href=\"{}.html\"{current}>{}</a></li>\n", address(&m.name), text(&m.name))
    };
    let modules: String = doc.modules.iter().enumerate().map(item).collect();
    format!(
        "<!doctype html>\n<html lang=\"en\">\n<meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n\
         <title>{title}</title>\n<link rel=\"stylesheet\" href=\"style.css\">\n\
         <nav>\n<a class=\"home\" href=\"index.html\">{home}</a>\n\
         <input id=\"find\" type=\"search\" placeholder=\"Find a declaration\" aria-label=\"Find a declaration\" autocomplete=\"off\">\n\
         <ul id=\"found\" hidden></ul>\n<ul id=\"modules\">\n{modules}</ul>\n</nav>\n<main>\n{main}</main>\n\
         <script src=\"names.js\"></script>\n<script src=\"find.js\"></script>\n</html>\n",
        title = text(title),
        home = text(&doc.title),
    )
}

fn signature(doc: &Doc, pieces: &[Piece]) -> String {
    let piece = |p: &Piece| match p.to {
        Some(to) => format!("<a href=\"{}\">{}</a>", text(&anchor(doc, to, "html")), text(&p.text)),
        None => text(&p.text),
    };
    pieces.iter().map(piece).collect()
}

/// What follows the arrow, for a list of laws: what is proved, and under which conditions.
fn statement(doc: &Doc, e: &Entry) -> String {
    let mut pieces: Vec<Piece> = Vec::new();
    let mut depth = 0i32;
    let mut on = false;
    for p in &e.signature {
        if on {
            pieces.push(Piece { text: p.text.clone(), to: p.to });
            continue;
        }
        let bytes = p.text.as_bytes();
        for (i, b) in bytes.iter().enumerate() {
            match b {
                b'(' => depth += 1,
                b')' => depth -= 1,
                b'-' if depth == 0 && bytes.get(i + 1) == Some(&b'>') => {
                    on = true;
                    pieces.push(Piece { text: p.text[i + 2..].trim_start().to_string(), to: None });
                    break;
                }
                _ => {}
            }
        }
    }
    // In one line.
    for p in &mut pieces {
        let (before, after) = (p.text.starts_with(char::is_whitespace), p.text.ends_with(char::is_whitespace));
        let words = p.text.split_whitespace().collect::<Vec<_>>().join(" ");
        p.text = match words.is_empty() {
            true => " ".into(),
            false => format!("{}{words}{}", if before { " " } else { "" }, if after { " " } else { "" }),
        };
    }
    signature(doc, &pieces)
}

fn entry(doc: &Doc, m: &Module, e: &Entry) -> String {
    let link = |name: &str| find(doc, m, name).map(|t| anchor(doc, t, "html")).filter(|_| name != e.name);
    let kind = if e.law { "law" } else { e.kind.keyword() };
    let mut out = format!(
        "<section id=\"{id}\" class=\"{kind}\">\n<h3><a href=\"#{to}\">{name}</a></h3>\n<pre><code>{}</code></pre>\n{}",
        signature(doc, &e.signature),
        to_html(&e.comment, &link),
        id = text(&e.name),
        to = address(&e.name),
        name = text(&e.name),
    );
    if !e.derived.is_empty() {
        let one = |(_, s): &(String, String)| format!("<li><code>{}</code></li>\n", text(s));
        out += &format!(
            "<details>\n<summary>{} from <code>derive</code></summary>\n<ul>\n{}</ul>\n</details>\n",
            if e.derived.len() == 1 { "1 function".to_string() } else { format!("{} functions", e.derived.len()) },
            e.derived.iter().map(one).collect::<String>()
        );
    }
    if !e.laws.is_empty() {
        let one = |t: &Target| {
            let law = doc.entry(*t);
            format!(
                "<li><a href=\"{}\">{}</a> <code>{}</code></li>\n",
                text(&anchor(doc, *t, "html")),
                text(&law.name),
                statement(doc, law)
            )
        };
        // A long list would hide what comes next.
        let open = if e.laws.len() <= 4 { " open" } else { "" };
        let title = if e.laws.len() == 1 { "Proved about it".to_string() } else { format!("Proved about it: {} laws", e.laws.len()) };
        out += &format!(
            "<details class=\"proved\"{open}>\n<summary>{title}</summary>\n<ul>\n{}</ul>\n</details>\n",
            e.laws.iter().map(one).collect::<String>()
        );
    }
    if !e.reaches.is_empty() {
        out += &format!("<p class=\"note\">Reaches: {}.</p>\n", text(&e.reaches.join(", ")));
    }
    if !e.built_in.is_empty() {
        let all: Vec<String> = e.built_in.iter().map(|a| format!("<code>{}</code>", text(a))).collect();
        out += &format!("<p class=\"note\">Rests on laws of what is built in: {}.</p>\n", all.join(", "));
    }
    if !e.axioms.is_empty() {
        out += &format!(
            "<p class=\"note assumed\">Assumes without a proof: {}.</p>\n",
            e.axioms.iter().map(|a| format!("<code>{}</code>", text(a))).collect::<Vec<_>>().join(", ")
        );
    }
    out + &format!("<p class=\"place\">{}:{}</p>\n</section>\n", text(&m.file), e.line)
}

/// The declarations of a module in the groups of its table: the title, and whether one belongs there.
type Group = (&'static str, fn(&Entry) -> bool);
const GROUPS: [Group; 7] = [
    ("Types", |e| e.kind == Kind::Type),
    ("Services", |e| e.kind == Kind::Service),
    ("Interfaces", |e| e.kind == Kind::Interface),
    ("Constants", |e| !e.law && e.kind == Kind::Const),
    ("Functions", |e| !e.law && matches!(e.kind, Kind::Fn | Kind::Proc)),
    ("Laws", |e| e.law),
    ("Assumed", |e| e.kind == Kind::Axiom),
];

fn module(doc: &Doc, i: usize) -> String {
    let m = &doc.modules[i];
    let link = |name: &str| find(doc, m, name).map(|t| anchor(doc, t, "html"));
    let mut main = format!("<h1>{}</h1>\n<p class=\"place\">{}</p>\n{}", text(&m.name), text(&m.file), to_html(&m.comment, &link));
    let mut table = String::new();
    for (title, of) in GROUPS {
        let names: Vec<String> =
            m.entries.iter().filter(|e| of(e)).map(|e| format!("<a href=\"#{}\">{}</a>", address(&e.name), text(&e.name))).collect();
        if !names.is_empty() {
            table += &format!("<dt>{title}</dt>\n<dd>{}</dd>\n", names.join(" "));
        }
    }
    main += &format!("<dl class=\"table\">\n{table}</dl>\n");
    main.extend(m.entries.iter().map(|e| entry(doc, m, e)));
    page(doc, &format!("{} - {}", m.name, doc.title), Some(i), &main)
}

fn assumed(doc: &Doc) -> Vec<&str> {
    sorted(doc, |e| e.axioms.iter().map(String::as_str).chain((e.kind == Kind::Axiom).then_some(e.name.as_str())).collect())
}

/// What `of` gives for each declaration, each name once.
fn sorted<'a>(doc: &'a Doc, of: impl Fn(&'a Entry) -> Vec<&'a str>) -> Vec<&'a str> {
    let mut all: Vec<&str> = doc.modules.iter().flat_map(|m| &m.entries).flat_map(of).collect();
    all.sort_unstable();
    all.dedup();
    all
}

/// What the checkers say about all of it. `code` writes a name.
fn trust(doc: &Doc, code: impl Fn(&str) -> String) -> String {
    let all = assumed(doc);
    let axioms = match all.is_empty() {
        true => "None of it assumes anything without a proof.".to_string(),
        false => format!("Assumed without a proof: {}.", all.iter().map(|a| code(a)).collect::<Vec<_>>().join(", ")),
    };
    let examples = match doc.examples {
        0 => String::new(),
        1 => " The example in the comments was run.".into(),
        n => format!(" The {n} examples in the comments were run."),
    };
    let not_run = match doc.not_run.len() {
        0 => String::new(),
        1 => " One example that does something outside of its process was only checked.".into(),
        n => format!(" {n} examples that do something outside of their process were only checked."),
    };
    let built_in = match sorted(doc, |e| e.built_in.iter().map(String::as_str).collect()).len() {
        0 => String::new(),
        1 => " It rests on one law of what is built into the language.".into(),
        n => format!(" It rests on {n} laws of what is built into the language."),
    };
    format!("Both checkers accept every declaration here. {axioms}{built_in}{examples}{not_run}")
}

pub fn html(doc: &Doc) -> Vec<(String, String)> {
    let row = |m: &Module| {
        let link = |name: &str| find(doc, m, name).map(|t| anchor(doc, t, "html"));
        let about = to_html(&first_sentence(&m.comment), &link);
        format!("<dt><a href=\"{}.html\">{}</a></dt>\n<dd>{about}</dd>\n", address(&m.name), text(&m.name))
    };
    let main = format!(
        "<h1>{}</h1>\n<p>{}</p>\n<dl class=\"modules\">\n{}</dl>\n",
        text(&doc.title),
        trust(doc, |a| format!("<code>{}</code>", text(a))),
        doc.modules.iter().map(row).collect::<String>()
    );
    let mut out = vec![("index.html".to_string(), page(doc, &doc.title, None, &main))];
    out.extend(doc.modules.iter().enumerate().map(|(i, m)| (format!("{}.html", m.name), module(doc, i))));
    let mut names = Vec::new();
    for (m, module) in doc.modules.iter().enumerate() {
        for (e, entry) in module.entries.iter().enumerate() {
            let kind = if entry.law { "law" } else { entry.kind.keyword() };
            let row = [entry.name.clone(), kind.to_string(), anchor(doc, (m, e), "html"), first_sentence(&entry.comment)];
            names.push(Json::Arr(row.into_iter().map(Json::Str).collect()));
        }
    }
    out.push(("names.js".into(), format!("const NAMES = {};\n", Json::Arr(names).encode())));
    out.push(("find.js".into(), include_str!("find.js").into()));
    out.push(("style.css".into(), include_str!("style.css").into()));
    out
}

/// Text in a line of Markdown.
fn plain(s: &str) -> String {
    s.replace('\\', "\\\\").replace('*', "\\*").replace('_', "\\_").replace('<', "\\<").replace('[', "\\[")
}

pub fn markdown(doc: &Doc) -> Vec<(String, String)> {
    let mut index = format!("# {}\n\n{}\n\n", plain(&doc.title), trust(doc, |a| format!("`{a}`")));
    let mut out = Vec::new();
    for m in &doc.modules {
        let about = first_sentence(&m.comment);
        index += &format!("- [{}]({}.md){}{about}\n", plain(&m.name), address(&m.name), if about.is_empty() { "" } else { ": " });
        let mut page = format!("# {}\n\n`{}`\n\n", plain(&m.name), m.file);
        if !m.comment.is_empty() {
            page += &format!("{}\n\n", m.comment);
        }
        for e in &m.entries {
            let code: String = e.signature.iter().map(|p| p.text.as_str()).collect();
            page += &format!("<a id=\"{}\"></a>\n## {}\n\n```vow\n{code}\n```\n\n", text(&e.name), plain(&e.name));
            if !e.comment.is_empty() {
                page += &format!("{}\n\n", e.comment);
            }
            if !e.derived.is_empty() {
                page += &format!("From `derive`:\n\n{}\n", e.derived.iter().map(|(_, s)| format!("- `{s}`\n")).collect::<String>());
            }
            if !e.laws.is_empty() {
                let one = |t: &Target| format!("- [{}]({})\n", plain(&doc.entry(*t).name), anchor(doc, *t, "md"));
                page += &format!("Proved about it:\n\n{}\n", e.laws.iter().map(one).collect::<String>());
            }
            if !e.reaches.is_empty() {
                page += &format!("Reaches: {}.\n\n", e.reaches.join(", "));
            }
            if !e.built_in.is_empty() {
                let all: Vec<String> = e.built_in.iter().map(|a| format!("`{a}`")).collect();
                page += &format!("Rests on laws of what is built in: {}.\n\n", all.join(", "));
            }
            if !e.axioms.is_empty() {
                page +=
                    &format!("Assumes without a proof: {}.\n\n", e.axioms.iter().map(|a| format!("`{a}`")).collect::<Vec<_>>().join(", "));
            }
        }
        out.push((format!("{}.md", m.name), page.trim_end().to_string() + "\n"));
    }
    out.insert(0, ("index.md".into(), index));
    out
}
