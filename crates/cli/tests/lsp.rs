//! `vow lsp`, spoken to as an editor does.
// Not on Windows: this makes symbolic links.
#![cfg(unix)]

#[path = "lsp/client.rs"]
mod client;
#[path = "../../lsp/tests/support/mod.rs"]
mod support;

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use client::{string, Client, ALL};
use support::{at_once, directory, edit, fresh, is_front, repository, Random, Said};
use vow_lsp::json::Value;
use vow_lsp::names::{derived, Names, SiteKind, Use, UseKind};
use vow_lsp::text::Encoding;

const INTERNAL: i64 = -32603;

/// The files with programs under `dirs` of the repository, those with errors left out.
fn files(dirs: &[&str]) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut dirs: Vec<PathBuf> = dirs.iter().map(|d| repository().join(d)).collect();
    while let Some(dir) = dirs.pop() {
        for e in std::fs::read_dir(dir).expect("a directory") {
            let path = e.expect("an entry").path();
            if path.is_dir() && !path.ends_with("rejected") {
                dirs.push(path);
            } else if path.extension().is_some_and(|x| x == "vow") {
                out.push(path);
            }
        }
    }
    out.sort();
    out
}

/// Diagnostics of the server as `fresh` returns them.
fn said(client: &Client, path: &Path, text: &str, all: &[Value]) -> Vec<Said> {
    let one = |d: &Value| {
        let range = client.bytes(text, d.get("range"));
        Said {
            path: path.to_path_buf(),
            code: d.get("code").as_str().expect("a code").into(),
            range: (range.start as u32, range.end as u32),
            message: d.at(&["data", "message"]).as_str().expect("a message").into(),
            notes: d.at(&["data", "notes"]).items().iter().map(|n| n.as_str().expect("a note").into()).collect(),
        }
    };
    all.iter().map(one).collect()
}

/// What `vow check` shows of the diagnostics of `path`: long texts are cut, and positions in notes
/// are lines and columns.
fn shown(text: &str, path: &Path, all: Vec<Said>) -> Vec<Said> {
    let own = all.into_iter().filter(|d| d.path == path);
    let shown = own.map(|d| {
        let diag = vow_core::Diag { notes: d.notes, ..vow_core::Diag::new("", vow_core::Span::NONE, d.message) };
        Said { message: vow_cli::render::bounded(diag.message.clone()), notes: vow_cli::render::notes_in(&diag, Some(text)), ..d }
    });
    let mut out: Vec<Said> = Vec::new();
    // The client is told once what is said twice.
    for d in shown {
        if !out.contains(&d) {
            out.push(d);
        }
    }
    out
}

/// Every request at many places of every file: each is answered, none with an internal error,
/// and the answers fit the text.
#[test]
fn every_request_on_every_file() {
    let all = files(&["std", "examples"]);
    assert!(all.len() > 60);
    let primitives = vow_kernel::Env::primitives();
    let parts: Vec<Vec<PathBuf>> = (0..4).map(|i| all.iter().skip(i).step_by(4).cloned().collect()).collect();
    // The four servers share what is checked, as those of several windows do. Made once: it removes what is there.
    let cache = directory("everything");
    at_once(&parts, |n, part| {
        let mut c = Client::start(&repository().join("examples"), ALL, &[("VOW_CACHE_DIR", cache.to_str().expect("a path"))]);
        let mut r = Random::new(n as u64 + 1);
        for path in part {
            let text = std::fs::read_to_string(path).expect("a file");
            let uri = c.open(path, &text);
            let clean = c.diagnostics(&uri).is_empty();
            let what = |method: &str, at: usize| format!("{method} at {at} of {}", path.display());

            let symbols = c.request("textDocument/documentSymbol", &c.about(&uri, "")).expect("symbols");
            let names = Names::of(text.as_str().into());
            assert_eq!(symbols.items().len(), names.items.len());
            for s in symbols.items() {
                let (whole, own) = (c.bytes(&text, s.get("range")), c.bytes(&text, s.get("selectionRange")));
                assert!(whole.start <= own.start && own.end <= whole.end);
                assert_eq!(s.get("name").as_str(), Some(&text[own]));
                for child in s.get("children").items() {
                    let (name, there) = (child.get("name").as_str().expect("a name"), &text[c.bytes(&text, child.get("selectionRange"))]);
                    // A function that `derive` writes is where its word is.
                    let is_derived = child.get("detail").as_str() == Some("derive");
                    assert!(if is_derived { derived(there).iter().any(|f| f.0 == name) } else { name == there }, "{name}: {there}");
                }
            }
            let tokens = c.request("textDocument/semanticTokens/full", &c.about(&uri, "")).expect("tokens");
            assert_eq!(tokens.get("data").items().len() % 5, 0);
            assert!(tokens.get("data").items().len() >= names.uses.len() * 5 / 2);
            let range = format!(r#","range":{}"#, c.range(&text, &(0..text.len() / 2)));
            let half = c.request("textDocument/semanticTokens/range", &c.about(&uri, &range)).expect("tokens");
            assert!(tokens.get("data").items().starts_with(half.get("data").items()));
            let options = r#","options":{"tabSize":2,"insertSpaces":true}"#;
            let edits = c.request("textDocument/formatting", &c.about(&uri, options)).expect("a formatted text");
            let mut formatted = text.clone();
            for e in edits.items() {
                formatted.replace_range(c.bytes(&text, e.get("range")), e.get("newText").as_str().expect("a text"));
            }
            assert!(
                formatted == vow_cli::fmt::format_file(&path.to_string_lossy(), &text).expect("a formatted text"),
                "{}",
                path.display()
            );

            // Names, and any places.
            let mut places: Vec<(usize, bool)> = (0..6).map(|_| (r.below(text.len() + 1), false)).collect();
            if !names.uses.is_empty() {
                places.extend((0..8).map(|_| (r.pick(&names.uses).at().start, true)));
            }
            for (at, is_name) in places {
                if !text.is_char_boundary(at) {
                    continue;
                }
                let hover = c.request("textDocument/hover", &c.at(&uri, at, "")).unwrap_or_else(|e| panic!("{e:?}: {}", what("hover", at)));
                let definition = c
                    .request("textDocument/definition", &c.at(&uri, at, ""))
                    .unwrap_or_else(|e| panic!("{e:?}: {}", what("definition", at)));
                let u = names.use_at(at).map(|(u, _)| u);
                // Nothing declares these in a file.
                let special = u.is_some_and(|u| ["Eq", "refl", "Eq.elim"].contains(&&*u.path));
                if is_name && clean && !special {
                    assert!(!hover.is_null(), "{}: {:?}", what("hover", at), u);
                    // Nor `m` of `provide S = m`, whose operations are.
                    let module =
                        |u: &Use| matches!(u.kind, UseKind::Path { variable: None }) && names.provided.iter().any(|p| p.1 == u.path);
                    // Nor `c.int` and the like.
                    let own = u.is_some_and(|u| primitives.iter().any(|p| p.0 == u.path) || module(u) || names.c_word(u).is_some());
                    assert_eq!(definition.items().len(), usize::from(!own), "{}: {:?}", what("definition", at), u);
                    // The file is there, and has the name there.
                    for place in definition.items() {
                        let file = vow_lsp::server::path_of(place.get("uri").as_str().expect("a URI")).expect("a path");
                        let there = std::fs::read_to_string(&file)
                            .unwrap_or_else(|e| panic!("{}: {e}: {}", file.display(), what("definition", at)));
                        let found = &there[c.bytes(&there, place.get("range"))];
                        let last = |n: &str| n.rsplit('.').next().map(str::to_string);
                        let written = u.map(|u| u.path.trim_end_matches(".unfold").to_string()).unwrap_or_default();
                        let part =
                            written.split('.').any(|p| Some(p.to_string()) == last(found) || derived(found).iter().any(|f| f.0 == p));
                        // `print(x)` goes to the function that writes the text of `x`.
                        let part = part || (["print", "print_line"].contains(&&*written) && found.contains(".print"));
                        // The results of a function of C are declared with it.
                        let part =
                            part || (written == vow_syntax::GOT && names.sites.iter().any(|s| s.name == *found && names.is_c(s.item)));
                        // `self` in the condition of a type is a value of the type.
                        let part = part || names.itself(at).is_some_and(|(_, t)| t.name == *found);
                        // What a `derive` of the program made is at the word that made it.
                        let word = c.bytes(&there, place.get("range"));
                        let part = part || Names::of(there.as_str().into()).clauses.iter().any(|c| c.words.iter().any(|w| w.1 == word));
                        assert!(part, "`{found}` in {}: {}: {u:?}", file.display(), what("definition", at));
                    }
                }
                for (method, more) in [
                    ("textDocument/completion", ""),
                    ("textDocument/signatureHelp", ""),
                    ("textDocument/references", r#","context":{"includeDeclaration":true}"#),
                    ("textDocument/prepareRename", ""),
                    ("textDocument/codeAction", ""),
                ] {
                    if method.ends_with("references") && r.below(4) > 0 {
                        continue;
                    }
                    let params = if method.ends_with("codeAction") {
                        c.about(&uri, &format!(r#","range":{},"context":{{"diagnostics":[]}}"#, c.range(&text, &(at..at))))
                    } else {
                        c.at(&uri, at, more)
                    };
                    match c.request(method, &params) {
                        Ok(_) => {}
                        // Not everything can be renamed.
                        Err((-32803, _)) if method.ends_with("prepareRename") => {}
                        Err(e) => panic!("{e:?}: {}", what(method, at)),
                    }
                }
            }
            let part = format!(r#","range":{}"#, c.range(&text, &(0..text.len())));
            for method in ["textDocument/inlayHint", "textDocument/codeLens"] {
                assert!(c.request(method, &c.about(&uri, &part)).is_ok(), "{method} in {}", path.display());
            }
            c.close(&uri);
        }
        c.shut_down();
    });
}

/// Whatever is typed, in whatever encoding: the server has the text that the client has, and says
/// what a fresh `vow check` says.
#[test]
fn edits_leave_what_vow_check_says() {
    let jobs = [
        ("examples/tree.vow", "utf-16", 3),
        ("examples/strings.vow", "utf-8", 4),
        ("examples/turnstile.vow", "utf-32", 5),
        ("std/list.vow", "utf-16", 6),
    ];
    at_once(&jobs, |_, (name, encoding, seed)| {
        let path = repository().join(name);
        let mut start = std::fs::read_to_string(&path).expect("a file");
        // Something that takes more than one byte, or unit, in every line.
        start = start.replacen("// ", "// é𝕏ß ", 12);
        // An edited copy of a file of the library has an error, unless its names are its own.
        start = start.replace("list.", "rows.");
        let capabilities = format!(r#"{{"general":{{"positionEncodings":["{encoding}"]}}}}"#);
        let mut c = Client::start(&repository(), &capabilities, &[]);
        assert_eq!(c.encoding.name(), *encoding);
        let uri = c.open(&path, &start);
        let mut r = Random::new(*seed);
        let mut open = HashMap::new();
        let mut checked = 0;
        // A new version of the same text has diagnostics too.
        assert!(c.diagnostics(&uri).is_empty());
        c.set(&uri, &start);
        assert!(c.diagnostics(&uri).is_empty());
        for step in 0..60 {
            let text = c.texts[&uri].0.clone();
            if r.below(4) == 0 {
                c.set(&uri, &start);
            } else {
                // Several at once, each on the text that the ones before it made.
                let mut now = text;
                let mut edits = Vec::new();
                for _ in 0..1 + r.below(3) {
                    let e = edit(&now, &mut r);
                    now = e.apply(&now);
                    edits.push((e.range, e.text));
                }
                let edits: Vec<_> = edits.iter().map(|(r, t)| (r.clone(), t.as_str())).collect();
                c.change(&uri, &edits);
                assert_eq!(c.texts[&uri].0, now);
            }
            // What a request finds out on its way is told all the same.
            let now = c.texts[&uri].0.clone();
            let at = (0..=r.below(now.len() + 1)).rev().find(|a| now.is_char_boundary(*a)).unwrap_or(0);
            match r.below(7) {
                6 => c.request("textDocument/inlayHint", &c.about(&uri, &format!(r#","range":{}"#, c.range(&now, &(0..now.len()))))).ok(),
                0 => c.request("textDocument/hover", &c.at(&uri, at, "")).ok(),
                1 => c.request("textDocument/completion", &c.at(&uri, at, "")).ok(),
                2 => c.request("textDocument/references", &c.at(&uri, at, "")).ok(),
                3 => c.request("textDocument/codeAction", &c.about(&uri, &format!(r#","range":{}"#, c.range(&now, &(at..at))))).ok(),
                _ => None,
            };
            if r.below(2) == 0 {
                continue;
            }
            let ours = c.diagnostics(&uri);
            let text = c.texts[&uri].0.clone();
            open.insert(path.clone(), text.clone());
            let ours = said(&c, &path, &text, &ours);
            let all = fresh(&path, &path.to_string_lossy(), &open, false);
            let theirs = shown(&text, &path, all);
            if theirs.iter().any(|d| is_front(&d.code)) {
                assert!(theirs.iter().all(|d| ours.contains(d)), "{name}, step {step}\n{ours:#?}\n{theirs:#?}\n{text}");
                let more = ours.iter().filter(|d| !theirs.contains(d));
                assert!(more.into_iter().all(|d| !is_front(&d.code) || d.code.starts_with("E0")), "{name}, step {step}\n{ours:#?}\n{text}");
            } else {
                assert_eq!(ours, theirs, "{name}, step {step}\n{text}");
                checked += 1;
            }
        }
        assert!(checked >= 5, "{name}: {checked}");
        c.shut_down();
    });
}

/// A file that ends at any byte, and the same without that byte.
#[test]
fn broken_input_at_every_byte() {
    let start = std::fs::read_to_string(repository().join("examples/turnstile.vow")).expect("a file");
    let path = repository().join("examples/turnstile.vow");
    let parts: Vec<usize> = (0..4).collect();
    at_once(&parts, |_, part| {
        let mut c = Client::start(&directory(&format!("broken{part}")), ALL, &[]);
        let uri = c.open(&path, &start);
        let mut r = Random::new(*part as u64);
        let mut last = Vec::new();
        for at in (*part..start.len()).step_by(4).filter(|a| start.is_char_boundary(*a)) {
            let next = at + start[at..].chars().next().map_or(0, char::len_utf8);
            let text = if r.below(2) == 0 { start[..at].to_string() } else { format!("{}{}", &start[..at], &start[next..]) };
            c.set(&uri, &text);
            for method in ["hover", "completion", "signatureHelp", "definition"] {
                let near = at.saturating_sub(r.below(3));
                let near = (0..=near).rev().find(|n| text.is_char_boundary(*n)).unwrap_or(0);
                last.push(c.ask(&format!("textDocument/{method}"), &c.at(&uri, near, "")));
            }
            for method in ["documentSymbol", "semanticTokens/full"] {
                last.push(c.ask(&format!("textDocument/{method}"), &c.about(&uri, "")));
            }
            for id in last.drain(..) {
                if let Err((code, message)) = c.answer(id) {
                    assert_ne!(code, INTERNAL, "{message} at {at}\n{text}");
                }
            }
        }
        c.set(&uri, &start);
        assert!(c.diagnostics(&uri).is_empty());
        c.shut_down();
    });
}

fn pick<'v>(all: &'v Value, name: &str) -> &'v Value {
    all.items().iter().find(|i| i.get("label").as_str() == Some(name)).unwrap_or_else(|| panic!("no {name} in {all:?}"))
}

/// The text with `|` taken out, and where it was.
fn cursor(text: &str) -> (String, usize) {
    let at = text.find('|').expect("a cursor");
    (format!("{}{}", &text[..at], &text[at + 1..]), at)
}

const SHAPES: &str = "import \"std/list.vow\";

// A point.
type geo.Point { at(x: i64, y: i64) }

type Shape { dot(p: geo.Point), line(from: geo.Point, to: geo.Point), none }

// How far to the right, for a dot.
fn geo.right(p: geo.Point) -> i64 { p.x }

fn len(n: i64) -> i64 decreases n { if 0 < n { 1 + len(n - 1) } else { 0 } }

fn len_nonneg(n: i64) -> Eq(Bool, 0 <= len(n), true) decreases n { ? }

fn first(s: Shape) -> i64 {
  match s {
    dot(p) => geo.right(p),
    line(from, to) => from.x + to.y,
    none => 0,
  }
}
";

/// A group, whose procs are declared together, and types with functions that no file has.
const FORMS: &str = "// A place.
type Point { point(x: i64, y: i64) } derive (eq, cmp, show)

type Chain : Own { end, more(at: Point, next: Chain) } derive (free, clone)

type Out { out(value: i64, done: Bool) }

rec {
  // The even ones.
  proc even(n: i64) -> Out { if n == 0 { Out.out(0, true) } else { let o = odd(n - 1); Out.out(o.value, o.done) } }

  proc odd(m: i64) -> Out { if m == 0 { Out.out(1, false) } else { even(m - 1) } }
}

fn same(p: Point) -> Bool { Point.eq(p, Point.point(1, 2)) }

proc last(c: Chain) -> i64 { let o = even(3); Chain.free(c); o.value }
";

/// The members of a group have symbols, places and types of their own, and are checked together.
#[test]
fn groups() {
    let dir = directory("groups");
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&dir.join("a.vow"), FORMS);
    assert_eq!(c.diagnostics(&uri), []);
    let hover = |c: &mut Client, at: usize| {
        let found = c.request("textDocument/hover", &c.at(&uri, at, "")).expect("an answer");
        found.at(&["contents", "value"]).as_str().unwrap_or_default().to_string()
    };
    let at = |word: &str| FORMS.find(word).expect("the word");
    // A later member from an earlier one, an earlier one from outside, and what is inside.
    assert!(hover(&mut c, at("odd(n - 1)")).contains("proc odd(m: i64) -> Out"));
    let even = hover(&mut c, at("even(3)"));
    assert!(even.contains("proc even(n: i64) -> Out") && even.contains("The even ones."), "{even}");
    assert!(hover(&mut c, at("o.value, o.done")).contains("o: Out"));
    assert!(hover(&mut c, at("m - 1")).contains("m: i64"));
    let places = |c: &mut Client, method: &str, at: usize, more: &str| -> Vec<usize> {
        let found = c.request(method, &c.at(&uri, at, more)).expect("an answer");
        found.items().iter().map(|p| c.bytes(FORMS, p.get("range")).start).collect()
    };
    assert_eq!(places(&mut c, "textDocument/definition", at("odd(n - 1)"), ""), [at("odd(m: i64)")]);
    let all = r#","context":{"includeDeclaration":true}"#;
    assert_eq!(places(&mut c, "textDocument/references", at("even(3)"), all), [at("even(n: i64)"), at("even(m - 1)"), at("even(3)")]);
    let symbols = c.request("textDocument/documentSymbol", &c.about(&uri, "")).expect("an answer");
    let names: Vec<&str> = symbols.items().iter().filter_map(|s| s.get("name").as_str()).collect();
    assert_eq!(names, ["Point", "Chain", "Out", "even", "odd", "same", "last"]);
    // A change in one member is seen by the others.
    let text = FORMS.replace("odd(m: i64)", "odd(m: Bool)");
    c.set(&uri, &text);
    let said: Vec<usize> = c.diagnostics(&uri).iter().map(|d| c.bytes(&text, d.get("range")).start).collect();
    assert!(said.contains(&text.find("n - 1").expect("the call")), "{said:?}");
    // While one member is written, the others are there with their signatures.
    let mut labels = |from: &str, to: &str| {
        assert_eq!(FORMS.matches(from).count(), 1);
        let (text, at) = cursor(&FORMS.replace(from, to));
        c.set(&uri, &text);
        let found = c.request("textDocument/completion", &c.at(&uri, at, "")).expect("an answer");
        found.get("items").items().iter().map(|i| i.get("label").as_str().expect("a label").to_string()).collect::<Vec<_>>()
    };
    assert_eq!(labels("Out.out(o.value, o.done)", "o.|"), ["value", "done"]);
    assert_eq!(labels("Out.out(o.value, o.done) } }", "o.|\n"), ["value", "done"]);
    assert_eq!(labels("odd(n - 1);", "od| ;"), ["odd"]);
    // A measure with braces belongs to the signature.
    let long = "fn odd(m: i64) -> Out decreases if m < 0 { 0 } else { m }";
    let text = format!(
        "type Out {{ out(value: i64, done: Bool) }}\nrec {{\n  fn even(n: i64) -> Out decreases if n < 0 {{ 0 }} else {{ n }} {{ \
         if n <= 0 {{ Out.out(0, true) }} else {{ let o = odd(n - 1); Out.out(o.value, o.done) }} }}\n  \
         {long} {{ if m <= 0 {{ Out.out(1, false) }} else {{ even(m - 1) }} }}\n}}\n"
    );
    c.set(&uri, &text);
    assert_eq!(c.diagnostics(&uri), []);
    for (word, want) in [("odd(n - 1)", long), ("m: i64", "m: i64"), ("n: i64", "n: i64"), ("m }", "m: i64")] {
        let found = c.request("textDocument/hover", &c.at(&uri, text.find(word).expect("the word"), "")).expect("an answer");
        let found = found.at(&["contents", "value"]).as_str().unwrap_or_default();
        assert!(found.contains(want), "{word}: {found}");
    }
    for (from, to) in [("Out.out(o.value, o.done)", "o.|"), ("Out.out(o.value, o.done) } }", "o.|\n")] {
        let (text, at) = cursor(&text.replace(from, to));
        c.set(&uri, &text);
        let found = c.request("textDocument/completion", &c.at(&uri, at, "")).expect("an answer");
        let labels: Vec<_> = found.get("items").items().iter().map(|i| i.get("label").as_str().expect("a label")).collect();
        assert_eq!(labels, ["value", "done"]);
    }
    c.shut_down();
}

/// Services with their operations, needed and given in both ways.
const SERVICES: &str = "import \"std/time.vow\";

type Found(T: Own) : Own { none, some(x: T) }

// Where things are kept.
service app.Store(T: Own) { get(ref key: Str) -> Found(T), put(key: Str, value: T) -> Unit }

service Clock { now() -> i64 = time.now, sleep(ns: i64) -> io.Done = time.sleep }

// How long it takes.
proc pause(n: i64) -> i64 needs Clock {
  let needs = Clock.now();
  Clock.sleep(n);
  Clock.now() - needs
}

proc keep(service: Str) -> i64 needs app.Store(Str), Clock { app.Store.put(\"a\", service); pause(1) }

proc still.now(ref at: Str) -> i64 { Str.len(at) }

proc still.sleep(ref at: Str, ns: i64) -> io.Done { io.Done.ok }

proc test.keep() -> Bool {
  let at = Str.concat(\"a\", \"b\");
  let n = provide Clock = still(at), app.Store(Str) {
    get(key) => Found.none(Str),
    put(key, value) => { Str.drop(key); Str.drop(value); },
  } { keep(\"x\") };
  Str.drop(at);
  n + provide Clock { now() => 1, sleep(ns) => { ns; io.Done.ok } } { pause(1) } == 0
}
";

/// `self` in the condition of a type: its type, what it stands for, and where that is declared. Elsewhere it is a name like others.
#[test]
fn the_value_of_a_condition() {
    let text = "type Small = i64 where 0 <= self && self < 10;\n\ntype Name(n: i64) : Own = Str where Str.len(self) <= n\n\n\
                type app.Pair { of(self: i64, b: i64) where self < b }\n\nproc main() {}\n";
    let dir = directory("itself");
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&dir.join("a.vow"), text);
    assert_eq!(c.diagnostics(&uri), []);
    for (word, ty, of) in [("self && self", "self: i64", "Small"), ("self < 10", "self: i64", "Small"), ("self) <=", "self: Str", "Name")] {
        let at = text.find(word).expect("the word");
        for at in [at, at + 2, at + 4] {
            let hover = c.request("textDocument/hover", &c.at(&uri, at, "")).expect("an answer");
            let hover = hover.at(&["contents", "value"]).as_str().unwrap_or_default().to_string();
            assert!(hover.contains(ty) && hover.contains(&format!("the condition of `{of}`")), "{word}: {hover}");
            let place = c.request("textDocument/definition", &c.at(&uri, at, "")).expect("an answer");
            let places: Vec<&str> = place.items().iter().map(|p| &text[c.bytes(text, p.get("range"))]).collect();
            assert_eq!(places, [of], "{word}");
        }
    }
    let field = c.request("textDocument/hover", &c.at(&uri, text.find("self < b").expect("the word"), "")).expect("an answer");
    let field = field.at(&["contents", "value"]).as_str().unwrap_or_default().to_string();
    assert!(field.contains("self: i64") && !field.contains("condition"), "{field}");
}

/// A service is a declaration, and its operations are members of it, wherever they are named.
#[test]
fn services() {
    let dir = directory("services");
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&dir.join("a.vow"), SERVICES);
    assert_eq!(c.diagnostics(&uri), []);
    let at = |word: &str| {
        assert_eq!(SERVICES.matches(word).count(), 1, "{word}");
        SERVICES.find(word).expect("the word")
    };
    let hover = |c: &mut Client, at: usize| {
        let found = c.request("textDocument/hover", &c.at(&uri, at, "")).expect("an answer");
        found.at(&["contents", "value"]).as_str().unwrap_or_default().to_string()
    };
    // What a call of an operation is, what a service has, and what a proc needs.
    assert!(hover(&mut c, at("put(\"a\"")).contains("app.Store.put(key: Str, value: T) -> Unit"));
    let needed = hover(&mut c, at("Clock { app"));
    assert!(needed.contains("service Clock { now() -> i64 = time.now, sleep(ns: i64) -> io.Done = time.sleep }"), "{needed}");
    assert!(hover(&mut c, at("Store(Str) {")).contains("Where things are kept."));
    let pause = hover(&mut c, at("pause(1) }\n"));
    assert!(pause.contains("proc pause(n: i64) -> i64 needs Clock") && pause.contains("How long it takes."), "{pause}");
    assert!(hover(&mut c, at("now() => 1")).contains("Clock.now() -> i64 = time.now"));
    assert!(hover(&mut c, at("ns; io")).contains("ns: i64"));
    // What gives the operations of a service is no declaration, but the operations are some.
    let still = hover(&mut c, at("still(at)"));
    assert!(still.contains("proc still.now(ref at: Str) -> i64\nproc still.sleep(ref at: Str, ns: i64) -> io.Done"), "{still}");
    // `needs` and `service` are names, too.
    assert!(hover(&mut c, at("needs\n")).contains("needs: i64") && hover(&mut c, at("service); pause")).contains("service: Str"));
    let places = |c: &mut Client, method: &str, at: usize, more: &str| -> Vec<usize> {
        let found = c.request(method, &c.at(&uri, at, more)).expect("an answer");
        found.items().iter().map(|p| c.bytes(SERVICES, p.get("range")).start).collect()
    };
    assert_eq!(places(&mut c, "textDocument/definition", at("sleep(n)"), ""), [at("sleep(ns: i64) -> io.Done = ")]);
    assert_eq!(places(&mut c, "textDocument/definition", at("get(key)"), ""), [at("get(ref")]);
    let all = r#","context":{"includeDeclaration":true}"#;
    let sleeps = [at("sleep(ns: i64) -> io.Done = "), at("sleep(n)"), at("sleep(ns) =>")];
    assert_eq!(places(&mut c, "textDocument/references", at("sleep(n)"), all), sleeps);
    let stores = [at("app.Store(T"), at("app.Store(Str), Clock"), at("app.Store.put"), at("app.Store(Str) {")];
    assert_eq!(places(&mut c, "textDocument/references", at("app.Store(T"), all), stores);
    // An operation below its service.
    let symbols = c.request("textDocument/documentSymbol", &c.about(&uri, "")).expect("an answer");
    let names = |s: &Value| -> Vec<String> { s.items().iter().filter_map(|s| s.get("name").as_str()).map(str::to_string).collect() };
    assert_eq!(names(&symbols), ["Found", "app.Store", "Clock", "pause", "keep", "still.now", "still.sleep", "test.keep"]);
    assert_eq!(names(symbols.items()[1].get("children")), ["get", "put"]);
    // New names, and what they change.
    let rename = |c: &mut Client, from: &str, to: &str| {
        let edit = c.request("textDocument/rename", &c.at(&uri, at(from), &format!(r#","newName":"{to}""#)))?;
        Ok::<_, (i64, String)>(c.edited(&edit)[&uri].clone())
    };
    let changed = |all: &[(&str, &str)]| all.iter().fold(SERVICES.to_string(), |t, (a, b)| t.replace(a, b));
    assert_eq!(rename(&mut c, "put(\"a\"", "set"), Ok(changed(&[("put(", "set(")])));
    assert_eq!(rename(&mut c, "app.Store(T", "Shelf"), Ok(changed(&[("app.Store", "Shelf")])));
    assert_eq!(rename(&mut c, "Clock { app", "Time"), Ok(changed(&[("Clock", "Time")])));
    assert_eq!(rename(&mut c, "ns; io", "n2"), Ok(changed(&[("sleep(ns) => { ns;", "sleep(n2) => { n2;")])));
    assert_eq!(rename(&mut c, "needs\n", "start"), Ok(changed(&[("let needs", "let start"), ("- needs\n", "- start\n")])));
    // `still` has it under the same name.
    assert_eq!(rename(&mut c, "sleep(n)", "wait"), Ok(changed(&[("sleep(", "wait(")])));
    // What can stand there.
    let mut labels = |from: &str, to: &str| {
        assert_eq!(SERVICES.matches(from).count(), 1, "{from}");
        let (text, at) = cursor(&SERVICES.replace(from, to));
        c.set(&uri, &text);
        let found = c.request("textDocument/completion", &c.at(&uri, at, "")).expect("an answer");
        found.get("items").items().iter().map(|i| i.get("label").as_str().expect("a label").to_string()).collect::<Vec<_>>()
    };
    assert_eq!(labels("Clock.sleep(n);", "Clock.|"), ["now", "sleep"]);
    assert_eq!(labels("Clock.sleep(n);", "Clock.sl| ;"), ["sleep"]);
    assert_eq!(labels("needs app.Store(Str), Clock {", "needs app.|"), ["Store"]);
    assert_eq!(labels("needs app.Store(Str), Clock {", "needs app.Store(Str), Cl| {"), ["Clock"]);
    assert_eq!(labels("sleep(ns) => { ns; io.Done.ok } }", "| }"), ["sleep"]);
    assert_eq!(labels("get(key) => Found.none(Str),", "get(key) => Found.| ,"), ["none", "some"]);
    // Nothing where a new name is written.
    assert_eq!(labels("sleep(ns: i64) -> io.Done = ", "sleep(n|: i64) -> io.Done = "), Vec::<String>::new());
    // A signature while its call is written.
    let (text, open) = cursor(&SERVICES.replace("Clock.sleep(n)", "Clock.sleep(|"));
    c.set(&uri, &text);
    let help = c.request("textDocument/signatureHelp", &c.at(&uri, open, "")).expect("an answer");
    assert_eq!(help.get("signatures").items()[0].get("label").as_str(), Some("Clock.sleep(ns: i64) -> io.Done = time.sleep"), "{help:?}");
    c.shut_down();
}

/// The functions of `derive` have no text of their own: what is known about them is at the word
/// that writes them.
#[test]
fn derived_functions() {
    let dir = directory("derived");
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&dir.join("a.vow"), FORMS);
    assert_eq!(c.diagnostics(&uri), []);
    let at = |word: &str| FORMS.find(word).expect("the word");
    let used = at("eq(p,");
    let hover = c.request("textDocument/hover", &c.at(&uri, used, "")).expect("an answer");
    let hover = hover.at(&["contents", "value"]).as_str().expect("a text");
    assert!(hover.contains("fn Point.eq(a: Point, b: Point) -> Bool") && hover.contains("Written by `derive (eq)` of `Point`."), "{hover}");
    let places = |c: &mut Client, method: &str, at: usize, more: &str| -> Vec<std::ops::Range<usize>> {
        let found = c.request(method, &c.at(&uri, at, more)).expect("an answer");
        found.items().iter().map(|p| c.bytes(FORMS, p.get("range"))).collect()
    };
    let word = at("eq, cmp");
    assert_eq!(places(&mut c, "textDocument/definition", used, ""), std::slice::from_ref(&(word..word + 2)));
    let all = r#","context":{"includeDeclaration":true}"#;
    let free = at("free, clone");
    assert_eq!(places(&mut c, "textDocument/references", at("free(c)"), all), [free..free + 4, at("free(c)")..at("free(c)") + 4]);
    assert_eq!(places(&mut c, "textDocument/references", free, all), [free..free + 4, at("free(c)")..at("free(c)") + 4]);
    // They are symbols below their type.
    let symbols = c.request("textDocument/documentSymbol", &c.about(&uri, "")).expect("an answer");
    let below: Vec<&str> = symbols.items()[1].get("children").items().iter().filter_map(|s| s.get("name").as_str()).collect();
    assert_eq!(below, ["end", "more", "free", "clone"]);
    // The words of the clause that are not there yet, and the functions of those that are.
    let mut labels = |from: &str, to: &str| {
        let (text, at) = cursor(&FORMS.replacen(from, to, 1));
        c.set(&uri, &text);
        let found = c.request("textDocument/completion", &c.at(&uri, at, "")).expect("an answer");
        found.get("items").items().iter().map(|i| i.get("label").as_str().expect("a label").to_string()).collect::<Vec<_>>()
    };
    assert_eq!(labels("(eq, cmp, show)", "(|)"), vow_syntax::DERIVE_WORDS);
    assert_eq!(labels("(eq, cmp, show)", "(eq, |, show)"), ["free", "clone", "cmp", "hash", "json", "gen", "schema"]);
    assert_eq!(labels("(eq, cmp, show)", "(eq, s|"), ["show", "schema"]);
    let functions = labels("Point.eq(p, Point.point(1, 2))", "Point.|");
    assert_eq!(functions.iter().filter(|f| ["eq", "cmp", "show", "point"].contains(&f.as_str())).count(), 4, "{functions:?}");
    assert!(!functions.iter().any(|f| f == "clone"), "{functions:?}");
    let (text, open) = cursor(&FORMS.replace("Point.eq(p, Point.point(1, 2))", "Point.eq(p, |"));
    c.set(&uri, &text);
    let help = c.request("textDocument/signatureHelp", &c.at(&uri, open, "")).expect("an answer");
    assert!(
        help.get("signatures").items()[0].get("label").as_str().is_some_and(|l| l.starts_with("fn Point.eq(a: Point, b: Point)")),
        "{help:?}"
    );
    assert_eq!(help.get("activeParameter").as_int(), Some(1));
    c.shut_down();
}

/// The same for a `derive` that the program imports: its word, what it made, and what is wrong with a type that it refuses.
#[test]
fn functions_that_a_derive_of_the_program_makes() {
    let dir = directory("made");
    let label = "import \"std/derive.vow\";\n\n// Names it.\nproc label.derive(ref d: derive.Data) -> derive.Made {\n  \
        if 1 < vec.len(d.ctors) { derive.Made.wrong(d.ctors[1].at, \"one is enough\") } else {\n    \
        derive.Made.made(\"ctor.to(text)\", $\"fn {d.name}.label() -> Str {{ \\\"{d.name}\\\" }}\\n\")\n  }\n}\n";
    std::fs::write(dir.join("label.vow"), label).expect("a file");
    let text = "import \"label.vow\";\n\ntype A { a @to(\"b\") } derive (label)\n\nfn f() -> Str { A.label() }\n";
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&dir.join("a.vow"), text);
    assert_eq!(c.diagnostics(&uri), []);
    let labels = |c: &mut Client, from: &str, to: &str| {
        // What was made is known once a text was looked at that has it.
        c.set(&uri, text);
        c.diagnostics(&uri);
        let (text, at) = cursor(&text.replacen(from, to, 1));
        c.set(&uri, &text);
        let found = c.request("textDocument/completion", &c.at(&uri, at, "")).expect("an answer");
        found.get("items").items().iter().map(|i| i.get("label").as_str().expect("a label").to_string()).collect::<Vec<_>>()
    };
    assert_eq!(labels(&mut c, "(label)", "(l|)"), ["label"]);
    assert_eq!(labels(&mut c, "A.label()", "A.|"), ["a", "label"]);
    // Each change of the type runs it again.
    let said = |c: &mut Client, from: &str, to: &str| -> Vec<String> {
        c.set(&uri, &text.replacen(from, to, 1));
        let all = c.diagnostics(&uri);
        all.iter().map(|d| format!("{} {}", d.get("code").as_str().unwrap_or(""), d.get("message").as_str().unwrap_or(""))).collect()
    };
    let refused = said(&mut c, "a @to(\"b\")", "a, b");
    assert!(refused.iter().any(|m| m.starts_with("E1088 cannot derive `label` for `A`: one is enough")), "{refused:?}");
    let refused = said(&mut c, "@to", "@is");
    assert!(refused.iter().any(|m| m.starts_with("E1089 ")), "{refused:?}");
    assert_eq!(said(&mut c, "A", "A"), Vec::<String>::new());
    c.shut_down();
}

/// A `derive` of the program makes a function with a comment, one with a longer name, and a type.
const WRITES: &str = r#"import "std/derive.vow";

// Writes sums.
proc NAME.derive(ref d: derive.Data) -> derive.Made {
  derive.Made.made("", $"""
  // Adds both.
  fn {d.name}.sum(left: i64, right: i64) -> i64 {{ left + right }}
  fn {d.name}.more.twice(n: i64) -> i64 {{ n + n }}
  type {d.name}.Pair {{ pair(first: i64, second: i64) }} derive (eq)

  """)
}
"#;

/// Uses all of that from another file.
const READS: &str = "fn f(n: i64) -> i64 { TYPE.sum(left = n, right = TYPE.more.twice(n)) }
fn g(p: TYPE.Pair) -> i64 { let q = TYPE.Pair.pair(1, p.second); if TYPE.Pair.eq(p, q) { p.first } else { 0 } }
fn h(p: TYPE.Pair) -> i64 { match p { pair(a, b) => a + b } }
proc main() { io.print_i64(f(1)) }
";

/// Asks about everything in [`READS`], which is in the open file `uri` with the text `text`. `data` is the type, and `word` the bytes
/// in the text of `host`, its file, of the `derive` that made it.
fn ask_about_what_is_made(
    c: &mut Client,
    uri: &str,
    text: &str,
    data: &str,
    (host, declares, word): (&Path, &str, std::ops::Range<usize>),
) {
    let place = |what: &str, part: &str| {
        let what = what.replace("TYPE", data);
        text.find(&what).unwrap_or_else(|| panic!("no {what}")) + what.rfind(part).expect("a part")
    };
    let name = &declares[word.clone()];
    let by = format!("Written by `derive ({name})` of `{data}`.");
    let (sum, all) = (format!("fn {data}.sum(left: i64, right: i64) -> i64"), r#","context":{"includeDeclaration":true}"#);
    for (at, says) in [
        (place("TYPE.sum(", "sum"), vec![sum.as_str(), "Adds both.", &by]),
        (place("TYPE.more.twice(n)", "twice"), vec![&format!("fn {data}.more.twice(n: i64) -> i64"), &by]),
        (place("TYPE.more.twice(n)", "more"), vec![&format!("fn {data}.more.twice(n: i64) -> i64"), &by]),
        (place("(p: TYPE.Pair", "Pair"), vec![&format!("type {data}.Pair"), &by]),
        (place("TYPE.Pair.pair(1", "pair"), vec!["pair(first: i64, second: i64)", &by]),
        (place("TYPE.Pair.eq(", "eq"), vec![&format!("fn {data}.Pair.eq("), &format!("Written by `derive (eq)` of `{data}.Pair`.")]),
        (place("left = n", "left"), vec!["left: i64"]),
        (place("right = ", "right"), vec!["right: i64"]),
        (place("p.second", "second"), vec!["second: i64"]),
        (place("{ pair(a, b)", "pair"), vec!["pair(first: i64, second: i64)", &by]),
    ] {
        let hover = c.request("textDocument/hover", &c.at(uri, at, "")).expect("an answer");
        let shown = hover.at(&["contents", "value"]).as_str().unwrap_or_default();
        assert!(says.iter().all(|s| shown.contains(s)), "{}: {shown}, not {says:?}", &text[at..]);
        // It is at the word, whatever it is.
        let found = c.request("textDocument/definition", &c.at(uri, at, "")).expect("an answer");
        assert_eq!(found.items().len(), 1, "{}: {found:?}", &text[at..]);
        let file = vow_lsp::server::path_of(found.items()[0].get("uri").as_str().expect("a URI")).expect("a path");
        assert_eq!((file.as_path(), c.bytes(declares, found.items()[0].get("range"))), (host, word.clone()), "{}", &text[at..]);
        for (method, more) in [("textDocument/prepareRename", ""), ("textDocument/rename", r#","newName":"other""#)] {
            let refused = c.request(method, &c.at(uri, at, more)).expect_err("a refusal");
            assert!(
                refused.1.contains(&format!("`derive ({name})` of `{data}` writes `")) || refused.1.contains("`derive` writes `"),
                "{refused:?}"
            );
        }
    }
    // The type in front is a name of its own.
    let hover =
        c.request("textDocument/hover", &c.at(uri, place("TYPE.sum(", "TYPE".replace("TYPE", data).as_str()), "")).expect("an answer");
    assert!(hover.at(&["contents", "value"]).as_str().is_some_and(|s| s.contains(&format!("type {data} "))), "{hover:?}");
    // Everything that uses it.
    for (at, uses) in [
        (place("TYPE.sum(", "sum"), place("TYPE.sum(", "sum")..place("TYPE.sum(", "(")),
        (place("p.second", "second"), place("p.second", "second")..place("p.second", "second") + 6),
        (place("left = n", "left"), place("left = n", "left")..place("left = n", " =")),
    ] {
        let found = c.request("textDocument/references", &c.at(uri, at, all)).expect("an answer");
        let (here, there): (Vec<_>, Vec<_>) = found.items().iter().partition(|p| p.get("uri").as_str() == Some(uri));
        assert_eq!(here.iter().map(|p| c.bytes(text, p.get("range"))).collect::<Vec<_>>(), std::slice::from_ref(&uses), "{}", &text[at..]);
        assert_eq!(there.iter().map(|p| c.bytes(declares, p.get("range"))).collect::<Vec<_>>(), std::slice::from_ref(&word));
    }
    // The type: each use of what was made for it is one of it.
    let at = place("TYPE.sum(", "TYPE".replace("TYPE", data).as_str());
    let found = c.request("textDocument/references", &c.at(uri, at, all)).expect("an answer");
    let here = found.items().iter().filter(|p| p.get("uri").as_str() == Some(uri)).count();
    assert_eq!(here, text.matches(data).count());

    let tokens = painted(c, uri, text);
    let last = |n: &str| n.rsplit('.').next().unwrap_or(n).to_string();
    let part = |n: &str, k: &str| format!("{}:{k}", last(n));
    for want in ["sum:function", "twice:function", "Pair:type", "pair:enumMember", "eq:function", "left:parameter", "second:property"] {
        assert!(
            tokens.iter().any(|t| *t == part(want.split(':').next().unwrap_or_default(), want.split(':').nth(1).unwrap_or_default())),
            "{want}: {tokens:?}"
        );
    }

    // While it is written.
    let labels = |c: &mut Client, from: &str, to: &str| {
        let (text, at) = cursor(&text.replacen(&from.replace("TYPE", data), &to.replace("TYPE", data), 1));
        c.set(uri, &text);
        let found = c.request("textDocument/completion", &c.at(uri, at, "")).expect("an answer");
        found.get("items").items().iter().map(|i| i.get("label").as_str().expect("a label").to_string()).collect::<Vec<_>>()
    };
    let there = labels(c, "TYPE.sum(left = n, right = TYPE.more.twice(n))", "TYPE.|");
    assert!(["Pair", "more", "sum"].iter().all(|l| there.iter().any(|t| t == l)), "{there:?}");
    assert_eq!(labels(c, "TYPE.sum(left = n, right = TYPE.more.twice(n))", "TYPE.more.|"), ["twice"]);
    assert_eq!(labels(c, "TYPE.Pair.pair(1, p.second)", "TYPE.Pair.|"), ["eq", "eq_true", "pair"]);
    assert_eq!(labels(c, "TYPE.Pair.pair(1, p.second)", "p.|"), ["first", "second"]);
    let (typed, at) =
        cursor(&text.replacen(&format!("{data}.sum(left = n, right = {data}.more.twice(n))"), &format!("{data}.sum(left = n, |"), 1));
    c.set(uri, &typed);
    let help = c.request("textDocument/signatureHelp", &c.at(uri, at, "")).expect("an answer");
    let label = help.get("signatures").items()[0].get("label").as_str();
    assert_eq!((label, help.get("activeParameter").as_int()), (Some(sum.as_str()), Some(1)), "{help:?}");
    c.set(uri, text);
}

/// The words of the text of `uri`, each with its kind.
fn painted(c: &mut Client, uri: &str, text: &str) -> Vec<String> {
    let found = c.request("textDocument/semanticTokens/full", &c.about(uri, "")).expect("tokens");
    let lines: Vec<&str> = text.lines().collect();
    let (mut line, mut column) = (0, 0);
    let numbers: Vec<usize> = found.get("data").items().iter().map(|n| n.as_int().expect("a number") as usize).collect();
    let word = |t: &[usize]| {
        (line, column) = if t[0] > 0 { (line + t[0], t[1]) } else { (line, column + t[1]) };
        format!("{}:{}", &lines[line][column..column + t[2]], vow_lsp::paint::KINDS[t[3]].1)
    };
    numbers.chunks(5).map(word).collect()
}

/// Functions that a `derive` of the program makes have no text. All that is known of them is known in other files, too: beside the
/// type, over an import, and over a package.
#[test]
fn what_a_derive_made_in_another_file() {
    let folder = directory("made-elsewhere").canonicalize().expect("a directory");
    let write = |name: &str, text: &str| {
        let path = folder.join(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(&path, text).expect("a file");
        path
    };
    write("two/w.vow", &WRITES.replace("NAME", "w"));
    let shop = "import \"w.vow\";\n\n// What there is.\ntype Shop { a } derive (eq, w)\n";
    let shop_file = write("two/shop.vow", shop);
    let main = format!("import \"shop.vow\";\n{}", READS.replace("TYPE", "Shop"));
    let main_file = write("two/main.vow", &main);
    let own = format!("{shop}{}", READS.replace("TYPE", "Shop"));
    let own_file = write("two/own.vow", &own);

    write("dep/vow.pkg", "package dep\nversion 0.1.0\n");
    write("dep/write.vow", &WRITES.replace("NAME", "dep"));
    let dep = "import \"write.vow\";\n\n// What there is.\ntype dep.Shop { a } derive (dep)\n";
    let dep_file = write("dep/dep.vow", dep);
    write("app/vow.pkg", "package app\nversion 0.1.0\nallow output\ndep dep path \"../dep\" allow none\n");
    write("app/vow.lock", "// Written by `vow fetch`. Do not edit.\nlock 1\npath dep \"../dep\" version 0.1.0 deps\n");
    let app = format!("import \"pkg:dep/dep.vow\";\n{}", READS.replace("TYPE", "dep.Shop"));
    let app_file = write("app/main.vow", &app);

    for (path, text, data, host, declares, word) in [
        (&main_file, &main, "Shop", &shop_file, shop, "w"),
        (&own_file, &own, "Shop", &own_file, own.as_str(), "w"),
        (&app_file, &app, "dep.Shop", &dep_file, dep, "dep"),
    ] {
        let at = declares.find(&format!("{word})")).expect("the word");
        let mut c = Client::start(path.parent().expect("a folder"), ALL, &[]);
        let uri = c.open(path, text);
        if path == &own_file {
            // The first request comes before anything is checked; another time everything is.
            assert_eq!(c.diagnostics(&uri), []);
        }
        if path != &own_file {
            ask_about_what_is_made(&mut c, &uri, text, data, (host, declares, at..at + word.len()));
        } else {
            let used = text.find("Shop.sum").expect("a use") + 5;
            let hover = c.request("textDocument/hover", &c.at(&uri, used, "")).expect("an answer");
            assert!(hover.at(&["contents", "value"]).as_str().is_some_and(|s| s.contains("Adds both.")), "{hover:?}");
            // The word is a use of the function that writes them, and says what it wrote.
            let hover = c.request("textDocument/hover", &c.at(&uri, at, "")).expect("an answer");
            let shown = hover.at(&["contents", "value"]).as_str().unwrap_or_default();
            assert!(
                ["proc w.derive(", "Writes sums.", "`Shop.sum`, `Shop.more.twice`, `Shop.Pair`"].iter().all(|s| shown.contains(s)),
                "{shown}"
            );
            let found = c.request("textDocument/definition", &c.at(&uri, at, "")).expect("an answer");
            assert!(found.items()[0].get("uri").as_str().is_some_and(|u| u.ends_with("/w.vow")), "{found:?}");
        }
        assert_eq!(c.diagnostics(&uri), []);
        c.shut_down();
    }

    // The type changes while its user is open: what is known changes with it.
    let mut c = Client::start(&folder.join("two"), ALL, &[]);
    let uri = c.open(&main_file, &main);
    let used = main.find("Shop.sum").expect("a use") + 5;
    assert!(!c.request("textDocument/hover", &c.at(&uri, used, "")).expect("an answer").is_null());
    let open = c.open(&shop_file, &shop.replace("(eq, w)", "(eq)"));
    assert!(c.request("textDocument/hover", &c.at(&uri, used, "")).expect("an answer").is_null());
    c.set(&open, shop);
    assert!(!c.request("textDocument/hover", &c.at(&uri, used, "")).expect("an answer").is_null());
    c.shut_down();
}

/// `examples/books`: the type says what the server must do, and `derive (api)` makes the router in another file.
#[test]
fn the_router_of_an_api() {
    let folder = repository().join("examples/books");
    let (path, host) = (folder.join("server.vow"), folder.join("books.vow"));
    let [text, declares] = [&path, &host].map(|p| std::fs::read_to_string(p).expect("a file"));
    let word = declares.rfind("api)").expect("the word");
    let mut c = Client::start(&folder, ALL, &[]);
    let uri = c.open(&path, &text);
    let at = text.find("Shop.route(").expect("the router");
    let hover = c.request("textDocument/hover", &c.at(&uri, at + 6, "")).expect("an answer");
    let shown = hover.at(&["contents", "value"]).as_str().unwrap_or_default();
    assert!(shown.contains("proc Shop.route(") && shown.contains("Written by `derive (api)` of `Shop`."), "{shown}");
    let found = c.request("textDocument/definition", &c.at(&uri, at + 6, "")).expect("an answer");
    assert_eq!(found.items().len(), 1, "{found:?}");
    assert_eq!(c.bytes(&declares, found.items()[0].get("range")), word..word + 3);
    let argument = at + text[at..].find("list = ").expect("an argument");
    let hover = c.request("textDocument/hover", &c.at(&uri, argument, "")).expect("an answer");
    assert!(hover.at(&["contents", "value"]).as_str().is_some_and(|s| s.contains("list: ")), "{hover:?}");
    let help = c.request("textDocument/signatureHelp", &c.at(&uri, argument, "")).expect("an answer");
    let label = help.get("signatures").items()[0].get("label").as_str().unwrap_or_default();
    assert!(label.starts_with("proc Shop.route(") && label.contains("list: ") && label.contains("remove: "), "{label}");
    // Every name in the example that belongs to one of its types, and every argument.
    let mut seen = 0;
    for name in ["server.vow", "client.vow", "page.vow", "books.vow"] {
        let path = folder.join(name);
        let text = std::fs::read_to_string(&path).expect("a file");
        let uri = c.open(&path, &text);
        let names = Names::of(text.as_str().into());
        let own = |u: &&Use| {
            let made = |p: &str| ["Shop.", "Book.", "Kind."].iter().any(|t| p.starts_with(t)) || p.ends_with(".derive");
            matches!(&u.kind, UseKind::Argument { of } if made(of)) || made(&u.path)
        };
        for u in names.uses.iter().filter(own) {
            seen += 1;
            let at = u.at().end;
            let hover = c.request("textDocument/hover", &c.at(&uri, at, "")).expect("an answer");
            assert!(!hover.is_null(), "{name}: {u:?}");
            let found = c.request("textDocument/definition", &c.at(&uri, at, "")).expect("an answer");
            assert_eq!(found.items().len(), 1, "{name}: {u:?}");
        }
    }
    assert!(seen > 30, "{seen}");
    c.shut_down();
}

/// Types whose `derive` never ends, or ends late, leave the editor usable: an answer comes in seconds, also while they are tried.
#[test]
fn derives_that_do_not_end() {
    let dir = directory("endless");
    let w = "import \"std/derive.vow\";\nproc w.derive(ref d: derive.Data) -> derive.Made { loop (i: i64 = 0) -> derive.Made { continue(i + 1) } }\n";
    std::fs::write(dir.join("w.vow"), w).expect("a file");
    let types: String = (0..40).map(|i| format!("type T{i} {{ a }} derive (w)\n")).collect();
    let text = format!("import \"w.vow\";\n{types}fn f(number: i64) -> i64 {{ number }}\n");
    let mut c = Client::start(&dir, ALL, &[]);
    let start = std::time::Instant::now();
    let uri = c.open(&dir.join("a.vow"), &text);
    let all = c.diagnostics(&uri);
    let first = start.elapsed();
    let endless = all.iter().filter(|d| d.get("code").as_str() == Some("E1086")).count();
    assert_eq!(endless, 40, "{all:?}");
    // A second on a machine that does nothing else.
    assert!(first < std::time::Duration::from_secs(30), "{first:?}");
    // The next changes run them no more.
    let start = std::time::Instant::now();
    for i in 0..10 {
        c.set(&uri, &format!("{text}// {i}\n"));
        assert_eq!(c.diagnostics(&uri).len(), all.len());
    }
    assert!(start.elapsed() < first.max(std::time::Duration::from_secs(5)) * 2, "{first:?}, then {:?}", start.elapsed());
    // While new ones run there are answers, also to a request that is not wanted any more.
    let start = std::time::Instant::now();
    for i in 0..10 {
        let text = text.replace("{ a }", &format!("{{ a{i} }}"));
        c.set(&uri, &text);
        let id = c.ask("textDocument/hover", &c.at(&uri, text.rfind("number").expect("a name"), ""));
        c.notify("$/cancelRequest", &format!(r#"{{"id":{id}}}"#));
        let _ = c.answer(id);
    }
    assert!(start.elapsed() < std::time::Duration::from_secs(30), "{:?}", start.elapsed());
    let at = text.rfind("number").expect("a name");
    c.set(&uri, &text);
    assert!(c.request("textDocument/hover", &c.at(&uri, at, "")).is_ok());
    c.shut_down();
}

#[test]
fn completion() {
    let dir = directory("completion");
    let path = dir.join("a.vow");
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&path, SHAPES);
    let mut labels = |more: &str| {
        let (text, at) = cursor(&format!("{SHAPES}{more}"));
        c.set(&uri, &text);
        let found = c.request("textDocument/completion", &c.at(&uri, at, "")).expect("an answer");
        let labels: Vec<String> =
            found.get("items").items().iter().map(|i| i.get("label").as_str().expect("a label").to_string()).collect();
        (labels, found)
    };
    let has = |l: &[String], names: &[&str]| names.iter().all(|n| l.iter().any(|x| x == n));
    // Fields of a parameter, a variable, a field, a call, in texts that do not parse.
    assert_eq!(labels("fn f(p: geo.Point) -> i64 { p.| }").0, ["x", "y"]);
    assert_eq!(labels("fn f(p: geo.Point) -> i64 { let q = p; let z = q.|\n q.x }").0, ["x", "y"]);
    assert_eq!(labels("fn f(s: Shape) -> i64 { match s { line(from, to) => from.|, _ => 0 } }").0, ["x", "y"]);
    assert_eq!(labels("fn f(s: Shape) -> i64 { match s { line(from, to) => later.max(1, to.x|").0, ["x"]);
    assert_eq!(labels("type Two { two(a: geo.Point, b: i64) }\nfn f(t: Two) -> i64 { if t.a.| < 1 { 1 } else { 2 } }").0, ["x", "y"]);
    assert_eq!(labels("fn g(n: i64) -> geo.Point { geo.Point.at(n, n) }\nfn f() -> i64 { g(1).|").0, ["x", "y"]);
    // A type with several constructors has no fields.
    assert_eq!(labels("fn f(s: Shape) -> i64 { s.| }").0, Vec::<String>::new());
    // A constant behind a variable is not reached, one without it is, and a function always.
    let more = "const p.zoom: i64 = 2;\nfn p.area(n: i64) -> i64 { n }\n";
    let (l, _) = labels(&format!("{more}fn f(p: geo.Point) -> i64 {{ p.| }}"));
    assert!(has(&l, &["x", "y", "area"]) && !has(&l, &["zoom"]), "{l:?}");
    let (l, _) = labels(&format!("{more}fn f() -> i64 {{ p.| }}"));
    assert!(has(&l, &["area", "zoom"]) && !has(&l, &["x"]), "{l:?}");
    // Members, by their next part only.
    let (l, all) = labels("fn f() -> i64 { geo.| }");
    assert!(has(&l, &["Point", "right"]) && !has(&l, &["geo"]), "{l:?}");
    let right = pick(all.get("items"), "right");
    assert_eq!(right.get("detail").as_str(), Some("fn geo.right(p: geo.Point) -> i64"));
    assert_eq!(right.get("documentation").as_str(), Some("How far to the right, for a dot."));
    assert_eq!(labels("fn f() -> i64 { geo.Point.| }").0, ["at"]);
    let (l, _) = labels("fn f() -> i64 { list.| }");
    assert!(has(&l, &["List", "push"]), "{l:?}");
    assert!(has(&labels("fn f() -> i64 { len.| }").0, &["unfold"]));
    assert!(labels("fn f() -> i64 { std.| }").0.iter().all(|n| !n.contains('.')));
    let (l, _) = labels("proc f() -> Unit { io.| }");
    assert!(has(&l, &["print_i64", "print_str"]), "{l:?}");
    // Names in scope, the innermost first; what comes later is not in scope.
    let (l, _) = labels("fn f(alpha: i64) -> i64 { let beta = { let gamma = 1; gamma }; | let delta = 1; delta }\nfn later() -> i64 { 1 }");
    assert_eq!(l[..2], ["beta", "alpha"]);
    assert!(
        has(&l, &["f", "geo", "Shape", "first", "len"]) && !has(&l, &["gamma"]) && !has(&l, &["delta"]) && !has(&l, &["later"]),
        "{l:?}"
    );
    assert_eq!(labels("fn f(alpha: i64) -> i64 { al| }").0, ["alpha"]);
    // The constructors that have no arm yet.
    assert_eq!(labels("fn f(s: Shape) -> i64 { match s { | } }").0, ["dot(p)", "line(from, to)", "none"]);
    assert_eq!(labels("fn f(s: Shape) -> i64 { match s { dot(p) => 1, | } }").0, ["line(from, to)", "none"]);
    assert_eq!(labels("fn f(s: Shape) -> i64 { match s { dot(p) => 1, li|").0, ["line(from, to)"]);
    // In a form that needs all its arguments, behind the arms of a match on numbers or strings, and in
    // a branch of a `par let`.
    let more = "type Maybe { some(n: i64), other }\nproc same(n: i64) -> i64 { n }\nfn text(s: Str) -> i64 { Str.drop(s); 1 }\n";
    for text in [
        "fn f(p: geo.Point, ghost h: Eq(Bool, 0 <= p.|x, true)) -> i64 { 1 }",
        "fn f(p: geo.Point, ghost h: Eq(i64, p.|",
        "fn f(p: geo.Point) -> Eq(i64, p.|x, 1) { ? }",
        "fn f(p: geo.Point) -> 0 <= p.| { ? }",
        "fn f(p: geo.Point) -> Eq(i64, 1, 1) { refl(i64, p.|) }",
        "fn f(p: geo.Point) -> Eq(i64, 1, 1) { Eq.elim(i64, p.|",
        "fn f(p: geo.Point, n: i64) -> i64 { match n { 1 => p.| } }",
        "fn f(p: geo.Point, s: Str) -> i64 { match s { \"a\" => 1, \"b\" => { let n = p.|x; n }, _ => 2 } }",
        "fn f(p: geo.Point, m: Maybe) -> i64 { match m { some(1) => 1, other => p.|x, _ => 3 } }",
        "fn f(p: geo.Point, m: Maybe) -> i64 { match m { some(1) => 1, some(n) => n, other => p.|x } }",
        "fn f(p: geo.Point, m: Maybe) -> i64 { match m { some(n) => 1, other => p.|x } }",
        "proc f(p: geo.Point) -> i64 { par let a = same(p.|x), b = same(1); a }",
        "proc f(p: geo.Point) -> i64 { par let a = same(1), b = same(p.|",
        "proc f(p: geo.Point) -> i64 { par let a = same(1), b = same(2); let c = p.|x; c }",
        "fn f(p: geo.Point) -> i64 { p // größer 🙂\n. // ü\n |x }",
    ] {
        assert_eq!(labels(&format!("{more}{text}")).0, ["x", "y"], "{text}");
    }
    for text in [
        "fn f(m: Maybe, s: Str) -> i64 { match s { \"a\" => match m { | }, _ => 2 } }",
        "fn f(m: Maybe, n: i64) -> i64 { match n { 1 => 1, _ => match m { |",
        "proc f(m: Maybe) -> i64 { par let a = match m { | }, b = same(1); a }",
    ] {
        assert_eq!(labels(&format!("{more}{text}")).0, ["some(n)", "other"], "{text}");
    }
    // The fields before it, in the constructor and not in the next one.
    let (l, _) = labels("type T { a(earlier: i64, ghost h: Eq(Bool, 0 <= |, true), later: i64), b(ghost g: 0 < 1) }");
    assert!(has(&l, &["earlier"]) && !has(&l, &["h"]) && !has(&l, &["later"]), "{l:?}");
    let (l, _) = labels("type T { a(earlier: i64), b(ghost g: 0 < |) }");
    assert!(!has(&l, &["earlier"]), "{l:?}");
    // Nothing where a new name is written, in a comment or a string.
    for text in [
        "fn f(a|",
        "fn f(ghost a|",
        "fn f(n: i64, |",
        "type T { t(|",
        "type T { t(x: i64, |) }",
        "fn f(a: i64) -> i64 { let b| = 1; b }",
        "// ge|",
        "fn f() -> Str { \"ge|\" }",
        "fn |",
    ] {
        assert_eq!(labels(text).0, Vec::<String>::new(), "{text}");
    }
    c.shut_down();
}

#[test]
fn hover_and_signatures() {
    let dir = directory("hover");
    let mut c = Client::start(&dir, r#"{"textDocument":{"hover":{"contentFormat":["plaintext"]}}}"#, &[]);
    let uri = c.open(&dir.join("a.vow"), SHAPES);
    let mut hover = |more: &str| {
        let (text, at) = cursor(&format!("{SHAPES}{more}"));
        c.set(&uri, &text);
        let found = c.request("textDocument/hover", &c.at(&uri, at, "")).expect("an answer");
        found.at(&["contents", "value"]).as_str().unwrap_or_default().to_string()
    };
    assert_eq!(hover("fn f(p: geo.Point) -> i64 { |p.x }"), "p: geo.Point");
    assert_eq!(hover("fn f(p: geo.Point) -> i64 { p.|x }"), "x: i64");
    assert_eq!(hover("fn f(|p: geo.Point) -> i64 { p.x }"), "p: geo.Point");
    // A constant with the name of the path is hidden by the variable.
    assert_eq!(hover("const p.x: i64 = 2;\nfn f(p: geo.Point) -> i64 { p.|x }"), "x: i64");
    assert_eq!(hover("const p.x: i64 = 2;\nfn f(q: geo.Point) -> i64 { p.|x }"), "const p.x: i64");
    assert_eq!(hover("fn f(ref |p: list.List(i64)) -> i64 { 1 }"), "ref p: list.List(i64)");
    assert_eq!(hover("fn f(p: geo.Point) -> i64 { let |q = p; let q = q.x; q }"), "q: geo.Point");
    assert_eq!(hover("fn f(p: geo.Point) -> i64 { let q = p; let |q = q.x; q }"), "q: i64");
    assert_eq!(hover("fn f(s: Shape) -> i64 { match s { dot(|a) => a.x, _ => 0 } }"), "a: geo.Point");
    assert_eq!(hover("fn f(n: i64) -> i64 { if n < 1 with |h { n } else { 1 } }"), "ghost h: n < 1");
    assert_eq!(hover("fn f(n: i64, h: i64) -> i64 { match n < h with |h { true => n, false => 1 } }"), "ghost h: n < h");
    assert_eq!(
        hover("fn f(p: geo.Point) -> i64 { geo.rig|ht(p) }"),
        "fn geo.right(p: geo.Point) -> i64\n\nHow far to the right, for a dot."
    );
    assert_eq!(
        hover("fn f(s: Shape) -> i64 { match s { do|t(a) => a.x, _ => 0 } }"),
        "type Shape { dot(p: geo.Point), line(from: geo.Point, to: geo.Point), none }"
    );
    assert_eq!(
        hover("fn f(p: i64) -> Unit { list.Li|st }").lines().next(),
        Some("type list.List(T: Own) : Own { nil, cons(head: T, tail: list.List(T)) }")
    );
    // Nor do names that nobody declares yet.
    assert_eq!(hover("fn f(p: geo.Point) -> i64 { let a = missing(p.|x, other.gone); let b = p; gone.f(a) }"), "x: i64");
    assert_eq!(hover("fn f(p: geo.Point) -> i64 { let a = missing(p.x, other.gone); let |b = p; gone.f(a) }"), "b: geo.Point");
    // A hole, and an `auto` that proves nothing.
    assert_eq!(
        hover("fn f(n: i64, ghost h: Eq(Bool, 0 < n, true)) -> i64 { let m = n + 1; |? }"),
        "goal: i64\nn: i64\nghost h: 0 < n\nm: i64"
    );
    assert_eq!(hover("fn f(n: i64) -> Eq(Bool, n < 3, true) { a|uto }"), "goal: n < 3\nn: i64");
    // What a `?` that passes a failure on does.
    let passes =
        |body: &str| format!("type R {{ ok(n: i64), error(code: i64) }}\nfn r(n: i64) -> R {{ R.ok(n) }}\nfn f(s: Str) -> R {{ {body} }}");
    assert_eq!(hover(&passes("let a = r(1)|?; Str.drop(s); R.ok(a)")), "error(code) => { Str.drop(s); R.error(code) }");
    assert_eq!(hover(&passes("let |a = r(1)?; Str.drop(s); R.ok(a)")), "a: i64");
    assert_eq!(hover(&passes("let a = r(1)?; Str.drop(s); R.ok(|a)")), "a: i64");
    assert_eq!(hover(&passes("let k = loop (i: i64 = 0) -> R { break(r(|i)) }?; Str.drop(s); R.ok(k)")), "");
    // What the compiler has of itself.
    assert_eq!(hover("proc f() -> Unit { io.pr|int_i64(1) }"), "io.print_i64: i64 -> Unit");
    // The error in the call does not hide what is known around it.
    assert_eq!(hover("fn f(n: i64) -> i64 { let a = first(n); let b = n; |b }"), "b: i64");
    assert_eq!(hover("fn f() -> i64 { 1 } // |x"), "");

    let mut help = |more: &str| {
        let (text, at) = cursor(&format!("{SHAPES}{more}"));
        c.set(&uri, &text);
        let found = c.request("textDocument/signatureHelp", &c.at(&uri, at, "")).expect("an answer");
        let one = found.get("signatures").items().first().cloned().unwrap_or(Value::Null);
        let parameters: Vec<String> =
            one.get("parameters").items().iter().map(|p| p.get("label").as_str().expect("a label").to_string()).collect();
        (one.get("label").as_str().unwrap_or_default().to_string(), parameters, found.get("activeParameter").as_int())
    };
    let (label, parameters, active) = help("fn f() -> i64 { geo.Point.at(1, |");
    assert_eq!((&*label, active), ("at(x: i64, y: i64)", Some(1)));
    assert_eq!(parameters, ["x: i64", "y: i64"]);
    assert_eq!(help("fn f() -> i64 { len((1 + |").0, "fn len(n: i64) -> i64 decreases n");
    assert_eq!(help("fn f() -> i64 { len(first(Shape.none), |) }").2, Some(1));
    assert_eq!(help("fn f(g: (a: i64) -> i64) -> i64 { g(|").0, "g: i64 -> i64");
    assert_eq!(help("fn f() -> i64 { len(1)| }").0, "");
    assert_eq!(help("proc f() -> Unit { io.print_i64(| }").0, "io.print_i64: i64 -> Unit");
    c.shut_down();
}

/// The server knows the names in conditions, in texts and those of a lambda without types, and what a
/// call leaves out (LANGUAGE.md 3.7).
#[test]
fn short_forms() {
    const LIB: &str = "import \"std/list.vow\";\ntype P { p(x: i64, y: i64) where 0 <= x }\nfn len(ghost n: i64, ref a: Array(i64, n), k: i64) -> i64 where lo: 0 <= k, k < n { k }\n";
    let dir = directory("short");
    let mut c = Client::start(&dir, r#"{"textDocument":{"hover":{"contentFormat":["plaintext"]}}}"#, &[]);
    let uri = c.open(&dir.join("a.vow"), LIB);
    let mut ask = |method: &str, more: &str| {
        let (text, at) = cursor(&format!("{LIB}{more}"));
        c.set(&uri, &text);
        c.request(method, &c.at(&uri, at, "")).expect("an answer")
    };
    let mut hover = |more: &str| ask("textDocument/hover", more).at(&["contents", "value"]).as_str().unwrap_or_default().to_string();
    assert_eq!(hover("fn f(n: i64) -> i64 where 0 <= |n { n }"), "n: i64");
    assert_eq!(hover("fn f(n: i64) -> i64 where |lo: 0 <= n { n }"), "ghost lo: 0 <= n");
    assert_eq!(hover("fn f(n: i64) -> Eq(Bool, 0 <= n, true) where lo: 0 <= n { l|o }"), "ghost lo: 0 <= n");
    assert_eq!(
        hover("fn f(n: i64) -> i64 { le|n(1, 2) }"),
        "fn len(ghost n: i64, ref a: Array(i64, n), k: i64) -> i64 where lo: 0 <= k, k < n"
    );
    assert_eq!(hover("proc f(n: i64) { print($\"a {|n} b\"); }"), "n: i64");
    assert_eq!(hover("proc f(ref a: Array(i64, 3)) { print_line(a[1] + |a[0]); }"), "a: Array(i64, 3)");
    assert_eq!(hover("fn f(v: list.List(i64)) -> list.List(i64) { list.map(v, fn(|x) => x + 1) }"), "x: i64");
    assert_eq!(hover("fn f(v: list.List(i64)) -> list.List(i64) { list.map(v, fn(x) => |x + 1) }"), "x: i64");
    assert!(hover("proc f(n: i64) { pr|int(n); }").starts_with("proc std.print(s: Str) -> Unit"));
    assert_eq!(hover("proc print(n: i64) {}\nproc f(n: i64) { pr|int(n); }"), "proc print(n: i64)");
    assert_eq!(hover("proc f() -> i64 { loop (i: i64 = 0) -> i64 where 0 <= |i { break(i) } }"), "i: i64");
    let mut labels = |more: &str| {
        let found = ask("textDocument/completion", more);
        let found = found.get("items").items().iter().map(|i| i.get("label").as_str().expect("a label").to_string());
        found.collect::<Vec<String>>()
    };
    assert_eq!(labels("fn f(q: P) -> Str { $\"a {q.|} b\" }"), ["x", "y"]);
    assert_eq!(labels("fn f(q: P) -> Str { $\"a {q.|"), ["x", "y"]);
    assert_eq!(labels("fn f(alpha: i64, ref a: Array(i64, 3)) -> i64 { a[al|"), ["alpha"]);
    assert_eq!(labels("fn f(alpha: i64) -> i64 where 0 <= al| { 1 }"), ["alpha"]);
    assert_eq!(labels("fn f(alpha: i64) -> Str { $\"al|\" }"), [""; 0]);
    assert_eq!(labels("proc f(alpha: i64) { print_l| }"), ["print_line"]);
    // A name in conditions and in texts, and one that `print` could be taken for.
    let mut rename = |more: &str, new: &str| {
        let (text, at) = cursor(&format!("{LIB}{more}"));
        c.set(&uri, &text);
        let edit = c.request("textDocument/rename", &c.at(&uri, at, &format!(r#","newName":{}"#, string(new)))).expect("an answer");
        c.edited(&edit)[&uri].strip_prefix(LIB).expect("the rest").to_string()
    };
    assert_eq!(
        rename("fn f(|n: i64) -> Str where lo: 0 <= n, n < 9 { $\"n {n} {n + 1}\" }", "m"),
        "fn f(m: i64) -> Str where lo: 0 <= m, m < 9 { $\"n {m} {m + 1}\" }"
    );
    assert_eq!(
        rename("fn f(n: i64) -> Eq(Bool, 0 <= n, true) where |lo: 0 <= n { lo }", "low"),
        "fn f(n: i64) -> Eq(Bool, 0 <= n, true) where low: 0 <= n { low }"
    );
    assert_eq!(
        rename("fn f(v: list.List(i64)) -> list.List(i64) { list.map(v, fn(|x) => x + 1) }", "e"),
        "fn f(v: list.List(i64)) -> list.List(i64) { list.map(v, fn(e) => e + 1) }"
    );
    c.shut_down();
}

/// What `extern "C"` declares, the words that only it knows, and the results that no text declares.
#[test]
fn functions_of_c() {
    let dir = directory("foreign");
    std::fs::write(dir.join("vow.pkg"), "package m\nversion 0.1.0\nffi\nlink m macos \"/usr/lib/libSystem.B.dylib\" linux \"libm.so.6\"\n")
        .expect("a file");
    let path = dir.join("a.vow");
    let mut c = Client::start(&dir, r#"{"textDocument":{"hover":{"contentFormat":["plaintext"]}}}"#, &[]);
    let c_part = "extern \"C\" type m.T;\n// Two parts.\nextern \"C\" proc m.split(x: c.double, whole: c.out(c.double)) -> c.double = \"m\" \"modf\";\n";
    let used = "proc f(x: f64) -> f64 { let got(part, whole) = m.split(x); part }\nfn g(r: m.split.Result) -> i64 { 1 }\n";
    let text = format!("{c_part}{used}");
    let uri = c.open(&path, &text);
    assert!(c.diagnostics(&uri).is_empty(), "{:?}", c.diagnostics(&uri));
    let symbols = c.request("textDocument/documentSymbol", &c.about(&uri, "")).expect("symbols");
    let names: Vec<_> = symbols.items().iter().filter_map(|s| s.get("name").as_str()).collect();
    assert_eq!(names, ["m.T", "m.split", "f", "g"]);
    let at = |what: &str| text.find(what).expect("it is there");
    let split = "extern \"C\" proc m.split(x: c.double, whole: c.out(c.double)) -> c.double = \"m\" \"modf\"\n\nTwo parts.";
    for (what, says) in [
        ("c.double", "c.double\n\n`double` in C, an `f64` in Vow."),
        ("c.out", "c.out\n\na pointer to room for a value that comes back; the caller passes nothing."),
        ("m.split(x);", split),
        ("got(", split),
        ("m.split.Result", split),
    ] {
        let found = c.request("textDocument/hover", &c.at(&uri, at(what), "")).expect("an answer");
        assert_eq!(found.at(&["contents", "value"]).as_str(), Some(says), "{what}");
    }
    let place = c.request("textDocument/definition", &c.at(&uri, at("got("), "")).expect("an answer");
    assert_eq!(c.bytes(&text, place.items()[0].get("range")), at("m.split")..at("m.split") + "m.split".len());
    // The type of the results goes with the name, and `got` is a word of the language.
    let new = c.request("textDocument/rename", &c.at(&uri, at("m.split"), r#","newName":"m.parts""#)).expect("an edit");
    assert_eq!(c.edited(&new)[&uri], text.replace("m.split", "m.parts"));
    assert!(c.request("textDocument/rename", &c.at(&uri, at("got("), r#","newName":"have""#)).is_err());
    let mut labels = |more: &str| -> Vec<String> {
        let (text, at) = cursor(&format!("{c_part}{more}"));
        c.set(&uri, &text);
        let found = c.request("textDocument/completion", &c.at(&uri, at, "")).expect("an answer");
        found.get("items").items().iter().map(|i| i.get("label").as_str().expect("a label").to_string()).collect()
    };
    assert_eq!(labels("extern \"C\" proc m.g(x: c.u|"), ["uchar", "ushort", "uint", "ulong"]);
    assert_eq!(labels("proc g(x: c.u|"), Vec::<String>::new());
    c.shut_down();
}

/// A constructor with several patterns in one match is that of the type that is matched on, in each of them and also inside of another
/// pattern, and is renamed in all of them. Other types have one with the same name.
#[test]
fn a_constructor_in_several_patterns() {
    let dir = directory("several patterns");
    let types = "type First { ok(n: i64), no }
type Second { ok(n: i64), no }
type Holds { one(x: First), two(x: First) }
type Both { first(x: First), second(x: Second) }
";
    let used = "proc f(a: First) -> i64 { match a { ok(0) => 1, ok(1) => 2, ok(_) => 3, no => 4 } }
proc g(h: Holds) -> i64 {
  match h {
    one(ok(0)) => 1, one(ok(n)) => match Second.ok(n) { ok(5) => 5, ok(_) => 6, no => 7 }, one(no) => 2, two(ok(_)) => 3, two(no) => 4
  }
}
";
    let text = format!("{types}{used}");
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&dir.join("a.vow"), &text);
    assert_eq!(c.diagnostics(&uri), []);
    let places = |text: &str, what: &str| text.match_indices(what).map(|m| m.0).collect::<Vec<_>>();
    let declared = |c: &mut Client, uri: &str, text: &str, at: usize| {
        let found = c.request("textDocument/definition", &c.at(uri, at, "")).expect("an answer");
        found.items().iter().map(|p| c.bytes(text, p.get("range")).start).collect::<Vec<_>>()
    };
    let [first, second] = places(&text, "ok(n: i64)")[..] else { panic!("two of them") };
    // Three of `f`, two of `g`, three of what is matched on within, and the last of `g`.
    let uses = &places(&text, "ok(")[2..];
    assert_eq!(uses.len(), 9);
    for (at, of) in uses.iter().zip([first, first, first, first, first, second, second, second, first]) {
        assert_eq!(declared(&mut c, &uri, &text, *at), [of], "{at}: {}", &text[*at..at + 8]);
    }
    for (at, count) in [(first, 7), (second, 4), (uses[4], 7), (uses[7], 4)] {
        let edit = c.request("textDocument/rename", &c.at(&uri, at, r#","newName":"yes""#)).expect("an edit");
        let new = c.edited(&edit)[&uri].clone();
        assert_eq!(places(&new, "yes(").len(), count, "{new}");
        let after = c.open(&dir.join(format!("renamed{at}.vow")), &new);
        assert_eq!(c.diagnostics(&after), []);
    }
    // Where two types in one pattern have it, the place says both from the second pattern on, and nothing is renamed in doubt.
    let used = "proc f(b: Both) -> i64 { match b { first(ok(0)) => 1, first(ok(_)) => 2, second(ok(_)) => 3, _ => 4 } }\n";
    let text = format!("{types}{used}");
    let uri = c.open(&dir.join("b.vow"), &text);
    assert_eq!(c.diagnostics(&uri), []);
    let uses = &places(&text, "ok(")[2..];
    assert_eq!(declared(&mut c, &uri, &text, uses[0]), [first]);
    assert_eq!(declared(&mut c, &uri, &text, uses[1]), [first, second]);
    let refused = c.request("textDocument/rename", &c.at(&uri, first, r#","newName":"yes""#));
    assert!(matches!(refused, Err((-32803, _))), "{refused:?}");
    c.shut_down();
}

/// The fields of what a function of C gives, which are its parameters and `result`.
#[test]
fn results_of_c() {
    let dir = directory("results");
    std::fs::write(dir.join("vow.pkg"), "package m\nversion 0.1.0\nffi\nlink m macos \"/usr/lib/libSystem.B.dylib\" linux \"libm.so.6\"\n")
        .expect("a file");
    let c_part = "extern \"C\" proc m.split(x: c.double, whole: c.out(c.double)) -> c.double = \"m\" \"modf\";\n";
    let used = "type Other { of(whole: i64, result: i64) }
proc f(x: f64) -> f64 { let r = m.split(x); f64.add(r.whole, r.result) }
proc g(x: f64) -> f64 { m.split(x).whole }
fn h(o: Other, r: m.split.Result) -> i64 { let s = r with { whole = 1.0 }; o.whole + o.result }
";
    let text = format!("{c_part}{used}");
    let mut c = Client::start(&dir, r#"{"textDocument":{"hover":{"contentFormat":["plaintext"]}}}"#, &[]);
    let uri = c.open(&dir.join("a.vow"), &text);
    assert!(c.diagnostics(&uri).is_empty(), "{:?}", c.diagnostics(&uri));
    let at = |what: &str| text.find(what).expect("it is there") + what.rfind('.').map_or(0, |i| i + 1);
    for (what, says) in [
        ("whole: c", "whole: c.out(c.double)"),
        ("r.whole", "whole: f64"),
        ("r.result", "result: f64"),
        (").whole", "whole: f64"),
        ("o.whole", "whole: i64"),
        ("o.result", "result: i64"),
    ] {
        let place = if what == "whole: c" { text.find(what).expect("it is there") } else { at(what) };
        let found = c.request("textDocument/hover", &c.at(&uri, place, "")).expect("an answer");
        assert_eq!(found.at(&["contents", "value"]).as_str(), Some(says), "{what}");
    }
    // The declaration of a field is the parameter, and that of `result` the function.
    let declared = |c: &mut Client, what: &str| {
        let place = c.request("textDocument/definition", &c.at(&uri, at(what), "")).expect("an answer");
        let range = c.bytes(&text, place.items()[0].get("range"));
        text[range].to_string() + if place.items().len() == 1 { "" } else { " and more" }
    };
    assert_eq!(declared(&mut c, "r.whole"), "whole");
    assert_eq!(declared(&mut c, "r.result"), "m.split");
    // Every use of the field goes with the parameter, from both ends, and nothing else.
    let new =
        text.replace("whole: c", "part: c").replace("r.whole", "r.part").replace(").whole", ").part").replace("{ whole =", "{ part =");
    for place in [text.find("whole: c").expect("it is there"), at("r.whole"), at(").whole")] {
        let edit = c.request("textDocument/rename", &c.at(&uri, place, r#","newName":"part""#)).expect("an edit");
        assert_eq!(c.edited(&edit)[&uri], new);
        let found =
            c.request("textDocument/references", &c.at(&uri, place, r#","context":{"includeDeclaration":true}"#)).expect("an answer");
        assert_eq!(found.items().len(), 4);
    }
    let edit = c.request("textDocument/rename", &c.at(&uri, at("o.whole"), r#","newName":"part""#)).expect("an edit");
    assert_eq!(c.edited(&edit)[&uri], text.replace("of(whole", "of(part").replace("o.whole", "o.part"));
    let edit = c.request("textDocument/rename", &c.at(&uri, at("o.result"), r#","newName":"rest""#)).expect("an edit");
    assert_eq!(c.edited(&edit)[&uri], text.replace(", result: i64", ", rest: i64").replace("o.result", "o.rest"));
    // `result` is a word of the language, and no two fields have one name.
    assert!(c.request("textDocument/rename", &c.at(&uri, at("r.result"), r#","newName":"part""#)).is_err());
    assert!(c.request("textDocument/rename", &c.at(&uri, at("r.whole"), r#","newName":"result""#)).is_err());
    let mut labels = |more: &str| -> Vec<String> {
        let (text, at) = cursor(&format!("{c_part}{more}"));
        c.set(&uri, &text);
        let found = c.request("textDocument/completion", &c.at(&uri, at, "")).expect("an answer");
        found.get("items").items().iter().map(|i| i.get("label").as_str().expect("a label").to_string()).collect()
    };
    assert_eq!(labels("proc f(x: f64) -> f64 { let r = m.split(x); r.|"), ["result", "whole"]);
    assert_eq!(labels("proc f(x: f64) -> f64 { let r = m.split(x); r.wh|"), ["whole"]);
    assert_eq!(labels("proc f(x: f64) -> f64 { m.split(x).|"), ["result", "whole"]);
    assert_eq!(labels("proc f(x: f64) -> f64 { let r = m.split(x); match r { |"), ["got(result, whole)"]);
    c.shut_down();
}

/// Everything in the examples that can be renamed: afterwards the compiler says the same.
#[test]
fn renaming_keeps_the_program() {
    let names = [
        "examples/tree.vow",
        "examples/inventory.vow",
        "examples/webapp/view.vow",
        "examples/workspace/packages/shapes/shapes.vow",
        "examples/ledger/lib/account.vow",
        "examples/services.vow",
        "examples/sqlite/sqlite.vow",
    ];
    at_once(&names, |n, name| {
        let path = repository().join(name);
        let folder = path.parent().expect("a folder").to_path_buf();
        let mut c = Client::start(&folder, ALL, &[]);
        let text = std::fs::read_to_string(&path).expect("a file");
        let uri = c.open(&path, &text);
        assert!(c.diagnostics(&uri).is_empty());
        let names = Names::of(text.as_str().into());
        let mut r = Random::new(n as u64 + 7);
        let mut done = 0;
        // The names that `derive` makes are those of their types.
        let sites: Vec<_> = names.sites.iter().filter(|s| !matches!(s.kind, SiteKind::Derived { .. })).collect();
        for _ in 0..14 {
            let (at, dotted) = match r.below(3) {
                0 => (r.pick(&sites).at.clone(), true),
                _ => (r.pick(&names.binders).at.clone(), false),
            };
            let old = &text[at.clone()];
            let new = match old.rsplit_once('.') {
                Some((module, _)) if dotted => format!("{module}.fresh_name"),
                _ => "fresh_name".to_string(),
            };
            let edit = match c.request("textDocument/rename", &c.at(&uri, at.start, &format!(r#","newName":{}"#, string(&new)))) {
                Ok(e) => e,
                // The laws of a function go with it, and a law cannot go alone.
                Err((-32803, why)) if why.contains("as a law of") => continue,
                Err((-32803, why)) if old == "main" && why.contains("a program starts at `main`") => continue,
                Err(e) => panic!("{old} in {name}: {e:?}"),
            };
            let changed = c.edited(&edit);
            assert!(changed.contains_key(&uri), "{old}: {edit:?}");
            // Back again gives the same text.
            let open: HashMap<PathBuf, String> =
                changed.iter().map(|(u, t)| (vow_lsp::server::path_of(u).expect("a path"), t.clone())).collect();
            for file in open.keys() {
                assert_eq!(fresh(file, &file.to_string_lossy(), &open, true), [], "{old} in {name}\n{}", open[file]);
            }
            done += 1;
        }
        assert!(done >= 10, "{name}: {done}");
        c.shut_down();
    });
}

/// The text and the place at `|`, the new name, and what the result is: the text, or a refusal
/// that says this.
#[test]
fn renaming_refuses_what_would_change_the_meaning() {
    let dir = directory("rename");
    let path = dir.join("a.vow");
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&path, "");
    let cases: &[(&str, &str, Result<&str, &str>)] = &[
        ("fn f(|a: i64, b: i64) -> i64 { a + b }", "c", Ok("fn f(c: i64, b: i64) -> i64 { c + b }")),
        ("fn f(|a: i64, b: i64) -> i64 { a + b }", "b", Err("beside")),
        // The name of an argument goes with that of its parameter, from both ends.
        (
            "fn f(|a: i64, b: i64) -> i64 { a + b }\nfn g(a: i64) -> i64 { f(a = a, b = f(a = 1, 2)) }",
            "c",
            Ok("fn f(c: i64, b: i64) -> i64 { c + b }\nfn g(a: i64) -> i64 { f(c = a, b = f(c = 1, 2)) }"),
        ),
        (
            "fn f(a: i64, ghost ok: 0 <= a) -> i64 { let g = fn(a: i64) => a; g(a) }\nfn g() -> i64 { f(|a = 1) }",
            "c",
            Ok("fn f(c: i64, ghost ok: 0 <= c) -> i64 { let g = fn(a: i64) => a; g(c) }\nfn g() -> i64 { f(c = 1) }"),
        ),
        (
            "type T { t(|x: i64, y: i64) }\nfn f(a: T) -> T { T.t(x = a.y, y = a.x) }",
            "z",
            Ok("type T { t(z: i64, y: i64) }\nfn f(a: T) -> T { T.t(z = a.y, y = a.z) }"),
        ),
        ("fn g(a: i64) -> i64 { g(|c = 1) }", "d", Err("no name")),
        (
            "proc f(n: i64) -> i64 { loop (i: i64 = 0, |s: i64 = 0) -> i64 { if i < 3 { continue(i = i + 1, s = 7) } else { break(s) } } }",
            "t",
            Ok("proc f(n: i64) -> i64 { loop (i: i64 = 0, t: i64 = 0) -> i64 { if i < 3 { continue(i = i + 1, t = 7) } else { break(t) } } }"),
        ),
        (
            "proc f() -> i64 { for i in 0..3 with s: i64 = 0 { let s = 1; continue(|s = s) } }",
            "t",
            Ok("proc f() -> i64 { for i in 0..3 with t: i64 = 0 { let s = 1; continue(t = s) } }"),
        ),
        ("fn f(a: i64) -> i64 { let b = 1; |a + b }", "b", Err("mix them up")),
        ("fn f(a: i64) -> i64 { let |b = 1; a + b }", "a", Err("mix them up")),
        // Hidden only where nothing is used.
        ("fn f(|a: i64) -> i64 { let b = a; b }", "b", Ok("fn f(b: i64) -> i64 { let b = b; b }")),
        ("fn g() -> i64 { 1 }\nfn f(|a: i64) -> i64 { a + g() }", "g", Err("an error")),
        ("fn g() -> i64 { 1 }\nfn f(a: i64) -> i64 { a + |g() }", "a", Err("an error")),
        ("fn |g() -> i64 { 1 }\nfn f(a: i64) -> i64 { a + g() }", "h.k", Ok("fn h.k() -> i64 { 1 }\nfn f(a: i64) -> i64 { a + h.k() }")),
        ("fn |g() -> i64 { 1 }\nfn f(a: i64) -> i64 { a + g() }", "f", Err("declared already")),
        ("fn |g() -> i64 { 1 }", "std.g", Err("error")),
        ("fn |g() -> i64 { 1 }", "let", Err("no name")),
        ("proc one() -> i64 { 1 }\nservice S { op() -> i64 = one }\nproc |main() -> i64 needs S { S.op() }", "start", Err("a program starts at `main`")),
        ("fn |g() -> i64 { 1 }", "a b", Err("no name")),
        ("fn |g() -> i64 { 1 }", "g(", Err("no name")),
        ("fn |g() -> i64 { 1 }", "", Err("no name")),
        ("fn |g() -> i64 { 1 }", "g // x", Err("no name")),
        ("fn f(|a: i64) -> i64 { a }", "_", Err("no name")),
        ("fn f(|a: i64) -> i64 { a }", "x.y", Err("no name")),
        // A type takes its constructors along, and a constructor its patterns.
        (
            "type |T { a(n: i64), b }\ntype U { a }\nfn T.z() -> T { T.b }\nfn f(t: T, u: U) -> T { match t { a(n) => match u { a => T.a(n) }, b => T.z() } }",
            "V",
            Ok("type V { a(n: i64), b }\ntype U { a }\nfn T.z() -> V { V.b }\nfn f(t: V, u: U) -> V { match t { a(n) => match u { a => V.a(n) }, b => T.z() } }"),
        ),
        (
            "type T { |a(n: i64), b }\ntype U { a }\nfn f(t: T, u: U) -> T { match t { a(n) => match u { a => T.a(n) }, b => T.b } }",
            "c",
            Ok("type T { c(n: i64), b }\ntype U { a }\nfn f(t: T, u: U) -> T { match t { c(n) => match u { a => T.c(n) }, b => T.b } }"),
        ),
        ("type T { |a, b }", "b", Err("already")),
        // Fields, by the type of the value.
        (
            "type T { t(|x: i64, ok: Eq(i64, x, x)) }\ntype U { u(x: T) }\nfn f(a: T, b: U) -> i64 { a.x + b.x.x }",
            "y",
            Ok("type T { t(y: i64, ok: Eq(i64, y, y)) }\ntype U { u(x: T) }\nfn f(a: T, b: U) -> i64 { a.y + b.x.y }"),
        ),
        ("type T { t(|x: i64, y: i64) }", "y", Err("beside")),
        // `auto` finds laws by their names.
        (
            "fn |g(n: i64) -> i64 { n }\naxiom g_nonneg : (n: i64) -> Eq(Bool, 0 <= g(n), true);\nfn f(n: i64) -> Eq(Bool, 0 <= g(n), true) { g_nonneg(n) }",
            "h",
            Ok("fn h(n: i64) -> i64 { n }\naxiom h_nonneg : (n: i64) -> Eq(Bool, 0 <= h(n), true);\nfn f(n: i64) -> Eq(Bool, 0 <= h(n), true) { h_nonneg(n) }"),
        ),
        ("fn g(n: i64) -> i64 { n }\naxiom |g_nonneg : (n: i64) -> Eq(Bool, 0 <= g(n), true);", "k", Err("as a law of")),
        ("fn g(n: i64) -> i64 { n }\nfn |k(n: i64) -> i64 { n }", "g_is", Err("as a law of")),
        // The equation of a function with `decreases`.
        (
            "fn |g(n: i64) -> i64 decreases n { if 0 < n { g(n - 1) } else { 0 } }\nfn f(n: i64) -> Eq(i64, g(n), if 0 < n { g(n - 1) } else { 0 }) { g.unfold(n) }",
            "h",
            Ok("fn h(n: i64) -> i64 decreases n { if 0 < n { h(n - 1) } else { 0 } }\nfn f(n: i64) -> Eq(i64, h(n), if 0 < n { h(n - 1) } else { 0 }) { h.unfold(n) }"),
        ),
        // The initial value of a loop variable is outside the loop.
        (
            "proc f(|a: i64) -> i64 { loop (a: i64 = a, b: i64 = a) -> i64 { if a < b { continue(a + 1, b) } else { break(a) } } }",
            "c",
            Ok("proc f(c: i64) -> i64 { loop (a: i64 = c, b: i64 = c) -> i64 { if a < b { continue(a + 1, b) } else { break(a) } } }"),
        ),
        // `derive` names its functions after the type, and writes the names of constructors.
        (
            "type |T { t(x: i64) } derive (eq, show)\nfn f(a: T) -> Bool { T.eq(a, a) }\nfn g(a: T) -> Str { T.show(a) }",
            "V",
            Ok("type V { t(x: i64) } derive (eq, show)\nfn f(a: V) -> Bool { V.eq(a, a) }\nfn g(a: V) -> Str { V.show(a) }"),
        ),
        (
            "type T { |t(x: i64) } derive (eq, show)\nfn f(n: i64) -> Bool { T.eq(T.t(n), T.t(1)) }",
            "v",
            Ok("type T { v(x: i64) } derive (eq, show)\nfn f(n: i64) -> Bool { T.eq(T.v(n), T.v(1)) }"),
        ),
        ("type T { t(|x: i64) } derive (eq)\nfn f(a: T) -> i64 { a.x }", "y", Ok("type T { t(y: i64) } derive (eq)\nfn f(a: T) -> i64 { a.y }")),
        ("type T { t(x: i64) } derive (eq)\nfn f(a: T) -> Bool { T.|eq(a, a) }", "same", Err("its name comes from the type")),
        ("type T { t(x: i64) } derive (|eq)", "same", Err("its name comes from the type")),
        ("type |T { t(x: i64) } derive (eq)\nfn V.eq(n: i64) -> i64 { n }", "V", Err("already")),
        // The members of a group.
        (
            "rec {\n  proc a(n: i64) -> i64 { b(n) }\n  proc |b(n: i64) -> i64 { a(n) }\n}\nproc c() -> i64 { b(1) }",
            "d",
            Ok("rec {\n  proc a(n: i64) -> i64 { d(n) }\n  proc d(n: i64) -> i64 { a(n) }\n}\nproc c() -> i64 { d(1) }"),
        ),
        ("rec {\n  proc a(n: i64) -> i64 { b(n) }\n  proc |b(n: i64) -> i64 { a(n) }\n}", "a", Err("declared already")),
        ("rec {\n  proc a(n: i64) -> i64 { b(n) }\n  proc b(|n: i64) -> i64 { a(n) }\n}", "k", Ok("rec {\n  proc a(n: i64) -> i64 { b(n) }\n  proc b(k: i64) -> i64 { a(k) }\n}")),
        // What does not parse is not changed, and what is broken elsewhere does not matter.
        ("fn f(|a: i64) -> i64 { a + }", "b", Err("error")),
        ("fn f(|a: i64) -> i64 { a }\nfn g( -> i64", "b", Ok("fn f(b: i64) -> i64 { b }\nfn g( -> i64")),
        ("fn f() -> Str { \"|a\" }", "b", Err("no name here")),
        ("fn f() -> |i64 { 1 }", "b", Err("")),
    ];
    for (text, new, expected) in cases {
        let (text, at) = cursor(text);
        c.set(&uri, &text);
        let found = c.request("textDocument/rename", &c.at(&uri, at, &format!(r#","newName":{}"#, string(new))));
        match (found, expected) {
            (Ok(edit), Ok(expected)) => assert_eq!(c.edited(&edit).get(&uri).map(String::as_str), Some(*expected), "{text}"),
            (Err((code, why)), Err(expected)) => {
                assert_eq!(code, -32803, "{text}: {why}");
                assert!(why.contains(expected), "{text}: {why}");
            }
            (found, _) => panic!("{text}, new name {new}: {found:?}"),
        }
    }
    c.shut_down();
}

#[test]
fn what_an_action_changes_checks() {
    let dir = directory("actions");
    let path = dir.join("a.vow");
    std::fs::write(dir.join("other.vow"), "fn other.one() -> i64 { 1 }\n").expect("a file");
    std::fs::write(dir.join("circle.vow"), "import \"a.vow\";\nfn circle.one() -> i64 { 1 }\n").expect("a file");
    let mut c = Client::start(&dir, "{}", &[]);
    let uri = c.open(&path, "");
    let shape = "type S { dot(x: i64), line(a: i64, b: i64), none }\n";
    let cases = [
        (
            "fn f(s: S) -> i64 {\n  match s {\n    dot(x) => x,\n  }\n}\n",
            Some("fn f(s: S) -> i64 {\n  match s {\n    dot(x) => x,\n    line(a, b) => ?,\n    none => ?,\n  }\n}\n"),
        ),
        // A comment stays with what it is about.
        (
            "fn f(s: S) -> i64 {\n  match s {\n    dot(x) => x // \u{1f600} K1\n    // K2\n  }\n}\n",
            Some("fn f(s: S) -> i64 {\n  match s {\n    dot(x) => x, // \u{1f600} K1\n    line(a, b) => ?,\n    none => ?,\n    // K2\n  }\n}\n"),
        ),
        (
            "fn f(s: S) -> i64 { match s { none => 1 } }\n",
            Some("fn f(s: S) -> i64 { match s { none => 1, dot(x) => ?, line(a, b) => ? } }\n"),
        ),
        (
            "fn f(s: S) -> i64 {\n  match s {}\n}\n",
            Some("fn f(s: S) -> i64 {\n  match s {\n    dot(x) => ?,\n    line(a, b) => ?,\n    none => ?,\n  }\n}\n"),
        ),
        (
            "fn f(s: S) -> i64 { let dot(x) = s; x }\n",
            Some("fn f(s: S) -> i64 { let dot(x) = s else { line(a, b) => ?, none => ? }; x }\n"),
        ),
        // What is missing is in a field.
        ("type O { some(s: S), nothing }\nfn f(o: O) -> i64 { match o { some(dot(x)) => x, nothing => 0 } }\n", None),
        (
            "fn f(l: list.List(i64)) -> list.List(i64) { l }\n",
            Some("import \"std/list.vow\";\n\nHERE\nfn f(l: list.List(i64)) -> list.List(i64) { l }\n"),
        ),
        ("fn f() -> i64 { other.one() }\n", Some("import \"other.vow\";\n\nHERE\nfn f() -> i64 { other.one() }\n")),
        ("fn f() -> i64 { circle.one() }\n", None),
        ("fn f() -> i64 { nowhere.one() }\n", None),
        ("type K { k(n: i64) } derive (hash)\n", Some("import \"std/hash.vow\";\n\nHERE\ntype K { k(n: i64) } derive (hash)\n")),
        ("fn g() -> i64 { 1 }\nfn f() -> i64 { g + g }\n", Some("fn g() -> i64 { 1 }\nfn f() -> i64 { g() + g }\n")),
        ("fn f() -> S { S.none() }\n", Some("fn f() -> S { S.none }\n")),
        ("fn f(s: S) -> i64 { match s { S.none => 1, _ => 2 } }\n", Some("fn f(s: S) -> i64 { match s { none => 1, _ => 2 } }\n")),
        // `none` is a constructor of the type of the field, and `size` a constant: neither can be a variable of a pattern.
        (
            "const size: i64 = 3;\ntype O { some(none: S, size: i64, k: i64), nothing }\nfn f(o: O) -> i64 { match o { nothing => 0 } }\n",
            Some(
                "const size: i64 = 3;\ntype O { some(none: S, size: i64, k: i64), nothing }\nfn f(o: O) -> i64 { match o { nothing => 0, some(none1, size1, k) => ? } }\n",
            ),
        ),
    ];
    for (text, expected) in cases {
        let text = format!("{shape}{text}");
        c.set(&uri, &text);
        let said = c.diagnostics(&uri);
        assert!(!said.is_empty(), "{text}");
        let range = c.bytes(&text, said[0].get("range"));
        let params = c.about(&uri, &format!(r#","range":{},"context":{{"diagnostics":[]}}"#, c.range(&text, &(range.start..range.start))));
        let actions = c.request("textDocument/codeAction", &params).expect("actions");
        let new = actions.items().first().map(|a| c.edited(a.get("edit"))[&uri].clone());
        let expected = expected.map(|e| match e.split_once("HERE\n") {
            Some((before, after)) => format!("{before}{shape}{after}"),
            None => format!("{shape}{e}"),
        });
        assert_eq!(new, expected, "{text}\n{said:?}");
        if let Some(new) = new {
            c.set(&uri, &new);
            let left = c.diagnostics(&uri);
            // Holes, or the second mistake.
            let code = said[0].get("code").as_str();
            assert!(left.len() < said.len() || left.iter().all(|d| d.get("code").as_str() == Some("E2001")), "{code:?}\n{new}\n{left:?}");
        }
    }
    c.shut_down();
}

/// Definitions and references go through all files, open or not, and into the library.
#[test]
fn places_in_other_files() {
    let folder = repository().join("examples/workspace");
    let mut c = Client::start(&folder, ALL, &[]);
    let path = folder.join("report.vow");
    let text = std::fs::read_to_string(&path).expect("a file");
    let uri = c.open(&path, &text);
    assert!(c.diagnostics(&uri).is_empty());
    let names = Names::of(text.as_str().into());
    let (import, _) = names.imports.iter().find(|i| i.0.starts_with("pkg:")).expect("a package").clone();
    let at = text.find(&import).expect("the import");
    let found = c.request("textDocument/definition", &c.at(&uri, at + 3, "")).expect("an answer");
    let rest = import.split_once('/').expect("a path").1;
    assert!(found.items()[0].get("uri").as_str().is_some_and(|u| u.ends_with(rest)), "{found:?}");
    // A name of a package: its declaration is there, and it is used in several files.
    let u = names
        .uses
        .iter()
        .find(|u| matches!(u.kind, UseKind::Path { variable: None }) && (u.path.starts_with("shapes.") || u.path.starts_with("numbers.")))
        .expect("a use");
    let found = c.request("textDocument/definition", &c.at(&uri, u.at().end, "")).expect("an answer");
    let place = &found.items()[0];
    let file = vow_lsp::server::path_of(place.get("uri").as_str().expect("a URI")).expect("a path");
    let there = std::fs::read_to_string(&file).expect("the file");
    let last = u.path.rsplit('.').next().expect("a name");
    assert!(there[c.bytes(&there, place.get("range"))].ends_with(last));
    let all =
        c.request("textDocument/references", &c.at(&uri, u.at().start, r#","context":{"includeDeclaration":true}"#)).expect("an answer");
    let mut files: Vec<&str> = all.items().iter().filter_map(|p| p.get("uri").as_str()).collect();
    files.dedup();
    assert!(files.len() > 1, "{files:?}");
    for p in all.items() {
        let file = vow_lsp::server::path_of(p.get("uri").as_str().expect("a URI")).expect("a path");
        let there = std::fs::read_to_string(file).expect("the file");
        assert!(there[c.bytes(&there, p.get("range"))].ends_with(last));
    }
    // The library is in the compiler; the server writes the file for the editor.
    let library = c.open(&folder.join("new.vow"), "import \"std/list.vow\";\nfn f(l: list.List(i64)) -> i64 { 1 }\n");
    let at = c.texts[&library].0.find("List(").expect("the type");
    let found = c.request("textDocument/definition", &c.at(&library, at, "")).expect("an answer");
    let place = found.items()[0].clone();
    let path = vow_lsp::server::path_of(place.get("uri").as_str().expect("a URI")).expect("a path");
    let there = std::fs::read_to_string(&path).expect("the file");
    assert_eq!(there, std::fs::read_to_string(repository().join("std/list.vow")).expect("the module"));
    assert_eq!(&there[c.bytes(&there, place.get("range"))], "list.List");
    // Opened there, it has no diagnostics: it is no program of the user's.
    let copy = c.open(&path, &format!("{there}\nfn broken"));
    assert!(c.diagnostics(&copy).is_empty());
    let symbols = c.request("workspace/symbol", r#"{"query":"area"}"#).expect("symbols");
    assert!(
        !symbols.items().is_empty() && symbols.items().iter().all(|s| s.get("name").as_str().is_some_and(|n| n.contains("area"))),
        "{symbols:?}"
    );
    c.shut_down();
}

/// The copies of the library are known when the user's cache is behind a link, whose name no canonical path has.
#[test]
#[cfg(unix)]
fn a_cache_behind_a_link() {
    let dir = directory("link");
    std::fs::create_dir_all(dir.join("cache")).expect("a directory");
    std::os::unix::fs::symlink(dir.join("cache"), dir.join("link")).expect("a link");
    let mut c = Client::start(&dir, ALL, &[("XDG_CACHE_HOME", dir.join("link").to_str().expect("a path"))]);
    let text = "import \"std/list.vow\";\nfn f(l: list.List(i64)) -> i64 { 1 }\n";
    let uri = c.open(&dir.join("new.vow"), text);
    let found = c.request("textDocument/definition", &c.at(&uri, text.find("List(").expect("the type"), "")).expect("an answer");
    let path = vow_lsp::server::path_of(found.items()[0].get("uri").as_str().expect("a URI")).expect("a path");
    let copy = c.open(&path, "fn broken");
    assert!(c.diagnostics(&copy).is_empty());
    c.shut_down();
}

/// A message about a query points into the text of the query as that of `vow check` does (`wrong_calls_say_where` in sql_check.rs), also
/// after an edit that moves it.
#[test]
fn a_wrong_query_is_shown_in_its_text() {
    let path = repository().join("crates/cli/tests/db/check/places.vow");
    let text = std::fs::read_to_string(&path).expect("a file");
    let mut c = Client::start(&repository(), "{}", &[]);
    let uri = c.open(&path, &text);
    for text in [text.clone(), format!("// é𝕏\n\n{}", text.replace("select nme", "select   nme"))] {
        c.set(&uri, &text);
        let ours = c.diagnostics(&uri);
        let ours = said(&c, &path, &text, &ours);
        let theirs = shown(&text, &path, fresh(&path, &path.to_string_lossy(), &HashMap::from([(path.clone(), text.clone())]), false));
        let places = |all: &[Said]| all.iter().map(|d| (d.code.clone(), d.range)).collect::<Vec<_>>();
        assert_eq!(places(&ours), places(&theirs));
        let wrong = ours.iter().filter(|d| text[d.range.0 as usize..d.range.1 as usize] == *"nme").count();
        assert_eq!((ours.len(), wrong), (20, 5), "{ours:#?}");
    }
    c.shut_down();
}

/// What a `vow.pkg` does not allow is shown where the program reaches it, as `vow check` says it, and the
/// file numbers of the session, which has other files open, do not matter.
#[test]
fn what_a_package_does_not_allow() {
    let folder = directory("allowed").canonicalize().expect("a directory");
    let write = |name: &str, text: &str| {
        let path = folder.join(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(&path, text).expect("a file");
        path
    };
    write("dep/vow.pkg", "package dep\nversion 0.1.0\n");
    write("dep/dep.vow", "import \"std/time.vow\";\nproc dep.now() -> i64 { time.now() }\nproc dep.say() -> Unit { io.print_i64(1) }\n");
    write("app/vow.pkg", "package app\nversion 0.1.0\nallow output\ndep dep path \"../dep\" allow none\n");
    write("app/vow.lock", "// Written by `vow fetch`. Do not edit.\nlock 1\npath dep \"../dep\" version 0.1.0 deps\n");
    let other = write("app/other.vow", "import \"std/list.vow\";\nfn app.f(l: list.List(i64)) -> i64 { 1 }\n");
    let main = write("app/main.vow", "import \"pkg:dep/dep.vow\";\nimport \"std/option.vow\";\nproc main() -> i64 { dep.now() }\n");
    let mut c = Client::start(&folder.join("app"), ALL, &[]);
    c.open(&other, &std::fs::read_to_string(&other).expect("a file"));
    let text = std::fs::read_to_string(&main).expect("a file");
    let uri = c.open(&main, &text);
    let mut open = HashMap::from([(main.clone(), text.clone())]);
    let want = shown(&text, &main, fresh(&main, &main.to_string_lossy(), &open, true));
    assert_eq!(want.iter().map(|d| d.message.as_str()).collect::<Vec<_>>(), ["package `app` reaches `clock`, which is not allowed"]);
    let found = c.diagnostics(&uri);
    assert_eq!(said(&c, &main, &text, &found), want);
    assert_eq!(&text[want[0].range.0 as usize..want[0].range.1 as usize], "dep.now()");
    // What the dependency may not do is said at the dependency's own text; here at the start of the file.
    let text = text.replace("dep.now()", "let u = dep.say(); 0");
    c.set(&uri, &text);
    let found = c.diagnostics(&uri);
    open.insert(main.clone(), text.clone());
    assert_eq!(said(&c, &main, &text, &found), shown(&text, &main, fresh(&main, &main.to_string_lossy(), &open, true)));
    c.set(&uri, &text.replace("let u = dep.say(); 0", "io.print_i64(2); 0"));
    assert!(c.diagnostics(&uri).is_empty());
    c.shut_down();
}

/// Which type a constructor belongs to is found in files that nobody has open, also when their
/// names are those of modules that they do not import, and in the parts that are right of a file
/// that is not.
#[test]
fn references_in_files_that_are_not_open() {
    let dir = directory("references");
    let shop = "type shop.Box : Type {\n  full(n: i64),\n  empty, // here\n}\n";
    let uses = "fn NAME(b: shop.Box) -> i64 {\n  match b {\n    full(n) => n,\n    empty => 0, // here\n  }\n}\n";
    let other =
        "type Bag : Type { full(n: i64), empty }\nfn bag(b: Bag) -> i64 {\n  match b {\n    full(n) => n,\n    empty => 0,\n  }\n}\n";
    let of = |name: &str| uses.replace("NAME", name);
    let texts = [
        ("a.vow", format!("import \"std/heap.vow\";\nimport \"shop.vow\";\n{other}{}", of("take"))),
        ("collides.vow", format!("import \"shop.vow\";\nfn heap.size(n: i64) -> i64 {{ n }}\n{other}{}", of("take"))),
        ("only_other.vow", format!("import \"shop.vow\";\n{other}")),
        ("wrong.vow", format!("import \"shop.vow\";\nfn wrong() -> i64 {{ true }}\n{other}{}", of("take"))),
    ];
    std::fs::write(dir.join("shop.vow"), shop).expect("a file");
    for (name, text) in &texts {
        std::fs::write(dir.join(name), text).expect("a file");
    }
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&dir.join("shop.vow"), shop);
    let at = shop.find("empty").expect("the constructor");
    let expected: Vec<(String, usize)> = [("shop.vow", shop)]
        .into_iter()
        .chain(texts.iter().map(|(n, t)| (*n, t.as_str())))
        .flat_map(|(name, text)| text.lines().enumerate().filter(|(_, l)| l.ends_with("// here")).map(move |(i, _)| (name.to_string(), i)))
        .collect();
    assert_eq!(expected.len(), 4);
    for (name, text) in &texts {
        let path = dir.join(name);
        let codes: Vec<String> = fresh(&path, &path.to_string_lossy(), &HashMap::new(), true).into_iter().map(|d| d.code).collect();
        assert_eq!(codes.is_empty(), *name != "wrong.vow", "{codes:?}\n{text}");
    }
    // The second time from what the first left.
    for _ in 0..2 {
        let all =
            c.request("textDocument/references", &c.at(&uri, at + 1, r#","context":{"includeDeclaration":true}"#)).expect("an answer");
        let mut found: Vec<(String, usize)> = Vec::new();
        for p in all.items() {
            let file = vow_lsp::server::path_of(p.get("uri").as_str().expect("a URI")).expect("a path");
            let text = std::fs::read_to_string(&file).expect("the file");
            let range = c.bytes(&text, p.get("range"));
            assert_eq!(&text[range.clone()], "empty");
            found.push((file.file_name().expect("a name").to_string_lossy().into_owned(), text[..range.start].matches('\n').count()));
        }
        found.sort();
        let mut expected = expected.clone();
        expected.sort();
        assert_eq!(found, expected);
    }
    // And they are renamed together.
    let edit = c.request("textDocument/rename", &c.at(&uri, at + 1, r#","newName":"vacant""#)).expect("an answer");
    let changes = format!("{edit:?}").matches("vacant").count();
    assert_eq!(changes, expected.len(), "{edit:?}");
    c.shut_down();
}

/// The files of the workspace are its regular files, also behind a link that stays in it. A link to
/// something without an end, a pipe, or a file elsewhere is none of them.
#[cfg(unix)]
#[test]
fn what_is_no_file_of_the_workspace() {
    use std::os::unix::fs::symlink;
    let dir = directory("regular");
    let outside = directory("regular-outside");
    let text = "fn kept.one() -> i64 { 1 }\nfn two() -> i64 { kept.one() }\n";
    let other = "import \"a.vow\";\nfn NAME() -> i64 { kept.one() }\n";
    let write = |path: PathBuf, text: &str| std::fs::write(path, text).expect("a file");
    write(dir.join("a.vow"), text);
    std::fs::create_dir(dir.join(".kept")).expect("a directory");
    write(dir.join(".kept/in.vow"), &other.replace("a.vow", "../a.vow").replace("NAME", "kept.inside"));
    write(outside.join("out.vow"), &other.replace("a.vow", "../lsp-regular/a.vow").replace("NAME", "kept.outside"));
    symlink(dir.join(".kept/in.vow"), dir.join("in.vow")).expect("a link");
    symlink(outside.join("out.vow"), dir.join("out.vow")).expect("a link");
    symlink(dir.join("nowhere.vow"), dir.join("dangling.vow")).expect("a link");
    assert!(std::process::Command::new("mkfifo").arg(dir.join("pipe.vow")).status().expect("mkfifo runs").success());
    symlink(dir.join("pipe.vow"), dir.join("to_pipe.vow")).expect("a link");
    // Zeros are text, and would be read whole.
    let huge = std::fs::File::create(dir.join("huge.vow")).expect("a file");
    huge.set_len(vow_lsp::disk::MAX_SOURCE as u64 + 1).expect("a length");

    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&dir.join("a.vow"), text);
    let at = text.find("one").expect("the name");
    let name = |v: &Value| v.as_str().expect("a URI").rsplit('/').next().expect("a name").to_string();
    let all = c.request("textDocument/references", &c.at(&uri, at, r#","context":{"includeDeclaration":true}"#)).expect("an answer");
    let mut found: Vec<String> = all.items().iter().map(|p| name(p.get("uri"))).collect();
    found.sort();
    assert_eq!(found, ["a.vow", "a.vow", "in.vow"]);
    let all = c.request("workspace/symbol", r#"{"query":"kept."}"#).expect("an answer");
    let mut found: Vec<&str> = all.items().iter().map(|s| s.get("name").as_str().expect("a name")).collect();
    found.sort();
    assert_eq!(found, ["kept.inside", "kept.one"]);
    c.shut_down();
}

/// What a name means in a file whose program does not load is not known, and the client is told so.
#[test]
fn a_program_that_does_not_load_is_named() {
    let dir = directory("uncovered");
    let text = "fn one() -> i64 { 1 }\nfn two() -> i64 { one() }\n";
    let write = |name: &str, text: &[u8]| std::fs::write(dir.join(name), text).expect("a file");
    write("a.vow", text.as_bytes());
    write("good.vow", b"import \"a.vow\";\nfn b() -> i64 { one() }\n");
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&dir.join("a.vow"), text);
    let mut references = |at: usize| {
        let all = c.request("textDocument/references", &c.at(&uri, at, r#","context":{"includeDeclaration":true}"#)).expect("an answer");
        (all.items().len(), std::mem::take(&mut c.shown))
    };
    let (one, two) = (text.find("one").expect("a name"), text.find("two").expect("a name"));
    assert_eq!(references(one), (3, Vec::new()));
    // Such a file matters where it has the word, and not only in a comment.
    let cases: [(&str, &[u8], &str); 4] = [
        ("unfinished.vow", b"import \"a.vow\"\nfn c() -> i64 { one() } // two", "unfinished.vow:2: expected `;`"),
        ("gone.vow", b"import \"gone/a.vow\";\nfn c() -> i64 { one() } // two", "cannot read imported file"),
        ("package.vow", b"import \"pkg:a/a.vow\";\nfn c() -> i64 { one() } // two", "this file belongs to no package"),
        ("latin.vow", b"import \"a.vow\";\nfn c() -> i64 { one() } // two \xe9", "is not UTF-8 text"),
    ];
    for (name, broken, why) in cases {
        write(name, broken);
        let (places, shown) = references(one);
        assert!(places >= 3 && shown.len() == 1 && shown[0].contains(name) && shown[0].contains(why), "{places} {shown:?}");
        assert_eq!(references(two), (1, Vec::new()), "{name}");
        std::fs::remove_file(dir.join(name)).expect("it is there");
    }
    c.shut_down();
}

/// What one file says about another, and how it ends.
#[test]
fn files_that_import_each_other() {
    let dir = directory("imports");
    std::fs::write(dir.join("a.vow"), "fn one() -> i64 { true }\n").expect("a file");
    let mut c = Client::start(&dir, "{}", &[]);
    let main = c.open(&dir.join("main.vow"), "import \"a.vow\";\nfn two() -> i64 { one() + 1 }\n");
    assert!(c.diagnostics(&main).is_empty());
    let a = vow_lsp::server::uri_of(&dir.join("a.vow"));
    // The file is not open, and its error is shown there.
    c.request("textDocument/documentSymbol", &c.about(&main, "")).expect("an answer");
    assert_eq!(c.said[&a].1.len(), 1);
    // Opening it does not say it twice, and the editor's text counts, saved or not.
    assert_eq!(c.open(&dir.join("a.vow"), "fn one() -> i64 { true }\n"), a);
    assert_eq!(c.diagnostics(&a).len(), 1);
    c.change(&a, &[(18..22, "1")]);
    assert!(c.diagnostics(&a).is_empty());
    c.set(&a, "fn uno() -> i64 { 1 }\n");
    assert!(c.diagnostics(&a).is_empty());
    c.set(&main, "import \"a.vow\";\nfn two() -> i64 { one() + 2 }\n");
    assert_eq!(c.diagnostics(&main)[0].get("code").as_str(), Some("E1001"));
    // Closed without saving: the disk counts again.
    c.close(&a);
    c.set(&main, "import \"a.vow\";\nfn two() -> i64 { one() + 3 }\n");
    assert!(c.diagnostics(&main).is_empty());
    c.close(&main);
    c.request("workspace/symbol", r#"{"query":""}"#).expect("an answer");
    assert!(c.said[&a].1.is_empty() && c.said[&main].1.is_empty());
    c.shut_down();
}

/// The language grows, and a file can be of a newer compiler: what the server does not know, or
/// has no parser for, does not disturb the rest.
#[test]
fn unknown_forms_do_not_disturb_the_rest() {
    let dir = directory("forms");
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&dir.join("a.vow"), "");
    for form in [
        "derive Eq, Show for Shape;",
        "store fn cached(n: i64) -> i64 { n }",
        "module a.b { fn c() -> i64 { 1 } }",
        "@inline\nfn d(n: i64) -> i64 { n }",
        "type Alias = Shape;",
        "fn e(n: i64) -> i64 { while n < 1 { n } }",
        "fn while.x[T](n: i64) -> i64 { n |> f }",
        "const LIMIT: i64 = 5;",
        "\"text",
        "}}}) fn",
    ] {
        let text = format!("{SHAPES}{form}\nfn after(s: Shape, p: geo.Point) -> i64 {{ let q = p; q.x + geo.right(p) + true }}\n");
        c.set(&uri, &text);
        let of = |c: &mut Client, method: &str, word: &str, step: usize| {
            let at = text.rfind(word).expect("the word") + step;
            c.request(method, &c.at(&uri, at, "")).unwrap_or_else(|e| panic!("{form}: {e:?}"))
        };
        let hover = of(&mut c, "textDocument/hover", "q.x", 0);
        assert!(hover.at(&["contents", "value"]).as_str().is_some_and(|h| h.contains("q: geo.Point")), "{form}: {hover:?}");
        assert_eq!(of(&mut c, "textDocument/definition", "geo.right", 5).items().len(), 1, "{form}");
        assert_eq!(of(&mut c, "textDocument/completion", "q.x", 2).get("items").items().len(), 2, "{form}");
        // The error behind the form is still said.
        let all = c.diagnostics(&uri);
        let last = all.iter().map(|d| c.bytes(&text, d.get("range")).start).max();
        assert_eq!(last, text.rfind("true }"), "{form}: {all:?}");
    }
    c.shut_down();
}

#[test]
fn formatting() {
    let dir = directory("formatting");
    let mut c = Client::start(&dir, "{}", &[]);
    let uri = c.open(&dir.join("a.vow"), "// é\nfn  f( )->i64{1}\n\nfn g() -> i64 {\n  1\n}\n");
    let edits = c.request("textDocument/formatting", &c.about(&uri, "")).expect("an answer");
    assert_eq!(edits.items().len(), 1);
    let text = &c.texts[&uri].0;
    let mut new = text.clone();
    new.replace_range(c.bytes(text, edits.items()[0].get("range")), edits.items()[0].get("newText").as_str().expect("a text"));
    assert_eq!(new, "// é\nfn f() -> i64 { 1 }\n\nfn g() -> i64 { 1 }\n");
    c.set(&uri, "fn f( -> i64");
    assert_eq!(c.request("textDocument/formatting", &c.about(&uri, "")), Ok(Value::Null));
    c.shut_down();
}

/// A panic in a request or a check: an answer comes, and the server goes on.
#[test]
fn a_panic_is_answered() {
    let dir = directory("panic");
    let text = "fn a() -> i64 { true }\nfn b() -> i64 { a() }\nfn c() -> i64 { false }\n";
    if cfg!(debug_assertions) {
        let mut c = Client::start(&dir, "{}", &[("VOW_TEST_LSP_PANIC", "textDocument/hover")]);
        let uri = c.open(&dir.join("a.vow"), text);
        assert_eq!(c.request("textDocument/hover", &c.at(&uri, 3, "")).expect_err("it panics").0, INTERNAL);
        assert!(c.request("textDocument/definition", &c.at(&uri, 40, "")).is_ok());
        assert_eq!(c.diagnostics(&uri).len(), 2);
        c.shut_down();
        let mut c = Client::start(&dir, "{}", &[("VOW_TEST_LSP_PANIC", "a")]);
        let uri = c.open(&dir.join("a.vow"), text);
        let codes = |all: &[Value]| all.iter().map(|d| d.get("code").as_str().expect("a code").to_string()).collect::<Vec<_>>();
        let first = codes(&c.diagnostics(&uri));
        assert_eq!((first.len(), &*first[0]), (2, "E2099"));
        assert!(c.request("textDocument/hover", &c.at(&uri, 50, "")).is_ok());
        c.set(&uri, &text.replace("fn a", "fn x").replace("a()", "x()"));
        assert_eq!(codes(&c.diagnostics(&uri)), [&*first[1], &*first[1]]);
        c.shut_down();
        // In the front end, while nobody asks, and when somebody does.
        let mut c = Client::start(&dir, "{}", &[("VOW_TEST_LSP_PANIC", "text poison")]);
        let uri = c.open(&dir.join("a.vow"), text);
        assert_eq!(c.diagnostics(&uri).len(), 2);
        c.set(&uri, &format!("{text}// poison\n"));
        assert_eq!(codes(&c.diagnostics(&uri)), ["E2099"]);
        c.set(&uri, &format!("{text}// more poison\n"));
        for method in ["hover", "completion", "references", "definition"] {
            c.request(&format!("textDocument/{method}"), &c.at(&uri, 41, "")).ok();
        }
        assert_eq!(codes(&c.diagnostics(&uri)), ["E2099"]);
        // Another file, and this one without it.
        let other = c.open(&dir.join("b.vow"), text);
        assert_eq!(c.diagnostics(&other).len(), 2);
        c.set(&uri, text);
        assert_eq!(c.diagnostics(&uri).len(), 2);
        c.shut_down();
    }
}

#[test]
fn odd_clients() {
    let dir = directory("odd");
    let codes = |r: Result<Value, (i64, String)>| r.expect_err("an error").0;
    // Requests before `initialize`, and no `initialized` after it.
    let mut c = Client::spawn(&[]);
    assert_eq!(codes(c.request("textDocument/hover", "{}")), -32002);
    c.notify("textDocument/didOpen", r#"{"textDocument":{"uri":"file:///x.vow","version":1,"text":"fn"}}"#);
    c.request("initialize", r#"{"capabilities":{}}"#).expect("it starts");
    assert_eq!(codes(c.request("initialize", "{}")), -32600);
    let uri = c.open(&dir.join("a.vow"), "fn f() -> i64 { true }");
    assert_eq!(c.diagnostics(&uri).len(), 1);
    // Requests that do not exist, that lack something, and about files that are not open.
    assert_eq!(codes(c.request("textDocument/nothing", "{}")), -32601);
    assert_eq!(codes(c.request("$/nothing", "null")), -32601);
    c.notify("$/nothing", "null");
    for method in ["hover", "completion", "rename", "codeAction", "definition"] {
        let method = format!("textDocument/{method}");
        for params in [
            "null",
            "[]",
            "{}",
            r#"{"textDocument":{"uri":7}}"#,
            r#"{"textDocument":{"uri":"file:///nowhere.vow"},"position":{"line":0,"character":0}}"#,
            &c.about(&uri, ""),
        ] {
            assert_eq!(codes(c.request(&method, params)), -32602, "{method} {params}");
        }
        for place in [r#"{"line":-1,"character":0}"#, r#"{"line":0.5,"character":0}"#, r#"{"line":"0"}"#] {
            assert_eq!(codes(c.request(&method, &c.about(&uri, &format!(r#","position":{place}"#)))), -32602, "{method} {place}");
        }
    }
    // Places outside the text are moved to its end.
    let far = c.about(&uri, r#","position":{"line":9000000000,"character":9000000000}"#);
    c.request("textDocument/hover", &far).expect("an answer");
    // Changes that make no sense.
    c.notify("textDocument/didChange", r#"{"textDocument":{"uri":"file:///nowhere.vow","version":3},"contentChanges":[{"text":"x"}]}"#);
    for change in [
        "null",
        "[]",
        "[{}]",
        r#"[{"range":{"start":{"line":9,"character":9},"end":{"line":0,"character":0}},"text":"fn f() -> i64 { 1 }"}]"#,
    ] {
        c.notify(
            "textDocument/didChange",
            &format!(r#"{{"textDocument":{{"uri":{},"version":2}},"contentChanges":{change}}}"#, string(&uri)),
        );
    }
    c.texts.insert(uri.clone(), (String::new(), 2));
    // No JSON, no messages, wrong lengths.
    for bad in ["{", "tru", "\u{1}", "[1", r#"{"a":1}x"#, &"[".repeat(5000)] {
        assert!(c.send(bad));
        assert_eq!(c.error_without_id(), -32700, "{bad}");
    }
    for bad in ["[]", "1", "{}", r#"{"method":7}"#, r#"[{"jsonrpc":"2.0","id":1,"method":"shutdown"}]"#] {
        assert!(c.send(bad));
        assert_eq!(c.error_without_id(), -32600, "{bad}");
    }
    assert!(c.raw(b"garbage\r\nContent-Length: abc\r\n\r\n\r\n\r\nContent-Length: 0\r\n\r\n"));
    assert_eq!(c.error_without_id(), -32700);
    // An answer to nothing, and ids of all kinds.
    assert!(c.send(r#"{"jsonrpc":"2.0","id":77,"result":null}"#));
    assert!(c.send(r#"{"jsonrpc":"2.0","id":"a\"b","method":"shutdown"}"#));
    assert_eq!(codes(c.request("textDocument/hover", "{}")), -32600);
    c.notify("exit", "null");
    assert_eq!(c.wait(), Some(0));

    // `exit` without `shutdown`, and an input that ends.
    let mut c = Client::spawn(&[]);
    c.notify("exit", "null");
    assert_eq!(c.wait(), Some(1));
    assert_eq!(Client::spawn(&[]).end(), Some(1));
    let mut c = Client::start(&dir, "{}", &[]);
    c.open(&dir.join("a.vow"), "fn f() -> i64 { 1 }");
    c.raw(b"Content-Length: 100\r\n\r\n{\"jsonrpc\"");
    assert_eq!(c.end(), Some(1));
}

#[test]
fn a_huge_message_is_left_out() {
    let dir = directory("huge");
    let mut c = Client::start(&dir, "{}", &[]);
    let uri = c.open(&dir.join("a.vow"), "fn f() -> i64 { true }");
    let size = vow_lsp::rpc::MAX_MESSAGE + 1;
    assert!(c.raw(format!("Content-Length: {size}\r\n\r\n").as_bytes()));
    let piece = vec![b' '; 1 << 20];
    for _ in 0..size / piece.len() {
        assert!(c.raw(&piece));
    }
    assert!(c.raw(b"x"));
    assert_eq!(c.error_without_id(), -32600);
    assert_eq!(c.diagnostics(&uri).len(), 1);
    // One that is just large is read: comments of some megabytes.
    let text = format!("{}fn f() -> i64 {{ true }}", "// é a comment\n".repeat(200_000));
    c.set(&uri, &text);
    assert_eq!(c.diagnostics(&uri).len(), 1);
    c.shut_down();
}

/// The client no longer reads: the server ends with the first thing that it cannot say. That may not be its first
/// answer, because a process that another test has just started holds the other end of the pipe until it is a program.
#[test]
fn a_client_that_is_gone() {
    use std::io::{Read, Write};
    use std::time::{Duration, Instant};
    let mut child = std::process::Command::new(env!("CARGO_BIN_EXE_vow"))
        .arg("lsp")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("vow lsp starts");
    drop(child.stdout.take());
    let mut input = child.stdin.take().expect("its input");
    let body = r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#;
    let end = Instant::now() + Duration::from_secs(120);
    let status = loop {
        // It may be gone before it has read this. A second `initialize` is answered, too.
        let _ = write!(input, "Content-Length: {}\r\n\r\n{body}", body.len());
        let _ = input.flush();
        std::thread::sleep(Duration::from_millis(20));
        if let Some(status) = child.try_wait().expect("its status") {
            break status;
        }
        if Instant::now() > end {
            let _ = child.kill();
            panic!("the server goes on without a client");
        }
    };
    let mut said = String::new();
    child.stderr.take().expect("its errors").read_to_string(&mut said).expect("text");
    assert_eq!((status.code(), &*said), (Some(1), ""));
}

/// A request that is cancelled stops, and one about an old text says so. Neither disturbs others.
#[test]
fn cancelled_requests_stop() {
    let dir = directory("cancel");
    let mut c = Client::start(&dir, "{}", &[]);
    let path = repository().join("std/tls.vow");
    let text = std::fs::read_to_string(&path).expect("a file");
    let uri = c.open(&dir.join("tls.vow"), &text);
    // The type of a variable in the last declaration.
    let end = Names::of(text.as_str().into()).binders.last().expect("a variable").at.start;
    let slow = c.at(&uri, end, "");
    // An old text: everything has to be checked first, and that takes longer than a change waits.
    let old = c.ask("textDocument/hover", &slow);
    c.change(&uri, &[(0..0, "// a\n")]);
    assert_eq!(c.answer(old).expect_err("an old text").0, -32801);
    let slow = c.at(&uri, end + 5, "");
    let first = c.ask("textDocument/hover", &slow);
    let second = c.ask("textDocument/hover", &slow);
    let start = std::time::Instant::now();
    c.notify("$/cancelRequest", &format!(r#"{{"id":{second}}}"#));
    c.notify("$/cancelRequest", &format!(r#"{{"id":{first}}}"#));
    c.notify("$/cancelRequest", r#"{"id":"nothing"}"#);
    assert_eq!(c.answer(first).expect_err("cancelled").0, -32800);
    assert_eq!(c.answer(second).expect_err("cancelled").0, -32800);
    let cancelled = start.elapsed();
    let start = std::time::Instant::now();
    assert!(c.request("textDocument/hover", &c.at(&uri, end + 5, "")).is_ok());
    assert!(cancelled < start.elapsed().max(std::time::Duration::from_secs(3)), "{cancelled:?}");
    c.shut_down();
}

/// Thousands of changes: what is kept has a limit.
#[test]
fn a_long_session_has_bounded_memory() {
    let resident = |id: u32| -> Option<usize> {
        let status = std::fs::read_to_string(format!("/proc/{id}/status")).ok()?;
        status.lines().find_map(|l| l.strip_prefix("VmRSS:"))?.trim().trim_end_matches("kB").trim().parse().ok()
    };
    let dir = directory("long");
    let mut c = Client::start(&dir, "{}", &[]);
    let start = std::fs::read_to_string(repository().join("std/list.vow")).expect("a file").replace("list.", "rows.");
    let uri = c.open(&dir.join("a.vow"), &start);
    let mut early = None;
    for i in 0..1500 {
        // Always another text and another declaration.
        let text = format!("{start}\nfn extra{i}(n: i64) -> i64 {{ n + {i} }}\nfn more{i}(l: rows.List(i64)) -> rows.List(i64) {{ l }}\n");
        c.set(&uri, &text);
        // An editor asks for the colours of every version.
        c.request("textDocument/semanticTokens/full", &c.about(&uri, "")).expect("tokens");
        if i % 10 == 0 {
            c.request("textDocument/hover", &c.at(&uri, text.len() - 5, "")).ok();
        }
        assert!(c.diagnostics(&uri).is_empty());
        if i == 50 {
            early = resident(c.id());
        }
    }
    if let (Some(early), Some(late)) = (early, resident(c.id())) {
        assert!(late < early + 20_000, "{early} kB after 50 changes, {late} kB after 1500");
    }
    c.shut_down();
}

/// The words of the text and what they are.
#[test]
fn semantic_tokens() {
    tokens_are(
        "// é\ntype T { t(x: i64) } derive (eq)\nproc f(a: T) -> i64 { let b = a.x; g.h(b) + 1 }\nrec { proc r() -> Unit { r() } }\n\
         service S { op(n: i64) -> T = r }\nproc s(needs: i64) -> i64 needs S { provide S { op(n) => S.op(needs) } { 1 } }\nfn q() -> T { op(1)? + ? }\n",
        "// é:comment type:keyword T:type! t:enumMember! x:property! derive:keyword eq:function! proc:keyword f:function! a:parameter! T:type ->:operator \
         let:keyword b:variable! =:operator a:parameter x:property b:variable +:operator 1:number \
         rec:keyword proc:keyword r:function! ->:operator r:function \
         service:keyword S:namespace! op:function! n:parameter! ->:operator T:type =:operator r:function \
         proc:keyword s:function! needs:parameter! ->:operator needs:keyword S:namespace \
         provide:keyword S:namespace op:function n:parameter! =>:operator S:namespace op:function needs:parameter 1:number \
         fn:keyword q:function! ->:operator T:type 1:number ?:operator +:operator ?:macro",
    );
}

#[test]
fn semantic_tokens_of_short_forms() {
    tokens_are(
        "proc f(ref a: Array(i64, 3), n: i64) where lo: 0 <= n, n < 3 {\nprint_line($\"n {n + 0x1f} {{ {a[n]}\");\n}\nfn where(where: i64) -> i64 { where }\n",
        "proc:keyword f:function! ref:keyword a:parameter! Array:type 3:number n:parameter! where:keyword lo:parameter! 0:number <=:operator n:parameter n:parameter <:operator 3:number \
         print_line:function $\"n {:string n:parameter +:operator 0x1f:number } {{ {:string a:parameter n:parameter }\":string \
         fn:keyword where:function! where:parameter! ->:operator where:parameter",
    );
    // Next to services and `?`.
    tokens_are(
        "service S { op(n: i64) -> R where 0 <= n = r }\nproc s(ref a: Array(i64, 3)) where a[0] < 3, needs S { print($\"{S.op(a[0])?}\"); }\n",
        "service:keyword S:namespace! op:function! n:parameter! ->:operator where:keyword 0:number <=:operator n:parameter =:operator \
         proc:keyword s:function! ref:keyword a:parameter! Array:type 3:number where:keyword a:parameter 0:number <:operator 3:number needs:keyword S:namespace \
         print:function $\"{:string S:namespace op:function a:parameter 0:number ?:operator }\":string",
    );
}

/// `for`, `in`, `with { .. }`, the name of the last arm and refinement types.
#[test]
fn semantic_tokens_of_rounds_and_refinements() {
    tokens_are(
        "type M = i64 where 0 < self derive (eq)\ntype P { p(x: i64) }\nproc f(n: i64, q: P, in: P) {\nfor i in 0..n with s: i64 = n where 0 <= s { if i in 1..=2 { s } else { s } };\nlet r = q with { x = q.x };\nmatch r { other => print(other.x) };\nmatch ref in { p(x) => print(x) }\n}\n",
        "type:keyword M:type! =:operator where:keyword 0:number <:operator self:keyword derive:keyword eq:function! \
         type:keyword P:type! p:enumMember! x:property! \
         proc:keyword f:function! n:parameter! q:parameter! P:type in:parameter! P:type \
         for:keyword i:variable! in:keyword 0:number ..:operator n:parameter with:keyword s:variable! =:operator n:parameter where:keyword 0:number <=:operator s:variable \
         if:keyword i:variable in:keyword 1:number ..=:operator 2:number s:variable else:keyword s:variable \
         let:keyword r:variable! =:operator q:parameter with:keyword x:property =:operator q:parameter x:property \
         match:keyword r:variable other:variable! =>:operator print:function other:variable x:property \
         match:keyword ref:keyword in:parameter p:enumMember x:variable! =>:operator print:function x:variable",
    );
}

/// What the server knows of names in them.
#[test]
fn names_in_rounds_and_refinements() {
    const LIB: &str = "import \"std/vec.vow\";\ntype P { p(x: i64, y: i64) }\ntype M = i64 where 0 < self\n";
    let dir = directory("rounds");
    let mut c = Client::start(&dir, r#"{"textDocument":{"hover":{"contentFormat":["plaintext"]}}}"#, &[]);
    let uri = c.open(&dir.join("a.vow"), LIB);
    let mut ask = |method: &str, more: &str| {
        let (text, at) = cursor(&format!("{LIB}{more}"));
        c.set(&uri, &text);
        c.request(method, &c.at(&uri, at, "")).expect("an answer")
    };
    let mut hover = |more: &str| ask("textDocument/hover", more).at(&["contents", "value"]).as_str().unwrap_or_default().to_string();
    assert_eq!(hover("proc f(n: i64) { for i in 0..n { print(|i) } }"), "i: i64");
    assert_eq!(hover("proc f(n: i64) { for |i in 0..n { print(i) } }"), "i: i64");
    assert_eq!(hover("proc f(n: i64) { for i in 0..|n { print(i) } }"), "n: i64");
    assert_eq!(hover("proc f(ref v: vec.Vec(P)) { for q in v { print(|q.x) } }"), "q: P");
    assert_eq!(hover("proc f(ref v: vec.Vec(P)) { for q in v { print(q.|x) } }"), "x: i64");
    assert_eq!(hover("fn f(q: P) -> P { q with { |x = 3 } }"), "p(x: i64, y: i64)");
    assert_eq!(hover("fn f(q: i64) -> i64 { match q { 0 => 1, other => |other } }"), "other: i64");
    assert!(hover("fn f(q: M) -> |M { q }").contains("type M = i64 where 0 < self"));
    assert_eq!(hover("type A = P where 0 < self.|x && self.y < 9"), "x: i64");
    // A last arm that another file declares is that, and no name for the value.
    assert_eq!(hover("fn f(q: i64) -> i64 { match q { 0 => 1, vec => |vec } }"), "vec: i64");
    let mut labels = |more: &str| {
        let found = ask("textDocument/completion", more);
        let found = found.get("items").items().iter().map(|i| i.get("label").as_str().expect("a label").to_string());
        found.collect::<Vec<String>>()
    };
    assert_eq!(labels("fn f(q: P) -> P { q with { x|"), ["x"]);
    assert_eq!(labels("fn f(q: P) -> P { q with { x = 1, | } }"), ["y"]);
    assert_eq!(labels("proc f(alpha: P) { for beta in 0..alp|"), ["alpha"]);
    assert_eq!(labels("proc f(alpha: P) { for beta in 0..3 { print(bet|"), ["beta"]);
    let mut rename = |more: &str, new: &str| {
        let (text, at) = cursor(&format!("{LIB}{more}"));
        c.set(&uri, &text);
        let edit = c.request("textDocument/rename", &c.at(&uri, at, &format!(r#","newName":{}"#, string(new)))).expect("an answer");
        c.edited(&edit)[&uri].clone()
    };
    let without = |text: String| text.strip_prefix(LIB).expect("the rest").to_string();
    assert_eq!(
        without(rename("proc f(n: i64) { for |i in 0..n with s: i64 = n where i <= n { if i == s { 1 } else { s } }; }", "k")),
        "proc f(n: i64) { for k in 0..n with s: i64 = n where k <= n { if k == s { 1 } else { s } }; }"
    );
    assert_eq!(
        without(rename("fn f(q: i64) -> i64 { match q { 0 => 1, other => oth|er } }", "rest")),
        "fn f(q: i64) -> i64 { match q { 0 => 1, rest => rest } }"
    );
    assert_eq!(
        rename("type A = P where 0 < self.|x\nfn f(a: A) -> i64 { a.x }", "left"),
        format!("{}type A = P where 0 < self.left\nfn f(a: A) -> i64 {{ a.left }}", LIB.replace("p(x:", "p(left:"))
    );
    assert_eq!(
        rename("fn f(q: P) -> P { q with { x = q.|x } }", "left"),
        format!("{}fn f(q: P) -> P {{ q with {{ left = q.left }} }}", LIB.replace("p(x:", "p(left:"))
    );
    c.shut_down();
}

fn tokens_are(text: &str, expected: &str) {
    static COUNT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let dir = directory(&format!("tokens{}", COUNT.fetch_add(1, std::sync::atomic::Ordering::SeqCst)));
    let mut c = Client::start(&dir, "{}", &[]);
    let uri = c.open(&dir.join("a.vow"), text);
    let found = c.request("textDocument/semanticTokens/full", &c.about(&uri, "")).expect("an answer");
    let lines: Vec<&str> = text.lines().collect();
    let (mut line, mut unit) = (0, 0);
    let mut words = Vec::new();
    for t in found.get("data").items().chunks(5) {
        let n: Vec<usize> = t.iter().map(|v| usize::try_from(v.as_int().expect("a number")).expect("a number")).collect();
        (line, unit) = (line + n[0], if n[0] == 0 { unit + n[1] } else { n[1] });
        let word: String = lines[line].chars().skip(unit).take(n[2]).collect();
        words.push(format!("{word}:{}{}", vow_lsp::paint::KINDS[n[3]].1, if n[4] == 1 { "!" } else { "" }));
    }
    assert_eq!(words.join(" "), expected);
    assert_eq!(c.encoding, Encoding::Utf16);
    c.shut_down();
}

/// How long the largest file of the library takes. A measurement, so it is run by hand:
/// `cargo test --release -p vow-cli --test lsp -- --ignored --nocapture latency`.
#[test]
#[ignore = "a measurement"]
fn latency() {
    use std::time::{Duration, Instant};
    fn row(what: &str, mut times: Vec<Duration>) {
        times.sort();
        let at = |part: usize| times[(times.len() - 1) * part / 100].as_secs_f64() * 1000.0;
        println!("| {what} | {} | {:.0} | {:.0} | {:.0} |", times.len(), at(50), at(90), at(100));
    }
    let dir = directory("latency");
    let cache = dir.join("cache");
    let path = repository().join("std/tls.vow");
    let text = std::fs::read_to_string(&path).expect("a file");
    println!("| {} lines | n | median ms | 90 % | longest |\n|---|---|---|---|---|", text.lines().count());
    // The first time and with what the first left on disk.
    let variables = [("VOW_CACHE_DIR", cache.to_str().expect("a path"))];
    let mut client = None;
    for what in ["open, nothing checked before", "open, checked before"] {
        let mut c = Client::start(&dir, ALL, &variables);
        let start = Instant::now();
        let uri = c.open(&path, &text);
        assert!(c.diagnostics(&uri).is_empty());
        row(what, vec![start.elapsed()]);
        client = Some((c, uri));
    }
    let (mut c, uri) = client.expect("a client");
    let names = Names::of(text.as_str().into());
    let mut r = Random::new(5);
    let within: Vec<usize> = names.uses.iter().map(|u| u.at().end).collect();
    let timed = |c: &mut Client, method: &str, at: usize, more: &str| {
        let start = Instant::now();
        c.request(method, &c.at(&uri, at, more)).unwrap_or_else(|e| panic!("{method} at {at}: {e:?}"));
        start.elapsed()
    };
    let mut keys = Vec::new();
    let (mut broken, mut hover, mut complete) = (Vec::new(), Vec::new(), Vec::new());
    for _ in 0..60 {
        // A letter behind a name, which the program does not know then, and away again.
        let at = *r.pick(&within);
        c.change(&uri, &[(at..at, "x")]);
        let start = Instant::now();
        let mut first = c.request("textDocument/completion", &c.at(&uri, at + 1, ""));
        while matches!(first, Err((-32801, _))) {
            first = c.request("textDocument/completion", &c.at(&uri, at + 1, ""));
        }
        complete.push(start.elapsed());
        c.diagnostics(&uri);
        c.change(&uri, &[(at..at + 1, "")]);
        let start = Instant::now();
        assert!(c.diagnostics(&uri).is_empty());
        keys.push(start.elapsed());
        // The same without a request in between, and then a hover.
        c.change(&uri, &[(at..at, "x")]);
        let start = Instant::now();
        c.diagnostics(&uri);
        broken.push(start.elapsed());
        c.change(&uri, &[(at..at + 1, "")]);
        hover.push(timed(&mut c, "textDocument/hover", at, ""));
        c.diagnostics(&uri);
    }
    row("keystroke that breaks a declaration, to the diagnostics", broken);
    row("keystroke that repairs it, to the diagnostics", keys);
    row("completion right after a keystroke", complete);
    row("hover right after a keystroke", hover);
    // Another number in a body: it parses, and the declaration and its users are checked again.
    let numbers: Vec<usize> =
        names.tokens.iter().filter(|t| matches!(t.tok, vow_syntax::Tok::Int(_))).map(|t| t.span.end as usize).collect();
    let (mut values, mut slow) = (Vec::new(), Vec::new());
    for _ in 0..60 {
        let at = *r.pick(&numbers);
        c.change(&uri, &[(at..at, "7")]);
        let start = Instant::now();
        c.diagnostics(&uri);
        values.push(start.elapsed());
        let name = names.item_at(at).and_then(|i| names.items[i].name.as_ref()).map_or("", |n| &n.0);
        slow.push((start.elapsed().as_millis(), name));
        c.change(&uri, &[(at..at + 1, "")]);
        c.diagnostics(&uri);
    }
    row("keystroke in a number, to the diagnostics", values);
    slow.sort();
    for (method, more) in [
        ("hover", ""),
        ("completion", ""),
        ("signatureHelp", ""),
        ("definition", ""),
        ("references", r#","context":{"includeDeclaration":true}"#),
    ] {
        let times = (0..60).map(|_| timed(&mut c, &format!("textDocument/{method}"), *r.pick(&within), more)).collect();
        row(method, times);
    }
    for method in ["semanticTokens/full", "documentSymbol", "formatting"] {
        let times = (0..10).map(|_| {
            let start = Instant::now();
            c.request(&format!("textDocument/{method}"), &c.about(&uri, "")).expect("an answer");
            start.elapsed()
        });
        row(method, times.collect());
    }
    println!("\nThe slowest numbers, in milliseconds: {:?}", slow.iter().rev().take(12).collect::<Vec<_>>());
    c.shut_down();
}
