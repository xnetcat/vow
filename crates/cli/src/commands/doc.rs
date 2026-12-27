//! `vow doc [FILE...]`: what a package has for others, as pages or as Markdown, from the comments and signatures in its files and from
//! what the checkers know: the facts that are proved about each function, what it assumes, and what it reaches of the system. Examples in the
//! comments are checked, and run if they do nothing outside of their process (`doc/examples.rs`).

mod comment;
mod examples;
mod pages;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::Range;
use std::path::{Path, PathBuf};

use vow_core::{Decl, Diag, Name, Span, Term};
use vow_lsp::names::{Names, SiteKind, UseKind};
use vow_lsp::outline::Kind;
use vow_lsp::session::Session;

use super::test::package_files;
use super::{guide, project, Failure};
use crate::effects::Effects;
use crate::files::{own_place, write_file};
use crate::json::Json;
use crate::load::{self, LIBRARY};
use crate::{axioms_used, check_tests, module_name, new_checker, render, say, Checked, FIRST_USER_FILE, STD_MODULES};

struct Args {
    files: Vec<String>,
    out: PathBuf,
    /// Whether `-o` named that.
    named: bool,
    markdown: bool,
    check: bool,
    /// Whether examples are run whatever they do.
    every: bool,
    json: bool,
    cache: bool,
}

/// A file with declarations for others.
struct Module {
    /// `deque` for `std/deque.vow`: what its page is called, and most of its declarations begin with.
    name: String,
    /// As it is imported or named.
    file: String,
    comment: String,
    entries: Vec<Entry>,
}

/// A declaration.
struct Entry {
    name: String,
    kind: Kind,
    line: usize,
    signature: Vec<Piece>,
    comment: String,
    /// Of a type: what `derive` wrote, each with its signature.
    derived: Vec<(String, String)>,
    /// Whether it is a `fn` whose result is an equation, as `a <= b` is one: a proof.
    law: bool,
    /// The laws about it, as places in [`Doc`].
    laws: Vec<Target>,
    axioms: Vec<String>,
    /// The laws of what is built into the language that it needs.
    built_in: Vec<String>,
    /// Of a `proc`: what it reaches of the system.
    reaches: Vec<&'static str>,
}

/// A part of a signature, and the declaration that it names.
struct Piece {
    text: String,
    to: Option<Target>,
}

/// A module and an entry of it.
type Target = (usize, usize);

struct Doc {
    title: String,
    modules: Vec<Module>,
    /// Where each name is described: declarations, constructors, and what `derive` wrote.
    places: HashMap<String, Target>,
    /// How many were tried, and those that were only checked.
    examples: usize,
    not_run: Vec<examples::NotRun>,
}

impl Doc {
    fn entry(&self, (m, e): Target) -> &Entry {
        &self.modules[m].entries[e]
    }
}

fn parse(argv: &[String]) -> Result<Args, Failure> {
    let mut a = Args {
        files: Vec::new(),
        out: PathBuf::from("doc"),
        named: false,
        markdown: false,
        check: false,
        every: false,
        json: false,
        cache: true,
    };
    let mut it = argv.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "-o" => {
                a.out = it.next().ok_or_else(|| Failure::Usage("missing value for `-o`".into()))?.into();
                a.named = true;
            }
            "--markdown" => a.markdown = true,
            "--check" => a.check = true,
            "--run-examples" => a.every = true,
            "--json" => a.json = true,
            "--no-cache" => a.cache = false,
            s if s.starts_with('-') => return Err(Failure::Usage(format!("unknown option `{s}`"))),
            s => a.files.push(s.to_string()),
        }
    }
    Ok(a)
}

/// Whether a file of a package is there for others: it declares something that is no test, no measurement and no program.
fn for_others(text: &str) -> bool {
    let names = vow_lsp::outline::names(text);
    let own = |n: &String| !n.starts_with("test.") && !n.starts_with(vow_syntax::BENCH);
    names.iter().any(own) && !names.iter().any(|n| n == "main" || n.starts_with("test."))
}

/// The lines of comment that a file begins with, when they belong to no declaration.
fn intro(names: &Names) -> String {
    let lines: Vec<&str> = names.text.lines().take_while(|l| l.starts_with("//")).collect();
    let end: usize = lines.iter().map(|l| l.len() + 1).sum();
    if names
        .items
        .iter()
        .any(|i| names.text.get(end..i.span.start).is_some_and(|t| t.trim().is_empty()) && !names.text[end..].starts_with('\n'))
    {
        return String::new();
    }
    lines.iter().map(|l| l[2..].strip_prefix(' ').unwrap_or(&l[2..]).trim_end()).collect::<Vec<_>>().join("\n")
}

/// The signature in pieces, with the names that it uses.
fn pieces(names: &Names, whole: Range<usize>, places: &HashMap<String, Target>, own: Target) -> Vec<Piece> {
    let mut out: Vec<Piece> = Vec::new();
    let mut at = whole.start;
    let mut put = |range: Range<usize>, to| {
        if !range.is_empty() {
            out.push(Piece { text: names.text[range].to_string(), to });
        }
    };
    for u in &names.uses {
        let range = u.at();
        if range.start < at || range.end > whole.end || u.kind != (UseKind::Path { variable: None }) {
            continue;
        }
        let Some(to) = places.get(&u.path).filter(|t| **t != own) else { continue };
        put(at..range.start, None);
        put(range.clone(), Some(*to));
        at = range.end;
    }
    put(at..whole.end, None);
    out
}

/// Whether what `d` gives is an equation. One of `Bool`s stands for a condition.
fn is_law(d: Option<&Decl>, name: &str) -> bool {
    d.and_then(|d| crate::effects::function(d, name)).is_some_and(|f| matches!(&*f.ret, Term::Eq { .. }))
}

/// The number of elements of the table `name`.
fn elements(checked: &Checked, name: &str) -> Option<i64> {
    let f = crate::effects::function(checked.checker.env().decl(name)?, name)?;
    let Term::App { arg, .. } = &*f.ret else { return None };
    if let Term::Int { value, .. } = &**arg {
        Some(*value)
    } else {
        None
    }
}

/// What the result of the function `name` is about.
fn subjects(d: &Decl, name: &str) -> Vec<Name> {
    let Some(f) = crate::effects::function(d, name) else { return Vec::new() };
    let result = vow_core::AxiomDecl { name: name.into(), ty: f.ret.clone(), span: Span::NONE };
    vow_kernel::deps(&Decl::Axiom(result))
}

/// What is known about a file that checks.
struct Known {
    shown: String,
    names: Names,
    derived: Vec<vow_syntax::Derived>,
    checked: Checked,
    loaded: load::Loaded,
}

/// The text of the module `file` of the library, unless there is a file of this name.
fn library(file: &str) -> Option<&'static str> {
    let name = file.strip_prefix(LIBRARY).filter(|_| !Path::new(file).exists())?;
    STD_MODULES.iter().find(|m| m.0 == name).map(|m| m.1)
}

fn known(file: &str, args: &Args) -> Result<Known, Box<Checked>> {
    let (root, text) = match library(file) {
        Some(text) => (String::from("doc.vow"), Some((format!("import \"{file}\";\n"), text.to_string()))),
        None => (file.to_string(), None),
    };
    let (own, text) = text.unzip();
    // It was read before.
    let loaded = load::load(&root, own, FIRST_USER_FILE).unwrap_or_else(|_| unreachable!("{file} was there a moment ago"));
    let text = text.or_else(|| loaded.files.first().map(|f| f.text.to_string())).unwrap_or_default();
    let checked = check_tests(new_checker(!args.cache, true), &loaded);
    if !checked.ok() {
        return Err(Box::new(checked));
    }
    let derived = super::lsp::derived_in(file, &text);
    Ok(Known { shown: file.to_string(), names: Names::of(text.as_str().into()), derived, checked, loaded })
}

fn module(k: &Known) -> Module {
    let effects = Effects::new(&k.checked, &k.loaded);
    let env = k.checked.checker.env();
    let line = |at: usize| render::position(&k.names.text, at).line;
    let entries = Session::symbols(&k.names).into_iter().filter_map(|s| {
        let kind = k.names.items[k.names.item_at(s.whole.start)?].kind;
        if kind == Kind::Bench || s.name == "main" || s.name.starts_with("test.") {
            return None;
        }
        let decl = env.decl(&s.name);
        // Those that somebody wrote, and those of the compiler about what is built in.
        let (axioms, laws): (Vec<String>, Vec<String>) = decl
            .map(|d| axioms_used(env, std::slice::from_ref(d)))
            .into_iter()
            .flat_map(|(own, theirs)| own.into_iter().chain(theirs))
            .filter(|a| *a != s.name)
            .partition(|a| env.decl(a).is_none_or(|d| !effects.is_library(d.span().file)));
        let reaches = match kind {
            Kind::Proc => effects.reach(&[Name::from(s.name.as_str())], &|_, _| false).kinds().iter().map(|k| k.word()).collect(),
            _ => Vec::new(),
        };
        let certain = |n: &str| s.children.iter().any(|c| matches!(c.kind, SiteKind::Derived { .. }) && c.name == n);
        Some(Entry {
            kind,
            line: line(s.at.start),
            signature: Vec::new(),
            comment: s.comment,
            derived: vow_lsp::session::written(&k.derived, &s.name).into_iter().filter(|(n, _)| certain(n)).collect(),
            law: is_law(decl, &s.name),
            laws: Vec::new(),
            axioms,
            built_in: laws,
            reaches,
            name: s.name,
        })
    });
    let entries = entries.collect();
    Module { name: module_name(&k.shown).to_string(), file: k.shown.clone(), comment: intro(&k.names), entries }
}

/// Two files can have the same name in different directories, and `index` is taken.
fn pages_apart(modules: &mut [Module]) {
    let mut taken: HashSet<String> = HashSet::from(["index".to_string()]);
    for m in modules {
        if !taken.insert(m.name.clone()) {
            let path = m.file.strip_suffix(".vow").unwrap_or(&m.file).trim_start_matches(['.', '/']);
            m.name = path.replace('/', "-");
            let mut n = 2;
            while !taken.insert(m.name.clone()) {
                m.name = format!("{}-{n}", path.replace('/', "-"));
                n += 1;
            }
        }
    }
}

fn doc(title: String, all: &[Known]) -> Doc {
    let mut modules: Vec<Module> = all.iter().map(module).collect();
    pages_apart(&mut modules);
    let mut places = HashMap::new();
    for (m, k) in all.iter().enumerate() {
        for s in Session::symbols(&k.names) {
            let Some(e) = modules[m].entries.iter().position(|e| e.name == s.name) else { continue };
            for name in std::iter::once(&s.name).chain(s.children.iter().map(|c| &c.name)) {
                places.entry(name.clone()).or_insert((m, e));
            }
        }
    }
    let mut laws: BTreeMap<Target, Vec<Target>> = BTreeMap::new();
    for (m, k) in all.iter().enumerate() {
        for e in 0..modules[m].entries.len() {
            let entry = &modules[m].entries[e];
            let item = k.names.items.iter().position(|i| i.name.as_ref().is_some_and(|n| n.0 == entry.name));
            let signature = item.map(|i| {
                let whole = &k.names.items[i].span;
                let short = whole.start..whole.start + k.names.signature(i).trim_end().len();
                if entry.kind != Kind::Const {
                    return pieces(&k.names, short, &places, (m, e));
                }
                // A value that fits on the line is the shortest description of a constant.
                let text = k.names.text[whole.clone()].trim_end().trim_end_matches(';').trim_end();
                if text.len() <= MAX_CONSTANT && !text.contains('\n') {
                    return pieces(&k.names, whole.start..whole.start + text.len(), &places, (m, e));
                }
                let mut pieces = pieces(&k.names, short, &places, (m, e));
                if let Some((last, n)) = pieces.last_mut().zip(elements(&k.checked, &entry.name)) {
                    last.text = last.text.strip_suffix("_)").map_or_else(|| last.text.clone(), |t| format!("{t}{n})"));
                }
                pieces
            });
            if entry.law {
                let decl = k.checked.checker.env().decl(&entry.name);
                let about: HashSet<Target> =
                    decl.map(|d| subjects(d, &entry.name)).into_iter().flatten().filter_map(|n| places.get(&*n).copied()).collect();
                for t in about.into_iter().filter(|t| *t != (m, e)) {
                    laws.entry(t).or_default().push((m, e));
                }
            }
            modules[m].entries[e].signature = signature.unwrap_or_default();
        }
    }
    for ((m, e), of) in laws {
        // A type is in many equations that say nothing about it.
        if modules[m].entries[e].kind != Kind::Type {
            modules[m].entries[e].laws = of;
        }
    }
    Doc { title, modules, places, examples: 0, not_run: Vec::new() }
}

fn document(doc: &Doc) -> Json {
    let strings = |v: &[String]| Json::Arr(v.iter().map(|s| Json::str(s.clone())).collect());
    let entry = |e: &Entry| {
        let signature: String = e.signature.iter().map(|p| p.text.as_str()).collect();
        let derived = e.derived.iter().map(|(n, s)| Json::Obj(vec![("name", Json::str(n.clone())), ("signature", Json::str(s.clone()))]));
        Json::Obj(vec![
            ("name", Json::str(e.name.clone())),
            ("kind", Json::str(if e.law { "law" } else { e.kind.keyword() })),
            ("line", Json::Num(e.line as i64)),
            ("signature", Json::str(signature)),
            ("comment", Json::str(e.comment.clone())),
            ("derived", Json::Arr(derived.collect())),
            ("laws", Json::Arr(e.laws.iter().map(|t| Json::str(doc.entry(*t).name.clone())).collect())),
            ("axioms", strings(&e.axioms)),
            ("built_in_laws", strings(&e.built_in)),
            ("reaches", Json::Arr(e.reaches.iter().map(|r| Json::str(*r)).collect())),
        ])
    };
    let not_run = |n: &examples::NotRun| {
        Json::Obj(vec![("file", Json::str(n.file.clone())), ("line", Json::Num(n.line as i64)), ("reaches", strings(&n.why))])
    };
    let module = |m: &Module| {
        Json::Obj(vec![
            ("name", Json::str(m.name.clone())),
            ("file", Json::str(m.file.clone())),
            ("comment", Json::str(m.comment.clone())),
            ("declarations", Json::Arr(m.entries.iter().map(entry).collect())),
        ])
    };
    Json::Obj(vec![
        ("ok", Json::Bool(true)),
        ("title", Json::str(doc.title.clone())),
        ("examples", Json::Num(doc.examples as i64)),
        ("examples_not_run", Json::Arr(doc.not_run.iter().map(not_run).collect())),
        ("modules", Json::Arr(doc.modules.iter().map(module).collect())),
    ])
}

/// Diagnostics of the files, in the way that was asked for.
fn refused(all: &[(Checked, String, Vec<Diag>)], args: &Args) -> Result<u8, Failure> {
    if args.json {
        let diags = all.iter().flat_map(|(c, f, ds)| ds.iter().map(|d| render::json(d, &c.sources, f)));
        say!("{}", Json::Obj(vec![("ok", Json::Bool(false)), ("diagnostics", Json::Arr(diags.collect()))]).encode());
        return Ok(1);
    }
    let text: String = all.iter().flat_map(|(c, f, ds)| ds.iter().map(|d| render::human(d, &c.sources, f))).collect();
    let diags: Vec<Diag> = all.iter().flat_map(|a| a.2.clone()).collect();
    Err(Failure::Rejected(format!("{text}{} error(s), no documentation\n{}", diags.len(), guide::more(&diags))))
}

pub fn doc_command(argv: &[String]) -> Result<u8, Failure> {
    let mut args = parse(argv)?;
    let mut title = None;
    if args.files.is_empty() {
        let dir = project::current_package()?;
        args.files = package_files(&dir, for_others)?;
        title = project::name(&dir);
        if args.files.is_empty() {
            return Err(Failure::Io("no file of this package has something for others: each has a `main` or tests".into()));
        }
    }
    let mut files: Vec<String> = Vec::new();
    for f in std::mem::take(&mut args.files) {
        match f.as_str() {
            // The whole library.
            "std" if !Path::new("std").exists() => files.extend(STD_MODULES.iter().map(|m| format!("{LIBRARY}{}", m.0))),
            _ if library(&f).is_some() => files.push(f),
            _ => match crate::disk::read_named(&f).map(String::from_utf8) {
                Ok(Ok(_)) => files.push(f),
                Ok(Err(_)) => return Err(Failure::Io(format!("{f} is not valid UTF-8"))),
                Err(e) => return Err(Failure::Io(format!("cannot read {f}: {e}"))),
            },
        }
    }
    let mut seen = HashSet::new();
    files.retain(|f| seen.insert(f.clone()));
    let (mut all, mut wrong) = (Vec::new(), Vec::new());
    for f in &files {
        match known(f, &args) {
            Ok(k) => all.push(k),
            Err(c) => {
                let diags = c.diags.clone();
                wrong.push((*c, f.clone(), diags));
            }
        }
    }
    if !wrong.is_empty() {
        return refused(&wrong, &args);
    }
    let title = title.unwrap_or_else(|| match &files[..] {
        [one] => module_name(one).to_string(),
        many if many.iter().all(|f| library(f).is_some()) => "std".into(),
        _ => "Documentation".into(),
    });
    let mut doc = doc(title, &all);
    let ran = examples::run(&all, !args.cache, args.every)?;
    if !ran.wrong.is_empty() {
        return refused(&ran.wrong, &args);
    }
    doc.examples = ran.count;
    doc.not_run = ran.not_run;
    let count: usize = doc.modules.iter().map(|m| m.entries.len()).sum();
    if !args.check {
        write(&args, &doc)?;
    }
    if args.json {
        say!("{}", document(&doc).encode());
        return Ok(0);
    }
    let bare = doc.modules.iter().flat_map(|m| &m.entries).filter(|e| e.comment.is_empty()).count();
    let examples = if ran.count == 1 { "1 example was".into() } else { format!("{} examples were", ran.count) };
    let mut why: Vec<&str> = doc.not_run.iter().flat_map(|n| &n.why).map(String::as_str).collect();
    why.sort_unstable();
    why.dedup();
    let not_run = match doc.not_run.len() {
        0 => String::new(),
        1 => format!("; 1 was only checked, because it reaches {}: `--run-examples` runs it, too", why.join(", ")),
        n => format!("; {n} were only checked, because they reach {}: `--run-examples` runs them, too", why.join(", ")),
    };
    say!("{count} declarations in {} files, {bare} of them without a comment; {examples} tried{not_run}", doc.modules.len());
    if !args.check {
        say!("wrote {}", args.out.join(if args.markdown { "index.md" } else { "index.html" }).display());
    }
    Ok(0)
}

/// What the directory has in it when it is one of ours.
/// The bytes of a constant whose value is shown.
const MAX_CONSTANT: usize = 100;
const MARK: &str = "vow-doc.txt";

/// Writes the pages. What an earlier run wrote is replaced; a directory with something else in it is left alone.
fn write(args: &Args, doc: &Doc) -> Result<(), Failure> {
    let dir = &args.out;
    if !args.named {
        own_place(dir).map_err(Failure::Io)?;
    }
    let fail = |e: std::io::Error| Failure::Io(format!("cannot write {}: {e}", dir.display()));
    let before = match std::fs::read_dir(dir) {
        Ok(mut entries) => entries.next().is_some(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
        Err(e) => return Err(fail(e)),
    };
    let old = std::fs::read_to_string(dir.join(MARK)).ok();
    if before && old.is_none() {
        return Err(Failure::Io(format!("{} has files that are not from `vow doc`; choose another directory with -o", dir.display())));
    }
    std::fs::create_dir_all(dir).map_err(fail)?;
    // Only names as this command writes them, whatever stands in the file.
    let plain = |f: &&str| !f.is_empty() && !f.contains(['/', '\\']) && [".html", ".md", ".css", ".js"].iter().any(|x| f.ends_with(x));
    for f in old.iter().flat_map(|t| t.lines().skip(1)).filter(plain) {
        match std::fs::remove_file(dir.join(f)) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(fail(e)),
            _ => {}
        }
    }
    let files = if args.markdown { pages::markdown(doc) } else { pages::html(doc) };
    let list: String = files.iter().map(|(name, _)| format!("{name}\n")).collect();
    let mark = format!("Written by `vow doc`, which replaces these files the next time:\n{list}");
    for (name, text) in files.iter().map(|(n, t)| (n.as_str(), t)).chain([(MARK, &mark)]) {
        write_file(&dir.join(name), text.as_bytes(), 0o644).map_err(fail)?;
    }
    Ok(())
}
