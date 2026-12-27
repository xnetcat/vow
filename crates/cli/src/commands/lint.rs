//! `vow lint [FILE...]`: what programs that check can do without. The rules are in `vow_lsp::lint`.

use std::collections::HashSet;
use std::path::{Path, PathBuf};

use vow_core::{Diag, Span};
use vow_lsp::engine::{identity, Engine};
use vow_lsp::host::Host;
use vow_lsp::json::Json;
use vow_lsp::lint::{self, Finding, Helpers, Refused};
use vow_lsp::session::Session;

use super::lsp::Driver;
use super::test::package_files;
use super::Failure;
use crate::files::{mode_of, to_rewrite, write_file};
use crate::{complain, render, say, Source};

/// A fix can make room for another one: a variable that only an unused one needed.
const MAX_ROUNDS: usize = 10;

struct Args {
    files: Vec<String>,
    rules: HashSet<&'static str>,
    /// Those that the command line names one by one.
    named: HashSet<&'static str>,
    fix: bool,
    json: bool,
    cache: bool,
}

struct File {
    path: PathBuf,
    shown: String,
    /// As it was read, and as it is now.
    before: String,
    text: String,
    findings: Vec<Finding>,
    /// Whether it was left out.
    too_much: bool,
    fixed: usize,
    /// How many of those a file may notice that imports this one, when nobody knows whether there is one.
    noticed: usize,
}

fn parse(argv: &[String]) -> Result<Args, Failure> {
    let mut a = Args { files: Vec::new(), rules: HashSet::new(), named: HashSet::new(), fix: false, json: false, cache: true };
    let mut it = argv.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--fix" => a.fix = true,
            "--json" => a.json = true,
            "--no-cache" => a.cache = false,
            "--rule" => {
                let names = it.next().ok_or_else(|| Failure::Usage("missing value for `--rule`".into()))?;
                for name in names.split(',').map(str::trim) {
                    match lint::rule(name) {
                        Some(r) => {
                            a.rules.insert(r.name);
                            a.named.insert(r.name);
                        }
                        None if name == "all" => a.rules.extend(lint::RULES.iter().map(|r| r.name)),
                        None => return Err(Failure::Usage(format!("there is no rule `{name}`; `vow lint --rules` lists them"))),
                    }
                }
            }
            s if s.starts_with('-') => return Err(Failure::Usage(format!("unknown option `{s}`"))),
            s => a.files.push(s.to_string()),
        }
    }
    if a.rules.is_empty() {
        a.rules.extend(lint::RULES.iter().filter(|r| !r.asked).map(|r| r.name));
    }
    Ok(a)
}

fn list(json: bool) {
    let rule = |r: &lint::Rule| Json::Obj(vec![("name", Json::str(r.name)), ("about", Json::str(r.about)), ("asked", Json::Bool(r.asked))]);
    if json {
        say!("{}", Json::Arr(lint::RULES.iter().map(rule).collect()).encode());
        return;
    }
    for r in lint::RULES {
        say!("{:20}{}{}", r.name, r.about, if r.asked { " (only with --rule)" } else { "" });
    }
}

fn read(shown: String) -> Result<File, Failure> {
    let bytes = crate::disk::read_named(&shown).map_err(|e| Failure::Io(format!("cannot read {shown}: {e}")))?;
    let text = String::from_utf8(bytes).map_err(|_| Failure::Io(format!("{shown} is not valid UTF-8")))?;
    Ok(File {
        path: identity(Path::new(&shown)),
        shown,
        before: text.clone(),
        text,
        findings: Vec::new(),
        too_much: false,
        fixed: 0,
        noticed: 0,
    })
}

/// How many entries of directories are looked at for the files that import one.
const MAX_BESIDE: usize = 5_000;

/// How many bytes of texts are kept for that. An editor asks again after every change, whatever else is in the directory.
const MAX_BYTES_BESIDE: usize = 32 << 20;

/// The other `.vow` files of the package of `path`, or without one of its directory and those in it, with their texts. `None` when one
/// cannot be read or there are too many.
pub(super) fn beside(path: &Path) -> Option<Vec<(PathBuf, String)>> {
    let package = crate::load::package_dir(path);
    let (mut todo, mut out, mut seen) = (vec![package.as_deref().or(path.parent())?.to_path_buf()], Vec::new(), 0);
    let mut bytes = 0;
    while let Some(dir) = todo.pop() {
        for entry in std::fs::read_dir(&dir).ok()? {
            let entry = entry.ok()?;
            seen += 1;
            if seen > MAX_BESIDE {
                return None;
            }
            let (at, kind) = (entry.path(), entry.file_type().ok()?);
            if kind.is_dir() {
                // A package inside of this one has files of its own.
                if !entry.file_name().to_string_lossy().starts_with('.') && !crate::load::is_package(&at) {
                    todo.push(at);
                }
            } else if at.extension().is_some_and(|x| x == "vow") && at != path {
                // One that is no text, or a link to nowhere, imports nothing.
                match crate::disk::read(&at) {
                    Ok(text) => {
                        bytes += text.len();
                        if bytes > MAX_BYTES_BESIDE {
                            return None;
                        }
                        out.extend(String::from_utf8(text).ok().map(|text| (at, text)));
                    }
                    Err(_) if at.metadata().is_ok_and(|m| m.is_file()) => return None,
                    Err(_) => {}
                }
            }
        }
    }
    Some(out)
}

/// A new text beside the file that it replaces, removed unless it takes that place.
struct Ready<'f> {
    file: &'f File,
    beside: PathBuf,
}

impl Drop for Ready<'_> {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.beside);
    }
}

/// Writes the new text of `file` beside it, unless it cannot be written or somebody else changed it meanwhile.
fn prepare(file: &File) -> Result<Ready<'_>, Failure> {
    let fail = |e: std::io::Error| Failure::Io(format!("cannot write {}: {e}; nothing was changed", file.shown));
    let path = to_rewrite(Path::new(&file.shown)).map_err(fail)?;
    if path != file.path || crate::disk::read_itself(&path).map_err(fail)? != file.before.as_bytes() {
        return Err(Failure::Io(format!("{} changed while it was looked at; nothing was changed", file.shown)));
    }
    // One that is read-only is meant to stay as it is, though its directory would let it be replaced.
    std::fs::OpenOptions::new().append(true).open(&file.path).map_err(fail)?;
    let mode = mode_of(&file.path).map_err(fail)?;
    let name = file.path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let beside = file.path.with_file_name(format!(".{name}.{}.fixed", std::process::id()));
    write_file(&beside, file.text.as_bytes(), mode).map_err(fail)?;
    Ok(Ready { file, beside })
}

/// Writes all the new texts, or none when one cannot be written.
fn write<'f>(files: impl Iterator<Item = &'f File>) -> Result<(), Failure> {
    let ready = files.map(prepare).collect::<Result<Vec<_>, _>>()?;
    for (n, r) in ready.iter().enumerate() {
        std::fs::rename(&r.beside, &r.file.path).map_err(|e| {
            let done: Vec<&str> = ready[..n].iter().map(|r| r.file.shown.as_str()).collect();
            let done = if done.is_empty() { "nothing was changed".into() } else { format!("changed were {}", done.join(", ")) };
            Failure::Io(format!("cannot write {}: {e}; {done}", r.file.shown))
        })?;
    }
    Ok(())
}

pub fn lint(argv: &[String]) -> Result<u8, Failure> {
    if argv.iter().any(|a| a == "--rules") {
        if let Some(a) = argv.iter().find(|a| !["--rules", "--json"].contains(&a.as_str())) {
            return Err(Failure::Usage(format!("unexpected argument `{a}` beside `--rules`")));
        }
        list(argv.iter().any(|a| a == "--json"));
        return Ok(0);
    }
    let mut args = parse(argv)?;
    if args.files.is_empty() {
        args.files = package_files(&super::project::current_package()?, |_| true)?;
    }
    let mut files: Vec<File> = Vec::new();
    for shown in std::mem::take(&mut args.files) {
        let file = read(shown)?;
        if files.iter().all(|f| f.path != file.path) {
            files.push(file);
        }
    }
    let dir = Driver.cache_dir(Some(Path::new(""))).filter(|_| args.cache);
    let engine = || Engine::new(Box::new(Driver), dir.as_deref(), true);
    // Not the whole machine, for an editor and its server are often there, too, and each thread has the program for itself.
    let threads = std::thread::available_parallelism().map_or(1, |n| (n.get() / 2).clamp(1, 4));
    let helpers = Helpers { threads, engine: &engine, work: lint::MOST_WORK };
    let mut session = Session::new(engine());
    let paths: Vec<PathBuf> = files.iter().map(|f| f.path.clone()).collect();
    for round in 0..MAX_ROUNDS {
        for f in &files {
            session.engine.set_text(&f.path, &f.shown, f.text.as_str().into());
        }
        let found = match session.lint(&paths, &args.rules, &args.named, &|| false, Some(&helpers)) {
            Ok(found) => found,
            Err(Refused::Errors(analysis)) if round == 0 => return Ok(refused(&analysis, &session, &args)),
            // The changes of the last round do not go together over the files.
            Err(_) => return Err(Failure::Io("the fixes do not check together, and nothing was changed (a bug in `vow lint`)".into())),
        };
        let mut changed = false;
        for (f, findings) in files.iter_mut().zip(found) {
            let open = findings.open;
            (f.findings, f.too_much) = (findings.findings, findings.too_much);
            if args.fix && round + 1 < MAX_ROUNDS {
                let fixes = f.findings.iter().filter_map(|x| x.fix.as_ref());
                let edits: Vec<_> = fixes.clone().flat_map(|x| x.edits.iter().cloned()).collect();
                let count = fixes.count();
                if count == 0 {
                    continue;
                }
                let new = lint::apply(&f.text, &edits);
                // What was in the layout stays in it.
                let laid_out = crate::fmt::format_file(&f.shown, &f.text).is_ok_and(|t| t == f.text);
                let formatted = if laid_out { crate::fmt::format_file(&f.shown, &new).ok() } else { None };
                f.text = formatted.unwrap_or(new);
                f.fixed += count;
                f.noticed += f.findings.iter().filter(|x| open && x.outward()).count();
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    write(files.iter().filter(|f| f.text != f.before))?;
    Ok(report(&files, &args))
}

/// Why nothing was looked for: a file does not check.
fn refused(analysis: &vow_lsp::engine::Analysis, session: &Session, args: &Args) -> u8 {
    let shown = analysis.loaded.root().map(|f| f.path.clone()).unwrap_or_default();
    // The numbers of the files are those of the session.
    let texts = |n: u32| {
        let own = analysis.loaded.files.iter().find(|f| f.file == n);
        own.map(|f| Source { path: f.path.clone(), text: f.text.to_string() })
            .unwrap_or(Source { path: session.engine.path(n).map(|p| p.display().to_string()).unwrap_or_default(), text: String::new() })
    };
    let last = analysis.diags.iter().map(|d| d.span.file).filter(|n| *n != u32::MAX).max().map_or(0, |n| n + 1);
    let sources: Vec<Source> = (0..last).map(texts).collect();
    if args.json {
        let diags = analysis.diags.iter().map(|d| render::json(d, &sources, &shown)).collect();
        say!(
            "{}",
            Json::Obj(vec![("ok", Json::Bool(false)), ("diagnostics", Json::Arr(diags)), ("findings", Json::Arr(Vec::new()))]).encode()
        );
        return 1;
    }
    for d in &analysis.diags {
        complain!("{}", render::human(d, &sources, &shown).trim_end_matches('\n'));
    }
    complain!("{shown} does not check, and only what checks is looked at");
    1
}

fn report(files: &[File], args: &Args) -> u8 {
    let (mut left, mut out) = (0, Vec::new());
    for f in files {
        let source = [Source { path: f.shown.clone(), text: f.text.clone() }];
        for x in &f.findings {
            left += 1;
            let mut d = Diag::new(x.rule, Span::new(0, x.at.start as u32, x.at.end as u32), x.message.clone());
            if let Some(help) = &x.help {
                d = d.note(help.clone());
            }
            if args.json {
                out.push(finding(&d, x, &source));
                continue;
            }
            say!("{}", render::labelled("warning", &d, &source, &f.shown).trim_end_matches('\n'));
        }
    }
    let fixed: usize = files.iter().map(|f| f.fixed).sum();
    // Nobody has looked at such a file, so nothing is known to be right.
    let left_out = files.iter().filter(|f| f.too_much).count();
    let status = left + left_out > 0;
    if args.json {
        let changed = files.iter().filter(|f| f.fixed > 0);
        let changed =
            changed.map(|f| Json::Obj(vec![("file", Json::str(f.shown.clone())), ("fixes", Json::Num(f.fixed as i64))])).collect();
        let ok = ("ok", Json::Bool(left == 0 && left_out == 0));
        let left_out = files.iter().filter(|f| f.too_much).map(|f| Json::str(f.shown.clone())).collect();
        say!(
            "{}",
            Json::Obj(vec![
                ok,
                ("diagnostics", Json::Arr(Vec::new())),
                ("findings", Json::Arr(out)),
                ("fixed", Json::Arr(changed)),
                ("left_out", Json::Arr(left_out))
            ])
            .encode()
        );
        return u8::from(status);
    }
    for f in files.iter().filter(|f| f.fixed > 0) {
        say!("{}: {} fixed", f.shown, f.fixed);
        if f.noticed > 0 {
            say!(
                "{}: {} of them changed a name or an import that a file can use which imports this one; without a package only the directories below are searched for such files",
                f.shown,
                f.noticed
            );
        }
    }
    for f in files.iter().filter(|f| f.too_much) {
        complain!("{}: {}", f.shown, lint::TOO_MUCH);
    }
    let looked = files.len() - left_out;
    let several = |n: usize| if n == 1 { "" } else { "s" };
    let fixes = files.iter().flat_map(|f| &f.findings).filter(|x| x.fix.is_some()).count();
    let found = match (left, fixes) {
        (0, _) if fixed > 0 || looked == 0 => String::new(),
        (0, _) => format!("nothing found in {looked} file{}", several(looked)),
        (_, 0) => format!("{left} found"),
        _ => format!("{left} found; `vow lint --fix` takes care of {fixes}"),
    };
    let out = if left_out > 0 { format!("{left_out} file{} left out", several(left_out)) } else { String::new() };
    let last: Vec<String> = [found, out].into_iter().filter(|s| !s.is_empty()).collect();
    if !last.is_empty() {
        say!("{}", last.join("; "));
    }
    u8::from(status)
}

fn finding(d: &Diag, x: &Finding, source: &[Source]) -> Json {
    let Json::Obj(mut all) = render::json(d, source, "") else { return Json::Null };
    for (key, _) in all.iter_mut().filter(|(k, _)| *k == "code") {
        *key = "rule";
    }
    let place = |at: usize| {
        let p = render::position(&source[0].text, at);
        (Json::Num(p.line as i64), Json::Num(p.col as i64))
    };
    let fix = x.fix.as_ref().map_or(Json::Null, |fix| {
        let edit = |(at, new): &(std::ops::Range<usize>, String)| {
            let ((line, col), (end_line, end_col)) = (place(at.start), place(at.end));
            Json::Obj(vec![("line", line), ("col", col), ("end_line", end_line), ("end_col", end_col), ("text", Json::str(new.clone()))])
        };
        Json::Obj(vec![("title", Json::str(fix.title.clone())), ("edits", Json::Arr(fix.edits.iter().map(edit).collect()))])
    });
    all.push(("fix", fix));
    Json::Obj(all)
}
