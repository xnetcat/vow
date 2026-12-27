//! The examples in comments: blocks between "```vow" and "```". One is the body of a test and ends with a `Bool` that has to be true. One that
//! declares something is a program of its own, and a block "```text" behind it is what it prints.
//!
//! An example is checked in a file of its own beside the module, which it imports. It is not written: only the checker gets it. Its lines are those that
//! it has in the module, so that a diagnostic shows the place there.
//!
//! Whoever makes the pages of a project need not know what its comments do. So an example is run only if it does nothing outside of its own
//! process ([`why_not`]), or with `--run-examples`.

use std::process::Stdio;

use vow_core::{Diag, Name, Span};

use super::Known;
use crate::commands::test::{capture, scratch, spawn, verdict};
use crate::commands::Failure;
use crate::effects::{Effects, Kind, Kinds};
use crate::files::write_file;
use crate::load::{self, LIBRARY};
use crate::{axioms_used, build, build_test, check_tests, codes, host, new_checker, Checked, Source, Target, FIRST_USER_FILE, NO_HOST};

const PASS: u8 = 100;
const FAIL: u8 = 101;
/// In seconds and bytes: an example is small.
const TIME: u64 = 10;
const MEMORY: u64 = 1 << 30;

/// What an example can do and does nothing to anybody: what it prints is caught here, and its input is empty.
const WITHIN: [Kind; 7] = [Kind::Output, Kind::Input, Kind::Arguments, Kind::Clock, Kind::Random, Kind::Threads, Kind::Wait];

/// An example that was checked and not run.
pub struct NotRun {
    pub file: String,
    pub line: usize,
    /// What it reaches, as `vow.pkg` has it, or the axioms that it rests on.
    pub why: Vec<String>,
}

pub struct Ran {
    pub count: usize,
    pub not_run: Vec<NotRun>,
    pub wrong: Vec<(Checked, String, Vec<Diag>)>,
}

/// An example in a file.
struct Example {
    /// The lines between the marks, from 0.
    first: usize,
    end: usize,
    /// Of a program: what it prints.
    prints: Option<String>,
}

/// The text of a line of comment, with as many spaces in front as it has before it.
fn uncommented(line: &str) -> Option<String> {
    let rest = line.trim_start().strip_prefix("//")?;
    Some(format!("{}{rest}", " ".repeat(line.len() - rest.len())))
}

fn examples(text: &str) -> Vec<Example> {
    let lines: Vec<Option<String>> = text.lines().map(uncommented).collect();
    let is = |i: usize, mark: &str| lines.get(i).and_then(|l| l.as_deref()).is_some_and(|l| l.trim() == mark);
    // The end of the block that begins behind line `i`.
    let end = |i: usize| (i + 1..lines.len()).take_while(|k| lines[*k].is_some()).find(|k| is(*k, "```"));
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        // A block of another kind can have such a line in it.
        let opens = lines[i].as_deref().is_some_and(|l| l.trim_start().starts_with("```"));
        let Some(e) = end(i).filter(|_| opens) else {
            i += 1;
            continue;
        };
        if is(i, "```vow") {
            let output =
                (e + 1..lines.len()).find(|k| lines[*k].as_deref().is_none_or(|l| !l.trim().is_empty())).filter(|k| is(*k, "```text"));
            let prints = output.and_then(|o| {
                let block = lines[o + 1..end(o)?].iter().flatten();
                // The comment has a space behind its mark.
                let start = lines[o].as_ref().map_or(0, |l| l.len() - l.trim_start().len());
                Some(block.map(|l| format!("{}\n", l.get(start..).unwrap_or("").trim_end())).collect())
            });
            out.push(Example { first: i + 1, end: e, prints });
        }
        i = e + 1;
    }
    out
}

/// The file for an example of the module `import`, and whether it is a program of its own.
fn written(text: &str, e: &Example, import: &str) -> (String, bool) {
    let mut lines: Vec<String> = text.lines().take(e.end).map(|_| String::new()).collect();
    let mut imports = vec![format!("import \"{import}\";")];
    for (i, line) in text.lines().enumerate().take(e.end).skip(e.first) {
        let line = uncommented(line).unwrap_or_default();
        if line.trim_start().starts_with("import ") {
            if line.trim() != imports[0] {
                imports.push(line.trim().to_string());
            }
        } else {
            lines[i] = line;
        }
    }
    let program = !vow_lsp::outline::names(&lines[e.first..].join("\n")).is_empty();
    if !program {
        lines[e.first - 1] = "proc test.example() -> Bool {".into();
        lines.push("}".into());
    }
    lines[0] = format!("{} {}", imports.join(" "), lines[0]);
    (lines.join("\n") + "\n", program)
}

/// Lets a diagnostic of the file `own` name the same lines and columns of the module `text`.
fn back(d: &mut Diag, own: &str, text: &str) {
    let offset = |at: u32| {
        let at = crate::render::position(own, at as usize);
        let place = |col| vow_lsp::text::offset_of(text, at.line, col);
        // What is not in the comment is the line around the example.
        place(at.col).or_else(|| place(1)).unwrap_or(text.len()) as u32
    };
    if d.span.file == FIRST_USER_FILE {
        d.span = Span::new(FIRST_USER_FILE, offset(d.span.start), offset(d.span.end));
    }
}

/// Where a program begins that is made of an example: a test, or the `main` of one with declarations, if it has one.
fn entry(checked: &Checked, program: bool) -> Option<&'static str> {
    let main = || checked.user_decls.iter().any(|d| &**d.name() == "main").then_some("main");
    if program {
        main()
    } else {
        Some("test.example")
    }
}

/// Why the example that begins at `entry` is not run unless somebody asks for it: what it reaches outside of its process. An axiom of the
/// project counts, too: with a false one a program can do what no declaration says.
fn why_not(checked: &Checked, loaded: &load::Loaded, entry: &str) -> Vec<String> {
    let env = checked.checker.env();
    let effects = Effects::new(checked, loaded);
    let reached = effects.reach(&[Name::from(entry)], &|_, _| false).kinds().without(Kinds::of(&WITHIN));
    let mut why: Vec<String> = reached.iter().map(|k| k.word().to_string()).collect();
    if let Some(d) = env.decl(entry) {
        let (_, axioms) = axioms_used(env, std::slice::from_ref(d));
        let written = |a: &String| env.decl(a).is_some_and(|d| !effects.is_library(d.span().file));
        why.extend(axioms.into_iter().filter(written).map(|a| format!("the axiom `{a}`")));
    }
    why
}

/// Checks the examples and tries them. With `every`, those are run, too, that do something outside of their process.
pub fn run(all: &[Known], no_cache: bool, every: bool) -> Result<Ran, Failure> {
    let mut ran = Ran { count: 0, not_run: Vec::new(), wrong: Vec::new() };
    let (mut dir, mut n) = (None, 0);
    for k in all {
        let text = &k.names.text;
        for e in examples(text) {
            let target = Target::host().ok_or_else(|| Failure::Io(NO_HOST.into()))?;
            if dir.is_none() {
                dir = Some(scratch()?);
            }
            let dir = dir.as_ref().map(|d| d.path()).unwrap_or(std::path::Path::new("."));
            n += 1;
            // Beside the module, so that relative imports mean the same.
            let base = k.shown.rsplit('/').next().unwrap_or(&k.shown);
            let (import, root) = match k.shown.strip_prefix(LIBRARY) {
                Some(_) if super::library(&k.shown).is_some() => (k.shown.clone(), String::from("example.vow")),
                _ => (base.to_string(), format!("{}.example-{}.vow", k.shown, e.first)),
            };
            let (own_text, program) = written(text, &e, &import);
            let loaded = load::load(&root, Some(own_text.clone()), FIRST_USER_FILE)
                .map_err(|_| Failure::Io(format!("cannot read what {} imports", k.shown)))?;
            let mut checked = check_tests(new_checker(no_cache, true), &loaded);
            for d in &mut checked.diags {
                back(d, &own_text, text);
            }
            if let Some(s) = checked.sources.get_mut(FIRST_USER_FILE as usize) {
                *s = Source { path: k.shown.clone(), text: text.to_string() };
            }
            let mut diags = checked.diags.clone();
            // Where the example begins, for what is no matter of a place in it.
            let at = {
                let start: usize = text.split_inclusive('\n').take(e.first).map(str::len).sum();
                let lead = text[start..].len() - text[start..].trim_start_matches(['/', ' ']).len();
                let end = start + text[start..].find('\n').unwrap_or(text.len() - start);
                Span::new(FIRST_USER_FILE, (start + lead).min(end) as u32, end as u32)
            };
            if diags.is_empty() {
                let entry = entry(&checked, program);
                let why = entry.filter(|_| !every).map(|e| why_not(&checked, &loaded, e)).unwrap_or_default();
                if why.is_empty() {
                    ran.count += 1;
                    diags = match entry {
                        Some(_) => tried(&checked, target, program, &e, dir, n, at)?,
                        // Declarations alone say something when they check.
                        None => Vec::new(),
                    };
                } else {
                    ran.not_run.push(NotRun { file: k.shown.clone(), line: e.first + 1, why });
                }
            }
            if !diags.is_empty() {
                ran.wrong.push((checked, k.shown.clone(), diags));
            }
        }
    }
    Ok(ran)
}

/// Runs an example that checks.
fn tried(
    checked: &Checked,
    target: Target,
    program: bool,
    e: &Example,
    dir: &std::path::Path,
    n: usize,
    at: Span,
) -> Result<Vec<Diag>, Failure> {
    let most_memory = (!host::LIMITS_MEMORY).then_some(MEMORY);
    let options = vow_backend::Options { most_memory, ..Default::default() };
    let built = match program {
        true => build(checked, target, &options),
        false => build_test(checked, target, "test.example", (PASS, FAIL), &options),
    };
    let bytes = match built {
        Ok(b) => b,
        // What a target cannot do is not said of a place in the example.
        Err(diags) => return Ok(diags.into_iter().map(|d| Diag { span: at, ..d }).collect()),
    };
    let fail = |e: std::io::Error| Failure::Io(format!("cannot run an example: {e}"));
    let exe = dir.join(format!("example-{n}"));
    write_file(&exe, &bytes, 0o700).map_err(fail)?;
    let mut command = std::process::Command::new(&exe);
    command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    host::limit(&mut command, MEMORY, TIME);
    let mut child = spawn(&mut command).map_err(fail)?;
    let (out, err) = (child.stdout.take(), child.stderr.take());
    let start = std::time::Instant::now();
    let (status, out, err) = std::thread::scope(|scope| {
        let out = scope.spawn(move || out.map(capture).unwrap_or_default());
        let err = scope.spawn(move || err.map(capture).unwrap_or_default());
        let status = loop {
            match child.try_wait() {
                Ok(Some(s)) => break Ok(Some(s)),
                Ok(None) if start.elapsed().as_secs() >= TIME => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break Ok(None);
                }
                Ok(None) => std::thread::sleep(std::time::Duration::from_millis(1)),
                Err(e) => break Err(e),
            }
        };
        (status, out.join().unwrap_or_default(), err.join().unwrap_or_default())
    });
    let status = status.map_err(fail)?.map(host::ended);
    let why = match status {
        None => Some(format!("it took more than {TIME} s")),
        Some((Some(_), _)) if program => None,
        Some((Some(code), _)) if code == i32::from(PASS) => None,
        Some((Some(code), _)) if code == i32::from(FAIL) => Some("it is false".into()),
        Some((code, signal)) => verdict(code, signal, &err),
    };
    let mut d = match (why, &e.prints) {
        (Some(why), _) => Diag::new(codes::E_EXAMPLE, at, format!("this example does not hold: {why}")),
        (None, Some(expected)) if program && *expected != out => {
            Diag::new(codes::E_EXAMPLE, at, "this example prints something else than the comment says")
                .note(format!("expected: {expected:?}"))
                .note(format!("found: {out:?}"))
        }
        _ => return Ok(Vec::new()),
    };
    if !err.is_empty() {
        d = d.note(format!("on the standard error: {}", err.trim_end()));
    }
    Ok(vec![d])
}
