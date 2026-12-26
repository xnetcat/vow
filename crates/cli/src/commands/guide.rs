//! `vow guide`: the guide for agents and the explanations of diagnostics, from inside of the binary, so that they are there
//! without a network and fit the compiler.

use std::fmt::Write as _;

use vow_core::Diag;

use super::{library, Failure};
use crate::say;

const GUIDE: &str = include_str!("../../../../docs/AGENT_GUIDE.md");
const ERRORS: &str = include_str!("../../../../docs/ERRORS.md");
const REFERENCE: &str = "https://xnetcat.github.io/vow/docs/errors.html";

/// The parts of the guide: a name, the heading without backticks, and when to read it. The site and the skill take theirs from
/// `site/pages.toml`; a test compares the two.
pub const TOPICS: &[(&str, &str, &str)] = &[
    ("loop", "The loop", "the commands, and how to ask the compiler"),
    ("program", "A program", "a whole program, and the rules that differ from other languages"),
    (
        "instead",
        "Write this, not that",
        "you know Rust, Python, Go or TypeScript: what they have and Vow has not, and how it is written here",
    ),
    ("short", "What need not be written", "you want the usual, short way to write something, or a message shows a call in full"),
    ("types", "Types and operators", "numbers, strings, comparisons, and what is linear"),
    ("data", "Data types, match, errors as values", "you declare a type, match on it, or return an error"),
    ("ownership", "Ownership in one page", "an E25xx, or a value that is used twice or not at all"),
    ("proofs", "Proofs: what auto does for you", "`auto` cannot prove something (E2035), or you write a precondition"),
    ("invariants", "Loops and invariants", "a loop needs a fact about its variables"),
    ("strings", "Strings", "you take text apart or build it"),
    ("containers", "Containers", "vectors, maps, sets, sorting"),
    ("files", "Input and output: a command line tool", "files, arguments, standard input"),
    ("http", "An HTTP server", "you write a server"),
    ("page", "A page in the browser", "the program is a page"),
    ("threads", "Threads", "work on several threads"),
    ("tests", "Tests and packages", "you write tests, or a package with dependencies"),
    ("c", "C", "the program calls C, or is a library for another language"),
    ("library", "The library", "always: the signatures of strings, vectors, maps, files and JSON, and the list of modules"),
    ("diagnostics", "Diagnostics and what to change", "an error code and the usual repair"),
    ("limits", "What Vow cannot do", "before you promise a feature"),
];

/// The parts of a document that begin with `## `, with their headings. A `#` in a block of code is no heading.
fn parts(text: &'static str) -> Vec<(&'static str, &'static str)> {
    let mut starts = Vec::new();
    let (mut at, mut code) = (0, false);
    for line in text.split_inclusive('\n') {
        if line.trim_start().starts_with("```") {
            code = !code;
        } else if !code && line.starts_with("## ") {
            starts.push((at, line[3..].trim_end()));
        }
        at += line.len();
    }
    let ends = starts.iter().skip(1).map(|(at, _)| *at).chain([text.len()]);
    starts.iter().zip(ends).map(|((from, heading), to)| (*heading, text[*from..to].trim_end())).collect()
}

/// The part of the guide with this name.
pub fn topic(name: &str) -> Option<&'static str> {
    let (_, heading, _) = TOPICS.iter().find(|(n, _, _)| *n == name)?;
    parts(GUIDE).into_iter().find(|(h, _)| h.replace('`', "") == *heading).map(|(_, text)| text)
}

/// The codes that docs/ERRORS.md explains, each with its part.
pub fn explained() -> Vec<(&'static str, &'static str)> {
    parts(ERRORS).into_iter().filter_map(|(h, text)| h.split_once(':').map(|(code, _)| (code, text))).collect()
}

/// What a code means, from the tables of all crates.
fn meaning(code: &str) -> Option<&'static str> {
    [
        vow_syntax::codes::ALL,
        vow_kernel::codes::ALL,
        vow_linear::codes::ALL,
        vow_recheck::codes::ALL,
        vow_lower::codes::ALL,
        crate::codes::ALL,
    ]
    .iter()
    .flat_map(|all| all.iter())
    .find(|(c, _)| *c == code)
    .map(|(_, meaning)| *meaning)
}

pub fn list() -> String {
    let mut out = String::from("vow guide              all parts\n");
    for (name, _, when) in TOPICS {
        let _ = writeln!(out, "vow guide {name:<12} {when}");
    }
    let codes: Vec<&str> = explained().into_iter().map(|(code, _)| code).collect();
    let _ = write!(out, "vow guide CODE         what an error means; with a program and its repair:");
    for line in codes.chunks(10) {
        let _ = write!(out, "\n                       {}", line.join(" "));
    }
    let _ = write!(out, "\nvow guide MODULE       the functions of a module of the library, such as `vec`; `vow guide vec.push` for one:");
    let modules: Vec<&str> = library::used().map(|(module, _)| module).collect();
    for line in modules.chunks(12) {
        let _ = write!(out, "\n                       {}", line.join(" "));
    }
    out
}

/// Where the documents are that the guide links to, by names that are relative to it.
const DOCS: &str = "https://github.com/xnetcat/vow/blob/main/docs/";

/// `text` with links that also lead somewhere from a terminal.
fn linked(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find("](") {
        let (before, link) = rest.split_at(at + 2);
        out += before;
        if link.starts_with(|c: char| c.is_ascii_uppercase()) && link.split(['#', ')']).next().is_some_and(|f| f.ends_with(".md")) {
            out += DOCS;
        }
        rest = link;
    }
    out + rest
}

/// What `vow guide NAME` prints.
fn part(name: &str) -> Result<String, Failure> {
    let code = name.to_ascii_uppercase();
    if let Some(text) = topic(&name.to_ascii_lowercase()) {
        return Ok(text.into());
    }
    if let Some((_, text)) = explained().into_iter().find(|(c, _)| *c == code) {
        return Ok(text.into());
    }
    if let Some(meaning) = meaning(&code) {
        return Ok(format!("## {code}\n\n{meaning}. All codes: {REFERENCE}#{code}"));
    }
    if let Some(text) = library::of_module(name).or_else(|| library::of_type(name)).or_else(|| library::of_name(name)) {
        return Ok(text);
    }
    let known = |m: &str| library::of_module(m).or_else(|| library::of_type(m)).is_some();
    let module = name.split('.').next().filter(|m| m.len() < name.len() && known(m));
    Err(Failure::Usage(match module {
        Some(module) => format!("the library has no `{name}`: `vow guide {module}` lists what there is"),
        None => {
            let names: Vec<&str> = TOPICS.iter().map(|(n, _, _)| *n).collect();
            format!(
                "the guide has no part `{name}`; it has {}, the codes of errors, and the modules and functions of the library",
                names.join(", ")
            )
        }
    }))
}

/// Prints the guide, or the parts and the modules that `argv` names.
pub fn guide(argv: &[String]) -> Result<u8, Failure> {
    match argv {
        [] => say!("{}", linked(GUIDE.trim_end())),
        [only] if only == "--list" => say!("{}", list()),
        names => {
            if let Some(o) = names.iter().find(|n| n.starts_with('-')) {
                return Err(Failure::Usage(format!("unknown option `{o}`")));
            }
            let parts = names.iter().map(|n| part(n)).collect::<Result<Vec<String>, Failure>>()?;
            say!("{}", linked(&parts.join("\n\n")));
        }
    }
    Ok(0)
}

/// The line that ends the diagnostics when the guide explains one of them, with its line break; else nothing. The first
/// errors come first, and more than three codes are too much to read at once.
pub fn more(diags: &[Diag]) -> String {
    let explained = explained();
    let mut codes: Vec<&str> = Vec::new();
    for d in diags {
        if !codes.contains(&d.code) && explained.iter().any(|(c, _)| *c == d.code) {
            codes.push(d.code);
        }
    }
    codes.truncate(3);
    if codes.is_empty() {
        String::new()
    } else {
        format!("more: vow guide {}\n", codes.join(" "))
    }
}
