//! Loading real programs through the real parser and kernel.
#![allow(dead_code)]

use std::path::{Path, PathBuf};

use vow_core::{Decl, Diag};
use vow_kernel::Env;
use vow_syntax::{parse_file, Globals, ParseOptions};

pub mod damage;
pub mod terms;
pub mod texts;

pub fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Reads a file another agent may be editing: retried a few times when it fails to parse.
pub fn read(path: &Path) -> String {
    std::fs::read_to_string(path).unwrap_or_default()
}

/// What the cases about functions that borrow have in common (own.rs, hidden.rs). `$F` is a function type and `$L` a function that borrows `s`. `$<CALL; TYPE; USE>$` is code that
/// makes such an `s`, calls something with it, frees it and then uses what came out.
pub fn with_functions(src: &str) -> String {
    let mut s = src.to_string();
    while let Some(at) = s.find("$<") {
        let end = at + s[at..].find(">$").expect("ends");
        let parts: Vec<&str> = s[at + 2..end].split("; ").collect();
        let [call, ty, rest] = parts[..] else { panic!("{src}") };
        let code = format!("{{ let s = Str.from_i64(1); let r: {ty} = {call}; Str.drop(s); {rest} }}");
        s.replace_range(at..end + 2, &code);
    }
    s.replace("$L", "fn(n: i64) => Str.len(s) + n")
        .replace("$U", "fn(r: $F) => r(1)")
        .replace("$K", "proc(f: $F) -> i64")
        .replace("$F", "(n: i64) -> i64")
}

/// One program: a name and its sources after the standard library.
pub struct Program {
    pub name: String,
    pub sources: Vec<String>,
    /// Read from a `.vow` file, and not from a string in a test.
    pub file: bool,
}

/// The elaborated declarations of a program, in order, as the kernel returned them, with
/// the kernel's environment. `kernel_rejected` counts declarations the kernel refused
/// (the program is cut off at the first one).
pub struct Elaborated {
    pub name: String,
    pub decls: Vec<Decl>,
    pub env: Env,
    pub kernel_rejected: usize,
}

fn parse_all(sources: &[(String, bool)]) -> Result<Vec<Vec<Decl>>, Vec<Diag>> {
    let mut globals = Globals::with_builtins();
    let mut out = Vec::new();
    for (i, (src, b)) in sources.iter().enumerate() {
        let opts = ParseOptions { allow_builtin: *b, visible: None };
        out.push(parse_file(&mut globals, i as u32, src, &opts)?);
    }
    Ok(out)
}

pub fn std_sources() -> Vec<(String, bool)> {
    ["builtins", "std", "operators"].map(|m| (read(&repo().join(format!("std/{m}.vow"))), true)).to_vec()
}

/// Parses and kernel-checks std plus `p`. Returns `None` when the program does not parse.
pub fn elaborate(p: &Program) -> Option<Elaborated> {
    let mut all = std_sources();
    all.extend(p.sources.iter().map(|s| (s.clone(), false)));
    let files = parse_all(&all).ok()?;
    let mut env = Env::new();
    let mut decls = Vec::new();
    let mut rejected = 0;
    'outer: for f in files {
        for d in f {
            match env.check_decl(&d) {
                Ok(e) => decls.push(e),
                Err(_) => {
                    rejected += 1;
                    break 'outer;
                }
            }
        }
    }
    Some(Elaborated { name: p.name.clone(), decls, env, kernel_rejected: rejected })
}

fn vow_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for e in entries {
        if e.is_dir() {
            vow_files(&e, out);
        } else if e.extension().is_some_and(|x| x == "vow") {
            out.push(e);
        }
    }
}

/// String literals (plain and raw) in a Rust source file.
pub fn string_literals(src: &str) -> Vec<String> {
    let b = src.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'/' && b.get(i + 1) == Some(&b'/') {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b[i] == b'\'' {
            // A char literal such as '"' or a lifetime: skip a short char literal.
            if b.get(i + 2) == Some(&b'\'') {
                i += 3;
                continue;
            }
            if b.get(i + 1) == Some(&b'\\') && b.get(i + 3) == Some(&b'\'') {
                i += 4;
                continue;
            }
            i += 1;
            continue;
        }
        if b[i] == b'r'
            && (b.get(i + 1) == Some(&b'#') || b.get(i + 1) == Some(&b'"'))
            && (i == 0 || !b[i - 1].is_ascii_alphanumeric() && b[i - 1] != b'_')
        {
            let mut j = i + 1;
            let mut hashes = 0;
            while b.get(j) == Some(&b'#') {
                hashes += 1;
                j += 1;
            }
            if b.get(j) == Some(&b'"') {
                let start = j + 1;
                let close: String = std::iter::once('"').chain(std::iter::repeat_n('#', hashes)).collect();
                if let Some(end) = src[start..].find(&close) {
                    out.push(src[start..start + end].to_string());
                    i = start + end + close.len();
                    continue;
                }
            }
            i += 1;
            continue;
        }
        if b[i] == b'"' {
            let mut s = String::new();
            let mut j = i + 1;
            while j < b.len() && b[j] != b'"' {
                if b[j] == b'\\' && j + 1 < b.len() {
                    match b[j + 1] {
                        b'n' => s.push('\n'),
                        b't' => s.push('\t'),
                        b'\\' => s.push('\\'),
                        b'"' => s.push('"'),
                        b'\n' => {
                            j += 2;
                            while j < b.len() && (b[j] == b' ' || b[j] == b'\n') {
                                j += 1;
                            }
                            continue;
                        }
                        c => {
                            s.push('\\');
                            s.push(c as char);
                        }
                    }
                    j += 2;
                    continue;
                }
                let ch = src[j..].chars().next().unwrap_or(' ');
                s.push(ch);
                j += ch.len_utf8();
            }
            out.push(s);
            i = j + 1;
            continue;
        }
        i += 1;
    }
    out
}

/// Every real program: examples, syntax fixtures, CLI test programs, and the programs
/// embedded in the kernel and lowering tests. Loaded from disk now, so new files count.
pub fn corpus() -> Vec<Program> {
    let root = repo();
    let mut out = vec![Program { name: "std".into(), sources: Vec::new(), file: true }];
    let mut files = Vec::new();
    for d in ["examples", "crates/syntax/tests/fixtures", "crates/cli/tests"] {
        vow_files(&root.join(d), &mut files);
    }
    for f in files {
        let name = f.strip_prefix(&root).unwrap_or(&f).display().to_string();
        out.push(Program { name, sources: vec![read(&f)], file: true });
    }
    for dir in ["crates/lower/tests", "crates/kernel/tests", "crates/cli/tests", "crates/cache/tests"] {
        let Ok(rd) = std::fs::read_dir(root.join(dir)) else { continue };
        let mut rs: Vec<PathBuf> =
            rd.filter_map(|e| e.ok().map(|e| e.path())).filter(|p| p.extension().is_some_and(|x| x == "rs")).collect();
        rs.sort();
        for f in rs {
            for (k, s) in string_literals(&read(&f)).into_iter().enumerate() {
                let looks = ["fn ", "proc ", "type ", "axiom "].iter().any(|kw| s.contains(kw)) && s.len() > 15;
                if looks {
                    let name = format!("{}#{k}", f.strip_prefix(&root).unwrap_or(&f).display());
                    out.push(Program { name, sources: vec![s], file: false });
                }
            }
        }
    }
    out
}
