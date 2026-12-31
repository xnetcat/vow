//! The two package files (LANGUAGE.md 4.3). Both are line based: one statement per line,
//! words separated by spaces or tabs, strings in double quotes without escapes, and `//`
//! comments.
//!
//! `vow.pkg`, written by hand or by `vow add`:
//!
//! ```text
//! package NAME
//! version MAJOR.MINOR.PATCH
//! allow KIND..
//! overflow prove|trap|wrap
//! ffi
//! link NAME macos "FILE" linux "SONAME" windows "FILE"
//! dep NAME path "RELATIVE/DIRECTORY"
//! dep NAME git "URL" rev FULL_COMMIT_HASH allow KIND..
//! ```
//!
//! in that order, with the dependencies sorted by name. The `allow` line and the `allow` at the end of
//! any `dep` line may be missing. `ffi` stands in a package that calls C, and after the source of each
//! dependency that does so or has one that does; `link` says which file a library is (docs/FFI.md).
//! `vow.lock` is written by
//! `vow fetch` and records every dependency, direct or not.

use vow_core::lines::hides;
use vow_core::{Diag, Overflow, Span};

use crate::codes;
use crate::effects::{Kind, Kinds};

pub const MANIFEST: &str = "vow.pkg";
pub const LOCK: &str = "vow.lock";

/// Where a dependency comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    /// A directory, relative to the directory of the manifest that names it.
    Path(String),
    Git {
        url: String,
        rev: String,
    },
}

impl Source {
    pub fn describe(&self) -> String {
        match self {
            Source::Path(p) => format!("path \"{p}\""),
            Source::Git { url, rev } => format!("git \"{url}\" rev {rev}"),
        }
    }
}

/// What a package may reach of the system, and where that is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Allow {
    pub kinds: Kinds,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Dep {
    pub name: String,
    pub source: Source,
    /// The dependency's name in the manifest.
    pub span: Span,
    /// Whether the line says that it may call C.
    pub ffi: bool,
    pub allow: Option<Allow>,
}

/// `link NAME macos "FILE" linux "SONAME" windows "FILE"`: which file a library of C is on each system.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibraryFile {
    pub name: String,
    /// Each system with the file.
    pub files: Vec<(String, String)>,
}

/// The systems that a `link` line names.
pub const SYSTEMS: &[&str] = &["macos", "linux", "windows"];

#[derive(Clone, Debug)]
pub struct Manifest {
    pub name: String,
    pub version: String,
    /// What the package itself may reach, with all that it uses.
    pub allow: Option<Allow>,
    /// What `+`, `-` and `*` do in the package's files when a result may not be an `i64`.
    pub overflow: Overflow,
    /// Of a package that calls C: its `link` lines.
    pub ffi: Option<Vec<LibraryFile>>,
    pub deps: Vec<Dep>,
}

/// An `allow` of one of the manifests of a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Limit {
    /// The package it is about.
    pub package: String,
    pub kinds: Kinds,
    pub span: Span,
}

impl Manifest {
    /// Every `allow` in it.
    pub fn limits(&self) -> impl Iterator<Item = Limit> + '_ {
        let all = std::iter::once((&self.name, self.allow)).chain(self.deps.iter().map(|d| (&d.name, d.allow)));
        all.filter_map(|(name, allow)| allow.map(|a| Limit { package: name.clone(), kinds: a.kinds, span: a.span }))
    }

    pub fn dep(&self, name: &str) -> Option<&Dep> {
        self.deps.iter().find(|d| d.name == name)
    }
}

/// One dependency as recorded in `vow.lock`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Locked {
    pub name: String,
    /// A path source is relative to the directory of the lock file.
    pub source: Source,
    pub version: String,
    /// The hash of the contents, of a git dependency only.
    pub sha256: Option<String>,
    /// The names of its direct dependencies, sorted.
    pub deps: Vec<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Lock {
    /// Sorted by name.
    pub packages: Vec<Locked>,
}

const HEADER: &str = "// Written by `vow fetch`. Do not edit.\nlock 1\n";

impl Lock {
    pub fn get(&self, name: &str) -> Option<&Locked> {
        self.packages.iter().find(|p| p.name == name)
    }

    pub fn to_text(&self) -> String {
        let mut out = String::from(HEADER);
        for p in &self.packages {
            let source = match (&p.source, &p.sha256) {
                (Source::Git { url, rev }, sha) => {
                    let sha = sha.as_deref().unwrap_or("");
                    format!("git {} \"{url}\" rev {rev} version {} sha256 {sha}", p.name, p.version)
                }
                (Source::Path(dir), _) => format!("path {} \"{dir}\" version {}", p.name, p.version),
            };
            out.push_str(&source);
            out.push_str(" deps");
            for d in &p.deps {
                out.push(' ');
                out.push_str(d);
            }
            out.push('\n');
        }
        out
    }
}

/// One word or string of a line.
#[derive(Clone, Debug)]
struct Word {
    text: String,
    quoted: bool,
    span: Span,
}

fn span(file: u32, start: usize, end: usize) -> Span {
    let n = |x: usize| u32::try_from(x).unwrap_or(u32::MAX);
    Span::new(file, n(start), n(end))
}

/// The words of every non-empty line.
fn lines(file: u32, text: &str, code: &'static str, diags: &mut Vec<Diag>) -> Vec<Vec<Word>> {
    let mut out = Vec::new();
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        let start = offset;
        offset += line.len();
        // A carriage return belongs to the end of a line only before a line feed.
        let line = line.strip_suffix('\n').map_or(line, |line| line.strip_suffix('\r').unwrap_or(line));
        let mut words = Vec::new();
        let mut i = 0;
        let bytes = line.as_bytes();
        while i < bytes.len() {
            let c = bytes[i];
            if c == b' ' || c == b'\t' {
                i += 1;
                continue;
            }
            if line[i..].starts_with("//") {
                // The carriage return at the end of the line is off already.
                if let Some((k, c)) = line[i..].char_indices().find(|(_, c)| *c == '\r' || hides(*c)) {
                    let at = span(file, start + i + k, start + i + k + c.len_utf8());
                    let number = u32::from(c);
                    diags.push(Diag::new(
                        code,
                        at,
                        format!("a character that nobody sees: expected none in a comment, found U+{number:04X}"),
                    ));
                }
                break;
            }
            let from = i;
            if c == b'"' {
                let Some(close) = line[i + 1..].find('"') else {
                    let at = span(file, start + from, start + line.len());
                    diags.push(Diag::new(code, at, "unterminated string: expected a closing `\"` on the same line"));
                    words.clear();
                    break;
                };
                let inner = &line[i + 1..i + 1 + close];
                i += close + 2;
                let at = span(file, start + from, start + i);
                if inner.chars().any(|c| c == '\\' || c.is_control() || hides(c)) {
                    diags.push(Diag::new(code, at, "a string here may not contain `\\`, control characters or others that nobody sees"));
                }
                words.push(Word { text: inner.to_string(), quoted: true, span: at });
            } else {
                while i < bytes.len() && !matches!(bytes[i], b' ' | b'\t' | b'"') && !line[i..].starts_with("//") {
                    i += 1;
                }
                words.push(Word { text: line[from..i].to_string(), quoted: false, span: span(file, start + from, start + i) });
            }
        }
        if !words.is_empty() {
            out.push(words);
        }
    }
    out
}

/// Words that a package may not be called, besides the names the compiler already uses.
const RESERVED: &[&str] = &[
    "std",
    "test",
    "main",
    "pkg",
    "type",
    "fn",
    "proc",
    "axiom",
    "ghost",
    "let",
    "match",
    "with",
    "as",
    "returns",
    "if",
    "else",
    "true",
    "false",
    "ref",
    "loop",
    "continue",
    "break",
    "auto",
    "import",
    "extern",
    "export",
    "builtin",
    "decreases",
    "par",
    "spawn",
];

/// Whether `name` is written like the name of a package.
fn is_name(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c.is_ascii_lowercase())
        && chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
        && name.len() <= 64
}

/// Why `name` cannot be a package name, or `None` if it can.
pub fn name_error(name: &str) -> Option<String> {
    if !is_name(name) {
        return Some(format!(
            "`{name}` is not a package name: expected a lower-case letter followed by at most 63 lower-case letters, \
             digits and `_`"
        ));
    }
    if RESERVED.contains(&name) {
        return Some(format!("`{name}` cannot be a package name: it is a reserved word"));
    }
    if crate::STD_MODULES.iter().any(|(m, _)| crate::module_name(m) == name) || crate::is_library_prefix(name) {
        return Some(format!("`{name}` cannot be a package name: the standard library uses it"));
    }
    None
}

fn is_version(v: &str) -> bool {
    let parts: Vec<&str> = v.split('.').collect();
    parts.len() == 3
        && parts
            .iter()
            .all(|p| !p.is_empty() && p.len() <= 9 && p.bytes().all(|b| b.is_ascii_digit()) && (p.len() == 1 || !p.starts_with('0')))
}

/// A full commit hash: 40 lower-case hexadecimal digits.
pub fn is_commit(rev: &str) -> bool {
    rev.len() == 40 && is_hex(rev)
}

fn is_hex(s: &str) -> bool {
    s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Whether `path` does not start at the directory it is read from: `/a`, and on Windows also `C:\a`, `C:a` and `\a`.
fn starts_at_root(path: &str) -> bool {
    use std::path::Component;
    path.starts_with('/') || matches!(std::path::Path::new(path).components().next(), Some(Component::Prefix(_) | Component::RootDir))
}

/// Why a git address is refused, or `None` if it may be fetched. Only `https:`, `ssh:` and
/// `file:` addresses are allowed, so that no other transport of `git` (some run commands)
/// can be reached and no part can be mistaken for an option; an address may not carry a
/// password or token, since manifests and lock files are shared.
pub fn url_error(url: &str) -> Option<&'static str> {
    if url.starts_with('-') {
        return Some("an address may not start with `-`");
    }
    if url.chars().any(|c| c.is_whitespace() || c.is_control() || matches!(c, '"' | '\\')) {
        return Some("an address may not contain spaces, quotes, `\\` or control characters");
    }
    if url.contains(['?', '#']) {
        return Some("an address may not have a query or a fragment (they often carry tokens)");
    }
    if let Some(path) = url.strip_prefix("file://") {
        return (!path.starts_with('/')).then_some("a `file:` address is `file:///` and an absolute path");
    }
    let (https, rest) = match (url.strip_prefix("https://"), url.strip_prefix("ssh://")) {
        (Some(r), _) => (true, r),
        (None, Some(r)) => (false, r),
        _ => return Some("expected an `https://`, `ssh://` or `file://` address"),
    };
    let authority = rest.split('/').next().unwrap_or("");
    let (user, host) = match authority.rsplit_once('@') {
        Some((u, h)) => (Some(u), h),
        None => (None, authority),
    };
    if host.is_empty() {
        return Some("the address has no host");
    }
    if host.starts_with('-') || user.is_some_and(|u| u.starts_with('-')) {
        return Some("a host or user name may not start with `-`");
    }
    if user.is_some_and(|u| https || u.contains(':') || u.contains('@')) {
        return Some("an address may not contain a password or token; use git's credential helper or an ssh key");
    }
    None
}

/// The words after `allow`: one or more kinds, or `none`.
fn allowed(words: &[Word], diags: &mut Vec<Diag>) -> Option<Allow> {
    let (head, kinds) = words.split_first()?;
    let span = head.span.to(kinds.last().map_or(head.span, |w| w.span));
    let mut all = Kinds::NONE;
    let none = matches!(kinds, [w] if !w.quoted && w.text == "none");
    if kinds.is_empty() {
        diags.push(Diag::new(codes::E_MANIFEST_SYNTAX, span, "expected `allow KIND..`, or `allow none`"));
    }
    for w in kinds.iter().filter(|_| !none) {
        match Kinds::named(&w.text).filter(|_| !w.quoted) {
            Some(k) => all = all.with(k),
            None => diags.push(
                Diag::new(codes::E_MANIFEST_SYNTAX, w.span, format!("`{}` is nothing that can be allowed", w.text))
                    .note(format!("expected `none`, or some of: files, {}", Kind::ALL.map(|(_, w, _)| w).join(", "))),
            ),
        }
    }
    Some(Allow { kinds: all, span })
}

/// The words after `link`.
fn library_file(words: &[Word]) -> Option<LibraryFile> {
    let (name, rest) = words.split_first().filter(|(n, rest)| !n.quoted && !rest.is_empty() && rest.len() % 2 == 0)?;
    let mut files: Vec<(String, String)> = Vec::new();
    for pair in rest.as_chunks::<2>().0 {
        let (system, file) = (&pair[0], &pair[1]);
        let known = !system.quoted && SYSTEMS.contains(&system.text.as_str()) && files.iter().all(|(s, _)| *s != system.text);
        if !known || !file.quoted || file.text.is_empty() || file.text.len() > 1000 {
            return None;
        }
        files.push((system.text.clone(), file.text.clone()));
    }
    Some(LibraryFile { name: name.text.clone(), files })
}

/// Parses a `vow.pkg`. The result is `None` when there is any error.
pub fn parse_manifest(file: u32, text: &str) -> Result<Manifest, Vec<Diag>> {
    let mut diags = Vec::new();
    let lines = lines(file, text, codes::E_MANIFEST_SYNTAX, &mut diags);
    let mut name: Option<String> = None;
    let mut version: Option<String> = None;
    let mut own: Option<Allow> = None;
    let mut overflow: Option<Overflow> = None;
    let mut ffi: Option<Vec<LibraryFile>> = None;
    let mut deps: Vec<Dep> = Vec::new();
    for words in &lines {
        let head = &words[0];
        let whole = head.span.to(words[words.len() - 1].span);
        let syntax = |expected: &str| Diag::new(codes::E_MANIFEST_SYNTAX, whole, format!("expected `{expected}`"));
        match head.text.as_str() {
            "package" if !head.quoted => match &words[1..] {
                [n] if !n.quoted && name.is_none() && version.is_none() && deps.is_empty() => {
                    if let Some(e) = name_error(&n.text) {
                        diags.push(Diag::new(codes::E_PACKAGE_NAME, n.span, e));
                    }
                    name = Some(n.text.clone());
                }
                [n] if !n.quoted => {
                    diags.push(Diag::new(codes::E_MANIFEST_SYNTAX, whole, "`package NAME` is the first line of the file and appears once"))
                }
                _ => diags.push(syntax("package NAME")),
            },
            "version" if !head.quoted => match &words[1..] {
                [v] if !v.quoted && name.is_some() && version.is_none() && deps.is_empty() => {
                    if !is_version(&v.text) {
                        diags.push(Diag::new(
                            codes::E_PACKAGE_VERSION,
                            v.span,
                            format!("`{}` is not a version: expected MAJOR.MINOR.PATCH, such as 0.1.0", v.text),
                        ));
                    }
                    version = Some(v.text.clone());
                }
                [v] if !v.quoted => {
                    diags.push(Diag::new(codes::E_MANIFEST_SYNTAX, whole, "`version` is the second line of the file and appears once"))
                }
                _ => diags.push(syntax("version MAJOR.MINOR.PATCH")),
            },
            "allow" if !head.quoted => {
                if version.is_none() || own.is_some() || overflow.is_some() || ffi.is_some() || !deps.is_empty() {
                    let msg = "`allow` is the line after `version` and appears once";
                    diags.push(Diag::new(codes::E_MANIFEST_SYNTAX, whole, msg));
                }
                own = allowed(words, &mut diags);
            }
            "overflow" if !head.quoted => {
                if version.is_none() || overflow.is_some() || ffi.is_some() || !deps.is_empty() {
                    let msg = "`overflow` comes after `version` and `allow`, before `ffi` and the dependencies, and appears once";
                    diags.push(Diag::new(codes::E_MANIFEST_SYNTAX, whole, msg));
                }
                let said = match &words[1..] {
                    [w] if !w.quoted => Overflow::named(&w.text),
                    _ => None,
                };
                if said.is_none() {
                    diags.push(syntax("overflow prove`, `overflow trap` or `overflow wrap"));
                }
                overflow = Some(said.unwrap_or_default());
            }
            "ffi" if !head.quoted => {
                if words.len() > 1 {
                    diags.push(syntax("ffi"));
                }
                if version.is_none() || ffi.is_some() || !deps.is_empty() {
                    let msg = "`ffi` comes after `version`, `allow` and `overflow`, before the dependencies, and appears once";
                    diags.push(Diag::new(codes::E_MANIFEST_SYNTAX, whole, msg));
                }
                ffi.get_or_insert_with(Vec::new);
            }
            "link" if !head.quoted => match (library_file(&words[1..]), &mut ffi) {
                (None, _) => {
                    diags.push(syntax("link NAME macos \"FILE\" linux \"SONAME\" windows \"FILE\"` (at least one of the systems)"))
                }
                (Some(l), Some(links)) if deps.is_empty() && links.iter().all(|k| k.name != l.name) => links.push(l),
                _ => {
                    let msg = "`link` lines come after `ffi`, before the dependencies, one for each library";
                    diags.push(Diag::new(codes::E_MANIFEST_SYNTAX, whole, msg));
                }
            },
            "dep" if !head.quoted => {
                // The package may be called `allow`.
                let last = words.iter().enumerate().position(|(i, w)| i > 3 && !w.quoted && w.text == "allow");
                let (words, allow) = words.split_at(last.unwrap_or(words.len()));
                let allow = allowed(allow, &mut diags);
                let calls_c = words.len() > 4 && words.last().is_some_and(|w| !w.quoted && w.text == "ffi");
                let words = &words[..words.len() - usize::from(calls_c)];
                let parsed = match &words[1..] {
                    [n, kind, dir] if !n.quoted && !kind.quoted && kind.text == "path" && dir.quoted => {
                        Some((n, Source::Path(dir.text.clone()), dir.span))
                    }
                    [n, kind, url, k, rev]
                        if !n.quoted && !kind.quoted && kind.text == "git" && url.quoted && !k.quoted && k.text == "rev" && !rev.quoted =>
                    {
                        if !is_commit(&rev.text) {
                            diags.push(Diag::new(
                                codes::E_DEPENDENCY_SOURCE,
                                rev.span,
                                format!("`{}` is not a full commit hash: expected 40 lower-case hexadecimal digits", rev.text),
                            ));
                        }
                        Some((n, Source::Git { url: url.text.clone(), rev: rev.text.clone() }, url.span))
                    }
                    _ => None,
                };
                let Some((n, source, at)) = parsed else {
                    diags.push(syntax("dep NAME path \"DIR\"` or `dep NAME git \"URL\" rev COMMIT"));
                    continue;
                };
                if version.is_none() {
                    diags.push(Diag::new(codes::E_MANIFEST_SYNTAX, whole, "dependencies come after `package` and `version`"));
                }
                if let Some(e) = name_error(&n.text) {
                    diags.push(Diag::new(codes::E_PACKAGE_NAME, n.span, e));
                }
                match &source {
                    Source::Path(p) if p.is_empty() || starts_at_root(p) => diags.push(Diag::new(
                        codes::E_DEPENDENCY_SOURCE,
                        at,
                        format!("`{p}` is not a relative directory: a path dependency is relative to the directory of vow.pkg"),
                    )),
                    Source::Git { url, .. } => {
                        if let Some(e) = url_error(url) {
                            diags.push(Diag::new(codes::E_DEPENDENCY_SOURCE, at, format!("this git address is refused: {e}")));
                        }
                    }
                    Source::Path(_) => {}
                }
                if name.as_deref() == Some(n.text.as_str()) {
                    diags.push(Diag::new(codes::E_DEPENDENCY_ENTRY, n.span, format!("`{}` depends on itself", n.text)));
                } else if deps.iter().any(|d| d.name == n.text) {
                    diags.push(Diag::new(codes::E_DEPENDENCY_ENTRY, n.span, format!("`{}` is listed twice", n.text)));
                } else if deps.last().is_some_and(|d| d.name > n.text) {
                    diags.push(Diag::new(
                        codes::E_DEPENDENCY_ENTRY,
                        n.span,
                        format!("dependencies are sorted by name: put `{}` before `{}`", n.text, deps[deps.len() - 1].name),
                    ));
                }
                deps.push(Dep { name: n.text.clone(), source, span: n.span, ffi: calls_c, allow });
            }
            _ => diags.push(syntax("package`, `version`, `allow`, `overflow`, `ffi`, `link` or `dep")),
        }
    }
    if diags.is_empty() {
        let at = span(file, text.len(), text.len());
        match (name, version) {
            (Some(name), Some(version)) => {
                return Ok(Manifest { name, version, allow: own, overflow: overflow.unwrap_or_default(), ffi, deps })
            }
            (None, _) => diags.push(Diag::new(codes::E_MANIFEST_SYNTAX, at, "missing `package NAME`")),
            (_, None) => diags.push(Diag::new(codes::E_MANIFEST_SYNTAX, at, "missing `version MAJOR.MINOR.PATCH`")),
        }
    }
    Err(diags)
}

/// Parses a `vow.lock`.
pub fn parse_lock(file: u32, text: &str) -> Result<Lock, Vec<Diag>> {
    let mut diags = Vec::new();
    let lines = lines(file, text, codes::E_LOCK_SYNTAX, &mut diags);
    let mut packages: Vec<Locked> = Vec::new();
    let mut header = false;
    for words in &lines {
        let whole = words[0].span.to(words[words.len() - 1].span);
        let text: Vec<&str> = words.iter().map(|w| w.text.as_str()).collect();
        let quoted: Vec<usize> = words.iter().enumerate().filter(|(_, w)| w.quoted).map(|(i, _)| i).collect();
        if !header {
            header = text == ["lock", "1"] && quoted.is_empty();
            if !header {
                diags.push(Diag::new(codes::E_LOCK_SYNTAX, whole, "expected `lock 1` (a lock of another version of vow?)"));
                break;
            }
            continue;
        }
        let parsed = match text.as_slice() {
            ["git", name, url, "rev", rev, "version", v, "sha256", sha, "deps", deps @ ..]
                if quoted == [2] && is_commit(rev) && sha.len() == 64 && is_hex(sha) && url_error(url).is_none() =>
            {
                let source = Source::Git { url: url.to_string(), rev: rev.to_string() };
                Some((name, source, v, Some(sha.to_string()), deps))
            }
            ["path", name, dir, "version", v, "deps", deps @ ..] if quoted == [2] => {
                Some((name, Source::Path(dir.to_string()), v, None, deps))
            }
            _ => None,
        };
        // The library may have taken a name after the lock was written. The manifests say so; the lock has to be
        // read all the same, or `vow fetch` could not write it again and keep the other entries.
        let ok = parsed.filter(|(name, _, v, _, deps)| {
            is_name(name) && is_version(v) && deps.iter().all(|d| is_name(d)) && packages.last().is_none_or(|p| p.name.as_str() < **name)
        });
        match ok {
            Some((name, source, version, sha256, deps)) => packages.push(Locked {
                name: name.to_string(),
                source,
                version: version.to_string(),
                sha256,
                deps: deps.iter().map(|d| d.to_string()).collect(),
            }),
            None => diags.push(Diag::new(codes::E_LOCK_SYNTAX, whole, "malformed entry: run `vow fetch` to write the lock again")),
        }
    }
    if !header && diags.is_empty() {
        diags.push(Diag::new(codes::E_LOCK_SYNTAX, span(file, 0, 0), "expected `lock 1`"));
    }
    if diags.is_empty() {
        Ok(Lock { packages })
    } else {
        Err(diags)
    }
}

/// `text`, a valid manifest, with the dependency `name` set to `source`: replaced where it
/// is, or inserted in name order. Every other line, comments included, stays, and so does what is
/// allowed to a dependency that is replaced.
pub fn set_dep(text: &str, name: &str, source: &Source) -> String {
    let old = parse_manifest(0, text).ok().and_then(|m| m.dep(name).cloned());
    let allow = old.as_ref().and_then(|d| d.allow).map_or(String::new(), |a| format!(" allow {}", a.kinds.words()));
    let ffi = if old.is_some_and(|d| d.ffi) { " ffi" } else { "" };
    let line = format!("dep {name} {}{ffi}{allow}\n", source.describe());
    let mut lines: Vec<String> = text.split_inclusive('\n').map(str::to_string).collect();
    if let Some(last) = lines.last_mut() {
        if !last.ends_with('\n') {
            last.push('\n');
        }
    }
    let dep_name = |l: &str| {
        let mut w = l.split_whitespace();
        (w.next() == Some("dep")).then(|| w.next().map(str::to_string)).flatten()
    };
    if let Some(i) = lines.iter().position(|l| dep_name(l).as_deref() == Some(name)) {
        lines[i] = line;
    } else if let Some(mut i) = lines.iter().position(|l| dep_name(l).is_some_and(|n| n.as_str() > name)) {
        // Before the comment lines that belong to the next entry.
        while i > 0 && lines[i - 1].trim_start().starts_with("//") {
            i -= 1;
        }
        lines.insert(i, line);
    } else {
        lines.push(line);
    }
    lines.concat()
}

#[cfg(test)]
mod tests {
    use super::*;

    const REV: &str = "0123456789abcdef0123456789abcdef01234567";

    fn errors(text: &str) -> Vec<(&'static str, String)> {
        let ds = parse_manifest(0, text).expect_err("should fail");
        ds.into_iter().map(|d| (d.code, text[d.span.start as usize..d.span.end as usize].to_string())).collect()
    }

    #[test]
    fn a_manifest() {
        let text = format!(
            "// mine\npackage app\nversion 1.2.0\n\ndep a path \"../a\" // near\ndep b git \"https://x.example/b.git\" rev {REV}\n"
        );
        let m = parse_manifest(0, &text).expect("parses");
        assert_eq!((m.name.as_str(), m.version.as_str(), m.deps.len()), ("app", "1.2.0", 2));
        assert_eq!(m.deps[0].source, Source::Path("../a".into()));
        assert_eq!(m.deps[1].source, Source::Git { url: "https://x.example/b.git".into(), rev: REV.into() });
        assert_eq!(m.limits().count(), 0);
    }

    /// As in a source file: what a person reads in it is what is there.
    #[test]
    fn nothing_is_hidden() {
        let hidden = ["\u{1b}", "\u{c}", "\r", "\u{85}", "\u{202e}", "\u{2028}"];
        for c in hidden {
            assert_eq!(errors(&format!("package app // a{c}b\nversion 1.2.0\n")), [("E4010", c.to_string())], "{c:?}");
            let string = format!("\"../{c}a\"");
            assert_eq!(errors(&format!("package app\nversion 1.2.0\ndep a path {string}\n")), [("E4010", string)], "{c:?}");
        }
        assert_eq!(errors("package app\nversion 1.2.0\n// a\r"), [("E4010", "\r".to_string())]);
        assert!(parse_manifest(0, "// \t\u{e9}\u{a0}\u{1f600}\r\npackage app // mine\r\nversion 1.2.0\r\n").is_ok());
    }

    #[test]
    fn what_is_allowed() {
        let text = format!(
            "package app\nversion 1.2.0\nallow files clock\ndep a path \"allow\" allow none\ndep allow path \"x\" allow input\ndep b git \"https://x.example/b.git\" rev {REV} allow network // all\n"
        );
        let m = parse_manifest(0, &text).expect("parses");
        let limits: Vec<_> =
            m.limits().map(|l| (l.package, l.kinds.words(), text[l.span.start as usize..l.span.end as usize].to_string())).collect();
        let expected = [
            ("app", "read-files write-files clock", "allow files clock"),
            ("a", "none", "allow none"),
            ("allow", "input", "allow input"),
            ("b", "network", "allow network"),
        ];
        assert_eq!(limits, expected.map(|(p, k, s)| (p.to_string(), k.to_string(), s.to_string())));
        assert_eq!(m.deps.len(), 3);
    }

    #[test]
    fn manifest_errors_point_at_the_problem() {
        let head = "package app\nversion 0.1.0\n";
        let cases: &[(String, &str, &str)] = &[
            ("package Std\nversion 0.1.0\n".into(), "E4011", "Std"),
            ("package std\nversion 0.1.0\n".into(), "E4011", "std"),
            ("package option\nversion 0.1.0\n".into(), "E4011", "option"),
            ("package io\nversion 0.1.0\n".into(), "E4011", "io"),
            ("package i64\nversion 0.1.0\n".into(), "E4011", "i64"),
            ("package app\nversion 01.0.0\n".into(), "E4012", "01.0.0"),
            (format!("{head}dep app path \"x\"\n"), "E4013", "app"),
            (format!("{head}dep a path \"x\"\ndep a path \"y\"\n"), "E4013", "a"),
            (format!("{head}dep b path \"x\"\ndep a path \"y\"\n"), "E4013", "a"),
            (format!("{head}dep a path \"/etc\"\n"), "E4014", "\"/etc\""),
            (format!("{head}dep a git \"https://x/a\" rev abc123\n"), "E4014", "abc123"),
            (format!("{head}dep a git \"ext::sh\" rev {REV}\n"), "E4014", "\"ext::sh\""),
            (format!("{head}dep a git \"-oProxyCommand=x\" rev {REV}\n"), "E4014", "\"-oProxyCommand=x\""),
            (format!("{head}dep a path x\n"), "E4010", "dep a path x"),
            (format!("{head}depend a\n"), "E4010", "depend a"),
            ("version 0.1.0\npackage app\n".into(), "E4010", "version 0.1.0"),
            (format!("{head}dep a path \"x\n"), "E4010", "\"x"),
            (format!("{head}allow\n"), "E4010", "allow"),
            (format!("{head}allow file\n"), "E4010", "file"),
            (format!("{head}allow none clock\n"), "E4010", "none"),
            (format!("{head}allow \"clock\"\n"), "E4010", "\"clock\""),
            (format!("{head}allow clock\nallow none\n"), "E4010", "allow none"),
            (format!("{head}dep a path \"x\"\nallow clock\n"), "E4010", "allow clock"),
            ("package app\nallow clock\nversion 0.1.0\n".into(), "E4010", "allow clock"),
            (format!("{head}dep a path \"x\" allow\n"), "E4010", "allow"),
            (format!("{head}dep a path \"x\" allow none x\n"), "E4010", "none"),
            (format!("{head}dep a path \"x\" clock\n"), "E4010", "dep a path \"x\" clock"),
            (format!("{head}dep a allow clock\n"), "E4010", "dep a allow clock"),
        ];
        for (text, code, at) in cases {
            let got = errors(text);
            assert_eq!(got.first().map(|(c, s)| (*c, s.as_str())), Some((*code, *at)), "{text:?}: {got:?}");
        }
        assert_eq!(errors("")[0].0, "E4010");
        assert_eq!(errors("package a\n")[0].0, "E4010");
    }

    #[test]
    fn addresses() {
        for ok in ["https://x.example/r.git", "ssh://git@x.example/r", "ssh://x.example:22/r", "file:///tmp/r.git"] {
            assert_eq!(url_error(ok), None, "{ok}");
        }
        for bad in [
            "http://x/r",
            "git://x/r",
            "git@x:r",
            "ext::sh -c id",
            "/tmp/r",
            "-u",
            "--upload-pack=x",
            "file://r",
            "https://user:pw@x/r",
            "https://token@x/r",
            "ssh://u:pw@x/r",
            "ssh://-oProxyCommand=id/r",
            "ssh://-u@x/r",
            "https://x/r?token=1",
            "https:///r",
            "https://x/a b",
            "https://x/\n",
        ] {
            assert!(url_error(bad).is_some(), "{bad}");
        }
    }

    #[test]
    fn locks_round_trip_and_reject_damage() {
        let lock = Lock {
            packages: vec![
                Locked {
                    name: "a".into(),
                    source: Source::Path("../a".into()),
                    version: "0.1.0".into(),
                    sha256: None,
                    deps: vec!["b".into()],
                },
                Locked {
                    name: "b".into(),
                    source: Source::Git { url: "file:///r".into(), rev: REV.into() },
                    version: "2.0.0".into(),
                    sha256: Some("ab".repeat(32)),
                    deps: Vec::new(),
                },
            ],
        };
        let text = lock.to_text();
        assert_eq!(parse_lock(0, &text).expect("parses"), lock);
        for bad in [
            text.replace("lock 1", "lock 2"),
            text.replace(&"ab".repeat(32), "../../x"),
            text.replace("path a ", "path a_ "),
            text.replace("git b ", "git A "),
            String::new(),
        ] {
            let e = parse_lock(0, &bad);
            // Renaming `a` to `a_` keeps the order, so it parses and is caught as stale.
            assert!(e.is_err() || bad.contains("path a_ "), "{bad}");
        }
    }

    #[test]
    fn set_dep_keeps_order_and_comments() {
        let base = "package app\nversion 0.1.0\n// about c\ndep c path \"c\"";
        let a = set_dep(base, "a", &Source::Path("a".into()));
        assert_eq!(a, "package app\nversion 0.1.0\ndep a path \"a\"\n// about c\ndep c path \"c\"\n");
        let d = set_dep(&a, "d", &Source::Path("d".into()));
        assert!(d.ends_with("dep c path \"c\"\ndep d path \"d\"\n"));
        let c = set_dep(&d, "c", &Source::Path("new".into()));
        assert!(c.contains("// about c\ndep c path \"new\"\n") && !c.contains("\"c\""), "{c}");
        parse_manifest(0, &c).expect("still valid");
        let limited = c.replace("path \"new\"", "path \"new\" allow  output files // why");
        let e = set_dep(&limited, "c", &Source::Path("newer".into()));
        assert!(e.contains("dep c path \"newer\" allow read-files write-files output\n"), "{e}");
        parse_manifest(0, &e).expect("still valid");
    }
}
