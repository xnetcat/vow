//! `vow new`, `vow add` and `vow fetch`: the commands that write `vow.pkg` and
//! `vow.lock`. `add` and `fetch` are the only ones that use the network.

use std::path::{Path, PathBuf};

use vow_core::Diag;

use super::Failure;
use crate::files::write_file;
use crate::load::{package_dir, relative_path};
use crate::pkg::graph::{resolve, Graph, Mode, Sources};
use crate::pkg::manifest::{self, Lock, Manifest, Source, LOCK, MANIFEST};
use crate::{disk, render, say, Source as Shown};

/// The diagnostics as text, in the files of `sources`.
fn rejected(diags: Vec<Diag>, sources: &Sources) -> Failure {
    let shown: Vec<Shown> = sources.files.iter().map(|(path, text)| Shown { path: path.clone(), text: text.clone() }).collect();
    let mut out: String = diags.iter().map(|d| render::human(d, &shown, MANIFEST)).collect();
    out.push_str(&format!("{} error(s)\n", diags.len()));
    Failure::Rejected(out)
}

/// The directory of the package the working directory is in.
pub fn current_package() -> Result<PathBuf, Failure> {
    let cwd =
        std::env::current_dir().and_then(disk::canonicalize).map_err(|e| Failure::Io(format!("cannot find the working directory: {e}")))?;
    package_dir(&cwd.join("x"))
        .ok_or_else(|| Failure::Io(format!("no {MANIFEST} here or in a directory above (`vow new NAME` creates a package)")))
}

/// The name of the package at `dir`, if its manifest has one.
pub fn name(dir: &Path) -> Option<String> {
    let text = disk::read_of_package(dir, MANIFEST).ok()?;
    manifest::parse_manifest(0, &text).ok().map(|m| m.name)
}

fn read_manifest(dir: &Path) -> Result<Found, Failure> {
    disk::find_of_package(dir, MANIFEST).map_err(|e| Failure::Io(format!("cannot read {}: {e}", dir.join(MANIFEST).display())))
}

fn write(path: &Path, text: &str) -> Result<(), Failure> {
    write_file(path, text.as_bytes(), 0o644).map_err(|e| Failure::Io(format!("cannot write {}: {e}", path.display())))
}

/// What was read from a file of a package, and the path without links at which it was found.
type Found = (PathBuf, String);

/// Gives the file `name` of the package at `dir` the text `new`. `old`: what was read from it, or `None` if it was not there.
fn change(dir: &Path, name: &str, old: Option<&Found>, new: &str) -> Result<(), Failure> {
    // A link stays one. Where it leads was looked at when the file was read, and it can lead out of the package by now.
    let written = match old {
        None => crate::replace::create(&dir.join(name), new.as_bytes()),
        Some((file, old)) => crate::replace::rewrite(file, old.as_bytes(), new.as_bytes()),
    };
    written.map_err(|e| Failure::Io(format!("cannot write {}: {e}", dir.join(name).display())))
}

/// The lock of the package at `dir`, if there is one. A lock that is damaged or cannot be read
/// is an error: writing a new one over it would forget which contents were pinned.
fn current_lock(dir: &Path, sources: &mut Sources) -> Result<Option<(Lock, Found)>, Failure> {
    let path = dir.join(LOCK);
    // Only one that is not there is none: one that cannot be looked at would be overwritten.
    let found = match disk::find_of_package(dir, LOCK) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if path.symlink_metadata().is_ok_and(|m| m.is_symlink()) {
                return Err(Failure::Io(format!("cannot read {}: it is a link to a file that is not there", path.display())));
            }
            return Ok(None);
        }
        read => read.map_err(|e| Failure::Io(format!("cannot read {}: {e}", path.display())))?,
    };
    let file = sources.add(&path, found.1.clone());
    let lock = manifest::parse_lock(file, &found.1).map_err(|ds| rejected(ds, sources))?;
    Ok(Some((lock, found)))
}

/// Parses `text` as the manifest of `dir`, resolves it, fetching what is missing, and
/// returns the graph. Nothing is written.
fn resolve_fetching(dir: &Path, text: &str) -> Result<(Manifest, Graph, Option<(Lock, Found)>), Failure> {
    let mut sources = Sources::new(0);
    let file = sources.add(&dir.join(MANIFEST), text.to_string());
    let root = manifest::parse_manifest(file, text).map_err(|ds| rejected(ds, &sources))?;
    let lock = current_lock(dir, &mut sources)?;
    let graph = resolve(dir, &root, lock.as_ref().map(|l| &l.0), Mode::Fetch, &mut sources).map_err(|ds| rejected(ds, &sources))?;
    Ok((root, graph, lock))
}

/// Writes the lock of `graph` when it differs from `old`, which was read before the graph was made.
fn write_lock(dir: &Path, graph: &Graph, old: Option<&(Lock, Found)>) -> Result<(), Failure> {
    let lock = graph.lock();
    let count = lock.packages.len();
    if old.is_some_and(|(old, _)| *old == lock) {
        say!("{LOCK} is up to date ({count} package(s))");
        return Ok(());
    }
    change(dir, LOCK, old.map(|(_, found)| found), &lock.to_text())?;
    say!("wrote {} ({count} package(s))", dir.join(LOCK).display());
    Ok(())
}

pub fn fetch(args: &[String]) -> Result<u8, Failure> {
    if let Some(a) = args.first() {
        return Err(Failure::Usage(format!("unexpected argument `{a}`")));
    }
    let dir = current_package()?;
    let (_, text) = read_manifest(&dir)?;
    let (_, graph, old) = resolve_fetching(&dir, &text)?;
    write_lock(&dir, &graph, old.as_ref())?;
    Ok(0)
}

pub fn add(args: &[String]) -> Result<u8, Failure> {
    let usage = |m: &str| Failure::Usage(m.to_string());
    let (mut name, mut path, mut url, mut rev) = (None, None, None, None);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let slot = match a.as_str() {
            "--path" => &mut path,
            "--git" => &mut url,
            "--rev" => &mut rev,
            s if s.starts_with('-') => return Err(usage(&format!("unknown option `{s}`"))),
            _ => {
                if name.replace(a.clone()).is_some() {
                    return Err(usage(&format!("unexpected argument `{a}`")));
                }
                continue;
            }
        };
        let value = it.next().ok_or_else(|| usage(&format!("{a} needs a value")))?;
        if slot.replace(value.clone()).is_some() {
            return Err(usage(&format!("{a} is given twice")));
        }
    }
    let name = name.ok_or_else(|| usage("missing NAME"))?;
    if let Some(e) = manifest::name_error(&name) {
        return Err(Failure::Usage(e));
    }
    let dir = current_package()?;
    let source = match (path, url, rev) {
        (Some(p), None, None) => {
            let to = disk::canonicalize(&p).map_err(|e| Failure::Io(format!("cannot read {p}: {e}")))?;
            let rel = relative_path(&dir, &to);
            if rel.is_empty() {
                return Err(usage("a package cannot depend on itself"));
            }
            if rel.chars().any(|c| c.is_control() || matches!(c, '"' | '\\')) {
                return Err(usage(&format!("the path `{rel}` cannot be written in {MANIFEST}")));
            }
            Source::Path(rel)
        }
        (None, Some(url), Some(rev)) => {
            if let Some(e) = manifest::url_error(&url) {
                return Err(Failure::Usage(format!("this git address is refused: {e}")));
            }
            if !manifest::is_commit(&rev) {
                return Err(usage("--rev needs the full commit hash: 40 lower-case hexadecimal digits"));
            }
            Source::Git { url, rev }
        }
        _ => return Err(usage("give either --path DIR, or --git URL and --rev COMMIT")),
    };
    let manifest_path = dir.join(MANIFEST);
    let found = read_manifest(&dir)?;
    let text = &found.1;
    let new = manifest::set_dep(text, &name, &source);
    let (_, graph, old) = resolve_fetching(&dir, &new)?;
    if new != *text {
        change(&dir, MANIFEST, Some(&found), &new)?;
        say!("added `{name}` to {}", manifest_path.display());
    }
    write_lock(&dir, &graph, old.as_ref())?;
    Ok(0)
}

/// The files of a new package, in the directory `new/`. In all of them `NAME` stands for its name, and in `AGENTS.md`
/// `MAIN` for the file to check.
struct Kind {
    /// The option that asks for it; the one without is what `vow new NAME` makes.
    option: Option<&'static str>,
    files: &'static [(&'static str, &'static str)],
    main: &'static str,
    /// What to try there.
    first: &'static str,
}

macro_rules! template {
    ($dir:literal: $($file:literal),+) => { &[$(($file, include_str!(concat!("new/", $dir, "/", $file)))),+] };
}

impl Kind {
    /// AGENTS.md, with the commands that work in such a package.
    fn notes(&self) -> String {
        const RUN: &str = "vow run MAIN -- ARG     # check, build and run it\n";
        const PAGE: &str = "vow build MAIN --target web -o out --style style.css && vow run serve.vow   # build the page and serve it\n";
        let text = include_str!("new/AGENTS.md");
        let text = match self.option {
            Some("--lib") => text.replace(RUN, ""),
            Some("--page") => text.replace(RUN, PAGE),
            _ => text.to_string(),
        };
        text.replace("MAIN", self.main)
    }
}

const KINDS: &[Kind] = &[
    Kind {
        option: None,
        files: template!("plain": "NAME.vow", "main.vow", "tests.vow"),
        main: "main.vow",
        first: "`vow test` and `vow run main.vow`",
    },
    Kind {
        option: Some("--cli"),
        files: template!("cli": "NAME.vow", "main.vow", "tests.vow"),
        main: "main.vow",
        first: "`vow test` and `vow run main.vow -- --help`",
    },
    Kind { option: Some("--lib"), files: template!("lib": "NAME.vow", "tests.vow"), main: "NAME.vow", first: "`vow test`" },
    Kind {
        option: Some("--server"),
        files: template!("server": "NAME.vow", "main.vow", "tests.vow"),
        main: "main.vow",
        first: "`vow test` and `vow run main.vow`",
    },
    Kind {
        option: Some("--page"),
        files: template!("page": "NAME.vow", "main.vow", "serve.vow", "tests.vow", "style.css"),
        main: "main.vow",
        first: "`vow test`, and `vow build main.vow --target web -o out --style style.css && vow run serve.vow`",
    },
];

const IGNORED: &str = ".vow-cache/\n# What `vow build` writes\n/NAME\n/main\n/out/\n*.wasm\n# What `vow profile` writes\n*.profile.html\n";

pub fn new(args: &[String]) -> Result<u8, Failure> {
    let (mut name, mut kind) = (None, None);
    for a in args {
        if let Some(k) = KINDS.iter().find(|k| k.option == Some(a)) {
            if kind.replace(k).is_some() {
                return Err(Failure::Usage("a package is of one kind".into()));
            }
        } else if a.starts_with("--") {
            return Err(Failure::Usage(format!("unknown option `{a}`")));
        } else if name.replace(a).is_some() {
            return Err(Failure::Usage(format!("unexpected argument `{a}`")));
        }
    }
    let name = name.ok_or_else(|| Failure::Usage("missing NAME".into()))?;
    if let Some(e) = manifest::name_error(name) {
        return Err(Failure::Usage(e));
    }
    let kind = kind.unwrap_or(&KINDS[0]);
    let named = |text: &str| text.replace("NAME", name);
    let mut files = vec![
        (MANIFEST.to_string(), named("package NAME\nversion 0.1.0\n")),
        (LOCK.to_string(), Lock::default().to_text()),
        (".gitignore".to_string(), named(IGNORED)),
        // For coding agents: most read AGENTS.md, Claude Code reads CLAUDE.md, where this line stands for the other file.
        ("AGENTS.md".to_string(), named(&kind.notes())),
        ("CLAUDE.md".to_string(), "@AGENTS.md\n".to_string()),
    ];
    for (file, text) in kind.files {
        let mut text = named(text);
        if file.ends_with(".vow") {
            // Where a line breaks depends on the length of the name.
            text = crate::fmt::format(&text).map_err(|_| Failure::Io(format!("{file}: the template cannot be parsed")))?;
        }
        files.push((named(file), text));
    }
    let dir = Path::new(name);
    let fail = |e: std::io::Error| Failure::Io(format!("cannot create {name}: {e}"));
    // Never write into a directory that exists: its files are someone's.
    std::fs::create_dir(dir).map_err(fail)?;
    for (file, text) in files {
        write(&dir.join(file), &text)?;
    }
    say!("created package `{name}` in {name}/; try {} there", kind.first);
    Ok(0)
}
