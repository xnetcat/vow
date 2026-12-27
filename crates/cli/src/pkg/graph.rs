//! Resolving the dependencies of a package: every package of the program, each in one
//! version, with the `vow.lock` they give. A build resolves offline, from the path
//! dependencies and the cache; `vow fetch` and `vow add` may fetch.

use std::collections::{BTreeMap, VecDeque};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use vow_core::{Diag, Overflow, Span};

use super::commit::{self, Known};
use super::manifest::{self, LibraryFile, Limit, Lock, Locked, Manifest, Source, MANIFEST};
use super::tree::{self, Tree};
use crate::codes;
use crate::disk;
use crate::load::{refused, relative_path};

/// The manifests and lock read, so that diagnostics can point into them. They get the
/// file numbers from `first`.
pub struct Sources {
    pub first: u32,
    pub files: Vec<(String, String)>,
}

impl Sources {
    pub fn new(first: u32) -> Sources {
        Sources { first, files: Vec::new() }
    }

    pub fn add(&mut self, path: &Path, text: String) -> u32 {
        let n = self.first.saturating_add(u32::try_from(self.files.len()).unwrap_or(u32::MAX));
        self.files.push((path.display().to_string(), text));
        n
    }
}

/// One package of a program.
#[derive(Clone, Debug)]
pub struct Package {
    pub name: String,
    pub version: String,
    /// The canonical directory; of a git package, its entry in the cache.
    pub dir: PathBuf,
    /// What its manifest says about sums that may not fit.
    pub overflow: Overflow,
    /// The direct dependencies, sorted.
    pub deps: Vec<String>,
    /// The verified contents of a git package: what is compiled is what was hashed.
    pub files: Option<Rc<Tree>>,
    /// Where it comes from; a path is canonical.
    source: Source,
    sha256: Option<String>,
    /// The names from the root package to this one.
    chain: Vec<String>,
}

/// The packages of a program.
#[derive(Clone, Debug)]
pub struct Graph {
    pub root: String,
    /// Every package by name, the root included.
    pub packages: BTreeMap<String, Package>,
    /// Every `allow` of their manifests.
    pub limits: Vec<Limit>,
    /// The packages that call C, each with its `link` lines.
    pub ffi: BTreeMap<String, Vec<LibraryFile>>,
}

impl Graph {
    pub fn get(&self, name: &str) -> Option<&Package> {
        self.packages.get(name)
    }

    /// The lock that records this graph.
    pub fn lock(&self) -> Lock {
        let root_dir = self.packages.get(&self.root).map(|p| p.dir.clone()).unwrap_or_default();
        let packages = self
            .packages
            .values()
            .filter(|p| p.name != self.root)
            .map(|p| Locked {
                name: p.name.clone(),
                source: match &p.source {
                    Source::Path(dir) => Source::Path(relative_path(&root_dir, Path::new(dir))),
                    git => git.clone(),
                },
                version: p.version.clone(),
                sha256: p.sha256.clone(),
                deps: p.deps.clone(),
            })
            .collect();
        Lock { packages }
    }
}

/// How git dependencies are obtained.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// From the cache only, as `vow.lock` says. Nothing is fetched.
    Offline,
    /// Fetching what is missing.
    Fetch,
}

fn diag(code: &'static str, span: Span, message: impl Into<String>) -> Diag {
    Diag::new(code, span, message)
}

fn route(chain: &[String]) -> String {
    chain.join(" -> ")
}

fn source_note(chain: &[String], source: &Source, version: &str) -> String {
    format!("{}: {}, version {version}", route(chain), source.describe())
}

/// Resolves the package at `root_dir` (canonical), whose manifest is `root`, numbered
/// `root_file` in `sources`. `lock` is the current `vow.lock`, when there is a readable
/// one.
pub fn resolve(root_dir: &Path, root: &Manifest, lock: Option<&Lock>, mode: Mode, sources: &mut Sources) -> Result<Graph, Vec<Diag>> {
    let mut graph = Graph { root: root.name.clone(), packages: BTreeMap::new(), limits: Vec::new(), ffi: BTreeMap::new() };
    graph.packages.insert(
        root.name.clone(),
        Package {
            name: root.name.clone(),
            version: root.version.clone(),
            dir: root_dir.to_path_buf(),
            overflow: root.overflow,
            deps: root.deps.iter().map(|d| d.name.clone()).collect(),
            files: None,
            source: Source::Path(root_dir.display().to_string()),
            sha256: None,
            chain: vec![root.name.clone()],
        },
    );
    let mut todo: VecDeque<(String, Manifest)> = VecDeque::from([(root.name.clone(), root.clone())]);
    let mut lines: Vec<(String, manifest::Dep)> = Vec::new();
    while let Some((from, manifest)) = todo.pop_front() {
        let (from_dir, from_source, from_chain) = match graph.packages.get(&from) {
            Some(p) => (p.dir.clone(), p.source.clone(), p.chain.clone()),
            None => continue,
        };
        graph.limits.extend(manifest.limits());
        graph.ffi.extend(manifest.ffi.clone().map(|links| (from.clone(), links)));
        lines.extend(manifest.deps.iter().map(|d| (from.clone(), d.clone())));
        let from_git = graph.packages.get(&from).is_some_and(|p| p.files.is_some());
        for dep in &manifest.deps {
            let fail = |code, msg: String| vec![diag(code, dep.span, msg)];
            let mut chain = from_chain.clone();
            chain.push(dep.name.clone());
            // A git package may reach only other git packages: a path would leave it.
            let source = match &dep.source {
                Source::Path(rel) => {
                    if from_git {
                        return Err(fail(
                            codes::E_GIT_PATH_DEPENDENCY,
                            format!("`{from}` is a git package, so its dependencies must be git packages, but `{}` is a path", dep.name),
                        ));
                    }
                    if let Some(why) = refused(&from_dir.join(rel)) {
                        let msg = format!("cannot read dependency `{}` at `{rel}`: {why}", dep.name);
                        return Err(fail(codes::E_DEPENDENCY_UNREADABLE, msg));
                    }
                    let dir = disk::canonicalize(from_dir.join(rel)).map_err(|e| {
                        fail(codes::E_DEPENDENCY_UNREADABLE, format!("cannot read dependency `{}` at `{rel}`: {e}", dep.name))
                    })?;
                    Source::Path(dir.display().to_string())
                }
                Source::Git { url, .. } => {
                    let local_parent = matches!(&from_source, Source::Git { url, .. } if url.starts_with("file:"));
                    if from_git && url.starts_with("file:") && !local_parent {
                        return Err(fail(
                            codes::E_GIT_PATH_DEPENDENCY,
                            format!("`{from}` was fetched from a remote, so it may not depend on the local repository of `{}`", dep.name),
                        ));
                    }
                    dep.source.clone()
                }
            };
            if let Some(known) = graph.packages.get(&dep.name) {
                if known.source != source {
                    return Err(vec![diag(
                        codes::E_VERSION_CONFLICT,
                        dep.span,
                        format!("two versions of package `{}` in one program", dep.name),
                    )
                    .note(source_note(&known.chain, &known.source, &known.version))
                    .note(format!("{}: {}", route(&chain), source.describe()))]);
                }
                continue;
            }
            let (dir, files, sha256) = match &source {
                Source::Path(dir) => (PathBuf::from(dir), None, None),
                Source::Git { url, rev } => {
                    let (dir, tree) = git_package(&dep.name, url, rev, lock, mode, dep.span)?;
                    let sha = tree.hash();
                    (dir, Some(Rc::new(tree)), Some(sha))
                }
            };
            let manifest_path = dir.join(MANIFEST);
            let text = match &files {
                Some(t) => t.0.get(MANIFEST).map(|b| String::from_utf8(b.clone()).map_err(|_| "not valid UTF-8".to_string())),
                None => Some(disk::read_of_package(&dir, MANIFEST).map_err(|e| e.to_string())),
            };
            let text = match text {
                Some(Ok(t)) => t,
                Some(Err(e)) => return Err(fail(codes::E_DEPENDENCY_UNREADABLE, format!("cannot read {}: {e}", manifest_path.display()))),
                None => return Err(fail(codes::E_DEPENDENCY_UNREADABLE, format!("`{}` has no {MANIFEST} at its root", dep.name))),
            };
            let file = sources.add(&manifest_path, text.clone());
            let found = manifest::parse_manifest(file, &text)?;
            if found.name != dep.name {
                return Err(fail(
                    codes::E_DEPENDENCY_UNREADABLE,
                    format!("the dependency `{}` is package `{}` according to its {MANIFEST}", dep.name, found.name),
                ));
            }
            if let Source::Path(d) = &source {
                let rel = relative_path(root_dir, Path::new(d));
                if rel.chars().any(|c| c.is_control() || matches!(c, '"' | '\\')) {
                    return Err(fail(codes::E_DEPENDENCY_UNREADABLE, format!("`{rel}` cannot be written in {}", manifest::LOCK)));
                }
            }
            graph.packages.insert(
                dep.name.clone(),
                Package {
                    name: dep.name.clone(),
                    version: found.version.clone(),
                    dir,
                    overflow: found.overflow,
                    deps: found.deps.iter().map(|d| d.name.clone()).collect(),
                    files,
                    source,
                    sha256,
                    chain,
                },
            );
            todo.push_back((dep.name.clone(), found));
        }
    }
    let silent = calls_c_silently(&graph, &lines);
    if silent.is_empty() {
        Ok(graph)
    } else {
        Err(silent)
    }
}

/// `E4041` for each `dep` line of a package that calls C, itself or through others, and that does
/// not say so.
fn calls_c_silently(graph: &Graph, lines: &[(String, manifest::Dep)]) -> Vec<Diag> {
    // Each package that reaches C, with the next one on the way there.
    let mut reach: BTreeMap<&str, Option<&str>> = graph.ffi.keys().map(|n| (n.as_str(), None)).collect();
    loop {
        let more = lines.iter().find(|(from, dep)| !reach.contains_key(from.as_str()) && reach.contains_key(dep.name.as_str()));
        let Some((from, dep)) = more else { break };
        reach.insert(from, Some(&dep.name));
    }
    let silent = lines.iter().filter(|(_, d)| !d.ffi && reach.contains_key(d.name.as_str()));
    silent
        .map(|(_, d)| {
            let mut way = vec![d.name.as_str()];
            while let Some(Some(next)) = reach.get(way[way.len() - 1]) {
                way.push(next);
            }
            let how = if way.len() == 1 { "calls C".to_string() } else { format!("uses a package that calls C ({})", way.join(" -> ")) };
            diag(codes::E_FFI_DEPENDENCY, d.span, format!("the package `{}` {how}, and this line does not allow it", d.name))
                .note("nothing checks what C does with the memory of the program; if you trust the package, write `ffi` after its source")
                .note(format!("`vow check` lists what is assumed of the functions of C: `dep {} {} ffi`", d.name, d.source.describe()))
        })
        .collect()
}

/// The cache directory and verified contents of a git dependency: those that `vow.lock` records and that the commit has. The hash in the lock
/// alone would not do: the cache can have the package that it belongs to from somewhere else.
fn git_package(name: &str, url: &str, rev: &str, lock: Option<&Lock>, mode: Mode, span: Span) -> Result<(PathBuf, Tree), Vec<Diag>> {
    let fail = |code, msg: String| vec![diag(code, span, msg)];
    let cache = tree::cache_dir().map_err(|e| fail(codes::E_NOT_FETCHED, e))?;
    let cache = disk::canonicalize(&cache).unwrap_or(cache);
    let wanted = Source::Git { url: url.to_string(), rev: rev.to_string() };
    let locked = lock.and_then(|l| l.get(name)).filter(|p| p.source == wanted).and_then(|p| p.sha256.clone());
    if let Some(sha) = &locked {
        let dir = cache.join(sha);
        if dir.is_dir() {
            match Tree::read(&dir) {
                Ok(t) if t.hash() == *sha => match commit::known(&cache, url, rev, &t) {
                    Known::Proved => {
                        #[cfg(not(target_arch = "wasm32"))]
                        disk::asked(|| disk::Asked::Package(dir.clone(), sha.clone()));
                        return Ok((dir, t));
                    }
                    Known::Other if mode == Mode::Offline => {
                        disk::not_again();
                        let msg = format!("the contents that vow.lock records for `{name}` are not those of the commit {rev}");
                        return Err(vec![diag(codes::E_HASH_MISMATCH, span, msg)
                            .note(format!("vow.lock records {sha}, which are the files of another package or version"))
                            .note("run `vow fetch`, which compares vow.lock with what the address gives")]);
                    }
                    // `vow fetch` asks the address, and a build says that nobody did.
                    _ => {}
                },
                found if mode == Mode::Offline => {
                    disk::not_again();
                    let (what, files) = match found {
                        Ok(t) => (format!("their SHA-256 is {}", t.hash()), t.describe()),
                        Err(e) => (e, Vec::new()),
                    };
                    let mut d =
                        diag(codes::E_HASH_MISMATCH, span, format!("the contents of `{name}` in {} do not match vow.lock", dir.display()))
                            .note(format!("vow.lock records {sha}; {what}"));
                    for line in files {
                        d = d.note(line);
                    }
                    return Err(vec![d.note("`vow fetch` fetches it again")]);
                }
                _ => {}
            }
        }
    }
    if mode == Mode::Offline {
        // Whether it was fetched since is no question that is recorded.
        disk::not_again();
        return Err(match locked {
            Some(sha) if cache.join(&sha).is_dir() => {
                let msg = format!("nothing in the package cache says that the address of `{name}` gave its commit: run `vow fetch`");
                vec![diag(codes::E_NOT_FETCHED, span, msg)
                    .note("vow 0.2.1 and earlier kept no record of it, so what they fetched is fetched once more")]
            }
            Some(_) => {
                fail(codes::E_NOT_FETCHED, format!("`{name}` has not been fetched: run `vow fetch` (a build never uses the network)"))
            }
            None => fail(codes::E_LOCK_STALE, format!("vow.lock has no entry for the commit of `{name}`: run `vow fetch`")),
        });
    }
    fetched(name, url, rev, locked, &cache, span)
}

/// Nothing can be fetched in a browser.
#[cfg(target_arch = "wasm32")]
fn fetched(name: &str, _: &str, _: &str, _: Option<String>, _: &Path, span: Span) -> Result<(PathBuf, Tree), Vec<Diag>> {
    Err(vec![diag(codes::E_FETCH, span, format!("cannot fetch `{name}`: packages cannot be fetched here"))])
}

/// Fetches a git dependency, whose contents are to have the hash `locked`, and puts it into the cache.
#[cfg(not(target_arch = "wasm32"))]
fn fetched(name: &str, url: &str, rev: &str, locked: Option<String>, cache: &Path, span: Span) -> Result<(PathBuf, Tree), Vec<Diag>> {
    let fail = |code, msg: String| vec![diag(code, span, msg)];
    let (fetched, objects) = super::git::fetch(url, rev, cache).map_err(|e| fail(codes::E_FETCH, format!("cannot fetch `{name}`: {e}")))?;
    let sha = fetched.hash();
    if let Some(expected) = locked.filter(|l| *l != sha) {
        let mut d = diag(codes::E_HASH_MISMATCH, span, format!("the fetched contents of `{name}` do not match vow.lock"))
            .note(format!("vow.lock records {expected}; the repository gives {sha} for the same commit"));
        for line in fetched.describe() {
            d = d.note(line);
        }
        return Err(vec![d]);
    }
    let dir = tree::store(cache, &fetched).map_err(|e| fail(codes::E_FETCH, e))?;
    commit::keep(cache, url, rev, &objects).map_err(|e| fail(codes::E_FETCH, e))?;
    Ok((dir, fetched))
}
