//! Loading the files of a program (LANGUAGE.md 4.1): the root file named on the command
//! line and, depth first, every file it imports directly or transitively.
//!
//! - An import path must be relative (`E4004`) and end in `.vow` (`E4003`). It is
//!   resolved against the directory of the importing file as that file was reached; it
//!   may use `..` and leave the root file's directory.
//! - A file is identified by its canonical path (symbolic links and `..` resolved), so a
//!   file reached through several paths is loaded once, under the first path that reached
//!   it.
//! - An imported file that cannot be read is `E4002`, one that is not UTF-8 is `E4005`,
//!   an import that leads back to a file still being loaded is `E4001` (the message names
//!   the whole cycle), and more than [`MAX_FILES`] files is `E4006`. Each is reported at
//!   the import's path literal, in the importing file.
//! - Files get consecutive file numbers in the order they are first reached, the root
//!   first, so every diagnostic names the right file. [`Loaded::order`] lists them in
//!   dependency order: every file after the files it imports, the root last.
//!
//! A path that starts with `std/` names a module of the standard library, which is part of
//! the compiler ([`crate::STD_MODULES`]) and not read from disk; `./std/x.vow` is a file
//! of the program. A module's own imports are all of this kind.
//!
//! **Packages** (LANGUAGE.md 4.3). A file belongs to the package whose directory, the
//! nearest one with a `vow.pkg` above it, holds it. `pkg:NAME/file.vow` names a file of a
//! direct dependency `NAME` of the importing file's package. A relative import from a
//! package file must stay in that package (`E4026`). A git dependency is read from the
//! verified contents of the cache, never from the network.
//!
//! The loader never recurses (an explicit stack holds the files being loaded) and never
//! reads a file twice.

use std::collections::{BTreeMap, HashMap};
use std::path::{Component, Path, PathBuf};

use vow_core::{Diag, Overflow, Span};

use crate::codes;
use crate::disk;
pub use crate::disk::{on_another_disk, refused, ONLY_IN_VAR};
use crate::pkg::graph::{self, Graph, Sources};
use crate::pkg::manifest::{self, LibraryFile, Limit, LOCK, MANIFEST};

/// The most files one program may have, the root included.
pub const MAX_FILES: usize = 10_000;

/// The import of a dependency's file starts with this.
pub const PACKAGE: &str = "pkg:";

/// The package a file belongs to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilePackage {
    pub name: String,
    /// The package's canonical directory.
    pub dir: PathBuf,
    /// Whether it is a dependency, not the package of the root file.
    pub dependency: bool,
    /// What `+`, `-` and `*` do in its files when a result may not be an `i64`.
    pub overflow: Overflow,
}

/// One user file of a program.
#[derive(Clone, Debug)]
pub struct LoadedFile {
    /// The path the file was first reached by, for diagnostics.
    pub path: String,
    pub text: String,
    /// The canonical path, which identifies the file.
    pub canon: PathBuf,
    /// Whether this is a module of the standard library, not a file of the user's.
    pub library: bool,
    /// The package the file belongs to, when it belongs to one.
    pub package: Option<FilePackage>,
    /// The file numbers of the files it imports, in source order, without repeats.
    pub imports: Vec<u32>,
    /// Whether the text is that of a git package, whatever the disk or an editor has.
    pub verified: bool,
}

/// The files of a program.
#[derive(Clone, Debug)]
pub struct Loaded {
    /// The file number of `files[0]`, the root; `files[i]` has number `first_file + i`.
    pub first_file: u32,
    pub files: Vec<LoadedFile>,
    /// Every file number in dependency order: each file after the files it imports.
    /// The root is last.
    pub order: Vec<u32>,
    /// Loading errors (`E4xxx`, and parse errors in an import section).
    pub diags: Vec<Diag>,
    /// What the packages of the program may reach of the system.
    pub limits: Vec<Limit>,
    /// The packages that call C, each with its `link` lines.
    pub ffi: BTreeMap<String, Vec<LibraryFile>>,
}

impl LoadedFile {
    /// `""` for a file of a program that is no package.
    pub fn package_name(&self) -> &str {
        self.package.as_ref().map_or("", |p| &p.name)
    }

    /// What `+`, `-` and `*` do in it when a result may not be an `i64`.
    pub fn overflow(&self) -> Overflow {
        match &self.package {
            _ if self.library => crate::library_overflow(&self.path),
            Some(p) => p.overflow,
            None => Overflow::default(),
        }
    }
}

impl Loaded {
    /// Whether the program was loaded to show itself in a window ([`load_window`]).
    pub fn is_window(&self) -> bool {
        self.files.iter().any(|f| f.library && f.path == WINDOW_FILE)
    }

    /// Which package each file is of, for the rules about the whole program.
    pub fn packages(&self) -> vow_lower::Packages {
        let own = (self.first_file..).zip(&self.files).filter(|(_, f)| !f.library);
        own.map(|(n, f)| (n, f.package_name().to_string())).collect()
    }

    pub fn file(&self, number: u32) -> Option<&LoadedFile> {
        self.files.get(number.checked_sub(self.first_file)? as usize)
    }

    /// The file numbers `number` imports directly or transitively, itself excluded.
    pub fn transitive_imports(&self, number: u32) -> Vec<u32> {
        let mut seen = vec![false; self.files.len()];
        let mut out = Vec::new();
        let mut todo = vec![number];
        while let Some(f) = todo.pop() {
            for &i in self.file(f).map(|x| &x.imports[..]).unwrap_or(&[]) {
                let k = (i - self.first_file) as usize;
                if !seen[k] && i != number {
                    seen[k] = true;
                    out.push(i);
                    todo.push(i);
                }
            }
        }
        out
    }
}

/// What an import path of a standard library module starts with.
pub const LIBRARY: &str = "std/";
/// The directory standard library files are shown in and identified by.
const LIBRARY_DIR: &str = "<std>";

/// The path that imports the standard library module `f`.
pub fn library_import(f: &LoadedFile) -> String {
    f.path.replacen(LIBRARY_DIR, "std", 1)
}

/// Why the root file could not be loaded. Errors in imported files are diagnostics.
#[derive(Debug)]
pub enum RootError {
    Io(std::io::Error),
    NotUtf8,
}

impl std::fmt::Display for RootError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            RootError::Io(e) => write!(f, "{e}"),
            RootError::NotUtf8 => f.write_str("not valid UTF-8"),
        }
    }
}

enum ReadError {
    Io(std::io::Error),
    NotUtf8,
}

/// The text at a path that was judged ([`disk::read_itself`]).
fn read_text(canon: &Path) -> Result<String, ReadError> {
    text_of(disk::read_itself(canon))
}

fn text_of(bytes: std::io::Result<Vec<u8>>) -> Result<String, ReadError> {
    String::from_utf8(bytes.map_err(ReadError::Io)?).map_err(|_| ReadError::NotUtf8)
}

/// `dir/rel` with `.` components dropped, as a display string.
fn join_display(dir: &Path, rel: &str) -> String {
    let joined = dir.join(rel);
    let mut out = PathBuf::new();
    for c in joined.components() {
        if c != Component::CurDir {
            out.push(c);
        }
    }
    out.to_string_lossy().into_owned()
}

/// Says how to import a file of the library that was looked for on the disk.
fn in_the_library(path: &str, d: Diag) -> Diag {
    match path.rsplit_once(LIBRARY) {
        Some((before, name)) if before.ends_with('/') && crate::STD_MODULES.iter().any(|(n, _)| *n == name) => {
            d.note(format!("hint: the library is in the compiler: `import \"{LIBRARY}{name}\";` in every directory"))
        }
        _ => d,
    }
}

/// How `path` is reached from the directory `dir`, both absolute: `../a/b.vow`. Only the names are looked at.
fn relative(dir: &Path, path: &Path) -> Option<String> {
    let same = dir.components().zip(path.components()).take_while(|(a, b)| a == b).count();
    // With nothing but the root in common, a way up to it would say less than the path itself.
    if same < 2 {
        return None;
    }
    let up = dir.components().skip(same).map(|_| "..".to_string());
    let down = path.components().skip(same).map(|c| c.as_os_str().to_string_lossy().into_owned());
    Some(up.chain(down).collect::<Vec<_>>().join("/"))
}

/// The canonical path of `path`, which must exist.
fn identity(path: &Path) -> std::io::Result<PathBuf> {
    disk::canonicalize(path)
}

/// Where the text of a file comes from before the disk is asked: what an editor has open, by
/// canonical path. A file that was never saved has the canonical path of its directory and its name.
pub type Open<'a> = &'a dyn Fn(&Path) -> Option<String>;

/// Loads the program whose root file is `root`. With `root_text`, that text is used
/// instead of reading `root`; imports are still read from disk relative to `root`.
/// User files are numbered from `first_file`.
pub fn load(root: &str, root_text: Option<String>, first_file: u32) -> Result<Loaded, RootError> {
    load_open(root, root_text, first_file, &|_| None)
}

/// [`load`] for a page that is to be a window: `host` is the module that opens windows on the system, and `name` what the window is called.
/// The program gets `std/ui/window.vow` for its `import "std/ui/dom.vow";`, and one file more, which begins at [`WINDOW_START`].
pub fn load_window(root: &str, first_file: u32, host: &str, name: &str) -> Result<Loaded, RootError> {
    load_all(root, None, first_file, &|_| None, Some((host, name)), false)
}

/// The proc without parameters where a program in a window begins. No program can declare it.
pub const WINDOW_START: &str = "std.window.start";
/// The path that the file with it is shown as.
pub const WINDOW_FILE: &str = "<window>";

/// [`load`], with the texts of the files that are `open`.
pub fn load_open(root: &str, root_text: Option<String>, first_file: u32, open: Open) -> Result<Loaded, RootError> {
    load_all(root, root_text, first_file, open, None, false)
}

/// [`load_open`] for `vow check` and the language server, whose answer nobody runs. The source of a module of
/// [`crate::WINDOW_MODULES`] finds the others here, which call C without a `vow.pkg` that says so. It is told by its path,
/// which any file can have: whatever makes code of a program, or runs it, uses the other functions.
pub fn load_to_read(root: &str, root_text: Option<String>, first_file: u32, open: Open) -> Result<Loaded, RootError> {
    load_all(root, root_text, first_file, open, None, true)
}

fn load_all(
    root: &str,
    root_text: Option<String>,
    first_file: u32,
    open: Open,
    window: Option<(&str, &str)>,
    to_read: bool,
) -> Result<Loaded, RootError> {
    if let Some(why) = refused(Path::new(root)) {
        return Err(RootError::Io(std::io::Error::new(std::io::ErrorKind::PermissionDenied, why)));
    }
    let text = match root_text {
        Some(t) => t,
        None => match text_of(disk::read_named(root)) {
            Ok(t) => t,
            Err(ReadError::Io(e)) => return Err(RootError::Io(e)),
            Err(ReadError::NotUtf8) => return Err(RootError::NotUtf8),
        },
    };
    let canon = vow_lsp::engine::identity(Path::new(root));
    let package = package_dir(&canon);
    let mut l = Loader {
        loaded: Loaded { first_file, files: Vec::new(), order: Vec::new(), diags: Vec::new(), limits: Vec::new(), ffi: BTreeMap::new() },
        by_canon: HashMap::new(),
        stack: Vec::new(),
        on_stack: Vec::new(),
        full: false,
        graph: None,
        open,
        far: false,
        window: window.is_some(),
        window_source: to_read && package.is_none() && is_window_source(&canon),
    };
    let own = package.map(|dir| FilePackage { name: String::new(), dir, dependency: false, overflow: Overflow::default() });
    l.enter(root.to_string(), text, canon, false, own.clone());
    if let Some(own) = own {
        l.load_packages(&own.dir);
    }
    l.run();
    if let Some((host, name)) = window {
        l.add_window(host, name);
    }
    Ok(l.loaded)
}

/// Loads the program `text` from the address `root`. It belongs to no package, and imports only the library.
pub fn load_far(root: &str, text: String, first_file: u32) -> Loaded {
    load_text(root.to_string(), text, first_file, true)
}

/// Loads the file `module` of the library itself, like `crypto/sha2.vow`, with the text `text`.
pub fn load_module(module: &str, text: String, first_file: u32) -> Loaded {
    load_text(format!("<std>/{module}"), text, first_file, false)
}

fn load_text(root: String, text: String, first_file: u32, far: bool) -> Loaded {
    let mut l = Loader {
        loaded: Loaded { first_file, files: Vec::new(), order: Vec::new(), diags: Vec::new(), limits: Vec::new(), ffi: BTreeMap::new() },
        by_canon: HashMap::new(),
        stack: Vec::new(),
        on_stack: Vec::new(),
        full: false,
        graph: None,
        open: &|_| None,
        far,
        window: false,
        window_source: false,
    };
    let canon = PathBuf::from(&root);
    l.enter(root, text, canon, !far, None);
    l.run();
    l.loaded
}

/// Whether `file` is where the library keeps one of [`crate::WINDOW_MODULES`]: somebody reads or edits the library itself.
fn is_window_source(file: &Path) -> bool {
    crate::WINDOW_MODULES.iter().any(|(name, _)| file.ends_with(Path::new(LIBRARY).join(name)))
}

/// Where the text of an imported file comes from.
enum From<'a> {
    /// A module of the standard library.
    Library(&'a str),
    /// A file of a git package, from its verified contents.
    Verified(&'a str, FilePackage),
    Disk(Option<FilePackage>),
}

/// What the manifests of a program say.
struct Packages {
    /// The name of the package of the root file.
    name: String,
    /// What it says about overflow.
    overflow: Overflow,
    /// What is allowed to it and to others.
    limits: Vec<Limit>,
    ffi: BTreeMap<String, Vec<LibraryFile>>,
    /// When it has dependencies.
    graph: Option<Graph>,
}

/// The package at `dir`, with its dependencies resolved offline and matching `vow.lock`.
fn resolve_offline(dir: &Path, sources: &mut Sources) -> Result<Packages, Vec<Diag>> {
    let fail = |code, msg: String| vec![Diag::new(code, Span::NONE, msg)];
    let path = dir.join(MANIFEST);
    let text = disk::read_of_package(dir, MANIFEST)
        .map_err(|e| fail(codes::E_DEPENDENCY_UNREADABLE, format!("cannot read {}: {e}", path.display())))?;
    let file = sources.add(&path, text.clone());
    let root = manifest::parse_manifest(file, &text)?;
    if root.deps.is_empty() {
        let ffi = root.ffi.clone().map(|links| (root.name.clone(), links)).into_iter().collect();
        return Ok(Packages { limits: root.limits().collect(), name: root.name, overflow: root.overflow, ffi, graph: None });
    }
    let lock_path = dir.join(LOCK);
    let text = disk::read_of_package(dir, LOCK)
        .map_err(|e| fail(codes::E_LOCK_STALE, format!("cannot read {}: {e}; run `vow fetch`", lock_path.display())))?;
    let file = sources.add(&lock_path, text.clone());
    let lock = manifest::parse_lock(file, &text)?;
    let graph = graph::resolve(dir, &root, Some(&lock), graph::Mode::Offline, sources)?;
    if graph.lock() != lock {
        let msg = format!("{} does not match the manifests: run `vow fetch`", lock_path.display());
        return Err(vec![Diag::new(codes::E_LOCK_STALE, Span::new(file, 0, 0), msg)]);
    }
    Ok(Packages { name: root.name, overflow: root.overflow, limits: graph.limits.clone(), ffi: graph.ffi.clone(), graph: Some(graph) })
}

/// A file being loaded: its number, its imports, and how many have been handled.
struct Frame {
    file: u32,
    imports: Vec<vow_syntax::Import>,
    next: usize,
}

struct Loader<'a> {
    loaded: Loaded,
    by_canon: HashMap<PathBuf, u32>,
    stack: Vec<Frame>,
    /// Whether each file (by index) is on the stack.
    on_stack: Vec<bool>,
    /// Whether `E4006` was reported.
    full: bool,
    /// The packages of the program, when the root package has dependencies.
    graph: Option<Graph>,
    open: Open<'a>,
    /// Whether the root comes from the network, and may import nothing but the library.
    far: bool,
    /// Whether the program is to be a window.
    window: bool,
    /// Whether the root file is the source of one of [`crate::WINDOW_MODULES`], which imports the others, and is only read.
    window_source: bool,
}

/// Whether `dir` is a package: it has a `vow.pkg`. A link counts wherever it leads. When that is
/// nowhere, reading it is an error; its files do not silently belong to no package or to another.
pub fn is_package(dir: &Path) -> bool {
    disk::is_entry(&dir.join(MANIFEST))
}

/// The directory of the package `file` belongs to: the nearest one above it that is one.
pub fn package_dir(file: &Path) -> Option<PathBuf> {
    file.ancestors().skip(1).find(|d| is_package(d)).map(Path::to_path_buf)
}

impl Loader<'_> {
    fn number(&self, index: usize) -> u32 {
        self.loaded.first_file + index as u32
    }

    /// Reads the root package's manifest and lock, resolves its dependencies offline and
    /// checks that the lock records exactly what was found. The files read become sources
    /// of diagnostics, outside the import order.
    fn load_packages(&mut self, dir: &Path) {
        let mut sources = Sources::new(self.number(self.loaded.files.len()));
        let found = resolve_offline(dir, &mut sources);
        for (path, text) in sources.files {
            let canon = PathBuf::from(&path);
            self.loaded.files.push(LoadedFile { path, text, canon, library: false, package: None, imports: Vec::new(), verified: false });
            self.on_stack.push(false);
        }
        match found {
            Ok(Packages { name, overflow, limits, ffi, graph }) => {
                self.loaded.limits = limits;
                self.loaded.ffi = ffi;
                if let Some(own) = self.loaded.files[0].package.as_mut() {
                    own.name = name;
                    own.overflow = overflow;
                }
                self.graph = graph;
            }
            Err(ds) => {
                self.loaded.diags.extend(ds);
                // Without the packages, only what the root file imports is unknown.
                self.stack.clear();
                self.on_stack[0] = false;
                self.loaded.order.push(self.number(0));
            }
        }
    }

    /// Adds the file that shows the page of the root file in a window.
    fn add_window(&mut self, host: &str, name: &str) {
        let name: String = name.chars().map(|c| if c.is_control() || "\\\"${}".contains(c) { ' ' } else { c }).collect();
        let stem = Path::new(host).file_stem().unwrap_or_default().to_string_lossy();
        let text = format!(
            "import \"{LIBRARY}{host}\";\nproc {WINDOW_START}() -> Bool {{ {stem}.run(\"{name}\", page.start, page.step, page.stop) }}\n"
        );
        let file = self.enter(WINDOW_FILE.into(), text, WINDOW_FILE.into(), true, None);
        let root = self.loaded.first_file;
        let i = self.index(file);
        self.loaded.files[i].imports.push(root);
        self.run();
    }

    /// Registers a new file and pushes it on the stack.
    fn enter(&mut self, path: String, text: String, canon: PathBuf, library: bool, package: Option<FilePackage>) -> u32 {
        let file = self.number(self.loaded.files.len());
        let imports = match vow_syntax::imports(file, &text) {
            Ok(mut is) => {
                // The module itself, and what comes before every module.
                let before = path.strip_prefix("<std>/") == vow_syntax::OPERATORS.strip_prefix(LIBRARY)
                    || crate::STD_FILES.iter().any(|(p, _)| *p == path);
                if let Some(at) = vow_syntax::names_operators(&text, library).filter(|_| !(library && before)) {
                    let span = Span::new(file, at.start as u32, at.end as u32);
                    is.push(vow_syntax::Import { path: vow_syntax::OPERATORS.to_string(), span });
                }
                is
            }
            Err(ds) => {
                self.loaded.diags.extend(ds);
                Vec::new()
            }
        };
        self.by_canon.insert(canon.clone(), file);
        self.loaded.files.push(LoadedFile { path, text, canon, library, package, imports: Vec::new(), verified: false });
        self.on_stack.push(true);
        self.stack.push(Frame { file, imports, next: 0 });
        file
    }

    fn index(&self, file: u32) -> usize {
        (file - self.loaded.first_file) as usize
    }

    fn run(&mut self) {
        while let Some(top) = self.stack.last_mut() {
            if top.next == top.imports.len() {
                let file = top.file;
                self.stack.pop();
                let i = self.index(file);
                self.on_stack[i] = false;
                self.loaded.order.push(file);
                continue;
            }
            let import = top.imports[top.next].clone();
            top.next += 1;
            let from = top.file;
            if let Some(target) = self.resolve(from, &import) {
                let i = self.index(from);
                let imports = &mut self.loaded.files[i].imports;
                if !imports.contains(&target) {
                    imports.push(target);
                }
            }
        }
    }

    /// The file number `import` (in file `from`) refers to, loading the file if it is
    /// new; `None` after reporting an error.
    fn resolve(&mut self, from: u32, import: &vow_syntax::Import) -> Option<u32> {
        let err = |code, msg: String| Diag::new(code, import.span, msg);
        if let Some(name) = import.path.strip_prefix(LIBRARY) {
            let name = if self.window && name == "ui/dom.vow" { "ui/window.vow" } else { name };
            // What calls the system is only for the file that opens the window, and for its own source.
            let library = self.loaded.files[self.index(from)].library;
            let seen = if self.window_source { library || from == self.loaded.first_file } else { library || name == "ui/window.vow" };
            let hidden = if self.window || self.window_source { crate::WINDOW_MODULES } else { &[] };
            let hidden = hidden.iter().filter(|_| seen);
            let Some((name, text)) = crate::STD_MODULES.iter().chain(hidden).find(|(n, _)| *n == name) else {
                let known: Vec<String> = crate::STD_MODULES.iter().map(|(n, _)| format!("`{LIBRARY}{n}`")).collect();
                let d = err(codes::E_IMPORT_UNREADABLE, format!("the standard library has no module `{}`", import.path)).note(format!(
                    "its modules are {}; for a directory of your own write `./{}`",
                    known.join(", "),
                    import.path
                ));
                self.loaded.diags.push(d);
                return None;
            };
            let canon = PathBuf::from(format!("{LIBRARY_DIR}/{name}"));
            return self.target(import, format!("{LIBRARY_DIR}/{name}"), canon, From::Library(text));
        }
        if self.far {
            let msg = format!("a program from an address imports only the library (`{LIBRARY}..`), not `{}`", import.path);
            self.loaded
                .diags
                .push(err(codes::E_FAR_IMPORT, msg).note("download the program and what it imports, and run the file".to_string()));
            return None;
        }
        if let Some(rest) = import.path.strip_prefix(PACKAGE) {
            return self.resolve_package(from, import, rest);
        }
        let rel = Path::new(&import.path);
        if rel.is_absolute() || import.path.starts_with('/') {
            let msg = format!("import path `{}` is absolute: expected a path relative to the importing file's directory", import.path);
            let dir = Path::new(&self.loaded.files[self.index(from)].path).parent().unwrap_or(Path::new("")).to_path_buf();
            let mut d = err(codes::E_IMPORT_ABSOLUTE, msg);
            if let Some(path) =
                identity(if dir.as_os_str().is_empty() { Path::new(".") } else { &dir }).ok().and_then(|dir| relative(&dir, rel))
            {
                d = d.note(format!("hint: `import \"{path}\";`"));
            }
            self.loaded.diags.push(d);
            return None;
        }
        if rel.extension().is_none_or(|e| e != "vow") || rel.file_stem().is_none() {
            let msg = format!("import path `{}` does not end in `.vow`", import.path);
            self.loaded.diags.push(err(codes::E_IMPORT_NOT_VOW, msg));
            return None;
        }
        let importer = &self.loaded.files[self.index(from)];
        let package = importer.package.clone();
        if let Some(p) = package.clone().filter(|p| self.files_of(&p.name).is_some()) {
            return self.resolve_in_git(from, import, &p);
        }
        let dir = Path::new(&importer.path).parent().unwrap_or(Path::new(""));
        let display = join_display(dir, &import.path);
        let read_path = dir.join(&import.path);
        if let Some(why) = refused(&read_path) {
            self.loaded.diags.push(err(codes::E_IMPORT_UNREADABLE, format!("cannot read imported file `{display}`: {why}")));
            return None;
        }
        let canon = match identity(&read_path).or_else(|e| self.unsaved(&read_path).ok_or(e)) {
            Ok(c) => c,
            Err(e) => {
                let d = err(codes::E_IMPORT_UNREADABLE, format!("cannot read imported file `{display}`: {e}"));
                self.loaded.diags.push(in_the_library(&import.path, d));
                return None;
            }
        };
        if let Some(p) = &package {
            let owner = package_dir(&canon);
            if owner.as_deref() != Some(p.dir.as_path()) {
                let msg = format!(
                    "`{}` leads outside the directory of package `{}`: a package's files import only its own files \
                     and, as `{PACKAGE}NAME/file.vow`, those of its dependencies",
                    import.path, p.name
                );
                let mut d = err(codes::E_LEAVES_PACKAGE, msg);
                let other = self.graph.iter().flat_map(|g| g.packages.values()).find(|x| Some(x.dir.as_path()) == owner.as_deref());
                if let Some(other) = other {
                    let rel = canon.strip_prefix(&other.dir).unwrap_or(&canon).display().to_string();
                    d = d.note(format!("that file is in package `{}`: write `import \"{PACKAGE}{}/{rel}\";`", other.name, other.name));
                }
                self.loaded.diags.push(d);
                return None;
            }
        }
        self.target(import, display, canon, From::Disk(package))
    }

    /// The path that identifies `path`, a file that is open and not on disk.
    fn unsaved(&self, path: &Path) -> Option<PathBuf> {
        let dir = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let canon = identity(dir).ok()?.join(path.file_name()?);
        (self.open)(&canon).map(|_| canon)
    }

    /// The verified contents of the git package `name`.
    fn files_of(&self, name: &str) -> Option<std::rc::Rc<crate::pkg::tree::Tree>> {
        self.graph.as_ref()?.get(name)?.files.clone()
    }

    /// `pkg:NAME/path` in file `from`; `rest` is what follows `pkg:`.
    fn resolve_package(&mut self, from: u32, import: &vow_syntax::Import, rest: &str) -> Option<u32> {
        let fail = |l: &mut Loader, code, msg: String| {
            l.loaded.diags.push(Diag::new(code, import.span, msg));
            None
        };
        let Some(own) = self.loaded.files[self.index(from)].package.clone() else {
            let msg = format!("`{}`: this file belongs to no package (there is no {MANIFEST} above it)", import.path);
            return fail(self, codes::E_NO_PACKAGE, msg);
        };
        let (name, rel) = rest.split_once('/').unwrap_or((rest, ""));
        let plain = !rel.is_empty() && rel.split('/').all(|c| crate::pkg::tree::component_error(c).is_none());
        if manifest::name_error(name).is_some() || !plain || !rel.ends_with(".vow") {
            let msg = format!("`{}` is not a package import: expected `{PACKAGE}NAME/file.vow`, without `.` or `..`", import.path);
            return fail(self, codes::E_PACKAGE_IMPORT_PATH, msg);
        }
        let dep = self
            .graph
            .as_ref()
            .and_then(|g| g.get(&own.name).filter(|p| p.deps.iter().any(|d| d == name)).and_then(|_| g.get(name)).cloned());
        let Some(dep) = dep else {
            let msg = format!("`{name}` is not a dependency of package `{}`, the package of this file", own.name);
            self.loaded.diags.push(
                Diag::new(codes::E_NOT_A_DEPENDENCY, import.span, msg)
                    .note(format!("add a `dep {name} ..` line to the {MANIFEST} of `{}`, then `vow fetch`", own.name)),
            );
            return None;
        };
        let package = FilePackage { name: dep.name.clone(), dir: dep.dir.clone(), dependency: true, overflow: dep.overflow };
        let display = dep.dir.join(rel).display().to_string();
        if let Some(files) = &dep.files {
            return self.git_target(import, display, rel, files, package);
        }
        if let Some(why) = refused(&dep.dir.join(rel)) {
            return fail(self, codes::E_IMPORT_UNREADABLE, format!("cannot read imported file `{display}`: {why}"));
        }
        let canon = match identity(&dep.dir.join(rel)) {
            Ok(c) => c,
            Err(e) => {
                let msg = format!("cannot read imported file `{display}`: {e}");
                return fail(self, codes::E_IMPORT_UNREADABLE, msg);
            }
        };
        // A symbolic link must not lead out of the package, nor into another one.
        if package_dir(&canon).as_deref() != Some(dep.dir.as_path()) {
            let msg = format!("`{}` leads outside the directory of package `{name}`", import.path);
            return fail(self, codes::E_LEAVES_PACKAGE, msg);
        }
        self.target(import, display, canon, From::Disk(Some(package)))
    }

    /// A relative import in a file of a git package, resolved among its verified files.
    fn resolve_in_git(&mut self, from: u32, import: &vow_syntax::Import, own: &FilePackage) -> Option<u32> {
        let files = self.files_of(&own.name)?;
        let importer = &self.loaded.files[self.index(from)].canon;
        let mut parts: Vec<String> = importer
            .strip_prefix(&own.dir)
            .unwrap_or(Path::new(""))
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect();
        parts.pop();
        for c in import.path.split('/') {
            match c {
                "" | "." => {}
                ".." => {
                    if parts.pop().is_none() {
                        let msg = format!("`{}` leads outside the directory of package `{}`", import.path, own.name);
                        self.loaded.diags.push(Diag::new(codes::E_LEAVES_PACKAGE, import.span, msg));
                        return None;
                    }
                }
                c => parts.push(c.to_string()),
            }
        }
        let rel = parts.join("/");
        let display = own.dir.join(&rel).display().to_string();
        let package = FilePackage { dependency: true, ..own.clone() };
        self.git_target(import, display, &rel, &files, package)
    }

    fn git_target(
        &mut self,
        import: &vow_syntax::Import,
        display: String,
        rel: &str,
        files: &crate::pkg::tree::Tree,
        package: FilePackage,
    ) -> Option<u32> {
        let canon = package.dir.join(rel);
        let text = files.0.get(rel).map(|b| std::str::from_utf8(b));
        let (code, msg) = match text {
            Some(Ok(text)) => {
                let text = text.to_string();
                return self.target(import, display, canon, From::Verified(&text, package));
            }
            Some(Err(_)) => (codes::E_IMPORT_NOT_UTF8, format!("imported file `{display}` is not valid UTF-8")),
            None => (codes::E_IMPORT_UNREADABLE, format!("package `{}` has no file `{rel}`", package.name)),
        };
        self.loaded.diags.push(Diag::new(code, import.span, msg));
        None
    }

    /// The file number of the file `canon`, loading it from `source` if it is new.
    fn target(&mut self, import: &vow_syntax::Import, display: String, canon: PathBuf, source: From) -> Option<u32> {
        let err = |code, msg: String| Diag::new(code, import.span, msg);
        if let Some(&target) = self.by_canon.get(&canon) {
            if self.on_stack[self.index(target)] {
                let pos = self.stack.iter().position(|f| f.file == target).unwrap_or(0);
                let mut names: Vec<&str> = self.stack[pos..].iter().map(|f| self.loaded.files[self.index(f.file)].path.as_str()).collect();
                names.push(&self.loaded.files[self.index(target)].path);
                let msg = format!("import cycle: {}", names.join(" -> "));
                self.loaded.diags.push(err(codes::E_IMPORT_CYCLE, msg));
                return None;
            }
            return Some(target);
        }
        if self.loaded.files.len() >= MAX_FILES {
            if !self.full {
                self.full = true;
                let msg = format!("too many files: a program may have at most {MAX_FILES} files");
                self.loaded.diags.push(err(codes::E_TOO_MANY_FILES, msg));
            }
            return None;
        }
        let package = match source {
            From::Library(text) => return Some(self.enter(display, text.to_string(), canon, true, None)),
            From::Verified(text, package) => {
                let file = self.enter(display, text.to_string(), canon, false, Some(package));
                let index = self.index(file);
                self.loaded.files[index].verified = true;
                return Some(file);
            }
            From::Disk(package) => package,
        };
        // The name in the import ends so already: only a link gets here. It can lead to any file, whose lines a diagnostic would show.
        if !disk::is_source(&canon) {
            let msg = format!("cannot read imported file `{display}`: {}", disk::NO_SOURCE);
            self.loaded.diags.push(err(codes::E_IMPORT_UNREADABLE, msg));
            return None;
        }
        match (self.open)(&canon).map_or_else(|| read_text(&canon), Ok) {
            Ok(text) => Some(self.enter(display, text, canon, false, package)),
            Err(ReadError::Io(e)) => {
                let d = err(codes::E_IMPORT_UNREADABLE, format!("cannot read imported file `{display}`: {e}"));
                self.loaded.diags.push(in_the_library(&import.path, d));
                None
            }
            Err(ReadError::NotUtf8) => {
                let msg = format!("imported file `{display}` is not valid UTF-8");
                self.loaded.diags.push(err(codes::E_IMPORT_NOT_UTF8, msg));
                None
            }
        }
    }
}

/// The relative path that leads from directory `from` to `to`, both absolute, with `/`
/// separators. From one drive of Windows to another there is none: that is `to` itself.
pub fn relative_path(from: &Path, to: &Path) -> String {
    let a: Vec<Component> = from.components().collect();
    let b: Vec<Component> = to.components().collect();
    if matches!(b.first(), Some(Component::Prefix(_))) && a.first() != b.first() {
        return to.to_string_lossy().replace('\\', "/");
    }
    let common = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let mut parts: Vec<String> = Vec::new();
    for _ in common..a.len() {
        parts.push("..".into());
    }
    for c in &b[common..] {
        parts.push(c.as_os_str().to_string_lossy().into_owned());
    }
    parts.join("/")
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Dir(PathBuf);

    impl Dir {
        fn new(tag: &str) -> Dir {
            static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let n = N.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            let d = std::env::temp_dir().join(format!("vow-load-{}-{tag}-{n}", std::process::id()));
            let _ = std::fs::remove_dir_all(&d);
            std::fs::create_dir_all(&d).expect("mkdir");
            Dir(d)
        }

        fn write(&self, name: &str, text: &str) -> String {
            let p = self.0.join(name);
            std::fs::create_dir_all(p.parent().expect("parent")).expect("mkdir");
            std::fs::write(&p, text).expect("write");
            p.to_string_lossy().into_owned()
        }
    }

    impl Drop for Dir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn codes(l: &Loaded) -> Vec<&'static str> {
        l.diags.iter().map(|d| d.code).collect()
    }

    fn names(l: &Loaded, files: &[u32]) -> Vec<String> {
        files.iter().map(|&f| Path::new(&l.file(f).expect("file").path).file_name().expect("name").to_string_lossy().into_owned()).collect()
    }

    #[test]
    fn diamond_loads_each_file_once_in_dependency_order() {
        let d = Dir::new("diamond");
        let root = d.write("main.vow", "import \"b.vow\";\nimport \"c.vow\";\n");
        d.write("b.vow", "import \"lib/d.vow\";\n");
        d.write("c.vow", "import \"./lib/../lib/d.vow\";\nimport \"b.vow\";\n");
        d.write("lib/d.vow", "");
        let l = load(&root, None, 2).expect("loads");
        assert!(l.diags.is_empty(), "{:?}", l.diags);
        assert_eq!(l.files.len(), 4);
        assert_eq!(names(&l, &l.order), ["d.vow", "b.vow", "c.vow", "main.vow"]);
        assert_eq!(l.order.last(), Some(&2));
        let mut t = l.transitive_imports(2);
        t.sort();
        assert_eq!(t, [3, 4, 5]);
        assert_eq!(l.transitive_imports(l.order[0]), Vec::<u32>::new());
        assert!(Path::new(&l.file(3).expect("b").path).ends_with("b.vow"));
        assert!(Path::new(&l.file(4).expect("d").path).ends_with("lib/d.vow"), "{}", l.file(4).expect("d").path);
    }

    #[test]
    fn errors_are_reported_at_the_import() {
        let d = Dir::new("errors");
        let root = d.write(
            "main.vow",
            "import \"/etc/x.vow\";\nimport \"a.txt\";\nimport \"missing.vow\";\nimport \"bad.vow\";\nimport \"sub\";\nimport \"dir.vow\";\n",
        );
        std::fs::write(d.0.join("bad.vow"), b"\xff\xfe").expect("write");
        std::fs::create_dir_all(d.0.join("dir.vow")).expect("mkdir");
        let l = load(&root, None, 2).expect("loads");
        assert_eq!(codes(&l), ["E4004", "E4003", "E4002", "E4005", "E4003", "E4002"]);
        let text = &l.files[0].text;
        for diag in &l.diags {
            assert_eq!(diag.span.file, 2);
            assert!(text[diag.span.start as usize..diag.span.end as usize].starts_with('"'));
        }
    }

    #[test]
    fn a_cycle_is_named_in_full() {
        let d = Dir::new("cycle");
        let root = d.write("a.vow", "import \"b.vow\";\n");
        d.write("b.vow", "import \"c.vow\";\n");
        d.write("c.vow", "import \"b.vow\";\n");
        let l = load(&root, None, 2).expect("loads");
        assert_eq!(codes(&l), ["E4001"]);
        let m = &l.diags[0].message;
        assert!(m.starts_with("import cycle: ") && m.contains("b.vow -> ") && m.contains("c.vow -> "), "{m}");
        assert!(m.ends_with("b.vow") && !m.contains("a.vow"), "{m}");
        assert_eq!(m.matches("b.vow").count(), 2, "{m}");
        assert_eq!(l.diags[0].span.file, 4, "reported in c.vow");
        // A file importing itself.
        let root = d.write("self.vow", "import \"self.vow\";\n");
        let l = load(&root, None, 2).expect("loads");
        assert_eq!(codes(&l), ["E4001"]);
    }

    #[test]
    fn the_root_reports_io_errors_and_too_many_files_is_bounded() {
        assert!(matches!(load("/nonexistent/x.vow", None, 2), Err(RootError::Io(_))));
        let d = Dir::new("many");
        // A chain longer than the limit.
        for i in 0..MAX_FILES + 5 {
            d.write(&format!("f{i}.vow"), &format!("import \"f{}.vow\";\n", i + 1));
        }
        let root = d.0.join("f0.vow").to_string_lossy().into_owned();
        let l = load(&root, None, 2).expect("loads");
        assert_eq!(codes(&l), ["E4006"]);
        assert_eq!(l.files.len(), MAX_FILES);
    }

    #[test]
    fn library_modules_come_from_the_compiler() {
        let d = Dir::new("library");
        d.write("std/option.vow", "");
        d.write("sub/a.vow", "import \"std/option.vow\";\n");
        let root = d.write(
            "main.vow",
            "import \"std/option.vow\";\nimport \"./std/option.vow\";\nimport \"sub/a.vow\";\nimport \"std/nope.vow\";\n",
        );
        let l = load(&root, None, 2).expect("loads");
        assert_eq!(codes(&l), ["E4002"]);
        assert!(l.diags[0].notes.iter().any(|n| n.contains("`std/option.vow`")), "{:?}", l.diags[0]);
        assert_eq!(l.files.iter().map(|f| f.library).collect::<Vec<_>>(), [false, true, false, false]);
        assert_eq!(l.files[1].path, "<std>/option.vow");
        assert_eq!(library_import(&l.files[1]), "std/option.vow");
        assert!(!l.files[1].text.is_empty() && l.files[2].text.is_empty());
        assert_eq!(l.files[3].imports, [3], "the same module, loaded once");
    }

    /// Whoever opens the source of a module that shows windows sees no other errors than in the rest of the library.
    #[test]
    fn the_source_of_window_modules_finds_the_others() {
        let read = |root: &str, text, first| load_to_read(root, text, first, &|_| None);
        let d = Dir::new("window_source");
        for (name, text) in crate::WINDOW_MODULES {
            d.write(&format!("std/{name}"), text);
            let root = d.0.join("std").join(name).to_string_lossy().into_owned();
            assert_eq!(codes(&read(&root, None, 2).expect("loads")), [""; 0], "{name}");
            // What makes code of a file does not go by its path.
            let imports = crate::WINDOW_MODULES.iter().filter(|(m, _)| text.contains(&format!("import \"std/{m}\";"))).count();
            assert_eq!(codes(&load(&root, None, 2).expect("loads")), vec!["E4002"; imports], "{name}");
        }
        // Not so any other file, one that such a source imports, or one in a package.
        let import = "import \"std/ui/socket.vow\";\n";
        let other = d.write("other.vow", import);
        assert_eq!(codes(&read(&other, None, 2).expect("loads")), ["E4002"]);
        let source = d.write("std/ui/desk.vow", "import \"../../other.vow\";\n");
        assert_eq!(codes(&read(&source, None, 2).expect("loads")), ["E4002"]);
        let source = d.write("std/ui/desk.vow", import);
        assert_eq!(codes(&read(&source, None, 2).expect("loads")), [""; 0]);
        d.write("vow.pkg", "package own\nversion 0.1.0\n");
        assert_eq!(codes(&read(&source, None, 2).expect("loads")), ["E4002"]);
    }

    /// Whoever names an interface of the operators has the module with them, and nobody else.
    #[test]
    fn the_interfaces_of_the_operators_come_when_they_are_named() {
        let d = Dir::new("operators");
        let paths = |text: &str| -> Vec<String> {
            let l = load(&d.write("main.vow", text), None, crate::FIRST_USER_FILE).expect("loads");
            assert!(l.diags.is_empty(), "{:?}", l.diags);
            l.order.iter().filter_map(|f| Some(l.file(*f)?.path.rsplit(['/', '\\']).next()?.to_string())).collect()
        };
        let main = "proc main() -> i64 { 0 }\n";
        assert_eq!(paths(&format!("fn f(ref a: Str, ref b: Str) -> Bool {{ a <= b }}\n{main}")), ["main.vow"]);
        assert_eq!(
            paths(&format!("fn f(T: Type, a: T, b: T) -> Bool where T: std.Ord {{ a <= b }}\n{main}")),
            ["operators.vow", "main.vow"]
        );
        assert_eq!(
            paths(&format!("fn f(T: Own, ref a: T) -> Bool where T: std . Ord {{ a <= a }}\n{main}")),
            ["operators.vow", "main.vow"]
        );
        d.write("other.vow", "type S { s }\ninstance std.Show(S) { fn show(a) { $\"s\" } }\n");
        assert_eq!(paths(&format!("import \"other.vow\";\n{main}")), ["operators.vow", "other.vow", "main.vow"]);
        // Its own text names them, too.
        assert_eq!(paths(&format!("import \"std/operators.vow\";\n{main}")), ["operators.vow", "main.vow"]);
        // So does a comment of `std.vow`, which comes before it.
        let module = |name: &str, text: &str| load_module(name, text.to_string(), crate::FIRST_USER_FILE).files.len();
        assert_eq!(module("std.vow", "// As `std.Ord` has it.\n"), 1);
        assert_eq!(module("operators.vow", "// As `std.Ord` has it.\n"), 1);
        // In another module a comment needs nothing, and nor does a declaration that a call may leave to an instance.
        assert_eq!(module("vec.vow", "// As `std.Ord` has it.\n"), 1);
        assert_eq!(module("vec.vow", "fn vec.f(ghost T: Own, le: (ref a: T, ref b: T) -> Bool by std.Ord.le) -> i64 { 0 }\n"), 1);
        assert_eq!(module("vec.vow", "fn vec.f(ghost T: Own) -> i64 where T: std.Ord { 0 }\n"), 2);
    }

    /// The table of names that no program may declare is that of the parser, for the programs that `declared` reads. It is made by the
    /// build script, which finds the files and their order in another way.
    #[test]
    fn the_table_has_every_name_of_the_library() {
        use crate::library_names::{all, module_of};
        let mut found: HashMap<String, Vec<String>> = HashMap::new();
        for (l, globals, decls) in read_library() {
            let path = |file: u32| match l.file(file) {
                Some(f) => f.path.strip_prefix("<std>/").map(str::to_string),
                None => crate::STD_FILES.get(file as usize).and_then(|(p, _)| p.strip_prefix("<std>/")).map(str::to_string),
            };
            let mut add = |name: &str, file: u32| {
                // The root of the test is no file of the library.
                let files = found.entry(name.to_string()).or_default();
                files.extend(path(file).filter(|p| !files.contains(p)));
            };
            globals.declared().for_each(|(name, file)| add(name, file));
            // Everything that is a declaration for the checkers, and each constructor.
            for d in &decls {
                d.names().for_each(|n| add(n, d.span().file));
                if let vow_core::Decl::Data(t) = d {
                    t.ctors.iter().for_each(|c| add(&format!("{}.{}", t.name, c.name), t.span.file));
                }
            }
        }
        for (name, files) in &found {
            let of = module_of(name).unwrap_or_else(|| panic!("`{name}` of {files:?} is not in the table"));
            assert!(files.iter().any(|f| f == of), "{name}: {of} and not {files:?}");
            let page = files.iter().all(|f| ["ui/dom.vow", "ui/window.vow"].contains(&f.as_str()));
            assert!(files.len() == 1 || page, "{name}: {files:?}");
        }
        let more: Vec<_> = all().filter(|(n, _)| !found.contains_key(*n)).collect();
        assert!(more.is_empty(), "nothing declares {more:?}");
        // One of each kind, by hand.
        for (name, file) in [
            ("Str", "builtins.vow"),
            ("std.append", "std.vow"),
            ("std.Ord", "operators.vow"),
            ("vec.Table", "vec.vow"),
            ("vec.table_one", "vec.vow"),
            ("vec.len_nonneg", "vec.vow"),
            ("option.Option.some", "option.vow"),
            ("heap.up.unfold", "heap.vow"),
            ("u64", "u64.vow"),
            ("path.is_absolute", "path.vow"),
            ("dom.start", "ui/dom.vow"),
            ("mac.app", "ui/mac.vow"),
        ] {
            assert_eq!(module_of(name), Some(file), "{name}");
        }
        // And what stands at the start of a line.
        let words = ["fn", "proc", "type", "axiom", "const", "service", "interface"];
        for (file, text) in crate::STD_FILES.iter().chain(crate::STD_MODULES).chain(crate::WINDOW_MODULES) {
            for line in text.lines() {
                let mut parts = line.split(' ').skip_while(|w| ["builtin", "extern", "export", "\"C\""].contains(w));
                let name = parts.next().filter(|w| words.contains(w)).and_then(|_| parts.next()).unwrap_or_default();
                let name = name.split(|c: char| !(c.is_ascii_alphanumeric() || c == '.' || c == '_')).next().unwrap_or_default();
                assert!(name.is_empty() || module_of(name).is_some(), "{file}: {line}");
            }
        }
    }

    /// The files of the library, read as two programs: those that a program can import, and those that show a page in a window. A name
    /// that two files of one have is an error here.
    fn read_library() -> Vec<(Loaded, vow_syntax::Globals, Vec<vow_core::Decl>)> {
        let read = |modules: &[(&str, &str)]| {
            let d = Dir::new("declared");
            // The path of a module that may import all others.
            let root = d.write("std/ui/desk.vow", &modules.iter().map(|(f, _)| format!("import \"std/{f}\";\n")).collect::<String>());
            let l = load_to_read(&root, None, crate::FIRST_USER_FILE, &|_| None).expect("loads");
            assert_eq!(codes(&l), [""; 0]);
            let mut globals = vow_syntax::Globals::with_builtins();
            let options = vow_syntax::ParseOptions { allow_builtin: true, visible: None };
            let mut decls = Vec::new();
            for (i, (_, t)) in crate::STD_FILES.iter().enumerate() {
                decls.extend(vow_syntax::parse_file(&mut globals, i as u32, t, &options).expect("parses"));
            }
            for &f in &l.order {
                let x = l.file(f).expect("file");
                decls.extend(vow_syntax::parse_file(&mut globals, f, &x.text, &options).unwrap_or_else(|e| panic!("{}: {e:?}", x.path)));
            }
            (l, globals, decls)
        };
        vec![read(crate::STD_MODULES), read(crate::WINDOW_MODULES)]
    }

    /// A file of the library may name an interface behind `by` that it does not import, so a wrong name is no error there. Each
    /// is one, and the table by which a file gets the module of the operators has exactly the functions that take from it.
    #[test]
    fn what_the_library_leaves_to_instances() {
        let mut most = 0;
        for (program, (_, globals, decls)) in read_library().into_iter().enumerate() {
            let all = globals.left_to_instances();
            let mut source = String::new();
            // The modules of a window do not have those that the names are from.
            for (n, by) in all.iter().flat_map(|(_, by, ..)| by).enumerate().filter(|_| program == 0) {
                source += &format!("fn my.f{n}(ghost T: Own, x: i64 by {by}) -> i64 {{ x }}\n");
            }
            assert!(!decls.is_empty() && source.is_empty() == (program > 0));
            let options = vow_syntax::ParseOptions { allow_builtin: false, visible: None };
            if let Err(e) = vow_syntax::parse_file(&mut globals.clone(), 9999, &source, &options) {
                panic!("{e:?}");
            }
            let asks = all.iter().filter(|(_, by, ..)| by.iter().any(|b| b.starts_with("std.")));
            let asks: Vec<(&str, usize, usize)> = asks.map(|(name, _, typed, short)| (name.as_str(), *typed, *short)).collect();
            assert!(asks.iter().all(|a| vow_syntax::ASKING.contains(a)), "crates/syntax/src/operators.rs lacks some of {asks:?}");
            most = most.max(asks.len());
        }
        assert_eq!(vow_syntax::ASKING.len(), most, "crates/syntax/src/operators.rs has more functions than the library");
    }

    /// The files of the library and the names that each declares.
    fn declared() -> Vec<(&'static str, Vec<String>)> {
        let mut out = Vec::new();
        for ((l, globals, decls), modules) in read_library().into_iter().zip([crate::STD_MODULES, crate::WINDOW_MODULES]) {
            for &f in &l.order {
                let x = l.file(f).expect("file");
                if let Some((file, _)) = modules.iter().find(|(f, _)| x.path == format!("<std>/{f}")) {
                    // A function of an instance has the name of its type, whichever file it is in.
                    let of = decls.iter().filter(|d| d.span().file == f);
                    let own = of.flat_map(|d| d.names()).filter(|n| !globals.is_member(n));
                    out.push((*file, own.map(|n| n.to_string()).collect()));
                }
            }
        }
        assert_eq!(out.len(), crate::STD_MODULES.len() + crate::WINDOW_MODULES.len());
        out
    }

    /// The first parts of the names that the module `file` may declare (LANGUAGE.md 4.2): `X` for `X.vow` and `D/X.vow`, and
    /// also `D` when `D/X.vow` is a part of the module `D.vow`.
    fn own_prefixes(file: &str) -> Vec<&str> {
        let mut out = vec![if file == "operators.vow" { crate::STD_PREFIX } else { crate::module_name(file) }];
        if file == "ui/window.vow" {
            // It is another `ui/dom.vow`, too, with the same names, for a page in a window.
            out.push("dom");
        }
        if let Some((dir, _)) = file.split_once('/') {
            if crate::STD_MODULES.iter().any(|(f, _)| f.strip_suffix(".vow") == Some(dir)) {
                out.push(dir);
            }
        }
        out
    }

    /// Module `NAME.vow` declares only `NAME` and `NAME.*`, and imports only other modules. The interfaces of the
    /// operators are part of `std`, whose names no other file has.
    #[test]
    fn library_modules_keep_to_their_own_names() {
        let mut imported = std::collections::HashSet::new();
        for (file, text) in crate::STD_MODULES {
            for i in vow_syntax::imports(0, text).expect("imports parse") {
                assert!(i.path.starts_with(LIBRARY), "{file} imports {}", i.path);
                imported.insert(i.path.to_string());
            }
        }
        // A module is checked with what it imports, and sees nothing else, so one program has them all. Those of a page are in another one:
        // `ui/keys.vow` and `keys.vow` have the same names.
        let (page, other): (Vec<&str>, Vec<&str>) = crate::STD_MODULES
            .iter()
            .map(|(f, _)| *f)
            .filter(|f| !imported.contains(&format!("{LIBRARY}{f}")))
            .partition(|f| f.starts_with("ui/") || *f == "ui.vow");
        for files in [page, other] {
            let d = Dir::new("names");
            let imports: String = files.iter().map(|f| format!("import \"std/{f}\";\n")).collect();
            let root = d.write("main.vow", &format!("{imports}proc main() -> i64 {{ 0 }}\n"));
            let c = crate::check_loaded(crate::new_checker(true, true), &load(&root, None, crate::FIRST_USER_FILE).expect("loads"));
            assert!(c.ok(), "{files:?}: {:?}", c.diags);
        }
        for (file, names) in declared() {
            let own = own_prefixes(file);
            for n in names {
                assert!(own.contains(&n.split('.').next().unwrap_or("")), "{file} declares {n}, and may only declare {own:?}");
            }
        }
    }

    /// No two modules declare one name, so any of them can be imported beside each other. A first part belongs to one module, or
    /// to one and its parts.
    #[test]
    fn no_two_library_modules_have_one_name() {
        let mut names: HashMap<String, &str> = HashMap::new();
        let mut owners: HashMap<String, &str> = HashMap::new();
        for (file, own) in declared() {
            // It has the names of `ui/dom.vow`.
            if file == "ui/window.vow" {
                continue;
            }
            for n in own {
                if let Some(other) = names.insert(n.clone(), file) {
                    panic!("{other} and {file} both declare {n}");
                }
                let first = n.split('.').next().unwrap_or("").to_string();
                // `sqlite/page.vow` is a part of `sqlite.vow` when it declares `sqlite.*`.
                let part = file.strip_prefix("laws/").unwrap_or(file);
                let whole = part.split_once('/').map_or(part, |(dir, _)| if dir == first { dir } else { part });
                let whole = whole.strip_suffix(".vow").unwrap_or(whole);
                let owner = *owners.entry(first.clone()).or_insert(whole);
                // Keys of the keyboard are never in one program with those of cryptography: no program can import `ui/keys.vow`.
                assert!(owner == whole || first == "keys", "{owner} and {whole} both declare names that begin with `{first}.`");
            }
        }
    }

    #[test]
    fn relative_paths() {
        assert_eq!(relative_path(Path::new("/a/b"), Path::new("/a/b/c.vow")), "c.vow");
        assert_eq!(relative_path(Path::new("/a/b"), Path::new("/a/x/c.vow")), "../x/c.vow");
        assert_eq!(relative_path(Path::new("/"), Path::new("/c.vow")), "c.vow");
        #[cfg(windows)]
        {
            assert_eq!(relative_path(Path::new(r"C:\a\b"), Path::new(r"C:\a\x\c.vow")), "../x/c.vow");
            assert_eq!(relative_path(Path::new(r"C:\a\b"), Path::new(r"D:\x\c.vow")), "D:/x/c.vow");
        }
    }
}
