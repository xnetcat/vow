//! What the command-line driver gives to this crate, which cannot depend on it.

use std::path::{Path, PathBuf};
use std::rc::Rc;

use vow_cache::Cache;
use vow_core::{Decl, Diag, Overflow};
use vow_kernel::Env;
use vow_syntax::{Budget, DeriveFile, Derived, Derives, LibraryNames};

/// The texts of the files that an editor has open, by canonical path.
pub type Open<'a> = &'a dyn Fn(&Path) -> Option<String>;

/// A file of a program.
pub struct ProgramFile {
    /// As diagnostics name it.
    pub path: String,
    /// The canonical path, which identifies it. For a file of the library, `<std>/NAME.vow`.
    pub canon: PathBuf,
    pub text: String,
    /// Whether it is a module of the library that is part of the compiler.
    pub library: bool,
    /// Whether nobody edits it: a file of the library, or of a package that was fetched. Its text
    /// counts even if an editor has another one.
    pub fixed: bool,
    /// What `+`, `-` and `*` do in it when a result may not be an `i64`.
    pub overflow: Overflow,
    /// The package it is of, `""` if the program is none.
    pub package: String,
    /// The files that it imports, directly or not.
    pub imports: Vec<u32>,
}

/// A program as the driver loads it: `files[i]` has the number `first + i`, and spans and
/// `order` have these numbers.
pub struct Program {
    pub first: u32,
    pub files: Vec<ProgramFile>,
    /// The files in the order in which they are checked, the root last.
    pub order: Vec<u32>,
    /// What went wrong while loading. `vow check` then reports nothing else.
    pub diags: Vec<Diag>,
    pub rules: Rc<dyn Rules>,
}

/// What the driver knows about the files of a program.
pub trait Rules {
    /// `d`, with a note about the file that declares the name in question. `file_of` tells that.
    fn explain(&self, d: Diag, file_of: &dyn Fn(&str) -> Option<u32>) -> Diag;
    /// `d`, which is about a part of a string ([`Diag::inside`]), at that part of the literal in the program.
    /// `files` are the paths and the texts of the files that were loaded, as they are now: what was loaded can be older.
    fn point(&self, d: Diag, files: &[(&str, &str)]) -> Diag;
    /// The name of the package of `file`, if it is in one: the first part of the names that it may
    /// declare for others.
    fn package(&self, file: u32) -> Option<String>;
    /// The diagnostics about names that a declaration of `file` declares outside of its package.
    fn misplaced(&self, file: u32, decl: &Decl) -> Vec<Diag>;
    /// What the checked program `env` reaches of the system although a package does not allow it. `number` gives
    /// the driver's number of a file in `env`, and `derived` is what the `derive`s in it stand for.
    fn limits(&self, env: &Env, number: &dyn Fn(u32) -> Option<u32>, derived: &[&Derived]) -> Vec<Diag>;
}

/// Why a text was not formatted.
pub enum NotFormatted {
    /// It does not parse.
    Syntax,
    /// The formatter refused; a message.
    Refused(String),
}

pub trait Host {
    /// The library files that come before every program, as `(path, text)`. Their numbers are 0
    /// and up.
    fn prelude(&self) -> &'static [(&'static str, &'static str)];
    /// What `+`, `-` and `*` do in the prelude's file `path` when a result may not be an `i64`.
    fn prelude_overflow(&self, path: &str) -> Overflow;
    /// The library's modules, as `(NAME.vow, text)`.
    fn modules(&self) -> &'static [(&'static str, &'static str)];
    /// Those that no program can import, but only the library itself.
    fn hidden_modules(&self) -> &'static [(&'static str, &'static str)];
    /// The first part of a name that only the library may use.
    fn reserved(&self) -> &'static str;
    /// All names that the library declares: no program can have one.
    fn library_names(&self) -> LibraryNames;
    /// The module of the library that is kept at `path`, if it has another text than `text`.
    fn edited(&self, path: &Path, text: &str) -> Option<&'static str>;
    /// Loads the program whose root is `root`, with the contents `text`.
    fn load(&self, root: &str, text: &str, open: Open) -> Program;
    /// What runs the `derive`s in `files`, which are in the order in which they are checked, as far as `budget` goes.
    fn derives(&self, files: Vec<DeriveFile>, cache: Option<Cache>, budget: Rc<Budget>) -> Rc<dyn Derives>;
    /// The canonical layout of `text`, the contents of `path`.
    fn format(&self, path: &str, text: &str, open: Open) -> Result<String, NotFormatted>;
    /// The message and the notes of a diagnostic as `vow check` shows them. `text` is that of its
    /// file.
    fn shown(&self, d: &Diag, text: Option<&str>) -> (String, Vec<String>);
    /// The other files that can import the file `path`, by canonical path, with their texts: those of its package, or without one of its
    /// directory and those in it. `None` when they are not known.
    fn beside(&self, path: &Path) -> Option<Vec<(PathBuf, String)>>;
    /// A directory for copies of the library's files, which editors can open.
    fn library_dir(&self) -> Option<PathBuf>;
    /// Where `vow check` would keep its cache when started in `dir`.
    fn cache_dir(&self, dir: Option<&Path>) -> Option<PathBuf>;
}
