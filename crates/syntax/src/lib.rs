//! The Vow front end: lexer, parser, desugaring and name resolution. It turns source text
//! into the core declarations of `vow-core`, with names resolved to de Bruijn indices.
//! `docs/LANGUAGE.md` sections 2 to 4 and 6 are the specification.
//!
//! Pipeline for one file: [`lexer`] produces tokens, [`parser`] the imports and a surface
//! tree per declaration with error recovery, then each declaration in source order has the
//! final arguments it leaves out filled in ([`implied`]) and its services made parameters
//! ([`services`]), is registered in [`Globals`], has its proc calls and loops hoisted ([`hoist`]) and is resolved ([`resolve`]). What a type
//! derives ([`derive`]) is text that takes the same way right after the type.

mod ast;
mod by;
pub mod codes;
pub mod comments;
mod constant;
mod depth;
mod derive;
mod foreign;
mod habits;
mod hoist;
mod implied;
mod interfaces;
mod lexer;
mod library;
mod lines;
mod literal;
mod long;
mod made;
mod notes;
mod operators;
mod par;
mod parser;
mod part;
mod patterns;
mod resolve;
mod rounds;
mod services;
mod shared;
mod short;
mod shorter;
mod similar;
mod unique;
mod walk;

use derive::TypeInfo;
use implied::{Gives, Implied, Names, Own};
use notes::Noted;
use shared::Shared;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use vow_core::builtins::{
    GlobalKind, BUILTINS, I64_DIV, I64_EQ, I64_LE, I64_LT, I64_REM, OVERFLOWING, SPECIAL_EQ, SPECIAL_EQ_ELIM, SPECIAL_REFL,
};
use vow_core::rewrite::Change;
use vow_core::{Decl, Diag};
use vow_core::{Overflow, Span};

pub use depth::MAX_CORE_DEPTH;
pub use derive::{CASE as PROPERTY, WORDS as DERIVE_WORDS};
pub use foreign::{C_WORDS, GOT, RESULT, RETURNED};
pub use lexer::{passes_on, Tok, Token};
pub use library::LibraryNames;
pub use literal::{Literals, Named};
pub use made::{
    as_checked, check_made, function as derive_function, not_one as not_a_derive, Budget, DeriveCall, DeriveFile, Derives, InPlace, Stop,
    DERIVE_MODULE, MADE_FILE, MOST_MADE, MOST_STEPS, MOST_STEPS_IN_EDITOR,
};
pub use notes::Wanted;
pub use operators::{names_operators, ASKING, OPERATORS};
pub use parser::{MAX_LEVEL, MAX_NESTING};

/// The globals known so far: builtins plus every declaration parsed through this table,
/// each with the file that declared it.
///
/// The special forms `Eq`, `refl` and `Eq.elim` are reserved names: they cannot be
/// declared, but [`Globals::kind`] returns `None` for them because they are not globals.
#[derive(Clone, Debug)]
pub struct Globals {
    /// Each global's kind and declaring file; `None` for the builtin table.
    map: Shared<(GlobalKind, Option<u32>)>,
    /// What calls of a global may leave out; those that are not here, nothing.
    implied: Shared<Implied>,
    /// The names of the parameters of a declaration.
    names: Shared<Names>,
    /// The types, for derived code. The builtin ones without a declaration may be copied.
    types: Shared<TypeInfo>,
    /// The fields with arrays, as the constructor and which of its arguments they are, and in how many vectors the arrays are.
    arrays: HashMap<(String, usize), usize>,
    /// First path segments that later files may not declare names under.
    reserved: Vec<String>,
    /// The services. Each is also a proc of the same name ([`services`]).
    services: HashMap<String, Rc<services::Service>>,
    /// What is known of calls of the operations of each service. A function of another file may have the name of one.
    operations: HashMap<String, implied::Own>,
    /// The procs that need some.
    needs: HashMap<String, services::Needs>,
    interfaces: HashMap<String, Rc<interfaces::Interface>>,
    /// The interface and the type of each instance.
    instances: HashMap<(String, String), interfaces::Declared>,
    /// The functions that ask for some.
    bounds: HashMap<String, Rc<interfaces::Bounds>>,
    /// The functions and types with a parameter that is `by` the function of an interface.
    defaults: HashMap<String, Rc<by::Defaults>>,
    /// The functions that instances stand for, and what is said of an error in one that the program
    /// does not write.
    members: Shared<Option<String>>,
    /// The file whose tests with parameters get what runs them ([`Globals::run_tests_of`]).
    tested: Option<u32>,
    /// The files of the standard library.
    library: HashSet<u32>,
    /// What is asked for the names of the library, if a driver said it ([`Globals::reserve_names`]).
    library_names: Option<LibraryNames>,
    /// The files that are none of the library and have the text of one.
    copies: HashSet<u32>,
    /// The files at the path of one ([`Globals::is_at`]).
    edited: HashMap<u32, &'static str>,
    /// What `+`, `-` and `*` do in each file ([`Globals::set_overflow`]).
    overflow: HashMap<u32, Overflow>,
    /// What runs a `derive` of the program.
    derives: made::Runner,
    /// The files that a file sees, for those that see `derive.Data`.
    sees: HashMap<u32, Rc<HashSet<u32>>>,
    /// What is resolved is what a `derive` of the program made, which sees these files.
    making: Option<Rc<made::Making>>,
    /// The types that an `extern "C" type` declared.
    foreign: HashMap<String, foreign::Known>,
    /// What `const` declares. A use of it looks like one of a variable or of its field.
    constants: Shared<()>,
}

impl Globals {
    pub fn with_builtins() -> Globals {
        let map = BUILTINS.iter().map(|(n, k)| (n.to_string(), (*k, None))).collect();
        // `i64.div(a, b, nonzero)`.
        let division = Implied { params: 3, facts: 1, ..Implied::default() };
        let comparison = Implied { params: 2, gives: Gives::Bool, ..Implied::default() };
        let known = [(I64_DIV, division), (I64_REM, division), (I64_EQ, comparison), (I64_LT, comparison), (I64_LE, comparison)];
        // The proof of `i64.add_exact(a, b, fits)` may be left out, too, and `i64.add_fits(a, b)` is a condition.
        let known = known.into_iter().chain(OVERFLOWING.iter().flat_map(|o| [(o.exact, division), (o.fits, comparison)]));
        let names = BUILTINS.iter().filter_map(|(n, k)| {
            let of: &[&str] = match k {
                GlobalKind::Fn { params: 3 } if OVERFLOWING.iter().any(|o| o.exact == *n) => &["a", "b", "fits"],
                GlobalKind::Fn { params: 3 } => &["a", "b", "nz"],
                GlobalKind::Fn { params: 2 } => &["a", "b"],
                GlobalKind::Fn { .. } => &["a"],
                GlobalKind::Proc { .. } => &["x"],
                _ => return None,
            };
            Some((n.to_string(), of.iter().map(|p| p.to_string()).collect()))
        });
        Globals {
            map,
            implied: known.map(|(n, i)| (n.to_string(), i)).collect(),
            names: names.collect(),
            types: Shared::default(),
            arrays: HashMap::new(),
            reserved: Vec::new(),
            services: HashMap::new(),
            operations: HashMap::new(),
            needs: HashMap::new(),
            interfaces: HashMap::new(),
            instances: HashMap::new(),
            bounds: HashMap::new(),
            defaults: HashMap::new(),
            members: Shared::default(),
            tested: None,
            library: HashSet::new(),
            library_names: None,
            copies: HashSet::new(),
            edited: HashMap::new(),
            overflow: HashMap::new(),
            derives: made::Runner::default(),
            sees: HashMap::new(),
            making: None,
            foreign: HashMap::new(),
            constants: Shared::default(),
        }
    }

    /// From now on copies of this hold together the names that are here.
    fn share(&mut self) {
        self.map.share();
        self.implied.share();
        self.names.share();
        self.types.share();
        self.members.share();
        self.constants.share();
    }

    /// What `+`, `-` and `*` in `file` do when a result does not fit. A driver says it for each file before it is parsed; in one
    /// that nothing was said about they are the core operations, which wrap.
    pub fn set_overflow(&mut self, file: u32, what: Overflow) {
        self.overflow.insert(file, what);
    }

    pub(crate) fn overflow(&self, file: u32) -> Overflow {
        self.overflow.get(&file).copied().unwrap_or(Overflow::Wrap)
    }

    /// From now on, each `proc test.NAME(..) -> Bool` with parameters in `file` is followed by
    /// declarations with which `vow test` runs it: `test.NAME.Case.serve` ([`PROPERTY`], and
    /// docs/LANGUAGE.md, `vow test`).
    pub fn run_tests_of(&mut self, file: u32) {
        self.tested = Some(file);
    }

    /// From now on, words after `derive` that are not built in run with `runner`. Without one they are errors.
    pub fn run_derives_with(&mut self, runner: Option<Rc<dyn Derives>>) {
        self.derives.0 = runner;
    }

    /// Reserves the first path segment `segment`: from now on, declaring `segment` or
    /// any name `segment.*` is error `E1011`. A driver calls this after parsing a library
    /// that owns the prefix (the standard library reserves `std`). Existing globals under
    /// the prefix stay usable.
    pub fn reserve_prefix(&mut self, segment: &str) {
        if !self.reserved.iter().any(|r| r == segment) {
            self.reserved.push(segment.to_string());
        }
    }

    /// The reserved prefix `name` falls under, if any.
    pub(crate) fn reserved_prefix(&self, name: &str) -> Option<&str> {
        let first = name.split('.').next().unwrap_or(name);
        self.reserved.iter().find(|r| *r == first).map(String::as_str)
    }

    /// The kind of the global `name`, whichever file declared it.
    pub fn kind(&self, name: &str) -> Option<GlobalKind> {
        self.map.get(name).map(|(k, _)| *k)
    }

    /// The name of the type of which `name` is a refinement; empty when that is no name.
    pub(crate) fn refines(&self, name: &str) -> Option<&str> {
        self.types.get(name)?.refines.as_deref()
    }

    /// Whether `name` is an interface, whichever file declared it. It has no [`Globals::kind`]: only its members are globals.
    pub fn is_interface(&self, name: &str) -> bool {
        self.interfaces.contains_key(name)
    }

    /// The file that declared `name`, or `None` for a builtin or an unknown name.
    pub fn file_of(&self, name: &str) -> Option<u32> {
        self.map.get(name).and_then(|(_, f)| *f)
    }

    /// Looks `name` up as seen from the file of `vis`. `%.NAME`, which no program can write, is
    /// `NAME` as its own file sees it: what [`services`] copies was looked up where it was written.
    pub(crate) fn lookup(&self, name: &str, vis: Vis) -> Lookup {
        if let Some((kind, _)) = name.strip_prefix("%.").and_then(|n| self.map.get(n)) {
            return Lookup::Found(*kind);
        }
        match self.map.get(name) {
            None => Lookup::Missing,
            Some(&(kind, file)) => match file {
                Some(f) if !vis.sees(f) => Lookup::Hidden,
                _ => Lookup::Found(kind),
            },
        }
    }

    /// The names that the file of `vis` sees.
    pub(crate) fn visible_names<'a>(&'a self, vis: Vis<'a>) -> impl Iterator<Item = &'a str> {
        self.map.iter().filter(move |(_, (_, f))| f.is_none_or(|f| vis.sees(f))).map(|(n, _)| n.as_str())
    }

    /// The kind of `name` if it is visible from the file of `vis`.
    pub(crate) fn visible_kind(&self, name: &str, vis: Vis) -> Option<GlobalKind> {
        match self.lookup(name, vis) {
            Lookup::Found(k) => Some(k),
            _ => None,
        }
    }

    /// Whether `name` is declared with `const` where the file of `vis` sees it.
    pub(crate) fn is_constant(&self, name: &str, vis: Vis) -> bool {
        self.constants.contains_key(name) && self.visible_kind(name, vis).is_some()
    }

    /// Whether `path` is a constant that the file of `vis` sees, or a part of one.
    pub(crate) fn is_of_constant(&self, path: &str, vis: Vis) -> bool {
        self.is_constant(path, vis) || path.match_indices('.').any(|(n, _)| self.is_constant(&path[..n], vis))
    }

    /// Whether the path `x.f` is this global also where `x` is a variable. A constant is not: `x.f` would look like the
    /// field of the variable, and a new constant in a package would change what the programs that use it do.
    pub(crate) fn beats_variable(&self, path: &str, vis: Vis) -> bool {
        self.visible_kind(path, vis).is_some() && !self.constants.contains_key(path)
    }

    pub(crate) fn insert_constant(&mut self, name: String, file: u32) {
        self.constants.insert(name.clone(), ());
        self.insert(name, GlobalKind::Const, file);
    }

    /// The constant whose name goes on where `name` ends, or the other way round. `a.b.c` could be the field `c` of `a.b`.
    pub(crate) fn overlapping_constant(&self, name: &str) -> Option<&str> {
        let goes_on = |long: &str, short: &str| short.contains('.') && long.strip_prefix(short).is_some_and(|r| r.starts_with('.'));
        self.constants.iter().map(|(c, _)| c.as_str()).filter(|c| goes_on(c, name) || goes_on(name, c)).min()
    }

    /// [`Globals::visible_kind`] of a function of the standard library: that of one which a program
    /// declares under the same name is `None`.
    pub(crate) fn library_kind(&self, name: &str, vis: Vis) -> Option<GlobalKind> {
        self.visible_kind(name, vis).filter(|_| self.file_of(name).is_some_and(|f| self.library.contains(&f)))
    }

    /// Whether `name` is a global or a reserved special form name.
    pub(crate) fn is_taken(&self, name: &str) -> bool {
        self.map.contains_key(name) || matches!(name, SPECIAL_EQ | SPECIAL_REFL | SPECIAL_EQ_ELIM)
    }

    pub(crate) fn insert(&mut self, name: String, kind: GlobalKind, file: u32) {
        self.map.insert(name, (kind, Some(file)));
    }

    pub(crate) fn insert_type(&mut self, name: String, info: TypeInfo) {
        self.types.insert_first(name, info);
    }

    /// What is known of the type `name`, unless the file of `vis` does not see it.
    pub(crate) fn type_info(&self, name: &str, vis: Vis) -> Option<&TypeInfo> {
        self.types.get(name).filter(|_| !matches!(self.lookup(name, vis), Lookup::Hidden))
    }

    /// What a call of `name` from the file of `vis` may leave out.
    pub(crate) fn implied(&self, name: &str, vis: Vis) -> Implied {
        let vis = if name.starts_with("%.") { Vis { visible: None, ..vis } } else { vis };
        let name = name.strip_prefix("%.").unwrap_or(name);
        if let Some(own) = self.operation(name, vis) {
            return own.implied.iter().find(|(n, _)| n == name).map(|(_, i)| *i).unwrap_or_default();
        }
        self.visible_kind(name, vis).and_then(|_| self.implied.get(name)).copied().unwrap_or_default()
    }

    /// What a call of `name` from the file of `vis` asks of the types in it.
    pub(crate) fn bounds(&self, name: &str, vis: Vis) -> Option<&Rc<interfaces::Bounds>> {
        let known = self.bounds.get(name.strip_prefix("%.").unwrap_or(name))?;
        self.visible_kind(name, vis).map(|_| known)
    }

    /// The parameters of `name` with a `by`, for a call from the file of `vis`.
    pub(crate) fn defaults(&self, name: &str, vis: Vis) -> Option<&Rc<by::Defaults>> {
        let known = self.defaults.get(name.strip_prefix("%.").unwrap_or(name))?;
        self.visible_kind(name, vis).map(|_| known)
    }

    /// The parameters of `name`, when it is a member of an interface that runs, without those that are facts.
    pub(crate) fn interface_function(&self, name: &str) -> Option<Vec<ast::Param>> {
        self.interfaces.get(name.rsplit_once('.')?.0)?.function(name)
    }

    /// Whether `name` is a function that an instance stands for. Its name starts with that of the type,
    /// whichever file the instance is in.
    pub fn is_member(&self, name: &str) -> bool {
        self.members.contains_key(name)
    }

    /// All of them, each with its [`Globals::member_note`].
    pub fn members(&self) -> HashMap<String, Option<String>> {
        self.members.iter().map(|(n, note)| (n.clone(), note.clone())).collect()
    }

    /// What to say of an error in the function `name`, which an instance stands for and the program
    /// does not write.
    pub fn member_note(&self, name: &str) -> Option<&str> {
        self.members.get(name)?.as_deref()
    }

    /// The names of the parameters of the global `name`, if it is visible from the file of `vis`.
    pub(crate) fn names(&self, name: &str, vis: Vis) -> Option<Names> {
        self.visible_kind(name, vis)?;
        match self.operation(name, vis) {
            Some(own) => own.names.iter().find(|(n, _)| n == name).map(|(_, names)| names.clone()),
            None => self.names.get(name).cloned(),
        }
    }

    /// What is known of the operations of the service that `name` is one of, if the file of `vis` sees it. An operation need
    /// not be a declaration.
    fn operation(&self, name: &str, vis: Vis) -> Option<&implied::Own> {
        let (service, _) = name.rsplit_once('.')?;
        let own = self.operations.get(service)?;
        self.visible_kind(service, vis)?;
        own.names.iter().any(|(n, _)| n == name).then_some(own)
    }

    /// Takes in what is known of calls of the declarations of an item.
    pub(crate) fn insert_own(&mut self, own: Own) {
        for (n, i) in own.implied {
            self.insert_implied(n, i);
        }
        for (n, names) in own.names {
            self.names.insert_first(n, names);
        }
    }

    /// The same for the operations of `service`.
    pub(crate) fn insert_operations(&mut self, service: String, own: Own) {
        self.operations.entry(service).or_insert(own);
    }

    /// Records what calls of `name` may leave out, unless something is known already.
    pub(crate) fn insert_implied(&mut self, name: String, implied: Implied) {
        // Where a function asks for members, the number of its parameters tells a call that gives these from one that does not.
        if implied.says_something() || self.bounds.contains_key(&name) {
            self.implied.insert_first(name, implied);
        }
    }
}

/// The result of looking a global up from one file.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Lookup {
    Found(GlobalKind),
    /// Declared in a file that the looking file may not refer to.
    Hidden,
    Missing,
}

/// Which declarations the file being parsed may refer to.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Vis<'a> {
    pub file: u32,
    pub visible: Option<&'a HashSet<u32>>,
}

impl Vis<'_> {
    pub(crate) fn sees(&self, file: u32) -> bool {
        file == self.file || self.visible.is_none_or(|v| v.contains(&file))
    }
}

/// One `import "path";` at the top of a file. `span` is that of the string literal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    pub path: String,
    pub span: Span,
}

/// The imports at the top of a file, without parsing the rest.
///
/// Only diagnostics about [`import_section`] are returned: errors in the rest of the file
/// are left to [`parse_file`].
pub fn imports(file: u32, src: &str) -> Result<Vec<Import>, Vec<Diag>> {
    let (_, imports, _, mut diags) = head(file, src);
    if diags.is_empty() {
        Ok(imports)
    } else {
        diags.sort_by_key(|d| (d.span.start, d.span.end));
        Err(diags)
    }
}

/// The part of `src` that says what [`imports`] returns: the text up to the end of the last import.
/// Two texts with the same one import the same, unless the last import is unfinished.
pub fn import_section(src: &str) -> &str {
    let (tokens, _, end, _) = head(0, src);
    &src[..section(&tokens, end) as usize]
}

/// Where the last token in front of `end` ends.
fn section(tokens: &[lexer::Token], end: u32) -> u32 {
    tokens.iter().take_while(|t| t.span.start < end).last().map_or(0, |t| t.span.end)
}

/// The tokens of a beginning of `src` that has all its imports, the imports, where the first token after them starts, and
/// what is wrong before it.
///
/// It is a beginning of whole lines, and all of `src` if anything is wrong. Then no token of the imports is cut: only a
/// text over several lines goes on in the next line, and one without its end is an error.
fn head(file: u32, src: &str) -> (Vec<lexer::Token>, Vec<Import>, u32, Vec<Diag>) {
    let mut size = 1 << 10;
    loop {
        let cut = src.as_bytes().iter().skip(size).position(|b| *b == b'\n').map_or(src.len(), |n| size + n);
        let (mut lexed, mut diags) = (Vec::new(), Vec::new());
        let tokens = lexer::lex(file, &src[..cut], &mut lexed);
        let (imports, end) = parser::imports(&tokens, &mut diags);
        // Behind the last import there are only comments up to `end`. What is wrong in them changes no import.
        let section = section(&tokens, end);
        diags.extend(lexed.into_iter().filter(|d| d.span.start < section));
        if cut == src.len() || (end as usize) < cut && diags.is_empty() {
            return (tokens, imports, end, diags);
        }
        size *= 4;
    }
}

/// How to parse one file.
#[derive(Clone, Copy, Debug, Default)]
pub struct ParseOptions<'a> {
    /// Accept `builtin` declarations (the standard library only).
    pub allow_builtin: bool,
    /// The file numbers whose declarations this file may refer to, besides its own.
    /// `None` means every file parsed so far.
    pub visible: Option<&'a HashSet<u32>>,
}

/// Parses one source file and resolves it against `globals`, adding its declarations to
/// `globals` as declared in `file`. Declarations are returned in source order. `file`
/// goes into every span. The imports at the top are checked and skipped; the driver reads
/// them with [`imports`] and passes the files they make visible in `options`.
///
/// On error, every diagnostic found is returned, sorted by position. Declarations that
/// parsed are still added to `globals`, and so is a failed declaration whose name and
/// parameter count are known.
pub fn parse_file(globals: &mut Globals, file: u32, src: &str, options: &ParseOptions) -> Result<Vec<Decl>, Vec<Diag>> {
    parse_file_noting(globals, file, src, options, &mut Vec::new())
}

/// The text that `derive` stands for at one type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derived {
    pub data: String,
    pub word: String,
    /// The word in the source, which is also the position of all that was derived.
    pub span: Span,
    pub text: String,
    /// The declarations, when a `derive` of the program made them.
    pub made: Option<InPlace>,
    /// What the words of the language stand for in types that such a `derive` made. Their declarations are in `made`, too, and
    /// their position is `span`.
    pub inner: Vec<Derived>,
    /// The function of the program that made them, and the file that declares it.
    pub by: Option<(String, u32)>,
    /// The words of the options of the type that such a function has put into the text, and where the program writes them.
    pub options: Vec<(std::ops::Range<u32>, Span)>,
}

impl Derived {
    /// This text and those in it.
    pub fn all(&self) -> impl Iterator<Item = &Derived> {
        std::iter::once(self).chain(&self.inner)
    }

    /// The names of what a `derive` of the program made.
    pub fn names(&self) -> impl Iterator<Item = &vow_core::Name> {
        self.made.iter().flat_map(|m| m.0.iter()).flat_map(Decl::names)
    }
}

/// What a `derive` of the program gets.
const DERIVE_TYPE: &str = "derive.Data";

pub use parser::BENCH;

/// The [`Derived::word`] of what runs a test with parameters.
pub const TEST_WORD: &str = "test";

/// The note of an error in what `derive` wrote for `word`.
pub fn derived_note(word: &str) -> String {
    if word == TEST_WORD {
        return "this is in what `vow test` writes to make values for the test".into();
    }
    format!("this is in what `derive` wrote for `{word}`; `vow expand` prints it")
}

/// [`parse_file`], and the text of what each `derive` in the file stands for.
pub fn parse_file_expanding(
    globals: &mut Globals,
    file: u32,
    src: &str,
    options: &ParseOptions,
) -> Result<(Vec<Decl>, Vec<Derived>), Vec<Diag>> {
    let mut derived = Vec::new();
    let decls = parse_with(globals, file, src, options, &mut Vec::new(), &mut derived)?;
    Ok((decls, derived))
}

/// [`parse_file`], adding to `implied` where the text writes what it could leave out, final
/// arguments `auto`, a final `Unit.unit`, an `else` that does nothing and the start of a ghost
/// variable of a loop as `auto`: the spans whose removal does not change the program.
pub fn parse_file_noting(
    globals: &mut Globals,
    file: u32,
    src: &str,
    options: &ParseOptions,
    implied: &mut Vec<Span>,
) -> Result<Vec<Decl>, Vec<Diag>> {
    parse_with(globals, file, src, options, implied, &mut Vec::new())
}

fn parse_with(
    globals: &mut Globals,
    file: u32,
    src: &str,
    options: &ParseOptions,
    implied: &mut Vec<Span>,
    derived: &mut Vec<Derived>,
) -> Result<Vec<Decl>, Vec<Diag>> {
    let (decls, diags) = parse_file_partly(globals, file, src, options, implied, derived);
    if diags.is_empty() {
        Ok(decls)
    } else {
        Err(diags)
    }
}

/// [`parse_file_noting`] and [`parse_file_expanding`] for a file that may be half written: next
/// to the diagnostics it returns the declarations that have none. One of them can mention a
/// declaration that is not returned.
pub fn parse_file_partly(
    globals: &mut Globals,
    file: u32,
    src: &str,
    options: &ParseOptions,
    implied: &mut Vec<Span>,
    derived: &mut Vec<Derived>,
) -> (Vec<Decl>, Vec<Diag>) {
    let mut noted = Noted::default();
    let r = parse_file_noted(globals, file, src, options, &mut noted, derived);
    implied.append(&mut noted.written);
    r
}

/// [`parse_file`], and the changes of a kind that would write the same program in another way
/// (docs/LANGUAGE.md 3.7). They are proposals: only the core terms tell whether it is the same.
pub fn parse_file_changing(
    globals: &mut Globals,
    file: u32,
    src: &str,
    options: &ParseOptions,
    wanted: Wanted,
) -> Result<(Vec<Decl>, Vec<Change>), Vec<Diag>> {
    let mut noted = Noted { wanted, ..Noted::default() };
    let (decls, diags) = parse_file_noted(globals, file, src, options, &mut noted, &mut Vec::new());
    if diags.is_empty() {
        Ok((decls, noted.changes))
    } else {
        Err(diags)
    }
}

/// Where each declaration of `src` stands, with its `derive`; a group is one.
pub fn item_spans(file: u32, src: &str) -> Result<Vec<Span>, Vec<Diag>> {
    let mut diags = Vec::new();
    let tokens = lexer::lex(file, src, &mut diags);
    let items = parser::parse(&tokens, &mut diags);
    if diags.is_empty() {
        // The span of a type ends before its `derive (..)`.
        let end = |d: &ast::Decl| match d {
            ast::Decl::Data { derives, .. } => {
                derives.last().and_then(|w| tokens.iter().find(|t| t.span.start >= w.span.end && t.tok == Tok::RParen))
            }
            _ => None,
        };
        let span = |i| match i {
            parser::Item::Decl(d) => Some(end(&d).map_or(d.span(), |t| d.span().to(t.span))),
            parser::Item::Group(_, span) => Some(span),
            parser::Item::Failed(_) => None,
        };
        Ok(items.into_iter().filter_map(span).collect())
    } else {
        diags.sort_by_key(|d| (d.span.start, d.span.end));
        Err(diags)
    }
}

fn parse_file_noted(
    globals: &mut Globals,
    file: u32,
    src: &str,
    options: &ParseOptions,
    noted: &mut Noted,
    derived: &mut Vec<Derived>,
) -> (Vec<Decl>, Vec<Diag>) {
    let mut diags = Vec::new();
    let tokens = lexer::lex(file, src, &mut diags);
    noted.written.extend(final_units(&tokens));
    noted.written.extend(initial_autos(&tokens));
    let (items, names) = parser::parse_noting(&tokens, &mut diags);
    if options.allow_builtin {
        globals.library.insert(file);
    } else {
        globals.library.remove(&file);
    }
    globals.note_text(file, src);
    let read = diags.len();
    let vis = Vis { file, visible: options.visible };
    if let Some(seen) = options.visible {
        globals.sees(file, seen);
    }
    let mut decls = resolve::resolve_items(
        globals,
        items,
        resolve::File { src, vis, allow_builtin: options.allow_builtin, own: None },
        noted,
        derived,
        &mut diags,
    );
    if diags.iter().any(library::is_of_a_copy) {
        // What else is said about its declarations follows from the names that it cannot have.
        let after = diags.split_off(read);
        diags.extend(after.into_iter().filter(library::is_of_a_copy));
    } else {
        constants_in_patterns(globals, vis, &names, &mut decls, &mut diags);
    }
    diags.sort_by_key(|d| (d.span.start, d.span.end));
    globals.share();
    (decls, diags)
}

/// Reports each of `names`, those alone in patterns, that is a constant: it would match everything. What else is said about
/// that match follows from it, and the declaration is not checked further. Those declared below it count, too.
fn constants_in_patterns(globals: &Globals, vis: Vis, names: &[parser::PatternName], decls: &mut Vec<Decl>, diags: &mut Vec<Diag>) {
    let inside = |outer: Span, s: Span| outer.start <= s.start && s.end <= outer.end;
    for n in names {
        let name = n.name.name.as_str();
        if !globals.is_constant(name, vis) || (n.constructor && globals.visible_names(vis).any(|g| resolve::is_constructor(g, name))) {
            continue;
        }
        let about = [codes::PATTERN_PATH, codes::PATTERNS_DISAGREE, codes::UNREACHABLE_ARM, codes::NO_DEFAULT];
        diags.retain(|d| !(about.contains(&d.code) && inside(n.whole, d.span)));
        decls.retain(|d| !inside(d.span(), n.name.span));
        let message = format!(
            "a pattern does not compare with a constant: expected a value, a constructor or a new name, found the constant `{name}`"
        );
        diags.push(
            Diag::new(codes::CONST_PATTERN, n.name.span, message)
                .note(format!("hint: write its value in the pattern, or test `x == {name}` with an `if`; a variable needs another name")),
        );
    }
}

/// Where a block ends with `Unit.unit`, and where the `else` of an `if` is empty but for
/// that: the text means the same without it.
fn final_units(tokens: &[Token]) -> Vec<Span> {
    use lexer::Tok;
    let word = |i: usize, w: &str| matches!(tokens.get(i), Some(Token { tok: Tok::Ident(n), .. }) if n == w);
    let at = |i: usize, t: Tok| tokens.get(i).is_some_and(|x| x.tok == t);
    let mut out = Vec::new();
    for i in 0..tokens.len() {
        // The token after the `Unit.unit` that starts at `i + 1`, if one does.
        let unit = word(i + 1, "Unit") && at(i + 2, Tok::Dot) && word(i + 3, "unit");
        let end = if unit { i + 4 } else { i + 1 };
        if !at(end, Tok::RBrace) || !(at(i, Tok::Semi) || at(i, Tok::LBrace)) {
            continue;
        }
        if at(i, Tok::LBrace) && i > 0 && at(i - 1, Tok::Else) {
            out.push(tokens[i - 1].span.to(tokens[end].span));
        }
        if unit {
            out.push(tokens[i + 1].span.to(tokens[i + 3].span));
        }
    }
    out
}

/// Where a ghost variable of a loop starts as `auto`: `= auto`.
fn initial_autos(tokens: &[Token]) -> Vec<Span> {
    use lexer::Tok;
    let ghost = |assign: usize| {
        // The start of the variable, on the way out of the brackets in its type.
        let mut depth = 0usize;
        for i in (0..assign).rev() {
            match tokens[i].tok {
                Tok::RParen | Tok::RBrace => depth += 1,
                Tok::LParen | Tok::LBrace if depth > 0 => depth -= 1,
                Tok::LParen | Tok::Comma if depth == 0 => return tokens[i + 1].tok == Tok::Ghost,
                Tok::LBrace | Tok::Semi => return false,
                _ => {}
            }
        }
        false
    };
    let written = |i: &usize| {
        let at = |n: usize| tokens.get(i + n).map(|t| &t.tok);
        at(0) == Some(&Tok::Assign) && at(1) == Some(&Tok::Auto) && matches!(at(2), Some(Tok::Comma | Tok::RParen)) && ghost(*i)
    };
    (0..tokens.len()).filter(written).map(|i| tokens[i].span.to(tokens[i + 1].span)).collect()
}

/// Whether `src` declares something called `test.*`, from its tokens alone: which files
/// `vow test` has to look at.
pub fn declares_tests(src: &str) -> bool {
    let tokens = lexer::lex(0, src, &mut Vec::new());
    tokens.windows(3).any(|w| {
        matches!(w[0].tok, lexer::Tok::Proc | lexer::Tok::Fn)
            && matches!(&w[1].tok, lexer::Tok::Ident(n) if n == "test")
            && w[2].tok == lexer::Tok::Dot
    })
}

/// Whether `src` can have a type with a word after `derive` that is not built in, from its tokens alone.
pub fn derives_by_function(src: &str) -> bool {
    if !src.contains("derive") {
        return false;
    }
    let tokens = lexer::lex(0, src, &mut Vec::new());
    let is = |i: usize, t: &lexer::Tok| tokens.get(i).is_some_and(|x| x.tok == *t);
    let own = |i: usize| {
        let word = |t: &lexer::Token| matches!(&t.tok, lexer::Tok::Ident(w) if made::is_built_in(w)) || t.tok == lexer::Tok::Comma;
        tokens[i + 2..].iter().take_while(|t| t.tok != lexer::Tok::RParen).any(|t| !word(t))
    };
    // `a.derive(x)` is a call.
    let clause = |i: usize| {
        matches!(&tokens[i].tok, lexer::Tok::Ident(n) if n == "derive")
            && is(i + 1, &lexer::Tok::LParen)
            && (i == 0 || !is(i - 1, &lexer::Tok::Dot))
    };
    (0..tokens.len()).any(|i| clause(i) && own(i))
}

/// Whether `src` has a `bench "name" { .. }`, from its tokens alone: which files `vow bench` has to look at.
pub fn declares_benches(src: &str) -> bool {
    let tokens = lexer::lex(0, src, &mut Vec::new());
    tokens.windows(2).any(|w| matches!((&w[0].tok, &w[1].tok), (lexer::Tok::Ident(n), lexer::Tok::Str(_)) if n == "bench"))
}

/// The tokens of `src`, the last one `Eof`, for tools that work on the text (`vow fmt`).
/// Comments and space are what lies between the tokens' spans.
pub fn tokens(src: &str) -> Vec<Token> {
    lexer::lex(0, src, &mut Vec::new())
}

/// The surface trees of `src`, imports included, written out without their positions:
/// two texts give the same string exactly when they parse to the same program. `vow fmt`
/// uses it to make sure that it changed nothing but the layout.
pub fn tree_text(src: &str) -> Result<String, Vec<Diag>> {
    let mut diags = Vec::new();
    let tokens = lexer::lex(0, src, &mut diags);
    let imports = parser::imports(&tokens, &mut Vec::new()).0;
    let items = parser::parse(&tokens, &mut diags);
    if !diags.is_empty() {
        diags.sort_by_key(|d| (d.span.start, d.span.end));
        return Err(diags);
    }
    let paths: Vec<&str> = imports.iter().map(|i| i.path.as_str()).collect();
    let tree = format!("{paths:?} {items:?}");
    // Identifiers have no spaces and strings are written as numbers, so this text occurs
    // only where a position is.
    let mut out = String::with_capacity(tree.len());
    let mut rest = tree.as_str();
    while let Some(at) = rest.find("Span { ") {
        out.push_str(&rest[..at]);
        let end = rest[at..].find('}').map_or(rest.len(), |e| at + e + 1);
        rest = &rest[end..];
    }
    out.push_str(rest);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [`imports`] reads only the beginning of a long text and says what reading all of it says.
    #[test]
    fn the_imports_of_a_beginning_are_those_of_the_whole() {
        let pieces = [
            "import \"a.vow\";",
            "import \"b.vow\"",
            "import",
            "\"\"\"",
            "\"c.vow\"",
            "\"",
            ";",
            "\n",
            "\n",
            "\n",
            " ",
            "fn f",
            "service",
            "rec",
            "S {",
            "// import \"d.vow\"; ",
            "// \u{202e}\n",
            "$\"{",
            "}\"",
            "r#\"",
            "\"#",
            "$",
            "x",
        ];
        let mut at = 0x9E37_79B9_7F4A_7C15_u64;
        let mut below = |n: usize| {
            at ^= at << 13;
            at ^= at >> 7;
            at ^= at << 17;
            at as usize % n
        };
        let (mut good, mut short) = (0, 0);
        for round in 0..6_000 {
            let mut src = String::new();
            // Something long at a random place moves the cut into any of the pieces.
            let (count, long) = (1 + below(12), below(12));
            for k in 0..count {
                if k == long {
                    src.push_str(&format!("// {}\n", "x".repeat(900 + below(140))));
                }
                src.push_str(pieces[if round % 2 == 0 && k < 4 { 0 } else { below(pieces.len()) }]);
                src.push_str(["", " ", "\n"][below(3)]);
            }
            src.push_str(&"\nfn g() -> i64 { 1 }".repeat(below(80)));
            let (mut lexed, mut diags) = (Vec::new(), Vec::new());
            let all = lexer::lex(0, &src, &mut lexed);
            let (want, end) = parser::imports(&all, &mut diags);
            let section = section(&all, end);
            diags.extend(lexed.into_iter().filter(|d| d.span.start < section));
            diags.sort_by_key(|d| (d.span.start, d.span.end));
            good += usize::from(diags.is_empty());
            short += usize::from(head(0, &src).0.len() < all.len());
            assert_eq!(imports(0, &src), if diags.is_empty() { Ok(want) } else { Err(diags) }, "{src}");
        }
        assert!(good > 1_500 && short > 300, "{good} {short}");
    }
}
