//! What was checked is what is written: each declaration in core terms, which the kernel
//! made and both checkers looked at, against the text of the file, read again by [`crate::read`].
//!
//! The parser, the desugaring and the elaboration run once. A mistake there would make both checkers prove
//! something else than what the program says. Here each part of a statement (parameters, conditions, result,
//! `decreases`, `needs`, fields, laws) is compared with its text by the meaning that docs/LANGUAGE.md gives to
//! the form. Nothing is elaborated a second time. Where the text leaves something out, the core term may have
//! there only what the reference allows: an `auto` for a fact (3.6), and for a first argument (3.7) or the type of a
//! binder of a lambda what the types say. The second checker has verified that these have the right types, and
//! [`crate::shown`] reads the type off the text where a refinement hides another one.
//!
//! The bodies of functions are walked in [`crate::body`]. The text that `derive` writes is compared like a file; that it is the
//! right text for the type is for the reader of `vow expand`.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use vow_core::builtins::*;
use vow_core::{
    Arm, CtorDecl, DataDecl, Decl, Diag, Ends, FnDecl, FnKind, Lends, Link, Mult, Name, Overflow, Param, Run, Sort, Span, Term, TermRef,
};

use crate::body::{End, Given, Inside, Operand, Sum, Whole};
use crate::chosen::has_operators;
use crate::codes::*;
use crate::computed::*;
use crate::env::{global, head_of, spine, var, Fast};
use crate::foreign::{is_word, RESULT};
use crate::forms::{self, BodyText, Runs};
use crate::interfaces::{is_hidden, About, Full, Hidden, Made};
use crate::machine::Machine;
use crate::print::print;
use crate::read::{self, Binder, Expr, Function, Operation, Origin, Says, Statement};
use crate::single::{begins_with_float, float_of, single, SINGLE};
use crate::wide::{begins_with_number, is_literal, is_number, wide_sum};
use crate::FUEL;

pub use crate::read::{words, Unread};

/// The declarations of a program as their files say them.
pub struct Statements<'s> {
    all: HashMap<String, Statement<'s>, Fast>,
    unread: Vec<Unread>,
    pub(crate) known: Known,
    /// The names that were looked for since [`Statements::start`].
    asked: RefCell<HashSet<String, Fast>>,
    /// The files of the program. All others are the library's.
    program: BTreeSet<u32>,
    /// Names that two files declare.
    twice: Vec<Diag>,
    /// What a sum does that does not fit (5.13), by file. It is not in the text of the file.
    overflow: HashMap<u32, Overflow>,
    /// The files that each file imports, directly or not, of those for which that was said.
    imports: HashMap<u32, HashSet<u32>>,
}

/// A body of a declaration that is compared.
struct Body<'s> {
    /// The function that has it.
    of: String,
    text: BodyText<'s>,
    read: Result<Expr<'s>, Unread>,
}

/// The names of the library that this checker looks for: they mean something in a statement or for a proof, so no file of a program may
/// declare one (docs/LANGUAGE.md 4.1). Those of the compiler (`f64.add`) and all under `std` cannot be declared at all.
pub const KNOWN: [&str; 39] = [
    "arc.Arc",
    "arc.at",
    "f32",
    "f32.add",
    "f32.div",
    "f32.eq",
    "f32.le",
    "f32.lt",
    "f32.mul",
    "f32.of",
    "f32.sub",
    "float.push",
    "fun.call",
    "fun.drop",
    "fun.drop_once",
    "fun.run",
    "option.Option",
    "option.Owned",
    "task.threads",
    "text.Part",
    "text.part_at",
    "text.part_len",
    "vec.Part",
    "vec.Table",
    "vec.Vec",
    "vec.at",
    "vec.drop",
    "vec.len",
    "vec.part_at",
    "vec.part_len",
    "vec.table_2",
    "vec.table_3",
    "vec.table_4",
    "vec.table_64",
    "vec.table_8",
    "vec.table_array",
    "vec.table_join",
    "vec.table_none",
    "vec.table_one",
];

/// Finds a checked declaration by its name, or by that of one of its constructors.
pub type Declared<'d> = &'d dyn Fn(&str) -> Option<&'d Decl>;

impl Default for Statements<'_> {
    fn default() -> Self {
        Statements {
            all: HashMap::default(),
            unread: Vec::new(),
            known: no_declarations(),
            asked: RefCell::default(),
            program: BTreeSet::new(),
            twice: Vec::new(),
            overflow: HashMap::new(),
            imports: HashMap::new(),
        }
    }
}

impl<'s> Statements<'s> {
    /// Adds the declarations of the file number `file` of the program, which may have none of the names in [`KNOWN`].
    pub fn read_program(&mut self, file: u32, text: &'s str) {
        self.program.insert(file);
        self.read(file, text);
    }

    /// Adds the declarations of the file number `file` of the library.
    pub fn read(&mut self, file: u32, text: &'s str) {
        self.add(Origin::File(file), text);
    }

    /// Adds the declarations of `text`, which `derive` writes for the word at `span`.
    pub fn read_derived(&mut self, span: Span, text: &'s str) {
        self.add(Origin::Derive(span), text);
    }

    /// The file number `file` imports these, directly or not: it can mention what they declare. Without a call a name that is a
    /// field, or a declaration of another file, is noted.
    pub fn imports(&mut self, file: u32, others: impl IntoIterator<Item = u32>) {
        self.imports.insert(file, others.into_iter().collect());
    }

    /// Sums in the file number `file` that do not fit do this. Without a call they wrap around.
    pub fn overflows(&mut self, file: u32, overflow: Overflow) {
        self.overflow.insert(file, overflow);
    }

    fn add(&mut self, of: Origin, text: &'s str) {
        let (statements, unread) = read::statements(of, text);
        self.unread.extend(unread);
        for s in statements {
            let span = s.span;
            if let Some(twice) = self.all.insert(s.name.clone(), s) {
                // Each would be taken for the other one.
                if twice.span.file != span.file {
                    let msg = format!("`{}` is declared in two files, so it is not known which one was checked", twice.name);
                    self.twice.extend([span, twice.span].map(|at| Diag::new(E_STATEMENT, at, msg.clone())));
                }
                self.unread.push(Unread { span: twice.span, name: twice.name, what: "a name that is declared twice".into() });
            }
        }
    }

    /// The declarations that were not understood and are therefore not compared.
    pub fn unread(&self) -> &[Unread] {
        &self.unread
    }

    /// Where the statement of `name` is written, up to its body.
    pub fn written(&self, name: &str) -> Option<Span> {
        self.all.get(name).map(|s| s.span)
    }

    /// The statement of `name`. All that a comparison learns from the texts goes through here.
    pub(crate) fn find(&self, name: &str) -> Option<&Statement<'s>> {
        let mut asked = self.asked.borrow_mut();
        if !asked.contains(name) {
            asked.insert(name.to_string());
        }
        self.all.get(name)
    }

    /// Forgets what the comparisons so far have learned of the declarations. What they say of a file between two calls
    /// of this depends on what the file says, on its declarations, on what `declared` answers and on the statements of
    /// the names in [`Statements::asked`].
    pub fn start(&self) {
        self.known.replace(no_declarations().into_inner());
        self.asked.take();
    }

    /// The names whose statements were looked for since [`Statements::start`], those that have none included.
    pub fn asked(&self) -> BTreeSet<String> {
        self.asked.borrow().iter().cloned().collect()
    }

    /// The hash of all that each statement of the file number `file` says, but not of its place.
    pub fn marks(&self, file: u32) -> Vec<(String, [u8; 32])> {
        let of_file = self.all.values().filter(|s| s.span.file == file);
        // `Debug` leaves nothing out.
        let mut out: Vec<_> = of_file.map(|s| (s.name.clone(), vow_core::sha256::sha256(format!("{:?}", s.says).as_bytes()))).collect();
        out.sort();
        out
    }

    pub(crate) fn says(&self, name: &str) -> Option<&Says<'s>> {
        self.find(name).map(|s| &s.says)
    }

    /// The declaration that says what `name` is. Only the type of the results of an `extern "C" proc` has another name.
    fn source<'n>(&self, name: &'n str) -> &'n str {
        match name.rsplit_once('.') {
            Some((of, RESULT)) if self.find(name).is_none() => of,
            _ => name,
        }
    }

    pub(crate) fn service(&self, name: &str) -> Option<(&[Written<'s>], &[Operation<'s>])> {
        match &self.find(name)?.says {
            Says::Service { params, ops } => Some((params, ops)),
            _ => None,
        }
    }

    /// The names of the exported functions.
    pub fn exports(&self) -> impl Iterator<Item = &str> {
        self.all.values().filter(|s| matches!(&s.says, Says::Function(f) if f.export)).map(|s| &*s.name)
    }

    /// Compares `decl`, as it was checked, with its text. What it could not compare is in the result.
    pub fn compare<'p>(&'p self, decl: &Decl, declared: Declared<'p>) -> Result<Vec<Unread>, Vec<Diag>> {
        // SAFETY: neither the closure nor its result depends on the thread, and this one waits; only the terms and
        // `known` are not `Send`.
        unsafe { vow_core::stack::on_big_stack(|| self.compare_here(decl, declared)) }
    }

    fn compare_here<'p>(&'p self, decl: &Decl, declared: Declared<'p>) -> Result<Vec<Unread>, Vec<Diag>> {
        let bodies: Vec<_> = decl.fns().filter_map(|f| self.body(f)).collect();
        self.compare_with(decl, &|n| declared(n), &bodies)
    }

    /// The text of the body of `f`, if it is a function that has one.
    fn body(&self, f: &FnDecl) -> Option<Body<'s>> {
        let (s, member) = match self.find(&f.name) {
            Some(s) => (s, String::new()),
            None => match self.made(&f.name)? {
                (Made::Instance(full, _) | Made::Default(full), s) => (s, full.member.name.to_string()),
                (Made::Member(_), _) => return None,
            },
        };
        let text = *s.bodies.iter().find(|b| b.of == member)?;
        Some(Body { of: f.name.to_string(), text, read: forms::body(s, &text, &f.name) })
    }

    fn compare_with<'p>(&'p self, decl: &Decl, declared: Declared<'p>, bodies: &'p [Body<'s>]) -> Result<Vec<Unread>, Vec<Diag>> {
        if self.program.contains(&decl.span().file) {
            let ctors = |d: &Decl| match d {
                Decl::Data(d) => d.ctors.iter().map(|c| format!("{}.{}", d.name, c.name)).collect(),
                _ => Vec::new(),
            };
            let of_library = |n: &String| n.starts_with("std.") || KNOWN.contains(&n.as_str());
            let mut names = decl.names().map(|n| n.to_string()).chain(ctors(decl));
            if let Some(n) = names.find(|n| of_library(n) || is_word(n)) {
                let what = if of_library(&n) { "name of the library" } else { "word of `extern \"C\"`" };
                let msg = format!("`{n}` is a {what} that this checker looks for, and a file of the program declares it");
                return Err(vec![Diag::new(E_STATEMENT, decl.span(), msg)]);
            }
        }
        type What<'w, 'p, 's> = &'w dyn Fn(&mut Look<'p, 's, 'p>, &'p Statement<'s>) -> Result<(), Wrong>;
        let mut wrong = Vec::new();
        let mut unsure = Vec::new();
        let mut look = |name: &str, span: Span, what: What<'_, 'p, 's>| {
            let Some(s) = self.find(name).or_else(|| self.made(name).map(|(_, s)| s)) else {
                if !self.unread.iter().any(|u| u.name == name) {
                    let msg = format!("`{name}` was checked, and no declaration of this name is in the file");
                    wrong.push(fault(E_NO_STATEMENT, span, msg));
                }
                return;
            };
            let mut l = Look::new(self, s, declared);
            match what(&mut l, s) {
                Ok(()) => {}
                Err(Wrong::Statement(part)) => {
                    let msg = format!("the checked statement of `{name}` does not say what the file says: {part}");
                    wrong.push(fault(E_STATEMENT, s.span, msg));
                }
                Err(Wrong::Body(d)) => wrong.push(d),
            }
            unsure.extend(l.unsure.into_iter().map(|what| Unread { span: s.span, name: name.to_string(), what }));
        };
        match decl {
            Decl::Data(d) => look(self.source(&d.name), d.span, &|l, s| match &s.says {
                Says::Procedure(p) => Ok(l.record(p, d)?),
                _ => Ok(l.data(d, s)?),
            }),
            Decl::Fn(_) | Decl::Rec(_) => {
                for f in decl.fns() {
                    // The real operation `S.op` of a service `S` is written in `S`.
                    match f.name.rsplit_once('.').filter(|(of, _)| self.find(&f.name).is_none() && self.service(of).is_some()) {
                        Some((of, op)) => look(of, f.span, &|l, _| Ok(l.real(f, of, op)?)),
                        None => look(&f.name, f.span, &|l, s| {
                            match self.made(&f.name).filter(|_| !self.all.contains_key(&*f.name)) {
                                Some((made, _)) => l.made(f, &made)?,
                                None if f.member.is_some() => return Err("the instance it is a member of".to_string().into()),
                                None => l.function(f, s)?,
                            }
                            l.body_of(f, s, bodies.iter().find(|b| *b.of == *f.name))
                        }),
                    }
                }
            }
            Decl::Axiom(a) => look(&a.name, a.span, &|l, s| match &s.says {
                Says::Axiom(e) if l.same(e, &a.ty) => Ok(()),
                _ => Err("the law".to_string().into()),
            }),
            Decl::Extern(e) => look(&e.name, e.span, &|l, s| {
                if let (Says::Procedure(p), Link::C(c)) = (&s.says, &e.link) {
                    return Ok(l.procedure(p, e, c)?);
                }
                let Says::Function(f) = &s.says else { return Err("the kind of the declaration".to_string().into()) };
                let link = match &e.link {
                    Link::Builtin => f.link == read::Link::Builtin,
                    Link::C(_) => false,
                    Link::Import { module, name } => f.link == read::Link::Host(module.as_bytes().into(), name.as_bytes().into()),
                };
                if !link || f.is_proc != (e.kind == FnKind::Proc) {
                    return Err("the kind of the declaration".to_string().into());
                }
                Ok(l.signature(f, &e.params, (&e.ret, &e.lends), false, UNIT)?)
            }),
            Decl::TypeConst(t) => look(&t.name, t.span, &|l, s| match &s.says {
                Says::BuiltinType { params, sort } if same_sort(*sort, t.sort) => Ok(l.params(params, &t.params)?),
                Says::Opaque if t.sort == Sort::Own && t.params.is_empty() => Ok(()),
                _ => Err("the kind of the declaration".to_string().into()),
            }),
        }
        if wrong.is_empty() {
            Ok(unsure)
        } else {
            Err(wrong)
        }
    }

    /// The declarations of the files that are not among the checked ones.
    pub fn missing(&self, declared: Declared) -> Vec<Diag> {
        self.missing_of(declared, |_| true)
    }

    /// Those of the files whose numbers `of` accepts.
    pub fn missing_of(&self, declared: Declared, of: impl Fn(u32) -> bool) -> Vec<Diag> {
        let mut out: Vec<Diag> = self.twice.iter().filter(|d| of(d.span.file)).cloned().collect();
        for s in self.all.values().filter(|s| of(s.span.file)) {
            if let Some(names) = self.stands_for(s) {
                for name in names.into_iter().filter(|n| declared(n).is_none()) {
                    out.push(fault(E_NO_STATEMENT, s.span, format!("`{name}` is in the file and was not checked")));
                }
                continue;
            }
            let real = match &s.says {
                Says::Service { ops, .. } => ops.as_slice(),
                _ => &[],
            };
            let operations = real.iter().filter(|o| o.real.is_some()).map(|o| format!("{}.{}", s.name, o.name));
            let results = matches!(&s.says, Says::Procedure(p) if p.has_record()).then(|| format!("{}.{RESULT}", s.name));
            for name in std::iter::once(s.name.clone()).chain(operations).chain(results) {
                if declared(&name).is_none() {
                    out.push(fault(E_NO_STATEMENT, s.span, format!("`{name}` is in the file and was not checked")));
                }
            }
        }
        out.sort_by_key(|d| (d.span.file, d.span.start));
        out
    }
}

fn same_sort(a: read::Sort, b: Sort) -> bool {
    match (a, b) {
        (read::Sort::Type(m), Sort::Type(n)) => m == n,
        (read::Sort::Own, Sort::Own) => true,
        _ => false,
    }
}

/// What a name in the text means.
#[derive(Clone)]
pub(crate) enum Means<'p, 's> {
    /// The core variable of this level.
    Variable(usize),
    /// The parameter of a service, or the name of the value in a last arm (3.4): this expression, in which the first so
    /// many names are in scope.
    Given(&'p Expr<'s>, usize),
    /// Nothing before this is in scope: here the text of an interface starts.
    Barrier,
    /// In a body, a value that can have more than one form in a term.
    Whole(Rc<Whole<'p, 's>>),
}

/// What a path means whose first parts are not all of it (3.5).
#[derive(Clone)]
pub(crate) enum Path<'p, 's> {
    /// The declaration with this name.
    Global,
    /// Fields of the variable of this level.
    Variable(usize),
    /// Fields of this expression, as in [`Means::Given`].
    Given(&'p Expr<'s>, usize),
    /// Fields of the constant whose name is so many parts.
    Constant(usize),
    /// Fields of this value.
    Whole(Rc<Whole<'p, 's>>),
}

/// The variable or the constant whose fields are read.
#[derive(Clone, Copy)]
enum Base<'b> {
    Level(usize),
    Constant(&'b str),
}

pub(crate) struct Look<'p, 's, 'd> {
    pub(crate) all: &'p Statements<'s>,
    /// The statement, for what is declared before it.
    of: &'p Statement<'s>,
    pub(crate) declared: Declared<'d>,
    /// The names in scope, the innermost last. `_` is one that nothing finds.
    pub(crate) names: Vec<(&'p str, Means<'p, 's>)>,
    /// The number of core variables in scope.
    pub(crate) depth: usize,
    /// Their types, each in the scope before it; none for the equation of a match.
    pub(crate) types: Vec<Option<TermRef>>,
    /// Their values, of those that a `let` binds.
    pub(crate) values: Vec<Option<TermRef>>,
    /// The types that could not be compared.
    pub(crate) unsure: Vec<String>,
    /// The levels of the variables that a short form has made up (3.7).
    pub(crate) invented: Vec<usize>,
    /// The texts that are equal to the value of one of these. The form can mention it more than once.
    pub(crate) equal: Vec<(usize, *const Expr<'s>, bool, bool)>,
    /// How many literals were a `u64` or an `i128` in the checked term, which the text of one does not show ([`crate::wide`]). It never starts
    /// again, and each counts in `passed`, too.
    pub(crate) wide: u32,
    /// How many forms that the text does not show were looked through.
    pub(crate) looked: u32,
    /// The same count, which never starts again and has the forms that `equal` knows already.
    pub(crate) passed: u32,
    /// The value that was just taken out of a change into a refinement (`true`) or out of it (`false`).
    wrapped: Option<(TermRef, bool)>,
    /// How many types were asked for ([`crate::shown`]).
    pub(crate) typed: u32,
    /// The parameters that stand for members of an interface.
    pub(crate) members: Vec<Hidden>,
    /// The members of the interface whose text is read.
    pub(crate) about: Option<About<'p, 's>>,
    /// The members of the interfaces that were asked for, by the name of the interface.
    pub(crate) listed: HashMap<String, Rc<Vec<Full<'p, 's>>>>,
    /// Where in a body it is.
    pub(crate) inside: Inside<'p, 's>,
}

/// The most forms that one declaration can have there. More than one way to look at a term could multiply.
const MOST_LOOKED: u32 = 200_000;

/// The most refinements of refinements.
pub(crate) const MOST_LAYERS: usize = 32;

pub(crate) type Said = Result<(), String>;

/// A difference for which no program can be blamed, with what its reader can do.
fn fault(code: &'static str, at: Span, message: String) -> Diag {
    Diag::new(code, at, message)
        .note("this is a fault of Vow, not of the program: please report it with the program, https://github.com/xnetcat/vow/issues")
        .note("hint: `vow check`, `run`, `test` and `build` with `--no-recheck` do without this comparison and the second checker. What runs then can do something else than the file says")
}

/// What differs: a part of the statement, or something in the body.
enum Wrong {
    Statement(String),
    Body(Diag),
}

impl From<String> for Wrong {
    fn from(part: String) -> Wrong {
        Wrong::Statement(part)
    }
}

/// Whether `t` is what the kernel puts where nobody wrote a proof and the solver was enough: `auto`, or `refl` for a fact about
/// literals, after the laws that it takes into account (8.1). The second checker has verified that it proves the condition.
pub(crate) fn found(t: &Term) -> bool {
    match t {
        Term::Auto { .. } | Term::Refl { .. } => true,
        Term::Let { mult: Mult::Ghost, body, .. } => found(body),
        _ => false,
    }
}

pub(crate) fn is_global(t: &Term, want: &str) -> bool {
    matches!(t, Term::Global { name, .. } if &**name == want)
}

/// The names of the parameters of a function of the kernel, which is in no file (5.2). The third one is a condition.
fn of_the_kernel(name: &str) -> Option<&'static [&'static str]> {
    let params = BUILTINS.iter().find(|(n, _)| *n == name)?.1;
    Some(match params {
        GlobalKind::Fn { params: 3 } if matches!(name, I64_DIV | I64_REM) => &["a", "b", "nz"],
        GlobalKind::Fn { params: 3 } => &["a", "b", "fits"],
        GlobalKind::Fn { params: 2 } => &["a", "b"],
        GlobalKind::Fn { .. } => &["a"],
        GlobalKind::Proc { .. } => &["x"],
        _ => return None,
    })
}

/// The constants `true` and `false`.
fn bool_name(b: bool) -> &'static str {
    if b {
        BOOL_TRUE
    } else {
        BOOL_FALSE
    }
}

/// Whether `written`, the word before a parameter, is what the core term has. A word is left out for what is
/// linear or may be copied, and a borrow of what may be copied is a copy.
pub(crate) fn same_mult(written: Mult, core: Mult) -> bool {
    match written {
        Mult::Ghost => core == Mult::Ghost,
        Mult::Ref => matches!(core, Mult::Ref | Mult::Many),
        _ => matches!(core, Mult::Many | Mult::Linear),
    }
}

/// A name that the parser or the kernel has made up; it is not one of the program.
fn made_up(name: &str) -> bool {
    name.starts_with('%') || name == "_"
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    fn new(all: &'p Statements<'s>, of: &'p Statement<'s>, declared: Declared<'d>) -> Self {
        Look {
            all,
            of,
            declared,
            names: Vec::new(),
            depth: 0,
            types: Vec::new(),
            values: Vec::new(),
            unsure: Vec::new(),
            invented: Vec::new(),
            equal: Vec::new(),
            looked: 0,
            passed: 0,
            wide: 0,
            wrapped: None,
            typed: 0,
            members: Vec::new(),
            about: None,
            listed: HashMap::new(),
            inside: Inside::of(all.overflow.get(&of.span.file).copied().unwrap_or(Overflow::Wrap)),
        }
    }

    /// The file of the text that is compared.
    pub(crate) fn file(&self) -> u32 {
        self.of.span.file
    }

    pub(crate) fn bind(&mut self, name: &'p str, ty: Option<&TermRef>) {
        self.names.push((name, Means::Variable(self.depth)));
        self.types.push(ty.cloned());
        self.values.push(None);
        self.depth += 1;
    }

    pub(crate) fn unbind(&mut self, n: usize) {
        self.names.truncate(self.names.len() - n);
        self.types.truncate(self.types.len() - n);
        self.values.truncate(self.values.len() - n);
        self.depth -= n;
    }

    // ----- declarations -------------------------------------------------------------

    pub(crate) fn params(&mut self, written: &'p [Written<'s>], core: &[Param]) -> Said {
        if written.len() != core.len() {
            return Err(format!("it has {} parameters and not {}", core.len(), written.len()));
        }
        for (w, c) in written.iter().zip(core) {
            self.param(w, c)?;
        }
        Ok(())
    }

    fn param(&mut self, w: &'p Written<'s>, c: &Param) -> Said {
        if !same_mult(w.mult, c.mult) || (w.name != &*c.name && !made_up(&c.name)) || !self.same_binder(&w.ty, &c.ty, c.mult, w.name) {
            return Err(format!("the parameter `{}`", w.name));
        }
        self.bind(w.name, Some(&c.ty));
        Ok(())
    }

    /// The same for a variable in a body.
    pub(crate) fn same_bound(&mut self, e: &'p Expr<'s>, t: &TermRef, mult: Mult, name: &str) -> bool {
        self.computed_if(false, |l| l.same_binder(e, t, mult, name))
    }

    /// Whether `t` is the type `e` of a parameter that is called `name`. One that exists at run time and whose type is
    /// computed has the function type that comes out (5.5).
    fn same_binder(&mut self, e: &'p Expr<'s>, t: &TermRef, mult: Mult, name: &str) -> bool {
        if self.same(e, t) {
            return true;
        }
        if mult == Mult::Ghost || !matches!(**t, Term::Pi { .. }) || !self.computed(e) {
            return false;
        }
        match self.computes_to(e, t) {
            Answer::Same => true,
            Answer::Different => false,
            Answer::Unknown => {
                self.unsure.push(format!("the type of the parameter `{name}`, which is computed"));
                true
            }
        }
    }

    /// Whether the type `e` is computed here.
    fn computed(&self, e: &Expr) -> bool {
        let declared = self.declared;
        let given = |x: &str| match self.names.iter().rev().find(|(n, m)| *n == x || matches!(m, Means::Barrier)) {
            Some((_, Means::Variable(level))) => self.values[*level].is_some(),
            Some((_, Means::Given(..) | Means::Whole(_))) => true,
            Some((_, Means::Barrier)) | None => false,
        };
        is_computed(e, &|f| is_type_function(declared(f)), &given)
    }

    /// Whether the type `e` or a parameter of it is computed here.
    pub(crate) fn computed_inside(&self, e: &Expr) -> bool {
        self.computed(e) || matches!(e, Expr::Call(_, args) if args.iter().any(|a| self.computed_inside(a)))
    }

    /// `first` says that nobody calls the function, so that it gets the real operations of what it needs and has no
    /// parameters for them (5.10).
    fn signature(&mut self, f: &'p Function<'s>, params: &[Param], (ret, lends): (&TermRef, &Lends), first: bool, nothing: &str) -> Said {
        let (own, asks) = self.asked(&f.params);
        if params.len() < own.len() {
            return Err(format!("it has {} parameters and not {}", params.len(), own.len()));
        }
        // Behind each type stand the parameters for what is asked of it. So the places of the lent ones are counted here.
        let mut core = params.iter().peekable();
        let mut lent = Vec::new();
        for w in own {
            let place = params.len() - core.len();
            let Some(c) = core.next() else { return Err(format!("the parameter `{}`", w.name)) };
            self.param(w, c)?;
            self.hidden((w.name, self.depth - 1), &asks, &mut core, true)?;
            if w.mult == Mult::Ref && f.lends.as_ref().is_some_and(|names| names.is_empty() || names.contains(&w.name)) {
                lent.push(u32::try_from(place).map_err(|_| "too many parameters".to_string())?);
            }
        }
        if f.lends.as_ref().map(|_| lent) != *lends {
            return Err("what its result is a part of".into());
        }
        // The result does not depend on what is needed: it is compared in the scope that it is written in.
        let mut services = core;
        let around = self.names.len();
        for (name, args) in &f.needs {
            if first {
                let ops = self.all.service(name).map_or(0, |(_, ops)| ops.len());
                self.inside.services.push(Given { name: name.clone(), levels: vec![None; ops], types: args });
            } else {
                self.need(name, args, &mut services)?;
            }
        }
        if services.next().is_some() {
            return Err("it has a parameter that is not in the file".into());
        }
        let hidden = self.names.split_off(around);
        let same = match &f.ret {
            Some(e) => self.same(e, ret),
            None => f.is_proc && is_global(ret, nothing),
        };
        self.names.extend(hidden);
        if same {
            Ok(())
        } else {
            Err("its result".into())
        }
    }

    /// The parameters for the operations of the service `name`, given `args`.
    fn need<'c>(&mut self, name: &str, args: &'p [Expr<'s>], core: &mut impl Iterator<Item = &'c Param>) -> Said {
        let bad = || Err(format!("what it needs of `{name}`"));
        let all = self.all;
        let Some((params, ops)) = all.service(name) else { return bad() };
        if params.len() != args.len() {
            return bad();
        }
        let mut levels = Vec::new();
        for op in ops {
            let Some(c) = core.next() else { return bad() };
            let around = self.names.len();
            for (p, a) in params.iter().zip(args) {
                self.names.push((p.name, Means::Given(a, around)));
            }
            let same = c.mult == Mult::Many && self.operation(op, &c.ty);
            self.names.truncate(around);
            if !same {
                return bad();
            }
            levels.push(Some(self.depth));
            self.bind("_", Some(&c.ty));
        }
        self.inside.services.push(Given { name: name.to_string(), levels, types: args });
        Ok(())
    }

    /// Whether `t` is the type of the operation `op`: a proc type, with a `Unit` when it has no parameter.
    fn operation(&mut self, op: &'p Operation<'s>, t: &TermRef) -> bool {
        if !op.params.is_empty() {
            return self.arrows(&op.params, t, &mut |l, t| l.proc_result(op.ret.as_ref(), t));
        }
        let Term::Pi { mult: Mult::Many, dom, cod, .. } = &**t else { return false };
        if !is_global(dom, UNIT) {
            return false;
        }
        self.bind("_", None);
        let same = self.proc_result(op.ret.as_ref(), cod);
        self.unbind(1);
        same
    }

    /// The proc with the name of the service, which has a parameter for each operation (5.10).
    fn service(&mut self, f: &FnDecl, params: &'p [Written<'s>], ops: &'p [Operation<'s>]) -> Said {
        let Some((first, rest)) = f.params.split_at_checked(params.len()) else { return Err("its parameters".into()) };
        self.ghosts(params, first)?;
        if rest.len() != ops.len() || f.kind != FnKind::Proc || !is_global(&f.ret, UNIT) {
            return Err("its operations".into());
        }
        for (op, c) in ops.iter().zip(rest) {
            if c.mult != Mult::Many || !self.operation(op, &c.ty) {
                return Err(format!("the operation `{}`", op.name));
            }
            self.bind("_", Some(&c.ty));
        }
        Ok(())
    }

    /// The parameters of a service, which are all ghost.
    fn ghosts(&mut self, written: &'p [Written<'s>], core: &[Param]) -> Said {
        for (w, c) in written.iter().zip(core) {
            if c.mult != Mult::Ghost || !self.same(&w.ty, &c.ty) {
                return Err(format!("the parameter `{}`", w.name));
            }
            self.bind(w.name, Some(&c.ty));
        }
        Ok(())
    }

    /// The proc `S.op`: it has the parameters and the result of the operation and calls what is after its `=`.
    fn real(&mut self, f: &FnDecl, of: &str, op: &str) -> Said {
        let bad = || Err(format!("the real operation `{op}`"));
        let all = self.all;
        let Some((params, ops)) = all.service(of) else { return bad() };
        let Some(op) = ops.iter().find(|o| o.name == op) else { return bad() };
        let Some((first, own)) = f.params.split_at_checked(params.len()) else { return bad() };
        self.ghosts(params, first)?;
        self.params(&op.params, own)?;
        let ret = match &op.ret {
            Some(e) => self.same(e, &f.ret),
            None => is_global(&f.ret, UNIT),
        };
        let (head, args) = spine(&f.body);
        let passed = args.iter().rev().zip(0..).take(own.len()).all(|(a, i)| {
            matches!(&**a, Term::Var { idx, .. } if *idx == i) || (own[own.len() - 1 - i as usize].mult == Mult::Ghost && found(a))
        });
        if ret && passed && f.kind == FnKind::Proc && op.real.as_ref().is_some_and(|r| is_global(&head, r)) {
            Ok(())
        } else {
            bad()
        }
    }

    fn function(&mut self, f: &FnDecl, s: &'p Statement<'s>) -> Said {
        let w = match &s.says {
            Says::Function(w) => w,
            Says::Service { params, ops } => return self.service(f, params, ops),
            Says::Constant { ty, value, listed } => return self.constant(f, ty, value, !listed),
            _ => return Err("the kind of the declaration".into()),
        };
        if f.constant
            || w.is_proc != (f.kind == FnKind::Proc)
            || w.export != f.export
            || w.compile != f.compile
            || w.link != read::Link::Body
        {
            return Err("the kind of the declaration".into());
        }
        let started = w.export || s.name == "main" || (s.name.starts_with("test.") && w.params.is_empty());
        // `proc main() { .. }` ends with the status 0.
        let nothing = if s.name == "main" { I64 } else { UNIT };
        self.signature(w, &f.params, (&f.ret, &f.lends), started && w.is_proc, nothing)?;
        // What the kernel found out about one that says nothing was checked with its body.
        if w.ends != Ends::Unsaid && w.ends != f.ends {
            return Err("whether it ends".into());
        }
        self.measure(w.decreases.as_ref(), f)
    }

    /// Compares the body of `f`, after its parameters. One without a text was compared with the statement, or is noted.
    fn body_of(&mut self, f: &FnDecl, s: &Statement<'s>, body: Option<&'p Body<'s>>) -> Result<(), Wrong> {
        let Some(body) = body else {
            if !f.constant && !self.is_made_body(f, s) {
                let names: Vec<String> = f.params.iter().map(|p| p.name.to_string()).collect();
                let msg = format!(
                    "the checked body of `{}` is not the one that the file stands for: what was checked is `{}`",
                    f.name,
                    print(&f.body, &names, 60)
                );
                return Err(Wrong::Body(fault(E_STATEMENT, s.span, msg)));
            }
            return Ok(());
        };
        let e = match &body.read {
            Ok(e) => e,
            Err(u) => {
                self.unsure.push(format!("its body, which has {}", u.what));
                return Ok(());
            }
        };
        if self.body((e, body.text), &f.body, f.kind == FnKind::Proc || !self.is_type_of_nothing(&f.ret)) {
            return Ok(());
        }
        let (mut span, mut written, mut checked) = (s.span, String::new(), String::new());
        if let Some(d) = &self.inside.furthest {
            let n = |x: usize| u32::try_from(x).unwrap_or(u32::MAX);
            if !s.derived {
                span = Span { file: s.span.file, start: n(d.at), end: n(d.end) };
            }
            (written, checked) = (d.written(&body.text), d.checked.clone());
        }
        let msg = format!(
            "the checked body of `{}` does not do what the file says: the file says `{written}`, and what was checked is `{checked}`",
            f.name
        );
        Err(Wrong::Body(fault(E_STATEMENT, span, msg)))
    }

    /// Whether `written` is the measure of `f`.
    pub(crate) fn measure(&mut self, written: Option<&'p Expr<'s>>, f: &FnDecl) -> Said {
        match (written, &f.decreases) {
            (None, None) => Ok(()),
            (Some(w), Some(c)) if self.same(w, c) => Ok(()),
            // `auto` can find what gets smaller in a lemma that it proves by induction (8.3). It says only why the lemma ends.
            (None, Some(_)) if f.kind == FnKind::Total && matches!(*f.ret, Term::Eq { .. }) => Ok(()),
            _ => Err("its measure".into()),
        }
    }

    /// Its value is compared, too, because proofs know it.
    fn constant(&mut self, f: &FnDecl, ty: &'p Expr<'s>, value: &'p Expr<'s>, unfolds: bool) -> Said {
        if !f.constant || f.kind != FnKind::Total || f.export || f.compile || !f.params.is_empty() {
            return Err("the kind of the declaration".into());
        }
        if !self.same(ty, &f.ret) {
            return Err("its type".into());
        }
        // The compiler computes it, and then its sums do what the file says (5.13).
        self.inside.runs = true;
        let same = match value {
            Expr::List(elements) => self.table(elements, &f.body)?,
            e => self.same(e, &f.body),
        };
        self.inside.runs = false;
        if !same {
            return Err("its value".into());
        }
        // One with a list in it does not unfold by itself (8.1): it has a measure, as a function that calls itself.
        match &f.decreases {
            None if unfolds => Ok(()),
            Some(n) if !unfolds && matches!(**n, Term::Int { value: 0, .. }) => Ok(()),
            _ => Err("whether it unfolds".into()),
        }
    }

    /// Whether `t` is the table of `elements`: calls of `vec.table_one` and of those for more at once with all of them, put
    /// together by `vec.table_join` in their order. An array is one of `vec.table_array` with that.
    fn table(&mut self, elements: &'p [Expr<'s>], t: &TermRef) -> Result<bool, String> {
        let mut written = elements.iter().enumerate();
        let mut rest = vec![t.clone()];
        while let Some(t) = rest.pop() {
            let (head, args) = spine(&t);
            let Term::Global { name, .. } = &*head else { return Ok(false) };
            match (&**name, args.as_slice()) {
                ("vec.table_none", [_]) => {}
                ("vec.table_array", [_, _, list, facts @ ..]) if facts.iter().all(|f| self.proved(f)) => rest.push(list.clone()),
                ("vec.table_one" | "vec.table_2" | "vec.table_3" | "vec.table_4" | "vec.table_8" | "vec.table_64", [_, some @ ..]) => {
                    for x in some {
                        let Some((i, e)) = written.next() else { return Err(format!("it has more than {} elements", elements.len())) };
                        // Each is a statement of its own for what is counted.
                        self.looked = 0;
                        if !self.same(e, x) {
                            return Err(format!("the element {i}"));
                        }
                    }
                }
                ("vec.table_join", [_, _, _, v, w, facts @ ..]) if facts.iter().all(|f| self.proved(f)) => {
                    rest.push(w.clone());
                    rest.push(v.clone());
                }
                _ => return Ok(false),
            }
        }
        Ok(written.next().is_none())
    }

    fn data(&mut self, d: &DataDecl, s: &'p Statement<'s>) -> Said {
        let Says::Data { params, sort, ctors, .. } = &s.says else { return Err("the kind of the declaration".into()) };
        if !same_sort(*sort, d.sort) {
            return Err("its sort".into());
        }
        self.params(params, &d.params)?;
        if ctors.len() != d.ctors.len() {
            return Err("its constructors".into());
        }
        for ((name, fields), c) in ctors.iter().zip(&d.ctors) {
            if *name != &*c.name {
                return Err(format!("the constructor `{name}`"));
            }
            let depth = self.depth;
            self.params(fields, &c.fields).map_err(|e| format!("{e} of the constructor `{name}`"))?;
            self.unbind(self.depth - depth);
        }
        Ok(())
    }

    // ----- expressions --------------------------------------------------------------

    /// Whether `t` is what `e` stands for. What the text does not show is looked through: the variables of short forms (3.7),
    /// and the change from a refinement type to the type under it and back (5.11). Where it has to be follows from the types,
    /// which the second checker has compared.
    pub(crate) fn same(&mut self, e: &'p Expr<'s>, t: &TermRef) -> bool {
        let same = match e {
            Expr::Let { .. } => self.statement(e, |l| l.same_there(e, t)),
            Expr::Runs(r) if matches!(**r, Runs::Par(..) | Runs::Spawn(..)) => self.statement(e, |l| l.same_there(e, t)),
            _ => self.same_there(e, t),
        };
        if !same && self.inside.on {
            self.differs(e, t);
        }
        same
    }

    fn same_there(&mut self, e: &'p Expr<'s>, t: &TermRef) -> bool {
        if self.looked >= MOST_LOOKED {
            return true;
        }
        if self.inside.on {
            if let Some(same) = self.bound_by_passing(e, t) {
                return same;
            }
            // The variable that a match looks at is its value, which was found where the match begins.
            if let Expr::Name(path) = e {
                let inner = self.refined(t);
                if let ([name], Some(_)) = (path.as_slice(), self.made_up_variable(inner.as_ref().unwrap_or(t))) {
                    if let Some(Means::Whole(w)) = self.variable(name) {
                        self.passed += u32::from(inner.is_some());
                        return self.is_whole(&w, t);
                    }
                }
            }
        }
        if !matches!(e, Expr::Let { name: "proof", .. }) && self.is_law(e, t) {
            return true;
        }
        if let Term::Let { name, val, ty, mult, .. } = &**t {
            // What the language adds for a proof is not computed, but for the test of a sum (5.13).
            let is_proof = *mult != Mult::Ghost && !self.is_test(val) && ty.as_ref().is_some_and(|ty| self.is_type_of_proof(ty));
            // Those of a `par let` have such a name, too, when a `?` stands behind them.
            let is_par = matches!(&**t, Term::Let { run: Run::WithNext, .. });
            if !is_par && !(self.inside.on && is_proof) && self.is_made(name, val, e) || self.is_found_fact(e, t) {
                return self.under_made_up(t, &mut |l, body| l.same(e, body));
            }
        }
        if self.is_passing(e, t) {
            return self.passing(t, &mut |l, t| l.same(e, t));
        }
        if self.inside.end == End::Round {
            return self.same_here(e, t);
        }
        if let Some(level) = self.made_up_variable(t) {
            if let Some((.., is_wide, is_passed)) = self.equal.iter().find(|(l, of, ..)| *l == level && std::ptr::eq(*of, e)) {
                self.passed += u32::from(*is_passed);
                self.wide += u32::from(*is_wide);
                return true;
            }
            let (wide, passed) = (self.wide, self.passed);
            self.looks();
            // In a body the type of the variable is that of its value, which nothing around it has changed.
            self.passed = if self.inside.on { passed } else { self.passed };
            let same = matches!(e, Expr::Runs(r) if self.tried_there(r, t)) || self.meets_value(level, |l, val| l.same(e, val));
            if same {
                self.equal.push((level, e, self.wide != wide, self.passed != passed));
            }
            return same;
        }
        if let Some((ctor, value, proof)) = self.refining(t) {
            // The call can be written, too.
            let written = matches!(e, Expr::Call(f, _) if matches!(&**f, Expr::Name(p) if *p.join(".") == *ctor));
            if written && self.same_here(e, t) {
                return true;
            }
            self.looks();
            return self.proved(&proof) && {
                self.wrapped = Some((value.clone(), true));
                self.same(e, &value)
            };
        }
        let is_field = matches!(e, Expr::Name(p) if p.last() == Some(&REFINED_VALUE)) || matches!(e, Expr::Field(_, REFINED_VALUE));
        self.through(t, is_field, &mut |l, t| l.same_here(e, t))
    }

    /// Whether `t` is the number `n`. One of another type than `i64` is counted: where the text leaves out a type that depends on it, the text
    /// alone means the `i64`.
    fn literal(&mut self, t: &TermRef, n: i64) -> bool {
        let is = is_literal(t, n);
        if is && !matches!(**t, Term::Int { .. }) {
            self.wide += 1;
            self.passed += 1;
        }
        is
    }

    /// Whether `t` is the number `x` as an `f64` or an `f32`. The second is counted as in [`Self::literal`].
    fn float(&mut self, t: &TermRef, x: f64) -> bool {
        let of = float_of(t, x);
        self.wide += u32::from(of == Some(true));
        self.passed += u32::from(of == Some(true));
        of.is_some()
    }

    /// Counts a form that is looked through. After too many the rest is reported.
    fn looks(&mut self) -> bool {
        self.looked += 1;
        self.passed += 1;
        if self.looked == MOST_LOOKED {
            self.unsure.push("a statement with too many forms that stand for others".into());
        }
        true
    }

    /// The level of the variable `t`, if a short form has made it up.
    pub(crate) fn made_up_variable(&self, t: &Term) -> Option<usize> {
        let Term::Var { idx, .. } = t else { return None };
        self.depth.checked_sub(*idx as usize + 1).filter(|level| self.invented.contains(level))
    }

    /// Whether `of` accepts `t`, or what `t` reads through a refinement or a variable that is made up. `is_field` says that
    /// the text ends with `.self`, which can be the reading itself.
    fn through(&mut self, t: &TermRef, is_field: bool, of: &mut dyn FnMut(&mut Self, &TermRef) -> bool) -> bool {
        if self.looked >= MOST_LOOKED {
            return true;
        }
        if matches!(&**t, Term::Let { name, run: Run::Here, .. } if name.starts_with('%')) {
            return self.under_made_up(t, &mut |l, body| l.through(body, is_field, of));
        }
        let level = self.made_up_variable(t);
        let next = match level {
            Some(level) => self.value_of(level),
            None => self.refined(t),
        };
        let Some(next) = next else { return of(self, t) };
        let (passed, wrapped) = (self.passed, self.wrapped_at(t));
        self.looks();
        // As in [`Self::same_there`].
        let is_variable = self.inside.on && level.is_some();
        self.passed = if is_variable { passed } else { self.passed };
        (is_field && of(self, t)) || {
            let around = |next: &TermRef| if is_variable { wrapped.map(|into| (next.clone(), into)) } else { Some((next.clone(), false)) };
            self.wrapped = around(&next);
            match level {
                Some(level) => self.meets_value(level, |l, next| {
                    l.wrapped = around(next);
                    l.through(next, is_field, of)
                }),
                None => self.through(&next, is_field, of),
            }
        }
    }

    /// Whether `of` accepts the body of `t`, a `let` that a short form has made up.
    pub(crate) fn under_made_up(&mut self, t: &TermRef, of: &mut dyn FnMut(&mut Self, &TermRef) -> bool) -> bool {
        // Only a `par let` and a `spawn` of the text run beside something.
        let Term::Let { mult, ty, val, body, run: Run::Here, .. } = &**t else { return false };
        let is_proof = ty.as_ref().is_some_and(|ty| self.is_type_of_proof(ty));
        let level = self.depth;
        self.bind("_", ty.as_ref());
        self.values[level] = Some(val.clone());
        self.invented.push(level);
        let same = self.with_made(level, (*mult, is_proof, val), |l| of(l, body));
        self.invented.retain(|l| *l != level);
        self.equal.retain(|(of, ..)| *of != level);
        self.unbind(1);
        same
    }

    /// The value of the variable at `level`, in the scope as it is.
    pub(crate) fn value_of(&self, level: usize) -> Option<TermRef> {
        let core = self.all.known.try_borrow().ok()?;
        let by = u32::try_from(self.depth - level).ok()?;
        Machine::new(&core.globals, FUEL, Span::NONE).shift(self.values[level].as_ref()?, by).ok()
    }

    /// The refinement type with this name.
    pub(crate) fn refinement(&self, name: &str) -> Option<&'d DataDecl> {
        match (self.declared)(name) {
            Some(Decl::Data(d)) if *d.name == *name && is_refinement(d) => Some(d),
            _ => None,
        }
    }

    /// The value and the proof in a call of the constructor of a refinement type, and its name.
    pub(crate) fn refining(&self, t: &TermRef) -> Option<(Name, TermRef, TermRef)> {
        let Term::App { .. } = &**t else { return None };
        let Term::Global { name, .. } = head_of(t) else { return None };
        let d = self.refinement(name.strip_suffix(REFINED)?.strip_suffix('.')?)?;
        let args = spine(t).1;
        match args.get(d.params.len()..)? {
            [value, proof] => Some((name.clone(), value.clone(), proof.clone())),
            _ => None,
        }
    }

    /// `m` in `m.self`, for a `m` of a refinement type.
    pub(crate) fn refined(&self, t: &TermRef) -> Option<TermRef> {
        let Term::Match { scrut, scrut_ty: Some(ty), eq_name: None, arms, .. } = &**t else { return None };
        let [arm] = arms.as_slice() else { return None };
        let (Term::Global { name, .. }, Term::Var { idx: 1, .. }) = (head_of(ty), &*arm.body) else { return None };
        (*arm.ctor == *REFINED && arm.binders.len() == 2 && self.refinement(name).is_some()).then(|| scrut.clone())
    }

    fn same_here(&mut self, e: &'p Expr<'s>, t: &TermRef) -> bool {
        let end = std::mem::take(&mut self.inside.end);
        if end == End::Round && !matches!(e, Expr::Let { .. } | Expr::If { .. } | Expr::Match { .. }) {
            let goes_on = |r: &Runs| matches!(r, Runs::Par(..) | Runs::Spawn(..));
            if !matches!(e, Expr::Runs(r) if goes_on(r)) {
                return self.at_round(e, t);
            }
        }
        // A condition where a type is expected (3.7).
        if let Term::Eq { ty, lhs, rhs, .. } = &**t {
            let written = matches!(e, Expr::Call(f, _) if matches!(&**f, Expr::Name(p) if p.as_slice() == [SPECIAL_EQ]));
            if !written {
                return is_global(ty, BOOL) && is_global(rhs, BOOL_TRUE) && self.same(e, lhs);
            }
        }
        match e {
            Expr::Name(path) => self.path(path, t),
            Expr::Int(n, _) => self.literal(t, *n),
            Expr::Float(x, _) => self.float(t, *x),
            Expr::Text(b, _) => matches!(&**t, Term::Str { bytes, .. } if bytes[..] == b[..]),
            Expr::Type(n) => matches!(&**t, Term::Type { level, .. } if level == n),
            Expr::Own => matches!(&**t, Term::Own { .. }),
            Expr::Auto => self.proved(t),
            Expr::Unit => is_global(t, UNIT_UNIT),
            Expr::List(elements) => self.table(elements, t).unwrap_or(false),
            Expr::Call(..) => self.call(e, t),
            // Only [`Self::call`] knows what the names are.
            Expr::Named(..) => false,
            Expr::Field(of, name) => self.field(t, name, |l, s| l.same(of, s)),
            Expr::At(a, i) => self.element(a, i, t),
            Expr::Two(op, a, b) => self.operator(op, a, b, t),
            Expr::Apart(e) => self.same(e, t),
            Expr::Within { value, lo, hi, closed } => self.within_range(value, (lo, hi, *closed), t),
            Expr::Among(value, bytes) => self.among(value, bytes, t),
            Expr::With(value, new) => self.changed(value, new, t),
            Expr::Not(a) => self.not(t, |l, s| l.same(a, s)),
            Expr::Minus(a) => match (&**a, &**t) {
                // `-(7)` is `0 - 7`.
                (Expr::Int(n, _), _) if self.literal(t, n.wrapping_neg()) => true,
                (Expr::Float(x, _), _) => self.float(t, -x),
                _ => sum(t, I64_SUB).is_some_and(|(z, b, how)| {
                    self.may_sum(how) && matches!(&**z, Term::Int { value: 0, .. }) && self.same(a, b) && self.is_tested(t, how)
                }),
            },
            Expr::Arrow(params, to) => self.arrows(params, t, &mut |l, t| l.same(to, t)),
            Expr::Proc(params, to) => self.arrows(params, t, &mut |l, t| l.proc_result(to.as_deref(), t)),
            Expr::Lambda(binders, body) => self.lambda(binders, body, t),
            Expr::Let { ghost, name, ty, val, body: _ } => {
                let Expr::Let { body, .. } = e else { return false };
                let Term::Let { mult, ty: ty2, val: val2, run: Run::Here, body: rest, .. } = &**t else { return false };
                let same_ty = match (ty, ty2) {
                    (Some(ty), Some(ty2)) => self.same_bound(ty, ty2, *mult, name),
                    // The type of the value, which the second checker has compared.
                    (None, _) => true,
                    (Some(_), None) => false,
                };
                let before = self.passed;
                if *ghost != (*mult == Mult::Ghost) || !same_ty || !self.computed_if(!ghost, |l| l.same(val, val2)) {
                    return false;
                }
                // The variable has the type that the text of its value shows, and what is called with it depends on that.
                if let (None, Some(ty2), true) = (ty, ty2, self.passed != before && *name != "_") {
                    let answer = self.has_type(val, val2, ty2);
                    if !self.is_noted(answer, || format!("the type of `{name}`, which is computed")) {
                        return false;
                    }
                }
                if self.inside.on {
                    return self.settled() && self.then(name, ty2.as_ref(), val2, body, rest, end);
                }
                self.ends(e, t, &mut |l, body, t| l.same(body, t))
            }
            Expr::If { cond, .. } => {
                let Some((scrut, ..)) = two_arms(t) else { return false };
                self.same(cond, scrut) && self.ends(e, t, &mut |l, e, t| l.same_at(e, t, end))
            }
            Expr::Match { on, with, arms, .. } if self.is_tree(arms, t) => {
                self.tree((on, *with), arms, t, &mut |l, e, t| l.same_at(e, t, end))
            }
            Expr::Match { on, returns, arms, .. } => {
                self.scrutinee(on, returns.as_ref(), arms, t) && self.ends(e, t, &mut |l, e, t| l.same_at(e, t, end))
            }
            Expr::Runs(form) => self.runs(form, t, end),
        }
    }

    fn same_at(&mut self, e: &'p Expr<'s>, t: &TermRef, end: End) -> bool {
        self.inside.end = end;
        self.same(e, t)
    }

    /// Whether `of` accepts each end of `e`, an `if`, a `match` or a `let`: its arms or its body, in the scope that they have.
    pub(crate) fn ends(&mut self, e: &'p Expr<'s>, t: &TermRef, of: &mut dyn FnMut(&mut Self, &'p Expr<'s>, &TermRef) -> bool) -> bool {
        // What is around the whole is around each end.
        let wrapped = self.wrapped_at(t);
        let of = &mut |l: &mut Self, e: &'p Expr<'s>, t: &TermRef| {
            l.wrapped = wrapped.map(|into| (t.clone(), into));
            l.branch(|l| of(l, e, t))
        };
        match (e, &**t) {
            (Expr::If { with, yes, no, .. }, _) => {
                let Some((_, equation, of_true, of_false)) = two_arms(t) else { return false };
                self.under_equation(equation, *with, |l| of(l, yes, of_true))
                    && self.under_equation(equation, *with, |l| of(l, no, of_false))
            }
            (Expr::Match { on, with, arms, .. }, _) if self.is_tree(arms, t) => self.tree((on, *with), arms, t, of),
            (Expr::Match { on, with, arms, .. }, _) => self.cases(on, *with, arms, t, of),
            (Expr::Let { name, body, .. }, Term::Let { ty, val, body: core, .. }) => {
                self.bind(name, ty.as_ref());
                *self.values.last_mut().expect("just bound") = Some(val.clone());
                let same = of(self, body, core);
                self.unbind(1);
                same
            }
            _ => false,
        }
    }

    /// Whether `t` was just taken out of a change into a refinement or out of it.
    fn wrapped_at(&self, t: &TermRef) -> Option<bool> {
        self.wrapped.as_ref().filter(|(of, _)| Rc::ptr_eq(of, t)).map(|(_, into)| *into)
    }

    /// What `path`, which has more than one part, means (3.5): an earlier declaration that is no constant comes first, then a variable,
    /// then a constant with a part of the name, then one with all of it. Another meaning is there if this depends on what the file
    /// imports, which is not read here.
    pub(crate) fn means(&self, path: &[&str]) -> (Path<'p, 's>, Option<Path<'p, 's>>) {
        let name = path.join(".");
        let variable = self.variable(path[0]).map(|m| match m {
            Means::Variable(level) => Path::Variable(level),
            Means::Given(e, scope) => Path::Given(e, scope),
            Means::Whole(w) => Path::Whole(w),
            Means::Barrier => Path::Global,
        });
        // The name of the first `n` parts.
        let first = |n: usize| &name[..path[..n].iter().map(|p| p.len() + 1).sum::<usize>() - 1];
        let part = || (1..path.len()).rev().find(|n| self.is_constant(first(*n)));
        if self.is_constant(&name) {
            return match (variable, part()) {
                (Some(v), _) => (v, None),
                (None, Some(n)) => match self.is_seen(first(n)) {
                    Some(true) => (Path::Constant(n), None),
                    Some(false) => (Path::Global, None),
                    None => (Path::Constant(n), Some(Path::Global)),
                },
                (None, None) => (Path::Global, None),
            };
        }
        let fields = variable.or_else(|| part().map(Path::Constant));
        let is_builtin = BUILTINS.iter().any(|(b, _)| *b == name);
        if !is_builtin && ((self.declared)(&name).is_none() || self.is_later(&name)) {
            return (fields.unwrap_or(Path::Global), None);
        }
        // A name of one part is that of the variable in front of any declaration.
        let [_, field, ..] = path else { return (fields.unwrap_or(Path::Global), None) };
        // A constant has the field, or nothing has that name.
        let other = fields.filter(|v| !matches!(v, Path::Variable(level) if !self.has_field(*level, field)));
        match other {
            Some(other) if !is_builtin => match self.is_seen(&name) {
                Some(true) => (Path::Global, None),
                Some(false) => (other, None),
                None => (Path::Global, Some(other)),
            },
            _ => (Path::Global, None),
        }
    }

    /// What the innermost variable with this name is.
    pub(crate) fn variable(&self, name: &str) -> Option<Means<'p, 's>> {
        let mut near = self.names.iter().rev().take_while(|(_, m)| !matches!(m, Means::Barrier));
        near.find(|(n, _)| *n == name && *n != "_").map(|(_, m)| m.clone())
    }

    /// Whether `name` alone means nothing yet.
    pub(crate) fn is_new(&self, name: &str) -> bool {
        self.variable(name).is_none() && (self.all.find(name).is_none() || self.is_seen(name) == Some(false))
    }

    fn is_constant(&self, name: &str) -> bool {
        matches!((self.declared)(name), Some(Decl::Fn(f)) if f.constant && *f.name == *name)
    }

    /// Whether the declaration `name` is in the file of this statement or one that it imports, if that is known.
    fn is_seen(&self, name: &str) -> Option<bool> {
        let (at, here) = (self.declares(name)?.span.file, self.of.span.file);
        if at == here {
            return Some(true);
        }
        Some(self.all.imports.get(&here)?.contains(&at))
    }

    /// Whether the function `name` stands before this one, in its file or in one that this imports, so that it was known here for certain.
    pub(crate) fn is_before(&self, name: &str) -> bool {
        self.is_seen(name) != Some(false) && !self.is_later(name)
    }

    /// The statement that declares `name`, which can be a constructor.
    fn declares(&self, name: &str) -> Option<&'p Statement<'s>> {
        self.all.find(name).or_else(|| self.all.find(name.rsplit_once('.')?.0))
    }

    /// Whether the file declares `name` and has not yet where this statement stands. Of itself, a declaration can mention only the type
    /// that it is. All that is written for the words of one `derive` is at that place, and there only its own name is new.
    fn is_later(&self, name: &str) -> bool {
        let Some(s) = self.declares(name) else { return false };
        // In a body the function itself and those of its group are known.
        let is_known = s.name == self.of.name || s.group.is_some() && s.group == self.of.group && s.derived == self.of.derived;
        if self.inside.on && is_known && s.span.file == self.of.span.file {
            return false;
        }
        if s.name == self.of.name {
            return s.name != name || !matches!(s.says, Says::Data { .. });
        }
        // The signatures of a group are read with what is declared before it.
        let together =
            s.group.is_some() && s.group == self.of.group && s.derived == self.of.derived && (!s.derived || s.span == self.of.span);
        s.span.file == self.of.span.file && (together || s.span.start > self.of.span.start && !(s.derived && self.of.derived))
    }

    fn path(&mut self, path: &'p [&'s str], t: &TermRef) -> bool {
        // A function that is passed on is one that calls it with its arguments (5.5).
        if self.inside.on && matches!(**t, Term::Lam { .. }) {
            if let Some(f) = self.passed_on(t) {
                return self.path(path, &f);
            }
        }
        if let (true, [.., op]) = (self.inside.on, path) {
            if let Some(level) = self.operation_level(&path[..path.len() - 1], op) {
                return match level {
                    Some(level) => matches!(&**t, Term::Var { idx, .. } if *idx as usize + level + 1 == self.depth),
                    None => is_global(t, &path.join(".")),
                };
            }
        }
        if let [name] = path {
            return match self.variable(name) {
                Some(Means::Variable(level)) => self.fields(path, Base::Level(level), t),
                Some(Means::Given(e, scope)) => self.given(&[], (e, scope), t),
                Some(Means::Whole(w)) => self.is_whole(&w, t),
                Some(Means::Barrier) | None => {
                    is_global(t, if matches!(*name, "true" | "false") { bool_name(*name == "true") } else { name })
                }
            };
        }
        let (first, other) = self.means(path);
        let Some(other) = other else { return self.meant(first, path, t) };
        let same = self.meant(first, path, t) || self.meant(other, path, t);
        if same {
            self.unsure.push(format!("whether `{}` is a field", path.join(".")));
        }
        same
    }

    /// The fields `path` of the value `w`.
    fn whole_fields(&mut self, path: &'p [&'s str], w: &Whole<'p, 's>, t: &TermRef) -> bool {
        let Some((last, before)) = path.split_last() else { return self.is_whole(w, t) };
        self.field(t, last, |l, s| l.through(s, before.last() == Some(&REFINED_VALUE), &mut |l, s| l.whole_fields(before, w, s)))
    }

    fn meant(&mut self, what: Path<'p, 's>, path: &'p [&'s str], t: &TermRef) -> bool {
        match what {
            Path::Global => is_global(t, &path.join(".")),
            Path::Variable(level) => self.fields(path, Base::Level(level), t),
            Path::Given(e, scope) => self.given(&path[1..], (e, scope), t),
            Path::Whole(w) => self.whole_fields(&path[1..], &w, t),
            Path::Constant(n) => self.fields(&path[n - 1..], Base::Constant(&path[..n].join(".")), t),
        }
    }

    /// The fields after the first of `path` of the variable or constant `base`.
    fn fields(&mut self, path: &'p [&'s str], base: Base, t: &TermRef) -> bool {
        match path {
            [_] => match base {
                Base::Level(level) => matches!(&**t, Term::Var { idx, .. } if *idx as usize + level + 1 == self.depth),
                Base::Constant(name) => is_global(t, name),
            },
            [before @ .., last] => {
                self.field(t, last, |l, s| l.through(s, before.last() == Some(&REFINED_VALUE), &mut |l, s| l.fields(before, base, s)))
            }
            [] => false,
        }
    }

    /// The fields `path` of the expression `e`, in which the first `scope` names are in scope.
    pub(crate) fn given(&mut self, path: &'p [&'s str], (e, scope): (&'p Expr<'s>, usize), t: &TermRef) -> bool {
        let Some((last, before)) = path.split_last() else {
            let hidden = self.names.split_off(scope);
            let same = self.same(e, t);
            self.names.extend(hidden);
            return same;
        };
        self.field(t, last, |l, s| {
            if before.is_empty() {
                return l.given(before, (e, scope), s);
            }
            l.through(s, before.last() == Some(&REFINED_VALUE), &mut |l, s| l.given(before, (e, scope), s))
        })
    }

    /// Whether the type of the variable at `level` has a field `name` (3.5), or the type that it refines.
    pub(crate) fn has_field(&self, level: usize, name: &str) -> bool {
        self.type_has_field(self.types.get(level).cloned().flatten(), name)
    }

    /// The same for the constant `of`.
    pub(crate) fn constant_has_field(&self, of: &str, name: &str) -> bool {
        matches!((self.declared)(of), Some(Decl::Fn(f)) if self.type_has_field(Some(f.ret.clone()), name))
    }

    fn type_has_field(&self, mut ty: Option<TermRef>, name: &str) -> bool {
        for _ in 0..MOST_LAYERS {
            let Some(of) = ty.take() else { return false };
            let (head, args) = spine(&of);
            let Term::Global { name: data, .. } = &*head else { return false };
            let Some(Decl::Data(d)) = (self.declared)(data) else { return false };
            let [c] = d.ctors.as_slice() else { return false };
            if d.name == *data && c.fields.iter().any(|f| &*f.name == name) {
                return true;
            }
            ty = self.refinement(data).and_then(|_| self.field_types(&args, c).into_iter().next().flatten());
        }
        false
    }

    /// The types of the fields of `c` in a value whose type has the arguments `args`, each under the fields before it.
    pub(crate) fn field_types(&self, args: &[TermRef], c: &CtorDecl) -> Vec<Option<TermRef>> {
        let Ok(core) = self.all.known.try_borrow() else { return vec![None; c.fields.len()] };
        let m = Machine::new(&core.globals, FUEL, Span::NONE);
        let of = |j: usize| {
            let n = u32::try_from(j).ok()?;
            let mut known = args.iter().map(|a| m.shift(a, n)).collect::<Result<Vec<_>, _>>().ok()?;
            known.extend((0..n).rev().map(var));
            m.rebind(&c.fields[j].ty, &known, 0).ok()
        };
        (0..c.fields.len()).map(of).collect()
    }

    /// Whether `t` reads the field `name` of what `of` accepts: a match with one arm that is this field (6.4).
    fn field(&mut self, t: &TermRef, name: &str, mut of: impl FnMut(&mut Self, &TermRef) -> bool) -> bool {
        if self.part(t, name, &mut of) {
            return true;
        }
        let Term::Match { scrut, scrut_ty: Some(ty), eq_name: None, arms, .. } = &**t else { return false };
        let ([arm], (head, _)) = (arms.as_slice(), spine(ty)) else { return false };
        let (Term::Var { idx, .. }, Term::Global { name: data, .. }) = (&*arm.body, &*head) else { return false };
        let Some(Decl::Data(d)) = (self.declared)(data) else { return false };
        let ctor = d.ctors.iter().find(|c| c.name == arm.ctor);
        let read = arm.binders.len().checked_sub(*idx as usize + 1).and_then(|i| ctor?.fields.get(i));
        read.is_some_and(|f| &*f.name == name) && of(self, scrut)
    }

    /// Whether `t` has an arrow for each of `params`, and `result` accepts what is behind them.
    pub(crate) fn arrows(&mut self, params: &'p [Written<'s>], t: &TermRef, result: &mut dyn FnMut(&mut Self, &TermRef) -> bool) -> bool {
        let Some((p, rest)) = params.split_first() else { return result(self, t) };
        let Term::Pi { mult, dom, cod, .. } = &**t else { return false };
        if !same_mult(p.mult, *mult) || !self.same(&p.ty, dom) {
            return false;
        }
        self.bind(p.name, Some(dom));
        let same = self.arrows(rest, cod, result);
        self.unbind(1);
        same
    }

    /// Whether `t` is the result `to` of a proc type (5.5).
    fn proc_result(&mut self, to: Option<&'p Expr<'s>>, t: &TermRef) -> bool {
        let Term::App { fun, arg, .. } = &**t else { return false };
        is_global(fun, PROC) && to.map_or_else(|| is_global(arg, UNIT), |e| self.same(e, arg))
    }

    fn lambda(&mut self, binders: &'p [Binder<'s>], body: &'p Expr<'s>, t: &TermRef) -> bool {
        let Some((b, rest)) = binders.split_first() else { return self.lambda_body(|l| l.same(body, t)) };
        let Term::Lam { mult, dom, body: inner, .. } = &**t else { return false };
        if !same_mult(b.mult, *mult) || !b.ty.as_ref().is_none_or(|ty| self.same_bound(ty, dom, *mult, b.name)) {
            return false;
        }
        self.bind(b.name, Some(dom));
        let same = self.lambda(rest, body, inner);
        self.unbind(1);
        same
    }

    // ----- calls --------------------------------------------------------------------

    fn call(&mut self, e: &'p Expr<'s>, t: &TermRef) -> bool {
        // `f(a)(b)` is one spine in the core term.
        let mut lists: Vec<&'p [Expr<'s>]> = Vec::new();
        let mut head = e;
        while let Expr::Call(f, args) = head {
            lists.push(args);
            head = f;
        }
        lists.reverse();
        let (names, given) = arguments(&lists);
        if let Expr::Name(path) = head {
            if let Some(special) = self.special(path, &given, t) {
                return special && names.is_empty();
            }
        }
        if let (Expr::Name(path), true) = (head, self.inside.on) {
            if let Some(same) = self.printed(path, &given, t).or_else(|| self.service_call(path, (&names, &given), t)) {
                return same;
            }
        }
        // With its types alone a function is passed on, as it is by its name (5.5).
        if let (Expr::Name(path), true, Term::Lam { .. }) = (head, self.inside.on, &**t) {
            let Some(f) = self.passed_on(t) else { return false };
            let ghosts = self.ghost_places(&path.join("."));
            return (0..given.len()).all(|i| !self.inside.runs || ghosts.get(i) == Some(&true)) && self.call(e, &f);
        }
        let wrapped = self.wrapped_at(t);
        let (core, args) = spine(t);
        // The result of a proc that is called again has a `let` of its own.
        if let ([.., last], Expr::Call(f, _), Some(_)) = (lists.as_slice(), e, self.made_up_variable(&core)) {
            if lists.len() > 1 && args.len() == last.len() {
                return self.same(f, &core) && last.iter().zip(&args).all(|(e, a)| self.same(e, a));
            }
        }
        if let Expr::Name(path) = head {
            if let Some(same) = self.member_call(path, (&names, &given), (&core, &args), wrapped, false) {
                return same;
            }
        }
        // A local variable, and what has no name, leaves nothing out and has no names for its arguments.
        let global = match head {
            Expr::Name(path) if path.len() == 1 => self.variable(path[0]).is_none().then(|| path[0].to_string()),
            Expr::Name(path) => match self.means(path) {
                (Path::Global, None) => Some(path.join(".")),
                (Path::Global, _) if is_global(&core, &path.join(".")) && self.path(path, &core) => Some(path.join(".")),
                _ => None,
            },
            _ => None,
        };
        let Some(name) = global else {
            if !names.is_empty() {
                return false;
            }
            let Some(n) = args.len().checked_sub(given.len()) else { return false };
            let mut f = t;
            for _ in 0..given.len() {
                let Term::App { fun, .. } = &**f else { return false };
                f = fun;
            }
            let ghosts = self.ghosts_of_variable(f);
            return self.same(head, f) && self.all_but(&ghosts, &given, &args[n..]);
        };
        if !is_global(&core, &name) {
            return false;
        }
        let Some(args) = self.without_services(&name, args) else { return false };
        // As it is written, or without what a call may leave out.
        if args.len() == given.len() {
            let ghosts = self.ghost_places(&name);
            return self.fit(&names, &name, 0) && self.all_but(&ghosts, &given, &args);
        }
        let all = args.clone();
        let Some(args) = self.without_members(&name, args) else { return false };
        let (first, facts) = self.left_out(&name, lists.len(), given.len());
        let left = if lists.len() == 1 { self.left_to_instances(&name, &given, &args) } else { None };
        let fits = args.len() == first + given.len() + facts;
        // With a type in front none of the first ones is left out.
        match left {
            Some(left) if !fits || first > left.first => {
                return self.by_instances(&name, &left, (&names, &given), (&args, wrapped));
            }
            None if !fits => return false,
            _ => {}
        }
        if !self.fit(&names, &name, first) || !self.first_by((&name, first, wrapped), (&given, &[]), &args) {
            return false;
        }
        let (rest, last) = args[first..].split_at(given.len());
        let (before, wide) = (self.passed, self.wide);
        let ghosts = self.ghost_places(&name);
        let same = self.last_facts(&name, last) && self.all_but(ghosts.get(first..).unwrap_or_default(), &given, rest);
        let is_through = self.passed != before || wrapped.is_some();
        same && (first == 0 || !is_through || self.left_out_types((&name, first, wrapped), &given, &all, self.wide != wide))
    }

    /// Whether `names`, each with its place among the written arguments, are those of the parameters of the declaration `name`
    /// after its first `first` ones (3.7).
    pub(crate) fn fit(&self, names: &[(usize, &str)], name: &str, first: usize) -> bool {
        if names.is_empty() {
            return true;
        }
        if let Some(own) = of_the_kernel(name) {
            return names.iter().all(|(i, n)| own.get(first + i) == Some(n));
        }
        if let Some((Made::Instance(full, _), _)) = self.all.made(name) {
            // The parameters of the type stand first.
            let own = &full.member.params;
            let of_type = self.of_the_type(name, own.len());
            let is = |i: usize, n: &str| (first + i).checked_sub(of_type).and_then(|i| own.get(i)).is_some_and(|p| p.name == n);
            return names.iter().all(|(i, n)| *n != "_" && is(*i, n));
        }
        let Some((params, ..)) = self.written(name) else { return false };
        names.iter().all(|(i, n)| *n != "_" && params.get(first + i).is_some_and(|p| p.name == *n))
    }

    /// The same for arguments of which `ghosts` says which ones are not computed.
    fn all_but(&mut self, ghosts: &[bool], written: &[&'p Expr<'s>], core: &[TermRef]) -> bool {
        written.len() == core.len()
            && written.iter().zip(core).enumerate().all(|(i, (e, t))| self.computed_if(ghosts.get(i) != Some(&true), |l| l.same(e, t)))
    }

    /// Whether each parameter that a call of `name` can give is ghost. Nothing where nothing is computed.
    pub(crate) fn ghost_places(&self, name: &str) -> Vec<bool> {
        if !self.inside.runs {
            return Vec::new();
        }
        let of = |params: &[Param]| params.iter().filter(|p| !is_hidden(&p.name)).map(|p| p.mult == Mult::Ghost).collect::<Vec<_>>();
        match (self.declared)(name) {
            Some(d @ (Decl::Fn(_) | Decl::Rec(_))) => d.fns().find(|f| &*f.name == name).map(|f| of(&f.params)).unwrap_or_default(),
            Some(Decl::Extern(e)) => of(&e.params),
            Some(Decl::Data(d)) if *d.name != *name => {
                let ctor = d.ctors.iter().find(|c| name.strip_prefix(&*d.name).and_then(|n| n.strip_prefix('.')) == Some(&*c.name));
                ctor.map(|c| vec![true; d.params.len()].into_iter().chain(of(&c.fields)).collect()).unwrap_or_default()
            }
            // Of a type nothing is computed.
            Some(Decl::Data(_) | Decl::TypeConst(_)) => vec![true; 64],
            _ => Vec::new(),
        }
    }

    fn all(&mut self, written: &[&'p Expr<'s>], core: &[TermRef]) -> bool {
        written.len() == core.len() && written.iter().zip(core).all(|(e, t)| self.same(e, t))
    }

    /// `Eq`, `refl` and `Eq.elim` (3.6).
    fn special(&mut self, path: &[&str], given: &[&'p Expr<'s>], t: &TermRef) -> Option<bool> {
        // In an instance the short name of a member comes first (5.14).
        if self.inside.on && path == ["refl"] && self.is_member(path) {
            return None;
        }
        // What `Eq.elim` gives can be a function, which is called at once.
        if let ([SPECIAL_EQ, "elim"], Some((first, more @ [_, ..]))) = (path, given.split_at_checked(6)) {
            let (head, args) = spine(t);
            return Some(args.len() == more.len() && self.special(path, first, &head) == Some(true) && self.all(more, &args));
        }
        let core: Vec<TermRef> = match (path, &**t) {
            ([SPECIAL_EQ], Term::Eq { ty, lhs, rhs, .. }) => vec![ty.clone(), lhs.clone(), rhs.clone()],
            (["refl"], Term::Refl { ty, val, .. }) => vec![ty.clone(), val.clone()],
            ([SPECIAL_EQ, "elim"], Term::EqElim { ty, lhs, rhs, motive, proof, base, .. }) => {
                [ty, lhs, rhs, motive, proof, base].map(|t| t.clone()).into()
            }
            ([SPECIAL_EQ] | ["refl"] | [SPECIAL_EQ, "elim"], _) => return Some(false),
            _ => return None,
        };
        // Only the last argument of `Eq.elim` is a value, and the rest is about types.
        let Some(((last, value), (rest, types))) = given.split_last().zip(core.split_last()).map(|((a, b), (c, d))| ((a, c), (b, d)))
        else {
            return Some(core.is_empty());
        };
        let is_value = matches!(&**t, Term::EqElim { .. });
        Some(self.computed_if(false, |l| l.all(rest, types)) && self.computed_if(is_value, |l| l.same(last, value)))
    }

    /// How many parameters the function `name` of an instance has in front of the `own` ones of the member.
    fn of_the_type(&self, name: &str, own: usize) -> usize {
        self.parameters(name).map_or(0, |n| self.written_places(name, n).len()).saturating_sub(own)
    }

    /// How many first arguments and how many facts a call of `name` leaves out that has `lists` lists of
    /// arguments, `given` arguments in all (3.6, 3.7).
    pub(crate) fn left_out(&self, name: &str, lists: usize, given: usize) -> (usize, usize) {
        if let Some(names) = of_the_kernel(name) {
            return (0, usize::from(names.len() == 3 && given == 2));
        }
        // The function of an instance is in no file. It has the parameters of the type first, which the values show, and then those of
        // the member.
        if let Some((Made::Instance(full, _), _)) = self.all.made(name) {
            let own = &full.member.params;
            let facts = own.iter().rev().take_while(|p| p.condition).count();
            let first = self.of_the_type(name, own.len());
            let left = own.len().checked_sub(given).filter(|left| lists == 1 && (*left == 0 || *left == facts));
            return left.map_or((0, 0), |facts| (first, facts));
        }
        let params = self.ghosts_of(name);
        let n = params.len();
        if lists != 1 || given >= n {
            return (0, 0);
        }
        let facts = self.facts_of(name);
        if n - facts <= given {
            return (0, n - given);
        }
        let first = self.follow(name, n, facts);
        if n - facts <= given + first && given + first <= n {
            return (first, n - first - given);
        }
        (0, 0)
    }

    /// How many of the last parameters of the declaration `name` are facts.
    pub(crate) fn facts_of(&self, name: &str) -> usize {
        self.ghosts_of(name).iter().rev().take_while(|fact| **fact).count()
    }

    /// `f`, if `name` is its lemma `f.unfold`, which no file has.
    fn unfolded<'n>(&self, name: &'n str) -> Option<&'n str> {
        name.strip_suffix(".unfold").filter(|_| !(self.declared)(name).is_some_and(|d| d.names().any(|n| **n == *name)))
    }

    /// For each parameter of the declaration `name`, whether it is ghost and of the type of a fact. Empty for a
    /// type, whose arguments are never left out.
    fn ghosts_of(&self, name: &str) -> Vec<bool> {
        // In the lemma every parameter is ghost (6.5).
        if let Some(of) = self.unfolded(name) {
            let f = (self.declared)(of).and_then(|d| d.fns().find(|f| *f.name == *of));
            return f.map(|f| f.params.iter().filter(|p| !is_hidden(&p.name)).map(|p| is_fact(&p.ty)).collect()).unwrap_or_default();
        }
        let of = |params: &[Param]| {
            params.iter().filter(|p| !is_hidden(&p.name)).map(|p| p.mult == Mult::Ghost && is_fact(&p.ty)).collect::<Vec<_>>()
        };
        match (self.declared)(name) {
            Some(d @ (Decl::Fn(_) | Decl::Rec(_))) => d.fns().find(|f| &*f.name == name).map(|f| of(&f.params)),
            Some(Decl::Extern(e)) => Some(of(&e.params)),
            Some(Decl::Data(d)) => {
                let bare = name.strip_prefix(&*d.name).and_then(|n| n.strip_prefix('.'));
                let ctor = d.ctors.iter().find(|c| bare == Some(&*c.name));
                ctor.map(|c| vec![false; d.params.len()].into_iter().chain(of(&c.fields)).collect())
            }
            Some(Decl::Axiom(a)) => {
                let (mut out, mut ty) = (Vec::new(), &a.ty);
                while let Term::Pi { mult, dom, cod, .. } = &**ty {
                    out.push(*mult == Mult::Ghost && is_fact(dom));
                    ty = cod;
                }
                Some(out)
            }
            _ => None,
        }
        .unwrap_or_default()
    }

    /// The number of first parameters that follow from the others (3.7), of the `n` of the declaration `name`, the
    /// last `facts` of which are facts. It is read from the text.
    pub(crate) fn follow(&self, name: &str, n: usize, facts: usize) -> usize {
        let Some((params, of_data, ret)) = self.written(name).filter(|(params, ..)| params.len() == n) else { return 0 };
        let written = &params[..n - facts];
        let shows = |ty: &Expr, i: usize| self.shows(ty, params[i].name);
        let types = written.iter().rposition(|p| matches!(p.ty, Expr::Type(_) | Expr::Own)).map_or(0, |i| i + 1);
        let is_lemma = self.unfolded(name).is_some();
        let follows = |m: usize| {
            (0..m).all(|i| {
                // Another parameter of the same name hides it from those behind that one.
                let next = params[i + 1..n - facts].iter().position(|p| p.name == params[i].name).map_or(n - facts, |k| i + 1 + k);
                let hidden = params[i].name == "_" || next < m;
                let ghost = i < of_data || is_lemma || params[i].mult == Mult::Ghost;
                let result = i < of_data || (next == n - facts && ret.is_some_and(|r| shows(r, i)));
                !hidden && ((ghost && result) || written[m..].iter().take((next + 1).saturating_sub(m)).any(|p| shows(&p.ty, i)))
            })
        };
        (types.max(1)..=written.len()).rev().find(|m| follows(*m)).unwrap_or(0)
    }

    /// The parameters of the declaration `name` as they are written, how many of the first are those of a data type, and
    /// the result.
    pub(crate) fn written(&self, name: &str) -> Option<(Vec<&'p Written<'s>>, usize, Option<&'p Expr<'s>>)> {
        let of = |s: &'p Statement<'s>| -> Option<(Vec<&'p Written<'s>>, usize, Option<&'p Expr<'s>>)> {
            match &s.says {
                Says::Function(f) => Some((self.asked(&f.params).0, 0, f.ret.as_ref())),
                Says::Procedure(f) => Some((f.params.iter().collect(), 0, None)),
                Says::Axiom(ty) => {
                    let (mut params, mut ty) = (Vec::new(), ty);
                    while let Expr::Arrow(more, to) = ty {
                        params.extend(more);
                        ty = to;
                    }
                    Some((params, 0, Some(ty)))
                }
                Says::Data { params, .. } | Says::BuiltinType { params, .. } => Some((params.iter().collect(), 0, None)),
                _ => None,
            }
        };
        if let Some(f) = self.unfolded(name) {
            return self.written(f);
        }
        let all = self.all;
        if let Some(s) = all.find(name) {
            return of(s).or_else(|| self.of_results(name));
        }
        if let Some((Made::Member(full) | Made::Default(full), _)) = all.made(name) {
            return Some((full.written(), 0, Some(&full.member.ret)));
        }
        self.of_results(name).or_else(|| self.of_results(name)).or_else(|| {
            let (data, ctor) = name.rsplit_once('.')?;
            let Says::Data { params, ctors, .. } = &all.find(data)?.says else { return None };
            let fields = &ctors.iter().find(|(c, _)| *c == ctor)?.1;
            Some((params.iter().chain(fields).collect(), params.len(), None))
        })
    }

    /// The same for the type of the results of an `extern "C" proc`, or its constructor.
    fn of_results(&self, name: &str) -> Option<(Vec<&'p Written<'s>>, usize, Option<&'p Expr<'s>>)> {
        let Some(Decl::Data(d)) = (self.declared)(name) else { return None };
        let all = self.all;
        let Says::Procedure(p) = all.says(all.source(&d.name))? else { return None };
        let of: Vec<_> = p.of_record(d)?.into_iter().map(|i| &p.params[i]).collect();
        let (n, fields) = (of.len(), if *d.name == *name { &[] } else { p.results.as_slice() });
        Some((of.into_iter().chain(fields.iter().map(|r| &r.param)).collect(), n, None))
    }

    /// Whether a value of the type `ty` shows the variable `name`.
    pub(crate) fn shows(&self, ty: &Expr, name: &str) -> bool {
        let arrows = |params: &[Written], to: Option<&Expr>| {
            for p in params {
                if self.shows(&p.ty, name) {
                    return true;
                }
                if p.name == name {
                    return false;
                }
            }
            to.is_some_and(|to| self.shows(to, name))
        };
        match ty {
            Expr::Name(path) => path.as_slice() == [name],
            Expr::Named(_, e) => self.shows(e, name),
            Expr::Call(f, args) => {
                let Expr::Name(path) = &**f else { return false };
                let head = path.join(".");
                (head == SPECIAL_EQ || self.shows_arguments(&head)) && args.iter().any(|a| self.shows(a, name))
            }
            Expr::Arrow(params, to) => arrows(params, Some(to)),
            Expr::Proc(params, to) => arrows(params, to.as_deref()),
            _ => false,
        }
    }

    /// Whether `t` is a proof, where the text has `auto` or nothing. `auto` can leave a term here that it found (8.3).
    pub(crate) fn proved(&mut self, t: &TermRef) -> bool {
        found(t)
            || match self.is_proof(t) {
                Answer::Same => true,
                Answer::Different => false,
                Answer::Unknown => {
                    self.unsure.push("whether a term that `auto` found is a proof".into());
                    true
                }
            }
    }

    /// Whether a value of the type `name(..)` shows the arguments: of a data type or a builtin type, and of a `fn` that is
    /// another name for a type which shows all its parameters.
    fn shows_arguments(&self, name: &str) -> bool {
        if matches!(self.all.find(name).map(|s| &s.says), Some(Says::Data { .. } | Says::BuiltinType { .. })) {
            return true;
        }
        // This says only what a call may leave out, and the arguments that were found for that are checked by their types.
        let Some(Decl::Fn(f)) = (self.declared)(name) else { return false };
        *f.name == *name
            && f.decreases.is_none()
            && matches!(*f.ret, Term::Type { .. } | Term::Own { .. })
            && matches!(*f.body, Term::App { .. })
            && (0..).zip(&f.params).all(|(i, _)| self.core_shows(&f.body, i))
    }

    /// Whether a value of the type `ty` shows the variable `idx`.
    fn core_shows(&self, ty: &TermRef, idx: u32) -> bool {
        match &**ty {
            Term::Var { idx: i, .. } => *i == idx,
            Term::Eq { ty, lhs, rhs, .. } => [ty, lhs, rhs].iter().any(|t| self.core_shows(t, idx)),
            Term::Pi { dom, cod, .. } => self.core_shows(dom, idx) || self.core_shows(cod, idx + 1),
            Term::App { .. } => {
                let (head, args) = spine(ty);
                let Term::Global { name, .. } = &*head else { return false };
                (&**name == PROC || self.shows_arguments(name)) && args.iter().any(|a| self.core_shows(a, idx))
            }
            _ => false,
        }
    }

    /// `a[i]` (3.7).
    fn element(&mut self, a: &'p Expr<'s>, i: &'p Expr<'s>, t: &TermRef) -> bool {
        let (head, args) = spine(t);
        let Term::Global { name, .. } = &*head else { return false };
        let Some(before) = self.element_of(name) else { return false };
        let [of, at, facts @ ..] = args.get(before..).unwrap_or_default() else { return false };
        self.same(a, of) && self.same(i, at) && facts.iter().all(|f| self.proved(f))
    }

    /// The call `member(a, b)` of an interface of the library, which an operator stands for (5.14). `turned` says that `b` is its first operand.
    /// `op` is the operator in the text.
    fn by_instance(&mut self, (op, member): (&str, [&str; 3]), a: &'p Expr<'s>, b: &'p Expr<'s>, turned: bool, t: &TermRef) -> bool {
        let (head, args) = spine(t);
        // Those of `Str` and `Bool` have names of their own.
        if let (["std", "Ord", "le"], Term::Global { name, .. }, [x, y]) = (member, &*head, args.as_slice()) {
            if [STD_LE_STR, STD_LE_BOOL].contains(&&**name) {
                return self.same(a, x) && self.same(b, y);
            }
        }
        if matches!(&*head, Term::Global { name, .. } if matches!(self.all.made(name), Some((Made::Instance(_, i), _)) if has_operators(&i.of)))
        {
            return false;
        }
        let wide = self.wide;
        // `a +% b` of a `u64` is `u64.add_wraps(a, b)`, and so is `a + b` in a package where sums wrap around. Elsewhere `a + b` is the
        // function of the instance, which ends the program (5.13).
        let of_sum = match (member, &*head) {
            (["std", "Add" | "Sub" | "Mul", f], Term::Global { name, .. }) => wide_sum(name, member[1], f),
            _ => None,
        };
        let has_to_wrap = op.ends_with('%') || self.inside.overflow == Overflow::Wrap;
        if of_sum.is_some_and(|wraps| wraps != has_to_wrap) {
            return false;
        }
        let same = match args.as_slice() {
            [x, y] if of_sum == Some(true) => self.same(a, x) && self.same(b, y),
            _ => self.member_call(&member, (&[], &[a, b]), (&head, &args), None, true) == Some(true),
        };
        let [.., x, y] = args.as_slice() else { return false };
        let compares = matches!(member, ["std", "Ord" | "Equal", _]);
        let (first, second) = if turned { ((b, y), (a, x)) } else { ((a, x), (b, y)) };
        same && (self.wide == wide || self.of_operands(first, second, compares))
    }

    /// The same with the operands in the other order. The one that stands first in the text runs first.
    fn turned_instance(&mut self, (op, member): (&str, [&str; 3]), a: &'p Expr<'s>, b: &'p Expr<'s>, t: &TermRef) -> bool {
        let (_, args) = spine(t);
        let [.., x, y] = args.as_slice() else { return false };
        self.in_order(&[(b, y), (a, x)], &mut |l| l.by_instance((op, member), a, b, true, t))
    }

    /// Whether the text of the two operands of an operator, with a literal of a `u64` or an `i128` in them, shows that type. The first one
    /// does. In a comparison one that begins with a number has the type of the other one (5.13). Where both do, one that is more than a number says it.
    fn of_operands(&mut self, first: (&'p Expr<'s>, &TermRef), second: (&'p Expr<'s>, &TermRef), compares: bool) -> bool {
        let turned = compares && begins_with_number(first.0) && (!begins_with_number(second.0) || is_number(first.0));
        let (first, core) = if turned { second } else { first };
        let answer = self.type_of(core).map_or(Answer::Unknown, |ty| self.is_operand(first, core, &ty));
        self.is_noted(answer, || "the type of an operator whose operands are computed".into())
    }

    // ----- operators ----------------------------------------------------------------

    pub(crate) fn operator(&mut self, op: &str, a: &'p Expr<'s>, b: &'p Expr<'s>, t: &TermRef) -> bool {
        let (name, swapped) = match op {
            "==" => return self.equality(a, b, t),
            "!=" => return self.not(t, |l, s| l.equality(a, b, s)),
            "!=." => return self.not(t, |l, s| l.operator("==.", a, b, s)),
            "&&" | "||" if self.inside.on => {
                let mut es = vec![Operand::Value(a)];
                let mut rest = b;
                while let Expr::Two(more, a, b) = rest {
                    if *more != op {
                        break;
                    }
                    es.push(Operand::Value(a));
                    rest = b;
                }
                // What stands in brackets is one operand.
                es.push(Operand::Value(rest));
                return self.chain(op == "&&", &es, t);
            }
            "&&" | "||" => {
                let Some((scrut, equation, yes, no)) = two_arms(t) else { return false };
                let (second, constant) = if op == "&&" { (yes, no) } else { (no, yes) };
                return self.same(a, scrut)
                    && is_global(constant, bool_name(op == "||"))
                    && self.under_equation(equation, None, |l| l.same(b, second));
            }
            _ => match operator(op) {
                Some(function) => function,
                None => return false,
            },
        };
        if matches!(op, "+" | "-" | "*") {
            if let Some((x, y, how)) = sum(t, name) {
                // The test of a sum stands behind what its operands do.
                return self.may_sum(how) && self.same(a, x) && self.same(b, y) && self.is_tested(t, how);
            }
        } else if let Some((x, y)) = operands(t, name) {
            let (x, y) = if swapped { (y, x) } else { (x, y) };
            return self.same(a, x) && self.same(b, y);
        }
        if let Some((x, y)) = single(name).and_then(|name| operands(t, name)) {
            return self.of_singles(if swapped { (b, a) } else { (a, b) }, (x, y));
        }
        const LE: [&str; 3] = ["std", "Ord", "le"];
        match op {
            // `+%` of a type with an instance of its own is its `+`, except for `u64` and `i128`.
            "+" | "+%" => self.by_instance((op, ["std", "Add", "add"]), a, b, false, t),
            "-" | "-%" => self.by_instance((op, ["std", "Sub", "sub"]), a, b, false, t),
            "*" | "*%" => self.by_instance((op, ["std", "Mul", "mul"]), a, b, false, t),
            "<=" => self.by_instance((op, LE), a, b, false, t),
            ">=" => self.turned_instance((op, LE), b, a, t),
            // `a < b` is `!(b <= a)`.
            "<" => turned(t).is_some_and(|le| self.turned_instance((op, LE), b, a, le)),
            ">" => turned(t).is_some_and(|le| self.by_instance((op, LE), a, b, false, le)),
            _ => false,
        }
    }

    /// Whether the test of the sum `t`, which was just compared, may stand here, if it has one.
    fn is_tested(&mut self, t: &TermRef, how: Sum) -> bool {
        how != Sum::Exact || matches!(&**t, Term::App { arg, .. } if self.fits(arg))
    }

    /// Whether an operator of `f32` with the operands `x` and `y` is that of the text with the operands `a` and `b`. Where a literal is among them, what says
    /// the type has to be an `f32` in the text, too: the first operand, or the second one behind a number.
    fn of_singles(&mut self, (a, b): (&'p Expr<'s>, &'p Expr<'s>), (x, y): (&TermRef, &TermRef)) -> bool {
        let wide = self.wide;
        if !self.same(a, x) || !self.same(b, y) {
            return false;
        }
        if self.wide == wide {
            return true;
        }
        let (e, core) = if begins_with_float(a) && !begins_with_float(b) { (b, y) } else { (a, x) };
        let answer = self.is_operand(e, core, &global(SINGLE));
        self.is_noted(answer, || "the type of an operator whose operands are computed".into())
    }

    /// `a == b`: the function for the type of the two (3.7). That they have this type is checked with the call.
    fn equality(&mut self, a: &'p Expr<'s>, b: &'p Expr<'s>, t: &TermRef) -> bool {
        let (head, args) = spine(t);
        if let (Term::Global { name, .. }, [.., x, y]) = (&*head, args.as_slice()) {
            let compares = match &**name {
                I64_EQ | STR_EQ | STD_EQ_BOOL => args.len() == 2,
                _ => self.is_equality(name, args.len()),
            };
            if compares {
                let wide = self.wide;
                return self.same(a, x) && self.same(b, y) && (self.wide == wide || self.of_operands((a, x), (b, y), true));
            }
        }
        // Without a `D.eq` an instance has it.
        let is_it = !matches!(&*head, Term::Global { name, .. } if !self.is_of_instance(name, "std.Equal.eq"));
        is_it && self.by_instance(("==", ["std", "Equal", "eq"]), a, b, false, t)
    }

    /// `value in lo..hi`: `lo <= value && value < hi`, each what it is for the type of the values.
    fn within_range(&mut self, value: &'p Expr<'s>, (lo, hi, closed): (&'p Expr<'s>, &'p Expr<'s>, bool), t: &TermRef) -> bool {
        let to = if closed { "<=" } else { "<" };
        if self.inside.on {
            return self.chain(true, &[Operand::From(value, lo), Operand::To(value, to, hi)], t);
        }
        let Some((first, equation, second, no)) = two_arms(t) else { return false };
        self.operator("<=", lo, value, first)
            && is_global(no, BOOL_FALSE)
            && self.under_equation(equation, None, |l| l.operator(to, value, hi, second))
    }

    /// `value in "ab"`: `value == 'a' || value == 'b'`.
    fn among(&mut self, value: &'p Expr<'s>, bytes: &[u8], t: &TermRef) -> bool {
        let Some((first, rest)) = bytes.split_first() else { return false };
        let is_first = |l: &mut Self, t: &TermRef| {
            let (head, args) = spine(t);
            let (Term::Global { name, .. }, [x, n]) = (&*head, args.as_slice()) else { return false };
            (&**name == I64_EQ || l.is_equality(name, 2)) && is_literal(n, i64::from(*first)) && l.same(value, x)
        };
        if rest.is_empty() {
            return is_first(self, t);
        }
        let Some((scrut, equation, yes, no)) = two_arms(t) else { return false };
        is_global(yes, BOOL_TRUE) && is_first(self, scrut) && self.under_equation(equation, None, |l| l.among(value, rest, no))
    }

    /// `value with { f = e }`: the constructor with these fields and those of `value`. What a proof says about a field
    /// that is new is proved again.
    fn changed(&mut self, value: &'p Expr<'s>, new: &'p [(&'s str, Expr<'s>)], t: &TermRef) -> bool {
        if self.inside.on {
            if matches!(&**t, Term::Let { .. }) {
                return self.under_made_up(t, &mut |l, t| l.changed(value, new, t));
            }
            if let Some(same) = self.taken_apart(value, t, &mut |l, t| l.changed(value, new, t)) {
                return same;
            }
        }
        let (head, args) = spine(t);
        let Term::Global { name, .. } = &*head else { return false };
        let Some(Decl::Data(d)) = (self.declared)(name) else { return false };
        let [c] = d.ctors.as_slice() else { return false };
        let is_ctor = name.strip_prefix(&*d.name).and_then(|n| n.strip_prefix('.')) == Some(&*c.name);
        let known = |field: &str| c.fields.iter().any(|f| &*f.name == field);
        if !is_ctor || args.len() != d.params.len() + c.fields.len() || !new.iter().all(|(field, _)| known(field)) {
            return false;
        }
        let mut is_read = false;
        // The old value is computed also if nothing of it is left.
        let old = if self.inside.on { self.old_value(value) } else { None };
        let own = &args[d.params.len()..];
        // Up to the last one with a `?` they stand in front of a `par let` around this (7.4).
        let last = new.iter().rposition(|(_, e)| crate::body::tries_out(e));
        // The old value comes first, and then the new ones in the order of the text.
        let is_new = |f: &Param| new.iter().position(|(field, _)| *field == &*f.name);
        let mut order: Vec<_> = c.fields.iter().zip(own).collect();
        order.sort_by_key(|(f, _)| is_new(f).map_or(0, |i| i + 1));
        for (f, a) in order {
            let same = match is_new(f) {
                Some(i) => {
                    let beside = if last.is_some_and(|last| i <= last) { self.inside.beside.take() } else { None };
                    let same = self.computed_if(f.mult != Mult::Ghost, |l| l.same(&new[i].1, a));
                    self.inside.beside = self.inside.beside.or(beside);
                    same
                }
                None if self.field(a, &f.name, |l, s| l.same(value, s)) => {
                    is_read = true;
                    true
                }
                None => f.mult == Mult::Ghost && self.proved(a),
            };
            if !same {
                return false;
            }
        }
        if is_read {
            return true;
        }
        if old.is_none() && self.inside.on && self.inside.runs && !matches!(value, Expr::Name(_)) {
            return false;
        }
        // Nothing of the old value is left, so only its type says which constructor it is.
        let answer = match old {
            Some(t) => self.is_changed(value, &t, &d.name),
            None => self.is_value_of(value, &d.name),
        };
        match answer {
            Answer::Same => true,
            Answer::Different => false,
            Answer::Unknown => {
                self.unsure.push("the type of the value before a `with`".into());
                true
            }
        }
    }

    /// `!a`: a match with the constants `false` and `true`.
    fn not(&mut self, t: &TermRef, of: impl FnOnce(&mut Self, &TermRef) -> bool) -> bool {
        let Some((scrut, _, yes, no)) = two_arms(t) else { return false };
        is_global(yes, BOOL_FALSE) && is_global(no, BOOL_TRUE) && of(self, scrut)
    }

    /// In an arm after its fields: the match may bind an equation, with the name that the text gives.
    pub(crate) fn under_equation(&mut self, equation: Option<&Name>, with: Option<&'p str>, arm: impl FnOnce(&mut Self) -> bool) -> bool {
        match (equation, with) {
            (Some(core), _) if with.is_none_or(|w| w == &**core) => {
                self.bind(with.unwrap_or("_"), None);
                let same = arm(self);
                self.unbind(1);
                same
            }
            (None, None) => arm(self),
            _ => false,
        }
    }

    /// Whether `on` is the value that the match `t` is about, and `returns` its type.
    fn scrutinee(
        &mut self,
        on: &'p Expr<'s>,
        returns: Option<&'p (Option<&'s str>, Box<Expr<'s>>)>,
        written: &'p [read::Arm<'s>],
        t: &TermRef,
    ) -> bool {
        let Term::Match { scrut, scrut_ty, motive, .. } = &**t else { return false };
        let before = self.passed;
        if !self.same(on, scrut) {
            return false;
        }
        // The variables of the arms have the types that the text of the value shows. Without parameters its type has only one name.
        let binds = written.iter().any(|w| !w.fields.is_empty());
        let ty = scrut_ty.as_ref().filter(|ty| binds && self.passed != before && matches!(&***ty, Term::App { .. }));
        if let Some(ty) = ty {
            let answer = self.has_type_inside(on, scrut, ty);
            if !self.is_noted(answer, || "the type of the value of a `match`, which is computed".into()) {
                return false;
            }
        }
        if let Some((name, ty)) = returns {
            let Some(m) = motive else { return false };
            self.bind(name.unwrap_or("_"), scrut_ty.as_ref());
            let same = self.computed_if(false, |l| l.same(ty, &m.body));
            self.unbind(1);
            if !same {
                return false;
            }
        }
        true
    }

    /// Whether `of` accepts the arms of the match `t`, for `written`.
    fn cases(
        &mut self,
        on: &'p Expr<'s>,
        with: Option<&'p str>,
        written: &'p [read::Arm<'s>],
        t: &TermRef,
        of: &mut dyn FnMut(&mut Self, &'p Expr<'s>, &TermRef) -> bool,
    ) -> bool {
        let Term::Match { scrut_ty, eq_name, arms, .. } = &**t else { return false };
        // The last arm can have a name for the value, which is none of a constructor (3.4).
        let rest = written.last().filter(|w| w.fields.is_empty() && arms.iter().all(|a| w.ctor.is_some_and(|c| c != &*a.ctor)));
        let rest = rest.and_then(|w| w.ctor);
        // Each constructor has the first arm that names it, or the one for the rest.
        let mut used = vec![false; written.len()];
        for arm in arms {
            let is_rest = |i: usize, w: &read::Arm| w.ctor.is_none() || (rest.is_some() && i + 1 == written.len());
            let Some(i) = written.iter().enumerate().position(|(i, w)| is_rest(i, w) || w.ctor == Some(&*arm.ctor)) else { return false };
            used[i] = true;
            let around = self.names.len();
            if let (Some(name), true) = (rest, i + 1 == written.len()) {
                self.names.push((name, Means::Given(on, around)));
            }
            let same = self.arm(&written[i], arm, is_rest(i, &written[i]), scrut_ty.as_ref(), (eq_name.as_ref(), with), of);
            self.names.truncate(around);
            if !same {
                return false;
            }
        }
        used.into_iter().all(|u| u)
    }

    /// The declaration of the constructor `ctor` of the type `ty`.
    pub(crate) fn ctor_of(&self, ty: &TermRef, ctor: &str) -> Option<&'d CtorDecl> {
        let Term::Global { name, .. } = head_of(ty) else { return None };
        let Some(Decl::Data(d)) = (self.declared)(name) else { return None };
        d.ctors.iter().find(|c| *c.name == *ctor)
    }

    /// The names of the fields of the constructor `ctor` of the type `ty`.
    pub(crate) fn fields_of(&self, ty: &TermRef, ctor: &str) -> Option<Vec<Name>> {
        Some(self.ctor_of(ty, ctor)?.fields.iter().map(|f| f.name.clone()).collect())
    }

    /// Their types, for a value of the type `ty`, each under the fields before it.
    pub(crate) fn types_of_fields(&self, ty: Option<&TermRef>, ctor: &str) -> Vec<Option<TermRef>> {
        let Some(ty) = ty else { return Vec::new() };
        self.ctor_of(ty, ctor).map_or_else(Vec::new, |c| self.field_types(&spine(ty).1, c))
    }

    fn arm(
        &mut self,
        w: &'p read::Arm<'s>,
        arm: &Arm,
        is_rest: bool,
        ty: Option<&TermRef>,
        (equation, with): (Option<&Name>, Option<&'p str>),
        of: &mut dyn FnMut(&mut Self, &'p Expr<'s>, &TermRef) -> bool,
    ) -> bool {
        // Last fields that are proofs may be left out, and an arm for the rest names none.
        if w.fields.len() > arm.binders.len() || (!is_rest && arm.mults[w.fields.len()..].iter().any(|m| *m != Mult::Ghost)) {
            return false;
        }
        let types = self.types_of_fields(ty, &arm.ctor);
        for i in 0..arm.binders.len() {
            self.bind(w.fields.get(i).copied().unwrap_or("_"), types.get(i).cloned().flatten().as_ref());
        }
        let same = self.under_equation(equation, with, |l| of(l, &w.body, &arm.body));
        self.unbind(arm.binders.len());
        same
    }
}

/// Whether `d` is written like a refinement type (5.11).
pub(crate) fn is_refinement(d: &DataDecl) -> bool {
    let [c] = d.ctors.as_slice() else { return false };
    let [value, cond] = c.fields.as_slice() else { return false };
    *c.name == *REFINED && *value.name == *REFINED_VALUE && value.mult != Mult::Ghost && cond.mult == Mult::Ghost
}

/// The arguments in `lists`, and the names that those of the first list have, with their places. A name in another list is
/// none of a parameter.
pub(crate) fn arguments<'p, 's>(lists: &[&'p [Expr<'s>]]) -> (Vec<(usize, &'s str)>, Vec<&'p Expr<'s>>) {
    let mut names = Vec::new();
    let mut given = Vec::new();
    for (n, e) in lists.iter().enumerate().flat_map(|(n, l)| l.iter().map(move |e| (n, e))) {
        match e {
            Expr::Named(name, value) => {
                names.push((given.len(), if n == 0 { *name } else { "_" }));
                given.push(&**value);
            }
            e => given.push(e),
        }
    }
    (names, given)
}

/// A parameter as it is written.
pub(crate) type Written<'s> = read::Param<'s>;

/// `f(a, b)` for the function `name`.
pub(crate) fn operands<'t>(t: &'t TermRef, name: &str) -> Option<(&'t TermRef, &'t TermRef)> {
    let Term::App { fun, arg: b, .. } = &**t else { return None };
    let Term::App { fun, arg: a, .. } = &**fun else { return None };
    is_global(fun, name).then_some((a, b))
}

/// The same for the sum that `wraps` is, computed in any way: with a proof that the result fits, which the second checker has
/// looked at, or with a test (5.13). Both are equal to `wraps` by definition.
pub(crate) fn sum<'t>(t: &'t TermRef, wraps: &str) -> Option<(&'t TermRef, &'t TermRef, Sum)> {
    if let Some((a, b)) = operands(t, wraps) {
        return Some((a, b, Sum::Wraps));
    }
    let of = OVERFLOWING.iter().find(|of| of.wraps == wraps)?;
    let as_exact = || match &**t {
        Term::App { fun, .. } => operands(fun, of.exact).map(|(a, b)| (a, b, Sum::Exact)),
        _ => None,
    };
    operands(t, of.or_stop).map(|(a, b)| (a, b, Sum::Stops)).or_else(as_exact)
}

/// The parts of a match on a `Bool`: what it looks at, the name of its equation, and the arms for true and false.
pub(crate) fn two_arms(t: &TermRef) -> Option<(&TermRef, Option<&Name>, &TermRef, &TermRef)> {
    let Term::Match { scrut, eq_name, arms, .. } = &**t else { return None };
    let arm = |name: &str| arms.iter().find(|a| &*a.ctor == name && a.binders.is_empty()).map(|a| &a.body);
    let (yes, no) = (arm("true")?, arm("false")?);
    (arms.len() == 2).then_some((scrut, eq_name.as_ref(), yes, no))
}

/// `Eq(Bool, ..)` or `Eq(i64, ..)`.
pub(crate) fn is_fact(ty: &Term) -> bool {
    matches!(ty, Term::Eq { ty, .. } if is_global(ty, BOOL) || is_global(ty, I64))
}

/// The part of `ty` that is where `pattern` has the variable `idx`, and the number of binders of `ty` around it.
pub(crate) fn at_variable<'t>(pattern: &Term, idx: u32, ty: &'t TermRef, inside: usize) -> Option<(&'t TermRef, usize)> {
    match (pattern, &**ty) {
        (Term::Var { idx: i, .. }, _) if *i == idx => Some((ty, inside)),
        // Two types with other names have no parts that belong together.
        (Term::App { .. }, Term::App { .. }) if are_other_names(head_of(pattern), head_of(ty)) => None,
        (Term::App { fun: f, arg: a, .. }, Term::App { fun: g, arg: b, .. }) => {
            at_variable(f, idx, g, inside).or_else(|| at_variable(a, idx, b, inside))
        }
        (Term::Pi { dom: a, cod: r, .. }, Term::Pi { dom: b, cod: s, .. }) => {
            at_variable(a, idx, b, inside).or_else(|| at_variable(r, idx + 1, s, inside + 1))
        }
        (Term::Eq { ty: a, lhs: b, rhs: c, .. }, Term::Eq { ty: x, lhs: y, rhs: z, .. }) => {
            at_variable(a, idx, x, inside).or_else(|| at_variable(b, idx, y, inside)).or_else(|| at_variable(c, idx, z, inside))
        }
        _ => None,
    }
}

fn are_other_names(a: &Term, b: &Term) -> bool {
    matches!((a, b), (Term::Global { name: a, .. }, Term::Global { name: b, .. }) if a != b)
}

/// `b` of the call `std.not(b)`.
fn turned(t: &TermRef) -> Option<&TermRef> {
    let Term::App { fun, arg, .. } = &**t else { return None };
    is_global(fun, "std.not").then_some(arg)
}

/// The function of an operator (3.3), and whether it takes the operands the other way round.
pub(crate) fn operator(op: &str) -> Option<(&'static str, bool)> {
    Some(match op {
        // Nothing is computed in a statement, so a sum that does not fit is the one that wraps around (5.13).
        "+" | "+%" => (I64_ADD, false),
        "-" | "-%" => (I64_SUB, false),
        "*" | "*%" => (I64_MUL, false),
        "<" => (I64_LT, false),
        "<=" => (I64_LE, false),
        ">" => (I64_LT, true),
        ">=" => (I64_LE, true),
        "+." => ("f64.add", false),
        "-." => ("f64.sub", false),
        "*." => ("f64.mul", false),
        "/." => ("f64.div", false),
        "==." => ("f64.eq", false),
        "<." => ("f64.lt", false),
        "<=." => ("f64.le", false),
        ">." => ("f64.lt", true),
        ">=." => ("f64.le", true),
        _ => return None,
    })
}
