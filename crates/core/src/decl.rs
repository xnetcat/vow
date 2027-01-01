//! Top-level declarations. See `docs/LANGUAGE.md` sections 5.3 and 6.5.
//!
//! Scoping of de Bruijn indices:
//! - `params[i].ty` is in scope of `params[0..i]`, with `params[i - 1]` as index 0.
//! - A function's `ret` and `body` are in scope of all its parameters.
//! - A constructor's `fields[i].ty` is in scope of the data type's parameters and then
//!   `fields[0..i]`.
//! - Inside a data declaration, the type refers to itself as `Global(name)`.

use crate::diag::Span;
use crate::foreign::Foreign;
use crate::term::{Mult, Name, TermRef};
use crate::Term;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub enum Decl {
    Data(DataDecl),
    Fn(FnDecl),
    /// `rec { proc a(..) .. proc b(..) .. }`: procs that call each other.
    Rec(RecDecl),
    Axiom(AxiomDecl),
    /// A `builtin fn`, `builtin proc` or `extern proc`: a signature without a body.
    Extern(ExternDecl),
    /// A `builtin type`, or an `extern "C" type` without fields.
    TypeConst(TypeConstDecl),
}

impl Decl {
    /// Its name; of a group, that of the first member (see [`Decl::names`]).
    pub fn name(&self) -> &Name {
        match self {
            Decl::Data(d) => &d.name,
            Decl::Fn(d) => &d.name,
            Decl::Rec(d) => &d.first.name,
            Decl::Axiom(d) => &d.name,
            Decl::Extern(d) => &d.name,
            Decl::TypeConst(d) => &d.name,
        }
    }

    /// Its name and place, or those of every member of a group. (Constructors and lemmas are
    /// left out.)
    pub fn named(&self) -> impl Iterator<Item = (&Name, Span)> {
        let whole = (!matches!(self, Decl::Rec(_))).then(|| (self.name(), self.span()));
        let members = if let Decl::Rec(d) = self { Some(d.members()) } else { None };
        whole.into_iter().chain(members.into_iter().flatten().map(|f| (&f.name, f.span)))
    }

    /// The names of [`Decl::named`].
    pub fn names(&self) -> impl Iterator<Item = &Name> {
        self.named().map(|(name, _)| name)
    }

    /// The functions with a body that it declares.
    pub fn fns(&self) -> impl Iterator<Item = &FnDecl> {
        let (first, rest) = match self {
            Decl::Fn(d) => (Some(d), &[][..]),
            Decl::Rec(d) => (Some(&d.first), &d.rest[..]),
            _ => (None, &[][..]),
        };
        first.into_iter().chain(rest)
    }

    pub fn span(&self) -> Span {
        match self {
            Decl::Data(d) => d.span,
            Decl::Fn(d) => d.span,
            Decl::Rec(d) => d.span,
            Decl::Axiom(d) => d.span,
            Decl::Extern(d) => d.span,
            Decl::TypeConst(d) => d.span,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Param {
    pub mult: Mult,
    pub name: Name,
    pub ty: TermRef,
    pub span: Span,
}

/// The sort a type lives in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    /// `Type(level)`: values may be copied and discarded.
    Type(u32),
    /// `Own`: values are linear (LANGUAGE.md 7.1).
    Own,
}

/// No value of the field `field` of the constructor `ctor` is below `from` or above `to`. Of the number in a refinement that is so by its condition,
/// of any other field by its type alone, which is a refinement with arguments: `x: Half(100)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Between {
    pub ctor: u32,
    pub field: u32,
    pub from: i64,
    pub to: i64,
}

impl DataDecl {
    /// The ends of a field, if there are some.
    pub fn between(&self, ctor: usize, field: usize) -> Option<(i64, i64)> {
        self.ends.iter().find(|b| (b.ctor as usize, b.field as usize) == (ctor, field)).map(|b| (b.from, b.to))
    }
}

/// `type name(params) : sort { ctors }`.
#[derive(Clone, Debug)]
pub struct DataDecl {
    pub name: Name,
    pub params: Vec<Param>,
    pub sort: Sort,
    pub ctors: Vec<CtorDecl>,
    /// Between which numbers fields are, where a condition computes something. The kernel finds them, and the second checker proves them
    /// again. A source does not say them.
    pub ends: Vec<Between>,
    pub span: Span,
}

/// A constructor. Its global name is `"{data}.{name}"`.
#[derive(Clone, Debug)]
pub struct CtorDecl {
    /// The bare name, such as `succ`.
    pub name: Name,
    pub fields: Vec<Param>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FnKind {
    /// `fn`: total and pure, usable in types and proofs.
    Total,
    /// `proc`: may diverge and perform IO, runtime only.
    Proc,
}

/// `-> ref T` (LANGUAGE.md 7.5): the result is lent, a part of what these `ref` parameters
/// borrow, by position and ascending. `None`: the result belongs to the caller.
pub type Lends = Option<Vec<u32>>;

/// Whether a `proc` ends, if the procs that are passed to it do (LANGUAGE.md 5.12). Waiting for something outside of the
/// thread does not count.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Ends {
    /// Nobody says so.
    #[default]
    Unsaid,
    /// It does a finite number of steps.
    Always,
    /// It may go on for ever, but only by rounds of loops that say `forever`.
    Forever,
}

#[derive(Clone, Debug)]
pub struct FnDecl {
    pub kind: FnKind,
    pub name: Name,
    pub params: Vec<Param>,
    pub ret: TermRef,
    pub lends: Lends,
    pub body: TermRef,
    /// `export`: callable by the host (LANGUAGE.md 9.4).
    pub export: bool,
    /// `compile`: a lemma `Eq(T, f(x), g(x))` after which compiled programs call `g` where `f` is called (LANGUAGE.md 5.15).
    pub compile: bool,
    /// `const`: no parameters, total, and the value belongs to the program, so that a linear one
    /// is only lent (LANGUAGE.md 3.7).
    pub constant: bool,
    /// `decreases m` of a `Total` function (LANGUAGE.md 8.1), or the `m` of `ends by m` of a `Proc` (5.12), in scope of the
    /// parameters.
    pub decreases: Option<TermRef>,
    /// Whether a `Proc` ends. The parser writes down what the program says; the kernel fills in what it found where that is
    /// nothing. `Unsaid` for a `Total` function, which always ends.
    pub ends: Ends,
    /// The instance that it is a member of (LANGUAGE.md 5.14). Only this makes it one, whatever its name is.
    pub member: Option<MemberOf>,
    /// For which types given to it the body is right, by the parameter, ascending (LANGUAGE.md 7.2, rule 9). The parser writes nothing
    /// down, the kernel what it found in the body, and the second checker looks whether that is enough.
    pub assumes: Vec<Assumed>,
    /// Which functions may not be given to it (LANGUAGE.md 7.2, rule 9), by `(param, not, with)`, each once. Written down and looked at as
    /// `assumes`.
    pub limits: Vec<Limit>,
    pub span: Span,
}

/// What a function given for the parameter `param` may not be: the body keeps it after the call, or hands it to one that could. With the
/// number of the parameters for `param` it says what the result may be, which is a function then.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limit {
    pub param: u32,
    pub not: Not,
    /// Only if this is so, too.
    pub with: Option<With>,
    /// The place in the body because of which it is so.
    pub at: Span,
}

/// What a function may not be, or may not do with a function that it is given for its parameter `at`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Not {
    pub does: Does,
    pub at: Nth,
    /// A parameter of the function at `at`, or the second parameter of [`Does::Hand`]. [`Nth::ANY`] where there is none.
    pub of: Nth,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Does {
    /// It borrows something.
    Borrow,
    /// It keeps the function at `at`.
    Keep,
    /// It gives one that borrows to the function at `at`, for the parameter `of`. Or one that gives on what keeps.
    Lend,
    /// It gives one that keeps to the function at `at`, for the parameter `of`. Or one that lends.
    Give,
    /// It brings the functions at `at` and `of` together, so that the second one could keep what the first one borrows.
    Hand,
}

impl Not {
    pub const BORROW: Not = Not { does: Does::Borrow, at: Nth::ANY, of: Nth::ANY };

    pub fn keep(at: Nth) -> Not {
        Not { does: Does::Keep, at, of: Nth::ANY }
    }
}

/// A parameter of a function that nobody knows more of: the one with the number `n`, and with `on` all behind it, too.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Nth {
    pub n: u32,
    pub on: bool,
}

impl Nth {
    pub const ANY: Nth = Nth { n: 0, on: true };
}

/// A condition of a [`Limit`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum With {
    /// The type given for this parameter of the declaration is that of a function.
    Type(u32),
    /// The function given for this parameter of the declaration is or does this.
    Also(u32, Not),
}

/// What a type given for the parameter `param` has not: the call at `at` in the body could keep something in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Assumed {
    pub param: u32,
    pub what: NoFunction,
    pub at: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NoFunction {
    /// It is no function type.
    Itself,
    /// Nor does a value of it have a function in it.
    Inside,
}

/// That a function is `member`, such as `Ord.le`, of the instance for the type `of`, or what instances get that do not
/// write it, when there is no type.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MemberOf {
    pub of: Option<Name>,
    pub member: Name,
}

/// `rec { .. }`: procs whose bodies may call every member of the group. Their signatures may
/// mention none (LANGUAGE.md 5.9). A group has a member, so there is no empty one.
#[derive(Clone, Debug)]
pub struct RecDecl {
    pub first: FnDecl,
    pub rest: Vec<FnDecl>,
    pub span: Span,
}

impl FnDecl {
    /// The `f` and `g` of a statement `Eq(T, f(x, ..), g(x, ..))` about functions of all of its parameters, in their order.
    pub fn replaces(&self) -> Option<(Name, Name)> {
        let Term::Eq { lhs, rhs, .. } = &*self.ret else { return None };
        let called = |t: &TermRef| -> Option<Name> {
            let mut head = t;
            for i in 0..self.params.len() {
                let Term::App { fun, arg, .. } = &**head else { return None };
                if !matches!(&**arg, Term::Var { idx, .. } if *idx as usize == i) {
                    return None;
                }
                head = fun;
            }
            match &**head {
                Term::Global { name, .. } => Some(name.clone()),
                _ => None,
            }
        };
        Some((called(lhs)?, called(rhs)?))
    }

    /// Whether the kernel declares `NAME.unfold` beside it.
    pub fn has_unfold(&self) -> bool {
        self.kind == FnKind::Total && self.decreases.is_some()
    }
}

impl RecDecl {
    pub fn members(&self) -> impl Iterator<Item = &FnDecl> {
        std::iter::once(&self.first).chain(&self.rest)
    }
}

/// How a body-less function is implemented.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Link {
    /// `builtin`: implemented by the compiler, standard library only.
    Builtin,
    /// `extern ... = "module" "name"`: implemented by the host.
    Import { module: Rc<str>, name: Rc<str> },
    /// `extern "C" ... = "library" "symbol"`: a function of C.
    C(Rc<Foreign>),
}

/// `builtin fn`, `builtin proc` or `extern proc`: `ret` is in scope of the parameters.
#[derive(Clone, Debug)]
pub struct ExternDecl {
    pub kind: FnKind,
    pub name: Name,
    pub params: Vec<Param>,
    pub ret: TermRef,
    pub lends: Lends,
    pub link: Link,
    pub span: Span,
}

/// `builtin type name(params) : sort;`: an opaque type constructor.
#[derive(Clone, Debug)]
pub struct TypeConstDecl {
    pub name: Name,
    pub params: Vec<Param>,
    pub sort: Sort,
    pub span: Span,
}

/// `axiom name: ty;`.
#[derive(Clone, Debug)]
pub struct AxiomDecl {
    pub name: Name,
    pub ty: TermRef,
    pub span: Span,
}
