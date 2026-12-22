//! Top-level declarations. See `docs/LANGUAGE.md` sections 5.4 and 5.7.
//!
//! Scoping of de Bruijn indices:
//! - `params[i].ty` is in scope of `params[0..i]`, with `params[i - 1]` as index 0.
//! - A function's `ret` and `body` are in scope of all its parameters.
//! - A constructor's `fields[i].ty` is in scope of the data type's parameters and then
//!   `fields[0..i]`.
//! - Inside a data declaration, the type refers to itself as `Global(name)`.

use crate::diag::Span;
use crate::term::{Mult, Name, TermRef};
use std::rc::Rc;

#[derive(Clone, Debug)]
pub enum Decl {
    Data(DataDecl),
    Fn(FnDecl),
    Axiom(AxiomDecl),
    /// A `builtin fn`, `builtin proc` or `extern proc`: a signature without a body.
    Extern(ExternDecl),
    /// A `builtin type`.
    TypeConst(TypeConstDecl),
}

impl Decl {
    pub fn name(&self) -> &Name {
        match self {
            Decl::Data(d) => &d.name,
            Decl::Fn(d) => &d.name,
            Decl::Axiom(d) => &d.name,
            Decl::Extern(d) => &d.name,
            Decl::TypeConst(d) => &d.name,
        }
    }

    pub fn span(&self) -> Span {
        match self {
            Decl::Data(d) => d.span,
            Decl::Fn(d) => d.span,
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
    /// `Own`: values are linear (LANGUAGE.md 9.4).
    Own,
}

/// `type name(params) : sort { ctors }`.
#[derive(Clone, Debug)]
pub struct DataDecl {
    pub name: Name,
    pub params: Vec<Param>,
    pub sort: Sort,
    pub ctors: Vec<CtorDecl>,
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

#[derive(Clone, Debug)]
pub struct FnDecl {
    pub kind: FnKind,
    pub name: Name,
    pub params: Vec<Param>,
    pub ret: TermRef,
    pub body: TermRef,
    /// `export`: callable by the host (LANGUAGE.md 9.11).
    pub export: bool,
    /// `decreases m`, in scope of the parameters; only on a `Total` function
    /// (LANGUAGE.md 9.9).
    pub decreases: Option<TermRef>,
    pub span: Span,
}

/// How a body-less function is implemented.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Link {
    /// `builtin`: implemented by the compiler, standard library only.
    Builtin,
    /// `extern ... = "module" "name"`: implemented by the host.
    Import { module: Rc<str>, name: Rc<str> },
}

/// `builtin fn`, `builtin proc` or `extern proc`: `ret` is in scope of the parameters.
#[derive(Clone, Debug)]
pub struct ExternDecl {
    pub kind: FnKind,
    pub name: Name,
    pub params: Vec<Param>,
    pub ret: TermRef,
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
