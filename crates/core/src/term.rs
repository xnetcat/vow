//! Core terms. See `docs/LANGUAGE.md` sections 4 and 5.
//!
//! Variables are de Bruijn indices: `Var { idx: 0 }` is the innermost binder. Binder
//! names are kept for diagnostics only and never affect meaning.

use crate::diag::Span;
use std::rc::Rc;

pub type Name = Rc<str>;
pub type TermRef = Rc<Term>;

/// How often a binder may be used at run time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mult {
    /// Exists only at check time and is erased before code generation.
    Ghost,
    /// An ordinary runtime value that may be used any number of times.
    Many,
    /// A runtime value of a linear type: consumed exactly once (LANGUAGE.md 9.5). The
    /// parser never produces this; the kernel replaces `Many` with it on every binder
    /// whose type is linear.
    Linear,
    /// A borrowed parameter, written `ref`: usable any number of times, never consumed.
    Ref,
}

#[derive(Clone, Debug)]
pub enum Term {
    /// A local variable.
    Var { idx: u32, span: Span },
    /// A top-level name: a data type, a qualified constructor (`Nat.succ`), a `fn`, a
    /// `proc`, an axiom or a builtin (`i64`, `i64.add`, `Bool.true`, `io.print_i64`).
    Global { name: Name, span: Span },
    /// `Type(level)`.
    Type { level: u32, span: Span },
    /// `(x: dom) -> cod`. `cod` binds one variable.
    Pi { mult: Mult, name: Name, dom: TermRef, cod: TermRef, span: Span },
    /// `fn(x: dom) => body`. `body` binds one variable.
    Lam { mult: Mult, name: Name, dom: TermRef, body: TermRef, span: Span },
    /// Application to one argument. `f(a, b)` is `App(App(f, a), b)`.
    App { fun: TermRef, arg: TermRef, span: Span },
    /// `let x: ty = val; body`. `body` binds one variable. The kernel fills in `ty`.
    Let { mult: Mult, name: Name, ty: Option<TermRef>, val: TermRef, body: TermRef, span: Span },
    /// An `i64` literal.
    Int { value: i64, span: Span },
    /// `Eq(ty, lhs, rhs)`.
    Eq { ty: TermRef, lhs: TermRef, rhs: TermRef, span: Span },
    /// `refl(ty, val) : Eq(ty, val, val)`.
    Refl { ty: TermRef, val: TermRef, span: Span },
    /// `Eq.elim(ty, lhs, rhs, motive, proof, base)`.
    EqElim {
        ty: TermRef,
        lhs: TermRef,
        rhs: TermRef,
        motive: TermRef,
        proof: TermRef,
        base: TermRef,
        span: Span,
    },
    /// `match scrut as z with h returns T { arms }`.
    Match {
        scrut: TermRef,
        /// The scrutinee's type `D(args)` in normal form. The kernel fills this in.
        scrut_ty: Option<TermRef>,
        /// `with h`: each arm binds a ghost equation after its fields.
        eq_name: Option<Name>,
        /// `returns T`. The kernel fills this in when the source omits it.
        motive: Option<Motive>,
        arms: Vec<Arm>,
        /// Whether the match borrows its scrutinee, which is then a place (docs/v2/types.md,
        /// section 4). The kernel fills this in; the parser writes `false`.
        borrow: bool,
        span: Span,
    },
    /// `?`.
    Hole { span: Span },
    /// `Own`, the sort of linear types. `Own : Type(1)`.
    Own { span: Span },
    /// A string literal, of type `Global("Str")`.
    Str { bytes: Rc<[u8]>, span: Span },
    /// `auto`: a proof found by the arithmetic solver (LANGUAGE.md 9.9).
    Auto { span: Span },
    /// `loop (vars) -> ret { body }` (LANGUAGE.md 9.8). `vars[i].ty` is in scope of
    /// `vars[0..i]`; every `init` and `ret` are in the scope outside the loop; `body`
    /// binds all the variables, the first outermost.
    Loop { vars: Vec<LoopVar>, ret: TermRef, body: TermRef, span: Span },
    /// `continue(args)`, one argument per variable of the innermost enclosing loop.
    Continue { args: Vec<TermRef>, span: Span },
    /// `break(value)`.
    Break { value: TermRef, span: Span },
    /// `scrut.field`, field access. Only the parser writes it; the kernel replaces it with
    /// a `Match` that has one arm (docs/v2/types.md, section 5).
    Field { scrut: TermRef, field: Name, span: Span },
}

/// One variable of a loop.
#[derive(Clone, Debug)]
pub struct LoopVar {
    pub mult: Mult,
    pub name: Name,
    pub ty: TermRef,
    pub init: TermRef,
    pub span: Span,
}

/// The result type of a match as a function of the scrutinee. `body` binds one variable,
/// the scrutinee, named `name` (`_` when the source has no `as`).
#[derive(Clone, Debug)]
pub struct Motive {
    pub name: Name,
    pub body: TermRef,
}

/// One arm of a match.
///
/// `body` binds `binders.len()` variables, the constructor's fields in order with the
/// first field outermost. When the match has `eq_name`, `body` binds one more variable
/// innermost: the ghost proof of `Eq(D(args), scrut, D.ctor(args, fields))`.
#[derive(Clone, Debug)]
pub struct Arm {
    /// The constructor's bare name, such as `succ` or `true`.
    pub ctor: Name,
    pub binders: Vec<Name>,
    /// The multiplicity of each binder. The parser leaves this empty; the kernel fills
    /// it in from the constructor's fields (a linear field of a borrowed scrutinee is
    /// `Ref`).
    pub mults: Vec<Mult>,
    pub body: TermRef,
    pub span: Span,
}

impl Term {
    pub fn span(&self) -> Span {
        match self {
            Term::Var { span, .. }
            | Term::Global { span, .. }
            | Term::Type { span, .. }
            | Term::Pi { span, .. }
            | Term::Lam { span, .. }
            | Term::App { span, .. }
            | Term::Let { span, .. }
            | Term::Int { span, .. }
            | Term::Eq { span, .. }
            | Term::Refl { span, .. }
            | Term::EqElim { span, .. }
            | Term::Match { span, .. }
            | Term::Loop { span, .. }
            | Term::Continue { span, .. }
            | Term::Break { span, .. }
            | Term::Str { span, .. }
            | Term::Field { span, .. }
            | Term::Hole { span }
            | Term::Own { span }
            | Term::Auto { span } => *span,
        }
    }
}
