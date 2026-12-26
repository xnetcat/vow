//! Core terms. See `docs/LANGUAGE.md` sections 5 and 6.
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
    /// A runtime value of a linear type: consumed exactly once (LANGUAGE.md 7.2). The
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
    /// `let x: ty = val; body`. `body` binds one variable. The kernel fills in `ty`. `run` is
    /// a mark for lowering without a meaning in the logic.
    Let { mult: Mult, name: Name, ty: Option<TermRef>, val: TermRef, body: TermRef, span: Span, run: Run },
    /// An `i64` literal.
    Int { value: i64, span: Span },
    /// `Eq(ty, lhs, rhs)`.
    Eq { ty: TermRef, lhs: TermRef, rhs: TermRef, span: Span },
    /// `refl(ty, val) : Eq(ty, val, val)`.
    Refl { ty: TermRef, val: TermRef, span: Span },
    /// `Eq.elim(ty, lhs, rhs, motive, proof, base)`.
    EqElim { ty: TermRef, lhs: TermRef, rhs: TermRef, motive: TermRef, proof: TermRef, base: TermRef, span: Span },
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
        /// Whether the match borrows its scrutinee, which is then a place (docs/LANGUAGE.md 7.3). The kernel fills this in; the parser writes `false`.
        borrow: bool,
        span: Span,
    },
    /// `?`.
    Hole { span: Span },
    /// `Own`, the sort of linear types. `Own : Type(1)`.
    Own { span: Span },
    /// A string literal, of type `Global("Str")`.
    Str { bytes: Rc<[u8]>, span: Span },
    /// `auto`: a proof found by the arithmetic solver (LANGUAGE.md 8.1).
    Auto { span: Span },
    /// `loop (vars) -> ret { body }` (LANGUAGE.md 6.6). `vars[i].ty` is in scope of
    /// `vars[0..i]`; every `init` and `ret` are in the scope outside the loop; `body`
    /// binds all the variables, the first outermost.
    Loop { vars: Vec<LoopVar>, ret: TermRef, ends: Rounds, body: TermRef, span: Span },
    /// `continue(args)`, one argument per variable of the innermost enclosing loop.
    Continue { args: Vec<TermRef>, span: Span },
    /// `break(value)`.
    Break { value: TermRef, span: Span },
    /// An `f64` literal, by its bits, of type `Global("f64")`. Only [`canonical_f64`] of
    /// the bits has a meaning: all NaNs are one value. The parser never makes a NaN or an
    /// infinity.
    Float { bits: u64, span: Span },
    /// `scrut.field`, field access. Only the parser writes it; the kernel replaces it with
    /// a `Match` that has one arm (docs/LANGUAGE.md 6.4). With a dot in `field` it is a member of an interface: from
    /// the parser a mark for one, and from the kernel a law in its short form (docs/LANGUAGE.md 5.14, `crates/kernel/src/instances.rs`).
    Field { scrut: TermRef, field: Name, span: Span },
    /// An argument of a call, or the type of a parameter of a lambda, that the program leaves out
    /// because it follows from the rest (docs/LANGUAGE.md 3.7). Only the parser writes it, in front
    /// of the arguments that are there; the kernel replaces it with the term it stands for.
    LeftOut { span: Span },
    /// A call whose function follows from the type of an argument. Only the parser writes it;
    /// the kernel replaces it with the call.
    ByType { form: Form, args: [TermRef; 2], span: Span },
}

/// What a [`Term::ByType`] stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Form {
    /// `a[i]`, the element `i` of `a`: `Array.get`, `vec.at`, `Str.byte` and so on, by the type of `a`.
    At,
    /// `buf` with the text of a value after it, by the type of the value: a part of `$"..{x}.."`.
    /// `floats` says whether its file sees the function of the library for an `f64`.
    Show { floats: bool },
    /// [`Form::Show`] for a value that was computed for this and that nothing else has: a call of a
    /// proc, which the parser moved before the text. It is used up, not lent.
    Take { floats: bool },
    /// `a == b`: `i64.eq`, `Str.eq` or the `T.eq` of another type, by the type of `a`.
    Equal,
    /// `a + b`, `a - b` or `a * b` in a file where a result that does not fit is not to wrap. In a type or a proof it is
    /// `i64.add` all the same; elsewhere the kernel decides, by whether `auto` proves that the result fits.
    Arith { op: Arith, prove: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Arith {
    Add,
    Sub,
    Mul,
}

/// What `+`, `-` and `*` do in a file when the exact result is not an `i64` (docs/LANGUAGE.md 5.13).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Overflow {
    /// It is refused by the checker: every result has to be proved to fit.
    Prove,
    /// What is not proved to fit is tested when the program runs, and stops it.
    #[default]
    Trap,
    /// It wraps around, modulo 2^64.
    Wrap,
}

impl Overflow {
    /// The one that a `vow.pkg` calls `word`.
    pub fn named(word: &str) -> Option<Overflow> {
        Some(match word {
            "prove" => Overflow::Prove,
            "trap" => Overflow::Trap,
            "wrap" => Overflow::Wrap,
            _ => return None,
        })
    }
}

/// The bits of the one NaN that a program can see (LANGUAGE.md 2 and FLOATS.md).
pub const CANONICAL_NAN: u64 = 0x7ff8_0000_0000_0000;

/// The bits that identify the `f64` value `bits`: the bits themselves, except that every
/// NaN has the bits [`CANONICAL_NAN`]. Two `f64` values are the same value exactly when
/// these are equal, so `0.0` and `-0.0` differ.
pub fn canonical_f64(bits: u64) -> u64 {
    // A NaN has all exponent bits set and a mantissa that is not zero, whatever its sign.
    if bits & 0x7fff_ffff_ffff_ffff > 0x7ff0_0000_0000_0000 {
        CANONICAL_NAN
    } else {
        bits
    }
}

/// When the call that is the value of a `let` runs (docs/THREADS.md). Reduction
/// and equality ignore it: a term means the same whatever its marks are. Typing hides the
/// results of the branches of a `par let` from the branches after them, and that is all.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Run {
    /// Where the `let` stands: it ends before what follows starts.
    #[default]
    Here,
    /// At the same time as the value of the next `let`, which is the body of this one. A
    /// `par let` with n branches is n nested lets, of which all but the last have this mark.
    WithNext,
    /// On a thread of its own, without waiting for it: `spawn f(..);`.
    Spawn,
}

/// How often a loop goes round (LANGUAGE.md 6.6).
#[derive(Clone, Debug)]
pub enum Rounds {
    /// The program says nothing, and the kernel found no reason for an end.
    Unsaid,
    /// `ends by m`: an `i64` in the scope of the body, ghost, that is smaller in each round than in the one before.
    By(TermRef),
    /// The program says nothing, and each round goes on with a part of what the one before had: some variable of the loop is a data value
    /// that every `continue` replaces by a field of itself, or a field of that.
    Apart,
    /// `forever`: it may go round for ever, and each round ends or waits.
    Forever,
}

impl Rounds {
    pub fn measure(&self) -> Option<&TermRef> {
        match self {
            Rounds::By(m) => Some(m),
            Rounds::Unsaid | Rounds::Apart | Rounds::Forever => None,
        }
    }

    /// The same with another measure.
    pub fn map(&self, f: impl FnOnce(&TermRef) -> TermRef) -> Rounds {
        match self {
            Rounds::By(m) => Rounds::By(f(m)),
            Rounds::Unsaid => Rounds::Unsaid,
            Rounds::Apart => Rounds::Apart,
            Rounds::Forever => Rounds::Forever,
        }
    }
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
            | Term::Float { span, .. }
            | Term::Field { span, .. }
            | Term::ByType { span, .. }
            | Term::LeftOut { span }
            | Term::Hole { span }
            | Term::Own { span }
            | Term::Auto { span } => *span,
        }
    }

    /// Whether the value is always one of the string literals in the term: it is a literal,
    /// or a `match` or a block that ends in such terms only. As a `ref` argument it is static
    /// data: the linear checker allows it there, and the lowering builds no string.
    pub fn is_text(&self) -> bool {
        let mut open = vec![self];
        while let Some(t) = open.pop() {
            match t {
                Term::Str { .. } => {}
                Term::Let { body, .. } => open.push(body),
                Term::Match { arms, .. } if !arms.is_empty() => open.extend(arms.iter().map(|a| &*a.body)),
                _ => return false,
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_nan_is_one_value_and_nothing_else_changes() {
        for nan in
            [0x7ff0_0000_0000_0001, 0x7ff8_0000_0000_0000, 0x7fff_ffff_ffff_ffff, 0xfff0_0000_0000_0001, 0xfff8_0000_0000_0000, u64::MAX]
        {
            assert!(f64::from_bits(nan).is_nan());
            assert_eq!(canonical_f64(nan), CANONICAL_NAN);
        }
        for x in [0.0, -0.0, 1.0, -1.0, f64::INFINITY, f64::NEG_INFINITY, f64::MAX, f64::MIN_POSITIVE, 5e-324] {
            assert_eq!(canonical_f64(x.to_bits()), x.to_bits());
        }
    }
}
