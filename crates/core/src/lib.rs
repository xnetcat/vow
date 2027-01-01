//! Shared data types for the Vow compiler: source spans, diagnostics, core terms,
//! declarations and the table of builtin globals.
//!
//! `docs/LANGUAGE.md` is the specification. This crate holds data only; the parser
//! (`vow-syntax`) produces these types and the kernel (`vow-kernel`) checks them.

pub mod builtins;
pub mod decl;
pub mod diag;
pub mod foreign;
pub mod later;
pub mod lines;
pub mod passing;
pub mod place;
pub mod rewrite;
pub mod sha256;
pub mod shown;
pub mod stack;
pub mod term;
pub mod workers;
pub mod written;

pub use decl::{
    Assumed, AxiomDecl, Between, CtorDecl, DataDecl, Decl, Does, Ends, ExternDecl, FnDecl, FnKind, Lends, Limit, Link, MemberOf,
    NoFunction, Not, Nth, Param, RecDecl, Sort, TypeConstDecl, With,
};
pub use diag::{Diag, Inside, Span};
pub use term::{canonical_f64, Arith, Arm, Form, LoopVar, Motive, Mult, Name, Overflow, Rounds, Run, Term, TermRef, CANONICAL_NAN};
