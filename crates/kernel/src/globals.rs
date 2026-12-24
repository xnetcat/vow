//! The table of checked globals.

use std::collections::HashMap;
use std::rc::Rc;

use vow_core::{DataDecl, Decl, Name, TermRef};

use crate::value::V;

/// A builtin `i64` operation (LANGUAGE.md section 5.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    ShrU,
    ShrS,
    Eq,
    Lt,
    Le,
}

impl Op {
    pub fn arity(self) -> usize {
        match self {
            Op::Div | Op::Rem => 3,
            _ => 2,
        }
    }
}

#[derive(Clone)]
pub(crate) enum Kind {
    /// A data type with this many parameters. Its constructors are in `Global::decl`.
    Data { params: usize },
    /// A constructor of `data`, with its bare name and its data type's parameter count.
    Ctor { data: Name, bare: Name, params: usize, fields: usize },
    /// A total function. `body` is `None` while the body is being checked or when it
    /// failed to check: then the function never unfolds. `rec_arg` is the structurally
    /// decreasing parameter of a recursive function.
    Fn { arity: usize, body: Option<TermRef>, rec_arg: Option<usize> },
    /// A procedure. Never unfolds.
    Proc { arity: usize },
    /// A user axiom.
    Axiom,
    /// A constant with no computational content: `i64`, or a data type whose
    /// constructors failed to check (and the data type itself while its constructors
    /// are being checked).
    Opaque,
    /// An `i64` operation that computes on literals.
    Builtin(Op),
}

#[derive(Clone)]
pub(crate) struct Global {
    /// The type, as a closed value.
    pub ty: V,
    pub kind: Kind,
    /// The elaborated declaration, once fully checked. Constructors share their data
    /// type's declaration. `None` for primitive builtins and data types registered only
    /// by their signature. A `fn` or `proc` registered by its signature (while being
    /// checked, or after its body failed) holds that signature with `checked == false`,
    /// so its `ref` parameters stay known to the ownership checker of its callers.
    pub decl: Option<Rc<Decl>>,
    /// Whether the declaration (or builtin) checked completely.
    pub checked: bool,
}

pub(crate) type Globals = HashMap<Name, Global>;

pub(crate) fn data_decl(g: &Global) -> Option<&DataDecl> {
    match g.decl.as_deref() {
        Some(Decl::Data(d)) => Some(d),
        _ => None,
    }
}
