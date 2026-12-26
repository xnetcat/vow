//! The table of checked globals.

use std::collections::HashMap;
use std::rc::Rc;

use vow_core::builtins::{HANDLES, VEC};
use vow_core::{DataDecl, Decl, Name, TermRef};

use crate::structural::Former;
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
    Ctz,
}

impl Op {
    pub fn arity(self) -> usize {
        match self {
            Op::Div | Op::Rem => 3,
            Op::Ctz => 1,
            _ => 2,
        }
    }
}

/// The value of a function without parameters, once somebody asked for it; `None` when it is not kept (`Ev::constant`).
pub(crate) type Kept = Rc<std::cell::OnceCell<Option<V>>>;

#[derive(Clone)]
pub(crate) enum Kind {
    /// A data type with this many parameters. Its constructors are in `Global::decl`.
    /// `carried`: see `structural::carried`.
    Data { params: usize, carried: Rc<[bool]> },
    /// A constructor of `data`, with its bare name and its data type's parameter count.
    Ctor { data: Name, bare: Name, params: usize, fields: usize },
    /// A total function. `body` is `None` while the body is being checked or when it
    /// failed to check: then the function never unfolds. `rec_arg` is the structurally
    /// decreasing parameter of a recursive function.
    /// `kept`: its value, for one without parameters.
    Fn { arity: usize, body: Option<TermRef>, rec_arg: Option<usize>, kept: Kept },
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

/// What the global `name` means for the positivity of a data type that mentions it. Only the
/// builtin types count, not declarations of the program that have their names.
pub(crate) fn former(globals: &Globals, name: &str) -> Former {
    let Some(g) = globals.get(name) else { return Former::Other };
    match (&g.kind, g.decl.as_deref()) {
        (Kind::Data { carried, .. }, _) => Former::Data(carried.clone()),
        (_, Some(Decl::TypeConst(_))) if name == VEC => Former::Vector,
        (_, Some(Decl::TypeConst(_))) if HANDLES.contains(&name) => Former::Handle,
        _ => Former::Other,
    }
}

pub(crate) fn data_decl(g: &Global) -> Option<&DataDecl> {
    match g.decl.as_deref() {
        Some(Decl::Data(d)) => Some(d),
        _ => None,
    }
}
