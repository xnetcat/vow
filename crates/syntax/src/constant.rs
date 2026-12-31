//! What the value of a `const` may be made of (docs/LANGUAGE.md 3.7): literals, operators,
//! constructors, other constants and the numeric functions that the compiler itself computes. So it
//! is known before the program runs, and a table can be part of the program file.

use vow_core::builtins::{GlobalKind, BUILTINS};

use crate::ast::{Expr, ExprKind, Short};
use crate::{Globals, Lookup, Vis};

/// The first part of `value` that the constant `name` cannot have: where it is and what it is.
pub(crate) fn unknown<'e>(name: &str, value: &'e Expr, globals: &Globals, vis: Vis) -> Option<(&'e Expr, String)> {
    let mut open = vec![value];
    while let Some(e) = open.pop() {
        let what = match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Float(_) | ExprKind::Str(_) => continue,
            // Proofs and types that were left out, and what is an error by itself.
            ExprKind::Auto | ExprKind::LeftOut | ExprKind::Global(_) | ExprKind::Hole => continue,
            ExprKind::Neg { operand, .. } | ExprKind::Not { operand, .. } | ExprKind::List(operand) => {
                open.push(operand);
                continue;
            }
            ExprKind::Binary { operands, .. } | ExprKind::Logic { operands, .. } => {
                open.extend(operands.iter().rev());
                continue;
            }
            ExprKind::Block(b) if b.stmts.is_empty() => {
                open.push(&b.tail);
                continue;
            }
            ExprKind::Name(n) if n == name => "the constant itself".into(),
            // A constant, or a name that is reported where names are looked up.
            ExprKind::Name(_) => continue,
            ExprKind::Call { callee, groups } => match called(callee, globals, vis) {
                Ok(types) => {
                    let args: Vec<&Expr> = groups.iter().flat_map(|g| &g.args).skip(types).collect();
                    open.extend(args.into_iter().rev());
                    continue;
                }
                Err(what) => what,
            },
            ExprKind::Match(_) | ExprKind::If { .. } => "a choice".into(),
            ExprKind::Short(s) if matches!(**s, Short::With { .. }) => "a `with`".into(),
            ExprKind::Lam { .. } => "a function value".into(),
            ExprKind::Text(_) => "a text with values".into(),
            ExprKind::Field { .. } | ExprKind::At { .. } => "a part of another value".into(),
            _ => "something that has to run".into(),
        };
        return Some((e, what));
    }
    None
}

/// How many of the first arguments of a call of `callee` are types, or what it calls.
fn called(callee: &Expr, globals: &Globals, vis: Vis) -> Result<usize, String> {
    let ExprKind::Name(name) = &callee.kind else { return Err("a call of a function".into()) };
    if BUILTINS.iter().any(|(b, _)| b == name) {
        return Ok(0);
    }
    match globals.lookup(name, vis) {
        Lookup::Found(GlobalKind::Ctor { params, .. }) => Ok(params as usize),
        // The parser writes these for a list.
        Lookup::Found(GlobalKind::Fn { .. }) if name.starts_with("vec.table_") => Ok(1),
        Lookup::Found(GlobalKind::Fn { .. } | GlobalKind::Proc { .. }) => Err(format!("a call of `{name}`")),
        _ => Ok(0),
    }
}
