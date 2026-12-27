//! `compile fn` (LANGUAGE.md 5.15): after it programs call one function where another is written, so its statement has to be about every
//! call of the first, and the second has to take the same arguments in the same way.

use vow_core::{Diag, FnDecl, Mult, Term, TermRef};

use crate::check::err;
use crate::codes::E_COMPILE;
use crate::env::{spine, Globals, Kind};
use crate::machine::{Ctx, Machine};

type R<T> = Result<T, Diag>;

/// The function that `t` calls with all `n` variables in scope, the oldest first.
fn called(t: &TermRef, n: usize) -> Option<String> {
    let (head, args) = spine(t);
    let own = args.iter().rev().enumerate().all(|(i, a)| matches!(&**a, Term::Var { idx, .. } if *idx as usize == i));
    match &*head {
        Term::Global { name, .. } if own && args.len() == n => Some(name.to_string()),
        _ => None,
    }
}

/// How the first `n` arguments of a function of the type `ty` are passed.
fn passed(ty: &TermRef, n: usize) -> Option<Vec<Mult>> {
    let (mut ty, mut out) = (ty.clone(), Vec::new());
    for _ in 0..n {
        let Term::Pi { mult, cod, .. } = &*ty else { return None };
        out.push(*mult);
        let next = cod.clone();
        ty = next;
    }
    Some(out)
}

/// `f` is a lemma that says `compile`, and that was found right. `m`: a machine that knows the declarations before it.
pub(crate) fn check(globals: &Globals, m: &Machine, f: &FnDecl) -> R<()> {
    let n = f.params.len();
    let Term::Eq { lhs, rhs, .. } = &*f.ret else {
        return err(E_COMPILE, f.span, "`compile` before a function whose result is no equation");
    };
    let (Some(from), Some(to)) = (called(lhs, n), called(rhs, n)) else {
        return err(E_COMPILE, f.span, "`compile` before an equation that is not about two functions of its parameters");
    };
    // The compiler reads the names on its own.
    if f.replaces().is_none_or(|(a, b)| *a != *from || *b != *to) || from == to {
        return err(E_COMPILE, f.span, format!("`{from}` is not replaced by `{to}`"));
    }
    let (Some(a), Some(b)) = (globals.get(from.as_str()), globals.get(to.as_str())) else {
        return err(E_COMPILE, f.span, format!("`{from}` or `{to}` is not declared"));
    };
    let written = |k: &Kind| matches!(k, Kind::Fn { arity, constant: false, .. } if *arity == n);
    if !written(&a.kind) || !written(&b.kind) {
        return err(E_COMPILE, f.span, format!("`{from}` or `{to}` is not a function with a body and {n} parameters"));
    }
    let way = passed(&a.ty, n);
    if way.is_none() || way != passed(&b.ty, n) || a.lends != b.lends || !m.conv(&mut Ctx::default(), &a.ty, &b.ty)? {
        return err(E_COMPILE, f.span, format!("`{from}` and `{to}` have different types"));
    }
    Ok(())
}
