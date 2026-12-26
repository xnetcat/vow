//! Running kernel work on a thread with a large stack.
//!
//! The checker, the evaluator and the printers recurse over terms and values, and the
//! parser may produce terms nested thousands deep. Rather than rewrite every traversal
//! with an explicit stack, every public entry point runs on a big-stack thread
//! (`vow_core::stack`, shared with the other crates so that none of them spawns a second
//! thread when called from another's); declarations nested more deeply than
//! `MAX_NESTING` are rejected with `E2026` before any recursion that depends on their
//! depth. A driver avoids the cost of a thread per call by wrapping its whole run in
//! [`vow_core::stack::run_program`].

use vow_core::Term;

pub use vow_core::stack::with_big_stack;

/// The deepest term nesting a declaration may have.
pub(crate) const MAX_NESTING: usize = 20_000;

/// Runs a kernel entry point with a big stack: directly on a big-stack thread, otherwise
/// on a new one while the caller waits.
pub(crate) fn on_big_stack<R>(f: impl FnOnce() -> R) -> R {
    // SAFETY: the only closures that take this path are the kernel's own entry points.
    // They capture kernel data (`Env`, terms, declarations: `Rc` and `RefCell`) and the
    // caller's `&dyn Fn` hash lookup, which is only called, never dropped or moved, on
    // the other thread. The kernel keeps no thread-local state and holds no locks.
    unsafe { vow_core::stack::on_big_stack(f) }
}

/// The nesting depth of `t`.
pub(crate) fn nesting(t: &Term) -> usize {
    let n = |t: &Term| nesting(t);
    1 + match t {
        Term::Var { .. }
        | Term::Global { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::LeftOut { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => 0,
        Term::Loop { vars, ret, ends, body, .. } => {
            let rest = n(ret).max(n(body)).max(ends.measure().map_or(0, |m| n(m)));
            vars.iter().map(|v| n(&v.ty).max(n(&v.init))).max().unwrap_or(0).max(rest)
        }
        Term::Continue { args, .. } => args.iter().map(|a| n(a)).max().unwrap_or(0),
        Term::Break { value, .. } => n(value),
        Term::Field { scrut, .. } => n(scrut),
        Term::ByType { args: [a, b], .. } => n(a).max(n(b)),
        Term::Pi { dom, cod: b, .. } | Term::Lam { dom, body: b, .. } => n(dom).max(n(b)),
        Term::App { fun, arg, .. } => n(fun).max(n(arg)),
        Term::Let { ty, val, body, .. } => ty.as_deref().map_or(0, n).max(n(val)).max(n(body)),
        Term::Eq { ty, lhs, rhs, .. } => n(ty).max(n(lhs)).max(n(rhs)),
        Term::Refl { ty, val, .. } => n(ty).max(n(val)),
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            [ty, lhs, rhs, motive, proof, base].iter().map(|x| n(x)).max().unwrap_or(0)
        }
        Term::Match { scrut, scrut_ty, motive, arms, .. } => n(scrut)
            .max(scrut_ty.as_deref().map_or(0, n))
            .max(motive.as_ref().map_or(0, |m| n(&m.body)))
            .max(arms.iter().map(|a| n(&a.body)).max().unwrap_or(0)),
    }
}
