//! What the text of a function names, before anything is lowered.

use vow_core::{Arm, FnDecl, Name, Run, Span, Term};

/// Something in the text of a function.
pub enum Mention<'t, 'm> {
    /// A global, with the arguments that follow it. Those are mentioned by themselves, too.
    Global(&'t Name, &'m [&'t Term]),
    /// `par let` or `spawn`.
    Threads(&'static str),
    /// A match on a value of this data type, or an access to a field of it: the arms, and whether each binds
    /// an equation (`with`).
    Opened(&'t Name, &'t [Arm], bool),
}

/// Everything in `f` that matters here, in source order. Without recursion: the terms can be deep.
pub fn mentions<'t>(f: &'t FnDecl, found: &mut dyn FnMut(Mention<'t, '_>, Span)) {
    let mut todo: Vec<&'t Term> = vec![&*f.body, &*f.ret];
    todo.extend(f.params.iter().rev().map(|p| &*p.ty));
    let mut args: Vec<&'t Term> = Vec::new();
    while let Some(t) = todo.pop() {
        match t {
            Term::Global { name, span } => found(Mention::Global(name, &[]), *span),
            Term::Var { .. }
            | Term::Type { .. }
            | Term::Int { .. }
            | Term::Hole { .. }
            | Term::Own { .. }
            | Term::Str { .. }
            | Term::Auto { .. }
            | Term::LeftOut { .. }
            | Term::Float { .. } => {}
            Term::App { .. } => {
                args.clear();
                let mut head = t;
                while let Term::App { fun, arg, .. } = head {
                    args.push(arg);
                    head = fun;
                }
                todo.extend(&args);
                args.reverse();
                match head {
                    Term::Global { name, span } => found(Mention::Global(name, &args), *span),
                    other => todo.push(other),
                }
            }
            Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => todo.extend([&**body, dom]),
            Term::Let { ty, val, body, run, span, .. } => {
                match run {
                    Run::Here => {}
                    Run::WithNext => found(Mention::Threads("par let"), *span),
                    Run::Spawn => found(Mention::Threads("spawn"), *span),
                }
                todo.extend([&**body, val]);
                todo.extend(ty.as_deref());
            }
            Term::Eq { ty, lhs, rhs, .. } => todo.extend([&**rhs, lhs, ty]),
            Term::Refl { ty, val, .. } => todo.extend([&**val, ty]),
            Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => todo.extend([&**base, proof, motive, rhs, lhs, ty]),
            Term::Match { scrut, scrut_ty, motive, arms, eq_name, span, .. } => {
                let mut ty = scrut_ty.as_deref();
                while let Some(Term::App { fun, .. }) = ty {
                    ty = Some(fun);
                }
                if let Some(Term::Global { name, .. }) = ty {
                    found(Mention::Opened(name, arms, eq_name.is_some()), *span);
                }
                todo.extend(arms.iter().rev().map(|a| &*a.body));
                todo.extend(motive.iter().map(|m| &*m.body));
                todo.extend(scrut_ty.as_deref());
                todo.push(scrut);
            }
            Term::Loop { vars, ret, body, .. } => {
                todo.extend([&**body, ret]);
                todo.extend(vars.iter().rev().flat_map(|v| [&*v.init, &*v.ty]));
            }
            Term::Continue { args, .. } => todo.extend(args.iter().rev().map(|a| &**a)),
            Term::Break { value, .. } => todo.push(value),
            // These two and `LeftOut` are gone in a checked declaration: the kernel replaces them, and
            // `vow_recheck` refuses one that is left. So no call stays unseen here.
            Term::Field { scrut, .. } => todo.push(scrut),
            Term::ByType { args, .. } => todo.extend(args.iter().rev().map(|a| &**a)),
        }
    }
}
