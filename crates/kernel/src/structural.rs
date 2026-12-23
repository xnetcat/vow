//! Syntactic checks: structural recursion (section 5.7) and strict positivity in its
//! restricted v0 form (section 5.4). Both are conservative: when unsure they reject.

use vow_core::Term;

use crate::term_util::{arm_binds, mentions_global, spine};

/// For a `fn` named `name` with `nparams` parameters, returns `Ok(None)` when `body` does
/// not mention `name`, `Ok(Some(i))` when every mention is a call that is at least fully
/// applied and whose `i`th argument is a variable bound by a match arm on parameter `i`
/// (or on a variable already known to be smaller), and `Err` otherwise.
pub(crate) fn find_rec_arg(name: &str, nparams: usize, body: &Term) -> Result<Option<usize>, ()> {
    if !mentions_global(body, name) {
        return Ok(None);
    }
    for p in 0..nparams {
        let mut smaller = Vec::new();
        if decreasing(name, nparams, p, body, nparams, &mut smaller) {
            return Ok(Some(p));
        }
    }
    Err(())
}

/// `depth` is the number of variables in scope (parameters are levels `0..nparams`).
/// `smaller` holds the levels of the variables structurally smaller than parameter `p`.
fn decreasing(f: &str, n: usize, p: usize, t: &Term, depth: usize, smaller: &mut Vec<usize>) -> bool {
    let go = |t: &Term, depth: usize, smaller: &mut Vec<usize>| decreasing(f, n, p, t, depth, smaller);
    match t {
        Term::Var { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => true,
        Term::Loop { vars, ret, body, .. } => {
            vars.iter().enumerate().all(|(i, v)| go(&v.ty, depth + i, smaller) && go(&v.init, depth, smaller))
                && go(ret, depth, smaller)
                && go(body, depth + vars.len(), smaller)
        }
        Term::Continue { args, .. } => args.iter().all(|a| go(a, depth, smaller)),
        Term::Break { value, .. } => go(value, depth, smaller),
        Term::Field { scrut, .. } => go(scrut, depth, smaller),
        Term::Global { name, .. } => &**name != f,
        Term::App { .. } => {
            let (head, args) = spine(t);
            if let Term::Global { name, .. } = head {
                if &**name == f {
                    if args.len() < n {
                        return false;
                    }
                    let small = match &**args[p].0 {
                        Term::Var { idx, .. } => {
                            let i = *idx as usize;
                            i < depth && smaller.contains(&(depth - 1 - i))
                        }
                        _ => false,
                    };
                    return small && args.iter().all(|(a, _)| go(a, depth, smaller));
                }
            }
            go(head, depth, smaller) && args.iter().all(|(a, _)| go(a, depth, smaller))
        }
        Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => {
            go(dom, depth, smaller) && go(body, depth + 1, smaller)
        }
        Term::Let { ty, val, body, .. } => {
            ty.as_ref().is_none_or(|ty| go(ty, depth, smaller))
                && go(val, depth, smaller)
                && go(body, depth + 1, smaller)
        }
        Term::Eq { ty, lhs, rhs, .. } => {
            go(ty, depth, smaller) && go(lhs, depth, smaller) && go(rhs, depth, smaller)
        }
        Term::Refl { ty, val, .. } => go(ty, depth, smaller) && go(val, depth, smaller),
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            [ty, lhs, rhs, motive, proof, base].iter().all(|x| go(x, depth, smaller))
        }
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, .. } => {
            if !go(scrut, depth, smaller)
                || !scrut_ty.as_ref().is_none_or(|s| go(s, depth, smaller))
                || !motive.as_ref().is_none_or(|m| go(&m.body, depth + 1, smaller))
            {
                return false;
            }
            let shrinks = match &**scrut {
                Term::Var { idx, .. } => {
                    let i = *idx as usize;
                    i < depth && {
                        let l = depth - 1 - i;
                        l == p || smaller.contains(&l)
                    }
                }
                _ => false,
            };
            arms.iter().all(|a| {
                let saved = smaller.len();
                if shrinks {
                    // The fields, not the equation binder, are smaller.
                    smaller.extend(depth..depth + a.binders.len());
                }
                let ok = go(&a.body, depth + arm_binds(a, eq_name.is_some()), smaller);
                smaller.truncate(saved);
                ok
            })
        }
    }
}

/// Positivity for field `field_idx` of a data type `data` with `nparams` parameters: the
/// type either does not mention `data`, or is exactly `data` applied to its own
/// parameters in order, or is a vector (`is_vec` says which global that is) of such a type,
/// or a vector of such vectors and so on. A vector of `X` is a finite sequence of values of
/// `X`, so it has no use of `X` to the left of an arrow (docs/v2/types.md, section 3).
pub(crate) fn positive(t: &Term, data: &str, nparams: usize, field_idx: usize, is_vec: &dyn Fn(&str) -> bool) -> bool {
    if !mentions_global(t, data) {
        return true;
    }
    let (head, args) = spine(t);
    if let (Term::Global { name, .. }, [(elem, _)]) = (head, args.as_slice()) {
        if &**name != data && is_vec(name) {
            return positive(elem, data, nparams, field_idx, is_vec);
        }
    }
    matches!(head, Term::Global { name, .. } if &**name == data)
        && args.len() == nparams
        && args.iter().enumerate().all(|(j, (a, _))| {
            matches!(&***a, Term::Var { idx, .. } if *idx as usize == field_idx + nparams - 1 - j)
        })
}
