//! Strict positivity (LANGUAGE.md 5.3) and structural recursion (6.5), from the spec text.

use vow_core::builtins::{HANDLES, VEC};
use vow_core::{Term, TermRef};

use crate::env::{any_node, for_children, spine, Globals, Kind};
use crate::machine::{arm_binders, Machine, R};

/// Whether `field_ty`, the type of field number `field` (0-based) of a constructor of
/// `data` with `np` parameters, mentions `data` only as the whole type
/// `data(p1, .., pn)` on its own parameters in order, or as the type of the elements of a
/// field that is a builtin vector (of vectors ..) of them: a vector is a finite sequence, so
/// it is strictly positive in the type of its elements. What stands in the arguments of a
/// builtin type for ends of channels or stored functions is not looked at: such a type is read
/// as one set that does not depend on them.
pub(crate) fn positive(g: &Globals, field_ty: &TermRef, data: &str, np: usize, field: usize) -> bool {
    if !mentioned_outside_handles(g, field_ty, data) {
        return true;
    }
    let (mut h, mut args) = spine(field_ty);
    while args.len() == 1
        && matches!(&*h, Term::Global { name, .. }
            if &**name == VEC && matches!(g.get(&**name).map(|g| &g.kind), Some(Kind::BuiltinType)))
    {
        (h, args) = spine(&args[0]);
    }
    if !matches!(&*h, Term::Global { name, .. } if &**name == data) || args.len() != np {
        return false;
    }
    // Parameter `j` is the variable of index `field + np - 1 - j` in the field's scope.
    args.iter().enumerate().all(|(j, a)| match &**a {
        Term::Var { idx, .. } => usize::try_from(*idx).ok() == Some(field + np - 1 - j),
        _ => false,
    })
}

/// Whether `data` occurs in `t` when the arguments of the types in `HANDLES` are left out.
fn mentioned_outside_handles(g: &Globals, t: &TermRef, data: &str) -> bool {
    let builtin = |n: &str| matches!(g.get(n).map(|g| &g.kind), Some(Kind::BuiltinType));
    let mut open: Vec<&Term> = vec![t];
    while let Some(t) = open.pop() {
        let mut head = t;
        while let Term::App { fun, .. } = head {
            head = fun;
        }
        match head {
            Term::Global { name, .. } if &**name == data => return true,
            Term::Global { name, .. } if HANDLES.contains(&&**name) && builtin(name) => {}
            _ => for_children(t, &mut |c| open.push(c)),
        }
    }
    false
}

/// Whether `name` occurs anywhere in `t`.
pub(crate) fn mentions(t: &Term, name: &str) -> bool {
    any_node(t, &mut |n| matches!(n, Term::Global { name: g, .. } if &**g == name))
}

/// The walk for one candidate parameter `p`: `smaller[l]` says whether the variable of
/// level `l` is structurally smaller than parameter `p`.
struct Walk<'a, 'm> {
    m: &'a Machine<'m>,
    name: &'a str,
    arity: usize,
    p: usize,
    smaller: Vec<bool>,
}

impl Walk<'_, '_> {
    fn level_of(&self, t: &Term) -> Option<usize> {
        let Term::Var { idx, .. } = t else { return None };
        let i = usize::try_from(*idx).ok()?;
        self.smaller.len().checked_sub(i + 1)
    }

    fn is_smaller(&self, t: &Term) -> bool {
        self.level_of(t).is_some_and(|l| self.smaller.get(l).copied().unwrap_or(false))
    }

    fn under(&mut self, flags: &[bool], t: &TermRef) -> R<bool> {
        let n = self.smaller.len();
        self.smaller.extend_from_slice(flags);
        let r = self.ok(t);
        self.smaller.truncate(n);
        r
    }

    /// Whether every occurrence of the function in `t` is a call with at least `arity`
    /// arguments whose argument `p` is a smaller variable.
    fn ok(&mut self, t: &TermRef) -> R<bool> {
        let _g = self.m.enter()?;
        self.m.tick(1)?;
        match &**t {
            Term::Global { name, .. } => Ok(&**name != self.name),
            Term::App { .. } => {
                let (h, args) = spine(t);
                if let Term::Global { name, .. } = &*h {
                    if &**name == self.name && (args.len() < self.arity || !self.is_smaller(&args[self.p])) {
                        return Ok(false);
                    }
                } else if !self.ok(&h)? {
                    return Ok(false);
                }
                for a in &args {
                    if !self.ok(a)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Term::Var { .. }
            | Term::Type { .. }
            | Term::Int { .. }
            | Term::Hole { .. }
            | Term::Own { .. }
            | Term::Str { .. }
            | Term::Auto { .. }
            | Term::Float { .. } => Ok(true),
            Term::Pi { dom, cod, .. } => Ok(self.ok(dom)? && self.under(&[false], cod)?),
            Term::Lam { dom, body, .. } => Ok(self.ok(dom)? && self.under(&[false], body)?),
            Term::Let { ty, val, body, .. } => {
                if let Some(ty) = ty {
                    if !self.ok(ty)? {
                        return Ok(false);
                    }
                }
                Ok(self.ok(val)? && self.under(&[false], body)?)
            }
            Term::Eq { ty, lhs, rhs, .. } => Ok(self.ok(ty)? && self.ok(lhs)? && self.ok(rhs)?),
            Term::Refl { ty, val, .. } => Ok(self.ok(ty)? && self.ok(val)?),
            Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
                for x in [ty, lhs, rhs, motive, proof, base] {
                    if !self.ok(x)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Term::Match { scrut, scrut_ty, eq_name, motive, arms, .. } => {
                if !self.ok(scrut)? {
                    return Ok(false);
                }
                if let Some(s) = scrut_ty {
                    if !self.ok(s)? {
                        return Ok(false);
                    }
                }
                if let Some(m) = motive {
                    if !self.under(&[false], &m.body)? {
                        return Ok(false);
                    }
                }
                // Fields of a match on parameter `p` or on a smaller variable are smaller.
                let shrinks = self.level_of(scrut).is_some_and(|l| l == self.p) || self.is_smaller(scrut);
                for a in arms {
                    let mut flags = vec![shrinks; a.binders.len()];
                    if eq_name.is_some() {
                        flags.push(false);
                    }
                    debug_assert_eq!(flags.len() as u32, arm_binders(a, eq_name.is_some()));
                    if !self.under(&flags, &a.body)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Term::Loop { vars, ret, body, .. } => {
                for (i, v) in vars.iter().enumerate() {
                    if !self.under(&vec![false; i], &v.ty)? || !self.ok(&v.init)? {
                        return Ok(false);
                    }
                }
                Ok(self.ok(ret)? && self.under(&vec![false; vars.len()], body)?)
            }
            Term::Continue { args, .. } => {
                for a in args {
                    if !self.ok(a)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Term::Break { value, .. } => self.ok(value),
            Term::Field { scrut, .. } => self.ok(scrut),
        }
    }
}

/// For a total function `name` with `arity` parameters whose `body` mentions it: the first
/// parameter on which every recursive occurrence is a structurally smaller call, if any.
pub(crate) fn rec_arg(m: &Machine, name: &str, arity: usize, body: &TermRef) -> R<Option<usize>> {
    for p in 0..arity {
        let mut w = Walk { m, name, arity, p, smaller: vec![false; arity] };
        if w.ok(body)? {
            return Ok(Some(p));
        }
    }
    Ok(None)
}
