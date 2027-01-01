//! Strict positivity (LANGUAGE.md 5.3) and structural recursion (6.5), from the spec text.

use std::rc::Rc;

use vow_core::builtins::{ARC, HANDLES, VEC};
use vow_core::{DataDecl, Term, TermRef};

use crate::env::{any_node, for_children, spine, var_occurs, Globals, Kind};
use crate::machine::{arm_binders, Machine, R};

/// What must not occur just anywhere in the type of a field.
#[derive(Clone, Copy)]
enum Watched<'a> {
    /// The data type that is declared.
    Data(&'a str),
    /// The variable of this index in the scope of the field: one of its parameters.
    Var(usize),
}

/// Whether `field_ty`, the type of field number `field` (0-based) of a constructor of
/// `data` with `np` parameters, mentions `data` only as the whole type
/// `data(p1, .., pn)` on its own parameters in order, or as an argument that a type *holds*,
/// again only so: the element type of a builtin vector (a finite sequence), or an argument for
/// a parameter in [`held`] of a data type. What stands in the arguments of a builtin type for
/// ends of channels or stored functions is not looked at: such a type is read as one set that
/// does not depend on them.
///
/// All of these are polynomials: each value has finitely many values of `data` in it, each made
/// before it. So the declaration describes a least set, and structural recursion ends.
pub(crate) fn positive(g: &Globals, field_ty: &TermRef, data: &str, np: usize, field: usize) -> bool {
    only_held(g, field_ty, data, np, field, Watched::Data(data))
}

/// For each parameter of `d`, whether `d` holds what is given for it: it is a type, no later
/// parameter depends on it, and every field mentions it only as [`positive`] allows for the data
/// type itself, or is it. `g` need not have `d`.
pub(crate) fn held(g: &Globals, d: &DataDecl) -> Rc<[bool]> {
    let np = d.params.len();
    let holds = |j: usize| {
        let is_type = matches!(&*d.params[j].ty, Term::Type { .. } | Term::Own { .. });
        let mut later = (j + 1..np).map(|k| (&d.params[k].ty, k - 1 - j));
        is_type
            && !later.any(|(ty, idx)| var_occurs(ty, idx))
            && d.ctors.iter().all(|c| {
                let mut fields = c.fields.iter().enumerate();
                fields.all(|(i, f)| only_held(g, &f.ty, &d.name, np, i, Watched::Var(i + np - 1 - j)))
            })
    };
    (0..np).map(holds).collect()
}

/// Walks the type `field_ty` through the arguments of the types in it, from the whole inwards, and
/// accepts `watched` only where everything around it holds it. No recursion: this also runs on
/// threads with a small stack.
fn only_held(g: &Globals, field_ty: &TermRef, data: &str, np: usize, field: usize, watched: Watched) -> bool {
    let is_var = |t: &Term, k: usize| matches!(t, Term::Var { idx, .. } if usize::try_from(*idx).ok() == Some(k));
    let mut open = vec![(field_ty.clone(), true)];
    while let Some((t, is_held)) = open.pop() {
        let (h, args) = spine(&t);
        match (&*h, watched) {
            (Term::Global { name, .. }, _) if **name == *data => {
                // Parameter `j` is the variable of index `field + np - 1 - j` in the field's scope.
                let itself = args.len() == np && args.iter().enumerate().all(|(j, a)| is_var(a, field + np - 1 - j));
                if !is_held || !itself {
                    return false;
                }
            }
            (Term::Global { name, .. }, _) => {
                let holds: Rc<[bool]> = match g.get(name).map(|g| &g.kind) {
                    Some(Kind::BuiltinType) if HANDLES.contains(&&**name) => continue,
                    // A finite number of values of its argument: any, or one.
                    Some(Kind::BuiltinType) if [VEC, ARC].contains(&&**name) => Rc::new([true]),
                    Some(Kind::Data { held, .. }) => held.clone(),
                    _ => Rc::new([]),
                };
                let whole = args.len() == holds.len();
                open.extend(args.into_iter().enumerate().map(|(i, a)| (a, is_held && whole && holds[i])));
            }
            (h, Watched::Var(w)) if is_var(h, w) && args.is_empty() => {
                if !is_held {
                    return false;
                }
            }
            _ if mentioned(g, &t, watched) => return false,
            _ => {}
        }
    }
    true
}

/// Whether `watched` occurs in `t`. For a data type the arguments of the types in `HANDLES` are
/// left out.
fn mentioned(g: &Globals, t: &TermRef, watched: Watched) -> bool {
    let data = match watched {
        Watched::Var(idx) => return var_occurs(t, idx),
        Watched::Data(data) => data,
    };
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
    /// It is the body of a loop with `arity` variables, and what is called again is the loop, with `continue`.
    rounds: bool,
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
            | Term::LeftOut { .. }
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
            // Its rounds are not those that are looked at.
            Term::Loop { .. } if self.rounds => Ok(true),
            Term::Loop { vars, ret, ends, body, .. } => {
                for (i, v) in vars.iter().enumerate() {
                    if !self.under(&vec![false; i], &v.ty)? || !self.ok(&v.init)? {
                        return Ok(false);
                    }
                }
                let new = vec![false; vars.len()];
                if let Some(m) = ends.measure() {
                    if !self.under(&new, m)? {
                        return Ok(false);
                    }
                }
                Ok(self.ok(ret)? && self.under(&new, body)?)
            }
            Term::Continue { args, .. } if self.rounds => Ok(args.get(self.p).is_some_and(|a| self.is_smaller(a))),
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
            Term::ByType { args: [a, b], .. } => Ok(self.ok(a)? && self.ok(b)?),
        }
    }
}

/// For a total function `name` with `arity` parameters whose `body` mentions it: the first
/// parameter on which every recursive occurrence is a structurally smaller call, if any.
pub(crate) fn rec_arg(m: &Machine, name: &str, arity: usize, body: &TermRef) -> R<Option<usize>> {
    for p in 0..arity {
        let mut w = Walk { m, name, arity, p, smaller: vec![false; arity], rounds: false };
        if w.ok(body)? {
            return Ok(Some(p));
        }
    }
    Ok(None)
}

/// The first of the `vars` variables of a loop with this body of which each round goes on with a part only.
pub(crate) fn rounds_take_apart(m: &Machine, vars: usize, body: &TermRef) -> R<Option<usize>> {
    for p in 0..vars {
        // No declaration has this name.
        let mut w = Walk { m, name: "", arity: vars, p, smaller: vec![false; vars], rounds: true };
        if w.ok(body)? {
            return Ok(Some(p));
        }
    }
    Ok(None)
}
