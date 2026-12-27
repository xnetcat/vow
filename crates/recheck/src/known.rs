//! What a type checked as, for the next place where the same term stands.
//!
//! The kernel writes the type of `P.p(x, x)` with one term for both parts, and that of a pair of these with that one twice. Read as a
//! tree it doubles with each `let`. So a type that was checked is not checked again where it cannot be different: it is a data type or a
//! builtin type applied to numbers, names of such types, variables and other types that are known here. Then its type depends on the
//! declarations, on the mode and on the types of these variables, and on nothing else. No `auto`, no proof, no call of a function is in it, so no fact of
//! the place counts.
//!
//! A term is found by its address. The table holds it, so that no other term gets that address.

use std::collections::HashMap;
use std::rc::Rc;

use vow_core::{Mult, Term, TermRef};

use crate::check::{Checker, Mode, Pos};
use crate::env::*;
use crate::machine::{Ctx, R};

/// The variables in one type. One with more of them is checked each time.
const MOST_VARIABLES: usize = 64;

/// What a variable is: its type and how it is bound.
type Bound = (TermRef, Mult);

struct Known {
    /// Holds the address.
    _term: TermRef,
    /// The indices of its variables, ascending.
    vars: Vec<u32>,
    /// What it is under which types of these.
    found: Vec<(Mode, Vec<Bound>, TermRef)>,
}

#[derive(Default)]
pub(crate) struct Types(HashMap<*const Term, Known, Fast>);

/// The type of the variable `idx` and how it is bound, if the type has no variables itself and the variable no value.
fn plain(c: &Checker, ctx: &Ctx, idx: u32) -> R<Option<Bound>> {
    let Some(e) = ctx.get(idx) else { return Ok(None) };
    Ok((e.def.is_none() && c.m.fv(&e.ty)? == 0).then(|| (e.ty.clone(), e.mult)))
}

impl Checker<'_> {
    fn is_type_name(&self, t: &Term) -> bool {
        let Term::Global { name, .. } = t else { return false };
        matches!(self.kind(name), Some(Kind::Data { .. } | Kind::DataPending | Kind::BuiltinType | Kind::Opaque))
    }

    /// Whether `t` is a data type or a builtin type, or one applied to arguments. That is no fact, and nothing in it can be computed to one.
    pub(crate) fn is_named_type(&self, mut t: &TermRef) -> bool {
        while let Term::App { fun, .. } = &**t {
            t = fun;
        }
        self.is_type_name(t)
    }

    /// The type of `t`, if it was found before for variables of the same types.
    pub(crate) fn type_known(&self, ctx: &Ctx, t: &TermRef, mode: Mode, pos: Pos) -> R<Option<TermRef>> {
        if pos != Pos::Other || Rc::strong_count(t) == 1 {
            return Ok(None);
        }
        let Some(k) = self.types.0.get(&Rc::as_ptr(t)) else { return Ok(None) };
        let mut here = Vec::with_capacity(k.vars.len());
        for idx in &k.vars {
            let Some(v) = plain(self, ctx, *idx)? else { return Ok(None) };
            here.push(v);
        }
        let same = |of: &[Bound]| of.iter().zip(&here).all(|((a, m), (b, n))| Rc::ptr_eq(a, b) && m == n);
        Ok(k.found.iter().find(|(m, of, _)| *m == mode && same(of)).map(|(_, _, ty)| ty.clone()))
    }

    /// Keeps that `t`, the global `head` applied to `args`, has the type `ty`, if this follows from what the module says.
    pub(crate) fn type_found(
        &mut self,
        ctx: &Ctx,
        t: &TermRef,
        (head, args): (&TermRef, &[TermRef]),
        mode: Mode,
        pos: Pos,
        ty: &TermRef,
    ) -> R<()> {
        // One that nothing else holds does not come again.
        if pos != Pos::Other || Rc::strong_count(t) == 1 || !self.is_type_name(head) || self.m.fv(ty)? != 0 {
            return Ok(());
        }
        let mut vars = Vec::new();
        for a in args {
            match &**a {
                Term::Int { .. } => {}
                Term::Global { .. } if self.is_type_name(a) => {}
                Term::Var { idx, .. } => vars.push(*idx),
                Term::App { .. } => match self.types.0.get(&Rc::as_ptr(a)) {
                    Some(k) => vars.extend_from_slice(&k.vars),
                    None => return Ok(()),
                },
                _ => return Ok(()),
            }
        }
        vars.sort_unstable();
        vars.dedup();
        if vars.len() > MOST_VARIABLES {
            return Ok(());
        }
        let mut of = Vec::with_capacity(vars.len());
        for idx in &vars {
            let Some(v) = plain(self, ctx, *idx)? else { return Ok(()) };
            of.push(v);
        }
        let k = self.types.0.entry(Rc::as_ptr(t)).or_insert_with(|| Known { _term: t.clone(), vars, found: Vec::new() });
        k.found.push((mode, of, ty.clone()));
        Ok(())
    }
}
