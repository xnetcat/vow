//! Rule 9 of LANGUAGE.md 7.2 where a type is not known yet: what is generic over `T: Type` may use a `T` any
//! number of times, and a function that owns or borrows an argument and returns a `T` keeps that argument when
//! `T` is a function type. The code that uses it cannot see this, so it is refused where `T` gets its type.
//!
//! There two types are compared: the one that the generic code sees, with a variable for what is given, and the one
//! with what is given. The second must not have a function result where the first hides that it is one.

use vow_core::builtins::{I64, PROC};
use vow_core::{Decl, Diag, Mult, Name, Span, Term, TermRef};
use vow_linear::codes::E_CAPTURED;

use crate::check::{Checker, Ctx};
use crate::globals::Kind;
use crate::term_util::spine;
use crate::value::{vvar, Head, Stuck, StuckArm, Val, V};

const MESSAGE: &str =
    "a type given here is a function type, and a function that returns it might keep the argument that it owns or borrows";

impl Checker<'_> {
    /// Whether the value `v`, with `d` variables in scope, is a function type or may become one: a type function with
    /// such a result, a `match` that is not decided and has such an arm, or the result of a proc type. A type
    /// variable is none, since it is looked at where it gets its type.
    pub(crate) fn may_be_function(&self, v: &V, d: usize) -> bool {
        match &**v {
            Val::Pi(..) => true,
            Val::Lam(_, _, _, c) => self.may_be_function(&self.ev.inst(c, vvar(d)), d + 1),
            Val::Neu(Head::Match(m), _) => {
                self.is_sort(&self.ev.inst(&m.motive, m.scrut.clone()), d)
                    && m.arms.iter().any(|a| {
                        let (body, k) = self.opened(m, a, d);
                        let field = matches!(&*body, Val::Neu(Head::Var(l), _) if (d..d + k).contains(l));
                        field || self.may_be_function(&body, d + k)
                    })
            }
            Val::Neu(Head::Elim(p), _) => self.may_be_function(&p[5], d),
            Val::Neu(Head::Global(name), args) => match self.type_function(name) {
                Some(body) => {
                    self.ends_in_function(body, &mut Vec::new(), &mut vec![name.clone()]) || args.iter().any(|a| self.may_be_function(a, d))
                }
                None => &**name == PROC && args.iter().any(|a| self.may_be_function(a, d)),
            },
            _ => false,
        }
    }

    /// The body of an arm of a stuck match with variables for its binders, and how many these are.
    fn opened(&self, m: &Stuck, a: &StuckArm, d: usize) -> (V, usize) {
        let k = a.binders.len() + usize::from(m.eq_name.is_some());
        let vars: Vec<V> = (d..d + k).map(vvar).collect();
        (self.ev.inst_n(&a.body, &vars), k)
    }

    /// Whether `ty` is a sort, or the type of functions that give types.
    fn is_sort(&self, ty: &V, d: usize) -> bool {
        match &**ty {
            Val::Type(_) | Val::Own => true,
            Val::Pi(_, _, _, c) => self.is_sort(&self.ev.inst(c, vvar(d)), d + 1),
            _ => false,
        }
    }

    /// The body of the `fn` with this name, if what it returns is a type.
    fn type_function(&self, name: &str) -> Option<&TermRef> {
        let g = self.ev.g.get(name)?;
        let (Kind::Fn { .. }, Some(d)) = (&g.kind, g.decl.as_deref()) else { return None };
        let f = d.fns().find(|f| *f.name == *name)?;
        let mut ret = &f.ret;
        while let Term::Pi { cod, .. } = &**ret {
            ret = cod;
        }
        let value = match &**ret {
            Term::Eq { .. } | Term::Var { .. } => true,
            Term::App { .. } | Term::Global { .. } => {
                let (head, _) = spine(ret);
                let Term::Global { name, .. } = head else { return Some(&f.body) };
                &**name == I64 || matches!(self.ev.g.get(name).and_then(|g| g.decl.as_deref()), Some(Decl::Data(_) | Decl::TypeConst(_)))
            }
            _ => false,
        };
        (!value).then_some(&f.body)
    }

    /// Whether the body `t` of a type function that is not unfolded, being recursive or `decreases`, has a function
    /// type at one of its ends. `fields` says for each variable that is bound in it whether it is a field.
    fn ends_in_function(&self, t: &Term, fields: &mut Vec<bool>, seen: &mut Vec<Name>) -> bool {
        let depth = fields.len();
        let found = match t {
            Term::Pi { .. } => true,
            Term::Lam { body, .. } => {
                fields.push(false);
                self.ends_in_function(body, fields, seen)
            }
            Term::Let { val, body, .. } => {
                let value = self.ends_in_function(val, fields, seen);
                fields.push(false);
                value || self.ends_in_function(body, fields, seen)
            }
            Term::Match { arms, eq_name, .. } => arms.iter().any(|a| {
                fields.resize(depth + a.binders.len() + usize::from(eq_name.is_some()), true);
                let found = self.ends_in_function(&a.body, fields, seen);
                fields.truncate(depth);
                found
            }),
            Term::EqElim { base, .. } => self.ends_in_function(base, fields, seen),
            Term::Var { idx, .. } => depth.checked_sub(*idx as usize + 1).is_some_and(|l| fields[l]),
            Term::App { .. } | Term::Global { .. } => {
                let (head, args) = spine(t);
                let own = match head {
                    Term::Global { name, .. } if seen.contains(name) => false,
                    Term::Global { name, .. } => {
                        seen.push(name.clone());
                        self.type_function(name).is_some_and(|b| self.ends_in_function(b, &mut Vec::new(), seen))
                    }
                    _ => self.ends_in_function(head, fields, seen),
                };
                own || args.iter().any(|(a, _)| self.ends_in_function(a, fields, seen))
            }
            _ => false,
        };
        fields.truncate(depth);
        found
    }

    /// Whether `given` has somewhere a function that owns or borrows an argument and has a function as its result,
    /// where `seen` does not show that the result is one. `held` says that this is the result of such a function.
    fn hides(&self, ctx: &Ctx, d: usize, held: bool, seen: &V, given: &V) -> bool {
        if held && !self.may_be_function(seen, d) && self.may_be_function(given, d) {
            return true;
        }
        match (&**seen, &**given) {
            (Val::Pi(_, _, a, c), Val::Pi(m, _, b, e)) => {
                // The variables of these types are not in `ctx`, so that nothing is known of theirs.
                let unknown = matches!(&**b, Val::Neu(Head::Var(l), _) if *l >= ctx.depth());
                let owns = matches!(m, Mult::Linear | Mult::Ref) && (unknown || self.is_linear(ctx, b));
                self.hides(ctx, d, false, a, b)
                    || self.hides(ctx, d + 1, held || owns, &self.ev.inst(c, vvar(d)), &self.ev.inst(e, vvar(d)))
            }
            (Val::Lam(_, _, _, c), Val::Lam(_, _, _, e)) => {
                self.hides(ctx, d + 1, false, &self.ev.inst(c, vvar(d)), &self.ev.inst(e, vvar(d)))
            }
            (Val::Eq(a, b, c), Val::Eq(x, y, z)) => [(a, x), (b, y), (c, z)].iter().any(|(s, g)| self.hides(ctx, d, false, s, g)),
            // The code may find out which arm it is.
            (Val::Neu(Head::Match(m), _), Val::Neu(Head::Match(n), _)) if m.arms.len() == n.arms.len() => {
                m.arms.iter().zip(&n.arms).any(|(a, b)| {
                    let ((s, k), (g, _)) = (self.opened(m, a, d), self.opened(n, b, d));
                    self.hides(ctx, d + k, held, &s, &g)
                })
            }
            (Val::Neu(Head::Match(m), _), _) => m.arms.iter().any(|a| {
                let (s, k) = self.opened(m, a, d);
                self.hides(ctx, d + k, held, &s, given)
            }),
            (Val::Neu(Head::Global(f), a), _) if self.type_function(f).is_some() => {
                // What such a call becomes is not computed: any function in what it is now counts as hidden.
                let same = matches!(&**given, Val::Neu(Head::Global(g), b) if g == f && !b.iter().any(|b| self.may_be_function(b, d)));
                !same && (a.iter().any(|a| self.may_be_function(a, d)) || self.keeps(d, held, given))
            }
            (Val::Neu(Head::Global(f), a), Val::Neu(Head::Global(g), b)) if f == g && a.len() == b.len() => {
                let held = held && &**f == PROC;
                a.iter().zip(b).any(|(s, g)| self.hides(ctx, d, held, s, g))
            }
            _ => false,
        }
    }

    /// Whether `v` has anywhere a function that owns or borrows an argument and returns a function.
    fn keeps(&self, d: usize, held: bool, v: &V) -> bool {
        match &**v {
            Val::Pi(m, _, b, e) => {
                held || self.keeps(d, false, b) || {
                    let owns = matches!(m, Mult::Linear | Mult::Ref);
                    self.keeps(d + 1, owns, &self.ev.inst(e, vvar(d)))
                }
            }
            Val::Neu(Head::Global(f), a) if self.type_function(f).is_some() => a.iter().any(|a| self.may_be_function(a, d)),
            _ => held && self.may_be_function(v, d),
        }
    }

    /// The types `tys`, each in scope of `seen` and of those before it: whether one hides a function when the
    /// variables have the values `given`. The rest of both environments are variables that are new.
    fn telescope_hides(&self, ctx: &Ctx, tys: &[TermRef], mut seen: Vec<V>, mut given: Vec<V>, values: Option<&[V]>) -> bool {
        let new = ctx.depth() + tys.len() + seen.len();
        for (i, (d, ty)) in (new..).zip(tys).enumerate() {
            if self.hides(ctx, d, false, &self.ev.eval(&seen, ty), &self.ev.eval(&given, ty)) {
                return true;
            }
            seen.push(vvar(d));
            given.push(values.and_then(|v| v.get(i)).cloned().unwrap_or_else(|| vvar(d)));
        }
        false
    }

    fn refuse_hidden(&mut self, span: Span) {
        let d = Diag::new(E_CAPTURED, span, MESSAGE)
            .note("hint: let this call give a value that is no function, such as a number or a data value, and write the function that uses it after the call");
        match &self.aside {
            Some(aside) => aside.borrow_mut().push(d),
            None => self.diags.push(d),
        }
    }

    /// The call at `at` of a function of the type `whole` with the arguments `vals`, a value that no type depends on
    /// being left out as something bad.
    pub(crate) fn call_hides(&mut self, ctx: &Ctx, whole: &V, vals: &[(V, Span)], at: Span) {
        let first = ctx.depth();
        if !vals.iter().any(|(v, _)| self.may_be_function(v, first)) {
            return;
        }
        let (mut seen, mut given, mut d) = (whole.clone(), whole.clone(), first);
        while let (Val::Pi(_, _, a, c), Val::Pi(_, _, b, e)) = (&*seen.clone(), &*given.clone()) {
            let arg = vals.get(d - first);
            if self.hides(ctx, d, false, a, b) {
                return self.refuse_hidden(arg.map_or(at, |a| a.1));
            }
            seen = self.ev.inst(c, vvar(d));
            given = self.ev.inst(e, arg.map_or_else(|| vvar(d), |a| a.0.clone()));
            d += 1;
        }
        if self.hides(ctx, d, false, &seen, &given) {
            self.refuse_hidden(at);
        }
    }

    /// The fields `tys` of a value whose data type has the arguments `args`.
    pub(crate) fn fields_hide(&mut self, ctx: &Ctx, args: &[V], tys: &[TermRef], at: Span) {
        let d = ctx.depth();
        if args.iter().any(|a| self.may_be_function(a, d)) {
            let seen = (0..args.len()).map(|i| vvar(d + tys.len() + i)).collect();
            if self.telescope_hides(ctx, tys, seen, args.to_vec(), None) {
                self.refuse_hidden(at);
            }
        }
    }

    /// The variables of a loop with the types `tys`, in scope of `outer`, get the values `vals`.
    pub(crate) fn round_hides(&mut self, ctx: &Ctx, outer: &[V], tys: &[TermRef], vals: &[V], at: Span) {
        let d = ctx.depth();
        if vals.iter().any(|v| self.may_be_function(v, d)) && self.telescope_hides(ctx, tys, outer.to_vec(), outer.to_vec(), Some(vals)) {
            self.refuse_hidden(at);
        }
    }

    /// `Eq.elim` takes what has the type `motive(from)` for something of the type `motive(to)`.
    pub(crate) fn elim_hides(&mut self, ctx: &Ctx, motive: &V, [from, to]: [&V; 2], [before, after]: [&V; 2], at: Span) {
        let d = ctx.depth();
        if self.may_be_function(from, d) || self.may_be_function(to, d) {
            let seen = self.ev.apply(&self.ev.apply(motive, vvar(d)), vvar(d + 1));
            if self.hides(ctx, d + 2, false, &seen, before) || self.hides(ctx, d + 2, false, &seen, after) {
                self.refuse_hidden(at);
            }
        }
    }
}
