//! The arm `_` of a `match` (LANGUAGE.md 3.4): it stands for the constructors without an
//! arm of their own. The kernel replaces it with one arm for each of them before it checks
//! anything, so that the elaborated term, which the ownership checker, the second checker and
//! the compiler see, has an arm for every constructor.
//!
//! A field that such an arm would lose must not be linear. (When the match only borrows its
//! value, nothing is lost.)
//!
//! In the same way an arm gets the fields that it leaves out at the end, which must be ghost
//! proofs of propositions.

use std::borrow::Cow;

use vow_core::builtins::{BOOL, I64};
use vow_core::{Arm, DataDecl, Diag, Mult, Name, Param, Term};

use crate::auto::is_global;
use crate::check::{Checker, Ctx, R};
use crate::codes::*;
use crate::term_util::{map_free, tree_size};
use crate::value::{vvar, Val, V};

/// The constructor names of arms that stand for the rest: as a program writes it, and as the
/// parser writes it where it may be that there is no rest.
const REST: &str = "_";
const REST_IF_ANY: &str = "%_";

/// Nodes that the arms `_` of one declaration may add to it, and values that its `?` may free.
pub(crate) const MAX_COPIED: u64 = 200_000;

/// How deep the constructors of a proposition may be nested in each other.
const MAX_PROPOSITION: u32 = 2;

/// Whether a field is an equation of numbers or truth values: `auto` uses it without a name.
pub(crate) fn is_fact(f: &Param) -> bool {
    f.mult == Mult::Ghost && matches!(&*f.ty, Term::Eq { ty, .. } if is_global(ty, BOOL) || is_global(ty, I64))
}

impl Checker<'_> {
    /// `arms` of a match on a `data` applied to `args`, with the arms `_` replaced, and with
    /// all fields where an arm leaves out the last ones, which only prove something. `proof`
    /// is whether an arm also binds the equation of the match.
    pub(crate) fn all_arms<'a>(
        &mut self,
        ctx: &mut Ctx,
        (name, data, args): (&Name, &DataDecl, &[V]),
        arms: &'a [Arm],
        proof: bool,
        borrowed: bool,
    ) -> R<Cow<'a, [Arm]>> {
        let is_rest = |a: &Arm| matches!(&*a.ctor, REST | REST_IF_ANY);
        let mut arms = Cow::Borrowed(arms);
        for i in 0..arms.len() {
            let a = &arms[i];
            let fields = data.ctors.iter().find(|c| c.name == a.ctor).map_or(&[][..], |c| &c.fields);
            let left_out = fields.get(a.binders.len()..).unwrap_or(&[]);
            if !left_out.is_empty()
                && left_out.iter().all(|f| f.mult == Mult::Ghost)
                && self.only_prove(fields, a.binders.len(), args, ctx.depth(), MAX_PROPOSITION)
            {
                let n = u32::try_from(left_out.len()).unwrap_or(u32::MAX);
                let mut a = a.clone();
                a.binders.resize(fields.len(), Name::from("_"));
                a.body = map_free(&a.body, u32::from(proof), &|v| v.saturating_add(n));
                arms.to_mut()[i] = a;
            }
        }
        let Some(rest) = arms.iter().find(|a| is_rest(a)) else { return Ok(arms) };
        let missing: Vec<usize> = (0..data.ctors.len()).filter(|&i| !arms.iter().any(|a| a.ctor == data.ctors[i].name)).collect();
        if missing.is_empty() && &*rest.ctor == REST {
            return self.err(E_REST_USELESS, rest.span, format!("the arm `_` is never reached: every constructor of `{name}` has an arm"));
        }
        let size = tree_size(&rest.body, MAX_COPIED);
        self.copied = self.copied.saturating_add(size.saturating_mul(missing.len().saturating_sub(1) as u64));
        if self.copied > MAX_COPIED {
            let d = Diag::new(
                E_REST_TOO_LARGE,
                rest.span,
                "the arms `_` of this declaration stand for too much text: each is checked once for every constructor it covers",
            );
            self.diags.push(d.note("move the body of the arm into a function"));
            return Err(());
        }
        let mut lost = Vec::new();
        let mut out: Vec<Arm> = arms.iter().filter(|a| !is_rest(a)).cloned().collect();
        for i in missing {
            let c = &data.ctors[i];
            if !borrowed {
                lost.extend(self.linear_field(ctx, data, i, args).map(|f| (c.name.clone(), f)));
            }
            let n = u32::try_from(c.fields.len()).unwrap_or(u32::MAX);
            let body = map_free(&rest.body, u32::from(proof), &|v| v.saturating_add(n));
            out.push(Arm {
                ctor: c.name.clone(),
                binders: vec![Name::from("_"); c.fields.len()],
                mults: Vec::new(),
                body,
                span: rest.span,
            });
        }
        if let Some((ctor, field)) = lost.first() {
            let mut d = Diag::new(
                E_REST_LINEAR,
                rest.span,
                format!("the arm `_` would lose the field `{field}` of `{ctor}`, which must be used exactly once"),
            );
            let names: Vec<String> = lost.iter().map(|(c, _)| format!("`{c}`")).collect();
            d = d.note(format!("write an arm for {}", names.join(", ")));
            self.diags.push(d);
            return Err(());
        }
        Ok(Cow::Owned(out))
    }

    /// Whether the fields from `from` on of a constructor, in a value of its data type applied
    /// to `args`, are propositions. Variables from the level `depth` on are free.
    fn only_prove(&self, fields: &[Param], from: usize, args: &[V], depth: usize, nested: u32) -> bool {
        let mut env = args.to_vec();
        fields.iter().enumerate().all(|(i, f)| {
            let ok = i < from || self.is_proposition(&self.ev.eval(&env, &f.ty), depth + i, nested);
            env.push(vvar(depth + i));
            ok
        })
    }

    /// Whether a value of type `ty` says no more than that something holds: an equation, a
    /// function to such types, or a data type with one constructor that has only such fields.
    /// Nothing is lost with it but a proof, which a program that needs it gives a name.
    fn is_proposition(&self, ty: &V, depth: usize, nested: u32) -> bool {
        match &**ty {
            Val::Eq(..) => true,
            Val::Pi(_, _, _, c) => self.is_proposition(&self.ev.inst(c, vvar(depth)), depth + 1, nested),
            _ => match self.data_type(ty) {
                Some((_, d, args)) if nested > 0 => {
                    matches!(d.ctors.as_slice(), [c] if !c.fields.is_empty() && self.only_prove(&c.fields, 0, args, depth, nested - 1))
                }
                _ => false,
            },
        }
    }

    /// Reports a variable `name` of a pattern, unused, for a field of type `ty` that has a
    /// constructor of this name: `cons(x, nil)` matches every list with a first element.
    pub(crate) fn looks_like_constructor(&mut self, name: &Name, ty: &V, arm: &Arm) -> R<()> {
        let Some((data, decl, _)) = self.data_type(ty) else { return Ok(()) };
        if decl.ctors.len() < 2 || !decl.ctors.iter().any(|c| c.name == *name && c.fields.is_empty()) {
            return Ok(());
        }
        let d = Diag::new(
            E_VARIABLE_IS_CTOR,
            arm.span,
            format!(
                "`{name}` in this pattern is a variable, which takes every `{data}` and is not used, not the constructor `{data}.{name}`"
            ),
        );
        self.diags.push(d.note(format!("write `{name}()` for the constructor, or `_` for any value")));
        Err(())
    }

    /// The first field of the constructor `i` that is linear in a value of `data` applied to
    /// `args`.
    pub(crate) fn linear_field(&mut self, ctx: &mut Ctx, data: &DataDecl, i: usize, args: &[V]) -> Option<Name> {
        let mut env: Vec<V> = args.to_vec();
        let base = ctx.depth();
        let mut found = None;
        for f in &data.ctors.get(i)?.fields {
            let ty = self.ev.eval(&env, &f.ty);
            if f.mult != Mult::Ghost && self.is_linear(ctx, &ty) {
                found = Some(f.name.clone());
                break;
            }
            env.push(vvar(ctx.depth()));
            ctx.push_var(f.name.clone(), f.mult, ty);
        }
        ctx.pop(ctx.depth() - base);
        found
    }
}
