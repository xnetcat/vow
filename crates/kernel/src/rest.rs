//! The arm `_` of a `match` (LANGUAGE.md 3.4): it stands for the constructors without an
//! arm of their own. The kernel replaces it with one arm for each of them before it checks
//! anything, so that the elaborated term, which the ownership checker, the second checker and
//! the compiler see, has an arm for every constructor.
//!
//! A field that such an arm would lose must not be linear. (When the match only borrows its
//! value, nothing is lost.)
//!
//! `other => ..` as the last arm gives the value a name there. For a value that may be copied or is
//! borrowed that is another name of what is matched on. An owned one is taken apart by the match,
//! so each arm made here puts it together again from its fields.
//!
//! In the same way an arm gets the fields that it leaves out at the end, which must be ghost
//! proofs of propositions.

use std::borrow::Cow;
use std::rc::Rc;

use vow_core::builtins::{BOOL, EACH, I64};
use vow_core::rewrite::Slot;
use vow_core::{Arm, CtorDecl, DataDecl, Diag, Mult, Name, Param, Run, Span, Term, TermRef};

use crate::auto::is_global;
use crate::check::{Checker, Ctx, Mode, R};
use crate::codes::*;
use crate::term_util::{map_free, map_vars, mk, tree_size, walk};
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

/// The arms of a match whose last one may give the value a name.
pub(crate) enum Named<'a> {
    Arms(Cow<'a, [Arm]>),
    /// What to check in the place of the match.
    Instead(TermRef),
}

/// The name of a value that a `with` or a last arm looks at more than once.
pub(crate) const FIRST: &str = "%with";

/// Whether [`named_first`] gave the value `t` its name.
pub(crate) fn is_named_first(ctx: &Ctx, t: &Term) -> bool {
    let Term::Var { idx, .. } = t else { return false };
    ctx.names.iter().rev().nth(*idx as usize).is_some_and(|n| &**n == FIRST)
}

/// The match `t` on `scrut` as `let name = scrut; match name { .. }`, whose arms have the equation that each has in a match on a
/// variable.
pub(crate) fn named_first(t: &Term, scrut: &TermRef, name: &Name, span: Span) -> TermRef {
    let mut body = map_free(&mk(t.clone()), 0, &|v| v.saturating_add(1));
    if let Term::Match { scrut, eq_name, arms, .. } = Rc::make_mut(&mut body) {
        *scrut = mk(Term::Var { idx: 0, span: scrut.span() });
        if eq_name.is_none() {
            *eq_name = Some("_".into());
            arms.iter_mut().for_each(|a| a.body = map_free(&a.body, 0, &|v| v.saturating_add(1)));
        }
    }
    mk(Term::Let { mult: Mult::Many, name: name.clone(), ty: None, val: scrut.clone(), body, run: Run::Here, span })
}

impl Checker<'_> {
    /// Whether `match ref scrut` lends an owned variable. Of a value that may be copied there is
    /// nothing to lend, and a value that nothing owns would be lost.
    pub(crate) fn lends_whole(&mut self, ctx: &Ctx, (scrut, arms): (&Term, &[Arm]), (se, sty): (&Term, &V), mode: Mode) -> R<bool> {
        if mode == Mode::Ghost || !self.is_linear(ctx, sty) {
            return Ok(false);
        }
        if let Term::Var { .. } = se {
            return Ok(true);
        }
        // `for x in v`, where nobody wrote a `match`.
        if let [Arm { ctor, binders, .. }] = arms {
            if &**ctor == EACH {
                let of = self.show(ctx, sty);
                let x = binders.first().map_or("x", |x| &**x);
                let message = format!("`for {x} in ..` looks at values that the variable owns: expected an `at` that gives copies or lends, found a new value of the owned type `{of}` in each round");
                let hint = "hint: let `at` lend a part, `-> ref T`; or count with `for i in 0..n`, give the value of `at` a name with `let`, and free it in the round";
                self.diags.push(Diag::new(E_LENDS_NOTHING, scrut.span(), message).note(hint));
                return Err(());
            }
        }
        let message = "`match ref` looks at a value that something else owns: expected a variable or a part of one, found a new value";
        let d = Diag::new(E_LENDS_NOTHING, scrut.span(), message);
        self.diags.push(d.note("hint: `match` without `ref` takes it apart, and `let` gives it an owner"));
        Err(())
    }

    /// The arms of the match `t`, whose value is `se` of the type `sty`, with the name that the last
    /// one gives it replaced by the value, unless the match takes the value apart.
    pub(crate) fn named_rest<'a>(&mut self, ctx: &Ctx, t: &'a Term, (se, sty): (&Term, &V), borrow: bool, mode: Mode) -> R<Named<'a>> {
        let Term::Match { scrut, eq_name, arms, span, .. } = t else { return Err(()) };
        let Some((last, before)) = arms.split_last() else { return Ok(Named::Arms(Cow::Borrowed(arms))) };
        let (REST | REST_IF_ANY, [name]) = (&*last.ctor, last.binders.as_slice()) else { return Ok(Named::Arms(Cow::Borrowed(arms))) };
        if let Some((data, decl, _)) = self.data_type(sty) {
            if decl.ctors.iter().any(|c| c.name == *name) {
                let message = format!("`{name}` is a constructor of `{data}`, but this arm uses it as the name of the value");
                return self.err(E_REST_IS_CTOR, last.span, message);
            }
        }
        let proof = u32::from(eq_name.is_some());
        let used = {
            let mut n = 0u64;
            walk(&last.body, proof, &mut |t, k| n += u64::from(matches!(t, Term::Var { idx, .. } if *idx == k)));
            n
        };
        let owned = !borrow && self.is_linear(ctx, sty);
        if mode == Mode::Runtime && used > 0 && !owned && !borrow && !matches!(se, Term::Var { .. }) {
            self.find(last.span, Slot::Rest, |_| ("value".into(), false));
            return Ok(Named::Instead(named_first(t, scrut, name, *span)));
        }
        let mut arms = before.to_vec();
        if owned && used > 0 && mode == Mode::Runtime {
            arms.push(last.clone());
        } else {
            self.find(last.span, Slot::Rest, |_| ("place".into(), false));
            let body = self.in_place_of_name(&last.body, proof, scrut, last.span)?;
            arms.push(Arm { binders: Vec::new(), body, ..last.clone() });
        }
        Ok(Named::Arms(Cow::Owned(arms)))
    }

    /// `body` with `scrut` for the variable that the arm of a match on it binds, under `proof` more.
    fn in_place_of_name(&mut self, body: &TermRef, proof: u32, scrut: &TermRef, span: Span) -> R<TermRef> {
        let mut used = 0u64;
        walk(body, proof, &mut |t, k| used += u64::from(matches!(t, Term::Var { idx, .. } if *idx == k)));
        self.copied = self.copied.saturating_add(tree_size(scrut, MAX_COPIED).saturating_mul(used));
        self.not_too_large(span)?;
        Ok(map_vars(body, proof, &|r, k, span| match r.checked_sub(1) {
            None => {
                let mut place = map_free(scrut, 0, &|v| v.saturating_add(k));
                // What is wrong with the place is reported where the name is used.
                if let Term::ByType { span: at, .. } = Rc::make_mut(&mut place) {
                    *at = span;
                }
                place
            }
            Some(n) => mk(Term::Var { idx: n.saturating_add(k), span }),
        }))
    }

    /// The body of `for x in v`, where the match `t` gives an element of the type `ty` the name `x`: a
    /// variable if it may be copied, else another name of the place in `v`, which goes on owning it.
    pub(crate) fn named_element(&mut self, ctx: &Ctx, t: &Term, ty: &V, mode: Mode) -> R<TermRef> {
        let Term::Match { scrut, arms, span, .. } = t else { return Err(()) };
        let [Arm { binders, body, .. }] = arms.as_slice() else { return Err(()) };
        let [name] = binders.as_slice() else { return Err(()) };
        let copied = mode != Mode::Ghost && !self.is_linear(ctx, ty);
        self.find(scrut.span(), Slot::Copied, |_| (copied.to_string(), false));
        if !copied {
            return self.in_place_of_name(body, 0, scrut, *span);
        }
        let (name, body) = (name.clone(), body.clone());
        Ok(mk(Term::Let { mult: Mult::Many, name, ty: None, val: scrut.clone(), body, run: Run::Here, span: *span }))
    }

    /// Reports that the arms for the rest of the constructors have become too large.
    fn not_too_large(&mut self, span: Span) -> R<()> {
        if self.copied <= MAX_COPIED {
            return Ok(());
        }
        let d = Diag::new(
            E_REST_TOO_LARGE,
            span,
            "the arms `_` of this declaration stand for too much text: each is checked once for every constructor it covers",
        );
        self.diags.push(d.note("move the body of the arm into a function"));
        Err(())
    }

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
        self.not_too_large(rest.span)?;
        let mut lost = Vec::new();
        let mut out: Vec<Arm> = arms.iter().filter(|a| !is_rest(a)).cloned().collect();
        if !rest.binders.is_empty() {
            self.find(rest.span, Slot::Rest, |me| {
                let line = |c: &CtorDecl| {
                    let fields: String = c.fields.iter().map(|f| format!("\t{}", f.name)).collect();
                    let (start, hidden) = me.starts(ctx, &format!("{name}.{}", c.name), args);
                    (format!("\n{}\t{start}{fields}", c.name), hidden)
                };
                let all: Vec<_> = missing.iter().map(|i| line(&data.ctors[*i])).collect();
                (format!("parts{}", all.iter().map(|l| l.0.as_str()).collect::<String>()), all.iter().any(|l| l.1))
            });
        }
        for i in missing {
            let c = &data.ctors[i];
            let named = rest.binders.first();
            if !borrowed && named.is_none() {
                lost.extend(self.linear_field(ctx, data, i, args).map(|f| (c.name.clone(), f)));
            }
            let n = u32::try_from(c.fields.len()).unwrap_or(u32::MAX);
            let body = match named {
                None => map_free(&rest.body, u32::from(proof), &|v| v.saturating_add(n)),
                Some(other) => {
                    // The value was bound before the equation, and is now bound after the fields and it.
                    let body = map_free(&rest.body, 0, &|v| match (proof, v) {
                        (true, 0) => 1,
                        (true, 1) | (false, 0) => 0,
                        _ => v.saturating_add(n),
                    });
                    let args: Vec<TermRef> = args.iter().map(|a| self.quote(ctx, a, rest.span)).collect::<R<_>>()?;
                    let args = args.iter().map(|a| map_free(a, 0, &|v| v.saturating_add(n).saturating_add(u32::from(proof))));
                    let fields = (0..n).rev().map(|i| mk(Term::Var { idx: i + u32::from(proof), span: rest.span }));
                    let of = mk(Term::Global { name: format!("{name}.{}", c.name).into(), span: rest.span });
                    let val = args.chain(fields).fold(of, |fun, arg| mk(Term::App { fun, arg, span: rest.span }));
                    let (name, span) = (other.clone(), rest.span);
                    mk(Term::Let { mult: Mult::Many, name, ty: None, val, body, run: Run::Here, span })
                }
            };
            out.push(Arm {
                ctor: c.name.clone(),
                binders: if named.is_some() {
                    c.fields.iter().map(|f| f.name.clone()).collect()
                } else {
                    vec![Name::from("_"); c.fields.len()]
                },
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
            // The parser takes a match with nested patterns apart. Its `other` is a value further out, which has given its fields away.
            let or = if &*rest.ctor == REST_IF_ANY {
                "; `other => ..` cannot stand for them beside a nested pattern"
            } else {
                ", or `other => ..`, where `other` is the whole value"
            };
            d = d.note(format!("write an arm for {}{or}", names.join(", ")));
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

    /// Whether a field of type `ty` has a constructor called `name`, which could be meant by an unused variable of this name:
    /// `cons(x, nil)` matches every list with a first element.
    pub(crate) fn looks_like_constructor(&mut self, name: &Name, ty: &V) -> bool {
        let Some((_, decl, _)) = self.data_type(ty) else { return false };
        decl.ctors.len() >= 2 && decl.ctors.iter().any(|c| c.name == *name && c.fields.is_empty())
    }

    /// Reports the variable `name` of a pattern in the program, for which [`Checker::looks_like_constructor`] holds and that the arm
    /// does not use.
    pub(crate) fn not_a_constructor(&mut self, name: &Name, ty: &V, arm: &Arm) {
        let Some((data, ..)) = self.data_type(ty) else { return };
        let d = Diag::new(
            E_VARIABLE_IS_CTOR,
            arm.span,
            format!(
                "`{name}` in this pattern is a variable, which takes every `{data}` and is not used, not the constructor `{data}.{name}`"
            ),
        );
        self.diags.push(d.note(format!("write `{name}()` for the constructor, or `_` for any value")));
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
