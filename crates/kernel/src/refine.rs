//! Refinement types (docs/LANGUAGE.md 5.11). `type Month = i64 where 1 <= self && self <= 12` is
//! the data type `Month { of(self: i64) where 1 <= self && self <= 12 }`. Where a value of one of the
//! two types stands and the other is expected, the kernel writes `m.self` or `Month.of(e, auto)`,
//! which is checked like what a program writes. A value of a type with one constructor takes the
//! words of its fields, and a proof takes none, so neither computes anything.

use std::rc::Rc;

use vow_core::builtins::{REFINED, REFINED_VALUE};
use vow_core::rewrite::Slot;
use vow_core::{Arm, DataDecl, Diag, Motive, Mult, Name, Run, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::codes::*;
use crate::globals::data_decl;
use crate::pretty::FIELD_MOTIVE;
use crate::short::Converted;
use crate::term_util::{has_loop, mk, shift};
use crate::value::{vvar, Ev, Head, Val, V};

/// How many refinements of refinements are looked through.
const MAX_LAYERS: usize = 16;

/// Whether `d` is written like a refinement: one constructor `of` with the field `self` and a
/// condition.
pub(crate) fn is_refinement(d: &DataDecl) -> bool {
    match d.ctors.as_slice() {
        [c] if &*c.name == REFINED => match c.fields.as_slice() {
            [value, cond] => &*value.name == REFINED_VALUE && value.mult != Mult::Ghost && cond.mult == Mult::Ghost,
            _ => false,
        },
        _ => false,
    }
}

impl Ev<'_> {
    /// The type that `ty` is a refinement of.
    pub(crate) fn refined(&self, ty: &V) -> Option<V> {
        let Val::Neu(Head::Global(n), args) = &**ty else { return None };
        let g = self.g.get(n)?;
        let decl = data_decl(g).filter(|d| is_refinement(d) && d.params.len() == args.len())?;
        Some(self.eval(args, &decl.ctors.first()?.fields.first()?.ty))
    }
}

impl Checker<'_> {
    /// The type that `ty` is a refinement of.
    pub(crate) fn refined(&self, ty: &V) -> Option<V> {
        self.ev.refined(ty)
    }

    /// `ty` without the refinements around it.
    pub(crate) fn unrefined(&self, ty: &V) -> V {
        let mut of = ty.clone();
        for _ in 0..MAX_LAYERS {
            let Some(base) = self.refined(&of) else { break };
            of = base;
        }
        of
    }

    /// The value inside `se`, a value of the refinement `sty` of `base`. An owned one is taken out,
    /// unless its place is wanted.
    fn unwrapped(&mut self, ctx: &mut Ctx, (se, sty): (TermRef, V), base: &V, span: Span, mode: Mode, pos: Pos) -> R<TermRef> {
        let takes = mode == Mode::Runtime && !pos.wants_place() && self.is_linear(ctx, base) && !self.borrows(ctx, &se);
        if !takes {
            return self.field_of(ctx, (&se.clone(), se, sty), &REFINED_VALUE.into(), span, mode, pos).map(|r| r.0);
        }
        let ty = shift(&self.quote(ctx, base, span)?, 1);
        let body = mk(Term::Var { idx: 1, span });
        let binders = vec![REFINED_VALUE.into(), "_".into()];
        let arm = Arm { ctor: REFINED.into(), binders, mults: Vec::new(), body, span };
        let motive = Some(Motive { name: FIELD_MOTIVE.into(), body: ty });
        self.match_on(ctx, (&se.clone(), se, sty), &None, &motive, &[arm], false, span, None, mode, Pos::Other, false).map(|r| r.0)
    }

    /// `se`, a value of the type `sty`, without the refinements around it until `done` is true of its
    /// type. When that never is, all is as before.
    pub(crate) fn look_through(
        &mut self,
        ctx: &mut Ctx,
        (se, sty): (TermRef, V),
        done: &dyn Fn(&Checker, &V) -> bool,
        span: Span,
        mode: Mode,
        pos: Pos,
    ) -> R<(TermRef, V)> {
        let mut types = vec![sty.clone()];
        while let Some(base) = types.last().filter(|t| !done(self, t)).and_then(|t| self.refined(t)) {
            if types.len() > MAX_LAYERS {
                return Ok((se, sty));
            }
            types.push(base);
        }
        if types.len() == 1 || !types.last().is_some_and(|t| done(self, t)) {
            return Ok((se, sty));
        }
        let mut e = se;
        for layer in types.windows(2) {
            e = self.unwrapped(ctx, (e, layer[0].clone()), &layer[1], span, mode, pos)?;
        }
        Ok((e, types.pop().unwrap_or(sty)))
    }

    /// `e`, the elaborated form of `t` with the type `ty`, as a value of the type `goal`, when one of
    /// them is a refinement of the other or both are of the same type. `None` when they are not.
    pub(crate) fn refine(
        &mut self,
        ctx: &mut Ctx,
        t: &Term,
        (e, ty): (&TermRef, &V),
        goal: &V,
        mode: Mode,
        pos: Pos,
    ) -> Option<R<TermRef>> {
        let layers = |me: &Self, ty: &V| {
            let mut all = vec![ty.clone()];
            while let Some(base) = all.last().filter(|_| all.len() <= MAX_LAYERS).and_then(|t| me.refined(t)) {
                all.push(base);
            }
            all
        };
        let (from, to) = (layers(self, ty), layers(self, goal));
        if from.len() + to.len() == 2 {
            return None;
        }
        let pairs = (0..from.len()).flat_map(|i| (0..to.len()).map(move |j| (i, j)));
        let (i, j) = pairs.filter(|(i, j)| self.conv(ctx, &from[*i], &to[*j])).min_by_key(|(i, j)| i + j)?;
        if i + j > 0 {
            self.converted.push(Converted { at: t.span(), of: t.span(), from: ty.clone(), to: goal.clone() });
        }
        if i == 0 && j > 0 {
            self.find(t.span(), Slot::Refines, |me| {
                let types = to[..j].iter().filter_map(|ty| me.data_type(ty));
                let all: Vec<_> = types.map(|(name, _, args)| me.starts(ctx, &format!("{name}.{REFINED}"), args)).collect();
                (all.iter().map(|a| a.0.as_str()).collect(), all.iter().any(|a| a.1))
            });
            self.find(t.span(), Slot::Refined, |_| (", auto)".repeat(j), false));
        }
        Some(self.convert(ctx, t, e, (&from[..=i], &to[..=j]), mode, pos))
    }

    fn convert(&mut self, ctx: &mut Ctx, t: &Term, e: &TermRef, (from, to): (&[V], &[V]), mode: Mode, pos: Pos) -> R<TermRef> {
        let span = t.span();
        if self.mentions_proc(e) || has_loop(e) {
            // A proc is called in a `let` or at the end, not in the middle of a term, and a loop stands there, too.
            let Some(of) = from.first() else { return Err(()) };
            let mult = if self.is_linear(ctx, of) { Mult::Linear } else { Mult::Many };
            let (name, ty) = (Name::from("%value"), self.quote(ctx, of, span)?);
            ctx.push_var(name.clone(), mult, of.clone());
            let body = self.convert(ctx, t, &mk(Term::Var { idx: 0, span }), (from, to), mode, pos);
            ctx.pop(1);
            return Ok(mk(Term::Let { mult, name, ty: Some(ty), val: e.clone(), body: body?, run: Run::Here, span }));
        }
        // What is put into another type has to be taken out of the first one.
        let pos = if to.len() > 1 { Pos::Other } else { pos };
        let mut e = e.clone();
        for layer in from.windows(2) {
            e = self.unwrapped(ctx, (e, layer[0].clone()), &layer[1], span, mode, pos)?;
        }
        for layer in to.windows(2).rev() {
            e = self.wrapped(ctx, t, e, &layer[0])?;
        }
        Ok(e)
    }

    /// `e`, a value of the type that `ty` refines, as one of `ty`.
    fn wrapped(&mut self, ctx: &mut Ctx, t: &Term, e: TermRef, ty: &V) -> R<TermRef> {
        let span = t.span();
        let Some((name, decl, args)) = self.data_type(ty) else { return Err(()) };
        let (name, mut env) = (name.clone(), args.to_vec());
        let Some(cond) = decl.ctors.first().and_then(|c| c.fields.get(1)).map(|f| f.ty.clone()) else { return Err(()) };
        let args = env.iter().map(|a| self.quote(ctx, a, span)).collect::<R<Vec<_>>>()?;
        env.push(self.eval(ctx, &e));
        let goal = self.ev.eval(&env, &cond);
        let before = self.diags.len();
        let end = Span::new(span.file, span.end, span.end);
        let Ok(proof) = self.auto(ctx, &goal, None, end) else {
            let notes: Vec<String> = self.diags.drain(before..).flat_map(|d| d.notes).collect();
            let (value, of) = (self.show(ctx, &env[env.len() - 1].clone()), self.show(ctx, ty));
            let literal = matches!(t, Term::Int { .. } | Term::Str { .. } | Term::Float { .. });
            let message = match literal {
                true => format!("{value} is no `{of}`"),
                false => format!("`{value}` is not known to be a `{of}`"),
            };
            let mut d = Diag::new(E_NOT_REFINED, span, message);
            let hint = |n: &String| n.starts_with("hint:");
            if literal {
                // With the number in it, the condition is only `false`.
                let base = self.refined(ty).unwrap_or_else(|| ty.clone());
                ctx.push_var(REFINED_VALUE.into(), Mult::Many, base);
                env.pop();
                env.push(vvar(ctx.depth() - 1));
                let shown = self.show(ctx, &self.ev.eval(&env, &cond));
                ctx.pop(1);
                d = d.note(format!("a `{of}` has `{shown}`"));
            } else {
                d.notes.extend(notes.iter().filter(|n| !hint(n)).cloned());
                let maybe = if self.is_linear(ctx, ty) { "option.Owned" } else { "option.Option" };
                let check = match self.ev.g.get(format!("{name}.check").as_str()) {
                    Some(_) => format!("`{name}.check(x)` gives an `{maybe}({of})`"),
                    // An owned value that is refused is freed.
                    None if self.ev.g.get(maybe).is_some() => {
                        format!("when a value of the type in `{name}` can be freed (`derive (free)`), `{name}.check(x)` gives an `{maybe}({of})`")
                    }
                    None => format!("with `import \"std/option.vow\";` before the type, `{name}.check(x)` gives an `{maybe}({of})`"),
                };
                d = d.note(format!("hint: {check}, and in the branch of an `if` that tests the condition the value goes in as it is"));
                d.notes.extend(notes.iter().filter(|n| hint(n)).cloned());
            }
            self.diags.push(d);
            return Err(());
        };
        let of = mk(Term::Global { name: format!("{name}.{REFINED}").into(), span });
        Ok(args.into_iter().chain([e, proof]).fold(of, |fun, arg| Rc::new(Term::App { fun, arg, span })))
    }
}
