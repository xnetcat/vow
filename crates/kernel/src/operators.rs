//! `+ - * < <= == !=` and the text of a value, for types whose operations an instance of the
//! library's interfaces gives (docs/LANGUAGE.md 5.12): `a + b` is `std.Add.add(a, b)`.
//!
//! The parser writes the operators of `i64`. They are replaced here when the first operand has
//! another type and there is an instance for it; if there is none, the call stays as it is, and is
//! an error. So nothing that is accepted depends on an instance that is missing. The call that
//! comes out is checked like one from the source.

use vow_core::builtins::*;
use vow_core::{Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::pretty::render;
use crate::term_util::{mk, spine};
use crate::value::{is_hole, vglobal, Head, Val, V};

/// The operators of `i64` with the member that each is for another type.
const OPERATORS: &[(&str, &str)] =
    &[(I64_ADD, "std.Add.add"), (I64_SUB, "std.Sub.sub"), (I64_MUL, "std.Mul.mul"), (I64_LE, ORDER), (I64_LT, ORDER)];
const ORDER: &str = "std.Ord.le";
const NOT: &str = "std.not";
pub(crate) const EQUAL: &str = "std.Equal.eq";
pub(crate) const SHOW: &str = "std.Show.show";

/// The interface that gives another type the operator which `name`, a builtin of `i64`, is.
pub(crate) fn operator(name: &str) -> Option<&'static str> {
    let (_, member) = OPERATORS.iter().find(|(n, _)| *n == name)?;
    Some(member.rsplit_once('.')?.0)
}

impl Checker<'_> {
    /// Whether the type of `a` has to be looked at: not that of a number, which most operands are, and not that of
    /// something that needs to know which type is expected.
    fn may_have_instance(&self, ctx: &Ctx, a: &Term) -> bool {
        match a {
            Term::Var { idx, .. } => {
                let at = ctx.depth().checked_sub(*idx as usize + 1);
                !at.and_then(|l| ctx.tys.get(l)).is_some_and(|ty| matches!(&**ty, Val::Neu(Head::Global(n), _) if &**n == I64))
            }
            Term::App { .. } | Term::Global { .. } => match spine(a).0 {
                Term::Global { name, .. } => {
                    operator(name).is_some()
                        || !self.ev.g.get(name).and_then(|g| g.decl.as_deref()).is_some_and(|d| {
                            let ret = match d {
                                vow_core::Decl::Fn(f) => &f.ret,
                                vow_core::Decl::Extern(e) => &e.ret,
                                _ => return false,
                            };
                            matches!(&**ret, Term::Global { name, .. } if &**name == I64)
                        })
                }
                _ => true,
            },
            Term::Field { .. } | Term::ByType { .. } | Term::Str { .. } => true,
            _ => false,
        }
    }

    /// Whether the type `ty` has the member `member` of an instance.
    pub(crate) fn has_member(&self, ctx: &Ctx, ty: &V, member: &str) -> bool {
        match &**ty {
            Val::Neu(Head::Var(l), sp) if sp.is_empty() => {
                let Some(name) = ctx.names.get(*l).map(|of| format!("{of}.{member}")) else { return false };
                (*l + 1..ctx.depth()).take_while(|k| ctx.names[*k].contains('.')).any(|k| *ctx.names[k] == *name)
            }
            Val::Neu(Head::Global(d), _) => self.ev.g.get(&*format!("{d}.{member}")).is_some(),
            _ => false,
        }
    }

    /// The call of `member` for the type `ty` with `args`, each with what it is when it is elaborated already, and
    /// the text that starts it.
    pub(crate) fn call_member(
        &mut self,
        ctx: &mut Ctx,
        (ty, member): (&V, &str),
        args: Vec<(TermRef, Option<TermRef>)>,
        span: Span,
        (mode, pos): (Mode, Pos),
    ) -> R<(TermRef, V, String)> {
        let f = self.member(ctx, ty, member, span)?;
        let own: Vec<String> = spine(&f).1.iter().map(|(a, _)| render(a, &ctx.names) + ", ").collect();
        let start = format!("{}({}", render(&mk(spine(&f).0.clone()), &ctx.names), own.concat());
        let mut ready: Vec<Option<TermRef>> = vec![None; own.len()];
        let mut call = f;
        for (arg, done) in args {
            call = mk(Term::App { fun: call, arg, span });
            ready.push(done);
        }
        let (e, ty) = self.infer_ready(ctx, &call, None, (Vec::new(), ready), mode, pos)?;
        Ok((e, ty, start))
    }

    /// The call `t` of an operator of `i64`, when it is one for another type. Otherwise the first operand,
    /// if it was looked at, goes into `given`.
    pub(crate) fn operator(
        &mut self,
        ctx: &mut Ctx,
        t: &Term,
        given: &mut Vec<(TermRef, V)>,
        mode: Mode,
        pos: Pos,
    ) -> R<Option<(TermRef, V)>> {
        let Term::App { fun, arg: b, .. } = t else { return Ok(None) };
        let Term::App { fun, arg: a, .. } = &**fun else { return Ok(None) };
        let Term::Global { name, span } = &**fun else { return Ok(None) };
        let Some((_, member)) = OPERATORS.iter().find(|(n, _)| *n == &**name) else { return Ok(None) };
        if !given.is_empty() || !self.may_have_instance(ctx, a) {
            return Ok(None);
        }
        let found = self.infer(ctx, a, mode, Pos::Place)?;
        if is_number(&found.1) {
            given.push(found);
            return Ok(None);
        }
        let (ae, aty) = self.look_through(ctx, found.clone(), &|me, ty| me.refined(ty).is_none(), a.span(), mode, Pos::Place)?;
        if is_hole(&aty) {
            return Err(());
        }
        // A refinement of the numbers has their operators, and not those of the instance for `i64`.
        if is_number(&aty) {
            given.push(found);
            return Ok(None);
        }
        if !self.has_member(ctx, &aty, member) {
            return Ok(None);
        }
        let (a, b) = ((a.clone(), Some(ae)), (b.clone(), None));
        if &**name != I64_LT {
            let (e, ty, _) = self.call_member(ctx, (&aty, member), vec![a, b], *span, (mode, pos))?;
            return Ok(Some((e, ty)));
        }
        // `a < b` is `!(b <= a)`.
        let (le, _, _) = self.call_member(ctx, (&aty, member), vec![b, a], *span, (mode, Pos::Other))?;
        Ok(Some((mk(Term::App { fun: mk(Term::Global { name: NOT.into(), span: *span }), arg: le, span: t.span() }), vglobal(BOOL))))
    }
}

fn is_number(ty: &V) -> bool {
    matches!(&**ty, Val::Neu(Head::Global(n), _) if &**n == I64)
}
