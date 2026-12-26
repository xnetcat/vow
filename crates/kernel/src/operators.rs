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
use crate::pretty::{render, written};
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
    /// the text that starts it, with whether that leaves something out.
    pub(crate) fn call_member(
        &mut self,
        ctx: &mut Ctx,
        (ty, member): (&V, &str),
        args: Vec<(TermRef, Option<TermRef>)>,
        span: Span,
        (mode, pos): (Mode, Pos),
    ) -> R<(TermRef, V, (String, bool))> {
        let f = self.member(ctx, ty, member, false, span)?;
        let own: Vec<(String, bool)> = spine(&f).1.iter().map(|(a, _)| written(a, &ctx.names)).collect();
        let first: String = own.iter().map(|(a, _)| format!("{a}, ")).collect();
        let start = (format!("{}({first}", render(spine(&f).0, &ctx.names)), own.iter().any(|a| a.1));
        let mut ready: Vec<Option<TermRef>> = vec![None; own.len()];
        let mut call = f;
        for (arg, done) in args {
            call = mk(Term::App { fun: call, arg, span });
            ready.push(done);
        }
        let (e, ty) = self.infer_ready(ctx, &call, None, (Vec::new(), ready), mode, pos)?;
        Ok((e, ty, start))
    }

    /// Whether `t` is a call of an operator of `i64` that may be one for another type.
    pub(crate) fn may_be_operator(&self, ctx: &Ctx, t: &Term) -> bool {
        operands(t).is_some_and(|(_, _, a, _)| self.may_have_instance(ctx, a))
    }

    /// The type of the call `t` of an operator, whose first operand says for which type it is. An operand that is
    /// itself an operator comes back here, so this has nothing on the stack that it can do without.
    #[inline(never)]
    pub(crate) fn infer_operator(&mut self, ctx: &mut Ctx, t: &Term, goal: Option<V>, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let given = match operands(t) {
            Some((_, _, a, _)) => vec![self.infer(ctx, a, mode, Pos::Place)?],
            None => Vec::new(),
        };
        if given.first().is_some_and(|(_, ty)| is_number(ty)) {
            return self.infer_ready(ctx, t, goal, (given, Vec::new()), mode, pos);
        }
        self.operator_of(ctx, t, (goal, given), mode, pos)
    }

    /// [`Checker::infer_operator`] when the first operand, in `given`, does not have the type `i64` as it is.
    #[inline(never)]
    fn operator_of(
        &mut self,
        ctx: &mut Ctx,
        t: &Term,
        (goal, given): (Option<V>, Vec<(TermRef, V)>),
        mode: Mode,
        pos: Pos,
    ) -> R<(TermRef, V)> {
        let (Some((name, member, a, b)), Some(found)) = (operands(t), given.first().cloned()) else {
            return self.infer_ready(ctx, t, goal, (given, Vec::new()), mode, pos);
        };
        let span = name.span();
        let (ae, aty) = self.look_through(ctx, found, &|me, ty| me.refined(ty).is_none(), a.span(), mode, Pos::Place)?;
        if is_hole(&aty) {
            return Err(());
        }
        // A refinement of the numbers has their operators, and not those of the instance for `i64`.
        if is_number(&aty) {
            return self.infer_ready(ctx, t, goal, (given, Vec::new()), mode, pos);
        }
        let less = matches!(&**name, Term::Global { name, .. } if &**name == I64_LT);
        // `a < b` is `!(b <= a)`.
        let turn = |le: TermRef| {
            let not = mk(Term::Global { name: NOT.into(), span });
            (mk(Term::App { fun: not, arg: le, span: t.span() }), vglobal(BOOL))
        };
        let (first, second) = ((a.clone(), Some(ae)), (b.clone(), None));
        // These have an order also in a program without the interfaces, which are in a module of their own.
        if let Some(le) = order_of(&aty).filter(|_| member == ORDER) {
            let (operands, place) = if less { ([second, first], Pos::Other) } else { ([first, second], pos) };
            let mut ready = Vec::new();
            let call = operands.into_iter().fold(mk(Term::Global { name: le.into(), span }), |fun, (arg, done)| {
                ready.push(done);
                mk(Term::App { fun, arg, span })
            });
            let (e, ty) = self.infer_ready(ctx, &call, None, (Vec::new(), ready), mode, place)?;
            return Ok(if less { turn(e) } else { (e, ty) });
        }
        if !self.has_member(ctx, &aty, member) {
            return self.infer_ready(ctx, t, goal, (Vec::new(), Vec::new()), mode, pos);
        }
        if !less {
            let (e, ty, _) = self.call_member(ctx, (&aty, member), vec![first, second], span, (mode, pos))?;
            return Ok((e, ty));
        }
        let (e, _, _) = self.call_member(ctx, (&aty, member), vec![second, first], span, (mode, Pos::Other))?;
        Ok(turn(e))
    }
}

/// The operator that `t` calls, the member that it is for another type, and its operands.
fn operands(t: &Term) -> Option<(&TermRef, &'static str, &TermRef, &TermRef)> {
    let Term::App { fun, arg: b, .. } = t else { return None };
    let Term::App { fun: head, arg: a, .. } = &**fun else { return None };
    let Term::Global { name, .. } = &**head else { return None };
    let (_, member) = OPERATORS.iter().find(|(n, _)| *n == &**name)?;
    Some((head, member, a, b))
}

/// The function of `<=` for the values of `Str` and `Bool`.
fn order_of(ty: &V) -> Option<&'static str> {
    match &**ty {
        Val::Neu(Head::Global(n), _) if &**n == STR => Some(STD_LE_STR),
        Val::Neu(Head::Global(n), _) if &**n == BOOL => Some(STD_LE_BOOL),
        _ => None,
    }
}

fn is_number(ty: &V) -> bool {
    matches!(&**ty, Val::Neu(Head::Global(n), _) if &**n == I64)
}
