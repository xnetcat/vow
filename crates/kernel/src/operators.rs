//! `+ - * < <= == !=` and the text of a value, for types whose operations an instance of the
//! library's interfaces gives (docs/LANGUAGE.md 5.14): `a + b` is `std.Add.add(a, b)`.
//!
//! The parser writes the operators of `i64`, `+ - *` with a mark in a file where a sum that does not fit is not to wrap
//! (`Checker::arithmetic`, which comes here). They are replaced here when the first operand has
//! another type and there is an instance for it; if there is none, the call stays as it is, and is
//! an error. So nothing that is accepted depends on an instance that is missing. The call that
//! comes out is checked like one from the source.

use vow_core::builtins::*;
use vow_core::{Diag, Form, Mult, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::codes::E_CONSTANT;
use crate::instances::Ready;
use crate::pretty::{render, written};
use crate::term_util::{mk, spine};
use crate::value::{is_hole, vglobal, Head, Val, V};
use crate::wide::wide;

/// The operators of `i64` with the member that each is for another type.
const OPERATORS: &[(&str, &str)] = &[(I64_ADD, ADD), (I64_SUB, "std.Sub.sub"), (I64_MUL, "std.Mul.mul"), (I64_LE, ORDER), (I64_LT, ORDER)];
pub(crate) const ADD: &str = "std.Add.add";
pub(crate) const ORDER: &str = "std.Ord.le";
const NOT: &str = "std.not";
/// How they are written.
const WRITTEN: &[(&str, &str)] = &[(I64_ADD, "+"), (I64_SUB, "-"), (I64_MUL, "*"), (I64_LE, "<="), (I64_LT, "<")];
pub(crate) const EQUAL: &str = "std.Equal.eq";
pub(crate) const SHOW: &str = "std.Show.show";

/// The interface that gives another type the operator which `name`, a builtin of `i64`, is.
pub(crate) fn operator(name: &str) -> Option<&'static str> {
    let (_, member) = OPERATORS.iter().find(|(n, _)| *n == name)?;
    Some(member.rsplit_once('.')?.0)
}

/// How the operator `name` of `i64` is written.
pub(crate) fn written_as(name: &str) -> &'static str {
    WRITTEN.iter().find(|(n, _)| *n == name).map_or("", |w| w.1)
}

/// How far the checker was before it looked at an operand.
pub(crate) struct Before {
    pub errors: usize,
    pub converted: usize,
    pub uses: u64,
    pub depth: usize,
}

impl Checker<'_> {
    /// Whether the type of `a` has to be looked at: not that of a number, which most operands are. What a block and a
    /// branch give is looked at where they end; `inside` is how many variables of theirs are around `a`.
    pub(crate) fn may_have_instance(&self, ctx: &Ctx, mut a: &Term, inside: usize) -> bool {
        // A sum has the type of its first operand.
        while let Term::ByType { form: Form::Arith { .. }, args, .. } = a {
            a = &args[0];
        }
        match a {
            Term::Var { idx, .. } => {
                let Some(idx) = (*idx as usize).checked_sub(inside) else { return true };
                let at = ctx.depth().checked_sub(idx + 1);
                !at.and_then(|l| ctx.tys.get(l)).is_some_and(|ty| is_number(&self.unrefined(ty)))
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
                            is_number_type(ret)
                        })
                }
                _ => true,
            },
            Term::Let { body, .. } => self.may_have_instance(ctx, body, inside + 1),
            Term::Match { arms, eq_name, .. } => {
                let equation = usize::from(eq_name.is_some());
                // A number has the type of the arms before it, which can be a `u64` (5.13).
                let is_number = |a: &vow_core::Arm| matches!(&*a.body, Term::Int { .. });
                !arms.iter().all(is_number)
                    && arms.iter().all(|a| is_number(a) || self.may_have_instance(ctx, &a.body, inside + a.binders.len() + equation))
            }
            Term::Loop { ret, .. } => !is_number_type(ret),
            Term::Field { .. } | Term::ByType { .. } | Term::Str { .. } | Term::EqElim { .. } => true,
            // Says nothing about the type of the branch.
            Term::Continue { .. } | Term::Break { .. } => inside > 0,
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
            Val::Neu(Head::Global(d), _) => self.ev.g.get(&format!("{d}.{member}")).is_some(),
            _ => false,
        }
    }

    /// The call of `member` for the type `ty` with `args`, each with what it is when it is elaborated already, and
    /// the text that starts it, with whether that leaves something out.
    pub(crate) fn call_member(
        &mut self,
        ctx: &mut Ctx,
        (ty, member): (&V, &str),
        args: Vec<(TermRef, Option<Ready>)>,
        span: Span,
        (mode, pos): (Mode, Pos),
    ) -> R<(TermRef, V, (String, bool))> {
        let f = self.member(ctx, ty, member, false, span)?;
        let own: Vec<(String, bool)> = spine(&f).1.iter().map(|(a, _)| written(a, &ctx.names)).collect();
        let first: String = own.iter().map(|(a, _)| format!("{a}, ")).collect();
        let start = (format!("{}({first}", render(spine(&f).0, &ctx.names)), own.iter().any(|a| a.1));
        let mut ready: Vec<Option<Ready>> = own.iter().map(|_| None).collect();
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
        operands(t).is_some_and(|(_, _, a, _)| self.may_have_instance(ctx, a, 0))
    }

    /// The type of the call `t` of an operator, whose first operand says for which type it is. An operand that is
    /// itself an operator comes back here, so this has nothing on the stack that it can do without.
    ///
    /// `wraps` says that the sum was written with `+%`, or in a file where `+` is that: see [`Checker::operator_of`].
    #[inline(never)]
    pub(crate) fn infer_operator(
        &mut self,
        ctx: &mut Ctx,
        t: &Term,
        goal: Option<V>,
        (mode, pos): (Mode, Pos),
        wraps: bool,
    ) -> R<(TermRef, V)> {
        let before = Before { errors: self.diags.len(), converted: self.converted.len(), uses: self.proc_uses, depth: ctx.depth() };
        let given = match operands(t) {
            Some((_, _, a, _)) => match self.infer(ctx, a, mode, place_of(a)) {
                Ok(found) => vec![found],
                Err(()) => return self.as_number(ctx, before, |me, ctx| me.infer_ready(ctx, t, goal, (Vec::new(), Vec::new()), mode, pos)),
            },
            None => Vec::new(),
        };
        if given.first().is_some_and(|(_, ty)| is_number(ty)) {
            return self.infer_ready(ctx, t, goal, (given, Vec::new()), mode, pos);
        }
        self.operator_of(ctx, t, (goal, given), (mode, pos), wraps)
    }

    /// The type of an operand cannot be told by itself, as that of `std.absurd(e)`, or of an `if` with a `Month` and a `0`:
    /// `check` looks at it where a number is expected. When that fails too, the errors are those from before.
    #[inline(never)]
    pub(crate) fn as_number(
        &mut self,
        ctx: &mut Ctx,
        before: Before,
        check: impl FnOnce(&mut Self, &mut Ctx) -> R<(TermRef, V)>,
    ) -> R<(TermRef, V)> {
        // After an error that stays, nothing is looked at twice: it could be in an operand of an operand.
        if self.no_number {
            return Err(());
        }
        let said = self.diags.split_off(before.errors);
        self.converted.truncate(before.converted);
        self.proc_uses = before.uses;
        ctx.pop(ctx.depth() - before.depth);
        let r = check(self, ctx);
        if r.is_err() {
            self.no_number = true;
            self.diags.truncate(before.errors);
            self.diags.extend(said);
        }
        r
    }

    /// The error for an operator in the value of a `const` that is a call of the function `f`, which may compute anything.
    pub(crate) fn computes_in_constant<T>(&mut self, operator: &str, f: &str, span: Span) -> R<T> {
        let message = "expected a value that is known when the program is compiled, found one that a function computes";
        self.diags.push(
            Diag::new(E_CONSTANT, span, message)
                .note(format!("here `{operator}` calls `{f}`; in a `const` an operator is for numbers, truth values and texts")),
        );
        Err(())
    }

    /// [`Checker::infer_operator`] when the first operand, in `given`, does not have the type `i64` as it is. With `wraps` a sum of two
    /// `u64` or `i128` is `u64.add_wraps(a, b)`. No interface says what wraps around, so for any other type `+%` is its `+`.
    #[inline(never)]
    pub(crate) fn operator_of(
        &mut self,
        ctx: &mut Ctx,
        t: &Term,
        (goal, given): (Option<V>, Vec<(TermRef, V)>),
        (mode, pos): (Mode, Pos),
        wraps: bool,
    ) -> R<(TermRef, V)> {
        let (Some((name, member, a, b)), Some(found)) = (operands(t), given.first().cloned()) else {
            return self.infer_ready(ctx, t, goal, (given, Vec::new()), mode, pos);
        };
        let (ae, aty) = self.look_through(ctx, found, &|me, ty| me.refined(ty).is_none(), a.span(), mode, Pos::Place)?;
        if is_hole(&aty) {
            return Err(());
        }
        // A refinement of the numbers has their operators, and not those of the instance for `i64`.
        if is_number(&aty) {
            return self.infer_ready(ctx, t, goal, (given, Vec::new()), mode, pos);
        }
        let (first, second) = ((a.clone(), Some(operand(ae, &aty))), (b.clone(), None));
        if !self.has_member(ctx, &aty, member) && order_of(&aty).filter(|_| member == ORDER).is_none() {
            return self.infer_ready(ctx, t, goal, (Vec::new(), Vec::new()), mode, pos);
        }
        self.by_member(ctx, (t, name), (&aty, member), [first, second], (mode, pos), wraps)
    }

    /// The operator `name` of the call `t` between `first` and `second` of the type `aty`, which has the member `member`.
    #[inline(never)]
    pub(crate) fn by_member(
        &mut self,
        ctx: &mut Ctx,
        (t, name): (&Term, &Term),
        (aty, member): (&V, &str),
        [first, second]: [(TermRef, Option<Ready>); 2],
        (mode, pos): (Mode, Pos),
        wraps: bool,
    ) -> R<(TermRef, V)> {
        let span = name.span();
        let less = matches!(name, Term::Global { name, .. } if &**name == I64_LT);
        // `a < b` is `!(b <= a)`.
        let turn = |me: &mut Self, ctx: &Ctx, (le, ty): (TermRef, V)| {
            let bool_ = vglobal(BOOL);
            if !me.ev.conv(ctx.depth(), &ty, &bool_) {
                return me.mismatch(ctx, t.span(), &bool_, &ty);
            }
            let not = mk(Term::Global { name: NOT.into(), span });
            Ok((mk(Term::App { fun: not, arg: le, span: t.span() }), bool_))
        };
        // These have an order also in a program without the interfaces, which are in a module of their own.
        let call_of = |me: &mut Self, ctx: &mut Ctx, f: &str, operands: [(TermRef, Option<Ready>); 2], place| {
            let mut ready = Vec::new();
            let call = operands.into_iter().fold(mk(Term::Global { name: f.into(), span }), |fun, (arg, done)| {
                ready.push(done);
                mk(Term::App { fun, arg, span })
            });
            me.infer_ready(ctx, &call, None, (Vec::new(), ready), mode, place)
        };
        if let Some(le) = order_of(aty).filter(|_| member == ORDER) {
            let (operands, place) = if less { ([second, first], Pos::Other) } else { ([first, second], pos) };
            let found = call_of(self, ctx, le, operands, place)?;
            return if less { turn(self, ctx, found) } else { Ok(found) };
        }
        if let (true, Val::Neu(Head::Global(of), _)) = (self.in_constant, &**aty) {
            let written = WRITTEN.iter().find(|(n, _)| matches!(name, Term::Global { name, .. } if &**name == *n));
            return self.computes_in_constant(written.map_or("", |w| w.1), &format!("{of}.{member}"), t.span());
        }
        if let Some(f) = wrapping(aty, member).filter(|_| wraps) {
            return call_of(self, ctx, &f, [first, second], pos);
        }
        if !less {
            let (e, ty, _) = self.call_member(ctx, (aty, member), vec![first, second], span, (mode, pos))?;
            return Ok((e, ty));
        }
        let (e, ty, _) = self.call_member(ctx, (aty, member), vec![second, first], span, (mode, Pos::Other))?;
        turn(self, ctx, (e, ty))
    }
}

/// The operand `term` of the type `ty`, which was looked at before it was known what takes it: it is only lent.
pub(crate) fn operand(term: TermRef, ty: &V) -> Ready {
    Ready { term, taken_as: Some((Mult::Ref, ty.clone())) }
}

/// The operator that `t` calls, the member that it is for another type, and its operands.
pub(crate) fn operands(t: &Term) -> Option<(&TermRef, &'static str, &TermRef, &TermRef)> {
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

/// The function for `+%`, `-%` and `*%` of a `u64` or an `i128`, where `member` is that of `+`, `-` or `*`.
fn wrapping(ty: &V, member: &str) -> Option<String> {
    let of = wide(ty)?;
    let (_, op) = [(ADD, "add"), ("std.Sub.sub", "sub"), ("std.Mul.mul", "mul")].into_iter().find(|(m, _)| *m == member)?;
    Some(format!("{of}.{op}_wraps"))
}

/// Where the operand `a` stands: what a block or a branch gives is a value of its own, never a place.
pub(crate) fn place_of(a: &Term) -> Pos {
    if matches!(a, Term::Let { .. } | Term::Match { .. } | Term::Loop { .. }) {
        Pos::Other
    } else {
        Pos::Place
    }
}

fn is_number_type(ty: &Term) -> bool {
    matches!(ty, Term::Global { name, .. } if &**name == I64)
}

pub(crate) fn is_number(ty: &V) -> bool {
    matches!(&**ty, Val::Neu(Head::Global(n), _) if &**n == I64)
}
