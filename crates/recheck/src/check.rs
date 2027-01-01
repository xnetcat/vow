//! The bidirectional typing judgement of LANGUAGE.md 5 to 8 on elaborated terms.

use std::cell::RefCell;

use vow_core::builtins::{BOOL, BOOL_TRUE, F64, I64, I64_LE, I64_LT, OVERFLOWING, STR};
use vow_core::written::Reason;
use vow_core::{Diag, Mult, Name, Rounds, Run, Sort, Span, Term, TermRef};

use crate::codes::*;
use crate::decide::{certificate, follows, untold};
use crate::env::*;
use crate::facts::{Atoms, Written};
use crate::given::{Given, Question};
use crate::known::Types;
use crate::machine::{arm_binders, Ctx, Entry, Machine, R};
use crate::member::{asked, asked_of, Known};
use crate::numbers::{Fact, Number, Rel};
use crate::question::planned;
use crate::termination;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Mode {
    Runtime,
    Ghost,
}

/// Where a term sits, for the placement rules of proc calls (6.5) and loops (6.6).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Pos {
    /// A proc body, a non-ghost let value from a statement position, or (from there) a
    /// let body or match arm: a saturated proc call or a loop may stand here.
    Stmt,
    /// A tail position of a loop body: must be `continue`, `break`, `let` or `match`.
    LoopTail,
    /// An argument for a `ref` parameter or a scrutinee: a place may stand here.
    Place,
    /// Both a statement and a place: the value of a `let` of a borrowed variable, or the body of a proc `-> ref T`.
    PlaceStmt,
    Other,
}

impl Pos {
    pub fn runs(self) -> bool {
        matches!(self, Pos::Stmt | Pos::PlaceStmt)
    }

    /// Whether what stands here is only lent, which `own.rs` looks at (`lend` there).
    pub fn lends(self) -> bool {
        matches!(self, Pos::Place | Pos::PlaceStmt)
    }
}

/// The function being checked when it has a `decreases` measure.
pub(crate) struct Rec {
    pub name: Name,
    pub arity: usize,
    /// In scope of the parameters.
    pub measure: TermRef,
    /// The same of the others that are on a circle of calls with it and have one.
    pub others: Vec<(Name, usize, TermRef)>,
}

impl Rec {
    fn called(&self, name: &str) -> Option<(usize, &TermRef)> {
        let own = (*self.name == *name).then_some((self.arity, &self.measure));
        own.or_else(|| self.others.iter().find(|o| *o.0 == *name).map(|o| (o.1, &o.2)))
    }
}

pub(crate) struct Frame {
    /// Context length outside the loop.
    outer: usize,
    /// Type of each variable, in scope of the outer context and the variables before it.
    tys: Vec<TermRef>,
    mults: Vec<Mult>,
    /// In scope of the outer context.
    ret: TermRef,
    /// Where the value of a `break` stands.
    gives: Pos,
    /// In scope of the outer context and the variables.
    measure: Option<TermRef>,
}

/// Why a goal holds.
enum Why {
    /// It is not about numbers.
    NoFact,
    Unproved,
    /// Its sides are equal by definition.
    Equal,
    /// It follows from the types of the variables at these places in the context, in this form.
    Facts(Written, Vec<usize>),
}

pub(crate) struct Checker<'g> {
    pub m: Machine<'g>,
    /// The fuel that is left for the reasons of each `auto`. They take none from `m`: what is accepted does not depend on who wants them.
    for_reasons: u64,
    pub in_proc: bool,
    pub rec: Option<Rec>,
    pub loops: Vec<Frame>,
    /// The uses of values of proc types seen so far (procs.rs).
    pub effects: u64,
    /// The places in the context of the results of `i64.add_must_fit` and its like.
    tests: Vec<usize>,
    /// What the types of the variables in scope say.
    given: RefCell<Given>,
    /// The laws of instances whose types are known (member.rs).
    pub laws: Vec<Known>,
    /// The types that were checked (known.rs).
    pub types: Types,
}

pub(crate) fn err<T>(code: &'static str, span: Span, msg: impl Into<String>) -> R<T> {
    Err(Diag::new(code, span, msg))
}

fn ghost_if(m: Mult, mode: Mode) -> Mode {
    if m == Mult::Ghost {
        Mode::Ghost
    } else {
        mode
    }
}

/// Where the value for a loop variable stands.
fn looked_at(m: Mult) -> Pos {
    if m == Mult::Ref {
        Pos::Place
    } else {
        Pos::Other
    }
}

impl<'g> Checker<'g> {
    pub fn new(m: Machine<'g>, in_proc: bool) -> Self {
        let for_reasons = m.fuel();
        Checker {
            m,
            for_reasons,
            in_proc,
            rec: None,
            loops: Vec::new(),
            effects: 0,
            tests: Vec::new(),
            given: RefCell::default(),
            laws: Vec::new(),
            types: Types::default(),
        }
    }

    pub(crate) fn kind(&self, name: &str) -> Option<&'g Kind> {
        self.m.g.get(name).map(|g| &g.kind)
    }

    /// Checks that `t` is a type; returns its sort.
    pub fn check_type(&mut self, ctx: &mut Ctx, t: &TermRef) -> R<Sort> {
        let ty = self.infer(ctx, t, Mode::Ghost, Pos::Other)?;
        match &*self.m.whnf(ctx, &ty)? {
            Term::Type { level, .. } => Ok(Sort::Type(*level)),
            Term::Own { .. } => Ok(Sort::Own),
            _ => err(E_NOT_TYPE, t.span(), "expected a type"),
        }
    }

    /// The rule of 7.1: a non-ghost binder of linear type is `linear` (or `ref`, only on
    /// a function parameter), every other non-ghost binder is `many`. A `linear` binder may
    /// also have a type of sort `Type(0)`: the binder `x: T` of a declaration over `T: Own`
    /// becomes one in a normal form where `T` is replaced by such a type. Using a value
    /// that may be copied exactly once is allowed; the opposite, `many` on a linear type,
    /// is what would copy a linear value.
    pub fn binder_ok(&self, m: Mult, sort: Sort, allow_ref: bool, span: Span) -> R<()> {
        let linear = sort == Sort::Own;
        match m {
            Mult::Ghost => Ok(()),
            Mult::Ref if !allow_ref => err(E_REF, span, "`ref` on a binder that is not a parameter or a loop variable"),
            Mult::Ref if !linear => err(E_REF, span, "a `ref` parameter must have a linear type"),
            Mult::Ref => Ok(()),
            Mult::Linear if !linear && sort != Sort::Type(0) => err(E_MULT_SORT, span, "a `linear` binder whose type is not linear"),
            Mult::Many if linear => err(E_MULT_SORT, span, "a binder of linear type that is not marked linear"),
            Mult::Linear | Mult::Many => Ok(()),
        }
    }

    /// `binder_ok` for the binder of a lambda or a function type, which may also be `ref`
    /// with a type of sort `Type(0)`, for the same reason: a borrow of a value that may be
    /// copied is a copy.
    fn function_binder_ok(&self, m: Mult, sort: Sort, span: Span) -> R<()> {
        if m == Mult::Ref && sort == Sort::Type(0) {
            return Ok(());
        }
        self.binder_ok(m, sort, true, span)
    }

    /// Whether the values of the type `ty` may be copied: whether its weak-head normal
    /// form is a type of a sort other than `Own`. (`ty` itself may have the sort `Own`
    /// although it computes to such a type, as `F(i64)` does with `fn F(ghost T: Own) ->
    /// Own = T`.)
    pub fn copyable(&mut self, ctx: &mut Ctx, ty: &TermRef) -> R<bool> {
        Ok(self.sort_of(ctx, ty)? != Sort::Own)
    }

    /// The sort of the weak-head normal form of `ty`, which is known to be a type. Only
    /// the head decides it, so the arguments are not checked again: `ty` may have been
    /// computed, and then an `auto` in it can stand outside the place where it was proved.
    fn sort_of(&mut self, ctx: &mut Ctx, ty: &TermRef) -> R<Sort> {
        let w = self.m.whnf(ctx, ty)?;
        let (head, args) = spine(&w);
        let mut sort = match &*head {
            Term::Global { name, .. } => self.m.g.get(name).map(|g| g.ty.clone()),
            Term::Var { idx, .. } => match ctx.get(*idx).map(|e| e.ty.clone()) {
                Some(t) => Some(self.m.shift(&t, idx.saturating_add(1))?),
                None => None,
            },
            _ => None,
        };
        for a in &args {
            let Some(t) = sort else { break };
            sort = match &*self.m.whnf(ctx, &t)? {
                Term::Pi { cod, .. } => Some(self.m.subst1(cod, a)?),
                _ => None,
            };
        }
        match sort {
            Some(t) => match &*self.m.whnf(ctx, &t)? {
                Term::Type { level, .. } => Ok(Sort::Type(*level)),
                Term::Own { .. } => Ok(Sort::Own),
                _ => err(E_NOT_TYPE, ty.span(), "expected a type"),
            },
            None => self.check_type(ctx, &w),
        }
    }

    fn eq_ty(&self, ctx: &mut Ctx, actual: &TermRef, expected: &TermRef, span: Span) -> R<()> {
        if self.m.conv(ctx, actual, expected)? {
            Ok(())
        } else {
            err(E_MISMATCH, span, "type mismatch")
        }
    }

    /// Rules on where `continue`, `break` and loop tails may be (6.6).
    fn tail_ok(&self, t: &Term, pos: Pos) -> R<()> {
        let jump = matches!(t, Term::Continue { .. } | Term::Break { .. });
        if jump && pos != Pos::LoopTail {
            return err(E_LOOP_TAIL, t.span(), "`continue` or `break` outside a tail position of a loop body");
        }
        if pos == Pos::LoopTail && !jump && !matches!(t, Term::Let { .. } | Term::Match { .. }) {
            return err(E_LOOP_TAIL, t.span(), "a tail position of a loop body must be `continue` or `break`");
        }
        Ok(())
    }

    pub fn infer(&mut self, ctx: &mut Ctx, t: &TermRef, mode: Mode, pos: Pos) -> R<TermRef> {
        let _g = self.m.enter()?;
        self.m.tick(1)?;
        self.tail_ok(t, pos)?;
        self.infer_here(ctx, t, mode, pos)
    }

    fn infer_here(&mut self, ctx: &mut Ctx, t: &TermRef, mode: Mode, pos: Pos) -> R<TermRef> {
        match &**t {
            Term::Var { idx, span } => {
                let Some(e) = ctx.get(*idx) else {
                    return err(E_UNBOUND, *span, format!("variable index {idx} out of scope"));
                };
                if mode == Mode::Runtime && e.mult == Mult::Ghost {
                    return err(E_GHOST_AT_RUNTIME, *span, format!("ghost variable `{}` used at run time", e.name));
                }
                let ty = e.ty.clone();
                self.effect_variable(&ty, mode, *span)?;
                self.m.shift(&ty, idx.saturating_add(1))
            }
            Term::Global { .. } | Term::App { .. } => self.infer_spine(ctx, t, mode, pos),
            Term::Type { level, span } => match level.checked_add(1) {
                Some(l) if l < u32::MAX => Ok(sort_term(Sort::Type(l))),
                _ => err(E_UNIVERSE_OVERFLOW, *span, "universe level too large"),
            },
            Term::Own { .. } => Ok(sort_term(Sort::Type(1))),
            Term::Pi { mult, name, dom, cod, span } => {
                let s1 = self.check_type(ctx, dom)?;
                self.function_binder_ok(*mult, s1, *span)?;
                ctx.push(name.clone(), dom.clone(), *mult);
                let s2 = self.check_type(ctx, cod);
                ctx.pop(1);
                let s2 = s2?;
                Ok(sort_term(Sort::Type(level(s1).max(level(s2)))))
            }
            Term::Lam { mult, name, dom, body, span } => {
                let s = self.check_type(ctx, dom)?;
                self.function_binder_ok(*mult, s, *span)?;
                ctx.push(name.clone(), dom.clone(), *mult);
                let bt = self.infer(ctx, body, mode, Pos::Other);
                ctx.pop(1);
                let cod = bt?;
                Ok(mk(Term::Pi { mult: *mult, name: name.clone(), dom: dom.clone(), cod, span: Span::NONE }))
            }
            Term::Let { .. } => self.let_(ctx, t, None, mode, pos),
            Term::Int { .. } => Ok(global(I64)),
            Term::Str { span, .. } => {
                let ok = self
                    .m
                    .g
                    .get(STR)
                    .is_some_and(|g| matches!(g.kind, Kind::BuiltinType) && matches!(&*g.ty, Term::Type { .. } | Term::Own { .. }));
                if !ok {
                    return err(E_STR_TYPE, *span, "a string literal needs `Str` declared as a builtin type without parameters");
                }
                Ok(global(STR))
            }
            // The type is abstract and its operations never compute, so a literal is a
            // constant that conversion compares with other literals only.
            Term::Float { span, .. } => {
                let ok =
                    self.m.g.get(F64).is_some_and(|g| matches!(g.kind, Kind::BuiltinType) && matches!(&*g.ty, Term::Type { level: 0, .. }));
                if !ok {
                    return err(
                        E_FLOAT_TYPE,
                        *span,
                        "a float literal needs `f64` declared as a builtin type with no parameters of sort Type",
                    );
                }
                Ok(global(F64))
            }
            Term::Eq { ty, lhs, rhs, .. } => {
                let s = self.check_type(ctx, ty)?;
                self.check(ctx, lhs, ty, Mode::Ghost, Pos::Other)?;
                self.check(ctx, rhs, ty, Mode::Ghost, Pos::Other)?;
                Ok(sort_term(Sort::Type(level(s))))
            }
            Term::Refl { ty, val, .. } => {
                self.check_type(ctx, ty)?;
                self.check(ctx, val, ty, Mode::Ghost, Pos::Other)?;
                Ok(mk(Term::Eq { ty: ty.clone(), lhs: val.clone(), rhs: val.clone(), span: Span::NONE }))
            }
            Term::EqElim { ty, lhs, rhs, motive, proof, base, span } => {
                self.check_type(ctx, ty)?;
                self.check(ctx, lhs, ty, Mode::Ghost, Pos::Other)?;
                self.check(ctx, rhs, ty, Mode::Ghost, Pos::Other)?;
                let pty = self.infer(ctx, motive, Mode::Ghost, Pos::Other)?;
                self.elim_motive(ctx, &pty, ty, lhs, motive.span())?;
                let hty = mk(Term::Eq { ty: ty.clone(), lhs: lhs.clone(), rhs: rhs.clone(), span: Span::NONE });
                self.check(ctx, proof, &hty, Mode::Ghost, Pos::Other)?;
                let refl = mk(Term::Refl { ty: ty.clone(), val: lhs.clone(), span: Span::NONE });
                let dgoal = apps(motive.clone(), &[lhs.clone(), refl]);
                self.check(ctx, base, &dgoal, mode, Pos::Other)?;
                let _ = span;
                Ok(apps(motive.clone(), &[rhs.clone(), proof.clone()]))
            }
            Term::Match { .. } => self.match_(ctx, t, None, mode, pos),
            Term::Hole { span } => err(E_HOLE, *span, "a hole in an elaborated declaration"),
            Term::Auto { span } => err(E_CANNOT_INFER, *span, "`auto` needs a known goal"),
            Term::Loop { .. } => self.loop_(ctx, t, mode, pos),
            Term::Continue { span, .. } | Term::Break { span, .. } => {
                err(E_CANNOT_INFER, *span, "`continue` and `break` need a known type")
            }
            Term::Field { .. } => self.law(ctx, t, mode),
            Term::LeftOut { span } => err(E_NOT_ELABORATED, *span, "an argument that is left out"),
            Term::ByType { span, .. } => err(E_NOT_ELABORATED, *span, "a call without its function"),
        }
    }

    /// `pty` must be `(y: A) -> Eq(A, a, y) -> s` with `s` a sort (5.4; `Own` per 7.2).
    fn elim_motive(&mut self, ctx: &mut Ctx, pty: &TermRef, a_ty: &TermRef, a: &TermRef, span: Span) -> R<()> {
        let bad = || err(E_ELIM_MOTIVE, span, "Eq.elim motive must have type (y: A) -> Eq(A, a, y) -> Type(k)");
        let p = self.m.whnf(ctx, pty)?;
        let Term::Pi { dom: d1, cod: c1, .. } = &*p else { return bad() };
        if !self.m.conv(ctx, d1, a_ty)? {
            return bad();
        }
        ctx.push("y".into(), d1.clone(), Mult::Ghost);
        let r = (|| {
            let inner = self.m.whnf(ctx, c1)?;
            let Term::Pi { dom: d2, cod: c2, .. } = &*inner else { return Ok(false) };
            let want = mk(Term::Eq { ty: self.m.shift(a_ty, 1)?, lhs: self.m.shift(a, 1)?, rhs: var(0), span: Span::NONE });
            if !self.m.conv(ctx, d2, &want)? {
                return Ok(false);
            }
            ctx.push("e".into(), d2.clone(), Mult::Ghost);
            let s = self.m.whnf(ctx, c2);
            ctx.pop(1);
            Ok(matches!(&*s?, Term::Type { .. } | Term::Own { .. }))
        })();
        ctx.pop(1);
        if r? {
            Ok(())
        } else {
            bad()
        }
    }

    pub fn check(&mut self, ctx: &mut Ctx, t: &TermRef, goal: &TermRef, mode: Mode, pos: Pos) -> R<()> {
        let _g = self.m.enter()?;
        self.m.tick(1)?;
        self.tail_ok(t, pos)?;
        match &**t {
            Term::Lam { mult, name, dom, body, span } => {
                let g = self.m.whnf(ctx, goal)?;
                if let Term::Pi { mult: pm, dom: pdom, cod, .. } = &*g {
                    if (*pm == Mult::Ghost) != (*mult == Mult::Ghost) {
                        return err(E_LAM_MULT, *span, "lambda ghost-ness differs from the expected function type");
                    }
                    let s = self.check_type(ctx, dom)?;
                    self.function_binder_ok(*mult, s, *span)?;
                    self.eq_ty(ctx, dom, pdom, dom.span())?;
                    if (*pm == Mult::Ref) != (*mult == Mult::Ref) && mode == Mode::Runtime && !self.copyable(ctx, dom)? {
                        return err(E_LAM_MULT, *span, "only one of a lambda and its expected type borrows a linear parameter");
                    }
                    ctx.push(name.clone(), dom.clone(), *mult);
                    let r = match self.effect_body(ctx, body, cod, mode, *span) {
                        Ok(true) => Ok(()),
                        Ok(false) => self.check(ctx, body, cod, mode, Pos::Other),
                        Err(e) => Err(e),
                    };
                    ctx.pop(1);
                    return r;
                }
            }
            Term::Let { .. } => return self.let_(ctx, t, Some(goal), mode, pos).map(|_| ()),
            Term::Match { .. } => return self.match_(ctx, t, Some(goal), mode, pos).map(|_| ()),
            Term::Auto { span } => return self.auto(ctx, t, goal, *span),
            Term::Continue { .. } | Term::Break { .. } => return self.jump(ctx, t, mode),
            _ => {}
        }
        let ty = self.infer_here(ctx, t, mode, pos)?;
        if self.m.conv(ctx, &ty, goal)? || self.type_for_own(ctx, &ty, goal)? || self.ref_marks_only(ctx, &ty, goal, mode)? {
            return Ok(());
        }
        err(E_MISMATCH, t.span(), "type mismatch")
    }

    /// Whether a term of type `ty` may stand where `goal` is expected although the two
    /// differ: `ty` is `Type(0)` and `goal` is `Own` (docs/LANGUAGE.md 7.1). The
    /// kernel accepts this only for an argument. Here it is accepted wherever a term is
    /// checked, because elaborated declarations contain normal forms, in which such an
    /// argument may have been substituted for a type parameter in any position. `Own` and
    /// `Type(0)` are the same universe but for the discipline that `Own` adds, so this
    /// can only make a binder more restricted, never less.
    fn type_for_own(&self, ctx: &mut Ctx, ty: &TermRef, goal: &TermRef) -> R<bool> {
        let own = matches!(&*self.m.whnf(ctx, goal)?, Term::Own { .. });
        Ok(own && matches!(&*self.m.whnf(ctx, ty)?, Term::Type { level: 0, .. }))
    }

    /// A global or an application, with the proc rules of 5.1 and 5.7 and the
    /// `decreases` obligations of 8.1.
    fn infer_spine(&mut self, ctx: &mut Ctx, t: &TermRef, mode: Mode, pos: Pos) -> R<TermRef> {
        if let Some(ty) = self.type_known(ctx, t, mode, pos)? {
            return Ok(ty);
        }
        let effects = self.effects;
        let (head, args) = spine(t);
        let mut rec_call = None;
        let mut fty = match &*head {
            Term::Global { name, span } => {
                let Some(g) = self.m.g.get(name) else {
                    return err(E_UNKNOWN_GLOBAL, *span, format!("unknown global `{name}`"));
                };
                if let Kind::Proc { arity, .. } = g.kind {
                    if mode == Mode::Ghost {
                        return err(E_PROC_IN_GHOST, *span, format!("proc `{name}` in ghost code"));
                    }
                    if !self.in_proc {
                        return err(E_PROC_IN_FN, *span, format!("proc `{name}` in the body of a fn"));
                    }
                    if !pos.runs() || args.len() != arity {
                        return err(
                            E_PROC_PLACEMENT,
                            t.span(),
                            format!("a call to proc `{name}` must be saturated and a let value or tail of a proc body"),
                        );
                    }
                }
                if let Some(r) = &self.rec {
                    if let Some((arity, _)) = r.called(name) {
                        if args.len() < arity {
                            return err(
                                E_DECREASES,
                                t.span(),
                                format!("`{name}` may occur in its body, and in its group, only fully applied"),
                            );
                        }
                        rec_call = Some(name.clone());
                    }
                }
                g.ty.clone()
            }
            _ => self.infer(ctx, &head, mode, Pos::Other)?,
        };
        // The type that the parameters for members after it are about, and the name of its parameter.
        let mut of: Option<(Name, &TermRef)> = None;
        // The linear fields of a view are views.
        let lends = pos.lends() && matches!(&*head, Term::Global { name, .. } if matches!(self.kind(name), Some(Kind::Ctor { .. })));
        for a in &args {
            let p = self.m.whnf(ctx, &fty)?;
            let Term::Pi { mult, name, dom, cod, .. } = &*p else {
                return err(E_NOT_FUNCTION, a.span(), "applying a term that is not a function");
            };
            let apos = if *mult == Mult::Ref || (lends && *mult == Mult::Linear) { Pos::Place } else { Pos::Other };
            self.check(ctx, a, dom, ghost_if(*mult, mode), apos)?;
            if asked(name).is_none() {
                of = Some((name.clone(), a));
            } else if let Some((member, ty)) = of.as_ref().and_then(|(of, ty)| Some((asked_of(name, of)?, *ty))) {
                if !self.fits(ctx, a, ty, member)? {
                    return err(E_MEMBER, a.span(), format!("the argument for `{name}` is another member, or that of another type"));
                }
            }
            fty = self.m.subst1(cod, a)?;
        }
        if let Some(name) = rec_call {
            self.obligations(ctx, t, &name, &args)?;
        }
        if mode == Mode::Runtime {
            self.projection_use(ctx, &head, args.len(), &fty, t.span(), pos)?;
        }
        if !args.is_empty() && matches!(&*head, Term::Var { .. }) {
            return self.effect_call(ctx, t, fty, mode, pos);
        }
        if !args.is_empty() && self.effects == effects {
            self.type_found(ctx, t, (&head, &args), mode, pos, &fty)?;
        }
        Ok(fty)
    }

    fn let_(&mut self, ctx: &mut Ctx, t: &TermRef, goal: Option<&TermRef>, mode: Mode, pos: Pos) -> R<TermRef> {
        self.let_after(ctx, t, 0, goal, mode, pos)
    }

    /// `let_` for a `let` that is a branch of a `par let`, where the innermost `earlier`
    /// entries of `ctx` are the results of the branches before it; 0 for any other `let`.
    ///
    /// Branches run at the same time, and a proc need not return. So the result of an earlier
    /// branch, a proof above all, may not exist while this one runs, and nothing in this one
    /// may rest on it. Those entries are taken away while its type and value are checked.
    fn let_after(&mut self, ctx: &mut Ctx, t: &TermRef, earlier: u32, goal: Option<&TermRef>, mode: Mode, pos: Pos) -> R<TermRef> {
        let Term::Let { mult, name, ty, val, body, span, run } = &**t else {
            return err(E_INTERNAL, t.span(), "not a let");
        };
        let Some(ty) = ty else { return err(E_NOT_ELABORATED, *span, "a let without its type") };
        if *mult == Mult::Ref && (*run != Run::Here || earlier > 0) {
            return err(E_RUN_MARK, *span, "a borrowed variable for what runs beside the rest");
        }
        if mode == Mode::Runtime {
            self.run_mark(ctx, t)?;
        }
        let next = match (run, &**body) {
            (Run::WithNext, Term::Let { .. }) => Some(earlier + 1),
            (Run::WithNext, _) => return err(E_RUN_MARK, *span, "the last branch of a `par let` is missing"),
            _ => None,
        };
        let effects = self.effects;
        let ty = if earlier == 0 {
            self.let_type(ctx, *mult, ty, val, *span, mode, pos)?
        } else {
            let (Some(ty), Some(val)) = (self.m.outside(ty, earlier)?, self.m.outside(val, earlier)?) else {
                return err(E_RUN_MARK, *span, "a branch of a `par let` uses the result of an earlier one");
            };
            let before = ctx.len().saturating_sub(earlier as usize);
            let results = ctx.e.split_off(before);
            let ty = self.let_type(ctx, *mult, &ty, &val, *span, mode, pos);
            ctx.e.truncate(before);
            ctx.e.extend(results);
            self.m.shift(&ty?, earlier)?
        };
        let opaque = self.m.opaque_value(val) || self.effects != effects;
        let tests = self.tests.len();
        if is_test(val) {
            self.tests.push(ctx.len());
        }
        ctx.e.push(Entry { name: name.clone(), ty, mult: *mult, def: if opaque { None } else { Some(val.clone()) } });
        let r = match goal {
            Some(g) => self.m.shift(g, 1).and_then(|g1| match next {
                Some(n) => self.let_after(ctx, body, n, Some(&g1), mode, pos).map(|_| g.clone()),
                None => self.check(ctx, body, &g1, mode, pos).map(|_| g.clone()),
            }),
            None => {
                let found = match next {
                    Some(n) => self.let_after(ctx, body, n, None, mode, pos),
                    None => self.infer(ctx, body, mode, pos),
                };
                found.and_then(|bt| {
                    if opaque && self.m.has_free(&bt, 0)? {
                        return err(E_CANNOT_INFER, body.span(), "the type of this block depends on an opaque let");
                    }
                    self.m.subst1(&bt, val)
                })
            }
        };
        ctx.pop(1);
        self.tests.truncate(tests);
        r
    }

    /// Checks the type `ty` and the value `val` of a `let`; returns the type to go on with.
    #[allow(clippy::too_many_arguments)]
    fn let_type(&mut self, ctx: &mut Ctx, mult: Mult, ty: &TermRef, val: &TermRef, span: Span, mode: Mode, pos: Pos) -> R<TermRef> {
        let vpos = match (mult, pos.runs() || pos == Pos::LoopTail) {
            (Mult::Ref, true) => Pos::PlaceStmt,
            (Mult::Ref, false) => Pos::Place,
            (Mult::Many | Mult::Linear, true) => Pos::Stmt,
            _ => Pos::Other,
        };
        let depth = ctx.len();
        match self.check_type(ctx, ty) {
            Ok(s) => {
                self.binder_ok(mult, s, mult == Mult::Ref, span)?;
                self.check(ctx, val, ty, ghost_if(mult, mode), vpos)?;
                Ok(ty.clone())
            }
            // The kernel records the type of a let that the source gives none, after
            // computing it. An `auto` from the body of a function that was unfolded then
            // stands where the parameters' facts are not in scope, and is not proved again.
            // Such a type is accepted when it is equal to the one found for the value here,
            // which is a type because it was found by these rules, and which is used from
            // here on.
            Err(e) => {
                ctx.pop(ctx.len() - depth);
                if !finds_type(val) {
                    return Err(e);
                }
                let found = self.infer(ctx, val, ghost_if(mult, mode), vpos)?;
                if !self.m.conv(ctx, &found, ty)? {
                    return Err(e);
                }
                let s = self.sort_of(ctx, &found)?;
                self.binder_ok(mult, s, mult == Mult::Ref, span)?;
                Ok(found)
            }
        }
    }

    fn match_(&mut self, ctx: &mut Ctx, t: &TermRef, goal: Option<&TermRef>, mode: Mode, pos: Pos) -> R<TermRef> {
        let Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } = &**t else {
            return err(E_INTERNAL, t.span(), "not a match");
        };
        let (Some(scrut_ty), Some(motive)) = (scrut_ty, motive) else {
            return err(E_NOT_ELABORATED, *span, "a match without its scrutinee type or motive");
        };
        let sty = self.infer(ctx, scrut, mode, if *borrow { Pos::Place } else { Pos::Other })?;
        if mode == Mode::Runtime {
            self.borrow_mark(ctx, scrut, *borrow, *span)?;
        }
        // Only compared, not checked: what the recorded type is equal to is a type, and the
        // rest of this rule uses the type found here (see `let_`).
        if !self.m.conv(ctx, &sty, scrut_ty)? {
            return err(E_SCRUT_TY, *span, "the recorded scrutinee type is not the scrutinee's type");
        }
        let w = self.m.whnf(ctx, &sty)?;
        let (h, dargs) = spine(&w);
        let decl = match &*h {
            Term::Global { name, .. } => match self.kind(name) {
                Some(Kind::Data { decl, .. }) if decl.params.len() == dargs.len() => decl.clone(),
                _ => return err(E_NOT_DATA, scrut.span(), "the scrutinee's type is not a data type"),
            },
            _ => return err(E_NOT_DATA, scrut.span(), "the scrutinee's type is not a data type"),
        };
        // The motive, over the scrutinee (always ghost).
        let depth = ctx.len();
        ctx.push(motive.name.clone(), w.clone(), Mult::Ghost);
        let ms = self.check_type(ctx, &motive.body);
        ctx.pop(ctx.len() - depth);
        let motive = match ms {
            Ok(_) => motive.body.clone(),
            // A constant motive that is the expected type written out by the kernel (see
            // `let_`). The expected type is known to be one, so it is used from here on.
            Err(e) => {
                let Some(g) = goal else { return Err(e) };
                if self.m.has_free(&motive.body, 0)? {
                    return Err(e);
                }
                let constant = self.m.subst1(&motive.body, scrut)?;
                if !self.m.conv(ctx, &constant, g)? {
                    return Err(e);
                }
                self.m.shift(g, 1)?
            }
        };
        // Coverage: exactly one arm per constructor, binding every field.
        let mut seen = vec![false; decl.ctors.len()];
        let mut which = Vec::with_capacity(arms.len());
        for a in arms {
            let Some(ci) = decl.ctors.iter().position(|c| c.name == a.ctor) else {
                return err(E_COVERAGE, a.span, format!("`{}` is not a constructor of `{}`", a.ctor, decl.name));
            };
            if std::mem::replace(&mut seen[ci], true) {
                return err(E_COVERAGE, a.span, format!("two arms for `{}`", a.ctor));
            }
            if a.binders.len() != decl.ctors[ci].fields.len() {
                return err(E_COVERAGE, a.span, format!("the arm for `{}` binds the wrong number of fields", a.ctor));
            }
            if a.mults.len() != a.binders.len() {
                return err(E_NOT_ELABORATED, a.span, "an arm without its binder multiplicities");
            }
            which.push(ci);
        }
        if seen.iter().any(|s| !s) {
            return err(E_COVERAGE, *span, format!("a match on `{}` missing an arm", decl.name));
        }
        let apos = if pos == Pos::LoopTail || pos.runs() || pos.lends() { pos } else { Pos::Other };
        let cname = |c: &str| -> Name { format!("{}.{}", decl.name, c).into() };
        for (a, &ci) in arms.iter().zip(&which) {
            let c = &decl.ctors[ci];
            let k = c.fields.len();
            let base = ctx.len();
            let r = (|| {
                for (j, f) in c.fields.iter().enumerate() {
                    let mut vals = Vec::with_capacity(dargs.len() + j);
                    for d in &dargs {
                        vals.push(self.m.shift(d, u32::try_from(j).unwrap_or(u32::MAX))?);
                    }
                    for l in 0..j {
                        vals.push(var(u32::try_from(j - 1 - l).unwrap_or(u32::MAX)));
                    }
                    let fty = self.m.rebind(&f.ty, &vals, 0)?;
                    // A field declared linear is copyable in this instance of the data
                    // type when a parameter `T: Own` was given a type of sort `Type(0)`.
                    let want = match f.mult {
                        Mult::Ghost => Mult::Ghost,
                        Mult::Linear if self.copyable(ctx, &fty)? => Mult::Many,
                        Mult::Linear if *borrow => Mult::Ref,
                        m => m,
                    };
                    // Ghost code is not run, so there only ghost-ness means anything. (A
                    // normal form in a type keeps the marks of the body it was unfolded
                    // from, where the scrutinee may have been a borrowed variable.)
                    let ok = a.mults[j] == want || (mode == Mode::Ghost && a.mults[j] != Mult::Ghost && want != Mult::Ghost);
                    if !ok {
                        return err(E_MULT_SORT, a.span, format!("arm binder `{}` has the wrong multiplicity", a.binders[j]));
                    }
                    ctx.push(a.binders[j].clone(), fty, want);
                }
                let k32 = u32::try_from(k).unwrap_or(u32::MAX);
                let mut cargs = Vec::with_capacity(dargs.len() + k);
                for d in &dargs {
                    cargs.push(self.m.shift(d, k32)?);
                }
                for l in 0..k {
                    cargs.push(var(u32::try_from(k - 1 - l).unwrap_or(u32::MAX)));
                }
                let mut ctor = apps(global(&cname(&c.name)), &cargs);
                let mut extra = 0;
                if let Some(h) = eq_name {
                    let eq =
                        mk(Term::Eq { ty: self.m.shift(&w, k32)?, lhs: self.m.shift(scrut, k32)?, rhs: ctor.clone(), span: Span::NONE });
                    ctx.push(h.clone(), eq, Mult::Ghost);
                    ctor = self.m.shift(&ctor, 1)?;
                    extra = 1;
                }
                debug_assert_eq!(arm_binders(a, eq_name.is_some()), k32 + extra);
                let agoal = self.m.rebind(&motive, &[ctor], k32 + extra)?;
                self.check(ctx, &a.body, &agoal, mode, apos)
            })();
            ctx.pop(ctx.len() - base);
            r?;
        }
        let rty = self.m.subst1(&motive, scrut)?;
        if let Some(g) = goal {
            if !self.m.conv(ctx, &rty, g)? {
                return err(E_MISMATCH, *span, "the type of the match is not the expected type");
            }
        }
        Ok(rty)
    }

    fn loop_(&mut self, ctx: &mut Ctx, t: &TermRef, mode: Mode, pos: Pos) -> R<TermRef> {
        let Term::Loop { vars, ret, ends, body, span } = &**t else { return err(E_INTERNAL, t.span(), "not a loop") };
        if !self.in_proc || mode != Mode::Runtime || !pos.runs() {
            return err(E_LOOP_PLACEMENT, *span, "a loop outside a statement position of a proc body");
        }
        self.check_type(ctx, ret)?;
        let outer = ctx.len();
        // The variables' types, each in scope of the earlier variables.
        let r = (|| {
            for v in vars {
                let s = self.check_type(ctx, &v.ty)?;
                self.binder_ok(v.mult, s, true, v.span)?;
                ctx.push(v.name.clone(), v.ty.clone(), v.mult);
            }
            Ok(())
        })();
        ctx.pop(ctx.len() - outer);
        r?;
        // Each initial value, outside the loop, with earlier variables replaced by the
        // earlier initial values.
        let inits: Vec<TermRef> = vars.iter().map(|v| v.init.clone()).collect();
        for (i, v) in vars.iter().enumerate() {
            let goal = self.m.rebind(&v.ty, &inits[..i], 0)?;
            self.check(ctx, &v.init, &goal, ghost_if(v.mult, mode), looked_at(v.mult))?;
        }
        for v in vars {
            ctx.push(v.name.clone(), v.ty.clone(), v.mult);
        }
        let n = u32::try_from(vars.len()).unwrap_or(u32::MAX);
        let r = (|| {
            let rgoal = self.m.shift(ret, n)?;
            if let Some(m) = ends.measure() {
                self.check(ctx, m, &global(I64), Mode::Ghost, Pos::Other)?;
            }
            self.loops.push(Frame {
                outer,
                tys: vars.iter().map(|v| v.ty.clone()).collect(),
                mults: vars.iter().map(|v| v.mult).collect(),
                ret: ret.clone(),
                gives: if pos.lends() { Pos::Place } else { Pos::Other },
                measure: ends.measure().cloned(),
            });
            let r = self.check(ctx, body, &rgoal, Mode::Runtime, Pos::LoopTail);
            self.loops.pop();
            r
        })();
        ctx.pop(ctx.len() - outer);
        r?;
        if matches!(ends, Rounds::Apart) {
            let Some(part) = termination::rounds_take_apart(&self.m, vars.len(), body)? else {
                return err(E_ROUNDS, *span, "a round of this loop goes on with more than a part of what the one before had");
            };
            self.keep(t, ctx.len(), Reason::Part(u32::try_from(part).unwrap_or(u32::MAX)));
        }
        Ok(ret.clone())
    }

    /// `continue(args)` or `break(v)` in a loop tail position (6.6).
    fn jump(&mut self, ctx: &mut Ctx, t: &TermRef, mode: Mode) -> R<()> {
        let Some(f) = self.loops.last() else {
            return err(E_LOOP_TAIL, t.span(), "`continue` or `break` outside a loop");
        };
        let (outer, tys, mults, ret, gives, measure) = (f.outer, f.tys.clone(), f.mults.clone(), f.ret.clone(), f.gives, f.measure.clone());
        let Some(lift) = ctx.len().checked_sub(outer).and_then(|l| u32::try_from(l).ok()) else {
            return err(E_INTERNAL, t.span(), "loop frame deeper than the context");
        };
        match &**t {
            Term::Continue { args, span } => {
                if args.len() != tys.len() {
                    return err(E_CONTINUE_ARITY, *span, "`continue` with the wrong number of arguments");
                }
                for (i, a) in args.iter().enumerate() {
                    let goal = self.m.rebind(&tys[i], &args[..i], lift)?;
                    self.check(ctx, a, &goal, ghost_if(mults[i], mode), looked_at(mults[i]))?;
                }
                let Some(m) = measure else { return Ok(()) };
                let Some(since) = u32::try_from(args.len()).ok().and_then(|n| lift.checked_sub(n)) else {
                    return err(E_INTERNAL, *span, "`continue` outside the scope of its loop");
                };
                let less = is_true(I64_LT, &self.m.rebind(&m, args, lift)?, &self.m.shift(&m, since)?);
                let why = self.why(ctx, &less)?;
                if matches!(why, Why::Unproved | Why::NoFact) {
                    return self.unproved(E_ROUNDS, *span, "cannot show that the measure of the loop gets smaller here");
                }
                if self.m.g.reasons.is_some() {
                    if let Some(reason) = self.found(ctx, &less, why, *span)? {
                        self.keep(t, ctx.len(), reason);
                    }
                }
                Ok(())
            }
            Term::Break { value, .. } => {
                let goal = self.m.shift(&ret, lift)?;
                self.check(ctx, value, &goal, mode, gives)
            }
            _ => err(E_INTERNAL, t.span(), "not a jump"),
        }
    }

    /// Whether the facts among the types of the variables in scope prove `goal`, all written in
    /// this form. `fewer`: from less than all of them, as in `proved_from_fewer`.
    fn proved_in(&self, ctx: &mut Ctx, goal: &TermRef, form: Written, fewer: bool) -> R<Why> {
        let mut given = self.given.borrow_mut();
        let Some(question) = given.question(&self.m, ctx, goal, form, |ty| !self.is_named_type(ty))? else { return Ok(Why::NoFact) };
        let Question { hyps, places, goal } = question;
        let why = |from: Option<Vec<usize>>| from.map_or(Why::Unproved, |f| Why::Facts(form, f.into_iter().map(|i| places[i]).collect()));
        if fewer {
            let tests: Vec<usize> = (0..hyps.len()).filter(|i| self.tests.contains(&places[*i])).collect();
            return Ok(why(proved_from_fewer(&hyps, &tests, &goal)));
        }
        // Where no call was opened these are the short forms, which were tried.
        let tried = form == Written::Open && !self.m.opened_a_call();
        Ok(if tried { Why::Unproved } else { why(prove(&hyps, &goal)) })
    }

    /// Whether the facts in scope prove `goal` in one of the forms of `facts.rs`, or its two
    /// sides are equal by definition (8.1; the kernel elaborates such an `auto` to `refl`).
    /// `None` when it is not a fact.
    pub(crate) fn proved(&self, ctx: &mut Ctx, goal: &TermRef) -> R<Option<bool>> {
        Ok(match self.why(ctx, goal)? {
            Why::NoFact => None,
            Why::Unproved => Some(false),
            Why::Equal | Why::Facts(..) => Some(true),
        })
    }

    fn why(&self, ctx: &mut Ctx, goal: &TermRef) -> R<Why> {
        untold();
        self.m.left_a_call();
        for form in [Written::Light, Written::Short] {
            let why = self.proved_in(ctx, goal, form, false)?;
            if matches!(why, Why::Facts(..)) {
                return Ok(why);
            }
        }
        if equal(&self.m, ctx, goal)? {
            return Ok(Why::Equal);
        }
        if self.m.left_a_call() {
            let why = self.proved_in(ctx, goal, Written::Open, false)?;
            if matches!(why, Why::Facts(..)) {
                return Ok(why);
            }
        }
        let all = self.proved_in(ctx, goal, Written::Normal, false)?;
        if !matches!(all, Why::Unproved) || self.tests.is_empty() {
            return Ok(all);
        }
        for form in [Written::Light, Written::Short, Written::Normal] {
            let why = self.proved_in(ctx, goal, form, true)?;
            if matches!(why, Why::Facts(..)) {
                return Ok(why);
            }
        }
        Ok(Why::Unproved)
    }

    /// The error for a goal that [`Checker::why`] just found no proof of: this one, unless the solver has a proof that it could not write down.
    pub(crate) fn unproved<T>(&self, code: &'static str, span: Span, msg: impl Into<String>) -> R<T> {
        if untold() {
            return err(
                E_GAVE_UP,
                span,
                "the solver proves this, but its proof has too many steps or too large numbers to be followed; not verified. \
                 State a step of the proof in front of it",
            );
        }
        err(code, span, msg)
    }

    /// The `auto` `t`.
    fn auto(&mut self, ctx: &mut Ctx, t: &TermRef, goal: &TermRef, span: Span) -> R<()> {
        let why = self.why(ctx, goal)?;
        match why {
            Why::Equal | Why::Facts(..) => {}
            Why::Unproved => return self.unproved(E_AUTO_UNPROVED, span, "the solver did not prove the goal of `auto`"),
            Why::NoFact => return err(E_AUTO_GOAL, span, "the goal of `auto` is not an arithmetic fact"),
        }
        if self.m.g.reasons.is_some() {
            if let Some(reason) = self.found(ctx, goal, why, span)? {
                self.keep(t, ctx.len(), reason);
            }
        }
        Ok(())
    }

    fn keep(&self, t: &TermRef, scope: usize, reason: Reason) {
        if let Some(all) = &self.m.g.reasons {
            let scope = u32::try_from(scope).unwrap_or(u32::MAX);
            vow_core::written::note(&mut all.borrow_mut(), (vow_core::written::address(t), scope), reason);
        }
    }

    /// The reason for `goal`, which holds for `why`.
    fn found(&mut self, ctx: &mut Ctx, goal: &TermRef, why: Why, span: Span) -> R<Option<Reason>> {
        let Why::Facts(form, from) = why else { return Ok(Some(Reason::Equal)) };
        let own = Machine::new(self.m.g, self.for_reasons, span);
        own.depth.set(self.m.depth.get());
        let found = unless_too_much(ctx, |ctx| reason(&own, ctx, goal, form, from));
        self.for_reasons = own.fuel();
        Ok(found?.map(|found| match found {
            Found::Reason(reason) => reason,
            Found::Restated(r) => {
                self.keep(&r.auto, r.scope, r.reason);
                Reason::Term(r.term)
            }
        }))
    }

    /// At a call of `name`, which is the function itself or one on a circle of calls with it: `m' < m` and `0 <= m'` (8.1), each a
    /// goal like those of `auto`, where `m` is the measure of the function that is checked and `m'` that of `name`.
    fn obligations(&mut self, ctx: &mut Ctx, t: &TermRef, name: &str, args: &[TermRef]) -> R<()> {
        let span = t.span();
        let Some((rec, (arity, called))) = self.rec.as_ref().and_then(|r| Some((r, r.called(name)?))) else { return Ok(()) };
        let (measure, called) = (rec.measure.clone(), called.clone());
        let Some(lift) = ctx.len().checked_sub(rec.arity).and_then(|l| u32::try_from(l).ok()) else {
            return err(E_INTERNAL, span, "recursive call outside the function body");
        };
        let now = self.m.shift(&measure, lift)?;
        let next = self.m.rebind(&called, &args[..arity], 0)?;
        let zero = mk(Term::Int { value: 0, span: Span::NONE });
        let mut reasons = [None, None];
        for (goal, reason) in [is_true(I64_LT, &next, &now), is_true(I64_LE, &zero, &next)].iter().zip(&mut reasons) {
            let why = self.why(ctx, goal)?;
            if matches!(why, Why::Unproved | Why::NoFact) {
                return self.unproved(E_DECREASES_UNPROVED, span, format!("cannot show that the measure of `{name}` decreases here"));
            }
            if self.m.g.reasons.is_some() {
                *reason = self.found(ctx, goal, why, span)?;
            }
        }
        if self.m.g.reasons.is_some() {
            self.keep(t, ctx.len(), Reason::Falls(Box::new(reasons)));
        }
        Ok(())
    }
}

/// The goal `op(a, b)`.
pub(crate) fn is_true(op: &str, a: &TermRef, b: &TermRef) -> TermRef {
    let lhs = apps(global(op), &[a.clone(), b.clone()]);
    mk(Term::Eq { ty: global(BOOL), lhs, rhs: global(BOOL_TRUE), span: Span::NONE })
}

/// Whether `val` is `i64.add_must_fit(a, b)` or its like.
fn is_test(val: &TermRef) -> bool {
    let Term::App { fun, .. } = &**val else { return false };
    let Term::App { fun, .. } = &**fun else { return false };
    matches!(&**fun, Term::Global { name, .. } if OVERFLOWING.iter().any(|o| **name == *o.must_fit))
}

/// The last tests that `proved_from_fewer` tries.
const LAST_TESTS: usize = 16;

/// Whether `goal` is an equation of numbers or of truth values whose sides are equal by definition.
fn equal(m: &Machine, ctx: &mut Ctx, goal: &TermRef) -> R<bool> {
    if let Term::Eq { ty, lhs, rhs, .. } = &*m.whnf(ctx, goal)? {
        let t = m.whnf(ctx, ty)?;
        let arith = matches!(&*t, Term::Global { name, .. } if &**name == I64 || &**name == BOOL);
        return Ok(arith && m.conv(ctx, lhs, rhs)?);
    }
    Ok(false)
}

/// What is only looked for to say why something holds that is proved. When that is too much work, there is nothing to say.
/// Work that gives up below binders leaves their variables in `ctx`. They are taken out again: the check goes on with it.
fn unless_too_much<T: Default>(ctx: &mut Ctx, find: impl FnOnce(&mut Ctx) -> R<T>) -> R<T> {
    let scope = ctx.len();
    let found = find(ctx);
    ctx.e.truncate(scope);
    match found {
        Err(e) if [E_GAVE_UP, E_TOO_DEEP].contains(&e.code) => Ok(T::default()),
        found => found,
    }
}

/// That its sides are equal, or the certificate for the goal from the types of the variables at these places, in this form, or from those of them that it needs.
fn reason(m: &Machine, ctx: &mut Ctx, goal_type: &TermRef, form: Written, mut from: Vec<usize>) -> R<Option<Found>> {
    let d = ctx.len();
    let mut found = None;
    loop {
        // Numbered as in the goal and these facts alone.
        let mut atoms = Atoms::default();
        let Some(goal) = atoms.fact_in(m, ctx, goal_type, form)? else { break };
        let mut hyps = Vec::new();
        for l in &from {
            let ty = m.shift(&ctx.e[*l].ty, u32::try_from(d - l).unwrap_or(u32::MAX))?;
            hyps.extend(atoms.fact_in(m, ctx, &ty, form)?);
        }
        let Some((certificate, used)) = certificate(&hyps, &goal) else { break };
        let how = match form {
            Written::Light => 0,
            Written::Short => 1,
            Written::Open => 2,
            Written::Normal => 3,
        };
        let facts = from.iter().map(|l| u32::try_from(d - 1 - l).unwrap_or(u32::MAX)).collect();
        found = Some(Reason::Facts { form: how, facts, certificate, plan: None });
        if used.is_empty() && unless_too_much(ctx, |ctx| equal(m, ctx, goal_type))? {
            return Ok(Some(Found::Reason(Reason::Equal)));
        }
        if used.len() == from.len() {
            break;
        }
        from = used.into_iter().filter_map(|i| from.get(i).copied()).collect();
    }
    if let Some(Reason::Facts { plan, .. }) = &mut found {
        *plan = unless_too_much(ctx, |ctx| planned(m, ctx, goal_type, &from))?;
        if plan.is_none() {
            return Ok(unless_too_much(ctx, |ctx| restated(m, ctx, goal_type, form, &from))?
                .map(Found::Restated)
                .or(found.map(Found::Reason)));
        }
    }
    Ok(found.map(Found::Reason))
}

/// What is written for an `auto`.
enum Found {
    Reason(Reason),
    Restated(Restated),
}

/// A term for the goal, and the `auto` in it with its reason and the variables that are in scope of it.
struct Restated {
    term: TermRef,
    auto: TermRef,
    scope: usize,
    reason: Reason,
}

/// The most nodes of the types that are written again for one `auto`.
const MOST_RESTATED: usize = 20_000;

/// `let h1: F1 = x1; .. let g: G = auto; g`, where `F1` is what the type of the variable `x1` computes to in this form and `G` what the goal does.
/// The facts are ghosts, as what they are made of may be. So the `auto` has a plan for terms as they stand, and a `let` says that they are the same types.
fn restated(m: &Machine, ctx: &mut Ctx, goal_type: &TermRef, form: Written, from: &[usize]) -> R<Option<Restated>> {
    let d = ctx.len();
    let mut lets = Vec::new();
    let mut left = MOST_RESTATED;
    let mut one = |ctx: &mut Ctx, t: &TermRef| -> R<Option<TermRef>> {
        let t = form.equation(m, ctx, t)?;
        Ok(t.filter(|t| fits_in(t, &mut left)))
    };
    for l in from {
        let n = ctx.len();
        let ty = m.shift(&ctx.e[*l].ty, u32::try_from(n - l).unwrap_or(u32::MAX))?;
        let Some(ty) = one(ctx, &ty)? else { return Ok(None) };
        lets.push((Mult::Ghost, ty.clone(), crate::env::var(u32::try_from(n - 1 - l).unwrap_or(u32::MAX))));
        ctx.push("h".into(), ty, Mult::Ghost);
    }
    let scope = ctx.len();
    let goal = m.shift(goal_type, u32::try_from(lets.len()).unwrap_or(u32::MAX))?;
    let Some(goal) = one(ctx, &goal)? else { return Ok(None) };
    let places: Vec<usize> = (d..scope).collect();
    let Some(plan) = planned(m, ctx, &goal, &places)? else { return Ok(None) };
    let auto = mk(Term::Auto { span: Span::NONE });
    let reason = Reason::Facts { form: 0, facts: Vec::new(), certificate: Vec::new(), plan: Some(plan) };
    lets.push((Mult::Many, goal, auto.clone()));
    let term = lets.into_iter().rev().fold(crate::env::var(0), |body, (mult, ty, val)| {
        mk(Term::Let { mult, name: "h".into(), ty: Some(ty), val, body, span: Span::NONE, run: Run::Here })
    });
    Ok(Some(Restated { term, auto, scope, reason }))
}

/// Whether `t` has at most `left` nodes, which are taken away.
fn fits_in(t: &Term, left: &mut usize) -> bool {
    *left = left.saturating_sub(1);
    if *left > 0 {
        for_children(t, &mut |t| _ = fits_in(t, left));
    }
    *left > 0
}

/// Whether `goal` follows from `hyps` without `tests`, some of them, or with one or two of those. The kernel writes the tests of sums in
/// front of a statement after it has proved what stands behind it, each because some proof needs it. So another proof may have been
/// found without it, and the solver can lose a proof when it gets one more fact. What follows from some of the facts follows from all.
fn proved_from_fewer(hyps: &[&Fact], tests: &[usize], goal: &Fact) -> Option<Vec<usize>> {
    let with = |some: &[usize]| {
        let taken: Vec<usize> = (0..hyps.len()).filter(|i| !tests.contains(i) || some.contains(i)).collect();
        let from = prove(&taken.iter().map(|i| hyps[*i]).collect::<Vec<_>>(), goal)?;
        Some(from.into_iter().map(|i| taken[i]).collect())
    };
    let last = &tests[tests.len().saturating_sub(LAST_TESTS)..];
    if tests.is_empty() {
        return None;
    }
    with(&[])
        .or_else(|| last.iter().rev().find_map(|t| with(&[*t])))
        .or_else(|| (0..last.len()).rev().find_map(|i| last[..i].iter().rev().find_map(|t| with(&[*t, last[i]]))))
}

/// Asks the solver, first with the hypotheses nearest to the goal, then with about four
/// times as many, and so on. The distance of a hypothesis is the number of steps from the goal
/// through hypotheses that share an unknown. Dropping hypotheses only weakens what is assumed, so
/// a proof from some of them is a proof. Those that nothing connects with the goal say something about it
/// only when they contradict each other, which is asked last. The places of those that it was proved from.
fn prove(hyps: &[&Fact], goal: &Fact) -> Option<Vec<usize>> {
    // A fact that is there twice is taken once.
    let mut seen: std::collections::HashSet<&Fact, crate::env::Fast> = Default::default();
    let own: Vec<usize> = (0..hyps.len()).filter(|i| seen.insert(hyps[*i])).collect();
    let dist = distances(hyps, goal);
    let within = |limit: usize| own.iter().copied().filter(|i| dist[*i] <= limit).collect::<Vec<usize>>();
    let farthest = own.iter().map(|i| dist[*i]).filter(|d| *d != usize::MAX).max().unwrap_or(0);
    let (mut wanted, mut limit) = (8, if own.len() <= 8 { farthest } else { 0 });
    loop {
        let mut near = within(limit);
        while limit < farthest && near.len() < wanted {
            limit += 1;
            near = within(limit);
        }
        if follows(near.iter().map(|i| hyps[*i]), goal) {
            return Some(near);
        }
        if limit == farthest {
            break;
        }
        wanted = near.len().saturating_mul(4);
    }
    let rest: Vec<usize> = own.into_iter().filter(|i| dist[*i] == usize::MAX).collect();
    let never = Fact { rel: Rel::Eq, lhs: Number::Const(0), rhs: Number::Const(1), holds: true };
    (!rest.is_empty() && follows(rest.iter().map(|i| hyps[*i]), &never)).then_some(rest)
}

/// The distance of each hypothesis from the goal: 0 without unknowns, 1 when it shares one
/// with the goal, one more than the nearest hypothesis it shares one with otherwise, and
/// `usize::MAX` when nothing connects them.
fn distances(hyps: &[&Fact], goal: &Fact) -> Vec<usize> {
    let unknowns = |f: &Fact| {
        let mut out = Vec::new();
        let mut stack = vec![&f.lhs, &f.rhs];
        while let Some(n) = stack.pop() {
            match n {
                Number::Const(_) => {}
                Number::Unknown(a) => out.push(*a),
                // Counted down, so that a truth value is not taken for a number.
                Number::Flag(a) => out.push(!*a),
                Number::Op(_, a, b) => stack.extend([&**a, &**b]),
                Number::If(c, a, b) => stack.extend([&c.lhs, &c.rhs, &**a, &**b]),
            }
        }
        out
    };
    let per: Vec<Vec<u32>> = hyps.iter().map(|h| unknowns(h)).collect();
    let mut users: std::collections::HashMap<u32, Vec<usize>, crate::env::Fast> = Default::default();
    for (i, us) in per.iter().enumerate() {
        for u in us {
            users.entry(*u).or_default().push(i);
        }
    }
    let mut dist: Vec<usize> = per.iter().map(|us| if us.is_empty() { 0 } else { usize::MAX }).collect();
    let mut level = 0;
    let mut frontier = unknowns(goal);
    while !frontier.is_empty() {
        level += 1;
        let mut next = Vec::new();
        for u in frontier {
            // Each unknown is expanded once: its first expansion is from the nearest side.
            for i in users.remove(&u).unwrap_or_default() {
                if dist[i] == usize::MAX {
                    dist[i] = level;
                    next.extend(per[i].iter().copied());
                }
            }
        }
        frontier = next;
    }
    dist
}

/// Whether `infer` finds the type of `t` without being told what is expected: everywhere
/// but where the value is an `auto`.
fn finds_type(t: &Term) -> bool {
    match t {
        Term::Auto { .. } | Term::Hole { .. } | Term::Continue { .. } | Term::Break { .. } => false,
        Term::Let { body, .. } | Term::Lam { body, .. } => finds_type(body),
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::numbers::{Number, Rel};

    /// What looks for a reason may give up below a binder. The context is then what it was before.
    #[test]
    fn what_gives_up_leaves_no_variable() {
        let mut ctx = Ctx::default();
        ctx.push("n".into(), global(I64), Mult::Many);
        for code in [Some(E_GAVE_UP), Some(E_TOO_DEEP), Some(E_INTERNAL), None] {
            let found = unless_too_much(&mut ctx, |ctx| {
                ctx.push("x".into(), global(BOOL), Mult::Many);
                match code {
                    Some(code) => err(code, Span::NONE, "no more"),
                    None => {
                        ctx.pop(1);
                        Ok(7)
                    }
                }
            });
            assert_eq!(ctx.len(), 1);
            assert_eq!(
                found.map_err(|d| d.code),
                if code == Some(E_INTERNAL) { Err(E_INTERNAL) } else { Ok(if code.is_none() { 7 } else { 0 }) }
            );
        }
    }

    fn prove(hyps: &[Fact], goal: &Fact) -> Option<Vec<usize>> {
        super::prove(&hyps.iter().collect::<Vec<_>>(), goal)
    }

    fn distances(hyps: &[Fact], goal: &Fact) -> Vec<usize> {
        super::distances(&hyps.iter().collect::<Vec<_>>(), goal)
    }

    fn lt(a: Number, b: Number) -> Fact {
        Fact { rel: Rel::Lt, lhs: a, rhs: b, holds: true }
    }

    #[test]
    fn hypotheses_are_ordered_by_distance_from_the_goal() {
        let a = Number::Unknown;
        let hyps = [lt(a(3), a(4)), lt(a(1), a(2)), lt(a(2), a(3)), lt(a(8), a(9)), lt(Number::Const(1), Number::Const(2))];
        assert_eq!(distances(&hyps, &lt(a(0), a(1))), [3, 1, 2, usize::MAX, 0]);
    }

    /// Near and far goals, more unknowns than the solver has variables for, and a
    /// contradiction that shares nothing with the goal.
    #[test]
    fn proofs_survive_the_selection() {
        let a = Number::Unknown;
        let chain: Vec<Fact> = (0..60).map(|i| lt(a(i), a(i + 1))).collect();
        assert!(prove(&chain, &lt(a(20), a(23))).is_some());
        assert!(prove(&chain, &lt(a(0), a(60))).is_some());
        assert!(prove(&chain, &lt(a(5), a(2))).is_none());
        let apart: Vec<Fact> = (0..500).map(|i| lt(a(i), Number::Const(100))).collect();
        assert!(!follows(&apart, &lt(a(499), Number::Const(200))));
        assert!(prove(&apart, &lt(a(499), Number::Const(200))).is_some());
        assert!(prove(&apart, &lt(a(499), Number::Const(50))).is_none());
        let mut absurd = chain;
        absurd.extend([lt(a(80), a(81)), lt(a(81), a(80))]);
        assert!(prove(&absurd, &lt(a(90), a(91))).is_some());
    }
}
