//! Places and field access (docs/LANGUAGE.md 7.3 and 6.4).
//!
//! A place is a term that names a part of a value that something else owns: a variable, a
//! projection such as `vec.at(T, v, i, ..)` of a place, or a field of a place. At run time
//! a linear value may be reached through a projection or a field only in place position,
//! that is as a `ref` argument or as what is matched on or projected from.

use vow_core::{Arm, DataDecl, Decl, Diag, Lends, Motive, Mult, Name, Param, Run, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::codes::*;
use crate::globals::{data_decl, Kind};
use crate::pretty::FIELD_MOTIVE;
use crate::term_util::{has_var, map_free, map_vars, mk, shift, spine, var};
use crate::value::{is_hole, vvar, Head, Val, V};

/// The largest type, in term nodes, the kernel writes for a field access. The type of a
/// field may mention earlier fields, whose types mention earlier ones in turn.
const FIELD_TYPE_LIMIT: u64 = 20_000;

/// A data type applied to all its parameters: its name, declaration and arguments.
pub(crate) type DataTy<'a> = (&'a Name, &'a DataDecl, &'a [V]);

/// An argument for a `ref` parameter that is not a place and whose type may be copied, or one that is
/// computed before the call for another reason: its position in the call, and the name and type
/// of the variable it is bound to and how it is bound.
pub(crate) struct Lent {
    pub arg: usize,
    pub name: Name,
    pub ty: TermRef,
    pub mult: Mult,
}

/// The call `call` with the arguments `lent` bound to variables before it, in the order of
/// `lent`: `f(a, b + 1)` as `let x = b + 1; f(a, x)`. Arguments contain no proc
/// calls, so the order in which they are evaluated makes no difference. Nothing is believed
/// here: the ownership checker and the second checker see an ordinary `let`.
pub(crate) fn bind_lent(call: &Term, lent: &[Lent], at: Span) -> TermRef {
    let (head, args) = spine(call);
    let spans: Vec<Span> = args.iter().map(|(_, s)| *s).collect();
    let args: Vec<TermRef> = args.into_iter().map(|(a, _)| a.clone()).collect();
    bind_before(&args, lent, at, &|args, n| {
        let head = shift(&mk(head.clone()), n);
        args.into_iter().zip(&spans).fold(head, |fun, (arg, span)| mk(Term::App { fun, arg, span: *span }))
    })
}

/// `rest` of `args` below variables for those in `lent`, of which it is given the number.
pub(crate) fn bind_before(args: &[TermRef], lent: &[Lent], at: Span, rest: &dyn Fn(Vec<TermRef>, u32) -> TermRef) -> TermRef {
    let up = |t: &TermRef, n: usize| shift(t, u32::try_from(n).unwrap_or(u32::MAX));
    let last = args.iter().enumerate().map(|(i, a)| match lent.iter().rev().position(|l| l.arg == i) {
        Some(k) => mk(Term::Var { idx: u32::try_from(k).unwrap_or(u32::MAX), span: a.span() }),
        None => up(a, lent.len()),
    });
    let body = rest(last.collect(), u32::try_from(lent.len()).unwrap_or(u32::MAX));
    lent.iter().enumerate().rev().fold(body, |body, (n, l)| {
        let val = args.get(l.arg).map_or_else(|| mk(Term::Hole { span: at }), |a| up(a, n));
        let ty = Some(up(&l.ty, n));
        mk(Term::Let { mult: l.mult, name: l.name.clone(), ty, val, body, run: Run::Here, span: at })
    })
}

impl<'g> Checker<'g> {
    /// Whether the result of the function `name` is a part of its `ref` arguments, `-> ref T`, or `name` is a
    /// constant, whose value is a part of the program, and if so its number of parameters.
    pub(crate) fn projection(&self, name: &str) -> Option<usize> {
        let of = |lends: &Lends, n: usize| lends.as_ref().map(|_| n);
        match self.ev.g.get(name)?.decl.as_deref()? {
            Decl::Extern(e) => of(&e.lends, e.params.len()),
            // Its value is a part of the program.
            Decl::Fn(f) if f.constant && *f.name == *name => Some(0),
            Decl::Fn(f) if *f.name == *name => of(&f.lends, f.params.len()),
            _ => None,
        }
    }

    /// Whether `head` is a constructor.
    pub(crate) fn constructs(&self, head: &Term) -> bool {
        matches!(head, Term::Global { name, .. } if self.ev.g.get(name).is_some_and(|g| matches!(g.kind, Kind::Ctor { .. })))
    }

    /// Whether the elaborated term `t` of the type `ty` is a view (7.5): a place other than an owned variable,
    /// or, for a linear type, something that is put together from one.
    pub(crate) fn view(&self, ctx: &Ctx, t: &Term, ty: &V) -> bool {
        self.borrows(ctx, t) || (self.assembled(ctx, t, &mut Vec::new()) && self.is_linear(ctx, ty))
    }

    /// The same for what the loop body `t` gives, in scope of its `n` variables.
    pub(crate) fn gives_view(&self, ctx: &Ctx, t: &Term, ty: &V, n: usize) -> bool {
        self.assembled(ctx, t, &mut vec![Mult::Ghost; n]) && self.is_linear(ctx, ty)
    }

    /// Whether a value that `t` may give is a view. `inner` has the variables that are bound in `t` around it.
    /// That all of them are is for the ownership checker to say.
    fn assembled(&self, ctx: &Ctx, t: &Term, inner: &mut Vec<Mult>) -> bool {
        let depth = inner.len();
        let found = match t {
            Term::Var { idx, .. } => {
                let mult = match depth.checked_sub(*idx as usize + 1) {
                    Some(l) => inner.get(l),
                    None => (ctx.depth() + depth).checked_sub(*idx as usize + 1).and_then(|l| ctx.mults.get(l)),
                };
                mult == Some(&Mult::Ref)
            }
            Term::Global { .. } | Term::App { .. } => {
                let (head, args) = spine(t);
                let Term::Global { name, .. } = head else { return false };
                let Some(g) = self.ev.g.get(name) else { return false };
                match (&g.kind, g.decl.as_deref()) {
                    (Kind::Ctor { bare, params, .. }, Some(Decl::Data(d))) => {
                        let fields = d.ctors.iter().find(|c| c.name == *bare).map_or(&[][..], |c| &c.fields);
                        let given = args.iter().skip(*params).zip(fields).enumerate();
                        // What is copied into the value is no part of anything: `N` in `Owned.some(N)`, where the `T` of the
                        // field `value: T` is `i64`.
                        given.into_iter().any(|(i, ((a, _), f))| {
                            f.mult == Mult::Linear
                                && self.assembled(ctx, a, inner)
                                && self.owned_field(ctx, inner.len(), &args[..params + i], &f.ty)
                        })
                    }
                    _ => self.projection(name).is_some(),
                }
            }
            Term::Let { mult, body, .. } => {
                inner.push(*mult);
                self.assembled(ctx, body, inner)
            }
            Term::Match { arms, eq_name, .. } => arms.iter().any(|a| {
                inner.extend(a.mults.iter().copied().chain(eq_name.iter().map(|_| Mult::Ghost)));
                let found = self.assembled(ctx, &a.body, inner);
                inner.truncate(depth);
                found
            }),
            Term::Loop { vars, body, .. } => {
                inner.extend(vars.iter().map(|v| v.mult));
                self.assembled(ctx, body, inner)
            }
            Term::Break { value, .. } => self.assembled(ctx, value, inner),
            _ => false,
        };
        inner.truncate(depth);
        found
    }

    /// Whether the values of a field have an owner whose type is `ty` behind `before`, the arguments of the constructor before it.
    /// These have `inner` more variables than `ctx`.
    fn owned_field(&self, ctx: &Ctx, inner: usize, before: &[(&TermRef, Span)], ty: &TermRef) -> bool {
        let mut env = ctx.env.clone();
        env.extend((0..inner).map(|i| vvar(ctx.depth() + i)));
        let before: Vec<V> = before.iter().map(|(a, _)| self.ev.eval(&env, a)).collect();
        self.is_linear(ctx, &self.ev.eval(&before, ty))
    }

    /// Whether the elaborated term `t` is a place other than an owned variable, so that a
    /// match on it borrows: a borrowed variable, a projection, or a field of such a place.
    pub(crate) fn borrows(&self, ctx: &Ctx, t: &Term) -> bool {
        match t {
            Term::Var { idx, .. } => ctx.depth().checked_sub(*idx as usize + 1).is_some_and(|l| ctx.mults[l] == Mult::Ref),
            Term::Global { .. } | Term::App { .. } => {
                matches!(spine(t).0, Term::Global { name, .. } if self.projection(name).is_some())
            }
            Term::Match { borrow: true, eq_name: None, arms, .. } => match arms.as_slice() {
                [a] => matches!(&*a.body, Term::Var { idx, .. } if (*idx as usize) < a.binders.len()),
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether the elaborated term `t` may stand as a `ref` argument as it is: it is a place
    /// or static text.
    pub(crate) fn may_lend(&self, ctx: &Ctx, t: &Term) -> bool {
        matches!(t, Term::Var { .. }) || t.is_text() || self.borrows(ctx, t)
    }

    /// The rule for a projection used at run time: it is a call with all arguments, and
    /// when its type `ty` is linear it stands in place position.
    pub(crate) fn projection_ok(&mut self, ctx: &Ctx, head: &Term, nargs: usize, ty: &V, span: Span, pos: Pos) -> R<()> {
        let Term::Global { name, .. } = head else { return Ok(()) };
        let Some(arity) = self.projection(name) else { return Ok(()) };
        if nargs != arity {
            return self.err(
                E_PROJECTION_PARTIAL,
                span,
                format!("`{name}` refers to a part of its argument, so at run time it must be a call with all {arity} arguments"),
            );
        }
        if !pos.lends() && self.is_linear(ctx, ty) {
            let (whole, hint) = if arity == 0 {
                let hint = "hint: give it a name with `let`, pass it as a `ref` argument or `match` on it; to own such a value, make a copy, for example with `Str.clone` or `vec.clone`";
                (format!("the constant `{name}` belongs to the program: it can only be lent"), hint)
            } else {
                let hint = "hint: give it a name with `let`, pass it as a `ref` argument or `match` on it; to own it, take it out of the container or clone it";
                (format!("the result of `{name}` still belongs to the value it is part of"), hint)
            };
            let d = Diag::new(E_NOT_PLACE, span, whole).note(format!("its type is linear: {}", self.show(ctx, ty))).note(hint);
            self.diags.push(d);
            return Err(());
        }
        Ok(())
    }

    /// `-> ref T` for a function with the parameters `params` and the result type `ret`, in scope of them: only
    /// what has an owner can be lent. `host`: the other side is no Vow program, which would neither know how long it may
    /// use a view nor keep to it: the function is an `export`, or one of the host or of C.
    pub(crate) fn lent_result(
        &self,
        ctx: &Ctx,
        (lends, params, host): (&Lends, &[Param], bool),
        ret: &V,
        span: Span,
    ) -> Result<(), Vec<Diag>> {
        let Some(of) = lends else { return Ok(()) };
        let error = |code, msg: String| Diag::new(code, span, msg);
        // The parser refuses it (`E2550`), so this is a mistake of who made the declaration.
        if host {
            return Err(vec![error(E_INTERNAL, "a view as the result of a function between Vow and its host or C".into())]);
        }
        if !self.is_linear(ctx, ret) {
            let d = error(E_LENDS_COPY, "`-> ref T` needs a type whose values have an owner".into());
            return Err(vec![d
                .note(format!("actual: {}, whose values are copied", self.show(ctx, ret)))
                .note("hint: leave out `ref`: the result is a copy")]);
        }
        // A parameter of the type `T` stays `ref` for every `T: Own`, so this is a mistake of who made the declaration.
        if of.is_empty() || of.iter().any(|i| params.get(*i as usize).is_none_or(|p| p.mult != Mult::Ref)) {
            return Err(vec![error(E_INTERNAL, "a result that is a part of what is no `ref` parameter".into())]);
        }
        Ok(())
    }

    /// The data type `ty` is, if it is one applied to all its parameters.
    pub(crate) fn data_type<'a>(&self, ty: &'a V) -> Option<DataTy<'a>>
    where
        'g: 'a,
    {
        let Val::Neu(Head::Global(n), sp) = &**ty else { return None };
        let g = self.ev.g.get(n)?;
        match (&g.kind, data_decl(g)) {
            (Kind::Data { params, .. }, Some(d)) if sp.len() == *params => Some((n, d, sp)),
            _ => None,
        }
    }

    /// The function that `x.f` may have meant for an `x` of type `ty`, as a method: `f` of the type or of its module.
    fn instead_of_method(&self, ty: &V, f: &Name) -> Option<String> {
        let Val::Neu(Head::Global(of), _) = &**ty else { return None };
        let of_module = of.rsplit_once('.').map(|(module, _)| format!("{module}.{f}"));
        [Some(format!("{of}.{f}")), of_module].into_iter().flatten().find(|n| self.ev.g.get(n.as_str()).is_some_and(|g| g.checked))
    }

    /// `x.f`: elaborated to a match with one arm that returns the field. The match is built
    /// with its motive and then checked like one from the source, so nothing about it is
    /// believed.
    pub(crate) fn field(&mut self, ctx: &mut Ctx, scrut: &Term, field: &Name, span: Span, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let found = self.infer(ctx, scrut, mode, Pos::Place)?;
        let has = |me: &Checker, ty: &V| {
            me.data_type(ty).is_some_and(|(_, d, _)| d.ctors.iter().any(|c| c.fields.iter().any(|f| f.name == *field)))
        };
        let (se, sty) = self.look_through(ctx, found, &has, span, mode, Pos::Place)?;
        self.field_of(ctx, (scrut, se, sty), field, span, mode, pos)
    }

    /// `x.f`, where `x` is `se`, the elaborated form of `scrut`, of the type `sty`.
    pub(crate) fn field_of(
        &mut self,
        ctx: &mut Ctx,
        (scrut, se, sty): (&Term, TermRef, V),
        field: &Name,
        span: Span,
        mode: Mode,
        pos: Pos,
    ) -> R<(TermRef, V)> {
        let Some((dname, decl, _)) = self.data_type(&sty) else {
            if is_hole(&sty) {
                return Err(());
            }
            let d = Diag::new(E_FIELD_ACCESS, span, format!("`.{field}` needs a value of a data type"))
                .note(format!("actual: {}", self.show(ctx, &sty)));
            let d = match self.instead_of_method(&sty, field) {
                Some(f) => d.note(format!("hint: there are no methods; the value is an argument: `{f}(x, ..)`")),
                None => d,
            };
            self.diags.push(d);
            return Err(());
        };
        let [ctor] = decl.ctors.as_slice() else {
            let names: Vec<&str> = decl.ctors.iter().map(|c| &*c.name).collect();
            let d =
                Diag::new(E_FIELD_ACCESS, span, format!("`.{field}` needs a type with one constructor, and `{dname}` has {}", names.len()))
                    .note(format!("constructors: {}", names.join(", ")))
                    .note("hint: `match` on the value and handle every constructor");
            self.diags.push(d);
            return Err(());
        };
        let Some(i) = ctor.fields.iter().position(|f| f.name == *field) else {
            let names: Vec<&str> = ctor.fields.iter().map(|f| &*f.name).collect();
            let list = if names.is_empty() { "none".to_string() } else { names.join(", ") };
            let d = Diag::new(E_UNKNOWN_FIELD, span, format!("`{dname}` has no field `{field}`")).note(format!("fields: {list}"));
            let d = match self.instead_of_method(&sty, field) {
                Some(f) => d.note(format!("hint: there are no methods; the value is an argument: `{f}(x, ..)`")),
                None => d,
            };
            self.diags.push(d);
            return Err(());
        };
        if mode == Mode::Runtime && ctor.fields[i].mult == Mult::Ghost {
            return self.err(
                E_GHOST_AT_RUNTIME,
                span,
                format!("field `{field}` of `{dname}` is ghost: it exists only in types and proofs"),
            );
        }
        let owned = matches!(&*se, Term::Var { idx, .. }
            if ctx.depth().checked_sub(*idx as usize + 1).is_some_and(|l| ctx.mults[l] == Mult::Linear));
        let borrow = owned || self.view(ctx, &se, &sty);
        let sterm = self.quote(ctx, &sty, span)?;
        let args: Vec<TermRef> = spine(&sterm).1.into_iter().map(|(a, _)| a.clone()).collect();
        let mut b = Builder { ctor_name: ctor.name.clone(), decl, args, types: Vec::new(), size: 0, span };
        let Some(ty) = b.field_type(i) else {
            return self.err(E_TOO_LARGE, span, format!("the type of `.{field}` is too large for the kernel to write out"));
        };
        let arm = b.arm(i);
        let motive = Motive { name: FIELD_MOTIVE.into(), body: ty };
        let (e, rty) = self.match_on(ctx, (scrut, se, sty), &None, &Some(motive), &[arm], borrow, span, None, mode, Pos::Other)?;
        if mode == Mode::Runtime && !pos.lends() && borrow && self.is_linear(ctx, &rty) {
            // The value in a refinement (5.11) is a field that nobody wrote.
            let whole = match &**field == vow_core::builtins::REFINED_VALUE {
                true => "this is only borrowed here and still belongs to its owner".to_string(),
                false => format!("field `{field}` still belongs to the value it is part of"),
            };
            let d = Diag::new(E_NOT_PLACE, span, whole)
                .note(format!("its type is linear: {}", self.show(ctx, &rty)))
                .note("hint: give it a name with `let`, pass it as a `ref` argument or `match` on it; to own it, take the value apart with `match`");
            self.diags.push(d);
            return Err(());
        }
        Ok((e, rty))
    }
}

/// Builds the types of the fields of one value in terms of that value.
struct Builder<'a> {
    ctor_name: Name,
    decl: &'a DataDecl,
    /// The arguments of the data type, in the context outside the match.
    args: Vec<TermRef>,
    /// `field_type(j)` for the fields already done, by index.
    types: Vec<(usize, TermRef)>,
    /// The nodes written so far, as a tree.
    size: u64,
    span: Span,
}

impl Builder<'_> {
    fn fields(&self) -> &[vow_core::Param] {
        self.decl.ctors.first().map_or(&[], |c| &c.fields)
    }

    /// The arm that returns field `i`.
    fn arm(&self, i: usize) -> Arm {
        let fs = self.fields();
        let idx = u32::try_from(fs.len() - 1 - i).unwrap_or(u32::MAX);
        Arm {
            ctor: self.ctor_name.clone(),
            binders: fs.iter().map(|f| f.name.clone()).collect(),
            mults: Vec::new(),
            body: mk(Term::Var { idx, span: self.span }),
            span: self.span,
        }
    }

    /// The type of field `i` of the value bound by the innermost variable: the declared
    /// type with the parameters replaced by the arguments and each earlier field `j` by
    /// the access of `j`. `None` when it is too large.
    fn field_type(&mut self, i: usize) -> Option<TermRef> {
        if let Some((_, t)) = self.types.iter().find(|(j, _)| *j == i) {
            return Some(t.clone());
        }
        let declared = self.fields().get(i)?.ty.clone();
        let mut access: Vec<Option<TermRef>> = Vec::with_capacity(i);
        for j in 0..i {
            let used = has_var(&declared, u32::try_from(i - 1 - j).ok()?);
            access.push(if used { Some(self.access(j)?) } else { None });
        }
        let np = self.args.len();
        let args = &self.args;
        let t = map_vars(&declared, 0, &|r, k, _| {
            let r = r as usize;
            // Under the bound value and `k` binders of the type.
            if r < i {
                access[i - 1 - r].as_ref().map_or_else(|| var(u32::MAX), |a| map_free(a, 0, &|x| x.saturating_add(k)))
            } else {
                let p = (np + i).checked_sub(r + 1).filter(|p| *p < np);
                p.map_or_else(|| var(u32::MAX), |p| map_free(&args[p], 0, &|x| x.saturating_add(k).saturating_add(1)))
            }
        });
        self.size = self.size.saturating_add(crate::term_util::tree_size(&t, FIELD_TYPE_LIMIT));
        if self.size > FIELD_TYPE_LIMIT {
            return None;
        }
        self.types.push((i, t.clone()));
        Some(t)
    }

    /// The access of field `j` of the value bound by the innermost variable.
    fn access(&mut self, j: usize) -> Option<TermRef> {
        let ty = self.field_type(j)?;
        // The motive binds the value again, so the outer one is skipped.
        let body = map_free(&ty, 1, &|x| x.saturating_add(1));
        Some(mk(Term::Match {
            scrut: var(0),
            scrut_ty: None,
            eq_name: None,
            motive: Some(Motive { name: FIELD_MOTIVE.into(), body }),
            arms: vec![self.arm(j)],
            borrow: false,
            span: self.span,
        }))
    }
}
