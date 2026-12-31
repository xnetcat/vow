//! Which type a text in a statement shows (docs/LANGUAGE.md 9.6). The comparison looks through a value that goes into a refinement type
//! or out of it (5.11), so `Size.size(p)` in the text agrees with the member of the type under that of `p`, too. Where a type that is
//! left out decides which function is meant, it is read off the text by the rule of the reference (3.7): the first given argument
//! whose parameter mentions it shows it, and an expected type with a refinement in it comes before the arguments.
//!
//! The checked term helps where the text alone does not say enough. The type of an operator or of a call with all its
//! arguments does not depend on where it stands, so it is the type of what the text agreed with.

use std::rc::Rc;

use vow_core::builtins::{BOOL, F64, I64, PROC, REFINED_VALUE};
use vow_core::{Span, Term, TermRef};

use crate::computed::{alike, Answer};
use crate::env::{any_node, global, head_of, spine};
use crate::forms::Runs;
use crate::own::type_of;
use crate::read::Expr;
use crate::single::{is_float, SINGLE};
use crate::statement::{arguments, at_variable, Look, Path, MOST_LAYERS};
use crate::wide::{is_number, WIDE};

/// How many types one declaration can ask for. The type of a call can need those of its arguments again.
const MOST_TYPES: u32 = 20_000;

/// A call that leaves out its first arguments.
pub(crate) struct Short<'p, 's, 'a> {
    pub name: &'a str,
    /// How many of all the parameters stand before the first given argument.
    pub first: usize,
    pub given: &'a [&'p Expr<'s>],
    /// The places behind the first ones that an instance gives, so that no given argument stands there.
    pub by: &'a [usize],
    /// The checked arguments behind the first ones. Facts at the end need not be given.
    pub core: &'a [TermRef],
    /// Whether the result goes into a refinement (`true`) or its value is taken out of one (`false`), which the text does not show.
    pub wrapped: Option<bool>,
}

impl Short<'_, '_, '_> {
    /// The places behind the first ones, up to `n`, that no instance gives.
    fn behind(&self, n: usize) -> impl Iterator<Item = usize> + '_ {
        (self.first..n).filter(|j| !self.by.contains(j))
    }
}

/// Whether the types of its parameters are left out of a lambda in `given`.
pub(crate) fn has_open_lambda(given: &[&Expr]) -> bool {
    given.iter().any(|e| matches!(e, Expr::Lambda(binders, _) if binders.iter().any(|b| b.ty.is_none())))
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    /// Whether the text of the call `s` shows the type `want` for the parameter `i`. Where that is not known, `note` says what depends
    /// on it.
    pub(crate) fn shows_left_out(&mut self, s: &Short<'p, 's, '_>, i: usize, want: &TermRef, note: impl FnOnce() -> String) -> bool {
        let answer = self.shows_type(s, i, want);
        self.is_noted(answer, note)
    }

    /// Whether `answer` is no difference. What is not known is noted.
    pub(crate) fn is_noted(&mut self, answer: Answer, note: impl FnOnce() -> String) -> bool {
        if answer == Answer::Unknown {
            self.unsure.push(note());
        }
        answer != Answer::Different
    }

    fn shows_type(&mut self, s: &Short<'p, 's, '_>, i: usize, want: &TermRef) -> Answer {
        let n = s.first + s.core.len();
        let Some((doms, ret)) = self.parts_of(s.name, n) else { return Answer::Unknown };
        let is_result = matches!(&*ret, Term::Var { idx, .. } if *idx as usize == n - i - 1);
        if !s.behind(n).any(|j| mentions(&doms[j], j - i - 1)) {
            // The type that is expected shows it. That is the type of the call where nothing was looked through around it.
            return if s.wrapped.is_some() { Answer::Unknown } else { Answer::Same };
        }
        let answer = match self.shown(s, &doms, i) {
            Some(shown) => self.is_type(&shown, want),
            None => Answer::Unknown,
        };
        let in_result = mentions(&ret, n - i - 1);
        match answer {
            // The value goes into a refinement, which was expected and would have been the type.
            Answer::Same if is_result && s.wrapped == Some(true) => Answer::Unknown,
            // A refinement that was expected can have been the type.
            Answer::Different if in_result && self.has_refinement(want) => Answer::Unknown,
            answer => answer,
        }
    }

    /// Whether the text `e`, which is the checked term `t`, has the type `want`.
    pub(crate) fn has_type(&mut self, e: &'p Expr<'s>, t: &TermRef, want: &TermRef) -> Answer {
        match self.written_type(e, t) {
            Some(ty) => self.is_type(&ty, want),
            None => Answer::Unknown,
        }
    }

    /// The same, for a value of which one of the type `want` was taken if that of the text is a refinement of it.
    pub(crate) fn has_type_inside(&mut self, e: &'p Expr<'s>, t: &TermRef, want: &TermRef) -> Answer {
        let ty = self.written_type(e, t).and_then(|ty| self.with_head(&ty, want));
        ty.map_or(Answer::Unknown, |ty| self.is_type(&ty, want))
    }

    /// Whether the value `e` of a `with`, which is the checked term `t`, has a type `data`, or a refinement of it.
    pub(crate) fn is_changed(&mut self, e: &'p Expr<'s>, t: &TermRef, data: &str) -> Answer {
        match self.written_type(e, t) {
            Some(ty) if self.with_head(&ty, &global(data)).is_some() => Answer::Same,
            Some(_) => Answer::Different,
            None => Answer::Unknown,
        }
    }

    /// The same, for the operand of an operator with a literal in it: when the text says `i64`, `want` is another type and no refinement.
    pub(crate) fn is_operand(&mut self, e: &'p Expr<'s>, t: &TermRef, want: &TermRef) -> Answer {
        let Some(ty) = self.written_type(e, t) else { return Answer::Unknown };
        if matches!(&*ty, Term::Global { name, .. } if **name == *I64) {
            return self.is_type(&ty, want);
        }
        self.with_head(&ty, want).map_or(Answer::Unknown, |ty| self.is_type(&ty, want))
    }

    fn is_type(&mut self, a: &TermRef, b: &TermRef) -> Answer {
        let both = global_pair(a, b);
        self.computing(&both, None, |_, m, ctx| alike(m, ctx, a, b).unwrap_or(Answer::Unknown)).unwrap_or(Answer::Unknown)
    }

    fn has_refinement(&self, ty: &TermRef) -> bool {
        any_node(ty, &mut |n| matches!(n, Term::Global { name, .. } if self.refinement(name).is_some()))
    }

    /// The types of the first `n` parameters of the function or constructor `name`, each in the scope of those before it, and that of
    /// the result.
    pub(crate) fn parts_of(&mut self, name: &str, n: usize) -> Option<(Vec<TermRef>, TermRef)> {
        let mut ty = self.computing(&global(name), None, |_, m, _| m.g.get(name).map(|g| g.ty.clone()))??;
        let mut doms = Vec::new();
        for _ in 0..n {
            let Term::Pi { dom, cod, .. } = &*ty.clone() else { return None };
            doms.push(dom.clone());
            ty = cod.clone();
        }
        Some((doms, ty))
    }

    /// The type that the first argument of `s` whose parameter mentions the parameter `i` shows for it.
    fn shown(&mut self, s: &Short<'p, 's, '_>, doms: &[TermRef], i: usize) -> Option<TermRef> {
        let j = s.behind(doms.len()).find(|j| mentions(&doms[*j], j - i - 1))?;
        let ty = self.written_type(s.given.get(s.behind(j).count())?, s.core.get(j - s.first)?)?;
        // In a body a lambda and a proc have the type of what they give.
        let (ty, dom) = if self.inside.on { (bare(&ty), bare(&doms[j])) } else { (ty, doms[j].clone()) };
        let ty = self.with_head(&ty, &dom)?;
        let idx = u32::try_from(j - i - 1).ok()?;
        self.computing(&ty, None, |_, m, ctx| {
            let whole = m.whnf(ctx, &ty).ok()?;
            let (part, inside) = [&ty, &whole].into_iter().find_map(|ty| at_variable(&dom, idx, ty, 0))?;
            m.outside(part, u32::try_from(inside).ok()?).ok()?
        })?
    }

    /// `ty`, or the type of its values, of the values of these and so on, up to one that has the head of `want`.
    fn with_head(&mut self, ty: &TermRef, want: &TermRef) -> Option<TermRef> {
        let Term::Global { name: head, .. } = head_of(want) else { return Some(ty.clone()) };
        let mut ty = ty.clone();
        for _ in 0..MOST_LAYERS {
            ty = self.computing(&ty, None, |_, m, ctx| m.whnf(ctx, &ty).ok())??;
            let (of, args) = spine(&ty);
            let Term::Global { name, .. } = &*of else { return None };
            if name == head {
                return Some(ty);
            }
            let d = self.refinement(name)?;
            ty = self.field_types(&args, &d.ctors[0]).into_iter().next()??;
        }
        None
    }

    /// The type of the text `e`, which is the checked term `t`, where nothing says which one is expected.
    fn written_type(&mut self, e: &'p Expr<'s>, t: &TermRef) -> Option<TermRef> {
        self.typed = self.typed.checked_add(1).filter(|n| *n <= MOST_TYPES)?;
        let is_field = matches!(e, Expr::Name(p) if p.last() == Some(&REFINED_VALUE)) || matches!(e, Expr::Field(_, REFINED_VALUE));
        // The value of a variable that was made up can start with one of its own.
        if let Some(value) = self.made_up_variable(t).and_then(|level| self.value_of(level)) {
            if self.inside.on && matches!(&*value, Term::Let { name, .. } if name.starts_with('%')) {
                return self.written_type(e, &value);
            }
        }
        if let Term::Let { name, val, ty, body, .. } = &**t {
            if self.inside.on && self.is_made(name, val, e) {
                // The type is that of the body, which is one variable further in.
                let level = self.depth;
                self.bind("_", ty.as_ref());
                self.values[level] = Some(val.clone());
                self.invented.push(level);
                let of = self.written_type(e, body);
                self.invented.retain(|l| *l != level);
                self.equal.retain(|(of, ..)| *of != level);
                self.unbind(1);
                let of = of?;
                return self.computing(t, None, |_, m, _| m.outside(&of, 1).ok().flatten())?;
            }
        }
        let t = if is_field { t.clone() } else { self.unwrapped(t)? };
        match e {
            // The type is that of the operation, whatever is in there. The operands of one are taken out of all refinements.
            Expr::Not(_) | Expr::Within { .. } | Expr::Among(..) | Expr::Apart(_) => Some(global(BOOL)),
            Expr::Two(op, ..) if !op.starts_with(['+', '-', '*', '/']) => Some(global(BOOL)),
            // Alone it is no `u64` (5.13).
            _ if is_number(e) => Some(global(I64)),
            // Nor an `f32`.
            _ if is_float(e) => Some(global(F64)),
            Expr::Text(..) | Expr::Minus(_) | Expr::Two(..) => self.type_of(&t),
            Expr::At(a, _) if matches!(**a, Expr::Name(_)) => self.type_of(&t),
            Expr::If { .. } | Expr::Match { .. } | Expr::Let { .. } => {
                let depth = self.depth;
                let mut types = Vec::new();
                let mut starts_with_number = false;
                // The text was compared already, so nothing in front of the statement has to be found again.
                let known = self.once_more(|l| {
                    l.ends(e, &t, &mut |l, e, t| {
                        let ty = l.written_type(e, t).and_then(|ty| {
                            let n = u32::try_from(l.depth - depth).ok()?;
                            l.computing(&ty, None, |_, m, _| m.outside(&ty, n).ok().flatten())?
                        });
                        // Behind another arm a literal has the type of that one.
                        let is_literal = is_number(e) || is_float(e);
                        if types.is_empty() || !is_literal {
                            starts_with_number |= types.is_empty() && is_literal;
                            types.extend(ty.clone());
                        }
                        ty.is_some()
                    })
                });
                // So has the first one if that is a `u64`: alone it would be an `i64`, and the arms would have two types. It is that of the
                // first constructor which says the type (6.3), and that can stand further down.
                if starts_with_number
                    && types.get(1).is_some_and(|ty| WIDE.iter().chain([&SINGLE]).any(|of| self.with_head(ty, &global(of)).is_some()))
                {
                    types.remove(0);
                }
                let first = types.first().filter(|_| known)?.clone();
                // Which arm says it is not looked for.
                types[1..].iter().all(|ty| self.is_type(ty, &first) == Answer::Same).then_some(first)
            }
            Expr::Call(..) => self.type_of_call(e, &t),
            // The type stays what it was.
            Expr::With(value, _) if self.inside.on && !matches!(**value, Expr::Name(_)) => {
                let old = match &*t {
                    // An owned value was taken apart.
                    Term::Match { scrut, arms, .. } if arms.len() == 1 => scrut.clone(),
                    _ => self.old_value(value)?,
                };
                let ty = self.written_type(value, &old)?;
                let of = self.type_of(&t)?;
                self.with_head(&ty, &of)
            }
            // The text of a loop has its type, and that was compared.
            Expr::Runs(r) if matches!(**r, Runs::Loop { .. } | Runs::For { .. } | Runs::Values(_)) => self.type_of(&t),
            Expr::Lambda(_, body) if self.inside.on => {
                let depth = self.depth;
                let (mut inner, mut lams) = (t.clone(), Vec::new());
                while let Term::Lam { dom, body, .. } = &*inner.clone() {
                    lams.push(inner.clone());
                    self.bind("_", Some(dom));
                    inner = body.clone();
                }
                let of = self.written_type(body, &inner);
                self.unbind(self.depth - depth);
                Some(lams.iter().rev().fold(of?, |cod, l| match &**l {
                    Term::Lam { mult, name, dom, .. } => {
                        Rc::new(Term::Pi { mult: *mult, name: name.clone(), dom: dom.clone(), cod, span: Span::NONE })
                    }
                    _ => cod,
                }))
            }
            _ => self.computing(&t, Some(e), |l, m, ctx| {
                let t = l.term(m, ctx, e)?;
                type_of(m, ctx, &t).ok()
            })?,
        }
    }

    pub(crate) fn type_of(&mut self, t: &TermRef) -> Option<TermRef> {
        self.computing(t, None, |_, m, ctx| type_of(m, ctx, t).ok())?
    }

    /// `t` without the changes into a refinement or out of it that stand around it. A variable that a short form made up is its value.
    fn unwrapped(&self, t: &TermRef) -> Option<TermRef> {
        let mut t = t.clone();
        loop {
            if matches!(&*t, Term::Let { name, .. } if name.starts_with('%')) {
                return None;
            }
            if let Some(level) = self.made_up_variable(&t) {
                t = self.value_of(level)?;
                continue;
            }
            t = match self.refining(&t).map(|(_, value, _)| value).or_else(|| self.refined(&t)) {
                Some(inner) => inner,
                None => return Some(t),
            };
        }
    }

    /// The type of the call `e`, which is `t`: that of its function, where the arguments that are left out are what the others show.
    fn type_of_call(&mut self, e: &'p Expr<'s>, t: &TermRef) -> Option<TermRef> {
        let mut lists: Vec<&'p [Expr<'s>]> = Vec::new();
        let mut head = e;
        while let Expr::Call(f, args) = head {
            lists.push(args);
            head = f;
        }
        lists.reverse();
        let (_, given) = arguments(&lists);
        let Expr::Name(path) = head else { return None };
        let args = spine(t).1;
        if let Some((full, n, facts)) = self.member_of(path) {
            let first = self.parameters(&full)?.checked_sub(n)?;
            let (doms, ret) = self.parts_of(&full, first + n)?;
            if given.len() > n || !mentions(&ret, doms.len() - 1) {
                return self.type_of(t);
            }
            // With proofs it is not clear here whether the first argument is the type.
            if given.len() + facts != n {
                return None;
            }
            let core = args.get(args.len().checked_sub(n)?..)?;
            let ty = self.shown(&Short { name: &full, first, given: &given, by: &[], core, wrapped: None }, &doms, 0)?;
            // Only the type itself can be in there: no type mentions a member, and what mentions a value is not looked for.
            return self.computing(&ty, None, |_, m, _| {
                let ret = m.outside(&ret, u32::try_from(doms.len() - 1).ok()?).ok()??;
                m.rebind(&ret, std::slice::from_ref(&ty), 0).ok()
            })?;
        }
        let name = match self.means(path) {
            (Path::Global, None) => path.join("."),
            // What a variable is does not depend on its arguments, and a call of it leaves nothing out.
            (Path::Variable(_), None) => return self.type_of(t).map(|ty| bare(&ty)),
            _ => return None,
        };
        if args.len() == given.len() {
            let (_, ret) = self.parts_of(&name, args.len())?;
            return self.computing(t, None, |_, m, _| m.rebind(&ret, &args, 0).ok())?;
        }
        let (first, facts) = self.left_out(&name, lists.len(), given.len());
        let typed = given.first().zip(args.first()).is_some_and(|(e, ty)| self.same(e, ty));
        if ((typed && first > 0) || (first, facts) == (0, 0)) && self.may_leave_to_instance(&name, given.len(), typed) {
            return None;
        }
        let places = self.written_places(&name, args.len());
        let (doms, ret) = self.parts_of(&name, args.len())?;
        let all = places.get(first).copied().unwrap_or(args.len());
        let mut args = args;
        for i in places.into_iter().take(first).filter(|i| mentions(&ret, doms.len() - i - 1)) {
            let core: Vec<TermRef> = args[all..].to_vec();
            args[i] = self.shown(&Short { name: &name, first: all, given: &given, by: &[], core: &core, wrapped: None }, &doms, i)?;
        }
        self.computing(t, None, |_, m, _| m.rebind(&ret, &args, 0).ok())?
    }
}

/// The type `ty` where a proc has that of the function with the same parameters and the same result.
fn bare(ty: &TermRef) -> TermRef {
    match &**ty {
        Term::App { fun, arg, .. } if matches!(&**fun, Term::Global { name, .. } if &**name == PROC) => arg.clone(),
        Term::Pi { mult, name, dom, cod, .. } => {
            Rc::new(Term::Pi { mult: *mult, name: name.clone(), dom: dom.clone(), cod: bare(cod), span: Span::NONE })
        }
        _ => ty.clone(),
    }
}

/// Whether `ty` mentions the variable with the index `idx`.
fn mentions(ty: &TermRef, idx: usize) -> bool {
    fn at(t: &Term, idx: usize) -> bool {
        match t {
            Term::Var { idx: i, .. } => *i as usize == idx,
            Term::App { fun, arg, .. } => at(fun, idx) || at(arg, idx),
            Term::Pi { dom, cod, .. } => at(dom, idx) || at(cod, idx + 1),
            Term::Eq { ty, lhs, rhs, .. } => at(ty, idx) || at(lhs, idx) || at(rhs, idx),
            _ => false,
        }
    }
    at(ty, idx)
}

/// A term that mentions what `a` and `b` do.
fn global_pair(a: &TermRef, b: &TermRef) -> TermRef {
    Rc::new(Term::App { fun: a.clone(), arg: b.clone(), span: Span::NONE })
}
