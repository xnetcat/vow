//! Functions as arguments (docs/LANGUAGE.md 5.5): proc types, `(x: A) -> proc(B)`,
//! where `proc` is an opaque constant.
//!
//! A variable of a proc type and a lambda checked against one exist only at run time, in the
//! body of a proc. There, and nowhere else, a lambda for `(x: A) -> proc(B)` has a body of
//! type `B` that may have effects, and a call of a variable whose type is `proc(B)` has the
//! type `B`.

use vow_core::builtins::PROC;
use vow_core::{Mult, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::codes::*;
use crate::globals::Kind;
use crate::pretty::render as pretty;
use crate::term_util::{has_var, mk, shift, spine};
use crate::value::{vvar, Head, Val, V};

/// `B` when `ty` is `proc(B)`.
pub(crate) fn proc_result(ty: &V) -> Option<&V> {
    match &**ty {
        Val::Neu(Head::Global(n), sp) if &**n == PROC && sp.len() == 1 => sp.first(),
        _ => None,
    }
}

impl Checker<'_> {
    /// Whether `ty`, a type in a context of `depth` variables, is `proc(B)` or a function
    /// type that ends in it.
    pub(crate) fn is_proc_type(&self, depth: usize, ty: &V) -> bool {
        let mut t = ty.clone();
        let mut d = depth;
        while let Val::Pi(_, _, _, c) = &*t {
            let next = self.ev.inst(c, vvar(d));
            d += 1;
            t = next;
        }
        proc_result(&t).is_some()
    }

    /// Checks that a value of a proc type may be mentioned here, and counts it: a `let`
    /// whose value mentions one is opaque.
    fn proc_value(&mut self, mode: Mode, span: Span, what: &str) -> R<()> {
        if mode == Mode::Ghost {
            return self.err(E_PROC_IN_GHOST, span, format!("{what} used in ghost code"));
        }
        if !self.in_proc {
            return self.err(E_PROC_IN_FN, span, format!("{what} used in the body of a fn"));
        }
        self.proc_uses += 1;
        Ok(())
    }

    /// The rule for a variable of type `ty`.
    pub(crate) fn proc_variable(&mut self, ctx: &Ctx, ty: &V, mode: Mode, span: Span) -> R<()> {
        if matches!(&**ty, Val::Pi(..) | Val::Neu(..)) && self.is_proc_type(ctx.depth(), ty) {
            return self.proc_value(mode, span, "a variable of a `proc` type");
        }
        Ok(())
    }

    /// The type of the application `t` of `head` to `nargs` arguments, which computes to
    /// `ty`: a call of a variable of a proc type gives the result of the proc, where a proc
    /// may be called.
    pub(crate) fn proc_call(&mut self, ctx: &Ctx, t: &Term, head: &Term, nargs: usize, ty: V, at: (Mode, Pos)) -> R<V> {
        let done = proc_result(&ty).cloned();
        let partial = done.is_none() && nargs > 0 && matches!(head, Term::Var { .. }) && self.is_proc_type(ctx.depth(), &ty);
        if done.is_none() && !partial {
            return Ok(ty);
        }
        match done {
            Some(b)
                if matches!(head, Term::Var { .. })
                    && nargs > 0
                    && self.in_proc
                    && self.lam_depth == 0
                    && at.0 == Mode::Runtime
                    && at.1.runs() =>
            {
                Ok(b)
            }
            _ => self.err(
                E_PROC_PLACEMENT,
                t.span(),
                "a call of a variable of a `proc` type must give all arguments and be the value of a let or the tail of a proc body",
            ),
        }
    }

    /// Checks the body of a lambda whose expected type ends here, in `proc(b)`, as the body
    /// of a proc.
    pub(crate) fn proc_body(&mut self, ctx: &mut Ctx, body: &Term, b: &V, mode: Mode, span: Span) -> R<TermRef> {
        self.proc_value(mode, span, "a function for a `proc` parameter")?;
        let depth = std::mem::take(&mut self.lam_depth);
        let loops = std::mem::take(&mut self.loops);
        let tests = std::mem::replace(&mut self.tests, true);
        let r = self.apart(|me| me.check(ctx, body, b, Mode::Runtime, Pos::Stmt));
        self.tests = tests;
        self.lam_depth = depth;
        self.loops = loops;
        r
    }

    /// `proc_body` where the type of the result is not known: it is what the body gives.
    pub(crate) fn infer_proc_body(&mut self, ctx: &mut Ctx, body: &Term, mode: Mode, span: Span) -> R<(TermRef, V)> {
        self.proc_value(mode, span, "a function for a `proc` parameter")?;
        let depth = std::mem::take(&mut self.lam_depth);
        let loops = std::mem::take(&mut self.loops);
        let tests = std::mem::replace(&mut self.tests, true);
        let r = self.apart(|me| me.infer(ctx, body, Mode::Runtime, Pos::Stmt));
        self.tests = tests;
        self.lam_depth = depth;
        self.loops = loops;
        r
    }

    /// The lambda that calls `arg`, when `dom` is a proc type and `arg` a function that is
    /// not of a proc type itself: a proc or fn, possibly applied to its ghost arguments, or
    /// a variable.
    pub(crate) fn proc_eta(&mut self, ctx: &Ctx, arg: &Term, dom: &V, mode: Mode) -> R<Option<TermRef>> {
        if mode == Mode::Ghost || !matches!(**dom, Val::Pi(..)) || !self.is_proc_type(ctx.depth(), dom) {
            return Ok(None);
        }
        match self.type_by_name(ctx, arg) {
            Some(t) if matches!(*t, Val::Pi(..)) && !self.is_proc_type(ctx.depth(), &t) => {
                self.enough_parameters(ctx, arg, &t, dom)?;
                self.expanded(ctx, arg, dom).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The type of `arg`, if it is a function by its name, possibly applied to ghost arguments.
    fn type_by_name(&self, ctx: &Ctx, arg: &Term) -> Option<V> {
        let (mut t, args) = (self.named_type(ctx, arg)?, spine(arg).1);
        // Only ghost arguments may be given already: a value would be computed at each call.
        for _ in &args {
            let next = match &*t {
                Val::Pi(Mult::Ghost, _, _, c) => self.ev.inst(c, vvar(ctx.depth())),
                _ => return None,
            };
            t = next;
        }
        Some(t)
    }

    /// `arg` was refused where a proc of the type `dom` is expected, with what comes after the first `before` errors. If only its
    /// first parameters are too many, and a call without them is right, the error says so instead: the name of a
    /// function is not a call. Whether such a call is right is not guessed: it is checked.
    pub(crate) fn note_left_out(&mut self, ctx: &mut Ctx, arg: &Term, dom: &V, (mode, pos): (Mode, Pos), before: usize) {
        // Calls leave out arguments of functions with a name only, and all that is given is behind them.
        if !matches!(arg, Term::Global { .. }) {
            return;
        }
        let Some(ty) = self.type_by_name(ctx, arg) else { return };
        // Each with whether a later type mentions it.
        let parameters = |of: &V| {
            let (mut all, mut t) = (Vec::new(), of.clone());
            while let Val::Pi(m, name, d, c) = &*t.clone() {
                let sort = matches!(**d, Val::Type(_) | Val::Own);
                t = self.ev.inst(c, vvar(ctx.depth() + all.len()));
                all.push((*m, name.clone(), sort || has_var(&c.body, 0)));
            }
            all
        };
        let (has, gets) = (parameters(&ty), parameters(dom));
        let Some(more) = has.len().checked_sub(gets.len()).filter(|n| *n > 0) else { return };
        // Were there more that follow from others, a call would leave out all of them or none (docs/LANGUAGE.md 3.7).
        if has[..more].iter().any(|(m, ..)| *m != Mult::Ghost) || has[more..].iter().any(|(_, _, follows)| *follows) {
            return;
        }
        let span = arg.span();
        let short = (0..more).fold(mk(arg.clone()), |fun, _| mk(Term::App { fun, arg: mk(Term::LeftOut { span }), span }));
        let errors = self.diags.split_off(before);
        let lambda = self.expanded(ctx, &short, dom).and_then(|l| self.check(ctx, &l, dom, mode, pos).map(|_| l));
        self.diags.truncate(before);
        let Ok(mut lambda) = lambda else {
            self.diags.extend(errors);
            return;
        };
        let left: Vec<String> = has[..more].iter().map(|(_, n, _)| format!("`{n}`")).collect();
        let what = pretty(arg, &ctx.names);
        let names = names_for(&has[more..].iter().map(|(_, n, _)| &**n).collect::<Vec<_>>(), &what);
        // A lambda says how it takes what is lent or only there for the checker; the call does not.
        let mut binders = Vec::new();
        for n in &names {
            let Term::Lam { mult, body, .. } = &*lambda else { break };
            binders.push(match mult {
                Mult::Ref => format!("ref {n}"),
                Mult::Ghost => format!("ghost {n}"),
                _ => n.clone(),
            });
            lambda = body.clone();
        }
        let binders = binders.join(", ");
        let names = names.join(", ");
        let left = left.join(", ");
        let _ = self.mismatch::<()>(ctx, span, dom, &ty);
        self.note_last(format!("hint: only a call can leave out {left}: write `proc({binders}) => {what}({names})`"));
    }

    /// The type of the function whose name `arg` starts with.
    fn named_type(&self, ctx: &Ctx, arg: &Term) -> Option<V> {
        let (head, args) = spine(arg);
        match head {
            Term::Global { name, .. } => {
                let of_function = |k: &Kind| matches!(k, Kind::Proc { .. } | Kind::Fn { .. } | Kind::Builtin(_) | Kind::Ctor { .. });
                self.ev.g.get(name).filter(|g| of_function(&g.kind)).map(|g| g.ty.clone())
            }
            Term::Var { idx, .. } if args.is_empty() => ctx.depth().checked_sub(*idx as usize + 1).and_then(|l| ctx.tys.get(l)).cloned(),
            _ => None,
        }
    }

    /// The type of `arg`, the name of a function that is not of a proc type, possibly applied to its ghost arguments, where
    /// `dom` is a proc type.
    pub(crate) fn type_passed_on(&mut self, ctx: &mut Ctx, arg: &Term, dom: &V, mode: Mode) -> R<Option<V>> {
        if mode == Mode::Ghost || !self.is_proc_type(ctx.depth(), dom) {
            return Ok(None);
        }
        let Some(mut ty) = self.named_type(ctx, arg) else { return Ok(None) };
        for (a, _) in spine(arg).1 {
            let next = match &*ty {
                Val::Pi(Mult::Ghost, _, of, c) => {
                    let e = self.check_arg(ctx, a, of, Mode::Ghost, Pos::Other)?;
                    self.ev.inst(c, self.eval(ctx, &e))
                }
                _ => return Ok(None),
            };
            ty = next;
        }
        Ok(Some(ty).filter(|ty| !self.is_proc_type(ctx.depth(), ty)))
    }

    /// The lambda that calls `arg`, a function of the type `dom`.
    pub(crate) fn expanded(&mut self, ctx: &Ctx, arg: &Term, dom: &V) -> R<TermRef> {
        let span = arg.span();
        let mut binders = Vec::new();
        let mut inner = ctx.clone();
        let mut cur = dom.clone();
        while let Val::Pi(m, name, d, c) = &*cur {
            let m = if *m == Mult::Ref && !self.is_linear(&inner, d) { Mult::Many } else { *m };
            let name = if &**name == "_" { "x".into() } else { name.clone() };
            binders.push((m, name.clone(), self.quote(&inner, d, span)?));
            let next = self.ev.inst(c, vvar(inner.depth()));
            inner.push_var(name, m, d.clone());
            cur = next;
        }
        let n = u32::try_from(binders.len()).unwrap_or(u32::MAX);
        let arg: TermRef = mk(arg.clone());
        // What is wrong with the lambda is wrong with the argument: every part is there.
        let mut body = (0..n).rev().fold(shift(&arg, n), |fun, idx| mk(Term::App { fun, arg: mk(Term::Var { idx, span }), span }));
        for (mult, name, dom) in binders.into_iter().rev() {
            body = mk(Term::Lam { mult, name, dom, body, span });
        }
        Ok(body)
    }

    /// The elaborated type `te` of a binder that exists at run time, whose value is `tv`:
    /// a function type is written out down to its result, so that the ownership checker and
    /// lowering see how each argument is passed: `ref` only where the type is linear.
    pub(crate) fn written_out(&mut self, ctx: &Ctx, te: TermRef, tv: &V, mult: Mult, span: Span) -> R<TermRef> {
        if mult == Mult::Ghost || !matches!(**tv, Val::Pi(..)) {
            return Ok(te);
        }
        let (mut t, mut v, mut d) = (&*te, tv.clone(), ctx.depth());
        loop {
            match (t, &*v) {
                (Term::Pi { cod, .. }, Val::Pi(_, _, _, c)) => {
                    let next = self.ev.inst(c, vvar(d));
                    t = cod;
                    v = next;
                    d += 1;
                }
                (_, Val::Pi(..)) => break,
                _ => return Ok(te),
            }
        }
        let mut binders = Vec::new();
        let mut inner = ctx.clone();
        let mut cur = tv.clone();
        while let Val::Pi(m, name, d, c) = &*cur {
            let m = match m {
                Mult::Ghost => Mult::Ghost,
                _ if !self.is_linear(&inner, d) => Mult::Many,
                Mult::Ref => Mult::Ref,
                _ => Mult::Linear,
            };
            binders.push((m, name.clone(), self.quote(&inner, d, span)?));
            let next = self.ev.inst(c, vvar(inner.depth()));
            inner.push_var(name.clone(), m, d.clone());
            cur = next;
        }
        let mut out = self.quote(&inner, &cur, span)?;
        for (mult, name, dom) in binders.into_iter().rev() {
            out = mk(Term::Pi { mult, name, dom, cod: out, span });
        }
        Ok(out)
    }
}

/// A name for each parameter of a lambda that calls the function `what`: the parameter's own, unless it has none, an earlier one has it, or
/// it is a part of `what`, which would mean something else inside of the lambda.
fn names_for(params: &[&str], what: &str) -> Vec<String> {
    let inside: Vec<&str> = what.split(|c: char| !(c.is_alphanumeric() || c == '_')).collect();
    let mut names: Vec<String> = Vec::new();
    for (k, own) in params.iter().enumerate() {
        let free = |n: &str| !inside.contains(&n) && !names.iter().any(|m| m == n);
        let name = if *own != "_" && free(own) {
            own.to_string()
        } else {
            let (base, first) = if *own == "_" { ("x", k) } else { (*own, 1) };
            let mut numbered = (first..).map(|i| format!("{base}{i}"));
            // Those that come after it keep theirs, too.
            numbered.find(|n| free(n) && !params.contains(&n.as_str())).expect("there are enough numbers")
        };
        names.push(name);
    }
    names
}
