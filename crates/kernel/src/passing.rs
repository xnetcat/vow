//! `e?` (LANGUAGE.md 6.9): the parser writes it as a match on `e` with one arm for a success and
//! one for all other constructors, whose body has a hole for the result (`vow_core::passing`).
//! Like the arms `_` (`rest`), the kernel replaces both before it checks anything: the arm for
//! a success gets the name of the constructor, and the other one becomes an arm for each other
//! constructor of `e` that frees what is alive and gives the constructor of the same name of
//! the result type.
//!
//! Nothing here has to be right for a program to be safe. The arms are checked as if a program had
//! them, and the ownership checker, which sees them with everything else, refuses a value that they
//! free too often or not at all.
//!
//! What is alive is known only when the body is checked. So a body with a `?` is checked with a
//! guess, the owned variables that what follows mentions; the ownership checker's walk then says
//! what is alive (`vow_linear::alive_at`), and when the guess was wrong the body is checked again.

use std::collections::HashMap;

use vow_core::builtins::{IO_CLOSE, IO_HANDLE, UNIT, UNIT_UNIT, VEC, VEC_DROP};
use vow_core::passing::{free as library, FAILURE, SUCCESS, SUCCESSES};
use vow_core::{Arm, CtorDecl, DataDecl, Decl, Diag, Ends, FnDecl, FnKind, Mult, Name, Param, Run, Span, Term, TermRef};

use crate::check::{pattern_names, written_ctor, Checker, Ctx, Mode, Pos, R};
use crate::codes::*;
use crate::globals::{Globals, Kind};
use crate::pretty::{render, unique_names};
use crate::rest::MAX_COPIED;
use crate::term_util::{has_var, map_free, mk, shift, walk};
use crate::value::{vvar, Head, Val, V};

/// A `?` in the text and the variables in scope there. A body that stands for several
/// constructors is checked once for each, so the place alone does not say which it is.
pub(crate) type Key = (Span, Vec<Name>);

/// The levels of the variables that are freed at each `?`, in ascending order.
pub(crate) type Alive = HashMap<Key, Vec<usize>>;

/// What the checker of one body knows about the `?` in it.
#[derive(Default)]
pub(crate) struct Passing {
    /// What the ownership checker's walk has found.
    pub known: Option<Alive>,
    /// What was taken to be alive.
    pub taken: Alive,
    /// The types whose values are being taken apart, one in the other.
    parts: Vec<V>,
    /// What each `?` stands for, when somebody wants to see it.
    pub shown: Option<Vec<Passed>>,
}

/// What a `?` does with a failure, for reading.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Passed {
    /// The `?`.
    pub span: Span,
    /// An arm for each other constructor, `error(code) => { Str.drop(s); R.error(code) }`.
    pub arms: Vec<String>,
}

/// Whether there is a `?` in `decl`, a declaration of the parser.
pub fn passes_on(decl: &Decl) -> bool {
    let mut found = false;
    for f in decl.fns() {
        walk(&f.body, 0, &mut |t, _| found |= matches!(t, Term::Match { arms, .. } if is_try(arms)));
    }
    found
}

/// How deep results may be nested in each other in a type whose values `?` takes apart.
const MAX_PARTS: usize = 16;

/// What frees the values of a type, or why nothing is known that does.
type Found = Result<Free, String>;

/// How a value of a type is freed.
struct Free {
    how: How,
    /// A proc that is called for it.
    proc: Option<Name>,
    /// The innermost proc that makes it one: `Log.free` in `vec.drain(v, Log.free)`.
    because: Option<Name>,
    /// Where all of this is shown: the `?`.
    at: Span,
}

enum How {
    /// `name(given, x, functions)`: the arguments of the type, and what frees the elements.
    Call { name: Name, given: Vec<TermRef>, functions: Vec<TermRef> },
    /// What it holds is freed: for each constructor its fields, in scope of all of them.
    Match(Vec<(Name, Vec<Option<Free>>)>),
}

impl Free {
    /// The term that frees the variable `x`, where `to` says what has become of the variables in scope
    /// when this was made.
    fn term(&self, x: usize, to: &dyn Fn(u32) -> u32) -> TermRef {
        let at = self.at;
        match &self.how {
            How::Call { name, given, functions } => {
                let moved = |t: &TermRef| map_free(t, 0, to);
                let args = given.iter().map(moved).chain([var(x, at)]).chain(functions.iter().map(moved));
                args.fold(global(name, at), |f, x| app(f, x, at))
            }
            How::Match(ctors) => {
                let arm = |(ctor, fields): &(Name, Vec<Option<Free>>)| {
                    let n = fields.len();
                    let owned: Vec<(usize, &Free)> = fields.iter().enumerate().filter_map(|(i, f)| Some((i, f.as_ref()?))).collect();
                    let body = owned.iter().enumerate().rev().fold(global(UNIT_UNIT, at), |body, (j, (i, f))| {
                        let to = |v: u32| if v < idx(n) { v + idx(j) } else { to(v - idx(n)).saturating_add(idx(n + j)) };
                        first(f.term(n - 1 - i + j, &to), body, at)
                    });
                    let binders = fields.iter().map(|f| Name::from(if f.is_some() { "x" } else { "_" })).collect();
                    Arm { ctor: ctor.clone(), binders, mults: Vec::new(), body, span: at }
                };
                let arms = ctors.iter().map(arm).collect();
                mk(Term::Match { scrut: var(x, at), scrut_ty: None, eq_name: None, motive: None, arms, borrow: false, span: at })
            }
        }
    }

    /// A function that frees its argument, of the type `dom`.
    fn function(&self, dom: &TermRef) -> TermRef {
        match &self.how {
            How::Call { name, given, functions } if given.is_empty() && functions.is_empty() => global(name, self.at),
            _ => lambda(dom, self.term(0, &|v| v.saturating_add(1)), self.at),
        }
    }
}

/// `let _ = val; body`.
fn first(val: TermRef, body: TermRef, span: Span) -> TermRef {
    mk(Term::Let { mult: Mult::Many, name: Name::from("_"), ty: None, val, body, span, run: Run::Here })
}

fn lambda(dom: &TermRef, body: TermRef, span: Span) -> TermRef {
    mk(Term::Lam { mult: Mult::Many, name: Name::from("x"), dom: dom.clone(), body, span })
}

fn idx(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

fn var(n: usize, span: Span) -> TermRef {
    mk(Term::Var { idx: idx(n), span })
}

fn global(name: &str, span: Span) -> TermRef {
    mk(Term::Global { name: Name::from(name), span })
}

fn app(fun: TermRef, arg: TermRef, span: Span) -> TermRef {
    mk(Term::App { fun, arg, span })
}

/// Whether these are the arms of an `e?`.
pub(crate) fn is_try(arms: &[Arm]) -> bool {
    matches!(arms, [a, b] if &*a.ctor == SUCCESS && &*b.ctor == FAILURE)
}

impl Checker<'_> {
    /// The arms of a match on a `data` applied to `args`, of the type `actual`, that is an `e?`:
    /// `arms` are the two of the parser, and `proof` is whether an arm also binds the equation of
    /// the match.
    pub(crate) fn pass_on(
        &mut self,
        ctx: &mut Ctx,
        (name, data, args, actual): (&Name, &DataDecl, &[V], &V),
        (arms, proof): (&[Arm], bool),
        borrowed: bool,
        goal: Option<&V>,
        pos: Pos,
    ) -> R<Vec<Arm>> {
        let [success, failure] = arms else { return self.err(E_INTERNAL, Span::NONE, "a `?` without its two arms") };
        let at = failure.span;
        let ok = self.success(ctx, name, data, actual, at)?;
        // What the function or the loop around it gives.
        let leaves = matches!(&*failure.body, Term::Break { .. });
        let goal = match (leaves, self.loops.last(), goal) {
            (true, Some(l), _) => l.ret.clone(),
            (_, _, Some(g)) => g.clone(),
            _ => {
                let d = Diag::new(
                    E_TRY_RESULT_UNKNOWN,
                    at,
                    "`?` gives a result of the function around it, whose result type is not known here",
                )
                .note("write the function as a `proc` or `fn` with a name, or pass it where a function type is expected");
                self.diags.push(d);
                return Err(());
            }
        };
        if matches!(&*goal, Val::Neu(Head::Hole | Head::Bad, _)) {
            return Err(());
        }
        let others: Vec<usize> = (0..data.ctors.len()).filter(|&i| i != ok).collect();
        let result = self.takes(ctx, (data, args, actual), &others, &goal, at)?;
        if borrowed {
            if let Some((i, field)) = others.iter().find_map(|&i| Some((i, self.linear_field(ctx, data, i, args)?))) {
                let c = &data.ctors[i];
                let d = Diag::new(
                    E_TRY_BORROWED,
                    at,
                    format!("`?` cannot pass on the field `{field}` of `{}`: it is a part of a value that is only borrowed here", c.name),
                );
                self.diags.push(d.note("use `match` and make a value of its own for the result"));
                return Err(());
            }
        }
        let given = args_of(&goal).iter().map(|a| self.quote(ctx, a, at)).collect::<R<Vec<_>>>()?;
        let proof = usize::from(proof);
        let frees = self.frees(ctx, (success, proof), at, pos)?;
        let mut out = vec![success_arm(&data.ctors[ok], success, proof)];
        let mut arms = Vec::new();
        for i in others {
            let c = &data.ctors[i];
            let fields = c.fields.len();
            // In scope of the fields, the equation and the `let`s of what is freed before.
            let bound = fields + proof;
            let inner = bound + frees.len();
            let ctor = given.iter().fold(global(&format!("{result}.{}", c.name), at), |f, t| app(f, shift(t, idx(inner)), at));
            let value = (0..fields).fold(ctor, |t, j| app(t, var(inner - 1 - j, at), at));
            let end = if leaves { mk(Term::Break { value, span: at }) } else { value };
            let body = frees.iter().enumerate().rev().fold(end, |body, (j, (level, f))| {
                let more = bound + j;
                first(f.term(ctx.depth() + more - 1 - level, &|v| v.saturating_add(idx(more))), body, at)
            });
            let binders: Vec<Name> = c.fields.iter().map(|f| f.name.clone()).collect();
            if self.passing.shown.is_some() {
                arms.push(shown_arm(self.ev.g, &ctx.names, c, proof, &body));
            }
            out.push(Arm { ctor: c.name.clone(), binders, mults: Vec::new(), body, span: at });
        }
        if let Some(shown) = self.passing.shown.as_mut() {
            let this = Passed { span: at, arms };
            // A body that is checked several times.
            if !shown.contains(&this) {
                shown.push(this);
            }
        }
        Ok(out)
    }

    /// The constructor of `data` whose value `e?` is.
    fn success(&mut self, ctx: &Ctx, name: &Name, data: &DataDecl, actual: &V, at: Span) -> R<usize> {
        success(name, data).or_else(|why| {
            let ctors: Vec<String> = data.ctors.iter().map(|c| written_ctor(self.ev.g, c)).collect();
            let r = self.no_try(ctx, actual, at, why);
            if let (Some(d), false) = (self.diags.last_mut(), ctors.is_empty()) {
                d.notes.push(format!("its constructors: {}; use `match` or `let .. else`", ctors.join(", ")));
            }
            r
        })
    }

    /// Reports a `?` after a value of the type `actual`, whose constructors do not say what it means.
    pub(crate) fn no_try<T>(&mut self, ctx: &Ctx, actual: &V, at: Span, why: String) -> R<T> {
        let msg =
            format!("`?` needs a type with one constructor `ok` or `some`, which holds at most one value, and others to pass on: {why}");
        self.diags.push(Diag::new(E_TRY_TYPE, at, msg).note(format!("actual: {}", self.show(ctx, actual))));
        Err(())
    }

    /// The data type of the result `goal`, which must have the constructors `others` of `data`.
    fn takes(&mut self, ctx: &Ctx, (data, args, actual): (&DataDecl, &[V], &V), others: &[usize], goal: &V, at: Span) -> R<Name> {
        let result = self.data_type(goal);
        let missing: Vec<&CtorDecl> =
            others.iter().map(|&i| &data.ctors[i]).filter(|c| !result.is_some_and(|r| self.same_ctor(ctx, (c, args), r))).collect();
        if let (Some((name, ..)), true) = (result, missing.is_empty()) {
            return Ok(name.clone());
        }
        let passed: Vec<String> = missing.iter().map(|c| format!("`{}`", self.typed_ctor(ctx, c, args))).collect();
        let has = match result {
            Some((_, r, rargs)) if !r.ctors.is_empty() => {
                let ctors: Vec<String> = r.ctors.iter().map(|c| format!("`{}`", self.typed_ctor(ctx, c, rargs))).collect();
                format!("with the constructors {}", ctors.join(", "))
            }
            _ => "which has no constructors".into(),
        };
        let ok =
            data.ctors.iter().enumerate().find(|(i, _)| !others.contains(i)).map_or_else(String::new, |(_, c)| written_ctor(self.ev.g, c));
        let arms: Vec<String> = others.iter().map(|&i| format!("{} => ..", written_ctor(self.ev.g, &data.ctors[i]))).collect();
        let d =
            Diag::new(E_TRY_MISMATCH, at, format!("`?` cannot pass on {}: the result type has no such constructor", passed.join(" and ")))
                .note(format!("passed on: {}", self.show(ctx, actual)))
                .note(format!("result: {}, {has}", self.show(ctx, goal)))
                .note(format!("write `let {ok} = .. else {{ {} }};`", arms.join(", ")));
        self.diags.push(d);
        Err(())
    }

    /// Whether the data type `r` has a constructor with the name and the fields of `c`.
    fn same_ctor(&self, ctx: &Ctx, (c, args): (&CtorDecl, &[V]), (_, r, rargs): (&Name, &DataDecl, &[V])) -> bool {
        let Some(o) = r.ctors.iter().find(|o| o.name == c.name && o.fields.len() == c.fields.len()) else { return false };
        let (mut a, mut b) = (args.to_vec(), rargs.to_vec());
        c.fields.iter().zip(&o.fields).enumerate().all(|(i, (f, g))| {
            let depth = ctx.depth() + i;
            let same = (f.mult == Mult::Ghost) == (g.mult == Mult::Ghost)
                && self.ev.conv(depth, &self.ev.eval(&a, &f.ty), &self.ev.eval(&b, &g.ty));
            a.push(vvar(depth));
            b.push(vvar(depth));
            same
        })
    }

    /// `c` with the types of its fields in a data type applied to `args`.
    fn typed_ctor(&self, ctx: &Ctx, c: &CtorDecl, args: &[V]) -> String {
        if c.fields.is_empty() {
            return c.name.to_string();
        }
        let (mut env, mut inner) = (args.to_vec(), ctx.clone());
        let mut fields = Vec::new();
        for f in &c.fields {
            let ty = self.ev.eval(&env, &f.ty);
            let ghost = if f.mult == Mult::Ghost { "ghost " } else { "" };
            fields.push(format!("{ghost}{}: {}", f.name, self.show(&inner, &ty)));
            env.push(vvar(inner.depth()));
            inner.push_var(f.name.clone(), f.mult, ty);
        }
        format!("{}({})", c.name, fields.join(", "))
    }

    /// What frees each owned variable that is alive at the `?` at `at`, the last one first. The body
    /// of `success` is in scope of its variable and of `proof` equations.
    fn frees(&mut self, ctx: &mut Ctx, (success, proof): (&Arm, usize), at: Span, pos: Pos) -> R<Vec<(usize, Free)>> {
        let key = (at, ctx.names.clone());
        let known = self.passing.known.as_ref().and_then(|k| k.get(&key)).cloned();
        let sure = known.is_some();
        let alive = known.unwrap_or_else(|| {
            // A loop leaves alone what is outside it.
            let from = self.loops.last().map_or(0, |l| l.outside());
            let mentioned = |l: &usize| has_var(&success.body, idx(ctx.depth() - l + proof));
            (from..ctx.depth()).filter(|&l| ctx.mults[l] == Mult::Linear).filter(mentioned).collect()
        });
        let procs = self.in_proc && self.lam_depth == 0 && (pos == Pos::LoopTail || pos.runs());
        let (mut out, mut ok) = (Vec::new(), true);
        for &level in alive.iter().rev() {
            let ty = ctx.tys[level].clone();
            let (why, notes) = match self.free(ctx, &ty, at)? {
                Ok(Free { proc: Some(p), .. }) if !procs => {
                    (format!("only the proc `{p}` frees it, which cannot be called here"), Vec::new())
                }
                Ok(f) => match self.fits_here(ctx, level, &f, pos) {
                    Ok(()) => {
                        out.push((level, f));
                        continue;
                    }
                    // It calls this function again: nobody wrote that call, so the reason has to say which one it is.
                    Err(Some(d)) => (d.message, d.notes),
                    Err(None) => (format!("what would free a `{}` does not fit here", self.show(ctx, &ty)), Vec::new()),
                },
                Err(why) => (why, Vec::new()),
            };
            // Without `sure` it may well not be alive.
            if sure {
                ok = false;
                self.not_freed(ctx, level, at, why, notes);
            }
        }
        self.passing.taken.insert(key, out.iter().rev().map(|(l, _)| *l).collect());
        if ok {
            Ok(out)
        } else {
            Err(())
        }
    }

    /// Why no value of the type `ty` can be freed.
    fn why_not(&self, ctx: &Ctx, ty: &V) -> String {
        match &**ty {
            Val::Neu(Head::Global(n), _) if &**n == IO_HANDLE => format!("closing an `{n}` can fail, and `{IO_CLOSE}` says so"),
            // A name with a module can be one of the library, where nobody can write a `derive`.
            Val::Neu(Head::Global(n), _) if n.starts_with(|c: char| c.is_ascii_lowercase()) => {
                format!("there is no `{}`: declare one at the type (`derive (free)`), or {}", library(n).0, self.held(ctx, ty))
            }
            Val::Neu(Head::Global(n), _) => format!("there is no `{}` (`derive (free)` at the type declares one)", library(n).0),
            _ => format!("no function is known that frees every `{}`", self.show(ctx, ty)),
        }
    }

    /// What to do with a value of the type `ty` of the library that nothing there frees.
    fn held(&self, ctx: &Ctx, ty: &V) -> String {
        format!("hold the `{}` in a type of your own, whose `T.free` takes it apart", self.show(ctx, ty))
    }

    /// Why the function `name` cannot free a value of the type `head`: how it is declared, and how it would have to be.
    /// `functions` are the parameters of the type for which it gets a function, which is a proc if `procs`.
    fn does_not_fit(&self, (head, name): (&Name, &str), functions: &[usize], procs: bool, at: Span) -> String {
        let ty = global(head, at);
        let types = self.parameter_names(&ty).map_or_else(Vec::new, |(_, names)| names);
        let value = if types.iter().any(|t| &**t == "x") { "value" } else { "x" };
        let of = types.iter().map(|t| &**t).collect::<Vec<_>>().join(", ");
        let of = if of.is_empty() { String::new() } else { format!("({of})") };
        let mut wanted: Vec<String> = self.declared(&ty).map_or_else(Vec::new, |d| d.0);
        for p in &mut wanted {
            if !p.starts_with("ghost ") {
                p.insert_str(0, "ghost ");
            }
        }
        wanted.push(format!("{value}: {head}{of}"));
        let word = if procs { "proc" } else { "" };
        wanted.extend(functions.iter().filter_map(|&i| types.get(i)).map(|t| format!("free_{t}: {word}(x: {t}) -> Unit")));
        let (params, text) = self.declared(&global(name, at)).unwrap_or_else(|| (Vec::new(), format!("{name}()")));
        // How the parser writes a condition without a name.
        let asks = params.iter().find_map(|p| p.strip_prefix("ghost _: "));
        let asks = asks.map_or_else(String::new, |c| format!("; nothing proves its condition `{c}` where a value is freed"));
        format!("it has to be `{name}({}) -> Unit`, and is `{text}`{asks}", wanted.join(", "))
    }

    fn not_freed(&mut self, ctx: &Ctx, level: usize, at: Span, why: String, notes: Vec<String>) {
        let name = unique_names(&ctx.names)[level].clone();
        let ty = self.show(ctx, &ctx.tys[level]);
        let mut d =
            Diag::new(E_TRY_NOT_FREED, at, format!("`?` may leave the function here while `{name}` is alive, and cannot free it: {why}"))
                .note(format!("variable: {name}: {ty}"));
        d.notes.extend(notes);
        let d = d.note("consume it before, or write `let .. else` and consume it in its arms");
        self.diags.push(d);
    }

    /// See [`crate::Env::freeing`].
    pub(crate) fn freeing(&mut self, name: &str, ty: &TermRef, at: Span) -> Result<Decl, String> {
        let mut ctx = Ctx::default();
        let unknown = |_| "its type is too large".to_string();
        let (written, _) = self.check_type(&mut ctx, ty).map_err(unknown)?;
        let ty = self.ev.eval(&[], &written);
        ctx.push_var(Name::from("x"), Mult::Linear, ty.clone());
        let free = self.free(&mut ctx, &ty, at).map_err(unknown)??;
        Ok(Decl::Fn(FnDecl {
            kind: FnKind::Proc,
            name: name.into(),
            params: vec![Param { mult: Mult::Many, name: Name::from("x"), ty: written, span: at }],
            ret: global(UNIT, at),
            lends: None,
            body: free.term(0, &|v| v),
            export: false,
            compile: false,
            constant: false,
            decreases: None,
            ends: Ends::Unsaid,
            assumes: Vec::new(),
            limits: Vec::new(),
            member: None,
            span: at,
        }))
    }

    /// How a value of the type `ty` is freed.
    fn free(&mut self, ctx: &mut Ctx, ty: &V, at: Span) -> R<Found> {
        let Val::Neu(Head::Global(head), args) = &**ty else { return Ok(Err(self.why_not(ctx, ty))) };
        self.copied = self.copied.saturating_add(1);
        if self.copied > MAX_COPIED {
            return Ok(Err("the values that this function frees at every `?` are too many".into()));
        }
        let given = args.iter().map(|a| self.quote(ctx, a, at)).collect::<R<Vec<_>>>()?;
        if &**head == VEC && args.first().is_some_and(|a| !self.is_linear(ctx, a)) {
            // Elements that may be copied are not visited one by one.
            return Ok(Ok(Free {
                how: How::Call { name: Name::from(VEC_DROP), given, functions: Vec::new() },
                proc: None,
                because: None,
                at,
            }));
        }
        let (plain, with) = library(head);
        let mut found = self.function(&plain);
        let mut name = plain;
        let (mut functions, mut calls, mut because) = (Vec::new(), None, None);
        // The parameters of the type that get a function, and why the function for this type does not do.
        let (mut elements, mut needs_fn) = (Vec::new(), None);
        // The functions for the type arguments, unless the function for this type wants none.
        if found.is_some_and(|(n, ..)| n != given.len() + 1) || found.is_none() && self.function(&with).is_some() {
            let owned = self.owned(head);
            for (i, ((arg, dom), _)) in args.iter().zip(&given).zip(owned).enumerate().filter(|(_, (_, own))| *own) {
                elements.push(i);
                if !self.is_linear(ctx, arg) {
                    functions.push(lambda(dom, global(UNIT_UNIT, at), at));
                    continue;
                }
                match self.free(ctx, arg, at)? {
                    Ok(f) => {
                        functions.push(f.function(dom));
                        calls = calls.or(f.proc);
                        because = because.or(f.because);
                    }
                    Err(why) => return Ok(Err(why)),
                }
            }
            let procs = self.function(&with);
            if calls.is_some() && (procs.is_some() || !found.is_some_and(|(_, proc, _)| proc)) {
                if let (Some(p), None, Some((n, _, unit))) = (&because, procs, found) {
                    // `derive (free)` declares both, for a type that has the names it gives.
                    let or = if with == format!("{head}.free_with") && !head.starts_with(|c: char| c.is_ascii_lowercase()) {
                        format!("declare a proc `{with}` that takes a proc, as `derive (free)` does")
                    } else {
                        self.held(ctx, ty)
                    };
                    needs_fn = Some(if n == given.len() + 1 + functions.len() && unit {
                        format!("`{name}` takes a `fn` for what it holds, which the proc `{p}` frees: make that a `fn`, or {or}")
                    } else {
                        self.does_not_fit((head, &name), &elements, false, at)
                    });
                }
                (name, found) = (with, procs);
            }
        }
        match found {
            None => Ok(match (self.free_parts(ctx, ty, at)?, needs_fn) {
                (Err(_), Some(why)) => Err(why),
                (found, _) => found,
            }),
            // Another result than `Unit` would be lost.
            Some((n, _, unit)) if n != given.len() + 1 + functions.len() || !unit || self.lends(&name, given.len()) => {
                Ok(Err(self.does_not_fit((head, &name), &elements, calls.is_some(), at)))
            }
            Some((_, proc, _)) => {
                let name = Name::from(name);
                let proc = proc.then(|| name.clone());
                Ok(Ok(Free { because: because.or_else(|| proc.clone()), proc, how: How::Call { name, given, functions }, at }))
            }
        }
    }

    /// [`Checker::free`] of a type without a function for it: when a `?` could stand after its values, what
    /// they hold is freed. Any other type may be without one on purpose.
    fn free_parts(&mut self, ctx: &mut Ctx, ty: &V, at: Span) -> R<Found> {
        // One that holds itself needs a function.
        let again = self.passing.parts.len() >= MAX_PARTS || self.passing.parts.iter().any(|t| self.ev.conv(ctx.depth(), t, ty));
        let Some((_, data, args)) = self.data_type(ty).filter(|(n, d, _)| !again && success(n, d).is_ok()) else {
            return Ok(Err(self.why_not(ctx, ty)));
        };
        self.passing.parts.push(ty.clone());
        let r = self.parts(ctx, (data, args), at);
        self.passing.parts.pop();
        r
    }

    fn parts(&mut self, ctx: &mut Ctx, (data, args): (&DataDecl, &[V]), at: Span) -> R<Found> {
        let (mut ctors, mut proc, mut because) = (Vec::new(), None, None);
        for c in &data.ctors {
            let (base, mut env, mut tys) = (ctx.depth(), args.to_vec(), Vec::new());
            for f in &c.fields {
                let ty = self.ev.eval(&env, &f.ty);
                env.push(vvar(ctx.depth()));
                ctx.push_var(f.name.clone(), f.mult, ty.clone());
                tys.push((f.mult != Mult::Ghost).then_some(ty));
            }
            let mut fields = Vec::new();
            for ty in tys {
                let Some(ty) = ty.filter(|t| self.is_linear(ctx, t)) else {
                    fields.push(None);
                    continue;
                };
                match self.free(ctx, &ty, at) {
                    Ok(Ok(f)) => {
                        proc = proc.or_else(|| f.proc.clone());
                        because = because.or_else(|| f.because.clone());
                        fields.push(Some(f));
                    }
                    other => {
                        ctx.pop(ctx.depth() - base);
                        return other;
                    }
                }
            }
            ctx.pop(ctx.depth() - base);
            ctors.push((c.name.clone(), fields));
        }
        Ok(Ok(Free { how: How::Match(ctors), proc, because, at }))
    }

    /// How many parameters the function `name` has, whether it is a proc, and whether its result is `Unit`.
    fn function(&self, name: &str) -> Option<(usize, bool, bool)> {
        let g = self.ev.g.get(name)?;
        let proc = match g.kind {
            Kind::Proc { .. } => true,
            Kind::Fn { .. } | Kind::Builtin(_) => false,
            _ => return None,
        };
        let (mut n, mut t) = (0, g.ty.clone());
        while let Val::Pi(_, _, _, c) = &*t {
            let next = self.ev.inst(c, vvar(n));
            n += 1;
            t = next;
        }
        Some((n, proc, matches!(&*t, Val::Neu(Head::Global(u), _) if &**u == UNIT)))
    }

    /// Whether the parameter of `name` at `index` does not take the value: it is `ref` or `ghost`.
    fn lends(&self, name: &str, index: usize) -> bool {
        let params = match self.ev.g.get(name).and_then(|g| g.decl.as_deref()) {
            Some(Decl::Fn(d)) => &d.params[..],
            Some(Decl::Extern(d)) => &d.params,
            _ => &[],
        };
        params.get(index).is_some_and(|p| matches!(p.mult, Mult::Ref | Mult::Ghost))
    }

    /// Which parameters of the type `head` are types whose values may be owned.
    fn owned(&self, head: &str) -> Vec<bool> {
        let mut out = Vec::new();
        let Some(g) = self.ev.g.get(head) else { return out };
        let mut t = g.ty.clone();
        while let Val::Pi(_, _, dom, c) = &*t {
            out.push(matches!(&**dom, Val::Own));
            let next = self.ev.inst(c, vvar(out.len()));
            t = next;
        }
        out
    }

    /// Whether `f` can stand here for the variable at `level`. If not, the reason is given where it is a call that has to get smaller.
    fn fits_here(&mut self, ctx: &mut Ctx, level: usize, f: &Free, pos: Pos) -> Result<(), Option<Diag>> {
        let term = f.term(ctx.depth() - 1 - level, &|v| v);
        let (errors, uses) = (self.diags.len(), self.proc_uses);
        let r = self.infer(ctx, &term, Mode::Runtime, if pos == Pos::LoopTail { Pos::Stmt } else { pos });
        let why = self.diags.drain(errors..).find(|d| d.code == E_DECREASES_UNPROVED);
        self.proc_uses = uses;
        r.map(|_| ()).map_err(|_| why)
    }
}

/// The constructor of `data`, called `name`, that is a success, or why there is none.
fn success(name: &str, data: &DataDecl) -> Result<usize, String> {
    let found: Vec<usize> = (0..data.ctors.len()).filter(|&i| SUCCESSES.contains(&&*data.ctors[i].name)).collect();
    match found[..] {
        [i] if data.ctors.len() == 1 => Err(format!("`{name}` has no other constructor than `{}`", data.ctors[i].name)),
        [i] if data.ctors[i].fields.iter().filter(|f| f.mult != Mult::Ghost).count() > 1 => {
            Err(format!("`{}` of `{name}` holds more than one", data.ctors[i].name))
        }
        [i] => Ok(i),
        [] => Err(format!("`{name}` has neither")),
        _ => Err(format!("`{name}` has both")),
    }
}

/// The arm for the success `c`, whose variable is that of the parser's `arm`. When `c` has no value it
/// is `Unit.unit`. `proof` is 1 when the arm also binds the equation of the match, after the fields.
fn success_arm(c: &CtorDecl, arm: &Arm, proof: usize) -> Arm {
    let n = c.fields.len();
    let x = arm.binders.first().cloned().unwrap_or_else(|| Name::from("_"));
    let mut binders = vec![Name::from("_"); n];
    let body = match c.fields.iter().position(|f| f.mult != Mult::Ghost) {
        Some(i) => {
            binders[i] = x;
            map_free(&arm.body, idx(proof), &|v| if v == 0 { idx(n - 1 - i) } else { v.saturating_add(idx(n - 1)) })
        }
        None => {
            // The equation comes before the `let` here and after the variable there.
            let (x_at, more) = (idx(proof), idx(n));
            let body = map_free(&arm.body, 0, &|v| match v {
                _ if v == x_at => 0,
                _ if v < x_at => v + 1,
                _ => v.saturating_add(more),
            });
            mk(Term::Let { mult: Mult::Many, name: x, ty: None, val: global(UNIT_UNIT, arm.span), body, span: arm.span, run: Run::Here })
        }
    };
    Arm { ctor: c.name.clone(), binders, mults: Vec::new(), body, span: arm.span }
}

/// The arm for `c` with this body as text, in scope of the variables `names`.
fn shown_arm(globals: &Globals, names: &[Name], c: &CtorDecl, proof: usize, body: &TermRef) -> String {
    let mut scope: Vec<Name> = names.iter().cloned().chain(pattern_names(globals, c)).collect();
    scope.extend((0..proof).map(|_| Name::from("_")));
    let mut steps = Vec::new();
    let mut t = body;
    while let Term::Let { name, val, body, .. } = &**t {
        steps.push(render(val, &scope));
        scope.push(name.clone());
        t = body;
    }
    let result = render(t, &scope);
    let result = if steps.is_empty() { result } else { format!("{{ {}; {result} }}", steps.join("; ")) };
    format!("{} => {result}", written_ctor(globals, c))
}

/// The arguments of a data type.
fn args_of(ty: &V) -> &[V] {
    match &**ty {
        Val::Neu(Head::Global(_), args) => args,
        _ => &[],
    }
}
