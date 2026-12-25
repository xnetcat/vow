//! What a failed `auto` says besides its goal: small values for which the goal is false, the case that is left, and a lemma to
//! write. Nothing here takes part in a proof. A lemma is written down only when the goal follows with it, and it says so
//! when `auto` proves the lemma itself.

use std::collections::BTreeSet;
use std::rc::Rc;

use vow_core::builtins::{BOOL_FALSE, BOOL_TRUE, I64};
use vow_core::{Decl, FnDecl, FnKind, Mult, Name, Param, Span, Term, TermRef};

use crate::auto::is_global;
use crate::check::{Checker, Ctx};
use crate::globals::{Global, Globals, Kind};
use crate::pretty::{render, unique_names};
use crate::search::{By, Induction, Left};
use crate::term_util::{map_free, mk, spine, walk};
use crate::value::{vglobal, Budget, Head, Val, V};

/// Work for all notes on one declaration.
const NOTES_LIMIT: u64 = 3_000_000;
/// Nodes of a goal that a lemma is written for.
const MAX_STATED: usize = 120;
/// Facts that a lemma has as conditions.
const MAX_CONDITIONS: usize = 6;
/// Assignments that are tried on a goal, and values for one variable.
const MAX_TRIED: usize = 3_000;
const MAX_VALUES: usize = 12;
/// Functions that are looked at for those that a goal reaches.
const MAX_REACHED: usize = 500;

/// A goal on its own: its variables, the facts about them, and what it says.
struct Statement {
    names: Vec<Name>,
    /// Each in scope of those before it.
    tys: Vec<TermRef>,
    /// The first of them are variables, the others facts.
    params: usize,
    goal: TermRef,
}

impl Checker<'_> {
    /// `f` with a part of the work for notes, which is counted apart from the work of checking: what is said when a proof fails does
    /// not change what checks.
    fn for_a_note<T>(&self, f: impl FnOnce(Rc<Budget>) -> T) -> T {
        let all = self.notes.get_or_init(|| Budget::new(NOTES_LIMIT));
        let part = Budget::new((NOTES_LIMIT / 6).min(all.limit() - all.used()));
        let r = f(part.clone());
        all.charge(part.used());
        r
    }

    /// Values of the variables for which `goal` computes to something false while the facts in scope that are about them hold.
    pub(crate) fn false_for(&self, ctx: &Ctx, goal: &V) -> Option<Vec<(String, String)>> {
        let s = self.statement(ctx, goal, true)?;
        // The solver finds the values for a goal about numbers alone.
        self.functions_in(&s.goal).first()?;
        let running = self.that_run(&s);
        self.for_a_note(|budget| {
            let ck = Checker::with_budget(running.as_ref().unwrap_or(self.ev.g), false, budget).for_search();
            let mut tried = 0;
            (1..4).find_map(|depth| {
                let mut env = Vec::new();
                ck.refute(&s, &mut env, depth, &mut tried).then(|| {
                    let shown = env.iter().zip(&s.names).take(s.params).filter(|(v, _)| !matches!(&***v, Val::Refl(..)));
                    shown.filter_map(|(v, n)| Some((n.to_string(), render(&*ck.ev.quote(0, v)?, &[])))).collect()
                })
            })
        })
    }

    /// The globals in which the functions with `decreases` that `s` reaches compute too, as their `f.unfold` says; `None` when
    /// there are none. Only for values: a call of an unknown would unfold for ever.
    fn that_run(&self, s: &Statement) -> Option<Globals> {
        let mut out: Option<Globals> = None;
        let mut seen = BTreeSet::new();
        let mut todo: Vec<TermRef> = s.tys.iter().cloned().chain([s.goal.clone()]).collect();
        while let Some(t) = todo.pop() {
            walk(&t, 0, &mut |t, _| {
                let Term::Global { name, .. } = t else { return };
                if seen.len() >= MAX_REACHED || !seen.insert(name.clone()) {
                    return;
                }
                let Some(g) = self.ev.g.get(name).filter(|g| g.checked) else { return };
                let (Kind::Fn { arity, .. }, Some(Decl::Fn(f))) = (&g.kind, g.decl.as_deref()) else { return };
                if f.kind != FnKind::Total {
                    return;
                }
                todo.push(f.body.clone());
                if f.decreases.is_some() {
                    let kind = Kind::Fn { arity: *arity, body: Some(f.body.clone()), rec_arg: None };
                    let runs = Global { ty: g.ty.clone(), kind, decl: g.decl.clone(), checked: true };
                    out.get_or_insert_with(|| self.ev.g.clone()).insert(name.clone(), runs);
                }
            });
        }
        out
    }

    /// Looks for values of the variables after `env` that make `s` false.
    fn refute(&self, s: &Statement, env: &mut Vec<V>, depth: usize, tried: &mut usize) -> bool {
        let Some(ty) = s.tys.get(env.len()) else {
            *tried += 1;
            let Val::Eq(_, x, y) = &*self.ev.eval(env, &s.goal) else { return false };
            return self.closed(x) && self.closed(y) && !self.ev.conv(0, x, y);
        };
        for v in self.values(&self.ev.eval(env, ty), depth) {
            if *tried >= MAX_TRIED || self.ev.budget.spent() {
                return false;
            }
            env.push(v);
            if self.refute(s, env, depth, tried) {
                return true;
            }
            env.pop();
        }
        false
    }

    /// Some values of the type `ty`, small ones first; none for a type that has no small values.
    fn values(&self, ty: &V, depth: usize) -> Vec<V> {
        if let Val::Eq(a, x, y) = &**ty {
            // A fact about values holds by computing, or not at all.
            return if self.ev.conv(0, x, y) { vec![Rc::new(Val::Refl(a.clone(), x.clone()))] } else { Vec::new() };
        }
        if matches!(&**ty, Val::Own | Val::Type(0)) {
            return vec![vglobal(I64)];
        }
        if matches!(&**ty, Val::Neu(Head::Global(n), args) if &**n == I64 && args.is_empty()) {
            return [0, 1, 2, -1, 3].into_iter().take(depth + 2).map(|x| Rc::new(Val::Int(x))).collect();
        }
        let Some((data, decl, args)) = self.data_type(ty) else { return Vec::new() };
        let mut out = Vec::new();
        for c in decl.ctors.iter().filter(|c| c.fields.is_empty() || depth > 0) {
            let mut made = vec![args.to_vec()];
            for f in &c.fields {
                let longer = |env: Vec<V>| {
                    let values = self.values(&self.ev.eval(&env, &f.ty), depth - 1);
                    values.into_iter().map(move |v| env.iter().cloned().chain([v]).collect())
                };
                made = made.into_iter().flat_map(longer).take(MAX_VALUES).collect();
            }
            let head = Head::Global(format!("{data}.{}", c.name).into());
            out.extend(made.into_iter().map(|args| Rc::new(Val::Neu(head.clone(), args))));
        }
        out.truncate(MAX_VALUES * 2);
        out
    }

    /// Whether `v` is computed: literals and constructors all the way.
    fn closed(&self, v: &V) -> bool {
        match &**v {
            Val::Int(_) => true,
            Val::Neu(Head::Global(n), args) => match self.ev.g.get(n).map(|g| &g.kind) {
                Some(Kind::Ctor { params, .. }) => args.iter().skip(*params).all(|a| self.closed(a) || matches!(&**a, Val::Refl(..))),
                _ => false,
            },
            _ => false,
        }
    }

    /// The case that `left` is and what is left to prove in it, if that is not just `goal`.
    pub(crate) fn case_left(&self, ctx: &Ctx, goal: &V, left: &Left) -> Option<String> {
        let at = &left.ctx;
        let cases = at.tys[at.depth() - left.added..].iter().filter_map(|ty| {
            let Val::Eq(_, x, made) = &**ty else { return None };
            Some(match &**made {
                Val::Neu(Head::Global(n), _) if &**n == BOOL_TRUE => format!("`{}`", self.show_fact(at, x)),
                Val::Neu(Head::Global(n), _) if &**n == BOOL_FALSE => format!("not `{}`", self.show_fact(at, x)),
                _ => format!("`{}` is `{}`", self.show_fact(at, x), self.show_fact(at, made)),
            })
        });
        let cases: Vec<String> = cases.collect();
        let says = self.show_fact(at, &self.eval(at, &left.goal));
        if cases.is_empty() && says == self.show_fact(ctx, goal) {
            return None;
        }
        let place = if cases.is_empty() { String::new() } else { format!(" when {}", cases.join(", ")) };
        Some(format!("left to prove{place}: {says}"))
    }

    /// A lemma from which `goal` follows, as text, and whether `auto` proves it; `left` is what a search left of the goal.
    pub(crate) fn lemma_for(&self, ctx: &Ctx, goal: &V, left: Option<&Left>, span: Span) -> Option<(String, bool)> {
        let recursive = |n: &Name| match self.ev.g.get(n).map(|g| (&g.kind, g.decl.as_deref())) {
            Some((Kind::Fn { rec_arg: Some(_), .. }, _)) => true,
            Some((_, Some(Decl::Fn(f)))) => f.decreases.is_some(),
            _ => false,
        };
        let mut open = None;
        // A case of the same goal says nothing about the values in it.
        let in_case = left.map(|l| (&l.ctx, self.eval(&l.ctx, &l.goal), true));
        let in_case = in_case.filter(|(at, says, _)| self.show_fact(at, says) != self.show_fact(ctx, goal));
        for (at, says, rest) in std::iter::once((ctx, goal.clone(), false)).chain(in_case) {
            let mut before = None;
            // Without conditions if it is proved like that.
            for facts in [false, true] {
                let Some(s) = self.statement(at, &says, facts) else { break };
                let Some(f) = self.as_lemma(&s, span) else { break };
                let text = written(&f, s.params);
                let helps = if before.as_ref() == Some(&text) { true } else { self.follows_with(&f, ctx, goal, span) };
                if helps && before.as_ref() != Some(&text) && self.proves(&f, span) {
                    return Some((format!("hint: declare this lemma before, which `auto` proves and then uses here: {text}"), true));
                }
                // The lemma that is being checked is not one to write, and neither is one that says the goal again when there is
                // nothing in it that takes an induction.
                if helps && (rest || self.induction.is_none()) && self.functions_in(&s.goal).iter().any(recursive) {
                    open = Some(text.clone());
                }
                before = helps.then_some(text);
            }
        }
        open.map(|text| {
            let hint = "hint: it follows from this lemma, which `auto` uses here when it is declared before; its proof has to be written";
            (format!("{hint}: {text}"), false)
        })
    }

    /// The globals with the lemma `f`, checked or being checked.
    fn with_lemma(&self, f: &FnDecl, checked: bool, span: Span) -> Globals {
        let pi = |cod: TermRef, p: &Param| mk(Term::Pi { mult: p.mult, name: p.name.clone(), dom: p.ty.clone(), cod, span });
        let ty = f.params.iter().rev().fold(f.ret.clone(), pi);
        let ty = self.eval(&Ctx::default(), &ty);
        let mut g = self.ev.g.clone();
        g.insert(f.name.clone(), Global { ty, kind: Kind::Axiom, decl: Some(Rc::new(Decl::Fn(f.clone()))), checked });
        g
    }

    /// Whether `auto` proves `goal` when the lemma `f` is declared before it.
    fn follows_with(&self, f: &FnDecl, ctx: &Ctx, goal: &V, span: Span) -> bool {
        let g = self.with_lemma(f, true, span);
        self.for_a_note(|budget| {
            let mut ck = Checker::with_budget(&g, false, budget.clone());
            ck.induction = self.induction.clone();
            ck.search_within(ctx, goal, &[], span, budget).is_ok()
        })
    }

    /// Whether `auto` proves the lemma `f`, perhaps by induction.
    fn proves(&self, f: &FnDecl, span: Span) -> bool {
        let g = self.with_lemma(f, false, span);
        let prove = |by: Option<By>, budget: Rc<Budget>| {
            let mut ck = Checker::with_budget(&g, false, budget.clone());
            let mut ctx = Ctx::default();
            for p in &f.params {
                let ty = ck.eval(&ctx, &p.ty);
                ctx.push_var(p.name.clone(), p.mult, ty);
            }
            let goal = ck.eval(&ctx, &f.ret);
            let tries = if by.is_none() { ck.inductions(&ctx, &goal, span) } else { Vec::new() };
            ck.induction = by.map(|by| Rc::new(Induction { name: f.name.clone(), arity: f.params.len(), by }));
            (ck.search_within(&ctx, &goal, &[], span, budget).is_ok(), tries)
        };
        let (proved, tries) = self.for_a_note(|budget| prove(None, budget));
        proved || tries.into_iter().any(|by| self.for_a_note(|budget| prove(Some(by), budget)).0)
    }

    /// `goal` with the variables that it mentions, and with `facts` the facts that are about these alone.
    fn statement(&self, ctx: &Ctx, goal: &V, facts: bool) -> Option<Statement> {
        let d = ctx.depth();
        let write = |v: &V| self.ev.folding(&[], &[], false, || self.ev.quote_max(d, v, MAX_STATED));
        let goal = write(goal)?;
        let free = |t: &Term| {
            let mut out = BTreeSet::new();
            walk(t, 0, &mut |t, k| {
                if let Term::Var { idx, .. } = t {
                    out.extend(idx.checked_sub(k).and_then(|i| d.checked_sub(i as usize + 1)));
                }
            });
            out
        };
        let mut need = BTreeSet::new();
        let mut todo = free(&goal);
        while let Some(l) = todo.pop_last() {
            if need.insert(l) {
                todo.extend(free(&*write(&ctx.tys[l])?));
            }
        }
        let is_fact = |l: &usize| !need.contains(l) && matches!(&*ctx.tys[*l], Val::Eq(..));
        let about = |l: &usize| write(&ctx.tys[*l]).map(|t| free(&t)).is_some_and(|f| !f.is_empty() && f.is_subset(&need));
        let conditions: Vec<usize> = (0..d).filter(|l| facts && is_fact(l) && about(l)).take(MAX_CONDITIONS).collect();
        let (params, all) = (need.len(), need.iter().copied().chain(conditions).collect::<Vec<usize>>());
        let moved = |t: &TermRef, to: usize| {
            map_free(t, 0, &|j| {
                let place = d.checked_sub(j as usize + 1).and_then(|l| all.iter().position(|x| *x == l));
                place.and_then(|p| u32::try_from(to.checked_sub(p + 1)?).ok()).unwrap_or(u32::MAX)
            })
        };
        let names = unique_names(&ctx.names);
        Some(Statement {
            names: all.iter().enumerate().map(|(p, l)| if p < params { names[*l].as_str().into() } else { "_".into() }).collect(),
            tys: all.iter().enumerate().map(|(p, l)| Some(moved(&write(&ctx.tys[*l])?, p))).collect::<Option<_>>()?,
            params,
            goal: moved(&goal, all.len()),
        })
    }

    /// The functions that are called in `t`, without the operations on numbers, in the order in which they are written.
    fn functions_in(&self, t: &Term) -> Vec<Name> {
        let mut out: Vec<Name> = Vec::new();
        walk(t, 0, &mut |t, _| {
            let Term::App { .. } = t else { return };
            let (Term::Global { name, .. }, _) = spine(t) else { return };
            let ours = matches!(self.ev.g.get(name).map(|g| &g.kind), Some(Kind::Fn { .. } | Kind::Axiom));
            if ours && !out.contains(name) {
                out.push(name.clone());
            }
        });
        out
    }

    /// `s` as a lemma, named after the functions that it is about so that `auto` finds it. `None` when it is about none.
    fn as_lemma(&self, s: &Statement, span: Span) -> Option<FnDecl> {
        let about = self.functions_in(&s.goal);
        let first = about.first()?;
        let second = about.get(1).map_or("is", |n| n.rsplit('.').next().unwrap_or("is"));
        let name = format!("{first}_{second}");
        let free = |n: &String| !self.ev.g.contains_key(n.as_str());
        let name = std::iter::once(name.clone()).chain((2..100).map(|i| format!("{name}{i}"))).find(free)?;
        let param = |(n, ty): (&Name, &TermRef)| Param { mult: Mult::Ghost, name: n.clone(), ty: ty.clone(), span };
        Some(FnDecl {
            kind: FnKind::Total,
            name: name.into(),
            params: s.names.iter().zip(&s.tys).map(param).collect(),
            ret: s.goal.clone(),
            body: crate::build::auto(span),
            export: false,
            decreases: None,
            span,
        })
    }
}

/// The note that the goal is false for `values`; `facts` says that the facts hold then.
pub(crate) fn false_when(facts: &str, values: &[(String, String)]) -> String {
    if values.is_empty() {
        return "the goal is false: its two sides compute to different values".to_string();
    }
    let values: Vec<String> = values.iter().map(|(x, v)| format!("{x} = {v}")).collect();
    format!("the goal is false{facts} when {}", values.join(", "))
}

/// The lemma `f` in the syntax of LANGUAGE.md, whose parameters after the first `params` are conditions.
fn written(f: &FnDecl, params: usize) -> String {
    let names: Vec<Name> = f.params.iter().map(|p| p.name.clone()).collect();
    // `Eq(Bool, c, false)` is shown as `not c`, which is no text of a program.
    let says = |t: &Term, names: &[Name]| match t {
        Term::Eq { lhs, rhs, .. } if is_global(rhs, BOOL_FALSE) => format!("Eq(Bool, !({}), true)", render(lhs, names)),
        _ => render(t, names),
    };
    let shown = |p: usize| says(&f.params[p].ty, &names[..p]);
    let vars: Vec<String> = (0..params).map(|p| format!("ghost {}: {}", names[p], shown(p))).collect();
    let conditions: Vec<String> = (params..names.len()).map(shown).collect();
    let conditions = if conditions.is_empty() { String::new() } else { format!(" where {}", conditions.join(", ")) };
    format!("`fn {}({}) -> {}{conditions} {{ auto }}`", f.name, vars.join(", "), says(&f.ret, &names))
}
