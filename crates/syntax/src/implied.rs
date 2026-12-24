//! Final arguments left out (`docs/LANGUAGE.md` 3.6): when the last parameters of a
//! declaration are ghost and their types are written `Eq(Bool, ..)` or `Eq(i64, ..)`, a call
//! may leave out arguments from the end of these, and each stands for `auto`.
//!
//! This is decided from the text of the declaration and the number of arguments alone, before
//! names are resolved: a call of a declaration with `n` parameters, of which the last `k` are
//! such facts, that gives at least `n - k` arguments in its only argument list means the call
//! with all `n`. So such a call is never a function that waits for its proofs; that is written
//! `fn(..) => f(..)`. A call with fewer arguments, a call with more than one argument list and
//! a call of a local variable are what they are without this rule.
//!
//! `continue` leaves out the last variables of its loop in the same way.
//!
//! An `auto` added here has an empty span, just before the `)`.

use crate::ast::*;
use crate::{Globals, Vis};
use vow_core::builtins::{BOOL, I64, SPECIAL_EQ, UNFOLD_SUFFIX};
use vow_core::{Mult, Span};

/// The number of parameters of a declaration and how many of the last ones are facts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Implied {
    pub params: u32,
    pub facts: u32,
}

impl Implied {
    /// How many arguments a call with `given` leaves out, if it may.
    fn left_out(self, given: usize) -> usize {
        let (params, facts) = (self.params as usize, self.facts as usize);
        match params.checked_sub(given) {
            Some(n) if n <= facts => n,
            _ => 0,
        }
    }
}

/// Whether `ty` is written as an equation that `auto` proves, where `hidden` tells the names
/// that do not mean the globals.
fn is_fact(ty: &Expr, hidden: &dyn Fn(&str) -> bool) -> bool {
    let ExprKind::Call { callee, groups } = &ty.kind else { return false };
    let [group] = groups.as_slice() else { return false };
    let named = |e: &Expr, names: &[&str]| matches!(&e.kind, ExprKind::Name(n) if names.contains(&n.as_str()) && !hidden(n));
    group.args.len() == 3 && named(callee, &[SPECIAL_EQ]) && named(&group.args[0], &[BOOL, I64])
}

/// How many of the last of `params`, given as multiplicity, name and type, are facts.
fn facts_at_end(params: &[(Mult, &str, &Expr)]) -> u32 {
    let fact = |i: &usize| {
        let (mult, _, ty) = params[*i];
        mult == Mult::Ghost && is_fact(ty, &|n| params[..*i].iter().any(|(_, p, _)| *p == n))
    };
    let facts = (0..params.len()).rev().take_while(fact).count();
    u32::try_from(facts).unwrap_or(0)
}

fn of_params(params: &[Param], before: usize) -> Implied {
    let list: Vec<_> = params.iter().map(|p| (p.mult, p.name.name.as_str(), &p.ty)).collect();
    let n = u32::try_from(params.len().saturating_add(before)).unwrap_or(u32::MAX);
    Implied { params: n, facts: facts_at_end(&list) }
}

/// What calls of what `d` declares may leave out, by full name: of itself and of `f.unfold`,
/// or of its constructors.
pub fn of_decl(d: &Decl) -> Vec<(String, Implied)> {
    match d {
        Decl::Fn { name, params, decreases, .. } => {
            let i = of_params(params, 0);
            let unfold = decreases.iter().map(|_| (format!("{}{UNFOLD_SUFFIX}", name.name), i));
            [(name.name.clone(), i)].into_iter().chain(unfold).collect()
        }
        Decl::Extern { name, params, .. } => vec![(name.name.clone(), of_params(params, 0))],
        Decl::Data { name, params, ctors, .. } => ctors
            .iter()
            .map(|c| (format!("{}.{}", name.name, c.name.name), of_params(&c.fields, params.len())))
            .collect(),
        Decl::Axiom { name, ty, .. } => {
            let mut params = Vec::new();
            let mut ty = ty;
            while let ExprKind::Pi { binder, dom, cod } = &ty.kind {
                let (mult, id) = binder.as_ref().map_or((Mult::Many, "_"), |(m, id)| (*m, id.name.as_str()));
                params.push((mult, id, &**dom));
                ty = cod;
            }
            let n = u32::try_from(params.len()).unwrap_or(u32::MAX);
            vec![(name.name.clone(), Implied { params: n, facts: facts_at_end(&params) })]
        }
        Decl::TypeConst { .. } => Vec::new(),
        Decl::Service { name, ops, .. } => ops.iter().map(|o| (format!("{}.{}", name.name, o.name.name), of_params(&o.params, 0))).collect(),
    }
}

/// Fills in the arguments that `d` leaves out. `own` is what [`of_decl`] says of `d`, which
/// `globals` need not know yet. The arguments written `auto` that could be left out are added
/// to `written`: the span from the end of the argument before them, or of the `(`, to the last.
pub fn complete(d: &mut Decl, own: &[(String, Implied)], globals: &Globals, vis: Vis, written: &mut Vec<Span>) {
    let mut c = Completer { own, globals, vis, locals: Vec::new(), loops: Vec::new(), written };
    match d {
        Decl::Data { params, ctors, .. } => {
            c.params(params);
            for ctor in ctors {
                let mark = c.locals.len();
                c.params(&mut ctor.fields);
                c.locals.truncate(mark);
            }
        }
        Decl::Fn { params, ret, decreases, body, needs, .. } => {
            c.params(params);
            c.expr(ret);
            needs.iter_mut().flat_map(|n| &mut n.args).for_each(|a| c.expr(a));
            if let Some(m) = decreases {
                c.expr(m);
            }
            c.expr(body);
        }
        Decl::Extern { params, ret, .. } => {
            c.params(params);
            c.expr(ret);
        }
        Decl::TypeConst { params, .. } => c.params(params),
        Decl::Axiom { ty, .. } => c.expr(ty),
        Decl::Service { params, ops, .. } => {
            c.params(params);
            for op in ops {
                let mark = c.locals.len();
                c.params(&mut op.params);
                c.expr(&mut op.ret);
                c.locals.truncate(mark);
            }
        }
    }
}

struct Completer<'a> {
    own: &'a [(String, Implied)],
    globals: &'a Globals,
    vis: Vis<'a>,
    locals: Vec<String>,
    /// What `continue` may leave out in the enclosing loops, innermost last.
    loops: Vec<Implied>,
    written: &'a mut Vec<Span>,
}

impl Completer<'_> {
    fn params(&mut self, params: &mut [Param]) {
        for p in params {
            self.expr(&mut p.ty);
            self.locals.push(p.name.name.clone());
        }
    }

    fn implied(&self, callee: &Expr) -> Implied {
        let ExprKind::Name(path) = &callee.kind else { return Implied::default() };
        if self.locals.iter().any(|l| l == path) {
            return Implied::default();
        }
        match self.own.iter().find(|(n, _)| n == path) {
            Some((_, i)) => *i,
            None => self.globals.implied(path, self.vis),
        }
    }

    /// Adds the arguments left out of `args`, whose list ends at `end` with its `)`.
    fn fill(&mut self, args: &mut Vec<Expr>, i: Implied, whole: Span) {
        let autos = args.iter().rev().take(i.facts as usize).take_while(|a| matches!(a.kind, ExprKind::Auto) && a.span.start < a.span.end);
        let autos = if args.len() == i.params as usize { autos.count() } else { 0 };
        if let (Some(last), true) = (args.last(), autos > 0) {
            let from = args.len().checked_sub(autos + 1).and_then(|k| args.get(k)).map(|a| a.span.end);
            let first = args.get(args.len() - autos).map_or(last.span.start, |a| a.span.start);
            self.written.push(Span::new(last.span.file, from.unwrap_or(first), last.span.end));
        }
        let at = whole.end.saturating_sub(1);
        for _ in 0..i.left_out(args.len()) {
            args.push(Expr { kind: ExprKind::Auto, span: Span::new(whole.file, at, at) });
        }
    }

    fn scoped(&mut self, names: impl IntoIterator<Item = String>, e: &mut Expr) {
        let mark = self.locals.len();
        self.locals.extend(names);
        self.expr(e);
        self.locals.truncate(mark);
    }

    fn expr(&mut self, e: &mut Expr) {
        let span = e.span;
        match &mut e.kind {
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Name(_)
            | ExprKind::Type(_)
            | ExprKind::Hole
            | ExprKind::Str(_)
            | ExprKind::Own
            | ExprKind::Auto
            | ExprKind::Float(_) => {}
            ExprKind::Loop { vars, ret, body } => {
                for v in vars.iter_mut() {
                    self.expr(&mut v.init);
                }
                self.expr(ret);
                let mark = self.locals.len();
                for v in vars.iter_mut() {
                    self.expr(&mut v.ty);
                    self.locals.push(v.name.name.clone());
                }
                let facts = {
                    let list: Vec<_> = vars.iter().map(|v| (if v.ghost { Mult::Ghost } else { Mult::Many }, v.name.name.as_str(), &v.ty)).collect();
                    let shadowed = |n: &str| self.locals.get(..mark).is_some_and(|l| l.iter().any(|x| x == n));
                    if [SPECIAL_EQ, BOOL, I64].into_iter().any(shadowed) { 0 } else { facts_at_end(&list) }
                };
                self.loops.push(Implied { params: u32::try_from(vars.len()).unwrap_or(u32::MAX), facts });
                self.expr(body);
                self.loops.pop();
                self.locals.truncate(mark);
            }
            ExprKind::Continue { args } => {
                for a in args.iter_mut() {
                    self.expr(a);
                }
                let i = self.loops.last().copied().unwrap_or_default();
                self.fill(args, i, span);
            }
            ExprKind::Break { value } => self.expr(value),
            ExprKind::Call { callee, groups } => {
                self.expr(callee);
                for a in groups.iter_mut().flat_map(|g| &mut g.args) {
                    self.expr(a);
                }
                let i = self.implied(callee);
                if let [g] = groups.as_mut_slice() {
                    self.fill(&mut g.args, i, g.span);
                }
            }
            ExprKind::Binary { operands, .. } | ExprKind::Logic { operands, .. } => {
                for o in operands {
                    self.expr(o);
                }
            }
            ExprKind::Neg { operand, .. } | ExprKind::Not { operand, .. } => self.expr(operand),
            ExprKind::Field { scrut: e, .. } | ExprKind::Try { value: e, .. } => self.expr(e),
            ExprKind::Pi { binder, dom, cod } => {
                self.expr(dom);
                self.scoped(binder.iter().map(|(_, id)| id.name.clone()), cod);
            }
            ExprKind::Lam { params, body, .. } => {
                let mark = self.locals.len();
                self.params(params);
                let loops = std::mem::take(&mut self.loops);
                self.expr(body);
                self.loops = loops;
                self.locals.truncate(mark);
            }
            ExprKind::Block(b) => {
                let mark = self.locals.len();
                for s in &mut b.stmts {
                    match s {
                        Stmt::Let { name, ty, val, .. } => {
                            if let Some(ty) = ty {
                                self.expr(ty);
                            }
                            self.expr(val);
                            self.locals.push(name.name.clone());
                        }
                        Stmt::Expr { expr, .. } | Stmt::Spawn { call: expr, .. } => self.expr(expr),
                        Stmt::Par { branches, .. } => {
                            for b in branches.iter_mut() {
                                if let Some(ty) = &mut b.ty {
                                    self.expr(ty);
                                }
                                self.expr(&mut b.val);
                            }
                            self.locals.extend(branches.iter().map(|b| b.name.name.clone()));
                        }
                    }
                }
                self.expr(&mut b.tail);
                self.locals.truncate(mark);
            }
            ExprKind::Match(m) => {
                self.expr(&mut m.scrut);
                if let Some(r) = &mut m.returns {
                    self.scoped(m.as_name.iter().map(|id| id.name.clone()), r);
                }
                for arm in &mut m.arms {
                    let names = arm.binders.iter().chain(&m.with_name).map(|id| id.name.clone());
                    self.scoped(names, &mut arm.body);
                }
            }
            ExprKind::Rename { names, body } => self.scoped(names.iter().map(|(id, _)| id.name.clone()), body),
            ExprKind::Provide(p) => {
                for g in &mut p.given {
                    g.service.args.iter_mut().for_each(|a| self.expr(a));
                    match &mut g.by {
                        By::Ops(ops) => ops.iter_mut().for_each(|o| self.scoped(o.params.iter().map(|p| p.name.clone()), &mut o.body)),
                        By::Named(_, args) => args.iter_mut().for_each(|a| self.expr(a)),
                    }
                }
                self.expr(&mut p.body);
            }
            ExprKind::If { cond, with_name, then_, else_ } => {
                self.expr(cond);
                for e in [then_, else_] {
                    self.scoped(with_name.iter().map(|id| id.name.clone()), e);
                }
            }
        }
    }
}
