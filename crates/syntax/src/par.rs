//! The rule of `par let` that depends on names as they are written (docs/THREADS.md,
//! section 1): a branch does not mention the result of an earlier one. It is checked here,
//! before proc calls in arguments are moved in front of the statement, where such a name
//! would mean another variable. The ownership checker and the second checker check the
//! core term again.

use crate::ast::*;
use crate::patterns::Pattern;
use vow_core::Span;

/// The first place in `e` that mentions one of `names`, and which. `global` says whether a
/// path with a dot names a global, which it then means whatever its first word is.
pub fn mention<'n>(e: &Expr, names: &[&'n str], global: &dyn Fn(&str) -> bool) -> Option<(&'n str, Span)> {
    let mut w = Walk { names: names.to_vec(), global, first: true, found: Vec::new(), bound: Vec::new() };
    w.expr(e);
    w.found.first().copied()
}

/// Every place in `e` that mentions the variable `name`, and all names that `e` binds.
pub fn uses(e: &Expr, name: &str, global: &dyn Fn(&str) -> bool) -> (Vec<Span>, Vec<String>) {
    // Nothing hides the second one, so the walk goes everywhere.
    let mut w = Walk { names: vec![name, "%"], global, first: false, found: Vec::new(), bound: Vec::new() };
    w.expr(e);
    (w.found.into_iter().map(|f| f.1).collect(), w.bound)
}

struct Walk<'n, 'g> {
    /// The names that still mean the results: a binder of the same name takes one out.
    names: Vec<&'n str>,
    global: &'g dyn Fn(&str) -> bool,
    /// Whether to stop at the first place.
    first: bool,
    found: Vec<(&'n str, Span)>,
    bound: Vec<String>,
}

impl Walk<'_, '_> {
    /// Runs `f` with the names that `bound` does not hide.
    fn under<'a>(&mut self, bound: impl IntoIterator<Item = &'a Ident>, f: impl FnOnce(&mut Self)) {
        let all = self.names.clone();
        for b in bound {
            self.names.retain(|n| *n != b.name);
            if !self.first {
                self.bound.push(b.name.clone());
            }
        }
        f(self);
        self.names = all;
    }

    fn all<'a>(&mut self, es: impl IntoIterator<Item = &'a Expr>) {
        for e in es {
            self.expr(e);
        }
    }

    fn params(&mut self, params: &[Param], then: impl FnOnce(&mut Self)) {
        match params {
            [] => then(self),
            [p, rest @ ..] => {
                self.expr(&p.ty);
                self.under([&p.name], |w| w.params(rest, then));
            }
        }
    }

    fn stmts(&mut self, stmts: &[Stmt], tail: &Expr) {
        let Some((s, rest)) = stmts.split_first() else { return self.expr(tail) };
        match s {
            Stmt::Let { name, ty, val, .. } => {
                self.all(ty.iter().chain([val]));
                self.under([name], |w| w.stmts(rest, tail));
            }
            Stmt::Expr { expr, .. } | Stmt::Spawn { call: expr, .. } => {
                self.expr(expr);
                self.stmts(rest, tail);
            }
            Stmt::Par { branches, .. } => {
                for b in branches {
                    self.all(b.ty.iter().chain([&b.val]));
                }
                self.under(branches.iter().map(|b| &b.name), |w| w.stmts(rest, tail));
            }
        }
    }

    fn expr(&mut self, e: &Expr) {
        if (self.first && !self.found.is_empty()) || self.names.is_empty() {
            return;
        }
        match &e.kind {
            ExprKind::Name(path) => {
                let first = path.split('.').next().unwrap_or(path);
                if let Some(n) = self.names.iter().find(|n| **n == first) {
                    if first.len() == path.len() || !(self.global)(path) {
                        self.found.push((n, e.span));
                    }
                }
            }
            ExprKind::Call { callee, groups } => {
                self.expr(callee);
                self.all(groups.iter().flat_map(|g| &g.args));
            }
            ExprKind::Binary { operands, .. } | ExprKind::Logic { operands, .. } | ExprKind::Text(operands) => self.all(operands),
            ExprKind::Neg { operand: e, .. }
            | ExprKind::Not { operand: e, .. }
            | ExprKind::Break { value: e }
            | ExprKind::Field { scrut: e, .. }
            | ExprKind::Try { value: e, .. }
            | ExprKind::Condition(e)
            | ExprKind::List(e)
            | ExprKind::Holds(e) => self.expr(e),
            ExprKind::At { base, index } => self.all([&**base, &**index]),
            ExprKind::Pi { binder, dom, cod } => {
                self.expr(dom);
                self.under(binder.iter().map(|(_, n)| n), |w| w.expr(cod));
            }
            ExprKind::Lam { params, body, .. } => self.params(params, |w| w.expr(body)),
            ExprKind::Block(b) => self.stmts(&b.stmts, &b.tail),
            ExprKind::Match(m) => {
                self.expr(&m.scrut);
                if let Some(r) = &m.returns {
                    self.under(&m.as_name, |w| w.expr(r));
                }
                for a in &m.arms {
                    self.under(a.binders.iter().chain(&m.with_name), |w| w.expr(&a.body));
                }
            }
            // Each is a name for a part of what a `match` around this one looks at.
            ExprKind::Rename { names, body } => self.under(names.iter().map(|(n, _)| n), |w| w.expr(body)),
            ExprKind::If { cond, with_name, then_, else_ } => {
                self.expr(cond);
                self.under(with_name, |w| w.all([&**then_, &**else_]));
            }
            ExprKind::Loop { vars, ret, ends, body } => {
                self.all(vars.iter().map(|v| &v.init).chain([&**ret]));
                let inside: Vec<&Expr> = [&**body].into_iter().chain(ends.measure()).collect();
                self.loop_vars(vars, &inside);
            }
            ExprKind::Continue { args, .. } => self.all(args),
            ExprKind::Short(s) => match &**s {
                Short::Rest { m, cases } => {
                    self.expr(&m.scrut);
                    if let Some(r) = &m.returns {
                        self.under(&m.as_name, |w| w.expr(r));
                    }
                    for c in cases {
                        let last = match &c.pattern {
                            Pattern::Ctor { name, args } if args.is_empty() => Some(name),
                            _ => None,
                        };
                        self.under(c.pattern.names().into_iter().chain(last).chain(&m.with_name), |w| w.expr(&c.body));
                    }
                }
                Short::For(f) => {
                    match &f.over {
                        Over::Range { lo, hi, .. } => self.all([lo, hi]),
                        Over::Each(of) => self.expr(of),
                    }
                    self.all(f.carried.iter().map(|c| &c.init));
                    self.under([&f.var], |w| {
                        let vars: Vec<LoopVar> = f.carried.iter().chain(&f.conditions).cloned().collect();
                        w.loop_vars(&vars, &[&f.body]);
                    });
                }
                s => self.all(s.parts()),
            },
            ExprKind::Provide(p) => {
                for g in &p.given {
                    self.all(&g.service.args);
                    match &g.by {
                        By::Ops(ops) => ops.iter().for_each(|o| self.under(&o.params, |w| w.expr(&o.body))),
                        By::Named(_, args) => self.all(args),
                    }
                }
                self.expr(&p.body);
            }
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Type(_)
            | ExprKind::Hole
            | ExprKind::Str(_)
            | ExprKind::Own
            | ExprKind::Auto
            | ExprKind::LeftOut
            | ExprKind::Global(_)
            | ExprKind::Float(_) => {}
        }
    }

    fn loop_vars(&mut self, vars: &[LoopVar], inside: &[&Expr]) {
        match vars {
            [] => self.all(inside.iter().copied()),
            [v, rest @ ..] => {
                self.expr(&v.ty);
                self.under([&v.name], |w| w.loop_vars(rest, inside));
            }
        }
    }
}
