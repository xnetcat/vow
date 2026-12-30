//! One walk over the parts of an expression with the scopes of its names, for passes that
//! change the surface tree.

use crate::ast::*;

pub trait Pass {
    /// Changes `e`, and its parts with [`parts`].
    fn expr(&mut self, e: &mut Expr);
    /// Brings `id` into scope for the parts that follow.
    fn bind(&mut self, id: &mut Ident);
    /// How many names are in scope.
    fn mark(&self) -> usize;
    /// Takes out of scope what came after `mark`.
    fn leave(&mut self, mark: usize);
}

pub fn params(p: &mut impl Pass, params: &mut [Param]) {
    for x in params {
        p.expr(&mut x.ty);
        p.bind(&mut x.name);
    }
}

/// Hands every part of `e` to `p`, each with the names that `e` binds around it in scope.
pub fn parts(p: &mut impl Pass, e: &mut Expr) {
    let mark = p.mark();
    match &mut e.kind {
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::Name(_)
        | ExprKind::Type(_)
        | ExprKind::Hole
        | ExprKind::Str(_)
        | ExprKind::Own
        | ExprKind::Auto
        | ExprKind::LeftOut
        | ExprKind::Global(_)
        // Written in full before any of these passes.
        | ExprKind::Short(_)
        | ExprKind::Float(_) => {}
        ExprKind::Loop { vars, ret, ends, body } => {
            vars.iter_mut().for_each(|v| p.expr(&mut v.init));
            p.expr(ret);
            for v in vars {
                p.expr(&mut v.ty);
                p.bind(&mut v.name);
            }
            ends.measure_mut().into_iter().for_each(|m| p.expr(m));
            p.expr(body);
        }
        ExprKind::Continue { args, .. } => args.iter_mut().for_each(|a| p.expr(a)),
        ExprKind::Break { value: e }
        | ExprKind::Neg { operand: e, .. }
        | ExprKind::Not { operand: e, .. }
        | ExprKind::Field { scrut: e, .. }
        | ExprKind::Try { value: e, .. }
        | ExprKind::Condition(e)
        | ExprKind::List(e)
        | ExprKind::Holds(e) => p.expr(e),
        ExprKind::At { base, index } => {
            p.expr(base);
            p.expr(index);
        }
        ExprKind::Call { callee, groups } => {
            p.expr(callee);
            groups.iter_mut().flat_map(|g| &mut g.args).for_each(|a| p.expr(a));
        }
        ExprKind::Binary { operands, .. } | ExprKind::Logic { operands, .. } | ExprKind::Text(operands) => {
            operands.iter_mut().for_each(|o| p.expr(o))
        }
        ExprKind::Pi { binder, dom, cod } => {
            p.expr(dom);
            if let Some((_, id)) = binder {
                p.bind(id);
            }
            p.expr(cod);
        }
        ExprKind::Lam { params: ps, body, .. } => {
            params(p, ps);
            p.expr(body);
        }
        ExprKind::Block(b) => {
            for s in &mut b.stmts {
                match s {
                    Stmt::Let { name, ty, val, .. } => {
                        ty.iter_mut().for_each(|t| p.expr(t));
                        p.expr(val);
                        p.bind(name);
                    }
                    Stmt::Expr { expr, .. } | Stmt::Spawn { call: expr, .. } => p.expr(expr),
                    Stmt::Par { branches, .. } => {
                        for b in branches.iter_mut() {
                            b.ty.iter_mut().for_each(|t| p.expr(t));
                            p.expr(&mut b.val);
                        }
                        branches.iter_mut().for_each(|b| p.bind(&mut b.name));
                    }
                }
            }
            p.expr(&mut b.tail);
        }
        ExprKind::Match(m) => {
            p.expr(&mut m.scrut);
            if let Some(r) = &mut m.returns {
                m.as_name.iter_mut().for_each(|n| p.bind(n));
                p.expr(r);
                p.leave(mark);
            }
            for arm in &mut m.arms {
                arm.binders.iter_mut().chain(&mut m.with_name).for_each(|b| p.bind(b));
                p.expr(&mut arm.body);
                p.leave(mark);
            }
        }
        ExprKind::If { cond, with_name, then_, else_ } => {
            p.expr(cond);
            with_name.iter_mut().for_each(|n| p.bind(n));
            p.expr(then_);
            p.expr(else_);
        }
        ExprKind::Rename { names, body } => {
            names.iter_mut().for_each(|(n, _)| p.bind(n));
            p.expr(body);
        }
        ExprKind::Provide(given) => {
            for g in &mut given.given {
                g.service.args.iter_mut().for_each(|a| p.expr(a));
                match &mut g.by {
                    By::Ops(ops) => {
                        for op in ops {
                            op.params.iter_mut().for_each(|n| p.bind(n));
                            p.expr(&mut op.body);
                            p.leave(mark);
                        }
                    }
                    By::Named(_, args) => args.iter_mut().for_each(|a| p.expr(a)),
                }
            }
            p.expr(&mut given.body);
        }
    }
    p.leave(mark);
}
