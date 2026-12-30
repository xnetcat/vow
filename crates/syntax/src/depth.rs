//! A bound on the depth of the core term that resolution will build from a (hoisted)
//! surface expression, so that a declaration producing an excessively deep term is
//! rejected with `E0103` before the term exists. Building, printing, checking or merely
//! dropping a very deep `Rc<Term>` chain recurses once per level and would overflow the
//! stack.
//!
//! Operator chains, argument lists, block statements and lambda parameters are flat in
//! the surface tree but nest in the core term: `a + b + c` is
//! `App(App(add, App(App(add, a), b)), c)` and every statement is one more `Let`. The
//! surface tree itself is at most about `2 * MAX_NESTING` deep (hoisting wraps arm
//! bodies in blocks), so this recursion is safe.

use crate::ast::{Block, Expr, ExprKind, Stmt};

/// The deepest core term a declaration may produce.
pub const MAX_CORE_DEPTH: u64 = 4000;

/// The nodes around an argument of a form whose function follows from a type: that function has at
/// most six parameters.
const BY_TYPE: u64 = 6;

/// An upper bound on the number of nodes on the longest root-to-leaf path of the core
/// term resolved from `e`.
pub fn bound(e: &Expr) -> u64 {
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::Type(_)
        | ExprKind::Hole
        // `services` and `implied` have replaced them.
        | ExprKind::Provide(_)
        | ExprKind::Short(_)
        | ExprKind::Str(_)
        | ExprKind::Own
        | ExprKind::Auto
        | ExprKind::LeftOut
        | ExprKind::Global(_)
        | ExprKind::Float(_) => 1,
        // Each field access of `x.f.g` is one more level.
        ExprKind::Name(path) => 1 + path.bytes().filter(|b| *b == b'.').count() as u64,
        ExprKind::Field { scrut, .. } => bound(scrut).saturating_add(1),
        // Only where it is an error.
        ExprKind::Try { value, .. } => bound(value).saturating_add(1),
        ExprKind::Continue { args, .. } => args.iter().map(bound).max().unwrap_or(0).saturating_add(1),
        ExprKind::Break { value } => bound(value).saturating_add(1),
        ExprKind::Loop { vars, ret, ends, body } => {
            // The kernel nests the variables like parameters: the i-th type is in scope
            // of i binders and the body of all of them.
            let n = vars.len() as u64;
            let mut depth = bound(ret).max(bound(body).max(ends.measure().map_or(0, bound)).saturating_add(n));
            for (i, v) in vars.iter().enumerate() {
                depth = depth
                    .max(bound(&v.ty).saturating_add(i as u64))
                    .max(bound(&v.init));
            }
            depth.saturating_add(1)
        }
        ExprKind::Call { callee, groups } => {
            // `f(a)(b, c)` is `App(App(App(f, a), b), c)`: the callee sits under one `App`
            // per argument, and the j-th argument (from 0) under `total - j` of them.
            let total: u64 = groups.iter().map(|g| g.args.len() as u64).sum();
            let mut depth = bound(callee).saturating_add(total);
            for (j, arg) in groups.iter().flat_map(|g| &g.args).enumerate() {
                depth = depth.max(bound(arg).saturating_add(total - j as u64));
            }
            depth
        }
        ExprKind::Binary { operands, .. } => {
            // The i-th operand sits under at most `2 * (n - i)` nodes, and `a != b` under one more.
            let n = operands.len() as u64 + 1;
            operands
                .iter()
                .enumerate()
                .map(|(i, o)| bound(o).saturating_add(2 * (n - i as u64)))
                .max()
                .unwrap_or(1)
        }
        // `a && b && c` is `match a { true => match b { .. }, .. }`: the i-th operand sits
        // under `i + 1` matches (the last under one less). The kernel fills in the types.
        ExprKind::Logic { operands, .. } => {
            operands.iter().enumerate().map(|(i, o)| bound(o).saturating_add(i as u64 + 1)).max().unwrap_or(1)
        }
        ExprKind::Not { operand, .. } => bound(operand).saturating_add(1),
        // `Eq(Bool, e, true)`.
        ExprKind::Condition(e) | ExprKind::Holds(e) | ExprKind::List(e) => bound(e).saturating_add(1),
        // `f(T, n, a, i, auto, auto)`: the arguments of the type are found by the kernel.
        ExprKind::At { base, index } => bound(base).max(bound(index)).saturating_add(BY_TYPE),
        // Each part is added to the ones before it.
        ExprKind::Text(parts) => {
            let n = parts.len() as u64;
            parts.iter().enumerate().map(|(i, p)| bound(p).saturating_add(BY_TYPE * (n - i as u64))).max().unwrap_or(1)
        }
        ExprKind::Rename { body, .. } => bound(body),
        // `-a` is `App(App(i64.sub, 0), a)`.
        ExprKind::Neg { operand, .. } => bound(operand).saturating_add(2),
        ExprKind::Pi { dom, cod, .. } => bound(dom).max(bound(cod)).saturating_add(1),
        ExprKind::Lam { params, body, .. } => {
            // One `Lam` per parameter; the i-th parameter's type is a child of the i-th.
            let mut depth = bound(body).saturating_add(params.len() as u64);
            for (i, p) in params.iter().enumerate() {
                depth = depth.max(bound(&p.ty).saturating_add(i as u64 + 1));
            }
            depth
        }
        ExprKind::Block(b) => block(b),
        ExprKind::Match(m) => {
            let mut depth = bound(&m.scrut);
            if let Some(r) = &m.returns {
                depth = depth.max(bound(r));
            }
            for arm in &m.arms {
                // The kernel builds `D.c(args, x1, .., xk)` and binds every field and
                // `with h`, so an arm's width counts as depth.
                let binders = arm.binders.len() as u64 + u64::from(m.with_name.is_some());
                depth = depth.max(bound(&arm.body).saturating_add(binders));
            }
            depth.saturating_add(1)
        }
        ExprKind::If {
            cond, then_, else_, ..
        } => bound(cond)
            .max(bound(then_))
            .max(bound(else_))
            .saturating_add(1),
    }
}

fn block(b: &Block) -> u64 {
    // One `Let` per statement; the i-th statement's value and type are children of the
    // i-th `Let`, and the tail is under all of them.
    let mut depth = 0u64;
    let mut lets = 0u64;
    for s in &b.stmts {
        let mut one = |inner: u64| {
            lets += 1;
            depth = depth.max(inner.saturating_add(lets));
        };
        match s {
            Stmt::Let { ty, val, .. } => one(bound(val).max(ty.as_ref().map_or(0, bound))),
            Stmt::Expr { expr, .. } | Stmt::Spawn { call: expr, .. } => one(bound(expr)),
            Stmt::Par { branches, .. } => {
                for b in branches {
                    one(bound(&b.val).max(b.ty.as_ref().map_or(0, bound)));
                }
            }
        }
    }
    depth.max(bound(&b.tail).saturating_add(lets))
}
