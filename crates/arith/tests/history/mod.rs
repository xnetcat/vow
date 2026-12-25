//! The solver before it learned about products and conditions, as a yardstick for tests.

#[allow(dead_code, clippy::all)]
mod solver;

use crate::common::*;

fn old_expr(e: &Expr) -> Option<solver::Expr> {
    use solver::Expr as O;
    let go = |x: &Expr| old_expr(x).map(Box::new);
    Some(match e {
        Expr::Const(v) => O::Const(*v),
        Expr::Atom(v) => O::Atom(*v),
        Expr::Add(x, y) => O::Add(go(x)?, go(y)?),
        Expr::Sub(x, y) => O::Sub(go(x)?, go(y)?),
        Expr::Mul(x, y) => O::Mul(go(x)?, go(y)?),
        Expr::Div(x, y) => O::Div(go(x)?, go(y)?),
        Expr::Rem(x, y) => O::Rem(go(x)?, go(y)?),
        Expr::And(x, y) => O::And(go(x)?, go(y)?),
        Expr::Or(x, y) => O::Or(go(x)?, go(y)?),
        Expr::Xor(x, y) => O::Xor(go(x)?, go(y)?),
        Expr::Shl(x, y) => O::Shl(go(x)?, go(y)?),
        Expr::ShrU(x, y) => O::ShrU(go(x)?, go(y)?),
        Expr::ShrS(x, y) => O::ShrS(go(x)?, go(y)?),
        Expr::Flag(_) | Expr::If(..) => return None,
    })
}

fn old_fact(f: &Fact) -> Option<solver::Fact> {
    let rel = match f.rel {
        Rel::Eq => solver::Rel::Eq,
        Rel::Lt => solver::Rel::Lt,
        Rel::Le => solver::Rel::Le,
        Rel::Fits(_) => return None,
    };
    Some(solver::Fact { rel, lhs: old_expr(&f.lhs)?, rhs: old_expr(&f.rhs)?, holds: f.holds })
}

/// What the old solver says; facts it has no words for are left out.
pub fn old_proves(w: u32, hyps: &[Fact], goal: &Fact) -> bool {
    let Some(goal) = old_fact(goal) else { return false };
    let hyps: Vec<_> = hyps.iter().filter_map(old_fact).collect();
    solver::prove_width(w, &hyps, &goal)
}
