//! The names that the front end invents have a `%`, so no name of a program is one of them. They must also
//! differ from each other: hoisting moves a `let` out of the expression it was made in, and a name that is there
//! already would then mean another value. [`Spent`](crate::patterns::Spent) numbers those of a declaration. This
//! pass looks at the finished body and stops the compiler where one of them hides another of the same name,
//! whoever made it, because the program would be another one than the source says.

use std::collections::HashSet;

use crate::ast::*;
use crate::walk::{self, Pass};
use vow_core::Span;

#[derive(Default)]
struct Unique {
    scope: Vec<Option<String>>,
    seen: HashSet<String>,
    twice: Option<(String, Span)>,
}

impl Pass for Unique {
    fn expr(&mut self, e: &mut Expr) {
        walk::parts(self, e);
    }

    fn bind(&mut self, id: &mut Ident) {
        let invented = id.name.starts_with('%').then(|| id.name.clone());
        if let Some(n) = &invented {
            if !self.seen.insert(n.clone()) && self.twice.is_none() {
                self.twice = Some((n.clone(), id.span));
            }
        }
        self.scope.push(invented);
    }

    fn mark(&self) -> usize {
        self.scope.len()
    }

    fn leave(&mut self, mark: usize) {
        for n in self.scope.drain(mark..).flatten() {
            self.seen.remove(&n);
        }
    }
}

/// The first invented name in `e` that hides another one, and where.
fn hidden(e: &mut Expr) -> Option<(String, Span)> {
    let mut u = Unique::default();
    u.expr(e);
    u.twice
}

/// Panics when two invented variables of `body`, one in scope of the other, have the same name.
pub fn check(body: &mut Expr) {
    if let Some((name, at)) = hidden(body) {
        panic!("a bug in vow: two variables that the compiler made at byte {} of file {} are both called `{name}`", at.start, at.file);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn let_(name: &str, tail: Expr) -> Expr {
        let name = Ident { name: name.into(), span: Span::NONE };
        let val = Expr { kind: ExprKind::Int(1), span: Span::NONE };
        let first = Stmt::Let { ghost: false, name, ty: None, val, span: Span::NONE };
        Expr { kind: ExprKind::Block(Block { stmts: vec![first], tail: Box::new(tail) }), span: Span::NONE }
    }

    fn end() -> Expr {
        Expr { kind: ExprKind::Int(0), span: Span::NONE }
    }

    #[test]
    fn an_invented_name_hides_no_other() {
        assert!(hidden(&mut let_("%a%1", let_("%a%2", end()))).is_none());
        assert!(hidden(&mut let_("a", let_("a", end()))).is_none(), "the program may do that");
        assert_eq!(hidden(&mut let_("%a%1", let_("b", let_("%a%1", end())))).map(|t| t.0).as_deref(), Some("%a%1"));
        let operands = vec![let_("%a%1", end()), let_("%a%1", end())];
        let mut beside = Expr { kind: ExprKind::Text(operands), span: Span::NONE };
        assert!(hidden(&mut beside).is_none(), "neither is in scope of the other");
    }
}
