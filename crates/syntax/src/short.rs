//! Forms that stand for others (docs/LANGUAGE.md 3.7): what each is in full. The parser keeps them as
//! [`Short`], and [`crate::implied`], which knows the names in scope, calls this. Names with `%`
//! cannot occur in a program, so a variable made here is never one of a program.

use crate::ast::*;
use crate::codes;
use crate::walk::{self, Pass};
use vow_core::builtins::{WITH, WITH_FIELD};
use vow_core::{Diag, Span};

/// The value before an `in`, when it is not a name or a number.
pub const TESTED: &str = "%tested";
/// New values of a `with` that are computed before it.
const NEW: &str = "%new_";

fn name(n: &str, span: Span) -> Expr {
    Expr { kind: ExprKind::Name(n.to_string()), span }
}

/// A variable or a number: to have it twice computes nothing twice.
pub fn is_simple(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Name(_) | ExprKind::Int(_))
}

/// `value` with a name for `rest`, which can mention it more than once.
fn named(value: Expr, like: &str, span: Span, rest: impl FnOnce(&Expr) -> Expr) -> Expr {
    if is_simple(&value) {
        return rest(&value);
    }
    let of = value.span;
    let tail = Box::new(rest(&name(like, of)));
    let first = Stmt::Let { ghost: false, name: Ident { name: like.to_string(), span: of }, ty: None, val: value, span: of };
    Expr { kind: ExprKind::Block(Block { stmts: vec![first], tail }), span }
}

/// Whether `a == b` is a comparison of numbers whatever the types of names are.
pub fn is_number(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Neg { .. } => true,
        ExprKind::Binary { ops, .. } => ops.iter().all(|(op, _)| op.level() != Level::Comparison),
        _ => false,
    }
}

fn compare(op: BinOp, at: Span, a: Expr, b: Expr, span: Span) -> Expr {
    Expr { kind: ExprKind::Binary { ops: vec![(op, at)], operands: vec![a, b] }, span }
}

/// `value in within` at `span`, whose `in` is at `at`: comparisons joined by `&&` or `||`.
pub fn is_in(value: Expr, at: Span, within: Within, span: Span, diags: &mut Vec<Diag>) -> Expr {
    match within {
        Within::Range { lo, hi, closed } => {
            if let (ExprKind::Int(a), ExprKind::Int(b)) = (&lo.kind, &hi.kind) {
                if a > b || (a == b && !closed) {
                    let dots = if closed { "..=" } else { ".." };
                    let message = format!("no number is in this range: expected a first number below the last, found `{a}{dots}{b}`");
                    let d = Diag::new(codes::EMPTY_SET, lo.span.to(hi.span), message);
                    diags.push(if a == b { d.note("hint: `..=` includes the last number") } else { d });
                }
            }
            let below = if closed { BinOp::Le } else { BinOp::Lt };
            named(value, TESTED, span, |x| {
                let operands = vec![compare(BinOp::Le, at, lo, x.clone(), span), compare(below, at, x.clone(), hi, span)];
                Expr { kind: ExprKind::Logic { and: true, ops: vec![at], operands }, span }
            })
        }
        Within::Bytes(bytes, set) => {
            if bytes.is_empty() {
                diags.push(Diag::new(codes::EMPTY_SET, set, "no byte is in this string: expected at least one, found none"));
            }
            if let Some(b) = bytes.iter().find(|b| **b > 127) {
                diags.push(
                    Diag::new(
                        codes::EMPTY_SET,
                        set,
                        format!("the string after `in` is a set of bytes: expected ASCII characters, found the byte {b}"),
                    )
                    .note("a character outside ASCII has several bytes, and none of them is the character"),
                );
            }
            named(value, TESTED, span, |x| {
                let mut tests: Vec<Expr> = bytes
                    .iter()
                    .map(|b| compare(BinOp::Eq, at, x.clone(), Expr { kind: ExprKind::Int(i64::from(*b)), span: set }, span))
                    .collect();
                match tests.len() {
                    0 => Expr { kind: ExprKind::Bool(false), span },
                    1 => tests.remove(0),
                    n => Expr { kind: ExprKind::Logic { and: false, ops: vec![at; n - 1], operands: tests }, span },
                }
            })
        }
    }
}

/// Puts the fields of the arm that takes `of` apart for its fields `of.f`.
struct Parts<'a> {
    /// The path of the value, and its first word.
    of: &'a str,
    first: &'a str,
    /// Of each name bound around the place, whether it hides `first`.
    hidden: Vec<bool>,
    /// The fields that were found.
    fields: Vec<Ident>,
    global: &'a dyn Fn(&str) -> bool,
}

impl Pass for Parts<'_> {
    fn expr(&mut self, e: &mut Expr) {
        let ExprKind::Name(path) = &mut e.kind else { return walk::parts(self, e) };
        let Some(rest) = path.strip_prefix(self.of).and_then(|r| r.strip_prefix('.')) else { return };
        if self.hidden.contains(&true) || (self.global)(path) {
            return;
        }
        let field = rest.split('.').next().unwrap_or(rest);
        if !self.fields.iter().any(|f| f.name == field) {
            self.fields.push(Ident { name: field.to_string(), span: e.span });
        }
        *path = format!("{WITH_FIELD}{rest}");
    }

    fn bind(&mut self, id: &mut Ident) {
        self.hidden.push(id.name == self.first);
    }

    fn mark(&self) -> usize {
        self.hidden.len()
    }

    fn leave(&mut self, mark: usize) {
        self.hidden.truncate(mark);
    }
}

/// Whether `b` is a `with` and what is computed before it, which `with` makes: its variables have
/// names that nothing else has, so they may as well stand before the statement around it.
pub fn is_before(b: &Block) -> bool {
    b.stmts.first().is_some_and(|s| matches!(s, Stmt::Let { name, .. } if name.name.starts_with(NEW)))
}

/// Finds a `?` that leaves the function around an expression.
struct Leaves(bool);

impl Pass for Leaves {
    fn expr(&mut self, e: &mut Expr) {
        match e.kind {
            ExprKind::Try { .. } => self.0 = true,
            ExprKind::Lam { .. } => {}
            _ => walk::parts(self, e),
        }
    }

    fn bind(&mut self, _: &mut Ident) {}

    fn mark(&self) -> usize {
        0
    }

    fn leave(&mut self, _: usize) {}
}

/// `value with { fields }`: a match that takes the value apart and puts it together again. `x.f` in
/// a new value is the field of that match, so an owned `x` is taken apart once. The kernel, which
/// knows the type, writes the arm out.
pub fn with(value: Expr, mut fields: Vec<(Ident, Expr)>, span: Span, local: &dyn Fn(&str) -> bool, global: &dyn Fn(&str) -> bool) -> Expr {
    let first = |path: &str| path.split('.').next().unwrap_or(path).to_string();
    let of = match &value.kind {
        ExprKind::Name(path) if local(&first(path)) => path.clone(),
        // No path starts with this.
        _ => String::from("%"),
    };
    let first = first(&of);
    let mut before = Vec::new();
    let mut binders: Vec<Ident> = Vec::new();
    let mut named: Vec<Ident> = Vec::new();
    let mut args = Vec::new();
    // A `?` cannot leave the function out of the match, so all up to the last one comes before it.
    let last = fields.iter_mut().rposition(|(_, e)| {
        let mut leaves = Leaves(false);
        leaves.expr(e);
        leaves.0
    });
    for (i, (field, mut new)) in fields.into_iter().enumerate() {
        if last.is_some_and(|last| i <= last) {
            let at = new.span;
            let name = Ident { name: format!("{NEW}{}%{}", field.name, at.start), span: at };
            before.push(Stmt::Let { ghost: false, name: name.clone(), ty: None, val: new, span: at });
            new = Expr { kind: ExprKind::Name(name.name), span: at };
        } else {
            let mut parts = Parts { of: &of, first: &first, hidden: Vec::new(), fields: Vec::new(), global };
            parts.expr(&mut new);
            named.extend(parts.fields);
        }
        binders.push(field);
        args.push(new);
    }
    for f in named {
        if !binders.iter().any(|b| b.name == f.name) {
            binders.push(f);
        }
    }
    let binders = binders.into_iter().map(|b| Ident { name: format!("{WITH_FIELD}{}", b.name), span: b.span }).collect();
    let end = Span::new(span.file, span.end.saturating_sub(1), span.end);
    let kind = ExprKind::Call { callee: Box::new(Expr { kind: ExprKind::Global(WITH), span: end }), groups: vec![ArgGroup { args, span }] };
    let body = Expr { kind, span };
    let arm = Arm { ctor: Ident { name: WITH.into(), span }, binders, body, span };
    let m = Match { lent: false, scrut: value, as_name: None, with_name: None, returns: None, arms: vec![arm] };
    let tail = Expr { kind: ExprKind::Match(Box::new(m)), span };
    if before.is_empty() {
        return tail;
    }
    Expr { kind: ExprKind::Block(Block { stmts: before, tail: Box::new(tail) }), span }
}
