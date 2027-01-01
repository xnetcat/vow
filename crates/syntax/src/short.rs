//! Forms that stand for others (docs/LANGUAGE.md 3.7): what each is in full. The parser keeps them as
//! [`Short`], and [`crate::implied`], which knows the names in scope, calls this. Names with `%`
//! cannot occur in a program, so a variable made here is never one of a program; [`Spent`] numbers them, so it is
//! never another one made for the same declaration.

use crate::ast::*;
use crate::codes;
use crate::patterns::Spent;
use crate::walk::{self, Pass};
use vow_core::builtins::{WITH, WITH_FIELD};
use vow_core::{Diag, Span};

/// The value before an `in`, when it is not a name or a number.
pub const TESTED: &str = "tested";
/// New values of a `with` that are computed before it, and the value itself.
const NEW: &str = "new_";
/// A variable from around a form, where another one in it may have its name.
const OUTSIDE: &str = "of_";

fn name(n: &str, span: Span) -> Expr {
    Expr { kind: ExprKind::Name(n.to_string()), span }
}

/// A variable or a number: to have it twice computes nothing twice.
pub fn is_simple(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Name(_) | ExprKind::Int(_))
}

/// `value` with the name [`TESTED`] for `rest`, which can mention it more than once.
fn tested(value: Expr, span: Span, spent: &mut Spent, rest: impl FnOnce(&Expr) -> Expr) -> Expr {
    if is_simple(&value) {
        return rest(&value);
    }
    let of = value.span;
    let like = spent.invented(TESTED);
    let tail = Box::new(rest(&name(&like, of)));
    let first = Stmt::Let { ghost: false, name: Ident { name: like, span: of }, ty: None, val: value, span: of };
    Expr { kind: ExprKind::Block(Block { stmts: vec![first], tail }), span }
}

/// Whether `a == b` is a comparison of numbers whatever the types of names are: `a + b` is one of them only if `a` or `b`
/// can be nothing else.
pub fn is_number(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Neg { .. } => true,
        ExprKind::Binary { operands, .. } => is_arithmetic(e) && operands.iter().any(is_number),
        _ => false,
    }
}

/// Whether `e` is a sum, a difference or a product, or a number.
pub fn is_arithmetic(e: &Expr) -> bool {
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
pub fn is_in(value: Expr, at: Span, within: Within, span: Span, spent: &mut Spent, diags: &mut Vec<Diag>) -> Expr {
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
            tested(value, span, spent, |x| {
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
            tested(value, span, spent, |x| {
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
    /// The number that tells the fields of this `with` from those of one inside of it.
    number: usize,
    global: &'a dyn Fn(&str) -> bool,
}

/// The variable for the field `f` of the `with` with this number.
fn field_name(f: &str, number: usize) -> String {
    format!("{WITH_FIELD}{number}_{f}")
}

impl Pass for Parts<'_> {
    fn expr(&mut self, e: &mut Expr) {
        let ExprKind::Name(path) = &mut e.kind else { return walk::parts(self, e) };
        let Some(rest) = path.strip_prefix(self.of).and_then(|r| r.strip_prefix('.')) else { return };
        if self.hidden.contains(&true) || (self.global)(path) {
            return;
        }
        let (field, inside) = rest.split_once('.').map_or((rest, None), |(f, r)| (f, Some(r)));
        if !self.fields.iter().any(|f| f.name == field) {
            self.fields.push(Ident { name: field.to_string(), span: e.span });
        }
        *path = inside.into_iter().fold(field_name(field, self.number), |f, r| format!("{f}.{r}"));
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

/// Whether the first variable of `b` was invented as `word` or something longer.
pub fn starts_with(b: &Block, word: &str) -> bool {
    let first = b.stmts.first().and_then(|s| if let Stmt::Let { name, .. } = s { name.name.strip_prefix("%%") } else { None });
    first.is_some_and(|n| n.starts_with(word))
}

/// Whether `b` is a `with` and what is computed before it, which `with` makes: its variables have
/// names that nothing else has, so they may as well stand before the statement around it.
pub fn is_before(b: &Block) -> bool {
    starts_with(b, NEW)
}

/// Finds a `?` that leaves the function around an expression.
struct Leaves(bool);

impl Pass for Leaves {
    fn expr(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Try { .. } => self.0 = true,
            ExprKind::Lam { .. } => {}
            // An operation that is written out is the body of a function, too.
            ExprKind::Provide(p) => {
                p.given.iter_mut().for_each(|g| {
                    if let By::Named(_, args) = &mut g.by {
                        args.iter_mut().for_each(|a| self.expr(a))
                    }
                });
                self.expr(&mut p.body);
            }
            _ => walk::parts(self, e),
        }
    }

    fn bind(&mut self, _: &mut Ident) {}

    fn mark(&self) -> usize {
        0
    }

    fn leave(&mut self, _: usize) {}
}

/// Whether [`outside`] made all of these names.
pub fn are_outside(names: &[(Ident, String)]) -> bool {
    names.iter().all(|(n, _)| n.name.strip_prefix("%%").is_some_and(|n| n.starts_with(OUTSIDE)))
}

/// Whether a `?` in `e` leaves the function around it.
pub fn leaves(e: &Expr) -> bool {
    let mut leaves = Leaves(false);
    leaves.expr(&mut e.clone());
    leaves.0
}

/// Gives the variables in an expression names that nothing in a program can hide.
struct Outside<'a> {
    hidden: Vec<String>,
    names: &'a mut Vec<(Ident, String)>,
    spent: &'a mut Spent,
    local: &'a dyn Fn(&str) -> bool,
    global: &'a dyn Fn(&str) -> bool,
    constant: &'a dyn Fn(&str) -> bool,
}

impl Pass for Outside<'_> {
    fn expr(&mut self, e: &mut Expr) {
        let ExprKind::Name(path) = &mut e.kind else { return walk::parts(self, e) };
        let first = path.split('.').next().unwrap_or(path).to_string();
        if first.starts_with('%') || self.hidden.contains(&first) {
            return;
        }
        if !(self.local)(&first) || (path.contains('.') && (self.global)(path)) {
            // A variable of the form may have the name of a constant, too. Behind `%.` it hides none.
            if (self.constant)(path) {
                *path = format!("%.{path}");
            }
            return;
        }
        let new = match self.names.iter().find(|(_, of)| *of == first) {
            Some((n, _)) => n.name.clone(),
            None => {
                let name = self.spent.invented(&format!("{OUTSIDE}{first}"));
                self.names.push((Ident { name: name.clone(), span: e.span }, first.clone()));
                name
            }
        };
        *path = format!("{new}{}", &path[first.len()..]);
    }

    fn bind(&mut self, id: &mut Ident) {
        self.hidden.push(id.name.clone());
    }

    fn mark(&self) -> usize {
        self.hidden.len()
    }

    fn leave(&mut self, mark: usize) {
        self.hidden.truncate(mark);
    }
}

/// `e`, which is written outside of a form and stands in it, where other variables may have its names:
/// each variable in it gets another name, which `names` lists for an [`ExprKind::Rename`] around the form.
/// `local`, `global` and `constant` say what a name is, and there is no [`Short`] in `e`.
pub fn outside(
    e: &mut Expr,
    names: &mut Vec<(Ident, String)>,
    spent: &mut Spent,
    local: &dyn Fn(&str) -> bool,
    global: &dyn Fn(&str) -> bool,
    constant: &dyn Fn(&str) -> bool,
) {
    Outside { hidden: Vec::new(), names, spent, local, global, constant }.expr(e);
}

/// `value with { fields }`: a match that takes the value apart and puts it together again. `x.f` in
/// a new value is the field of that match, so an owned `x` is taken apart once. The kernel, which
/// knows the type, writes the arm out.
pub fn with(
    mut value: Expr,
    fields: Vec<(Ident, Expr)>,
    span: Span,
    spent: &mut Spent,
    local: &dyn Fn(&str) -> bool,
    global: &dyn Fn(&str) -> bool,
) -> Expr {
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
    let last = fields.iter().rposition(|(_, e)| leaves(e));
    // Tells the names of the fields from those of a `with` inside of this one. A place in the file would make
    // another declaration of each one that moves.
    let number = spent.number();
    // It is written before the fields, so it is computed before them, and once.
    if !is_simple(&value) {
        let at = value.span;
        let name = Ident { name: spent.invented(NEW), span: at };
        let var = Expr { kind: ExprKind::Name(name.name.clone()), span: at };
        before.push(Stmt::Let { ghost: false, name, ty: None, val: std::mem::replace(&mut value, var), span: at });
    }
    for (i, (field, mut new)) in fields.into_iter().enumerate() {
        if last.is_some_and(|last| i <= last) {
            let at = new.span;
            let name = Ident { name: spent.invented(&format!("{NEW}{}", field.name)), span: at };
            before.push(Stmt::Let { ghost: false, name: name.clone(), ty: None, val: new, span: at });
            new = Expr { kind: ExprKind::Name(name.name), span: at };
        } else {
            let mut parts = Parts { of: &of, first: &first, hidden: Vec::new(), fields: Vec::new(), number, global };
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
    let binders = binders.into_iter().map(|b| Ident { name: field_name(&b.name, number), span: b.span }).collect();
    let end = Span::new(span.file, span.end.saturating_sub(1), span.end);
    let kind =
        ExprKind::Call { callee: Box::new(Expr { kind: ExprKind::Global(WITH), span: end }), groups: vec![ArgGroup::new(args, span)] };
    let body = Expr { kind, span };
    let arm = Arm { ctor: Ident { name: WITH.into(), span }, binders, body, span };
    let m = Match { lent: false, scrut: value, as_name: None, with_name: None, returns: None, arms: vec![arm] };
    let tail = Expr { kind: ExprKind::Match(Box::new(m)), span };
    if before.is_empty() {
        return tail;
    }
    Expr { kind: ExprKind::Block(Block { stmts: before, tail: Box::new(tail) }), span }
}
