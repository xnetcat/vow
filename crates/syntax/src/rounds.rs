//! `for i in lo..hi { .. }` and `for x in v { .. }` (docs/LANGUAGE.md 6.6): a `loop` whose variable
//! counts, with its bounds as a condition, so that `auto` knows them in the body. Names with `%`
//! cannot occur in a program and [`Spent`] numbers them, so nothing that the body declares hides what is written here.

use crate::ast::*;
use crate::codes;
use crate::implied;
use crate::par;
use crate::parser::nothing;
use crate::patterns::Spent;
use crate::short::{is_simple, outside};
use vow_core::builtins::{EACH, I64, LENGTH, UNIT};
use vow_core::{Diag, Mult, Span};

/// The number of the round, in the body and what follows it.
const AT: &str = "at";
/// The counter of a loop whose numbers have no name.
const ROUND: &str = "round";
/// The bounds, where they are computed once before the loop.
const FROM: &str = "from";
const TO: &str = "to";
/// The value of the body, before it is known whether another round follows.
const NEXT: &str = "next";

/// Whether `n` is a name for the number of the round.
pub fn is_round(n: &str) -> bool {
    n.strip_prefix("%%").and_then(|n| n.strip_prefix(AT)).is_some_and(|n| n.starts_with('%'))
}

fn expr(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

fn name(n: &str, span: Span) -> Expr {
    expr(ExprKind::Name(n.to_string()), span)
}

fn ident(n: &str, span: Span) -> Ident {
    Ident { name: n.to_string(), span }
}

fn binary(op: BinOp, a: Expr, b: Expr, span: Span) -> Expr {
    expr(ExprKind::Binary { ops: vec![(op, span)], operands: vec![a, b] }, span)
}

fn block(stmts: Vec<Stmt>, tail: Expr, span: Span) -> Expr {
    expr(ExprKind::Block(Block { stmts, tail: Box::new(tail) }), span)
}

struct Rounds<'d> {
    /// Whether a value goes from one round to the next.
    carries: Option<String>,
    /// What [`AT`] and [`NEXT`] are called in this one.
    at: String,
    next: String,
    /// Whether the last number belongs to the range, and what it is.
    last: Option<Expr>,
    diags: &'d mut Vec<Diag>,
}

impl Rounds<'_> {
    /// Makes the end of a round out of every end of the body `e`.
    fn ends(&mut self, e: &mut Expr) {
        let span = e.span;
        match &mut e.kind {
            ExprKind::Block(b) => self.ends(&mut b.tail),
            ExprKind::If { then_, else_, .. } => {
                self.ends(then_);
                self.ends(else_);
            }
            ExprKind::Match(m) => m.arms.iter_mut().for_each(|a| self.ends(&mut a.body)),
            ExprKind::Rename { body, .. } => self.ends(body),
            ExprKind::Short(s) if matches!(**s, Short::Rest { .. }) => {
                if let Short::Rest { cases, .. } = &mut **s {
                    cases.iter_mut().for_each(|c| self.ends(&mut c.body));
                }
            }
            ExprKind::Break { .. } => {}
            ExprKind::Continue { args, names } => {
                let (args, names) = (std::mem::take(args), std::mem::take(names));
                let wanted = usize::from(self.carries.is_some());
                if args.len() > wanted {
                    let what = if self.carries.is_some() { "the next value of the variable after `with`" } else { "no value" };
                    let message = format!("`continue` in a `for` goes on with the next number: expected {what}, found {}", args.len());
                    self.diags.push(Diag::new(codes::FOR_CONTINUE, span, message));
                } else {
                    implied::names_of_continue(&names, self.carries.as_slice(), self.diags);
                }
                let value = args.into_iter().next().unwrap_or_else(|| nothing(span));
                *e = self.next(value, span);
            }
            _ => {
                let value = std::mem::replace(e, expr(ExprKind::Hole, span));
                *e = self.next(value, span);
            }
        }
    }

    /// The end of a round whose body gives `value`.
    fn next(&self, value: Expr, span: Span) -> Expr {
        let next = binary(BinOp::Add, name(&self.at, span), expr(ExprKind::Int(1), span), span);
        let unit = matches!(&value.kind, ExprKind::Name(_)) && value.span.start == value.span.end;
        let mut stmts = Vec::new();
        let mut args = vec![next];
        let mut last = nothing(span);
        match (self.carries.is_some(), &self.last) {
            (true, None) => args.push(value),
            (true, Some(_)) => {
                stmts.push(Stmt::Let { ghost: false, name: ident(&self.next, value.span), ty: None, val: value, span });
                args.push(name(&self.next, span));
                last = name(&self.next, span);
            }
            (false, _) if unit => {}
            (false, _) => stmts.push(Stmt::Expr { span: value.span, expr: value }),
        }
        let mut end = expr(ExprKind::Continue { args, names: Vec::new() }, span);
        if let Some(to) = &self.last {
            // `i + 1` may not exist after the last number.
            let last = expr(ExprKind::Break { value: Box::new(last) }, span);
            let cond = Box::new(binary(BinOp::Lt, name(&self.at, span), to.clone(), span));
            end = expr(ExprKind::If { cond, with_name: None, then_: Box::new(end), else_: Box::new(last) }, span);
        }
        if stmts.is_empty() {
            return end;
        }
        block(stmts, end, span)
    }
}

/// Whether the bound `e` gets a name before the loop.
pub fn is_computed(e: &Expr, carried: Option<&LoopVar>, local: &dyn Fn(&str) -> bool, global: &dyn Fn(&str) -> bool) -> bool {
    // A part of what the first value of the variable after `with` takes is gone when the loop starts.
    let taken = match (&e.kind, carried) {
        (ExprKind::Name(path), Some(c)) => {
            path.split_once('.').is_some_and(|(x, _)| local(x) && !global(path) && par::mention(&c.init, &[x], global).is_some())
        }
        _ => false,
    };
    taken || !is_simple(e)
}

/// The loop that `f` at `span` stands for. `local`, `global` and `constant` say what a name is around it, and what `f`
/// goes over has no short forms left.
pub fn written_out(
    f: For,
    span: Span,
    spent: &mut Spent,
    local: &dyn Fn(&str) -> bool,
    global: &dyn Fn(&str) -> bool,
    constant: &dyn Fn(&str) -> Option<String>,
    diags: &mut Vec<Diag>,
) -> Expr {
    let For { mut var, over, carried, conditions, body } = f;
    let at = var.span;
    // What is written before the `{` means what it does there, whatever the loop and its body call their variables.
    let mut names = Vec::new();
    let mut before = Vec::new();
    let mut once = |mut e: Expr, like: &str, spent: &mut Spent| {
        if !is_computed(&e, carried.as_ref(), local, global) {
            outside(&mut e, &mut names, spent, local, global, constant);
            return e;
        }
        let of = e.span;
        let ty = Some(expr(ExprKind::Global(I64), of));
        let like = spent.invented(like);
        before.push(Stmt::Let { ghost: false, name: ident(&like, of), ty, val: e, span: of });
        name(&like, of)
    };
    let number = spent.invented(AT);
    let (counter, from, to, closed, element) = match over {
        Over::Range { lo, hi, closed } => {
            if var.name == "_" {
                var.name = spent.invented(ROUND);
            }
            let from = once(lo, FROM, spent);
            (var, from, once(hi, TO, spent), closed, None)
        }
        Over::Each(mut of) => {
            if !matches!(of.kind, ExprKind::Name(_) | ExprKind::At { .. } | ExprKind::Field { .. } | ExprKind::Str(_)) {
                diags.push(
                    Diag::new(
                        codes::FOR_OVER,
                        of.span,
                        "`for x in v` looks at the elements of `v`: expected a variable or a part of one, found a new value",
                    )
                    .note("hint: give it a name with a `let` before the loop, and an owner after it"),
                );
            }
            let callee = Box::new(expr(ExprKind::Global(LENGTH), of.span));
            let groups = vec![ArgGroup::new(vec![of.clone()], of.span)];
            let length = expr(ExprKind::Call { callee, groups }, of.span);
            let to = once(length, TO, spent);
            outside(&mut of, &mut names, spent, local, global, constant);
            let index = Box::new(name(&number, of.span));
            let element = expr(ExprKind::At { base: Box::new(of), index }, at);
            (ident(&spent.invented(ROUND), at), expr(ExprKind::Int(0), at), to, false, Some((var, element)))
        }
    };
    let mut seen = vec![&counter.name];
    for v in carried.iter().chain(&conditions).filter(|v| v.name.name != "_") {
        if seen.contains(&&v.name.name) {
            let message = format!("two variables of one `for`: expected different names, found `{}` twice", v.name.name);
            diags.push(Diag::new(codes::DUPLICATE_BINDER, v.name.span, message));
        }
        seen.push(&v.name.name);
    }
    let mut body = body;
    let carries = carried.as_ref().map(|c| c.name.name.clone());
    Rounds { carries, at: number.clone(), next: spent.invented(NEXT), last: closed.then(|| to.clone()), diags }.ends(&mut body);
    if let Some((x, element)) = element {
        let of = body.span;
        let arm = Arm { ctor: ident(EACH, x.span), binders: vec![x], body, span: of };
        let m = Match { lent: true, scrut: element, as_name: None, with_name: None, returns: None, arms: vec![arm] };
        body = expr(ExprKind::Match(Box::new(m)), of);
    }
    let of = body.span;
    let number = vec![(ident(&number, at), counter.name.clone())];
    let round = expr(ExprKind::Rename { names: number, body: Box::new(body) }, of);
    let (ret, done) = match &carried {
        Some(c) => (c.ty.clone(), name(&c.name.name, c.name.span)),
        None => (expr(ExprKind::Global(UNIT), at), nothing(at)),
    };
    let more = binary(if closed { BinOp::Le } else { BinOp::Lt }, name(&counter.name, at), to, at);
    let done = expr(ExprKind::Break { value: Box::new(done) }, at);
    let all = expr(ExprKind::If { cond: Box::new(more), with_name: None, then_: Box::new(round), else_: Box::new(done) }, of);
    // This condition is written nowhere, so its place is empty: `vow expand` changes only what is there.
    let nowhere = Span::new(at.file, at.end, at.end);
    let above = binary(BinOp::Le, from.clone(), name(&counter.name, nowhere), nowhere);
    let above = expr(ExprKind::Condition(Box::new(above)), nowhere);
    let bound = LoopVar { mult: Mult::Ghost, name: ident("_", at), ty: above, init: expr(ExprKind::Auto, nowhere), span: at };
    let first = LoopVar { mult: Mult::Many, name: counter, ty: expr(ExprKind::Global(I64), at), init: from, span: at };
    let vars = [first].into_iter().chain(carried).chain([bound]).chain(conditions).collect();
    let whole = expr(ExprKind::Loop { vars, ret: Box::new(ret), ends: crate::ast::Rounds::Unsaid, body: Box::new(all) }, span);
    let whole = if before.is_empty() { whole } else { block(before, whole, span) };
    if names.is_empty() {
        return whole;
    }
    expr(ExprKind::Rename { names, body: Box::new(whole) }, span)
}
