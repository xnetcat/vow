//! The `for` that a counting `loop` is, and the `with` that a call of a constructor is, for `vow fmt --light` (docs/LANGUAGE.md
//! 3.7 and 6.6). What is found here is a proposal: whoever makes the change compares the programs, so only the shape is looked
//! at, and only as far as it keeps proposals rare that cannot be the same.

use crate::ast::*;
use crate::long;
use crate::notes::Notes;
use vow_core::builtins::{BOOL, I64, SPECIAL_EQ, UNIT};
use vow_core::rewrite::{Change, Piece};
use vow_core::{Mult, Span};

/// The value `Unit.unit`.
const NOTHING: &str = "Unit.unit";

fn is_name(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Name(n) if n == name)
}

/// `e`, or the last expression of the block without statements that `e` is.
fn alone(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::Block(b) if b.stmts.is_empty() => alone(&b.tail),
        _ => e,
    }
}

/// The condition `c` that the type `ty` of a ghost variable says: `c` itself after `where`, or `Eq(Bool, c, true)`.
fn condition(ty: &Expr) -> Option<&Expr> {
    match &ty.kind {
        ExprKind::Condition(c) | ExprKind::Holds(c) => Some(c),
        ExprKind::Call { callee, groups } if is_name(callee, SPECIAL_EQ) => match groups.as_slice() {
            [ArgGroup { args, .. }] => match args.as_slice() {
                [b, c, t] if is_name(b, BOOL) && matches!(t.kind, ExprKind::Bool(true)) => Some(c),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// `a op b`.
fn compares(e: &Expr, wanted: BinOp) -> Option<(&Expr, &Expr)> {
    match &e.kind {
        ExprKind::Binary { ops, operands } => match (ops.as_slice(), operands.as_slice()) {
            ([(op, _)], [a, b]) if *op == wanted => Some((a, b)),
            _ => None,
        },
        _ => None,
    }
}

/// `loop (i: i64 = lo, s: T = init) -> T where lo <= i, .. { if i < hi { .. } else { break(s) } }` at `span`, every round of
/// which ends with `continue(i + 1, value)` or `break`, as `for i in lo..hi with s: T = init where .. { .. }`.
pub fn rounds(notes: &Notes, vars: &[LoopVar], ret: &Expr, body: &Expr, span: Span) -> Option<Change> {
    let (count, others) = vars.split_first()?;
    let (carried, facts) = match others.split_first()? {
        (s, facts) if s.mult != Mult::Ghost => (Some(s), facts),
        _ => (None, others),
    };
    let i = count.name.name.as_str();
    let is_fact = |v: &LoopVar| v.mult == Mult::Ghost && matches!(v.init.kind, ExprKind::Auto) && condition(&v.ty).is_some();
    if count.mult != Mult::Many || !is_name(&count.ty, I64) || !facts.iter().all(is_fact) {
        return None;
    }
    let (first, facts) = facts.split_first()?;
    let (lo, counter) = compares(condition(&first.ty)?, BinOp::Le)?;
    if !is_name(counter, i) || notes.of(lo.span) != notes.of(count.init.span) {
        return None;
    }
    let ExprKind::If { cond, with_name: None, then_, else_ } = &alone(body).kind else { return None };
    let (counter, hi) = compares(cond, BinOp::Lt)?;
    let ExprKind::Break { value: last } = &alone(else_).kind else { return None };
    if !is_name(counter, i) || !matches!(then_.kind, ExprKind::Block(_)) {
        return None;
    }
    match carried {
        Some(s) if is_name(last, &s.name.name) && notes.of(ret.span) == notes.of(s.ty.span) => {}
        None if is_name(ret, UNIT) && is_name(last, NOTHING) => {}
        _ => return None,
    }

    let (file, block, mut change) = (span.file, then_.span, Change::default());
    let mut head = vec![Piece::from(format!("for {i} in ").as_str()), Piece::Source(count.init.span), "..".into(), Piece::Source(hi.span)];
    if let Some(s) = carried {
        head.extend([
            format!(" with {}: ", s.name.name).as_str().into(),
            Piece::Source(s.ty.span),
            " = ".into(),
            Piece::Source(s.init.span),
        ]);
    }
    let facts: Vec<_> = facts.iter().map(|v| (&v.name, &v.ty, v.span)).collect();
    head.extend(notes.wheres(&facts, |n| notes.is_used(n, span)));
    head.push(" ".into());
    change.replace(span.start, block.start, file, head).replace(block.end, span.end, file, vec![]);

    let mut ends = Vec::new();
    long::ends(then_, long::End::Arm, &mut ends);
    let mut seen: Vec<Span> = Vec::new();
    for (e, at) in ends {
        if seen.contains(&e.span) {
            continue;
        }
        seen.push(e.span);
        match &e.kind {
            ExprKind::Break { value } if carried.is_none() && is_name(value, NOTHING) => {
                change.replace(value.span.start, value.span.end, file, vec![]);
            }
            ExprKind::Break { .. } if carried.is_some() => {}
            ExprKind::Continue { args, .. } => {
                let (next, args) = args.split_first()?;
                let (value, proofs) = match carried {
                    Some(_) => args.split_first().map(|(v, p)| (Some(v), p))?,
                    None => (None, args),
                };
                let is_next = matches!(&next.kind, ExprKind::Binary { ops, operands } if matches!((ops.as_slice(), operands.as_slice()),
                    ([(BinOp::Add, _)], [n, one]) if is_name(n, i) && matches!(one.kind, ExprKind::Int(1))));
                if !is_next || !proofs.iter().all(|p| matches!(p.kind, ExprKind::Auto)) {
                    return None;
                }
                match value {
                    Some(v) => change.replace(e.span.start, v.span.start, file, vec![]).replace(v.span.end, e.span.end, file, vec![]),
                    None => {
                        let nothing = if at == long::End::Block { "" } else { "{}" };
                        change.replace(e.span.start, e.span.end, file, vec![nothing.into()])
                    }
                };
            }
            _ => return None,
        }
    }
    Some(change)
}

/// The call at `span` of the constructor with the fields `names`, of which the first `skipped` are types that follow from the
/// others: `P.p(p.x, e)` as `p with { y = e }`. `local` says whether a name is a variable.
pub fn with(notes: &Notes, args: &[Expr], names: &[String], skipped: usize, span: Span, local: &dyn Fn(&str) -> bool) -> Option<Change> {
    let fields: Vec<(&String, &Expr)> = names.iter().zip(args).skip(skipped).collect();
    let proofs = fields.iter().rev().take_while(|(_, a)| matches!(a.kind, ExprKind::Auto)).count();
    let fields = &fields[..fields.len() - proofs];
    // The value whose field `name` the argument is.
    let whole = |name: &str, a: &Expr| {
        let ExprKind::Name(path) = &a.kind else { return None };
        let of = path.strip_suffix(name)?.strip_suffix('.')?;
        (notes.of(a.span) == path && of.split('.').next().is_some_and(local)).then(|| of.to_string())
    };
    let old = fields.iter().find_map(|(n, a)| whole(n, a))?;
    let changed: Vec<_> = fields.iter().filter(|(n, a)| whole(n, a).as_ref() != Some(&old)).collect();
    if changed.is_empty() || changed.iter().any(|(n, a)| *n == "_" || a.span.start >= a.span.end) {
        return None;
    }
    let mut new = vec![Piece::from(format!("{old} with {{ ").as_str())];
    for (k, (name, a)) in changed.into_iter().enumerate() {
        new.extend([format!("{}{name} = ", if k > 0 { ", " } else { "" }).as_str().into(), Piece::Source(a.span)]);
    }
    new.push(" }".into());
    let mut change = Change::default();
    change.replace(span.start, span.end, span.file, new);
    Some(change)
}
