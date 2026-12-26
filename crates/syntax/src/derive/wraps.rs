//! The text of an expression of the program inside what is made for it.
//!
//! A condition says something about sums that wrap around, whatever `overflow` says for the file (`docs/LANGUAGE.md` 5.13).
//! Code that tests it for a value from outside must do the same: a sum with a test of its own would let the one who sends the
//! value end the program, and with `overflow prove` it would be an error in code that nobody wrote.

use std::collections::BTreeMap;

use crate::ast::{BinOp, Expr, ExprKind, Ident};
use crate::lexer::{self, Tok};
use crate::walk::{parts, Pass};

use super::Names;

/// What stands in place of the operators `+`, `-` and `*` of an expression, by where they are, and how many `)` come behind
/// the token that ends at a place.
#[derive(Default)]
struct Wraps {
    instead: BTreeMap<u32, &'static str>,
    closes: BTreeMap<u32, usize>,
}

impl Pass for Wraps {
    fn expr(&mut self, e: &mut Expr) {
        match &e.kind {
            ExprKind::Binary { ops, .. } => {
                for (op, span) in ops {
                    let wraps = match op {
                        BinOp::Add => BinOp::AddWraps,
                        BinOp::Sub => BinOp::SubWraps,
                        BinOp::Mul => BinOp::MulWraps,
                        _ => continue,
                    };
                    self.instead.insert(span.start, wraps.text());
                }
            }
            // The same part can be there twice, as `x` is for `a <= x < b`.
            ExprKind::Neg { op_span, .. } if self.instead.insert(op_span.start, "(0 -% ").is_none() => {
                *self.closes.entry(e.span.end).or_default() += 1;
            }
            _ => {}
        }
        parts(self, e);
    }

    fn bind(&mut self, _: &mut Ident) {}

    fn mark(&self) -> usize {
        0
    }

    fn leave(&mut self, _: usize) {}
}

/// `e` as it stands in `src`, with one space where there is any, without comments and with `names` for the variables that have
/// others there. If it is `computed`, its sums, differences and products wrap around. `is_global`: whether the name in front of these
/// tokens is the first part of a global such as `shop.Order`, and so no variable.
pub(super) fn written(src: &str, e: &Expr, names: &Names, computed: bool, is_global: &dyn Fn(&[lexer::Token]) -> bool) -> String {
    let mut wraps = Wraps::default();
    if computed {
        wraps.expr(&mut e.clone());
    }
    let from = e.span.start;
    let text = src.get(from as usize..e.span.end as usize).unwrap_or("");
    let (mut out, mut at, mut after_dot) = (String::new(), 0, false);
    let tokens = lexer::lex(0, text, &mut Vec::new());
    for (k, t) in tokens.iter().enumerate() {
        if t.tok == Tok::Eof {
            break;
        }
        let (start, end) = (t.span.start as usize, t.span.end as usize);
        if at < start && at > 0 {
            out.push(' ');
        }
        match (&t.tok, wraps.instead.get(&(from + t.span.start))) {
            (_, Some(new)) => out += new,
            (Tok::Ident(n), _) if !after_dot && names.contains_key(n) && !is_global(&tokens[k..]) => out += &names[n],
            _ => out += &text[start..end],
        }
        let closes = wraps.closes.get(&(from + t.span.end)).copied().unwrap_or(0);
        out.extend(std::iter::repeat_n(')', closes));
        after_dot = t.tok == Tok::Dot;
        at = end;
    }
    out
}
