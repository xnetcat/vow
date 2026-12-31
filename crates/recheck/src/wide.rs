//! `5` where a `u64` or an `i128` stands (docs/LANGUAGE.md 5.13): the core term has the constructor of the type with the
//! number in it. A `u64` has its 64 bits, an `i128` the upper 64 of its 128 bits and the lower ones.

use vow_core::{Span, Term, TermRef};

use crate::env::{apps, global, mk, spine};
use crate::read::Expr;

const U64: (&str, &str) = ("u64", "u64.of_bits");
const I128: (&str, &str) = ("i128", "i128.of_words");
/// The two types.
pub(crate) const WIDE: [&str; 2] = [U64.0, I128.0];

/// Whether the text `e` is a number, `5` or `-5`.
pub(crate) fn is_number(e: &Expr) -> bool {
    match e {
        Expr::Int(..) => true,
        Expr::Minus(of) => matches!(**of, Expr::Int(..)),
        _ => false,
    }
}

/// Whether the first end of `e` is a number. In a comparison such an operand has the type of the other one.
pub(crate) fn begins_with_number(e: &Expr) -> bool {
    match e {
        Expr::If { yes, .. } => begins_with_number(yes),
        Expr::Match { arms, .. } => arms.first().is_some_and(|a| begins_with_number(&a.body)),
        Expr::Let { body, .. } => begins_with_number(body),
        _ => is_number(e),
    }
}

/// Of the function `name` for a sum of one of the two types: whether it wraps around, as `u64.add_wraps` does, or ends the program, as
/// `u64.std.Add.add` does, the one of the instance. `interface` and `f` are `Add` and `add`, or those of another operator.
pub(crate) fn wide_sum(name: &str, interface: &str, f: &str) -> Option<bool> {
    WIDE.iter().find_map(|of| {
        let rest = name.strip_prefix(of)?.strip_prefix('.')?;
        if rest.strip_suffix("_wraps") == Some(f) {
            return Some(true);
        }
        (rest.strip_prefix("std.")?.strip_prefix(interface)?.strip_prefix('.')? == f).then_some(false)
    })
}

/// Whether `t` is what the text `n` means: the number itself, or one of these types.
pub(crate) fn is_literal(t: &TermRef, n: i64) -> bool {
    let is = |t: &TermRef, n: i64| matches!(&**t, Term::Int { value, .. } if *value == n);
    if is(t, n) {
        return true;
    }
    let (head, args) = spine(t);
    let Term::Global { name, .. } = &*head else { return false };
    match args.as_slice() {
        [bits] => **name == *U64.1 && n >= 0 && is(bits, n),
        // What is above the 64 bits of a number is its sign, over and over.
        [high, low] => **name == *I128.1 && is(high, if n < 0 { -1 } else { 0 }) && is(low, n),
        _ => false,
    }
}

/// The number `t` as one of the type `of`, when that is one of the two. The others, and what is no literal, stay as they are.
pub(crate) fn literal_of(t: TermRef, of: &str) -> TermRef {
    let Term::Int { value: n, .. } = *t else { return t };
    let int = |value| mk(Term::Int { value, span: Span::NONE });
    if of == U64.0 && n >= 0 {
        apps(global(U64.1), &[int(n)])
    } else if of == I128.0 {
        apps(global(I128.1), &[int(if n < 0 { -1 } else { 0 }), int(n)])
    } else {
        t
    }
}
