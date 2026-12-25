//! Precedence, `&&`, `||`, `!` and `!=`: each expression means the same as one written with
//! calls, parentheses and `if`.

mod common;
use common::{errs, last};

/// The printed body of a function whose result is `e`, with integers `a b c d` and truth
/// values `p q r s` in scope.
fn body(ty: &str, e: &str) -> String {
    last(&format!(
        "proc io(x: Bool) -> Bool {{ x }}\nproc t(a: i64, b: i64, c: i64, d: i64, p: Bool, q: Bool, r: Bool, s: Bool) -> {ty} {{ {e} }}"
    ))
}

/// `text` with the numbers of the temporaries `t0`, `t1`, .. removed, and the marks of
/// equations without a name: a negation, whose branches are constants, has none. (Where one
/// is, the variables of the branches count it.) `==` between names is `i64.eq` when the kernel has
/// seen that they are numbers. `%operand` says that a match was written as `&&` or `||`.
fn unnumbered(text: &str) -> String {
    let mut out = String::new();
    for c in text.replace(" with _ |", " |").replace(" with %operand |", " |").replace("(Equal ", "(i64.eq ").chars() {
        if !(c.is_ascii_digit() && (out.ends_with(" t") || out.ends_with("(t"))) {
            out.push(c);
        }
    }
    out
}

fn same(ty: &str, pairs: &[(&str, &str)]) {
    for (e, meaning) in pairs {
        assert_eq!(unnumbered(&body(ty, e)), unnumbered(&body(ty, meaning)), "{e}");
    }
}

#[test]
fn arithmetic_binds_as_usual() {
    same(
        "i64",
        &[
            ("a + b * c", "i64.add(a, i64.mul(b, c))"),
            ("a * b + c", "i64.add(i64.mul(a, b), c)"),
            ("a - b + c", "i64.add(i64.sub(a, b), c)"),
            ("a - b - c", "i64.sub(i64.sub(a, b), c)"),
            ("a - (b - c)", "i64.sub(a, i64.sub(b, c))"),
            ("a * b * c - d * a + b", "i64.add(i64.sub(i64.mul(i64.mul(a, b), c), i64.mul(d, a)), b)"),
            ("(a + b) * c", "i64.mul(i64.add(a, b), c)"),
            ("a * -1 + b", "i64.add(i64.mul(a, -1), b)"),
            ("a - -1", "i64.sub(a, -1)"),
        ],
    );
}

#[test]
fn comparisons_bind_weaker_than_arithmetic() {
    same(
        "Bool",
        &[
            ("a + b * c < d - a", "i64.lt(i64.add(a, i64.mul(b, c)), i64.sub(d, a))"),
            ("a * b >= c", "i64.le(c, i64.mul(a, b))"),
            ("a > b", "i64.lt(b, a)"),
            ("a != b", "if i64.eq(a, b) { false } else { true }"),
            ("a + 1 != b * 2", "if i64.eq(i64.add(a, 1), i64.mul(b, 2)) { false } else { true }"),
        ],
    );
}

#[test]
fn truth_values_bind_weakest() {
    same(
        "Bool",
        &[
            ("p && q", "if p { q } else { false }"),
            ("p || q", "if p { true } else { q }"),
            ("!p", "if p { false } else { true }"),
            ("!!p", "if (if p { false } else { true }) { false } else { true }"),
            ("p && q && r", "if p { if q { r } else { false } } else { false }"),
            ("p || q || r", "if p { true } else { if q { true } else { r } }"),
            ("p || q && r", "if p { true } else { if q { r } else { false } }"),
            ("p && q || r", "if (if p { q } else { false }) { true } else { r }"),
            ("(p || q) && r", "if (if p { true } else { q }) { r } else { false }"),
            ("!p && q", "if (if p { false } else { true }) { q } else { false }"),
            ("!(p && q)", "if (if p { q } else { false }) { false } else { true }"),
            ("a < b && b < c", "if i64.lt(a, b) { i64.lt(b, c) } else { false }"),
            ("a + 1 < b || !(b == c)", "if i64.lt(i64.add(a, 1), b) { true } else { if i64.eq(b, c) { false } else { true } }"),
            ("p && q || r && s", "if (if p { q } else { false }) { true } else { if r { s } else { false } }"),
        ],
    );
}

/// The later operand is evaluated only when it decides, also when it has an effect.
#[test]
fn the_second_operand_is_evaluated_only_when_needed() {
    let printed = body("Bool", "p && io(q)");
    let (test, call) = (printed.find("(match").expect("a branch"), printed.find("(io").expect("the call"));
    assert!(test < call, "the call is inside the branch: {printed}");
    same(
        "Bool",
        &[
            ("p && io(q)", "let t0 = p; let t1 = if t0 { io(q) } else { false }; if t0 { t1 } else { false }"),
            ("p || io(q)", "let t0 = p; let t1 = if t0 { true } else { io(q) }; if t0 { true } else { t1 }"),
            // An effect in the first operand always happens, and before the rest.
            ("io(p) && q", "let t = io(p); if t { q } else { false }"),
        ],
    );
    // In code without effects a call to a `proc` is an error in an operand as elsewhere.
    let d = errs("proc io(x: Bool) -> Bool { x }\nfn t(p: Bool) -> Bool { p && io(p) }");
    assert!(d.iter().any(|d| d.code == "E1010"), "{:?}", d.iter().map(|d| d.code).collect::<Vec<_>>());
}

/// A long chain nests, so it has a limit, and it is reported instead of overflowing the stack
/// that the compiler runs on. (A term near the limit is printed here, which takes more
/// than the stack of a test's thread.)
#[test]
fn long_chains() {
    vow_core::stack::with_big_stack(chains);
}

fn chains() {
    let chain = |n: usize, op: &str| format!("fn t(p: Bool) -> Bool {{ p{} }}", format!(" {op} p").repeat(n));
    for op in ["&&", "||"] {
        last(&chain(3900, op));
        for n in [5000, 100_000] {
            let d = errs(&chain(n, op));
            assert_eq!(d.len(), 1);
        }
    }
    for n in [10usize, 100_000] {
        let src = format!("fn t(p: Bool) -> Bool {{ {}p }}", "!".repeat(n));
        if n < 100 {
            last(&src);
        } else {
            assert_eq!(errs(&src).len(), 1);
        }
    }
}
