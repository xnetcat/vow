//! Printing core terms in the surface syntax of LANGUAGE.md section 3.

use std::collections::{HashMap, HashSet};

use vow_core::builtins::{
    BOOL_FALSE, BOOL_TRUE, F32S_ROUND, F64_ADD, F64_DIV, F64_EQ, F64_LE, F64_LT, F64_MUL, F64_SUB, I64_ADD, I64_EQ, I64_LE, I64_LT,
    I64_MUL, I64_SUB, OVERFLOWING, PROC, REFINED, REFINED_VALUE,
};
use vow_core::{canonical_f64, Arith, Form, Mult, Name, Rounds, Run, Span, Term};

use crate::single::{EXACT, OF};
use crate::term_util::{has_var, spine, walk};

const TOP: u8 = 0; // any expression: arrows, lambdas
const BIN: u8 = 1; // the left of an arrow, and the operands of `||`
const AND: u8 = 2; // the operands of `&&`
const CMP: u8 = 3; // a comparison
const SUM: u8 = 4; // the operands of a comparison, the left of `+` and `-`
const PROD: u8 = 5; // the right of `+` and `-`, the left of `*`
const UN: u8 = 6; // the right of `*`
const POST: u8 = 7; // the head of a call

/// Prints `term` in surface syntax. `names` are the names of the variables in scope,
/// outermost first. Binders that would shadow a name in scope are renamed.
pub fn pretty(term: &Term, names: &[Name]) -> String {
    crate::stack::on_big_stack(|| render(term, names))
}

/// `pretty` on the current thread, for use inside the kernel.
pub(crate) fn render(term: &Term, names: &[Name]) -> String {
    let mut scope = unique_names(names);
    render_in(term, &mut scope)
}

/// Prints `term` as a program can have it where the variables `names` are in scope: the last one of a name has that name, and
/// those that it hides have a number after theirs. Also whether `term` has one of these, or one without a name.
pub(crate) fn written(term: &Term, names: &[Name]) -> (String, bool) {
    let last_first: Vec<Name> = names.iter().rev().cloned().collect();
    let mut scope = unique_names(&last_first);
    scope.reverse();
    let mut hidden = false;
    walk(term, 0, &mut |t, depth| {
        if let Term::Var { idx, .. } = t {
            let level = idx.checked_sub(depth).and_then(|i| names.len().checked_sub(1 + i as usize));
            hidden |= level.is_some_and(|l| scope[l] != *names[l]);
        }
    });
    (render_in(term, &mut scope), hidden)
}

/// Prints `term` in a scope whose names are already distinct (a prefix of
/// [`unique_names`]). The scope is returned unchanged, so a caller printing one term per
/// context entry can extend it as it goes instead of rebuilding it each time.
pub(crate) fn render_in(term: &Term, scope: &mut Vec<String>) -> String {
    let mut out = String::new();
    pp(term, scope, TOP, &mut out);
    out
}

/// The context names made distinct, left to right, so every variable is printable. A
/// name that is already taken gets the smallest unused numeric suffix, exactly as
/// [`fresh`] chooses; each result depends only on the names before it. Linear in the
/// number of names: a taken suffix stays taken, so the search for a base name's next
/// suffix resumes where the last one stopped.
pub(crate) fn unique_names(names: &[Name]) -> Vec<String> {
    let mut out: Vec<String> = Vec::with_capacity(names.len());
    let mut taken: HashSet<String> = HashSet::with_capacity(names.len());
    let mut next_suffix: HashMap<&str, u64> = HashMap::new();
    for n in names {
        let base = base(n);
        let chosen = if taken.contains(base) {
            let i = next_suffix.entry(base).or_insert(1);
            loop {
                let candidate = format!("{base}{i}");
                *i += 1;
                if !taken.contains(candidate.as_str()) {
                    break candidate;
                }
            }
        } else {
            base.to_string()
        };
        taken.insert(chosen.clone());
        out.push(chosen);
    }
    out
}

/// What the printed name of a variable called `name` begins with.
fn base(name: &str) -> &str {
    if name.is_empty() || name == "_" {
        "x"
    } else {
        vow_core::shown::name(name)
    }
}

fn fresh(name: &str, scope: &[String]) -> String {
    let base = base(name);
    if !scope.iter().any(|s| s == base) {
        return base.to_string();
    }
    // Linear in the scope: at most `scope.len()` suffixes can be taken.
    let taken: HashSet<&str> = scope.iter().map(|s| s.as_str()).collect();
    let mut i = 1u64;
    loop {
        let c = format!("{base}{i}");
        if !taken.contains(c.as_str()) {
            return c;
        }
        i += 1;
    }
}

/// The printed name of a binder whose variable has index `idx` in `body`.
fn binder(name: &str, body: &Term, idx: u32, scope: &[String]) -> String {
    if name == "_" && !has_var(body, idx) {
        "_".to_string()
    } else {
        fresh(name, scope)
    }
}

/// The operator that `name` is written as, and how tightly it binds.
fn operator(name: &str) -> Option<(&'static str, u8)> {
    Some(match name {
        I64_ADD => ("+", SUM),
        I64_SUB => ("-", SUM),
        I64_MUL => ("*", PROD),
        I64_EQ => ("==", CMP),
        I64_LT => ("<", CMP),
        I64_LE => ("<=", CMP),
        F64_ADD => ("+.", SUM),
        F64_SUB => ("-.", SUM),
        F64_MUL => ("*.", PROD),
        F64_DIV => ("/.", PROD),
        F64_EQ => ("==.", CMP),
        F64_LT => ("<.", CMP),
        F64_LE => ("<=.", CMP),
        _ => return None,
    })
}

fn signs(op: Arith) -> (&'static str, u8) {
    match op {
        Arith::Add => ("+", SUM),
        Arith::Sub => ("-", SUM),
        Arith::Mul => ("*", PROD),
    }
}

/// `f(a, b)` for a global `f` written as an operator.
fn infix(t: &Term) -> Option<(&'static str, u8, &Term, &Term)> {
    let (Term::Global { name, .. }, args) = spine(t) else { return None };
    let (op, level) = operator(wrapping(name))?;
    match args.as_slice() {
        [(a, _), (b, _), _] if wrapping(name) != &**name => Some((op, level, a, b)),
        [(a, _), (b, _)] => Some((op, level, a, b)),
        _ => None,
    }
}

/// What `name` is without its proof or its test: `i64.add` for `i64.add_exact` and `i64.add_or_stop`.
fn wrapping(name: &str) -> &str {
    OVERFLOWING.iter().find(|o| name == o.exact || name == o.or_stop).map_or(name, |o| o.wraps)
}

/// A match on a `Bool` in the short form it is written in.
enum Logic<'a> {
    And(&'a Term, &'a Term),
    Or(&'a Term, &'a Term),
    Not(&'a Term),
    /// `if c { a } else { b }`, with the name of `with h`.
    If(&'a Term, Option<&'a Name>, &'a Term, &'a Term),
}

/// `t` in its short form, and whether its arms are in scope of a proof without a name, which
/// they do not use.
fn logic(t: &Term) -> Option<(Logic<'_>, bool)> {
    let Term::Match { scrut, eq_name, motive, arms, borrow: false, .. } = t else { return None };
    let (yes, no) = match arms.as_slice() {
        [a, b] if &*a.ctor == "true" && &*b.ctor == "false" => (&*a.body, &*b.body),
        [b, a] if &*a.ctor == "true" && &*b.ctor == "false" => (&*a.body, &*b.body),
        _ => return None,
    };
    if motive.as_ref().is_some_and(|m| has_var(&m.body, 0)) {
        return None;
    }
    let unnamed = eq_name.as_ref().is_some_and(|h| &**h == "_") && !has_var(yes, 0) && !has_var(no, 0);
    let is = |t: &Term, n: &str| matches!(t, Term::Global { name, .. } if &**name == n);
    let short = match (is(yes, BOOL_FALSE), is(no, BOOL_TRUE), is(no, BOOL_FALSE), is(yes, BOOL_TRUE)) {
        _ if eq_name.is_some() && !unnamed => Logic::If(scrut, eq_name.as_ref(), yes, no),
        (true, true, ..) => Logic::Not(scrut),
        (_, _, true, _) => Logic::And(scrut, yes),
        (.., true) => Logic::Or(scrut, no),
        _ => Logic::If(scrut, None, yes, no),
    };
    Some((short, unnamed))
}

fn list(items: &[&Term], s: &mut Vec<String>, o: &mut String) {
    o.push('(');
    for (i, t) in items.iter().enumerate() {
        if i > 0 {
            o.push_str(", ");
        }
        pp(t, s, TOP, o);
    }
    o.push(')');
}

/// A string literal in the syntax of LANGUAGE.md 2: printable ASCII as itself, the named
/// escapes, and `\xHH` for every other byte.
fn string_literal(bytes: &[u8], o: &mut String) {
    o.push('"');
    for &c in bytes {
        match c {
            b'\n' => o.push_str("\\n"),
            b'\t' => o.push_str("\\t"),
            b'\r' => o.push_str("\\r"),
            0 => o.push_str("\\0"),
            b'\\' => o.push_str("\\\\"),
            b'"' => o.push_str("\\\""),
            0x20..=0x7e => o.push(char::from(c)),
            _ => o.push_str(&format!("\\x{c:02x}")),
        }
    }
    o.push('"');
}

/// A float literal that reads back as the same value: the shortest digits that do, always
/// with a decimal point. An infinity or a NaN, which no literal writes, is shown as the
/// call that makes it.
fn float_literal(bits: u64) -> String {
    let bits = canonical_f64(bits);
    let x = f64::from_bits(bits);
    if !x.is_finite() {
        return format!("f64.from_bits({})", bits as i64);
    }
    let s = format!("{x:?}");
    match s.split_once('e') {
        Some((m, e)) if !m.contains('.') => format!("{m}.0e{e}"),
        _ => s,
    }
}

/// The name of the motive of a match the kernel builds for a field access. No source name
/// is a dot.
pub(crate) const FIELD_MOTIVE: &str = ".";

/// For a match the kernel built for the field access `x.f`: `x` and `f`.
fn field_access(t: &Term) -> Option<(&Term, &Name)> {
    let Term::Match { scrut, eq_name: None, motive: Some(m), arms, .. } = t else { return None };
    let (true, [arm]) = (&*m.name == FIELD_MOTIVE, arms.as_slice()) else { return None };
    let Term::Var { idx, .. } = &*arm.body else { return None };
    let i = arm.binders.len().checked_sub(*idx as usize + 1)?;
    Some((scrut, &arm.binders[i]))
}

/// The result `B` of `t`, when `t` is `proc(B)` or a function type that ends in it.
fn proc_type(t: &Term) -> Option<&Term> {
    let mut t = t;
    while let Term::Pi { cod, .. } = t {
        t = cod;
    }
    match t {
        Term::App { fun, arg, .. } if matches!(&**fun, Term::Global { name, .. } if &**name == PROC) => Some(arg),
        _ => None,
    }
}

/// The keyword printed before a binder of multiplicity `m`.
pub(crate) fn mult_prefix(m: Mult) -> &'static str {
    match m {
        Mult::Ghost => "ghost ",
        Mult::Ref => "ref ",
        Mult::Many | Mult::Linear => "",
    }
}

/// `x` for `x.self`, the value in a refinement: a program writes it that way, too.
pub(crate) fn unrefined(t: &Term) -> Option<&Term> {
    let Term::Match { arms, .. } = t else { return None };
    let (scrut, field) = field_access(t)?;
    (&**field == REFINED_VALUE && arms.first().is_some_and(|a| &*a.ctor == REFINED)).then_some(scrut)
}

/// `f32.of(x)` for `f32.exact(F32s.round(x), p)`, and `f32.exact(x, _)`: the proof is long and says nothing to a reader.
fn exact(x: &Term, s: &mut Vec<String>, o: &mut String) {
    match spine(x) {
        (Term::Global { name, .. }, args) if **name == *F32S_ROUND && args.len() == 1 => {
            o.push_str(OF);
            list(&[args[0].0], s, o);
        }
        _ => {
            o.push_str(EXACT);
            list(&[x, &Term::LeftOut { span: Span::NONE }], s, o);
        }
    }
}

fn pp(t: &Term, s: &mut Vec<String>, prec: u8, o: &mut String) {
    if let Some(value) = unrefined(t) {
        return pp(value, s, prec, o);
    }
    let level = match t {
        Term::Pi { .. } | Term::Lam { .. } => TOP,
        Term::Loop { .. } => UN,
        Term::Int { value, .. } if *value < 0 => UN,
        Term::Float { bits, .. } if f64::from_bits(*bits).is_sign_negative() => UN,
        Term::App { .. } => infix(t).map_or(POST, |(_, level, ..)| level),
        Term::Match { .. } if field_access(t).is_some() => POST,
        Term::Match { .. } => match logic(t) {
            Some((Logic::And(..), _)) => AND,
            Some((Logic::Or(..), _)) => BIN,
            Some((Logic::Not(x), _)) if matches!(infix(x), Some(("==" | "==.", ..))) => CMP,
            _ => UN,
        },
        Term::ByType { form: Form::Equal, .. } => CMP,
        Term::ByType { form: Form::Arith { op, .. }, .. } => signs(*op).1,
        _ => POST,
    };
    let paren = level < prec;
    if paren {
        o.push('(');
    }
    match t {
        Term::Var { idx, .. } => {
            let i = *idx as usize;
            if i < s.len() {
                o.push_str(&s[s.len() - 1 - i]);
            } else {
                o.push_str(&format!("#{idx}"));
            }
        }
        Term::Global { name, .. } => o.push_str(match &**name {
            BOOL_TRUE => "true",
            BOOL_FALSE => "false",
            n => n,
        }),
        Term::Type { level, .. } => {
            if *level == 0 {
                o.push_str("Type");
            } else {
                o.push_str(&format!("Type({level})"));
            }
        }
        Term::Int { value, .. } => o.push_str(&value.to_string()),
        Term::Hole { .. } => o.push('?'),
        Term::LeftOut { .. } => o.push('_'),
        Term::Own { .. } => o.push_str("Own"),
        Term::Auto { .. } => o.push_str("auto"),
        Term::Str { bytes, .. } => string_literal(bytes, o),
        Term::Float { bits, .. } => o.push_str(&float_literal(*bits)),
        Term::Continue { args, .. } => {
            o.push_str("continue");
            let items: Vec<&Term> = args.iter().map(|a| &**a).collect();
            list(&items, s, o);
        }
        Term::Break { value, .. } => {
            o.push_str("break");
            list(&[value], s, o);
        }
        // A law of an instance, without the names that it rests on (instances.rs).
        Term::Field { scrut, field, .. } if field.contains('.') && !matches!(**scrut, Term::LeftOut { .. }) => {
            let mut law = scrut;
            while let Term::App { fun, arg, .. } = &**law {
                law = fun;
                if matches!(**arg, Term::LeftOut { .. }) {
                    break;
                }
            }
            pp(law, s, prec, o);
        }
        Term::Field { scrut, field, .. } => {
            pp(scrut, s, POST, o);
            o.push('.');
            o.push_str(field);
        }
        Term::ByType { form: Form::At, args: [a, i], .. } => {
            pp(a, s, POST, o);
            o.push('[');
            pp(i, s, 0, o);
            o.push(']');
        }
        Term::ByType { form: Form::Equal, args: [a, b], .. } => {
            pp_infix("==", CMP, a, b, s, o);
        }
        Term::ByType { form: Form::Arith { op, .. }, args: [a, b], .. } => {
            let (sign, level) = signs(*op);
            pp_infix(sign, level, a, b, s, o);
        }
        Term::ByType { form: Form::Show { .. } | Form::Take { .. }, args: [buf, x], .. } => {
            o.push_str("$\"{");
            pp(buf, s, 0, o);
            o.push_str("}{");
            pp(x, s, 0, o);
            o.push_str("}\"");
        }
        Term::Match { .. } if field_access(t).is_some() => {
            if let Some((scrut, field)) = field_access(t) {
                pp(scrut, s, POST, o);
                o.push('.');
                o.push_str(field);
            }
        }
        Term::Loop { vars, ret, ends, body, .. } => {
            o.push_str("loop (");
            let base = s.len();
            let mut xs = Vec::new();
            for (i, v) in vars.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                o.push_str(mult_prefix(v.mult));
                let x = fresh(&v.name, s);
                o.push_str(&x);
                o.push_str(": ");
                pp(&v.ty, s, TOP, o);
                o.push_str(" = ");
                // The initial values are in the scope outside the loop.
                let inner = s.split_off(base);
                pp(&v.init, s, TOP, o);
                s.extend(inner);
                s.push(x.clone());
                xs.push(x);
            }
            let inner = s.split_off(base);
            o.push_str(") -> ");
            pp(ret, s, TOP, o);
            s.extend(inner);
            match ends {
                Rounds::Unsaid | Rounds::Apart => {}
                Rounds::Forever => o.push_str(" forever"),
                Rounds::By(m) => {
                    o.push_str(" ends by ");
                    pp(m, s, TOP, o);
                }
            }
            o.push_str(" { ");
            pp(body, s, TOP, o);
            o.push_str(" }");
            s.truncate(base);
        }
        Term::Pi { .. } if proc_type(t).is_some() => {
            let base = s.len();
            o.push_str("proc(");
            let mut cur = t;
            while let Term::Pi { mult, name, dom, cod, .. } = cur {
                if s.len() > base {
                    o.push_str(", ");
                }
                let x = fresh(if &**name == "_" { "x" } else { name }, s);
                o.push_str(mult_prefix(*mult));
                o.push_str(&x);
                o.push_str(": ");
                pp(dom, s, TOP, o);
                s.push(x);
                cur = cod;
            }
            o.push_str(") -> ");
            if let Some(ret) = proc_type(cur) {
                pp(ret, s, TOP, o);
            }
            s.truncate(base);
        }
        Term::Pi { mult, name, dom, cod, .. } => {
            if matches!(mult, Mult::Ghost | Mult::Ref) || has_var(cod, 0) {
                let x = fresh(name, s);
                o.push('(');
                o.push_str(mult_prefix(*mult));
                o.push_str(&x);
                o.push_str(": ");
                pp(dom, s, TOP, o);
                o.push_str(") -> ");
                s.push(x);
            } else {
                pp(dom, s, BIN, o);
                o.push_str(" -> ");
                s.push("_".to_string());
            }
            pp(cod, s, TOP, o);
            s.pop();
        }
        Term::Lam { mult, name, dom, body, .. } => {
            let x = binder(name, body, 0, s);
            o.push_str("fn(");
            o.push_str(mult_prefix(*mult));
            o.push_str(&x);
            o.push_str(": ");
            pp(dom, s, TOP, o);
            o.push_str(") => ");
            s.push(x);
            pp(body, s, TOP, o);
            s.pop();
        }
        Term::App { .. } => match infix(t) {
            Some((op, _, a, b)) => pp_infix(op, level, a, b, s, o),
            None => {
                let (head, args) = spine(t);
                let items: Vec<&Term> = args.iter().map(|(a, _)| &***a).collect();
                if let (Term::Global { name, .. }, [x, _]) = (head, items.as_slice()) {
                    if **name == *EXACT {
                        return exact(x, s, o);
                    }
                }
                pp(head, s, POST, o);
                list(&items, s, o);
            }
        },
        Term::Let { .. } => {
            o.push_str("{ ");
            let mut cur = t;
            let mut pushed = 0;
            let mut joined = false;
            while let Term::Let { mult, name, ty, val, body, run, .. } = cur {
                let x = binder(name, body, 0, s);
                if *run == Run::Spawn {
                    o.push_str("spawn ");
                } else {
                    if !joined {
                        o.push_str(if *run == Run::WithNext { "par " } else { mult_prefix(*mult) });
                        o.push_str("let ");
                    }
                    o.push_str(&x);
                    if let Some(ty) = ty {
                        o.push_str(": ");
                        pp(ty, s, TOP, o);
                    }
                    o.push_str(" = ");
                }
                pp(val, s, TOP, o);
                joined = *run == Run::WithNext;
                o.push_str(if joined { ", " } else { "; " });
                s.push(x);
                pushed += 1;
                cur = body;
            }
            pp(cur, s, TOP, o);
            for _ in 0..pushed {
                s.pop();
            }
            o.push_str(" }");
        }
        Term::Eq { ty, lhs, rhs, .. } => {
            o.push_str("Eq");
            list(&[ty, lhs, rhs], s, o);
        }
        Term::Refl { ty, val, .. } => {
            o.push_str("refl");
            list(&[ty, val], s, o);
        }
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => {
            o.push_str("Eq.elim");
            list(&[ty, lhs, rhs, motive, proof, base], s, o);
        }
        Term::Match { .. } if logic(t).is_some() => {
            let Some((short, unnamed)) = logic(t) else { return };
            let arm = |t: &Term, prec: u8, h: Option<String>, s: &mut Vec<String>, o: &mut String| {
                let mark = s.len();
                s.extend(h.or_else(|| unnamed.then(|| "_".to_string())));
                pp(t, s, prec, o);
                s.truncate(mark);
            };
            match short {
                Logic::And(a, b) => {
                    pp(a, s, CMP, o);
                    o.push_str(" && ");
                    arm(b, AND, None, s, o);
                }
                Logic::Or(a, b) => {
                    pp(a, s, AND, o);
                    o.push_str(" || ");
                    arm(b, BIN, None, s, o);
                }
                Logic::Not(x) => match infix(x) {
                    Some(("==", _, a, b)) => pp_infix("!=", CMP, a, b, s, o),
                    Some(("==.", _, a, b)) => pp_infix("!=.", CMP, a, b, s, o),
                    _ => {
                        o.push('!');
                        pp(x, s, UN, o);
                    }
                },
                Logic::If(c, name, a, b) => {
                    o.push_str("if ");
                    pp(c, s, BIN, o);
                    let h = name.map(|h| fresh(h, s));
                    if let Some(h) = &h {
                        o.push_str(" with ");
                        o.push_str(h);
                    }
                    for (open, branch) in [(" { ", a), (" } else { ", b)] {
                        o.push_str(open);
                        arm(branch, TOP, h.clone(), s, o);
                    }
                    o.push_str(" }");
                }
            }
        }
        Term::Match { scrut, eq_name, motive, arms, .. } => {
            o.push_str("match ");
            pp(scrut, s, UN, o);
            let z = motive.as_ref().map(|m| {
                if has_var(&m.body, 0) {
                    fresh(if &*m.name == "_" { "z" } else { &m.name }, s)
                } else {
                    "_".to_string()
                }
            });
            if let Some(z) = z.as_ref().filter(|z| *z != "_") {
                o.push_str(" as ");
                o.push_str(z);
            }
            let h = eq_name.as_ref().map(|h| fresh(h, s));
            // Not the equation of a match on a variable that no arm uses.
            let named = eq_name.as_ref().is_some_and(|h| &**h != "_") || arms.iter().any(|a| has_var(&a.body, 0));
            if let Some(h) = h.as_ref().filter(|_| named) {
                o.push_str(" with ");
                o.push_str(h);
            }
            if let (Some(m), Some(z)) = (motive, z) {
                o.push_str(" returns ");
                s.push(z);
                pp(&m.body, s, TOP, o);
                s.pop();
            }
            o.push_str(" {");
            for (i, a) in arms.iter().enumerate() {
                o.push_str(if i > 0 { ", " } else { " " });
                o.push_str(&a.ctor);
                let k = a.binders.len();
                let extra = u32::from(h.is_some());
                let mut avoid = s.clone();
                avoid.extend(h.iter().cloned());
                let mut xs = Vec::new();
                for (j, b) in a.binders.iter().enumerate() {
                    let idx = u32::try_from(k - 1 - j).unwrap_or(u32::MAX).saturating_add(extra);
                    let x = binder(b, &a.body, idx, &avoid);
                    avoid.push(x.clone());
                    xs.push(x);
                }
                if k > 0 {
                    o.push('(');
                    o.push_str(&xs.join(", "));
                    o.push(')');
                }
                o.push_str(" => ");
                let n = xs.len() + h.iter().len();
                s.extend(xs);
                s.extend(h.iter().cloned());
                pp(&a.body, s, TOP, o);
                s.truncate(s.len() - n);
            }
            o.push_str(if arms.is_empty() { "}" } else { " }" });
        }
    }
    if paren {
        o.push(')');
    }
}

/// `a op b`, where `op` binds as tightly as `level` and associates to the left.
fn pp_infix(op: &str, level: u8, a: &Term, b: &Term, s: &mut Vec<String>, o: &mut String) {
    // Comparisons do not chain: neither operand is one.
    pp(a, s, if level == CMP { SUM } else { level }, o);
    o.push(' ');
    o.push_str(op);
    o.push(' ');
    pp(b, s, level + 1, o);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `unique_names` must choose exactly what repeated `fresh` chooses.
    #[test]
    fn unique_names_agrees_with_fresh() {
        let cases: &[&[&str]] = &[
            &[],
            &["a", "b", "c"],
            &["x", "x", "x", "x"],
            &["x", "x1", "x", "x", "x1", "_", "x2", "", "x"],
            &["x1", "x", "x", "x11", "x1", "x1"],
            &["_", "_", "x", "x1", "_"],
            &["a1", "a", "a", "a1", "a11", "a1", "a"],
        ];
        for case in cases {
            let names: Vec<Name> = case.iter().map(|n| Name::from(*n)).collect();
            let mut expected: Vec<String> = Vec::new();
            for n in &names {
                let s = fresh(n, &expected);
                expected.push(s);
            }
            assert_eq!(unique_names(&names), expected, "{case:?}");
            let distinct: HashSet<&String> = expected.iter().collect();
            assert_eq!(distinct.len(), expected.len(), "{case:?}");
        }
    }
}
