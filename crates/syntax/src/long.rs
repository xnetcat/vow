//! The long forms of `for`, `with` and of a last arm `other => ..` for `vow expand` (docs/LANGUAGE.md 3.7 and 6.6), written
//! as changes of the text: what [`crate::rounds`], [`crate::short::with`] and the kernel make of them in the tree. The names
//! there have a `%`; here they are names that a program can have, so a form stays as it is where one of the names around it
//! is hidden. Whoever makes the change compares the programs.

use std::rc::Rc;

use crate::ast::*;
use crate::notes::Notes;
use crate::{par, rounds, short};
use vow_core::rewrite::{Change, New, Other, Piece, Slot};
use vow_core::Span;

/// Where the value of a round stands.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum End {
    /// At the end of a block.
    Block,
    /// Alone, after a `=>`.
    Arm,
    /// Nowhere: in an `else` that is left out.
    NoElse,
}

fn is_empty(s: Span) -> bool {
    s.start == s.end
}

/// The ends of the body `e` of a `for`, each once: a pattern can put an arm in several places.
pub fn ends<'e>(e: &'e Expr, at: End, out: &mut Vec<(&'e Expr, End)>) {
    match &e.kind {
        ExprKind::Block(b) => ends(&b.tail, End::Block, out),
        ExprKind::If { then_, else_, .. } => {
            ends(then_, End::Arm, out);
            ends(else_, if is_empty(else_.span) { End::NoElse } else { End::Arm }, out);
        }
        ExprKind::Match(m) => m.arms.iter().for_each(|a| ends(&a.body, End::Arm, out)),
        ExprKind::Rename { body, .. } => ends(body, End::Arm, out),
        ExprKind::Short(s) => match &**s {
            Short::Rest { cases, .. } => cases.iter().for_each(|c| ends(&c.body, End::Arm, out)),
            _ => out.push((e, at)),
        },
        _ => out.push((e, at)),
    }
}

fn text(s: impl AsRef<str>) -> Piece {
    s.as_ref().into()
}

/// Of a variable or a part of one its first word.
fn variable<'e>(e: &'e Expr, global: &dyn Fn(&str) -> bool) -> Option<&'e str> {
    match &e.kind {
        ExprKind::Name(path) if !(path.contains('.') && global(path)) => path.split('.').next(),
        _ => None,
    }
}

/// Puts `by` in the place of the variable `name` at each of `uses`. `None` if one of them does not stand there.
fn instead(notes: &Notes, change: &mut Change, name: &str, uses: &[Span], by: &[Piece]) -> Option<()> {
    let mut seen: Vec<u32> = Vec::new();
    for u in uses {
        let at = Span::new(u.file, u.start, u.start + name.len() as u32);
        if seen.contains(&at.start) {
            continue;
        }
        seen.push(at.start);
        if notes.of(at) != name {
            return None;
        }
        change.replace(at.start, at.end, at.file, by.to_vec());
    }
    Some(())
}

/// The `loop` that the `for` `f` at `span` is.
pub fn rounds(notes: &mut Notes, f: &For, span: Span, local: &dyn Fn(&str) -> bool, global: &dyn Fn(&str) -> bool) -> Option<Change> {
    let (file, body) = (span.file, f.body.span);
    let mut change = Change { may_stay: true, ..Change::default() };
    let bound = par::uses(&f.body, "%", global).1;
    let others: Vec<&str> = f.carried.iter().chain(&f.conditions).map(|v| v.name.name.as_str()).collect();

    // The bounds, and the variables that the loop mentions them with.
    let (mut lets, mut around): (Vec<Piece>, Vec<String>) = (Vec::new(), Vec::new());
    let mut once = |notes: &mut Notes, e: &Expr, like: &str| {
        if rounds::is_computed(e, f.carried.as_ref(), local, global) {
            let name = notes.unused(like);
            lets.extend([text(format!("let {name}: i64 = ")), Piece::Source(e.span), text("; ")]);
            return text(name);
        }
        around.extend(variable(e, global).map(String::from));
        Piece::Source(e.span)
    };
    let (from, to, closed) = match &f.over {
        Over::Range { lo, hi, closed } => (once(notes, lo, "from"), once(notes, hi, "to"), *closed),
        Over::Each(of) => {
            around.extend(variable(of, global).map(String::from));
            let name = notes.unused("to");
            let length = [text(format!("let {name}: i64 = ")), Piece::Found(of.span, Slot::Length), Piece::Source(of.span), text("); ")];
            lets.extend(length);
            (text("0"), text(name), false)
        }
    };
    let hidden = |n: &String| others.contains(&n.as_str()) || (bound.contains(n) && (closed || matches!(f.over, Over::Each(_))));
    if around.iter().any(hidden) {
        return None;
    }

    // The number of the round has another name where something hides it, or it hides something.
    let var = f.var.name.as_str();
    let number = match &f.over {
        Over::Range { .. } if var != "_" && !around.iter().chain(&bound).any(|n| n == var) => var.to_string(),
        Over::Range { .. } if var != "_" => {
            let name = notes.unused(var);
            let mut uses = par::uses(&f.body, var, global).0;
            for v in f.conditions.iter().chain(&f.carried) {
                uses.extend(par::uses(&v.ty, var, global).0);
            }
            instead(notes, &mut change, var, &uses, &[text(&name)])?;
            name
        }
        _ => notes.unused("i"),
    };
    let unit = "Unit.unit";
    let (done, ret) = match &f.carried {
        Some(c) => (text(&c.name.name), Piece::Source(c.ty.span)),
        None => (text(unit), text("Unit")),
    };

    // Up to the body.
    let block = !lets.is_empty();
    let mut head = if block { vec![text("{ ")] } else { Vec::new() };
    head.extend(lets);
    head.extend([text(format!("loop ({number}: i64 = ")), from.clone()]);
    if let Some(c) = &f.carried {
        head.extend([text(format!(", {}: ", c.name.name)), Piece::Source(c.ty.span), text(" = "), Piece::Source(c.init.span)]);
    }
    head.extend([text(", ghost _: Eq(Bool, "), from, text(format!(" <= {number}, true) = auto"))]);
    for c in &f.conditions {
        head.extend([text(format!(", ghost {}: ", c.name.name)), Piece::Source(c.ty.span), text(" = auto")]);
    }
    let than = if closed { "<=" } else { "<" };
    head.extend([text(") -> "), ret, text(format!(" {{ if {number} {than} ")), to.clone(), text(" ")]);
    change.replace(span.start, body.start, file, head);
    change.after(body.end, file, vec![text(" else { break("), done, text(if block { ") } } }" } else { ") } }" })]);

    // The element.
    if let Over::Each(of) = &f.over {
        let at = f.var.span;
        let element =
            vec![Piece::Found(at, Slot::Element), Piece::Source(of.span), text(format!(", {number}")), Piece::Found(at, Slot::Facts)];
        let mut first = vec![text(format!(" let {var} = "))];
        first.extend(element.clone());
        first.push(text(";"));
        change.after(body.start + 1, file, vec![Piece::When(at, Slot::Copied, "true", first)]);
        let uses = par::uses(&f.body, var, global).0;
        let by = [Piece::When(at, Slot::Copied, "true", vec![text(var)]), Piece::When(at, Slot::Copied, "false", element)];
        instead(notes, &mut change, var, &uses, &by)?;
    }

    // What follows the value of a round.
    let proofs = ", auto".repeat(1 + f.conditions.len());
    let next = f.carried.is_some().then(|| if closed { notes.unused("next") } else { String::new() });
    let follows = |value: Option<&str>| {
        let (and, done) = value.map_or((String::new(), unit), |v| (format!(", {v}"), v));
        let go = text(format!("continue({number} + 1{and}{proofs})"));
        if !closed {
            return vec![go];
        }
        vec![text(format!("if {number} < ")), to.clone(), text(" { "), go, text(format!(" }} else {{ break({done}) }}"))]
    };
    let mut all = Vec::new();
    ends(&f.body, End::Block, &mut all);
    let mut seen: Vec<Span> = Vec::new();
    for (e, at) in all {
        if seen.contains(&e.span) {
            continue;
        }
        seen.push(e.span);
        // What is computed and stays in its place, and what this end is.
        let (value, whole) = match &e.kind {
            ExprKind::Break { value } => {
                if is_empty(value.span) {
                    change.replace(e.span.start, e.span.end, file, vec![text(format!("break({unit})"))]);
                }
                continue;
            }
            ExprKind::Continue { args, .. } => (args.first().map(|a| a.span), e.span),
            _ if is_empty(e.span) => (None, e.span),
            _ => (Some(e.span), e.span),
        };
        let jumps = matches!(e.kind, ExprKind::Continue { .. });
        let braces = at == End::Arm && !jumps;
        let around = |mut by: Vec<Piece>, open: &str, close: &str| {
            by.insert(0, text(open));
            by.push(text(close));
            by
        };
        let (before, after) = match (value, next.as_deref()) {
            (None, _) => {
                let by = follows(None);
                let by = match at {
                    End::NoElse => around(by, " else { ", " }"),
                    _ if is_empty(whole) => around(by, " ", " "),
                    _ => by,
                };
                change.replace(whole.start, whole.end, file, by);
                continue;
            }
            (Some(_), None) if braces => (vec![text("{ ")], around(follows(None), "; ", " }")),
            (Some(_), None) => (Vec::new(), around(follows(None), "; ", "")),
            (Some(_), Some("")) => (vec![text(format!("continue({number} + 1, "))], vec![text(format!("{proofs})"))]),
            (Some(_), Some(next)) if at == End::Arm => (vec![text(format!("{{ let {next} = "))], around(follows(Some(next)), "; ", " }")),
            (Some(_), Some(next)) => (vec![text(format!("let {next} = "))], around(follows(Some(next)), "; ", "")),
        };
        let value = value?;
        if jumps {
            change.replace(whole.start, value.start, file, before).replace(value.end, whole.end, file, after);
        } else {
            change.before(value.start, file, before).after_all(value, after);
        }
    }
    Some(change)
}

/// The call of a constructor that `value with { fields }` at `span` is.
pub fn with(
    notes: &mut Notes,
    value: &Expr,
    fields: &[(Ident, Expr)],
    span: Span,
    local: &dyn Fn(&str) -> bool,
    global: &dyn Fn(&str) -> bool,
) -> Option<Change> {
    // What is before a `?` is computed before all of it.
    if fields.iter().any(|(_, e)| short::leaves(e)) {
        return None;
    }
    let always = !short::is_simple(value);
    let new =
        Rc::new(New { at: span, value: value.span, name: notes.unused("old"), always, new: fields.iter().map(|(_, e)| e.span).collect() });
    let mut change = Change { may_stay: true, ..Change::default() };
    change.replace(span.start, span.end, span.file, vec![Piece::New(new.clone())]);
    let ExprKind::Name(path) = &value.kind else { return Some(change) };
    let first = path.split('.').next().unwrap_or(path);
    if !local(first) {
        return Some(change);
    }
    // A field of the old value in a new one.
    let inside = format!("{path}.");
    let mut seen: Vec<u32> = Vec::new();
    for at in fields.iter().flat_map(|(_, e)| par::uses(e, first, global).0) {
        let Some(rest) = notes.of(at).strip_prefix(&inside) else { continue };
        if seen.contains(&at.start) {
            continue;
        }
        seen.push(at.start);
        let field = rest.split('.').next().unwrap_or(rest).to_string();
        let end = at.start + (inside.len() + field.len()) as u32;
        change.replace(at.start, end, at.file, vec![Piece::Field(new.clone(), field)]);
    }
    Some(change)
}

/// The last arm `name => ..` of the match `m` at `span`, where `name` is the value: the arms that it stands for.
pub fn rest(notes: &mut Notes, m: &Match, span: Span, global: &dyn Fn(&str) -> bool) -> Option<Change> {
    let (last, before) = m.arms.split_last()?;
    let [name] = last.binders.as_slice() else { return None };
    let (scrut, file, at) = (m.scrut.span, span.file, last.span);
    let (uses, bound) = par::uses(&last.body, &name.name, global);
    let hidden = |n: &str| bound.iter().any(|b| b == n);
    // One that nobody wrote, of a `derive` or an operator, has its places elsewhere.
    let written = span.start < scrut.start && scrut.end <= at.start && at.end <= span.end && notes.of(span).starts_with("match");
    if !written || m.with_name.is_some() || is_empty(scrut) || variable(&m.scrut, global).is_some_and(hidden) {
        return None;
    }
    let mut change = Change { may_stay: true, ..Change::default() };
    // A value that is no variable may get the name before the match, where the other arms see it, too.
    let new = matches!(&m.scrut.kind, ExprKind::Name(n) if n.starts_with('%'));
    let named = if new || !matches!(m.scrut.kind, ExprKind::Name(_)) || notes.of(scrut).contains('.') {
        if before.iter().any(|a| !par::uses(&a.body, &name.name, global).0.is_empty()) {
            return None;
        }
        let once = |then: Vec<Piece>| if new { then } else { vec![Piece::When(at, Slot::Rest, "value", then)] };
        let mut first = once(vec![text(format!("{{ let {} = ", name.name))]);
        let word = text(notes.of(Span::new(file, span.start, scrut.start)));
        first.extend((!new).then(|| Piece::Unless(at, Slot::Rest, "value", vec![word])));
        change.replace(span.start, scrut.start, file, first);
        change.after_all(scrut, once(vec![text(format!("; match {}", name.name))]));
        change.after_all(span, once(vec![text(" }")]));
        new
    } else {
        false
    };
    change.replace(at.start, at.end, file, vec![Piece::Other(Rc::new(Other { at, name: name.name.clone(), body: last.body.span }))]);
    let by =
        [Piece::When(at, Slot::Rest, "place", vec![Piece::Source(scrut)]), Piece::Unless(at, Slot::Rest, "place", vec![text(&name.name)])];
    if !named {
        instead(notes, &mut change, &name.name, &uses, &by)?;
    }
    Some(change)
}
