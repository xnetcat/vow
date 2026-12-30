//! Patterns (`docs/LANGUAGE.md` 3.4): `match` with nested patterns, numbers, strings and `_`,
//! and `let` with a constructor. The core language has none of this, only a `match` with one
//! arm per constructor whose fields are variables, so the parser rewrites these forms here
//! into such matches and into `if`s, before anything else looks at them.
//!
//! The arms are tried in the order they are written. A place is tested once: when the first
//! arm that is left needs the constructor of a field, the arms are divided by that
//! constructor, each group goes on with the fields, and the arms that take any value go into
//! every group and into a last arm `_`. For a number or a string it is a chain of `if`s. So a
//! body appears once for each way to reach it; [`MAX_COPIED`] bounds that.
//!
//! The variables of different arms that stand for the same field get one binder with a fresh
//! name, and [`ExprKind::Rename`] gives it the name that the arm uses. Names with `%` cannot
//! occur in a program.

use std::rc::Rc;

use crate::ast::*;
use crate::codes;
use crate::par;
use vow_core::builtins::{EACH, PROJECTIONS, STR_EQ};
use vow_core::{Diag, Span};

/// Surface nodes that a declaration may gain by copying the bodies of arms.
const MAX_COPIED: usize = 100_000;
/// Tests one after the other on the way to one arm, which nest in the result.
const MAX_TESTS: usize = 200;

/// The constructor name of an arm for the constructors without an arm, written `_`. The
/// kernel replaces it with an arm for each; that there is none is an error.
pub const REST: &str = "_";
/// [`REST`] made here, where it may be that nothing is left for it.
pub const REST_IF_ANY: &str = "%_";

#[derive(Clone, Debug)]
pub enum Pattern {
    /// A variable, or `_`: any value.
    Any(Ident),
    Ctor {
        name: Ident,
        args: Vec<Pattern>,
    },
    Int(i64, Span),
    Str(Rc<[u8]>, Span),
}

impl Pattern {
    pub fn span(&self) -> Span {
        match self {
            Pattern::Any(id) => id.span,
            Pattern::Ctor { name, args } => args.last().map_or(name.span, |a| name.span.to(a.span())),
            Pattern::Int(_, s) | Pattern::Str(_, s) => *s,
        }
    }

    /// Its variables, without `_`.
    pub fn names(&self) -> Vec<&Ident> {
        match self {
            Pattern::Any(id) if id.name != "_" => vec![id],
            Pattern::Ctor { args, .. } => args.iter().flat_map(Pattern::names).collect(),
            _ => Vec::new(),
        }
    }
}

/// An arm: `pattern => body`.
#[derive(Clone, Debug)]
pub struct Case {
    pub pattern: Pattern,
    pub body: Expr,
    pub span: Span,
}

/// What rewriting the patterns of one declaration has used up.
#[derive(Default)]
pub struct Spent {
    fresh: usize,
    copied: usize,
}

impl Spent {
    /// For a second pass over the declaration, whose fresh names are none of the first one.
    pub fn again() -> Spent {
        Spent { fresh: usize::MAX / 2, copied: 0 }
    }

    /// A number that nothing else in the declaration has.
    pub fn number(&mut self) -> usize {
        self.fresh += 1;
        self.fresh
    }

    /// A new name for the variable `like` of the program, which it is called in messages.
    fn renamed(&mut self, like: &str) -> String {
        format!("%{like}%{}", self.number())
    }

    /// A new name for a variable that the program does not have. It keeps a mark for the kernel, which compares names
    /// of variables with those of constructors: `word` can be one.
    pub fn invented(&mut self, word: &str) -> String {
        self.renamed(&format!("%{word}"))
    }
}

/// `match scrut as .. with .. returns .. { cases }`, without patterns that the core language
/// does not have.
pub fn match_(m: Match, cases: Vec<Case>, span: Span, spent: &mut Spent, diags: &mut Vec<Diag>) -> Expr {
    if let Some(arms) = plain(&cases) {
        return Expr { kind: ExprKind::Match(Box::new(Match { arms, ..m })), span };
    }
    // A name alone is a constructor or, in the last arm, may be the value: the names in scope decide.
    match last_name(&cases) {
        Some((name, body)) if par::mention(body, &[&name.name], &|_| false).is_some() => {
            Expr { kind: ExprKind::Short(Box::new(Short::Rest { m, cases })), span }
        }
        _ => nested(m, cases, false, span, spent, diags),
    }
}

/// The name alone that the last arm is, and its body.
pub fn last_name(cases: &[Case]) -> Option<(&Ident, &Expr)> {
    match cases.last() {
        Some(Case { pattern: Pattern::Ctor { name, args }, body, .. })
            if args.is_empty() && !matches!(name.name.as_str(), "true" | "false") =>
        {
            Some((name, body))
        }
        _ => None,
    }
}

/// What the match `m` with `cases` is, whose last arm is a name alone and `is_value` if that is new and used. If
/// it is not, it is still the value where the arms leave no room for a constructor. `lasting` says that the match looks at
/// something with a name that is no variable, a constant.
pub fn rest(m: Match, mut cases: Vec<Case>, is_value: bool, lasting: bool, span: Span, spent: &mut Spent, diags: &mut Vec<Diag>) -> Expr {
    if !is_value {
        let (mut wrong, copied) = (Vec::new(), spent.copied);
        let ctor = nested(m.clone(), cases.clone(), lasting, span, spent, &mut wrong);
        if wrong.is_empty() {
            return ctor;
        }
        spent.copied = copied;
    }
    if let Some(c) = cases.last_mut() {
        if let Pattern::Ctor { name, .. } = &c.pattern {
            c.pattern = Pattern::Any(name.clone());
        }
    }
    nested(m, cases, lasting, span, spent, diags)
}

/// Where the last arm of `m` has a name for the value, and this is a new value: the `let` before the match that
/// gives it to a variable, which the match looks at instead. The value is there once, whatever the arms do with it.
pub fn looked_at_once(m: &mut Match, spent: &mut Spent) -> Option<Stmt> {
    let named = m.arms.last().is_some_and(|a| matches!(a.ctor.name.as_str(), REST | REST_IF_ANY) && !a.binders.is_empty());
    let plain = !m.lent && m.as_name.is_none() && m.with_name.is_none() && m.returns.is_none();
    let new = match &m.scrut.kind {
        ExprKind::Call { callee, .. } => !matches!(&callee.kind, ExprKind::Name(f) if PROJECTIONS.contains(&f.as_str())),
        ExprKind::Match(_) | ExprKind::If { .. } | ExprKind::Block(_) | ExprKind::Loop { .. } | ExprKind::Rename { .. } => true,
        _ => false,
    };
    if !(named && plain && new) {
        return None;
    }
    let name = Ident { name: spent.invented("matched"), span: m.scrut.span };
    let var = Expr { kind: ExprKind::Name(name.name.clone()), span: m.scrut.span };
    let val = std::mem::replace(&mut m.scrut, var);
    Some(Stmt::Let { ghost: false, span: name.span, name, ty: None, val })
}

/// How many levels the tests of `cases` nest around their bodies.
pub fn levels(cases: &[Case]) -> usize {
    let hole = || Expr { kind: ExprKind::Hole, span: Span::NONE };
    let empty = |c: &Case| Case { pattern: c.pattern.clone(), body: hole(), span: c.span };
    let m = Match { lent: false, scrut: hole(), as_name: None, with_name: None, returns: None, arms: Vec::new() };
    let mut spent = Spent::default();
    size(&nested(m, cases.iter().map(empty).collect(), false, Span::NONE, &mut spent, &mut Vec::new())).1
}

/// [`match_`] with cases that the core language does not have. `lasting` as in [`rest`].
fn nested(m: Match, cases: Vec<Case>, lasting: bool, span: Span, spent: &mut Spent, diags: &mut Vec<Diag>) -> Expr {
    let given = [
        ("as", m.as_name.as_ref().map(|n| n.span)),
        ("with", m.with_name.as_ref().map(|n| n.span)),
        ("returns", m.returns.as_ref().map(|r| r.span)),
    ];
    if let Some((word, at)) = given.into_iter().find_map(|(w, at)| at.map(|at| (w, at))) {
        diags.push(
            Diag::new(
                codes::PATTERN_ANNOTATION,
                at,
                format!("`{word}` on a match with nested patterns, numbers or strings: expected only arms with a constructor and variables, found others"),
            )
            .note(if word == "with" {
                "`auto` knows in each arm which numbers were tested without it; for the rest, match one constructor at a time"
            } else {
                "match one constructor at a time"
            }),
        );
    }
    for c in &cases {
        let names = c.pattern.names();
        if let Some(id) = names.iter().enumerate().find_map(|(i, id)| names[..i].iter().any(|x| x.name == id.name).then_some(id)) {
            diags.push(Diag::new(
                codes::DUPLICATE_BINDER,
                id.span,
                format!("duplicate binder in match arm: expected distinct names, found `{}` twice", id.name),
            ));
        }
    }
    let mut c = Compiler { lent: m.lent, spent, diags, used: vec![0; cases.len()], cases: &cases, whole: span, failed: false };
    let named = cases.iter().any(|c| matches!(&c.pattern, Pattern::Any(id) if id.name != "_"));
    // A part of a value. Its owner may keep it, so it cannot be moved into a variable.
    let part = match &m.scrut.kind {
        ExprKind::Name(path) => lasting || (path.contains('.') && !path.starts_with('%')),
        ExprKind::Field { .. } | ExprKind::At { .. } => true,
        _ => false,
    };
    let of = m.scrut.span;
    let mut fresh = None;
    let place = match m.scrut.kind {
        ExprKind::Name(_) if !(part && named) => m.scrut,
        // It is looked at once.
        _ if m.lent && !named && cases.iter().all(|c| matches!(c.pattern, Pattern::Ctor { .. } | Pattern::Any(_))) => m.scrut,
        _ => {
            let name = Ident { name: c.spent.invented("matched"), span: of };
            let place = Expr { kind: ExprKind::Name(name.name.clone()), span: of };
            fresh = Some((name, m.scrut));
            place
        }
    };
    let rows = cases.iter().enumerate().map(|(case, c)| Row { patterns: vec![c.pattern.clone()], names: Vec::new(), case }).collect();
    let out = c.rows(&[place], rows, 0);
    let (used, failed) = (c.used, c.failed);
    if let (Some(i), false) = (used.iter().position(|n| *n == 0), failed) {
        diags.push(unreachable(&cases[i]));
    }
    match fresh {
        None => Expr { span, ..out },
        // Another name of the place, or a copy when the value may be copied.
        Some((name, scrut)) if part => {
            let arm = Arm { ctor: Ident { name: EACH.into(), span: of }, binders: vec![name], body: out, span };
            let m = Match { lent: true, scrut, as_name: None, with_name: None, returns: None, arms: vec![arm] };
            Expr { kind: ExprKind::Match(Box::new(m)), span }
        }
        Some((name, val)) => {
            let first = Stmt::Let { ghost: false, name, ty: None, span: of, val };
            Expr { kind: ExprKind::Block(Block { stmts: vec![first], tail: Box::new(out) }), span }
        }
    }
}

fn unreachable(case: &Case) -> Diag {
    Diag::new(
        codes::UNREACHABLE_ARM,
        case.pattern.span(),
        "expected a value that reaches this arm, found that the arms before it take all that it matches",
    )
}

/// The arms of a match that the core language has, but for `_` as the last: each a
/// constructor with variables. `None` for others.
fn plain(cases: &[Case]) -> Option<Vec<Arm>> {
    let last = cases.len().checked_sub(1);
    cases
        .iter()
        .enumerate()
        .map(|(i, c)| {
            let (ctor, args) = match &c.pattern {
                Pattern::Ctor { name, args } => (name.clone(), args.as_slice()),
                Pattern::Any(id) if Some(i) == last => (Ident { name: REST.into(), span: id.span }, [].as_slice()),
                _ => return None,
            };
            let binders = args.iter().map(|a| if let Pattern::Any(id) = a { Some(id.clone()) } else { None });
            Some(Arm { ctor, binders: binders.collect::<Option<_>>()?, body: c.body.clone(), span: c.span })
        })
        .collect()
}

/// An arm that is left: its patterns for the places that are still to be tested, and what its
/// variables are called.
#[derive(Clone)]
struct Row {
    patterns: Vec<Pattern>,
    names: Vec<(Ident, String)>,
    case: usize,
}

impl Row {
    /// The row when the place at `j`, called `place`, is a value taken apart into `parts`.
    fn at(&self, j: usize, place: &Expr, parts: Vec<Pattern>) -> Row {
        let mut row = self.clone();
        if let Some(Pattern::Any(id)) = row.patterns.get(j) {
            row.names.extend(alias(id, place));
        }
        row.patterns.splice(j..=j, parts);
        row
    }

    /// Whether the row takes any value at the place `j`.
    fn any(&self, j: usize) -> bool {
        matches!(self.patterns.get(j), Some(Pattern::Any(_)) | None)
    }
}

/// `id` as another name of the variable `place`.
fn alias(id: &Ident, place: &Expr) -> Option<(Ident, String)> {
    match &place.kind {
        ExprKind::Name(n) if id.name != "_" && *n != id.name => Some((id.clone(), n.clone())),
        _ => None,
    }
}

struct Compiler<'a> {
    /// Whether the next match, the outermost one, only borrows its value. Those inside it do so
    /// because a field of a borrowed value is borrowed.
    lent: bool,
    spent: &'a mut Spent,
    diags: &'a mut Vec<Diag>,
    /// How often the body of each case appears.
    used: Vec<usize>,
    cases: &'a [Case],
    whole: Span,
    /// Whether something was reported that explains unused cases.
    failed: bool,
}

impl Compiler<'_> {
    fn fail(&mut self, d: Diag) -> Expr {
        // One error for a match: the others would follow from it.
        if !std::mem::replace(&mut self.failed, true) {
            self.diags.push(d);
        }
        Expr { kind: ExprKind::Hole, span: self.whole }
    }

    /// The value of the first of `rows` that matches `places`, after `tests` tests.
    fn rows(&mut self, places: &[Expr], rows: Vec<Row>, tests: usize) -> Expr {
        if self.failed {
            return Expr { kind: ExprKind::Hole, span: self.whole };
        }
        let Some(first) = rows.first() else {
            // Only for numbers and strings: a missing constructor is reported by the kernel.
            return self.fail(Diag::new(
                codes::NO_DEFAULT,
                self.whole,
                "a match on numbers or strings: expected `_ => ..` as its last arm, found none",
            ));
        };
        if tests > MAX_TESTS {
            return self.fail(Diag::new(
                codes::TOO_MANY_CASES,
                self.whole,
                format!(
                    "too many patterns: expected at most {MAX_TESTS} tests one after the other, found more; use a table or several matches"
                ),
            ));
        }
        match (0..places.len()).find(|&j| !first.any(j)) {
            None => {
                let first = first.clone();
                self.body(places, first)
            }
            Some(j) if matches!(first.patterns[j], Pattern::Ctor { .. }) => self.constructors(places, j, rows, tests),
            Some(j) => self.literals(places, j, rows, tests),
        }
    }

    fn body(&mut self, places: &[Expr], row: Row) -> Expr {
        let case = &self.cases[row.case];
        self.used[row.case] += 1;
        if self.used[row.case] > 1 {
            let before = self.spent.copied;
            self.spent.copied = before.saturating_add(size(&case.body).0);
            if before > MAX_COPIED {
                // It is reported.
                self.failed = true;
                return Expr { kind: ExprKind::Hole, span: self.whole };
            }
            if self.spent.copied > MAX_COPIED {
                return self.fail(
                    Diag::new(codes::TOO_MANY_CASES, case.pattern.span(), "too many cases: expected arms that few combinations reach, found this one in so many that the program would become too large")
                        .note("move its body into a function, or match one constructor at a time"),
                );
            }
        }
        let mut names = row.names;
        for (p, place) in row.patterns.iter().zip(places) {
            if let Pattern::Any(id) = p {
                names.extend(alias(id, place));
            }
        }
        let body = case.body.clone();
        if names.is_empty() {
            return body;
        }
        let span = body.span;
        Expr { kind: ExprKind::Rename { names, body: Box::new(body) }, span }
    }

    fn disagree(&mut self, at: Span, message: String) -> Expr {
        self.fail(Diag::new(codes::PATTERNS_DISAGREE, at, message))
    }

    /// Divides `rows` by the constructor at the place `j`.
    fn constructors(&mut self, places: &[Expr], j: usize, rows: Vec<Row>, tests: usize) -> Expr {
        let mut found: Vec<(&Ident, usize)> = Vec::new();
        for r in &rows {
            match r.patterns.get(j) {
                Some(Pattern::Ctor { name, args }) => match found.iter().find(|(c, _)| c.name == name.name) {
                    Some((_, n)) if *n != args.len() => {
                        let message = format!("`{}` in another arm: expected {n} fields as there, found {}", name.name, args.len());
                        return self.disagree(name.span, message);
                    }
                    Some(_) => {}
                    None => found.push((name, args.len())),
                },
                Some(p @ (Pattern::Int(..) | Pattern::Str(..))) => {
                    return self.disagree(
                        p.span(),
                        "patterns of one place: expected a constructor or `_`, as in another arm, found a number or a string".into(),
                    );
                }
                _ => {}
            }
        }
        let place = &places[j];
        let lent = std::mem::take(&mut self.lent);
        let mut arms = Vec::with_capacity(found.len() + 1);
        for (ctor, n) in &found {
            let here: Vec<&Row> = rows
                .iter()
                .filter(|r| r.any(j) || matches!(&r.patterns[j], Pattern::Ctor { name, .. } if name.name == ctor.name))
                .collect();
            // A field that every arm calls the same is a binder with that name.
            let binders: Vec<Ident> = (0..*n)
                .map(|f| {
                    let mut names = here.iter().map(|r| match &r.patterns[j] {
                        Pattern::Ctor { args, .. } => {
                            if let Pattern::Any(id) = &args[f] {
                                Some(id)
                            } else {
                                None
                            }
                        }
                        _ => None,
                    });
                    let first = names.next().flatten();
                    match first {
                        Some(id) if names.all(|x| x.is_some_and(|x| x.name == id.name)) => id.clone(),
                        _ => {
                            let named = here.iter().find_map(|r| match &r.patterns[j] {
                                Pattern::Ctor { args, .. } => match &args[f] {
                                    Pattern::Any(id) if id.name != "_" => Some(id.name.clone()),
                                    _ => None,
                                },
                                _ => None,
                            });
                            let name = match named {
                                Some(n) => self.spent.renamed(&n),
                                None => self.spent.invented("part"),
                            };
                            Ident { name, span: here[0].patterns[j].span() }
                        }
                    }
                })
                .collect();
            let mut inner = places.to_vec();
            inner.splice(j..=j, binders.iter().map(|b| Expr { kind: ExprKind::Name(b.name.clone()), span: b.span }));
            let sub = here
                .iter()
                .map(|r| {
                    let parts = match &r.patterns[j] {
                        Pattern::Ctor { args, .. } => args.clone(),
                        p => vec![Pattern::Any(Ident { name: "_".into(), span: p.span() }); *n],
                    };
                    r.at(j, place, parts)
                })
                .collect();
            let span = here.first().map_or(self.whole, |r| self.cases[r.case].span);
            let body = self.rows(&inner, sub, tests + 1);
            arms.push(Arm { ctor: (*ctor).clone(), binders, body, span });
        }
        // Where an arm has a name for the value, the kernel gives it to the arm for the rest.
        let named = rows.iter().any(|r| matches!(r.patterns.get(j), Some(Pattern::Any(id)) if id.name != "_"));
        let whole = named.then(|| Ident { name: self.spent.invented("rest"), span: place.span });
        let value = whole.as_ref().map_or(place.clone(), |w| Expr { kind: ExprKind::Name(w.name.clone()), span: w.span });
        let rest: Vec<Row> = rows.iter().filter(|r| r.any(j)).map(|r| r.at(j, &value, Vec::new())).collect();
        if let Some(r) = rest.first() {
            let span = self.cases[r.case].span;
            let ctor = Ident { name: REST_IF_ANY.into(), span: self.cases[r.case].pattern.span() };
            let body = self.rows(&without(places, j), rest, tests + 1);
            arms.push(Arm { ctor, binders: whole.into_iter().collect(), body, span });
        }
        let m = Match { lent, scrut: place.clone(), as_name: None, with_name: None, returns: None, arms };
        Expr { kind: ExprKind::Match(Box::new(m)), span: self.whole }
    }

    /// Divides `rows` by the number or string at the place `j`.
    fn literals(&mut self, places: &[Expr], j: usize, rows: Vec<Row>, tests: usize) -> Expr {
        let number = matches!(rows[0].patterns[j], Pattern::Int(..));
        let same = |a: &Pattern, b: &Pattern| match (a, b) {
            (Pattern::Int(a, _), Pattern::Int(b, _)) => a == b,
            (Pattern::Str(a, _), Pattern::Str(b, _)) => a == b,
            _ => false,
        };
        let mut found: Vec<&Pattern> = Vec::new();
        for r in rows.iter().filter(|r| !r.any(j)) {
            let p = &r.patterns[j];
            if !matches!((number, p), (true, Pattern::Int(..)) | (false, Pattern::Str(..))) {
                return self.disagree(
                    p.span(),
                    "patterns of one place: expected all numbers, all strings or all constructors, found different kinds in the arms"
                        .into(),
                );
            }
            if !found.iter().any(|q| same(q, p)) {
                found.push(p);
            }
        }
        let (place, others) = (&places[j], without(places, j));
        let rest = rows.iter().filter(|r| r.any(j)).map(|r| r.at(j, place, Vec::new())).collect();
        let mut value = self.rows(&others, rest, tests + found.len());
        for (i, literal) in found.iter().enumerate().rev() {
            let sub = rows.iter().filter(|r| r.any(j) || same(&r.patterns[j], literal)).map(|r| r.at(j, place, Vec::new())).collect();
            let then_ = self.rows(&others, sub, tests + i + 1);
            let kind =
                ExprKind::If { cond: Box::new(test(place, literal)), with_name: None, then_: Box::new(then_), else_: Box::new(value) };
            value = Expr { kind, span: self.whole };
        }
        value
    }
}

/// `place == literal`.
fn test(place: &Expr, literal: &Pattern) -> Expr {
    let span = literal.span();
    let place = Expr { span, ..place.clone() };
    let kind = match literal {
        Pattern::Str(bytes, _) => {
            let args = vec![place, Expr { kind: ExprKind::Str(bytes.clone()), span }];
            let callee = Box::new(Expr { kind: ExprKind::Name(STR_EQ.into()), span });
            ExprKind::Call { callee, groups: vec![ArgGroup::new(args, span)] }
        }
        Pattern::Int(n, _) => {
            ExprKind::Binary { ops: vec![(BinOp::Eq, span)], operands: vec![place, Expr { kind: ExprKind::Int(*n), span }] }
        }
        _ => ExprKind::Hole,
    };
    Expr { kind, span }
}

fn without(places: &[Expr], j: usize) -> Vec<Expr> {
    places.iter().enumerate().filter(|(i, _)| *i != j).map(|(_, p)| p.clone()).collect()
}

/// The number of nodes of `e`, and how deep they are nested.
pub fn size(e: &Expr) -> (usize, usize) {
    let (mut n, mut deepest) = (0, 0);
    let mut levels = vec![vec![e]];
    while let Some(todo) = levels.last_mut() {
        let Some(e) = todo.pop() else {
            levels.pop();
            continue;
        };
        n += 1;
        deepest = deepest.max(levels.len());
        let mut todo = Vec::new();
        match &e.kind {
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Name(_)
            | ExprKind::Type(_)
            | ExprKind::Hole
            | ExprKind::Str(_)
            | ExprKind::Own
            | ExprKind::Auto
            | ExprKind::LeftOut
            | ExprKind::Global(_)
            | ExprKind::Float(_) => {}
            ExprKind::Loop { vars, ret, ends, body } => {
                todo.extend(ends.measure());
                todo.extend(vars.iter().flat_map(|v| [&v.ty, &v.init]));
                todo.extend([&**ret, &**body]);
            }
            ExprKind::Continue { args, .. } => todo.extend(args),
            ExprKind::Break { value } => todo.push(value),
            ExprKind::Call { callee, groups } => {
                todo.push(callee);
                todo.extend(groups.iter().flat_map(|g| &g.args));
            }
            ExprKind::Binary { operands, .. } | ExprKind::Logic { operands, .. } | ExprKind::Text(operands) => todo.extend(operands),
            ExprKind::Neg { operand, .. } | ExprKind::Not { operand, .. } => todo.push(operand),
            ExprKind::Field { scrut: e, .. } | ExprKind::Try { value: e, .. } | ExprKind::Condition(e) | ExprKind::Holds(e) => todo.push(e),
            ExprKind::List(e) => todo.push(e),
            ExprKind::At { base, index } => todo.extend([&**base, &**index]),
            ExprKind::Pi { dom, cod, .. } => todo.extend([&**dom, &**cod]),
            ExprKind::Lam { params, body, .. } => {
                todo.extend(params.iter().map(|p| &p.ty));
                todo.push(body);
            }
            ExprKind::Block(b) => {
                for s in &b.stmts {
                    match s {
                        Stmt::Let { ty, val, .. } => todo.extend(ty.iter().chain([val])),
                        Stmt::Expr { expr, .. } | Stmt::Spawn { call: expr, .. } => todo.push(expr),
                        Stmt::Par { branches, .. } => todo.extend(branches.iter().flat_map(|b| b.ty.iter().chain([&b.val]))),
                    }
                }
                todo.push(&b.tail);
            }
            ExprKind::Match(m) => {
                todo.push(&m.scrut);
                todo.extend(&m.returns);
                todo.extend(m.arms.iter().map(|a| &a.body));
            }
            ExprKind::If { cond, then_, else_, .. } => todo.extend([&**cond, &**then_, &**else_]),
            ExprKind::Rename { body, .. } => todo.push(body),
            ExprKind::Short(s) => todo.extend(s.parts()),
            ExprKind::Provide(p) => {
                for g in &p.given {
                    todo.extend(&g.service.args);
                    match &g.by {
                        By::Ops(ops) => todo.extend(ops.iter().map(|o| &o.body)),
                        By::Named(_, args) => todo.extend(args),
                    }
                }
                todo.push(&p.body);
            }
        }
        if !todo.is_empty() {
            levels.push(todo);
        }
    }
    (n, deepest)
}
