//! The bodies of functions against their text (docs/LANGUAGE.md 9.6). [`crate::forms`] reads a body, and here it is walked along the
//! term that was checked. Nothing is elaborated a second time: each node of the term is what the text says at this place, or it is one
//! of the following, which the text does not show.
//!
//! - A proof, an `auto`, and a first argument that follows from the others: both checkers have verified their types.
//! - A change into a refinement or out of it (5.11): the value is the same.
//! - A `let` that the parser or the kernel made. Its value is compared where its variable stands in the text. One that calls a
//!   proc, runs a loop or ends the function with a failure has to stand there once, in the order of the text ([`Made`]).
//! - The test of a sum (5.13), which has to be that of a sum in the same statement.
//! - A variable of a loop that carries an owned one from outside to a `break` (6.6). Each round passes it on.
//! - What a `?` frees (6.9). That it is each owned variable once is what both ownership checkers verify.

use std::rc::Rc;

use vow_core::builtins::*;
use vow_core::{Decl, Ends, FnKind, Mult, Name, Overflow, Rounds, Run, Span, Term, TermRef};

use crate::env::{head_of, spine};
use crate::forms::{BodyText, Branch, Piece, Provided, Runs, State, Through};
use crate::freeing::{is_result, is_success};
use crate::machine::Machine;
use crate::print::print;
use crate::read::{At, Expr, Param, Says};
use crate::statement::{arguments, found, is_fact, is_global, two_arms, Look, Means};
use crate::FUEL;

/// What the value of a `let` that the text does not show does when it is computed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Does {
    /// Nothing that could be seen.
    Nothing,
    /// It calls a proc or runs a loop.
    Runs,
    /// It ends the program if a sum does not fit (5.13).
    Tests,
    /// It computes a sum or calls a function, which can end the program. No proc sees that it does, but where it does is seen.
    Stops,
    /// The value of an `e?`: what is behind it runs only after a success.
    Passes,
}

/// A variable that the text does not show.
#[derive(Clone, Debug)]
pub(crate) struct Made {
    level: usize,
    does: Does,
    /// Whether the text that it stands for was found.
    met: bool,
    /// Of an `e?` the value that was looked at, and the number of variables around it.
    of: Option<(TermRef, usize)>,
}

/// Which of the variables that the text does not show were found up to some place.
pub(crate) struct Met {
    lets: Vec<bool>,
    equal: usize,
}

/// What the value is for that is compared next.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) enum End {
    #[default]
    Value,
    /// It is at the end of the body of the innermost loop.
    Round,
}

/// A loop around what is compared.
pub(crate) struct Round {
    /// The variables that carry what a `break` consumes, which come first.
    carried: Vec<usize>,
    /// The level of the first variable that is written.
    first: usize,
    written: usize,
    /// The proofs behind these.
    facts: usize,
    /// How many of the last variables a `continue` can leave out, since they are proofs (6.6).
    left: usize,
    /// Whether each of the written ones is ghost.
    ghosts: Vec<bool>,
    each: Option<Each>,
}

/// Of a `for`: how its rounds follow on each other.
struct Each {
    /// Whether a value goes from one round to the next.
    value: bool,
    /// The last number of `a..=b`, if it is one, and the number of variables around it.
    last: Option<(TermRef, usize)>,
}

/// A field of a value that was taken apart: its level, its name, and the value with the number of variables around it.
pub(crate) struct Part {
    level: usize,
    field: Name,
    of: TermRef,
    depth: usize,
}

/// The first difference that was found: the one that is furthest in the text.
pub(crate) struct Difference {
    pub at: usize,
    pub end: usize,
    /// What was checked.
    pub checked: String,
}

impl Difference {
    /// What the text says there, on one line and not too long. Brackets behind its last word are none of its words.
    pub fn written(&self, text: &BodyText) -> String {
        let of = |at: usize| at.checked_sub(text.from);
        let all = of(self.at).zip(of(self.end)).and_then(|(a, b)| text.text.get(a..b)).unwrap_or_default();
        let mut out = String::new();
        let mut open = Vec::new();
        for c in crate::read::words(all).chars() {
            if out.len() >= 60 {
                out.push_str("..");
                return out;
            }
            match c {
                '(' => open.push(')'),
                '[' => open.push(']'),
                '{' => open.push('}'),
                ')' | ']' | '}' => drop(open.pop()),
                _ => {}
            }
            out.push(c);
        }
        out.extend(open.into_iter().rev());
        out
    }
}

/// A service that is given (5.10).
pub(crate) struct Given<'p, 's> {
    pub name: String,
    /// The level of each operation. The real ones have none.
    pub levels: Vec<Option<usize>>,
    /// The types that the real ones get.
    pub types: &'p [Expr<'s>],
}

/// What is known where a part of a body is compared.
#[derive(Default)]
pub(crate) struct Inside<'p, 's> {
    /// Whether a body is compared, and not a statement.
    pub on: bool,
    pub overflow: Overflow,
    /// Whether what is compared is computed when the program runs.
    pub runs: bool,
    pub end: End,
    lets: Vec<Made>,
    /// The levels of those whose value is compared around this, each with the number of `lets` there.
    open: Vec<(usize, usize)>,
    /// The first of `lets` that belongs to the innermost branch, statement or function.
    base: usize,
    /// The innermost statement, and the first of `lets` that is not in front of its block.
    statement: Option<(*const (), usize)>,
    rounds: Vec<Round>,
    parts: Vec<Part>,
    /// The services that are given here, the innermost last.
    pub services: Vec<Given<'p, 's>>,
    /// Whether the order in which something is found is that of the rule and not that of the text ([`Look::in_order`]).
    unordered: bool,
    /// In a branch of a `par let`: the number of `lets` in front of it, and that of `open`.
    pub beside: Option<(usize, usize)>,
    pub furthest: Option<Difference>,
    /// Whether there is a `?` in the body.
    tries: bool,
    pub text: Option<BodyText<'s>>,
}

impl Inside<'_, '_> {
    /// In a file whose sums do `overflow` when they do not fit.
    pub fn of(overflow: Overflow) -> Self {
        Inside { overflow, ..Inside::default() }
    }
}

/// A value that has more than one form in a term: one that was taken apart to look at it, and is put together again.
#[derive(Debug)]
pub(crate) enum Whole<'p, 's> {
    /// A variable, or one of several for the same value.
    Levels(Vec<usize>),
    /// The value of this text, in which the first so many names are in scope, or one of these variables.
    Text(&'p Expr<'s>, usize, Vec<usize>),
    /// A constructor with these fields, or one of the forms before.
    Ctor(Box<Whole<'p, 's>>, Name, Vec<Rc<Whole<'p, 's>>>),
    /// The element of this value at the number that is the variable of this level.
    Element(&'p Expr<'s>, usize, usize),
}

/// The numbers and texts in `e` that say where it is: the first and the last.
fn ends_of(e: &Expr, text: &BodyText) -> Option<(usize, usize)> {
    let mut found: Option<(usize, usize)> = None;
    let mut add = |a: usize, b: usize| found = Some(found.map_or((a, b), |(x, y)| (x.min(a), y.max(b))));
    leaves(e, text, &mut add);
    found
}

fn leaves(e: &Expr, text: &BodyText, add: &mut dyn FnMut(usize, usize)) {
    let name = |n: &str| {
        let at = (n.as_ptr() as usize).checked_sub(text.text.as_ptr() as usize)?;
        (at + n.len() <= text.text.len()).then_some((text.from + at, text.from + at + n.len()))
    };
    let word = |at: usize| {
        let rest = at.checked_sub(text.from).and_then(|at| text.text.get(at..)).unwrap_or_default();
        let len = rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.').unwrap_or(rest.len());
        (at, at + len.max(1))
    };
    let mut put = |n: &str| {
        if let Some((a, b)) = name(n) {
            add(a, b);
        }
    };
    match e {
        Expr::Name(path) => path.iter().for_each(|n| put(n)),
        Expr::Int(_, At(at)) | Expr::Float(_, At(at)) | Expr::Text(_, At(at)) => {
            let (a, b) = word(*at);
            add(a, b);
        }
        Expr::Field(of, n) => {
            put(n);
            leaves(of, text, add);
        }
        Expr::Named(n, of) => {
            put(n);
            leaves(of, text, add);
        }
        Expr::Let { name, val, body, .. } => {
            put(name);
            leaves(val, text, add);
            leaves(body, text, add);
        }
        Expr::Lambda(binders, body) => {
            binders.iter().for_each(|b| put(b.name));
            leaves(body, text, add);
        }
        Expr::Match { on, arms, .. } => {
            leaves(on, text, add);
            arms.iter().for_each(|a| leaves(&a.body, text, add));
        }
        Expr::Call(f, args) => {
            leaves(f, text, add);
            args.iter().for_each(|a| leaves(a, text, add));
        }
        Expr::List(all) => all.iter().for_each(|a| leaves(a, text, add)),
        Expr::At(a, b) | Expr::Two(_, a, b) => {
            leaves(a, text, add);
            leaves(b, text, add);
        }
        Expr::Within { value, lo, hi, .. } => [value, lo, hi].into_iter().for_each(|e| leaves(e, text, add)),
        Expr::Among(a, _) | Expr::Apart(a) => leaves(a, text, add),
        Expr::Not(a) | Expr::Minus(a) => {
            // The sign has no place of its own: it is the one in front.
            let mut first = usize::MAX;
            leaves(a, text, &mut |at, end| {
                first = first.min(at);
                add(at, end);
            });
            let before = first.checked_sub(text.from).and_then(|at| text.text.get(..at)).unwrap_or_default();
            if let Some(at) = before.trim_end_matches(|c: char| c == '(' || c.is_whitespace()).len().checked_sub(1) {
                if matches!(before.as_bytes()[at], b'!' | b'-') {
                    add(text.from + at, text.from + at + 1);
                }
            }
        }
        Expr::With(of, new) => {
            leaves(of, text, add);
            new.iter().for_each(|(_, e)| leaves(e, text, add));
        }
        Expr::If { cond, yes, no, .. } => [cond, yes, no].into_iter().for_each(|e| leaves(e, text, add)),
        Expr::Runs(r) => r.parts(&mut |e| leaves(e, text, add)),
        Expr::Type(_) | Expr::Own | Expr::Auto | Expr::Unit | Expr::Arrow(..) | Expr::Proc(..) => {}
    }
}

/// How many `?` stand in `e` before its next sequence point (3.6).
fn tries(e: &Expr) -> usize {
    let all = |es: &[&Expr]| es.iter().map(|e| tries(e)).sum();
    match e {
        Expr::Call(f, args) => tries(f) + args.iter().map(tries).sum::<usize>(),
        Expr::Named(_, a) | Expr::Field(a, _) | Expr::Not(a) | Expr::Minus(a) | Expr::Among(a, _) | Expr::Apart(a) => tries(a),
        Expr::At(a, b) => all(&[a, b]),
        Expr::Two("&&" | "||", a, _) => tries(a),
        Expr::Two(_, a, b) => all(&[a, b]),
        Expr::Within { value, lo, hi, .. } => all(&[value, lo, hi]),
        Expr::With(of, new) => tries(of) + new.iter().map(|(_, e)| tries(e)).sum::<usize>(),
        Expr::Let { val, .. } => tries(val),
        Expr::If { cond, .. } => tries(cond),
        Expr::Match { on, .. } => tries(on),
        Expr::Runs(r) => match &**r {
            Runs::Try(e) => 1 + tries(e),
            Runs::Values(pieces) => pieces.iter().map(|p| if let Piece::Value(e) = p { tries(e) } else { 0 }).sum(),
            Runs::Loop { states, .. } => states.iter().filter_map(|s| s.first.as_ref()).map(tries).sum(),
            Runs::For { through, carried, .. } => {
                let first = carried.as_ref().map_or(0, |(.., e)| tries(e));
                first
                    + match through {
                        Through::Range { lo, hi, .. } => all(&[lo, hi]),
                        Through::Elements(e) => tries(e),
                    }
            }
            Runs::Continue(args) => args.iter().map(tries).sum(),
            Runs::Break(e) => e.as_ref().map_or(0, tries),
            Runs::Par(branches, _) => branches.iter().map(|b| tries(b.value().0)).sum(),
            Runs::Spawn(call, _) => tries(call),
            Runs::Provide(all, _) => {
                let args = all.iter().map(|p| if let Provided::With { args, .. } = p { args.as_slice() } else { &[] });
                args.flatten().map(tries).sum()
            }
        },
        _ => 0,
    }
}

/// Whether a `?` is anywhere in `e`.
fn has_try(e: &Expr) -> bool {
    finds(e, &|e| matches!(e, Expr::Runs(r) if matches!(**r, Runs::Try(_))).then_some(true))
}

/// Whether an `e?` in `e` leaves the function around `e`.
pub(crate) fn tries_out(e: &Expr) -> bool {
    finds(e, &|e| match e {
        Expr::Lambda(..) => Some(false),
        Expr::Runs(r) => match &**r {
            Runs::Try(_) => Some(true),
            // An operation that is written out is the body of a function, too.
            Runs::Provide(all, body) => {
                Some(tries_out(body) || all.iter().any(|p| matches!(p, Provided::With { args, .. } if args.iter().any(tries_out))))
            }
            _ => None,
        },
        _ => None,
    })
}

/// Whether `f` says yes for `e` or for a part of it. It answers for a whole part, or not at all.
fn finds(e: &Expr, f: &dyn Fn(&Expr) -> Option<bool>) -> bool {
    if let Some(answer) = f(e) {
        return answer;
    }
    let any = |all: &[&Expr]| all.iter().any(|e| finds(e, f));
    match e {
        Expr::Runs(r) => {
            let mut found = false;
            r.parts(&mut |e| found = found || finds(e, f));
            found
        }
        Expr::Call(g, args) => finds(g, f) || args.iter().any(|a| finds(a, f)),
        Expr::List(all) => all.iter().any(|a| finds(a, f)),
        Expr::Named(_, a) | Expr::Field(a, _) | Expr::Not(a) | Expr::Minus(a) | Expr::Among(a, _) | Expr::Apart(a) => finds(a, f),
        Expr::At(a, b) | Expr::Two(_, a, b) => any(&[a, b]),
        Expr::Within { value, lo, hi, .. } => any(&[value, lo, hi]),
        Expr::With(of, new) => finds(of, f) || new.iter().any(|(_, e)| finds(e, f)),
        Expr::Lambda(_, body) => finds(body, f),
        Expr::Let { val, body, .. } => any(&[val, body]),
        Expr::If { cond, yes, no, .. } => any(&[cond, yes, no]),
        Expr::Match { on, arms, .. } => finds(on, f) || arms.iter().any(|a| finds(&a.body, f)),
        _ => false,
    }
}

/// `t` where `n` variables more are around it.
pub(crate) fn deeper(t: &TermRef, n: usize) -> Option<TermRef> {
    if n == 0 {
        return Some(t.clone());
    }
    Machine::new(&crate::env::Globals::default(), FUEL, Span::NONE).shift(t, u32::try_from(n).ok()?).ok()
}

/// `t` without the innermost `n` variables, if it mentions none of them.
fn outside(t: &TermRef, n: usize) -> Option<TermRef> {
    Machine::new(&crate::env::Globals::default(), FUEL, Span::NONE).outside(t, u32::try_from(n).ok()?).ok()?
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    /// Whether `t`, the term that was checked, is the body `e` of a function with the result `ret`. The parameters are in scope.
    pub(crate) fn body(&mut self, (e, text): (&'p Expr<'s>, BodyText<'s>), t: &TermRef, runs: bool) -> bool {
        self.inside.on = true;
        self.inside.text = Some(text);
        self.inside.runs = runs;
        self.inside.tries = has_try(e);
        self.looked = 0;
        let same = self.same(e, t);
        self.inside.on = false;
        same
    }

    /// Notes that `e` is not `t`, if this is further in the text than what was noted before.
    pub(crate) fn differs(&mut self, e: &Expr, t: &TermRef) {
        let Some(text) = self.inside.text else { return };
        let Some((at, end)) = ends_of(e, &text) else { return };
        if self.inside.furthest.as_ref().is_some_and(|d| d.at >= at) {
            return;
        }
        let mut names = vec!["_".to_string(); self.depth];
        for (n, m) in &self.names {
            if let Means::Variable(level) = m {
                names[*level] = n.to_string();
            }
        }
        self.inside.furthest = Some(Difference { at, end, checked: print(t, &names, 60) });
    }

    /// Compares with `f` in a part that is computed when the program runs only if the part around it is, and if `runs`.
    pub(crate) fn computed_if<T>(&mut self, runs: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.inside.runs;
        self.inside.runs &= runs;
        let r = f(self);
        self.inside.runs = outer;
        r
    }

    /// Compares with `f` in a branch: what is computed before it stands in front of it in the text.
    pub(crate) fn branch<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.inside.base, self.inside.lets.len());
        let r = f(self);
        self.inside.base = outer;
        r
    }

    /// Whether each call, loop and test of a statement was found in its text. In a block that is a part of a statement those that the
    /// statement has come before the block.
    pub(crate) fn settled(&self) -> bool {
        let from = self.inside.statement.map_or(0, |(_, from)| from);
        self.inside.lets[self.inside.base.max(from)..].iter().all(|m| m.met)
    }

    /// Compares with `f` the statement `e`, which can be the first one of a block.
    pub(crate) fn statement<T>(&mut self, e: &'p Expr<'s>, f: impl FnOnce(&mut Self) -> T) -> T {
        let at: *const Expr<'s> = e;
        if !self.inside.on || self.inside.statement.is_some_and(|(of, _)| of == at.cast()) {
            return f(self);
        }
        let outer = self.inside.statement.replace((at.cast(), self.inside.lets.len()));
        let r = f(self);
        self.inside.statement = outer;
        r
    }

    // ----- what the text does not show ----------------------------------------------

    /// Whether the `let` with this name and value is none of the text `e`.
    pub(crate) fn is_made(&self, name: &str, val: &TermRef, e: &Expr) -> bool {
        if name.starts_with('%') {
            return true;
        }
        // An argument that a condition mentions, too, has the name of its parameter.
        let is_statement = match e {
            Expr::Let { .. } => true,
            Expr::Runs(r) if matches!(**r, Runs::Par(..) | Runs::Spawn(..) | Runs::Provide(..)) => true,
            // Behind the last expression of a `for` without a value something follows.
            _ => self.inside.end == End::Round && name == "_",
        };
        if self.inside.on && !is_statement {
            return true;
        }
        if !self.inside.on || name != "_" || !self.is_test(val) {
            return false;
        }
        // The program can call it, too (5.13).
        let called = |f: &Expr| matches!(f, Expr::Name(p) if is_global(head_of(val), &p.join(".")));
        !matches!(e, Expr::Let { val, .. } if matches!(&**val, Expr::Call(f, _) if called(f)))
    }

    /// Whether `t` is a `let` with a fact that a proof behind it takes, and that the text `e` does not have. It is ghost and has no name,
    /// so it does nothing and nothing in the text can mean it.
    pub(crate) fn is_found_fact(&mut self, e: &'p Expr<'s>, t: &TermRef) -> bool {
        let Term::Let { name, mult: Mult::Ghost, val, .. } = &**t else { return false };
        if !self.inside.on || **name != *"_" {
            return false;
        }
        let Expr::Let { ghost: true, val: written, .. } = e else { return true };
        let (met, furthest, end) = (self.met(), self.inside.furthest.take(), std::mem::take(&mut self.inside.end));
        let is_written = self.computed_if(false, |l| l.same(written, val));
        (self.inside.furthest, self.inside.end) = (furthest, end);
        self.forget(&met);
        !is_written
    }

    /// Whether `t` is the body `e` of a law of an instance: its proof has a `let` of its own, and behind it the kernel proves the
    /// law as it is written for the type (5.14).
    pub(crate) fn is_law(&mut self, e: &'p Expr<'s>, t: &TermRef) -> bool {
        let Term::Let { name, mult: Mult::Ghost, val, body, .. } = &**t else { return false };
        self.inside.on && !self.inside.runs && **name == *"proof" && proves(body) && self.same(e, val)
    }

    pub(crate) fn is_test(&self, t: &TermRef) -> bool {
        matches!(head_of(t), Term::Global { name, .. } if OVERFLOWING.iter().any(|o| *o.must_fit == **name))
    }

    /// What the value `t` does when it is computed.
    fn does(&self, t: &TermRef) -> Does {
        if self.is_test(t) {
            Does::Tests
        } else if self.calls(t, 0) {
            Does::Runs
        } else if self.may_stop(t) {
            Does::Stops
        } else {
            Does::Nothing
        }
    }

    /// Whether `t`, below `inner` more variables than are in scope, calls a proc or runs a loop.
    fn calls(&self, t: &TermRef, inner: usize) -> bool {
        match &**t {
            Term::Loop { .. } | Term::Continue { .. } | Term::Break { .. } => true,
            Term::Global { name, .. } => self.is_proc(name) == Some(0),
            Term::App { .. } => {
                let (head, args) = spine(t);
                let of_head = match &*head {
                    Term::Global { name, .. } => self.is_proc(name).is_some_and(|n| n <= args.len()),
                    // One that is bound in here is called only by a `provide`.
                    Term::Var { idx, .. } => match (*idx as usize).checked_sub(inner) {
                        Some(i) => self.is_proc_variable(i),
                        None => true,
                    },
                    _ => self.calls(&head, inner),
                };
                of_head || args.iter().any(|a| self.calls(a, inner))
            }
            Term::Let { mult, val, body, .. } => (*mult != Mult::Ghost && self.calls(val, inner)) || self.calls(body, inner + 1),
            Term::Match { scrut, eq_name, arms, .. } => {
                let more = usize::from(eq_name.is_some());
                self.calls(scrut, inner) || arms.iter().any(|a| self.calls(&a.body, inner + a.binders.len() + more))
            }
            Term::EqElim { base, .. } => self.calls(base, inner),
            _ => false,
        }
    }

    /// Whether computing `t`, which calls no proc, can end the program. Each call of a function is taken for one that can: whether its body
    /// has a sum is not looked for, since no rule of the language depends on that. What a lambda does it does when it is called.
    fn may_stop(&self, t: &TermRef) -> bool {
        match &**t {
            Term::Global { .. } | Term::App { .. } => {
                let (head, args) = spine(t);
                let Term::Global { name, .. } = &*head else {
                    // A variable that is a function, or what a match gives.
                    return !args.is_empty() || !matches!(&*head, Term::Var { .. } | Term::Lam { .. }) && self.may_stop(&head);
                };
                let of_args = |ghosts: &[bool]| args.iter().enumerate().any(|(i, a)| ghosts.get(i) != Some(&true) && self.may_stop(a));
                if OVERFLOWING.iter().any(|o| [o.or_stop, o.must_fit].contains(&&**name)) {
                    return true;
                }
                if BUILTINS.iter().any(|(b, _)| *b == &**name) {
                    // The third argument is a proof.
                    return of_args(&[false, false, true]);
                }
                match (self.declared)(name) {
                    // A constant is computed by the compiler, and a function without its arguments is only passed on.
                    Some(d @ (Decl::Fn(_) | Decl::Rec(_))) => {
                        d.fns().any(|f| f.name == *name && !f.constant && (f.params.is_empty() || !args.is_empty()))
                    }
                    Some(Decl::Extern(e)) => e.params.is_empty() || !args.is_empty(),
                    Some(Decl::Data(d)) => {
                        let ctor = d.ctors.iter().find(|c| name.strip_prefix(&*d.name).and_then(|n| n.strip_prefix('.')) == Some(&*c.name));
                        ctor.is_some_and(|c| {
                            let fields = c.fields.iter().map(|f| f.mult == Mult::Ghost);
                            of_args(&vec![true; d.params.len()].into_iter().chain(fields).collect::<Vec<_>>())
                        })
                    }
                    _ => false,
                }
            }
            Term::Let { mult, val, body, .. } => (*mult != Mult::Ghost && self.may_stop(val)) || self.may_stop(body),
            Term::Match { scrut, arms, .. } => self.may_stop(scrut) || arms.iter().any(|a| self.may_stop(&a.body)),
            Term::EqElim { base, .. } => self.may_stop(base),
            _ => false,
        }
    }

    /// The number of parameters of the proc `name`.
    fn is_proc(&self, name: &str) -> Option<usize> {
        if let Some((_, GlobalKind::Proc { params })) = BUILTINS.iter().find(|(b, _)| *b == name) {
            return Some(*params as usize);
        }
        match (self.declared)(name)? {
            d @ (Decl::Fn(_) | Decl::Rec(_)) => d.fns().find(|f| *f.name == *name && f.kind == FnKind::Proc).map(|f| f.params.len()),
            Decl::Extern(e) => (e.kind == FnKind::Proc).then_some(e.params.len()),
            _ => None,
        }
    }

    /// Whether the variable `idx` is a proc.
    fn is_proc_variable(&self, idx: usize) -> bool {
        let Some(level) = self.depth.checked_sub(idx + 1) else { return false };
        let mut ty = self.types[level].clone();
        while let Some(Term::Pi { cod, .. }) = ty.as_deref() {
            ty = Some(cod.clone());
        }
        // What an equation or an arm binds has no type here, and is no function.
        matches!(ty.as_deref(), Some(Term::App { fun, .. }) if is_global(fun, PROC))
    }

    /// Whether `of` accepts what is under the variable at `level`, which was just bound to `val`: it has to find the text of a value that does
    /// something. A ghost one is not computed, and of one that is a proof only procs and the test of a sum are.
    pub(crate) fn with_made(
        &mut self,
        level: usize,
        (mult, is_proof, val): (Mult, bool, &TermRef),
        of: impl FnOnce(&mut Self) -> bool,
    ) -> bool {
        if !self.inside.on {
            return of(self);
        }
        // The value has one variable less around it.
        let does = {
            let (ty, value) = (self.types.pop(), self.values.pop());
            self.depth -= 1;
            let does = match self.does(val) {
                _ if mult == Mult::Ghost => Does::Nothing,
                Does::Stops if is_proof || !self.inside.runs => Does::Nothing,
                does => does,
            };
            self.depth += 1;
            self.types.extend(ty);
            self.values.extend(value);
            does
        };
        self.under(Made { level, does, met: does == Does::Nothing, of: None }, of)
    }

    fn under(&mut self, made: Made, of: impl FnOnce(&mut Self) -> bool) -> bool {
        self.inside.lets.push(made);
        let same = of(self);
        self.inside.lets.pop().is_some_and(|m| m.met) && same
    }

    /// Notes that the text of the variable at `level` was found. Whether it may stand there: what a value does happens once, and in the order
    /// of the text. One that can only end the program does so in the same branch, and not before something that stands to the left of it. It
    /// may come after what stands to the right of it (7.3).
    pub(crate) fn meets(&mut self, level: usize) -> bool {
        let inside = &self.inside;
        let Some(i) = inside.lets.iter().position(|m| m.level == level) else { return true };
        match inside.lets[i].does {
            Does::Nothing => return true,
            Does::Stops => return self.meets_stop(i),
            _ => {}
        }
        // In the value of one of them its own come before those that stand behind it.
        let before = |(k, m): (usize, &Made)| {
            m.met || inside.open.iter().any(|(level, n)| m.level == *level || (k < *n && *n <= i && m.level > *level))
        };
        let in_order = inside.unordered || (0..i).skip(inside.base).all(|k| before((k, &inside.lets[k])));
        if i < inside.base || inside.lets[i].met || !in_order {
            return false;
        }
        self.inside.lets[i].met = true;
        true
    }

    /// The same for the `i`th one, which can only end the program. Its text can stand in more than one place, and the first of them counts. A
    /// text of which nothing is computed is none of them. That no effect to the left of it comes later is seen when that one is met.
    fn meets_stop(&mut self, i: usize) -> bool {
        let inside = &mut self.inside;
        if inside.lets[i].met || !inside.runs {
            return true;
        }
        // A branch of a `par let` computes itself what calls no proc (7.4), but for what an argument that comes before all of them needs.
        let is_before = inside.beside.is_some_and(|(lets, open)| i < lets && inside.open.len() == open);
        inside.lets[i].met = i >= inside.base && !is_before;
        inside.lets[i].met
    }

    /// Whether `of` accepts the value of the variable at `level`, which the text does not show, and its text may stand here.
    pub(crate) fn meets_value(&mut self, level: usize, of: impl FnOnce(&mut Self, &TermRef) -> bool) -> bool {
        let Some(value) = self.value_of(level) else { return false };
        let n = self.inside.lets.len();
        self.inside.open.push((level, n));
        let same = of(self, &value);
        self.inside.open.pop();
        same && self.meets(level)
    }

    /// What was met so far, for a rule that can be tried in more than one way.
    pub(crate) fn met(&self) -> Met {
        Met { lets: self.inside.lets.iter().map(|m| m.met).collect(), equal: self.equal.len() }
    }

    pub(crate) fn forget(&mut self, met: &Met) {
        self.inside.lets.iter_mut().zip(&met.lets).for_each(|(m, was)| m.met = *was);
        self.equal.truncate(met.equal);
    }

    /// Runs `f`, which looks at a text that was compared, and keeps what was met before.
    pub(crate) fn once_more(&mut self, f: impl FnOnce(&mut Self) -> bool) -> bool {
        let met = self.met();
        self.inside.lets.iter_mut().for_each(|m| m.met = false);
        let unordered = std::mem::replace(&mut self.inside.unordered, true);
        let same = f(self);
        self.inside.unordered = unordered;
        self.forget(&met);
        same
    }

    /// The proof of a sum that is computed: the test in front of the statement, or one that was found. The test can stand behind a proc that comes
    /// later in the text (7.3), but not in front of one that comes before.
    pub(crate) fn fits(&mut self, proof: &TermRef) -> bool {
        let Term::Var { idx, .. } = &**proof else { return true };
        let Some(level) = self.depth.checked_sub(*idx as usize + 1) else { return false };
        let Some(i) = self.inside.lets.iter().position(|m| m.level == level && m.does == Does::Tests) else { return true };
        // A sum that wraps around has none.
        self.inside.overflow == Overflow::Trap && self.meets_stop(i)
    }

    /// Whether the term `t` may stand for a sum of the text that is computed with `how` of [`Sum`].
    pub(crate) fn may_sum(&self, how: Sum) -> bool {
        if !self.inside.runs {
            return true;
        }
        match how {
            Sum::Exact => true,
            Sum::Wraps => self.inside.overflow == Overflow::Wrap,
            Sum::Stops => self.inside.overflow == Overflow::Trap,
        }
    }

    /// Runs `f`, which compares `pairs` in another order than that of the text, in which they stand here. What they do is compared in this order.
    pub(crate) fn in_order(&mut self, pairs: &[(&'p Expr<'s>, &TermRef)], f: &mut dyn FnMut(&mut Self) -> bool) -> bool {
        let waits = self.inside.lets[self.inside.base..].iter().any(|m| !m.met && matches!(m.does, Does::Runs | Does::Passes));
        if !waits || self.inside.unordered {
            return f(self);
        }
        let before = self.met();
        if !pairs.iter().all(|(e, t)| self.same(e, t)) {
            return false;
        }
        let after = self.met();
        self.forget(&before);
        self.inside.unordered = true;
        let same = f(self);
        self.inside.unordered = false;
        same && self.met().lets == after.lets
    }

    /// `a && b && c`, or the same with `||`, of the operands `es`. One that calls a proc has a `let` in front of the statement:
    /// `let k = a; let p = if k { b } else { false }; k && p`. The first one, `k`, can stand for more than one operand.
    pub(crate) fn chain(&mut self, and: bool, es: &[Operand<'p, 's>], t: &TermRef) -> bool {
        let [first, more @ ..] = es else { return false };
        if more.is_empty() {
            return self.link(*first, t);
        }
        if let Term::Let { .. } = &**t {
            return self.under_made_up(t, &mut |l, t| l.chain(and, es, t));
        }
        if let Some(level) = self.made_up_variable(t) {
            return self.meets_value(level, |l, t| l.chain(and, es, t));
        }
        let Some((known, equation, second)) = short_cut(and, t) else { return false };
        if let Some(level) = self.first_variable(known) {
            // How many operands `k` stands for: all but `p` and those behind it. The last one can have the same form, so that this is
            // only likely.
            let behind = match short_cut(and, second) {
                Some((.., rest)) => 1 + std::iter::successors(short_cut(and, rest), |(.., r)| short_cut(and, r)).count(),
                None => 0,
            };
            let likely = (es.len() - 1).saturating_sub(behind);
            let all = std::iter::once(likely).chain((1..es.len()).filter(|k| *k != likely)).filter(|k| (1..es.len()).contains(k));
            for k in all {
                let met = self.met();
                if self.chain_of(and, &es[..k], known) && self.under_equation(equation, None, |l| l.behind(and, level, &es[k..], second)) {
                    return true;
                }
                self.forget(&met);
            }
        }
        // What the others do happens only behind the test, but for one that consumes something, which runs in any case (7.3):
        // `let a = ..; let b = ..; a && b`.
        self.link(*first, known)
            && self.under_equation(equation, None, |l| {
                let value = l.made_up_variable(second).and_then(|level| l.value_of(level));
                match value.is_some_and(|val| l.consumes(&val, 0, false) && !l.calls(&val, 0)) {
                    true => l.chain(and, more, second),
                    false => l.branch(|l| l.chain(and, more, second)),
                }
            })
    }

    /// The operands `es`, all that the variable `t` stands for.
    fn chain_of(&mut self, and: bool, es: &[Operand<'p, 's>], t: &TermRef) -> bool {
        self.made_up_variable(t).is_some_and(|level| self.meets_value(level, |l, t| l.chain(and, es, t)))
    }

    /// The variable that `t` is another name for.
    fn first_variable(&self, t: &TermRef) -> Option<usize> {
        let mut level = self.made_up_variable(t)?;
        while let Some(next) = self.value_of(level).and_then(|t| self.made_up_variable(&t)) {
            level = next;
        }
        Some(level)
    }

    /// The rest `es` of a chain, of which the first operand runs only if the variable `known` leaves the value open.
    fn behind(&mut self, and: bool, known: usize, es: &[Operand<'p, 's>], t: &TermRef) -> bool {
        if let Term::Let { .. } = &**t {
            return self.under_made_up(t, &mut |l, t| l.behind(and, known, es, t));
        }
        if let Some(level) = self.made_up_variable(t) {
            return self.meets_value(level, |l, t| l.behind(and, known, es, t));
        }
        let Some((part, equation, rest)) = short_cut(and, t) else { return false };
        match es {
            [e] => self.first_variable(part) == Some(known) && self.branch(|l| l.under_equation(equation, None, |l| l.link(*e, rest))),
            [e, more @ ..] => self.behind(and, known, &[*e], part) && self.under_equation(equation, None, |l| l.chain(and, more, rest)),
            [] => false,
        }
    }

    fn link(&mut self, e: Operand<'p, 's>, t: &TermRef) -> bool {
        // The text of a comparison has no `let` of its own.
        if matches!(&**t, Term::Let { .. }) && !matches!(e, Operand::Value(_)) {
            return self.under_made_up(t, &mut |l, t| l.link(e, t));
        }
        match e {
            Operand::Value(e) => self.same(e, t),
            Operand::From(value, lo) => {
                if let Some(level) = self.made_up_variable(t) {
                    return self.meets_value(level, |l, t| l.link(e, t));
                }
                let (_, args) = spine(t);
                let [.., from, of] = args.as_slice() else { return false };
                self.in_order(&[(value, of), (lo, from)], &mut |l| l.operator("<=", lo, value, t))
            }
            Operand::To(value, op, hi) => self.operator(op, value, hi, t),
        }
    }

    // ----- `?` ----------------------------------------------------------------------

    /// Whether the match `t` is what an `e?` in the text `e` stands for (6.9).
    pub(crate) fn is_passing(&self, e: &Expr, t: &TermRef) -> bool {
        let inside = &self.inside;
        if !inside.on || !inside.tries {
            return false;
        }
        let Term::Match { arms, .. } = &**t else { return false };
        if !is_result(arms.iter().map(|a| &a.ctor)) {
            return false;
        }
        let open = inside.lets[inside.base..].iter().filter(|m| m.does == Does::Passes && !m.met).count();
        tries(e) > open
    }

    /// Whether `of` accepts the arm for the success of the match `t`, and every other arm passes its failure on.
    pub(crate) fn passing(&mut self, t: &TermRef, of: &mut dyn FnMut(&mut Self, &TermRef) -> bool) -> bool {
        let Term::Match { scrut, scrut_ty, eq_name, arms, .. } = &**t else { return false };
        let Some(success) = arms.iter().find(|a| is_success(&a.ctor)) else { return false };
        // The value has at most one field (6.9).
        if success.mults.iter().filter(|m| **m != Mult::Ghost).count() > 1 {
            return false;
        }
        let around = self.depth;
        for a in arms.iter().filter(|a| a.ctor != success.ctor) {
            let first = self.depth;
            a.binders.iter().for_each(|_| self.bind("_", None));
            let same = self.under_equation(eq_name.as_ref(), None, |l| l.fails(&a.ctor, first, a.binders.len(), &a.body));
            self.unbind(a.binders.len());
            if !same {
                return false;
            }
        }
        let types = self.types_of_fields(scrut_ty.as_ref(), &success.ctor);
        for i in 0..success.binders.len() {
            self.bind("_", types.get(i).cloned().flatten().as_ref());
        }
        let field = success.mults.iter().position(|m| *m != Mult::Ghost).map(|i| around + i);
        // Without a field the value is `Unit.unit`, and the level is that of nothing.
        let made = Made { level: field.unwrap_or(usize::MAX), does: Does::Passes, met: false, of: Some((scrut.clone(), around)) };
        self.invented.extend(field);
        let same = self.under_equation(eq_name.as_ref(), None, |l| l.under(made, |l| of(l, &success.body)));
        if let Some(level) = field {
            self.invented.retain(|l| *l != level);
            self.equal.retain(|(of, ..)| *of != level);
        }
        self.unbind(success.binders.len());
        same
    }

    /// Whether `t` frees owned variables, the last one first, and gives the constructor `ctor` with the fields from the level `first` on. That
    /// it is the one of the result says the type of the function, or of the loop.
    fn fails(&mut self, ctor: &str, first: usize, fields: usize, t: &TermRef) -> bool {
        let mut t = t.clone();
        let mut bound = 0;
        let mut last = first;
        while let Term::Let { val, body, run: Run::Here, .. } = &*t.clone() {
            match self.frees(val) {
                Some(level) if level < last => last = level,
                _ => {
                    self.unbind(bound);
                    return false;
                }
            }
            self.bind("_", None);
            bound += 1;
            t = body.clone();
        }
        if !self.inside.rounds.is_empty() {
            let Term::Break { value, .. } = &*t.clone() else {
                self.unbind(bound);
                return false;
            };
            t = value.clone();
        }
        let (head, args) = spine(&t);
        let same_ctor = matches!(&*head, Term::Global { name, .. } if name.rsplit_once('.').is_some_and(|(_, c)| c == ctor));
        let rest = args.len().checked_sub(fields).map(|n| &args[n..]);
        let same = same_ctor
            && rest.is_some_and(|rest| {
                (first..)
                    .zip(rest)
                    .all(|(level, a)| matches!(&**a, Term::Var { idx, .. } if *idx as usize + level + 1 == self.depth) || self.proved(a))
            });
        self.unbind(bound);
        same
    }

    /// The variable in front of the statement whose value is that of `e`, the old value of a `with`. It is computed there also if nothing of it
    /// is left. A name needs none.
    pub(crate) fn old_value(&mut self, e: &'p Expr<'s>) -> Option<TermRef> {
        let mut levels: Vec<usize> = self.invented.iter().copied().filter(|l| *l < self.depth && self.values[*l].is_some()).collect();
        // One that was found is that of the same text further left, and one in front of the block around this can be that of a text further right.
        let from = self.inside.statement.map_or(0, |(_, from)| from).max(self.inside.base);
        let found = |level: usize| {
            let at = self.inside.lets.iter().position(|m| m.level == level);
            at.map(|i| (self.inside.lets[i].met && self.inside.lets[i].does != Does::Nothing, i < from))
        };
        levels.sort_by_key(|level| found(*level));
        for level in levels {
            let var = crate::env::var(u32::try_from(self.depth - level - 1).ok()?);
            let (met, furthest, unsure) = (self.met(), self.inside.furthest.take(), self.unsure.len());
            // It stands in front of a `par let`, too.
            let beside = self.inside.beside.take();
            let same = self.same(e, &var);
            (self.inside.furthest, self.inside.beside) = (furthest, beside);
            if same {
                return Some(var);
            }
            self.unsure.truncate(unsure);
            self.forget(&met);
        }
        None
    }

    /// Whether `t` is the value of the form `r`, if that is an `e?`.
    pub(crate) fn tried_there(&mut self, r: &'p Runs<'s>, t: &TermRef) -> bool {
        matches!(r, Runs::Try(e) if self.tried(e, t))
    }

    /// Whether `t` is the value of `e?`.
    fn tried(&mut self, e: &'p Expr<'s>, t: &TermRef) -> bool {
        let level = match &**t {
            Term::Var { idx, .. } => self.depth.checked_sub(*idx as usize + 1),
            _ if is_global(t, UNIT_UNIT) => Some(usize::MAX),
            _ => None,
        };
        let Some(level) = level else { return false };
        let base = self.inside.base;
        let of = self.inside.lets[base..].iter().find(|m| m.does == Does::Passes && !m.met && m.level == level);
        let Some((scrut, depth)) = of.and_then(|m| m.of.clone()) else { return false };
        let Some(scrut) = deeper(&scrut, self.depth - depth) else { return false };
        if !self.same(e, &scrut) {
            return false;
        }
        // Two without a field have the same level.
        let lets = &mut self.inside.lets;
        let Some(i) = (base..lets.len()).find(|i| lets[*i].does == Does::Passes && !lets[*i].met && lets[*i].level == level) else {
            return false;
        };
        if !self.inside.unordered && !lets[base..i].iter().all(|m| m.met) {
            return false;
        }
        lets[i].met = true;
        true
    }

    // ----- statements ---------------------------------------------------------------

    /// `let name = e?; rest`, where the variable of the pattern has the name: no `let` is in the term.
    pub(crate) fn bound_by_passing(&mut self, e: &'p Expr<'s>, t: &TermRef) -> Option<bool> {
        let end = self.inside.end;
        // With a type in the text, or without a name, it has a `let` of its own.
        let Expr::Let { name, ty: None, val, body: rest, .. } = e else { return None };
        if *name == "_" {
            return None;
        }
        let Expr::Runs(r) = &**val else { return None };
        let Runs::Try(of) = &**r else { return None };
        let base = self.inside.base;
        // Those that stand in `of` come first.
        let open: Vec<usize> = self.inside.lets[base..].iter().filter(|m| m.does == Does::Passes && !m.met).map(|m| m.level).collect();
        let level = *open.get(tries(of))?;
        if open.len() != tries(of) + 1 {
            return None;
        }
        if level == usize::MAX {
            return None;
        }
        let var = crate::env::var(u32::try_from(self.depth - 1 - level).ok()?);
        self.inside.end = End::Value;
        if !self.tried(of, &var) || !self.settled() {
            return Some(false);
        }
        self.names.push((name, Means::Variable(level)));
        self.invented.retain(|l| *l != level);
        let same = self.branch(|l| {
            l.inside.end = end;
            l.same(rest, t)
        });
        self.invented.push(level);
        self.names.pop();
        Some(same)
    }

    // ----- forms that only a body has -----------------------------------------------

    pub(crate) fn runs(&mut self, form: &'p Runs<'s>, t: &TermRef, end: End) -> bool {
        match form {
            Runs::Try(e) => self.tried(e, t),
            Runs::Values(pieces) => {
                let mut steps: Vec<Step<'p, 's>> = pieces.iter().map(Step::of).collect();
                self.text_of(&mut steps, t)
            }
            Runs::Loop { states, ret, conditions, measure, ends, body } => {
                self.rounds(states, (ret, conditions), (measure.as_ref(), *ends), body, t)
            }
            Runs::For { name, through, carried, conditions, body } => self.each(name, through, carried.as_ref(), conditions, body, t),
            // Only [`Self::at_round`] knows the loop.
            Runs::Continue(_) | Runs::Break(_) => false,
            Runs::Par(branches, rest) => self.par(branches, rest, t, end),
            Runs::Spawn(call, rest) => {
                let Term::Let { mult, ty, val, body, run: Run::Spawn, .. } = &**t else { return false };
                *mult != Mult::Ghost && self.same(call, val) && self.settled() && self.then("_", ty.as_ref(), val, rest, body, end)
            }
            Runs::Provide(all, body) => self.provide(all, &[], &mut Vec::new(), body, t),
        }
    }

    /// The rest of a block behind `let name = val;`.
    pub(crate) fn then(&mut self, name: &'p str, ty: Option<&TermRef>, val: &TermRef, rest: &'p Expr<'s>, t: &TermRef, end: End) -> bool {
        self.looked = 0;
        self.bind(name, ty);
        *self.values.last_mut().expect("just bound") = Some(val.clone());
        let same = self.branch(|l| {
            l.inside.end = end;
            l.same(rest, t)
        });
        self.unbind(1);
        same
    }

    /// `par let x = a, y = b; rest`: a `let` for each, all but the last one with the mark.
    fn par(&mut self, branches: &'p [Branch<'s>], rest: &'p Expr<'s>, t: &TermRef, end: End) -> bool {
        let mut t = t.clone();
        let mut bound = 0;
        let mut same = true;
        let mut passed = Vec::new();
        for (i, b) in branches.iter().enumerate() {
            let Term::Let { mult, ty, val, body, run, .. } = &*t.clone() else {
                same = false;
                break;
            };
            let mark = if i + 1 < branches.len() { Run::WithNext } else { Run::Here };
            // The `?` of a branch comes when all have ended.
            let (of, tried) = b.value();
            let same_ty = tried
                || match (&b.ty, ty) {
                    (Some(e), Some(ty)) => self.same_bound(e, ty, *mult, b.name),
                    (e, _) => e.is_none(),
                };
            // No branch sees the ones before it.
            let hidden = self.names.split_off(self.names.len() - bound);
            let outer = self.inside.beside.replace((self.inside.lets.len(), self.inside.open.len()));
            same = *run == mark && *mult != Mult::Ghost && same_ty && self.same(of, val);
            self.inside.beside = outer;
            self.names.extend(hidden);
            if !same {
                break;
            }
            let level = self.depth;
            self.bind(if tried { "_" } else { b.name }, ty.as_ref());
            *self.values.last_mut().expect("just bound") = Some(val.clone());
            bound += 1;
            if tried {
                passed.push((b, level));
            }
            t = body.clone();
        }
        same = same && self.settled() && self.branch(|l| l.after_par(&passed, rest, &t, end));
        self.unbind(bound);
        same
    }

    /// The failures of the branches `passed` of a `par let`, each with the level of its result, in the order of the text, and then `rest`.
    fn after_par(&mut self, passed: &[(&'p Branch<'s>, usize)], rest: &'p Expr<'s>, t: &TermRef, end: End) -> bool {
        let Some(((b, level), more)) = passed.split_first() else {
            self.inside.end = end;
            return self.same(rest, t);
        };
        let Term::Match { scrut, .. } = &**t else { return false };
        if !matches!(&**scrut, Term::Var { idx, .. } if *idx as usize + level + 1 == self.depth) {
            return false;
        }
        self.passing(t, &mut |l, t| {
            let Some(made) = l.inside.lets.last_mut() else { return false };
            made.met = true;
            let field = made.level;
            let mut t = t.clone();
            // `let x = Unit.unit;` without a field, and `let x: T = ..;` with a type.
            let lets = field == usize::MAX || b.ty.is_some();
            if lets {
                let Term::Let { ty, val, body, .. } = &*t.clone() else { return false };
                let is_it = if field == usize::MAX {
                    is_global(val, UNIT_UNIT)
                } else {
                    matches!(&**val, Term::Var { idx, .. } if *idx as usize + field + 1 == l.depth)
                };
                let same_ty = match (&b.ty, ty) {
                    (Some(e), Some(ty)) => l.same_bound(e, ty, Mult::Many, b.name),
                    (e, _) => e.is_none(),
                };
                if !is_it || !same_ty {
                    return false;
                }
                l.bind(b.name, ty.as_ref());
                *l.values.last_mut().expect("just bound") = Some(val.clone());
                t = body.clone();
            } else {
                l.names.push((b.name, Means::Variable(field)));
                l.invented.retain(|i| *i != field);
            }
            let same = l.branch(|l| l.after_par(more, rest, &t, end));
            if lets {
                l.unbind(1);
            } else {
                l.names.pop();
            }
            same
        })
    }

    // ----- loops --------------------------------------------------------------------

    /// The variables of the loop that the text does not show, which are the first `n`: each starts as an owned variable from outside,
    /// or is a proof about one.
    fn carried(&mut self, vars: &[vow_core::LoopVar]) -> Option<Vec<Option<usize>>> {
        let mut out = Vec::new();
        for v in vars {
            out.push(match &*v.init {
                Term::Var { idx, .. } => Some((self.depth).checked_sub(*idx as usize + 1)?),
                _ if v.mult == Mult::Ghost => None,
                _ => return None,
            });
        }
        Some(out)
    }

    /// Runs `f` under the variables `vars` of a loop, of which the text does not show the first ones.
    fn under_rounds(
        &mut self,
        vars: &[vow_core::LoopVar],
        names: &[&'p str],
        outer: &[Option<usize>],
        each: Option<Each>,
        f: impl FnOnce(&mut Self) -> bool,
    ) -> bool {
        let first = self.depth;
        let around = self.names.len();
        for (i, v) in vars.iter().enumerate() {
            let name = i.checked_sub(outer.len()).and_then(|i| names.get(i)).copied().unwrap_or("_");
            self.bind(name, Some(&v.ty));
        }
        // In the loop the name of the one outside means the one that is carried.
        let inner = self.names.split_off(around);
        let again: Vec<_> = self
            .names
            .iter()
            .filter_map(|(n, m)| {
                let Means::Variable(level) = m else { return None };
                let i = outer.iter().position(|o| *o == Some(*level))?;
                Some((*n, Means::Variable(first + i)))
            })
            .collect();
        let more = again.len();
        self.names.extend(again);
        self.names.extend(inner);
        let written = names.len();
        let facts = vars.len() - outer.len() - written;
        let carried = (first..first + outer.len()).collect();
        let ghosts = vars[outer.len()..].iter().map(|v| v.mult == Mult::Ghost).collect();
        let left = vars[outer.len()..].iter().rev().take_while(|v| v.mult == Mult::Ghost && is_fact(&v.ty)).count();
        self.inside.rounds.push(Round { carried, first: first + outer.len(), written, facts, left, ghosts, each });
        let same = self.branch(f);
        self.inside.rounds.pop();
        self.names.drain(around..around + more);
        self.unbind(vars.len());
        same
    }

    fn rounds(
        &mut self,
        states: &'p [State<'s>],
        (ret, conditions): (&'p Expr<'s>, &'p [Param<'s>]),
        (measure, ends): (Option<&'p Expr<'s>>, Ends),
        body: &'p Expr<'s>,
        t: &TermRef,
    ) -> bool {
        let Term::Loop { vars, ret: core_ret, ends: core_ends, body: core, .. } = &**t else { return false };
        let Some(more) = vars.len().checked_sub(states.len() + conditions.len()) else { return false };
        let Some(outer) = self.carried(&vars[..more]) else { return false };
        let own = &vars[more..];
        // The first values stand outside, each type and each proof behind the variables before it.
        for (s, v) in states.iter().zip(own) {
            let same_mult = crate::statement::same_mult(s.mult, v.mult);
            let same = same_mult
                && match &s.first {
                    Some(e) => self.computed_if(s.mult != Mult::Ghost, |l| l.same(e, &v.init)),
                    None => self.proved(&v.init),
                };
            if !same {
                return false;
            }
        }
        if !own[states.len()..].iter().all(|v| v.mult == Mult::Ghost && self.proved(&v.init))
            || !self.computed_if(false, |l| l.same(ret, core_ret))
        {
            return false;
        }
        let names: Vec<&'p str> = states.iter().map(|s| s.name).chain(conditions.iter().map(|c| c.name)).collect();
        let types: Vec<&'p Expr<'s>> = states.iter().map(|s| &s.ty).chain(conditions.iter().map(|c| &c.ty)).collect();
        if !self.types_of_rounds(vars, &names, &types, &outer) {
            return false;
        }
        let measured = |l: &mut Self| match (measure, ends, core_ends) {
            (Some(e), _, Rounds::By(m)) => l.computed_if(false, |l| l.same(e, m)),
            (Some(_), ..) => false,
            (None, Ends::Forever, ends) => matches!(ends, Rounds::Forever),
            // What the kernel found out about one that says nothing was checked with it.
            (None, _, ends) => !matches!(ends, Rounds::Forever),
        };
        let facts = conditions.len();
        self.under_rounds(vars, &names, &outer, None, |l| {
            // The conditions have names, too, and are proofs that a `continue` can leave out.
            if let Some(r) = l.inside.rounds.last_mut() {
                r.written -= facts;
                r.facts = facts;
            }
            l.at_its_end(|l| {
                measured(l) && {
                    l.inside.end = End::Round;
                    l.same(body, core)
                }
            })
        })
    }

    /// Whether the variables `vars` have the types that are written for those with `names`.
    fn types_of_rounds(&mut self, vars: &[vow_core::LoopVar], names: &[&'p str], types: &[&'p Expr<'s>], outer: &[Option<usize>]) -> bool {
        let depth = self.depth;
        let around = self.names.len();
        let mut same = true;
        for (i, v) in vars.iter().enumerate() {
            let own = i.checked_sub(outer.len());
            if let Some(e) = own.and_then(|i| types.get(i)) {
                same = same && self.same_bound(e, &v.ty, v.mult, names.get(i - outer.len()).copied().unwrap_or("_"));
            }
            match own {
                Some(i) => self.bind(names.get(i).copied().unwrap_or("_"), Some(&v.ty)),
                None => {
                    self.bind("_", Some(&v.ty));
                    // A type can mention it.
                    let level = outer[i];
                    let of = self.names[..around].iter().filter(|(_, m)| matches!(m, Means::Variable(l) if Some(*l) == level));
                    let again: Vec<_> = of.map(|(n, _)| (*n, Means::Variable(depth + i))).collect();
                    self.names.extend(again);
                }
            }
        }
        self.names.truncate(around);
        self.types.truncate(depth);
        self.values.truncate(depth);
        self.depth = depth;
        same
    }

    /// The end `e` of the body of a loop, which is `t`.
    pub(crate) fn at_round(&mut self, e: &'p Expr<'s>, t: &TermRef) -> bool {
        let Some(round) = self.inside.rounds.last() else { return false };
        let (value, is_for) = (round.each.as_ref().is_some_and(|e| e.value), round.each.is_some());
        let form = if let Expr::Runs(r) = e { Some(&**r) } else { None };
        // `continue(sum = e)` in a `for` with a value.
        let carried = |l: &Self, n: &str| l.inside.rounds.last().is_some_and(|r| l.is_level_named(r.first + 1, n));
        match form {
            Some(Runs::Break(of)) => {
                let Term::Break { value: core, .. } = &**t else { return false };
                match of {
                    Some(e) => self.same(e, core),
                    None => is_global(core, UNIT_UNIT),
                }
            }
            Some(Runs::Continue(args)) if !is_for => {
                let Term::Continue { args: core, .. } = &**t else { return false };
                self.next(args, core)
            }
            Some(Runs::Continue(args)) => match (args.as_slice(), value) {
                ([], false) => self.goes_on(None, t),
                ([Expr::Named(n, e)], true) => carried(self, n) && self.goes_on(Some(e), t),
                ([e], true) => self.goes_on(Some(e), t),
                _ => false,
            },
            _ if !is_for => false,
            _ if value => self.goes_on(Some(e), t),
            // A block without a value at its end has nothing to run there.
            _ => match (e, &**t) {
                (Expr::Unit, Term::Continue { .. } | Term::Match { .. }) => self.goes_on(None, t),
                (_, Term::Let { val, ty, body, run: Run::Here, .. }) => {
                    self.same(e, val) && self.settled() && {
                        self.bind("_", ty.as_ref());
                        let same = self.branch(|l| l.goes_on(None, body));
                        self.unbind(1);
                        same
                    }
                }
                _ => false,
            },
        }
    }

    /// Whether the variable at `level` has the name `n` in the text.
    fn is_level_named(&self, level: usize, n: &str) -> bool {
        self.names.iter().any(|(m, means)| *m == n && matches!(means, Means::Variable(l) if *l == level))
    }

    /// The arguments of a `continue`: those that are carried, the written ones, and proofs.
    fn next(&mut self, args: &'p [Expr<'s>], core: &[TermRef]) -> bool {
        let Some(round) = self.inside.rounds.last() else { return false };
        let (carried, first, all, left) = (round.carried.clone(), round.first, round.written + round.facts, round.left);
        let ghosts = round.ghosts.clone();
        let (names, given) = arguments(&[args]);
        if core.len() != carried.len() + all || given.len() + left < all || given.len() > all {
            return false;
        }
        let depth = self.depth;
        if !names.iter().all(|(i, n)| self.is_level_named(first + i, n)) {
            return false;
        }
        let (before, own) = core.split_at(carried.len());
        let passed_on = before
            .iter()
            .zip(&carried)
            .all(|(a, level)| matches!(&**a, Term::Var { idx, .. } if *idx as usize + level + 1 == depth) || self.proved(a));
        passed_on
            && given.iter().zip(own).enumerate().all(|(i, (e, a))| {
                let runs = ghosts.get(i) == Some(&false);
                self.computed_if(runs, |l| l.same(e, a))
            })
            && own[given.len()..].iter().all(|a| self.proved(a))
    }

    /// Whether `t` starts the next round of a `for`, with the value `e` if one is carried.
    fn goes_on(&mut self, e: Option<&'p Expr<'s>>, t: &TermRef) -> bool {
        if let Term::Let { name, val, mult, .. } = &**t {
            if name.starts_with('%') || self.is_test(val) || (**name == *"_" && *mult == Mult::Ghost) {
                return self.under_made_up(t, &mut |l, t| l.goes_on(e, t));
            }
        }
        let Some(round) = self.inside.rounds.last() else { return false };
        let (carried, first, facts) = (round.carried.clone(), round.first, round.facts);
        let last = round.each.as_ref().and_then(|e| e.last.clone());
        let Some((last, depth)) = last else { return self.next_number(e, (&carried, first, facts), t) };
        // `a..=b` ends behind its last number: `i + 1` need not be one.
        let Some((scrut, equation, yes, no)) = two_arms(t) else { return false };
        let (head, args) = spine(scrut);
        let [i, to] = args.as_slice() else { return false };
        let Some(last) = deeper(&last, self.depth - depth) else { return false };
        let tests = is_global(&head, I64_LT) && self.is_level(i, first) && alike(to, &last);
        let met = self.met();
        tests && self.under_equation(equation, None, |l| l.next_number(e, (&carried, first, facts), yes)) && {
            self.forget(&met);
            self.under_equation(equation, None, |l| {
                let Term::Break { value, .. } = &**no else { return false };
                match e {
                    Some(e) => l.same(e, value),
                    None => is_global(value, UNIT_UNIT),
                }
            })
        }
    }

    pub(crate) fn is_level(&self, t: &Term, level: usize) -> bool {
        matches!(t, Term::Var { idx, .. } if *idx as usize + level + 1 == self.depth)
    }

    /// `continue(i + 1, e)` with the variables that are carried and the proofs.
    fn next_number(&mut self, e: Option<&'p Expr<'s>>, (carried, first, facts): (&[usize], usize, usize), t: &TermRef) -> bool {
        let Term::Continue { args, .. } = &**t else { return false };
        if args.len() != carried.len() + 1 + usize::from(e.is_some()) + facts {
            return false;
        }
        let (before, own) = args.split_at(carried.len());
        let passed_on = before.iter().zip(carried).all(|(a, level)| self.is_level(a, *level) || self.proved(a));
        let one = |t: &TermRef| matches!(&**t, Term::Int { value: 1, .. });
        let is_next = crate::statement::sum(&own[0], I64_ADD).is_some_and(|(i, n, _)| self.is_level(i, first) && one(n));
        passed_on
            && is_next
            && e.is_none_or(|e| self.same(e, &own[1]))
            && own[1 + usize::from(e.is_some())..].iter().all(|a| self.proved(a))
    }

    #[allow(clippy::too_many_arguments)]
    fn each(
        &mut self,
        name: &'p str,
        through: &'p Through<'s>,
        carried: Option<&'p (&'s str, Expr<'s>, Expr<'s>)>,
        conditions: &'p [Param<'s>],
        body: &'p Expr<'s>,
        t: &TermRef,
    ) -> bool {
        let Term::Loop { vars, ret, body: core, .. } = &**t else { return false };
        let states = 1 + usize::from(carried.is_some());
        // `lo <= i` comes first.
        let facts = 1 + conditions.len();
        let Some(more) = vars.len().checked_sub(states + facts) else { return false };
        let Some(outer) = self.carried(&vars[..more]) else { return false };
        let own = &vars[more..];
        let Some((test, equation, round, end)) = two_arms(core) else { return false };
        let (head, args) = spine(test);
        let [number, to] = args.as_slice() else { return false };
        let closed = matches!(through, Through::Range { closed: true, .. });
        // The end of the range is computed once, before the loop.
        let Some(to) = outside(to, vars.len()) else { return false };
        let is_number = matches!(&**number, Term::Var { idx, .. } if *idx as usize + more + 1 == vars.len());
        if !is_global(&head, if closed { I64_LE } else { I64_LT }) || !is_number {
            return false;
        }
        let zero = matches!(&*own[0].init, Term::Int { value: 0, .. });
        let bounds = match through {
            Through::Range { lo, hi, .. } => self.same(lo, &own[0].init) && self.same(hi, &to),
            Through::Elements(v) => zero && self.is_length(v, &to),
        };
        let first = match carried {
            Some((_, ty, e)) => self.same(e, &own[1].init) && self.computed_if(false, |l| l.same(ty, ret)),
            None => is_global(ret, UNIT),
        };
        if !bounds || !first || !own[states..].iter().all(|v| v.mult == Mult::Ghost && self.proved(&v.init)) {
            return false;
        }
        // Names in the conditions mean the variables of the loop.
        let mut names = vec![if matches!(through, Through::Range { .. }) { name } else { "_" }];
        names.extend(carried.map(|(n, ..)| *n));
        let low = &own[states];
        let start = own[0].init.clone();
        let depth = self.depth;
        let each = Each { value: carried.is_some(), last: closed.then(|| (to.clone(), depth)) };
        let element = if let Through::Elements(v) = through { Some(v) } else { None };
        let scope = self.names.len();
        let number_level = depth + more;
        self.under_rounds(vars, &names, &outer, Some(each), |l| {
            l.at_its_end(|l| {
                // The types of the variables, each behind those before it.
                let all = vars.len();
                let level = |i: usize| all - i;
                let Some(low) = deeper(&low.ty, level(more + states)) else { return false };
                let is_low = match &*low {
                    Term::Eq { ty, lhs, rhs, .. } => {
                        let (head, args) = spine(lhs);
                        let start = deeper(&start, all);
                        is_global(ty, BOOL)
                            && is_global(rhs, BOOL_TRUE)
                            && is_global(&head, I64_LE)
                            && matches!(args.as_slice(), [a, i] if start.is_some_and(|s| alike(a, &s)) && l.is_level(i, number_level))
                    }
                    _ => false,
                };
                let conditions_hold = conditions.iter().enumerate().all(|(i, c)| {
                    let at = more + states + 1 + i;
                    let ty = deeper(&vars[at].ty, level(at));
                    ty.is_some_and(|ty| l.computed_if(false, |l| l.same(&c.ty, &ty)))
                });
                let carried_type = carried.is_none_or(|(_, ty, _)| {
                    let of = deeper(&vars[more + 1].ty, level(more + 1));
                    of.is_some_and(|of| l.same_bound(ty, &of, Mult::Many, ""))
                });
                if !is_low || !conditions_hold || !carried_type {
                    return false;
                }
                let ends = |l: &mut Self| {
                    let Term::Break { value, .. } = &**end else { return false };
                    match carried {
                        Some(_) => l.is_level(value, number_level + 1),
                        None => is_global(value, UNIT_UNIT),
                    }
                };
                l.under_equation(equation, None, ends)
                    && l.under_equation(equation, None, |l| match element {
                        Some(v) => l.element_round(name, (v, scope, number_level), body, round),
                        None => {
                            l.inside.end = End::Round;
                            l.same(body, round)
                        }
                    })
            })
        })
    }

    /// The body of a `for` through the elements of `v`: the name is a variable with a copy of the element, or another name for it.
    fn element_round(&mut self, name: &'p str, (v, scope, number): (&'p Expr<'s>, usize, usize), body: &'p Expr<'s>, t: &TermRef) -> bool {
        let whole = Rc::new(Whole::Element(v, scope, number));
        if let Term::Let { name: core, ty, val, body: rest, run: Run::Here, .. } = &**t {
            if (**core == *name || core.starts_with('%')) && self.is_whole(&whole, val) {
                return self.then(name, ty.as_ref(), val, body, rest, End::Round);
            }
        }
        self.names.push((name, Means::Whole(whole)));
        self.inside.end = End::Round;
        let same = self.same(body, t);
        self.names.pop();
        same
    }

    /// Whether `t` is the number of elements of `v` (6.6).
    fn is_length(&mut self, v: &'p Expr<'s>, t: &TermRef) -> bool {
        if let Some(level) = self.made_up_variable(t) {
            return self.meets_value(level, |l, val| l.is_length(v, val));
        }
        let (head, args) = spine(t);
        let Term::Global { name, .. } = &*head else { return false };
        let Some(first) = self.length_of(name) else { return false };
        args.get(first).is_some_and(|a| self.same(v, a)) && args[first + 1..].iter().all(|f| self.proved(f))
    }

    // ----- services -----------------------------------------------------------------

    /// `provide S { op(x) => e } { body }`: a `let` with a proc for each operation of each service, in the order of the service. In front of those of
    /// `S = m(a, b)` stands a `let` for each argument that calls something (5.10). `once` are the levels of these for the first arguments of the first of
    /// `all`, and `given` is what the ones before it give.
    fn provide(
        &mut self,
        all: &'p [Provided<'s>],
        once: &[Option<usize>],
        given: &mut Vec<Given<'p, 's>>,
        body: &'p Expr<'s>,
        t: &TermRef,
    ) -> bool {
        let Some((p, rest)) = all.split_first() else {
            let around = self.inside.services.len();
            self.inside.services.append(given);
            let same = self.branch(|l| l.same(body, t));
            self.inside.services.truncate(around);
            return same;
        };
        let depth = self.depth;
        if let Provided::With { args, .. } = p {
            if let Some(e) = args.get(once.len()) {
                if !self.calls_something(e) {
                    return self.provide(all, &[once, &[None]].concat(), given, body, t);
                }
                return self.statement(e, |l| {
                    let Term::Let { name, mult, ty, val, body: next, run: Run::Here, .. } = &**t else { return false };
                    if !name.contains(".argument_") {
                        return l.under_made_up(t, &mut |l, t| l.provide(all, once, given, body, t));
                    }
                    *mult != Mult::Ghost && l.same(e, val) && l.settled() && {
                        l.bind("_", ty.as_ref());
                        let same = l.branch(|l| l.provide(all, &[once, &[Some(depth)]].concat(), given, body, next));
                        l.unbind(1);
                        same
                    }
                });
            }
        }
        let (Provided::Each { of, .. } | Provided::With { of, .. }) = p;
        let everything = self.all;
        let Some(Says::Service { ops, .. }) = everything.says(of) else { return false };
        let mut t = t.clone();
        let mut levels = Vec::new();
        for op in ops {
            let is_given = match &*t.clone() {
                Term::Let { mult, ty, val, body: next, run: Run::Here, .. } if *mult != Mult::Ghost => {
                    self.operation_given(p, once, op, val) && {
                        levels.push(Some(self.depth));
                        self.bind("_", ty.as_ref());
                        t = next.clone();
                        true
                    }
                }
                _ => false,
            };
            if !is_given {
                self.unbind(self.depth - depth);
                return false;
            }
        }
        given.push(Given { name: of.clone(), levels, types: &[] });
        let same = self.provide(rest, &[], given, body, &t);
        self.unbind(self.depth - depth);
        same
    }

    /// Whether `e` calls a function or runs a loop when it is computed.
    fn calls_something(&self, e: &Expr<'s>) -> bool {
        let is_function = |path: &[&str]| {
            let name = path.join(".");
            self.variable(path[0]).is_some()
                || match (self.declared)(&name) {
                    Some(Decl::Data(_) | Decl::TypeConst(_) | Decl::Axiom(_)) => false,
                    Some(_) => true,
                    None => {
                        !BUILTINS.iter().any(|(b, kind)| *b == name && !matches!(kind, GlobalKind::Fn { .. } | GlobalKind::Proc { .. }))
                    }
                }
        };
        finds(e, &|e| match e {
            // Its body runs when it is called.
            Expr::Lambda(..) => Some(false),
            Expr::Runs(r) if matches!(**r, Runs::Loop { .. } | Runs::For { .. }) => Some(true),
            Expr::Call(f, _) if !matches!(&**f, Expr::Name(path) if !is_function(path)) => Some(true),
            _ => None,
        })
    }

    /// Whether `t` is the proc that `p` gives for the operation `op`. `once` are the levels of those of its arguments that are computed before.
    fn operation_given(&mut self, p: &'p Provided<'s>, once: &[Option<usize>], op: &'p crate::read::Operation<'s>, t: &TermRef) -> bool {
        let mut t = t.clone();
        let depth = self.depth;
        let mults: Vec<Mult> = if op.params.is_empty() { vec![Mult::Many] } else { op.params.iter().map(|p| p.mult).collect() };
        let names: &[&'p str] = match p {
            Provided::Each { ops, .. } => match ops.iter().find(|(n, ..)| *n == op.name) {
                Some((_, names, _)) => names,
                None => return false,
            },
            Provided::With { .. } => &[],
        };
        let mut same = true;
        for (i, m) in mults.iter().enumerate() {
            let Term::Lam { mult, dom, body, .. } = &*t.clone() else {
                same = false;
                break;
            };
            same = same && crate::statement::same_mult(*m, *mult);
            self.bind(names.get(i).copied().unwrap_or("_"), Some(dom));
            t = body.clone();
        }
        let n = self.depth - depth;
        same = same
            && match p {
                Provided::Each { ops, .. } => {
                    let own = op.params.iter().filter(|p| !p.condition).count();
                    let e = ops.iter().find(|(n, ..)| *n == op.name).map(|(.., e)| e);
                    (names.len() == own || names.len() == op.params.len()) && e.is_some_and(|e| self.lambda_body(|l| l.same(e, &t)))
                }
                Provided::With { module, args, .. } => {
                    let name = format!("{module}.{}", op.name);
                    self.lambda_body(|l| l.passes_to(&name, (args, once), (op.params.len(), depth), &t))
                }
            };
        self.unbind(n);
        same
    }

    /// Whether `t` calls `name` with `args` and then the `own` variables from the level `first` on.
    fn passes_to(
        &mut self,
        name: &str,
        (args, once): (&'p [Expr<'s>], &[Option<usize>]),
        (own, first): (usize, usize),
        t: &TermRef,
    ) -> bool {
        if let Term::Let { .. } = &**t {
            return self.under_made_up(t, &mut |l, t| l.passes_to(name, (args, once), (own, first), t));
        }
        let (head, core) = spine(t);
        let Some(place) = core.len().checked_sub(own).filter(|_| is_global(&head, name)) else { return false };
        let (before, last) = core.split_at(place);
        // First ones that follow from these are left out.
        let Some(left) = before.len().checked_sub(args.len()) else { return false };
        args.iter().zip(once).zip(&before[left..]).all(|((e, once), a)| match once {
            Some(level) => self.is_level(a, *level),
            None => self.same(e, a),
        }) && (0..own).all(|i| self.is_level(&last[i], first + i) || self.proved(&last[i]))
    }

    /// Runs `f` for the body of a function of its own: no loop is around it, and it has its own end.
    fn at_its_end<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let end = std::mem::take(&mut self.inside.end);
        let r = f(self);
        self.inside.end = end;
        r
    }

    /// The same for a lambda, where the loops outside are not seen.
    pub(crate) fn lambda_body<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let rounds = std::mem::take(&mut self.inside.rounds);
        let r = self.branch(|l| l.at_its_end(f));
        self.inside.rounds = rounds;
        r
    }

    // ----- texts --------------------------------------------------------------------

    /// Whether `t` is the text of `steps`, put together from left to right (3.7).
    fn text_of(&mut self, steps: &mut Vec<Step<'p, 's>>, t: &TermRef) -> bool {
        // The last one is outside. Without its literal at the start a text starts empty.
        let starts = matches!(steps.first(), Some(Step::Bytes(_)));
        if !starts {
            steps.insert(0, Step::Bytes(Vec::new()));
        }
        steps.dedup_by(|b, a| match (a, b) {
            (Step::Bytes(a), Step::Bytes(b)) => {
                a.append(b);
                true
            }
            _ => false,
        });
        let last = steps.len() - 1;
        if last > 0 && matches!(&steps[last], Step::Bytes(b) if b.is_empty()) {
            steps.pop();
        }
        let mut t = t.clone();
        let mut values: Vec<(&'p Expr<'s>, TermRef, bool)> = Vec::new();
        for step in steps.iter().skip(1).rev() {
            let (head, args) = spine(&t);
            let Term::Global { name, .. } = &*head else { return false };
            let [.., before, x] = args.as_slice() else { return false };
            match step {
                Step::Bytes(b) | Step::Ended(b) => {
                    if **name != *STR_CONCAT || !matches!(&**x, Term::Str { bytes, .. } if bytes[..] == b[..]) {
                        return false;
                    }
                }
                Step::Value(e) => match &**name {
                    // A number, and a text that somebody else owns.
                    STD_PUSH_I64 | FLOAT_PUSH | STR_CONCAT => values.push((e, x.clone(), false)),
                    // A text that was made for this.
                    STD_APPEND => values.push((e, x.clone(), true)),
                    _ => return false,
                },
            }
            t = before.clone();
        }
        let first = matches!((&steps[0], &*t), (Step::Bytes(b), Term::Str { bytes, .. }) if bytes[..] == b[..]);
        first && values.into_iter().rev().all(|(e, x, is_made)| if is_made { self.is_shown(e, &x) } else { self.same(e, &x) })
    }

    /// Whether `t` is the text of the value `e`: `D.show(e)` for a value of the type `D`, or an owned text itself.
    fn is_shown(&mut self, e: &'p Expr<'s>, t: &TermRef) -> bool {
        let (head, args) = spine(t);
        let Some(of) = args.last().filter(|_| self.is_show(&head)) else { return self.same(e, t) };
        // The text can call such a function, too.
        let calls = matches!(e, Expr::Call(f, _) if matches!(&**f, Expr::Name(p) if p.last() == Some(&"show")));
        let met = self.met();
        if calls && self.same(e, t) {
            return true;
        }
        self.forget(&met);
        self.same(e, of)
    }

    /// `print(x)` and `print_line(x)`, where nothing is declared with these names (3.7).
    pub(crate) fn printed(&mut self, path: &[&str], given: &[&'p Expr<'s>], t: &TermRef) -> Option<bool> {
        let line = match path {
            ["print"] => false,
            ["print_line"] => true,
            _ => return None,
        };
        let name = path[0];
        if !self.inside.on || self.variable(name).is_some() || (self.declared)(name).is_some() {
            return None;
        }
        let [e] = given else { return Some(false) };
        let (head, args) = spine(t);
        let [text] = args.as_slice() else { return Some(false) };
        let end = || Step::Bytes(if line { b"\n".to_vec() } else { Vec::new() });
        // `$"text"` without values is a text like any other.
        let texts = |pieces: &[Piece<'s>]| {
            let bytes = pieces.iter().map(|p| if let Piece::Text(b) = p { Some(b.as_slice()) } else { None });
            bytes.collect::<Option<Vec<_>>>().map(|all| all.concat())
        };
        let bytes = match e {
            Expr::Text(b, _) => Some(b.clone()),
            Expr::Runs(r) => {
                if let Runs::Values(pieces) = &**r {
                    texts(pieces)
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(mut all) = bytes {
            all.extend(line.then_some(b'\n'));
            return Some(is_global(&head, "io.print_str") && matches!(&**text, Term::Str { bytes, .. } if bytes[..] == all[..]));
        }
        if !is_global(&head, STD_PRINT) {
            return Some(false);
        }
        let mut steps: Vec<Step<'p, 's>> = match e {
            Expr::Runs(r) => match &**r {
                Runs::Values(pieces) => pieces.iter().map(Step::of).collect(),
                _ => vec![Step::Value(e)],
            },
            e => vec![Step::Value(e)],
        };
        // A literal as the last value ends the line itself.
        match steps.last() {
            Some(Step::Value(Expr::Text(b, _))) if line => {
                let all = [b, &b"\n"[..]].concat();
                steps.pop();
                steps.push(Step::Ended(all));
            }
            _ => steps.push(end()),
        }
        Some(self.text_of(&mut steps, text))
    }

    // ----- values with more than one form -------------------------------------------

    /// Whether `t` is the value `w`.
    pub(crate) fn is_whole(&mut self, w: &Whole<'p, 's>, t: &TermRef) -> bool {
        let levels = |l: &Self, levels: &[usize]| matches!(&**t, Term::Var { idx, .. } if l.depth.checked_sub(*idx as usize + 1).is_some_and(|i| levels.contains(&i)));
        match w {
            Whole::Levels(all) if levels(self, all) => return true,
            Whole::Levels(_) => {}
            Whole::Text(e, scope, all) => {
                if levels(self, all) || self.given(&[], (e, *scope), t) {
                    return true;
                }
            }
            Whole::Ctor(simple, name, fields) => {
                if self.is_whole(simple, t) {
                    return true;
                }
                let (head, args) = spine(t);
                let same = matches!(&*head, Term::Global { name: n, .. } if n == name);
                let own = args.len().checked_sub(fields.len()).map(|n| args[n..].to_vec());
                if same && own.is_some_and(|own| own.iter().zip(fields).all(|(a, f)| self.is_whole(f, a) || self.proved(a))) {
                    return true;
                }
            }
            Whole::Element(v, scope, number) => {
                let (head, args) = spine(t);
                if let Term::Global { name, .. } = &*head {
                    if let Some(before) = self.element_of(name) {
                        let [of, at, facts @ ..] = args.get(before..).unwrap_or_default() else { return false };
                        let (of, at) = (of.clone(), at.clone());
                        return self.is_level(&at, *number) && self.given(&[], (v, *scope), &of) && facts.iter().all(|f| self.proved(f));
                    }
                }
            }
        }
        // What a `let` that was made has, and what is taken out of a refinement.
        match self.made_up_variable(t) {
            Some(level) => self.meets_value(level, |l, val| l.is_whole(w, val)),
            None => self.refined(t).is_some_and(|t| self.is_whole(w, &t)),
        }
    }

    /// Whether `t` reads the field `name` of what `of` accepts through a variable of a value that was taken apart.
    pub(crate) fn part(&mut self, t: &TermRef, name: &str, of: &mut dyn FnMut(&mut Self, &TermRef) -> bool) -> bool {
        let Term::Var { idx, .. } = &**t else { return false };
        let Some(level) = self.depth.checked_sub(*idx as usize + 1) else { return false };
        let Some(p) = self.inside.parts.iter().find(|p| p.level == level && *p.field == *name) else { return false };
        let Some(whole) = deeper(&p.of, self.depth - p.depth) else { return false };
        of(self, &whole)
    }

    /// `value with { f = e }` for an owned value, which is taken apart (3.7): a match with one arm that has the new value.
    pub(crate) fn taken_apart(
        &mut self,
        value: &'p Expr<'s>,
        t: &TermRef,
        of: &mut dyn FnMut(&mut Self, &TermRef) -> bool,
    ) -> Option<bool> {
        let Term::Match { scrut, scrut_ty: Some(ty), eq_name, arms, .. } = &**t else { return None };
        let [arm] = arms.as_slice() else { return None };
        if matches!(&*arm.body, Term::Var { .. }) {
            return None;
        }
        let Some(fields) = self.fields_of(ty, &arm.ctor) else { return Some(false) };
        if !self.same(value, scrut) || fields.len() != arm.binders.len() {
            return Some(false);
        }
        let types = self.types_of_fields(Some(ty), &arm.ctor);
        let (depth, parts) = (self.depth, self.inside.parts.len());
        for (i, field) in fields.into_iter().enumerate() {
            self.inside.parts.push(Part { level: depth + i, field, of: scrut.clone(), depth });
            self.bind("_", types.get(i).cloned().flatten().as_ref());
        }
        let same = self.under_equation(eq_name.as_ref(), None, |l| of(l, &arm.body));
        self.unbind(arm.binders.len());
        self.inside.parts.truncate(parts);
        Some(same)
    }

    /// `f` where `t` is `fn(a, b) => f(a, b)`: a function that is passed on (5.5).
    pub(crate) fn passed_on(&self, t: &TermRef) -> Option<TermRef> {
        let (mut body, mut n) = (t.clone(), 0usize);
        while let Term::Lam { body: b, .. } = &*body.clone() {
            (body, n) = (b.clone(), n + 1);
        }
        for i in 0..n {
            let Term::App { fun, arg, .. } = &*body.clone() else { return None };
            if !matches!(&**arg, Term::Var { idx, .. } if *idx as usize == i) {
                return None;
            }
            body = fun.clone();
        }
        if n == 0 {
            return None;
        }
        outside(&body, n)
    }

    /// Whether `t`, below `inner` more variables than are in scope, consumes an owned one of these. A `place` is only looked at (7.2).
    fn consumes(&self, t: &TermRef, inner: usize, place: bool) -> bool {
        match &**t {
            Term::Var { idx, .. } => {
                let level = (*idx as usize).checked_sub(inner).and_then(|i| self.depth.checked_sub(i + 1));
                !place && level.is_some_and(|level| self.is_owned(level))
            }
            Term::App { .. } => {
                let (head, args) = spine(t);
                let mults = self.mults_of(&head, inner);
                args.iter().enumerate().any(|(i, a)| match mults.get(i) {
                    Some(Mult::Ghost) => false,
                    m => self.consumes(a, inner, m == Some(&Mult::Ref)),
                })
            }
            Term::Let { mult, val, body, .. } => {
                (*mult != Mult::Ghost && self.consumes(val, inner, *mult == Mult::Ref)) || self.consumes(body, inner + 1, place)
            }
            Term::Match { scrut, eq_name, arms, borrow, .. } => {
                let more = usize::from(eq_name.is_some());
                self.consumes(scrut, inner, *borrow) || arms.iter().any(|a| self.consumes(&a.body, inner + a.binders.len() + more, place))
            }
            Term::Lam { body, .. } => self.consumes(body, inner + 1, false),
            Term::EqElim { base, .. } => self.consumes(base, inner, place),
            _ => false,
        }
    }

    /// Whether the variable at `level` can hold a value that has to be consumed.
    fn is_owned(&self, level: usize) -> bool {
        let Some(Some(ty)) = self.types.get(level) else { return false };
        match &*spine(ty).0 {
            Term::Global { name, .. } => match (self.declared)(name) {
                Some(Decl::Data(d)) => d.sort == vow_core::Sort::Own,
                Some(Decl::TypeConst(t)) => t.sort == vow_core::Sort::Own,
                // Another name for a type.
                Some(d) => d.fns().any(|f| f.name == *name && matches!(&*f.ret, Term::Own { .. })),
                None => false,
            },
            // A value of a type parameter `T: Own`.
            Term::Var { idx, .. } => {
                let of = level.checked_sub(*idx as usize + 1).and_then(|of| self.types.get(of));
                matches!(of, Some(Some(ty)) if matches!(&**ty, Term::Own { .. }))
            }
            _ => false,
        }
    }

    /// How the parameters of `f`, below `inner` more variables, take their arguments.
    fn mults_of(&self, f: &Term, inner: usize) -> Vec<Mult> {
        let of = |params: &[vow_core::Param]| params.iter().map(|p| p.mult).collect::<Vec<_>>();
        match f {
            Term::Global { name, .. } => match (self.declared)(name) {
                Some(d @ (Decl::Fn(_) | Decl::Rec(_))) => d.fns().find(|f| f.name == *name).map(|f| of(&f.params)).unwrap_or_default(),
                Some(Decl::Extern(e)) => of(&e.params),
                Some(Decl::Data(d)) => {
                    let ctor = d.ctors.iter().find(|c| name.strip_prefix(&*d.name).and_then(|n| n.strip_prefix('.')) == Some(&*c.name));
                    vec![Mult::Ghost; d.params.len()].into_iter().chain(ctor.map(|c| of(&c.fields)).unwrap_or_default()).collect()
                }
                _ => Vec::new(),
            },
            Term::Var { idx, .. } => {
                let level = (*idx as usize).checked_sub(inner).and_then(|i| self.depth.checked_sub(i + 1));
                let mut ty = level.and_then(|level| self.types.get(level).cloned().flatten());
                let mut out = Vec::new();
                while let Some(Term::Pi { mult, cod, .. }) = ty.as_deref() {
                    out.push(*mult);
                    ty = Some(cod.clone());
                }
                out
            }
            _ => Vec::new(),
        }
    }

    /// Whether each parameter of `f` is ghost, if that is a variable.
    pub(crate) fn ghosts_of_variable(&self, f: &Term) -> Vec<bool> {
        let Term::Var { .. } = f else { return Vec::new() };
        self.mults_of(f, 0).into_iter().map(|m| m == Mult::Ghost).collect()
    }

    /// The level of the operation `op` of the service `of`, if one is given here: what the nearest `provide` gives, or what the function got.
    /// The real one has none.
    pub(crate) fn operation_level(&self, of: &[&str], op: &str) -> Option<Option<usize>> {
        if of.is_empty() || self.inside.services.is_empty() {
            return None;
        }
        let of = of.join(".");
        let levels = &self.inside.services.iter().rev().find(|s| s.name == of)?.levels;
        let (_, ops) = self.all.service(&of)?;
        levels.get(ops.iter().position(|o| o.name == op)?).copied()
    }

    /// `S.op(a, b)` (5.10): a call with all arguments but those that are left out.
    pub(crate) fn service_call(
        &mut self,
        path: &'p [&'s str],
        (names, given): (&[(usize, &str)], &[&'p Expr<'s>]),
        t: &TermRef,
    ) -> Option<bool> {
        let (op, of) = path.split_last()?;
        let level = self.operation_level(of, op)?;
        let all = self.all;
        let (_, ops) = all.service(&of.join("."))?;
        let params = &ops.iter().find(|o| o.name == *op)?.params;
        let (head, mut args) = spine(t);
        let is_it = match level {
            Some(level) => self.is_level(&head, level),
            None => is_global(&head, &path.join(".")) && self.without_types(&of.join("."), &mut args),
        };
        if !is_it {
            return Some(false);
        }
        if params.is_empty() {
            // As a parameter it has a `Unit`.
            let nothing = if level.is_some() { matches!(args.as_slice(), [a] if is_global(a, UNIT_UNIT)) } else { args.is_empty() };
            return Some(given.is_empty() && nothing);
        }
        let facts = params.iter().rev().take_while(|p| p.condition).count();
        if args.len() != params.len() || given.len() > params.len() {
            return Some(false);
        }
        let first = if given.len() + facts >= params.len() { 0 } else { params.len() - facts - given.len() };
        let fits = names.iter().all(|(i, n)| params.get(first + i).is_some_and(|p| p.name == *n));
        let own = &args[first..];
        Some(
            fits && given
                .iter()
                .zip(own)
                .enumerate()
                .all(|(i, (e, a))| self.computed_if(params[first + i].mult != Mult::Ghost, |l| l.same(e, a)))
                && own[given.len()..].iter().all(|a| self.proved(a)),
        )
    }

    /// Takes away the first of the arguments `args` of a real operation of the service `of`, if they are the types that the function says it needs.
    fn without_types(&mut self, of: &str, args: &mut Vec<TermRef>) -> bool {
        let Some(types) = self.inside.services.iter().rev().find(|s| s.name == of).map(|s| s.types) else { return false };
        if args.len() < types.len() {
            return false;
        }
        // Nobody calls the function, so that it has no type parameters, and no variable of the body is meant.
        let names = std::mem::take(&mut self.names);
        let same = self.computed_if(false, |l| types.iter().zip(args.iter()).all(|(e, t)| l.same(e, t)));
        self.names = names;
        args.drain(..types.len());
        same
    }

    /// The arguments of a call of `name` without the operations of the services that it needs, which are those that are given here (5.10).
    pub(crate) fn without_services(&mut self, name: &str, mut args: Vec<TermRef>) -> Option<Vec<TermRef>> {
        if !self.inside.on {
            return Some(args);
        }
        let all = self.all;
        let needs = match all.says(name) {
            Some(Says::Function(f)) if !f.needs.is_empty() => &f.needs,
            _ => return Some(args),
        };
        let mut wanted = Vec::new();
        for (of, _) in needs {
            let levels = &self.inside.services.iter().rev().find(|s| s.name == *of)?.levels;
            let (_, ops) = all.service(of)?;
            wanted.extend(ops.iter().zip(levels).map(|(op, level)| (&**of, op.name, *level)));
        }
        let own = args.len().checked_sub(wanted.len())?;
        for (a, (of, op, level)) in args[own..].iter().zip(&wanted) {
            let is_it = match level {
                Some(level) => self.is_level(a, *level),
                None => self.is_operation(a, of, op),
            };
            if !is_it {
                return None;
            }
        }
        args.truncate(own);
        Some(args)
    }

    /// Whether `t` calls the real operation `op` of `of` with what it gets. One without a parameter gets a `Unit`.
    fn is_operation(&mut self, t: &TermRef, of: &str, op: &str) -> bool {
        let (mut body, mut n) = (t.clone(), 0usize);
        while let Term::Lam { body: b, .. } = &*body.clone() {
            (body, n) = (b.clone(), n + 1);
        }
        let (head, mut args) = spine(&body);
        if !is_global(&head, &format!("{of}.{op}")) || !self.without_types(of, &mut args) {
            return false;
        }
        let passed = |(i, a): (usize, &TermRef)| matches!(&**a, Term::Var { idx, .. } if *idx as usize + i + 1 == n) || found(a);
        (args.len() == n || n == 1 && args.is_empty()) && args.iter().enumerate().all(passed)
    }

    /// Whether a function whose result has the type `ty` is one for proofs or types, in which nothing is computed when the program runs (5.13).
    pub(crate) fn is_type_of_nothing(&self, ty: &TermRef) -> bool {
        match &**ty {
            Term::Type { .. } | Term::Own { .. } => true,
            Term::Pi { cod, .. } => self.is_type_of_nothing(cod),
            _ => self.is_type_of_proof(ty),
        }
    }

    /// Whether a value of the type `ty` is a proof or a function that gives one, so that nothing of it is computed.
    pub(crate) fn is_type_of_proof(&self, ty: &TermRef) -> bool {
        match &**ty {
            Term::Eq { .. } => true,
            Term::Pi { cod, .. } => self.is_type_of_proof(cod),
            _ => false,
        }
    }
}

/// An operand of `&&` or `||`. `value in lo..hi` is one of two: `lo <= value && value < hi`.
#[derive(Clone, Copy)]
pub(crate) enum Operand<'p, 's> {
    Value(&'p Expr<'s>),
    From(&'p Expr<'s>, &'p Expr<'s>),
    To(&'p Expr<'s>, &'static str, &'p Expr<'s>),
}

/// How a sum is computed (5.13).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Sum {
    /// Modulo 2^64.
    Wraps,
    /// With a proof that it fits.
    Exact,
    /// The program ends if it does not.
    Stops,
}

/// A part of a text.
enum Step<'p, 's> {
    Bytes(Vec<u8>),
    /// A literal as the last value, with the end of the line after it.
    Ended(Vec<u8>),
    Value(&'p Expr<'s>),
}

impl<'p, 's> Step<'p, 's> {
    fn of(p: &'p Piece<'s>) -> Self {
        match p {
            Piece::Text(b) => Step::Bytes(b.clone()),
            Piece::Value(e) => Step::Value(e),
        }
    }
}

/// Whether `t` is a proof that the kernel has found, or one that puts a value for another that is equal.
fn proves(t: &Term) -> bool {
    match t {
        Term::Let { mult: Mult::Ghost, body, .. } => proves(body),
        Term::EqElim { base, .. } => proves(base),
        _ => found(t),
    }
}

/// The parts of `if a { b } else { false }`, which is `a && b`, or of `if a { true } else { b }`.
fn short_cut(and: bool, t: &TermRef) -> Option<(&TermRef, Option<&Name>, &TermRef)> {
    let (scrut, equation, yes, no) = two_arms(t)?;
    let (second, constant, is) = if and { (yes, no, BOOL_FALSE) } else { (no, yes, BOOL_TRUE) };
    is_global(constant, is).then_some((scrut, equation, second))
}

/// Whether two terms are the same, node by node.
pub(crate) fn alike(a: &TermRef, b: &TermRef) -> bool {
    match (&**a, &**b) {
        (Term::Var { idx: i, .. }, Term::Var { idx: j, .. }) => i == j,
        (Term::Global { name: m, .. }, Term::Global { name: n, .. }) => m == n,
        (Term::Int { value: m, .. }, Term::Int { value: n, .. }) => m == n,
        (Term::App { fun: f, arg: x, .. }, Term::App { fun: g, arg: y, .. }) => alike(f, g) && alike(x, y),
        // A proof in it says nothing about the value.
        (
            Term::Auto { .. } | Term::Refl { .. } | Term::Let { mult: Mult::Ghost, .. },
            Term::Auto { .. } | Term::Refl { .. } | Term::Let { mult: Mult::Ghost, .. },
        ) => true,
        (Term::Match { scrut: s, arms: a, .. }, Term::Match { scrut: t, arms: b, .. }) => {
            alike(s, t) && a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.ctor == y.ctor && alike(&x.body, &y.body))
        }
        (Term::Type { level: m, .. }, Term::Type { level: n, .. }) => m == n,
        _ => false,
    }
}
