//! Facts as formulas: a fact about an [`Expr::If`] says one thing in each case, so that
//! `if a { b } else { 0 }`, which is `a && b`, equal to 1 is both facts, and equal to 0 one of
//! two. What remains inside arithmetic is split into cases by [`Problem::case`].

use crate::{Expr, Fact, Rel};

/// Facts joined by "and" and "or". `All` of nothing is true and `Any` of nothing false.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Form {
    Lit(Fact),
    All(Vec<Form>),
    Any(Vec<Form>),
}

pub(crate) const TRUE: Form = Form::All(Vec::new());
pub(crate) const FALSE: Form = Form::Any(Vec::new());

/// Expression nodes and levels that one problem's conditions may be taken apart into.
const MAX_FORMS: usize = 2048;
const MAX_DEPTH: usize = 100;

/// The formula for a problem to refute: what is assumed, the most important first.
#[derive(Clone, Debug)]
pub(crate) struct Problem {
    /// Each with its number: 0 for that the goal does not hold, then the hypotheses, and then the conditions that were decided.
    pub facts: Vec<(usize, Form)>,
    bits: u32,
    /// The number for the next condition.
    next: usize,
}

/// Limits the size of a translation.
struct Builder {
    left: usize,
    bits: u32,
}

fn all(parts: Vec<Form>) -> Form {
    join(parts, true)
}

fn any(parts: Vec<Form>) -> Form {
    join(parts, false)
}

/// Flattens "and" (`conj`) or "or" and drops what does not matter.
fn join(parts: Vec<Form>, conj: bool) -> Form {
    let mut out = Vec::with_capacity(parts.len());
    for p in parts {
        match (p, conj) {
            (Form::All(ps), true) | (Form::Any(ps), false) => out.extend(ps),
            (Form::Any(ps), true) if ps.is_empty() => return FALSE,
            (Form::All(ps), false) if ps.is_empty() => return TRUE,
            (p, _) => out.push(p),
        }
    }
    match (out.len(), conj) {
        (1, _) => out.swap_remove(0),
        (_, true) => Form::All(out),
        (_, false) => Form::Any(out),
    }
}

/// The value of `x` as a signed number of `bits` bits.
fn wrapped(x: i64, bits: u32) -> Option<i64> {
    let unused = 64u32.checked_sub(bits)?;
    x.checked_shl(unused)?.checked_shr(unused)
}

impl Builder {
    /// What `f` says when it holds as stated (`holds`), or that it does not. `None` when that
    /// is too large.
    fn form(&mut self, f: &Fact, holds: bool, depth: usize) -> Option<Form> {
        self.left = self.left.checked_sub(1)?;
        let holds = f.holds == holds;
        self.relation(f.rel, &f.lhs, &f.rhs, holds, depth)
    }

    fn relation(&mut self, rel: Rel, lhs: &Expr, rhs: &Expr, holds: bool, depth: usize) -> Option<Form> {
        let deeper = depth.checked_add(1).filter(|d| *d < MAX_DEPTH)?;
        if let (Expr::Const(a), Expr::Const(b)) = (lhs, rhs) {
            // A literal outside the width denotes its wrapped value.
            let (a, b) = (wrapped(*a, self.bits)?, wrapped(*b, self.bits)?);
            let is = match rel {
                Rel::Eq => a == b,
                Rel::Lt => a < b,
                Rel::Le => a <= b,
                Rel::Fits(op) => op.fits(a, b, self.bits),
            };
            return Some(if is == holds { TRUE } else { FALSE });
        }
        let before = self.left;
        let (c, x, y) = match (lhs, rhs) {
            (Expr::If(c, x, y), _) => (c, self.relation(rel, x, rhs, holds, deeper)?, self.relation(rel, y, rhs, holds, deeper)?),
            (_, Expr::If(c, x, y)) => (c, self.relation(rel, lhs, x, holds, deeper)?, self.relation(rel, lhs, y, holds, deeper)?),
            _ => {
                self.left = self.left.checked_sub(1)?;
                return Some(Form::Lit(Fact { rel, lhs: lhs.clone(), rhs: rhs.clone(), holds }));
            }
        };
        // A choice between numbers is left inside the arithmetic when neither of them decides
        // the relation: as one unknown it may be all that a proof needs, and
        // `Problem::case` splits every term that depends on `c` at once.
        let decided = [&x, &y].into_iter().any(|f| *f == TRUE || *f == FALSE);
        if !decided && !(truth(lhs) && truth(rhs)) {
            self.left = before.checked_sub(1)?;
            return Some(Form::Lit(Fact { rel, lhs: lhs.clone(), rhs: rhs.clone(), holds }));
        }
        // (c and x) or (not c and y), shorter when one of them says nothing or is false.
        Some(match (x == TRUE, y == TRUE, x == FALSE, y == FALSE) {
            (true, true, ..) => TRUE,
            (.., true, true) => FALSE,
            (.., true) => all(vec![self.form(c, true, deeper)?, x]),
            (_, _, true, _) => all(vec![self.form(c, false, deeper)?, y]),
            (true, ..) => any(vec![y, self.form(c, true, deeper)?]),
            (_, true, ..) => any(vec![x, self.form(c, false, deeper)?]),
            _ => {
                let yes = all(vec![self.form(c, true, deeper)?, x]);
                any(vec![yes, all(vec![self.form(c, false, deeper)?, y])])
            }
        })
    }
}

/// What is known when the condition `c` is `value`, for integers of `bits` bits.
pub(crate) fn when(bits: u32, c: &Fact, value: bool) -> Option<Form> {
    Builder { left: MAX_FORMS, bits }.form(c, value, 0)
}

/// Whether `e` is a truth value: a literal, a flag, or a choice between such.
fn truth(e: &Expr) -> bool {
    match e {
        Expr::Const(_) | Expr::Flag(_) => true,
        Expr::If(_, a, b) => truth(a) && truth(b),
        _ => false,
    }
}

/// `e` with every `If` on exactly the condition `c`, or on its negation, replaced by the
/// value it has when `c` is `value`.
fn decide(e: &Expr, c: &Fact, value: bool) -> Expr {
    let go = |x: &Expr| Box::new(decide(x, c, value));
    match e {
        Expr::Const(_) | Expr::Atom(_) | Expr::Flag(_) => e.clone(),
        Expr::Add(a, b) => Expr::Add(go(a), go(b)),
        Expr::Sub(a, b) => Expr::Sub(go(a), go(b)),
        Expr::Mul(a, b) => Expr::Mul(go(a), go(b)),
        Expr::Div(a, b) => Expr::Div(go(a), go(b)),
        Expr::Rem(a, b) => Expr::Rem(go(a), go(b)),
        Expr::And(a, b) => Expr::And(go(a), go(b)),
        Expr::Or(a, b) => Expr::Or(go(a), go(b)),
        Expr::Xor(a, b) => Expr::Xor(go(a), go(b)),
        Expr::Shl(a, b) => Expr::Shl(go(a), go(b)),
        Expr::ShrU(a, b) => Expr::ShrU(go(a), go(b)),
        Expr::ShrS(a, b) => Expr::ShrS(go(a), go(b)),
        Expr::If(f, a, b) if f.rel == c.rel && f.lhs == c.lhs && f.rhs == c.rhs => {
            decide(if value == (f.holds == c.holds) { a } else { b }, c, value)
        }
        Expr::If(f, a, b) => {
            let f = Fact { rel: f.rel, lhs: decide(&f.lhs, c, value), rhs: decide(&f.rhs, c, value), holds: f.holds };
            Expr::If(Box::new(f), go(a), go(b))
        }
    }
}

/// A condition in `e` that itself contains no `If`.
fn condition(e: &Expr) -> Option<&Fact> {
    match e {
        Expr::Const(_) | Expr::Atom(_) | Expr::Flag(_) => None,
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::Div(a, b)
        | Expr::Rem(a, b)
        | Expr::And(a, b)
        | Expr::Or(a, b)
        | Expr::Xor(a, b)
        | Expr::Shl(a, b)
        | Expr::ShrU(a, b)
        | Expr::ShrS(a, b) => condition(a).or_else(|| condition(b)),
        Expr::If(f, ..) => Some(condition(&f.lhs).or_else(|| condition(&f.rhs)).unwrap_or(f)),
    }
}

/// Whether `e` is nested at most `MAX_DEPTH` deep and has at most `*left` nodes, which are
/// taken off: everything here recurses over expressions.
pub(crate) fn shallow(e: &Expr, left: &mut usize, depth: usize) -> bool {
    let Some((rest, deeper)) = left.checked_sub(1).zip(depth.checked_add(1).filter(|d| *d < MAX_DEPTH)) else {
        return false;
    };
    *left = rest;
    match e {
        Expr::Const(_) | Expr::Atom(_) | Expr::Flag(_) => true,
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::Div(a, b)
        | Expr::Rem(a, b)
        | Expr::And(a, b)
        | Expr::Or(a, b)
        | Expr::Xor(a, b)
        | Expr::Shl(a, b)
        | Expr::ShrU(a, b)
        | Expr::ShrS(a, b) => shallow(a, left, deeper) && shallow(b, left, deeper),
        Expr::If(f, a, b) => [&f.lhs, &f.rhs, &**a, &**b].into_iter().all(|x| shallow(x, left, deeper)),
    }
}

impl Form {
    fn condition(&self) -> Option<&Fact> {
        match self {
            Form::Lit(f) => condition(&f.lhs).or_else(|| condition(&f.rhs)),
            Form::All(ps) | Form::Any(ps) => ps.iter().find_map(Form::condition),
        }
    }

    fn decide(&self, c: &Fact, value: bool, b: &mut Builder) -> Option<Form> {
        Some(match self {
            Form::Lit(f) if condition(&f.lhs).or_else(|| condition(&f.rhs)).is_none() => self.clone(),
            Form::Lit(f) => {
                let f = Fact { rel: f.rel, lhs: decide(&f.lhs, c, value), rhs: decide(&f.rhs, c, value), holds: f.holds };
                b.form(&f, true, 0)?
            }
            Form::All(ps) => all(ps.iter().map(|p| p.decide(c, value, b)).collect::<Option<_>>()?),
            Form::Any(ps) => any(ps.iter().map(|p| p.decide(c, value, b)).collect::<Option<_>>()?),
        })
    }
}

impl Problem {
    /// What has to be refuted to prove `goal` from `hyps`: `goal` is false and every one of
    /// `hyps` true. `None` when the goal is too large to take apart; a hypothesis that is
    /// too large is left out, which can only make the refutation harder.
    pub fn new(bits: u32, hyps: &[Fact], goal: &Fact, max_nodes: usize) -> Option<Problem> {
        let mut nodes = max_nodes;
        let mut small = |f: &Fact| {
            let mut left = nodes;
            let ok = shallow(&f.lhs, &mut left, 0) && shallow(&f.rhs, &mut left, 0);
            if ok {
                nodes = left;
            }
            ok
        };
        if !small(goal) {
            return None;
        }
        let mut b = Builder { left: MAX_FORMS, bits };
        let mut facts = vec![(0, b.form(goal, false, 0)?)];
        for (n, h) in (1..).zip(hyps) {
            if small(h) {
                let mut own = Builder { left: b.left, bits };
                if let Some(f) = own.form(h, true, 0) {
                    b.left = own.left;
                    facts.push((n, f));
                }
            }
        }
        Some(Problem { facts, bits, next: hyps.len().checked_add(1)? })
    }

    /// The first condition on which a term inside arithmetic depends, and the number of the fact with it.
    pub fn condition(&self) -> Option<(usize, Fact)> {
        self.facts.iter().find_map(|(n, f)| Some((*n, f.condition()?.clone())))
    }

    /// The problem when `c` is `value`: a case that has to be refuted, like the other one.
    pub fn case(&self, c: &Fact, value: bool) -> Option<Problem> {
        let mut b = Builder { left: MAX_FORMS, bits: self.bits };
        let known = b.form(c, value, 0)?;
        let facts = self.facts.iter().map(|(n, f)| Some((*n, f.decide(c, value, &mut b)?)));
        let facts = facts.chain([Some((self.next, known))]).collect::<Option<_>>()?;
        Some(Problem { facts, bits: self.bits, next: self.next.checked_add(1)? })
    }
}
