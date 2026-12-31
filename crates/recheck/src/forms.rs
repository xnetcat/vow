//! The forms that only a body has (docs/LANGUAGE.md 3.2, 3.4, 3.7, 5.10, 6.6, 6.9), for [`crate::read`]: loops, patterns in patterns,
//! texts with values, `par let`, `spawn`, `provide` and `?`. A body is read when it is compared, not before.

use vow_core::{Ends, Mult};

use crate::read::{Arm, At, Binder, Expr, Origin, Param, Reader, Says, Statement, Tok, Token, Unread, R};
use crate::text;

/// The text of a body, from its `{` to its `}`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct BodyText<'s> {
    /// The member of the interface or the instance, or nothing.
    pub of: &'s str,
    pub text: &'s str,
    /// Where it starts in its file.
    pub from: usize,
    /// The number of its first word among those of the file.
    pub first: usize,
}

#[derive(Clone, Debug)]
pub(crate) enum Pattern<'s> {
    /// `_`
    Any,
    /// A name alone: of an arm a constructor, or the value in a last arm, and in a pattern a variable.
    Name(&'s str),
    Ctor(&'s str, Vec<Pattern<'s>>),
    Int(i64),
    Text(Vec<u8>),
}

#[derive(Clone, Debug)]
pub(crate) enum Piece<'s> {
    Text(Vec<u8>),
    Value(Expr<'s>),
}

/// A variable of a loop.
#[derive(Clone, Debug)]
pub(crate) struct State<'s> {
    pub mult: Mult,
    pub name: &'s str,
    pub ty: Expr<'s>,
    /// A ghost one without it starts as `auto`.
    pub first: Option<Expr<'s>>,
}

/// What a `for` goes through.
#[derive(Clone, Debug)]
pub(crate) enum Through<'s> {
    Range { lo: Expr<'s>, hi: Expr<'s>, closed: bool },
    Elements(Expr<'s>),
}

/// A service that a `provide` gives.
#[derive(Clone, Debug)]
pub(crate) enum Provided<'s> {
    /// Each operation with the names of its parameters.
    Each { of: String, ops: Vec<(&'s str, Vec<&'s str>, Expr<'s>)> },
    /// `S = m(a, b)`
    With { of: String, module: String, args: Vec<Expr<'s>> },
}

/// `x: T = e` in a `par let`.
#[derive(Clone, Debug)]
pub(crate) struct Branch<'s> {
    pub name: &'s str,
    pub ty: Option<Expr<'s>>,
    pub val: Expr<'s>,
}

impl<'s> Branch<'s> {
    /// What runs, and whether a `?` is behind it.
    pub fn value(&self) -> (&Expr<'s>, bool) {
        if let Expr::Runs(r) = &self.val {
            if let Runs::Try(of) = &**r {
                return (of, true);
            }
        }
        (&self.val, false)
    }
}

#[derive(Clone, Debug)]
pub(crate) enum Runs<'s> {
    /// `e?`
    Try(Expr<'s>),
    Values(Vec<Piece<'s>>),
    Loop {
        states: Vec<State<'s>>,
        ret: Expr<'s>,
        conditions: Vec<Param<'s>>,
        measure: Option<Expr<'s>>,
        ends: Ends,
        body: Expr<'s>,
    },
    For {
        name: &'s str,
        through: Through<'s>,
        carried: Option<(&'s str, Expr<'s>, Expr<'s>)>,
        conditions: Vec<Param<'s>>,
        body: Expr<'s>,
    },
    Continue(Vec<Expr<'s>>),
    Break(Option<Expr<'s>>),
    /// The branches and what follows.
    Par(Vec<Branch<'s>>, Expr<'s>),
    /// The call and what follows.
    Spawn(Expr<'s>, Expr<'s>),
    Provide(Vec<Provided<'s>>, Expr<'s>),
}

impl<'s> Runs<'s> {
    /// Gives `f` each expression in it.
    pub(crate) fn parts<'e>(&'e self, f: &mut dyn FnMut(&'e Expr<'s>)) {
        match self {
            Runs::Try(e) => f(e),
            Runs::Values(pieces) => {
                for p in pieces {
                    if let Piece::Value(e) = p {
                        f(e);
                    }
                }
            }
            Runs::Loop { states, ret, conditions, measure, body, .. } => {
                for s in states {
                    f(&s.ty);
                    s.first.iter().for_each(&mut *f);
                }
                f(ret);
                conditions.iter().for_each(|c| f(&c.ty));
                measure.iter().for_each(&mut *f);
                f(body);
            }
            Runs::For { through, carried, conditions, body, .. } => {
                match through {
                    Through::Range { lo, hi, .. } => {
                        f(lo);
                        f(hi);
                    }
                    Through::Elements(e) => f(e),
                }
                if let Some((_, ty, first)) = carried {
                    f(ty);
                    f(first);
                }
                conditions.iter().for_each(|c| f(&c.ty));
                f(body);
            }
            Runs::Continue(args) => args.iter().for_each(f),
            Runs::Break(e) => e.iter().for_each(f),
            Runs::Par(branches, rest) => {
                for b in branches {
                    b.ty.iter().for_each(&mut *f);
                    f(&b.val);
                }
                f(rest);
            }
            Runs::Spawn(call, rest) => {
                f(call);
                f(rest);
            }
            Runs::Provide(all, body) => {
                for p in all {
                    match p {
                        Provided::Each { ops, .. } => ops.iter().for_each(|(.., e)| f(e)),
                        Provided::With { args, .. } => args.iter().for_each(&mut *f),
                    }
                }
                f(body);
            }
        }
    }
}

/// Reads the body `b` of the function `name`, which stands in `s`.
pub(crate) fn body<'s>(s: &Statement<'s>, b: &BodyText<'s>, name: &str) -> Result<Expr<'s>, Unread> {
    let of = if s.derived { Origin::Derive(s.span) } else { Origin::File(s.span.file) };
    // `proc main() { .. }` ends with the status 0 (3.7).
    let exits = matches!(&s.says, Says::Function(w) if s.name == "main" && w.is_proc && w.ret.is_none());
    let (text, words) = &s.whole;
    let mut r = Reader::at(of, (text, 0), (words.clone(), b.first), name.to_string());
    r.body = true;
    let block = r.sequence(exits)?;
    Ok(if s.name.starts_with("bench \"") { measured(block, &words[b.first..r.at]) } else { block })
}

/// What `bench "name" { .. }` with this block stands for: the block, if it calls `bench.each` or `bench.fresh`, or that with the block as one round (10).
fn measured<'s>(block: Expr<'s>, words: &[Token<'s>]) -> Expr<'s> {
    let calls =
        |w: &[Token<'s>]| matches!([&w[0].tok, &w[1].tok, &w[2].tok], [Tok::Word("bench"), Tok::Sign("."), Tok::Word("each" | "fresh")]);
    let val = if words.windows(3).any(calls) {
        block
    } else {
        let round = Binder { mult: Mult::Many, name: "_", ty: None };
        Expr::Call(Box::new(Expr::Name(vec!["bench", "each"])), vec![Expr::Lambda(vec![round], Box::new(block))])
    };
    Expr::Let { ghost: false, name: "_", ty: None, val: Box::new(val), body: Box::new(Expr::Name(vec!["true"])) }
}

/// One of the steps before the end of a block.
enum Step<'s> {
    Let(bool, &'s str, Option<Expr<'s>>, Expr<'s>),
    Pattern(Arm<'s>, Expr<'s>, Vec<Arm<'s>>),
    Par(Vec<Branch<'s>>),
    Spawn(Expr<'s>),
}

fn arm<'s>(pattern: Pattern<'s>, body: Expr<'s>) -> Arm<'s> {
    let plain = |p: &Pattern<'s>| match p {
        Pattern::Any => Some("_"),
        Pattern::Name(n) => Some(*n),
        _ => None,
    };
    let (ctor, fields) = match &pattern {
        Pattern::Any => (None, Some(Vec::new())),
        Pattern::Name(n) => (Some(*n), Some(Vec::new())),
        Pattern::Ctor(n, of) => (Some(*n), of.iter().map(plain).collect()),
        Pattern::Int(_) | Pattern::Text(_) => (None, None),
    };
    match fields {
        Some(fields) => Arm { ctor, fields, pattern: None, body },
        None => Arm { ctor: None, fields: Vec::new(), pattern: Some(pattern), body },
    }
}

impl<'s> Reader<'s> {
    fn next(&self, n: usize) -> Option<&Tok<'s>> {
        self.toks.get(self.at + n).map(|t| &t.tok)
    }

    /// Whether the word `w` is here with a name behind it.
    fn is_word_before_name(&self, w: &str) -> bool {
        self.is_word(w) && matches!(self.next(1), Some(Tok::Word(_)))
    }

    /// A form that starts here, if one does.
    pub(crate) fn form(&mut self) -> R<Option<Expr<'s>>> {
        let runs = match self.peek() {
            Tok::Values => Runs::Values(self.values()?),
            Tok::Word("loop") if self.sign_after("(") => {
                self.at += 2;
                self.below(Self::rounds)?
            }
            Tok::Word("for") if self.is_word_before_name("for") => {
                self.at += 1;
                self.below(Self::each)?
            }
            Tok::Word("provide") if self.is_word_before_name("provide") => {
                self.at += 1;
                self.below(Self::provide)?
            }
            Tok::Word("continue") if self.sign_after("(") => {
                self.at += 2;
                Runs::Continue(self.list(")", Self::argument)?)
            }
            Tok::Word("break") if self.sign_after("(") => {
                self.at += 2;
                let value = if self.is_sign(")") { None } else { Some(self.expr()?) };
                self.need(")")?;
                Runs::Break(value)
            }
            // What a proof is looked for with (8.3) is not what it proves.
            Tok::Word("auto") if self.sign_after("(") => {
                self.at += 1;
                self.skip()?;
                return Ok(Some(Expr::Auto));
            }
            _ => return Ok(None),
        };
        Ok(Some(Expr::Runs(Box::new(runs))))
    }

    /// The pieces of the text with values here.
    fn values(&mut self) -> R<Vec<Piece<'s>>> {
        let t = &self.toks[self.at];
        let whole = &self.text[t.start..t.end];
        let Some(pieces) = text::pieces(whole) else { return self.unread("a text with values") };
        let mut out = Vec::new();
        for p in pieces {
            out.push(match p {
                text::Part::Bytes(b) => Piece::Text(b),
                text::Part::Value(from, to) => {
                    let start = self.toks[self.at].start + from;
                    let mut inner = Reader::new(self.origin(), &self.text[start..start + to - from], self.from + start, self.name());
                    inner.body = true;
                    inner.deep_as(self);
                    let e = inner.expr()?;
                    if *inner.peek() != Tok::End {
                        return inner.unread("something else than the end of a value in a text");
                    }
                    Piece::Value(e)
                }
            });
        }
        self.at += 1;
        Ok(out)
    }

    fn state(&mut self) -> R<State<'s>> {
        let mult = self.mult();
        let name = self.identifier()?;
        self.need(":")?;
        let ty = self.expr()?;
        let first = if self.sign("=") { Some(self.expr()?) } else { None };
        if first.is_none() && mult != Mult::Ghost {
            return self.unread("a variable of a loop without a first value");
        }
        Ok(State { mult, name, ty, first })
    }

    /// Behind `loop (`.
    fn rounds(&mut self) -> R<Runs<'s>> {
        let states = self.list(")", Self::state)?;
        self.need("->")?;
        let ret = self.expr()?;
        let mut conditions = Vec::new();
        self.conditions(&mut conditions)?;
        let (mut ends, mut measure) = (Ends::Unsaid, None);
        if self.word("forever") {
            ends = Ends::Forever;
        } else if self.word("ends") {
            if !self.word("by") {
                return self.unread("something else than `by`");
            }
            ends = Ends::Always;
            measure = Some(self.expr()?);
        }
        Ok(Runs::Loop { states, ret, conditions, measure, ends, body: self.sequence(false)? })
    }

    /// Behind `for`.
    fn each(&mut self) -> R<Runs<'s>> {
        let name = self.identifier()?;
        if !self.word("in") {
            return self.unread("something else than `in`");
        }
        let lo = self.sum()?;
        let through = if self.sign("..") {
            Through::Range { lo, hi: self.sum()?, closed: false }
        } else if self.sign("..=") {
            Through::Range { lo, hi: self.sum()?, closed: true }
        } else {
            Through::Elements(lo)
        };
        let mut carried = None;
        if self.word("with") {
            let name = self.identifier()?;
            self.need(":")?;
            let ty = self.expr()?;
            self.need("=")?;
            carried = Some((name, ty, self.expr()?));
        }
        let mut conditions = Vec::new();
        self.conditions(&mut conditions)?;
        Ok(Runs::For { name, through, carried, conditions, body: self.sequence(false)? })
    }

    /// Behind `provide`.
    fn provide(&mut self) -> R<Runs<'s>> {
        let mut all = Vec::new();
        loop {
            let of = self.path()?.join(".");
            // The types are those of the service; what it is given for its parameters is compared there.
            if self.is_sign("(") {
                self.skip()?;
            }
            if self.sign("=") {
                let module = self.path()?.join(".");
                let args = if self.sign("(") { self.list(")", Self::expr)? } else { Vec::new() };
                all.push(Provided::With { of, module, args });
            } else {
                self.need("{")?;
                let ops = self.list("}", |r| {
                    let name = r.identifier()?;
                    r.need("(")?;
                    let params = r.list(")", Self::identifier)?;
                    r.need("=>")?;
                    Ok((name, params, r.expr()?))
                })?;
                all.push(Provided::Each { of, ops });
            }
            if !self.sign(",") {
                break;
            }
        }
        Ok(Runs::Provide(all, self.sequence(false)?))
    }

    /// The pattern of an arm (`outer`) or in another one (3.4).
    fn pattern(&mut self, outer: bool) -> R<Pattern<'s>> {
        self.below(|r| {
            let p = match r.peek().clone() {
                Tok::Text(b) => Pattern::Text(b),
                Tok::Int(n) => match i64::try_from(n) {
                    Ok(n) => Pattern::Int(n),
                    Err(_) => return r.unread("a number over 9223372036854775807"),
                },
                Tok::Sign("-") => {
                    let Some(Tok::Int(n)) = r.next(1) else { return r.unread("something else than a number behind `-`") };
                    let Some(n) = 0i64.checked_sub_unsigned(*n) else { return r.unread("a number that is too small") };
                    r.at += 1;
                    Pattern::Int(n)
                }
                Tok::Word(w) => {
                    r.at += 1;
                    if r.sign("(") {
                        return Ok(Pattern::Ctor(w, r.list(")", |r| r.pattern(false))?));
                    }
                    return Ok(match w {
                        "_" => Pattern::Any,
                        "true" | "false" if !outer => Pattern::Ctor(w, Vec::new()),
                        _ => Pattern::Name(w),
                    });
                }
                _ => return r.unread("something else than a pattern"),
            };
            r.at += 1;
            Ok(p)
        })
    }

    /// `{ pattern => body, .. }`
    pub(crate) fn arms(&mut self) -> R<Vec<Arm<'s>>> {
        self.need("{")?;
        self.arms_with(false)
    }

    fn arms_with(&mut self, exits: bool) -> R<Vec<Arm<'s>>> {
        let mut arms = Vec::new();
        while !self.sign("}") {
            let pattern = self.pattern(true)?;
            self.need("=>")?;
            let from = self.at;
            let mut body = self.expr()?;
            let block = matches!(self.toks[self.at - 1].tok, Tok::Sign("}"));
            if exits {
                body = self.exiting(from, body)?;
            }
            arms.push(arm(pattern, body));
            if !self.sign(",") && !block && !self.is_sign("}") {
                return self.unread("something else than the end of an arm");
            }
        }
        Ok(arms)
    }

    /// The arm `body`, which starts at the token `from`, in a `main` without a result: a statement, and then the status 0. In a block that is
    /// the whole arm its last expression is that statement.
    fn exiting(&mut self, from: usize, body: Expr<'s>) -> R<Expr<'s>> {
        let end = self.at;
        self.at = from;
        if self.is_sign("{") {
            self.skip()?;
            if self.at == end {
                self.at = from;
                return self.sequence(true);
            }
        }
        self.at = end;
        let zero = Expr::Int(0, At(self.from + self.toks[end - 1].end));
        Ok(Expr::Let { ghost: false, name: "_", ty: None, val: Box::new(body), body: Box::new(zero) })
    }

    /// A block. With `exits` it is that of a `main` without a result: its last expression is a statement, and its value 0 (3.7).
    pub(crate) fn sequence(&mut self, exits: bool) -> R<Expr<'s>> {
        self.need("{")?;
        let mut steps = Vec::new();
        let mut last = loop {
            if self.sign("}") {
                break None;
            }
            if self.is_word("par") && matches!(self.next(1), Some(Tok::Word("let"))) {
                self.at += 2;
                steps.push(Step::Par(self.branches()?));
                continue;
            }
            if self.is_word_before_name("spawn") {
                self.at += 1;
                steps.push(Step::Spawn(self.expr()?));
                self.need(";")?;
                continue;
            }
            let ghost = self.is_word("ghost") && matches!(self.next(1), Some(Tok::Word("let")));
            self.at += usize::from(ghost);
            if self.word("let") {
                steps.push(self.binding(ghost, exits)?);
                continue;
            }
            let e = self.expr()?;
            if self.sign("}") {
                break Some(e);
            }
            // One that ends with a brace needs no `;`. What stands behind it goes on with it if it can: `(` calls it.
            let block = matches!(self.toks[self.at - 1].tok, Tok::Sign("}"));
            if !self.sign(";") && !block {
                return self.unread("something else than the end of a statement");
            }
            steps.push(Step::Let(false, "_", None, e));
        };
        if exits {
            if let Some(e) = last.take() {
                steps.push(Step::Let(false, "_", None, e));
            }
            last = Some(Expr::Int(0, At(self.from + self.toks[self.at - 1].start)));
        }
        self.adds(steps.len())?;
        Ok(steps.into_iter().rev().fold(last.unwrap_or(Expr::Unit), |rest, step| match step {
            Step::Let(ghost, name, ty, val) => Expr::Let { ghost, name, ty: ty.map(Box::new), val: Box::new(val), body: Box::new(rest) },
            Step::Pattern(first, on, others) => {
                let arms = std::iter::once(Arm { body: rest, ..first }).chain(others).collect();
                Expr::Match { on: Box::new(on), with: None, returns: None, arms }
            }
            Step::Par(branches) => Expr::Runs(Box::new(Runs::Par(branches, rest))),
            Step::Spawn(call) => Expr::Runs(Box::new(Runs::Spawn(call, rest))),
        }))
    }

    /// Behind `let`.
    fn binding(&mut self, ghost: bool, exits: bool) -> R<Step<'s>> {
        if self.sign_after("(") {
            let first = arm(self.pattern(true)?, Expr::Unit);
            self.need("=")?;
            let on = self.expr()?;
            let mut others = Vec::new();
            if self.word("else") {
                self.need("{")?;
                others = self.arms_with(exits)?;
            }
            self.need(";")?;
            return Ok(Step::Pattern(first, on, others));
        }
        let b = self.branch()?;
        self.need(";")?;
        Ok(Step::Let(ghost, b.name, b.ty, b.val))
    }

    /// `x: T = e`
    fn branch(&mut self) -> R<Branch<'s>> {
        let name = self.identifier()?;
        let ty = if self.sign(":") { Some(self.expr()?) } else { None };
        self.need("=")?;
        Ok(Branch { name, ty, val: self.expr()? })
    }

    fn branches(&mut self) -> R<Vec<Branch<'s>>> {
        let mut out = vec![self.branch()?];
        while self.sign(",") {
            out.push(self.branch()?);
        }
        self.need(";")?;
        Ok(out)
    }
}
