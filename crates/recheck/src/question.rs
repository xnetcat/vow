//! What an `auto` asks, in the words in which a checker without a solver reads it: terms as they stand, with nothing computed
//! (`docs/internals/self.md`, "Plans"). Nothing here is trusted: the one that follows the plan reads the terms itself.

use vow_core::builtins::*;
use vow_core::{Term, TermRef};

use crate::certificate::plan::{plan, Cond, Lit, Num, Question};
use crate::decide::certificate;
use crate::env::spine;
use crate::facts::{choice, global_name, truth};
use crate::machine::{Ctx, Machine, R};
use crate::numbers::{Op, Rel};

/// The terms that were seen, each with its place in the question.
struct Asked<'m, 'g> {
    m: &'m Machine<'g>,
    q: Question,
    nums: Vec<TermRef>,
    flags: Vec<TermRef>,
}

/// The plan for `goal` from what the types of the variables at these places in the context say, with the facts in front that it names.
/// `None` if there is none.
pub(crate) fn planned(m: &Machine, ctx: &Ctx, goal_type: &TermRef, from: &[usize]) -> R<Option<Vec<u8>>> {
    let mut picks: Vec<(u8, usize)> = from.iter().map(|l| (0, *l)).collect();
    let mut last = false;
    loop {
        let mut a = Asked { m, q: Question::default(), nums: Vec::new(), flags: Vec::new() };
        let Some(goal) = a.says(goal_type, false)? else { return Ok(None) };
        a.q.lits.push(goal);
        for (kind, l) in &picks {
            let lit = if *kind == 0 { a.says(&up(m, ctx, *l, false)?, true)? } else { a.value(ctx, *l)? };
            let Some(lit) = lit else { return Ok(None) };
            a.q.lits.push(lit);
        }
        if !last {
            // A `let` is its number.
            let mut i = 0;
            while i < a.nums.len() {
                if let Term::Var { idx, .. } = &*a.nums[i].clone() {
                    let l = ctx.len().checked_sub(1 + *idx as usize);
                    if let Some((l, Some(lit))) = l.map(|l| Ok((l, a.value(ctx, l)?))).transpose()? {
                        picks.push((1, l));
                        a.q.lits.push(lit);
                    }
                }
                i += 1;
            }
        }
        let Some(facts) = a.q.lits.iter().map(|l| a.q.fact(l)).collect::<Option<Vec<_>>>() else { return Ok(None) };
        let mut goal = facts[0].clone();
        goal.holds = !goal.holds;
        let Some((certificate, used)) = certificate(&facts[1..], &goal) else { return Ok(None) };
        if !last && used.len() < picks.len() {
            // Once more with those that it needs.
            picks = used.into_iter().filter_map(|i| picks.get(i).copied()).collect();
            last = true;
            continue;
        }
        let Some(plan) = plan(&a.q, &certificate) else { return Ok(None) };
        let Ok(n) = u8::try_from(picks.len()) else { return Ok(None) };
        let mut out = vec![n];
        for (kind, l) in picks {
            out.push(kind);
            out.extend(u32::try_from(ctx.len() - 1 - l).unwrap_or(u32::MAX).to_le_bytes());
        }
        out.extend(plan);
        return Ok(Some(out));
    }
}

/// The type of the variable at place `l`, or its value, where the goal stands.
fn up(m: &Machine, ctx: &Ctx, l: usize, value: bool) -> R<TermRef> {
    let e = &ctx.e[l];
    let t = if value { e.def.as_ref().unwrap_or(&e.ty) } else { &e.ty };
    m.shift(t, u32::try_from(ctx.len() - l).unwrap_or(u32::MAX))
}

impl Asked<'_, '_> {
    /// What a type says, or that it is not so.
    fn says(&mut self, t: &TermRef, yes: bool) -> R<Option<Lit>> {
        let Term::Eq { ty, lhs, rhs, .. } = &**t else { return Ok(None) };
        Ok(match (global_name(ty), truth(rhs)) {
            (Some(I64), _) => Some(Lit::Same(self.num(lhs)?, self.num(rhs)?, yes)),
            (Some(BOOL), Some(b)) => Some(Lit::Test(self.condition(lhs)?, b == yes)),
            _ => None,
        })
    }

    /// That the variable at place `l` is the number that a `let` gives it.
    fn value(&mut self, ctx: &Ctx, l: usize) -> R<Option<Lit>> {
        if ctx.e[l].def.is_none() || global_name(&ctx.e[l].ty) != Some(I64) {
            return Ok(None);
        }
        let v = crate::env::var(u32::try_from(ctx.len() - 1 - l).unwrap_or(u32::MAX));
        Ok(Some(Lit::Same(self.num(&v)?, self.num(&up(self.m, ctx, l, true)?)?, true)))
    }

    fn num(&mut self, t: &TermRef) -> R<usize> {
        let _g = self.m.enter()?;
        self.m.tick(1)?;
        for (i, u) in self.nums.iter().enumerate() {
            if self.m.syn_eq(t, u)? {
                return Ok(i);
            }
        }
        let i = self.nums.len();
        self.nums.push(t.clone());
        self.q.nums.push(Num::Unknown(u32::try_from(i).unwrap_or(u32::MAX)));
        let (h, args) = spine(t);
        let op = match (global_name(&h), args.len()) {
            (Some(I64_ADD | I64_ADD_OR_STOP), 2) | (Some(I64_ADD_EXACT), 3) => Op::Add,
            (Some(I64_SUB | I64_SUB_OR_STOP), 2) | (Some(I64_SUB_EXACT), 3) => Op::Sub,
            (Some(I64_MUL | I64_MUL_OR_STOP), 2) | (Some(I64_MUL_EXACT), 3) => Op::Mul,
            _ => {
                if let Term::Int { value, .. } = &**t {
                    self.q.nums[i] = Num::Const(*value);
                }
                return Ok(i);
            }
        };
        let (a, b) = (self.num(&args[0])?, self.num(&args[1])?);
        self.q.nums[i] = Num::Op(op, a, b);
        Ok(i)
    }

    /// How a condition is read.
    fn condition(&mut self, t: &TermRef) -> R<Cond> {
        match self.cond(t)? {
            Some(c) => Ok(c),
            None => self.flag(t),
        }
    }

    /// `None` when an arm of an `if` in it names the proof of its condition.
    fn cond(&mut self, t: &TermRef) -> R<Option<Cond>> {
        let _g = self.m.enter()?;
        self.m.tick(1)?;
        if let Some(b) = truth(t) {
            return Ok(Some(Cond::Is(b)));
        }
        let (h, args) = spine(t);
        let rel = match global_name(&h) {
            Some(I64_EQ) => Some(Rel::Eq),
            Some(I64_LT) => Some(Rel::Lt),
            Some(I64_LE) => Some(Rel::Le),
            _ => None,
        };
        if let (Some(rel), [a, b]) = (rel, args.as_slice()) {
            return Ok(Some(Cond::Test(rel, self.num(a)?, self.num(b)?)));
        }
        if let Some(c) = choice(t) {
            let mut arms = [c.yes, c.no];
            if c.proof {
                for a in &mut arms {
                    if self.m.has_free(a, 0)? {
                        return Ok(None);
                    }
                    *a = self.m.rebind(a, &[crate::env::mk(Term::Hole { span: vow_core::Span::NONE })], 0)?;
                }
            }
            let [yes, no] = arms;
            let (Some(s), Some(yes), Some(no)) = (self.cond(&c.scrut)?, self.cond(&yes)?, self.cond(&no)?) else { return Ok(None) };
            return Ok(Some(Cond::If(Box::new([s, yes, no]))));
        }
        self.flag(t).map(Some)
    }

    fn flag(&mut self, t: &TermRef) -> R<Cond> {
        for (i, u) in self.flags.iter().enumerate() {
            if self.m.syn_eq(t, u)? {
                return Ok(Cond::Flag(u32::try_from(i).unwrap_or(u32::MAX)));
            }
        }
        self.flags.push(t.clone());
        Ok(Cond::Flag(u32::try_from(self.flags.len() - 1).unwrap_or(u32::MAX)))
    }
}
