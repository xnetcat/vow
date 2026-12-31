//! What an `auto` asks, in the words in which a checker without a solver reads it: terms as they stand, with nothing computed
//! (`docs/internals/self.md`, "Plans"). Nothing here is trusted: the one that follows the plan reads the terms itself.

use vow_core::builtins::*;
use vow_core::{Arm, Term, TermRef};

use crate::certificate::plan::{plan, Bits, Cond, Lit, Num, Planned, Question};
use crate::env::{mk, spine};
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
    let mut found = None;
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
        let Some(Planned { used, plan }) = plan(&a.q) else { return Ok(found.flatten()) };
        let named: Vec<(u8, usize)> = used.into_iter().filter_map(|i| picks.get(i.checked_sub(1)?).copied()).collect();
        let fewer = named.len() < picks.len();
        if let Some(plan) = plan {
            found = Some(written(ctx, &picks, plan));
        }
        if last || !fewer {
            return Ok(found.flatten());
        }
        // Once more with those that it needs.
        picks = named;
        last = true;
    }
}

/// The facts that a plan names, and the plan.
fn written(ctx: &Ctx, picks: &[(u8, usize)], plan: Vec<u8>) -> Option<Vec<u8>> {
    let mut out = vec![u8::try_from(picks.len()).ok()?];
    for (kind, l) in picks {
        out.push(*kind);
        out.extend(u32::try_from(ctx.len() - 1 - l).unwrap_or(u32::MAX).to_le_bytes());
    }
    out.extend(plan);
    Some(out)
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
            (Some(I64), _) => Some(Lit::Same(self.num(&self.flat(lhs)?)?, self.num(&self.flat(rhs)?)?, yes)),
            (Some(BOOL), Some(b)) => Some(Lit::Test(self.condition(lhs)?, b == yes)),
            (Some(BOOL), None) => Some(Lit::Both(self.condition(lhs)?, self.condition(rhs)?, yes)),
            _ => None,
        })
    }

    /// That the variable at place `l` is the number that a `let` gives it.
    fn value(&mut self, ctx: &Ctx, l: usize) -> R<Option<Lit>> {
        if ctx.e[l].def.is_none() || global_name(&ctx.e[l].ty) != Some(I64) {
            return Ok(None);
        }
        let v = crate::env::var(u32::try_from(ctx.len() - 1 - l).unwrap_or(u32::MAX));
        Ok(Some(Lit::Same(self.num(&v)?, self.num(&self.flat(&up(self.m, ctx, l, true)?)?)?, true)))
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
                let bits = match (global_name(&h), args.len()) {
                    (Some(I64_AND), 2) => Some(Bits::And),
                    (Some(I64_SHL), 2) => Some(Bits::Shl),
                    (Some(I64_SHR_U), 2) => Some(Bits::ShrU),
                    (Some(I64_SHR_S), 2) => Some(Bits::ShrS),
                    (Some(I64_DIV), 3) => Some(Bits::Div),
                    (Some(I64_REM), 3) => Some(Bits::Rem),
                    _ => None,
                };
                let own = u32::try_from(i).unwrap_or(u32::MAX);
                if let Some(op) = bits {
                    self.q.nums[i] = Num::Bits(own, op, self.num(&args[0])?, self.num(&args[1])?);
                } else if let Term::Int { value, .. } = &**t {
                    self.q.nums[i] = Num::Const(*value);
                } else if let Some(c) = choice(t).filter(|c| !c.proof) {
                    let (s, yes, no) = (self.cond(&c.scrut)?, self.num(&c.yes)?, self.num(&c.no)?);
                    self.q.nums[i] = Num::If(own, Box::new(s), yes, no);
                }
                return Ok(i);
            }
        };
        let (a, b) = (self.num(&args[0])?, self.num(&args[1])?);
        self.q.nums[i] = Num::Op(op, a, b);
        Ok(i)
    }

    /// How a number or a condition is read (`tt.flatten` in `apps/vcheck/facts.vow`).
    fn flat(&self, t: &TermRef) -> R<TermRef> {
        Ok(self.outside(t, 0)?.unwrap_or_else(|| t.clone()))
    }

    /// `t` outside of the `k` proofs that it is below: each `if` without the proof of its condition if no arm names it, in conditions and in the
    /// arguments of functions. `None` if it names one of them.
    fn outside(&self, t: &TermRef, k: u32) -> R<Option<TermRef>> {
        let _g = self.m.enter()?;
        self.m.tick(1)?;
        if let Term::App { fun, arg, span } = &**t {
            let (Some(fun), Some(arg)) = (self.outside(fun, k)?, self.outside(arg, k)?) else { return Ok(None) };
            return Ok(Some(mk(Term::App { fun, arg, span: *span })));
        }
        if let (Some(c), Term::Match { scrut_ty, arms, span, .. }) = (choice(t), &**t) {
            let inside = k + u32::from(c.proof);
            if let (Some(scrut), Some(yes), Some(no)) =
                (self.outside(&c.scrut, k)?, self.outside(&c.yes, inside)?, self.outside(&c.no, inside)?)
            {
                let arms = arms.iter().map(|a| Arm { body: if &*a.ctor == "true" { &yes } else { &no }.clone(), ..a.clone() }).collect();
                return Ok(Some(mk(Term::Match {
                    scrut,
                    scrut_ty: scrut_ty.clone(),
                    eq_name: None,
                    motive: None,
                    arms,
                    borrow: false,
                    span: *span,
                })));
            }
        }
        for i in 0..k {
            if self.m.has_free(t, i)? {
                return Ok(None);
            }
        }
        let gone = vec![mk(Term::Hole { span: vow_core::Span::NONE }); k as usize];
        Ok(Some(if k == 0 { t.clone() } else { self.m.rebind(t, &gone, 0)? }))
    }

    fn condition(&mut self, t: &TermRef) -> R<Cond> {
        let t = self.flat(t)?;
        self.cond(&t)
    }

    fn cond(&mut self, t: &TermRef) -> R<Cond> {
        let _g = self.m.enter()?;
        self.m.tick(1)?;
        if let Some(b) = truth(t) {
            return Ok(Cond::Is(b));
        }
        let (h, args) = spine(t);
        let rel = match global_name(&h) {
            Some(I64_EQ) => Some(Rel::Eq),
            Some(I64_LT) => Some(Rel::Lt),
            Some(I64_LE) => Some(Rel::Le),
            Some(I64_ADD_FITS) => Some(Rel::Fits(Op::Add)),
            Some(I64_SUB_FITS) => Some(Rel::Fits(Op::Sub)),
            Some(I64_MUL_FITS) => Some(Rel::Fits(Op::Mul)),
            _ => None,
        };
        if let (Some(rel), [a, b]) = (rel, args.as_slice()) {
            return Ok(Cond::Test(rel, self.num(a)?, self.num(b)?));
        }
        if let Some(c) = choice(t).filter(|c| !c.proof) {
            return Ok(Cond::If(Box::new([self.cond(&c.scrut)?, self.cond(&c.yes)?, self.cond(&c.no)?])));
        }
        self.flag(t)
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
