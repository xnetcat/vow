//! Which owned variables a term reads and which it consumes, and the two rewritings that depend on
//! it (docs/LANGUAGE.md 7.3): what a call reads of a value that it also consumes is computed before
//! it, and a loop that ends with an owned value from outside of it carries that value along.
//!
//! The ownership checker and the second checker look at the result. A mistake here is an error
//! where there could have been none. Only what `uses_borrowed` misses, a function that borrows, is left to the second checker alone.

use std::collections::BTreeSet;

use vow_core::builtins::{BOOL, BOOL_FALSE, BOOL_TRUE};
use vow_core::{Arm, LoopVar, Mult, Name, Run, Span, Term, TermRef};

use crate::check::{Checker, Ctx, R};
use crate::place::Lent;
use crate::term_util::{has_loop, has_var, map_free, map_terms, map_vars, mk, spine, tree_size};
use crate::value::{vvar, Val, V};

/// Nodes that may be checked a second time because their loop carries a value along.
const MAX_REPEATED: u64 = 200_000;

/// The owned variables of the context, by index, that something reads and consumes.
#[derive(Clone, Default)]
struct Uses {
    read: BTreeSet<u32>,
    consumed: BTreeSet<u32>,
    /// How the loops around take what a `continue` gives them, the innermost last.
    rounds: Vec<Vec<Mult>>,
    /// One of them, one that is borrowed, or a function that borrows is used at all.
    borrowed: bool,
}

/// An argument: how it is passed, the term, its type and what its parameter is called.
pub(crate) type Passed = (Mult, TermRef, V, Name);

impl Checker<'_> {
    /// How the first `n` parameters of a function of the type `ty` are passed.
    fn passed(&self, ctx: &Ctx, ty: &V, n: usize) -> Vec<Mult> {
        let (mut ty, mut out) = (ty.clone(), Vec::with_capacity(n));
        while let (Val::Pi(m, _, _, c), true) = (&*ty.clone(), out.len() < n) {
            out.push(*m);
            ty = self.ev.inst(c, vvar(ctx.depth() + out.len()));
        }
        out
    }

    /// Adds what the elaborated term `t`, below `k` binders, does with the variables of `ctx`. A
    /// `place` is only looked at.
    fn uses(&self, ctx: &Ctx, t: &Term, k: u32, place: bool, out: &mut Uses) {
        let under = |n: usize| k.saturating_add(u32::try_from(n).unwrap_or(u32::MAX));
        match t {
            Term::Var { idx, .. } => {
                let Some(i) = idx.checked_sub(k) else { return };
                let level = ctx.depth().checked_sub(i as usize + 1);
                out.borrowed |= level.is_some_and(|l| matches!(ctx.mults[l], Mult::Linear | Mult::Ref) || ctx.borrowing.contains(&l));
                if level.is_some_and(|l| ctx.mults[l] == Mult::Linear) {
                    if place { &mut out.read } else { &mut out.consumed }.insert(i);
                }
            }
            Term::App { .. } => {
                let (head, args) = spine(t);
                let mults = match head {
                    Term::Global { name, .. } => self.ev.g.get(name).map(|g| self.passed(ctx, &g.ty, args.len())),
                    Term::Var { idx, .. } => {
                        let level = idx.checked_sub(k).and_then(|i| ctx.depth().checked_sub(i as usize + 1));
                        level.map(|l| self.passed(ctx, &ctx.tys[l], args.len()))
                    }
                    _ => None,
                };
                let assembles = place && self.constructs(head);
                self.uses(ctx, head, k, true, out);
                for (i, (a, _)) in args.iter().enumerate() {
                    match mults.as_ref().and_then(|m| m.get(i)) {
                        Some(Mult::Ghost) => {}
                        m => self.uses(ctx, a, k, m == Some(&Mult::Ref) || (assembles && m == Some(&Mult::Linear)), out),
                    }
                }
            }
            Term::Match { scrut, eq_name, arms, borrow, .. } => {
                self.uses(ctx, scrut, k, *borrow, out);
                arms.iter().for_each(|a| self.uses(ctx, &a.body, under(a.binders.len() + usize::from(eq_name.is_some())), place, out));
            }
            Term::Let { mult, val, body, .. } => {
                if *mult != Mult::Ghost {
                    self.uses(ctx, val, k, *mult == Mult::Ref, out);
                }
                self.uses(ctx, body, under(1), place, out);
            }
            Term::Lam { body, .. } => self.uses(ctx, body, under(1), false, out),
            Term::EqElim { base, .. } => self.uses(ctx, base, k, place, out),
            Term::Loop { vars, body, .. } => {
                vars.iter().filter(|v| v.mult != Mult::Ghost).for_each(|v| self.uses(ctx, &v.init, k, v.mult == Mult::Ref, out));
                out.rounds.push(vars.iter().map(|v| v.mult).collect());
                self.uses(ctx, body, under(vars.len()), place, out);
                out.rounds.pop();
            }
            Term::Continue { args, .. } => {
                let mults = out.rounds.last().cloned().unwrap_or_default();
                for (i, a) in args.iter().enumerate() {
                    self.uses(ctx, a, k, mults.get(i) == Some(&Mult::Ref), out);
                }
            }
            Term::Break { value, .. } => self.uses(ctx, value, k, place, out),
            _ => {}
        }
    }

    /// Whether `t`, elaborated, uses when it runs something of `ctx` that is owned or borrowed, or a function that borrows. An argument for a
    /// function of which nothing says how it takes it counts as used.
    pub(crate) fn uses_borrowed(&self, ctx: &Ctx, t: &Term) -> bool {
        let mut uses = Uses::default();
        self.uses(ctx, t, 0, false, &mut uses);
        uses.borrowed
    }

    /// The arguments of a call that have to be computed before it, in this order: when one consumes
    /// an owned variable that a later one reads, all that are not variables.
    pub(crate) fn read_first(&mut self, ctx: &Ctx, args: &[Passed], span: Span) -> R<Vec<Lent>> {
        if !ctx.mults.contains(&Mult::Linear) {
            return Ok(Vec::new());
        }
        // What consumes a variable may give a value that owns nothing: `vec.drop(v)`.
        let atom = |t: &Term| matches!(t, Term::Int { .. } | Term::Str { .. } | Term::Global { .. });
        let consumers: Vec<usize> = (1..args.len())
            .map(|i| i - 1)
            .filter(|&i| !matches!(args[i].0, Mult::Ghost | Mult::Ref) && !atom(&args[i].1))
            .filter(|&i| !matches!(&*args[i].1, Term::Var { .. }) || self.is_linear(ctx, &args[i].2))
            .collect();
        if consumers.is_empty() {
            return Ok(Vec::new());
        }
        let of = |i: usize| {
            let mut uses = Uses::default();
            if args[i].0 != Mult::Ghost {
                self.uses(ctx, &args[i].1, 0, args[i].0 == Mult::Ref, &mut uses);
            }
            uses
        };
        if consumers.iter().all(|&i| of(i).consumed.is_empty()) {
            return Ok(Vec::new());
        }
        let uses: Vec<Uses> = (0..args.len()).map(of).collect();
        // Whether `j` reads what `i` consumes.
        let reads = |j: usize, i: usize| i != j && !uses[j].read.is_disjoint(&uses[i].consumed);
        if !consumers.iter().any(|&i| (i + 1..args.len()).any(|j| reads(j, i))) {
            return Ok(Vec::new());
        }
        let moves = |i: &usize| match (args[*i].0, &*args[*i].1) {
            (Mult::Ghost, _) | (_, Term::Var { .. } | Term::Int { .. } | Term::Str { .. } | Term::Global { .. }) => false,
            // A lambda reads when it is called, which is after this.
            (_, Term::Lam { .. }) => false,
            (Mult::Ref, t) => !self.may_lend(ctx, t) && !self.view(ctx, t, &args[*i].2),
            _ => true,
        };
        let mut left: Vec<usize> = (0..args.len()).filter(moves).collect();
        let mut out = Vec::with_capacity(left.len());
        while !left.is_empty() {
            // Two that each read what the other consumes have no order.
            let Some(at) = left.iter().position(|&i| !left.iter().any(|&j| reads(j, i))) else { return Ok(Vec::new()) };
            let i = left.remove(at);
            let (_, _, ty, name) = &args[i];
            let mult = if self.is_linear(ctx, ty) { Mult::Linear } else { Mult::Many };
            out.push(Lent { arg: i, name: name.clone(), ty: self.quote(ctx, ty, span)?, mult });
        }
        Ok(out)
    }

    /// Adds to `ends` what the paths through the loop body `t`, below `k` binders, consume before a
    /// `break`, and to `goes_on` what they do before a `continue`. `so_far` is what came before `t`. With
    /// `lends` what a `break` gives stays where it is.
    fn paths(
        &self,
        ctx: &Ctx,
        t: &Term,
        (k, lends): (u32, bool),
        mut so_far: Uses,
        (ends, goes_on): (&mut BTreeSet<u32>, &mut BTreeSet<u32>),
    ) {
        let under = |n: usize| k.saturating_add(u32::try_from(n).unwrap_or(u32::MAX));
        match t {
            Term::Let { mult, val, body, .. } => {
                if *mult != Mult::Ghost {
                    self.uses(ctx, val, k, *mult == Mult::Ref, &mut so_far);
                }
                self.paths(ctx, body, (under(1), lends), so_far, (ends, goes_on));
            }
            Term::Match { scrut, eq_name, arms, borrow, .. } => {
                self.uses(ctx, scrut, k, *borrow, &mut so_far);
                for a in arms {
                    let k = under(a.binders.len() + usize::from(eq_name.is_some()));
                    self.paths(ctx, &a.body, (k, lends), so_far.clone(), (ends, goes_on));
                }
            }
            t => {
                self.uses(ctx, t, k, lends, &mut so_far);
                if let Term::Continue { .. } = t { goes_on } else { ends }.extend(so_far.consumed);
            }
        }
    }

    /// The loop `t`, whose body is `body` when it is elaborated, with the owned variables from
    /// outside of it that its `break`s consume as variables of its own. `None` when there are none.
    pub(crate) fn carrying(&mut self, ctx: &Ctx, t: &Term, body: &Term, lends: bool) -> R<Option<TermRef>> {
        let Term::Loop { vars, ret, ends: rounds, body: source, span } = t else { return Ok(None) };
        let n = u32::try_from(vars.len()).unwrap_or(u32::MAX);
        let (mut ends, mut goes_on) = (BTreeSet::new(), BTreeSet::new());
        let before = Uses { rounds: vec![vars.iter().map(|v| v.mult).collect()], ..Uses::default() };
        self.paths(ctx, body, (n, lends), before, (&mut ends, &mut goes_on));
        // What is gone in the next round cannot be carried there: that stays an error.
        // The oldest first: the type of a variable can mention those before it.
        let mut carried: Vec<u32> = ends.iter().rev().filter(|v| !goes_on.contains(v)).copied().collect();
        if carried.is_empty() {
            return Ok(None);
        }
        let owned = carried.len();
        // What is known about them is known in the loop: it goes along as proofs.
        for l in 0..ctx.depth() {
            let is_proof = ctx.mults[l] == Mult::Ghost && matches!(&*ctx.tys[l], Val::Eq(..));
            if is_proof && self.ev.quote(ctx.depth(), &ctx.tys[l]).is_some_and(|t| carried[..owned].iter().any(|c| has_var(&t, *c))) {
                carried.extend(u32::try_from(ctx.depth() - 1 - l));
            }
        }
        self.repeated = self.repeated.saturating_add(tree_size(source, MAX_REPEATED));
        if self.repeated > MAX_REPEATED {
            return Ok(None);
        }
        // The variable `r` from outside of the loop, below the first `n` new variables and `k` binders.
        let below = |n: usize, r: u32, k: u32, span: Span| {
            let n32 = u32::try_from(n).unwrap_or(u32::MAX);
            let idx = match carried.iter().take(n).position(|c| *c == r) {
                Some(j) => n32 - 1 - u32::try_from(j).unwrap_or(0),
                None => r.saturating_add(n32),
            };
            mk(Term::Var { idx: idx.saturating_add(k), span })
        };
        let outside = |r: u32, k: u32, span: Span| below(carried.len(), r, k, span);
        let mut all = Vec::with_capacity(vars.len() + carried.len());
        for (j, c) in carried.iter().enumerate() {
            let level = ctx.depth() - 1 - *c as usize;
            let ty = self.quote(ctx, &ctx.tys[level].clone(), *span)?;
            all.push(LoopVar {
                mult: if j < owned { Mult::Many } else { Mult::Ghost },
                name: ctx.names[level].clone(),
                ty: map_vars(&ty, 0, &|r, k, span| below(j, r, k, span)),
                init: mk(Term::Var { idx: *c, span: *span }),
                span: *span,
            });
        }
        for (i, v) in vars.iter().enumerate() {
            all.push(LoopVar { ty: map_vars(&v.ty, u32::try_from(i).unwrap_or(u32::MAX), &outside), ..v.clone() });
        }
        let body = map_terms(source, n, &|t, k| match &**t {
            Term::Var { idx, span } if *idx >= k => Some(outside(*idx - k, k, *span)),
            // Its `continue`s are its own.
            Term::Loop { .. } => Some(map_vars(t, k, &outside)),
            Term::Continue { args, span } => {
                let first = carried.iter().map(|c| outside(*c, k, *span));
                Some(mk(Term::Continue { args: first.chain(args.iter().map(|a| map_vars(a, k, &outside))).collect(), span: *span }))
            }
            _ => None,
        });
        Ok(Some(mk(Term::Loop { vars: all, ret: ret.clone(), ends: rounds.map(|m| map_vars(m, n, &outside)), body, span: *span })))
    }

    /// What to check in the place of `t`, an `&&` or `||` whose elaborated form is `done`, when its
    /// second operand consumes an owned variable, which the first one alone would leave behind: a
    /// term that computes both operands and then combines them. An operand with effects is never
    /// computed when the first one decides.
    pub(crate) fn both_operands(&mut self, ctx: &Ctx, t: &Term, done: &Term) -> Option<TermRef> {
        let (Term::Match { arms: whole, .. }, Term::Match { scrut, eq_name, arms, span, .. }) = (done, t) else { return None };
        let literal = |t: &Term| matches!(t, Term::Global { name, .. } if [BOOL_TRUE, BOOL_FALSE].contains(&&**name));
        let second = match arms.as_slice() {
            [a, b] if literal(&b.body) && !literal(&a.body) => 0,
            [a, b] if literal(&a.body) && !literal(&b.body) => 1,
            _ => return None,
        };
        let (written, checked) = (arms.get(second)?, whole.get(second)?);
        if written.ctor != checked.ctor || !ctx.mults.contains(&Mult::Linear) {
            return None;
        }
        let proof = u32::from(eq_name.is_some());
        let mut uses = Uses::default();
        self.uses(ctx, &checked.body, proof, false, &mut uses);
        if uses.consumed.is_empty() || self.mentions_proc(&checked.body) || has_loop(&checked.body) {
            return None;
        }
        self.repeated = self.repeated.saturating_add(tree_size(t, MAX_REPEATED));
        if self.repeated > MAX_REPEATED {
            return None;
        }
        let value = |idx: u32| mk(Term::Var { idx, span: *span });
        let both = |i: usize, a: &Arm| Arm { body: if i == second { value(proof) } else { a.body.clone() }, ..a.clone() };
        let combined = mk(Term::Match {
            scrut: value(1),
            scrut_ty: None,
            eq_name: eq_name.clone(),
            motive: None,
            arms: arms.iter().enumerate().map(|(i, a)| both(i, a)).collect(),
            borrow: false,
            span: *span,
        });
        let bool_ = mk(Term::Global { name: BOOL.into(), span: *span });
        let bind = |val: TermRef, body| {
            let (name, ty) = ("_".into(), Some(bool_.clone()));
            mk(Term::Let { mult: Mult::Many, name, ty, val, body, run: Run::Here, span: *span })
        };
        // The operand has no name for the equation around it.
        let operand = map_free(&written.body, 0, &|v| if proof == 1 { v } else { v.saturating_add(1) });
        Some(bind(scrut.clone(), bind(operand, combined)))
    }
}
