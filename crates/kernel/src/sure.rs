//! Which sums of a statement are computed for sure, and before anything else can end the program (ran.rs).
//!
//! While a statement is checked, each sum in it is noted when it comes. Whether it is computed is known only when the call around it is
//! elaborated: the code generator leaves out a value whose type is an `Eq`, with everything in it, and an operand may have been
//! checked before the one on its left. So this looks at the elaborated term, in the order in which it runs, and says which of the sums
//! that were noted may stay. If a proof used one that may not, the part of the statement is checked once more without it.
//!
//! The question is never answered with a guess: what is not known to run is not a fact. So the code generator may leave out more
//! only if it asks here for the same, and `tests/tested.rs` has a program for each thing that it leaves out.

use vow_core::builtins::{BOOL, F64, I64, OVERFLOWING, UNIT};
use vow_core::{Decl, Link, Mult, Name, Run, Span, Term, TermRef};

use crate::check::{Checker, Ctx, R};
use crate::codes::E_AUTO_UNPROVED;
use crate::globals::{Global, Kind};
use crate::operators::Before;
use crate::ran::{is_sum, Ran};
use crate::term_util::{has_loop, spine, walk};
use crate::value::{Head, Val, V};

/// How many nodes of the functions that a call may reach are read to find out whether one can end the program.
const MOST_READ: u32 = 500;

/// Whether a value exists when the program runs.
#[derive(Clone, Copy, PartialEq)]
enum Exists {
    Yes,
    /// A proof, which the code generator leaves out unless something happens in it.
    No,
    /// It depends on a type that is not known here.
    Unknown,
}

/// Which of the sums that were noted in a term of a type are computed for sure.
type Sure<'s, C> = dyn Fn(&C, &Ctx, &[Ran], &TermRef, &V) -> Vec<bool> + 's;

/// What was found out about functions so far, and how much was read for it.
#[derive(Default)]
struct Reading {
    nodes: u32,
    functions: Vec<(Name, bool)>,
}

/// What is known while the parts of a term are looked at in the order in which they run.
struct Order<'a> {
    ctx: &'a Ctx,
    ran: &'a [Ran],
    /// Which of `ran` were found, and the number of those that have been passed.
    sure: Vec<bool>,
    next: usize,
}

impl Checker<'_> {
    /// `check` of a part of the statement that is computed as a whole. The sums in it that were noted and are not computed for sure
    /// are forgotten.
    pub(crate) fn surely(&mut self, ctx: &mut Ctx, mut check: impl FnMut(&mut Self, &mut Ctx) -> R<(TermRef, V)>) -> R<(TermRef, V)> {
        if self.statement != Some(ctx.depth()) {
            return check(self, ctx);
        }
        self.once_more(ctx, check, &|me, ctx, ran, e, ty| {
            let mut order = Order { ctx, ran, sure: vec![false; ran.len()], next: 0 };
            if me.exists(ty) == Exists::Yes || me.mentions_proc(e) || has_loop(e) {
                me.runs(&mut order, e, 0);
            }
            order.sure
        })
    }

    /// `check` of the statement `t`, in which what runs was looked at already, but not whether it is left out as a whole.
    pub(crate) fn unless_left_out(
        &mut self,
        ctx: &mut Ctx,
        t: &Term,
        check: impl FnMut(&mut Self, &mut Ctx) -> R<(TermRef, V)>,
    ) -> R<(TermRef, V)> {
        self.once_more(ctx, check, &|me, _, ran, _, ty| vec![me.statement_runs(t, ty); ran.len()])
    }

    /// `check`, and once more if a proof in it relied on a sum that is not one of those which `sure` says.
    fn once_more(
        &mut self,
        ctx: &mut Ctx,
        mut check: impl FnMut(&mut Self, &mut Ctx) -> R<(TermRef, V)>,
        sure: &Sure<'_, Self>,
    ) -> R<(TermRef, V)> {
        let ran = ctx.ran.len();
        let before = Before { errors: self.diags.len(), converted: self.converted.len(), uses: self.proc_uses, depth: ctx.depth() };
        let inputs = (self.expected.clone(), self.checked.clone());
        let (e, ty) = check(self, ctx)?;
        if ctx.ran.len() == ran || self.settle(ctx, ran, (&e, &ty), sure) {
            return Ok((e, ty));
        }
        self.diags.truncate(before.errors);
        self.converted.truncate(before.converted);
        self.proc_uses = before.uses;
        (self.expected, self.checked) = inputs;
        self.sum = None;
        let (e, ty) = check(self, ctx)?;
        if ctx.ran.len() > ran && !self.settle(ctx, ran, (&e, &ty), sure) {
            return self.err(E_AUTO_UNPROVED, e.span(), "this relies on a sum that may not be computed");
        }
        Ok((e, ty))
    }

    /// Forgets those of `ctx.ran[from..]` that are not `sure`. If a proof used one of them, `false`, and none of them is noted again.
    fn settle(&mut self, ctx: &mut Ctx, from: usize, (e, ty): (&TermRef, &V), sure: &Sure<'_, Self>) -> bool {
        let ran = ctx.ran.split_off(from);
        let sure = sure(self, ctx, &ran, e, ty);
        let relied = ran.iter().zip(&sure).any(|(r, sure)| !sure && r.is_used());
        if relied {
            self.unsure.extend(ran.iter().zip(&sure).filter(|(_, sure)| !**sure).map(|(r, _)| r.span()));
            return false;
        }
        ctx.ran.extend(ran.into_iter().zip(sure).filter(|(_, sure)| *sure).map(|(r, _)| r));
        true
    }

    /// Whether the statement `t`, whose value is a `ty`, runs: the rest of a proc that returns a proof is left out if nothing happens in it.
    pub(crate) fn statement_runs(&self, t: &Term, ty: &V) -> bool {
        self.exists(ty) == Exists::Yes || self.mentions_proc(t) || has_loop(t)
    }

    /// The question of `classify` in the code generator, which asks it for each instance of a generic function.
    fn exists(&self, ty: &V) -> Exists {
        match &**ty {
            Val::Eq(..) => Exists::No,
            Val::Neu(Head::Global(n), _) if matches!(self.ev.g.get(n).map(|g| &g.kind), Some(Kind::Data { .. } | Kind::Opaque)) => {
                Exists::Yes
            }
            _ => Exists::Unknown,
        }
    }

    /// `exists` of the type `ty` of a parameter that comes after those which `args` are for.
    fn parameter_exists(&self, ty: &Term, args: &[(&TermRef, Span)]) -> Exists {
        match spine(ty).0 {
            Term::Eq { .. } => Exists::No,
            Term::Global { name, .. } if matches!(self.ev.g.get(name).map(|g| &g.kind), Some(Kind::Data { .. } | Kind::Opaque)) => {
                Exists::Yes
            }
            Term::Var { idx, .. } => match args.len().checked_sub(1 + *idx as usize).map(|i| args[i].0) {
                // The argument for a type is no parameter of anything here.
                Some(t) if !matches!(spine(t).0, Term::Var { .. }) => self.parameter_exists(t, &[]),
                _ => Exists::Unknown,
            },
            _ => Exists::Unknown,
        }
    }

    /// Goes through `t`, which is computed, below `k` binders of the statement. `false`: what comes after it may not be reached.
    fn runs(&self, order: &mut Order, t: &TermRef, k: u32) -> bool {
        match &**t {
            Term::App { .. } | Term::Global { .. } => self.call_runs(order, t, k),
            Term::Let { mult, ty, val, body, run: Run::Here, .. } => {
                let shown = ty.as_ref().map_or(Exists::Unknown, |ty| self.parameter_exists(ty, &[]));
                (*mult == Mult::Ghost || self.value_runs(order, val, shown, k)) && self.runs(order, body, k + 1)
            }
            // No sum in an arm was noted.
            Term::Match { scrut, arms, .. } => self.runs(order, scrut, k) && !arms.iter().any(|a| self.may_end(&a.body)),
            Term::EqElim { base, .. } => self.runs(order, base, k),
            Term::Loop { vars, .. } => {
                for v in vars.iter().filter(|v| v.mult != Mult::Ghost) {
                    if !self.value_runs(order, &v.init, self.parameter_exists(&v.ty, &[]), k) {
                        break;
                    }
                }
                false
            }
            Term::Continue { args, .. } => {
                let Some(frame) = self.loops.last() else { return false };
                for ((a, ty), _) in args.iter().zip(&frame.tys).zip(&frame.mults).filter(|(_, m)| **m != Mult::Ghost) {
                    if !self.value_runs(order, a, self.parameter_exists(ty, &[]), k) {
                        break;
                    }
                }
                false
            }
            Term::Break { value, .. } => {
                let shown = self.loops.last().map_or(Exists::Unknown, |frame| self.exists(&frame.ret));
                self.value_runs(order, value, shown, k)
            }
            Term::Var { .. } | Term::Int { .. } | Term::Str { .. } | Term::Float { .. } | Term::Refl { .. } | Term::Auto { .. } => true,
            _ => false,
        }
    }

    /// The same for a value of which `exists` says whether it is computed.
    fn value_runs(&self, order: &mut Order, t: &TermRef, exists: Exists, k: u32) -> bool {
        match exists {
            Exists::Yes => self.runs(order, t, k),
            Exists::No => !self.may_end(t) || self.is_left_out(order.ctx, t, k),
            Exists::Unknown => !self.may_end(t),
        }
    }

    /// Whether nothing happens in `t`, a proof, that has to happen (`has_effect` in the code generator).
    fn is_left_out(&self, ctx: &Ctx, t: &TermRef, k: u32) -> bool {
        let mut effect = self.mentions_proc(t) || has_loop(t);
        walk(t, 0, &mut |n, inside| {
            let Term::Var { idx, .. } = n else { return };
            let Some(l) = idx.checked_sub(inside + k).and_then(|i| ctx.depth().checked_sub(1 + i as usize)) else { return };
            effect |= ctx.mults[l] == Mult::Linear || matches!(&*ctx.tys[l], Val::Pi(..));
        });
        !effect
    }

    fn call_runs(&self, order: &mut Order, t: &TermRef, k: u32) -> bool {
        let (Term::Global { name, .. }, args) = spine(t) else { return false };
        let Some(g) = self.ev.g.get(name) else { return false };
        let tests = OVERFLOWING.iter().any(|o| **name == *o.or_stop);
        let done = self.arguments_run(order, g, &args, k);
        if tests {
            // What its operands call runs in the test, too.
            if let Some(i) = (order.next..order.ran.len()).find(|i| is_sum(&order.ran[*i], t, k)) {
                if done || i == order.next {
                    order.sure[i] = true;
                    order.next = i + 1;
                    return true;
                }
            }
            // The second time, it fits.
            return done && order.ran.iter().zip(&order.sure).any(|(r, sure)| *sure && is_sum(r, t, k));
        }
        done && !self.can_end_known(name)
    }

    /// Goes through the arguments of a call of `name`.
    fn arguments_run(&self, order: &mut Order, g: &Global, args: &[(&TermRef, Span)], k: u32) -> bool {
        let params: Vec<(Mult, &Term)> = match (&g.kind, g.decl.as_deref()) {
            // An operation on numbers. The third argument is a proof.
            (Kind::Builtin(_), _) => return args.iter().take(2).all(|(a, _)| self.runs(order, a, k)),
            (Kind::Data { .. } | Kind::Opaque, _) => return true,
            (_, Some(Decl::Fn(f))) => f.params.iter().map(|p| (p.mult, &*p.ty)).collect(),
            (_, Some(Decl::Extern(e))) => e.params.iter().map(|p| (p.mult, &*p.ty)).collect(),
            (Kind::Ctor { bare, .. }, Some(Decl::Data(d))) => {
                let Some(c) = d.ctors.iter().find(|c| c.name == *bare) else { return false };
                let params = d.params.iter().map(|p| (Mult::Ghost, &*p.ty));
                params.chain(c.fields.iter().map(|f| (f.mult, &*f.ty))).collect()
            }
            _ => return false,
        };
        // A function that is passed computes nothing by itself.
        params.len() == args.len()
            && params
                .iter()
                .enumerate()
                .filter(|(_, (m, ty))| *m != Mult::Ghost && !matches!(ty, Term::Pi { .. }))
                .all(|(i, (_, ty))| self.value_runs(order, args[i].0, self.parameter_exists(ty, &args[..i]), k))
    }

    /// Whether something in `t` can end the program if it runs.
    fn may_end(&self, t: &TermRef) -> bool {
        let mut read = Reading::default();
        self.ends(t, &mut read)
    }

    fn ends(&self, t: &TermRef, read: &mut Reading) -> bool {
        let mut found = has_loop(t);
        walk(t, 0, &mut |n, _| {
            read.nodes += 1;
            found |= read.nodes > MOST_READ;
            found = found
                || match n {
                    Term::Global { name, .. } => self.can_end(name, read),
                    Term::App { fun, .. } => matches!(&**fun, Term::Var { .. }),
                    _ => false,
                };
        });
        found
    }

    /// `can_end`, asked once for each function.
    fn can_end_known(&self, name: &Name) -> bool {
        if let Some(known) = self.can_end.borrow().get(name) {
            return *known;
        }
        let ends = self.can_end(name, &mut Reading::default());
        self.can_end.borrow_mut().insert(name.clone(), ends);
        ends
    }

    /// Whether a call of `name` can end the program: with a test, for want of memory or of stack.
    fn can_end(&self, name: &Name, read: &mut Reading) -> bool {
        let Some(g) = self.ev.g.get(name).filter(|g| g.checked) else { return true };
        if OVERFLOWING.iter().any(|o| **name == *o.or_stop) {
            return true;
        }
        match (&g.kind, g.decl.as_deref()) {
            (Kind::Data { .. } | Kind::Opaque | Kind::Ctor { .. } | Kind::Builtin(_), _) => false,
            (Kind::Fn { .. }, Some(Decl::Extern(e))) => {
                // What gives another thing asks for memory.
                let reads = matches!(&*e.ret, Term::Global { name, .. } if matches!(&**name, I64 | F64 | BOOL | UNIT));
                !reads || !matches!(e.link, Link::Builtin)
            }
            (Kind::Fn { group: None, .. }, Some(Decl::Fn(f))) => {
                if let Some(known) = read.functions.iter().find(|(n, _)| n == name) {
                    return known.1;
                }
                // One that is reached from itself takes the stack.
                read.functions.push((name.clone(), true));
                let at = read.functions.len() - 1;
                let ends = self.ends(&f.body, read);
                read.functions[at].1 = ends;
                ends
            }
            _ => true,
        }
    }
}
