//! Differential test: random elaborated terms are checked by the real checker and by a
//! deliberately simple reference that enumerates every path explicitly. They must agree
//! on accept or reject.
//!
//! How the reference differs from the real checker:
//! - It is recursive and builds, for the whole body, the explicit list of paths (one per
//!   choice of match arm, plus one per path through a loop body), each a flat list of
//!   events in evaluation order. The real checker walks the term once with an explicit
//!   stack, forks a state per arm and joins.
//! - Each path is checked by counting consumptions per variable from zero. There is no
//!   join, no consumption order (`seq`), no "quiet" variables and no diagnostics: rule 7
//!   (arms agree) is not checked directly, it follows from rule 1 on every path.
//! - Variables get unique ids instead of de Bruijn levels; capture is "the variable was
//!   declared in another lambda frame" instead of "below the frame base"; the binders a
//!   `continue`/`break` must have consumed are an explicit list carried down the body
//!   instead of "binders at the current loop depth".
//! - A view is walked by a function that returns its anchors, instead of being taken apart on
//!   the stack; a binder that is a view has the ids of its anchors. Whether an anchor is in
//!   scope is asked by the order of the ids, once for each block.
//! - What a function value borrows is read off the finished paths through its body, and a
//!   variable is inside or outside of it by its number; which lambdas may borrow is a list
//!   that is carried down.
//! - How a function variable takes its arguments is noted when the variable is bound, and
//!   not read off its type at the call.
//! - Shape errors (wrong argument counts, `ref` argument that is not a place, arm
//!   multiplicities, misplaced `continue`, a new value as a view) are found statically, anywhere
//!   outside ghost positions.
//!
//! The generator never produces a match without arms: after one, the reference stops
//! following the path, so it would not see an arm disagreement that the real checker
//! reports eagerly at the join (rule 7 checked literally). Those are covered by hand.

mod common;

use common::{Sigs, G, L, M, R};
use std::collections::HashMap;
use std::rc::Rc;
use vow_core::{Arm, FnKind, LoopVar, Mult, Rounds, Run, Span, Term, TermRef};

// ------------------------------------------------------------------------ generator

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
    fn pct(&mut self, p: usize) -> bool {
        self.below(100) < p
    }
    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }
}

#[derive(Clone)]
struct GV {
    mult: Mult,
    avail: bool,
    depth: u32,
    frame: u32,
    /// The levels of the owned variables that this `ref` variable is a part of.
    owners: Vec<usize>,
    /// The parameters of a variable of function type.
    fun: Option<Vec<Mult>>,
    /// The levels of the variables that this function variable borrows.
    holds: Option<Vec<usize>>,
}

/// A lambda that is being generated.
struct GLam {
    frame: u32,
    /// The variables below this level are outside.
    base: usize,
    may: bool,
    held: Option<Vec<usize>>,
}

struct Gen {
    r: Rng,
    ctx: Vec<GV>,
    depth: u32,
    frame: u32,
    frames: u32,
    lp: Option<Vec<Mult>>,
    lams: Vec<GLam>,
    budget: i32,
    /// How many variables of a `let` are views.
    views: u32,
    /// How many variables of a loop are.
    rounds: u32,
    /// Per mille chance of a deliberate mistake at each decision.
    noise: usize,
    sigs: Vec<(Rc<str>, Vec<Mult>)>,
}

fn sp() -> Span {
    Span::NONE
}
fn rc(t: Term) -> TermRef {
    Rc::new(t)
}
fn int() -> TermRef {
    rc(Term::Int { value: 1, span: sp() })
}
fn hole() -> TermRef {
    rc(Term::Hole { span: sp() })
}
fn global(n: &str) -> TermRef {
    rc(Term::Global { name: Rc::from(n), span: sp() })
}
/// A function type with these parameters.
fn fun_ty(ms: &[Mult]) -> TermRef {
    ms.iter().rev().fold(hole(), |cod, m| rc(Term::Pi { mult: *m, name: Rc::from("_"), dom: hole(), cod, span: sp() }))
}
fn apps(f: TermRef, args: Vec<TermRef>) -> TermRef {
    args.into_iter().fold(f, |fun, arg| rc(Term::App { fun, arg, span: sp() }))
}

impl Gen {
    fn noisy(&mut self) -> bool {
        self.r.below(1000) < self.noise
    }
    fn var(&self, level: usize) -> TermRef {
        rc(Term::Var { idx: (self.ctx.len() - 1 - level) as u32, span: sp() })
    }
    fn levels(&self, f: impl Fn(&GV) -> bool) -> Vec<usize> {
        (0..self.ctx.len()).filter(|&l| f(&self.ctx[l])).collect()
    }
    fn consumable(&self) -> Vec<usize> {
        let (d, fr) = (self.depth, self.frame);
        self.levels(|g| g.mult == L && g.avail && g.depth == d && g.frame == fr)
    }
    fn push(&mut self, mult: Mult) {
        self.ctx.push(GV { mult, avail: true, depth: self.depth, frame: self.frame, owners: vec![], fun: None, holds: None });
    }
    /// The parameters of a random function type.
    fn fun(&mut self) -> Vec<Mult> {
        let n = 1 + self.r.below(3);
        (0..n).map(|_| self.r.pick(&[G, M, L, R, R])).collect()
    }
    /// Whether the variables of `frame` can be borrowed here.
    fn reach(&self, frame: u32) -> bool {
        self.lams.iter().rev().take_while(|l| l.frame != frame).all(|l| l.may)
    }
    /// Notes that the lambdas around borrow the variable `l`.
    fn borrowed(&mut self, l: usize) {
        let owners = match &self.ctx[l].holds {
            Some(h) => h.clone(),
            None if matches!(self.ctx[l].mult, L | R) => self.owners(l),
            None => return,
        };
        for lam in self.lams.iter_mut().filter(|lam| l < lam.base) {
            lam.held.get_or_insert_default().extend(owners.iter().filter(|o| **o < lam.base));
        }
    }
    /// The function variables that can be used here. `functions` are those that borrow.
    fn functions(&mut self, functions: bool) -> Vec<usize> {
        let forget = self.r.pct(20);
        self.levels(|g| match &g.holds {
            Some(h) => forget || self.reach(g.frame) && h.iter().all(|l| self.ctx[*l].avail),
            None => g.fun.is_some() && !functions,
        })
    }
    /// A function value that may borrow, and what it does.
    fn function(&mut self, ms: &[Mult]) -> (TermRef, Option<Vec<usize>>) {
        let holding = self.functions(true);
        if !holding.is_empty() && self.r.pct(40) {
            let l = self.r.pick(&holding);
            self.borrowed(l);
            return (self.var(l), self.ctx[l].holds.clone());
        }
        self.lambda_that(ms, true)
    }
    /// The variables that may be lent now.
    fn lendable(&mut self) -> Vec<usize> {
        // Sometimes forget that the owner of a part is gone, to test that rule, or that a
        // lambda may not borrow.
        let forget = self.r.pct(25);
        let anywhere = self.r.pct(4);
        let usable = |g: &GV| match g.mult {
            Mult::Ref => forget || g.owners.iter().all(|o| self.ctx[*o].avail),
            Mult::Linear => g.avail,
            _ => false,
        };
        self.levels(|g| ((anywhere || self.reach(g.frame)) && usable(g)) || g.mult == M && g.holds.is_none())
    }
    /// The variables to keep unconsumed while a place with this root is in use.
    fn owners(&self, l: usize) -> Vec<usize> {
        match self.ctx[l].mult {
            Mult::Linear => vec![l],
            Mult::Ref => self.ctx[l].owners.clone(),
            _ => vec![],
        }
    }

    /// Something that may be lent, and what has to stay for as long. What is owned and is used in it is kept out of
    /// the rest of it.
    fn view(&mut self) -> (TermRef, Vec<usize>) {
        self.budget -= 1;
        if self.noisy() {
            return (self.value(), vec![]);
        }
        let k = if self.budget <= 0 { 0 } else { self.r.below(13) };
        match k {
            6 | 7 => {
                let (name, up) = self.r.pick(&[("key", 1), ("longer", 2)]);
                let (a, mut of) = self.view();
                let mut lent = vec![];
                self.lend(Some(of.clone()), &mut lent);
                let (b, more) = self.view();
                lent.into_iter().for_each(|l| self.ctx[l].avail = true);
                if up == 2 {
                    of.extend(more);
                }
                (apps(global(name), vec![a, b]), of)
            }
            8 => {
                let (a, of) = self.view();
                (apps(global("Box.mk"), vec![a]), of)
            }
            9 => {
                let (a, mut of) = self.view();
                let (b, more) = self.view();
                of.extend(more);
                (apps(global(if self.noisy() { "List.cons" } else { "Pair.mk" }), vec![a, b]), of)
            }
            10 => {
                let (m, val, owners) = if self.r.pct(60) {
                    let (v, of) = self.view();
                    (R, v, of)
                } else {
                    (self.mult(&[M, L]), self.value(), vec![])
                };
                self.push(m);
                self.ctx.last_mut().expect("just pushed").owners = owners;
                let (body, of) = self.view();
                let of = self.outside(of);
                self.ctx.pop();
                (rc(Term::Let { mult: m, name: Rc::from("x"), ty: Some(hole()), val, body, span: sp(), run: Default::default() }), of)
            }
            11 => {
                let scrut = self.value();
                let saved = self.ctx.clone();
                let mut of = vec![];
                let n = 1 + self.r.below(2);
                let arms = (0..n).map(|a| {
                    self.ctx = saved.clone();
                    let mults: Vec<Mult> = (0..self.r.below(2)).map(|_| self.mult(&[M, G, L])).collect();
                    let body = {
                        mults.iter().for_each(|m| self.push(*m));
                        let (body, more) = self.view();
                        of.extend(more.into_iter().filter(|l| *l < saved.len()));
                        body
                    };
                    self.ctx.truncate(saved.len());
                    let binders = mults.iter().map(|_| Rc::from("y")).collect();
                    Arm { ctor: Rc::from(format!("c{a}")), binders, mults, body, span: sp() }
                });
                let arms = arms.collect();
                (rc(Term::Match { scrut, scrut_ty: None, eq_name: None, motive: None, arms, borrow: false, span: sp() }), of)
            }
            12 => {
                let init = self.value();
                let mult = self.mult(&[M, M, L]);
                self.depth += 1;
                let lp = self.lp.replace(vec![mult]);
                self.push(mult);
                let (value, of) = self.view();
                let of = self.outside(of);
                self.ctx.pop();
                self.lp = lp;
                self.depth -= 1;
                let vars = vec![LoopVar { mult, name: Rc::from("i"), ty: hole(), init, span: sp() }];
                (rc(Term::Loop { vars, ret: hole(), ends: Rounds::Unsaid, body: rc(Term::Break { value, span: sp() }), span: sp() }), of)
            }
            _ => {
                let all = self.lendable();
                if all.is_empty() || self.r.pct(10) {
                    return (self.text(), vec![]);
                }
                let l = self.r.pick(&all);
                (self.place(l), self.owners(l))
            }
        }
    }

    /// Those of `of` that are around the innermost variable; sometimes this one is consumed too late to be there.
    fn outside(&self, mut of: Vec<usize>) -> Vec<usize> {
        of.retain(|l| *l + 1 < self.ctx.len());
        of
    }
    /// A place with the root `l`.
    fn place(&mut self, l: usize) -> TermRef {
        self.borrowed(l);
        let mut t = self.var(l);
        while self.budget > 0 && self.r.pct(25) {
            self.budget -= 1;
            if self.r.pct(50) {
                let i = self.value();
                t = apps(global("at"), vec![self.ghost(), t, i]);
                if self.noisy() {
                    t = apps(global("at"), vec![hole(), t]);
                }
            } else {
                let n = 1 + self.r.below(2);
                let mults = (0..n).map(|_| self.mult(&[R, R, M])).collect();
                let i = self.r.below(n);
                let body = if self.noisy() { int() } else { rc(Term::Var { idx: (n - 1 - i) as u32, span: sp() }) };
                let binders = (0..n).map(|i| Rc::from(format!("f{i}"))).collect();
                let arms = vec![Arm { ctor: Rc::from("c0"), binders, mults, body, span: sp() }];
                let borrow = !self.noisy();
                t = rc(Term::Match { scrut: t, scrut_ty: None, eq_name: None, motive: None, arms, borrow, span: sp() });
            }
        }
        t
    }
    fn any_var(&mut self) -> TermRef {
        if self.ctx.is_empty() {
            return int();
        }
        let l = self.r.below(self.ctx.len());
        self.var(l)
    }
    fn mult(&mut self, normal: &[Mult]) -> Mult {
        if self.noisy() {
            self.r.pick(&[G, M, L, R])
        } else {
            self.r.pick(normal)
        }
    }

    fn ghost(&mut self) -> TermRef {
        match self.r.below(4) {
            0 => hole(),
            1 => self.any_var(),
            2 => {
                let a = self.any_var();
                let b = self.any_var();
                rc(Term::Eq { ty: hole(), lhs: a, rhs: b, span: sp() })
            }
            _ => {
                let a = self.any_var();
                apps(global("sink"), vec![a])
            }
        }
    }

    fn leaf(&mut self) -> TermRef {
        let c = self.consumable();
        match self.r.below(6) {
            0..=2 if !c.is_empty() => {
                let l = self.r.pick(&c);
                self.ctx[l].avail = false;
                self.var(l)
            }
            3 => {
                let m = self.levels(|g| g.mult == M && g.frame == self.frame && g.holds.is_none());
                if m.is_empty() {
                    int()
                } else {
                    let l = self.r.pick(&m);
                    self.var(l)
                }
            }
            4 => rc(Term::Str { bytes: Rc::from(&b"s"[..]), span: sp() }),
            _ => int(),
        }
    }

    fn value(&mut self) -> TermRef {
        self.budget -= 1;
        if self.noisy() || self.noisy() {
            return self.any_var();
        }
        let k = if self.budget <= 0 { 0 } else { self.r.below(11) };
        match k {
            0 | 1 => self.leaf(),
            2 | 3 => self.known_call(),
            4 => {
                let n = self.r.below(3);
                let args = (0..n).map(|_| self.value()).collect();
                apps(global("sink"), args)
            }
            5 if self.r.pct(30) => self.run(false),
            5 => self.let_(false),
            6 | 7 => self.match_(false),
            8 => self.loop_(),
            9 => {
                if self.r.pct(50) {
                    let n = 1 + self.r.below(2);
                    let ms: Vec<Mult> = (0..n).map(|_| self.mult(&[M, L])).collect();
                    let l = self.lambda(&ms);
                    let given = if self.r.pct(20) { 1 } else { n };
                    let args = (0..given).map(|_| self.value()).collect();
                    apps(l, args)
                } else {
                    let ms = self.fun();
                    let l = self.lambda(&ms);
                    apps(global("sink"), vec![l])
                }
            }
            _ => {
                let base = self.value();
                let g: Vec<TermRef> = (0..5).map(|_| self.ghost()).collect();
                rc(Term::EqElim {
                    ty: g[0].clone(),
                    lhs: g[1].clone(),
                    rhs: g[2].clone(),
                    motive: g[3].clone(),
                    proof: g[4].clone(),
                    base,
                    span: sp(),
                })
            }
        }
    }

    fn known_call(&mut self) -> TermRef {
        let funs = self.functions(false);
        let mut lent = Vec::new();
        let (head, ps) = if !funs.is_empty() && self.r.pct(50) {
            let l = self.r.pick(&funs);
            self.borrowed(l);
            self.lend(self.ctx[l].holds.clone(), &mut lent);
            (self.var(l), self.ctx[l].fun.clone().expect("a function"))
        } else {
            let i = self.r.below(self.sigs.len());
            (global(&self.sigs[i].0), self.sigs[i].1.clone())
        };
        let mut n = ps.len();
        if self.noisy() {
            n = self.r.below(ps.len() + 2);
        }
        let mut args = Vec::new();
        for k in 0..n {
            let a = match ps.get(k).copied().unwrap_or(M) {
                Mult::Ghost => self.ghost(),
                Mult::Ref if self.r.pct(15) => self.text(),
                Mult::Ref if self.r.pct(20) => {
                    let (t, of) = self.view();
                    self.lend(Some(of), &mut lent);
                    t
                }
                Mult::Ref => {
                    let b = if self.noisy() { self.levels(|_| true) } else { self.lendable() };
                    if b.is_empty() || self.noisy() {
                        self.value()
                    } else {
                        let l = self.r.pick(&b);
                        self.lend(Some(self.owners(l)), &mut lent);
                        self.place(l)
                    }
                }
                Mult::Many if self.r.pct(40) => {
                    let ms = self.fun();
                    let (f, holds) = self.function(&ms);
                    self.lend(holds, &mut lent);
                    f
                }
                _ => self.value(),
            };
            args.push(a);
        }
        for l in lent {
            self.ctx[l].avail = true;
        }
        apps(head, args)
    }

    /// Usually keeps what was borrowed away from the call's other arguments (rule 4);
    /// sometimes does not, to test that rule.
    fn lend(&mut self, what: Option<Vec<usize>>, lent: &mut Vec<usize>) {
        for o in what.into_iter().flatten() {
            if self.ctx[o].avail && !self.r.pct(15) {
                self.ctx[o].avail = false;
                lent.push(o);
            }
        }
    }

    /// What ends in string literals only.
    fn text(&mut self) -> TermRef {
        self.budget -= 1;
        if self.budget <= 0 || self.r.pct(50) {
            return rc(Term::Str { bytes: Rc::from(&b"s"[..]), span: sp() });
        }
        let val = self.value();
        if self.r.pct(50) {
            let mult = self.mult(&[M, L]);
            self.push(mult);
            let body = self.text();
            self.ctx.pop();
            return rc(Term::Let { mult, name: Rc::from("x"), ty: Some(hole()), val, body, span: sp(), run: Default::default() });
        }
        let saved = self.ctx.clone();
        let arms = (0..1 + self.r.below(3)).map(|a| {
            self.ctx = saved.clone();
            let mults: Vec<Mult> = (0..self.r.below(2)).map(|_| self.mult(&[M, L, G])).collect();
            mults.iter().for_each(|m| self.push(*m));
            let body = if self.noisy() { self.value() } else { self.text() };
            self.ctx.truncate(saved.len());
            let binders = mults.iter().map(|_| Rc::from("y")).collect();
            Arm { ctor: Rc::from(format!("c{a}")), binders, mults, body, span: sp() }
        });
        let arms = arms.collect();
        rc(Term::Match { scrut: val, scrut_ty: None, eq_name: None, motive: None, arms, borrow: false, span: sp() })
    }

    fn let_(&mut self, tail: bool) -> TermRef {
        if self.r.pct(15) {
            self.views += 1;
            let (val, owners) = self.view();
            self.push(R);
            self.ctx.last_mut().expect("just pushed").owners = owners;
            let body = self.body(tail);
            self.ctx.pop();
            return rc(Term::Let { mult: R, name: Rc::from("x"), ty: Some(hole()), val, body, span: sp(), run: Default::default() });
        }
        let m = self.mult(&[M, M, L, L, G]);
        let fun = (m == M && self.r.pct(85)).then(|| self.fun());
        let mut holds = None;
        let val = match &fun {
            _ if m == G => self.ghost(),
            Some(ms) => {
                let (f, h) = self.function(ms);
                holds = h;
                f
            }
            None => self.value(),
        };
        // An alias has the type of what it names.
        let fun = match &*val {
            Term::Var { idx, .. } if fun.is_some() => self.ctx[self.ctx.len() - 1 - *idx as usize].fun.clone(),
            _ => fun,
        };
        let ty = Some(fun.as_deref().map_or_else(hole, fun_ty));
        self.push(m);
        let bound = self.ctx.last_mut().expect("just pushed");
        (bound.fun, bound.holds) = (fun, holds);
        let steps = self.around_a_call(self.ctx.len() - 1);
        let body = self.body(tail);
        self.ctx.truncate(self.ctx.len() - 1 - steps.len());
        let body = steps.into_iter().rev().fold(body, |body, val| {
            rc(Term::Let { mult: M, name: Rc::from("x"), ty: Some(hole()), val, body, span: sp(), run: Default::default() })
        });
        rc(Term::Let { mult: m, name: Rc::from("x"), ty, val, body, span: sp(), run: Default::default() })
    }

    /// A call of the function variable `f` whose arguments are constants; sometimes without
    /// the last of them, which makes another function.
    fn simple_call(&mut self, f: usize) -> TermRef {
        let ms = self.ctx[f].fun.clone().expect("a function");
        let n = if self.r.pct(10) { ms.len().max(2) - 1 } else { ms.len() };
        let args = ms[..n].iter().map(|m| match m {
            Mult::Ghost => hole(),
            Mult::Ref => rc(Term::Str { bytes: Rc::from(&b"s"[..]), span: sp() }),
            _ => int(),
        });
        apps(self.var(f), args.collect())
    }

    /// For the function variable `f`, if it borrows an owned variable that can be consumed here:
    /// often a call of `f`, and then or before the consumption, each to be named by a `let`.
    fn around_a_call(&mut self, f: usize) -> Vec<TermRef> {
        let can = self.consumable();
        let owned = self.ctx[f].holds.iter().flatten().copied().find(|l| can.contains(l));
        let (Some(o), true) = (owned, self.r.pct(50)) else { return vec![] };
        let late = self.r.pct(25);
        let mut steps = Vec::new();
        for call in [!late, late] {
            steps.push(if call {
                self.simple_call(f)
            } else {
                self.ctx[o].avail = false;
                apps(global("sink"), vec![self.var(o)])
            });
            self.push(M);
        }
        steps
    }

    /// A `par let` of two or three calls, or a `spawn`; sometimes with marks that say nothing
    /// sensible, or with a branch that uses the result of another.
    fn run(&mut self, tail: bool) -> TermRef {
        let n = if self.r.pct(20) { 1 } else { 2 + self.r.below(2) };
        let base = self.ctx.len();
        let mut lets = Vec::new();
        for i in 0..n {
            let m = if n == 1 { M } else { self.mult(&[M, L]) };
            // Usually the results so far are out of reach.
            let hidden = !self.noisy();
            let marks: Vec<Mult> = self.ctx[base..].iter().map(|g| g.mult).collect();
            if hidden {
                self.ctx[base..].iter_mut().for_each(|g| g.mult = G);
            }
            let val = if self.noisy() { self.value() } else { self.known_call() };
            for (g, m) in self.ctx[base..].iter_mut().zip(marks) {
                g.mult = m;
            }
            let run = match n {
                _ if self.noisy() => self.r.pick(&[Run::Here, Run::WithNext, Run::Spawn]),
                1 => Run::Spawn,
                _ if i + 1 < n => Run::WithNext,
                _ => Run::Here,
            };
            lets.push((m, val, run));
            self.push(m);
        }
        let body = self.body(tail);
        self.ctx.truncate(base);
        lets.into_iter()
            .rev()
            .fold(body, |body, (mult, val, run)| rc(Term::Let { mult, name: Rc::from("x"), ty: Some(hole()), val, body, span: sp(), run }))
    }

    fn match_(&mut self, tail: bool) -> TermRef {
        let mut refs = self.lendable();
        if !self.noisy() {
            refs.retain(|l| self.ctx[*l].mult != M);
        }
        let cons = self.consumable();
        let mut owners = vec![];
        let (scrut, borrowed) = match self.r.below(3) {
            0 if self.r.pct(25) => {
                let (t, of) = self.view();
                owners = of;
                (t, true)
            }
            0 if !refs.is_empty() => {
                let l = self.r.pick(&refs);
                owners = self.owners(l);
                let mut lent = vec![];
                self.lend(Some(owners.clone()), &mut lent);
                let p = self.place(l);
                lent.into_iter().for_each(|o| self.ctx[o].avail = true);
                (p, true)
            }
            1 if !cons.is_empty() => {
                let l = self.r.pick(&cons);
                self.ctx[l].avail = false;
                (self.var(l), false)
            }
            _ => (self.value(), false),
        };
        let eq = self.r.pct(20);
        let n_arms = 1 + self.r.below(3);
        let saved = self.ctx.clone();
        let mut arms = Vec::new();
        for a in 0..n_arms {
            self.ctx = saved.clone();
            let nb = self.r.below(3);
            let mut mults = Vec::new();
            for _ in 0..nb {
                let m = if borrowed { self.mult(&[M, R, G]) } else { self.mult(&[M, L, G]) };
                self.push(m);
                if m == R {
                    self.ctx.last_mut().expect("just pushed").owners = owners.clone();
                }
                mults.push(m);
            }
            if eq {
                self.push(G);
            }
            let body = self.body(tail);
            self.ctx.truncate(saved.len());
            arms.push(Arm {
                ctor: Rc::from(format!("c{a}")),
                binders: (0..nb).map(|i| Rc::from(format!("y{i}"))).collect(),
                mults,
                body,
                span: sp(),
            });
        }
        let eq_name = eq.then(|| Rc::from("h"));
        let borrow = borrowed != self.noisy();
        rc(Term::Match { scrut, scrut_ty: None, eq_name, motive: None, arms, borrow, span: sp() })
    }

    fn loop_(&mut self) -> TermRef {
        let nv = 1 + self.r.below(2);
        let mut vars = Vec::new();
        let mut of = Vec::new();
        for _ in 0..nv {
            let m = self.mult(&[M, L, L, G, R]);
            let mut owners = vec![];
            let init = match m {
                Mult::Ghost => self.ghost(),
                Mult::Ref => {
                    let (v, of) = self.view();
                    owners = of;
                    v
                }
                Mult::Linear => {
                    let c = self.consumable();
                    if !c.is_empty() && self.r.pct(70) {
                        let l = self.r.pick(&c);
                        self.ctx[l].avail = false;
                        self.var(l)
                    } else {
                        self.value()
                    }
                }
                _ => self.value(),
            };
            vars.push(LoopVar { mult: m, name: Rc::from("i"), ty: hole(), init, span: sp() });
            of.push(owners);
        }
        let saved_lp = self.lp.replace(vars.iter().map(|v| v.mult).collect());
        self.depth += 1;
        for (v, owners) in vars.iter().zip(of) {
            self.push(v.mult);
            self.rounds += u32::from(v.mult == R);
            self.ctx.last_mut().expect("just pushed").owners = owners;
        }
        let body = self.body(true);
        self.ctx.truncate(self.ctx.len() - nv);
        self.depth -= 1;
        self.lp = saved_lp;
        rc(Term::Loop { vars, ret: hole(), ends: vow_core::Rounds::Unsaid, body, span: sp() })
    }

    /// A lambda with these parameters. One that is copied may be a function itself.
    fn lambda(&mut self, ms: &[Mult]) -> TermRef {
        self.lambda_that(ms, false).0
    }

    /// The same, and what it borrows if it `may`.
    fn lambda_that(&mut self, ms: &[Mult], may: bool) -> (TermRef, Option<Vec<usize>>) {
        let saved_lp = self.lp.take();
        let saved_frame = self.frame;
        let mut doms = Vec::new();
        self.frames += 1;
        self.frame = self.frames;
        self.lams.push(GLam { frame: self.frame, base: self.ctx.len(), may, held: None });
        for m in ms {
            let fun = (*m == M && self.r.pct(20)).then(|| self.fun());
            doms.push(fun.as_deref().map_or_else(hole, fun_ty));
            self.push(*m);
            self.ctx.last_mut().expect("just pushed").fun = fun;
        }
        // Often start with borrowing something from outside.
        let outer = if may && self.r.pct(60) { self.lendable() } else { vec![] };
        let mut outer: Vec<usize> = outer.into_iter().filter(|l| matches!(self.ctx[*l].mult, L | R)).collect();
        if !outer.is_empty() && self.r.pct(50) {
            let functions = self.functions(true);
            outer = if functions.is_empty() { outer } else { functions };
        }
        let first = (!outer.is_empty()).then(|| {
            let l = self.r.pick(&outer);
            if self.ctx[l].holds.is_some() {
                self.borrowed(l);
                return self.simple_call(l);
            }
            apps(global("f1"), vec![self.place(l), self.text()])
        });
        if first.is_some() {
            self.push(M);
        }
        let mut body = self.body(false);
        if let Some(val) = first {
            self.ctx.pop();
            body = rc(Term::Let { mult: M, name: Rc::from("x"), ty: Some(hole()), val, body, span: sp(), run: Default::default() });
        }
        self.ctx.truncate(self.ctx.len() - ms.len());
        self.frame = saved_frame;
        self.lp = saved_lp;
        let held = self.lams.pop().and_then(|l| l.held);
        let lam = |body, (m, dom): (&Mult, _)| rc(Term::Lam { mult: *m, name: Rc::from("z"), dom, body, span: sp() });
        (ms.iter().zip(doms).rev().fold(body, lam), held)
    }

    /// A term that ends a scope: everything it owns is consumed at its end.
    fn body(&mut self, tail: bool) -> TermRef {
        self.budget -= 1;
        let k = if self.budget <= 0 { 0 } else { self.r.below(4) };
        match k {
            1 => self.let_(tail),
            2 => self.match_(tail),
            _ if tail => self.jump(),
            _ => {
                let mut rem = self.consumable();
                if self.noisy() && !rem.is_empty() {
                    rem.remove(self.r.below(rem.len()));
                }
                for &l in &rem {
                    self.ctx[l].avail = false;
                }
                match rem.len() {
                    0 => self.value(),
                    1 if self.r.pct(50) => self.var(rem[0]),
                    _ => {
                        let args = rem.iter().map(|&l| self.var(l)).collect();
                        apps(global("sink"), args)
                    }
                }
            }
        }
    }

    fn jump(&mut self) -> TermRef {
        let mults = self.lp.clone().expect("jump outside a loop");
        let mut cons = self.consumable();
        if self.r.pct(30) {
            // break(sink(everything owned))
            if self.noisy() && !cons.is_empty() {
                cons.remove(self.r.below(cons.len()));
            }
            for &l in &cons {
                self.ctx[l].avail = false;
            }
            let value = if cons.is_empty() { self.value() } else { apps(global("sink"), cons.iter().map(|&l| self.var(l)).collect()) };
            return rc(Term::Break { value, span: sp() });
        }
        let mut reserved = Vec::new();
        for m in &mults {
            let mut res = None;
            if *m == L && !cons.is_empty() && self.r.pct(80) {
                res = Some(cons.remove(self.r.below(cons.len())));
            }
            reserved.push(res);
        }
        if self.noisy() && !cons.is_empty() {
            cons.remove(self.r.below(cons.len()));
        }
        let wrap = !cons.is_empty();
        let mut sink = None;
        if wrap {
            for &l in &cons {
                self.ctx[l].avail = false;
            }
            sink = Some(apps(global("sink"), cons.iter().map(|&l| self.var(l)).collect()));
            self.push(M);
        }
        let mut args = Vec::new();
        for (m, res) in mults.iter().zip(reserved) {
            args.push(match (m, res) {
                (_, Some(l)) => {
                    self.ctx[l].avail = false;
                    self.var(l)
                }
                (Mult::Ghost, _) => self.ghost(),
                (Mult::Linear, _) => self.value(),
                (Mult::Ref, _) => {
                    let parts = self.levels(|g| g.mult == R);
                    if parts.is_empty() || self.r.pct(30) {
                        self.view().0
                    } else {
                        let l = self.r.pick(&parts);
                        self.place(l)
                    }
                }
                _ => int(),
            });
        }
        if self.noisy() {
            args.pop();
        }
        let jump = rc(Term::Continue { args, span: sp() });
        if let Some(val) = sink {
            self.ctx.pop();
            rc(Term::Let { mult: M, name: Rc::from("_"), ty: Some(hole()), val, body: jump, span: sp(), run: Default::default() })
        } else {
            jump
        }
    }
}

// ------------------------------------------------------------------------ reference

#[derive(Clone)]
struct VI {
    mult: Mult,
    depth: u32,
    frame: u32,
    /// For a `ref` variable: the variables that it is a part of; itself for a parameter.
    anchors: Vec<usize>,
}

#[derive(Clone)]
enum Ev {
    /// `out`: from where it may be done, seeing the lambdas around.
    Use {
        id: usize,
        borrow: bool,
        depth: u32,
        out: bool,
    },
    /// A function variable is called, handed down or named again.
    Fun {
        id: usize,
        out: bool,
    },
    CallEnd(Vec<usize>),
    Scope(Vec<usize>),
    Sub(Vec<Path>),
    Bad,
}

#[derive(Clone)]
struct Path {
    evs: Vec<Ev>,
    ended: bool,
}

#[derive(Clone)]
struct Cx {
    env: Vec<usize>,
    depth: u32,
    frame: u32,
    tail: bool,
    /// The innermost loop of this frame: its variable multiplicities.
    lp: Option<Vec<Mult>>,
    /// For each of its `ref` variables the anchors of the first value.
    of: Vec<Vec<usize>>,
    /// Whether the value of that loop is lent.
    gives: bool,
    /// Every binder introduced in the current loop body so far, loop variables first.
    owned: Vec<usize>,
    /// The lambdas around, and whether each may borrow.
    lams: Vec<(u32, bool)>,
}

/// The owned variables that a function value borrows; `None` when it borrows nothing.
type Holds = Option<Vec<usize>>;

struct Reference<'s> {
    sigs: &'s Sigs,
    info: Vec<VI>,
    /// Per variable, the parameters of its type.
    funs: Vec<Option<Vec<Mult>>>,
    /// Per variable, what the function that it names borrows.
    holds: Vec<Holds>,
    /// The anchors of what the loops around give so far.
    given: Vec<Vec<usize>>,
    bad: bool,
    frames: u32,
    overflow: bool,
}

const PATH_CAP: usize = 4000;
/// Stands for a variable in a list of owners.
const NO_ONE: usize = usize::MAX;

fn one(evs: Vec<Ev>) -> Vec<Path> {
    vec![Path { evs, ended: false }]
}

impl Reference<'_> {
    fn then(&mut self, a: Vec<Path>, b: Vec<Path>) -> Vec<Path> {
        let mut out = Vec::new();
        for p in a {
            if p.ended {
                out.push(p);
                continue;
            }
            for q in &b {
                let mut evs = p.evs.clone();
                evs.extend(q.evs.iter().cloned());
                out.push(Path { evs, ended: q.ended });
            }
            if out.len() > PATH_CAP {
                self.overflow = true;
                out.truncate(PATH_CAP);
                break;
            }
        }
        out
    }

    fn bind(&mut self, cx: &mut Cx, mult: Mult) -> usize {
        let id = self.info.len();
        self.info.push(VI { mult, depth: cx.depth, frame: cx.frame, anchors: vec![id] });
        self.funs.push(None);
        self.holds.push(None);
        cx.env.push(id);
        if cx.lp.is_some() {
            cx.owned.push(id);
        }
        id
    }

    fn close(&self, paths: Vec<Path>, ids: &[usize]) -> Vec<Path> {
        paths
            .into_iter()
            .map(|mut p| {
                if !p.ended {
                    p.evs.push(Ev::Scope(ids.to_vec()));
                }
                p
            })
            .collect()
    }

    fn resolve(&mut self, idx: u32, cx: &Cx) -> Option<usize> {
        let r = cx.env.len().checked_sub(idx as usize + 1).map(|l| cx.env[l]);
        if r.is_none() {
            self.bad = true;
        }
        r
    }

    fn seq(&mut self, ts: &[&Term], cx: &Cx) -> Vec<Path> {
        let mut acc = one(vec![]);
        for t in ts {
            let b = self.walk(t, &Cx { tail: false, ..cx.clone() });
            acc = self.then(acc, b);
        }
        acc
    }

    /// The values for the variables of a loop, and the anchors of those for `ref` ones. None is gone after the last value.
    fn passed_on(&mut self, values: &[(&Term, Mult)], cx: &Cx) -> (Vec<Path>, Vec<Vec<usize>>) {
        let plain = Cx { tail: false, ..cx.clone() };
        let (mut acc, mut of) = (one(vec![]), vec![]);
        for (t, m) in values.iter().filter(|(_, m)| *m != G) {
            let (b, anchors) = self.end(t, &plain, *m == R);
            acc = self.then(acc, b);
            if *m == R {
                of.push(anchors);
            }
        }
        let refs = self.owned(&of.concat());
        (self.then(acc, one(vec![Ev::CallEnd(refs)])), of)
    }

    /// Whether every lambda between here and the declaration of `id` may borrow.
    fn out(&self, id: usize, cx: &Cx) -> bool {
        let frame = self.info[id].frame;
        let first = cx.lams.iter().position(|(f, _)| *f == frame).map_or(0, |i| i + 1);
        cx.lams[first..].iter().all(|(_, may)| *may)
    }

    fn borrow(&self, id: usize, cx: &Cx) -> Ev {
        Ev::Use { id, borrow: true, depth: cx.depth, out: self.out(id, cx) }
    }

    /// The function variable `t` that borrows something.
    fn holder(&mut self, t: &Term, cx: &Cx) -> Option<usize> {
        let Term::Var { idx, .. } = t else { return None };
        self.resolve(*idx, cx).filter(|id| self.holds[*id].is_some())
    }

    /// The paths through a function value that may borrow, and what it does borrow; `None`
    /// for a value that is not one.
    fn function(&mut self, t: &Term, cx: &Cx) -> Option<(Vec<Path>, Holds)> {
        if let Some(id) = self.holder(t, cx) {
            return Some((one(vec![Ev::Fun { id, out: self.out(id, cx) }]), self.holds[id].clone()));
        }
        matches!(t, Term::Lam { .. }).then(|| self.lambda(t, cx, true))
    }

    fn lambda(&mut self, t: &Term, cx: &Cx, may: bool) -> (Vec<Path>, Holds) {
        self.frames += 1;
        let mut lams = cx.lams.clone();
        lams.push((self.frames, may));
        let first = self.info.len();
        let mut inner = Cx {
            env: cx.env.clone(),
            depth: cx.depth,
            frame: self.frames,
            tail: false,
            lp: None,
            of: vec![],
            gives: false,
            owned: vec![],
            lams,
        };
        // `fn(a, b) => ..` is one function of two parameters.
        let mut ids = Vec::new();
        let mut body = t;
        while let Term::Lam { mult, dom, body: next, .. } = body {
            let id = self.bind(&mut inner, *mult);
            self.funs[id] = parameters(dom);
            ids.push(id);
            body = next;
        }
        let paths = self.walk(body, &inner);
        let paths = self.close(paths, &ids);
        let mut held = None;
        paths.iter().for_each(|p| self.borrowed(&p.evs, first, &mut held));
        (one(vec![Ev::Sub(paths)]), held)
    }

    /// The owners of the variables before the `first` that are borrowed on the way.
    fn borrowed(&self, evs: &[Ev], first: usize, held: &mut Holds) {
        for e in evs {
            match e {
                Ev::Use { id, borrow: true, .. } if *id < first && matches!(self.info[*id].mult, L | R) => {
                    held.get_or_insert_default().extend(self.owners(*id));
                }
                Ev::Fun { id, .. } if *id < first => held.get_or_insert_default().extend(self.holds[*id].iter().flatten()),
                Ev::Sub(paths) => paths.iter().for_each(|p| self.borrowed(&p.evs, first, held)),
                _ => {}
            }
        }
    }

    /// What a view of this variable is a part of.
    fn anchors(&self, id: usize) -> Vec<usize> {
        match self.info[id].mult {
            Mult::Linear => vec![id],
            Mult::Ref => self.info[id].anchors.clone(),
            _ => vec![],
        }
    }

    fn owned(&self, anchors: &[usize]) -> Vec<usize> {
        anchors.iter().copied().filter(|id| self.info[*id].mult == L).collect()
    }

    fn owners(&self, id: usize) -> Vec<usize> {
        self.owned(&self.anchors(id))
    }

    /// The paths through the view `t` and its anchors.
    fn view(&mut self, t: &Term, cx: &Cx) -> (Vec<Path>, Vec<usize>) {
        let plain = Cx { tail: false, ..cx.clone() };
        match t {
            Term::Var { idx, .. } => match self.resolve(*idx, cx) {
                Some(id) => (one(vec![self.borrow(id, cx)]), self.anchors(id)),
                None => (one(vec![]), vec![]),
            },
            Term::Str { .. } => (one(vec![]), vec![]),
            Term::Match { scrut, eq_name: None, arms, borrow: true, .. }
                if arms.len() == 1 && matches!(&*arms[0].body, Term::Var { idx, .. } if (*idx as usize) < arms[0].binders.len()) =>
            {
                self.view(scrut, &plain)
            }
            Term::Let { run, .. } if *run != Run::Spawn => self.block(t, &plain, true),
            Term::Match { .. } | Term::Loop { .. } => self.block(t, &plain, true),
            Term::App { .. } | Term::Global { .. } => {
                let mut args = Vec::new();
                let mut head = t;
                while let Term::App { fun, arg, .. } = head {
                    args.push(&**arg);
                    head = fun;
                }
                args.reverse();
                let name = if let Term::Global { name, .. } = head { &**name } else { "" };
                let whole = vow_linear::Signatures::params(self.sigs, name).filter(|ps| ps.len() == args.len());
                match (name, whole) {
                    ("at" | "key" | "longer", Some(_)) => self.app(t, &plain),
                    ("Pair.mk" | "Box.mk" | "List.cons" | "List.nil", Some(ps)) => {
                        self.bad |= name.starts_with("List");
                        let mut acc = (one(vec![]), vec![]);
                        for (a, m) in args.into_iter().zip(ps).filter(|(_, m)| *m != G) {
                            let (b, of) = if m == M { (self.walk(a, &plain), vec![]) } else { self.view(a, &plain) };
                            acc = (self.then(acc.0, b), [acc.1, of].concat());
                        }
                        acc
                    }
                    _ => {
                        self.bad = true;
                        (self.walk(t, &plain), vec![])
                    }
                }
            }
            _ => {
                self.bad = true;
                (self.walk(t, &plain), vec![])
            }
        }
    }

    /// The last term of a block: a view if `lent`.
    fn end(&mut self, t: &Term, cx: &Cx, lent: bool) -> (Vec<Path>, Vec<usize>) {
        if lent {
            self.view(t, cx)
        } else {
            (self.walk(t, cx), vec![])
        }
    }

    /// `let`, match and loop. No variable that is bound in it is an anchor of its value.
    fn block(&mut self, t: &Term, cx: &Cx, lent: bool) -> (Vec<Path>, Vec<usize>) {
        let first = self.info.len();
        let (paths, anchors) = self.parts(t, cx, lent);
        self.bad |= anchors.iter().any(|a| *a >= first);
        (paths, anchors)
    }

    /// What a call that can run on its own is of, and the owned variables it borrows. For a
    /// `ref` argument that has no owner the list has the number of no variable, and also for
    /// a function that borrows.
    fn call(&mut self, t: &Term, cx: &Cx) -> Option<(FnKind, Vec<usize>)> {
        let mut args = Vec::new();
        let mut head = t;
        while let Term::App { fun, arg, .. } = head {
            args.push(&**arg);
            head = fun;
        }
        args.reverse();
        let (kind, ps) = match head {
            Term::Global { name, .. } => (vow_linear::Signatures::runs(self.sigs, name)?, vow_linear::Signatures::params(self.sigs, name)?),
            // The types the generator gives to variables have no effects.
            Term::Var { idx, .. } => (FnKind::Total, self.resolve(*idx, cx).and_then(|id| self.funs[id].clone())?),
            _ => return None,
        };
        if ps.len() != args.len() {
            return None;
        }
        let mut owners = Vec::new();
        let functions = args.iter().zip(&ps).filter(|(_, m)| **m == M).map(|(a, _)| *a).chain([head]);
        for f in functions.filter(|f| !matches!(f, Term::Global { .. })).collect::<Vec<_>>() {
            if let Some((_, Some(held))) = self.function(f, cx) {
                owners.push(NO_ONE);
                owners.extend(held);
            }
        }
        let refs: Vec<&Term> = args.into_iter().zip(ps).filter(|(_, m)| *m == R).map(|(a, _)| a).collect();
        for a in refs {
            let (_, anchors) = self.view(a, cx);
            owners.push(NO_ONE);
            owners.extend(self.owned(&anchors));
        }
        Some((kind, owners))
    }

    /// `block`, and the anchors as they are.
    fn parts(&mut self, t: &Term, cx: &Cx, lent: bool) -> (Vec<Path>, Vec<usize>) {
        let plain = Cx { tail: false, ..cx.clone() };
        match t {
            Term::Let { run: Run::WithNext, .. } => {
                let mut inner = plain.clone();
                let mut ids = Vec::new();
                let mut borrowed = Vec::new();
                let mut acc = one(vec![]);
                let mut cur = t;
                loop {
                    let Term::Let { mult, val, body, run, .. } = cur else {
                        self.bad = true;
                        break;
                    };
                    self.bad |= matches!(mult, G | R) || *run == Run::Spawn;
                    let a = self.walk(val, &inner);
                    self.bad |= a.iter().any(|p| uses(&p.evs, &ids));
                    match self.call(val, &inner) {
                        Some((_, refs)) => borrowed.extend(refs),
                        None => self.bad = true,
                    }
                    acc = self.then(acc, a);
                    let id = self.bind(&mut inner, if *mult == R { G } else { *mult });
                    ids.push(id);
                    cur = body;
                    if *run != Run::WithNext {
                        break;
                    }
                }
                // What a branch borrows is there until the last one is done.
                acc = self.then(acc, one(vec![Ev::CallEnd(borrowed)]));
                let (b, of) = self.end(cur, &Cx { tail: cx.tail, ..inner }, lent);
                let b = self.close(b, &ids);
                (self.then(acc, b), of)
            }
            Term::Let { mult, ty, val, body, run, .. } => {
                if *run == Run::Spawn {
                    let call = self.call(val, &plain);
                    self.bad |= *mult == G || call.is_none_or(|(kind, refs)| kind != FnKind::Proc || !refs.is_empty());
                }
                let function = if *mult == M && *run == Run::Here { self.function(val, &plain) } else { None };
                let mut anchors = vec![];
                let (a, holds) = match function {
                    Some(f) => f,
                    None if *mult == R => {
                        self.bad |= *run != Run::Here;
                        let (p, of) = self.view(val, &plain);
                        let end = one(vec![Ev::CallEnd(self.owned(&of))]);
                        anchors = of;
                        (self.then(p, end), None)
                    }
                    None if *mult == G => (one(vec![]), None),
                    None => (self.walk(val, &plain), None),
                };
                let mut inner = cx.clone();
                let id = self.bind(&mut inner, *mult);
                self.info[id].anchors = anchors;
                self.funs[id] = ty.as_ref().and_then(|t| parameters(t));
                self.holds[id] = holds;
                let (b, of) = self.end(body, &inner, lent);
                let b = self.close(b, &[id]);
                (self.then(a, b), of)
            }
            Term::Match { scrut, eq_name, arms, borrow, .. } => {
                let mut borrowed = *borrow;
                let mut anchors = vec![];
                let a = match &**scrut {
                    Term::Var { idx, .. }
                        if cx.env.len() > *idx as usize && self.info[cx.env[cx.env.len() - 1 - *idx as usize]].mult == R =>
                    {
                        // The mark must be there.
                        self.bad |= !borrowed;
                        borrowed = true;
                        let id = cx.env[cx.env.len() - 1 - *idx as usize];
                        anchors = self.anchors(id);
                        one(vec![self.borrow(id, cx)])
                    }
                    _ if borrowed => {
                        let (p, of) = self.view(scrut, cx);
                        let end = one(vec![Ev::CallEnd(self.owned(&of))]);
                        anchors = of;
                        self.then(p, end)
                    }
                    _ => self.walk(scrut, &plain),
                };
                if arms.is_empty() {
                    return (a.into_iter().map(|p| Path { evs: p.evs, ended: true }).collect(), vec![]);
                }
                let mut all = Vec::new();
                let mut up = Vec::new();
                for arm in arms {
                    let mut inner = cx.clone();
                    let mut ids = Vec::new();
                    let ok_len = arm.mults.len() == arm.binders.len();
                    if !ok_len {
                        self.bad = true;
                    }
                    for k in 0..arm.binders.len() {
                        let mut m = if ok_len { arm.mults.get(k).copied().unwrap_or(G) } else { G };
                        if (borrowed && m == L) || (!borrowed && m == R) {
                            self.bad = true;
                            m = G;
                        }
                        let id = self.bind(&mut inner, m);
                        if m == R {
                            self.info[id].anchors.clone_from(&anchors);
                        }
                        ids.push(id);
                    }
                    if eq_name.is_some() {
                        self.bind(&mut inner, G);
                    }
                    let (p, of) = self.end(&arm.body, &inner, lent);
                    up.extend(of);
                    all.extend(self.close(p, &ids));
                }
                (self.then(a, all), up)
            }
            Term::Loop { vars, body, .. } => {
                let inits: Vec<(&Term, Mult)> = vars.iter().map(|v| (&*v.init, v.mult)).collect();
                let (a, of) = self.passed_on(&inits, cx);
                let mut inner = Cx {
                    env: cx.env.clone(),
                    depth: cx.depth + 1,
                    frame: cx.frame,
                    tail: true,
                    lp: Some(vars.iter().map(|v| v.mult).collect()),
                    of: of.clone(),
                    gives: lent,
                    owned: vec![],
                    lams: cx.lams.clone(),
                };
                let mut of = of.into_iter();
                for v in vars {
                    let id = self.bind(&mut inner, v.mult);
                    if v.mult == R {
                        self.info[id].anchors = of.next().expect("one for each");
                    }
                }
                self.given.push(vec![]);
                let body_paths: Vec<Path> = self
                    .walk(body, &inner)
                    .into_iter()
                    .map(|mut p| {
                        if !p.ended {
                            p.evs.push(Ev::Bad);
                        }
                        Path { evs: p.evs, ended: true }
                    })
                    .collect();
                let up = self.given.pop().unwrap_or_default();
                // Either one iteration path, or on past the loop from the state after the inits.
                let mut b = body_paths;
                b.push(Path { evs: vec![], ended: false });
                (self.then(a, b), up)
            }
            _ => self.end(t, cx, lent),
        }
    }

    /// The paths through a call, and the anchors of its result if that is a view.
    fn app(&mut self, t: &Term, cx: &Cx) -> (Vec<Path>, Vec<usize>) {
        let plain = Cx { tail: false, ..cx.clone() };
        let mut args = Vec::new();
        let mut head = t;
        while let Term::App { fun, arg, .. } = head {
            args.push(&**arg);
            head = fun;
        }
        args.reverse();
        let sig = match head {
            Term::Global { name, .. } => vow_linear::Signatures::params(self.sigs, name),
            Term::Var { idx, .. } => {
                let ps = self.resolve(*idx, cx).and_then(|id| self.funs[id].clone());
                self.bad |= ps.as_ref().is_none_or(|ps| ps.len() < args.len());
                ps
            }
            _ => None,
        };
        // A lambda that is applied where it stands must not borrow an argument, nor
        // hold a linear one until it gets the rest.
        let lams = lambda_params(head);
        let held = &lams[..lams.len().min(args.len())];
        self.bad |= held.contains(&R) || (lams.len() > args.len() && held.contains(&L));
        let Some(ps) = sig else {
            let mut all = vec![];
            if !matches!(head, Term::Global { .. }) {
                all.push(head);
            }
            all.extend(args);
            return (self.seq(&all, cx), vec![]);
        };
        // More arguments than parameters: the result is applied to the rest, which
        // are evaluated like any other consumed argument.
        if args.len() < ps.len() && ps[..args.len()].iter().any(|m| *m == L || *m == R) {
            self.bad = true;
        }
        let mut acc = one(vec![]);
        let mut refs = Vec::new();
        let mut up = Vec::new();
        let lends: &[usize] = match head {
            Term::Global { name, .. } => match &**name {
                "at" => &[1],
                "key" => &[0],
                "longer" => &[0, 1],
                _ => &[],
            },
            _ => &[],
        };
        // Only a call of something with a body, with all its arguments, may be given
        // functions that borrow, or be one of such a function.
        let runs = match head {
            Term::Global { name, .. } => vow_linear::Signatures::runs(self.sigs, name).is_some(),
            _ => true,
        } && args.len() == ps.len();
        if self.holder(head, cx).is_some() {
            self.bad |= !runs;
            let (p, held) = self.function(head, cx).expect("a function");
            refs.extend(held.into_iter().flatten());
            acc = self.then(acc, p);
        }
        for (i, a) in args.iter().enumerate() {
            let m = ps.get(i).copied().unwrap_or(L);
            let b = match m {
                Mult::Ghost => continue,
                Mult::Many if runs => match self.function(a, &plain) {
                    Some((p, held)) => {
                        refs.extend(held.into_iter().flatten());
                        p
                    }
                    None => self.walk(a, &plain),
                },
                Mult::Ref => {
                    let (p, anchors) = self.view(a, cx);
                    refs.extend(self.owned(&anchors));
                    if lends.contains(&i) {
                        up.extend(anchors);
                    }
                    p
                }
                _ => self.walk(a, &plain),
            };
            acc = self.then(acc, b);
        }
        if !refs.is_empty() {
            acc = self.then(acc, one(vec![Ev::CallEnd(refs)]));
        }
        (acc, up)
    }

    fn walk(&mut self, t: &Term, cx: &Cx) -> Vec<Path> {
        let plain = Cx { tail: false, ..cx.clone() };
        match t {
            Term::Var { idx, .. } => match self.resolve(*idx, cx) {
                Some(id) => one(vec![Ev::Use { id, borrow: false, depth: cx.depth, out: self.info[id].frame == cx.frame }]),
                None => one(vec![]),
            },
            Term::Lam { .. } => self.lambda(t, cx, false).0,
            Term::App { .. } => self.app(t, cx).0,
            Term::Let { .. } | Term::Match { .. } | Term::Loop { .. } => self.block(t, cx, false).0,
            Term::EqElim { base, .. } => self.walk(base, &plain),
            Term::Continue { args, .. } => {
                let valid = cx.tail && cx.lp.is_some();
                if !valid {
                    self.bad = true;
                    let all: Vec<&Term> = args.iter().map(|a| &**a).collect();
                    return self.seq(&all, cx);
                }
                let mults = cx.lp.clone().unwrap();
                self.bad |= mults.len() != args.len();
                let chosen: Vec<(&Term, Mult)> = args.iter().map(|a| &**a).zip(mults).collect();
                let (mut a, of) = self.passed_on(&chosen, cx);
                if of.iter().zip(&cx.of).any(|(now, first)| now.iter().any(|l| !first.contains(l))) {
                    a = self.then(a, one(vec![Ev::Bad]));
                }
                self.end_iteration(a, cx)
            }
            Term::Break { value, .. } => {
                let lent = cx.gives && cx.tail && cx.lp.is_some();
                let (a, of) = self.end(value, &plain, lent);
                if let Some(given) = self.given.last_mut().filter(|_| lent) {
                    given.extend(of);
                }
                if cx.tail && cx.lp.is_some() {
                    self.end_iteration(a, cx)
                } else {
                    self.bad = true;
                    a
                }
            }
            _ => one(vec![]),
        }
    }

    fn end_iteration(&mut self, a: Vec<Path>, cx: &Cx) -> Vec<Path> {
        let b = vec![Path { evs: vec![Ev::Scope(cx.owned.clone())], ended: true }];
        self.then(a, b)
    }

    fn check_path(&self, evs: &[Ev], counts: &mut [u8]) -> bool {
        for ev in evs {
            match ev {
                Ev::Fun { id, out } => {
                    if !out || self.holds[*id].iter().flatten().any(|l| counts[*l] > 0) {
                        return false;
                    }
                }
                Ev::Use { id, .. } if self.holds[*id].is_some() => return false,
                Ev::Use { id, borrow, depth, out } => {
                    let vi = &self.info[*id];
                    match vi.mult {
                        // A `ref` argument may be a variable that may be copied.
                        Mult::Many => {}
                        Mult::Ghost => {
                            if *borrow {
                                return false;
                            }
                        }
                        _ if !out => return false,
                        Mult::Ref => {
                            if !borrow || vi.anchors.iter().any(|o| counts[*o] > 0) {
                                return false;
                            }
                        }
                        Mult::Linear => {
                            if counts[*id] > 0 {
                                return false;
                            }
                            if !borrow {
                                if vi.depth < *depth {
                                    return false;
                                }
                                counts[*id] = 1;
                            }
                        }
                    }
                }
                Ev::CallEnd(ids) => {
                    if ids.iter().any(|id| *id != NO_ONE && self.info[*id].mult == L && counts[*id] > 0) {
                        return false;
                    }
                }
                Ev::Scope(ids) => {
                    if ids.iter().any(|id| self.info[*id].mult == L && counts[*id] == 0) {
                        return false;
                    }
                }
                Ev::Sub(paths) => {
                    for p in paths {
                        if !self.check_path(&p.evs, &mut counts.to_vec()) {
                            return false;
                        }
                    }
                }
                Ev::Bad => return false,
            }
        }
        true
    }
}

/// Whether one of the variables `ids` is used on the way, also inside a function.
fn uses(evs: &[Ev], ids: &[usize]) -> bool {
    evs.iter().any(|e| match e {
        Ev::Use { id, .. } | Ev::Fun { id, .. } => ids.contains(id),
        Ev::Sub(paths) => paths.iter().any(|p| uses(&p.evs, ids)),
        _ => false,
    })
}

/// The parameters of a function type; `None` for another type.
fn parameters(t: &Term) -> Option<Vec<Mult>> {
    let Term::Pi { mult, cod, .. } = t else { return None };
    let mut out = vec![*mult];
    out.extend(parameters(cod).into_iter().flatten());
    Some(out)
}

fn lambda_params(t: &Term) -> Vec<Mult> {
    let Term::Lam { mult, body, .. } = t else { return vec![] };
    let mut out = vec![*mult];
    out.extend(lambda_params(body));
    out
}

/// Whether it is accepted, and whether a function variable borrows an owned variable; `None`
/// when the term has too many paths to enumerate.
fn reference(params: &[(Mult, Option<Vec<Mult>>)], body: &Term, sigs: &Sigs) -> Option<(bool, bool)> {
    let mut r = Reference { sigs, info: vec![], funs: vec![], holds: vec![], given: vec![], bad: false, frames: 0, overflow: false };
    let mut cx = Cx { env: vec![], depth: 0, frame: 0, tail: false, lp: None, of: vec![], gives: false, owned: vec![], lams: vec![] };
    let ids: Vec<usize> = params.iter().map(|(m, _)| r.bind(&mut cx, *m)).collect();
    r.funs = params.iter().map(|(_, f)| f.clone()).collect();
    let paths = r.walk(body, &cx);
    let paths = r.close(paths, &ids);
    if r.overflow {
        return None;
    }
    if r.bad {
        return Some((false, false));
    }
    let n = r.info.len();
    let holds = r.holds.iter().flatten().any(|h| !h.is_empty());
    Some((paths.iter().all(|p| r.check_path(&p.evs, &mut vec![0; n])), holds))
}

// ------------------------------------------------------------------------ the test

fn random_sigs(r: &mut Rng) -> Sigs {
    let mut t: HashMap<String, Vec<Mult>> = HashMap::new();
    t.insert("at".into(), vec![G, R, M]);
    t.insert("key".into(), vec![R, R]);
    t.insert("longer".into(), vec![R, R]);
    t.insert("Pair.mk".into(), vec![L, L]);
    t.insert("Box.mk".into(), vec![L]);
    t.insert("List.cons".into(), vec![L, L]);
    t.insert("f0".into(), vec![R, L]);
    t.insert("f1".into(), vec![R, R]);
    t.insert("f2".into(), vec![G, L, M]);
    for i in 3..6 {
        let n = r.below(4);
        t.insert(format!("f{i}"), (0..n).map(|_| r.pick(&[G, M, L, L, R, R])).collect());
    }
    Sigs(t)
}

#[test]
fn checker_agrees_with_path_enumerating_reference() {
    const CASES: u64 = 60_000;
    let mut accepted = 0;
    let mut compared = 0;
    let mut skipped = 0;
    let mut holding = 0;
    let mut viewing = 0;
    let mut going = 0;
    let mut codes: HashMap<&'static str, usize> = HashMap::new();
    for case in 0..CASES {
        let mut r = Rng(0x9E37_79B9_7F4A_7C15 ^ (case.wrapping_mul(0x2545_F491_4F6C_DD1D) | 1));
        let sigs = random_sigs(&mut r);
        let mut names: Vec<(Rc<str>, Vec<Mult>)> =
            sigs.0.iter().filter(|(k, _)| *k != "at").map(|(k, v)| (Rc::from(k.as_str()), v.clone())).collect();
        names.sort_by(|a, b| a.0.cmp(&b.0));
        let n_params = 1 + r.below(4);
        let mut params: Vec<(Mult, Option<Vec<Mult>>)> = (0..n_params).map(|_| (r.pick(&[M, L, L, R, G]), None)).collect();
        let noise = r.pick(&[0, 15, 50, 120]);
        let budget = 6 + r.below(22) as i32;
        let mut g =
            Gen { r, ctx: vec![], depth: 0, frame: 0, frames: 0, lp: None, lams: vec![], budget, noise, views: 0, rounds: 0, sigs: names };
        for (m, fun) in &mut params {
            *fun = (*m == M && g.r.pct(50)).then(|| g.fun());
            g.push(*m);
            g.ctx.last_mut().expect("just pushed").fun = fun.clone();
        }
        let body = g.body(false);
        let Some((expect, holds)) = reference(&params, &body, &sigs) else {
            skipped += 1;
            continue;
        };
        let names: Vec<(&'static str, Mult)> = params.iter().map(|(m, _)| ("p", *m)).collect();
        let mut decl = common::fn_decl(&names, body.clone());
        if let vow_core::Decl::Fn(f) = &mut decl {
            for (p, (_, fun)) in f.params.iter_mut().zip(&params) {
                p.ty = fun.as_deref().map_or_else(hole, fun_ty);
            }
        }
        let diags = vow_linear::check_decl(&decl, &sigs);
        let got = diags.is_empty();
        assert_eq!(
            got,
            expect,
            "case {case}: checker {} but reference {}\nparams {params:?}\nsigs {:?}\nbody {body:#?}\ndiags {diags:#?}",
            if got { "accepts" } else { "rejects" },
            if expect { "accepts" } else { "rejects" },
            sigs.0,
        );
        compared += 1;
        if got {
            accepted += 1;
            holding += usize::from(holds);
            viewing += usize::from(g.views > 0);
            going += usize::from(g.rounds > 0);
        }
        for d in &diags {
            *codes.entry(d.code).or_default() += 1;
        }
    }
    let mut codes: Vec<_> = codes.into_iter().collect();
    codes.sort();
    println!("compared {compared}, accepted {accepted}, of these {holding} with functions that borrow {viewing} with variables that are views and {going} with such ones of loops, skipped {skipped} (too many paths); codes {codes:?}");
    assert!(compared >= 30_000, "too few cases compared: {compared}");
    assert!(holding >= 1000, "too few functions that borrow: {holding}");
    assert!(going >= 1000, "too few loop variables that are views: {going}");
    assert!(viewing >= 1000, "too few variables that are views: {viewing}");
    assert!(accepted * 5 >= compared, "too few accepted: {accepted} of {compared}");
    assert!((compared - accepted) * 5 >= compared, "too few rejected");
    for code in [
        "E2501", "E2502", "E2503", "E2504", "E2505", "E2506", "E2507", "E2508", "E2509", "E2510", "E2520", "E2530", "E2532", "E2533",
        "E2549", "E2552", "E2553",
    ] {
        assert!(codes.iter().any(|(c, _)| *c == code), "the generator never produced {code}");
    }
}
