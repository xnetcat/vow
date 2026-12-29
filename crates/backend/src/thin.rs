//! Calls that pass only what is needed. Every parameter and result costs a move, and on some
//! targets those beyond a few cost memory traffic at every call.
//!
//! The IR passes a data structure to a function that changes it and gets it back as a
//! result, though it is the same address all the way. So:
//! 1. a result that is always one of the parameters is replaced by the argument at each
//!    call ([`results`]);
//! 2. a parameter that is the same constant in every call is replaced by it in the function
//!    ([`constants`]);
//! 3. parameters and results that nothing needs are dropped ([`needed`]).
//!
//! All three start with the best that could be and take back what does not hold until
//! nothing changes, which gives the right answer for functions that call each other: a
//! result is only seen after calls that ended, and those can be taken in order of their end.
//!
//! The functions called from outside keep their type.

use crate::mir::{Fun, Inst, Op, Term, V};
use crate::mopt::{self, Effects};
use crate::BackendError;
use vow_core::workers;

/// The most times all functions are looked at for one question.
const MAX_PASSES: usize = 20;

struct Program<'a> {
    funs: &'a mut [Option<Fun>],
    root: Vec<bool>,
}

/// Changes the types of the functions other than `roots`, and simplifies them where that
/// helped.
pub(crate) fn thin(funs: &mut [Option<Fun>], roots: &[u32], effects: &[Effects], threads: usize) -> Result<(), BackendError> {
    let tail = |f: &Fun| f.blocks.iter().any(|b| matches!(b.term, Term::Tail { .. }));
    debug_assert!(!funs.iter().flatten().any(tail), "this comes before tail calls are made");
    let mut root = vec![false; funs.len()];
    roots.iter().for_each(|f| root[*f as usize] = true);
    let mut p = Program { funs, root };
    // What one step finds out may help the others once the functions are simpler.
    for _ in 0..2 {
        let mut changed = vec![false; p.funs.len()];
        p.results(&mut changed);
        p.constants(&mut changed);
        p.needed(&mut changed);
        let those = p.funs.iter_mut().zip(&changed).filter(|c| *c.1).map(|(f, _)| f.as_mut().expect("a function that changed")).collect();
        workers::each(threads, those, |f| mopt::simplify(f, effects)).ok_or_else(crate::panicked)?;
        if !changed.contains(&true) {
            break;
        }
    }
    Ok(())
}

/// What is known of a value: nothing yet, that it is always `T`, or that it is not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fact<T> {
    Open,
    Is(T),
    No,
}

/// What a call gives: this, or whatever is known of parameter `j` of function `i`.
type Passed = Result<Fact<Op>, (usize, usize)>;

impl<T: Copy + PartialEq> Fact<T> {
    /// Takes in one more case; returns whether that changed anything.
    fn meet(&mut self, other: Fact<T>) -> bool {
        let new = match (*self, other) {
            (Fact::Open, x) | (x, Fact::Open) => x,
            (Fact::Is(a), Fact::Is(b)) if a == b => *self,
            _ => Fact::No,
        };
        let changed = new != *self;
        *self = new;
        changed
    }
}

fn calls(f: &Fun) -> impl Iterator<Item = (usize, &[Op], &[V])> {
    f.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| match i {
        Inst::Call { func, args, rets } => Some((*func as usize, &args[..], &rets[..])),
        _ => None,
    })
}

fn returns(f: &Fun) -> impl Iterator<Item = &[Op]> {
    f.blocks.iter().filter_map(|b| match &b.term {
        Term::Ret(vals) => Some(&vals[..]),
        _ => None,
    })
}

/// Replaces values of `f`, some of which stand for others that are replaced themselves.
fn replace(f: &mut Fun, by: &[Option<Op>]) {
    let fix = |o: &mut Op| {
        while let Op::V(v) = *o {
            match by[v as usize] {
                Some(n) => *o = n,
                None => break,
            }
        }
    };
    for b in &mut f.blocks {
        b.insts.iter_mut().for_each(|i| i.ops_mut(fix));
        b.term.ops_mut(fix);
    }
}

impl Program<'_> {
    fn each(&self) -> impl Iterator<Item = (usize, &Fun)> {
        self.funs.iter().enumerate().filter_map(|(i, f)| f.as_ref().map(|f| (i, f)))
    }

    /// Replaces results that are always the same parameter by the argument.
    fn results(&mut self, changed: &mut [bool]) {
        // For each function and result: the parameter it is.
        let mut same: Vec<Vec<Fact<usize>>> = vec![Vec::new(); self.funs.len()];
        for (i, f) in self.each() {
            if let Some(vals) = returns(f).next() {
                same[i] = vec![Fact::Open; vals.len()];
            }
        }
        let mut again = true;
        let mut passes = 0;
        while std::mem::take(&mut again) {
            passes += 1;
            if passes > MAX_PASSES {
                return;
            }
            for (i, f) in self.each() {
                if same[i].iter().all(|s| *s == Fact::No) {
                    continue;
                }
                let is = params(f, &same);
                for vals in returns(f) {
                    for (s, v) in same[i].iter_mut().zip(vals) {
                        again |= s.meet(match v {
                            Op::V(v) => is[*v as usize],
                            Op::I(_) | Op::F(_) => Fact::No,
                        });
                    }
                }
            }
        }
        for (i, f) in self.funs.iter_mut().enumerate() {
            let Some(f) = f else { continue };
            let mut by = vec![None; f.nv as usize];
            for (g, args, rets) in calls(f) {
                for (r, s) in rets.iter().zip(&same[g]) {
                    if let Fact::Is(k) = s {
                        by[*r as usize] = Some(args[*k]);
                        changed[i] = true;
                    }
                }
            }
            if changed[i] {
                replace(f, &by);
            }
        }
    }

    /// Replaces parameters that are the same constant in every call.
    fn constants(&mut self, changed: &mut [bool]) {
        let mut is: Vec<Vec<Fact<Op>>> = vec![Vec::new(); self.funs.len()];
        for (i, f) in self.each() {
            is[i] = vec![if self.root[i] { Fact::No } else { Fact::Open }; f.params.len()];
        }
        // Which function gets what as which parameter.
        let mut passed: Vec<(usize, usize, Passed)> = Vec::new();
        for (i, f) in self.each() {
            for (g, args, _) in calls(f) {
                passed.extend(args.iter().enumerate().map(|(k, a)| {
                    let what = match a {
                        Op::I(_) | Op::F(_) => Ok(Fact::Is(*a)),
                        Op::V(v) => f.params.iter().position(|p| p == v).map_or(Ok(Fact::No), |j| Err((i, j))),
                    };
                    (g, k, what)
                }));
            }
        }
        let mut again = true;
        let mut passes = 0;
        while std::mem::take(&mut again) {
            passes += 1;
            if passes > MAX_PASSES {
                return;
            }
            for (g, k, what) in &passed {
                let case = what.unwrap_or_else(|(i, j)| is[i][j]);
                again |= is[*g][*k].meet(case);
            }
        }
        for (i, f) in self.funs.iter_mut().enumerate() {
            let Some(f) = f else { continue };
            let mut by = vec![None; f.nv as usize];
            let mut any = false;
            for (p, s) in f.params.iter().zip(&is[i]) {
                if let Fact::Is(n) = s {
                    by[*p as usize] = Some(*n);
                    any = true;
                }
            }
            if any {
                replace(f, &by);
                changed[i] = true;
            }
        }
    }

    /// Drops the parameters and results that nothing needs, but passing them on.
    fn needed(&mut self, changed: &mut [bool]) {
        // Each parameter and each result of a function is a slot: function `i` has its
        // parameters from `first[i]` on, and behind them its results.
        let mut first = vec![0usize; self.funs.len() + 1];
        let results = |f: &Fun| returns(f).next().map_or(0, <[Op]>::len);
        for (i, f) in self.funs.iter().enumerate() {
            first[i + 1] = first[i] + f.as_ref().map_or(0, |f| f.params.len() + results(f));
        }
        let slots = first[self.funs.len()];
        let mut needed = vec![false; slots];
        // (slot, one that is needed if that slot is)
        let mut then: Vec<(usize, usize)> = Vec::new();
        for (i, f) in self.each() {
            if self.root[i] {
                needed[first[i]..first[i + 1]].fill(true);
            }
            let mut slot = vec![usize::MAX; f.nv as usize];
            f.params.iter().enumerate().for_each(|(k, p)| slot[*p as usize] = first[i] + k);
            for (g, _, rets) in calls(f) {
                let at = first[g] + self.funs[g].as_ref().expect("a function that is called").params.len();
                // One that never returns has no slots for its results.
                rets.iter().enumerate().filter(|(k, _)| at + k < first[g + 1]).for_each(|(k, r)| slot[*r as usize] = at + k);
            }
            let mut passed = |o: &Op, to: usize| {
                if let Op::V(v) = o {
                    if slot[*v as usize] != usize::MAX {
                        then.push((to, slot[*v as usize]));
                    }
                }
            };
            for (g, args, _) in calls(f) {
                args.iter().enumerate().for_each(|(k, a)| passed(a, first[g] + k));
            }
            for vals in returns(f) {
                vals.iter().enumerate().for_each(|(k, a)| passed(a, first[i] + f.params.len() + k));
            }
            let mut used = |v: V| {
                if slot[v as usize] != usize::MAX {
                    needed[slot[v as usize]] = true;
                }
            };
            for b in &f.blocks {
                b.insts.iter().filter(|i| !matches!(i, Inst::Call { .. })).for_each(|i| i.uses(&mut used));
                if !matches!(b.term, Term::Ret(_)) {
                    b.term.uses(&mut used);
                }
            }
        }
        then.sort_unstable();
        let mut work: Vec<usize> = (0..slots).filter(|s| needed[*s]).collect();
        while let Some(s) = work.pop() {
            let from = then.partition_point(|t| t.0 < s);
            for t in then[from..].iter().take_while(|t| t.0 == s) {
                if !std::mem::replace(&mut needed[t.1], true) {
                    work.push(t.1);
                }
            }
        }
        if !needed.contains(&false) {
            return;
        }
        let params: Vec<usize> = self.funs.iter().map(|f| f.as_ref().map_or(0, |f| f.params.len())).collect();
        for (i, f) in self.funs.iter_mut().enumerate() {
            let Some(f) = f else { continue };
            let results = |i: usize| (first[i] + params[i], first[i + 1]);
            let mut change = keep(&mut f.params, &needed, first[i], first[i] + params[i]);
            for b in &mut f.blocks {
                for inst in &mut b.insts {
                    if let Inst::Call { func, args, rets } = inst {
                        let g = *func as usize;
                        change |= keep(args, &needed, first[g], first[g] + params[g]);
                        change |= keep(rets, &needed, results(g).0, results(g).1);
                    }
                }
                if let Term::Ret(vals) = &mut b.term {
                    change |= keep(vals, &needed, results(i).0, results(i).1);
                }
            }
            changed[i] |= change;
        }
    }
}

/// Keeps the items whose slots, from `at` on, are needed; those from `end` on have none and
/// stay. Returns whether any went.
fn keep<T>(items: &mut Vec<T>, needed: &[bool], at: usize, end: usize) -> bool {
    let n = items.len();
    let mut s = at;
    items.retain(|_| {
        s += 1;
        s > end || needed[s - 1]
    });
    items.len() < n
}

/// Which values of `f` are one of its parameters, given that for the results of calls.
fn params(f: &Fun, same: &[Vec<Fact<usize>>]) -> Vec<Fact<usize>> {
    let mut is = vec![Fact::Open; f.nv as usize];
    f.params.iter().enumerate().for_each(|(k, p)| is[*p as usize] = Fact::Is(k));
    let of = |is: &[Fact<usize>], o: Op| match o {
        Op::V(v) => is[v as usize],
        Op::I(_) | Op::F(_) => Fact::No,
    };
    let mut again = true;
    while std::mem::take(&mut again) {
        for b in &f.blocks {
            for i in &b.insts {
                match i {
                    Inst::Call { func, args, rets } => {
                        for (k, r) in rets.iter().enumerate() {
                            let case = match same[*func as usize].get(k) {
                                Some(Fact::Is(j)) => of(&is, args[*j]),
                                Some(Fact::Open) => Fact::Open,
                                Some(Fact::No) | None => Fact::No,
                            };
                            again |= is[*r as usize].meet(case);
                        }
                    }
                    Inst::Copy { dst, src } => {
                        let case = of(&is, *src);
                        again |= is[*dst as usize].meet(case);
                    }
                    _ => i.defs(|v| again |= is[v as usize].meet(Fact::No)),
                }
            }
            for e in b.term.edges() {
                for (p, a) in f.blocks[e.to as usize].params.iter().zip(&e.args) {
                    let case = of(&is, *a);
                    again |= is[*p as usize].meet(case);
                }
            }
        }
    }
    is
}
