//! Intervals across calls: what the parameters of a function may be, from all its calls in the
//! program, and what its results may be. A generator of random numbers that only ever gives
//! remainders keeps its state from 0 on, and the function that takes the next step from it
//! divides a number that is not negative.
//!
//! It starts with what no program would allow: only the functions that are called from outside
//! are reached, with any arguments, and no call ends. Each walk over a function adds the
//! arguments of the calls it reaches and the results where it ends, and the functions that
//! depend on those are walked again until nothing changes. What is left out then never happens.
//! An interval that keeps growing is widened, as in a loop.
//!
//! Most functions have nothing to do with the dividend of a division by a constant, or with a sum
//! that is tested for whether it fits. Only those that such a number comes from or goes through are
//! looked at ([`Asked`]).

use super::{wanted, Range, Walk, ALL};
use crate::mir::{Block, Cfg, Fun, Inst, Op, Term, B, V};
use crate::passes::Untold;
use std::sync::Arc;

/// What the calls of the program tell about a function. By default nothing.
#[derive(Clone, Debug, Default)]
pub(crate) struct Given {
    /// The interval of each parameter, or empty.
    pub(super) params: Vec<Range>,
    /// For each function of the program the intervals of its results, `None` if none of its calls
    /// ends. Or empty.
    pub(super) results: Arc<Vec<Option<Vec<Range>>>>,
    /// The same for the parameters of all functions, and which one this is: for the validator (`passes.rs`).
    pub(crate) all: Arc<Ranges>,
    pub(crate) own: usize,
    /// And for the results that others were told of.
    gives: Arc<Vec<Option<Vec<Range>>>>,
    /// Its parameters and the results of the others again, if the passes are told nothing of them: what it gives to others follows from these.
    unused: Option<(Vec<Range>, Arc<Ranges>)>,
}

impl Given {
    /// Of each parameter, for the validator.
    pub(crate) fn params(&self) -> &[Range] {
        self.unused.as_ref().map_or(&self.params, |(p, _)| p)
    }

    /// Of the results of each function, for the validator.
    pub(crate) fn of_others(&self) -> &[Option<Vec<Range>>] {
        self.unused.as_ref().map_or(&self.results, |(_, r)| r)
    }

    /// The same for a function whose passes are told nothing. What the others were told of it is still known, and what it was told, too.
    pub(crate) fn untold(self) -> Given {
        let unused = self.unused.or(Some((self.params, self.results)));
        Given { all: self.all, own: self.own, gives: self.gives, unused, ..Given::default() }
    }

    pub(crate) fn is_untold(&self) -> bool {
        self.unused.is_some()
    }

    /// What others were told of the results of this one.
    pub(crate) fn gives(&self) -> &[Range] {
        self.gives.get(self.own).and_then(Option::as_deref).unwrap_or_default()
    }
}

/// What one walk found: the calls that are reached with the intervals of their arguments, and those
/// of the results.
#[derive(Default)]
pub(super) struct Found {
    pub(super) calls: Vec<(u32, Vec<Range>)>,
    pub(super) results: Option<Vec<Range>>,
}

impl Found {
    pub(super) fn returned(&mut self, vals: impl Iterator<Item = Range>) {
        match &mut self.results {
            Some(old) => old.iter_mut().zip(vals).for_each(|(o, r)| *o = o.join(r)),
            None => self.results = Some(vals.collect()),
        }
    }
}

/// The changes of the intervals of a function before they are widened. A function may be called from
/// many places with different constants, so this is more than for a loop.
const PATIENCE: u8 = 8;

/// The most instructions that are visited, for each one of the program. After that nothing is known.
const MAX_VISITS: usize = 24;

/// The intervals of the parameters of one function or of its results: `None` as long as it is not
/// called, or does not end.
#[derive(Clone, Default)]
struct Known {
    ranges: Option<Vec<Range>>,
    changes: u8,
}

impl Known {
    /// Takes in one more case; returns whether that changed anything. Those that are not `asked` for
    /// may be anything from the start.
    fn add(&mut self, new: &[Range], asked: &[bool]) -> bool {
        let Some(old) = &mut self.ranges else {
            let is = |(k, r): (usize, &Range)| if asked.get(k) == Some(&true) { *r } else { ALL };
            self.ranges = Some(new.iter().enumerate().map(is).collect());
            return true;
        };
        let mut changed = false;
        for (o, n) in old.iter_mut().zip(new) {
            let mut r = o.join(*n);
            if r == *o {
                continue;
            }
            if self.changes >= PATIENCE {
                r = r.widened(*o);
            }
            (*o, changed) = (r, true);
        }
        self.changes = self.changes.saturating_add(u8::from(changed));
        changed
    }
}

/// Finds out what is given for each function, and writes it there. `roots` are called from outside;
/// `order` has callees first, and all but the functions of C. Those that are `untold` are given nothing.
pub(crate) fn find(funs: &mut [Option<Fun>], roots: &[u32], order: &[usize], untold: Untold) {
    let (mut params, mut results) = solve(funs, roots, order).unwrap_or_default();
    for r in params.iter_mut().flatten().flatten().filter(|r| r.lo < 0 && r.hi >= 0) {
        r.lo = if slip!(Params) { 0 } else { r.lo };
    }
    for r in results.iter_mut().flatten().flatten().filter(|r| r.lo < 0 && r.hi >= 0) {
        r.lo = if slip!(Results) { 0 } else { r.lo };
    }
    let (results, all) = (Arc::new(results), Arc::new(params));
    for (own, f) in funs.iter_mut().enumerate() {
        if let Some(f) = f {
            // One that no call reaches is told what its own calls give, and nothing of its parameters.
            let params = all.get(own).cloned().flatten().unwrap_or_default();
            let given = Given { params, results: results.clone(), all: all.clone(), own, gives: results.clone(), unused: None };
            f.given = if untold.has(own) { given.untold() } else { given };
        }
    }
}

pub(crate) type Ranges = Vec<Option<Vec<Range>>>;

/// Whose intervals matter.
struct Asked<'a> {
    funs: &'a [Option<Fun>],
    /// For each function its callers, some of them twice.
    callers: Vec<Vec<u32>>,
    /// Which parameters of each function, and which results.
    params: Vec<Vec<bool>>,
    results: Vec<Vec<bool>>,
    /// The functions to walk over: those with something that is asked for, and those that call them.
    walked: Vec<bool>,
    /// What is still to be followed: a function, and a parameter of it or a result.
    work: Vec<(u32, u32, bool)>,
}

/// Where the values of a function come from.
struct Origins<'a> {
    f: &'a Fun,
    cfg: Arc<Cfg>,
    /// The block of each value, and the place of its instruction, or [`PARAM`] and the number of
    /// the block parameter.
    def: Vec<(B, u32)>,
    seen: Vec<bool>,
}

const PARAM: u32 = 1 << 31;
const NONE: B = B::MAX;

impl<'a> Origins<'a> {
    fn new(f: &'a Fun) -> Origins<'a> {
        let mut def = vec![(NONE, 0); f.nv as usize];
        for (b, block) in f.blocks.iter().enumerate() {
            (0..).zip(&block.params).for_each(|(k, p)| def[*p as usize] = (b as B, PARAM + k));
            (0..).zip(&block.insts).for_each(|(k, i)| i.defs(|v| def[v as usize] = (b as B, k)));
        }
        Origins { f, cfg: Cfg::new(f), def, seen: vec![false; f.nv as usize] }
    }

    /// Follows `o` to the parameters of the function and the results of calls that it is computed
    /// from: `param(k)` and `result(func, k)`.
    fn follow(&mut self, o: Op, mut param: impl FnMut(u32), mut result: impl FnMut(u32, u32)) {
        let mut work: Vec<V> = Vec::new();
        let add = |o: &Op, work: &mut Vec<V>| {
            if let Op::V(v) = o {
                work.push(*v);
            }
        };
        add(&o, &mut work);
        let f = self.f;
        while let Some(v) = work.pop() {
            if std::mem::replace(&mut self.seen[v as usize], true) {
                continue;
            }
            let (b, at) = self.def[v as usize];
            if b == NONE {
                (0..).zip(&f.params).filter(|(_, p)| **p == v).for_each(|(k, _)| param(k));
            } else if at >= PARAM {
                for p in &self.cfg.preds[b as usize] {
                    let to = f.blocks[*p as usize].term.edges().filter(|e| e.to == b);
                    to.for_each(|e| add(&e.args[(at - PARAM) as usize], &mut work));
                }
            } else {
                match &f.blocks[b as usize].insts[at as usize] {
                    Inst::Bin { a, b, .. } | Inst::Div { a, b, .. } | Inst::Select { t: a, f: b, .. } => {
                        add(a, &mut work);
                        add(b, &mut work);
                    }
                    Inst::Copy { src, .. } => add(src, &mut work),
                    Inst::Call { func, rets, .. } => {
                        (0..).zip(rets).filter(|(_, r)| **r == v).for_each(|(k, _)| result(*func, k));
                    }
                    _ => {}
                }
            }
        }
    }
}

/// Whether an interval of an operand can make `i` cheaper, or take it away.
fn asks(i: &Inst) -> bool {
    wanted(i) || matches!(i, Inst::Fits { .. })
}

impl Asked<'_> {
    /// `None` if nothing that passes between functions matters.
    fn new(funs: &[Option<Fun>]) -> Option<Asked<'_>> {
        let n = funs.len();
        let divides = |f: &Fun| f.blocks.iter().any(|b| b.insts.iter().any(asks));
        if !funs.iter().flatten().any(divides) {
            return None;
        }
        let often = often(funs);
        let mut a = Asked {
            funs,
            callers: vec![Vec::new(); n],
            params: funs.iter().map(|f| vec![false; f.as_ref().map_or(0, |f| f.params.len())]).collect(),
            results: vec![Vec::new(); n],
            walked: vec![false; n],
            work: Vec::new(),
        };
        for (i, f) in funs.iter().enumerate() {
            if let Some(f) = f {
                crate::middle::call_sites(f, |g| a.callers[g as usize].push(i as u32));
            }
        }
        for (i, f) in funs.iter().enumerate() {
            let Some(f) = f.as_ref().filter(|f| divides(f)) else { continue };
            let cfg = Cfg::new(f);
            let mut from = Origins::new(f);
            let blocks = f.blocks.iter().enumerate().filter(|(b, _)| often[i] || cfg.loop_of[*b] != NONE);
            for inst in blocks.flat_map(|(_, b)| &b.insts) {
                match inst {
                    Inst::Div { a: dividend, .. } if wanted(inst) => a.follow(i as u32, &mut from, *dividend),
                    Inst::Fits { a: x, b: y, .. } => [x, y].into_iter().for_each(|o| a.follow(i as u32, &mut from, *o)),
                    _ => {}
                }
            }
        }
        if a.work.is_empty() {
            return None;
        }
        // Each parameter leads to arguments of its callers, and each result to where the function ends.
        // The origins of a function are the same for all that is asked of it at once.
        while !a.work.is_empty() {
            let mut now: Vec<(u32, u32, u32, bool)> = Vec::new();
            for (g, k, param) in std::mem::take(&mut a.work) {
                a.walked[g as usize] = true;
                if param {
                    now.extend(a.callers[g as usize].iter().map(|c| (*c, g, k, true)));
                } else {
                    now.push((g, g, k, false));
                }
            }
            now.sort_unstable();
            now.dedup();
            for some in now.chunk_by(|x, y| x.0 == y.0) {
                let i = some[0].0;
                a.walked[i as usize] = true;
                let Some(f) = &a.funs[i as usize] else { continue };
                let mut from: Option<Origins> = None;
                let mut follow = |o: &Op, a: &mut Asked| {
                    if matches!(o, Op::V(_)) {
                        a.follow(i, from.get_or_insert_with(|| Origins::new(f)), *o);
                    }
                };
                for Block { insts, term, .. } in &f.blocks {
                    for inst in insts {
                        if let Inst::Call { func, args, .. } = inst {
                            some.iter().filter(|(_, g, _, p)| *p && g == func).for_each(|(_, _, k, _)| follow(&args[*k as usize], &mut a));
                        }
                    }
                    if let Term::Ret(vals) = term {
                        some.iter().filter(|(.., p)| !p).for_each(|(_, _, k, _)| follow(&vals[*k as usize], &mut a));
                    }
                }
            }
        }
        Some(a)
    }

    fn follow(&mut self, f: u32, from: &mut Origins, o: Op) {
        let Asked { params, results, work, .. } = self;
        let mut asked: Vec<(u32, u32)> = Vec::new();
        from.follow(
            o,
            |k| {
                if !std::mem::replace(&mut params[f as usize][k as usize], true) {
                    work.push((f, k, true));
                }
            },
            |g, k| asked.push((g, k)),
        );
        for (g, k) in asked {
            let r = &mut results[g as usize];
            if r.len() <= k as usize {
                r.resize(k as usize + 1, false);
            }
            if !std::mem::replace(&mut r[k as usize], true) {
                work.push((g, k, false));
            }
        }
    }
}

/// The functions that a loop calls, itself or through others, and those that call each other.
fn often(funs: &[Option<Fun>]) -> Vec<bool> {
    let calls = |blocks: &mut dyn Iterator<Item = &Block>, work: &mut Vec<u32>| {
        for i in blocks.flat_map(|b| &b.insts) {
            if let Inst::Call { func, .. } = i {
                work.push(*func);
            }
        }
    };
    let mut work: Vec<u32> = Vec::new();
    for f in funs.iter().flatten() {
        let cfg = Cfg::new(f);
        calls(&mut f.blocks.iter().enumerate().filter(|(b, _)| cfg.loop_of[*b] != NONE).map(|b| b.1), &mut work);
    }
    let mut below: Vec<Vec<u32>> = vec![Vec::new(); funs.len()];
    for (f, below) in funs.iter().zip(&mut below) {
        f.iter().for_each(|f| calls(&mut f.blocks.iter(), below));
    }
    for part in crate::opt::sccs(&below) {
        if part.len() > 1 || below[part[0]].contains(&(part[0] as u32)) {
            work.extend(part.iter().map(|f| *f as u32));
        }
    }
    let mut often = vec![false; funs.len()];
    while let Some(f) = work.pop() {
        if !std::mem::replace(&mut often[f as usize], true) {
            work.extend(&below[f as usize]);
        }
    }
    often
}

fn solve(funs: &[Option<Fun>], roots: &[u32], order: &[usize]) -> Option<(Ranges, Ranges)> {
    let n = funs.len();
    let asked = Asked::new(funs)?;
    let mut params = vec![Known::default(); n];
    let mut changes = vec![0; n];
    let mut again = vec![false; n];
    // A function of C is not in `order` and is never walked over. Of its results nothing is known but that it may end, and
    // the same holds where nobody asks for them.
    let mut ours = vec![false; n];
    order.iter().for_each(|i| ours[*i] = true);
    let mut results: Ranges = vec![Some(Vec::new()); n];
    order.iter().filter(|i| !asked.results[**i].is_empty()).for_each(|i| results[*i] = None);
    let mut left = 0;
    for (i, f) in funs.iter().enumerate() {
        let Some(f) = f.as_ref().filter(|_| asked.walked[i] && ours[i]) else { continue };
        left += MAX_VISITS * f.size();
        // Not all calls of the others are looked at.
        if roots.contains(&(i as u32)) || !asked.params[i].contains(&true) {
            params[i].ranges = Some(vec![ALL; f.params.len()]);
            again[i] = true;
        }
    }
    while again.contains(&true) {
        // Callers first: what a function gives back may matter only to them.
        for &i in order.iter().rev() {
            let Some(f) = &funs[i] else { continue };
            if !std::mem::take(&mut again[i]) {
                continue;
            }
            left = left.checked_sub(f.size())?;
            let given = params[i].ranges.as_deref().expect("a function that is called");
            let found = Walk::with(f, &Cfg::new(f), 0, given, &results, true)?.found?;
            for (g, args) in found.calls {
                if ours[g as usize] && asked.params[g as usize].contains(&true) {
                    again[g as usize] |= params[g as usize].add(&args, &asked.params[g as usize]);
                }
            }
            let Some(new) = found.results.filter(|_| !asked.results[i].is_empty()) else { continue };
            let mut known = Known { ranges: results[i].take(), changes: changes[i] };
            if known.add(&new, &asked.results[i]) {
                asked.callers[i].iter().filter(|c| params[**c as usize].ranges.is_some()).for_each(|c| again[*c as usize] = true);
            }
            (results[i], changes[i]) = (known.ranges, known.changes);
        }
    }
    Some((params.into_iter().map(|k| k.ranges).collect(), results))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::middle::middle;
    use crate::mopt::Traits;
    use crate::x86par::Records;
    use vow_ir::{Expr, Func, FuncId, LocalId, PrimOp, Program, Ty};

    fn local(n: u32) -> Expr {
        Expr::Local(LocalId(n))
    }

    fn prim(op: PrimOp, a: Expr, b: Expr) -> Expr {
        Expr::Prim { op, args: vec![a, b] }
    }

    fn call(f: u32, args: Vec<Expr>) -> Expr {
        Expr::Call { func: FuncId(f), args }
    }

    /// `f(n, x) = if n < 1 { x } else { f(n - 1, g(n - 1, (x * 1366 + 150889) % 714025)) }`, and `g` the same
    /// with a second call of `f`, so that neither is a loop. `main` calls `f` with a number the optimiser does
    /// not know and `start`, and again with what that gave. The intervals of `x` in what is left.
    fn states(start: Expr) -> Vec<Range> {
        let next =
            prim(PrimOp::Rem, prim(PrimOp::Add, prim(PrimOp::Mul, local(1), Expr::Int(1366)), Expr::Int(150_889)), Expr::Int(714_025));
        let less = || prim(PrimOp::Sub, local(0), Expr::Int(1));
        let func = |g: u32| {
            let twice = call(0, vec![less(), call(g, vec![less(), next.clone()])]);
            let cond = Box::new(prim(PrimOp::Lt, local(0), Expr::Int(1)));
            let body = Expr::If { cond, then: Box::new(local(1)), els: Box::new(twice), result: Ty::I64 };
            Func { name: format!("f{g}"), params: 2, locals: vec![Ty::I64; 2], ret: Ty::I64, body }
        };
        let turns = || Expr::Prim { op: PrimOp::MemSize, args: vec![] };
        let main = call(0, vec![turns(), call(0, vec![turns(), start])]);
        let main = Func { name: "main".into(), params: 0, locals: vec![], ret: Ty::I64, body: main };
        let program =
            Program { types: vec![], funcs: vec![func(1), func(0), main], main: FuncId(2), imports: vec![], exports: vec![], data: vec![] };
        let validated = crate::check::validate(&program).unwrap();
        let records = Records::new(&program, &validated.layout);
        let module = middle(&program, &validated, &records, &Traits::x86(false, 6), &[2], Default::default()).unwrap();
        let left: Vec<Range> = module.funs[..2].iter().flatten().map(|f| f.given.params[1]).collect();
        assert!(!left.is_empty());
        left
    }

    /// `f(x) = c(x) % 7`, and `c` is a function of C, which is not in the order.
    #[test]
    fn what_c_gives_may_be_anything() {
        let mut f = Fun::default();
        let [x, y, z] = [(); 3].map(|()| f.fresh());
        f.params = vec![x];
        let call = Inst::Call { func: 1, args: vec![Op::V(x)], rets: vec![y] };
        f.add_block(
            vec![],
            vec![call, Inst::Div { rem: true, dst: z, a: Op::V(y), b: Op::I(7) }],
            Term::Jmp(crate::mir::Edge { to: 0, args: vec![] }),
        );
        let mut c = Fun::default();
        let (p, r) = (c.fresh(), c.fresh());
        c.params = vec![p];
        c.add_block(vec![], vec![Inst::Copy { dst: r, src: Op::V(p) }], Term::Ret(vec![Op::V(r)]));
        let mut funs = [Some(f), Some(c)];
        find(&mut funs, &[0, 1], &[0], Untold::These(&[]));
        assert_eq!(funs[0].as_ref().unwrap().given.results[1], Some(vec![]));
    }

    /// The passes of a function that is told nothing know nothing, and the validator still sees what it gives to others.
    #[test]
    fn a_function_that_is_told_nothing_keeps_it_for_the_validator() {
        let (some, results) = (vec![Range { lo: 0, hi: 5 }], Arc::new(vec![Some(vec![Range { lo: 1, hi: 2 }])]));
        let given = Given { params: some.clone(), results: results.clone(), ..Given::default() }.untold().untold();
        assert_eq!((given.params(), given.of_others()), (&some[..], &results[..]));
        assert!(given.is_untold() && given.params.is_empty() && given.results.is_empty());
    }

    #[test]
    fn a_state_that_only_ever_is_a_remainder() {
        for r in states(Expr::Int(5)) {
            assert_eq!(r, Range { lo: 0, hi: 714_024 });
        }
        // One call with a negative number is enough.
        for r in states(Expr::Int(-3_000_000)) {
            assert!(r.lo <= -3_000_000 && r.hi >= 714_024, "{r:?}");
        }
    }
}
