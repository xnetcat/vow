//! The part of the optimising pipeline that both targets share: from the IR to simplified
//! control-flow graphs with calls inlined, of the functions that are still reached. What
//! comes after it (`mopt::finish` and code generation) takes one function at a time.

use crate::check::{self, Validated};
use crate::mir::{self, Fun, Inst, Term};
use crate::mopt::{self, Effects, Inliner, Traits};
use crate::simd::lanewise::{fuse, Has};
use crate::x86par::Records;
use crate::{foreign, opt, range, same, symbols, thin, BackendError, Workers};
use std::sync::{Mutex, PoisonError};
use vow_core::workers::{self, Results};
use vow_ir::{FuncId, Program};

/// The simplified and inlined functions, `None` for those no longer called, and the order
/// to generate them in (callees first).
pub(crate) struct Module {
    pub(crate) funs: Vec<Option<Fun>>,
    pub(crate) order: Vec<usize>,
    pub(crate) effects: Vec<Effects>,
    /// The functions of C that are called.
    pub(crate) imports: Vec<usize>,
}

/// The instructions of a program for which another thread is worth starting: a hundred times what that takes.
pub(crate) const ENOUGH: usize = 2_000;

/// Does `last` with each function of `module`, on as many threads as they are worth, and gives them in their order with what it gave.
pub(crate) fn each_of<T: Send>(
    module: &mut Module,
    workers: Workers,
    last: impl Fn(&mut Fun, &[Effects]) -> T + Sync,
) -> Result<Vec<(usize, Fun, T)>, BackendError> {
    let funs: Vec<(usize, Fun)> = module.order.iter().map(|&i| (i, module.funs[i].take().expect("reached functions are kept"))).collect();
    let workers = workers.for_work(funs.iter().map(|(_, f)| f.size()).sum(), ENOUGH);
    let effects = &module.effects;
    let done = workers::each(workers, funs, |(i, mut f)| {
        let t = last(&mut f, effects);
        (i, f, t)
    });
    done.ok_or_else(crate::panicked)
}

pub(crate) fn call_sites(f: &Fun, mut g: impl FnMut(u32)) {
    for b in &f.blocks {
        for i in &b.insts {
            if let Inst::Call { func, .. } = i {
                g(*func);
            }
        }
        if let Term::Tail { func, .. } = &b.term {
            g(*func);
        }
    }
}

/// `roots` are the functions called from outside the program: `main`, and the exports where
/// the target has them. With records, the function after those of the program is `run`, which
/// threads call.
pub(crate) fn middle(
    program: &Program,
    validated: &Validated,
    records: &Records,
    traits: &Traits,
    roots: &[u32],
    workers: Workers,
) -> Result<Module, BackendError> {
    let mut n = program.funcs.len();
    let mut roots = roots.to_vec();
    let mut funs = Vec::with_capacity(n + 1);
    let build = |i: usize| {
        let mut f = mir::build(program, &validated.layout, records, FuncId(i as u32), &program.funcs[i], traits.bounds_checks)?;
        fuse(&mut f);
        Ok(f)
    };
    let threads = workers.for_work(n, check::ENOUGH);
    for (i, f) in workers::each(threads, (0..n).collect(), build).ok_or_else(crate::panicked)?.into_iter().enumerate() {
        funs.push(Some(f.map_err(|e| in_func(program, i, e))?));
    }
    if !records.targets.is_empty() {
        funs.push(Some(mir::build_run(program, &validated.layout, records, mir::MAX_INSTS)?));
        roots.push(n as u32);
        n += 1;
    }
    // Functions of C, and those that it calls.
    let first_stub = n;
    if foreign::stubs(program) > 0 {
        funs.extend(program.imports.iter().enumerate().map(|(k, i)| Some(foreign::stand_in(k, i))));
        roots.extend(program.entries().map(|f| f.0).chain((n..funs.len()).map(|f| f as u32)));
        n = funs.len();
    }
    let mut calls = vec![0; n];
    let mut succ: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (i, f) in funs.iter().enumerate() {
        if let Some(f) = f {
            call_sites(f, |g| {
                calls[g as usize] += 1;
                succ[i].push(g);
            });
        }
    }
    for (k, import) in program.imports.iter().enumerate().take(n - first_stub) {
        succ[first_stub + k].extend(import.c.iter().flat_map(|c| c.entries()).map(|e| e.func.0));
    }
    let total: usize = funs.iter().flatten().map(Fun::size).sum();
    let mut recursive = vec![false; n];
    let comps = opt::sccs(&succ);
    for comp in &comps {
        let cyclic = comp.len() > 1 || succ[comp[0]].contains(&(comp[0] as u32));
        comp.iter().for_each(|f| recursive[*f] = cyclic);
    }
    // Nothing takes the place of a call of C.
    recursive[first_stub..].fill(true);
    let mut is_root = vec![false; n];
    roots.iter().for_each(|f| is_root[*f as usize] = true);
    let mut effects = vec![mopt::ANY_EFFECT; n];
    let mut apart = symbols::apart(program);
    apart.resize(n, false);
    let mut inl = Inliner {
        bodies: vec![None; n],
        sizes: vec![0; n],
        calls,
        recursive,
        apart,
        budget: [4 * total + 4_000, total + 4_000],
        small: traits.inline_small,
        in_loop: traits.inline_in_loop,
        roots: is_root,
    };
    let mut order: Vec<usize> = comps.into_iter().flatten().filter(|i| *i < first_stub).collect();
    let threads = workers.for_work(total, ENOUGH);
    simplify_all(&mut funs, &order, &mut effects, &mut inl, threads)?;
    let mut stubs = funs.split_off(first_stub);
    let (mut funs, apart) = (inl.bodies, inl.apart);
    if !traits.small {
        inline_in_cycles(&mut funs, &apart, &effects, total);
    }
    funs.truncate(first_stub);
    funs.append(&mut stubs);
    let called: Vec<u32> = roots.iter().copied().filter(|f| (*f as usize) < first_stub).collect();
    let reached = reached(&funs, &called);
    for (f, r) in funs.iter_mut().zip(&reached) {
        if !r {
            *f = None;
        }
    }
    thin::thin(&mut funs, &roots, &effects, threads)?;
    let mut kept = reached;
    if traits.merge {
        same::merge(&mut funs, &roots);
        kept = self::reached(&funs, &roots);
        // A call may lead to an equal function now that comes later.
        let mut succ = vec![Vec::new(); n];
        for (f, succ) in funs.iter().zip(&mut succ) {
            f.iter().for_each(|f| call_sites(f, |g| succ.push(g)));
        }
        order = opt::sccs(&succ).into_iter().flatten().filter(|i| *i < first_stub).collect();
    }
    // C calls some of them, and nothing is known about what it gives back.
    range::calls::find(&mut funs, &roots, &order, traits.untold);
    without_checks(&mut funs, &mut effects, traits, threads)?;
    funs[first_stub..].fill(None);
    let imports = (0..n - first_stub).filter(|k| kept[first_stub + k]).collect();
    Ok(Module { funs, order: order.into_iter().filter(|i| kept[*i]).collect(), effects, imports })
}

/// Simplifies the functions in this `order`, which has those that one calls before it where that is possible, and inlines into each what
/// it calls. `funs` keeps the others, and the bodies are in `inl`. What each does goes to `effects`.
///
/// What is inlined depends on what was before ([`Inliner::budget`]). So every function has three parts: what comes before its turn, its
/// turn, and what comes after that. The turns are taken in order.
fn simplify_all(
    funs: &mut [Option<Fun>],
    order: &[usize],
    effects: &mut [Effects],
    inl: &mut Inliner,
    threads: usize,
) -> Result<(), BackendError> {
    let mut place = vec![usize::MAX; effects.len()];
    order.iter().enumerate().for_each(|(k, i)| place[*i] = k);
    let taken: Vec<Fun> = order.iter().map(|i| funs[*i].take().expect("each function is in one component")).collect();
    let callees = |f: &Fun| {
        let mut all = Vec::new();
        call_sites(f, |g| all.push(place[g as usize]));
        all
    };
    let calls: Vec<Vec<usize>> = taken.iter().map(callees).collect();
    let results = Results::new(3 * order.len(), 0, |part| {
        let (k, step) = (part / 3, part % 3);
        // Those after it, and itself, are not waited for: nothing is known of them.
        let done = calls[k].iter().filter(|g| step == 0 && **g < k).map(|g| 3 * g + 2);
        let turn = if step == 1 { k.checked_sub(1).map(|b| 3 * b + 1) } else { None };
        done.chain(turn).chain(part.checked_sub(1).filter(|_| step > 0)).collect::<Vec<_>>()
    });
    let open: Vec<Mutex<Option<Fun>>> = taken.into_iter().map(|f| Mutex::new(Some(f))).collect();
    let shared = Mutex::new(inl);
    let known = &*effects;
    let part = |effects: &mut Vec<Effects>, part: usize, results: &Results<Effects>| {
        let (k, step) = (part / 3, part % 3);
        let i = order[k];
        let mut here = open[k].lock().ok()?;
        if step == 1 {
            if !calls[k].is_empty() {
                shared.lock().ok()?.inline(here.as_mut()?, i);
            }
            return Some(mopt::ANY_EFFECT);
        }
        let mut f = here.take()?;
        // Of those that it calls now. All that come before it are done: those that it called at first, and what came with one of them
        // was called by it. (One that is in a circle of calls is not inlined.)
        if !known_of_calls(&f, effects, known, |g| Some(place[g]).filter(|p| *p < k).map(|p| results.get(3 * p + 2))) {
            return None;
        }
        if step == 0 {
            if !calls[k].is_empty() {
                mopt::tidy(&mut f, effects);
            }
            *here = Some(f);
            return Some(mopt::ANY_EFFECT);
        }
        if !calls[k].is_empty() {
            fuse(&mut f);
        }
        mopt::simplify(&mut f, effects);
        mopt::renumber(&mut f);
        let its = mopt::summarize(&f, effects);
        let mut inl = shared.lock().ok()?;
        inl.sizes[i] = f.size();
        inl.bodies[i] = Some(f);
        Some(its)
    };
    let done = workers::run(threads, results, || known.to_vec(), part).all().ok_or_else(crate::panicked)?;
    done.chunks(3).zip(order).for_each(|(parts, i)| effects[*i] = parts[2]);
    Ok(())
}

/// Takes the checks out of all functions that cannot fail, and simplifies those again that had one. What such a function does is known
/// better then, for those with a higher number.
fn without_checks(funs: &mut [Option<Fun>], effects: &mut [Effects], traits: &Traits, threads: usize) -> Result<(), BackendError> {
    let all: Vec<Mutex<Option<Fun>>> = funs.iter_mut().map(|f| Mutex::new(f.take())).collect();
    let results = Results::new(all.len(), 0, |i| {
        let mut before = Vec::new();
        let f = all[i].lock().unwrap_or_else(PoisonError::into_inner);
        f.iter().for_each(|f| call_sites(f, |g| before.push(g as usize)));
        before
    });
    let known = &*effects;
    let part = |effects: &mut Vec<Effects>, i: usize, results: &Results<Effects>| {
        let mut f = all[i].lock().ok()?;
        let Some(f) = &mut *f else { return Some(known[i]) };
        let mut changed = range::drop_checks(f, false);
        mopt::check(f, "drop_checks");
        if !traits.small && range::room::run(f) {
            mopt::check(f, "room");
            changed = true;
        }
        // WebAssembly has no flag that says that a sum did not fit.
        if matches!(traits.has, Has::Wasm) && range::drop_checks(f, true) {
            mopt::check(f, "drop_checks for wasm");
            changed = true;
        }
        range::plain_lengths(f);
        if !changed {
            return Some(known[i]);
        }
        known_of_calls(f, effects, known, |g| (g < i).then(|| results.get(g))).then(|| {
            mopt::simplify(f, effects);
            mopt::summarize(f, effects)
        })
    };
    let done = workers::run(threads, results, || known.to_vec(), part).all().ok_or_else(crate::panicked)?;
    effects.copy_from_slice(&done);
    for (f, done) in funs.iter_mut().zip(all) {
        *f = done.into_inner().map_err(|_| crate::panicked())?;
    }
    Ok(())
}

/// Puts into `effects` what those do that `f` calls: what `before` has for one that is done first, else what is `known`. `false` when
/// one is missing.
fn known_of_calls<'a>(f: &Fun, effects: &mut [Effects], known: &[Effects], before: impl Fn(usize) -> Option<Option<&'a Effects>>) -> bool {
    let mut all = true;
    call_sites(f, |g| {
        let g = g as usize;
        let done = before(g);
        all &= !matches!(done, Some(None));
        effects[g] = done.flatten().copied().unwrap_or(known[g]);
    });
    all
}

/// What the roots call, themselves or through others.
fn reached(funs: &[Option<Fun>], roots: &[u32]) -> Vec<bool> {
    let mut reached = vec![false; funs.len()];
    let mut work = roots.to_vec();
    while let Some(f) = work.pop() {
        if !std::mem::replace(&mut reached[f as usize], true) {
            if let Some(f) = &funs[f as usize] {
                call_sites(f, |g| work.push(g));
            }
        }
    }
    reached
}

/// Inlines small functions into others with which they call each other, once: a loop inside
/// a recursive function is a function of its own in the IR, and most of its calls are to
/// one that only decides whether to call it back. The program grows by less than `room`
/// instructions.
fn inline_in_cycles(funs: &mut [Option<Fun>], apart: &[bool], effects: &[Effects], mut room: usize) {
    let small: Vec<Option<Fun>> = funs
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let f = f.as_ref().filter(|f| f.size() <= mopt::INLINE_SMALL && !apart[i])?;
            let mut own = false;
            call_sites(f, |g| own |= g as usize == i);
            (!own).then(|| f.clone())
        })
        .collect();
    for (i, f) in funs.iter_mut().enumerate() {
        let Some(f) = f else { continue };
        let mut changed = false;
        for b in 0..f.blocks.len() {
            // Splicing leaves what is behind the call to a new block, which is not looked at.
            let call = f.blocks[b].insts.iter().enumerate().find_map(|(k, x)| match x {
                Inst::Call { func, .. } if *func as usize != i => Some((k, small[*func as usize].as_ref()?)),
                _ => None,
            });
            let Some((k, callee)) = call else { continue };
            if callee.size() >= room {
                continue;
            }
            room -= callee.size();
            mopt::splice(f, b as mir::B, k, callee);
            changed = true;
        }
        if changed {
            fuse(f);
            mopt::simplify(f, effects);
        }
    }
}

pub(crate) fn in_func(program: &Program, i: usize, e: BackendError) -> BackendError {
    let name = program.funcs.get(i).map_or("run", |f| &f.name);
    BackendError { kind: e.kind, message: format!("function {} ({}): {}", i, name, e.message) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_ir::{Expr, Func, LocalId, PrimOp, Ty};

    const TARGETS: [Traits; 5] = [Traits::x86(false, 6), Traits::x86(true, 6), Traits::arm64(false), Traits::arm64(true), Traits::wasm()];

    fn local(n: u32) -> Expr {
        Expr::Local(LocalId(n))
    }

    fn prim(op: PrimOp, a: Expr, b: Expr) -> Expr {
        Expr::Prim { op, args: vec![a, b] }
    }

    fn call(f: u32, args: Vec<Expr>) -> Expr {
        Expr::Call { func: FuncId(f), args }
    }

    fn if_(cond: Expr, then: Expr, els: Expr) -> Expr {
        Expr::If { cond: Box::new(cond), then: Box::new(then), els: Box::new(els), result: Ty::I64 }
    }

    fn func(name: &str, params: usize, body: Expr) -> Func {
        Func { name: name.into(), params: params as u32, locals: vec![Ty::I64; params], ret: Ty::I64, body }
    }

    /// A tree walked by a function whose loop over the children is a function of its own:
    /// `walk(n, k) = if n < 1 { k } else { each(n, k, 0, 0) }` and
    /// `each(n, k, i, sum) = if i < n { each(n, k, i + 1, sum + walk(n - 1, k)) } else { sum }`.
    /// On every target one call leads from a node to its child, and `k`, which `main` gives
    /// as a constant, is not passed.
    #[test]
    fn a_recursive_function_with_a_loop_makes_one_call_for_each_step_down() {
        let walk = if_(prim(PrimOp::Lt, local(0), Expr::Int(1)), local(1), call(1, vec![local(0), local(1), Expr::Int(0), Expr::Int(0)]));
        let below = call(0, vec![prim(PrimOp::Sub, local(0), Expr::Int(1)), local(1)]);
        let next = vec![local(0), local(1), prim(PrimOp::Add, local(2), Expr::Int(1)), prim(PrimOp::Add, local(3), below)];
        let each = if_(prim(PrimOp::Lt, local(2), local(0)), call(1, next), local(3));
        // The optimiser does not know this number.
        let start = Expr::Prim { op: PrimOp::MemSize, args: vec![] };
        let main = call(0, vec![start, Expr::Int(5)]);
        let program = Program {
            types: vec![],
            funcs: vec![func("walk", 2, walk), func("each", 4, each), func("main", 0, main)],
            main: FuncId(2),
            imports: vec![],
            exports: vec![],
            data: vec![],
        };
        let validated = crate::check::validate(&program).unwrap();
        for traits in TARGETS {
            let records = Records::new(&program, &validated.layout);
            let module = middle(&program, &validated, &records, &traits, &[2], Workers::default()).unwrap();
            let mut recursive = 0;
            for (i, f) in module.funs.iter().enumerate().filter(|f| f.0 != 2) {
                let Some(f) = f else { continue };
                recursive += 1;
                assert!(f.params.len() < 4, "{} parameters with {traits:?}", f.params.len());
                call_sites(f, |g| assert_eq!(g as usize, i, "a second call for a step down with {traits:?}"));
            }
            assert_eq!(recursive, 1, "{traits:?}");
        }
    }

    /// `f0(x) = x * 3 + 1` and `f(x) = g(x) + g(x + i)` for each further `f` and the one `g` before
    /// it. Splicing takes over the numbers of all values of the callee, so without
    /// `renumber` they would double with each level, and with them the time and memory of
    /// everything after it.
    #[test]
    fn the_numbers_of_values_do_not_double_with_each_level_of_calls() {
        const LEVELS: u32 = 18;
        let mut funcs = vec![func("f0", 1, prim(PrimOp::Add, prim(PrimOp::Mul, local(0), Expr::Int(3)), Expr::Int(1)))];
        for i in 1..=LEVELS {
            let second = call(i - 1, vec![prim(PrimOp::Add, local(0), Expr::Int(i64::from(i)))]);
            funcs.push(func("f", 1, prim(PrimOp::Add, call(i - 1, vec![local(0)]), second)));
        }
        let start = Expr::Prim { op: PrimOp::MemSize, args: vec![] };
        funcs.push(func("main", 0, call(LEVELS, vec![start])));
        let main = LEVELS + 1;
        let program = Program { types: vec![], funcs, main: FuncId(main), imports: vec![], exports: vec![], data: vec![] };
        let validated = crate::check::validate(&program).unwrap();
        for traits in TARGETS {
            let records = Records::new(&program, &validated.layout);
            let module = middle(&program, &validated, &records, &traits, &[main], Workers::default()).unwrap();
            for (i, f) in module.funs.iter().enumerate().filter_map(|(i, f)| Some((i, f.as_ref()?))) {
                assert!((f.nv as usize) < 8 * f.size() + 100, "{i}: {} values for {} instructions", f.nv, f.size());
            }
        }
    }
}
