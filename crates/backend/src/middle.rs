//! The part of the optimising pipeline that both targets share: from the IR to simplified
//! control-flow graphs with calls inlined, of the functions that are still reached. What
//! comes after it (`mopt::finish` and code generation) takes one function at a time.

use crate::check::Validated;
use crate::mir::{self, Fun, Inst, Term};
use crate::mopt::{self, Effects, Inliner, Traits};
use crate::x86par::Records;
use crate::{opt, thin, BackendError};
use vow_ir::{FuncId, Program};

/// The simplified and inlined functions, `None` for those no longer called, and the order
/// to generate them in (callees first).
pub(crate) struct Module {
    pub(crate) funs: Vec<Option<Fun>>,
    pub(crate) order: Vec<usize>,
    pub(crate) effects: Vec<Effects>,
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
) -> Result<Module, BackendError> {
    let mut n = program.funcs.len();
    let mut roots = roots.to_vec();
    let mut funs = Vec::with_capacity(n + 1);
    for (i, func) in program.funcs.iter().enumerate() {
        let f = mir::build(program, &validated.layout, records, FuncId(i as u32), func, traits.bounds_checks)
            .map_err(|e| in_func(program, i, e))?;
        funs.push(Some(f));
    }
    if !records.targets.is_empty() {
        funs.push(Some(mir::build_run(program, &validated.layout, records)?));
        roots.push(n as u32);
        n += 1;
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
    let total: usize = funs.iter().flatten().map(Fun::size).sum();
    let mut recursive = vec![false; n];
    let comps = opt::sccs(&succ);
    for comp in &comps {
        let cyclic = comp.len() > 1 || succ[comp[0]].contains(&(comp[0] as u32));
        comp.iter().for_each(|f| recursive[*f] = cyclic);
    }
    let mut is_root = vec![false; n];
    roots.iter().for_each(|f| is_root[*f as usize] = true);
    let mut effects = vec![mopt::ANY_EFFECT; n];
    let mut inl = Inliner {
        bodies: vec![None; n],
        sizes: vec![0; n],
        calls,
        recursive,
        budget: [4 * total + 4_000, total + 4_000],
        in_loop: traits.inline_in_loop,
        roots: is_root,
    };
    let order: Vec<usize> = comps.into_iter().flatten().collect();
    for &i in &order {
        let mut f = funs[i].take().expect("each function is in one component");
        let mut calls = false;
        call_sites(&f, |_| calls = true);
        if calls {
            mopt::tidy(&mut f, &effects);
            inl.inline(&mut f, i);
        }
        mopt::simplify(&mut f, &effects);
        effects[i] = mopt::summarize(&f, &effects);
        inl.sizes[i] = f.size();
        inl.bodies[i] = Some(f);
    }
    let mut funs = inl.bodies;
    if traits.thin_calls {
        inline_in_cycles(&mut funs, &effects, total);
    }
    let reached = reached(&funs, &roots);
    for (f, r) in funs.iter_mut().zip(&reached) {
        if !r {
            *f = None;
        }
    }
    if traits.thin_calls {
        thin::thin(&mut funs, &roots, &effects);
    }
    Ok(Module { funs, order: order.into_iter().filter(|i| reached[*i]).collect(), effects })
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
fn inline_in_cycles(funs: &mut [Option<Fun>], effects: &[Effects], mut room: usize) {
    let small: Vec<Option<Fun>> = funs
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let f = f.as_ref().filter(|f| f.size() <= mopt::INLINE_SMALL)?;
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
            mopt::simplify(f, effects);
        }
    }
}

pub(crate) fn in_func(program: &Program, i: usize, e: BackendError) -> BackendError {
    let name = program.funcs.get(i).map_or("run", |f| &f.name);
    BackendError { kind: e.kind, message: format!("function {} ({}): {}", i, name, e.message) }
}
