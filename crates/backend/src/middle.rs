//! The part of the optimising pipeline that both targets share: from the IR to simplified
//! control-flow graphs with calls inlined, of the functions that are still reached. What
//! comes after it (`mopt::finish` and code generation) takes one function at a time.

use crate::check::Validated;
use crate::mir::{self, Fun, Inst, Term};
use crate::mopt::{self, Effects, Inliner, Traits};
use crate::simd::lanewise::{fuse, Has};
use crate::x86par::Records;
use crate::{foreign, opt, range, same, symbols, thin, BackendError};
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
    funs.iter_mut().flatten().for_each(fuse);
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
    for &i in &order {
        let mut f = funs[i].take().expect("each function is in one component");
        let mut calls = false;
        call_sites(&f, |_| calls = true);
        if calls {
            mopt::tidy(&mut f, &effects);
            inl.inline(&mut f, i);
            fuse(&mut f);
        }
        mopt::simplify(&mut f, &effects);
        mopt::renumber(&mut f);
        effects[i] = mopt::summarize(&f, &effects);
        inl.sizes[i] = f.size();
        inl.bodies[i] = Some(f);
    }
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
    thin::thin(&mut funs, &roots, &effects);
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
    range::calls::find(&mut funs, &roots, &order);
    for (f, i) in funs.iter_mut().zip(0..) {
        let Some(f) = f else { continue };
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
        if changed {
            mopt::simplify(f, &effects);
            effects[i] = mopt::summarize(f, &effects);
        }
    }
    funs[first_stub..].fill(None);
    let imports = (0..n - first_stub).filter(|k| kept[first_stub + k]).collect();
    Ok(Module { funs, order: order.into_iter().filter(|i| kept[*i]).collect(), effects, imports })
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
            let module = middle(&program, &validated, &records, &traits, &[2]).unwrap();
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
            let module = middle(&program, &validated, &records, &traits, &[main]).unwrap();
            for (i, f) in module.funs.iter().enumerate().filter_map(|(i, f)| Some((i, f.as_ref()?))) {
                assert!((f.nv as usize) < 8 * f.size() + 100, "{i}: {} values for {} instructions", f.nv, f.size());
            }
        }
    }
}
