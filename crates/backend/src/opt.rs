//! IR-to-IR optimisation, used by both emitters when `Options::optimize` is set.
//!
//! Every pass preserves the semantics in `vow-ir` exactly: the same output, results and
//! aborts, in the same order, and the same termination. The passes:
//!
//! - [`fold_constants`]: arithmetic and comparisons on constants (wrapping, with the IR's
//!   `Div`/`Rem` rules for `MIN / -1`; a zero divisor is never folded), and identities
//!   such as `x + 0`, `x * 1`, `x / -1 = 0 - x`, `x - x` for a local `x`. Floats are folded
//!   as `float.rs` computes them, which is what every target gives, and only the identities
//!   that hold for every value are used ([`fold_float`]): nothing is reassociated.
//! - [`propagate`]: a `let` whose value is a constant or a local is substituted into its
//!   body (constant and copy propagation). The binding itself is left for `remove_dead`.
//! - [`resolve_branches`]: `If` on a constant, and `Match` on a constructor expression or on
//!   a local bound to a constructor of constants and locals, become the chosen branch.
//!   A `Match` on a constructor expression keeps its arguments' evaluation (as `let`s).
//! - [`remove_dead`]: a `let` whose local is unused and whose value is *removable* is
//!   dropped, and `let x = v; x` becomes `v`. Removable means effect free and certainly
//!   terminating: no output, store, growth, abort or import, and calls only to functions
//!   that are removable themselves and not recursive (no cycle in their call graph). Loads
//!   and `MemSize` are removable (they only read); divisions are, as the divisor is never
//!   zero.
//! - [`sink_calls`]: `if c { f(a..) } else { f(b..) }` becomes `f(.., if c { a_i } else
//!   { b_i }, ..)` for the arguments that differ, which must all be *speculable* (cheap,
//!   pure and unable to trap, see [`speculable`]); `c` is bound to a local first unless
//!   only one argument differs and the ones before it are speculable. Effects keep their
//!   order (each argument is still evaluated once, after `c`), and a self tail call stays
//!   a self tail call. The x86 backend turns the resulting `If`s into conditional moves.
//! - [`inline`]: calls to non-recursive functions that are small, or called from exactly
//!   one place, are replaced by `let`s of the arguments (in order) followed by a renamed
//!   copy of the body. Growth is bounded per caller (nodes, locals, slots, nesting). A
//!   function in a call cycle is never inlined, so a self tail call always stays a self
//!   tail call of the function it belongs to.
//! - [`remove_unreachable`]: functions not reachable from `main` and the exports are
//!   dropped and the rest renumbered.
//! - [`compact_locals`]: locals no binder assigns any more are dropped and the rest
//!   renumbered (the IR requires every local to be assigned).
//!
//! Nothing is ever moved across an effect: no pass reorders evaluation, and the only code
//! removed is removable code. Loads are never moved at all.
//!
//! The passes recurse over expressions; programs larger than `MAX_FUNC_NODES` per
//! function or `MAX_TOTAL_NODES` in all are left unoptimised, which bounds both the
//! recursion depth and the compile time.

use crate::float;
use crate::layout::Layout;
use crate::limits::MAX_NESTING;
use crate::{BackendError, Workers};
use vow_core::workers;
use vow_ir::{Expr, Func, FuncId, LocalId, MatchArm, ParCall, PrimOp, Program, Simd, SimdOp, Ty};

const MAX_FUNC_NODES: usize = 50_000;
const MAX_TOTAL_NODES: usize = 2_000_000;
const MAX_ROUNDS: usize = 6;
/// Functions of at most this many nodes are inlined at every call site.
pub(crate) const INLINE_SMALL: usize = 40;
/// The same for Wasm, where the size of the code counts: `mopt.rs` inlines, too, and looks at
/// what is left of a function once it is optimised, and at where it is called.
pub(crate) const INLINE_SMALL_WASM: usize = 10;
/// And for `Options::small`.
pub(crate) const INLINE_SMALLEST: usize = 3;
/// A function called from one place is inlined if it has at most this many nodes.
const INLINE_ONCE: usize = 5_000;
/// Inlining stops growing a caller past these.
const MAX_CALLER_NODES: usize = 20_000;
const MAX_CALLER_LOCALS: usize = 2_000;
const MAX_CALLER_SLOTS: u64 = 3_000;
/// Inlining may grow the whole program to at most 3/2 of its size plus this many nodes
/// (inlining a function called once does not count: its original is removed).
const GROWTH_SLACK: usize = 2_000;

/// The optimised program, and for each of its functions which one of `program` it was; or `None` if it is too large to
/// optimise. The result still has to be validated by the caller.
pub(crate) fn optimize(
    program: &Program,
    layout: &Layout,
    small: usize,
    workers: Workers,
) -> Result<Option<(Program, Vec<u32>)>, BackendError> {
    let mut total = 0usize;
    for f in &program.funcs {
        let n = size(&f.body);
        if n > MAX_FUNC_NODES {
            return Ok(None);
        }
        total += n;
    }
    if total > MAX_TOTAL_NODES {
        return Ok(None);
    }
    let threads = |funcs: usize| workers.for_work(funcs, crate::check::ENOUGH);
    let mut p = program.clone();
    let mut origin: Vec<u32> = (0..p.funcs.len() as u32).collect();
    let mut budget = total / 2 + GROWTH_SLACK;
    // Functions whose body changed since they were last simplified.
    let mut dirty = vec![true; p.funcs.len()];
    // Parameter types; inlining and removal keep them, renumbering reorders them.
    let params = |p: &Program| p.funcs.iter().map(|f| f.locals[..f.params as usize].to_vec()).collect::<Vec<_>>();
    for _ in 0..MAX_ROUNDS {
        let sigs = params(&p);
        let info = Info::new(&p);
        let mut changed = false;
        let those: Vec<&mut Func> = p.funcs.iter_mut().zip(&dirty).filter(|(_, d)| **d).map(|(f, _)| f).collect();
        let each = workers::each(threads(those.len()), those, |f| simplify(f, &info.pure, &sigs)).ok_or_else(crate::panicked)?;
        changed |= each.contains(&true);
        // Simplifying only removes code: the facts stay true (and conservative) for
        // inlining.
        dirty = inline(&mut p, &info, layout, small, &mut budget);
        changed |= dirty.contains(&true);
        if let Some(kept) = remove_unreachable(&mut p) {
            dirty = dirty.into_iter().zip(&kept).filter(|(_, k)| **k).map(|(d, _)| d).collect();
            origin = origin.into_iter().zip(&kept).filter(|(_, k)| **k).map(|(f, _)| f).collect();
            changed = true;
        }
        if !changed {
            break;
        }
    }
    let info = Info::new(&p);
    let sigs = params(&p);
    let last = |(func, d): (&mut Func, &bool)| {
        if *d {
            simplify(func, &info.pure, &sigs);
        }
        compact_locals(func);
    };
    workers::each(threads(p.funcs.len()), p.funcs.iter_mut().zip(&dirty).collect(), last).ok_or_else(crate::panicked)?;
    Ok(Some((p, origin)))
}

/// The intraprocedural passes, to a fixed point (bounded).
pub(crate) fn simplify(func: &mut Func, pure: &[bool], params: &[Vec<Ty>]) -> bool {
    let mut changed = false;
    for _ in 0..MAX_ROUNDS {
        let mut c = fold_constants(&mut func.body);
        c |= sink_calls(func, params);
        c |= propagate(func);
        c |= resolve_branches(func);
        c |= remove_dead(func, pure);
        changed |= c;
        if !c {
            break;
        }
    }
    changed
}

// ---------------------------------------------------------------------------------------
// Traversal helpers

fn for_each_child<'e>(e: &'e Expr, mut f: impl FnMut(&'e Expr)) {
    match e {
        Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
        Expr::Let { val, body, .. } => {
            f(val);
            f(body);
        }
        Expr::Call { args, .. }
        | Expr::CallImport { args, .. }
        | Expr::Prim { args, .. }
        | Expr::Ctor { args, .. }
        | Expr::Spawn { args, .. } => args.iter().for_each(f),
        Expr::Par { calls, body } => {
            calls.iter().flat_map(|c| &c.args).for_each(&mut f);
            f(body);
        }
        Expr::If { cond, then, els, .. } => {
            f(cond);
            f(then);
            f(els);
        }
        Expr::Match { scrut, arms, .. } => {
            f(scrut);
            arms.iter().for_each(|a| f(&a.body));
        }
    }
}

pub(crate) fn for_each_child_mut(e: &mut Expr, mut f: impl FnMut(&mut Expr)) {
    match e {
        Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
        Expr::Let { val, body, .. } => {
            f(val);
            f(body);
        }
        Expr::Call { args, .. }
        | Expr::CallImport { args, .. }
        | Expr::Prim { args, .. }
        | Expr::Ctor { args, .. }
        | Expr::Spawn { args, .. } => args.iter_mut().for_each(f),
        Expr::Par { calls, body } => {
            calls.iter_mut().flat_map(|c| &mut c.args).for_each(&mut f);
            f(body);
        }
        Expr::If { cond, then, els, .. } => {
            f(cond);
            f(then);
            f(els);
        }
        Expr::Match { scrut, arms, .. } => {
            f(scrut);
            arms.iter_mut().for_each(|a| f(&mut a.body));
        }
    }
}

/// The number of nodes, without recursion.
pub(crate) fn size(e: &Expr) -> usize {
    let mut n = 0;
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        n += 1;
        for_each_child(e, |c| stack.push(c));
    }
    n
}

fn take(e: &mut Expr) -> Expr {
    std::mem::replace(e, Expr::Unit)
}

fn is_atom(e: &Expr) -> bool {
    matches!(e, Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_))
}

/// `let b0 = v0; ...; body`
fn lets(bindings: Vec<(LocalId, Expr)>, body: Expr) -> Expr {
    bindings.into_iter().rev().fold(body, |body, (local, val)| Expr::Let { local, val: Box::new(val), body: Box::new(body) })
}

pub(crate) fn callees(e: &Expr, out: &mut Vec<u32>) {
    match e {
        Expr::Call { func, .. } | Expr::Spawn { func, .. } => out.push(func.0),
        Expr::Par { calls, .. } => out.extend(calls.iter().map(|c| c.func.0)),
        _ => {}
    }
    for_each_child(e, |c| callees(c, out));
}

/// Whether `op` has an effect: output, a store, growth, an abort, even one that may not happen, or anything outside.
fn effectful(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::PrintI64
            | PrimOp::PrintBytes
            | PrimOp::Store64
            | PrimOp::Store8
            | PrimOp::Fill64
            | PrimOp::MemGrow
            | PrimOp::Abort
            | PrimOp::AddOrStop
            | PrimOp::SubOrStop
            | PrimOp::MulOrStop
            | PrimOp::FStore
            | PrimOp::Sys(_)
            | PrimOp::Lock
            | PrimOp::Unlock
            | PrimOp::Wait
            | PrimOp::Wake
            | PrimOp::SetOwn
            | PrimOp::Store16
            | PrimOp::Store32
            | PrimOp::FStore32
            | PrimOp::StoreWord
            | PrimOp::Simd(Simd { op: SimdOp::Store, .. })
    )
}

// ---------------------------------------------------------------------------------------
// Interprocedural facts

pub(crate) struct Info {
    /// Calls to the function are removable: it is effect free and terminates.
    pub(crate) pure: Vec<bool>,
    /// In a cycle of the call graph (self calls included).
    pub(crate) recursive: Vec<bool>,
    size: Vec<usize>,
    nest: Vec<usize>,
    /// Call sites, in all functions.
    calls: Vec<usize>,
}

/// What one walk over a function body finds.
#[derive(Default)]
struct Summary {
    size: usize,
    callees: Vec<u32>,
    /// An effectful primitive or a host call (calls not counted).
    effect: bool,
}

/// Fills `s` and returns the nesting depth of `e`.
fn summarize(e: &Expr, s: &mut Summary) -> usize {
    s.size += 1;
    match e {
        Expr::Call { func, .. } => s.callees.push(func.0),
        Expr::Prim { op, .. } if effectful(*op) => s.effect = true,
        Expr::CallImport { .. } => s.effect = true,
        // These calls are made where they stand: they are never inlined, nor left out.
        Expr::Par { .. } | Expr::Spawn { .. } => {
            match e {
                Expr::Par { calls, .. } => s.callees.extend(calls.iter().map(|c| c.func.0)),
                Expr::Spawn { func, .. } => s.callees.push(func.0),
                _ => {}
            }
            s.effect = true;
        }
        _ => {}
    }
    match e {
        Expr::Let { val, body, .. } => (summarize(val, s) + 1).max(summarize(body, s)),
        Expr::Par { calls, body } => {
            let args = calls.iter().flat_map(|c| &c.args).map(|a| summarize(a, s) + 1).max();
            args.unwrap_or(0).max(summarize(body, s))
        }
        _ => {
            let mut m = None;
            for_each_child(e, |c| m = Some(m.unwrap_or(0).max(summarize(c, s))));
            m.map_or(0, |m| m + 1)
        }
    }
}

impl Info {
    pub(crate) fn new(p: &Program) -> Info {
        let n = p.funcs.len();
        let (mut size, mut nest, mut succ, mut effect) =
            (Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n));
        for f in &p.funcs {
            let mut s = Summary::default();
            nest.push(summarize(&f.body, &mut s));
            size.push(s.size);
            succ.push(s.callees);
            effect.push(s.effect);
        }
        let mut calls = vec![0usize; n];
        for s in &succ {
            for &c in s {
                calls[c as usize] += 1;
            }
        }
        let comps = sccs(&succ);
        let mut recursive = vec![false; n];
        let mut pure = vec![false; n];
        // Components come callees first.
        for comp in &comps {
            let cyclic = comp.len() > 1 || succ[comp[0]].contains(&(comp[0] as u32));
            for &f in comp {
                recursive[f] = cyclic;
            }
            if !cyclic {
                let f = comp[0];
                pure[f] = !effect[f] && succ[f].iter().all(|&c| pure[c as usize]);
            }
        }
        Info { pure, recursive, size, nest, calls }
    }
}

/// Strongly connected components (Tarjan, iterative), callees before callers.
pub(crate) fn sccs(succ: &[Vec<u32>]) -> Vec<Vec<usize>> {
    let n = succ.len();
    let (mut index, mut low) = (vec![usize::MAX; n], vec![0usize; n]);
    let mut on_stack = vec![false; n];
    let (mut stack, mut comps, mut next) = (Vec::new(), Vec::new(), 0usize);
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        let mut walk: Vec<(usize, usize)> = vec![(root, 0)];
        while let Some(&(v, i)) = walk.last() {
            if i < succ[v].len() {
                walk.last_mut().expect("non-empty").1 += 1;
                let w = succ[v][i] as usize;
                if index[w] == usize::MAX {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    walk.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                walk.pop();
                if let Some(&(u, _)) = walk.last() {
                    low[u] = low[u].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    comps.push(comp);
                }
            }
        }
    }
    comps
}

// ---------------------------------------------------------------------------------------
// Constant folding

pub(crate) fn fold_constants(e: &mut Expr) -> bool {
    let mut changed = false;
    for_each_child_mut(e, |c| changed |= fold_constants(c));
    if let Expr::Prim { op, args } = e {
        if let Some(r) = fold_prim(*op, args).or_else(|| fold_float(*op, args)).or_else(|| fold_or_stop(*op, args)) {
            *e = r;
            changed = true;
        }
    }
    changed
}

fn fold_prim(op: PrimOp, args: &mut [Expr]) -> Option<Expr> {
    use Expr::{Bool, Int};
    if args.len() != 2 {
        return None;
    }
    let int = |e: &Expr| if let Int(n) = e { Some(*n) } else { None };
    let (a, b) = (int(&args[0]), int(&args[1]));
    let same_local = matches!((&args[0], &args[1]), (Expr::Local(x), Expr::Local(y)) if x == y);
    let atom0 = matches!(args[0], Expr::Local(_) | Int(_));
    let atom1 = matches!(args[1], Expr::Local(_) | Int(_));
    Some(match (op, a, b) {
        (PrimOp::Add, Some(x), Some(y)) => Int(x.wrapping_add(y)),
        (PrimOp::Sub, Some(x), Some(y)) => Int(x.wrapping_sub(y)),
        (PrimOp::Mul, Some(x), Some(y)) => Int(x.wrapping_mul(y)),
        (PrimOp::Div, Some(x), Some(y)) if y != 0 => Int(x.wrapping_div(y)),
        (PrimOp::Rem, Some(x), Some(y)) if y != 0 => Int(x.wrapping_rem(y)),
        (PrimOp::And, Some(x), Some(y)) => Int(x & y),
        (PrimOp::Or, Some(x), Some(y)) => Int(x | y),
        (PrimOp::Xor, Some(x), Some(y)) => Int(x ^ y),
        // The count is taken modulo 64.
        (PrimOp::Shl, Some(x), Some(y)) => Int(x.wrapping_shl(y as u32)),
        (PrimOp::ShrU, Some(x), Some(y)) => Int((x as u64).wrapping_shr(y as u32) as i64),
        (PrimOp::ShrS, Some(x), Some(y)) => Int(x.wrapping_shr(y as u32)),
        (PrimOp::Shl | PrimOp::ShrU | PrimOp::ShrS, _, Some(y)) if y & 63 == 0 => take(&mut args[0]),
        (PrimOp::And, _, Some(-1)) | (PrimOp::Or | PrimOp::Xor, _, Some(0)) => take(&mut args[0]),
        (PrimOp::And, Some(-1), _) | (PrimOp::Or | PrimOp::Xor, Some(0), _) => take(&mut args[1]),
        (PrimOp::And, _, Some(0)) if atom0 => Int(0),
        (PrimOp::And, Some(0), _) if atom1 => Int(0),
        (PrimOp::Or, _, Some(-1)) if atom0 => Int(-1),
        (PrimOp::Or, Some(-1), _) if atom1 => Int(-1),
        (PrimOp::Shl | PrimOp::ShrU | PrimOp::ShrS, Some(0), _) if atom1 => Int(0),
        (PrimOp::And | PrimOp::Or, ..) if same_local => take(&mut args[0]),
        (PrimOp::Xor, ..) if same_local => Int(0),
        (PrimOp::Eq, Some(x), Some(y)) => Bool(x == y),
        (PrimOp::Lt, Some(x), Some(y)) => Bool(x < y),
        (PrimOp::Le, Some(x), Some(y)) => Bool(x <= y),
        (PrimOp::Add | PrimOp::Sub, _, Some(0)) | (PrimOp::Mul | PrimOp::Div, _, Some(1)) => take(&mut args[0]),
        (PrimOp::Add, Some(0), _) | (PrimOp::Mul, Some(1), _) => take(&mut args[1]),
        (PrimOp::Mul, _, Some(0)) if atom0 => Int(0),
        (PrimOp::Mul, Some(0), _) if atom1 => Int(0),
        (PrimOp::Rem, _, Some(1 | -1)) if atom0 => Int(0),
        // Wrapping negation, which is also what `MIN / -1` must give.
        (PrimOp::Div, _, Some(-1)) => Expr::Prim { op: PrimOp::Sub, args: vec![Int(0), take(&mut args[0])] },
        (PrimOp::Sub, ..) if same_local => Int(0),
        (PrimOp::Eq | PrimOp::Le, ..) if same_local => Bool(true),
        (PrimOp::Lt, ..) if same_local => Bool(false),
        _ => return None,
    })
}

/// Sums that certainly fit. One that certainly does not stays, to end the program when it is its turn.
fn fold_or_stop(op: PrimOp, args: &mut [Expr]) -> Option<Expr> {
    let exact = match op {
        PrimOp::AddOrStop => i64::checked_add,
        PrimOp::SubOrStop => i64::checked_sub,
        PrimOp::MulOrStop => i64::checked_mul,
        _ => return None,
    };
    match (&args[0], &args[1]) {
        (Expr::Int(x), Expr::Int(y)) => exact(*x, *y).map(Expr::Int),
        (_, Expr::Int(0)) if op != PrimOp::MulOrStop => Some(take(&mut args[0])),
        (Expr::Int(0), _) if op == PrimOp::AddOrStop => Some(take(&mut args[1])),
        (_, Expr::Int(1)) if op == PrimOp::MulOrStop => Some(take(&mut args[0])),
        (Expr::Int(1), _) if op == PrimOp::MulOrStop => Some(take(&mut args[1])),
        _ => None,
    }
}

/// Folding of the primitives on floats. The identities hold bit for bit for every number,
/// and give a NaN for a NaN: `x * 1`, `x / 1`, `x - 0.0` and `x + -0.0` are `x` (`x + 0.0`
/// is not: it turns `-0.0` into `0.0`).
fn fold_float(op: PrimOp, args: &mut [Expr]) -> Option<Expr> {
    use Expr::{Bool, Int, F64};
    const ONE: u64 = 0x3ff0_0000_0000_0000;
    const MINUS_ONE: u64 = 0xbff0_0000_0000_0000;
    const MINUS_ZERO: u64 = 1 << 63;
    let bits = |e: &Expr| if let F64(b) = e { Some(*b) } else { None };
    match args {
        [a] => Some(match (op, bits(a), &*a) {
            (PrimOp::FFromI64, _, Int(n)) => F64(float::from_i64(*n)),
            (PrimOp::FFromBits, _, Int(n)) => F64(float::bits(f64::from_bits(*n as u64))),
            (PrimOp::FToI64, Some(x), _) => Int(float::to_i64(x)),
            // The bits of a constant are canonical.
            (PrimOp::FToBits, Some(x), _) => Int(x as i64),
            (_, Some(x), _) => F64(float::unary(op, x)?),
            // The bits a program sees of the float with bits `n` are `n`, unless that is a
            // NaN, so `to_bits(from_bits(n))` stays; the other way round is the identity.
            (PrimOp::FFromBits, None, Expr::Prim { op: PrimOp::FToBits, .. }) => {
                let Expr::Prim { args, .. } = a else { return None };
                take(&mut args[0])
            }
            _ => return None,
        }),
        [a, b] => {
            if let (Some(x), Some(y)) = (bits(a), bits(b)) {
                return float::binary(op, x, y).map(F64).or_else(|| float::compare(op, x, y).map(Bool));
            }
            Some(match (op, bits(a), bits(b)) {
                (PrimOp::FMul | PrimOp::FDiv, _, Some(ONE)) | (PrimOp::FSub, _, Some(0)) | (PrimOp::FAdd, _, Some(MINUS_ZERO)) => take(a),
                (PrimOp::FMul, Some(ONE), _) | (PrimOp::FAdd, Some(MINUS_ZERO), _) => take(b),
                (PrimOp::FMul | PrimOp::FDiv, _, Some(MINUS_ONE)) => Expr::Prim { op: PrimOp::FNeg, args: vec![take(a)] },
                (PrimOp::FMul, Some(MINUS_ONE), _) | (PrimOp::FSub, Some(MINUS_ZERO), _) => {
                    Expr::Prim { op: PrimOp::FNeg, args: vec![take(b)] }
                }
                _ => return None,
            })
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------
// Constant and copy propagation

pub(crate) fn propagate(func: &mut Func) -> bool {
    let mut env: Vec<Option<Expr>> = vec![None; func.locals.len()];
    prop(&mut func.body, &mut env)
}

fn prop(e: &mut Expr, env: &mut [Option<Expr>]) -> bool {
    match e {
        Expr::Local(l) => match &env[l.0 as usize] {
            Some(a) => {
                *e = a.clone();
                true
            }
            None => false,
        },
        Expr::Let { local, val, body } => {
            let mut changed = prop(val, env);
            if is_atom(val) {
                // Each local has one binder, so the entry never needs removing: no use of
                // `local` exists outside this body.
                env[local.0 as usize] = Some((**val).clone());
            }
            changed |= prop(body, env);
            changed
        }
        _ => {
            let mut changed = false;
            for_each_child_mut(e, |c| changed |= prop(c, env));
            changed
        }
    }
}

// ---------------------------------------------------------------------------------------
// Known branches

pub(crate) fn resolve_branches(func: &mut Func) -> bool {
    let mut known: Vec<Option<(u32, Vec<Expr>)>> = vec![None; func.locals.len()];
    resolve(&mut func.body, &mut known)
}

fn resolve(e: &mut Expr, known: &mut [Option<(u32, Vec<Expr>)>]) -> bool {
    let mut changed = false;
    loop {
        match e {
            Expr::If { cond, then, els, .. } => {
                changed |= resolve(cond, known);
                if let Expr::Bool(b) = **cond {
                    *e = take(if b { then } else { els });
                    changed = true;
                    continue;
                }
                changed |= resolve(then, known);
                changed |= resolve(els, known);
                return changed;
            }
            Expr::Match { scrut, arms, .. } => {
                changed |= resolve(scrut, known);
                let pick = match &mut **scrut {
                    // The arguments are evaluated, in order, as `let`s of the binders.
                    Expr::Ctor { ctor, args, .. } => Some((*ctor, std::mem::take(args))),
                    Expr::Local(l) => known[l.0 as usize].clone(),
                    _ => None,
                };
                if let Some((c, args)) = pick {
                    let arm = std::mem::replace(&mut arms[c as usize], MatchArm { binders: vec![], body: Expr::Unit });
                    *e = lets(arm.binders.into_iter().zip(args).collect(), arm.body);
                    changed = true;
                    continue;
                }
                for arm in arms {
                    changed |= resolve(&mut arm.body, known);
                }
                return changed;
            }
            Expr::Let { local, val, body } => {
                changed |= resolve(val, known);
                if let Expr::Ctor { ctor, args, .. } = &**val {
                    if args.iter().all(is_atom) {
                        known[local.0 as usize] = Some((*ctor, args.clone()));
                    }
                }
                changed |= resolve(body, known);
                return changed;
            }
            _ => {
                for_each_child_mut(e, |c| changed |= resolve(c, known));
                return changed;
            }
        }
    }
}

// ---------------------------------------------------------------------------------------
// Sinking calls out of branches

/// Whether `e` may be evaluated even where the program would not evaluate it: no effect,
/// no memory read (an address may only be valid under a condition), no division except by
/// a non-zero constant, no binder, and at most 12 nodes.
pub(crate) fn speculable(e: &Expr) -> bool {
    fn go(e: &Expr, budget: &mut u32) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match e {
            Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => true,
            Expr::Prim {
                op:
                    PrimOp::Add
                    | PrimOp::Sub
                    | PrimOp::Mul
                    | PrimOp::And
                    | PrimOp::Or
                    | PrimOp::Xor
                    | PrimOp::Shl
                    | PrimOp::ShrU
                    | PrimOp::ShrS
                    | PrimOp::Eq
                    | PrimOp::Lt
                    | PrimOp::Le
                    | PrimOp::FAdd
                    | PrimOp::FSub
                    | PrimOp::FMul
                    | PrimOp::FEq
                    | PrimOp::FLt
                    | PrimOp::FLe
                    | PrimOp::FMin
                    | PrimOp::FMax
                    | PrimOp::FAbs
                    | PrimOp::FNeg
                    | PrimOp::FFromI64
                    | PrimOp::FFromBits
                    | PrimOp::FToBits,
                args,
            } => args.iter().all(|a| go(a, budget)),
            Expr::Prim { op: PrimOp::Div | PrimOp::Rem, args } => matches!(args[1], Expr::Int(c) if c != 0) && go(&args[0], budget),
            _ => false,
        }
    }
    go(e, &mut 12)
}

pub(crate) fn sink_calls(func: &mut Func, params: &[Vec<Ty>]) -> bool {
    let mut locals = std::mem::take(&mut func.locals);
    let changed = sink(&mut func.body, &mut locals, params);
    func.locals = locals;
    changed
}

fn sink(e: &mut Expr, locals: &mut Vec<Ty>, params: &[Vec<Ty>]) -> bool {
    let mut changed = false;
    for_each_child_mut(e, |c| changed |= sink(c, locals, params));
    let Expr::If { cond, then, els, .. } = e else { return changed };
    let (Expr::Call { func: f, args: a }, Expr::Call { func: g, args: b }) = (&**then, &**els) else { return changed };
    if f != g {
        return changed;
    }
    let differ: Vec<usize> = (0..a.len()).filter(|&i| a[i] != b[i]).collect();
    if differ.is_empty() || !differ.iter().all(|&i| speculable(&a[i]) && speculable(&b[i])) {
        return changed;
    }
    let f = *f;
    // There is no conditional move between float registers, so each float that differs would
    // cost a branch of its own.
    if differ.iter().filter(|&&i| params[f.0 as usize][i] == Ty::F64).count() > 1 {
        return changed;
    }
    // One differing argument after speculable ones: the condition can stay in place.
    let direct = is_atom(cond) || (differ.len() == 1 && a[..differ[0]].iter().all(speculable));
    let (Expr::Call { args: a, .. }, Expr::Call { args: b, .. }) = (take(then), take(els)) else { unreachable!("matched above") };
    let cond = take(cond);
    let (test, binding) = if direct {
        (cond, None)
    } else {
        let t = LocalId(locals.len() as u32);
        locals.push(Ty::Bool);
        (Expr::Local(t), Some((t, cond)))
    };
    let args = a
        .into_iter()
        .zip(b)
        .enumerate()
        .map(|(i, (x, y))| {
            if x == y {
                x
            } else {
                Expr::If { cond: Box::new(test.clone()), then: Box::new(x), els: Box::new(y), result: params[f.0 as usize][i] }
            }
        })
        .collect();
    let call = Expr::Call { func: f, args };
    *e = match binding {
        Some((t, c)) => Expr::Let { local: t, val: Box::new(c), body: Box::new(call) },
        None => call,
    };
    true
}

// ---------------------------------------------------------------------------------------
// Dead code

fn count_uses(e: &Expr, uses: &mut [u32], delta: i32) {
    if let Expr::Local(l) = e {
        let u = &mut uses[l.0 as usize];
        *u = u.wrapping_add_signed(delta);
    }
    for_each_child(e, |c| count_uses(c, uses, delta));
}

pub(crate) fn remove_dead(func: &mut Func, pure: &[bool]) -> bool {
    let mut uses = vec![0u32; func.locals.len()];
    count_uses(&func.body, &mut uses, 1);
    let mut changed = false;
    dead(&mut func.body, &mut uses, pure, &mut changed);
    changed
}

/// Removes dead bindings inside `e`; returns whether `e` itself is removable.
fn dead(e: &mut Expr, uses: &mut [u32], pure: &[bool], changed: &mut bool) -> bool {
    match e {
        Expr::Let { local, val, body } => {
            let body_removable = dead(body, uses, pure, changed);
            let val_removable = dead(val, uses, pure, changed);
            if uses[local.0 as usize] == 0 && val_removable {
                count_uses(val, uses, -1);
                *e = take(body);
                *changed = true;
                return body_removable;
            }
            if matches!(**body, Expr::Local(l) if l == *local) {
                *e = take(val);
                *changed = true;
                return val_removable;
            }
            val_removable && body_removable
        }
        _ => {
            let mut all = true;
            for_each_child_mut(e, |c| all &= dead(c, uses, pure, changed));
            all && match e {
                Expr::Prim { op, .. } => !effectful(*op),
                Expr::CallImport { .. } | Expr::Par { .. } | Expr::Spawn { .. } => false,
                Expr::Call { func, .. } => pure[func.0 as usize],
                _ => true,
            }
        }
    }
}

// ---------------------------------------------------------------------------------------
// Inlining

/// Inlines calls (see the module documentation), those of functions of at most `small` nodes
/// wherever they are; `budget` is the growth in nodes still
/// allowed for the whole program, and is reduced by what this round adds.
pub(crate) fn inline(p: &mut Program, info: &Info, layout: &Layout, small: usize, budget: &mut usize) -> Vec<bool> {
    let mut root = vec![false; p.funcs.len()];
    root[p.main.0 as usize] = true;
    for f in p.entries() {
        root[f.0 as usize] = true;
    }
    let apart = crate::symbols::apart(p);
    // Copies of the functions that may be inlined, as they are before this round.
    let snapshot: Vec<Option<Func>> = p
        .funcs
        .iter()
        .enumerate()
        .map(|(f, func)| {
            let candidate = !info.recursive[f] && !apart[f] && (info.size[f] <= small || (info.calls[f] == 1 && !root[f]));
            candidate.then(|| func.clone())
        })
        .collect();
    let mut changed = vec![false; p.funcs.len()];
    for g in 0..p.funcs.len() {
        let Func { locals, body, .. } = &mut p.funcs[g];
        let slots = locals.iter().map(|t| u64::from(layout.slots(*t))).sum();
        let mut cx = Inliner {
            g,
            snapshot: &snapshot,
            info,
            root: &root,
            layout,
            locals,
            nodes: info.size[g],
            slots,
            small,
            budget: *budget,
            changed: false,
        };
        cx.walk(body, 0);
        *budget = cx.budget;
        changed[g] = cx.changed;
    }
    changed
}

struct Inliner<'a> {
    g: usize,
    snapshot: &'a [Option<Func>],
    info: &'a Info,
    root: &'a [bool],
    layout: &'a Layout,
    locals: &'a mut Vec<vow_ir::Ty>,
    nodes: usize,
    slots: u64,
    small: usize,
    budget: usize,
    changed: bool,
}

impl Inliner<'_> {
    /// `e` sits at nesting depth `depth` (as `validate` counts it).
    fn walk(&mut self, e: &mut Expr, depth: usize) {
        match e {
            Expr::Let { val, body, .. } => {
                self.walk(val, depth + 1);
                self.walk(body, depth);
            }
            Expr::Par { calls, body } => {
                calls.iter_mut().flat_map(|c| &mut c.args).for_each(|a| self.walk(a, depth + 1));
                self.walk(body, depth);
            }
            _ => for_each_child_mut(e, |c| self.walk(c, depth + 1)),
        }
        let Expr::Call { func, args } = e else { return };
        let f = func.0 as usize;
        let info = self.info;
        let Some(callee) = &self.snapshot[f] else { return };
        let callee_slots: u64 = callee.locals.iter().map(|t| u64::from(self.layout.slots(*t))).sum();
        let once = info.calls[f] == 1 && !self.root[f];
        let wanted = (once && info.size[f] <= INLINE_ONCE) || (info.size[f] <= self.small && info.size[f] <= self.budget);
        if f == self.g
            || info.recursive[f]
            || !wanted
            || self.nodes + info.size[f] > MAX_CALLER_NODES
            || self.locals.len() + callee.locals.len() > MAX_CALLER_LOCALS
            || self.slots + callee_slots > MAX_CALLER_SLOTS
            || depth + info.nest[f] > MAX_NESTING
        {
            return;
        }
        let base = self.locals.len() as u32;
        let map: Vec<LocalId> = (0..callee.locals.len() as u32).map(|i| LocalId(base + i)).collect();
        self.locals.extend_from_slice(&callee.locals);
        self.nodes += info.size[f];
        self.slots += callee_slots;
        if !once {
            self.budget -= info.size[f];
        }
        let body = rename(&callee.body, &map);
        let args = std::mem::take(args);
        *e = lets(map.iter().copied().zip(args).collect(), body);
        self.changed = true;
    }
}

/// A copy of `e` with every local `l` (uses and binders) replaced by `map[l]`.
fn rename(e: &Expr, map: &[LocalId]) -> Expr {
    let r = |e: &Expr| Box::new(rename(e, map));
    let rs = |args: &[Expr]| args.iter().map(|a| rename(a, map)).collect::<Vec<_>>();
    match e {
        Expr::Local(l) => Expr::Local(map[l.0 as usize]),
        Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => e.clone(),
        Expr::Let { local, val, body } => Expr::Let { local: map[local.0 as usize], val: r(val), body: r(body) },
        Expr::Call { func, args } => Expr::Call { func: *func, args: rs(args) },
        Expr::CallImport { import, args } => Expr::CallImport { import: *import, args: rs(args) },
        Expr::Spawn { func, args } => Expr::Spawn { func: *func, args: rs(args) },
        Expr::Par { calls, body } => Expr::Par {
            calls: calls.iter().map(|c| ParCall { local: map[c.local.0 as usize], func: c.func, args: rs(&c.args) }).collect(),
            body: r(body),
        },
        Expr::Prim { op, args } => Expr::Prim { op: *op, args: rs(args) },
        Expr::Ctor { ty, ctor, args } => Expr::Ctor { ty: *ty, ctor: *ctor, args: rs(args) },
        Expr::If { cond, then, els, result } => Expr::If { cond: r(cond), then: r(then), els: r(els), result: *result },
        Expr::Match { scrut, ty, arms, result } => Expr::Match {
            scrut: r(scrut),
            ty: *ty,
            arms: arms
                .iter()
                .map(|a| MatchArm { binders: a.binders.iter().map(|b| map[b.0 as usize]).collect(), body: rename(&a.body, map) })
                .collect(),
            result: *result,
        },
    }
}

// ---------------------------------------------------------------------------------------
// Unreachable functions and unused locals

/// Drops functions unreachable from `main` and the exports; returns which were kept, or
/// `None` if all were.
pub(crate) fn remove_unreachable(p: &mut Program) -> Option<Vec<bool>> {
    let n = p.funcs.len();
    let mut reached = vec![false; n];
    let mut work: Vec<u32> = vec![p.main.0];
    work.extend(p.entries().map(|f| f.0));
    while let Some(f) = work.pop() {
        if std::mem::replace(&mut reached[f as usize], true) {
            continue;
        }
        callees(&p.funcs[f as usize].body, &mut work);
    }
    if reached.iter().all(|r| *r) {
        return None;
    }
    let mut map = vec![u32::MAX; n];
    let mut next = 0u32;
    for f in 0..n {
        if reached[f] {
            map[f] = next;
            next += 1;
        }
    }
    let funcs = std::mem::take(&mut p.funcs);
    p.funcs = funcs.into_iter().zip(&reached).filter(|(_, r)| **r).map(|(f, _)| f).collect();
    fn remap(e: &mut Expr, map: &[u32]) {
        match e {
            Expr::Call { func, .. } | Expr::Spawn { func, .. } => *func = FuncId(map[func.0 as usize]),
            Expr::Par { calls, .. } => calls.iter_mut().for_each(|c| c.func = FuncId(map[c.func.0 as usize])),
            _ => {}
        }
        for_each_child_mut(e, |c| remap(c, map));
    }
    for f in &mut p.funcs {
        remap(&mut f.body, &map);
    }
    p.main = FuncId(map[p.main.0 as usize]);
    for e in &mut p.exports {
        e.func = FuncId(map[e.func.0 as usize]);
    }
    for e in p.imports.iter_mut().filter_map(|i| i.c.as_mut()).flat_map(|c| c.entries_mut()) {
        e.func = FuncId(map[e.func.0 as usize]);
    }
    Some(reached)
}

pub(crate) fn compact_locals(func: &mut Func) {
    fn binders(e: &Expr, bound: &mut [bool]) {
        match e {
            Expr::Let { local, .. } => bound[local.0 as usize] = true,
            Expr::Match { arms, .. } => arms.iter().flat_map(|a| &a.binders).for_each(|b| bound[b.0 as usize] = true),
            Expr::Par { calls, .. } => calls.iter().for_each(|c| bound[c.local.0 as usize] = true),
            _ => {}
        }
        for_each_child(e, |c| binders(c, bound));
    }
    fn renumber(e: &mut Expr, map: &[u32]) {
        match e {
            Expr::Local(l) => *l = LocalId(map[l.0 as usize]),
            Expr::Let { local, .. } => *local = LocalId(map[local.0 as usize]),
            Expr::Match { arms, .. } => arms.iter_mut().flat_map(|a| &mut a.binders).for_each(|b| *b = LocalId(map[b.0 as usize])),
            Expr::Par { calls, .. } => calls.iter_mut().for_each(|c| c.local = LocalId(map[c.local.0 as usize])),
            _ => {}
        }
        for_each_child_mut(e, |c| renumber(c, map));
    }
    let n = func.locals.len();
    let mut bound: Vec<bool> = (0..n).map(|i| i < func.params as usize).collect();
    binders(&func.body, &mut bound);
    if bound.iter().all(|b| *b) {
        return;
    }
    let mut map = vec![u32::MAX; n];
    let mut locals = Vec::new();
    for i in 0..n {
        if bound[i] {
            map[i] = locals.len() as u32;
            locals.push(func.locals[i]);
        }
    }
    renumber(&mut func.body, &map);
    func.locals = locals;
}

#[cfg(test)]
mod tests {
    use super::*;
    use vow_ir::{CtorDef, Export, Ty, TypeDef, TypeId};
    use Expr::{Bool, Int};

    fn l(i: u32) -> Expr {
        Expr::Local(LocalId(i))
    }
    fn p(op: PrimOp, args: Vec<Expr>) -> Expr {
        Expr::Prim { op, args }
    }
    fn let_(i: u32, val: Expr, body: Expr) -> Expr {
        Expr::Let { local: LocalId(i), val: Box::new(val), body: Box::new(body) }
    }
    fn call(f: u32, args: Vec<Expr>) -> Expr {
        Expr::Call { func: FuncId(f), args }
    }
    fn if_(c: Expr, t: Expr, e: Expr) -> Expr {
        Expr::If { cond: Box::new(c), then: Box::new(t), els: Box::new(e), result: Ty::I64 }
    }
    fn func(params: u32, locals: Vec<Ty>, ret: Ty, body: Expr) -> Func {
        Func { name: "f".into(), params, locals, ret, body }
    }
    fn program(funcs: Vec<Func>, main: u32) -> Program {
        let types = vec![TypeDef {
            name: "Pair".into(),
            ctors: vec![CtorDef { name: "None".into(), fields: vec![] }, CtorDef { name: "Some".into(), fields: vec![Ty::I64, Ty::Bool] }],
        }];
        Program { types, funcs, main: FuncId(main), imports: vec![], exports: vec![], data: vec![] }
    }
    fn layout(p: &Program) -> Layout {
        Layout::new(&p.types).unwrap()
    }
    /// Optimises `p`, checks the result is valid, and returns it.
    fn optimized(p: &Program) -> Program {
        crate::check::validate(p).expect("the test program is valid");
        let (out, _) = optimize(p, &layout(p), INLINE_SMALL, Workers::default()).unwrap().expect("optimised");
        if let Err(e) = crate::check::validate(&out) {
            panic!("optimised program is invalid: {}\n{:#?}", e, out);
        }
        out
    }
    fn main_body(p: &Program) -> &Expr {
        &p.funcs[p.main.0 as usize].body
    }

    #[test]
    fn folds_arithmetic_including_the_division_edge_cases() {
        let mut e = p(PrimOp::Add, vec![p(PrimOp::Mul, vec![Int(i64::MAX), Int(2)]), Int(3)]);
        assert!(fold_constants(&mut e));
        assert_eq!(e, Int(i64::MAX.wrapping_mul(2) + 3));
        let mut e = p(PrimOp::Div, vec![Int(i64::MIN), Int(-1)]);
        fold_constants(&mut e);
        assert_eq!(e, Int(i64::MIN));
        let mut e = p(PrimOp::Rem, vec![Int(i64::MIN), Int(-1)]);
        fold_constants(&mut e);
        assert_eq!(e, Int(0));
        let mut e = p(PrimOp::Rem, vec![Int(-7), Int(2)]);
        fold_constants(&mut e);
        assert_eq!(e, Int(-1));
        let mut e = p(PrimOp::Lt, vec![Int(-1), Int(0)]);
        fold_constants(&mut e);
        assert_eq!(e, Bool(true));
        // x / -1 is a wrapping negation.
        let mut e = p(PrimOp::Div, vec![l(0), Int(-1)]);
        fold_constants(&mut e);
        assert_eq!(e, p(PrimOp::Sub, vec![Int(0), l(0)]));
    }

    #[test]
    fn does_not_fold_a_zero_divisor_or_drop_an_effectful_operand() {
        let mut e = p(PrimOp::Div, vec![Int(5), Int(0)]);
        assert!(!fold_constants(&mut e));
        // call(..) * 0 keeps the call.
        let mut e = p(PrimOp::Mul, vec![call(0, vec![]), Int(0)]);
        assert!(!fold_constants(&mut e));
        let mut e = p(PrimOp::Rem, vec![call(0, vec![]), Int(1)]);
        assert!(!fold_constants(&mut e));
    }

    #[test]
    fn propagates_constants_and_copies() {
        // let a = 5; let b = a; b + param0
        let mut f = func(1, vec![Ty::I64; 3], Ty::I64, let_(1, Int(5), let_(2, l(1), p(PrimOp::Add, vec![l(2), l(0)]))));
        assert!(propagate(&mut f));
        assert_eq!(f.body, let_(1, Int(5), let_(2, Int(5), p(PrimOp::Add, vec![Int(5), l(0)]))));
        assert!(remove_dead(&mut f, &[]));
        assert_eq!(f.body, p(PrimOp::Add, vec![Int(5), l(0)]));
    }

    #[test]
    fn resolves_known_branches_keeping_argument_effects() {
        let print = |e| p(PrimOp::PrintI64, vec![e]);
        // match Some(print(1); 7, true) { None => 0, Some(x, b) => x }
        let scrut = Expr::Ctor { ty: TypeId(0), ctor: 1, args: vec![let_(2, print(Int(1)), Int(7)), Bool(true)] };
        let body = Expr::Match {
            scrut: Box::new(scrut),
            ty: TypeId(0),
            arms: vec![MatchArm { binders: vec![], body: Int(0) }, MatchArm { binders: vec![LocalId(0), LocalId(1)], body: l(0) }],
            result: Ty::I64,
        };
        let pr = program(vec![func(0, vec![Ty::I64, Ty::Bool, Ty::Unit], Ty::I64, body)], 0);
        let out = optimized(&pr);
        // The print stays; the match is gone.
        assert_eq!(main_body(&out), &let_(0, print(Int(1)), Int(7)));
        // if true { 1 } else { 2 }
        let mut f = func(0, vec![], Ty::I64, if_(Bool(true), Int(1), Int(2)));
        assert!(resolve_branches(&mut f));
        assert_eq!(f.body, Int(1));
    }

    #[test]
    fn keeps_effects_in_dead_looking_bindings() {
        // let u = print(1); let x = load(8); let y = 3; 4  -- print stays, load and 3 go
        let body = let_(0, p(PrimOp::PrintI64, vec![Int(1)]), let_(1, p(PrimOp::Load64, vec![Int(8)]), let_(2, Int(3), Int(4))));
        let pr = program(vec![func(0, vec![Ty::Unit, Ty::I64, Ty::I64], Ty::I64, body)], 0);
        let out = optimized(&pr);
        assert_eq!(main_body(&out), &let_(0, p(PrimOp::PrintI64, vec![Int(1)]), Int(4)));
    }

    #[test]
    fn a_load_after_a_store_is_not_moved_or_forwarded() {
        // let x = load(8); let u = store(8, 5); x + load(8)
        let body = let_(
            0,
            p(PrimOp::Load64, vec![Int(8)]),
            let_(1, p(PrimOp::Store64, vec![Int(8), Int(5)]), p(PrimOp::Add, vec![l(0), p(PrimOp::Load64, vec![Int(8)])])),
        );
        let pr = program(vec![func(0, vec![Ty::I64, Ty::Unit], Ty::I64, body.clone())], 0);
        assert_eq!(main_body(&optimized(&pr)), &body);
    }

    #[test]
    fn unused_calls_are_removed_only_when_the_callee_is_pure_and_terminates() {
        // f0: pure, f1: prints, f2: loops forever (self call), f3: aborts, f4: calls f2.
        let pure = func(1, vec![Ty::I64], Ty::I64, p(PrimOp::Mul, vec![l(0), l(0)]));
        let printer = func(1, vec![Ty::I64, Ty::Unit], Ty::I64, let_(1, p(PrimOp::PrintI64, vec![l(0)]), l(0)));
        let forever = func(1, vec![Ty::I64], Ty::I64, call(2, vec![p(PrimOp::Add, vec![l(0), Int(1)])]));
        let aborter = func(1, vec![Ty::I64, Ty::Unit], Ty::I64, let_(1, p(PrimOp::Abort, vec![l(0)]), Int(0)));
        let calls_forever = func(1, vec![Ty::I64], Ty::I64, call(2, vec![l(0)]));
        let mut f = func(0, vec![Ty::I64; 5], Ty::I64, Int(0));
        f.body = (0..5).rev().fold(Int(9), |body, i| let_(i, call(i, vec![Int(i as i64)]), body));
        let mut pr = program(vec![pure, printer, forever, aborter, calls_forever, f], 5);
        // Keep the small functions out of reach of the inliner to test removal alone.
        pr.exports = (0..5).map(|i| Export { name: format!("e{}", i), func: FuncId(i) }).collect();
        let info = Info::new(&pr);
        assert_eq!(info.pure, vec![true, false, false, false, false, false]);
        assert!(info.recursive[2] && !info.recursive[4]);
        let mut main = pr.funcs[5].clone();
        assert!(remove_dead(&mut main, &info.pure));
        let kept: Vec<FuncId> = {
            let mut out = Vec::new();
            callees(&main.body, &mut out);
            out.into_iter().map(FuncId).collect()
        };
        assert_eq!(kept, vec![FuncId(1), FuncId(2), FuncId(3), FuncId(4)]);
    }

    #[test]
    fn inlines_small_and_single_use_functions_but_not_recursive_ones() {
        // f0(x) = x * 2 (small); f1(n) = loop (self tail call); main = f0(3) + f1(f0(4))
        let double = func(1, vec![Ty::I64], Ty::I64, p(PrimOp::Mul, vec![l(0), Int(2)]));
        let looping = func(
            1,
            vec![Ty::I64],
            Ty::I64,
            if_(p(PrimOp::Le, vec![l(0), Int(0)]), Int(0), call(1, vec![p(PrimOp::Sub, vec![l(0), Int(1)])])),
        );
        let main = func(0, vec![], Ty::I64, p(PrimOp::Add, vec![call(0, vec![Int(3)]), call(1, vec![call(0, vec![Int(4)])])]));
        let out = optimized(&program(vec![double, looping, main], 2));
        // f0 is inlined and folded away; the loop stays a self tail call of its own.
        assert_eq!(out.funcs.len(), 2);
        assert_eq!(main_body(&out), &p(PrimOp::Add, vec![Int(6), call(0, vec![Int(8)])]));
        let Expr::If { els, .. } = &out.funcs[0].body else { panic!("{:#?}", out) };
        assert_eq!(**els, call(0, vec![p(PrimOp::Sub, vec![l(0), Int(1)])]));
    }

    #[test]
    fn sinks_a_self_tail_call_out_of_an_if_keeping_it_a_tail_call() {
        // f(m, s) = if m <= 1 { s } else if m % 2 == 0 { f(m / 2, s + 1) } else { f(3m + 1, s + 1) }
        let step = |a: Expr| call(0, vec![a, p(PrimOp::Add, vec![l(1), Int(1)])]);
        let even = p(PrimOp::Eq, vec![p(PrimOp::Rem, vec![l(0), Int(2)]), Int(0)]);
        let body = if_(
            p(PrimOp::Le, vec![l(0), Int(1)]),
            l(1),
            if_(
                even.clone(),
                step(p(PrimOp::Div, vec![l(0), Int(2)])),
                step(p(PrimOp::Add, vec![p(PrimOp::Mul, vec![l(0), Int(3)]), Int(1)])),
            ),
        );
        let mut f = func(2, vec![Ty::I64, Ty::I64], Ty::I64, body);
        assert!(sink_calls(&mut f, &[vec![Ty::I64, Ty::I64]]));
        let Expr::If { els, .. } = &f.body else { panic!() };
        // One argument differs and nothing comes before it: the condition stays inline.
        let want = step(if_(even, p(PrimOp::Div, vec![l(0), Int(2)]), p(PrimOp::Add, vec![p(PrimOp::Mul, vec![l(0), Int(3)]), Int(1)])));
        assert_eq!(**els, want);
        assert_eq!(f.locals.len(), 2);
    }

    #[test]
    fn does_not_sink_calls_whose_differing_arguments_could_trap_or_have_effects() {
        let sigs = [vec![Ty::I64]];
        let c = p(PrimOp::Lt, vec![l(0), Int(0)]);
        for (a, b) in [
            // A division by a variable may only be safe under the condition.
            (p(PrimOp::Div, vec![Int(1), l(0)]), Int(0)),
            // So may a load.
            (p(PrimOp::Load64, vec![l(0)]), Int(0)),
            // An effect must stay conditional.
            (let_(1, p(PrimOp::PrintI64, vec![l(0)]), Int(1)), Int(0)),
        ] {
            let body = if_(c.clone(), call(0, vec![a]), call(0, vec![b]));
            let mut f = func(1, vec![Ty::I64, Ty::Unit], Ty::I64, body.clone());
            assert!(!sink_calls(&mut f, &sigs));
            assert_eq!(f.body, body);
        }
        // Two differing arguments and a condition that is not a local: bound first.
        let body = if_(c.clone(), call(0, vec![Int(1), Int(2)]), call(0, vec![Int(3), Int(4)]));
        let mut f = func(0, vec![], Ty::I64, body);
        assert!(sink_calls(&mut f, &[vec![Ty::I64, Ty::I64]]));
        let t = LocalId(0);
        let pick = |x, y| Expr::If { cond: Box::new(Expr::Local(t)), then: Box::new(Int(x)), els: Box::new(Int(y)), result: Ty::I64 };
        assert_eq!(f.body, let_(0, c, call(0, vec![pick(1, 3), pick(2, 4)])));
        assert_eq!(f.locals, vec![Ty::Bool]);
    }

    #[test]
    fn unreachable_functions_are_removed_and_calls_renumbered() {
        let dead = func(0, vec![], Ty::I64, Int(1));
        let rec = func(1, vec![Ty::I64], Ty::I64, if_(p(PrimOp::Le, vec![l(0), Int(0)]), Int(0), call(1, vec![Int(0)])));
        let main = func(0, vec![], Ty::I64, call(1, vec![Int(5)]));
        let mut pr = program(vec![dead, rec, main], 2);
        assert_eq!(remove_unreachable(&mut pr), Some(vec![false, true, true]));
        assert_eq!(pr.main, FuncId(1));
        assert_eq!(pr.funcs[0].body, if_(p(PrimOp::Le, vec![l(0), Int(0)]), Int(0), call(0, vec![Int(0)])));
        assert_eq!(remove_unreachable(&mut pr), None);
    }
}
