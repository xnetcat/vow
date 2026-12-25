//! Threads that wait for each other (docs/THREADS.md, `std/order.vow`).
//!
//! The types of `std/order.vow` see to it that a thread takes locks in the order of their levels, if it has one turn.
//! That it has only one is checked here, on the calls of the lowered program: what `order.run` calls on its thread, or on
//! threads for which it waits, calls no `order.run`. Every function that is passed is known there, so nothing is
//! overlooked; a call that is never made counts, too. C may keep a proc and call it later, so a call of C counts as one of every proc that
//! the program gives to C.
//!
//! What waits without a level is only listed ([`waits`]).

use std::collections::{HashMap, HashSet, VecDeque};

use vow_backend::stack::Called;
use vow_core::{Decl, Diag, Name, Span};
use vow_ir::{Expr, FuncId, Program};
use vow_kernel::Env;

use crate::codes::E_TURN_IN_TURN;
use crate::err;
use crate::nest::{Made, Nesting};

/// What gives a thread its turn.
const RUN: &str = "order.run";
/// It makes turns without a look at what the thread has.
const INSIDE: &str = "order.inside";

/// Procs of the library that wait without a danger, each with the reason. What they are passed is looked at by itself.
const SAFE: [&str; 3] = [
    // Takes locks in their order.
    INSIDE,
    // Sends one value into a channel that it has just made, with room for one.
    "shared.new",
    // Waits for the threads that it started itself, as a `par let` does. Its channel has room for one message of each.
    "task.all",
];

/// A call that waits for another thread, and for which no order is known.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Wait {
    /// The declaration of the program that waits.
    pub decl: Name,
    /// The call, if it stands there; else that declaration or the lambda in it.
    pub span: Span,
    /// What it calls, up to the operation that waits: `shared.use`, `shared.take_out`, `chan.recv`.
    pub way: Vec<String>,
}

/// Every function that `e` calls. `true`: on the same thread, or on one for which it waits.
fn calls(e: &Expr, joined: bool, found: &mut impl FnMut(FuncId, bool)) {
    match e {
        Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
        Expr::Let { val, body, .. } => [val, body].into_iter().for_each(|e| calls(e, joined, found)),
        Expr::Call { func, args } => {
            found(*func, true);
            args.iter().for_each(|a| calls(a, joined, found));
        }
        Expr::Spawn { func, args } => {
            found(*func, joined);
            args.iter().for_each(|a| calls(a, joined, found));
        }
        Expr::Prim { args, .. } | Expr::CallImport { args, .. } | Expr::Ctor { args, .. } => {
            args.iter().for_each(|a| calls(a, joined, found));
        }
        Expr::If { cond, then, els, .. } => [cond, then, els].into_iter().for_each(|e| calls(e, joined, found)),
        Expr::Match { scrut, arms, .. } => {
            calls(scrut, joined, found);
            arms.iter().for_each(|a| calls(&a.body, joined, found));
        }
        Expr::Par { calls: branches, body } => {
            for c in branches {
                found(c.func, true);
                c.args.iter().for_each(|a| calls(a, joined, found));
            }
            calls(body, joined, found);
        }
    }
}

/// Every function that C may call, if `e` calls C.
fn called_back(program: &Program, e: &Expr) -> Vec<FuncId> {
    let mut c = false;
    // Which function `e` is of matters only for its loops.
    vow_backend::stack::calls(e, program.main, &mut |called| {
        c |= matches!(called, Called::Import(i) if program.imports[i.0 as usize].c.is_some());
    });
    let all = program.imports.iter().filter(|_| c).filter_map(|i| i.c.as_ref());
    all.flat_map(|i| i.entries()).map(|e| e.func).collect()
}

/// Whether the program has `std/order.vow`.
fn used(env: &Env) -> bool {
    [RUN, INSIDE].iter().all(|n| matches!(env.decl(n), Some(Decl::Fn(_))))
}

/// The error for an `order.run` that calls another one.
pub(crate) fn turn_in_turn(env: &Env, program: &Program, made: &HashMap<FuncId, Made>) -> Option<Diag> {
    if !used(env) {
        return None;
    }
    let runs = |f: &FuncId| matches!(made.get(f), Some(Made::For(n, _)) if &**n == RUN);
    let mut first: Vec<FuncId> = made.keys().filter(|f| runs(f)).copied().collect();
    first.sort_unstable_by_key(|f| f.0);
    for start in first {
        let mut from: HashMap<FuncId, FuncId> = HashMap::new();
        let mut queue = VecDeque::from([start]);
        while let Some(f) = queue.pop_front() {
            let mut next = Vec::new();
            // The threads of a group are started by the runtime, which waits for them; those of a `spawn` by a function of the program.
            let body = &program.funcs[f.0 as usize].body;
            calls(body, !made.contains_key(&f), &mut |g, joined| next.extend(joined.then_some(g)));
            next.extend(called_back(program, body));
            for g in next {
                if from.contains_key(&g) {
                    continue;
                }
                from.insert(g, f);
                if !runs(&g) {
                    queue.push_back(g);
                    continue;
                }
                let mut way = vec![g];
                while let Some(before) = from.get(&way[way.len() - 1]) {
                    way.push(*before);
                    if *before == start {
                        break;
                    }
                }
                let names = way
                    .iter()
                    .rev()
                    .filter(|f| runs(f) || !passes_on(made, **f))
                    .map(|f| format!("`{}`", program.funcs[f.0 as usize].name));
                let names: Vec<String> = names.collect();
                let span = way.iter().skip(1).filter(|f| !runs(f)).find_map(|f| written(env, made, *f)).unwrap_or(Span::NONE);
                return Some(
                    err(
                        E_TURN_IN_TURN,
                        span,
                        "`order.run` inside of another `order.run`: the thread may have a lock that this one waits for",
                    )
                    .note(format!("the way there: {}", names.join(", ")))
                    .note("pass the turn on instead, or start a thread that nobody waits for (`spawn`)"),
                );
            }
        }
    }
    None
}

/// The procs of the library between an `order.run` and the function that it is passed, which only make a message longer.
fn passes_on(made: &HashMap<FuncId, Made>, f: FuncId) -> bool {
    match made.get(&f) {
        Some(Made::For(name, _)) => ["order.use", "order.use_at", "order.inside", "shared.use"].contains(&&**name),
        _ => false,
    }
}

/// Where the declaration of `f` is.
fn written(env: &Env, made: &HashMap<FuncId, Made>, f: FuncId) -> Option<Span> {
    match made.get(&f)? {
        Made::For(name, _) => env.decl(name)?.fns().find(|d| d.name == *name).map(|d| d.span),
        Made::Loop(of) => written(env, made, *of),
        Made::Lambda(_) | Made::Runtime(_) => None,
    }
}

/// The calls in `program` that wait for another thread, outside of the order of levels. `library`: the files that are not the user's.
pub(crate) fn waits(program: &Program, nesting: &Nesting, waiting: &[(FuncId, Span, String)], library: &[u32]) -> Vec<Wait> {
    let user = |f: FuncId| nesting.origins[f.0 as usize].as_ref().filter(|o| o.span != Span::NONE && !library.contains(&o.span.file));
    let safe = |f: FuncId| nesting.origins[f.0 as usize].as_ref().is_some_and(|o| SAFE.contains(&&*o.decl));
    let mut out: Vec<Wait> = Vec::new();
    for i in 0..program.funcs.len() {
        let start = FuncId(i as u32);
        let Some(origin) = user(start) else { continue };
        let mut seen = HashSet::from([start]);
        let mut queue = VecDeque::from([(start, Vec::new())]);
        while let Some((f, way)) = queue.pop_front() {
            // A group waits for its threads as a `par let` does.
            for (_, span, name) in waiting.iter().filter(|(g, _, name)| *g == f && name != "task.threads") {
                let span = if f == start { *span } else { origin.span };
                let way: Vec<String> = way.iter().chain([name]).cloned().collect();
                let same = |w: &Wait| w.decl == origin.decl && w.span == span && w.way.first() == way.first();
                if !out.iter().any(same) {
                    out.push(Wait { decl: origin.decl.clone(), span, way });
                }
            }
            calls(&program.funcs[f.0 as usize].body, true, &mut |g, _| {
                if user(g).is_none() && !safe(g) && seen.insert(g) {
                    // Loops, lambdas and what the runtime adds have no name of their own.
                    let name = nesting.origins[g.0 as usize].as_ref().map(|o| o.decl.to_string());
                    let mut way = way.clone();
                    way.extend(name.filter(|n| way.last() != Some(n)));
                    queue.push_back((g, way));
                }
            });
        }
    }
    out.sort_by_key(|w| (w.span.file, w.span.start));
    out
}
