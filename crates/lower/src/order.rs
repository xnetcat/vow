//! Threads that wait for each other (docs/THREADS.md, `std/order.vow`).
//!
//! The types of `std/order.vow` see to it that a thread takes locks in the order of their levels, if it has one turn.
//! That it has only one is checked here, on the lowered program, where all types and all functions that are passed are known:
//!
//! 1. **A turn stays on its thread** ([`turn_leaves`]). A value gets to another thread, or is there when the call that it was given to is
//!    over, in three ways: it is written to memory, which is all that cells, channels, vectors, boxes and stored functions do with it;
//!    it is an argument of a `Spawn`; or C or the host gets it. None may happen to a value with a turn in it. What is left are calls, and those of a `par let`,
//!    for which the caller waits.
//! 2. **There is no second one** ([`turn_in_turn`]). What `order.run` calls on its thread, or on threads for which it waits, calls no
//!    `order.run`. C may keep a proc and call it later, so a call of C counts as one of every proc that the program gives to C.
//!
//! Code that is never run counts, too.
//!
//! What waits without a level is only listed ([`waits`]).

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use vow_backend::stack::Called;
use vow_core::builtins::BOOL;
use vow_core::{Decl, Diag, FnDecl, FnKind, Name, Span, Term};
use vow_ir::{Expr, FuncId, Program, Ty, TypeId};
use vow_kernel::Env;

use crate::codes::{E_ORDER_BY_HAND, E_TURN_IN_TURN, E_TURN_LEAVES};
use crate::mentions::{mentions, Mention};
use crate::nest::{Made, Sources};
use crate::{err, Lowered};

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
    /// It waits for something outside of the program, such as a connection, while the thread may have a lock.
    pub outside: bool,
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

/// What only `std/order.vow` may use: a turn, or a lock from a cell, that is made elsewhere has any level its maker writes.
const ITS_OWN: [&str; 4] = ["order.Turn.turn", "order.Lock.lock", "order.Row.row", INSIDE];

/// Whether the program has `std/order.vow`. `own`: whether a file is the user's.
pub(crate) fn used(env: &Env, own: &dyn Fn(u32) -> bool) -> bool {
    [RUN, INSIDE].iter().all(|n| matches!(env.decl(n), Some(Decl::Fn(f)) if !own(f.span.file)))
}

/// The errors for turns and locks that are made anywhere but in the file with `order.run`. Whose the other files are does not matter, nor
/// whether somebody wrote the declaration or a `derive` made it.
pub(crate) fn by_hand(env: &Env) -> Vec<Diag> {
    let home = env.decl(RUN).map(|d| d.span().file);
    let mut out = Vec::new();
    for f in env.decls().iter().flat_map(|d| d.fns()).filter(|f| Some(f.span.file) != home) {
        mentions(f, &mut |m, span| {
            if let Mention::Global(name, _) = m {
                if ITS_OWN.contains(&&**name) {
                    let msg = format!("`{name}` outside of `std/order.vow`: nothing shows that its level is right");
                    let hint = "hint: `order.run` gives a thread its turn, and `order.new` and `order.row` make locks";
                    out.push(err(E_ORDER_BY_HAND, span, msg).note(hint));
                }
            }
        });
    }
    out.sort_by_key(|d| (d.span.file, d.span.start));
    // All that a `derive` made is at its word.
    out.dedup();
    out
}

/// The tests and measurements in the files of the user that run without arguments.
pub(crate) fn tests<'a>(env: &'a Env, own: &dyn Fn(u32) -> bool) -> Vec<&'a str> {
    let named = |f: &FnDecl| f.name.starts_with("test.") || f.name.starts_with("bench \"");
    let runs = |f: &&FnDecl| f.kind == FnKind::Proc && f.params.is_empty() && named(f) && own(f.span.file);
    let gives_bool = |f: &&FnDecl| matches!(&*env.normalize(&f.ret), Term::Global { name, .. } if &**name == BOOL);
    env.decls().into_iter().flat_map(|d| d.fns()).filter(runs).filter(gives_bool).map(|f| &*f.name).collect()
}

/// The type of a turn. The library's `order.Back` and `order.Did` have one in them.
const TURN: &str = "order.Turn";

/// The error for a turn that gets away from the thread that has it. `in_memory`: the types of the values that the program writes to memory
/// or reads there. `own`: whether a file is the user's.
pub(crate) fn turn_leaves(
    env: &Env,
    program: &Program,
    in_memory: &HashSet<TypeId>,
    sources: &Sources,
    own: Option<&dyn Fn(u32) -> bool>,
) -> Option<Diag> {
    if !used(env, &|_| false) {
        return None;
    }
    // The fields of a type have types that were there before it. One that is boxed is a number here, but what is in the box is in memory.
    let mut with: Vec<bool> = Vec::new();
    let has = |with: &[bool], t: &Ty| matches!(t, Ty::Data(t) if with[t.0 as usize]);
    for t in &program.types {
        with.push(t.name == TURN || t.ctors.iter().flat_map(|c| &c.fields).any(|f| has(&with, f)));
    }
    let has = |t: &Ty| has(&with, t);
    let takes = |f: FuncId| {
        let f = &program.funcs[f.0 as usize];
        f.locals[..f.params as usize].iter().any(has)
    };
    let kept = in_memory.iter().any(|t| with[t.0 as usize]);
    let mut calls_of = vec![Vec::new(); program.funcs.len()];
    let mut found: Option<(FuncId, &str)> = None;
    for (i, f) in program.funcs.iter().enumerate() {
        let id = FuncId(i as u32);
        let mut how = None;
        each(&f.body, &mut |e| match e {
            Expr::Spawn { func, .. } => {
                calls_of[func.0 as usize].push(id);
                if takes(*func) {
                    how = Some("given to another thread");
                }
            }
            Expr::Call { func, .. } => {
                calls_of[func.0 as usize].push(id);
                // The functions that write a value to memory and read it are not made for a declaration.
                let runtime = !sources.made.contains_key(func);
                if kept && runtime && (takes(*func) || has(&program.funcs[func.0 as usize].ret)) {
                    how = how.or(Some("kept"));
                }
            }
            Expr::Par { calls, .. } => calls.iter().for_each(|c| calls_of[c.func.0 as usize].push(id)),
            Expr::CallImport { import, .. } => {
                let import = &program.imports[import.0 as usize];
                if import.params.iter().any(has) || has(&import.ret) {
                    how = Some("given to a function outside of the program");
                }
            }
            _ => {}
        });
        if let Some(how) = how.filter(|_| sources.made.contains_key(&id)) {
            found = found.or(Some((id, how)));
        }
    }
    let (at, how) = match found {
        Some(f) => f,
        // Nothing of the program does it, but it is there.
        None if kept => (program.main, "kept"),
        None => return None,
    };
    // The nearest function of the user's that leads there.
    let place = |f: FuncId| {
        let names = sources.decls(f);
        let mut spans = names.iter().filter_map(|n| env.decl(n)?.fns().find(|d| d.name == *n).map(|d| d.span));
        spans.find(|s| own.is_none_or(|own| own(s.file)))
    };
    let mut from: HashMap<FuncId, FuncId> = HashMap::from([(at, at)]);
    let mut queue = VecDeque::from([at]);
    let mut span = Span::NONE;
    let mut way = Vec::new();
    while let Some(f) = queue.pop_front() {
        if let Some(s) = place(f) {
            (span, way) = (s, vec![f]);
            while let Some(next) = from.get(&way[way.len() - 1]).filter(|n| **n != way[way.len() - 1]) {
                way.push(*next);
            }
            break;
        }
        for g in &calls_of[f.0 as usize] {
            from.entry(*g).or_insert_with(|| {
                queue.push_back(*g);
                f
            });
        }
    }
    let msg =
        format!("a turn of `order.run` is {how}: only the thread that got it may take locks with it, and only until `order.run` is over");
    let names: Vec<String> = way.iter().map(|f| format!("`{}`", program.funcs[f.0 as usize].name)).collect();
    let mut d = err(E_TURN_LEAVES, span, msg);
    if !names.is_empty() {
        d = d.note(format!("it happens in {}", names.join(", which calls ")));
    }
    Some(d.note(
        "hint: pass a turn only as an argument, and give it back in the result; another thread gets the locks and calls `order.run` itself",
    ))
}

/// Calls `f` for every expression in `e`.
fn each<'e>(e: &'e Expr, f: &mut dyn FnMut(&'e Expr)) {
    f(e);
    match e {
        Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
        Expr::Let { val, body, .. } => [val, body].into_iter().for_each(|e| each(e, f)),
        Expr::Call { args, .. }
        | Expr::Spawn { args, .. }
        | Expr::Prim { args, .. }
        | Expr::CallImport { args, .. }
        | Expr::Ctor { args, .. } => args.iter().for_each(|e| each(e, f)),
        Expr::If { cond, then, els, .. } => [cond, then, els].into_iter().for_each(|e| each(e, f)),
        Expr::Match { scrut, arms, .. } => {
            each(scrut, f);
            arms.iter().for_each(|a| each(&a.body, f));
        }
        Expr::Par { calls, body } => {
            calls.iter().flat_map(|c| &c.args).for_each(|e| each(e, f));
            each(body, f);
        }
    }
}

/// The error for an `order.run` that calls another one.
pub(crate) fn turn_in_turn(env: &Env, program: &Program, made: &HashMap<FuncId, Made>) -> Option<Diag> {
    if !used(env, &|_| false) {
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

/// The calls in the program `l` that wait for another thread, outside of the order of levels, and those that wait for something outside while
/// the thread may have a lock. `library`: the files that are not the user's.
pub(crate) fn waits(env: &Env, l: &Lowered, library: &[u32]) -> Vec<Wait> {
    let program = &l.program;
    let names: Vec<BTreeSet<Name>> = (0..program.funcs.len()).map(|i| l.sources.decls(FuncId(i as u32))).collect();
    let theirs = |s: Span| s != Span::NONE && !library.contains(&s.file);
    // The declaration of the user's in which a function is written. The same lambda may stand in the library, too.
    let user = |f: FuncId| -> Option<(Name, Span)> {
        let of = |n: &Name| env.decl(n)?.fns().find(|d| d.name == *n).map(|d| (n.clone(), d.span));
        let (name, span) = names[f.0 as usize].iter().filter_map(of).find(|(_, s)| theirs(*s))?;
        let lambda = l.nesting.origins[f.0 as usize].as_ref().map(|o| o.span).filter(|s| theirs(*s));
        Some((name, lambda.unwrap_or(span)))
    };
    let of_library = |f: FuncId, which: &[&str]| {
        let names = &names[f.0 as usize];
        !names.is_empty() && names.iter().all(|n| which.contains(&&**n))
    };
    // What runs while its thread may have a lock.
    let mut locked: HashSet<FuncId> = (0..program.funcs.len() as u32).map(FuncId).filter(|f| of_library(*f, &[INSIDE])).collect();
    let mut left: Vec<FuncId> = locked.iter().copied().collect();
    while let Some(f) = left.pop() {
        let here = !l.sources.made.contains_key(&f);
        calls(&program.funcs[f.0 as usize].body, here, &mut |g, joined| {
            if joined && locked.insert(g) {
                left.push(g);
            }
        });
    }
    let mut out: Vec<Wait> = Vec::new();
    for i in 0..program.funcs.len() {
        let start = FuncId(i as u32);
        let Some((decl, whole)) = user(start) else { continue };
        let mut seen = HashSet::from([start]);
        let mut queue = VecDeque::from([(start, Vec::new())]);
        while let Some((f, way)) = queue.pop_front() {
            // A group waits for its threads as a `par let` does.
            let inside = l.waits.iter().filter(|(g, _, name)| *g == f && name != "task.threads").map(|w| (w, false));
            let outside = l.outside.iter().filter(|(g, ..)| *g == f && locked.contains(&start)).map(|w| (w, true));
            for ((_, span, name), outside) in inside.chain(outside) {
                let span = if f == start && theirs(*span) { *span } else { whole };
                let way: Vec<String> = way.iter().chain([name]).cloned().collect();
                let same = |w: &Wait| w.decl == decl && w.span == span && w.outside == outside && w.way.first() == way.first();
                if !out.iter().any(same) {
                    out.push(Wait { decl: decl.clone(), span, way, outside });
                }
            }
            calls(&program.funcs[f.0 as usize].body, true, &mut |g, _| {
                if user(g).is_none() && !of_library(g, &SAFE) && seen.insert(g) {
                    // Loops, lambdas and what the runtime adds have no name of their own.
                    let name = l.nesting.origins[g.0 as usize].as_ref().map(|o| o.decl.to_string());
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
