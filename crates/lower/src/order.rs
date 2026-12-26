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
//!    The same holds for a thread that `order.start` starts with ends of channels, which gets a turn, too. Nor may there be a shape such
//!    as `order.pool`, or a question to an `order.serve`: they wait for threads whose place in the order the turn does not know.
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
use crate::{err, Given, Lowered};

/// What gives a thread its turn.
pub(crate) const RUN: &str = "order.run";
/// The same for a thread that starts with ends of channels.
const BEGIN: [&str; 3] = ["order.begin", "order.begin2", "order.begin3"];
/// Shapes of threads whose channels have an order among themselves, which no turn knows. They wait for the threads that they start, and
/// `order.call` for the server of an `order.serve` around it.
const SHAPES: [&str; 4] = ["order.pool", "order.pipe", "order.serve", "order.call"];
/// It makes turns without a look at what the thread has.
const INSIDE: &str = "order.inside";

/// Procs of the library that wait without a danger, each with the reason. What they are passed is looked at by itself.
const SAFE: [&str; 14] = [
    // Takes locks in their order.
    INSIDE,
    // Wait at a level that the turn allows.
    "order.send",
    "order.recv",
    "order.ask",
    "order.next",
    // Wait for a time that they are given.
    "order.send_for",
    "order.recv_for",
    // Sends one value into the channel of an `order.ask`, with room for one.
    "order.reply",
    // Their channels are in an order that does not depend on the program ([`turn_in_turn`] sees to the thread that waits for them).
    SHAPES[0],
    SHAPES[1],
    SHAPES[2],
    SHAPES[3],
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

/// The procs, functions and constructors of `std/order.vow` that a program may use: those that docs/THREADS.md 4 names. All others are for
/// that file alone, so one that is added there is refused elsewhere until it stands here. Among them are what makes a turn, a lock from a
/// cell or an end from a channel, each with any level its maker writes.
const FOR_USE: [&str; 58] = [
    // Locks.
    "order.run",
    "order.new",
    "order.clone",
    "order.drop",
    "order.use",
    "order.row",
    "order.clone_row",
    "order.drop_row",
    "order.use_at",
    "order.both",
    "order.Back.back",
    "order.Did.did",
    "order.Two.two",
    // Channels.
    "order.channel",
    "order.requests",
    "order.above",
    "order.fits",
    "order.Sender",
    "order.Receiver",
    "order.Asker",
    "order.Answerer",
    "order.open",
    "order.open_requests",
    "order.send",
    "order.put",
    "order.send_for",
    "order.recv",
    "order.recv_for",
    "order.ask",
    "order.next",
    "order.reply",
    "order.more_senders",
    "order.more_receivers",
    "order.more_askers",
    "order.more_answerers",
    "order.close",
    "order.stop",
    "order.close_asker",
    "order.stop_answerer",
    "order.swap",
    "order.start",
    "order.start2",
    "order.start3",
    // Results. Whoever puts one together has the ends and the turn that are in it.
    "order.Opened.opened",
    "order.More.more",
    "order.Swapped.swapped",
    "order.Reply.answer",
    "order.Reply.refused",
    "order.Reply.lost",
    "order.Next.closed",
    "order.Next.got",
    // Shapes.
    "order.pool",
    "order.pipe",
    "order.serve",
    "order.call",
    "order.Made.made",
    "order.Made.end",
    "order.Answer.answer",
];

/// [`FOR_USE`], for the test that compares it with the documentation.
pub fn for_use() -> &'static [&'static str] {
    &FOR_USE
}

/// Types without a constructor for use whose values may be taken apart: a turn is gone then, and the cell of a lock is one like any other,
/// which [`waits`] lists.
const OPEN: [&str; 3] = ["order.Turn", "order.Lock", "order.Row"];

/// Whether a value of the type `name` may be taken apart outside of `std/order.vow`: if one may be made there, or it is [`OPEN`]. An end has
/// the turn from before it in it, and a question that waits for its answer has the receiver.
fn open(name: &str) -> bool {
    OPEN.contains(&name) || FOR_USE.iter().any(|n| n.strip_prefix(name).is_some_and(|rest| rest.starts_with('.')))
}

/// Whether the program has `std/order.vow`, and not only names like those in it.
pub(crate) fn used(p: Given) -> bool {
    [RUN, INSIDE].iter().all(|n| p.of_library(n))
}

/// The errors for what is used of the file with `order.run` anywhere else and is not [`FOR_USE`]. Whose the other files are does not matter,
/// nor whether somebody wrote the declaration or a `derive` made it.
pub(crate) fn by_hand(env: &Env) -> Vec<Diag> {
    let home = env.decl(RUN).map(|d| d.span().file);
    let decls = env.decls();
    // By the file: a program may have names like these itself.
    let at_home = |d: &&Decl| Some(d.span().file) == home;
    let mut inside: HashSet<String> = HashSet::new();
    let mut closed: HashSet<&str> = HashSet::new();
    for d in decls.iter().map(|d| &**d).filter(at_home) {
        match d {
            Decl::Data(d) => {
                inside.extend(d.ctors.iter().map(|c| format!("{}.{}", d.name, c.name)));
                closed.extend((!open(&d.name)).then_some(&*d.name));
            }
            d => inside.extend(d.fns().map(|f| f.name.to_string()).chain([d.name().to_string()])),
        }
    }
    inside.retain(|n| !FOR_USE.contains(&&**n));
    let mut out = Vec::new();
    for f in decls.iter().map(|d| &**d).filter(|d| !at_home(d)).flat_map(|d| d.fns()) {
        mentions(f, &mut |m, span| match m {
            Mention::Global(name, _) if inside.contains(&**name) => {
                let msg =
                    format!("`{name}` outside of `std/order.vow`: it is for that file alone, and nothing shows that a level is right here");
                let hint = "hint: `order.run` gives a thread its turn, `order.new` and `order.row` make locks, `order.open` makes the \
                                ends of a channel, and `order.start` a thread that gets some";
                out.push(err(E_ORDER_BY_HAND, span, msg).note(hint));
            }
            Mention::Opened(name, ..) if closed.contains(&**name) => {
                let msg = format!("an `{name}` is taken apart outside of `std/order.vow`: what is in it would have no level");
                let hint = "hint: `order.close` and `order.stop` give an end of a channel back, `order.start` gives it to a new thread, \
                                and `order.reply` answers a question";
                out.push(err(E_ORDER_BY_HAND, span, msg).note(hint));
            }
            _ => {}
        });
    }
    out.sort_by_key(|d| (d.span.file, d.span.start));
    // All that a `derive` made is at its word.
    out.dedup();
    out
}

/// The tests and measurements in the files of the user that run without arguments.
pub(crate) fn tests<'a>(Given { env, own, .. }: Given<'a>) -> Vec<&'a str> {
    let named = |f: &FnDecl| f.name.starts_with("test.") || f.name.starts_with("bench \"");
    let runs = |f: &&FnDecl| f.kind == FnKind::Proc && f.params.is_empty() && named(f) && own.is_none_or(|own| own.contains(&f.span.file));
    let gives_bool = |f: &&FnDecl| matches!(&*env.normalize(&f.ret), Term::Global { name, .. } if &**name == BOOL);
    env.decls().into_iter().flat_map(|d| d.fns()).filter(runs).filter(gives_bool).map(|f| &*f.name).collect()
}

/// The type of a turn. The library's `order.Back` and `order.Did` have one in them.
const TURN: &str = "order.Turn";

/// The error for a turn that gets away from the thread that has it. `in_memory`: the types of the values that the program writes to memory
/// or reads there.
pub(crate) fn turn_leaves(p: Given, program: &Program, in_memory: &HashSet<TypeId>, sources: &Sources) -> Option<Diag> {
    if !used(p) {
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
        let mut spans = names.iter().filter_map(|n| p.env.decl(n)?.fns().find(|d| d.name == *n).map(|d| d.span));
        spans.find(|s| p.own.is_none_or(|own| own.contains(&s.file)))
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
    let msg = format!(
        "a turn of `order.run`, or an end of a channel with one in it, is {how}: only the thread that got it may wait with it, and only \
         until `order.run` is over"
    );
    let names: Vec<String> = way.iter().map(|f| format!("`{}`", program.funcs[f.0 as usize].name)).collect();
    let mut d = err(E_TURN_LEAVES, span, msg);
    if !names.is_empty() {
        d = d.note(format!("it happens in {}", names.join(", which calls ")));
    }
    Some(d.note(
        "hint: pass a turn only as an argument, and give it back in the result; another thread gets the locks and calls `order.run` itself, or \
         gets an end of a channel by `order.start`",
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

/// The error for an `order.run`, or a thread of `order.start`, that calls an `order.run` or one of the [`SHAPES`].
pub(crate) fn turn_in_turn(p: Given, program: &Program, sources: &Sources) -> Option<Diag> {
    if !used(p) {
        return None;
    }
    let made = &sources.made;
    let is = |f: &FuncId, of: &[&str]| matches!(made.get(f), Some(Made::For(n, _)) if of.contains(&&**n));
    let runs = |f: &FuncId| is(f, &[RUN]) || is(f, &SHAPES);
    let starts = |f: &FuncId| is(f, &[RUN]) || is(f, &BEGIN);
    let mut first: Vec<FuncId> = made.keys().filter(|f| starts(f)).copied().collect();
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
                    .filter(|f| runs(f) || starts(f) || !passes_on(made, **f))
                    .map(|f| format!("`{}`", program.funcs[f.0 as usize].name));
                let names: Vec<String> = names.collect();
                let between = || way.iter().skip(1).filter(|f| !runs(f) && !starts(f));
                // In the user's text, if some of it is on the way: a proc of the library that is passed a function says little.
                let theirs = |f: &FuncId| {
                    let own = p.own?;
                    let names = sources.decls(*f);
                    let found = names.iter().filter_map(|n| span_of(p.env, n)).find(|s| own.contains(&s.file));
                    found
                };
                // A lambda has the place of the declaration in which it is, if there is only one.
                let around = |f: &FuncId| match &sources.decls(*f).into_iter().collect::<Vec<_>>()[..] {
                    [n] => span_of(p.env, n),
                    _ => None,
                };
                let span = between().find_map(theirs);
                let span = span.or_else(|| between().find_map(|f| written(p.env, made, *f))).or_else(|| between().find_map(around));
                let name = |f: FuncId| match made.get(&f) {
                    Some(Made::For(name, _)) => name.to_string(),
                    _ => RUN.to_string(),
                };
                let around = if is(&start, &BEGIN) { "a thread of `order.start`" } else { "an `order.run`" };
                let (msg, hint) = match name(g) {
                    n if n == RUN && is(&start, &[RUN]) => (
                        "`order.run` inside of another `order.run`: the thread may have a lock that this one waits for".to_string(),
                        "pass the turn on instead, or start a thread that nobody waits for (`spawn`)".to_string(),
                    ),
                    n if n == RUN => (
                        format!("`order.run` inside of {around}, which has a turn: the thread owes something for its ends, and this one could wait for that"),
                        "use the turn that the thread got".to_string(),
                    ),
                    n => (
                        format!("`{n}` inside of {around}: it waits for other threads while this one may have a lock or an end that they wait for"),
                        format!("call `{n}` where the thread has no turn; the functions that it is given may use `order.run` themselves"),
                    ),
                };
                return Some(
                    err(E_TURN_IN_TURN, span.unwrap_or(Span::NONE), msg).note(format!("the way there: {}", names.join(", "))).note(hint),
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

fn span_of(env: &Env, name: &str) -> Option<Span> {
    env.decl(name)?.fns().find(|d| &*d.name == name).map(|d| d.span)
}

/// Where the declaration of `f` is.
fn written(env: &Env, made: &HashMap<FuncId, Made>, f: FuncId) -> Option<Span> {
    match made.get(&f)? {
        Made::For(name, _) => span_of(env, name),
        Made::Loop(of) => written(env, made, *of),
        Made::Lambda(_) | Made::Runtime(_) => None,
    }
}

/// The calls in the program `l` that wait for another thread, outside of the order of levels, and those that wait for something outside while
/// the thread may have a lock.
pub(crate) fn waits(p: Given, l: &Lowered) -> Vec<Wait> {
    let env = p.env;
    let program = &l.program;
    let names: Vec<BTreeSet<Name>> = (0..program.funcs.len()).map(|i| l.sources.decls(FuncId(i as u32))).collect();
    let theirs = |s: Span| s != Span::NONE && p.own.is_none_or(|own| own.contains(&s.file));
    // The declaration of the user's in which a function is written. The same lambda may stand in the library, too.
    let user = |f: FuncId| -> Option<(Name, Span)> {
        let of = |n: &Name| env.decl(n)?.fns().find(|d| d.name == *n).map(|d| (n.clone(), d.span));
        let (name, span) = names[f.0 as usize].iter().filter_map(of).find(|(_, s)| theirs(*s))?;
        let lambda = l.nesting.origins[f.0 as usize].as_ref().map(|o| o.span).filter(|s| theirs(*s));
        Some((name, lambda.unwrap_or(span)))
    };
    let of_library = |f: FuncId, which: &[&str]| {
        let names = &names[f.0 as usize];
        !names.is_empty() && names.iter().all(|n| which.contains(&&**n) && p.of_library(n))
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
