//! Tail calls between functions that call each other become jumps.
//!
//! A tail call of a function to itself is a loop on every backend (`vow-ir`), and one to another function is a
//! call. So `even` and `odd`, which call each other, took stack for every number. Here the functions of such a
//! cycle become one, with a number that says which of them runs, and a tail call between two of them is a tail
//! call of that one to itself:
//!
//! ```text
//! even(n) = if n == 0 { true } else { odd(n - 1) }       even(n) = all(0, n)
//! odd(n)  = if n == 0 { false } else { even(n - 1) }     odd(n)  = all(1, n)
//! all(k, n) = if k < 1 { if n == 0 { true } else { all(1, n - 1) } }
//!             else { if n == 0 { false } else { all(0, n - 1) } }
//! ```
//!
//! # What is taken
//!
//! The cycles of the graph of tail calls: its strongly connected components with more than one function. A loop
//! is a function of its own, so `loop (..) { .. break(f(x)) }` at the end of `f` makes a cycle of two. The functions
//! of a cycle have the same type of result, since each gives that of another. Calls elsewhere stay calls, of the
//! function with the old name.
//!
//! A function of the cycle that calls itself, too, keeps its loop: this becomes a function of its own, whose result says which function
//! comes next and with which arguments. Such a value is flat, so nothing is allocated. Else each round of a loop would ask which function
//! runs, and a loop of a few operations took 55 % longer. A call from outside goes to this loop first, and to the one function only when
//! another function comes next.
//!
//! The parameters of the one function are as many of each type as the function with the most of them has. One that
//! the next function has no use for keeps its value; in the call from outside it is 0, or a value made of zeros.
//! The arguments get names before the jump, in their order, so the order in which they are evaluated stays.
//!
//! `let r = e; r` ends with what `e` ends with, and so does `e; Unit.unit` for an `e` without a result, which is how a proc without one ends.

use std::collections::{HashMap, HashSet};

use vow_ir::{CtorDef, Expr, Func, FuncId, Lanes, LocalId, MatchArm, PrimOp, Program, Simd, SimdOp, Ty, TypeDef, TypeId};

use crate::holes::{rename, tails};

/// Makes the calls of each function to itself at its end plain ones, which the backends compile as jumps.
pub(crate) fn straighten(program: &mut Program) {
    for (i, f) in program.funcs.iter_mut().enumerate() {
        let mut itself = false;
        ends(&f.body, &f.locals, &mut |g| itself |= g == FuncId(id(i)));
        if itself {
            plain(f);
        }
    }
}

/// One function made of a cycle. Its members have their old numbers and only call it, after their own loop if they have one, and it is
/// called by nothing else.
pub(crate) struct Joined {
    pub(crate) whole: FuncId,
    pub(crate) members: Vec<FuncId>,
    /// The loops that became functions of their own, each with the member that it is of. Only this one and `whole` call them.
    pub(crate) rounds: Vec<(FuncId, FuncId)>,
}

/// Makes one function of each cycle, without those in `runtime`: how often these call each other is bounded, and the allocator should not
/// take longer. If there is none, the program has no more of anything than before.
pub(crate) fn join(program: &mut Program, runtime: &HashSet<FuncId>) -> Vec<Joined> {
    let calls: Vec<Vec<usize>> = program
        .funcs
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let mut out = Vec::new();
            if !runtime.contains(&FuncId(id(i))) {
                ends(&f.body, &f.locals, &mut |g| out.push(g.0 as usize));
            }
            out.sort_unstable();
            out.dedup();
            out
        })
        .collect();
    let one = |members: Vec<usize>| {
        members.iter().for_each(|m| plain(&mut program.funcs[*m]));
        let mut rounds = Vec::new();
        for m in members.iter().filter(|m| calls[**m].contains(m)) {
            let next: Vec<usize> = calls[*m].iter().copied().filter(|g| g != m && members.contains(g)).collect();
            rounds.push((keep_loop(program, *m, &next), FuncId(id(*m))));
        }
        let whole = merge(program, &members, &rounds);
        Joined { whole, members: members.into_iter().map(|m| FuncId(id(m))).collect(), rounds }
    };
    cycles(&calls).into_iter().map(one).collect()
}

/// Whether `body` after `let local = ..` gives just this value, under any number of names: `let r = a(n); let q = r; q`.
fn gives(mut local: LocalId, mut body: &Expr, locals: &[Ty]) -> bool {
    let is = |local: LocalId, e: &Expr| {
        matches!(e, Expr::Local(l) if *l == local) || (matches!(e, Expr::Unit) && locals[local.0 as usize] == Ty::Unit)
    };
    while let Expr::Let { local: next, val, body: rest } = body {
        if !is(local, val) {
            return false;
        }
        (local, body) = (*next, rest);
    }
    is(local, body)
}

/// `f` with `e` for each `let r = e; r` at its end, so that every call that [`ends`] finds stands there itself.
fn plain(f: &mut Func) {
    fn go(e: Expr, locals: &[Ty]) -> Expr {
        match e {
            Expr::Let { local, val, body } if gives(local, &body, locals) => go(*val, locals),
            e => tails(e, &mut |t| go(t, locals)),
        }
    }
    let body = std::mem::replace(&mut f.body, Expr::Unit);
    f.body = go(body, &f.locals);
    drop_unused(f);
}

/// The functions that `e` calls last.
fn ends(e: &Expr, locals: &[Ty], f: &mut dyn FnMut(FuncId)) {
    match e {
        Expr::Call { func, .. } => f(*func),
        Expr::Let { local, val, body } => ends(if gives(*local, body, locals) { val } else { body }, locals, f),
        Expr::Par { body, .. } => ends(body, locals, f),
        Expr::If { then, els, .. } => {
            ends(then, locals, f);
            ends(els, locals, f);
        }
        Expr::Match { arms, .. } => arms.iter().for_each(|a| ends(&a.body, locals, f)),
        _ => {}
    }
}

/// The strongly connected components with more than one node, by Kosaraju's algorithm.
fn cycles(calls: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = calls.len();
    let mut order = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    for start in 0..n {
        let mut stack = vec![(start, 0)];
        if std::mem::replace(&mut seen[start], true) {
            continue;
        }
        while let Some((at, next)) = stack.pop() {
            match calls[at].get(next) {
                Some(&to) => {
                    stack.push((at, next + 1));
                    if !std::mem::replace(&mut seen[to], true) {
                        stack.push((to, 0));
                    }
                }
                None => order.push(at),
            }
        }
    }
    let mut back = vec![Vec::new(); n];
    for (from, all) in calls.iter().enumerate() {
        all.iter().for_each(|&to| back[to].push(from));
    }
    let mut done = vec![false; n];
    let mut out = Vec::new();
    for &start in order.iter().rev() {
        let mut members = Vec::new();
        let mut stack = vec![start];
        while let Some(at) = stack.pop() {
            if !std::mem::replace(&mut done[at], true) {
                members.push(at);
                stack.extend(&back[at]);
            }
        }
        if members.len() > 1 {
            members.sort_unstable();
            out.push(members);
        }
    }
    out
}

/// The function `m` calls itself last, and the functions `next` of its cycle. Its loop becomes a function that says at its end what comes
/// next, and `m` does that. So a round of the loop costs what it did, and only the way out of it is a jump.
fn keep_loop(program: &mut Program, m: usize, next: &[usize]) -> FuncId {
    let ret = program.funcs[m].ret;
    let own = program.funcs[m].params as usize;
    let ty = TypeId(id(program.types.len()));
    let whole = FuncId(id(program.funcs.len()));
    let mut ctors = vec![CtorDef { name: "done".into(), fields: vec![ret] }];
    let mut locals = program.funcs[m].locals[..own].to_vec();
    let result = LocalId(id(locals.len()));
    locals.push(ret);
    let mut arms = vec![MatchArm { binders: vec![result], body: Expr::Local(result) }];
    for g in next {
        let g_fn = &program.funcs[*g];
        let fields = g_fn.locals[..g_fn.params as usize].to_vec();
        let binders: Vec<LocalId> = (locals.len()..locals.len() + fields.len()).map(|l| LocalId(id(l))).collect();
        locals.extend(&fields);
        arms.push(MatchArm { body: Expr::Call { func: FuncId(id(*g)), args: binders.iter().map(|b| Expr::Local(*b)).collect() }, binders });
        ctors.push(CtorDef { name: g_fn.name.clone(), fields });
    }
    let args = (0..own).map(|l| Expr::Local(LocalId(id(l)))).collect();
    let body = Expr::Match { scrut: Box::new(Expr::Call { func: whole, args }), ty, arms, result: ret };
    let f = &mut program.funcs[m];
    let mut looped = Func {
        name: format!("{}.rounds", f.name),
        params: f.params,
        locals: std::mem::replace(&mut f.locals, locals),
        ret: Ty::Data(ty),
        body: Expr::Unit,
    };
    let old = std::mem::replace(&mut f.body, body);
    let end = Ends { me: FuncId(id(m)), whole, ty, next };
    looped.body = end.says(old);
    drop_unused(&mut looped);
    program.types.push(TypeDef { name: looped.name.clone(), ctors });
    program.funcs.push(looped);
    whole
}

/// The ends of a loop that is a function of its own.
struct Ends<'a> {
    me: FuncId,
    whole: FuncId,
    ty: TypeId,
    next: &'a [usize],
}

impl Ends<'_> {
    /// `e`, the end of the function, with a value that says what comes next where a call or the result was.
    fn says(&self, e: Expr) -> Expr {
        match e {
            Expr::Call { func, args } if func == self.me => Expr::Call { func: self.whole, args },
            Expr::Call { func, args } if self.at(func).is_some() => Expr::Ctor { ty: self.ty, ctor: self.at(func).unwrap_or(0), args },
            Expr::Let { .. } | Expr::Par { .. } | Expr::If { .. } | Expr::Match { .. } => {
                let mut e = tails(e, &mut |t| self.says(t));
                if let Expr::If { result, .. } | Expr::Match { result, .. } = &mut e {
                    *result = Ty::Data(self.ty);
                }
                e
            }
            e => Expr::Ctor { ty: self.ty, ctor: 0, args: vec![e] },
        }
    }

    /// The constructor that stands for a call of `f`.
    fn at(&self, f: FuncId) -> Option<u32> {
        self.next.iter().position(|g| *g == f.0 as usize).map(|i| id(i + 1))
    }
}

/// The function that several become.
struct Whole {
    id: FuncId,
    /// The type of each parameter; the first is the number of the function that runs.
    params: Vec<Ty>,
    /// By function: its number, and which parameter each of its own is.
    of: HashMap<FuncId, (i64, Vec<usize>)>,
}

fn merge(program: &mut Program, members: &[usize], rounds: &[(FuncId, FuncId)]) -> FuncId {
    let mut params = vec![Ty::I64];
    let mut of = HashMap::new();
    for (number, m) in members.iter().enumerate() {
        let f = &program.funcs[*m];
        let mut used = vec![false; params.len()];
        used[0] = true;
        let places = f.locals[..f.params as usize].iter().map(|ty| {
            let at = (0..params.len()).find(|i| !used[*i] && params[*i] == *ty).unwrap_or_else(|| {
                params.push(*ty);
                used.push(false);
                params.len() - 1
            });
            used[at] = true;
            at
        });
        let places = places.collect();
        of.insert(FuncId(id(*m)), (number as i64, places));
    }
    let whole = Whole { id: FuncId(id(program.funcs.len())), params, of };
    let mut locals = whole.params.clone();
    let kept: Vec<Expr> = (0..locals.len()).map(|i| Expr::Local(LocalId(id(i)))).collect();
    let mut bodies = Vec::with_capacity(members.len());
    let mut names = Vec::with_capacity(members.len());
    let ret = program.funcs[members[0]].ret;
    for m in members {
        let me = FuncId(id(*m));
        let places = whole.of[&me].1.clone();
        let zeros: Vec<Expr> = whole.params.iter().map(|ty| zero(&program.types, *ty)).collect();
        let f = &mut program.funcs[*m];
        let own = f.params as usize;
        let first = locals.len();
        locals.extend(&f.locals[own..]);
        let mut body = std::mem::replace(&mut f.body, Expr::Unit);
        let loops = rounds.iter().any(|(_, of)| *of == me).then(|| body.clone());
        rename(&mut body, &mut |l| match places.get(l.0 as usize) {
            Some(at) => LocalId(id(*at)),
            None => LocalId(id(l.0 as usize - own + first)),
        });
        bodies.push(whole.jump(body, &kept, &mut locals));
        // What has the old name calls the whole, or first its loop: that often ends with the result, and nothing comes next.
        if let Some(body) = loops {
            f.body = whole.jump(body, &zeros, &mut f.locals);
        } else {
            f.locals.truncate(own);
            f.body = whole.call(me, (0..own).map(|l| Expr::Local(LocalId(id(l)))).collect(), &zeros, &mut f.locals);
        }
        names.push(f.name.clone());
    }
    let body = choose(bodies, 0, ret);
    let mut all = Func { name: names.join("+"), params: id(whole.params.len()), locals, ret, body };
    drop_unused(&mut all);
    program.funcs.push(all);
    whole.id
}

/// Takes out the variables that had the result of a call which is a jump now: a program has none that nothing assigns.
fn drop_unused(f: &mut Func) {
    let own = f.params as usize;
    let mut used = vec![false; f.locals.len()];
    used[..own].fill(true);
    rename(&mut f.body, &mut |l| {
        used[l.0 as usize] = true;
        l
    });
    let mut next = 0;
    let new: Vec<LocalId> = used
        .iter()
        .map(|u| {
            next += usize::from(*u);
            LocalId(id(next.max(1) - 1))
        })
        .collect();
    rename(&mut f.body, &mut |l| new[l.0 as usize]);
    let mut kept = used.iter();
    f.locals.retain(|_| *kept.next().unwrap_or(&true));
}

fn id(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// The body with the number that the first parameter has, where the first of `bodies` has the number `from`.
fn choose(mut bodies: Vec<Expr>, from: i64, result: Ty) -> Expr {
    if bodies.len() == 1 {
        return bodies.remove(0);
    }
    let late = bodies.split_off(bodies.len() / 2);
    let mid = from + bodies.len() as i64;
    let cond = Box::new(Expr::Prim { op: PrimOp::Lt, args: vec![Expr::Local(LocalId(0)), Expr::Int(mid)] });
    Expr::If { cond, then: Box::new(choose(bodies, from, result)), els: Box::new(choose(late, mid, result)), result }
}

/// Some value of the type `ty`, which nothing looks at.
fn zero(types: &[TypeDef], ty: Ty) -> Expr {
    match ty {
        Ty::I64 => Expr::Int(0),
        Ty::Bool => Expr::Bool(false),
        Ty::Unit => Expr::Unit,
        Ty::F64 => Expr::F64(0),
        Ty::V128 | Ty::V256 => {
            let op = Simd { op: SimdOp::Splat, lanes: Lanes::I64, wide: ty == Ty::V256 };
            Expr::Prim { op: PrimOp::Simd(op), args: vec![Expr::Int(0)] }
        }
        // A type has a constructor, and its values are flat: what may be large is behind an address.
        Ty::Data(t) => {
            let args = types[t.0 as usize].ctors[0].fields.iter().map(|f| zero(types, *f)).collect();
            Expr::Ctor { ty: t, ctor: 0, args }
        }
    }
}

impl Whole {
    /// `e`, the end of a function, with its last calls of the functions of the cycle as jumps. A parameter that the next one has no use
    /// for gets the value in `rest`.
    fn jump(&self, e: Expr, rest: &[Expr], locals: &mut Vec<Ty>) -> Expr {
        match e {
            Expr::Call { func, args } if self.of.contains_key(&func) => self.call(func, args, rest, locals),
            e => tails(e, &mut |t| self.jump(t, rest, locals)),
        }
    }

    fn call(&self, func: FuncId, args: Vec<Expr>, rest: &[Expr], locals: &mut Vec<Ty>) -> Expr {
        let (number, places) = &self.of[&func];
        let mut all = rest.to_vec();
        all[0] = Expr::Int(*number);
        let mut lets = Vec::new();
        for (a, at) in args.into_iter().zip(places) {
            all[*at] = match a {
                a @ (Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_)) => a,
                a => {
                    let l = LocalId(id(locals.len()));
                    locals.push(self.params[*at]);
                    lets.push((l, a));
                    Expr::Local(l)
                }
            };
        }
        let jump = Expr::Call { func: self.id, args: all };
        lets.into_iter().rev().fold(jump, |body, (local, val)| Expr::Let { local, val: Box::new(val), body: Box::new(body) })
    }
}
