//! Equal types of one declaration, kept once.
//!
//! The type of `P.p(x, x)` has the type of `x` in it twice, that of a pair of these four times, and so on. As trees, twenty such lines take
//! a million nodes. So an evaluator keeps each *plain* type that `quote` writes: a data type, or a function that lacks arguments, applied to
//! numbers, variables, names and other plain types. Two that are equal are one term, and that term has one value and one type.
//!
//! This decides nothing. What stands here is found again only
//! - by its head and the parts that it has, each a leaf or an entry of this table, in a context of the same length if a variable is in it;
//! - by the address of a term or a value that the table itself holds, so that no other one can have that address;
//! - and with variables only where each of them still is what it was: itself in the evaluation, and of the same type in the context.
//!
//! Each use costs the steps, levels and nodes that the whole type would. So a declaration comes to its limits at the same step with and
//! without this table; it takes less memory and time on the way.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use vow_core::{Mult, Name, Term, TermRef};

use crate::check::{Ctx, Mode, Pos};
use crate::globals::{Fast, Kind};
use crate::term_util::{app, global};
use crate::value::{Ev, Head, Here, Val, V};

/// Smaller types are written and evaluated as they stand: that takes no longer than to look for them.
const LEAST: u64 = 8;

/// The variables in one type. One with more of them is no plain type here: each entry lists its own, and in a chain of types that is work
/// with the square of their number.
const MOST_VARIABLES: usize = 64;

/// A part of a plain type.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Part {
    Int(i64),
    /// By its level.
    Var(usize),
    Name(Name),
    /// By its number in the table.
    Type(usize),
}

/// The length of the context, for a type with variables, the head, and the arguments.
type Key = (Option<usize>, Name, Vec<Part>);

/// What a type checked as at one place.
pub(crate) struct Typed {
    mode: Mode,
    pos: Pos,
    ty: V,
    steps: u64,
    levels: u32,
    /// The type of each of its variables, and how it is bound.
    vars: Vec<(V, Mult)>,
}

pub(crate) struct Same {
    number: usize,
    pub term: TermRef,
    value: V,
    /// The length of the context that `term` is for, if it has variables.
    depth: usize,
    /// The levels of these.
    vars: Vec<usize>,
    /// The nodes of the value written out as a tree, which is how many steps it takes to evaluate or to quote it, and how deep they nest.
    size: u64,
    levels: u32,
    typed: RefCell<Vec<Typed>>,
}

impl Same {
    /// How many nodes it has as a tree, and how deep it is.
    pub(crate) fn extent(&self) -> (u64, u32) {
        (self.size, self.levels)
    }
}

/// The address of a value, and the length of the context where that counts.
type Place = (usize, Option<usize>);

#[derive(Default)]
pub(crate) struct Table {
    all: HashMap<Key, Rc<Same>, Fast>,
    terms: HashMap<usize, Rc<Same>, Fast>,
    /// With each value, so that no other gets its address.
    values: HashMap<Place, (V, Rc<Same>), Fast>,
}

/// Which addresses `Table::terms` may have, by a few of their bits: most terms that are evaluated are not in it.
#[derive(Default)]
pub(crate) struct Sieve([Cell<u64>; 16]);

impl Sieve {
    fn place(at: usize) -> (usize, u64) {
        let n = at >> 4;
        ((n ^ n >> 10) >> 6 & 15, 1 << ((n ^ n >> 10) & 63))
    }
    fn put(&self, at: usize) {
        let (i, bit) = Sieve::place(at);
        self.0[i].set(self.0[i].get() | bit);
    }
    fn may_have(&self, at: usize) -> bool {
        let (i, bit) = Sieve::place(at);
        self.0[i].get() & bit != 0
    }
}

fn address<T>(x: &T) -> usize {
    std::ptr::from_ref(x) as usize
}

impl Ev<'_> {
    /// Whether the application of the global `n` to `count` arguments never computes, whatever they are.
    pub(crate) fn plain_head(&self, n: &Name, count: usize) -> bool {
        match self.global(n).map(|g| &g.kind) {
            Some(Kind::Data { .. }) => true,
            Some(Kind::Fn { arity, .. }) => count < *arity,
            _ => false,
        }
    }

    /// `v`, if it was written in a context of `d` variables before.
    pub(crate) fn written_before(&self, d: usize, v: &V) -> Option<Rc<Same>> {
        let table = self.same.borrow();
        let at = address(&**v);
        table.values.get(&(at, None)).or_else(|| table.values.get(&(at, Some(d)))).map(|(_, s)| s.clone())
    }

    /// The application of the global `n`, a plain head, to `args`, which `v` was written as in a context of `d` variables.
    /// `sp` are the values of `args`. A leaf counts only if it is written as itself: a value can also be written as a variable that
    /// has it (`Ev::folding`), and in another scope that variable is something else.
    pub(crate) fn written_once(&self, d: usize, v: &V, n: &Name, sp: &[V], args: Vec<TermRef>) -> TermRef {
        let whole = |args: Vec<TermRef>| args.into_iter().fold(global(n), app);
        let mut parts = Vec::with_capacity(args.len());
        let (mut vars, mut size, mut levels) = (Vec::new(), 1u64, 0);
        for (a, v) in args.iter().zip(sp) {
            let part = match (&**a, &**v) {
                (Term::Int { value, .. }, Val::Int(_)) => Part::Int(*value),
                (Term::Global { name, .. }, Val::Neu(Head::Global(n), none)) if n == name && none.is_empty() => Part::Name(name.clone()),
                (Term::Var { idx, .. }, v) => {
                    let level = d.checked_sub(*idx as usize + 1).filter(|l| v.is_variable(*l));
                    let Some(level) = level else { return whole(args) };
                    vars.push(level);
                    Part::Var(level)
                }
                (Term::App { .. }, _) => {
                    let table = self.same.borrow();
                    let Some(s) = table.terms.get(&address(&**a)) else {
                        drop(table);
                        return whole(args);
                    };
                    vars.extend_from_slice(&s.vars);
                    (size, levels) = (size + s.size - 1, levels.max(s.levels - 1));
                    Part::Type(s.number)
                }
                _ => return whole(args),
            };
            (size, levels) = (size + 1, levels.max(1));
            parts.push(part);
        }
        vars.sort_unstable();
        vars.dedup();
        if vars.len() > MOST_VARIABLES {
            return whole(args);
        }
        let depth = (!vars.is_empty()).then_some(d);
        let mut table = self.same.borrow_mut();
        let table = &mut *table;
        let number = table.all.len();
        let s = table.all.entry((depth, n.clone(), parts)).or_insert_with(|| {
            let typed = RefCell::default();
            Rc::new(Same { number, term: whole(args), value: v.clone(), depth: d, vars, size, levels: levels + 1, typed })
        });
        if s.number == number {
            table.terms.insert(address(&*s.term), s.clone());
            if size >= LEAST {
                self.sieve.put(address(&*s.term));
            }
        }
        // One that nobody else has does not come again.
        if Rc::strong_count(v) > 1 {
            table.values.insert((address(&**v), depth), (v.clone(), s.clone()));
        }
        s.term.clone()
    }

    /// Takes the steps and levels of `s` but for the one that was taken to come to it. `false` when there are not so many.
    pub(crate) fn pay(&self, s: &Same) -> bool {
        self.budget.deep(s.levels - 1);
        self.budget.charge(s.size - 1);
        !self.budget.spent()
    }

    fn entry(&self, t: &Term) -> Option<Rc<Same>> {
        if !self.sieve.may_have(address(t)) {
            return None;
        }
        self.same.borrow().terms.get(&address(t)).filter(|s| s.size >= LEAST).cloned()
    }

    /// The value of `t`, if it is a term of the table and its variables stand for themselves in `env`. The step for `t` itself is taken.
    pub(crate) fn value_once(&self, env: &Here, t: &Term) -> Option<V> {
        let s = self.entry(t)?;
        let itself = |l: &usize| env.get(s.depth - 1 - l).is_some_and(|v| v.is_variable(*l));
        if !s.vars.iter().all(itself) {
            return None;
        }
        if !self.pay(&s) {
            return Some(crate::value::vbad());
        }
        Some(s.value.clone())
    }

    /// What `t` checked as before, in the same mode and position and with variables of the same types.
    pub(crate) fn typed_once(&self, ctx: &Ctx, t: &Term, mode: Mode, pos: Pos) -> Option<(TermRef, V)> {
        let s = self.entry(t)?;
        let typed = s.typed.borrow();
        let found = typed.iter().find(|y| {
            let same = |(l, (ty, mult)): (&usize, &(V, Mult))| {
                ctx.env[*l].is_variable(*l) && Rc::ptr_eq(&ctx.tys[*l], ty) && ctx.mults[*l] == *mult
            };
            y.mode == mode && y.pos == pos && (s.vars.is_empty() || ctx.depth() == s.depth) && s.vars.iter().zip(&y.vars).all(same)
        })?;
        self.budget.deep(found.levels);
        self.budget.charge(found.steps);
        Some((s.term.clone(), found.ty.clone()))
    }

    /// Keeps that `t` checked as `e` with the type `ty`, and gives the term of the table for `e`, if they are the same.
    pub(crate) fn keep_typed(
        &self,
        ctx: &Ctx,
        t: &Term,
        e: TermRef,
        ty: &V,
        (mode, pos): (Mode, Pos),
        (steps, levels): (u64, u32),
    ) -> TermRef {
        let Some(s) = self.entry(t).filter(|s| same_term(&e, &s.term)) else { return e };
        if !s.vars.is_empty() && ctx.depth() != s.depth {
            return e;
        }
        if s.vars.iter().any(|l| !ctx.env[*l].is_variable(*l)) {
            return e;
        }
        let vars = s.vars.iter().map(|l| (ctx.tys[*l].clone(), ctx.mults[*l])).collect();
        s.typed.borrow_mut().push(Typed { mode, pos, ty: ty.clone(), steps, levels, vars });
        s.term.clone()
    }

    pub(crate) fn may_be_kept(&self, t: &Term) -> bool {
        self.sieve.may_have(address(t))
    }
}

/// Whether two terms are the same applications of names, numbers and variables. Parts that are one term are not looked at.
fn same_term(a: &TermRef, b: &TermRef) -> bool {
    Rc::ptr_eq(a, b)
        || match (&**a, &**b) {
            (Term::App { fun: f, arg: x, .. }, Term::App { fun: g, arg: y, .. }) => same_term(f, g) && same_term(x, y),
            (Term::Global { name: m, .. }, Term::Global { name: n, .. }) => m == n,
            (Term::Int { value: m, .. }, Term::Int { value: n, .. }) => m == n,
            (Term::Var { idx: m, .. }, Term::Var { idx: n, .. }) => m == n,
            _ => false,
        }
}
