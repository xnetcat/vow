//! Facts for the solver, in which everything that is no arithmetic is a number.
//!
//! The solver reads the sums and comparisons of a fact and asks of every other part only whether it is the same as another one: whether the
//! normal forms are the same but for the proofs in them (auto.rs). Written out, a normal form doubles with each variable that is used
//! twice: behind `let w = vec.set(v, i, P.p(a.x, a.y))`, where `a` is `v[i]`, it has that of `v` three times, and after the next such `let`
//! nine times. The values share these parts. So this file gives each part a number without writing it, and remembers the number of a
//! value that is used in several places. What takes steps then is how many parts there are, and not how large they are when written.
//!
//! Why two parts with the same number have the same normal form but for proofs:
//! - A number stands for one row of numbers in [`Numbers::nodes`]: what kind of term it is, its names and constants, and the numbers of
//!   its parts. Each kind has a tag of its own and a fixed order, so the row says what the term is. Rows are compared, not hashes.
//! - What is left out of a row is what `hash::term_bytes_without` leaves out: names of binders, and the arguments that are proofs.
//! - A variable of the context is written by its level and one that is bound inside by its distance from there. A closure is opened with a
//!   variable of a level that no context has ([`INSIDE`]), so the two cannot be taken for each other. So the number depends on
//!   the value and, if the value has a variable bound around it, on how many of these there are: that is the key of [`Numbers::seen`].
//!   It does not depend on the context, its length, or what is folded. The same level in another context is another variable, but a number
//!   is compared only with those of the same question, which has one context.
//! - A value is found by its address. The table holds it, so that no other one can have that address, and a value does not change.
//!   What a value unfolds to follows from the globals, and an evaluator has one set of them.
//!
//! A number is never given twice, also after the tables were emptied. So what was written before can only be taken for something else
//! than what is the same, and a fact that is not recognised proves nothing.

use std::collections::HashMap;
use std::rc::Rc;

use vow_core::builtins::BOOL;
use vow_core::{Arm, Motive, Mult, Name, Span, Term, TermRef};

use crate::auto::{opens, proofs_of};
use crate::globals::Fast;
use crate::term_util::{app, global, mk, var};
use crate::value::{vvar, Clo, Ev, Head, Stuck, Val, NUMBERED, QUOTE_LIMIT, V};

/// The level of the outermost variable that is bound inside of what is numbered. The context has less variables: each takes a step. It fits
/// where a `usize` has 32 bits, in the browser.
const INSIDE: usize = 1 << 30;

/// The most values that are remembered, and the most rows that a new question begins with.
const MOST_SEEN: usize = 1 << 18;
const MOST_NODES: usize = 1 << 19;

/// What stands in a row for an argument that is a proof. No part has this number.
const PROOF: u32 = 0;

/// What a row begins with.
#[derive(Clone, Copy)]
enum Tag {
    Free,
    Bound,
    Global,
    Type,
    Own,
    Str,
    Int,
    Float,
    Auto,
    Pi,
    Lam,
    Eq,
    Refl,
    Elim,
    CallOf,
    Call,
    Match,
    Law,
    /// A `match` that is what a call came to, as this call.
    Came,
}

/// The number of a part, and what it mentions.
#[derive(Clone, Copy, Default)]
struct Number {
    id: u32,
    /// The variables bound around it, a bit for each, the outermost first. The last bit is for all from there on.
    bound: u64,
    /// One more than the largest level of a variable of the context.
    free: usize,
    /// Whether there is something in it that is no term. Then it has no number.
    hole: bool,
}

impl Number {
    /// Notes what the part `n` of this one mentions.
    fn with(&mut self, n: Number) {
        self.bound |= n.bound;
        self.free = self.free.max(n.free);
        self.hole |= n.hole;
    }
}

/// The bit for the variable number `i` of those that are bound inside. All from 63 on share one. So where more than 63 are bound around a part,
/// it can seem to mention a proof that is bound further in or next to it. The translation then takes the whole `match` for an unknown, and
/// a right proof can be missed. Nothing false follows.
fn bit(i: usize) -> u64 {
    1 << i.min(63)
}

/// The bits for the first `n`.
fn first(n: u32) -> u64 {
    if n > 63 {
        u64::MAX
    } else {
        (1 << n) - 1
    }
}

#[derive(Default)]
pub(crate) struct Numbers {
    nodes: HashMap<Box<[u32]>, u32, Fast>,
    names: HashMap<Name, u32, Fast>,
    texts: HashMap<Rc<[u8]>, u32, Fast>,
    /// What a value has for a number, by its address, below so many variables that are bound around it; 0 for one that mentions none of
    /// them. And whether it was numbered `shortly`.
    seen: HashMap<(usize, u32, bool), (V, Number), Fast>,
    /// Whether a call that came to a stop is numbered as this call, and not as the `match` where it stopped ([`Ev::call_with_name`]).
    shortly: bool,
    /// The rows that are being put together.
    row: Vec<u32>,
    /// The last number.
    last: u32,
    /// How often the tables were emptied.
    round: u32,
    #[cfg(test)]
    written: tests::Written,
}

impl Numbers {
    /// What has a number in this round has it until the next one.
    pub fn round(&self) -> u32 {
        self.round
    }

    fn name(&mut self, n: &Name) -> u32 {
        if let Some(i) = self.names.get(n) {
            return *i;
        }
        self.last += 1;
        self.names.insert(n.clone(), self.last);
        self.last
    }

    fn remember(&mut self, at: (usize, u32, bool), v: &V, n: Number) {
        if self.seen.len() >= MOST_SEEN {
            self.seen.clear();
        }
        self.seen.insert(at, (v.clone(), n));
    }

    fn text(&mut self, s: &Rc<[u8]>) -> u32 {
        if let Some(i) = self.texts.get(s) {
            return *i;
        }
        self.last += 1;
        self.texts.insert(s.clone(), self.last);
        self.last
    }
}

/// The variables that are defined as a call of a global, for [`Ev::call_with_name`].
#[derive(Default)]
pub(crate) struct Calls {
    /// The outermost one comes first.
    all: Vec<(usize, V)>,
    /// A bit for the name of each of the functions called, which others can have too.
    functions: u64,
    /// The functions whose calls are in `levels`.
    found: Vec<Name>,
    /// The outermost variable with this number.
    levels: HashMap<u32, usize, Fast>,
    /// When they got the numbers.
    round: u32,
}

/// The function that `v` calls, if the solver does not read the call.
fn function(v: &Val) -> Option<&Name> {
    match v {
        Val::Neu(Head::Global(f), sp) if !sp.is_empty() && !opens(f, sp.len()) => Some(f),
        _ => None,
    }
}

fn function_bit(f: &Name) -> u64 {
    bit((f.len() * 7 + usize::from(*f.as_bytes().last().unwrap_or(&0))) % 64)
}

impl Calls {
    pub fn add(&mut self, level: usize, v: &V) {
        if let Some(f) = function(v) {
            self.functions |= function_bit(f);
            self.all.push((level, v.clone()));
        }
    }
}

/// The steps that a declaration has for finding names at first, and how many more it gets for each call that is written shortly.
pub(crate) const NAMING: usize = 1 << 16;
const NAMING_MORE: usize = 4;

impl Ev<'_> {
    /// The level of the outermost variable that is defined as a call equal to `v` but for proofs, and not as the value `v` itself.
    /// `vec.len_set(v, i, x)` speaks of a `vec.set(v, i, x)` of its own, and behind `let w = vec.set(v, i, x)` its type is to be about `w`.
    /// The short form is for what is too large when it is computed, so the calls in the two are compared as calls.
    ///
    /// Each part of a call can be one, and to number it can take many steps. So all of this takes at most some times the steps of what is written
    /// ([`NAMING`]). Where they do not suffice, the call is written as a call.
    pub(crate) fn call_with_name(&self, v: &V) -> Option<usize> {
        let left = self.naming.get().saturating_add(NAMING_MORE);
        self.naming.set(left);
        let f = function(v)?;
        if self.calls.borrow().functions & function_bit(f) == 0 {
            return None;
        }
        self.numbers.borrow_mut().shortly = true;
        let found = self.find_call(f, v);
        self.numbers.borrow_mut().shortly = false;
        found
    }

    fn find_call(&self, f: &Name, v: &V) -> Option<usize> {
        let calls = &mut *self.calls.borrow_mut();
        let round = self.numbers.borrow().round;
        if calls.round != round {
            (calls.round, calls.found, calls.levels) = (round, Vec::new(), HashMap::default());
        }
        if !calls.found.contains(f) {
            calls.found.push(f.clone());
            for (level, x) in calls.all.iter().filter(|(_, x)| function(x) == Some(f)) {
                if let Some(id) = self.short_number(x) {
                    calls.levels.entry(id).or_insert(*level);
                }
            }
        }
        calls.levels.get(&self.short_number(v)?).copied()
    }

    /// The number of `v` while `shortly` is set. One value takes at most a quarter of the steps that are left, so others get names, too.
    fn short_number(&self, v: &V) -> Option<u32> {
        let (left, fuel) = (self.naming.get(), self.fuel.get());
        self.fuel.set(left / 4);
        let n = self.number(0, v, true);
        #[cfg(test)]
        n.iter().for_each(|n| tests::compare(self, 0, v, *n, true));
        let unused = self.fuel.replace(fuel);
        self.naming.set(left - (left / 4 - unused));
        if n.is_none() && unused == 0 {
            // It would not suffice the next time.
            let none = Number { hole: true, ..Number::default() };
            self.numbers.borrow_mut().remember((Rc::as_ptr(v) as usize, 0, true), v, none);
        }
        n.filter(|n| !n.hole).map(|n| n.id)
    }

    /// Before the first fact of a question is written: what one question compares was numbered in one round.
    pub(crate) fn begin_question(&self) {
        let mut n = self.numbers.borrow_mut();
        if n.nodes.len() > MOST_NODES {
            *n = Numbers { last: n.last, round: n.round + 1, ..Numbers::default() };
        }
    }

    /// `v`, an equation or a number in a context of `d` variables, as the solver needs it: with its arithmetic in normal form and a number for each
    /// other part. During `folding` and for messages it is `quote`.
    pub(crate) fn quote_fact(&self, d: usize, v: &V) -> Option<TermRef> {
        if self.form() != NUMBERED {
            return self.quote(d, v);
        }
        let saved = self.fuel.replace(QUOTE_LIMIT);
        let r = self.open(d, 0, v);
        self.fuel.set(saved);
        #[cfg(test)]
        tests::compare_fact(self, d, v, r.as_ref());
        r
    }

    /// Begins with one more value, if there are steps left and a bounded look may go deeper (`Ev::quote_small`). Each value that is looked at takes
    /// fuel, also one that has a number: a closure gives other values each time, so a large tree can have few different parts.
    fn enter_part(&self) -> bool {
        let Some(fuel) = self.fuel.get().checked_sub(1) else { return false };
        self.fuel.set(fuel);
        self.budget.depth.get() <= self.deepest.get() && self.budget.enter()
    }

    /// `v`, below `k` variables that are bound around it, with its arithmetic written. This part is a tree for the solver too, so nothing in it
    /// is remembered.
    fn open(&self, d: usize, k: u32, v: &V) -> Option<TermRef> {
        if !self.enter_part() {
            return None;
        }
        let t = self.open_here(d, k, v);
        self.budget.leave();
        t
    }

    fn open_here(&self, d: usize, k: u32, v: &V) -> Option<TermRef> {
        Some(match &**v {
            Val::Int(value) => mk(Term::Int { value: *value, span: Span::NONE }),
            Val::Eq(ty, a, b) => {
                mk(Term::Eq { ty: self.open(d, k, ty)?, lhs: self.open(d, k, a)?, rhs: self.open(d, k, b)?, span: Span::NONE })
            }
            Val::Neu(Head::Global(n), sp) if sp.is_empty() => global(n),
            Val::Neu(Head::Global(n), sp) if opens(n, sp.len()) => {
                let mut t = global(n);
                for a in &sp[..2] {
                    t = app(t, self.open(d, k, a)?);
                }
                match sp.get(2) {
                    // The translation drops the proof that a divisor is not 0.
                    Some(p) => app(t, if self.number(k, p, false)?.hole { hole() } else { mk(Term::Auto { span: Span::NONE }) }),
                    None => t,
                }
            }
            Val::Neu(Head::Match(m), sp) if sp.is_empty() && is_choice(m) => {
                let inner = k + u32::from(m.eq_name.is_some());
                let proof = [vvar(INSIDE + k as usize)];
                let mut arms = Vec::with_capacity(2);
                for a in &m.arms {
                    let body = self.open(d, inner, &self.inst_n(&a.body, &proof[..(inner - k) as usize]))?;
                    arms.push(Arm { ctor: a.ctor.clone(), binders: Vec::new(), mults: Vec::new(), body, span: a.span });
                }
                let motive = self.part(d, k + 1, &self.inst(&m.motive, vvar(INSIDE + k as usize)))?;
                mk(Term::Match {
                    scrut: self.open(d, k, &m.scrut)?,
                    scrut_ty: Some(global(BOOL)),
                    eq_name: m.eq_name.clone(),
                    motive: Some(Motive { name: m.motive_name.clone(), body: motive }),
                    arms,
                    borrow: m.borrow,
                    span: Span::NONE,
                })
            }
            Val::Neu(Head::Var(l), sp) if sp.is_empty() && *l < d => var(u32::try_from(d - 1 - l).ok()?.checked_add(k)?),
            _ => return self.part(d, k, v),
        })
    }

    /// What stands for `v`: its number, applied to those of the `k` variables bound around it that it mentions. They are all proofs, and
    /// the translation asks whether they are mentioned. No value is written as `LeftOut` applied to something, so nothing else looks like
    /// this.
    fn part(&self, d: usize, k: u32, v: &V) -> Option<TermRef> {
        let n = self.number(k, v, true)?;
        #[cfg(test)]
        tests::compare(self, k, v, n, false);
        if n.hole || n.free > d {
            return Some(hole());
        }
        let name = app(mk(Term::LeftOut { span: Span::NONE }), mk(Term::Int { value: i64::from(n.id), span: Span::NONE }));
        if n.bound == 0 {
            return Some(name);
        }
        Some((0..k).filter(|i| n.bound & bit(*i as usize) != 0).fold(name, |t, i| app(t, var(k - 1 - i))))
    }

    /// The number of `v`, below `k` variables that are bound around it. `side`: whether it is a side of a fact or the like, which nothing
    /// remembered holds.
    fn number(&self, k: u32, v: &V, side: bool) -> Option<Number> {
        if !self.enter_part() {
            return None;
        }
        let from = self.numbers.borrow().row.len();
        let n = self.number_here(k, v, side);
        self.numbers.borrow_mut().row.truncate(from);
        self.budget.leave();
        n
    }

    fn number_here(&self, k: u32, v: &V, side: bool) -> Option<Number> {
        let leaf = match &**v {
            Val::Type(_) | Val::Own | Val::Int(_) | Val::Str(_) | Val::Float(_) => true,
            Val::Neu(h, sp) => sp.is_empty() && !matches!(h, Head::Match(_) | Head::Elim(_) | Head::Law(_)),
            Val::Pi(..) | Val::Lam(..) | Val::Eq(..) | Val::Refl(..) => false,
        };
        let (at, shortly) = (Rc::as_ptr(v) as usize, self.numbers.borrow().shortly);
        if !leaf {
            let seen = &self.numbers.borrow().seen;
            if let Some((_, n)) = seen.get(&(at, 0, shortly)).or_else(|| if k > 0 { seen.get(&(at, k, shortly)) } else { None }) {
                return Some(*n);
            }
        }
        let from = self.numbers.borrow().row.len();
        let mut n = Number::default();
        self.put_parts(k, v, &mut n)?;
        // What is bound inside of it is not around it.
        n.bound &= first(k);
        let numbers = &mut *self.numbers.borrow_mut();
        let row = &numbers.row[from..];
        n.id = match numbers.nodes.get(row) {
            Some(id) => *id,
            None => {
                let id = numbers.last.checked_add(1)?;
                numbers.last = id;
                numbers.nodes.insert(row.into(), id);
                id
            }
        };
        // Another one that is held in one place only is found with what holds it.
        if !leaf && (side || Rc::strong_count(v) > 1) {
            numbers.remember((at, if n.bound == 0 { 0 } else { k }, shortly), v, n);
        }
        Some(n)
    }

    fn put(&self, x: u32) {
        self.numbers.borrow_mut().row.push(x);
    }

    fn put_name(&self, name: &Name) {
        let mut n = self.numbers.borrow_mut();
        let id = n.name(name);
        n.row.push(id);
    }

    fn put_long(&self, x: u64) {
        // Both halves.
        self.put(x as u32);
        self.put((x >> 32) as u32);
    }

    /// Adds the number of `v`, a part of `of`, to the row.
    fn put_part(&self, k: u32, v: &V, of: &mut Number) -> Option<()> {
        let n = self.number(k, v, false)?;
        of.with(n);
        self.put(n.id);
        Some(())
    }

    /// The same for what the closure `c` gives below `n` more variables.
    fn put_below(&self, k: u32, c: &Clo, n: usize, of: &mut Number) -> Option<()> {
        let inside = |i: usize| vvar(INSIDE + k as usize + i);
        let v = self.inst_n(c, &(0..n).map(inside).collect::<Vec<_>>());
        self.put_part(k.checked_add(u32::try_from(n).ok()?)?, &v, of)
    }

    /// Adds the row of `v`.
    fn put_parts(&self, k: u32, v: &V, n: &mut Number) -> Option<()> {
        let tag = |t: Tag| self.put(t as u32);
        match &**v {
            Val::Type(level) => {
                tag(Tag::Type);
                self.put(*level);
            }
            Val::Own => tag(Tag::Own),
            Val::Str(bytes) => {
                tag(Tag::Str);
                let mut numbers = self.numbers.borrow_mut();
                let id = numbers.text(bytes);
                numbers.row.push(id);
            }
            Val::Int(i) => {
                tag(Tag::Int);
                self.put_long(*i as u64);
            }
            Val::Float(bits) => {
                tag(Tag::Float);
                self.put_long(*bits);
            }
            Val::Pi(mult, _, dom, c) | Val::Lam(mult, _, dom, c) => {
                tag(if matches!(&**v, Val::Pi(..)) { Tag::Pi } else { Tag::Lam });
                // `Many` and `Linear` differ in the type alone.
                self.put(match mult {
                    Mult::Ghost => 0,
                    Mult::Many | Mult::Linear => 1,
                    Mult::Ref => 2,
                });
                self.put_part(k, dom, n)?;
                self.put_below(k, c, 1, n)?;
            }
            Val::Eq(ty, a, b) => {
                tag(Tag::Eq);
                [ty, a, b].into_iter().try_for_each(|x| self.put_part(k, x, n))?;
            }
            Val::Refl(ty, a) => {
                tag(Tag::Refl);
                [ty, a].into_iter().try_for_each(|x| self.put_part(k, x, n))?;
            }
            Val::Neu(h, sp) if sp.is_empty() => self.put_head(k, h, n)?,
            Val::Neu(h, sp) => {
                if let Head::Global(name) = h {
                    tag(Tag::CallOf);
                    self.put_name(name);
                } else {
                    // The head has a row of its own.
                    let head = self.number(k, &Rc::new(Val::Neu(h.clone(), Vec::new())), false)?;
                    n.with(head);
                    tag(Tag::Call);
                    self.put(head.id);
                }
                self.put_args(k, if let Head::Global(name) = h { Some(name) } else { None }, sp, n)?;
            }
        }
        Some(())
    }

    /// Adds the numbers of the arguments of a call of this global, or of something else.
    fn put_args(&self, k: u32, of: Option<&Name>, args: &[V], n: &mut Number) -> Option<()> {
        let proofs = of.map(|name| proofs_of(self.g, name));
        for (i, a) in args.iter().enumerate() {
            if proofs.as_ref().is_some_and(|p| p.get(i) == Some(&true)) {
                n.with(self.number(k, a, false)?);
                self.put(PROOF);
            } else {
                self.put_part(k, a, n)?;
            }
        }
        Some(())
    }

    fn put_head(&self, k: u32, h: &Head, n: &mut Number) -> Option<()> {
        let tag = |t: Tag| self.put(t as u32);
        let shortly = self.numbers.borrow().shortly;
        if let (Head::Match(m), true) = (h, shortly) {
            // The same call has the same value. Two calls can have one, too, and are then taken for two.
            if let Some((name, args)) = &m.call {
                tag(Tag::Came);
                self.put_name(name);
                return self.put_args(k, Some(name), args, n);
            }
        }
        match h {
            Head::Var(l) => match l.checked_sub(INSIDE) {
                Some(i) => {
                    tag(Tag::Bound);
                    let i = u32::try_from(i).ok()?;
                    self.put(k.checked_sub(i)?);
                    n.bound |= bit(i as usize);
                }
                None => {
                    tag(Tag::Free);
                    self.put(u32::try_from(*l).ok()?);
                    n.free = n.free.max(l + 1);
                }
            },
            Head::Global(name) => {
                tag(Tag::Global);
                self.put_name(name);
            }
            Head::Auto => tag(Tag::Auto),
            Head::Hole | Head::Bad => n.hole = true,
            // `written_law` adds what follows from the name and the arguments.
            Head::Law(l) => {
                tag(Tag::Law);
                self.put_name(&l.name);
                self.put_name(&l.member);
                l.args.iter().try_for_each(|a| self.put_part(k, a, n))?;
            }
            Head::Elim(parts) => {
                tag(Tag::Elim);
                parts.iter().try_for_each(|x| self.put_part(k, x, n))?;
            }
            Head::Match(m) => {
                tag(Tag::Match);
                let has_eq = m.eq_name.is_some();
                self.put(u32::from(has_eq));
                self.put_part(k, &m.scrut, n)?;
                self.put_part(k, &m.scrut_ty, n)?;
                self.put_below(k, &m.motive, 1, n)?;
                for a in &m.arms {
                    self.put_name(&a.ctor);
                    self.put(u32::try_from(a.binders.len()).ok()?);
                    self.put_below(k, &a.body, a.binders.len() + usize::from(has_eq), n)?;
                }
            }
        }
        Some(())
    }
}

fn hole() -> TermRef {
    mk(Term::Hole { span: Span::NONE })
}

/// Whether `m` is a `match` on a `Bool` that the translation reads (`auto::on_bool`).
fn is_choice(m: &Stuck) -> bool {
    let on_bool = matches!(&*m.scrut_ty, Val::Neu(Head::Global(n), sp) if **n == *BOOL && sp.is_empty());
    on_bool && m.arms.len() == 2 && m.arms.iter().all(|a| a.binders.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::globals::Globals;
    use crate::hash::term_bytes_without;
    use crate::instances::Law;
    use crate::value::{vglobal, Budget, StuckArm};
    use vow_core::builtins::{I64, I64_ADD, I64_LT};

    /// Functions that come to a stop at a truth value, one that calls them, and one with a proof among its arguments that no body opens.
    fn globals() -> Globals {
        let source = "fn pick(b: Bool) -> i64 { match b { true => 1, false => 2 } }
            fn twice(b: Bool, c: Bool) -> i64 { match b { true => pick(c), false => pick(b) } }
            fn kcip(b: Bool) -> i64 { match b { true => 2, false => 1 } }
            fn same(b: Bool) -> i64 { match b { true => 1, false => 2 } }
            type T { t(n: i64, h: Eq(Bool, i64.lt(n, 9), true), m: i64) }";
        let mut names = vow_syntax::Globals::with_builtins();
        let options = vow_syntax::ParseOptions { allow_builtin: false, visible: None };
        let mut env = crate::Env::new();
        for d in vow_syntax::parse_file(&mut names, 0, source, &options).expect("it parses") {
            env.check_decl(&d).expect("the kernel accepts it");
        }
        env.globals
    }

    /// An evaluator that can write as much as it likes.
    fn writer(g: &Globals) -> Ev<'_> {
        let ev = Ev::with_budget(g, Budget::new(u64::MAX));
        ev.fuel.set(usize::MAX);
        ev
    }

    /// What was written for each number, and the number of what was written; and the same for the numbers of short forms.
    #[derive(Default)]
    pub(super) struct Written {
        terms: HashMap<(u32, bool), (TermRef, Vec<u8>)>,
        numbers: HashMap<Vec<u8>, u32>,
    }

    thread_local! {
        /// How many numbers and facts were compared with what they stand for, while this is done.
        static COMPARED: std::cell::Cell<Option<[u64; 2]>> = const { std::cell::Cell::new(None) };
    }

    fn compared(what: usize) {
        let mut all = COMPARED.get().expect("only then");
        all[what] += 1;
        COMPARED.set(Some(all));
    }

    /// What is larger is not compared.
    const LARGE: usize = 100_000;

    /// The bytes of `v`, written as before there were numbers, by an evaluator that remembers nothing.
    fn written_out(ev: &Ev, d: usize, v: &V) -> Option<(TermRef, Vec<u8>)> {
        let t = Ev::new(ev.g).quote_max(d, v, LARGE)?;
        let bytes = term_bytes_without(&t, &|n| proofs_of(ev.g, n));
        Some((t, bytes))
    }

    /// Checks that the number of `v` stands for what `v` is when it is written, and for nothing else. A short form is not the only one of a value.
    pub(super) fn compare(ev: &Ev, k: u32, v: &V, n: Number, shortly: bool) {
        if COMPARED.get().is_none() || n.hole {
            return;
        }
        let Some((t, _)) = written_out(ev, INSIDE + k as usize, v) else { return };
        let mut mentioned = 0;
        crate::term_util::walk(&t, 0, &mut |t, below| {
            if let Term::Var { idx, .. } = t {
                mentioned |= idx.checked_sub(below).filter(|i| *i < k).map_or(0, |i| bit((k - 1 - i) as usize));
            }
        });
        assert!(mentioned == n.bound || k > 63, "{mentioned:b} {:b} {t:?}", n.bound);
        // A variable of the context has the same index now, however many are bound around `v`.
        let t = crate::term_util::map_free(&t, 0, &|i| if i < k { i } else { i - k });
        let bytes = term_bytes_without(&t, &|n| proofs_of(ev.g, n));
        let written = &mut ev.numbers.borrow_mut().written;
        let first = &written.terms.entry((n.id, shortly)).or_insert_with(|| (t.clone(), bytes.clone())).1;
        assert!(*first == bytes, "one number for {t:?} and {:?}", written.terms[&(n.id, shortly)].0);
        if !shortly {
            assert_eq!(*written.numbers.entry(bytes).or_insert(n.id), n.id, "two numbers for {t:?}");
        }
        compared(0);
    }

    /// Checks that the fact `r` for `v` is what `v` is when it is written, once each number in it is what it stands for.
    pub(super) fn compare_fact(ev: &Ev, d: usize, v: &V, r: Option<&TermRef>) {
        let Some(r) = r.filter(|_| COMPARED.get().is_some()) else { return };
        let Some((_, bytes)) = written_out(ev, d, v) else { return };
        let numbers = ev.numbers.borrow();
        if let Some(t) = filled(&numbers.written, d, 0, r) {
            assert!(term_bytes_without(&t, &|n| proofs_of(ev.g, n)) == bytes, "{r:?} for {t:?}");
            compared(1);
        }
    }

    /// `t`, below `k` bound variables, with its numbers written out. `None` if one of them was too large.
    fn filled(w: &Written, d: usize, k: u32, t: &TermRef) -> Option<TermRef> {
        let (head, args) = crate::term_util::spine(t);
        if let (Term::LeftOut { .. }, Some((id, _))) = (head, args.first()) {
            let Term::Int { value, .. } = &***id else { panic!("{t:?}") };
            let whole = &w.terms.get(&(u32::try_from(*value).expect("a number"), false))?.0;
            let first = u32::try_from(INSIDE - d).expect("they fit");
            // The same number can have been written with another proof, which is left out of it and may be bound further in than `t` is.
            return Some(crate::term_util::map_free(whole, 0, &|i| if i < first { i } else { i - first + k }));
        }
        let go = |t: &TermRef| filled(w, d, k, t);
        Some(match &**t {
            Term::App { fun, arg, span } => mk(Term::App { fun: go(fun)?, arg: go(arg)?, span: *span }),
            Term::Eq { ty, lhs, rhs, span } => mk(Term::Eq { ty: go(ty)?, lhs: go(lhs)?, rhs: go(rhs)?, span: *span }),
            Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } => {
                let motive = motive.as_ref()?;
                let inner = k + u32::from(eq_name.is_some());
                let arms = arms.iter().map(|a| Some(Arm { body: filled(w, d, inner, &a.body)?, ..a.clone() }));
                mk(Term::Match {
                    scrut: go(scrut)?,
                    scrut_ty: scrut_ty.clone(),
                    eq_name: eq_name.clone(),
                    motive: Some(Motive { name: motive.name.clone(), body: filled(w, d, k + 1, &motive.body)? }),
                    arms: arms.collect::<Option<_>>()?,
                    borrow: *borrow,
                    span: *span,
                })
            }
            _ => t.clone(),
        })
    }

    /// Every number that the kernel gives while it checks these files of the library, and a chain of changes of a vector. With `VOW_NUMBERS`
    /// other files, which come after these.
    #[test]
    fn numbers_in_the_library() {
        crate::with_big_stack(|| {
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
            let more = std::env::var("VOW_NUMBERS").unwrap_or_default();
            let names = ["builtins", "std", "operators", "eq", "vec", "option", "list", "fun"];
            let mut files: Vec<(String, bool)> = Vec::new();
            for f in names.iter().map(|n| format!("std/{n}.vow")).chain(more.split_whitespace().map(String::from)) {
                files.push((std::fs::read_to_string(root.join(&f)).unwrap_or_else(|e| panic!("{f}: {e}")), true));
            }
            let set = |to: &str, v: &str, i: &str, x: &str| {
                format!("let {to} = vec.set({v}, {i}, {x}); ghost let _ = vec.len_set(Rec, {v}, {i}, {x});")
            };
            let chain = format!(
                "type Rec {{ rec(x: i64, y: i64) }}
                proc chain(v: vec.Vec(Rec)) -> vec.Vec(Rec) {{
                  let n = vec.len(v);
                  if 1 < n {{ let a = v[0]; let b = v[1]; {} let c = w[0]; {} let d = z[1]; {} y }} else {{ v }}
                }}",
                set("w", "v", "0", "Rec.rec(a.x +% b.y, i64.xor(a.y, b.x))"),
                set("z", "w", "1", "Rec.rec(c.x +% c.y, (if c.y < b.y { c.x } else { b.x }))"),
                set("y", "z", "0", "Rec.rec(d.y, d.x +% c.x)"),
            );
            files.push((chain, false));
            let (mut names, mut env) = (vow_syntax::Globals::with_builtins(), crate::Env::new());
            COMPARED.set(Some([0; 2]));
            for (i, (text, library)) in files.iter().enumerate() {
                let options = vow_syntax::ParseOptions { allow_builtin: *library, visible: None };
                for d in vow_syntax::parse_file(&mut names, i as u32, text, &options).unwrap_or_else(|e| panic!("{i}: {e:?}")) {
                    env.check_decl(&d).unwrap_or_else(|e| panic!("{}: {e:?}", d.name()));
                }
            }
            let [numbers, facts] = COMPARED.take().expect("it was set");
            println!("{numbers} numbers and {facts} facts compared");
            assert!(numbers > 1_000 && facts > 500, "{numbers} {facts}");
        });
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 11) as usize % n
        }
    }

    /// The variables of the context: numbers, truth values and proofs.
    const KINDS: [[u32; 2]; 3] = [[0, 1], [2, 3], [4, 5]];

    /// A number in scope of six variables of the context and `k` numbers behind them.
    fn number(r: &mut Rng, k: u32, depth: u32) -> TermRef {
        let call = |f: &str, args: &[TermRef]| args.iter().fold(global(f), |f, a| app(f, a.clone()));
        if depth == 0 || r.below(6) == 0 {
            return match r.below(3) {
                0 => mk(Term::Int { value: r.below(3) as i64, span: Span::NONE }),
                1 if k > 0 => var(r.below(k as usize) as u32),
                _ => outer(r, 0, k),
            };
        }
        let d = depth - 1;
        match r.below(7) {
            0 => call(I64_ADD, &[number(r, k, d), number(r, k, d)]),
            1 => call("pick", &[truth(r, k, d)]),
            2 => call("twice", &[truth(r, k, d), truth(r, k, d)]),
            3 => call("T.t", &[number(r, k, d), outer(r, 2, k), number(r, k, d)]),
            // The variable is used in several places, so they share its value.
            4 => mk(Term::Let {
                mult: Mult::Many,
                name: "x".into(),
                ty: None,
                val: number(r, k, d),
                body: number(r, k + 1, depth),
                span: Span::NONE,
                run: Default::default(),
            }),
            5 => mk(Term::Lam {
                mult: if r.below(2) == 0 { Mult::Many } else { Mult::Ghost },
                name: if r.below(2) == 0 { "x" } else { "y" }.into(),
                dom: global(I64),
                body: number(r, k + 1, d),
                span: Span::NONE,
            }),
            _ => mk(Term::Eq { ty: global(I64), lhs: number(r, k, d), rhs: number(r, k, d), span: Span::NONE }),
        }
    }

    fn outer(r: &mut Rng, kind: usize, k: u32) -> TermRef {
        var(5 - KINDS[kind][r.below(2)] + k)
    }

    fn truth(r: &mut Rng, k: u32, depth: u32) -> TermRef {
        if r.below(3) == 0 {
            let (a, b) = (number(r, k, depth), number(r, k, depth));
            return app(app(global(I64_LT), a), b);
        }
        outer(r, 1, k)
    }

    /// Two values have the same number if and only if their normal forms are the same but for proofs, whatever has a number before them, in
    /// whichever order they come and however they share their parts.
    #[test]
    fn a_number_is_a_normal_form() {
        let g = globals();
        let ev = writer(&g);
        let env: Vec<V> = (0..6).map(vvar).collect();
        let mut r = Rng(0x9e37_79b9_7f4a_7c15);
        let (mut written, mut numbers) = (HashMap::new(), HashMap::new());
        let (mut all, mut again, mut shared) = (0, 0, 0);
        for _ in 0..6_000 {
            let t = number(&mut r, 0, 3);
            let v = ev.eval(&env, &t);
            let Some(normal) = ev.quote_max(6, &v, 5_000) else { continue };
            let bytes = term_bytes_without(&normal, &|n| proofs_of(&g, n));
            let n = ev.part(6, 0, &v).expect("enough steps");
            let Term::App { fun, arg, .. } = &*n else { panic!("{n:?}") };
            let (Term::LeftOut { .. }, Term::Int { value, .. }) = (&**fun, &**arg) else { panic!("{n:?}") };
            all += 1;
            again += usize::from(written.contains_key(&bytes));
            assert_eq!(*written.entry(bytes.clone()).or_insert(*value), *value, "two numbers for {normal:?}");
            assert_eq!(*numbers.entry(*value).or_insert_with(|| bytes.clone()), bytes, "one number for {normal:?} and another");
            shared += usize::from(Rc::strong_count(&v) > 1);
        }
        assert!(all > 5_000 && again > 1_000 && written.len() > 1_000 && shared > 1_000, "{all} {again} {} {shared}", written.len());
    }

    fn call(f: &str, args: &[&V]) -> V {
        Rc::new(Val::Neu(Head::Global(f.into()), args.iter().map(|a| (*a).clone()).collect()))
    }

    /// The same address below another number of bound variables, and a variable of the context next to one that is bound.
    #[test]
    fn a_bound_variable_is_no_other_one() {
        let g = Globals::default();
        let ev = writer(&g);
        let id = |k: u32, v: &V| ev.number(k, v, true).expect("enough steps").id;
        let (outer, inner) = (call("f", &[&vvar(0)]), call("f", &[&vvar(INSIDE)]));
        assert_ne!(id(1, &outer), id(1, &inner));
        // The outermost of one variable is the next one of it, and of two the one behind that.
        assert_ne!(id(1, &inner), id(2, &inner));
        assert_eq!(id(2, &inner), id(3, &call("f", &[&vvar(INSIDE + 1)])));
        assert_eq!(id(1, &inner), id(2, &call("f", &[&vvar(INSIDE + 1)])));
        // What mentions none is the same one everywhere.
        assert_eq!(id(0, &outer), id(5, &outer));
    }

    /// What is a part of something else is not taken for it: constants, names and how many arguments there are.
    #[test]
    fn rows_are_apart() {
        let g = Globals::default();
        let ev = writer(&g);
        let int = |i| -> V { Rc::new(Val::Int(i)) };
        let text = |s: &str| -> V { Rc::new(Val::Str(s.as_bytes().into())) };
        let x = vvar(0);
        let applied = |f: V, a: &V| -> V {
            let Val::Neu(h, sp) = &*f else { unreachable!() };
            Rc::new(Val::Neu(h.clone(), sp.iter().chain([a]).cloned().collect()))
        };
        let all = [
            int(0),
            int(1),
            int(1 << 32),
            int(-1),
            Rc::new(Val::Float(0)),
            Rc::new(Val::Float(1)),
            Rc::new(Val::Type(0)),
            Rc::new(Val::Type(1)),
            Rc::new(Val::Own),
            text(""),
            text("f"),
            vglobal("f"),
            vglobal("g"),
            x.clone(),
            vvar(1),
            call("f", &[&x]),
            call("g", &[&x]),
            call("f", &[&x, &x]),
            call("f", &[&call("f", &[&x])]),
            applied(vvar(0), &x),
            applied(vvar(1), &x),
            Rc::new(Val::Eq(vglobal("f"), x.clone(), x.clone())),
            Rc::new(Val::Refl(vglobal("f"), x.clone())),
        ];
        let ids: Vec<u32> = all.iter().map(|v| ev.number(0, v, true).expect("enough steps").id).collect();
        let mut apart = ids.clone();
        apart.sort_unstable();
        apart.dedup();
        assert_eq!(apart.len(), all.len(), "{ids:?}");
        assert!(!ids.contains(&PROOF));
    }

    /// A value, and for each of its parts one in which only that is another one: first those that the number depends on, then the rest. Nothing is
    /// left out of the patterns with `..`, so that a part that is added has to be decided on here.
    fn others(v: &Val) -> (Vec<(&'static str, Val)>, Vec<Val>) {
        let (x, name) = (|| vvar(3), |n: &Name| -> Name { format!("{n}2").into() });
        let clo = |c: &Clo| {
            let Clo { env: _, body: _ } = c;
            Clo { env: (0..4).map(vvar).collect(), body: var(1) }
        };
        let mults = [Mult::Ghost, Mult::Many, Mult::Ref];
        match v {
            Val::Type(level) => (vec![("level", Val::Type(level + 1))], vec![]),
            Val::Own => (vec![], vec![]),
            Val::Str(bytes) => (vec![("text", Val::Str(bytes.iter().rev().copied().collect()))], vec![]),
            Val::Int(i) => (vec![("low half", Val::Int(i + 1)), ("high half", Val::Int(i + (1 << 32)))], vec![]),
            Val::Float(bits) => (vec![("low half", Val::Float(bits + 1)), ("high half", Val::Float(bits + (1 << 32)))], vec![]),
            Val::Pi(m, n, dom, cod) => {
                let of = |m, n: &Name, dom: &V, cod: Clo| Val::Pi(m, n.clone(), dom.clone(), cod);
                let mut all = vec![("domain", of(*m, n, &x(), cod.clone())), ("result", of(*m, n, dom, clo(cod)))];
                all.extend(mults.iter().filter(|o| *o != m).map(|o| ("multiplicity", of(*o, n, dom, cod.clone()))));
                (all, vec![of(*m, &name(n), dom, cod.clone()), of(Mult::Linear, n, dom, cod.clone())])
            }
            Val::Lam(m, n, dom, body) => {
                let of = |m, n: &Name, dom: &V, body: Clo| Val::Lam(m, n.clone(), dom.clone(), body);
                let mut all = vec![("domain", of(*m, n, &x(), body.clone())), ("body", of(*m, n, dom, clo(body)))];
                all.extend(mults.iter().filter(|o| *o != m).map(|o| ("multiplicity", of(*o, n, dom, body.clone()))));
                (all, vec![of(*m, &name(n), dom, body.clone())])
            }
            Val::Eq(ty, a, b) => {
                let of = |ty: &V, a: &V, b: &V| Val::Eq(ty.clone(), a.clone(), b.clone());
                (vec![("type", of(&x(), a, b)), ("left", of(ty, &x(), b)), ("right", of(ty, a, &x()))], vec![])
            }
            Val::Refl(ty, a) => (vec![("type", Val::Refl(x(), a.clone())), ("value", Val::Refl(ty.clone(), x()))], vec![]),
            Val::Neu(h, sp) => {
                let (differ, same) = other_heads(h);
                let with = |h: Head| Val::Neu(h, sp.clone());
                let mut all: Vec<_> = differ.into_iter().map(|(what, h)| (what, with(h))).collect();
                all.push(("one argument more", Val::Neu(h.clone(), sp.iter().cloned().chain([x()]).collect())));
                for i in 0..sp.len() {
                    let mut sp = sp.clone();
                    sp[i] = x();
                    all.push(("argument", Val::Neu(h.clone(), sp)));
                }
                (all, same.into_iter().map(with).collect())
            }
        }
    }

    fn other_heads(h: &Head) -> (Vec<(&'static str, Head)>, Vec<Head>) {
        let (x, name) = (|| vvar(3), |n: &Name| -> Name { format!("{n}2").into() });
        match h {
            Head::Var(l) => (vec![("level", Head::Var(l + 1))], vec![]),
            Head::Global(n) => (vec![("name", Head::Global(name(n)))], vec![]),
            // Of these there is one each, or they have no number.
            Head::Auto | Head::Hole | Head::Bad => (vec![], vec![]),
            Head::Law(l) => {
                let Law { name: n, member, args } = &**l;
                let of = |n: Name, member: Name, args: &[V]| Head::Law(Rc::new(Law { name: n, member, args: args.to_vec() }));
                let all = vec![
                    ("law", of(name(n), member.clone(), args)),
                    ("member", of(n.clone(), name(member), args)),
                    ("argument of a law", of(n.clone(), member.clone(), &[x()])),
                    ("no argument", of(n.clone(), member.clone(), &[])),
                ];
                (all, vec![])
            }
            Head::Elim(parts) => {
                let [_, _, _, _, _, _] = &**parts;
                let other = |i: usize| {
                    let mut parts = (**parts).clone();
                    parts[i] = x();
                    Head::Elim(Rc::new(parts))
                };
                ((0..6).map(|i| ("part of an elim", other(i))).collect(), vec![])
            }
            Head::Match(m) => other_matches(m),
        }
    }

    fn other_matches(m: &Stuck) -> (Vec<(&'static str, Head)>, Vec<Head>) {
        let other = |change: &dyn Fn(&mut Stuck)| {
            let Stuck { call, decided, inner, scrut, scrut_ty, eq_name, motive_name, motive, arms, borrow } = m;
            let arm = |a: &StuckArm| {
                let StuckArm { ctor, binders, mults, span, body } = a;
                StuckArm { ctor: ctor.clone(), binders: binders.clone(), mults: mults.clone(), span: *span, body: body.clone() }
            };
            let mut m = Stuck {
                call: call.clone(),
                decided: *decided,
                inner: inner.clone(),
                scrut: scrut.clone(),
                scrut_ty: scrut_ty.clone(),
                eq_name: eq_name.clone(),
                motive_name: motive_name.clone(),
                motive: motive.clone(),
                arms: arms.iter().map(arm).collect(),
                borrow: *borrow,
            };
            change(&mut m);
            Head::Match(Rc::new(m))
        };
        let to = |idx: u32| Clo { env: (0..4).map(vvar).collect(), body: var(idx) };
        let differ = vec![
            ("scrutinee", other(&|m| m.scrut = vvar(3))),
            ("its type", other(&|m| m.scrut_ty = vvar(3))),
            ("whether there is a proof", other(&|m| m.eq_name = None)),
            ("motive", other(&|m| m.motive = to(2))),
            ("name of an arm", other(&|m| m.arms[0].ctor = "other".into())),
            ("order of the arms", other(&|m| m.arms.swap(0, 1))),
            ("an arm", other(&|m| drop(m.arms.pop()))),
            ("binders of an arm", other(&|m| m.arms[0].binders.push("x".into()))),
            ("body of an arm", other(&|m| m.arms[1].body = to(2))),
        ];
        // Names, places in the text, and what follows from the rest.
        let same = vec![
            other(&|m| m.call = Some(("f".into(), vec![vvar(0)]))),
            other(&|m| m.decided = true),
            other(&|m| m.inner = Some(Box::new(("f".into(), vec![vvar(0)])))),
            other(&|m| m.eq_name = Some("h2".into())),
            other(&|m| m.motive_name = "z2".into()),
            other(&|m| m.arms[0].binders[0] = "y".into()),
            other(&|m| m.arms[0].mults = vec![Mult::Ref]),
            other(&|m| m.arms[0].span = Span { file: 1, start: 2, end: 3 }),
            other(&|m| m.borrow = true),
        ];
        (differ, same)
    }

    /// What a number depends on, for each kind of value.
    #[test]
    fn every_part_counts() {
        let g = Globals::default();
        let ev = writer(&g);
        let clo = |body: TermRef| Clo { env: (0..4).map(vvar).collect(), body };
        let arm = |ctor: &str, binders: &[&str], body: TermRef| StuckArm {
            ctor: ctor.into(),
            binders: binders.iter().map(|b| (*b).into()).collect(),
            mults: vec![Mult::Many; binders.len()],
            span: Span::NONE,
            body: clo(body),
        };
        let stuck = || Stuck {
            call: None,
            decided: false,
            inner: None,
            scrut: vvar(0),
            scrut_ty: vvar(1),
            eq_name: Some("h".into()),
            motive_name: "z".into(),
            motive: clo(var(1)),
            arms: vec![arm("one", &["x"], var(1)), arm("two", &[], var(3))],
            borrow: false,
        };
        // With or without a proof its arms are the same.
        let closed = || Stuck {
            scrut: vglobal("c"),
            motive: clo(global("m")),
            arms: vec![arm("one", &["x"], global("a")), arm("two", &[], global("b"))],
            ..stuck()
        };
        let law = || Law { name: "std.Show.show".into(), member: "show_is".into(), args: vec![vvar(0)] };
        let heads = || -> Vec<Head> {
            vec![
                Head::Var(0),
                Head::Global("f".into()),
                Head::Auto,
                Head::Law(Rc::new(law())),
                Head::Elim(Rc::new([0, 1, 2, 0, 1, 2].map(vvar))),
                Head::Match(Rc::new(stuck())),
                Head::Match(Rc::new(closed())),
            ]
        };
        let samples = || {
            let mut all: Vec<Val> = heads().into_iter().map(|h| Val::Neu(h, Vec::new())).collect();
            all.extend(heads().into_iter().map(|h| Val::Neu(h, vec![vvar(1), vvar(2)])));
            all.extend([Val::Type(0), Val::Own, Val::Str(b"ab"[..].into()), Val::Int(0), Val::Float(0)]);
            let parts = || (Mult::Many, Name::from("x"), vvar(0), clo(var(0)));
            let (m, n, dom, c) = parts();
            all.push(Val::Pi(m, n, dom, c));
            let (m, n, dom, c) = parts();
            all.push(Val::Lam(m, n, dom, c));
            all.extend([Val::Eq(vvar(0), vvar(1), vvar(2)), Val::Refl(vvar(0), vvar(1))]);
            all
        };
        let id = |v: Val| {
            let n = ev.number(0, &Rc::new(v), true).expect("enough steps");
            assert!(!n.hole);
            n.id
        };
        // All of them, each against all others, so that no kind is taken for another one either.
        let mut all: HashMap<u32, String> = HashMap::new();
        let mut apart = |id: u32, what: String| {
            if let Some(other) = all.insert(id, what.clone()) {
                panic!("one number for {what} and {other}");
            }
        };
        for (i, (v, again)) in samples().into_iter().zip(samples()).enumerate() {
            let (differ, same) = others(&v);
            let this = id(v);
            assert_eq!(id(again), this, "sample {i}");
            apart(this, format!("sample {i}"));
            for (j, v) in same.into_iter().enumerate() {
                assert_eq!(id(v), this, "sample {i}, {j}");
            }
            for (what, v) in differ {
                apart(id(v), format!("sample {i} with another {what}"));
            }
        }
        // A hole has none, wherever it is.
        for h in [Head::Hole, Head::Bad] {
            let hole: V = Rc::new(Val::Neu(h, Vec::new()));
            for v in [hole.clone(), call("f", &[&hole]), Rc::new(Val::Eq(vvar(0), vvar(0), hole))] {
                assert!(ev.number(0, &v, true).expect("enough steps").hole);
            }
        }
    }

    /// Shortly, a call that stopped is its function and its arguments, and not where it stopped.
    #[test]
    fn a_call_that_stopped_is_a_call() {
        let g = globals();
        let ev = writer(&g);
        let env = [vvar(0), vvar(1)];
        let came = |f: &str, args: &[u32]| {
            let t = args.iter().fold(global(f), |f, a| app(f, var(*a)));
            ev.eval(&env, &t)
        };
        let id = |v: &V, shortly: bool| {
            ev.numbers.borrow_mut().shortly = shortly;
            let id = ev.number(0, v, true).expect("enough steps").id;
            ev.numbers.borrow_mut().shortly = false;
            id
        };
        let all = [
            came("pick", &[0]),
            came("pick", &[1]),
            came("kcip", &[0]),
            came("twice", &[0, 1]),
            came("twice", &[1, 0]),
            came("same", &[0]),
        ];
        for shortly in [false, true] {
            let ids: Vec<u32> = all.iter().map(|v| id(v, shortly)).collect();
            for (i, a) in ids.iter().enumerate() {
                for (j, b) in ids.iter().enumerate() {
                    // `same` computes to what `pick` does, and is another call.
                    let one = i == j || (!shortly && [i, j].iter().all(|k| [0, 5].contains(k)));
                    assert_eq!(a == b, one, "{i} {j} {shortly}");
                }
            }
            assert_eq!(id(&came("pick", &[0]), shortly), ids[0]);
        }
        assert_ne!(id(&all[0], false), id(&all[0], true));
    }

    /// Up to 63 variables that are bound around a part are told apart. From there on one that is mentioned stands for all others.
    #[test]
    fn many_bound_variables() {
        let g = Globals::default();
        let ev = writer(&g);
        let at = |i: usize| vvar(INSIDE + i);
        let mentioned = |k: u32, v: &V| {
            let t = ev.part(200, k, v).expect("enough steps");
            let (_, args) = crate::term_util::spine(&t);
            args[1..].iter().map(|(a, _)| if let Term::Var { idx, .. } = &***a { k - 1 - idx } else { panic!("{a:?}") }).collect::<Vec<_>>()
        };
        for i in [0, 1, 61, 62] {
            assert_eq!(mentioned(64, &call("f", &[&at(i)])), [i as u32]);
        }
        assert_eq!(mentioned(64, &call("f", &[&at(63)])), [63]);
        assert_eq!(mentioned(66, &call("f", &[&at(65)])), [63, 64, 65]);
        // A proof that is left out is mentioned all the same.
        let with_proof = globals();
        let ev2 = writer(&with_proof);
        let t = ev2.part(200, 2, &call("T.t", &[&vvar(0), &at(1), &vvar(0)])).expect("enough steps");
        assert!(matches!(&*t, Term::App { arg, .. } if matches!(**arg, Term::Var { idx: 0, .. })));
        // What has a hole in it or a variable that is not there is a hole.
        for v in [call("f", &[&(Rc::new(Val::Neu(Head::Hole, Vec::new())) as V)]), call("f", &[&vvar(200)])] {
            assert!(matches!(&*ev.part(200, 0, &v).expect("enough steps"), Term::Hole { .. }));
        }
        // One that is bound inside is none of them, as long as it is not one of the last.
        let inner = || -> V { Rc::new(Val::Lam(Mult::Many, "x".into(), vvar(0), Clo { env: Vec::new(), body: var(0) })) };
        assert_eq!(mentioned(63, &inner()), [0; 0]);
        assert_eq!(ev.number(1, &inner(), true).expect("enough steps").bound, 0);
        assert_eq!(mentioned(64, &inner()), [63]);
    }

    /// A tree whose parts are made anew when it is opened takes steps for each of them, although few are different. So a large one gives up
    /// at the limit of one fact, and what a declaration may do is still there for the rest.
    #[test]
    fn a_large_tree_of_few_parts_gives_up() {
        let g = Globals::default();
        let ev = Ev::new(&g);
        // fn(x) => g(fn(x) => g(.., ..), fn(x) => g(.., ..))
        let twice = |t: &TermRef| app(app(global("g"), t.clone()), t.clone());
        let lam = |body: TermRef| mk(Term::Lam { mult: Mult::Many, name: "x".into(), dom: global(I64), body, span: Span::NONE });
        let tree = |n: usize| -> V {
            let t = (0..n).fold(var(0), |t, _| twice(&lam(t)));
            Rc::new(Val::Eq(vglobal(I64), ev.eval(&[vvar(0)], &t), vvar(0)))
        };
        assert!(ev.quote_fact(1, &tree(10)).is_some());
        let (v, mut steps) = (tree(24), Vec::new());
        for written in [false, true] {
            let before = ev.budget.used();
            assert!(if written { ev.quote(1, &v) } else { ev.quote_fact(1, &v) }.is_none());
            steps.push(ev.budget.used() - before);
        }
        assert!(steps[0] <= steps[1] + steps[1] / 4, "{steps:?}");
        // A bounded look goes no deeper here either.
        let saved = ev.deepest.replace(ev.budget.depth.get() + 3);
        assert!(ev.quote_fact(1, &tree(10)).is_none() && ev.quote_fact(1, &tree(1)).is_none());
        ev.deepest.set(saved);
    }

    /// To look for the names of calls takes some times the steps of what is written, however the calls are nested.
    #[test]
    fn names_take_few_steps() {
        crate::with_big_stack(|| {
            let g = Globals::default();
            let count = |env: &[V], tys: &[V], v: &V| {
                let ev = writer(&g);
                let t = ev.folding(env, tys, true, || ev.quote_max(1, v, usize::MAX)).expect("enough steps");
                (ev.budget.used() as usize, t)
            };
            // 10,000 calls one in the other, each held once, next to a variable that is another call of the same function; and with one that is large.
            let deep = |last: V| (0..10_000).fold(last, |v, _| call("f", &[&v]));
            let v = deep(vvar(0));
            let tys = [vglobal(I64), vglobal("T")];
            let (plain, _) = count(&[vvar(0), vvar(1)], &tys, &v);
            for x in [call("f", &[&vglobal("c")]), deep(vglobal("c"))] {
                let (used, _) = count(&[vvar(0), x], &tys, &v);
                assert!(used <= (1 + NAMING_MORE) * plain + NAMING, "{used} for {plain}");
            }
        });
    }

    /// The tables are emptied between two questions, and a number that was given before is not given again.
    #[test]
    fn what_is_remembered_stays_small() {
        let g = Globals::default();
        let ev = writer(&g);
        let id = |v: &V| ev.number(0, v, true).expect("enough steps").id;
        let first = call("f", &[&vvar(0)]);
        let before = id(&first);
        ev.begin_question();
        assert_eq!((id(&first), ev.numbers.borrow().round()), (before, 0));
        for i in 0..MOST_NODES as i64 {
            id(&call("f", &[&(Rc::new(Val::Int(i)) as V)]));
            if i % 4096 == 0 {
                assert!(ev.numbers.borrow().seen.len() <= MOST_SEEN);
            }
        }
        // Within a question nothing is emptied that says which two are the same.
        assert_eq!(id(&first), before);
        let last = ev.numbers.borrow().last;
        ev.begin_question();
        {
            let n = ev.numbers.borrow();
            assert_eq!((n.nodes.len(), n.seen.len(), n.names.len(), n.round()), (0, 0, 0, 1));
        }
        assert!(id(&first) > last);
    }

    /// Behind a variable that is a call, another call that is equal to it is this variable; one that is not is no variable.
    #[test]
    fn a_call_goes_by_its_variable() {
        let g = globals();
        let ev = writer(&g);
        let (ty, x, one) = (vglobal("T"), vvar(0), Rc::new(Val::Int(1)) as V);
        let made = |h: &V, m: &V| call("T.t", &[&x, h, m]);
        // n: i64; p, q: proofs; w: T = t(n, p, 1); k: i64 = f(n).
        let number = call("f", &[&x]);
        let env = [x.clone(), vvar(1), vvar(2), made(&vvar(1), &one), number.clone()];
        let tys = [vglobal(I64), vglobal("P"), vglobal("P"), ty, vglobal(I64)];
        let written = |v: &V| ev.folding(&env, &tys, true, || ev.quote(5, v)).expect("enough steps");
        let is = |t: &TermRef, i: u32| matches!(&**t, Term::Var { idx, .. } if *idx == i);
        assert!(is(&written(&env[3]), 1));
        // Another value, and with another proof.
        assert!(is(&written(&made(&vvar(1), &one)), 1));
        assert!(is(&written(&made(&vvar(2), &one)), 1));
        // With a call that stops in it, which is compared as this call and not computed.
        let source = app(app(app(global("T.t"), var(0)), mk(Term::Auto { span: Span::NONE })), app(global("pick"), var(1)));
        let stops = || ev.eval(&[vvar(2), x.clone()], &source);
        let (env2, tys2) = ([x.clone(), stops()], [vglobal(I64), vglobal("T")]);
        let short = |v: &V| ev.folding(&env2, &tys2, true, || ev.quote(5, v)).expect("enough steps");
        assert!(is(&short(&stops()), 3));
        assert!(ev.numbers.borrow().nodes.keys().any(|row| row[0] == Tag::Came as u32));
        assert!(!ev.numbers.borrow().nodes.keys().any(|row| row[0] == Tag::Match as u32));
        // Another number, and the same call of another function.
        assert!(matches!(&*written(&made(&vvar(1), &x)), Term::App { .. }));
        assert!(matches!(&*written(&call("T.u", &[&x, &vvar(1), &one])), Term::App { .. }));
        // Also when the tables are emptied between the two.
        let both = ev.folding(&env, &tys, true, || {
            let first = ev.quote(5, &made(&vvar(1), &one)).expect("enough steps");
            let mut n = ev.numbers.borrow_mut();
            *n = Numbers { last: n.last, round: n.round + 1, ..Numbers::default() };
            drop(n);
            [first, ev.quote(5, &made(&vvar(2), &one)).expect("enough steps")]
        });
        assert!(both.iter().all(|t| is(t, 1)));
        // A number stays a sum.
        assert!(matches!(&*written(&number), Term::App { .. }));
        // Outside of it, and where it is not for the solver, nothing is a name that is not the very value.
        assert!(matches!(&*ev.quote(5, &env[3]).expect("enough steps"), Term::App { .. }));
        assert!(matches!(&*ev.quote_folded(5, &env, &tys, &made(&vvar(2), &one)).expect("enough steps"), Term::App { .. }));
    }
}
