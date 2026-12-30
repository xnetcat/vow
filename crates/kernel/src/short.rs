//! The short forms that types complete (docs/LANGUAGE.md 3.7): arguments left out at the start of a
//! call, the types of a lambda's parameters, `a[i]` and the parts of `$"..{x}.."`.
//!
//! The parser decides by counting which arguments a call leaves out and writes
//! [`Term::LeftOut`] for each. Here each of them gets its value, and only by reading the type of
//! one thing: of the first argument whose parameter mentions it, or, when none does, the type
//! that the call is expected to have. Reading is plain matching: `vec.Vec(T)` against
//! `vec.Vec(Str)` says that `T` is `Str`. Nothing is tried and taken back.
//!
//! Nothing found here is believed. The value is written down as a term and checked against the
//! type of its parameter like one from the source, and the type of every argument is compared
//! with that of its parameter after all values are known. What comes out is the call with all
//! its arguments, so the ownership checker, the second checker and lowering see no short form.

use std::rc::Rc;

use vow_core::builtins::{
    BOOL, COUNTED, F64, FLOAT_PUSH, I64, I64_EQ, INDEXED, LEFT_BY_FIRST, PROC, STD_APPEND, STD_EQ_BOOL, STD_PUSH_I64, STD_SHOW_BOOL, STR,
    STR_CONCAT, STR_EQ, TEXT_PART, VEC_PART,
};
use vow_core::rewrite::Slot;
use vow_core::{Decl, Diag, FnKind, Form, Link, Mult, Name, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::codes::*;
use crate::globals::Kind;
use crate::instances::{about, asked, asked_of, by_instance, instance, mark, Ready};
use crate::laws::{Of, Param};
use crate::needed::mentions;
use crate::operators::{operand, operands, place_of, Before, EQUAL, SHOW};
use crate::pretty::render;
use crate::procs::proc_result;
use crate::single::F32;
use crate::term_util::{global, has_hole, has_var, mk, spine, walk};
use crate::value::{is_hole, vbad, vglobal, vvar, Clo, Head, Val, V};

/// The level of the variable that stands for the argument 0 while it is not known, above that of
/// every variable that a context can have: so many do not fit into memory, also where an address has
/// 32 bits, as in a browser. Argument `i` has the level `PLACE + i`.
const PLACE: usize = 1 << (usize::BITS - 2);

/// How many arguments are left out at the start of `args`.
pub(crate) fn left_out(args: &[(&TermRef, Span)]) -> usize {
    let begins = |a: &Term| match a {
        Term::LeftOut { .. } => true,
        Term::Field { field, .. } => **field == *LEFT_BY_FIRST,
        _ => false,
    };
    if !args.first().is_some_and(|(a, _)| begins(a)) {
        return 0;
    }
    args.iter().take_while(|(a, _)| matches!(&***a, Term::LeftOut { .. }) || mark(a).is_some() || by_instance(a).is_some()).count()
}

/// Whether `t` is a call that leaves arguments out.
pub(crate) fn leaves_out(t: &Term) -> bool {
    matches!(t, Term::App { .. }) && left_out(&spine(t).1) > 0
}

/// A term that was made a value of another type, where that says which type the call around it is about.
pub(crate) struct Converted {
    /// The place of the term that has the new type because of it: the term itself, or a call around it.
    pub at: Span,
    /// The place of the term itself.
    pub of: Span,
    pub from: V,
    pub to: V,
}

/// A call, as [`Checker::one_instance`] looks at it.
#[derive(Clone, Copy)]
pub(crate) struct Asking<'a> {
    pub span: Span,
    pub head: &'a Term,
    /// The type of `head`.
    pub ty: &'a V,
    pub args: &'a [(&'a TermRef, Span)],
    /// Which of the arguments left out the expected type said.
    pub by_goal: &'a [bool],
    /// Which of the arguments left out are functions of an instance for a parameter with a `by`.
    pub instances: &'a [bool],
}

/// A call whose first arguments are being found.
struct Call<'a> {
    span: Span,
    head: &'a Term,
    ty: V,
    args: &'a [(&'a TermRef, Span)],
    /// What the arguments left out are, as far as that is known.
    found: Vec<Option<V>>,
    /// The terms for those that are members of an instance ([`crate::instances`]).
    members: Vec<Option<TermRef>>,
    /// Which of them are functions of an instance for a parameter with a `by`.
    instances: Vec<bool>,
    /// Which of them the type says that the call is expected to have.
    by_goal: Vec<bool>,
    /// The values of the arguments after them, as far as they were checked.
    rest: Vec<V>,
    mode: Mode,
    /// Whether it is a constructor whose owned fields may be views.
    assembles: bool,
}

/// What [`Checker::follow`] found: the first arguments of a call, elaborated.
pub(crate) struct Followed {
    /// Those that the call leaves out.
    pub first: Vec<TermRef>,
    /// As many after them as had to be looked at, each with the parameter that it was checked for.
    pub rest: Vec<(TermRef, (Mult, V))>,
    /// Which of those left out the expected type says.
    pub by_goal: Vec<bool>,
    /// Which of them are functions of an instance for a parameter with a `by`.
    pub instances: Vec<bool>,
}

/// A parameter of a function type.
struct Dom {
    mult: Mult,
    name: Name,
    ty: V,
    /// Whether the type after it mentions it.
    used: bool,
}

/// What the library has for values that may be copied, and what it has for those with one owner. Only for a hint.
pub const FOR_OWNED: [(&str, &str); 13] = [
    ("vec.drop", "vec.free_all"),
    ("vec.set", "vec.swap"),
    ("map.look", "map.find"),
    ("map.get", "map.find"),
    ("map.set", "map.insert"),
    ("map.update", "map.change"),
    ("intmap.look", "intmap.find"),
    ("intmap.get", "intmap.find"),
    ("intmap.set", "intmap.insert"),
    ("intmap.update", "intmap.change"),
    ("deque.get", "deque.look"),
    ("chan.put", "chan.send"),
    ("chan.drop", "chan.finish"),
];

impl Checker<'_> {
    /// The parameter after the arguments `vals` of a function of type `ty`.
    fn parameter(&self, ty: &V, vals: impl IntoIterator<Item = V>) -> Option<Dom> {
        match &*self.applied(ty, vals)? {
            Val::Pi(m, name, dom, c) => Some(Dom { mult: *m, name: name.clone(), ty: dom.clone(), used: has_var(&c.body, 0) }),
            _ => None,
        }
    }

    /// The type of a function of type `ty` applied to `vals`.
    fn applied(&self, ty: &V, vals: impl IntoIterator<Item = V>) -> Option<V> {
        let mut t = ty.clone();
        for v in vals {
            let next = match &*t {
                Val::Pi(_, _, _, c) => self.ev.inst(c, v),
                _ => return None,
            };
            t = next;
        }
        Some(t)
    }

    /// Whether the type `head` shows its arguments: it is a data type or a builtin type, not a
    /// function that computes one.
    fn shows_arguments(&self, head: &str) -> bool {
        head == PROC || self.ev.g.get(head).is_some_and(|g| matches!(g.kind, Kind::Data { .. } | Kind::Opaque))
    }

    /// Calls `f` with each argument left out that `ty` shows, in a context of `d` variables.
    fn shown_in(&self, d: usize, ty: &V, f: &mut dyn FnMut(usize)) {
        match &**ty {
            Val::Neu(Head::Var(l), sp) if *l >= PLACE && sp.is_empty() => f(l - PLACE),
            Val::Neu(Head::Global(g), sp) if self.shows_arguments(g) => sp.iter().for_each(|a| self.shown_in(d, a, f)),
            Val::Eq(a, x, y) => [a, x, y].into_iter().for_each(|v| self.shown_in(d, v, f)),
            Val::Pi(_, _, dom, c) => {
                self.shown_in(d, dom, f);
                self.shown_in(d + 1, &self.ev.inst(c, vvar(d)), f);
            }
            _ => {}
        }
    }

    /// Matches the type `pattern`, which mentions arguments left out, with the type `ty` of a value,
    /// both in a context of `d` variables, of which the call sees the first `outer`.
    fn read(&self, outer: usize, d: usize, pattern: &V, ty: &V, found: &mut [Option<V>]) {
        match (&**pattern, &**ty) {
            (Val::Neu(Head::Var(l), sp), _) if *l >= PLACE && sp.is_empty() => {
                let Some(slot) = found.get_mut(l - PLACE).filter(|s| s.is_none()) else { return };
                // A value that a function type inside the pattern binds is none of the call's.
                let inner = d - outer;
                let own = match inner {
                    0 => true,
                    _ => self.ev.quote(d, ty).is_some_and(|t| !(0..inner).any(|i| has_var(&t, u32::try_from(i).unwrap_or(u32::MAX)))),
                };
                if own && !is_hole(ty) {
                    *slot = Some(ty.clone());
                }
            }
            (Val::Neu(Head::Global(a), xs), Val::Neu(Head::Global(b), ys)) if a == b && xs.len() == ys.len() && self.shows_arguments(a) => {
                xs.iter().zip(ys).for_each(|(x, y)| self.read(outer, d, x, y, found));
            }
            (Val::Eq(a, x, y), Val::Eq(b, v, w)) => {
                [(a, b), (x, v), (y, w)].into_iter().for_each(|(p, t)| self.read(outer, d, p, t, found))
            }
            (Val::Pi(_, _, p, pc), Val::Pi(_, _, t, tc)) => {
                self.read(outer, d, p, t, found);
                let x = vvar(d);
                self.read(outer, d + 1, &self.ev.inst(pc, x.clone()), &self.ev.inst(tc, x), found);
            }
            _ => {}
        }
    }

    /// [`Checker::read`] for the proc type `pattern` and the type `ty` of a function that is declared: the result of that one is
    /// not marked as that of a proc.
    fn read_named(&self, outer: usize, pattern: &V, ty: &V, found: &mut [Option<V>]) {
        let (mut p, mut t, mut d) = (pattern.clone(), ty.clone(), outer);
        loop {
            let next = match (&*p, &*t) {
                (Val::Pi(m, _, a, pc), Val::Pi(n, _, b, tc)) if (*m == Mult::Ghost) == (*n == Mult::Ghost) => {
                    self.read(outer, d, a, b, found);
                    (self.ev.inst(pc, vvar(d)), self.ev.inst(tc, vvar(d)))
                }
                (Val::Pi(..), _) => return,
                _ => break,
            };
            (p, t) = next;
            d += 1;
        }
        if let Some(result) = proc_result(&p) {
            self.read(outer, d, result, &t, found);
        }
    }

    /// Whether the type `ty` is a refinement or shows one as an argument, as `Array(Month, 3)` does.
    fn mentions_refinement(&self, ty: &V) -> bool {
        self.refined(ty).is_some()
            || matches!(&**ty, Val::Neu(Head::Global(g), sp) if self.shows_arguments(g) && sp.iter().any(|a| self.mentions_refinement(a)))
    }

    /// `ty` as a term, unless it mentions an argument that is not known yet.
    fn known(&self, ctx: &Ctx, ty: &V) -> Option<TermRef> {
        self.ev.quote_folded(ctx.depth(), &ctx.env, &ctx.tys, ty).filter(|t| !has_hole(t))
    }

    /// Finds the arguments that the call `head(args)` leaves out. `given` are the arguments after those that are
    /// elaborated already, with their types.
    pub(crate) fn follow(
        &mut self,
        ctx: &mut Ctx,
        (whole, head, ty): (Span, &Term, &V),
        args: &[(&TermRef, Span)],
        goal: Option<&V>,
        given: Vec<(TermRef, V)>,
        (mode, assembles): (Mode, bool),
    ) -> R<Followed> {
        let m = left_out(args);
        let mut call = Call {
            span: whole,
            head,
            ty: ty.clone(),
            args,
            found: vec![None; m],
            members: vec![None; m],
            instances: vec![false; m],
            by_goal: vec![false; m],
            rest: Vec::new(),
            mode,
            assembles,
        };
        // Which are shown by the type of an argument, and what the whole call has as its type.
        // A member of an instance follows from the type before it, or from that of its parameter, and from nothing else.
        let mut shown: Vec<bool> = args.iter().take(m).map(|(a, _)| mark(a).is_some()).collect();
        let mut t = ty.clone();
        for (i, (arg, _)) in args.iter().enumerate() {
            let next = match &*t {
                Val::Pi(_, _, dom, c) => {
                    // An argument that is left out, too, shows nothing.
                    if i >= m && !matches!(&***arg, Term::Auto { .. }) && by_instance(arg).is_none() {
                        self.shown_in(ctx.depth(), dom, &mut |k| {
                            if let Some(s) = shown.get_mut(k) {
                                *s = true;
                            }
                        });
                    }
                    self.ev.inst(c, vvar(PLACE + i))
                }
                _ => break,
            };
            t = next;
        }
        let mut from_goal = vec![None; m];
        if let Some(g) = goal {
            // In a constant a list is a `vec.Table`, which also goes where a `vec.Vec` is expected. Elsewhere the type is not looked
            // through: what follows there is a rule of the language (E2070).
            let head = |ty: &V| if let Val::Neu(Head::Global(n), _) = &**ty { Some(n.clone()) } else { None };
            let mut of = t.clone();
            while self.in_constant && head(g).is_some() && head(&of) != head(g) {
                let Some(under) = self.refined(&of) else { break };
                of = under;
            }
            let of = if head(&of) == head(g) { of } else { t };
            self.read(ctx.depth(), ctx.depth(), &of, g, &mut from_goal);
        }
        // The goal can itself mention what the call around this one leaves out: that says nothing yet.
        for v in &mut from_goal {
            *v = v.take().filter(|v| self.known(ctx, v).is_some());
        }
        let goal = goal.filter(|g| self.known(ctx, g).is_some());
        // One with a `by` is what the others say, and the function of the instance when none of them says it. What runs is
        // never read off the expected type.
        for k in (0..m).filter(|k| by_instance(args[*k].0).is_some()) {
            let ghost = self.parameter(ty, call.before(k)).is_some_and(|p| p.mult == Mult::Ghost);
            call.instances[k] = !shown[k] && !(ghost && from_goal[k].is_some());
            shown[k] |= call.instances[k];
        }
        // `option.Option.some(3)` where an `option.Option(Month)` is expected: the argument alone would say `i64`.
        // A constant always goes by what is expected: `option.Owned.some([3])` where an `option.Owned(vec.Vec(i64))` is, and `[0.5]`
        // where a `vec.Vec(f32)` is.
        for (k, v) in from_goal.iter().enumerate().filter(|(k, _)| shown[*k]) {
            call.found[k] = v.clone().filter(|v| self.in_constant || self.mentions_refinement(v));
            call.by_goal[k] = call.found[k].is_some();
        }
        if shown.contains(&false) {
            for (k, v) in from_goal.into_iter().enumerate().filter(|(k, _)| !shown[*k]) {
                match v {
                    Some(v) => (call.found[k], call.by_goal[k]) = (Some(v), true),
                    None => return self.not_known(ctx, &call, k, goal),
                }
            }
        }
        let of_member = matches!(head, Term::Global { name, .. } if m > 0 && mark(args[m - 1].0) == Some(name));
        // `Checker::of_member` replaces the call by one of the last member, unless it is a proof where something runs.
        let replaced = of_member && !(mode == Mode::Runtime && self.asks_for_proof(ty, m - 1));
        if let (true, Term::Global { name, .. }) = (replaced, head) {
            // The function around it may lack the others.
            for k in (1..m - 1).filter(|k| !mentions(self.ev.g, name, m, *k)) {
                (call.found[k], call.members[k]) = (Some(vbad()), Some(mk(Term::LeftOut { span: args[k].0.span() })));
            }
        }
        self.members_of(ctx, &mut call)?;
        let mut rest = Vec::new();
        let mut given = given.into_iter();
        for i in m..args.len() {
            let known = given.next();
            // The call of a member is replaced by one that leaves nothing out, so all its arguments are looked at here.
            if known.is_none() && !of_member && call.found.iter().all(Option::is_some) {
                break;
            }
            let (ae, av, by) = self.argument_of(ctx, &mut call, i, known)?;
            rest.push((ae, by));
            call.rest.push(av);
        }
        if let Some(k) = call.found.iter().position(Option::is_none) {
            return self.not_known(ctx, &call, k, goal);
        }
        // Each value is checked like an argument that the program writes.
        let mut first = Vec::new();
        for k in 0..m {
            let Some((Some(v), dom)) = call.found.get(k).cloned().zip(self.parameter(ty, call.before(k))) else { return Err(()) };
            let (span, am) = (args[k].0.span(), if dom.mult == Mult::Ghost { Mode::Ghost } else { mode });
            if let Some(member) = call.members.get(k).cloned().flatten() {
                // A call of the member itself is replaced by one of what it is.
                let checked = of_member || by_instance(args[k].0).is_some();
                let e = if checked { member } else { self.check_member(ctx, &member, &dom.ty, am)? };
                first.push(e);
                continue;
            }
            // What a program gives away stands in its text.
            if am == Mode::Runtime && dom.mult != Mult::Ref && self.is_linear(ctx, &dom.ty) {
                let (name, shown) = (&dom.name, self.show(ctx, &v));
                let d = Diag::new(E_LEFT_OUT, span, format!("this call would take `{shown}`, which it leaves out"))
                    .note(format!("the parameter `{name}` owns its argument; hint: {}", self.in_full(head, args.len())));
                self.diags.push(d);
                return Err(());
            }
            let written = self.quote(ctx, &v, span)?;
            // Nor does a program compute anything that its text does not say.
            let function = matches!(&*dom.ty, Val::Pi(..));
            if am == Mode::Runtime && self.computes(&written) && !(function && self.waits(&written)) {
                let (name, shown) = (&dom.name, render(&written, &ctx.names));
                let d = Diag::new(E_LEFT_OUT, span, format!("this call leaves out `{name}` and would compute it again: `{shown}`")).note(
                    format!("hint: {}, or give the value a name with a `let` before the first use of it", self.in_full(head, args.len())),
                );
                self.diags.push(d);
                return Err(());
            }
            match self.of_value(|me| me.check_arg(ctx, &written, &dom.ty, am, Pos::Other)) {
                Ok(e) => {
                    // The text of a call has no arguments for members.
                    let written_before = args[..k].iter().filter(|(a, _)| mark(a).is_none()).count();
                    self.find(span, Slot::Argument(written_before), |_| crate::pretty::written(&written, &ctx.names));
                    first.push(e);
                }
                Err(()) => {
                    // The value has no place of its own.
                    if let Some(d) = self.diags.last_mut().filter(|d| d.span == Span::NONE) {
                        d.span = span;
                    }
                    let (name, shown, ty) = (&dom.name, self.show(ctx, &v), self.show(ctx, &dom.ty));
                    let owned = matches!(&*dom.ty, Val::Type(0)) && self.is_linear(ctx, &v);
                    let repair = if owned {
                        let called = self.parameter_names(head).map(|(name, _)| name.to_string()).unwrap_or_default();
                        let other = FOR_OWNED.iter().find(|(copied, _)| *copied == called);
                        let other = other.map(|(copied, owned)| format!("; `{owned}` is there for `{copied}`")).unwrap_or_default();
                        format!("hint: this is for values that may be copied, and these have one owner{other}")
                    } else {
                        self.in_full(head, args.len())
                    };
                    self.note_last(format!("this call leaves out `{name}: {ty}`, which follows to be `{shown}`; {repair}"));
                    return Err(());
                }
            }
        }
        Ok(Followed { first, rest, by_goal: call.by_goal, instances: call.instances })
    }

    /// Finds the members of instances among the arguments left out of `call` whose types are known.
    fn members_of(&mut self, ctx: &mut Ctx, call: &mut Call) -> R<()> {
        for k in 0..call.found.len() {
            if let Some(of) = by_instance(call.args[k].0).filter(|_| call.instances[k]) {
                if call.members[k].is_some() {
                    continue;
                }
                call.found[k] = None;
                let Some(p) = self.parameter(&call.ty, call.before(k)) else { return Err(()) };
                if self.known(ctx, &p.ty).is_some() {
                    let am = if p.mult == Mult::Ghost { Mode::Ghost } else { call.mode };
                    let t = self.instance_argument(ctx, of, &p.ty, am)?;
                    call.found[k] = Some(self.eval(ctx, &t));
                    call.members[k] = Some(t);
                }
                continue;
            }
            let Some(name) = mark(call.args[k].0) else { continue };
            if call.members[k].is_some() {
                continue;
            }
            // What a type said of it does not count.
            call.found[k] = None;
            if let Some(ty) = about(call.args, k).and_then(|of| call.found[of].clone()) {
                let for_proof = self.parameter(&call.ty, call.before(k)).is_some_and(|p| p.mult == Mult::Ghost);
                let t = self.member(ctx, &ty, name, for_proof, call.args[k].0.span())?;
                call.found[k] = Some(self.eval(ctx, &t));
                call.members[k] = Some(t);
            }
        }
        Ok(())
    }

    /// Which arguments left out the type `ty` mentions, in a context of `d` variables. A type that is not known to say
    /// so mentions `all` of them.
    fn mentioned_in(&self, d: usize, ty: &V, all: usize, out: &mut Vec<usize>) {
        match &**ty {
            Val::Neu(head, sp) => {
                match head {
                    Head::Var(l) if *l >= PLACE => out.push(l - PLACE),
                    Head::Match(_) | Head::Elim(_) => out.extend(0..all),
                    _ => {}
                }
                sp.iter().for_each(|a| self.mentioned_in(d, a, all, out));
            }
            Val::Eq(a, x, y) => [a, x, y].into_iter().for_each(|v| self.mentioned_in(d, v, all, out)),
            Val::Pi(_, _, dom, c) => {
                self.mentioned_in(d, dom, all, out);
                self.mentioned_in(d + 1, &self.ev.inst(c, vvar(d)), all, out);
            }
            _ => {}
        }
    }

    /// Whether the type `ty` has its own function for the member `member`: that of an instance, or a parameter.
    fn has_own(&self, ctx: &Ctx, ty: &V, member: &str) -> bool {
        match &**ty {
            Val::Neu(Head::Global(d), _) => instance(self.ev.g, d, member).is_some(),
            Val::Neu(Head::Var(l), sp) if sp.is_empty() => {
                let Some(of) = ctx.names.get(*l) else { return false };
                ctx.names[l + 1..].iter().any(|n| asked_of(n, of) == Some(member))
            }
            _ => false,
        }
    }

    /// Refuses the call when it leaves out a type that an instance is found for, and argument `i`, which was just checked,
    /// has a value of one type with an instance made one of another: `least(m, 2)` for a `Month` and an `i64`. The order
    /// of the arguments would choose. `before` is how many conversions there were before the argument.
    ///
    /// The value can be anywhere in the argument where the type of the whole follows from it: at the end of a `let`, in
    /// an arm, in a lambda, or in a call in the same way, such as `id(2)` or `Option.some(2)`. So what was converted in the
    /// argument is kept for the calls around this one when the type of this one mentions what it was converted to.
    #[inline(never)]
    pub(crate) fn one_instance(&mut self, ctx: &Ctx, call: Asking, i: usize, before: usize) -> R<()> {
        if self.converted.len() == before {
            return Ok(());
        }
        let mut converted = self.converted.split_off(before);
        // The walk below goes through all parameters, for each argument.
        if left_out(call.args) == 0 {
            return Ok(());
        }
        let mut ends = Vec::new();
        let mut todo: Vec<&Term> = vec![call.args[i].0];
        while let Some(t) = todo.pop() {
            match t {
                Term::Let { body, .. } | Term::Lam { body, .. } => todo.push(body),
                Term::Match { arms, .. } => todo.extend(arms.iter().map(|a| &*a.body)),
                _ => ends.push(t.span()),
            }
        }
        converted.retain(|c| ends.contains(&c.at));
        let places = |n: usize| (0..n).map(|k| vvar(PLACE + k));
        let Some(dom) = self.parameter(call.ty, places(i)).filter(|_| !converted.is_empty()) else { return Ok(()) };
        let (d, m) = (ctx.depth(), left_out(call.args));
        let mut mentioned = Vec::new();
        self.mentioned_in(d, &dom.ty, m, &mut mentioned);
        mentioned.retain(|k| *k < m && mark(call.args[*k].0).is_none());
        let mut asked: Vec<(usize, Name)> = (0..m).filter_map(|k| Some((about(call.args, k)?, mark(call.args[k].0)?.clone()))).collect();
        // A parameter with a `by` takes the function of the type that is in its own.
        for (k, (arg, _)) in call.args.iter().enumerate() {
            let Some(of) = by_instance(arg).filter(|_| k >= m || call.instances.get(k).copied().unwrap_or(false)) else { continue };
            let members = self.members_behind(of);
            let mut about = Vec::new();
            if let Some(p) = self.parameter(call.ty, places(k)).filter(|_| !members.is_empty()) {
                self.mentioned_in(d, &p.ty, m, &mut about);
            }
            about.retain(|k| mark(call.args[*k].0).is_none() && by_instance(call.args[*k].0).is_none());
            asked.extend(about.iter().flat_map(|k| members.iter().map(|member| (*k, member.clone()))));
        }
        for (_, member) in asked.iter().filter(|(of, _)| mentioned.contains(of) && !call.by_goal.get(*of).copied().unwrap_or(false)) {
            let Some(c) = converted.iter().find(|c| self.has_own(ctx, &c.from, member) && self.has_own(ctx, &c.to, member)) else {
                continue;
            };
            let (interface, a, b) = (member.rsplit_once('.').map_or("", |n| n.0), self.show(ctx, &c.to), self.show(ctx, &c.from));
            let d = Diag::new(
                E_TWO_INSTANCES,
                c.of,
                format!("the arguments of this call are a `{a}` and a `{b}`, and each has its own `{interface}`"),
            )
            .note(format!("hint: write the type that is meant: `{}({a}, ..)` or `{0}({b}, ..)`", render(call.head, &[])));
            self.diags.push(d);
            return Err(());
        }
        let mut of_whole = Vec::new();
        if let Some(ty) = self.applied(call.ty, places(call.args.len())) {
            self.mentioned_in(d, &ty, m, &mut of_whole);
        }
        if mentioned.iter().any(|k| of_whole.contains(k)) {
            self.converted.extend(converted.into_iter().map(|c| Converted { at: call.span, ..c }));
        }
        Ok(())
    }

    /// The members that `of`, which stands for an argument with a `by`, takes for the type of the parameter: the one that it
    /// calls, or those that the function behind `by` asks for.
    fn members_behind(&self, of: &TermRef) -> Vec<Name> {
        let mut called = of;
        while let Term::Lam { body, .. } = &**called {
            called = body;
        }
        let Term::Global { name, .. } = spine(called).0 else { return Vec::new() };
        let f = self.ev.g.get(name).and_then(|g| g.decl.as_deref()).and_then(|d| d.fns().find(|f| f.name == *name).cloned());
        let asked: Vec<Name> = f.iter().flat_map(|f| &f.params).filter_map(|p| asked(&p.name).map(Name::from)).collect();
        if asked.is_empty() {
            vec![name.clone()]
        } else {
            asked
        }
    }

    /// Checks `t`, a member of an instance, as an argument. One of a type with parameters is written as
    /// the lambda that calls it, because no function is made at run time.
    pub(crate) fn check_member(&mut self, ctx: &mut Ctx, t: &TermRef, dom: &V, mode: Mode) -> R<TermRef> {
        if mode == Mode::Runtime && matches!(**t, Term::App { .. }) {
            let lambda = self.expanded(ctx, t, dom)?;
            return self.check_arg(ctx, &lambda, dom, mode, Pos::Other);
        }
        self.check_arg(ctx, t, dom, mode, Pos::Other)
    }

    /// Whether running `t` calls a function that a program or the library declares, or takes a value
    /// apart: what builtin functions, constructors and fields do takes no time to speak of.
    fn computes(&self, t: &Term) -> bool {
        let mut found = false;
        walk(t, 0, &mut |n, _| {
            found |= match n {
                Term::Match { .. } => true,
                Term::Global { name, .. } => {
                    self.ev.g.get(name).is_some_and(|g| matches!(g.decl.as_deref(), Some(Decl::Fn(_) | Decl::Rec(_))))
                }
                _ => false,
            }
        });
        found
    }

    /// Whether the function `t` computes nothing before it is called, and nothing in a call that is the same in every call:
    /// a comparison such as `sort.str_le` that the type of a map has can be passed again.
    fn waits(&self, t: &TermRef) -> bool {
        let mut body = t;
        let mut own = 0;
        while let Term::Lam { body: inner, .. } = &**body {
            (body, own) = (inner, own + 1);
        }
        if own == 0 {
            let (head, args) = spine(t);
            return self.is_whole(head, args.len()) == Some(false) && args.iter().all(|(a, _)| !self.computes(a) || self.waits(a));
        }
        let mut waits = true;
        walk(body, 0, &mut |n, depth| {
            let whole = match n {
                Term::Match { .. } => true,
                Term::App { .. } => {
                    let (head, args) = spine(n);
                    self.is_whole(head, args.len()) == Some(true)
                }
                _ => false,
            };
            waits &= !whole || has_var_below(n, own + depth);
        });
        waits
    }

    /// Whether `args` arguments are all that the declared function `head` takes. `None` for anything else.
    fn is_whole(&self, head: &Term, args: usize) -> Option<bool> {
        let Term::Global { name, .. } = head else { return None };
        let f = self.ev.g.get(name)?.decl.as_deref()?.fns().find(|f| *f.name == **name)?;
        Some(f.params.len() <= args)
    }

    /// The parameter `name` of the proof that is argument `i` of `call`.
    fn proof_for(&self, call: &Call, i: usize, name: Name) -> Param {
        let whole = call.args.last().map_or(Span::NONE, |a| a.1);
        Param {
            of: Of::Call(Rc::new(call.head.clone())),
            name,
            position: i + 1,
            whole,
            before: call.before(i).into_iter().zip(call.args.iter().map(|(a, _)| a.span())).collect(),
        }
    }

    /// Checks argument `i` of `call` and reads what its type shows. Returns its value, too, and the parameter.
    #[allow(clippy::type_complexity)]
    fn argument_of(&mut self, ctx: &mut Ctx, call: &mut Call, i: usize, given: Option<(TermRef, V)>) -> R<(TermRef, V, (Mult, V))> {
        let arg = call.args[i].0;
        let Some(dom) = self.parameter(&call.ty, call.before(i)) else {
            // Too many arguments: what is said of a call in full says it.
            return self.err(E_NOT_FUNCTION, arg.span(), "applying a term that is not a function");
        };
        let am = if dom.mult == Mult::Ghost { Mode::Ghost } else { call.mode };
        let pos = if dom.mult == Mult::Ref || (call.assembles && dom.mult == Mult::Linear) { Pos::Place } else { Pos::Other };
        if let Some(name) = mark(arg) {
            let Some(ty) = about(call.args, i).and_then(|of| call.before(i).get(of).cloned()) else { return Err(()) };
            let t = self.member(ctx, &ty, name, dom.mult == Mult::Ghost, arg.span())?;
            let ae = self.check_member(ctx, &t, &dom.ty, am)?;
            let av = self.eval(ctx, &ae);
            return Ok((ae, av, (dom.mult, dom.ty)));
        }
        let before = self.converted.len();
        let mut by = dom.ty.clone();
        let ae = if given.is_none() && self.known(ctx, &dom.ty).is_some() {
            if let Term::Auto { .. } = &**arg {
                self.argument = Some(self.proof_for(call, i, dom.name.clone()));
            }
            let r = self.check_arg(ctx, arg, &dom.ty, am, pos);
            self.one_instance(ctx, call.asking(), i, before)?;
            if r.is_err() {
                self.note_waiting(call.head, (i, call.args.len(), left_out(call.args)), arg.span());
            }
            self.or_hole(r, arg.span())?
        } else {
            let (ae, ty) = match given {
                Some((ae, ty)) => {
                    // Nothing that a short form calls today takes what it is only lent.
                    if !pos.lends() && am == Mode::Runtime && self.borrows(ctx, &ae) && self.is_linear(ctx, &ty) {
                        let d = Diag::new(E_NOT_PLACE, arg.span(), "this still belongs to the value it is part of")
                            .note(format!("its type is linear: {}", self.show(ctx, &ty)));
                        self.diags.push(d);
                        return Err(());
                    }
                    let (ae, ty) = self.with_head_of(ctx, (ae, ty), &dom.ty, arg.span(), (am, pos))?;
                    self.read(ctx.depth(), ctx.depth(), &dom.ty, &ty, &mut call.found);
                    (ae, ty)
                }
                None => {
                    let read = self.read_argument(ctx, call, i, arg, &dom.ty, (am, pos));
                    self.one_instance(ctx, call.asking(), i, before)?;
                    read?
                }
            };
            if is_hole(&ty) {
                return Err(());
            }
            // Now with what it showed.
            self.members_of(ctx, call)?;
            let Some(now) = self.parameter(&call.ty, call.before(i)) else { return Err(()) };
            let fits = match (&*now.ty, &*ty) {
                (Val::Own, Val::Own | Val::Type(0)) => true,
                (Val::Pi(..), _) => self.fits(ctx, &ty, &now.ty, am),
                _ => self.ev.conv(ctx.depth(), &ty, &now.ty),
            };
            if !fits {
                let expected = self.show_open(ctx, call, i);
                let mut d = Diag::new(E_MISMATCH, arg.span(), "type mismatch")
                    .note(format!("expected: {expected}"))
                    .note(format!("actual: {}", self.show(ctx, &ty)));
                d.notes.extend(self.conversion(ctx, &now.ty, &ty));
                self.diags.push(d);
                self.note_waiting(call.head, (i, call.args.len(), left_out(call.args)), arg.span());
                return Err(());
            }
            by = now.ty;
            ae
        };
        let av = if dom.used { self.eval(ctx, &ae) } else { vbad() };
        Ok((ae, av, (dom.mult, by)))
    }

    /// `found`, a value of a refinement of the type that `dom` is an open form of, as one of that type.
    fn with_head_of(&mut self, ctx: &mut Ctx, found: (TermRef, V), dom: &V, span: Span, (mode, pos): (Mode, Pos)) -> R<(TermRef, V)> {
        let Val::Neu(Head::Global(head), _) = &**dom else { return Ok(found) };
        let same = |_: &Checker, ty: &V| matches!(&**ty, Val::Neu(Head::Global(n), _) if n == head);
        self.look_through(ctx, found, &same, span, mode, pos)
    }

    /// Checks `arg`, argument `i`, whose parameter has a type `dom` that is not known completely.
    fn read_argument(
        &mut self,
        ctx: &mut Ctx,
        call: &mut Call,
        i: usize,
        arg: &Term,
        dom: &V,
        (mode, pos): (Mode, Pos),
    ) -> R<(TermRef, V)> {
        // A proc that is passed on is the lambda that calls it, once its parameters are known.
        let mut parameters = dom.clone();
        let mut d = ctx.depth();
        let mut open = false;
        while let Val::Pi(_, _, p, c) = &*parameters {
            open |= self.ev.quote(d, p).is_none_or(|t| has_hole(&t));
            let next = self.ev.inst(c, vvar(d));
            d += 1;
            parameters = next;
        }
        if open && !matches!(arg, Term::Lam { .. }) {
            if let Some(ty) = self.type_passed_on(ctx, arg, dom, mode)? {
                // Its own type says what the parameters are. Each time something more is known, so this ends.
                let known = |call: &Call| call.found.iter().flatten().count();
                let before = known(call);
                self.read_named(ctx.depth(), dom, &ty, &mut call.found);
                self.members_of(ctx, call)?;
                if known(call) > before {
                    let Some(now) = self.parameter(&call.ty, call.before(i)) else { return Err(()) };
                    return self.read_argument(ctx, call, i, arg, &now.ty, (mode, pos));
                }
            }
        }
        let eta = if open || matches!(arg, Term::Lam { .. }) { None } else { self.proc_eta(ctx, arg, dom, mode)? };
        if let Some(lambda) = &eta {
            let before = self.diags.len();
            let read = self.read_lambda(ctx, call, i, lambda, &mut Vec::new(), mode);
            if read.is_err() {
                self.note_left_out(ctx, arg, dom, (mode, pos), before);
            }
            return read;
        }
        if let Term::Lam { .. } = arg {
            return self.read_lambda(ctx, call, i, arg, &mut Vec::new(), mode);
        }
        self.expected = leaves_out(arg).then(|| dom.clone());
        let found = self.infer(ctx, arg, mode, pos)?;
        let (ae, ty) = self.with_head_of(ctx, found, dom, arg.span(), (mode, pos))?;
        self.read(ctx.depth(), ctx.depth(), dom, &ty, &mut call.found);
        Ok((ae, ty))
    }

    /// Checks the lambda `t`, argument `i`, in scope of the parameters `path` that are around it.
    fn read_lambda(&mut self, ctx: &mut Ctx, call: &mut Call, i: usize, t: &Term, path: &mut Vec<V>, mode: Mode) -> R<(TermRef, V)> {
        let outer = ctx.depth() - path.len();
        let expected = |me: &Self, call: &Call, path: &[V]| {
            me.parameter(&call.ty, call.before(i)).and_then(|d| me.applied(&d.ty, path.iter().cloned()))
        };
        let Some(pattern) = expected(self, call, path) else { return Err(()) };
        let (Term::Lam { mult, name, dom, body, span }, Val::Pi(_, _, pdom, _)) = (t, &*pattern) else {
            let (e, ty) = match proc_result(&pattern) {
                Some(b) => {
                    let (e, r) = self.infer_proc_body(ctx, t, mode, t.span())?;
                    self.read(outer, ctx.depth(), b, &r, &mut call.found);
                    (e, Rc::new(Val::Neu(Head::Global(PROC.into()), vec![r])))
                }
                None => {
                    self.lam_depth += 1;
                    let r = self.infer(ctx, t, mode, Pos::Other);
                    self.lam_depth -= 1;
                    let (e, ty) = r?;
                    self.read(outer, ctx.depth(), &pattern, &ty, &mut call.found);
                    (e, ty)
                }
            };
            return Ok((e, ty));
        };
        let written = match &**dom {
            Term::LeftOut { span } => match self.known(ctx, pdom) {
                Some(t) => t,
                None => return self.no_parameter_type(name, *span),
            },
            _ => dom.clone(),
        };
        let (de, sort) = self.check_type(ctx, &written)?;
        let mult = self.function_binder(*mult, sort, *span)?;
        let dv = self.eval(ctx, &de);
        if let Term::LeftOut { span } = &**dom {
            self.find(*span, Slot::Parameter, |_| crate::pretty::written(&de, &ctx.names));
        }
        self.read(outer, ctx.depth(), pdom, &dv, &mut call.found);
        let de = self.written_out(ctx, de, &dv, mult, *span)?;
        path.push(vvar(ctx.depth()));
        ctx.push_var(name.clone(), mult, dv.clone());
        let r = self.read_lambda(ctx, call, i, body, path, mode).and_then(|(e, ty)| Ok((e, self.quote(ctx, &ty, *span)?)));
        ctx.pop(1);
        path.pop();
        let (be, bt) = r?;
        let ty = Val::Pi(mult, name.clone(), dv, Clo { env: self.ev.capture(&ctx.env), body: bt });
        Ok((mk(Term::Lam { mult, name: name.clone(), dom: de, body: be, span: *span }), Rc::new(ty)))
    }

    /// The error for a parameter of a lambda without a type where nothing gives it one.
    pub(crate) fn no_parameter_type<T>(&mut self, name: &str, span: Span) -> R<T> {
        let d = Diag::new(E_PARAMETER_TYPE, span, format!("the type of `{name}` is not known here"))
            .note(format!("hint: write it, `{name}: T`; it may be left out where a lambda is passed to a function and the arguments before it say what it is"));
        self.diags.push(d);
        Err(())
    }

    /// The type of parameter `i` of `call`, with the names of the arguments that are not known.
    fn show_open(&self, ctx: &Ctx, call: &Call, i: usize) -> String {
        let mut scope = ctx.clone();
        let vals = self.named(&mut scope, call);
        self.parameter(&call.ty, vals.into_iter().take(i)).map_or_else(String::new, |d| self.show(&scope, &d.ty))
    }

    /// The arguments of `call`, where one that is not known is a new variable of `scope` with the
    /// name of its parameter.
    fn named(&self, scope: &mut Ctx, call: &Call) -> Vec<V> {
        let mut vals: Vec<V> = Vec::new();
        for v in call
            .found
            .iter()
            .cloned()
            .chain(call.rest.iter().cloned().map(Some))
            .chain(std::iter::repeat_n(None, call.args.len()))
            .take(call.args.len())
        {
            let v = v.unwrap_or_else(|| {
                let name = self.parameter(&call.ty, vals.iter().cloned()).map_or_else(|| "_".into(), |d| d.name);
                scope.push_var(name, Mult::Ghost, vbad());
                vvar(scope.depth() - 1)
            });
            vals.push(v);
        }
        vals
    }

    /// The error for argument `k` of `call`, which is left out and follows from nothing.
    fn not_known<T>(&mut self, ctx: &Ctx, call: &Call, k: usize, goal: Option<&V>) -> R<T> {
        let mut scope = ctx.clone();
        let vals = self.named(&mut scope, call);
        let Some(p) = self.parameter(&call.ty, vals.iter().take(k).cloned()) else { return Err(()) };
        let span = call.args[k].0.span();
        let mut d = Diag::new(E_LEFT_OUT, span, format!("cannot tell `{}`, which this call leaves out", p.name));
        let ret = self.applied(&call.ty, vals).map(|t| self.show(&scope, &t));
        d = d.note(match (goal, ret) {
            (Some(g), Some(r)) => format!("the call has the type `{r}`, and `{}` is expected here", self.show(ctx, g)),
            (_, Some(r)) => format!("it would follow from the type of the call, `{r}`, but nothing here says what that is"),
            _ => "it does not follow from the arguments".to_string(),
        });
        let place = if goal.is_none() { ", or say the type of the value: `let x: T = ..`" } else { "" };
        d = d.note(format!("hint: {}{place}", self.in_full(call.head, call.args.len())));
        self.diags.push(d);
        Err(())
    }

    /// Says how to write the call of `head`, which has `n` arguments, in full.
    fn in_full(&self, head: &Term, n: usize) -> String {
        match self.parameter_names(head) {
            Some((name, params)) => format!("write all arguments: `{name}({})`", params.into_iter().take(n).collect::<Vec<_>>().join(", ")),
            None => "write all arguments".to_string(),
        }
    }

    // ---- forms whose function follows from a type ----

    pub(crate) fn by_type(&mut self, ctx: &mut Ctx, form: Form, args: &[TermRef; 2], span: Span, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        match form {
            Form::At => self.element(ctx, args, span, mode, pos),
            Form::Show { floats } => self.shown_value(ctx, args, (false, floats), span, mode, pos),
            Form::Take { floats } => self.shown_value(ctx, args, (true, floats), span, mode, pos),
            Form::Equal => self.equal(ctx, args, span, mode, pos),
            // Not through here: `infer_term` goes to it by itself, with less on the stack.
            Form::Arith { op, prove } => self.arithmetic(ctx, (op, prove), args, span, mode, pos),
        }
    }

    /// Whether the global `name` is a builtin function, not one that a program declares by itself; for a `part`, which
    /// the library declares, a function.
    fn is_total(&self, name: &str, part: bool) -> bool {
        match self.ev.g.get(name).and_then(|g| g.decl.as_deref()) {
            Some(Decl::Extern(e)) => e.link == Link::Builtin && e.kind == FnKind::Total,
            Some(Decl::Fn(f)) => part && f.kind == FnKind::Total,
            _ => false,
        }
    }

    /// `a`, elaborated, with its type, the function that `table` has for the type, or the type `D` itself under the name
    /// `D.what`, and the number of parameters of the type. `form` is what needs elements.
    fn with_elements(
        &mut self,
        ctx: &mut Ctx,
        a: &TermRef,
        (table, what): (&[(&str, &'static str)], &str),
        form: &str,
        span: Span,
        mode: Mode,
    ) -> R<(TermRef, V, String, usize)> {
        let found = self.infer(ctx, a, mode, Pos::Place)?;
        // A value of a refinement type is the value in it, whether the refinement has such a function or not.
        let (ae, aty) = self.look_through(ctx, found, &|me, ty| me.refined(ty).is_none(), a.span(), mode, Pos::Place)?;
        if is_hole(&aty) {
            return Err(());
        }
        let found = match &*aty {
            Val::Neu(Head::Global(n), sp) => match table.iter().find(|(t, _)| *t == &**n) {
                Some((t, f)) => self.is_total(f, [VEC_PART, TEXT_PART].contains(t)).then(|| (f.to_string(), sp.len())),
                None => self.element_function(n, what, sp.len(), span).map(|f| (f, sp.len())),
            },
            _ => None,
        };
        let Some((f, of)) = found else {
            let types: Vec<String> = INDEXED.iter().map(|(t, _)| format!("`{t}`")).collect();
            let d = Diag::new(E_NOT_INDEXED, a.span(), format!("{form} needs a value that has elements by number"))
                .note(format!("actual: {}", self.show(ctx, &aty)))
                .note(format!("the types that have them: {}", types.join(", ")));
            self.diags.push(match &*aty {
                Val::Neu(Head::Global(n), _) if self.ev.g.get(n).and_then(|g| g.decl.as_deref()).is_some_and(|d| matches!(d, Decl::Data(_))) => {
                    let lent = if self.is_linear(ctx, &aty) { "ref " } else { "" };
                    let at = format!("fn {n}.at({lent}a: .., i: i64) -> ..");
                    d.note(match what {
                        "at" => format!("hint: so has a type with a function `{at} where 0 <= i, i < ..` in its file or in this one"),
                        _ => format!("hint: so has a type with the functions `fn {n}.len({lent}a: ..) -> i64` and `{at} where 0 <= i, i < {n}.len(a)` in its file or in this one"),
                    })
                }
                _ => d,
            });
            return Err(());
        };
        Ok((ae, aty, f, of))
    }

    /// `of.what` for a value of the type `of`, which has `params` parameters, and for `at` a number. As with
    /// [`Checker::function_of`], but what comes after them is ghost: the facts, which a call leaves out.
    fn element_function(&self, of: &str, what: &str, params: usize, span: Span) -> Option<String> {
        let name = format!("{of}.{what}");
        self.ev.g.sought.name(of, &name);
        let decl = |name: &str| self.ev.g.get(name)?.decl.as_deref();
        let (Decl::Fn(f), Some(of)) = (decl(&name)?, decl(of)) else { return None };
        let near = f.span.file == of.span().file || f.span.file == span.file;
        let values = if what == "len" { 1 } else { 2 };
        let ghost = |p: &[vow_core::Param]| p.iter().all(|p| p.mult == Mult::Ghost);
        let rest = f.params.get(params..)?;
        let taken = rest.len() >= values
            && ghost(&f.params[..params])
            && ghost(&rest[values..])
            && rest[..values].iter().all(|p| matches!(p.mult, Mult::Ref | Mult::Many));
        (near && taken && f.kind == FnKind::Total).then_some(name)
    }

    /// The number of elements of `a`, for `for x in a`.
    pub(crate) fn length(&mut self, ctx: &mut Ctx, a: &TermRef, span: Span, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let (ae, aty, f, of) = self.with_elements(ctx, a, (COUNTED, "len"), "`for x in a`", span, mode)?;
        let mut args: Vec<TermRef> = (0..of).map(|_| mk(Term::LeftOut { span: a.span() })).collect();
        args.push(a.clone());
        let r = self.call_of(ctx, &f, args, vec![(ae, aty)], span, mode, pos)?;
        if !self.ev.conv(ctx.depth(), &r.1, &vglobal(I64)) {
            let d = Diag::new(E_NOT_INDEXED, a.span(), format!("`for x in a` needs the number of elements, which `{f}` does not give"));
            self.diags.push(d.note("expected: i64".to_string()).note(format!("actual: {}", self.show(ctx, &r.1))));
            return Err(());
        }
        self.find(span, Slot::Length, |me| me.started(ctx, &f, &r.0, of));
        Ok(r)
    }

    /// `a[i]`: the call of the function that reads an element of the type of `a`, with `auto` for
    /// the proofs that `i` is in bounds.
    fn element(&mut self, ctx: &mut Ctx, [a, i]: &[TermRef; 2], span: Span, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let (ae, aty, f, of) = self.with_elements(ctx, a, (INDEXED, "at"), "`a[i]`", span, mode)?;
        // The parameters of the type come first in `f`, too, and follow from `a`.
        let mut args: Vec<TermRef> = (0..of).map(|_| mk(Term::LeftOut { span: a.span() })).collect();
        args.extend([a.clone(), i.clone()]);
        let facts = self.arity(&f).saturating_sub(args.len());
        args.extend((0..facts).map(|_| mk(Term::Auto { span: i.span() })));
        let r = self.call_of(ctx, &f, args, vec![(ae, aty.clone())], span, mode, pos)?;
        self.find(span, Slot::Element, |me| me.started(ctx, &f, &r.0, of));
        self.find(span, Slot::Facts, |_| (format!("{})", ", auto".repeat(facts)), false));
        Ok(r)
    }

    /// `a == b`: the call of the function that compares two values of the type of `a`. A value of a refinement type
    /// is the value in it, whether the refinement has an `eq` or not: nothing remembers that one was missing.
    fn equal(&mut self, ctx: &mut Ctx, [a, b]: &[TermRef; 2], span: Span, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        if let Some(r) = self.equal_to_number(ctx, [a, b], span, mode, pos) {
            return r;
        }
        let before = Before { errors: self.diags.len(), converted: self.converted.len(), uses: self.proc_uses, depth: ctx.depth() };
        let found = match self.infer(ctx, a, mode, place_of(a)) {
            Ok(found) => found,
            // Beside `x + 1` it can be a number.
            Err(()) if operands(b).is_some() => {
                return self
                    .as_number(ctx, before, |me, ctx| me.call_of(ctx, I64_EQ, vec![a.clone(), b.clone()], Vec::new(), span, mode, pos))
            }
            Err(()) => return Err(()),
        };
        self.equal_to(ctx, ([a, b], vec![found]), span, mode, pos)
    }

    /// [`Checker::equal`] when the first operand is elaborated already, or both are and the second one has the type of the values: `found`.
    pub(crate) fn equal_to(
        &mut self,
        ctx: &mut Ctx,
        ([a, b], found): ([&TermRef; 2], Vec<(TermRef, V)>),
        span: Span,
        mode: Mode,
        pos: Pos,
    ) -> R<(TermRef, V)> {
        let mut found = found.into_iter();
        let Some(first) = found.next() else { return Err(()) };
        let (ae, aty) = self.look_through(ctx, first, &|me, ty| me.refined(ty).is_none(), span, mode, Pos::Place)?;
        if is_hole(&aty) {
            return Err(());
        }
        let head = match &*aty {
            Val::Neu(Head::Global(n), _) => Some(n.clone()),
            _ => None,
        };
        let (f, first) = match head.as_deref() {
            Some(I64) => (I64_EQ.to_string(), 0),
            Some(BOOL) => (STD_EQ_BOOL.to_string(), 0),
            Some(STR) => (STR_EQ.to_string(), 0),
            // As for an `f64`: `==.` compares numbers.
            Some(F32) => return self.no_equality(ctx, &aty, span),
            Some(of) if self.in_constant => {
                let f = if self.has_member(ctx, &aty, EQUAL) { format!("{of}.{EQUAL}") } else { format!("{of}.eq") };
                return self.computes_in_constant("==", &f, span);
            }
            Some(of) => match self.function_of(of, "eq", 2, span) {
                (f, Some(n)) => (f, n - 2),
                _ => {
                    return self.equal_by_instance(ctx, [(a.clone(), Some(operand(ae, &aty))), (b.clone(), None)], &aty, span, (mode, pos))
                }
            },
            None => return self.equal_by_instance(ctx, [(a.clone(), Some(operand(ae, &aty))), (b.clone(), None)], &aty, span, (mode, pos)),
        };
        // The parameters of the type are left out.
        let mut args: Vec<TermRef> = (0..first).map(|_| mk(Term::LeftOut { span: a.span() })).collect();
        args.extend([a.clone(), b.clone()]);
        let given = std::iter::once((ae, aty.clone())).chain(found).collect();
        let r = self.call_of(ctx, &f, args, given, span, mode, pos)?;
        if !self.ev.conv(ctx.depth(), &r.1, &vglobal(BOOL)) {
            return self.no_equality(ctx, &aty, span);
        }
        let number = f == I64_EQ;
        for not in [false, true] {
            let sign = if not { "!" } else { "" };
            self.find(span, Slot::Compares(not), |me| {
                if number {
                    Default::default()
                } else {
                    let (start, hidden) = me.started(ctx, &f, &r.0, first);
                    (format!("{sign}{start}"), hidden)
                }
            });
            let operator = if not { " != " } else { " == " };
            self.find(span, Slot::Between(not), |_| (if number { operator } else { ", " }.to_string(), false));
        }
        self.find(span, Slot::Closes, |_| (if number { "" } else { ")" }.to_string(), false));
        Ok(r)
    }

    /// `a == b` for a type that has the function from an instance.
    fn equal_by_instance(
        &mut self,
        ctx: &mut Ctx,
        args: [(TermRef, Option<Ready>); 2],
        ty: &V,
        span: Span,
        (mode, pos): (Mode, Pos),
    ) -> R<(TermRef, V)> {
        if !self.has_member(ctx, ty, EQUAL) {
            return self.no_equality(ctx, ty, span);
        }
        let (e, bool_, (start, hidden)) = self.call_member(ctx, (ty, EQUAL), args.into(), span, (mode, pos))?;
        for not in [false, true] {
            self.find(span, Slot::Compares(not), |_| (format!("{}{start}", if not { "!" } else { "" }), hidden));
            self.find(span, Slot::Between(not), |_| (", ".to_string(), false));
        }
        self.find(span, Slot::Closes, |_| (")".to_string(), false));
        Ok((e, bool_))
    }

    fn no_equality<T>(&mut self, ctx: &Ctx, ty: &V, span: Span) -> R<T> {
        let hint = match &**ty {
            Val::Neu(Head::Global(n), _) if &**n == F64 => {
                "hint: `==.` compares two `f64`s as numbers, `Eq(f64, a, b)` says that they are the same value".to_string()
            }
            Val::Neu(Head::Global(n), _) if &**n == F32 => {
                "hint: `==.` compares two `f32`s as numbers, `Eq(f32, a, b)` says that they are the same value".to_string()
            }
            Val::Neu(Head::Global(n), _) if self.ev.g.get(format!("{n}.eq").as_str()).is_some() => {
                format!(
                    "hint: `{n}.eq` is no `fn` of two such values with the result `Bool` that stands in the file of the type or in this one; call it by its name"
                )
            }
            Val::Neu(Head::Global(n), _) => {
                // `ref` is refused where there is nothing to lend.
                let lent = if self.is_linear(ctx, ty) { "ref " } else { "" };
                format!("hint: `i64`, `Bool` and `Str` have one, and so has a type with a function `fn {n}.eq({lent}a: .., {lent}b: ..) -> Bool` in its file or in this one; `derive (eq)` writes it")
            }
            Val::Neu(Head::Var(_), _) => {
                format!("hint: `{0}` is any type here; ask for one that has it: `where {0}: std.Equal`", self.show(ctx, ty))
            }
            _ => "hint: `i64`, `Bool` and `Str` have one, and a type `D` with a function `D.eq`".to_string(),
        };
        let d = Diag::new(E_NO_EQUALITY, span, "`==` and `!=` do not compare values of this type")
            .note(format!("actual: {}", self.show(ctx, ty)))
            .note(hint);
        self.diags.push(d);
        Err(())
    }

    /// `buf` with the text of the value `x` after it. With `take`, `x` is a variable that is used only
    /// here: what it owns is used up. An `f64` has a text only with `floats`: which function a value
    /// has must never depend on that another one is missing, because nothing remembers that.
    fn shown_value(
        &mut self,
        ctx: &mut Ctx,
        [buf, x]: &[TermRef; 2],
        (take, floats): (bool, bool),
        span: Span,
        mode: Mode,
        pos: Pos,
    ) -> R<(TermRef, V)> {
        let be = self.check(ctx, buf, &vglobal(STR), mode, Pos::Other)?;
        let found = self.infer(ctx, x, mode, place_of(x))?;
        let (xe, xty) = self.look_through(ctx, found, &|me, ty| me.refined(ty).is_none(), x.span(), mode, Pos::Place)?;
        if is_hole(&xty) {
            return Err(());
        }
        let head = match &*xty {
            Val::Neu(Head::Global(n), _) => Some(n.clone()),
            _ => None,
        };
        let f = match head.as_deref() {
            Some(I64) => STD_PUSH_I64,
            Some(F64) if floats => FLOAT_PUSH,
            Some(F64) => return self.no_text(ctx, &xty, x.span()),
            Some(STR) if mode == Mode::Ghost || if take { self.borrows(ctx, &xe) } else { self.may_lend(ctx, &xe) } => STR_CONCAT,
            // A text that nothing owns is freed after it was added.
            Some(STR) => STD_APPEND,
            _ => {
                let (show, n) = match head {
                    Some(name) if &*name == BOOL => (STD_SHOW_BOOL.into(), Some(1)),
                    Some(name) => self.show_function(&name, x.span()),
                    None => (String::new(), None),
                };
                let Some(n) = n else {
                    if !self.has_member(ctx, &xty, SHOW) {
                        return self.no_text(ctx, &xty, x.span());
                    }
                    let (text, ty, start) =
                        self.call_member(ctx, (&xty, SHOW), vec![(x.clone(), Some(operand(xe, &xty)))], x.span(), (mode, Pos::Other))?;
                    self.find(span, Slot::Adds, |_| (STD_APPEND.to_string(), false));
                    self.find(span, Slot::Shows, |_| start);
                    self.find(span, Slot::Closes, |_| (")".to_string(), false));
                    let given = vec![(be, vglobal(STR)), (text, ty)];
                    return self.call_of(ctx, STD_APPEND, vec![buf.clone(), x.clone()], given, span, mode, pos);
                };
                // The parameters of the type are left out.
                let mut args: Vec<TermRef> = (1..n).map(|_| mk(Term::LeftOut { span: x.span() })).collect();
                args.push(x.clone());
                let text = self.call_of(ctx, &show, args, vec![(xe, xty.clone())], x.span(), mode, Pos::Other)?;
                self.find(span, Slot::Adds, |_| (STD_APPEND.to_string(), false));
                self.find(span, Slot::Shows, |me| me.started(ctx, &show, &text.0, n - 1));
                self.find(span, Slot::Closes, |_| (")".to_string(), false));
                if !self.ev.conv(ctx.depth(), &text.1, &vglobal(STR)) {
                    return self.no_text(ctx, &xty, x.span());
                }
                return self.call_of(ctx, STD_APPEND, vec![buf.clone(), x.clone()], vec![(be, vglobal(STR)), text], span, mode, pos);
            }
        };
        self.find(span, Slot::Adds, |_| (f.to_string(), false));
        self.find(span, Slot::Shows, |_| Default::default());
        self.find(span, Slot::Closes, |_| Default::default());
        self.call_of(ctx, f, vec![buf.clone(), x.clone()], vec![(be, vglobal(STR)), (xe, xty)], span, mode, pos)
    }

    /// The start of the call `t` of `f`: up to and with the comma after its first `n` arguments.
    fn started(&self, ctx: &Ctx, f: &str, t: &Term, n: usize) -> (String, bool) {
        let args: Vec<_> = spine(t).1.into_iter().take(n).map(|(a, _)| crate::pretty::written(a, &ctx.names)).collect();
        let first: String = args.iter().map(|(a, _)| format!("{a}, ")).collect();
        (format!("{f}({first}"), args.iter().any(|a| a.1))
    }

    /// The start of a call of the constructor `ctor`, up to its first field, where `args` are those of the type.
    pub(crate) fn starts(&self, ctx: &Ctx, ctor: &str, args: &[V]) -> (String, bool) {
        let args: Vec<_> = args.iter().map(|a| self.write(ctx, a)).collect();
        let first: String = args.iter().map(|(a, _)| format!("{a}, ")).collect();
        (format!("{ctor}({first}"), args.iter().any(|a| a.1))
    }

    /// The function `of.show` and the number of its parameters when a text may use it for a value of
    /// the type `of` at `span`.
    fn show_function(&self, of: &str, span: Span) -> (String, Option<usize>) {
        self.function_of(of, "show", 1, span)
    }

    /// The function `of.what` and the number of its parameters when a form at `span` may use it for
    /// `values` values of the type `of`: these are lent or copied and come last, and all before them are
    /// ghost. As for a law (laws.rs), it has to be declared in the file of the type or in that of the
    /// form, so that nothing else in a program decides what a file means.
    fn function_of(&self, of: &str, what: &str, values: usize, span: Span) -> (String, Option<usize>) {
        let show = format!("{of}.{what}");
        self.ev.g.sought.name(of, &show);
        let decl = |name: &str| self.ev.g.get(name)?.decl.as_deref();
        let params = match (decl(&show), decl(of)) {
            (Some(Decl::Fn(f)), Some(of)) if f.kind == FnKind::Total => {
                let near = f.span.file == of.span().file || f.span.file == span.file;
                let taken = f.params.len().checked_sub(values).map(|n| f.params.split_at(n)).is_some_and(|(first, last)| {
                    last.iter().all(|p| matches!(p.mult, Mult::Ref | Mult::Many)) && first.iter().all(|p| p.mult == Mult::Ghost)
                });
                (near && taken).then_some(f.params.len())
            }
            _ => None,
        };
        (show, params)
    }

    fn no_text<T>(&mut self, ctx: &Ctx, ty: &V, span: Span) -> R<T> {
        let hint = match &**ty {
            Val::Neu(Head::Global(n), _) if &**n == F64 => {
                "hint: add `import \"std/float.vow\";`, which has the text of an `f64`".to_string()
            }
            Val::Neu(Head::Global(n), _) => {
                format!("hint: `Str`, `i64`, `f64` and `Bool` have one, and so has a type with a function `fn {n}.show(ref x: ..) -> Str` in its file or in this one; `derive (show)` writes it")
            }
            Val::Neu(Head::Var(_), _) => {
                format!("hint: `{0}` is any type here; ask for one that has it: `where {0}: std.Show`", self.show(ctx, ty))
            }
            _ => "hint: `Str`, `i64`, `f64` and `Bool` have one, and a type `D` with a function `D.show`".to_string(),
        };
        let d = Diag::new(E_NO_TEXT, span, "a value of this type has no text").note(format!("actual: {}", self.show(ctx, ty))).note(hint);
        self.diags.push(d);
        Err(())
    }

    fn arity(&self, f: &str) -> usize {
        match self.ev.g.get(f).and_then(|g| g.decl.as_deref()) {
            Some(Decl::Extern(e)) => e.params.len(),
            Some(Decl::Fn(f)) => f.params.len(),
            _ => 0,
        }
    }

    /// The call `f(args)`, where `given` are the first arguments that are not left out, elaborated.
    #[allow(clippy::too_many_arguments)]
    fn call_of(
        &mut self,
        ctx: &mut Ctx,
        f: &str,
        args: Vec<TermRef>,
        given: Vec<(TermRef, V)>,
        span: Span,
        mode: Mode,
        pos: Pos,
    ) -> R<(TermRef, V)> {
        let head = mk(global_at(f, span));
        let t = args.into_iter().fold(head, |fun, arg| mk(Term::App { fun, arg, span }));
        self.infer_call(ctx, &t, given, mode, pos)
    }
}

impl Call<'_> {
    fn asking(&self) -> Asking<'_> {
        Asking { span: self.span, head: self.head, ty: &self.ty, args: self.args, by_goal: &self.by_goal, instances: &self.instances }
    }

    /// The values of the arguments before number `i`: a place for one that is not known.
    fn before(&self, i: usize) -> Vec<V> {
        let found = self.found.iter().enumerate().map(|(k, v)| v.clone().unwrap_or_else(|| vvar(PLACE + k)));
        found.chain(self.rest.iter().cloned()).take(i).collect()
    }
}

fn global_at(name: &str, span: Span) -> Term {
    match &*global(name) {
        Term::Global { name, .. } => Term::Global { name: name.clone(), span },
        t => t.clone(),
    }
}

/// Whether `t` mentions one of the `n` innermost variables.
fn has_var_below(t: &Term, n: u32) -> bool {
    let mut found = false;
    walk(t, 0, &mut |t, k| found |= matches!(t, Term::Var { idx, .. } if idx.checked_sub(k).is_some_and(|j| j < n)));
    found
}
