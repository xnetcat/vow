//! Rule 9 of LANGUAGE.md 7.2 where a type is not known yet: code that is generic over `T` cannot see that a `T` is a
//! function, or has one in it, which keeps something that is freed before. So it is refused where `T` gets its type.
//!
//! There each type that the generic code sees is compared with what it is with the type that is given: `seen` has a
//! variable for a type with a function in it, `given` has the type. Three things are refused (`Why`): a function that owns or
//! borrows an argument, or that is given a function, and gives what hides one, and what tells the code which type `T` is.
//!
//! A variable whose type nobody says at a place where this is asked, such as one from a field, may always be a function.

use vow_core::builtins::{I64, PROC};
use vow_core::{Decl, Diag, Mult, Name, Span, Term, TermRef};
use vow_linear::codes::E_CAPTURED;

use crate::check::{Checker, Ctx};
use crate::globals::Kind;
use crate::pretty::render;
use crate::term_util::{has_var, spine};
use crate::value::{vvar, Head, Stuck, StuckArm, Val, V};

/// How many nodes of a type a message shows.
const SHOWN: usize = 200;

/// How many nodes of a type are gone through for a variable. In a larger one there counts as being one.
const LOOKED_AT: usize = 2_000;

/// What the code that is given the type could do with it.
#[derive(Clone, Copy, PartialEq)]
enum Why {
    /// A function owns or borrows an argument, and its result is a function.
    Argument,
    /// A function is given a function, and its result has one in it.
    Function,
    /// An equation, or a type that is not known, says which type it is.
    Told,
}

/// What a variable is as a type.
#[derive(Clone, Copy, PartialEq)]
enum Class {
    /// No function: what gives it one is refused where it does.
    Plain,
    /// It stands for a type that is given at this place and has a function in it.
    Hides,
    /// Each call of the function whose type this is says what it is.
    Open,
    /// Nobody says what it is: it was read from a field, or a proc gave it.
    Any,
}

/// A variable under those of the context.
struct Under {
    class: Class,
    ty: V,
}

/// What is asked of a type. A value of it is a function, or `deep`: it may have one in it. `sure`: whatever its variables are.
#[derive(Clone, Copy)]
struct Ask {
    deep: bool,
    sure: bool,
}

const MAY_BE: Ask = Ask { deep: false, sure: false };
const SURELY: Ask = Ask { deep: false, sure: true };
const MAY_HAVE: Ask = Ask { deep: true, sure: false };

/// What is known of the function whose result is looked at.
#[derive(Clone, Copy, Default)]
struct Held {
    argument: bool,
    function: bool,
    /// Another function that it is given takes a hidden type.
    hands_on: bool,
}

/// A data type that is looked into: its arguments are values under `under` variables.
struct Opened {
    data: Name,
    args: Vec<V>,
    under: usize,
}

struct Look<'a, 'g> {
    ck: &'a Checker<'g>,
    ctx: &'a Ctx,
    under: Vec<Under>,
    /// Whether it is the result of a call of a declaration with all its arguments. What that does with a type that nobody says it does
    /// with all types, and when it was given this one it was asked what it can do (`call_hides`).
    declared: bool,
    /// Whether an argument that is owned or borrowed counts. Inside of a data type it does not: who makes the value is asked.
    arguments: bool,
    /// The data types looked into for what they say of some of their arguments, and for which.
    told: Vec<(Name, Vec<bool>)>,
}

impl<'a, 'g> Look<'a, 'g> {
    fn new(ck: &'a Checker<'g>, ctx: &'a Ctx) -> Look<'a, 'g> {
        Look { ck, ctx, under: Vec::new(), declared: false, arguments: true, told: Vec::new() }
    }

    fn depth(&self) -> usize {
        self.ctx.depth() + self.under.len()
    }

    /// Looks at what `f` does with one more variable of the type `ty`, of the class `class` if it can be a type.
    fn with<T>(&mut self, class: Class, ty: &V, f: impl FnOnce(&mut Self, V) -> T) -> T {
        let v = self.push(class, ty);
        let found = f(self, v);
        self.under.pop();
        found
    }

    fn push(&mut self, class: Class, ty: &V) -> V {
        let class = if class == Class::Hides || self.of_types(ty) { class } else { Class::Plain };
        let v = vvar(self.depth());
        self.under.push(Under { class, ty: ty.clone() });
        v
    }

    fn class(&self, l: usize) -> Class {
        match l.checked_sub(self.ctx.depth()) {
            Some(i) => self.under.get(i).map_or(Class::Any, |u| u.class),
            None if !self.declared && self.ctx.types.contains(&l) => Class::Any,
            None => Class::Plain,
        }
    }

    /// Whether what has the type `ty` is a type or a function that gives one, or may be.
    fn of_types(&mut self, ty: &V) -> bool {
        let (mut t, args) = match &**ty {
            Val::Type(_) | Val::Own => return true,
            Val::Pi(_, _, a, c) => return self.with(Class::Plain, a, |me, v| me.of_types(&me.ck.ev.inst(c, v))),
            Val::Neu(h, args) => match h {
                Head::Var(l) => match l.checked_sub(self.ctx.depth()) {
                    Some(i) => (self.under.get(i).map(|u| u.ty.clone()), args),
                    None => (self.ctx.tys.get(*l).cloned(), args),
                },
                Head::Global(n) => match self.ck.ev.g.get(n) {
                    Some(g) if !matches!(g.kind, Kind::Data { .. } | Kind::Opaque) => (Some(g.ty.clone()), args),
                    _ => return false,
                },
                Head::Match(m) => (Some(self.ck.ev.inst(&m.motive, m.scrut.clone())), args),
                Head::Elim(p) => (Some(self.ck.ev.apply(&self.ck.ev.apply(&p[3], p[2].clone()), p[4].clone())), args),
                _ => return false,
            },
            _ => return false,
        };
        for a in args {
            let next = match t.as_deref() {
                Some(Val::Pi(_, _, _, c)) => self.ck.ev.inst(c, a.clone()),
                _ => return false,
            };
            t = Some(next);
        }
        matches!(t.as_deref(), Some(Val::Type(n)) if *n > 0)
    }

    /// The body of an arm of a stuck match, with variables for what it binds.
    fn arm<T>(&mut self, m: &Stuck, a: &StuckArm, f: impl FnOnce(&mut Self, V) -> T) -> T {
        let (ck, before) = (self.ck, self.under.len());
        let mut vars = Vec::with_capacity(a.binders.len() + 1);
        if let Val::Neu(Head::Global(data), args) = &*m.scrut_ty {
            if let Some(Decl::Data(data)) = ck.ev.g.get(data).and_then(|g| g.decl.as_deref()) {
                let mut env = args.clone();
                for f in data.ctors.iter().find(|c| c.name == a.ctor).map_or(&[][..], |c| &c.fields) {
                    let v = self.push(Class::Any, &ck.ev.eval(&env, &f.ty));
                    env.push(v.clone());
                    vars.push(v);
                }
            }
        }
        // The equation, which is no type.
        while vars.len() < a.binders.len() + usize::from(m.eq_name.is_some()) {
            vars.push(self.push(Class::Any, &m.scrut_ty));
        }
        let found = f(self, ck.ev.inst_n(&a.body, &vars));
        self.under.truncate(before);
        found
    }

    /// Whether `v` mentions a variable that is bound inside of the type that is looked at: each call says what it is.
    fn bound_in(&self, v: &V) -> bool {
        let Some(t) = self.ck.ev.quote_max(self.depth(), v, LOOKED_AT) else { return true };
        (0..).zip(self.under.iter().rev()).any(|(i, u)| u.class != Class::Hides && has_var(&t, i))
    }

    /// Whether the type `v`, or what the function `v` gives, is one of functions or may become it, as `ask` says.
    fn function(&mut self, v: &V, ask: Ask, seen: &mut Vec<Opened>) -> bool {
        match &**v {
            Val::Pi(..) => true,
            Val::Lam(_, _, a, c) => self.with(Class::Plain, a, |me, x| me.function(&me.ck.ev.inst(c, x), ask, seen)),
            // `F(A)` with a function type `A` may be `A`.
            Val::Neu(Head::Var(l), args) => match self.class(*l) {
                Class::Any => true,
                Class::Open if !ask.sure => true,
                _ => args.iter().any(|a| self.function(a, ask, seen)),
            },
            Val::Neu(Head::Match(m), _) => {
                if !self.ck.is_sort(&self.ck.ev.inst(&m.motive, m.scrut.clone()), self.depth()) {
                    return false;
                }
                if ask.sure {
                    !m.arms.is_empty()
                        && !self.bound_in(&m.scrut)
                        && m.arms.iter().all(|a| self.arm(m, a, |me, body| me.function(&body, ask, seen)))
                } else {
                    m.arms.iter().any(|a| self.arm(m, a, |me, body| me.function(&body, ask, seen)))
                }
            }
            Val::Neu(Head::Elim(p), _) => self.function(&p[5], ask, seen),
            Val::Neu(Head::Global(name), args) if &**name == PROC => args.iter().any(|a| self.function(a, ask, seen)),
            Val::Neu(Head::Global(name), args) => match self.ck.type_function(name) {
                Some(body) => {
                    !ask.sure && self.ck.ends_in_function(body, ask.deep, &mut Vec::new(), &mut vec![name.clone()])
                        || args.iter().any(|a| self.function(a, ask, seen))
                }
                None if ask.deep && self.ck.is_type_name(name) => {
                    args.iter().any(|a| self.function(a, ask, seen)) || self.in_a_field((name, args), ask, seen)
                }
                None => false,
            },
            _ => false,
        }
    }

    /// Whether a value of the data type `name` with the arguments `args` may have a function in a field that is not ghost.
    fn in_a_field(&mut self, (name, args): (&Name, &[V]), ask: Ask, seen: &mut Vec<Opened>) -> bool {
        if !self.ck.ev.g.has_functions(name, || self.ck.some_field_has_function(name, &mut Vec::new())) {
            return false;
        }
        let Some(Decl::Data(data)) = self.ck.ev.g.get(name).and_then(|g| g.decl.as_deref()) else { return false };
        // `A(0)` may have in it what `A(1)` has not. A type that comes again with other arguments is looked into once more, with
        // arguments that nothing is known of. That tells what any others can do to it, so there is no third time, however many
        // there are. (What they are themselves was looked at above.)
        let d = self.depth();
        let mut before = seen.iter().filter(|o| o.data == *name);
        let known = match (before.next(), before.next()) {
            (None, _) => true,
            // A variable is the same at any depth below it.
            (Some(o), None) if !args.iter().zip(&o.args).all(|(a, b)| self.ck.ev.conv(d.max(o.under), a, b)) => false,
            _ => return false,
        };
        let outside = self.under.len();
        let args: Vec<V> = if known { args.to_vec() } else { self.parameters(&data.params) };
        seen.push(Opened { data: name.clone(), args: args.clone(), under: self.depth() });
        let inside = self.under.len();
        let found = data.ctors.iter().any(|c| {
            let mut env = args.clone();
            let found = c.fields.iter().any(|f| {
                let ty = self.ck.ev.eval(&env, &f.ty);
                let found = f.mult != Mult::Ghost && self.function(&ty, ask, seen);
                env.push(self.push(Class::Any, &ty));
                found
            });
            self.under.truncate(inside);
            found
        });
        self.under.truncate(outside);
        found
    }

    /// New variables for the parameters `of` a data type.
    fn parameters(&mut self, of: &[vow_core::Param]) -> Vec<V> {
        let mut env = Vec::with_capacity(of.len());
        for p in of {
            let ty = self.ck.ev.eval(&env, &p.ty);
            env.push(self.push(Class::Plain, &ty));
        }
        env
    }

    /// Whether `v`, as a type or a value with types in it, mentions a type that is hidden.
    fn names(&mut self, v: &V) -> bool {
        match &**v {
            Val::Pi(_, _, a, c) | Val::Lam(_, _, a, c) => {
                self.names(a) || self.with(Class::Open, a, |me, x| me.names(&me.ck.ev.inst(c, x)))
            }
            Val::Eq(a, b, c) => [a, b, c].into_iter().any(|v| self.names(v)),
            Val::Neu(Head::Var(l), args) => self.class(*l) == Class::Hides || args.iter().any(|a| self.names(a)),
            Val::Neu(Head::Match(m), args) => {
                args.iter().chain([&m.scrut]).any(|a| self.names(a)) || m.arms.iter().any(|a| self.arm(m, a, |me, body| me.names(&body)))
            }
            Val::Neu(Head::Elim(p), args) => args.iter().chain([&p[1], &p[2], &p[5]]).any(|a| self.names(a)),
            Val::Neu(Head::Global(name), args) => {
                let Some(g) = self.ck.ev.g.get(name) else { return false };
                let of = match &g.kind {
                    Kind::Data { .. } | Kind::Opaque => 0,
                    // The parameters of its type say nothing of the value.
                    Kind::Ctor { params, .. } => *params,
                    Kind::Builtin(_) => return false,
                    _ if self.gives_types(&g.ty) => 0,
                    _ => return false,
                };
                args.iter().skip(of).any(|a| self.names(a))
            }
            _ => false,
        }
    }

    /// Whether a function of the type `ty` gives types, or a value that can have one in it.
    fn gives_types(&mut self, ty: &V) -> bool {
        match &**ty {
            Val::Pi(_, _, a, c) => self.with(Class::Plain, a, |me, v| me.gives_types(&me.ck.ev.inst(c, v))),
            Val::Neu(Head::Global(n), _) if self.ck.is_type_name(n) => match self.ck.ev.g.get(n).and_then(|g| g.decl.as_deref()) {
                Some(Decl::Data(d)) => crate::check::level(d.sort) > 0,
                _ => false,
            },
            _ => self.of_types(ty),
        }
    }

    /// Whether a value of the type `v` may have a function in it if a call says so.
    fn is_open(&mut self, v: &V) -> bool {
        self.function(v, MAY_HAVE, &mut Vec::new()) && self.bound_in(v)
    }

    /// Whether what has the type `v` is a function that is given something of a hidden type, or has one in it, and may give any
    /// type: `(x: T) -> R`.
    fn takes_hidden(&mut self, v: &V) -> bool {
        match &**v {
            Val::Pi(m, _, a, c) => {
                (*m != Mult::Ghost && self.names(a)) || self.with(Class::Open, a, |me, x| me.takes_hidden(&me.ck.ev.inst(c, x)))
            }
            Val::Neu(Head::Match(m), _) => m.arms.iter().any(|a| self.arm(m, a, |me, body| me.takes_hidden(&body))),
            Val::Neu(Head::Global(_), args) => args.iter().any(|a| self.names(a)) && args.iter().any(|a| self.bound_in(a)),
            _ => false,
        }
    }

    /// What `seen` lets code do that does not know what is `given`. It is the result of a function of which `held` is known.
    fn hides(&mut self, held: Held, seen: &V, given: &V) -> Option<Why> {
        // `(f: (n: i64) -> i64, then: (x: T) -> R) -> R` gives a `T` when it is called with `R` = `T`. So does one that borrows an
        // `a: Str` in place of `f`: it can give `then` a lambda that borrows it.
        if (held.function || held.argument) && held.hands_on && !matches!(**seen, Val::Pi(..)) && self.is_open(seen) {
            return Some(if held.argument { Why::Argument } else { Why::Function });
        }
        match (&**seen, &**given) {
            (Val::Pi(_, _, a, c), Val::Pi(m, _, b, e)) => {
                if let Some(why) = self.hides(Held::default(), a, b) {
                    return Some(why);
                }
                // The variables of these types are not in the context, so that nothing is known of theirs.
                let unknown = matches!(&**b, Val::Neu(Head::Var(l), _) if *l >= self.ctx.depth());
                let held = Held {
                    argument: held.argument
                        || self.arguments && matches!(m, Mult::Linear | Mult::Ref) && (unknown || self.ck.is_linear(self.ctx, b)),
                    function: held.function || *m != Mult::Ghost && self.function(a, MAY_HAVE, &mut Vec::new()),
                    hands_on: held.hands_on || *m != Mult::Ghost && self.takes_hidden(a),
                };
                self.with(Class::Open, a, |me, x| me.hides(held, &me.ck.ev.inst(c, x.clone()), &me.ck.ev.inst(e, x)))
            }
            (Val::Lam(_, _, a, c), Val::Lam(_, _, _, e)) => {
                self.with(Class::Open, a, |me, x| me.hides(Held::default(), &me.ck.ev.inst(c, x.clone()), &me.ck.ev.inst(e, x)))
            }
            (Val::Eq(a, b, c), Val::Eq(x, ..)) => {
                if self.names(b) || self.names(c) {
                    return Some(Why::Told);
                }
                self.hides(Held::default(), a, x)
            }
            // The code may find out which arm it is.
            (Val::Neu(Head::Match(m), _), Val::Neu(Head::Match(n), _)) if m.arms.len() == n.arms.len() => {
                m.arms.iter().zip(&n.arms).find_map(|(a, b)| {
                    let given = self.arm(n, b, |_, body| body);
                    self.arm(m, a, |me, seen| me.hides(held, &seen, &given))
                })
            }
            (Val::Neu(Head::Match(m), _), _) => m.arms.iter().find_map(|a| self.arm(m, a, |me, seen| me.hides(held, &seen, given))),
            _ => self.result_hides(held, seen, given).or_else(|| self.parts_hide(held, seen, given)),
        }
    }

    /// `hides` where `seen` is no function type: what a function gives of which `held` is known.
    fn result_hides(&mut self, held: Held, seen: &V, given: &V) -> Option<Why> {
        if !(held.argument || held.function) || !self.names(seen) {
            return None;
        }
        // If the code sees that it gets a function, it makes no such call (`no_function_keeps`).
        if held.argument && self.function(given, MAY_BE, &mut Vec::new()) && !self.function(seen, SURELY, &mut Vec::new()) {
            return Some(Why::Argument);
        }
        // Here that is no help: in a lambda that gives on its own argument it may make the call, and take the `T` out of the result.
        (held.function && self.function(given, MAY_HAVE, &mut Vec::new())).then_some(Why::Function)
    }

    /// `hides` for the parts of a type that is no function type.
    fn parts_hide(&mut self, held: Held, seen: &V, given: &V) -> Option<Why> {
        let Val::Neu(head, args) = &**seen else { return None };
        match head {
            // What a type function does with a type is not known, or is not followed.
            Head::Var(_) => args.iter().any(|a| self.names(a)).then_some(Why::Told),
            Head::Elim(_) => self.names(seen).then_some(Why::Told),
            Head::Global(name) if self.ck.type_function(name).is_some() => args.iter().any(|a| self.names(a)).then_some(Why::Told),
            Head::Global(name) => {
                if let Val::Neu(Head::Global(g), given) = &**given {
                    if g == name && given.len() == args.len() {
                        let held = if &**name == PROC { held } else { Held::default() };
                        if let Some(why) = args.iter().zip(given).find_map(|(s, g)| self.hides(held, s, g)) {
                            return Some(why);
                        }
                    }
                }
                let hidden: Vec<bool> = args.iter().map(|a| self.names(a)).collect();
                self.fields_tell(name, hidden)
            }
            _ => None,
        }
    }

    /// `hides` for the fields, ghost ones too, of the data type `name`, some of whose arguments are `hidden`.
    fn fields_tell(&mut self, name: &Name, hidden: Vec<bool>) -> Option<Why> {
        if !hidden.contains(&true) || self.told.iter().any(|(n, h)| n == name && *h == hidden) {
            return None;
        }
        let ck = self.ck;
        let Some(Decl::Data(data)) = ck.ev.g.get(name).and_then(|g| g.decl.as_deref()) else { return None };
        if *data.name != **name {
            return None;
        }
        self.told.push((name.clone(), hidden.clone()));
        let none = Ctx::default();
        let mut look = Look { arguments: false, told: std::mem::take(&mut self.told), ..Look::new(ck, &none) };
        let (mut seen, mut given) = (Vec::new(), Vec::new());
        for (p, hides) in data.params.iter().zip(hidden) {
            let ty = ck.ev.eval(&seen, &p.ty);
            seen.push(look.push(if hides { Class::Hides } else { Class::Plain }, &ty));
            // What is given has a function in it, whatever it is.
            given.push(if hides { look.push(Class::Any, &ty) } else { seen.last().cloned()? });
        }
        let inside = look.under.len();
        let found = data.ctors.iter().find_map(|c| {
            ck.ev.budget.charge(c.fields.len() as u64);
            let (mut seen, mut given) = (seen.clone(), given.clone());
            let found = c.fields.iter().find_map(|f| {
                let ty = ck.ev.eval(&seen, &f.ty);
                let why = look.hides(Held::default(), &ty, &ck.ev.eval(&given, &f.ty));
                let v = look.push(Class::Any, &ty);
                seen.push(v.clone());
                given.push(v);
                why
            });
            look.under.truncate(inside);
            found
        });
        self.told = look.told;
        found
    }

    /// What the code sees of something with the type `ty` and the value `v`, and what it is: a variable if there is a function in it.
    /// Without a value it is one that a later call says.
    fn give(&mut self, ty: &V, v: Option<&V>) -> (V, V) {
        match v {
            None => {
                let x = self.push(Class::Open, ty);
                (x.clone(), x)
            }
            Some(v) if self.function(v, MAY_HAVE, &mut Vec::new()) => (self.push(Class::Hides, ty), v.clone()),
            Some(v) => {
                self.push(Class::Plain, ty);
                (v.clone(), v.clone())
            }
        }
    }

    /// The types `tys`, each in scope of `seen` and of those before it: where one hides a function when the variables have the
    /// values `values`, or are those of an arm.
    fn telescope(&mut self, tys: &[TermRef], mut seen: Vec<V>, mut given: Vec<V>, values: Option<&[V]>) -> Option<Why> {
        tys.iter().enumerate().find_map(|(i, ty)| {
            let (s, g) = (self.ck.ev.eval(&seen, ty), self.ck.ev.eval(&given, ty));
            let why = self.hides(Held::default(), &s, &g);
            let (x, y) = match values {
                Some(values) => self.give(&s, values.get(i)),
                None => {
                    let x = self.push(Class::Any, &s);
                    (x.clone(), x)
                }
            };
            seen.push(x);
            given.push(y);
            why
        })
    }
}

impl Checker<'_> {
    /// Whether the value `v` is a function type or may become one: a type function with such a result, a `match` that is not
    /// decided and has such an arm, a type from a field, or the result of a proc type. A type parameter is none, since it is
    /// looked at where it gets its type. `declared`: `v` is the type of a call of a declaration with all its arguments.
    pub(crate) fn may_be_function(&self, ctx: &Ctx, v: &V, declared: bool) -> bool {
        Look { declared, ..Look::new(self, ctx) }.function(v, MAY_BE, &mut Vec::new())
    }

    /// Whether a value of the type `v` may have a function in it that is not ghost. (What `fun.Proc` keeps is known
    /// when its instance is made: `kept.rs` in `vow-lower`.)
    pub(crate) fn has_function(&self, ctx: &Ctx, v: &V, declared: bool) -> bool {
        Look { declared, ..Look::new(self, ctx) }.function(v, MAY_HAVE, &mut Vec::new())
    }

    /// Whether a variable of the type `ty` is a type, or may be one.
    pub(crate) fn is_of_types(&self, ctx: &Ctx, ty: &V) -> bool {
        Look::new(self, ctx).of_types(ty)
    }

    /// Whether `ty` is a sort, or the type of functions that give types.
    fn is_sort(&self, ty: &V, d: usize) -> bool {
        match &**ty {
            Val::Type(_) | Val::Own => true,
            Val::Pi(_, _, _, c) => self.is_sort(&self.ev.inst(c, vvar(d)), d + 1),
            _ => false,
        }
    }

    /// Whether `name` is that of a type, such as `vec.Vec`, and not of a value or a function.
    fn is_type_name(&self, name: &str) -> bool {
        self.ev.g.get(name).is_some_and(|g| matches!(g.kind, Kind::Data { .. } | Kind::Opaque))
    }

    /// The body of the `fn` with this name, if what it returns is a type.
    fn type_function(&self, name: &str) -> Option<&TermRef> {
        let g = self.ev.g.get(name)?;
        let (Kind::Fn { .. }, Some(d)) = (&g.kind, g.decl.as_deref()) else { return None };
        let f = d.fns().find(|f| *f.name == *name)?;
        let mut ret = &f.ret;
        while let Term::Pi { cod, .. } = &**ret {
            ret = cod;
        }
        let value = match &**ret {
            Term::Eq { .. } => true,
            // `(ghost A: Type(1), x: A) -> A` gives a type for `A` = `Type`.
            Term::Var { idx, .. } => {
                let of = f.params.len().checked_sub(*idx as usize + 1).and_then(|i| f.params.get(i));
                !of.is_some_and(|p| matches!(&*p.ty, Term::Type { level, .. } if *level > 0))
            }
            Term::App { .. } | Term::Global { .. } => {
                let (head, _) = spine(ret);
                let Term::Global { name, .. } = head else { return Some(&f.body) };
                &**name == I64 || matches!(self.ev.g.get(name).and_then(|g| g.decl.as_deref()), Some(Decl::Data(_) | Decl::TypeConst(_)))
            }
            _ => false,
        };
        (!value).then_some(&f.body)
    }

    /// Whether the body `t` of a type function that is not unfolded, being recursive or `decreases`, has a function
    /// type at one of its ends, or, when `deep`, a type with a function in it. `fields` says for each variable that is bound in
    /// it whether it is a field.
    fn ends_in_function(&self, t: &Term, deep: bool, fields: &mut Vec<bool>, seen: &mut Vec<Name>) -> bool {
        let depth = fields.len();
        let found = match t {
            Term::Pi { .. } => true,
            Term::Lam { body, .. } => {
                fields.push(false);
                self.ends_in_function(body, deep, fields, seen)
            }
            Term::Let { val, body, .. } => {
                let value = self.ends_in_function(val, deep, fields, seen);
                fields.push(false);
                value || self.ends_in_function(body, deep, fields, seen)
            }
            Term::Match { arms, eq_name, .. } => arms.iter().any(|a| {
                fields.resize(depth + a.binders.len() + usize::from(eq_name.is_some()), true);
                let found = self.ends_in_function(&a.body, deep, fields, seen);
                fields.truncate(depth);
                found
            }),
            Term::EqElim { base, .. } => self.ends_in_function(base, deep, fields, seen),
            Term::Var { idx, .. } => depth.checked_sub(*idx as usize + 1).is_some_and(|l| fields[l]),
            Term::App { .. } | Term::Global { .. } => {
                let (head, args) = spine(t);
                let own = match head {
                    Term::Global { name, .. } if seen.contains(name) => false,
                    Term::Global { name, .. } => match self.type_function(name) {
                        Some(b) => {
                            seen.push(name.clone());
                            self.ends_in_function(b, deep, &mut Vec::new(), seen)
                        }
                        None => deep && self.some_field_has_function(name, seen),
                    },
                    _ => self.ends_in_function(head, deep, fields, seen),
                };
                own || args.iter().any(|(a, _)| self.ends_in_function(a, deep, fields, seen))
            }
            _ => false,
        };
        fields.truncate(depth);
        found
    }

    /// Whether a value of the data type `name` may have a function in it when nothing is known of its arguments: then it
    /// depends on them whether it has. `seen` are the types that are looked into.
    fn some_field_has_function(&self, name: &Name, seen: &mut Vec<Name>) -> bool {
        let Some(Decl::Data(data)) = self.ev.g.get(name).and_then(|g| g.decl.as_deref()) else { return false };
        if *data.name != **name || seen.contains(name) {
            return false;
        }
        seen.push(name.clone());
        let none = Ctx::default();
        let mut look = Look::new(self, &none);
        let params = look.parameters(&data.params);
        data.ctors.iter().any(|c| {
            let mut env = params.clone();
            let found = c.fields.iter().any(|f| {
                let ty = self.ev.eval(&env, &f.ty);
                let found = f.mult != Mult::Ghost && look.plainly(&ty, seen);
                env.push(look.push(Class::Any, &ty));
                found
            });
            look.under.truncate(params.len());
            found
        })
    }

    fn refuse_hidden(&mut self, span: Span, why: Why, notes: Vec<String>) {
        let (msg, hint) = match why {
            Why::Argument => (
                "a type given here is a function type, and a function that returns it might keep the argument that it owns or borrows",
                "let this call give a value that is no function, such as a number or a data value, and write the function that uses it after the call",
            ),
            Why::Function => (
                "a type given here has a function in it, and a function that gives it back might keep the function that it is given",
                "let the function that is given call the other one and return what comes out, or write this code for the function type itself",
            ),
            Why::Told => (
                "a type given here has a function in it, and code that should not see this is told which type it is",
                "leave out the equation or the type that says so, or write this code for the function type itself",
            ),
        };
        let mut d = Diag::new(E_CAPTURED, span, msg);
        for n in notes {
            d = d.note(n);
        }
        let d = d.note(format!("hint: {hint}"));
        match &self.aside {
            Some(aside) => aside.borrow_mut().push(d),
            None => self.diags.push(d),
        }
    }

    /// The call at `at` of a function of the type `whole` with the arguments `vals`, a value that no type depends on
    /// being left out as something bad.
    pub(crate) fn call_hides(&mut self, ctx: &Ctx, whole: &V, vals: &[(V, Span)], at: Span) {
        let mut look = Look::new(self, ctx);
        if !vals.iter().any(|(v, _)| look.function(v, MAY_HAVE, &mut Vec::new())) {
            return;
        }
        let (mut seen, mut given) = (whole.clone(), whole.clone());
        let mut names = ctx.names.clone();
        // The types with functions in them, where they stand and where the first of them was written.
        let mut types = Vec::new();
        let (mut found, mut i) = (None, 0);
        while let (Val::Pi(_, x, a, c), Val::Pi(_, _, b, e)) = (&*seen.clone(), &*given.clone()) {
            let arg = vals.get(i);
            if let Some(why) = look.hides(Held::default(), a, b) {
                found = Some((why, arg.map_or(at, |a| a.1), look.written(a, &names).map(|t| format!("for: {x}: {t}"))));
                break;
            }
            let (s, g) = look.give(a, arg.map(|a| &a.0));
            if look.under.last().is_some_and(|u| u.class == Class::Hides) {
                types.extend(look.written(&g, &names).map(|t| format!("given: {x} = {t}")));
            }
            names.push(x.clone());
            (seen, given) = (self.ev.inst(c, s), self.ev.inst(e, g));
            i += 1;
        }
        let found = found.or_else(|| {
            let why = look.hides(Held::default(), &seen, &given)?;
            Some((why, at, look.written(&seen, &names).map(|t| format!("for the result: {t}"))))
        });
        if let Some((why, span, place)) = found {
            types.extend(place);
            self.refuse_hidden(span, why, types);
        }
    }

    /// The fields `tys` of a value whose data type has the arguments `args`.
    pub(crate) fn fields_hide(&mut self, ctx: &Ctx, args: &[V], tys: &[TermRef], at: Span) {
        let mut look = Look::new(self, ctx);
        if !args.iter().any(|a| look.function(a, MAY_HAVE, &mut Vec::new())) {
            return;
        }
        let (seen, given) = args.iter().map(|a| look.give(&Val::Type(0).into(), Some(a))).unzip();
        // Who reads the field sees the types that are given. What it says of them it said to who made the value.
        if let Some(why) = look.telescope(tys, seen, given, None).filter(|why| *why != Why::Told) {
            self.refuse_hidden(at, why, Vec::new());
        }
    }

    /// The variables of a loop with the types `tys`, in scope of `outer`, get the values `vals`.
    pub(crate) fn round_hides(&mut self, ctx: &Ctx, outer: &[V], tys: &[TermRef], vals: &[V], at: Span) {
        let mut look = Look::new(self, ctx);
        if !vals.iter().any(|v| look.function(v, MAY_HAVE, &mut Vec::new())) {
            return;
        }
        if let Some(why) = look.telescope(tys, outer.to_vec(), outer.to_vec(), Some(vals)) {
            self.refuse_hidden(at, why, Vec::new());
        }
    }

    /// `Eq.elim` takes what has the type `motive(from)` for something of the type `motive(to)`.
    pub(crate) fn elim_hides(&mut self, ctx: &Ctx, motive: &V, [from, to]: [&V; 2], [before, after]: [&V; 2], at: Span) {
        let mut look = Look::new(self, ctx);
        if !look.function(from, MAY_HAVE, &mut Vec::new()) && !look.function(to, MAY_HAVE, &mut Vec::new()) {
            return;
        }
        let y = look.push(Class::Hides, &Val::Type(0).into());
        let e = look.push(Class::Plain, &Val::Type(0).into());
        let seen = self.ev.apply(&self.ev.apply(motive, y), e);
        let found = [before, after].into_iter().find_map(|v| look.hides(Held::default(), &seen, v));
        // That the sides are equal is no news here.
        if let Some(why) = found.filter(|why| *why != Why::Told) {
            self.refuse_hidden(at, why, Vec::new());
        }
    }
}

impl Look<'_, '_> {
    /// [`Look::function`] for a field of a type of which nothing is known, `seen` being the types around it.
    fn plainly(&mut self, ty: &V, seen: &mut Vec<Name>) -> bool {
        if self.function(ty, MAY_BE, &mut Vec::new()) {
            return true;
        }
        match &**ty {
            Val::Neu(Head::Match(m), _) => m.arms.iter().any(|a| self.arm(m, a, |me, body| me.plainly(&body, seen))),
            Val::Neu(Head::Elim(p), _) => self.plainly(&p[5], seen),
            Val::Neu(Head::Global(name), args) => match self.ck.type_function(name) {
                Some(_) if seen.contains(name) => args.iter().any(|a| self.plainly(a, seen)),
                Some(body) => {
                    seen.push(name.clone());
                    self.ck.ends_in_function(body, true, &mut Vec::new(), seen) || args.iter().any(|a| self.plainly(a, seen))
                }
                None if self.ck.is_type_name(name) => {
                    args.iter().any(|a| self.plainly(a, seen)) || self.ck.some_field_has_function(name, seen)
                }
                None => false,
            },
            Val::Lam(_, _, a, c) => self.with(Class::Plain, a, |me, x| me.plainly(&me.ck.ev.inst(c, x), seen)),
            Val::Neu(Head::Var(_), args) => args.iter().any(|a| self.plainly(a, seen)),
            _ => false,
        }
    }

    /// `v` as a note shows it, where the variables have these names.
    fn written(&self, v: &V, names: &[Name]) -> Option<String> {
        self.ck.ev.quote_max(self.depth(), v, SHOWN).map(|t| render(&t, names))
    }
}
