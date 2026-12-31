//! The statements that an `interface` and an `instance` stand for, and the parameters behind `where T: Name`
//! (docs/LANGUAGE.md 5.14), for [`crate::statement`].
//!
//! An interface `I(T)` with a member `m` is the declaration `I.m`, whose parameters are `T`, one for each member up to
//! `m`, and those that the text says; `I.m.default` where `m` has a body. An instance `I(D)` is a declaration `D.I.m` for
//! each member. The parameter for a member of `I` at the type parameter `T` is called `T.I.m`; only the parser can make a
//! name of a parameter with a dot in it.
//!
//! The types of all of these are those that the interface says. They are read here in a scope of their own: the parameter
//! of the interface is the type in question, and a member is the parameter or the function for that type. Nothing else
//! that is in scope where the parameter stands can be meant.

use std::iter::Peekable;
use std::rc::Rc;

use vow_core::{Decl, FnDecl, FnKind, Mult, Name, Param, Span, Term, TermRef};

use crate::env::{apps, global, head_of, spine, var};
use crate::machine::Machine;
use crate::member::{asked_of, is_of_operators, is_of_values, short};
use crate::read::{Asked, Expr, Instance, Interface, Member, Says, Statement};
use crate::shown::{has_open_lambda, Short};
use crate::statement::{same_mult, Look, Means, Said, Statements, MOST_LAYERS};
use crate::FUEL;

/// What stands, with a number, for an argument that is still an expression. No program has a name like that.
const GIVEN: &str = "%given";

/// A member with its interface and its name in the program, `I.m`.
#[derive(Clone)]
pub(crate) struct Full<'p, 's> {
    pub name: String,
    of: &'p Interface<'s>,
    pub member: &'p Member<'s>,
}

impl<'p, 's> Full<'p, 's> {
    /// The parameters of `I.m` that are written.
    pub fn written(&self) -> Vec<&'p crate::read::Param<'s>> {
        std::iter::once(&self.of.param).chain(&self.member.params).collect()
    }
}

/// What a declaration is that a member stands for.
#[derive(Clone)]
pub(crate) enum Made<'p, 's> {
    Member(Full<'p, 's>),
    Default(Full<'p, 's>),
    Instance(Full<'p, 's>, &'p Instance<'s>),
}

/// What a member is for the type that a text is about.
#[derive(Clone, PartialEq)]
enum Head {
    /// The parameter of this level.
    Level(usize),
    /// The function of an instance.
    Function(String),
    /// The declaration has no parameter for it. So it is an error to mention it: the name of the member means nothing else there.
    Missing,
}

/// The members that the text of an interface can mention, while it is read.
#[derive(Clone)]
pub(crate) struct About<'p, 's> {
    /// Those of its interface.
    own: Rc<Vec<Full<'p, 's>>>,
    /// What those are that are known, of this and of other interfaces.
    known: Rc<Vec<(String, Head)>>,
    /// Whether the text is that of an instance.
    is_body: bool,
}

/// What a type is called.
enum Named {
    Level(usize),
    Global(Name),
}

/// A parameter that stands for a member.
#[derive(Clone)]
pub(crate) struct Hidden {
    level: usize,
    /// `I.m`
    member: String,
    /// The level of the type.
    of: usize,
}

/// The key of an instance among the statements. No declaration has a name with a space.
pub(crate) fn instance_name(interface: &str, of: &str) -> String {
    format!("instance {interface}({of})")
}

impl<'s> Statements<'s> {
    pub(crate) fn interface(&self, name: &str) -> Option<&Interface<'s>> {
        match &self.find(name)?.says {
            Says::Interface(i) => Some(i),
            _ => None,
        }
    }

    fn instance(&self, interface: &str, of: &str) -> Option<&Instance<'s>> {
        match &self.find(&instance_name(interface, of))?.says {
            Says::Instance(i) => Some(i),
            _ => None,
        }
    }

    /// The members of the interface `name`: those of the interfaces that it asks for come first, each once.
    fn members<'p>(&'p self, name: &str) -> Vec<Full<'p, 's>> {
        fn collect<'p, 's>(all: &'p Statements<'s>, name: &str, seen: &mut Vec<String>, out: &mut Vec<Full<'p, 's>>) {
            let Some(of) = all.interface(name) else { return };
            // A text can have interfaces that ask for each other. They were not checked.
            if seen.iter().any(|s| s == name) {
                return;
            }
            seen.push(name.to_string());
            for a in &of.asks {
                collect(all, &a.interface, seen, out);
            }
            out.extend(of.members.iter().map(|member| Full { name: format!("{name}.{}", member.name), of, member }));
        }
        let mut out = Vec::new();
        collect(self, name, &mut Vec::new(), &mut out);
        out
    }

    pub(crate) fn member(&self, name: &str) -> Option<Full<'_, 's>> {
        let (interface, m) = name.rsplit_once('.')?;
        let of = self.interface(interface)?;
        let member = of.members.iter().find(|x| x.name == m)?;
        Some(Full { name: name.to_string(), of, member })
    }

    /// What the declaration `name` is, if it stands for a member, and where that is written.
    pub(crate) fn made<'p>(&'p self, name: &str) -> Option<(Made<'p, 's>, &'p Statement<'s>)> {
        if let Some(full) = self.member(name) {
            let s = self.find(name.rsplit_once('.')?.0)?;
            return Some((Made::Member(full), s));
        }
        if let Some(full) = name.strip_suffix(".default").and_then(|n| self.member(n)).filter(|f| f.member.default) {
            let s = self.find(full.name.rsplit_once('.')?.0)?;
            return Some((Made::Default(full), s));
        }
        name.match_indices('.').find_map(|(i, _)| {
            let (of, member) = (&name[..i], &name[i + 1..]);
            let full = self.member(member)?;
            let interface = member.rsplit_once('.')?.0;
            let instance = self.instance(interface, of)?;
            Some((Made::Instance(full, instance), self.find(&instance_name(interface, of))?))
        })
    }

    /// The names of the declarations that `s` stands for, when it is an interface or an instance.
    pub(crate) fn stands_for(&self, s: &Statement<'s>) -> Option<Vec<String>> {
        match &s.says {
            Says::Interface(i) => Some(
                i.members
                    .iter()
                    .flat_map(|m| {
                        let name = format!("{}.{}", s.name, m.name);
                        let default = m.default.then(|| format!("{name}.default"));
                        std::iter::once(name).chain(default)
                    })
                    .collect(),
            ),
            Says::Instance(i) => {
                let Some(of) = self.interface(&i.interface) else { return Some(vec![format!("{}.{}", i.of, i.interface)]) };
                Some(of.members.iter().map(|m| format!("{}.{}.{}", i.of, i.interface, m.name)).collect())
            }
            _ => None,
        }
    }
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    /// `params` without the conditions `T: Name`, and these.
    pub(crate) fn asked(&self, params: &'p [crate::read::Param<'s>]) -> (Vec<&'p crate::read::Param<'s>>, Vec<Asked<'s>>) {
        let (mut own, mut asks) = (Vec::new(), Vec::new());
        for p in params {
            match &p.ty {
                Expr::Name(path) if p.condition && self.all.interface(&path.join(".")).is_some() => {
                    asks.push(Asked { of: p.name, interface: path.join(".") });
                }
                _ => own.push(p),
            }
        }
        (own, asks)
    }

    /// The parameters for the members of the interfaces that `asks` has for the type parameter `name` of the level `of`. A
    /// function of an instance has only those that it uses, so there a missing one is no error: nothing can mention it.
    pub(crate) fn hidden<'c>(
        &mut self,
        (name, of): (&'p str, usize),
        asks: &[Asked<'s>],
        core: &mut Peekable<impl Iterator<Item = &'c Param>>,
        all_of_them: bool,
    ) -> Said {
        let all = self.all;
        let mut done: Rc<Vec<(String, Head)>> = Rc::default();
        for a in asks.iter().filter(|a| a.of == name) {
            for full in all.members(&a.interface) {
                if done.iter().any(|(n, _)| *n == full.name) {
                    continue;
                }
                let bad = || Err(format!("the parameter for `{}` of `{name}`", full.name));
                if !all_of_them && !is_next(core, name, &full) {
                    Rc::make_mut(&mut done).push((full.name, Head::Missing));
                    continue;
                }
                let Some(c) = core.next() else { return bad() };
                let mult = if full.member.law { Mult::Ghost } else { Mult::Many };
                if c.mult != mult || *c.name != format!("{name}.{}", full.name) || !self.stands_for_member(&full, of, &done, &c.ty) {
                    return bad();
                }
                let level = self.depth;
                self.bind("_", Some(&c.ty));
                self.members.push(Hidden { level, member: full.name.clone(), of });
                Rc::make_mut(&mut done).push((full.name, Head::Level(level)));
            }
        }
        Ok(())
    }

    /// Whether `t` is the type of the member `full` at the type parameter of the level `of`, for which `known` are the
    /// members before it.
    fn stands_for_member(&mut self, full: &Full<'p, 's>, of: usize, known: &Rc<Vec<(String, Head)>>, t: &TermRef) -> bool {
        let around = self.names.len();
        self.names.push(("", Means::Barrier));
        self.names.push((full.of.param.name, Means::Variable(of)));
        let about = self.about(&full.name, known);
        let about = self.about.replace(about);
        let same = self.arrows(&full.member.params, t, &mut |l, t| l.same(&full.member.ret, t));
        self.about = about;
        self.names.truncate(around);
        same
    }

    /// Those of `known` that the text of the member `name` can mention: the ones of its interface.
    fn about(&mut self, name: &str, known: &Rc<Vec<(String, Head)>>) -> About<'p, 's> {
        let interface = name.rsplit_once('.').map_or("", |(i, _)| i);
        let own = match self.listed.get(interface) {
            Some(own) => own.clone(),
            None => {
                let own = Rc::new(self.all.members(interface));
                self.listed.insert(interface.to_string(), own.clone());
                own
            }
        };
        About { own, known: known.clone(), is_body: false }
    }

    /// Whether `f` is what the member stands for.
    pub(crate) fn made(&mut self, f: &FnDecl, made: &Made<'p, 's>) -> Said {
        if f.constant || f.kind != FnKind::Total || f.export || f.compile {
            return Err("the kind of the declaration".into());
        }
        let (Made::Member(full) | Made::Default(full) | Made::Instance(full, _)) = made;
        // Only this says that the function is the one of an instance.
        let recorded = f.member.as_ref().map(|m| (m.of.as_deref(), &*m.member));
        let written = match made {
            Made::Instance(_, i) => Some((Some(i.of.as_str()), &*full.name)),
            Made::Default(_) => Some((None, &*full.name)),
            Made::Member(_) => None,
        };
        if recorded != written {
            return Err("the instance it is a member of".into());
        }
        let mut core = f.params.iter().peekable();
        let interface = full.name.rsplit_once('.').map_or("", |(i, _)| i);
        let members = self.all.members(interface);
        let mut names = None;
        let mut decreases = None;
        let known: Rc<Vec<(String, Head)>> = match made {
            Made::Member(_) | Made::Default(_) => {
                let param = &full.of.param;
                let Some(c) = core.next() else { return Err("its parameters".into()) };
                if c.mult != Mult::Ghost || *c.name != *param.name || !self.same(&param.ty, &c.ty) {
                    return Err(format!("the parameter `{}`", param.name));
                }
                self.names.push(("", Means::Barrier));
                self.bind(param.name, Some(&c.ty));
                let mut known: Rc<Vec<(String, Head)>> = Rc::default();
                // Only those that it needs are parameters, and the member itself always is.
                let itself = usize::from(matches!(made, Made::Member(_)));
                let n = members.iter().position(|m| m.name == full.name).unwrap_or(0) + itself;
                for m in &members[..n] {
                    let bad = || Err(format!("the parameter for `{}`", m.name));
                    if m.name != full.name && !is_next(&mut core, param.name, m) {
                        Rc::make_mut(&mut known).push((m.name.clone(), Head::Missing));
                        continue;
                    }
                    let Some(c) = core.next() else { return bad() };
                    let mult = if m.member.law { Mult::Ghost } else { Mult::Many };
                    if c.mult != mult || *c.name != format!("{}.{}", param.name, m.name) || !self.stands_for_member(m, 0, &known, &c.ty) {
                        return bad();
                    }
                    let level = self.depth;
                    self.bind("_", Some(&c.ty));
                    self.members.push(Hidden { level, member: m.name.clone(), of: 0 });
                    Rc::make_mut(&mut known).push((m.name.clone(), Head::Level(level)));
                }
                known
            }
            Made::Instance(_, i) => {
                for w in &i.params {
                    let Some(c) = core.next() else { return Err("its parameters".into()) };
                    if c.mult != Mult::Ghost || *c.name != *w.name || !self.same(&w.ty, &c.ty) {
                        return Err(format!("the parameter `{}`", w.name));
                    }
                    let level = self.depth;
                    self.bind(w.name, Some(&c.ty));
                    self.hidden((w.name, level), &i.asks, &mut core, false)?;
                }
                let around = self.names.len();
                self.names.push(("", Means::Barrier));
                self.names.push((full.of.param.name, Means::Given(&i.whole, around)));
                let written = i.members.iter().find(|m| m.name == full.member.name);
                if written.is_some_and(|w| w.law != full.member.law) {
                    return Err("the kind of the declaration".into());
                }
                names = written.map(|w| (around, &w.params));
                decreases = written.and_then(|w| w.decreases.as_ref());
                Rc::new(members.iter().map(|m| (m.name.clone(), Head::Function(format!("{}.{}", i.of, m.name)))).collect())
            }
        };
        let about = self.about(&full.name, &known);
        self.about = Some(about);
        let first = self.depth;
        for (k, p) in full.member.params.iter().enumerate() {
            let bad = || Err(format!("the parameter `{}`", p.name));
            let Some(c) = core.next() else { return bad() };
            let name = names.as_ref().and_then(|(_, n)| n.get(k)).copied();
            let named = *c.name == *name.unwrap_or(p.name) || c.name.starts_with('%') || &*c.name == "_";
            if !named || !same_mult(p.mult, c.mult) || !self.same(&p.ty, &c.ty) {
                return bad();
            }
            self.bind(p.name, Some(&c.ty));
        }
        if core.next().is_some() {
            return Err("it has a parameter that is not in the file".into());
        }
        if !self.same(&full.member.ret, &f.ret) {
            return Err("its result".into());
        }
        // The measure and the body are a text of the instance: its names, and not those of the interface. A default is written in that.
        if matches!(made, Made::Instance(..)) {
            // It and those before it have short names there, for the type of the instance.
            let of = f.name.strip_suffix(&*full.name).unwrap_or_default();
            let before = members.iter().take_while(|m| m.name != full.name).cloned();
            let own: Vec<Full> = before.chain([full.clone()]).collect();
            let known = own.iter().map(|m| (m.name.clone(), Head::Function(format!("{of}{}", m.name)))).collect();
            self.about = Some(About { own: Rc::new(own), known: Rc::new(known), is_body: true });
        }
        if let Some((around, written)) = names {
            self.names.truncate(around);
            self.names.extend(written.iter().enumerate().map(|(k, n)| (*n, Means::Variable(first + k))));
        }
        // In a measure it has none.
        let about = if matches!(made, Made::Instance(..)) { self.about.take() } else { None };
        let same = self.measure(decreases, f);
        self.about = about.or(self.about.take());
        same
    }

    /// The member that `path` means here, `I.m`, and what it has to be where the text says it by its last part alone.
    fn meant_member(&self, path: &[&str]) -> Option<(Full<'p, 's>, Option<Head>)> {
        let all = self.all;
        if let Some(about) = &self.about {
            // In the types that are given to an interface its members have no short names.
            let inside = about.is_body || self.names.iter().any(|(_, m)| matches!(m, Means::Barrier));
            if inside && path.len() == 1 && self.variable(path[0]).is_none() {
                let mut named = about.own.iter().filter(|f| f.member.name == path[0]);
                return named.find_map(|f| about.known.iter().find(|(n, _)| *n == f.name).map(|(_, head)| (f.clone(), Some(head.clone()))));
            }
        }
        (path.len() > 1).then(|| all.member(&path.join("."))).flatten().map(|full| (full, None))
    }

    /// Whether the variable `t` is the function for the member `name` that the declaration gets.
    pub(crate) fn is_member_variable(&self, t: &Term, name: &str) -> bool {
        let Term::Var { idx, .. } = t else { return false };
        let level = self.depth.checked_sub(*idx as usize + 1);
        self.members.iter().any(|h| Some(h.level) == level && h.member == name)
    }

    /// Whether `path` is a member of an interface.
    pub(crate) fn is_member(&self, path: &[&str]) -> bool {
        self.meant_member(path).is_some()
    }

    /// Whether `t` is the call of the member `path` with the arguments `given`; `None` when `path` is no member, or is
    /// called like any other function, with all that it has. `wrapped` is that of [`Short`]. With `by_operator` an operator stands for the call,
    /// and it is for that to say which type is meant.
    pub(crate) fn member_call(
        &mut self,
        path: &[&str],
        (names, given): (&[(usize, &str)], &[&'p Expr<'s>]),
        (core, args): (&TermRef, &[TermRef]),
        wrapped: Option<bool>,
        by_operator: bool,
    ) -> Option<bool> {
        let (full, head) = self.meant_member(path)?;
        let (found, first) = match &**core {
            Term::Global { name, .. } if **name == *full.name => return if head.is_some() { Some(false) } else { None },
            Term::Global { name, .. } => match self.all.made(name) {
                // The first arguments, those for the parameters of the type, follow from the others.
                Some((Made::Instance(of, _), _)) if of.name == full.name => {
                    let all = self.parameters(name)?;
                    (Head::Function(name.to_string()), all.checked_sub(full.member.params.len())?)
                }
                _ => return Some(false),
            },
            Term::Var { idx, .. } => {
                let level = self.depth.checked_sub(*idx as usize + 1);
                match self.members.iter().find(|h| Some(h.level) == level && h.member == full.name) {
                    Some(h) => (Head::Level(h.level), 0),
                    None => return Some(false),
                }
            }
            _ => return Some(false),
        };
        let is_known = head.is_some();
        if head.is_some_and(|h| h != found) || args.len() != first + full.member.params.len() {
            return Some(false);
        }
        if let Head::Function(name) = &found {
            if !self.members_fit(name, &args[..first]) {
                return Some(false);
            }
        }
        // The values say which type is meant, unless it is written. The interfaces of the operators have no instance for a refinement, so
        // for them it does not matter whether a value was taken out of one.
        let is_open = !is_known && !is_of_operators(&full.name);
        let (before, wide) = (self.passed, self.wide);
        let own = &args[first..];
        let facts = full.member.params.iter().rev().take_while(|p| p.condition).count();
        // The type can be written in front, and the facts can be left out.
        let ways = [(0, 0), (0, facts), (1, 0), (1, facts)];
        let is_same = ways.iter().enumerate().find(|(n, (ty, out))| {
            let values = own.len() - out;
            given.len() == ty + values
                && !ways[..*n].contains(&(*ty, *out))
                && (*ty == 0 || self.is_type_of(given[0], &full.name, &found, &args[..first]))
                && names.iter().all(|(i, n)| i.checked_sub(*ty).and_then(|i| full.member.params.get(i)).is_some_and(|p| p.name == *n))
                && given[*ty..].iter().zip(own).all(|(e, t)| self.same(e, t))
                && own[values..].iter().all(|t| self.proved(t))
        });
        let Some((_, (ty, _))) = is_same else { return Some(false) };
        // But for them, too, `5` is an `i64` and no `u64`.
        let is_open = is_open || !is_known && !by_operator && self.wide != wide;
        if !is_open || *ty == 1 || (self.passed == before && wrapped.is_none()) {
            return Some(true);
        }
        let Some((want, _)) = self.type_of_member(&found, &args[..first]) else { return Some(false) };
        if let (true, [e, ..], [t, ..]) = (is_of_operators(&full.name), given, own) {
            let answer = self.is_operand(e, t, &want);
            return Some(self.is_noted(answer, || is_open_for(&full.name)));
        }
        let first = self.parameters(&full.name)?.checked_sub(own.len())?;
        let call = Short { name: &full.name, first, given, by: &[], core: own, wrapped };
        Some(self.shows_left_out(&call, 0, &want, || is_open_for(&full.name)))
    }

    /// For the call of `name` with `args`, of which the first `first` that are written in the text are left out: whether the others
    /// show the types among these that the function depends on. That is a type with members, and one that is the type of a parameter
    /// of a lambda, which can call the members of its own. With `is_wide` there is a literal of another type than `i64` among them, and then
    /// it is every type.
    pub(crate) fn left_out_types(
        &mut self,
        (name, first, wrapped): (&str, usize, Option<bool>),
        given: &[&'p Expr<'s>],
        args: &[TermRef],
        is_wide: bool,
    ) -> bool {
        let places = self.written_places(name, args.len());
        let Some(all) = places.get(first).copied() else { return true };
        let names = self.parameter_names(name).unwrap_or_default();
        let is_lambda = has_open_lambda(given);
        places[..first].iter().all(|i| {
            let mut members = names.iter().skip(i + 1).take_while(|n| is_hidden(n)).filter_map(|n| Some(n.split_once('.')?.1));
            let note: Box<dyn FnOnce() -> String> = match members.find(|m| !is_of_operators(m)) {
                Some(member) => Box::new(|| is_open_for(member)),
                None if is_lambda || is_wide => {
                    Box::new(|| format!("the type that a call of `{name}` leaves out, which its arguments do not say"))
                }
                None => return true,
            };
            let call = Short { name, first: all, given, by: &[], core: &args[all..], wrapped };
            self.shows_left_out(&call, *i, &args[*i], note)
        })
    }

    /// The places of the parameters that a text can give among the `n` of `name`: all but those for members.
    pub(crate) fn written_places(&self, name: &str, n: usize) -> Vec<usize> {
        let names = self.parameter_names(name).unwrap_or_default();
        (0..n).filter(|i| names.get(*i).is_none_or(|n| !is_hidden(n))).collect()
    }

    /// The name of the member that `path` is, how many parameters it has without the type, and how many of these are facts at the end.
    pub(crate) fn member_of(&self, path: &[&str]) -> Option<(String, usize, usize)> {
        let (full, _) = self.meant_member(path)?;
        let facts = full.member.params.iter().rev().take_while(|p| p.condition).count();
        Some((full.name, full.member.params.len(), facts))
    }

    /// Whether `e` is written as the type whose member `head` is; when `e` has to be computed, that is noted.
    fn is_type_of(&mut self, e: &'p Expr<'s>, full: &str, head: &Head, first: &[TermRef]) -> bool {
        if self.is_written_type_of(e, head, first) {
            return true;
        }
        let computed = self.computed_inside(e);
        if computed {
            self.unsure.push(is_meant(full));
        }
        computed
    }

    /// Whether `e` is written as the type whose member `head` is. The function of an instance has `first` as its first
    /// arguments: the parameters of the type, each with what is asked of it behind it.
    fn is_written_type_of(&mut self, e: &'p Expr<'s>, head: &Head, first: &[TermRef]) -> bool {
        let Some((of, member)) = self.type_of_member(head, first) else { return false };
        // A refinement has the function of the type of its values.
        if is_of_values(&member) {
            if let Some((values, given)) = self.written_values(e) {
                return self.is_filled(&values, &given, &of);
            }
        }
        self.same(e, &of)
    }

    /// The type whose member `head` is, and the name of the member. `first` is that of [`Self::is_written_type_of`].
    fn type_of_member(&self, head: &Head, first: &[TermRef]) -> Option<(TermRef, String)> {
        match head {
            Head::Function(name) => {
                let (Some((Made::Instance(full, i), _)), Some(params)) = (self.all.made(name), self.parameter_names(name)) else {
                    return None;
                };
                let of_type = first.iter().zip(&params).filter(|(_, p)| !is_hidden(p)).map(|(a, _)| a.clone()).collect::<Vec<_>>();
                Some((apps(global(&i.of), &of_type), full.name.clone()))
            }
            Head::Missing => None,
            Head::Level(level) => {
                let h = self.members.iter().find(|h| h.level == *level)?;
                let idx = self.depth.checked_sub(h.of + 1).and_then(|i| u32::try_from(i).ok())?;
                Some((var(idx), h.member.clone()))
            }
        }
    }

    /// For the refinement `e`, `P(a, b)`: the type of its values, where [`given`] stands for each argument, and the arguments.
    fn written_values(&self, e: &'p Expr<'s>) -> Option<(TermRef, Vec<&'p Expr<'s>>)> {
        let (path, given) = match e {
            Expr::Name(path) => (path, Vec::new()),
            Expr::Call(f, args) => match &**f {
                Expr::Name(path) => (path, args.iter().collect()),
                _ => return None,
            },
            _ => return None,
        };
        if path.len() == 1 && self.variable(path[0]).is_some() {
            return None;
        }
        let name = path.join(".");
        let params = &self.refinement(&name)?.params;
        let of_parameter = |(i, p): (usize, &Param)| {
            let named = |e: &&&'p Expr<'s>| matches!(e, Expr::Named(n, _) if **n == *p.name);
            match given.iter().find(named) {
                Some(Expr::Named(_, e)) => Some(&**e),
                _ => given.get(i).copied().filter(|e| !matches!(e, Expr::Named(..))),
            }
        };
        let args: Vec<_> = params.iter().enumerate().map(of_parameter).collect::<Option<_>>()?;
        let places: Vec<TermRef> = (0..args.len()).map(|i| global(&format!("{GIVEN}{i}"))).collect();
        (given.len() == args.len()).then_some(())?;
        Some((self.values_of(&apps(global(&name), &places))?, args))
    }

    /// Whether `t` is `ty` with the arguments `given` at their places. An argument that `ty` does not mention changes nothing
    /// about which member it is.
    fn is_filled(&mut self, ty: &TermRef, given: &[&'p Expr<'s>], t: &TermRef) -> bool {
        let ((head, a), (of, b)) = (spine(ty), spine(t));
        match (&*head, &*of) {
            (Term::Global { name, .. }, _) if name.starts_with(GIVEN) => {
                let place = name[GIVEN.len()..].parse::<usize>().ok().and_then(|i| given.get(i));
                a.is_empty() && place.is_some_and(|e| self.same(e, t))
            }
            (Term::Global { name: x, .. }, Term::Global { name: y, .. }) => {
                x == y && a.len() == b.len() && a.iter().zip(&b).all(|(a, b)| self.is_filled(a, given, b))
            }
            (Term::Int { value: x, .. }, Term::Int { value: y, .. }) => x == y,
            _ => {
                self.unsure.push("the type of the values of a refinement, which is computed".into());
                true
            }
        }
    }

    /// The arguments of a call of `name` without those for members, which the text leaves out; `None` when one of these is
    /// not the member of the type before it.
    pub(crate) fn without_members(&mut self, name: &str, args: Vec<TermRef>) -> Option<Vec<TermRef>> {
        let Some(params) = self.parameter_names(name).filter(|p| p.iter().any(|n| is_hidden(n))) else { return Some(args) };
        if args.len() != params.len() || !self.members_fit(name, &args) {
            return None;
        }
        Some(args.into_iter().zip(&params).filter(|(_, p)| !is_hidden(p)).map(|(a, _)| a).collect())
    }

    /// Whether those of `args`, the first arguments of a call of `name`, that stand for members are the members of the types
    /// before them.
    fn members_fit(&mut self, name: &str, args: &[TermRef]) -> bool {
        let Some(params) = self.parameter_names(name) else { return false };
        let mut of = None;
        for (a, p) in args.iter().zip(&params) {
            match (p.split_once('.').filter(|_| is_hidden(p)), &of) {
                (Some((_, member)), Some(ty)) => {
                    if !self.is_member_value(a, ty, member) {
                        return false;
                    }
                }
                (Some(_), None) => return false,
                (None, _) => of = Some(a.clone()),
            }
        }
        true
    }

    /// Whether `t` is the member `full` of the type `ty`: a parameter, or the function of an instance, which gets
    /// what it needs for the parameters of the type first. When the text does not say which type `ty` is, that is noted.
    pub(crate) fn is_member_value(&mut self, t: &TermRef, ty: &TermRef, full: &str) -> bool {
        let values = if is_of_values(full) { self.values_of(ty) } else { None };
        if matches!(&**t, Term::Lam { .. }) {
            // What is called is the member: `fn(a, b) => f(a, b)`, and for a refinement `f(a.self, b.self)` with that of the
            // type of its values.
            let Some(f) = self.of_the_values(t) else { return false };
            return self.is_member_value(&f, values.as_ref().unwrap_or(ty), full);
        }
        if values.is_some() {
            return false;
        }
        let of = self.named_type(ty, MOST_LAYERS);
        let law = short(t);
        let head = law.as_ref().map_or_else(|| spine(t).0, |l| global(&l.name));
        match (&*head, of) {
            (Term::Var { idx, .. }, of) => {
                let level_of = self.depth.checked_sub(*idx as usize + 1);
                let Some(h) = self.members.iter().find(|h| Some(h.level) == level_of && h.member == full) else { return false };
                matches!(of, Some((Named::Level(l), _)) if l == h.of)
            }
            (Term::Global { name, .. }, of) => {
                let Some((Made::Instance(found, i), _)) = self.all.made(name) else { return false };
                if found.name != full {
                    return false;
                }
                let args = match law {
                    Some(l) if *l.member == *full => l.args,
                    Some(_) => return false,
                    None => {
                        let Some(params) = self.parameter_names(name) else { return false };
                        let first = spine(t).1;
                        if first.len() != params.len().saturating_sub(found.member.params.len()) || !self.members_fit(name, &first) {
                            return false;
                        }
                        first.into_iter().zip(&params).filter(|(_, p)| !is_hidden(p)).map(|(a, _)| a).collect()
                    }
                };
                match of {
                    Some((Named::Global(d), of)) => {
                        if *d != *i.of || of.len() != args.len() {
                            return false;
                        }
                        let all: Vec<_> = args.iter().zip(&of).map(|(x, y)| self.same_type(x, y, MOST_LAYERS)).collect();
                        if !all.contains(&Some(false)) && all.contains(&None) {
                            self.unsure.push(is_meant(full));
                        }
                        !all.contains(&Some(false))
                    }
                    Some((Named::Level(_), _)) => false,
                    None => {
                        self.unsure.push(is_meant(full));
                        true
                    }
                }
            }
            _ => false,
        }
    }

    /// The type of the values of `ty`, when that is a refinement (5.11), or a refinement of one.
    pub(crate) fn values_of(&self, ty: &TermRef) -> Option<TermRef> {
        let mut values = None;
        let mut at = ty.clone();
        for _ in 0..MOST_LAYERS {
            let Some((Named::Global(name), args)) = self.named_type(&at, MOST_LAYERS) else { break };
            let Some(d) = self.refinement(&name) else { break };
            let Some(of) = self.field_types(&args, &d.ctors[0]).into_iter().next().flatten() else { break };
            at = of.clone();
            values = Some(of);
        }
        values
    }

    /// `f` of `fn(a, b) => f(a.self, b.self)`, where each argument is the variable of its place, or read through it.
    fn of_the_values(&self, t: &TermRef) -> Option<TermRef> {
        let (mut body, mut n) = (t.clone(), 0u32);
        while let Term::Lam { body: b, .. } = &*body.clone() {
            (body, n) = (b.clone(), n + 1);
        }
        for i in 0..n {
            let Term::App { fun, arg, .. } = &*body.clone() else { return None };
            let mut arg = arg.clone();
            while let Some(of) = self.refined(&arg) {
                arg = of;
            }
            if !matches!(&*arg, Term::Var { idx, .. } if *idx == i) {
                return None;
            }
            body = fun.clone();
        }
        let core = self.all.known.try_borrow().ok()?;
        Machine::new(&core.globals, FUEL, Span::NONE).outside(&body, n).ok()?
    }

    /// The type that `ty` names, looked up through functions that give a type: a variable or a type of the program, with its
    /// parameters. `None` when it has to be computed.
    fn named_type(&self, ty: &TermRef, left: usize) -> Option<(Named, Vec<TermRef>)> {
        let (head, args) = spine(ty);
        match &*head {
            Term::Var { idx, .. } if args.is_empty() => {
                let level = self.depth.checked_sub(*idx as usize + 1)?;
                match self.values.get(level) {
                    Some(Some(_)) => None,
                    _ => Some((Named::Level(level), args)),
                }
            }
            Term::Global { name, .. } => match (self.declared)(name) {
                Some(Decl::Fn(f)) if left > 0 && f.params.is_empty() && args.is_empty() => self.named_type(&f.body, left - 1),
                Some(Decl::Fn(_)) => None,
                _ => Some((Named::Global(name.clone()), args)),
            },
            _ => None,
        }
    }

    /// Whether two types are the same; `None` when that has to be computed.
    fn same_type(&self, a: &TermRef, b: &TermRef, left: usize) -> Option<bool> {
        if let (Term::Var { idx: i, .. }, Term::Var { idx: j, .. }) = (&**a, &**b) {
            let has_value = |i: u32| {
                let level = self.depth.checked_sub(i as usize + 1);
                level.is_none_or(|l| matches!(self.values.get(l), Some(Some(_))))
            };
            return if i == j { Some(true) } else { (!has_value(*i) && !has_value(*j)).then_some(false) };
        }
        let global = |t: &TermRef| matches!(head_of(t), Term::Global { .. });
        if !global(a) || !global(b) {
            return None;
        }
        let ((Named::Global(m), p), (Named::Global(n), q)) = (self.named_type(a, left)?, self.named_type(b, left)?) else { return None };
        if m != n || p.len() != q.len() {
            return Some(false);
        }
        let all: Vec<_> = p.iter().zip(&q).map(|(a, b)| self.same_type(a, b, left)).collect();
        if all.contains(&Some(false)) {
            return Some(false);
        }
        all.iter().all(Option::is_some).then_some(true)
    }

    /// Whether the function `name` has parameters for members.
    pub(crate) fn asks(&self, name: &str) -> bool {
        self.parameter_names(name).is_some_and(|p| p.iter().any(|n| is_hidden(n)))
    }

    /// The names of the parameters of the function `name`, without those at the end for the services that it needs (5.10).
    fn parameter_names(&self, name: &str) -> Option<Vec<vow_core::Name>> {
        let f = (self.declared)(name)?.fns().find(|f| &*f.name == name)?;
        let needed = match self.all.says(name) {
            Some(Says::Function(w)) => w.needs.iter().map(|(of, _)| self.all.service(of).map_or(0, |(_, ops)| ops.len())).sum(),
            _ => 0,
        };
        Some(f.params.iter().take(f.params.len().saturating_sub(needed)).map(|p| p.name.clone()).collect())
    }

    pub(crate) fn parameters(&self, name: &str) -> Option<usize> {
        self.parameter_names(name).map(|p| p.len())
    }
}

/// Whether the next parameter is the one for the member `full` of the type parameter `of`.
fn is_next<'c>(core: &mut Peekable<impl Iterator<Item = &'c Param>>, of: &str, full: &Full) -> bool {
    core.peek().is_some_and(|c| asked_of(&c.name, of) == Some(&full.name))
}

/// What is noted where nobody knows of which type the member `full` is.
fn is_meant(full: &str) -> String {
    format!("the type whose `{full}` is meant, which is computed")
}

/// The same where the arguments do not say it.
fn is_open_for(full: &str) -> String {
    format!("the type whose `{full}` is meant, which the arguments do not say")
}

/// Whether the parameter `name` stands for a member.
pub(crate) fn is_hidden(name: &str) -> bool {
    name.contains('.') && !name.starts_with('%')
}
