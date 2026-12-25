//! The statements that an `interface` and an `instance` stand for, and the parameters behind `where T: Name`
//! (docs/LANGUAGE.md 5.12), for [`crate::statement`].
//!
//! An interface `I(T)` with a member `m` is the declaration `I.m`, whose parameters are `T`, one for each member up to
//! `m`, and those that the text says; `I.m.default` where `m` has a body. An instance `I(D)` is a declaration `D.I.m` for
//! each member. The parameter for a member of `I` at the type parameter `T` is called `T.I.m`; only the parser can make a
//! name of a parameter with a dot in it.
//!
//! The types of all of these are those that the interface says. They are read here in a scope of their own: the parameter
//! of the interface is the type in question, and a member is the parameter or the function for that type. Nothing else
//! that is in scope where the parameter stands can be meant.

use vow_core::{FnDecl, FnKind, Mult, Param, Term, TermRef};

use crate::env::spine;
use crate::read::{Asked, Expr, Instance, Interface, Member, Says, Statement};
use crate::statement::{same_mult, Look, Means, Said, Statements};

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
}

/// The members that the text of an interface can mention, while it is read.
#[derive(Clone)]
pub(crate) struct About {
    members: Vec<(String, Head)>,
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
        match &self.statement(name)?.says {
            Says::Interface(i) => Some(i),
            _ => None,
        }
    }

    fn instance(&self, interface: &str, of: &str) -> Option<&Instance<'s>> {
        match &self.statement(&instance_name(interface, of))?.says {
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

    fn member(&self, name: &str) -> Option<Full<'_, 's>> {
        let (interface, m) = name.rsplit_once('.')?;
        let of = self.interface(interface)?;
        let member = of.members.iter().find(|x| x.name == m)?;
        Some(Full { name: name.to_string(), of, member })
    }

    /// What the declaration `name` is, if it stands for a member, and where that is written.
    pub(crate) fn made<'p>(&'p self, name: &str) -> Option<(Made<'p, 's>, &'p Statement<'s>)> {
        if let Some(full) = self.member(name) {
            let s = self.statement(name.rsplit_once('.')?.0)?;
            return Some((Made::Member(full), s));
        }
        if let Some(full) = name.strip_suffix(".default").and_then(|n| self.member(n)).filter(|f| f.member.default) {
            let s = self.statement(full.name.rsplit_once('.')?.0)?;
            return Some((Made::Default(full), s));
        }
        name.match_indices('.').find_map(|(i, _)| {
            let (of, member) = (&name[..i], &name[i + 1..]);
            let full = self.member(member)?;
            let interface = member.rsplit_once('.')?.0;
            let instance = self.instance(interface, of)?;
            Some((Made::Instance(full, instance), self.statement(&instance_name(interface, of))?))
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

    /// The parameters for the members of the interfaces that `asks` has for the type parameter `name` of the level `of`.
    /// Without `laws` those for laws are not there.
    pub(crate) fn hidden<'c>(
        &mut self,
        (name, of): (&'p str, usize),
        asks: &[Asked<'s>],
        laws: bool,
        core: &mut impl Iterator<Item = &'c Param>,
    ) -> Said {
        let all = self.all;
        let mut done: Vec<(String, Head)> = Vec::new();
        for a in asks.iter().filter(|a| a.of == name) {
            for full in all.members(&a.interface).into_iter().filter(|f| laws || !f.member.law) {
                if done.iter().any(|(n, _)| *n == full.name) {
                    continue;
                }
                let bad = || Err(format!("the parameter for `{}` of `{name}`", full.name));
                let Some(c) = core.next() else { return bad() };
                let mult = if full.member.law { Mult::Ghost } else { Mult::Many };
                if c.mult != mult || *c.name != format!("{name}.{}", full.name) || !self.stands_for_member(&full, of, &done, &c.ty) {
                    return bad();
                }
                let level = self.depth;
                self.bind("_", Some(&c.ty));
                self.members.push(Hidden { level, member: full.name.clone(), of });
                done.push((full.name, Head::Level(level)));
            }
        }
        Ok(())
    }

    /// Whether `t` is the type of the member `full` at the type parameter of the level `of`, for which `known` are the
    /// members before it.
    fn stands_for_member(&mut self, full: &Full<'p, 's>, of: usize, known: &[(String, Head)], t: &TermRef) -> bool {
        let around = self.names.len();
        self.names.push(("", Means::Barrier));
        self.names.push((full.of.param.name, Means::Variable(of)));
        let about = self.about.replace(self.about(&full.name, known));
        let same = self.arrows(&full.member.params, t, &mut |l, t| l.same(&full.member.ret, t));
        self.about = about;
        self.names.truncate(around);
        same
    }

    /// Those of `known` that the text of the member `name` can mention: the ones of its interface.
    fn about(&self, name: &str, known: &[(String, Head)]) -> About {
        let interface = name.rsplit_once('.').map_or("", |(i, _)| i);
        let own = self.all.members(interface);
        About { members: own.iter().filter_map(|f| known.iter().find(|(n, _)| *n == f.name)).cloned().collect() }
    }

    /// Whether `f` is what the member stands for.
    pub(crate) fn made(&mut self, f: &FnDecl, made: &Made<'p, 's>) -> Said {
        if f.constant || f.kind != FnKind::Total || f.export {
            return Err("the kind of the declaration".into());
        }
        let (Made::Member(full) | Made::Default(full) | Made::Instance(full, _)) = made;
        let mut core = f.params.iter();
        let interface = full.name.rsplit_once('.').map_or("", |(i, _)| i);
        let members = self.all.members(interface);
        let mut names = None;
        let mut decreases = None;
        let known: Vec<(String, Head)> = match made {
            Made::Member(_) | Made::Default(_) => {
                let param = &full.of.param;
                let Some(c) = core.next() else { return Err("its parameters".into()) };
                if c.mult != Mult::Ghost || *c.name != *param.name || !self.same(&param.ty, &c.ty) {
                    return Err(format!("the parameter `{}`", param.name));
                }
                self.names.push(("", Means::Barrier));
                self.bind(param.name, Some(&c.ty));
                let mut known: Vec<(String, Head)> = Vec::new();
                let itself = usize::from(matches!(made, Made::Member(_)));
                let n = members.iter().position(|m| m.name == full.name).unwrap_or(0) + itself;
                for m in &members[..n] {
                    let bad = || Err(format!("the parameter for `{}`", m.name));
                    let Some(c) = core.next() else { return bad() };
                    let mult = if m.member.law { Mult::Ghost } else { Mult::Many };
                    if c.mult != mult || *c.name != format!("{}.{}", param.name, m.name) || !self.stands_for_member(m, 0, &known, &c.ty) {
                        return bad();
                    }
                    let level = self.depth;
                    self.bind("_", Some(&c.ty));
                    self.members.push(Hidden { level, member: m.name.clone(), of: 0 });
                    known.push((m.name.clone(), Head::Level(level)));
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
                    self.hidden((w.name, level), &i.asks, full.member.law, &mut core)?;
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
                members.iter().map(|m| (m.name.clone(), Head::Function(format!("{}.{}", i.of, m.name)))).collect()
            }
        };
        self.about = Some(self.about(&full.name, &known));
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
        // The measure is a text of the instance: its names, and not those of the interface.
        self.about = None;
        if let Some((around, written)) = names {
            self.names.truncate(around);
            self.names.extend(written.iter().enumerate().map(|(k, n)| (*n, Means::Variable(first + k))));
        }
        self.measure(decreases, f)
    }

    /// The member that `path` means here, `I.m`, and what it has to be where the text says it by its last part alone.
    fn meant_member(&self, path: &[&str]) -> Option<(Full<'p, 's>, Option<Head>)> {
        let all = self.all;
        let name = path.join(".");
        if let Some(about) = &self.about {
            // In the types that are given to an interface its members have no short names.
            let inside = self.names.iter().any(|(_, m)| matches!(m, Means::Barrier));
            if inside && path.len() == 1 && self.variable(path[0]).is_none() {
                let short = |full: &str| full.rsplit_once('.').is_some_and(|(_, m)| m == name);
                let (full, head) = about.members.iter().find(|(n, _)| short(n))?;
                return Some((all.member(full)?, Some(head.clone())));
            }
        }
        (path.len() > 1).then(|| all.member(&name)).flatten().map(|full| (full, None))
    }

    /// Whether `path` is a member of an interface.
    pub(crate) fn is_member(&self, path: &[&str]) -> bool {
        self.meant_member(path).is_some()
    }

    /// Whether `t` is the call of the member `path` with the arguments `given`; `None` when `path` is no member, or is
    /// called like any other function, with all that it has.
    pub(crate) fn member_call(
        &mut self,
        path: &[&str],
        (names, given): (&[(usize, &str)], &[&'p Expr<'s>]),
        (core, args): (&TermRef, &[TermRef]),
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
        if head.is_some_and(|h| h != found) || args.len() != first + full.member.params.len() {
            return Some(false);
        }
        let own = &args[first..];
        let facts = full.member.params.iter().rev().take_while(|p| p.condition).count();
        // The type can be written in front, and the facts can be left out.
        let ways = [(0, 0), (0, facts), (1, 0), (1, facts)];
        Some(ways.iter().enumerate().any(|(n, (ty, out))| {
            let values = own.len() - out;
            given.len() == ty + values
                && !ways[..n].contains(&(*ty, *out))
                && (*ty == 0 || self.is_type_of(given[0], &found))
                && names.iter().all(|(i, n)| i.checked_sub(*ty).and_then(|i| full.member.params.get(i)).is_some_and(|p| p.name == *n))
                && given[*ty..].iter().zip(own).all(|(e, t)| self.same(e, t))
                && own[values..].iter().all(|t| self.proved(t))
        }))
    }

    /// Whether `e` is written as the type whose member `head` is.
    fn is_type_of(&self, e: &Expr<'s>, head: &Head) -> bool {
        let e = if let Expr::Call(f, _) = e { f } else { e };
        let Expr::Name(path) = e else { return false };
        match (head, path.as_slice()) {
            (Head::Function(name), _) => name.strip_prefix(&*path.join(".")).is_some_and(|rest| rest.starts_with('.')),
            (Head::Level(level), [name]) => {
                let of = self.members.iter().find(|h| h.level == *level).map(|h| h.of);
                matches!(self.variable(name), Some(Means::Variable(l)) if Some(l) == of)
            }
            _ => false,
        }
    }

    /// The arguments of a call of `name` without those for members, which the text leaves out; `None` when one of these is
    /// something else. That it is the right one for the type is what its own type says.
    pub(crate) fn without_members(&self, name: &str, args: Vec<TermRef>) -> Option<Vec<TermRef>> {
        let Some(params) = self.parameter_names(name).filter(|p| p.iter().any(|n| is_hidden(n))) else { return Some(args) };
        if args.len() != params.len() {
            return None;
        }
        let mut out = Vec::new();
        for (a, p) in args.into_iter().zip(&params) {
            if !is_hidden(p) {
                out.push(a);
            } else if !self.is_member_value(&a, p.split_once('.')?.1) {
                return None;
            }
        }
        Some(out)
    }

    /// Whether `t` is the member `full` of some type: a parameter, or the function of an instance, which gets
    /// what it needs for the parameters of the type first.
    fn is_member_value(&self, t: &TermRef, full: &str) -> bool {
        let (mut t, mut inside) = (t.clone(), 0usize);
        while let Term::Lam { body, .. } = &*t.clone() {
            (t, inside) = (body.clone(), inside + 1);
        }
        match &*spine(&t).0 {
            Term::Global { name, .. } => matches!(self.all.made(name), Some((Made::Instance(of, _), _)) if of.name == full),
            Term::Var { idx, .. } => {
                let level = (self.depth + inside).checked_sub(*idx as usize + 1);
                self.members.iter().any(|h| Some(h.level) == level && h.member == full)
            }
            _ => false,
        }
    }

    /// Whether the function `name` has parameters for members.
    pub(crate) fn asks(&self, name: &str) -> bool {
        self.parameter_names(name).is_some_and(|p| p.iter().any(|n| is_hidden(n)))
    }

    fn parameter_names(&self, name: &str) -> Option<Vec<vow_core::Name>> {
        let f = (self.declared)(name)?.fns().find(|f| &*f.name == name)?;
        Some(f.params.iter().map(|p| p.name.clone()).collect())
    }

    fn parameters(&self, name: &str) -> Option<usize> {
        self.parameter_names(name).map(|p| p.len())
    }
}

/// Whether the parameter `name` stands for a member.
pub(crate) fn is_hidden(name: &str) -> bool {
    name.contains('.') && !name.starts_with('%')
}
