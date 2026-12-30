//! Interfaces and instances (`docs/LANGUAGE.md` 5.14): the functions that a type has to have, with
//! the laws they obey. All of it is rewritten here, on the surface tree, into parameters and
//! ordinary functions, before anything that is left out is filled in. No later part of the
//! compiler knows of interfaces, but for one thing: which function is meant follows from a type,
//! and only the kernel knows the types.
//!
//! - `where T: Ord` is one more parameter for each member of `Ord`, right behind `T`:
//!   `T.Ord.le: (ref a: T, ref b: T) -> Bool`, `ghost T.Ord.le_total: ..`. No program can write
//!   such a name for a parameter, so a dot in one marks these ([`is_given`]).
//! - `interface Ord(T: Own) { fn le(..); law le_total(..); }` declares the function `Ord.le`, whose
//!   parameters are `T`, the members up to `le` and then those of `le`, and whose body calls
//!   `T.Ord.le`. With it the types are checked where they are written. A member with a body has
//!   that as `Ord.le.default`.
//! - `instance Ord(Seat) { fn le(a, b) { .. } }` declares the functions `Seat.Ord.le`,
//!   `Seat.Ord.le_total`, .. with the types that the interface says. A law that is not written has
//!   the body `auto`. So a law that does not hold is a declaration that both checkers refuse.
//! - A call of a function with such parameters has a mark in their place ([`given`]): the member
//!   of the instance for the type that stands before it. The kernel looks it up by its name,
//!   `Seat.Ord.le` or, for a type parameter `T`, `T.Ord.le`, and checks it like an argument that
//!   the program writes.
//!
//! In the types that are copied from an interface the names are marked as in [`crate::services`].

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_core::builtins::{GlobalKind, BOOL, I64};
use vow_core::{Diag, FnKind, Mult, Span};

use crate::ast::*;
use crate::derive::Shape;
use crate::implied;
use crate::services::{absolute, at, call, named, shown, Copy, Recorder};
use crate::similar::similar;
use crate::walk::{self, Pass};
use crate::{codes, lexer, parser, Globals, Lookup, Vis};

mod deriving;

/// What is known of an interface.
#[derive(Clone, Debug)]
pub(crate) struct Interface {
    /// Whether its types may own something.
    linear: bool,
    /// Those of the interfaces that it asks for first, each once.
    members: Vec<Known>,
    /// The interfaces that it asks for.
    above: Vec<String>,
    pub file: u32,
    /// It has an error, which is reported. What uses it gets none of its own.
    broken: bool,
}

impl Interface {
    /// The parameters of the member with the full name `name`, when it is no law.
    pub(crate) fn function(&self, name: &str) -> Option<Vec<Param>> {
        let m = self.members.iter().find(|m| !m.law && m.full == name)?;
        Some(m.params[..m.params.len() - m.facts].to_vec())
    }
}

/// Where an instance is declared, and whether its header has no error.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Declared {
    pub file: u32,
    pub good: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct Known {
    /// `Ord.le`.
    full: String,
    law: bool,
    /// With types as the module comment says.
    params: Vec<Param>,
    /// How many of the last ones are facts, which calls leave out.
    facts: usize,
    ret: Expr,
    /// Whether the function `Ord.le.default` exists.
    default: bool,
    /// The last parts of the names in its types.
    names: Rc<HashSet<String>>,
}

impl Known {
    fn interface(&self) -> &str {
        self.full.rsplit_once('.').map_or("", |(i, _)| i)
    }

    fn name(&self) -> &str {
        self.full.rsplit_once('.').map_or("", |(_, n)| n)
    }

    /// The type of the member as a parameter, for the type `of`.
    fn ty(&self, of: &Expr, span: Span) -> Expr {
        let mut copy = Copy { args: std::slice::from_ref(of), names: HashMap::new(), at: Some(span) };
        let ret = copy.of(&self.ret);
        self.params.iter().rev().fold(ret, |cod, p| {
            let dom = Box::new(copy.of(&p.ty));
            at(ExprKind::Pi { binder: Some((p.mult, p.name.clone())), dom, cod: Box::new(cod) }, span)
        })
    }
}

/// The parameters that stand for what a function asks of its types.
#[derive(Clone, Debug, Default)]
pub(crate) struct Bounds {
    /// The member, and the number of the parameter it belongs to among those that are written.
    pub given: Vec<(usize, String)>,
}

impl Bounds {
    pub(crate) fn len(&self) -> usize {
        self.given.len()
    }

    /// Puts a mark for each into `args`, the arguments of a call that gives none of them.
    pub(crate) fn mark(&self, args: &mut Vec<Expr>, span: Span) {
        let written = args.len();
        for (of, member) in self.given.iter().rev().filter(|(of, _)| *of < written) {
            args.insert(of + 1, given(member, span));
        }
    }
}

/// Whether the parameter `name` stands for a member of an interface.
pub(crate) fn is_given(name: &str) -> bool {
    name.contains('.') && !name.starts_with('%')
}

/// The argument that is the member `member` of the instance for the type before it. Resolved it
/// is a field of what is left out, which nothing else is.
fn given(member: &str, span: Span) -> Expr {
    let field = Ident { name: member.to_string(), span };
    at(ExprKind::Field { scrut: Box::new(at(ExprKind::LeftOut, span)), field }, span)
}

/// Whether `e` is one that [`Bounds::mark`] made.
pub(crate) fn is_mark(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Field { scrut, .. } if matches!(scrut.kind, ExprKind::LeftOut))
}

/// What the names of members mean in an interface or an instance: the function `Ord.le` at one type.
pub(crate) struct Own {
    members: Vec<String>,
    /// The short names of the members that are not declared yet, and their interface.
    later: Vec<String>,
    interface: String,
    of: Ident,
    params: Vec<Ident>,
}

impl Own {
    /// The function that `name` means and the type that is its first argument.
    pub(crate) fn meaning(&self, name: &str, span: Span) -> Option<(Expr, Expr)> {
        let full = self.members.iter().find(|m| m.rsplit_once('.').is_some_and(|(_, n)| n == name))?;
        Some((named(absolute(full), span), self.ty(span)))
    }

    /// `name` is a member that is not declared yet. Whatever else has that name outside is not meant.
    pub(crate) fn too_early(&self, name: &str, span: Span) -> Option<Diag> {
        self.later.iter().any(|l| l == name).then(|| {
            let message =
                format!("`{name}` is a member of `{}`: expected one that is declared before this, found it further down", self.interface);
            let d = Diag::new(codes::INTERFACE, span, message);
            d.note(format!("hint: declare `{name}` before the members that use it; a function outside needs another name"))
        })
    }

    fn ty(&self, span: Span) -> Expr {
        applied(&self.of.name, &self.params, span)
    }
}

/// The type `of` with these parameters.
fn applied(of: &str, params: &[Ident], span: Span) -> Expr {
    let of = named(of, span);
    if params.is_empty() {
        return of;
    }
    call(of, params.iter().map(|p| named(p.name.clone(), span)).collect(), span)
}

fn is_sort(ty: &Expr) -> bool {
    matches!(ty.kind, ExprKind::Own | ExprKind::Type(_))
}

fn list(names: impl IntoIterator<Item = impl std::fmt::Display>) -> String {
    names.into_iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
}

/// The file being resolved.
pub(crate) struct Env<'a> {
    pub globals: &'a Globals,
    pub vis: Vis<'a>,
    /// Whether the file declares the name further down.
    pub later: &'a dyn Fn(&str) -> bool,
}

impl Env<'_> {
    /// The interface `name`, when the file sees it.
    fn visible(&self, name: &str) -> Option<&Rc<Interface>> {
        self.globals.interfaces.get(name).filter(|i| self.vis.sees(i.file))
    }

    fn unknown(&self, name: &Ident) -> Diag {
        let n = &name.name;
        let hidden = self.globals.interfaces.contains_key(n);
        let message = if hidden {
            format!("`{n}` is declared in a file that is not imported: expected an interface of this file or an imported one, found `{n}`")
        } else if self.globals.visible_kind(n, self.vis).is_some() {
            format!("`{n}` is no interface: expected the name of an `interface`, found another declaration")
        } else {
            format!("unknown interface: expected one that is declared earlier, found `{n}`")
        };
        let d = Diag::new(codes::NOT_AN_INTERFACE, name.span, message);
        let known = self.globals.interfaces.keys().filter(|i| self.visible(i).is_some()).map(String::as_str);
        if hidden {
            d
        } else if (self.later)(n) {
            d.note(format!("`{n}` is declared further down in this file; move its declaration up, before this one"))
        } else {
            let near = similar(n, known);
            if near.is_empty() {
                d.note("hint: an interface lists what a type has to have: `interface Named(T: Own) { fn name(ref x: T) -> Str; }`")
            } else {
                d.note(format!("hint: did you mean {}?", list(near).replace(", ", " or ")))
            }
        }
    }

    /// The type parameter and the interface of the condition `p`, when it is written as `T: Name`.
    fn bound<'p>(&self, p: &'p Param, params: &[Param]) -> Option<(&'p Ident, Result<Ident, Diag>)> {
        let ExprKind::Condition(cond) = &p.ty.kind else { return None };
        let of_type = params.iter().any(|q| q.name.name == p.name.name && is_sort(&q.ty));
        match &cond.kind {
            ExprKind::Name(n) if of_type || self.globals.interfaces.contains_key(n) => {
                Some((&p.name, Ok(Ident { name: n.clone(), span: cond.span })))
            }
            _ if of_type => {
                let message =
                    format!("`{}` is a type: expected the name of an interface after `{0}:`, found another expression", p.name.name);
                let d = Diag::new(codes::NOT_AN_INTERFACE, cond.span, message);
                let sum = matches!(cond.kind, ExprKind::Binary { .. });
                Some((
                    &p.name,
                    Err(if sum { d.note(format!("hint: for two interfaces write `where {0}: A, {0}: B`", p.name.name)) } else { d }),
                ))
            }
            _ => None,
        }
    }

    /// Takes the conditions `T: Name` out of `params` and puts the parameters that they stand for behind each `T`.
    fn open(&self, params: &mut Vec<Param>, diags: &mut Vec<Diag>) -> Bounds {
        let mut found: Vec<(Ident, Ident)> = Vec::new();
        let mut keep = Vec::new();
        for p in std::mem::take(params) {
            match self.bound(&p, &keep) {
                Some((of, Ok(name))) => found.push((of.clone(), name)),
                Some((_, Err(d))) => diags.push(d),
                None => keep.push(p),
            }
        }
        let mut bounds = Bounds::default();
        let mut out = Vec::new();
        for (n, p) in keep.into_iter().enumerate() {
            let (ident, sort) = (p.name.clone(), p.ty.kind.clone());
            out.push(p);
            let mut names: Vec<String> = Vec::new();
            // A later parameter of the same name hides this one.
            for (of, name) in found.iter_mut().filter(|(of, _)| of.name == ident.name && !of.name.is_empty()) {
                let copies = !matches!(sort, ExprKind::Own);
                if copies && !matches!(sort, ExprKind::Type(_)) {
                    diags.push(no_type_parameter(of));
                    of.name.clear();
                    continue;
                }
                of.name.clear();
                let Some(interface) = self.visible(&name.name) else {
                    diags.push(self.unknown(name));
                    continue;
                };
                if interface.broken {
                    continue;
                }
                if !copies && !interface.linear {
                    diags.push(
                        Diag::new(
                            codes::BOUND,
                            name.span,
                            format!(
                                "`{}` is an interface for types whose values may be copied: expected `{}: Type`, found `{1}: Own`",
                                name.name, ident.name
                            ),
                        )
                        .note(format!("hint: an interface for all types has the parameter `{}: Own`", ident.name)),
                    );
                    continue;
                }
                for m in &interface.members {
                    let hidden = format!("{}.{}", ident.name, m.full);
                    if names.contains(&hidden) {
                        continue;
                    }
                    let ty = m.ty(&named(ident.name.clone(), name.span), name.span);
                    let mult = if m.law { Mult::Ghost } else { Mult::Many };
                    out.push(Param { mult, name: Ident { name: hidden.clone(), span: name.span }, ty, by: None, span: name.span });
                    names.push(hidden);
                    bounds.given.push((n, m.full.clone()));
                }
            }
        }
        diags.extend(found.iter().filter(|(of, _)| !of.name.is_empty()).map(|(of, _)| no_type_parameter(of)));
        *params = out;
        bounds
    }

    /// Reports each condition `T: Name` in `params`, those of something that cannot ask for it, and takes its
    /// words away, which mean nothing else.
    fn refuse(&self, params: &mut [Param], of: &[Param], diags: &mut Vec<Diag>) {
        let all: Vec<Param> = of.iter().chain(params.iter()).cloned().collect();
        for p in params {
            if self.bound(p, &all).is_some() {
                diags.push(
                    Diag::new(codes::BOUND, p.span, "an interface is asked for here: expected a condition after `where`, found `T: Name`".to_string())
                        .note("only a `fn`, a `proc`, an `interface` and an `instance` ask for one; a type that depends on a function takes it as a parameter"),
                );
                p.ty.kind = ExprKind::Hole;
            }
        }
    }
}

fn no_type_parameter(of: &Ident) -> Diag {
    let message = format!(
        "`{}` is no type parameter of this declaration: expected one with the type `Own` or `Type` before `: Name`, found `{0}`",
        of.name
    );
    Diag::new(codes::BOUND, of.span, message)
}

/// Writes out what `d` asks of its types.
pub(crate) fn open(d: &mut Decl, env: &Env, diags: &mut Vec<Diag>) -> Option<(String, Bounds)> {
    match d {
        Decl::Fn { name, params, .. } => {
            let bounds = env.open(params, diags);
            return (bounds.len() > 0).then(|| (name.name.clone(), bounds));
        }
        Decl::Data { params, ctors, .. } => ctors.iter_mut().for_each(|c| env.refuse(&mut c.fields, params, diags)),
        Decl::Extern { params, .. } => env.refuse(params, &[], diags),
        Decl::Service { params, ops, .. } => ops.iter_mut().for_each(|o| env.refuse(&mut o.params, params, diags)),
        _ => {}
    }
    None
}

/// A declaration that an interface or an instance stands for, and what its names of members mean.
pub(crate) struct Made {
    pub decl: Decl,
    pub own: Own,
    /// Said of an error in it, when the program does not write it.
    pub note: Option<String>,
    /// The member it is, for what follows it.
    member: Option<Known>,
}

fn function(name: String, at_: Span, params: Vec<Param>, ret: Expr, decreases: Option<Expr>, body: Expr, span: Span) -> Decl {
    let body = match body.kind {
        ExprKind::Block(_) => body,
        _ => {
            let end = body.span;
            at(ExprKind::Block(Block { stmts: Vec::new(), tail: Box::new(body) }), end)
        }
    };
    Decl::Fn {
        kind: FnKind::Total,
        name: Ident { name, span: at_ },
        params,
        lends: None,
        ret,
        decreases,
        ends: vow_core::Ends::Unsaid,
        body,
        export: false,
        compile: false,
        constant: false,
        needs: Vec::new(),
        span,
    }
}

/// The body of a law that `proof` proves. It is ghost: a law is no code, and may use those that a
/// function is given.
fn proved(proof: Expr, ret: &Expr) -> Expr {
    let span = proof.span;
    if matches!(proof.kind, ExprKind::Auto) {
        return proof;
    }
    let name = Ident { name: "proof".into(), span };
    let stmts = vec![Stmt::Let { ghost: true, name, ty: Some(ret.clone()), val: proof, span }];
    at(ExprKind::Block(Block { stmts, tail: Box::new(at(ExprKind::Auto, span)) }), span)
}

/// The arguments that pass the parameters `params` on.
fn passed(params: &[Param], span: Span) -> Vec<Expr> {
    let arg = |p: &Param| match p.name.name.as_str() {
        // A fact without a name is found like one that a call leaves out.
        "_" => at(ExprKind::Auto, span),
        name => named(name, span),
    };
    params.iter().map(arg).collect()
}

/// How many laws before a member it always has. Those further up it has if it names them.
const NEAR_LAWS: usize = 32;

/// The last parts of the names in what this is handed.
#[derive(Default)]
struct Mentioned(HashSet<String>);

impl Pass for Mentioned {
    fn expr(&mut self, e: &mut Expr) {
        if let ExprKind::Name(n) | ExprKind::Field { field: Ident { name: n, .. }, .. } = &e.kind {
            self.0.insert(n.rsplit('.').next().unwrap_or(n).to_string());
        }
        walk::parts(self, e);
    }

    fn bind(&mut self, _: &mut Ident) {}

    fn mark(&self) -> usize {
        0
    }

    fn leave(&mut self, _: usize) {}
}

/// An interface whose members are being declared.
pub(crate) struct Opened {
    name: Ident,
    param: Param,
    interface: Interface,
    /// The names of all members that the interface declares.
    names: Vec<String>,
}

/// The first of `names` that comes twice, at its second place. `_` is no name.
fn twice<'a>(names: impl Iterator<Item = &'a Ident>) -> Option<&'a Ident> {
    let mut seen = Vec::new();
    names.into_iter().filter(|n| n.name != "_").find(|n| {
        let known = seen.contains(&&*n.name);
        seen.push(&*n.name);
        known
    })
}

/// Checks the header of an interface. It is broken after an error.
pub(crate) fn declare(
    name: &Ident,
    params: &[Param],
    bounds: &[Param],
    members: &[Member],
    env: &Env,
    diags: &mut Vec<Diag>,
) -> Option<Opened> {
    let before = diags.len();
    let error = |span: Span, message: String| Diag::new(codes::INTERFACE, span, message);
    let param = match params {
        [p] if is_sort(&p.ty) && p.mult == Mult::Many => p.clone(),
        _ => {
            let message =
                format!("an interface is about one type: expected `{}(T: Own)` or `{0}(T: Type)`, found other parameters", name.name);
            diags.push(error(name.span, message));
            return None;
        }
    };
    let mut interface = Interface {
        linear: matches!(param.ty.kind, ExprKind::Own),
        members: Vec::new(),
        above: Vec::new(),
        file: env.vis.file,
        broken: false,
    };
    for b in bounds {
        let of = match env.bound(b, params) {
            Some((of, Ok(i))) if of.name == param.name.name => i,
            Some((_, Err(d))) => {
                diags.push(d);
                continue;
            }
            _ => {
                diags.push(error(
                    b.span,
                    format!("expected `where {}: Name`, an interface that this one asks for, found another condition", param.name.name),
                ));
                continue;
            }
        };
        match env.visible(&of.name) {
            None => diags.push(env.unknown(&of)),
            Some(i) if i.linear || !interface.linear => {
                for m in &i.members {
                    if interface.members.iter().all(|k| k.full != m.full) {
                        interface.members.push(m.clone());
                    }
                }
                interface.broken |= i.broken;
                interface.above.push(of.name);
            }
            Some(_) => diags.push(error(
                of.span,
                format!("`{}` is an interface for types whose values may be copied, and `{}` is for all: expected `{2}: Type`, found `{2}: Own`", of.name, name.name, param.name.name),
            )),
        }
    }
    if members.is_empty() && interface.above.is_empty() {
        diags.push(error(
            name.span,
            format!("`{}` asks for nothing: expected a member, `fn` or `law`, or an interface after `where`, found none", name.name),
        ));
    }
    for (i, m) in members.iter().enumerate() {
        let known = members[..i].iter().any(|o| o.name.name == m.name.name);
        if known || interface.members.iter().any(|k| k.name() == m.name.name) {
            diags.push(error(
                m.name.span,
                format!("duplicate member: expected a new name in `{}`, found `{}` again", name.name, m.name.name),
            ));
        }
        if m.name.name == "_" {
            diags.push(error(m.name.span, "a member needs a name: expected one, found `_`".into()));
        }
        if m.params.is_empty() {
            let d = error(
                m.name.span,
                format!("`{}` has no parameters: expected a function of at least one argument, found none", m.name.name),
            );
            diags.push(d.note("hint: a value of the type is a function of nothing in particular: `fn zero(u: Unit) -> T;`"));
        }
        if let Some(n) = twice(m.params.iter().map(|p| &p.name)) {
            diags.push(error(
                n.span,
                format!("each parameter of a member needs its own name: expected a new one, found `{}` again", n.name),
            ));
        }
        // An instance passes them on, and shows them where it lacks the member.
        if let Some(p) = m.params.iter().find(|p| p.name.name == "_" && !matches!(p.ty.kind, ExprKind::Condition(_))) {
            diags.push(error(p.span, format!("a parameter of a member needs a name: expected one in `{}`, found `_`", m.name.name)));
        }
    }
    (diags.len() == before).then_some(Opened {
        name: name.clone(),
        param,
        interface,
        names: members.iter().map(|m| m.name.name.clone()).collect(),
    })
}

impl Opened {
    fn own(&self) -> Own {
        let known = &self.interface.members;
        Own {
            members: known.iter().map(|k| k.full.clone()).collect(),
            later: self.names.iter().filter(|n| known.iter().all(|k| k.name() != *n)).cloned().collect(),
            interface: self.name.name.clone(),
            of: self.param.name.clone(),
            params: Vec::new(),
        }
    }

    /// The members before one that it needs, when its text has these names: those it names, those that these name, and so on. A law can
    /// also be used without a name, by an `auto`. So the last [`NEAR_LAWS`] of them are here in any case: with all of them the text of an
    /// interface would grow with the square of the number of its laws. An operator names the function that it calls neither, so those of
    /// the library are here, too.
    fn needed(&self, names: &HashSet<String>, all: impl Fn(&Known) -> bool) -> Vec<&Known> {
        let members = &self.interface.members;
        let mut by_name: HashMap<&str, Vec<usize>> = HashMap::new();
        for (i, k) in members.iter().enumerate() {
            by_name.entry(k.name()).or_default().push(i);
        }
        let mut near = NEAR_LAWS;
        let mut needed: Vec<bool> = Vec::with_capacity(members.len());
        for k in members.iter().rev() {
            let is_near = k.law && near > 0;
            near -= usize::from(is_near);
            needed.push(is_near || all(k) || !k.law && k.full.starts_with("std."));
        }
        needed.reverse();
        let mut todo: Vec<&HashSet<String>> = vec![names];
        todo.extend(members.iter().zip(&needed).filter(|(_, n)| **n).map(|(k, _)| &*k.names));
        while let Some(names) = todo.pop() {
            for i in names.iter().filter_map(|n| by_name.get(&**n)).flatten() {
                if !std::mem::replace(&mut needed[*i], true) {
                    todo.push(&members[*i].names);
                }
            }
        }
        members.iter().zip(needed).filter(|(_, n)| *n).map(|(k, _)| k).collect()
    }

    /// The parameters of a declaration about these members, before its own.
    fn first(&self, members: &[&Known]) -> (Vec<Param>, Bounds) {
        let mut params = vec![Param { mult: Mult::Ghost, ..self.param.clone() }];
        let of = named(self.param.name.name.clone(), self.param.span);
        params.extend(members.iter().map(|k| Param {
            mult: if k.law { Mult::Ghost } else { Mult::Many },
            name: Ident { name: format!("{}.{}", self.param.name.name, k.full), span: self.name.span },
            ty: k.ty(&of, self.name.span),
            by: None,
            span: self.name.span,
        }));
        (params, Bounds { given: members.iter().map(|k| (0, k.full.clone())).collect() })
    }

    /// The parameters of `m`; those of a law are ghost.
    fn params(m: &Member) -> Vec<Param> {
        m.params.iter().map(|p| Param { mult: if m.law { Mult::Ghost } else { p.mult }, ..p.clone() }).collect()
    }

    /// The function that checks the member `m` and stands for it, and the parameters it has before
    /// its own. `None` when its types have an error, which is reported.
    pub(crate) fn member(
        &self,
        m: &Member,
        env: &Env,
        later: &HashMap<String, Option<FnKind>>,
        diags: &mut Vec<Diag>,
    ) -> Option<(Made, Bounds)> {
        let full = format!("{}.{}", self.name.name, m.name.name);
        let own_params = Self::params(m);
        // The types, with what they leave out.
        let mut typed = function(full.clone(), m.name.span, own_params.clone(), m.ret.clone(), None, at(ExprKind::Auto, m.span), m.span);
        if let Decl::Fn { params, .. } = &mut typed {
            params.insert(0, self.param.clone());
        }
        let own = self.own();
        let mut reported = Vec::new();
        implied::complete(&mut [&mut typed], env.globals, env.vis, later, crate::notes::Noted::default().at(""), Some(&own), &mut reported);
        if !reported.is_empty() {
            for d in reported {
                let known = diags.iter().any(|o| o.span == d.span && o.message == d.message);
                diags.extend((!known).then_some(d));
            }
            return None;
        }
        let Decl::Fn { mut params, mut ret, .. } = typed else { return None };
        params.remove(0);
        let facts = implied::facts(&params);
        let service = std::slice::from_ref(&self.param);
        let mut r = Recorder { globals: env.globals, vis: env.vis, service, names: Vec::new(), next: 0 };
        walk::params(&mut r, &mut params);
        r.expr(&mut ret);
        let mut names = Mentioned::default();
        params.iter_mut().for_each(|p| names.expr(&mut p.ty));
        names.expr(&mut ret);
        let known = Known { full: full.clone(), law: m.law, params, facts, ret, default: m.body.is_some(), names: Rc::new(names.0) };
        let mut members = self.needed(&known.names, |_| false);
        members.push(&known);
        let (mut all, bounds) = self.first(&members);
        let var = named(format!("{}.{full}", self.param.name.name), m.name.span);
        let body = call(var, passed(&own_params, m.name.span), m.name.span);
        let body = if m.law { proved(body, &m.ret) } else { body };
        all.extend(own_params);
        let decl = function(full, m.name.span, all, m.ret.clone(), None, body, m.span);
        Some((Made { decl, own, note: None, member: Some(known) }, bounds))
    }

    /// The function that an instance without `m` gets.
    pub(crate) fn default(&self, m: &Member) -> Option<(Made, Bounds)> {
        let body = m.body.clone()?;
        let mut body = if m.law { proved(body, &m.ret) } else { body };
        let (mut own, mut ret) = (Self::params(m), m.ret.clone());
        let mut names = Mentioned::default();
        own.iter_mut().for_each(|p| names.expr(&mut p.ty));
        [&mut ret, &mut body].into_iter().for_each(|e| names.expr(e));
        // What a function asks for that the body calls is not in the text. It can only be of another interface.
        let (mut all, bounds) = self.first(&self.needed(&names.0, |k| k.interface() != self.name.name));
        all.extend(own);
        let name = format!("{}.{}.default", self.name.name, m.name.name);
        let decl = function(name, m.name.span, all, m.ret.clone(), None, body, m.span);
        Some((Made { decl, own: self.own(), note: None, member: None }, bounds))
    }

    /// Adds the member that `made` declared.
    pub(crate) fn add(&mut self, made: Option<Known>) {
        self.interface.members.extend(made);
    }

    pub(crate) fn done(self, ok: bool) -> (String, Interface) {
        (self.name.name, Interface { broken: self.interface.broken || !ok, ..self.interface })
    }
}

impl Made {
    pub(crate) fn member(&self) -> Option<Known> {
        self.member.clone()
    }
}

impl Interface {
    /// One that has an error.
    pub(crate) fn failed(file: u32) -> Interface {
        Interface { linear: true, members: Vec::new(), above: Vec::new(), file, broken: true }
    }
}

/// How messages write the instance `i`.
fn title(i: &Instance) -> String {
    format!("{}({})", i.interface.name, i.of.name)
}

/// The functions that the instance `i` stands for, those of its interface in their order. Empty
/// after an error, and for an interface that has one.
pub(crate) fn members(i: &Instance, env: &Env, diags: &mut Vec<Diag>) -> Vec<Made> {
    let before = diags.len();
    let Some(interface) = env.visible(&i.interface.name) else {
        diags.push(env.unknown(&i.interface));
        return Vec::new();
    };
    let (globals, vis) = (env.globals, env.vis);
    let of = &i.of.name;
    // The type.
    let count = match globals.lookup(of, vis) {
        _ if [I64, BOOL].contains(&of.as_str()) => Some(0),
        Lookup::Found(GlobalKind::Data { params } | GlobalKind::TypeConst { params }) => Some(params as usize),
        _ => None,
    };
    match (count, globals.lookup(of, vis)) {
        (None, Lookup::Missing) => {
            let d = Diag::new(codes::UNKNOWN_NAME, i.of.span, format!("unknown type: expected one that is declared earlier, found `{of}`"));
            diags.push(if (env.later)(of) {
                d.note(format!("`{of}` is declared further down in this file; move its declaration up, before this one"))
            } else {
                d
            });
        }
        (None, Lookup::Hidden) => diags.push(Diag::new(
            codes::NOT_VISIBLE,
            i.of.span,
            format!("`{of}` is declared in a file that is not imported: expected a type of this file or an imported one, found `{of}`"),
        )),
        (None, _) => diags.push(
            Diag::new(
                codes::INSTANCE_TYPE,
                i.of.span,
                format!("an instance is for a type with a name of its own: expected a `type`, found `{of}`"),
            )
            .note("another name of a type, a `fn` with the result `Own` or `Type`, has the instances of what it stands for"),
        ),
        (Some(n), _) if n != i.params.len() => {
            let message = format!("wrong number of parameters: expected {n} for `{of}`, found {}", i.params.len());
            diags.push(Diag::new(codes::INSTANCE_TYPE, i.of.span, message).note(format!(
                "an instance is for all types that `{of}` makes, so that there is only one for each: `instance {}({of}(T: Own)) where T: {0} {{ .. }}`",
                i.interface.name
            )));
        }
        _ => {}
    }
    if let Some(n) = twice(i.params.iter().map(|p| &p.name)) {
        let message = format!("each parameter of `{of}` needs its own name: expected a new one, found `{}` again", n.name);
        diags.push(Diag::new(codes::INSTANCE_TYPE, n.span, message));
    }
    if diags.len() > before || interface.broken {
        return Vec::new();
    }
    // Values that may be copied are never lent.
    let copies = !globals.type_info(of, env.vis).is_some_and(|t| t.linear);
    if !copies && !interface.linear {
        let message = format!(
            "`{}` is an interface for types whose values may be copied: expected such a type, found `{of}`, which is owned",
            i.interface.name
        );
        diags.push(Diag::new(codes::INSTANCE_TYPE, i.of.span, message).note("hint: an interface for all types has the parameter `T: Own`"));
        return Vec::new();
    }
    // Where it may stand, and that it is the only one.
    let home = globals.file_of(of);
    if vis.file != interface.file && Some(vis.file) != home {
        let message = format!(
            "`{}` is declared far from both: expected it in the file of `{}` or in that of `{of}`, found another file",
            title(i),
            i.interface.name
        );
        diags.push(
            Diag::new(codes::INSTANCE_PLACE, i.interface.span, message)
                .note("so whoever sees the type and the interface sees the instance, whatever else is imported")
                .note(format!(
                    "hint: for another order of the same values declare a type around `{of}`, or pass the functions as arguments"
                )),
        );
        return Vec::new();
    }
    let key = (i.interface.name.clone(), of.clone());
    if globals.instances.get(&key).is_some_and(|d| d.good) {
        diags.push(
            Diag::new(
                codes::INSTANCE_TWICE,
                i.interface.span,
                format!("a second instance `{}`: expected one for each type and interface, found another", title(i)),
            )
            .note(format!("hint: for another order of the same values declare a type around `{of}`, or pass the functions as arguments")),
        );
        return Vec::new();
    }
    if globals.refines(of).is_some() && is_operated(&i.interface.name) {
        let mut base = of.as_str();
        while let Some(next) = globals.refines(base) {
            base = next;
        }
        let interface = &i.interface.name;
        let message =
            format!("`{of}` is a refinement of `{base}`: expected an instance of `{interface}` for `{base}`, found one for `{of}`");
        let d = Diag::new(codes::INSTANCE_TYPE, i.of.span, message).note(format!(
            "an operator takes a value of `{of}` for the `{base}` in it, so another `{interface}` would be used only at times"
        ));
        diags.push(if globals.instances.contains_key(&(interface.clone(), base.to_string())) {
            d.note(format!(
                "hint: `{base}` has this instance, and `{of}` uses it: leave this one out; for another one declare a type around `{base}`"
            ))
        } else {
            d.note(format!("hint: write `instance {interface}({base}) {{ .. }}`, which `{of}` uses, too"))
        });
        return Vec::new();
    }
    let has = |interface: &str| {
        let mut at = Some(of.as_str());
        while let Some(t) = at {
            if globals.instances.contains_key(&(interface.to_string(), t.to_string())) {
                return true;
            }
            at = globals.refines(t).filter(|_| is_operated(interface));
        }
        false
    };
    for above in &interface.above {
        if !has(above) {
            let d = Diag::new(
                codes::INSTANCE_MEMBER,
                i.interface.span,
                format!("`{}` asks for `{above}({of})`: expected that instance before this one, found none", title(i)),
            );
            diags.push(d);
        }
    }
    // What is written.
    let mine: Vec<&Known> = interface.members.iter().filter(|m| m.interface() == i.interface.name).collect();
    for (n, w) in i.members.iter().enumerate() {
        let error = |message: String| Diag::new(codes::INSTANCE_MEMBER, w.name.span, message);
        let Some(m) = mine.iter().find(|m| m.name() == w.name.name) else {
            let d = error(format!(
                "`{}` is no member of `{}`: expected one of {}, found another name",
                w.name.name,
                i.interface.name,
                list(mine.iter().map(|m| m.name()))
            ));
            let above = interface.members.iter().find(|m| m.name() == w.name.name);
            diags.push(match above {
                Some(m) => d.note(format!("it belongs to `{}`: write it in `instance {0}({of})`", m.interface())),
                None => d,
            });
            continue;
        };
        if i.members[..n].iter().any(|o| o.name.name == w.name.name) {
            diags.push(error(format!("`{}` comes twice: expected each member once, found it again", w.name.name)));
        }
        if m.law != w.law {
            let (is, found) = if m.law { ("law", "fn") } else { ("fn", "law") };
            diags.push(error(format!("`{}` is a `{is}` in the interface: expected `{is} {0}(..)`, found `{found}`", w.name.name)));
        }
        let (all, facts) = (m.params.len(), m.facts);
        let names = || m.params[..all - facts].iter().map(|p| shown(&p.name.name)).collect::<Vec<_>>().join(", ");
        if w.params.len() != all && w.params.len() != all - facts {
            diags.push(error(format!("wrong number of parameters: expected `{}({})`, found {}", w.name.name, names(), w.params.len())));
        }
        if let Some(p) = w.params.iter().find(|p| p.name != "_" && i.params.iter().any(|t| t.name.name == p.name)) {
            diags.push(Diag::new(
                codes::INSTANCE_MEMBER,
                p.span,
                format!("`{}` is a parameter of the instance: expected another name, found it again", p.name),
            ));
        }
        if let Some(n) = twice(w.params.iter()) {
            let message = format!("each parameter needs its own name: expected a new one, found `{}` again", n.name);
            diags.push(Diag::new(codes::INSTANCE_MEMBER, n.span, message));
        }
    }
    let mut derived = HashMap::new();
    let mut made = None;
    if let Some(at) = &i.derive {
        let refused = |message: String| Diag::new(codes::INSTANCE_DERIVE, at.span, message);
        match i.derived_text(globals, env.vis) {
            Ok(text) => made = text.map(|(t, shape)| i.with(&t, shape, at.span)),
            Err(message) => diags.push(refused(message).note("hint: write the function between `{` and `}`")),
        }
        let failed = diags.len() > before;
        let there = |m: &Known| made.as_ref().is_some_and(|i: &Instance| i.members.iter().any(|w| w.name.name == m.name()));
        let missing = mine.iter().filter(|m| !m.law && !m.default && !there(m));
        for m in missing.take_while(|_| !failed) {
            match i.derived(m, globals, env.vis) {
                Some(body) => {
                    derived.insert(m.name().to_string(), body);
                }
                None => {
                    let name = m.name();
                    let message =
                        format!("nothing to derive `{name}` of `{}` from: expected the function `{of}.{name}`, found none", title(i));
                    diags.push(refused(message).note(match crate::derive::WORDS.contains(&name) {
                        true => format!("hint: write `derive ({name})` after the type, or the function between `{{` and `}}`"),
                        false => "hint: write the function between `{` and `}`".to_string(),
                    }));
                }
            }
        }
    } else {
        // What an operator calls must not depend on which of two functions there are.
        for w in i.members.iter().filter(|w| OPERATED.contains(&(i.interface.name.as_str(), w.name.name.as_str()))) {
            let has = format!("{of}.{}", w.name.name);
            if globals.kind(&has).is_some() && !is_call_of(&w.body, &has, &w.params) {
                let message = format!("`{of}` has the function `{has}` already: expected `by derive`, which takes it, found another one");
                let names = w.params.iter().map(|p| shown(&p.name)).collect::<Vec<_>>().join(", ");
                let hint = format!("hint: or call it, and prove the laws by hand: `{{ {has}({names}) }}`");
                diags.push(Diag::new(codes::INSTANCE_MEMBER, w.name.span, message).note(hint));
            }
        }
        let missing: Vec<&str> =
            mine.iter().filter(|m| !m.law && !m.default && i.members.iter().all(|w| w.name.name != m.name())).map(|m| m.name()).collect();
        if !missing.is_empty() {
            let sketch = |n: &&str| {
                let m = mine.iter().find(|m| m.name() == *n);
                let params =
                    m.map_or_else(Vec::new, |m| m.params[..m.params.len() - m.facts].iter().map(|p| shown(&p.name.name)).collect());
                format!("`fn {n}({}) {{ .. }}`", params.join(", "))
            };
            let d = Diag::new(
                codes::INSTANCE_MEMBER,
                i.interface.span,
                format!("`{}` lacks {}: expected every `fn` of `{}`, found less", title(i), list(&missing), i.interface.name),
            );
            diags.push(d.note(format!("hint: write {}", missing.iter().map(sketch).collect::<Vec<_>>().join(", "))));
        }
    }
    if diags.len() > before {
        return Vec::new();
    }
    let i = made.as_ref().unwrap_or(i);
    mine.into_iter().map(|m| i.member(m, interface, copies, derived.remove(m.name()))).collect()
}

/// Whether `body` is `f(a, b)` for the parameters `a, b`.
fn is_call_of(body: &Expr, f: &str, params: &[Ident]) -> bool {
    match &body.kind {
        ExprKind::Block(b) => b.stmts.is_empty() && is_call_of(&b.tail, f, params),
        ExprKind::Call { .. } => crate::derive::head(body).is_some_and(|(name, args)| {
            let is_param = |(a, p): (&&Expr, &Ident)| matches!(&a.kind, ExprKind::Name(n) if *n == p.name);
            name == f && args.len() == params.len() && args.iter().zip(params).all(is_param)
        }),
        _ => false,
    }
}

/// Whether an operator calls a member of the interface `name`.
fn is_operated(name: &str) -> bool {
    name.strip_prefix("std.").is_some_and(|n| crate::operators::OPERATED.contains(&n))
}

/// The members that an operator uses only when the type has no function with this name of its own.
const OPERATED: [(&str, &str); 2] = [("std.Equal", "eq"), ("std.Show", "show")];

/// `D.eq` or `D.show` where an instance has it: no declaration may have this name.
pub(crate) fn operated(globals: &Globals, name: &str) -> Option<String> {
    let (of, f) = name.rsplit_once('.')?;
    let (interface, _) = OPERATED.iter().find(|(_, m)| *m == f)?;
    let known = globals.instances.contains_key(&(interface.to_string(), of.to_string()));
    (known && !globals.members.contains_key(name)).then(|| format!("{interface}({of})"))
}

/// What `by derive` makes the function of a member of: `from(types, .., functions)` with the values between them.
struct Derived {
    from: String,
    types: Vec<Expr>,
    functions: Vec<Expr>,
}

impl Derived {
    fn with(self, values: Vec<Expr>, span: Span) -> Expr {
        let args = self.types.into_iter().chain(values).chain(self.functions).collect();
        call(named(absolute(&self.from), span), args, span)
    }
}

impl Instance {
    /// The members that `by derive` writes for a type with this shape, or why it cannot.
    fn derived_text<'g>(&self, globals: &'g Globals, vis: Vis) -> Result<Option<(String, &'g Shape)>, String> {
        let of = &self.of.name;
        let Some(shape) = globals.type_info(of, vis).and_then(|t| t.shape.as_ref()) else { return Ok(None) };
        let cannot =
            |why| format!("cannot derive `{}`: expected a type whose fields can be compared in turn, found that {why}", title(self));
        match self.interface.name.as_str() {
            // The order that a program has under this name may be another one.
            "std.Ord" if globals.kind(&format!("{of}.le")).is_some() => {
                Err(format!("`{of}` has an order already: expected none, as `by derive` compares the fields, found `{of}.le`"))
            }
            "std.Ord" => deriving::order(shape).map(|t| Some((t, shape))).map_err(cannot),
            "std.Equal" => {
                let exact = format!("{of}.eq_true");
                let there = self.params.is_empty() && globals.kind(&exact).is_some();
                deriving::same(shape, there.then_some(exact.as_str())).map(|t| t.map(|t| (t, shape))).map_err(cannot)
            }
            _ => Ok(None),
        }
    }

    /// This instance with the members that `text` has, which [`deriving`] wrote for a type with this shape.
    fn with(&self, text: &str, shape: &Shape, span: Span) -> Instance {
        let mut tokens = lexer::lex(span.file, &format!("instance I(D) {{ {text} }}"), &mut Vec::new());
        for t in &mut tokens {
            t.span = span;
            if let lexer::Tok::Ident(name) = &mut t.tok {
                if let Some(meant) = deriving::meant(name, shape) {
                    *name = meant;
                }
            }
        }
        let mut out = self.clone();
        for item in parser::parse(&tokens, &mut Vec::new()) {
            if let parser::Item::Decl(d) = item {
                if let Decl::Instance(i) = *d {
                    out.members = i.members;
                }
            }
        }
        out
    }

    /// What `by derive` makes the function of `m` of: that of the type with the same name.
    fn derived(&self, m: &Known, globals: &Globals, vis: Vis) -> Option<Derived> {
        let span = self.derive.as_ref().map_or(self.interface.span, |d| d.span);
        let from = format!("{}.{}", self.of.name, m.name());
        if !matches!(globals.visible_kind(&from, vis), Some(GlobalKind::Fn { .. })) {
            return None;
        }
        let types = self.params.iter().map(|p| named(p.name.name.clone(), span)).collect();
        // For a type with parameters the function takes one for each: `eq_A`.
        let names = globals.names(&from, vis).unwrap_or_default();
        let taken = self.params.iter().filter(|p| names.iter().any(|n| *n == format!("{}_{}", m.name(), p.name.name)));
        let functions = taken.map(|p| named(format!("{}.{}", p.name.name, m.full), span)).collect();
        Some(Derived { functions, from, types })
    }

    /// The function for the member `m` of `interface`.
    fn member(&self, m: &Known, interface: &Interface, copies: bool, derived: Option<Derived>) -> Made {
        let written = self.members.iter().find(|w| w.name.name == m.name());
        let types: Vec<Ident> = self.params.iter().map(|p| p.name.clone()).collect();
        let span = written.map_or(self.interface.span, |w| w.name.span);
        // A parameter of the member may have the name of the type.
        let itself = Ident { name: absolute(&self.of.name), span: self.of.span };
        let of = applied(&itself.name, &types, span);
        let mut copy = Copy { args: std::slice::from_ref(&of), names: HashMap::new(), at: Some(span) };
        // A parameter that the instance does not name keeps the name that the interface has marked.
        let mut own = Vec::new();
        for (k, p) in m.params.iter().enumerate() {
            let ty = copy.of(&p.ty);
            let name = match written {
                Some(w) if k < w.params.len() => w.params[k].clone(),
                // A fact is found without its name.
                Some(_) => Ident { name: "_".into(), span },
                None if k < m.params.len() - m.facts => Ident { name: p.name.name.clone(), span },
                None => Ident { name: "_".into(), span },
            };
            copy.names.insert(p.name.name.clone(), name.name.clone());
            let whole = matches!(&p.ty.kind, ExprKind::Name(n) if n == "%$0");
            let mult = if whole && copies && p.mult == Mult::Ref { Mult::Many } else { p.mult };
            own.push(Param { mult, name, ty, by: None, span });
        }
        let ret = copy.of(&m.ret);
        let above = interface.members.iter().take_while(|k| k.full != m.full).map(|k| k.full.clone());
        // Of itself only what is written can say that it ends.
        let members: Vec<String> = above.chain(written.map(|_| m.full.clone())).collect();
        let mut params: Vec<Param> = self.params.iter().map(|p| Param { mult: Mult::Ghost, ..p.clone() }).collect();
        let (body, note) = match (written, derived) {
            (Some(w), _) => (
                w.body.clone(),
                self.derive.as_ref().map(|_| {
                    let kind = if m.law { "the law" } else { "the function" };
                    format!("this is {kind} `{}` of `{}`, which `by derive` made", m.name(), title(self))
                }),
            ),
            (None, Some(d)) => {
                let made = d.with(passed(&own, span), span);
                (made, Some(format!("this is the function `{}` of `{}`, which `by derive` made", m.name(), title(self))))
            }
            (None, None) if m.default => {
                let args = std::iter::once(of.clone()).chain(passed(&own, span)).collect();
                let kind = if m.law { "the law" } else { "the function" };
                (
                    call(named(absolute(&format!("{}.default", m.full)), span), args, span),
                    Some(format!("this is {kind} `{}` of `{}`, which the interface has a body for", m.name(), title(self))),
                )
            }
            (None, None) => (
                at(ExprKind::Auto, span),
                Some(format!(
                    "this is the law `{}` of `{}`, which the instance does not prove; hint: write `law {0}({}) {{ .. }}` in it",
                    m.name(),
                    title(self),
                    m.params[..m.params.len() - m.facts].iter().map(|p| shown(&p.name.name)).collect::<Vec<_>>().join(", ")
                )),
            ),
        };
        let body = if m.law { proved(body, &ret) } else { body };
        params.extend(own);
        params.extend(self.bounds.iter().cloned());
        let name = format!("{}.{}", self.of.name, m.full);
        let decreases = written.and_then(|w| w.decreases.clone());
        let at_ = written.map_or(self.interface.span, |w| w.name.span);
        let decl = function(name, at_, params, ret, decreases, body, written.map_or(self.interface.span, |w| w.span));
        let behind = interface.members.iter().skip_while(|k| k.full != m.full);
        let later = behind.filter(|k| !members.contains(&k.full)).map(|k| k.name().to_string()).collect();
        let own = Own { members, later, interface: self.interface.name.clone(), of: itself, params: types };
        Made { decl, own, note, member: Some(m.clone()) }
    }
}

impl Known {
    pub(crate) fn full(&self) -> &str {
        &self.full
    }
}
