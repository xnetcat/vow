//! Services (`docs/LANGUAGE.md` 5.10): what a proc does to the world outside, written in its
//! signature and given by its caller. All of it is rewritten here, on the surface tree, into
//! parameters of proc type, before proc calls are hoisted and names resolved. So no later part
//! of the compiler knows of services, and the kernel and the second checker check what is left
//! like any other program:
//!
//! - `needs S` is one more parameter per operation of `S`, after the others. `S.op(..)` is a
//!   call of that parameter, and a call of a proc that needs `S` passes them on.
//! - `provide S { op(x) => e, .. } { body }` is a block that names a `proc(x: A) => e` per
//!   operation, with the types that the service says, and then does `body`.
//! - `service S { op(x: A) -> R = p }` declares the proc `S.op`, which calls `p`, and the proc
//!   `S`, whose parameters are the operations and which nobody can call: with it the types
//!   are checked where they are written.
//! - What is started from outside (`main`, an `export` and a test) has nobody who could give
//!   it anything: there the operations are the procs `S.op`.
//!
//! A service can be used between variables that hide what its types mention. So in the types
//! that are copied from a service every global is written `%.NAME`
//! ([`crate::Globals::lookup`]), every variable `%NAME%rN` and parameter `i` of the service
//! `%$i`; no program can write one of these. The parameters of an operation that a `provide`
//! gives are `%NAME%sN`. The letters keep both apart from the names that patterns make.

use std::collections::HashMap;
use std::rc::Rc;

use vow_core::builtins::{GlobalKind, PROC, SPECIAL_EQ, SPECIAL_EQ_ELIM, SPECIAL_REFL, UNIT, UNIT_UNIT};
use vow_core::{Diag, Ends, FnKind, Mult, Span};

use crate::ast::*;
use crate::similar::similar;
use crate::walk::{self, Pass};
use crate::{codes, implied, Globals, Lookup, Vis};

/// What is known of a service.
#[derive(Clone, Debug)]
pub(crate) struct Service {
    /// The number of its parameters.
    params: usize,
    ops: Vec<Operation>,
    /// It has an error, which is reported. What uses it gets none of its own.
    broken: bool,
}

#[derive(Clone, Debug)]
struct Operation {
    name: String,
    /// With types as the module comment says.
    params: Vec<Param>,
    /// How many of the last ones are facts, which calls leave out.
    facts: usize,
    ret: Expr,
    /// Whether the proc `SERVICE.name` exists.
    real: bool,
}

/// What a proc needs.
#[derive(Clone, Debug)]
pub(crate) struct Needs {
    services: Vec<String>,
    /// Its parameters as they are written, without those for the services.
    params: Vec<String>,
    /// It is started from outside, and its services are not parameters.
    outside: bool,
    /// For each service what the proc first uses it for: an operation or another proc.
    uses: Vec<(String, String)>,
}

pub(crate) fn at(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

pub(crate) fn named(name: impl Into<String>, span: Span) -> Expr {
    at(ExprKind::Name(name.into()), span)
}

pub(crate) fn call(callee: Expr, args: Vec<Expr>, span: Span) -> Expr {
    at(ExprKind::Call { callee: Box::new(callee), groups: vec![ArgGroup::new(args, span)] }, span)
}

/// The global `name`, whichever file declared it and whatever hides it here.
pub(crate) fn absolute(name: &str) -> String {
    format!("%.{name}")
}

/// The variable for the operation `op` of `service`: the `n`-th `provide` of the declaration
/// gives it, or its caller when `n` is 0.
fn variable(service: &str, op: &str, n: usize) -> String {
    format!("%{service}.{op}%{n}")
}

/// The name that each `%name%N` in `name` was made of.
pub(crate) fn unnumbered(mut name: &str) -> &str {
    while let Some((of, _)) = name.strip_prefix('%').and_then(|n| n.rsplit_once('%')) {
        name = of;
    }
    name
}

/// A name for messages: without the marks of the module comment.
pub(crate) fn shown(name: &str) -> &str {
    vow_core::shown::name(unnumbered(name.strip_prefix("%.").unwrap_or(name)))
}

fn list(names: impl IntoIterator<Item = impl std::fmt::Display>) -> String {
    names.into_iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
}

/// Whether nobody in the program calls the proc `d`.
fn outside(d: &Decl) -> bool {
    match d {
        Decl::Fn { kind: FnKind::Proc, name, params, export, .. } => {
            *export || name.name == "main" || (name.name.starts_with("test.") && params.is_empty())
        }
        _ => false,
    }
}

impl Needs {
    /// With what [`expand`] found.
    pub(crate) fn using(self, uses: Vec<(String, String)>) -> Needs {
        Needs { uses, ..self }
    }
}

/// What `d`, in the text `src`, says it needs.
pub(crate) fn needs_of(d: &Decl, src: &str) -> Option<(String, Needs)> {
    let Decl::Fn { name, params, needs, .. } = d else { return None };
    if needs.is_empty() {
        return None;
    }
    let text = |p: &Param| src.get(p.span.start as usize..p.span.end as usize).unwrap_or("..").to_string();
    let needs = Needs {
        services: needs.iter().map(|n| n.name.name.clone()).collect(),
        params: params.iter().map(text).collect(),
        outside: outside(d),
        uses: Vec::new(),
    };
    Some((name.name.clone(), needs))
}

impl Operation {
    /// The names of the parameters that a `provide` lists: all but the facts.
    fn given(&self) -> Vec<&str> {
        self.params[..self.params.len() - self.facts].iter().map(|p| shown(&p.name.name)).collect()
    }
}

impl Service {
    /// The service `d` as the file of `vis` declares it.
    fn of(params: &[Param], ops: &[Op], globals: &Globals, vis: Vis) -> Service {
        let ops = ops.iter().map(|op| {
            let mut r = Recorder { globals, vis, service: params, names: Vec::new(), next: 0 };
            let mut params = op.params.clone();
            let mut ret = op.ret.clone();
            walk::params(&mut r, &mut params);
            r.expr(&mut ret);
            Operation { name: op.name.name.clone(), params, facts: implied::facts(&op.params), ret, real: op.real.is_some() }
        });
        Service { params: params.len(), ops: ops.collect(), broken: false }
    }

    fn op(&self, name: &str) -> Option<&Operation> {
        self.ops.iter().find(|o| o.name == name)
    }

    /// `now() => .., sleep(ns) => ..`.
    fn sketch(&self) -> String {
        let op = |o: &Operation| format!("{}({}) => ..", o.name, o.given().join(", "));
        self.ops.iter().map(op).collect::<Vec<_>>().join(", ")
    }
}

/// Marks the names in the types of an operation as the module comment says.
pub(crate) struct Recorder<'a> {
    pub globals: &'a Globals,
    pub vis: Vis<'a>,
    pub service: &'a [Param],
    /// The variables in scope, and what each is called now.
    pub names: Vec<(String, String)>,
    pub next: usize,
}

impl Pass for Recorder<'_> {
    fn expr(&mut self, e: &mut Expr) {
        if let ExprKind::Name(path) = &mut e.kind {
            // How a proc type is marked, and no name that anything could hide. An interface marks the names of its members itself.
            if path == PROC || path.starts_with("%.") {
                return;
            }
            let first = path.split('.').next().unwrap_or(path);
            let dotted = path.contains('.');
            let global = self.globals.visible_kind(path, self.vis).is_some();
            let special = matches!(path.as_str(), SPECIAL_EQ | SPECIAL_REFL | SPECIAL_EQ_ELIM);
            // As in `Resolver::classify`: with a dot a variable hides only constants.
            let wins = special || self.globals.beats_variable(path, self.vis);
            let variable = self.names.iter().rev().find(|(n, _)| n == first).filter(|_| !dotted || !wins);
            let new = match variable {
                Some((_, now)) => format!("{now}{}", &path[first.len()..]),
                None => match self.service.iter().position(|p| p.name.name == *path) {
                    Some(i) => format!("%${i}"),
                    None if global || special => absolute(path),
                    // Unknown, which is reported when the service is declared.
                    None => return,
                },
            };
            *path = new;
        }
        walk::parts(self, e);
    }

    fn bind(&mut self, id: &mut Ident) {
        let now = format!("%{}%r{}", id.name, self.next);
        self.next += 1;
        self.names.push((std::mem::replace(&mut id.name, now.clone()), now));
    }

    fn mark(&self) -> usize {
        self.names.len()
    }

    fn leave(&mut self, mark: usize) {
        self.names.truncate(mark);
    }
}

/// Copies what a [`Recorder`] made: with the arguments of the service, other names for the
/// parameters of the operation, and all of it at one place.
pub(crate) struct Copy<'a> {
    pub args: &'a [Expr],
    pub names: HashMap<String, String>,
    pub at: Option<Span>,
}

impl Copy<'_> {
    pub(crate) fn of(&mut self, e: &Expr) -> Expr {
        let mut e = e.clone();
        self.expr(&mut e);
        e
    }
}

impl Pass for Copy<'_> {
    fn expr(&mut self, e: &mut Expr) {
        if let ExprKind::Name(path) = &mut e.kind {
            if let Some(a) = path.strip_prefix("%$").and_then(|i| self.args.get(i.parse::<usize>().ok()?)) {
                // In the service itself the argument is the name of the parameter, and this a use of it.
                let span = if self.at.is_none() { e.span } else { a.span };
                *e = Expr { span, ..a.clone() };
                return;
            }
            let first = path.split('.').next().unwrap_or(path);
            if let Some(now) = self.names.get(first) {
                *path = format!("{now}{}", &path[first.len()..]);
            }
        }
        walk::parts(self, e);
        let Some(span) = self.at else { return };
        e.span = span;
        match &mut e.kind {
            ExprKind::Call { groups, .. } => groups.iter_mut().for_each(|g| g.span = span),
            ExprKind::Binary { ops, .. } => ops.iter_mut().for_each(|(_, s)| *s = span),
            ExprKind::Logic { ops, .. } => ops.iter_mut().for_each(|s| *s = span),
            ExprKind::Neg { op_span, .. } | ExprKind::Not { op_span, .. } => *op_span = span,
            _ => {}
        }
    }

    fn bind(&mut self, _: &mut Ident) {}

    fn mark(&self) -> usize {
        0
    }

    fn leave(&mut self, _: usize) {}
}

/// `proc(params) -> ret` for the operation `op`, with the arguments `args` of its service.
/// An operation without parameters gets one of type `Unit`: a function type has one.
fn type_of(op: &Operation, args: &[Expr], span: Option<Span>) -> Expr {
    let mut copy = Copy { args, names: HashMap::new(), at: span };
    let end = span.unwrap_or(op.ret.span);
    let ret = call(named(PROC, end), vec![copy.of(&op.ret)], end);
    if op.params.is_empty() {
        return at(ExprKind::Pi { binder: None, dom: Box::new(named(absolute(UNIT), end)), cod: Box::new(ret) }, end);
    }
    op.params.iter().rev().fold(ret, |cod, p| {
        let dom = Box::new(copy.of(&p.ty));
        at(ExprKind::Pi { binder: Some((p.mult, p.name.clone())), dom, cod: Box::new(cod) }, end)
    })
}

/// The parameters that `service` with the arguments `args` stands for in the signature of a
/// proc that needs it.
fn parameters(name: &str, service: &Service, args: &[Expr], span: Span, types_at: Option<Span>) -> Vec<Param> {
    let param = |op: &Operation| Param {
        mult: Mult::Many,
        name: Ident { name: variable(name, &op.name, 0), span },
        ty: type_of(op, args, types_at),
        by: None,
        span,
    };
    service.ops.iter().map(param).collect()
}

/// The declarations that `service name(params) { ops }` stands for: the first one checks it,
/// the others are its real operations.
pub(crate) fn declare(
    name: &Ident,
    params: &[Param],
    ops: &[Op],
    span: Span,
    globals: &Globals,
    vis: Vis,
    diags: &mut Vec<Diag>,
) -> (Service, Vec<Decl>) {
    let mut service = Service::of(params, ops, globals, vis);
    for (i, op) in ops.iter().enumerate() {
        if ops[..i].iter().any(|o| o.name.name == op.name.name) {
            service.broken = true;
            let message = format!("duplicate operation: expected a new name in `{}`, found `{}` again", name.name, op.name.name);
            diags.push(Diag::new(codes::DUPLICATE_CTOR, op.name.span, message));
        }
    }
    let of_service: Vec<Param> = params.iter().map(|p| Param { mult: Mult::Ghost, ..p.clone() }).collect();
    let args: Vec<Expr> = params.iter().map(|p| named(p.name.name.clone(), p.name.span)).collect();
    let mut all = of_service.clone();
    all.extend(parameters(&name.name, &service, &args, name.span, None).into_iter().zip(ops).map(|(p, op)| Param { span: op.span, ..p }));
    let of_proc = |name: Ident, params: Vec<Param>, ret: Expr, body: Expr, span: Span| {
        let body = at(ExprKind::Block(Block { stmts: Vec::new(), tail: Box::new(body) }), span);
        Decl::Fn {
            kind: FnKind::Proc,
            name,
            params,
            ret,
            lends: None,
            decreases: None,
            ends: Ends::Unsaid,
            body,
            export: false,
            compile: false,
            needs: Vec::new(),
            constant: false,
            span,
        }
    };
    let mut out = vec![of_proc(name.clone(), all, named(absolute(UNIT), name.span), named(absolute(UNIT_UNIT), name.span), span)];
    for op in ops {
        let Some(real) = &op.real else { continue };
        // A fact without a name is found like one that a call leaves out.
        let own = op.params.iter().map(|p| match p.name.name.as_str() {
            "_" if p.mult == Mult::Ghost => at(ExprKind::Auto, real.span),
            name => named(name, real.span),
        });
        let body = call(named(real.name.clone(), real.span), args.iter().cloned().chain(own).collect(), real.span);
        let id = Ident { name: format!("{}.{}", name.name, op.name.name), span: op.name.span };
        out.push(of_proc(id, of_service.iter().chain(&op.params).cloned().collect(), op.ret.clone(), body, op.span));
    }
    (service, out)
}

impl Service {
    /// The service, when `declared` tells whether what [`declare`] made has no error.
    pub(crate) fn checked(self, declared: bool) -> Service {
        Service { broken: self.broken || !declared, ..self }
    }

    /// One that failed to parse.
    pub(crate) fn failed() -> Service {
        Service { params: 0, ops: Vec::new(), broken: true }
    }
}

/// Where the operations of a service come from at one place of a program.
#[derive(Clone)]
enum How {
    /// The variables of this number ([`variable`]).
    Variables(usize),
    /// The procs `SERVICE.op`, with these arguments of the service.
    Real(Vec<Expr>),
}

/// The file being resolved, for [`expand`].
pub(crate) struct Env<'a> {
    pub globals: &'a Globals,
    pub vis: Vis<'a>,
    /// What the declaration itself needs, or each of the group it belongs to.
    pub own: &'a [(String, Needs)],
    /// Whether the file declares the name further down.
    pub later: &'a dyn Fn(&str) -> bool,
}

struct Expander<'a> {
    env: &'a Env<'a>,
    /// The declaration, for messages.
    decl: String,
    kind: FnKind,
    locals: Vec<String>,
    given: Vec<(String, Rc<Service>, How)>,
    /// The number of `provide`s so far.
    next: usize,
    uses: Vec<(String, String)>,
    diags: &'a mut Vec<Diag>,
}

/// Rewrites what `d` says about services. Returns what it uses each of them for.
pub(crate) fn expand(d: &mut Decl, env: &Env, diags: &mut Vec<Diag>) -> Vec<(String, String)> {
    let is_outside = outside(d);
    let new = |decl: &str, kind, diags| Expander {
        env,
        decl: decl.to_string(),
        kind,
        locals: Vec::new(),
        given: Vec::new(),
        next: 0,
        uses: Vec::new(),
        diags,
    };
    match d {
        Decl::Fn { kind, name, params, ret, decreases, body, needs, .. } => {
            // A type calls no proc, whatever the declaration needs.
            let mut x = new(&name.name, FnKind::Total, diags);
            walk::params(&mut x, params);
            x.expr(ret);
            decreases.iter_mut().for_each(|m| x.expr(m));
            x.kind = *kind;
            for need in std::mem::take(needs) {
                let Some((service, args)) = x.service(&need) else { continue };
                if x.given.iter().any(|(n, ..)| *n == need.name.name) {
                    let message = format!("`{}` needs `{}` twice: expected each service once, found it again", name.name, need.name.name);
                    x.error(codes::SERVICE_ARGUMENTS, need.span, message, vec!["for two at a time, declare a service for each".into()]);
                    continue;
                }
                let how = if is_outside {
                    if !x.check_real(&need, &service) {
                        // Reported once, and not for every use.
                        x.given.push((need.name.name, Rc::new(Service::failed()), How::Real(args)));
                        continue;
                    }
                    How::Real(args)
                } else {
                    params.extend(parameters(&need.name.name, &service, &args, need.span, Some(need.span)));
                    How::Variables(0)
                };
                x.given.push((need.name.name, service, how));
            }
            x.expr(body);
            x.uses
        }
        Decl::Data { params, ctors, .. } => {
            let mut x = new("", FnKind::Total, diags);
            walk::params(&mut x, params);
            for c in ctors {
                let mark = x.mark();
                walk::params(&mut x, &mut c.fields);
                x.leave(mark);
            }
            Vec::new()
        }
        Decl::Extern { params, ret, .. } => {
            let mut x = new("", FnKind::Total, diags);
            walk::params(&mut x, params);
            x.expr(ret);
            Vec::new()
        }
        Decl::TypeConst { params, .. } => {
            walk::params(&mut new("", FnKind::Total, diags), params);
            Vec::new()
        }
        Decl::Axiom { ty, .. } => {
            new("", FnKind::Total, diags).expr(ty);
            Vec::new()
        }
        // `declare` takes these, and `resolve_items` replaces the others.
        Decl::Service { .. } | Decl::Interface { .. } | Decl::Instance(_) | Decl::Foreign { .. } => Vec::new(),
    }
}

impl Pass for Expander<'_> {
    fn expr(&mut self, e: &mut Expr) {
        let span = e.span;
        match &mut e.kind {
            ExprKind::Name(path) => {
                if let Some(new) = self.name(&path.clone(), span) {
                    *e = new;
                }
            }
            ExprKind::Call { callee, groups } => {
                let ExprKind::Name(path) = &callee.kind else { return walk::parts(self, e) };
                let (path, at) = (path.clone(), callee.span);
                groups.iter_mut().flat_map(|g| &mut g.args).for_each(|a| self.expr(a));
                let Some(first) = groups.first_mut() else { return };
                match self.call(&path, at, first) {
                    Some(Some(new)) => **callee = new,
                    Some(None) => {}
                    None => *e = Expr { kind: ExprKind::Hole, span },
                }
            }
            ExprKind::Provide(_) => {
                let hole = Expr { kind: ExprKind::Hole, span };
                let ExprKind::Provide(p) = std::mem::replace(e, hole).kind else { return };
                *e = self.provide(*p, span);
            }
            _ => walk::parts(self, e),
        }
    }

    fn bind(&mut self, id: &mut Ident) {
        self.locals.push(id.name.clone());
    }

    fn mark(&self) -> usize {
        self.locals.len()
    }

    fn leave(&mut self, mark: usize) {
        self.locals.truncate(mark);
    }
}

impl Expander<'_> {
    fn error(&mut self, code: &'static str, span: Span, message: String, notes: Vec<String>) {
        let mut d = Diag::new(code, span, message);
        d.notes = notes;
        self.diags.push(d);
    }

    fn is_local(&self, name: &str) -> bool {
        self.locals.iter().any(|l| l == name)
    }

    /// The service `name`, when the file sees it.
    fn visible(&self, name: &str) -> Option<Rc<Service>> {
        self.env.globals.visible_kind(name, self.env.vis)?;
        self.env.globals.services.get(name).cloned()
    }

    /// The service that `need` names and its arguments. `None` after an error, and for a
    /// service that has one.
    fn service(&mut self, need: &Need) -> Option<(Rc<Service>, Vec<Expr>)> {
        let mut args = need.args.clone();
        args.iter_mut().for_each(|a| self.expr(a));
        let (name, span) = (&need.name.name, need.name.span);
        let globals = self.env.globals;
        let Some(service) = self.visible(name) else {
            match globals.lookup(name, self.env.vis) {
                Lookup::Hidden => {
                    let message = format!("`{name}` is declared in a file that is not imported: expected a service of this file or an imported one, found `{name}`");
                    self.error(codes::NOT_VISIBLE, span, message, Vec::new());
                }
                Lookup::Found(_) => {
                    let message = format!("`{name}` is no service: expected the name of a `service`, found another declaration");
                    self.error(
                        codes::NOT_A_SERVICE,
                        span,
                        message,
                        vec!["hint: a service lists its operations: `service Clock { now() -> i64 = time.now }`".into()],
                    );
                }
                Lookup::Missing => {
                    let known = globals.services.keys().filter(|s| self.visible(s).is_some()).map(String::as_str);
                    let near = similar(name, known);
                    let notes = if (self.env.later)(name) {
                        vec![format!("`{name}` is declared further down in this file; move its declaration up, before this one")]
                    } else if near.is_empty() {
                        Vec::new()
                    } else {
                        vec![format!("hint: did you mean {}?", list(near).replace(", ", " or "))]
                    };
                    self.error(
                        codes::UNKNOWN_NAME,
                        span,
                        format!("unknown service: expected one that is declared earlier, found `{name}`"),
                        notes,
                    );
                }
            }
            return None;
        };
        if service.broken {
            return None;
        }
        if args.len() != service.params {
            let message = format!("wrong number of arguments for the service `{name}`: expected {}, found {}", service.params, args.len());
            self.error(codes::SERVICE_ARGUMENTS, need.span, message, Vec::new());
            return None;
        }
        Some((service, args))
    }

    /// Reports the operations of `service` that nothing outside carries out. False when there are any.
    fn check_real(&mut self, need: &Need, service: &Service) -> bool {
        let missing: Vec<&str> = service.ops.iter().filter(|o| !o.real).map(|o| o.name.as_str()).collect();
        if missing.is_empty() {
            return true;
        }
        let name = &need.name.name;
        let message = format!(
            "`{}` is started from outside, where nothing gives it `{name}`: expected a service whose every operation says what carries it out, found {} without that",
            self.decl,
            list(&missing)
        );
        let notes = vec![
            format!("hint: name a proc in the service, `{}(..) -> .. = PROC`", missing[0]),
            format!("hint: or leave out `needs {name}` and write `provide {name} {{ {} }} {{ .. }}` in the body", service.sketch()),
        ];
        self.error(codes::SERVICE_NOT_REAL, need.span, message, notes);
        false
    }

    /// The service and the operation that `path` names.
    fn operation(&self, path: &str) -> Option<(String, Rc<Service>, usize)> {
        let (service, op) = path.rsplit_once('.')?;
        let s = self.visible(service)?;
        let i = s.ops.iter().position(|o| o.name == op).or(s.broken.then_some(0))?;
        Some((service.to_string(), s, i))
    }

    /// What `path`, which is not a local variable, needs when it is a proc.
    fn needs(&self, path: &str) -> Option<&Needs> {
        if let Some((_, n)) = self.env.own.iter().find(|(n, _)| n == path) {
            return Some(n);
        }
        self.env.globals.visible_kind(path, self.env.vis)?;
        self.env.globals.needs.get(path)
    }

    /// Where the operations of `service` come from here. Reports that there is nothing, for
    /// `what`, which is at `span`.
    fn source(&mut self, name: &str, service: &Service, what: &str, span: Span) -> Option<How> {
        if !self.uses.iter().any(|(s, _)| s == name) {
            self.uses.push((name.to_string(), what.to_string()));
        }
        if service.broken {
            return None;
        }
        if let Some((_, given, how)) = self.given.iter().rev().find(|(n, ..)| n == name) {
            return (!given.broken).then(|| how.clone());
        }
        let is_op = what.strip_prefix(name).is_some_and(|w| w.strip_prefix('.').is_some_and(|o| service.op(o).is_some()));
        let uses = if is_op {
            format!("`{what}` is an operation of the service `{name}`")
        } else {
            format!("`{what}` needs the service `{name}`")
        };
        if self.kind == FnKind::Total {
            let message = format!("{uses}: expected a `proc` around it, found a `fn` or a type");
            self.error(codes::SERVICE_IN_FN, span, message, vec!["the operations of a service are procs, and a `fn` calls none".into()]);
            return None;
        }
        // Who calls whom, up to the operation.
        let mut chain = format!("`{}` calls `{what}`", self.decl);
        let mut last = what.to_string();
        for _ in 0..8 {
            let Some((_, next)) = self.needs(&last).and_then(|n| n.uses.iter().find(|(s, _)| s == name)) else { break };
            chain.push_str(&format!(", which calls `{next}`"));
            last = next.clone();
        }
        let message = format!("{uses}: expected `needs {name}` on `{}` or a `provide {name}` around this, found neither", self.decl);
        let notes = vec![
            chain,
            format!("hint: to let the caller of `{0}` give it, write `needs {name}` after the result type of `{0}`", self.decl),
            format!("hint: to give it here, write `provide {name} {{ {} }} {{ .. }}`", service.sketch()),
        ];
        self.error(codes::SERVICE_MISSING, span, message, notes);
        None
    }

    /// `op` as a function, from `how`.
    fn function(&self, name: &str, op: &Operation, how: &How, span: Span) -> Expr {
        match how {
            How::Variables(n) => named(variable(name, &op.name, *n), span),
            How::Real(args) => {
                let proc = named(absolute(&format!("{name}.{}", op.name)), span);
                if op.params.is_empty() {
                    // Its parameter of type `Unit`.
                    let params = vec![Param {
                        mult: Mult::Many,
                        name: Ident { name: "_".into(), span },
                        ty: named(absolute(UNIT), span),
                        by: None,
                        span,
                    }];
                    let body = Box::new(call(proc, args.clone(), span));
                    at(ExprKind::Lam { params, body, is_proc: true }, span)
                } else if args.is_empty() {
                    proc
                } else {
                    call(proc, args.clone(), span)
                }
            }
        }
    }

    /// A name that is not called: what to write in its place, when that is something else.
    fn name(&mut self, path: &str, span: Span) -> Option<Expr> {
        if self.is_local(path) {
            return None;
        }
        let hole = Some(Expr { kind: ExprKind::Hole, span });
        if let Some((name, service, i)) = self.operation(path) {
            let Some(how) = self.source(&name, &service, path, span) else { return hole };
            return Some(self.function(&name, &service.ops[i], &how, span));
        }
        if self.visible(path).is_some() {
            let message = format!("the service `{path}` is no value and no type: expected it after `needs` or `provide`, found it alone");
            self.error(codes::NOT_A_SERVICE, span, message, Vec::new());
            return hole;
        }
        let needs = self.needs(path)?.clone();
        self.passed_on(path, &needs, span);
        hole
    }

    /// Reports a proc with needs that is not called: a function value has no place for them.
    fn passed_on(&mut self, path: &str, needs: &Needs, span: Span) {
        let args: Vec<&str> = needs.params.iter().map(|p| p.split(':').next().unwrap_or(p).trim()).collect();
        let args: Vec<&str> = args.iter().map(|a| a.trim_start_matches("ref ").trim_start_matches("ghost ")).collect();
        let hint = if needs.params.is_empty() {
            format!("hint: call it, `{path}()`")
        } else {
            format!(
                "hint: pass a proc that calls it, `proc({}) => {path}({})`: it takes them from here",
                needs.params.join(", "),
                args.join(", ")
            )
        };
        let message =
            format!("`{path}` needs {}, so it is no function value: expected a call of it, found its name", list(&needs.services));
        self.error(codes::SERVICE_LOST, span, message, vec![hint]);
    }

    /// The call of `path` with the arguments `args`, which get those for services. Returns
    /// what to call instead, if that is something else, and `None` after an error.
    fn call(&mut self, path: &str, span: Span, args: &mut ArgGroup) -> Option<Option<Expr>> {
        if self.is_local(path) {
            return Some(None);
        }
        let given = args.args.len();
        // What is added has no text of its own: what is asked about the name is about what is called.
        let added = Span::new(span.file, span.end, span.end);
        let arity = |expected: usize| format!("`{path}` must be called with all its arguments: expected exactly {expected}, found {given}");
        if let Some((name, service, i)) = self.operation(path) {
            let how = self.source(&name, &service, path, span)?;
            let op = &service.ops[i];
            if given != op.params.len() {
                self.error(codes::PROC_ARITY, args.span, arity(op.params.len()), Vec::new());
                return None;
            }
            return Some(Some(match how {
                How::Variables(n) => {
                    if op.params.is_empty() {
                        args.args.push(named(absolute(UNIT_UNIT), added));
                    }
                    named(variable(&name, &op.name, n), span)
                }
                How::Real(of_service) => {
                    args.args.splice(0..0, of_service);
                    named(absolute(path), span)
                }
            }));
        }
        if self.visible(path).is_some() {
            self.name(path, span);
            return None;
        }
        let Some(needs) = self.needs(path).cloned() else { return Some(None) };
        if needs.outside {
            let message = format!(
                "`{path}` is started from outside and takes {} from there: expected a call of another proc, found one of `{path}`",
                list(&needs.services)
            );
            self.error(
                codes::SERVICE_LOST,
                span,
                message,
                vec!["hint: move what it does into a proc that needs the same, and call that one from both".into()],
            );
            return None;
        }
        if given != needs.params.len() {
            let mut notes = Vec::new();
            if given < needs.params.len() {
                notes.push(format!(
                    "to pass it on as a function, write `proc(..) => {path}(..)`, because it needs {}",
                    list(&needs.services)
                ));
            }
            self.error(codes::PROC_ARITY, args.span, arity(needs.params.len()), notes);
            return None;
        }
        let mut ok = true;
        for name in &needs.services {
            // Its error is where the proc is declared.
            let service = self.env.globals.services.get(name).cloned()?;
            match self.source(name, &service, path, span) {
                Some(how) => args.args.extend(service.ops.iter().map(|op| self.function(name, op, &how, added))),
                None => ok = false,
            }
        }
        ok.then_some(None)
    }

    /// The block that `provide .. { body }` is.
    fn provide(&mut self, p: Provide, span: Span) -> Expr {
        let mut stmts = Vec::new();
        let mut given: Vec<(String, Rc<Service>, How)> = Vec::new();
        for g in p.given {
            let service = self.service(&g.service);
            if given.iter().any(|(n, ..)| *n == g.service.name.name) {
                let message = format!("`{}` is provided twice: expected each service once, found it again", g.service.name.name);
                self.error(codes::SERVICE_ARGUMENTS, g.service.span, message, Vec::new());
                continue;
            }
            let Some((service, args)) = service else {
                // What it gives is not known, so nothing that uses it is an error.
                self.skip(g.by);
                given.push((g.service.name.name, Rc::new(Service::failed()), How::Variables(0)));
                continue;
            };
            self.next += 1;
            let n = self.next;
            let lambdas = match g.by {
                By::Ops(ops) => self.by_ops(&g.service, &service, ops, &args),
                By::Named(module, mut of_module) => {
                    of_module.iter_mut().for_each(|a| self.expr(a));
                    stmts.extend(self.once(&module, &mut of_module, n));
                    self.by_name(&service, &module, of_module, &args)
                }
            };
            for (op, val) in service.ops.iter().zip(lambdas) {
                let at = val.span;
                let name = Ident { name: variable(&g.service.name.name, &op.name, n), span: at };
                stmts.push(Stmt::Let { ghost: false, name, ty: Some(type_of(op, &args, Some(at))), val, span: at });
            }
            given.push((g.service.name.name, service, How::Variables(n)));
        }
        // Not before the last: an operation that is given here may use one from around.
        let mark = self.given.len();
        self.given.extend(given);
        let mut tail = Box::new(p.body);
        self.expr(&mut tail);
        self.given.truncate(mark);
        at(ExprKind::Block(Block { stmts, tail }), span)
    }

    /// `let`s for those of the arguments `of_module` that call something, which are then the variables: every
    /// operation uses them, and they run once. The others stay as they are: types, and places that are borrowed.
    fn once(&self, module: &Ident, of_module: &mut [Expr], n: usize) -> Vec<Stmt> {
        let mut stmts = Vec::new();
        for (i, a) in of_module.iter_mut().enumerate() {
            let mut calls = Calls { of: self, found: false };
            calls.expr(a);
            if calls.found {
                let span = a.span;
                let name = variable(&module.name, &format!("argument_{}", i + 1), n);
                let val = std::mem::replace(a, named(name.clone(), span));
                stmts.push(Stmt::Let { ghost: false, name: Ident { name, span }, ty: None, val, span });
            }
        }
        stmts
    }

    /// Reports only what is wrong in `by` itself.
    fn skip(&mut self, by: By) {
        let mut parts = match by {
            By::Ops(ops) => ops.into_iter().map(|o| (o.params, o.body)).collect(),
            By::Named(_, args) => args.into_iter().map(|a| (Vec::new(), a)).collect::<Vec<_>>(),
        };
        for (params, e) in &mut parts {
            let mark = self.mark();
            params.iter_mut().for_each(|p| self.bind(p));
            self.expr(e);
            self.leave(mark);
        }
    }

    /// A `proc(..) => ..` for each operation of `service`, from `{ op(x) => e, .. }`.
    fn by_ops(&mut self, need: &Need, service: &Service, ops: Vec<GivenOp>, args: &[Expr]) -> Vec<Expr> {
        let name = &need.name.name;
        let mut bodies: Vec<Option<Expr>> = vec![None; service.ops.len()];
        for mut op in ops {
            let Some(i) = service.ops.iter().position(|o| o.name == op.name.name) else {
                let message = format!(
                    "`{name}` has no such operation: expected one of {}, found `{}`",
                    list(service.ops.iter().map(|o| &o.name)),
                    op.name.name
                );
                self.error(codes::SERVICE_OPERATIONS, op.name.span, message, Vec::new());
                continue;
            };
            let (of, count) = (&service.ops[i], op.params.len());
            if bodies[i].is_some() {
                self.error(
                    codes::SERVICE_OPERATIONS,
                    op.name.span,
                    format!("the operation `{}` is given twice: expected each once, found it again", of.name),
                    Vec::new(),
                );
                continue;
            }
            // The facts of the operation hold in its body, whether they have a name or not.
            let missing = of.params.len().checked_sub(count).filter(|n| *n <= of.facts);
            op.params.extend((0..missing.unwrap_or(0)).map(|_| Ident { name: "_".into(), span: op.name.span }));
            if missing.is_none() {
                let message = format!("wrong number of parameters: expected `{}({})`, found {count}", of.name, of.given().join(", "));
                self.error(codes::SERVICE_OPERATIONS, op.span, message, Vec::new());
                bodies[i] = Some(at(ExprKind::Hole, op.span));
                continue;
            }
            for (i, p) in op.params.iter().enumerate() {
                if p.name != "_" && op.params[..i].iter().any(|q| q.name == p.name) {
                    let message = format!("duplicate parameter: expected distinct names, found `{}` twice", p.name);
                    self.error(codes::DUPLICATE_BINDER, p.span, message, Vec::new());
                }
            }
            let mark = self.mark();
            self.locals.extend(op.params.iter().map(|p| p.name.clone()));
            let mut body = op.body;
            self.expr(&mut body);
            self.leave(mark);
            bodies[i] = Some(lambda(of, args, &op.params, body, op.span, &mut self.next));
        }
        let missing: Vec<&str> = service.ops.iter().zip(&bodies).filter(|(_, b)| b.is_none()).map(|(o, _)| o.name.as_str()).collect();
        if !missing.is_empty() {
            let message = format!("operations of `{name}` are missing: expected all of them, found none for {}", list(&missing));
            self.error(
                codes::SERVICE_OPERATIONS,
                need.span,
                message,
                vec![format!("hint: `provide {name} {{ {} }} {{ .. }}`", service.sketch())],
            );
        }
        bodies.into_iter().map(|b| b.unwrap_or(at(ExprKind::Hole, need.span))).collect()
    }

    /// The same from `= module(of_module)`.
    fn by_name(&mut self, service: &Service, module: &Ident, of_module: Vec<Expr>, args: &[Expr]) -> Vec<Expr> {
        let mut out = Vec::new();
        for op in &service.ops {
            let path = format!("{}.{}", module.name, op.name);
            let span = module.span;
            let found = match self.env.globals.lookup(&path, self.env.vis) {
                Lookup::Found(_) => true,
                Lookup::Hidden => {
                    self.error(
                        codes::NOT_VISIBLE,
                        span,
                        format!(
                            "`{path}` is declared in a file that is not imported: expected a proc for the operation `{}`, found `{path}`",
                            op.name
                        ),
                        Vec::new(),
                    );
                    false
                }
                Lookup::Missing => {
                    let message = format!("nothing is declared for the operation `{}`: expected a proc `{path}`, found none", op.name);
                    let first = if of_module.is_empty() { "" } else { "the arguments given here first, " };
                    let note = format!("`= {}` means that `{path}` does it, with {first}then those of the operation", module.name);
                    self.error(codes::SERVICE_OPERATIONS, span, message, vec![note]);
                    false
                }
            };
            // Names of its own: `of_module` can hold a `provide` with the same operation.
            let mut fresh = |p: &Param| {
                self.next += 1;
                Ident { name: format!("%{}%s{}", shown(&p.name.name), self.next), span: p.name.span }
            };
            let own: Vec<Ident> = op.params.iter().map(&mut fresh).collect();
            let passed = own.iter().map(|p| named(p.name.clone(), span));
            let mut group = ArgGroup::new(of_module.iter().cloned().chain(passed).collect(), span);
            let body = match found.then(|| self.call(&path, span, &mut group)).flatten() {
                None => at(ExprKind::Hole, span),
                Some(instead) => at(ExprKind::Call { callee: Box::new(instead.unwrap_or(named(path, span))), groups: vec![group] }, span),
            };
            out.push(lambda(op, args, &own, body, span, &mut self.next));
        }
        out
    }
}

/// Looks for something that runs when an expression is evaluated: a loop, or a call of a function.
struct Calls<'a, 'b> {
    of: &'a Expander<'b>,
    found: bool,
}

impl Pass for Calls<'_, '_> {
    fn expr(&mut self, e: &mut Expr) {
        match &e.kind {
            // Its body runs when it is called.
            ExprKind::Lam { .. } => return,
            ExprKind::Loop { .. } => self.found = true,
            ExprKind::Call { callee, .. } => {
                self.found |= match &callee.kind {
                    // The variable for an operation is no local of the program.
                    ExprKind::Name(path) if !self.of.is_local(path) && (!path.starts_with('%') || path.starts_with("%.")) => {
                        // A variable of the argument itself and a member of an interface are no global.
                        let globals = self.of.env.globals;
                        match globals.visible_kind(path, self.of.env.vis) {
                            Some(GlobalKind::Fn { .. } | GlobalKind::Proc { .. }) | None => true,
                            Some(_) => globals.is_constant(path, self.of.env.vis),
                        }
                    }
                    _ => true,
                }
            }
            _ => {}
        }
        if !self.found {
            walk::parts(self, e);
        }
    }

    fn bind(&mut self, _: &mut Ident) {}

    fn mark(&self) -> usize {
        0
    }

    fn leave(&mut self, _: usize) {}
}

/// `proc(params) => body` with the types of `op`. `number` is the last one that the declaration used.
fn lambda(op: &Operation, args: &[Expr], params: &[Ident], body: Expr, span: Span, number: &mut usize) -> Expr {
    // What each parameter is called in the types and in the lambda. The program's own name is
    // another one for the same variable, so that it hides nothing in the types.
    let mut copy = Copy { args, names: HashMap::new(), at: Some(span) };
    let mut names = Vec::new();
    let mut out = Vec::new();
    for (p, own) in op.params.iter().zip(params) {
        *number += 1;
        let ty = copy.of(&p.ty);
        let now = if own.name.starts_with('%') { own.name.clone() } else { format!("%{}%s{number}", own.name) };
        if own.name != "_" && now != own.name {
            names.push((own.clone(), now.clone()));
        }
        copy.names.insert(p.name.name.clone(), now.clone());
        out.push(Param { mult: p.mult, name: Ident { name: now, span: own.span }, ty, by: None, span });
    }
    if out.is_empty() {
        out.push(Param { mult: Mult::Many, name: Ident { name: "_".into(), span }, ty: named(absolute(UNIT), span), by: None, span });
    }
    let body = if names.is_empty() { body } else { at(ExprKind::Rename { names, body: Box::new(body) }, span) };
    at(ExprKind::Lam { params: out, body: Box::new(body), is_proc: true }, span)
}
