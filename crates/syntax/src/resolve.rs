//! Name resolution and desugaring into core terms (`docs/LANGUAGE.md` sections 3.2 to 4
//! and 9.1 to 9.3).
//!
//! Errors inside an expression are reported and replaced by a `Hole`, so one declaration
//! can report several independent errors. A declaration with any error is not returned,
//! but its name is still added to the globals.

use crate::ast::{self, Arm as SArm, BinOp, Expr, ExprKind, Param as SParam, Stmt};
use crate::codes;
use crate::depth::{self, MAX_CORE_DEPTH};
use crate::hoist;
use crate::parser::{Header, HeaderKind, Item};
use crate::{Globals, Lookup, Vis};
use std::collections::HashSet;
use std::rc::Rc;
use vow_core::builtins::*;
use vow_core::{
    Arm, AxiomDecl, CtorDecl, DataDecl, Decl, Diag, ExternDecl, FnDecl, FnKind, Link, LoopVar,
    Motive, Mult, Name, Param, Run, Span, Term, TermRef, TypeConstDecl,
};

fn name(s: &str) -> Name {
    Rc::from(s)
}

/// The core binder name of a local: hoisting temporaries are `%tN` in the surface tree, so
/// that no user name can refer to them, and `tN` in core terms.
fn binder_name(s: &str) -> Name {
    name(s.strip_prefix('%').unwrap_or(s))
}

/// The global that a `decreases` function `f` declares beside itself.
fn unfold_name(f: &str) -> String {
    format!("{f}.unfold")
}

fn mult(ghost: bool) -> Mult {
    if ghost {
        Mult::Ghost
    } else {
        Mult::Many
    }
}

fn count(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

fn global(n: &str, span: Span) -> TermRef {
    Rc::new(Term::Global {
        name: name(n),
        span,
    })
}

fn hole(span: Span) -> TermRef {
    Rc::new(Term::Hole { span })
}

fn app(fun: TermRef, arg: TermRef, span: Span) -> TermRef {
    Rc::new(Term::App { fun, arg, span })
}

pub fn resolve_items(
    globals: &mut Globals,
    items: Vec<Item>,
    vis: Vis,
    allow_builtin: bool,
    diags: &mut Vec<Diag>,
) -> Vec<Decl> {
    let mut out = Vec::new();
    for item in items {
        match item {
            Item::Failed(Some(header)) => register_header(globals, header, vis.file),
            Item::Failed(None) => {}
            Item::Decl(d) => {
                let before = diags.len();
                let mut r = Resolver {
                    globals,
                    vis,
                    allow_builtin,
                    locals: Vec::new(),
                    loops: Vec::new(),
                    diags,
                };
                if let Some(decl) = r.decl(*d) {
                    if diags.len() == before {
                        out.push(decl);
                    }
                }
            }
        }
    }
    out
}

fn has_underscore_segment(path: &str) -> bool {
    path.split('.').any(|s| s == "_")
}

fn fn_kind(kind: FnKind, params: u32) -> GlobalKind {
    match kind {
        FnKind::Total => GlobalKind::Fn { params },
        FnKind::Proc => GlobalKind::Proc { params },
    }
}

fn register_header(globals: &mut Globals, h: Header, file: u32) {
    if has_underscore_segment(&h.name)
        || globals.is_taken(&h.name)
        || globals.reserved_prefix(&h.name).is_some()
    {
        return;
    }
    match h.kind {
        HeaderKind::Data { params, ctors } => {
            globals.insert(h.name.clone(), GlobalKind::Data { params }, file);
            for (c, fields) in ctors {
                let full = format!("{}.{}", h.name, c);
                if c != "_" && !globals.is_taken(&full) {
                    globals.insert(full, GlobalKind::Ctor { params, fields }, file);
                }
            }
        }
        HeaderKind::Fn {
            kind,
            params,
            decreases,
        } => {
            let unfold = unfold_name(&h.name);
            globals.insert(h.name, fn_kind(kind, params), file);
            if decreases && !globals.is_taken(&unfold) {
                globals.insert(unfold, GlobalKind::Fn { params }, file);
            }
        }
        HeaderKind::Axiom => globals.insert(h.name, GlobalKind::Const, file),
        HeaderKind::TypeConst { params } => {
            globals.insert(h.name, GlobalKind::TypeConst { params }, file)
        }
    }
}

enum Head {
    Underscore,
    Local(u32),
    /// `x.f..` where `x` is this local variable and no visible global has that name.
    Field(u32),
    Special(&'static str, usize),
    Global(GlobalKind),
    /// A global declared in a file this file cannot see.
    Hidden,
    Unknown,
}

struct Resolver<'a> {
    globals: &'a mut Globals,
    vis: Vis<'a>,
    allow_builtin: bool,
    locals: Vec<String>,
    /// The enclosing loops, innermost last, with their number of variables. A lambda
    /// pushes `None`: `continue` and `break` cannot reach through it.
    loops: Vec<Option<usize>>,
    diags: &'a mut Vec<Diag>,
}

impl<'a> Resolver<'a> {
    fn error(&mut self, code: &'static str, span: Span, message: String) {
        self.diags.push(Diag::new(code, span, message));
    }

    fn insert(&mut self, n: String, kind: GlobalKind) {
        self.globals.insert(n, kind, self.vis.file);
    }

    /// Reports a `builtin` declaration in a file that may not have one.
    fn check_builtin_allowed(&mut self, span: Span) -> bool {
        if self.allow_builtin {
            return true;
        }
        let kw = Span::new(
            span.file,
            span.start,
            span.start.saturating_add(7).min(span.end),
        );
        self.error(
            codes::BUILTIN_NOT_ALLOWED,
            kw,
            "builtin declaration outside the standard library: expected `fn`, `proc`, `type` \
             or `extern`, found `builtin`"
                .to_string(),
        );
        false
    }

    // ---- declarations ----

    /// Reports `_` segments and duplicates. Returns whether the name may be declared.
    fn decl_name_ok(&mut self, id: &ast::Ident) -> bool {
        if has_underscore_segment(&id.name) {
            self.error(
                codes::UNDERSCORE,
                id.span,
                format!(
                    "invalid declaration name: expected a name without a `_` segment, found `{}`",
                    id.name
                ),
            );
            false
        } else if let Some(prefix) = self.globals.reserved_prefix(&id.name) {
            let prefix = prefix.to_string();
            self.error(
                codes::RESERVED_PREFIX,
                id.span,
                format!("reserved name: expected a name outside `{prefix}` and `{prefix}.*`, which belong to the library that reserved them, found `{}`", id.name),
            );
            false
        } else if self.globals.is_taken(&id.name) {
            self.error(
                codes::DUPLICATE_DECL,
                id.span,
                format!("duplicate declaration: expected a new name, found `{}` which is already declared", id.name),
            );
            false
        } else {
            true
        }
    }

    /// Reports the first expression whose core term would be too deep to build safely.
    /// Each expression comes with the number of binders around it: the kernel nests
    /// parameters and fields into `Pi` chains, so a wide declaration is a deep term.
    fn too_deep<'e>(&mut self, exprs: impl IntoIterator<Item = (&'e Expr, usize)>) -> bool {
        for (e, binders) in exprs {
            let depth = depth::bound(e).saturating_add(binders as u64);
            if depth > MAX_CORE_DEPTH {
                self.error(
                    codes::NESTING_TOO_DEEP,
                    e.span,
                    format!(
                        "expression nested too deeply: expected a core term at most \
                         {MAX_CORE_DEPTH} levels deep, found one up to {depth} levels deep"
                    ),
                );
                return true;
            }
        }
        false
    }

    /// Resolves one declaration. Returns `None` when it is too deep to resolve; the
    /// caller drops it anyway when any error was reported.
    fn decl(&mut self, d: ast::Decl) -> Option<Decl> {
        match d {
            ast::Decl::Data {
                name: id,
                params,
                sort,
                ctors,
                span,
            } => {
                let ok = self.decl_name_ok(&id);
                let n_params = count(params.len());
                if ok {
                    self.insert(id.name.clone(), GlobalKind::Data { params: n_params });
                }
                hoist::check_data(
                    hoist::Env {
                        globals: self.globals,
                        vis: self.vis,
                    },
                    &params,
                    &ctors,
                    self.diags,
                );
                let n = params.len();
                let types = params.iter().enumerate().map(|(i, p)| (&p.ty, i)).chain(
                    ctors.iter().flat_map(|c| {
                        c.fields
                            .iter()
                            .enumerate()
                            .map(move |(i, f)| (&f.ty, n + i))
                    }),
                );
                if self.too_deep(types) {
                    for c in &ctors {
                        let full = format!("{}.{}", id.name, c.name.name);
                        if ok && c.name.name != "_" && !self.globals.is_taken(&full) {
                            let fields = count(c.fields.len());
                            self.insert(
                                full,
                                GlobalKind::Ctor {
                                    params: n_params,
                                    fields,
                                },
                            );
                        }
                    }
                    return None;
                }
                let core_params = self.params(&params);
                let mut seen = HashSet::new();
                let mut core_ctors = Vec::new();
                let mut to_register = Vec::new();
                for c in &ctors {
                    let full = format!("{}.{}", id.name, c.name.name);
                    if c.name.name == "_" {
                        self.error(
                            codes::UNDERSCORE,
                            c.name.span,
                            "invalid constructor name: expected an identifier other than `_`, found `_`".to_string(),
                        );
                    } else if !seen.insert(c.name.name.clone()) {
                        self.error(
                            codes::DUPLICATE_CTOR,
                            c.name.span,
                            format!(
                                "duplicate constructor: expected a new constructor name in `{}`, found `{}` again",
                                id.name, c.name.name
                            ),
                        );
                    } else if ok && self.globals.is_taken(&full) {
                        self.error(
                            codes::DUPLICATE_DECL,
                            c.name.span,
                            format!("duplicate declaration: expected a new name, found `{full}` which is already declared"),
                        );
                    } else {
                        to_register.push((full, count(c.fields.len())));
                    }
                    let fields = self.params(&c.fields);
                    self.locals.truncate(params.len());
                    core_ctors.push(CtorDecl {
                        name: name(&c.name.name),
                        fields,
                        span: c.span,
                    });
                }
                self.locals.clear();
                if ok {
                    for (full, fields) in to_register {
                        self.insert(
                            full,
                            GlobalKind::Ctor {
                                params: n_params,
                                fields,
                            },
                        );
                    }
                }
                Some(Decl::Data(DataDecl {
                    name: name(&id.name),
                    params: core_params,
                    sort,
                    ctors: core_ctors,
                    span,
                }))
            }
            ast::Decl::Fn {
                kind,
                name: id,
                params,
                ret,
                decreases,
                body,
                export,
                span,
            } => {
                let ok = self.decl_name_ok(&id);
                if ok {
                    self.insert(id.name.clone(), fn_kind(kind, count(params.len())));
                }
                let env = hoist::Env {
                    globals: self.globals,
                    vis: self.vis,
                };
                let reported = self.diags.len();
                let body = hoist::hoist_fn(
                    env,
                    kind,
                    &params,
                    &ret,
                    decreases.as_ref(),
                    body,
                    self.diags,
                );
                let n = params.len();
                let types = params.iter().enumerate().map(|(i, p)| (&p.ty, i));
                let measure = decreases.iter().map(|m| (m, n));
                let deep = self.too_deep(types.chain([(&ret, n), (&body, n)]).chain(measure));
                // `f.unfold` is declared after `f`'s body, which therefore cannot use it.
                let unfold = decreases.as_ref().filter(|_| ok).map(|m| m.span);
                if deep {
                    if let Some(at) = unfold {
                        self.declare_unfold(&id.name, count(n), at);
                    }
                    return None;
                }
                let core_params = self.params(&params);
                let ret = self.expr(&ret);
                let decreases = decreases.as_ref().map(|m| self.expr(m));
                let body = self.expr(&body);
                // A name reported there may have been moved to where it is unknown.
                let par: Vec<Span> =
                    self.diags[reported..].iter().filter(|d| d.code == codes::PAR_EARLIER_RESULT).map(|d| d.span).collect();
                self.diags.retain(|d| d.code != codes::UNKNOWN_NAME || !par.contains(&d.span));
                self.locals.clear();
                if let Some(at) = unfold {
                    self.declare_unfold(&id.name, count(n), at);
                }
                Some(Decl::Fn(FnDecl {
                    kind,
                    name: name(&id.name),
                    params: core_params,
                    ret,
                    body,
                    export,
                    decreases,
                    span,
                }))
            }
            ast::Decl::Extern {
                kind,
                name: id,
                params,
                ret,
                link,
                span,
            } => {
                let allowed = link != Link::Builtin || self.check_builtin_allowed(span);
                if self.decl_name_ok(&id) {
                    self.insert(id.name.clone(), fn_kind(kind, count(params.len())));
                }
                hoist::check_signature(
                    hoist::Env {
                        globals: self.globals,
                        vis: self.vis,
                    },
                    &params,
                    Some(&ret),
                    self.diags,
                );
                let n = params.len();
                let types = params.iter().enumerate().map(|(i, p)| (&p.ty, i));
                if !allowed || self.too_deep(types.chain([(&ret, n)])) {
                    return None;
                }
                let core_params = self.params(&params);
                let ret = self.expr(&ret);
                self.locals.clear();
                Some(Decl::Extern(ExternDecl {
                    kind,
                    name: name(&id.name),
                    params: core_params,
                    ret,
                    link,
                    span,
                }))
            }
            ast::Decl::TypeConst {
                name: id,
                params,
                sort,
                span,
            } => {
                let allowed = self.check_builtin_allowed(span);
                if self.decl_name_ok(&id) {
                    let n = count(params.len());
                    self.insert(id.name.clone(), GlobalKind::TypeConst { params: n });
                }
                hoist::check_signature(
                    hoist::Env {
                        globals: self.globals,
                        vis: self.vis,
                    },
                    &params,
                    None,
                    self.diags,
                );
                let types = params.iter().enumerate().map(|(i, p)| (&p.ty, i));
                if !allowed || self.too_deep(types) {
                    return None;
                }
                let core_params = self.params(&params);
                self.locals.clear();
                Some(Decl::TypeConst(TypeConstDecl {
                    name: name(&id.name),
                    params: core_params,
                    sort,
                    span,
                }))
            }
            ast::Decl::Axiom { name: id, ty, span } => {
                hoist::check_axiom(
                    hoist::Env {
                        globals: self.globals,
                        vis: self.vis,
                    },
                    &ty,
                    self.diags,
                );
                if self.too_deep([(&ty, 0)]) {
                    if self.decl_name_ok(&id) {
                        self.insert(id.name.clone(), GlobalKind::Const);
                    }
                    return None;
                }
                let core_ty = self.expr(&ty);
                if self.decl_name_ok(&id) {
                    self.insert(id.name.clone(), GlobalKind::Const);
                }
                Some(Decl::Axiom(AxiomDecl {
                    name: name(&id.name),
                    ty: core_ty,
                    span,
                }))
            }
        }
    }

    /// Declares `f.unfold` for the `decreases` function `f`, reporting a clash at the
    /// measure.
    fn declare_unfold(&mut self, f: &str, params: u32, measure: Span) {
        let unfold = unfold_name(f);
        if self.globals.is_taken(&unfold) {
            self.error(
                codes::DUPLICATE_DECL,
                measure,
                format!(
                    "duplicate declaration: expected `{unfold}`, which `decreases` declares for \
                     `{f}`, to be a new name, found it already declared"
                ),
            );
        } else {
            self.insert(unfold, GlobalKind::Fn { params });
        }
    }

    /// Resolves parameters in sequence, leaving their names pushed on `locals`.
    fn params(&mut self, params: &[SParam]) -> Vec<Param> {
        params
            .iter()
            .map(|p| {
                let ty = self.expr(&p.ty);
                self.locals.push(p.name.name.clone());
                Param {
                    mult: p.mult,
                    name: name(&p.name.name),
                    ty,
                    span: p.span,
                }
            })
            .collect()
    }

    // ---- names ----

    fn lookup(&self, n: &str) -> Option<u32> {
        self.locals.iter().rev().position(|l| l == n).map(count)
    }

    fn classify(&self, path: &str) -> Head {
        if path == "_" {
            return Head::Underscore;
        }
        if !path.contains('.') {
            if let Some(i) = self.lookup(path) {
                return Head::Local(i);
            }
        }
        match path {
            SPECIAL_EQ => return Head::Special(SPECIAL_EQ, 3),
            SPECIAL_REFL => return Head::Special(SPECIAL_REFL, 2),
            SPECIAL_EQ_ELIM => return Head::Special(SPECIAL_EQ_ELIM, 6),
            _ => {}
        }
        let found = self.globals.lookup(path, self.vis);
        if !matches!(found, Lookup::Found(_)) {
            if let Some(i) = path.split_once('.').and_then(|(x, _)| self.lookup(x)) {
                return Head::Field(i);
            }
        }
        match found {
            Lookup::Found(k) => Head::Global(k),
            Lookup::Hidden => Head::Hidden,
            Lookup::Missing => Head::Unknown,
        }
    }

    fn underscore_error(&mut self, span: Span) {
        self.error(
            codes::UNDERSCORE,
            span,
            "`_` cannot be referenced: expected a named variable, found `_`".to_string(),
        );
    }

    fn unknown_error(&mut self, path: &str, span: Span) {
        self.error(
            codes::UNKNOWN_NAME,
            span,
            format!("unknown name: expected a local variable or a global declared earlier, found `{path}`"),
        );
    }

    fn hidden_error(&mut self, path: &str, span: Span) {
        self.error(
            codes::NOT_VISIBLE,
            span,
            format!(
                "`{path}` is declared in a file that is not imported: expected a name from this \
                 file, an imported file or the standard library, found `{path}`"
            ),
        );
    }

    fn special_error(&mut self, form: &str, arity: usize, found: Option<usize>, span: Span) {
        let found = match found {
            None => "no argument list".to_string(),
            Some(1) => "1 argument".to_string(),
            Some(n) => format!("{n} arguments"),
        };
        self.error(
            codes::SPECIAL_ARITY,
            span,
            format!("special form `{form}` must be fully applied: expected exactly {arity} arguments, found {found}"),
        );
    }

    /// A name that is not the callee of a call.
    fn name_ref(&mut self, path: &str, span: Span) -> TermRef {
        match self.classify(path) {
            Head::Underscore => self.underscore_error(span),
            Head::Local(idx) => return Rc::new(Term::Var { idx, span }),
            Head::Field(idx) => return self.field_access(idx, path, span),
            Head::Special(form, arity) => self.special_error(form, arity, None, span),
            Head::Global(GlobalKind::Fn { params: 0 } | GlobalKind::Proc { params: 0 }) => self.error(
                codes::ZERO_PARAM_CALL,
                span,
                format!("`{path}` has no parameters: expected `{path}()`, found `{path}`"),
            ),
            Head::Global(GlobalKind::Proc { params }) => self.error(
                codes::PROC_ARITY,
                span,
                format!("proc `{path}` must be called: expected exactly {params} arguments, found no argument list"),
            ),
            Head::Global(_) => return global(path, span),
            Head::Hidden => self.hidden_error(path, span),
            Head::Unknown => self.unknown_error(path, span),
        }
        hole(span)
    }

    /// The field access `path`, whose first name is the local variable `idx`.
    fn field_access(&self, idx: u32, path: &str, span: Span) -> TermRef {
        let var = Rc::new(Term::Var { idx, span });
        path.split('.').skip(1).fold(var, |scrut, f| Rc::new(Term::Field { scrut, field: name(f), span }))
    }

    fn args(&mut self, args: &[Expr]) -> Vec<TermRef> {
        args.iter().map(|a| self.passed_proc(a).unwrap_or_else(|| self.expr(a))).collect()
    }

    /// The argument `e` when it is a proc that is passed on without being called: its name,
    /// or its name with only the first arguments, which the kernel requires to be ghost.
    fn passed_proc(&mut self, e: &Expr) -> Option<TermRef> {
        let (callee, given) = match &e.kind {
            ExprKind::Name(_) => (e, None),
            ExprKind::Call { callee, groups } if groups.len() == 1 => (&**callee, groups.first()),
            _ => return None,
        };
        let ExprKind::Name(path) = &callee.kind else { return None };
        let Head::Global(GlobalKind::Proc { params }) = self.classify(path) else { return None };
        if given.map_or(0, |g| g.args.len()) >= params as usize {
            return None;
        }
        let f = global(path, callee.span);
        let Some(g) = given else { return Some(f) };
        Some(self.args(&g.args).into_iter().fold(f, |f, x| app(f, x, g.span)))
    }

    fn apply(
        &mut self,
        mut head: TermRef,
        groups: &[ast::ArgGroup],
        ctor_hint: Option<&str>,
    ) -> TermRef {
        for g in groups {
            if g.args.is_empty() {
                let message = match ctor_hint {
                    Some(c) => format!(
                        "a constructor with no fields takes no parentheses: expected `{c}`, found `{c}()`"
                    ),
                    None => "empty argument list: expected at least one argument (`()` is only for a fn or proc \
                             with no parameters), found `()`"
                        .to_string(),
                };
                self.error(codes::EMPTY_ARGS, g.span, message);
                head = hole(g.span);
            }
            for arg in self.args(&g.args) {
                head = app(head, arg, g.span);
            }
        }
        head
    }

    fn call(&mut self, callee: &Expr, groups: &[ast::ArgGroup]) -> TermRef {
        let ExprKind::Name(path) = &callee.kind else {
            let head = self.expr(callee);
            return self.apply(head, groups, None);
        };
        let span = callee.span;
        let Some((g0, rest)) = groups.split_first() else {
            return self.name_ref(path, span);
        };
        match self.classify(path) {
            Head::Underscore => {
                self.underscore_error(span);
                self.args(&g0.args);
                self.apply(hole(span), rest, None)
            }
            Head::Local(idx) => self.apply(Rc::new(Term::Var { idx, span }), groups, None),
            Head::Field(idx) => self.apply(self.field_access(idx, path, span), groups, None),
            Head::Special(form, arity) => {
                let a = self.args(&g0.args);
                let head = if a.len() != arity {
                    self.special_error(form, arity, Some(a.len()), g0.span);
                    hole(g0.span)
                } else {
                    let s = g0.span;
                    let c = |i: usize| a[i].clone();
                    Rc::new(match form {
                        SPECIAL_EQ => Term::Eq {
                            ty: c(0),
                            lhs: c(1),
                            rhs: c(2),
                            span: s,
                        },
                        SPECIAL_REFL => Term::Refl {
                            ty: c(0),
                            val: c(1),
                            span: s,
                        },
                        _ => Term::EqElim {
                            ty: c(0),
                            lhs: c(1),
                            rhs: c(2),
                            motive: c(3),
                            proof: c(4),
                            base: c(5),
                            span: s,
                        },
                    })
                };
                self.apply(head, rest, None)
            }
            Head::Global(GlobalKind::Fn { params: 0 } | GlobalKind::Proc { params: 0 }) => {
                let head = if g0.args.is_empty() {
                    global(path, g0.span)
                } else {
                    let n = g0.args.len();
                    self.error(
                        codes::ZERO_PARAM_CALL,
                        g0.span,
                        format!(
                            "`{path}` has no parameters: expected `{path}()`, found {n} argument{}",
                            if n == 1 { "" } else { "s" }
                        ),
                    );
                    self.args(&g0.args);
                    hole(g0.span)
                };
                self.apply(head, rest, None)
            }
            Head::Global(GlobalKind::Proc { params }) => {
                let a = self.args(&g0.args);
                let head = if a.len() != params as usize {
                    self.error(
                        codes::PROC_ARITY,
                        g0.span,
                        format!(
                            "proc `{path}` must be called with all its arguments: expected exactly {params}, \
                             found {}",
                            a.len()
                        ),
                    );
                    hole(g0.span)
                } else {
                    a.into_iter()
                        .fold(global(path, span), |f, x| app(f, x, g0.span))
                };
                self.apply(head, rest, None)
            }
            Head::Global(kind) => {
                let hint = matches!(kind, GlobalKind::Ctor { .. }).then_some(path.as_str());
                self.apply(global(path, span), groups, hint)
            }
            head @ (Head::Hidden | Head::Unknown) => {
                if matches!(head, Head::Hidden) {
                    self.hidden_error(path, span);
                } else {
                    self.unknown_error(path, span);
                }
                for g in groups {
                    self.args(&g.args);
                }
                hole(span)
            }
        }
    }

    // ---- expressions ----

    fn expr(&mut self, e: &Expr) -> TermRef {
        let span = e.span;
        match &e.kind {
            ExprKind::Int(value) => Rc::new(Term::Int {
                value: *value,
                span,
            }),
            ExprKind::Bool(b) => global(if *b { BOOL_TRUE } else { BOOL_FALSE }, span),
            ExprKind::Hole => hole(span),
            ExprKind::Str(bytes) => Rc::new(Term::Str {
                bytes: bytes.clone(),
                span,
            }),
            ExprKind::Own => Rc::new(Term::Own { span }),
            ExprKind::Float(bits) => Rc::new(Term::Float { bits: *bits, span }),
            ExprKind::Auto => Rc::new(Term::Auto { span }),
            ExprKind::Loop { vars, ret, body } => self.loop_expr(vars, ret, body, span),
            ExprKind::Continue { args } => {
                let args = self.args(args);
                match self.loops.last() {
                    Some(Some(n)) if *n != args.len() => {
                        let n = *n;
                        self.error(
                            codes::CONTINUE_ARITY,
                            span,
                            format!(
                                "wrong number of arguments to `continue`: expected {n}, one per \
                                 variable of the innermost loop, found {}",
                                args.len()
                            ),
                        );
                    }
                    Some(Some(_)) => {}
                    _ => self.outside_loop("continue", span),
                }
                Rc::new(Term::Continue { args, span })
            }
            ExprKind::Break { value } => {
                let value = self.expr(value);
                if !matches!(self.loops.last(), Some(Some(_))) {
                    self.outside_loop("break", span);
                }
                Rc::new(Term::Break { value, span })
            }
            ExprKind::Type(level) => Rc::new(Term::Type {
                level: *level,
                span,
            }),
            ExprKind::Name(path) => self.name_ref(path, span),
            ExprKind::Call { callee, groups } => self.call(callee, groups),
            ExprKind::Field { scrut, field } => {
                let scrut = self.expr(scrut);
                Rc::new(Term::Field { scrut, field: name(&field.name), span })
            }
            ExprKind::Binary { ops, operands } => {
                let mut acc = self.expr(&operands[0]);
                for (i, (op, op_span)) in ops.iter().enumerate() {
                    let rhs = self.expr(&operands[i + 1]);
                    let s = operands[0].span.to(operands[i + 1].span);
                    let (f, a, b) = match op {
                        BinOp::Add => (I64_ADD, acc, rhs),
                        BinOp::Sub => (I64_SUB, acc, rhs),
                        BinOp::Mul => (I64_MUL, acc, rhs),
                        BinOp::Eq => (I64_EQ, acc, rhs),
                        BinOp::Lt => (I64_LT, acc, rhs),
                        BinOp::Le => (I64_LE, acc, rhs),
                        BinOp::Gt => (I64_LT, rhs, acc),
                        BinOp::Ge => (I64_LE, rhs, acc),
                        BinOp::AddF => (F64_ADD, acc, rhs),
                        BinOp::SubF => (F64_SUB, acc, rhs),
                        BinOp::MulF => (F64_MUL, acc, rhs),
                        BinOp::DivF => (F64_DIV, acc, rhs),
                        BinOp::EqF => (F64_EQ, acc, rhs),
                        BinOp::LtF => (F64_LT, acc, rhs),
                        BinOp::LeF => (F64_LE, acc, rhs),
                        BinOp::GtF => (F64_LT, rhs, acc),
                        BinOp::GeF => (F64_LE, rhs, acc),
                    };
                    acc = app(app(global(f, *op_span), a, s), b, s);
                }
                acc
            }
            ExprKind::Neg { op_span, operand } => {
                let x = self.expr(operand);
                let zero = Rc::new(Term::Int {
                    value: 0,
                    span: *op_span,
                });
                app(app(global(I64_SUB, *op_span), zero, span), x, span)
            }
            ExprKind::Pi { binder, dom, cod } => {
                let dom = self.expr(dom);
                let (m, n) = match binder {
                    Some((m, id)) => (*m, id.name.as_str()),
                    None => (Mult::Many, "_"),
                };
                self.locals.push(n.to_string());
                let cod = self.expr(cod);
                self.locals.pop();
                Rc::new(Term::Pi {
                    mult: m,
                    name: name(n),
                    dom,
                    cod,
                    span,
                })
            }
            ExprKind::Lam { params, body, .. } => {
                self.loops.push(None);
                let mark = self.locals.len();
                let doms: Vec<TermRef> = params
                    .iter()
                    .map(|p| {
                        let ty = self.expr(&p.ty);
                        self.locals.push(p.name.name.clone());
                        ty
                    })
                    .collect();
                let mut body = self.expr(body);
                self.locals.truncate(mark);
                self.loops.pop();
                for (i, (p, dom)) in params.iter().zip(doms).enumerate().rev() {
                    let s = if i == 0 {
                        span
                    } else {
                        Span::new(span.file, p.span.start, span.end)
                    };
                    body = Rc::new(Term::Lam {
                        mult: p.mult,
                        name: name(&p.name.name),
                        dom,
                        body,
                        span: s,
                    });
                }
                body
            }
            ExprKind::Block(b) => {
                let mark = self.locals.len();
                let mut parts = Vec::new();
                for s in &b.stmts {
                    match s {
                        Stmt::Let {
                            ghost,
                            name: id,
                            ty,
                            val,
                            span: s,
                        } => {
                            let ty = ty.as_ref().map(|t| self.expr(t));
                            let val = self.expr(val);
                            parts.push((mult(*ghost), id.name.as_str(), ty, val, *s, Run::Here));
                            self.locals.push(id.name.clone());
                        }
                        Stmt::Expr { expr, span: s } => {
                            let val = self.expr(expr);
                            parts.push((Mult::Many, "_", None, val, *s, Run::Here));
                            self.locals.push("_".to_string());
                        }
                        Stmt::Par { branches, .. } => {
                            for (i, b) in branches.iter().enumerate() {
                                let ty = b.ty.as_ref().map(|t| self.expr(t));
                                let val = self.expr(&b.val);
                                let run = if i + 1 < branches.len() { Run::WithNext } else { Run::Here };
                                parts.push((Mult::Many, b.name.name.as_str(), ty, val, b.span, run));
                                self.locals.push(b.name.name.clone());
                            }
                        }
                        Stmt::Spawn { call, span: s } => {
                            let val = self.expr(call);
                            parts.push((Mult::Many, "_", Some(global(UNIT, call.span)), val, *s, Run::Spawn));
                            self.locals.push("_".to_string());
                        }
                    }
                }
                let mut body = self.expr(&b.tail);
                self.locals.truncate(mark);
                for (m, n, ty, val, s, run) in parts.into_iter().rev() {
                    let s = Span::new(span.file, s.start, span.end);
                    body = Rc::new(Term::Let {
                        mult: m,
                        name: binder_name(n),
                        ty,
                        val,
                        body,
                        span: s,
                        run,
                    });
                }
                body
            }
            ExprKind::Match(m) => {
                let scrut = self.expr(&m.scrut);
                let motive = m.returns.as_ref().map(|r| {
                    let n = m.as_name.as_ref().map_or("_", |id| id.name.as_str());
                    self.locals.push(n.to_string());
                    let body = self.expr(r);
                    self.locals.pop();
                    Motive {
                        name: name(n),
                        body,
                    }
                });
                let arms = m
                    .arms
                    .iter()
                    .map(|arm| self.arm(arm, m.with_name.as_ref()))
                    .collect();
                Rc::new(Term::Match {
                    scrut,
                    scrut_ty: None,
                    eq_name: m.with_name.as_ref().map(|h| name(&h.name)),
                    motive,
                    arms,
                    borrow: false,
                    span,
                })
            }
            ExprKind::If {
                cond,
                with_name,
                then_,
                else_,
            } => {
                let scrut = self.expr(cond);
                let mut arms = Vec::new();
                for (ctor, body) in [("true", then_), ("false", else_)] {
                    let mark = self.locals.len();
                    self.locals.extend(with_name.iter().map(|h| h.name.clone()));
                    let b = self.expr(body);
                    self.locals.truncate(mark);
                    arms.push(Arm {
                        ctor: name(ctor),
                        binders: Vec::new(),
                        mults: Vec::new(),
                        body: b,
                        span: body.span,
                    });
                }
                Rc::new(Term::Match {
                    scrut,
                    scrut_ty: None,
                    eq_name: with_name.as_ref().map(|h| name(&h.name)),
                    motive: None,
                    arms,
                    borrow: false,
                    span,
                })
            }
        }
    }

    fn outside_loop(&mut self, form: &str, span: Span) {
        let found = if self.loops.is_empty() {
            "outside any loop"
        } else {
            "inside a lambda, which a loop cannot be left through"
        };
        self.error(
            codes::OUTSIDE_LOOP,
            span,
            format!(
                "`{form}` outside a loop: expected it in the body of a `loop`, found it {found}"
            ),
        );
    }

    /// `loop (vars) -> ret { body }`: each initial value and `ret` are in the scope outside
    /// the loop, each variable's type in scope of the earlier variables, and the body in
    /// scope of all of them.
    fn loop_expr(&mut self, vars: &[ast::LoopVar], ret: &Expr, body: &Expr, span: Span) -> TermRef {
        let inits: Vec<TermRef> = vars.iter().map(|v| self.expr(&v.init)).collect();
        let ret = self.expr(ret);
        let mark = self.locals.len();
        let mut core_vars = Vec::with_capacity(vars.len());
        for (v, init) in vars.iter().zip(inits) {
            let ty = self.expr(&v.ty);
            self.locals.push(v.name.name.clone());
            core_vars.push(LoopVar {
                mult: mult(v.ghost),
                name: name(&v.name.name),
                ty,
                init,
                span: v.span,
            });
        }
        self.loops.push(Some(vars.len()));
        let body = self.expr(body);
        self.loops.pop();
        self.locals.truncate(mark);
        Rc::new(Term::Loop {
            vars: core_vars,
            ret,
            body,
            span,
        })
    }

    fn arm(&mut self, arm: &SArm, with_name: Option<&ast::Ident>) -> Arm {
        if arm.ctor.name == "_" {
            self.error(
                codes::UNDERSCORE,
                arm.ctor.span,
                "invalid pattern: expected a constructor name (there are no wildcard patterns), found `_`".to_string(),
            );
        }
        let mut seen = HashSet::new();
        for b in arm.binders.iter().chain(with_name) {
            if b.name != "_" && !seen.insert(b.name.as_str()) {
                self.error(
                    codes::DUPLICATE_BINDER,
                    b.span,
                    format!(
                        "duplicate binder in match arm: expected distinct names, found `{}` twice",
                        b.name
                    ),
                );
            }
        }
        let mark = self.locals.len();
        self.locals
            .extend(arm.binders.iter().map(|b| b.name.clone()));
        self.locals.extend(with_name.map(|h| h.name.clone()));
        let body = self.expr(&arm.body);
        self.locals.truncate(mark);
        Arm {
            ctor: name(&arm.ctor.name),
            binders: arm.binders.iter().map(|b| name(&b.name)).collect(),
            mults: Vec::new(),
            body,
            span: arm.span,
        }
    }
}
