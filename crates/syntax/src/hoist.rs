//! Proc call and loop hoisting (`docs/LANGUAGE.md` sections 3.6 and 6.5), done on the
//! surface tree before name resolution. A `loop` is treated exactly like a proc call.
//!
//! A proc call nested inside an expression is moved into a fresh `let` placed just before
//! the enclosing sequence point: a block statement, a block's final expression, a `match`
//! arm body or an `if` branch. Calls are hoisted in evaluation order (arguments before the
//! call that uses them, left to right). A call that is already the whole value of a
//! non-ghost `let` (or of an expression statement, which is `let _ = e;`) or that is in
//! tail position of the proc body stays where it is. A block, `match` or `if` nested
//! inside a larger expression whose body performs a proc call is itself bound to a fresh
//! `let` at that point, so that its calls run in left-to-right order and a proc call's
//! arguments never contain a proc call (section 6.5); the calls inside it stay inside
//! their arm or branch.
//!
//! A loop's body is a sequence point of its own, like a proc body: nothing is ever hoisted
//! out of it. Its initial values are evaluated before the loop and are hoisted like the
//! arguments of a call. The arguments of `continue` and `break` are ordinary expressions,
//! so a proc call inside one is hoisted to just before the `continue` or `break`.
//!
//! Fresh binders are named `%t0`, `%t1`, ... (per declaration) in the surface tree: `%`
//! cannot occur in an identifier, so they never capture or shadow a user name. Core terms
//! carry the same names; printed, they are `t0`, `t1`, ... (`vow_core::shown::name`).
//!
//! Proc calls and loops in positions that must be pure are reported as `E1010` instead.
//!
//! `e?` ([`ExprKind::Try`]) is moved to the sequence point like a proc call, in the same order,
//! as `let %t = e?;`. When all of a sequence point is there, [`finish`] makes each of these a
//! match whose first arm has what follows (`vow_core::passing`). So what follows is left out when
//! `e` is no success, and a sequence point can have an `e?` only when that is the rest of the
//! function: in tail position. In a loop the way out is `break`, which leaves the function
//! when the value of the loop is that of the function, or has a `?` itself. Elsewhere it is `E1058`.

use crate::ast::*;
use crate::{codes, services, Globals, Vis};
use vow_core::builtins::{GlobalKind, PROC, SPECIAL_EQ, SPECIAL_EQ_ELIM, SPECIAL_REFL};
use vow_core::{passing, Diag, FnKind, Span};

/// What ends when an `e?` in a sequence point is no success.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Exit {
    /// The function.
    Function,
    /// The loop around it, and the function with it.
    Loop,
    /// Neither, because of this.
    None(NoRest),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NoRest {
    /// In a branch, an arm or a block whose value is used by what follows.
    Branch,
    /// In a later operand of `&&` or `||`.
    Operand,
    /// In a loop whose value is used by what follows.
    Loop,
    /// What it stands in does not run.
    NotRun(Ctx),
    /// In a `spawn`.
    Spawn,
}

impl NoRest {
    fn describe(self) -> (String, &'static str) {
        let (found, hint) = match self {
            NoRest::Branch => (
                "one in a branch or block whose value is used after it",
                "write the `?` after the whole `if`, `match` or block, whose branches then have the type of the value before the `?`",
            ),
            NoRest::Operand => ("one after `&&` or `||`", "write an `if` with the `?` after it, or a `let` with the `?` before"),
            NoRest::Loop => (
                "one in a loop whose value is used after it",
                "give the loop a result type that takes the failure, end it with `break` of a success, and write a `?` directly after its `}`",
            ),
            NoRest::NotRun(ctx) => return (format!("one in {}", ctx.describe()), "use `match` there"),
            NoRest::Spawn => ("one in a `spawn`, whose result goes nowhere", "let the proc that is started deal with the failure"),
        };
        (found.into(), hint)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ctx {
    Type,
    GhostLet,
    Lambda,
    FnBody,
    GhostArg,
    Measure,
    GhostLoopVar,
}

impl Ctx {
    fn describe(self) -> &'static str {
        match self {
            Ctx::Type => "a type",
            Ctx::GhostLet => "the value of a `ghost let`",
            Ctx::Lambda => "a lambda `fn(..) => ..` (write `proc(..) => ..`)",
            Ctx::FnBody => "the body of a `fn`",
            Ctx::GhostArg => "a ghost argument",
            Ctx::Measure => "a `decreases` measure",
            Ctx::GhostLoopVar => "the value of a ghost loop variable",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Pos {
    /// Tail position of the proc body: a proc call may stay.
    Tail,
    /// The whole value of a non-ghost `let`: a proc call may stay.
    LetValue,
    /// A sequence point that is not in tail position: a proc call is hoisted.
    Seq,
    /// Nested inside a larger expression: a proc call is hoisted, and so is a block,
    /// `match` or `if` that performs a proc call, so that it runs in left-to-right order
    /// and never ends up inside the arguments of another proc call.
    Inner,
}

impl Pos {
    fn keeps_proc_call(self) -> bool {
        matches!(self, Pos::Tail | Pos::LetValue)
    }
}

#[derive(Clone, Copy)]
enum Special {
    Eq,
    Refl,
    EqElim,
}

struct Hoister<'a> {
    globals: &'a Globals,
    vis: Vis<'a>,
    /// For each enclosing loop whose body is being hoisted, innermost last, whether each
    /// of its variables is ghost: the matching `continue` argument is then ghost too.
    loops: Vec<Vec<bool>>,
    /// Local binder names in scope, to tell a local from a global of the same name, each
    /// with whether it was declared with a `proc` type: calling it is then a proc call.
    scope: Vec<(String, bool)>,
    next: u32,
    /// What an `e?` in tail position of the innermost function or loop leaves.
    tail_exit: Exit,
    /// What an `e?` in the current sequence point leaves.
    exit: Exit,
    /// Whether `forbid` has met an `e?` that may stand there.
    tried: bool,
    /// The number of proc calls seen so far, to tell whether a block, `match` or `if`
    /// performs one.
    effects: u32,
    diags: &'a mut Vec<Diag>,
}

/// The globals as seen from the file being parsed.
#[derive(Clone, Copy)]
pub struct Env<'a> {
    pub globals: &'a Globals,
    pub vis: Vis<'a>,
}

impl<'a> Hoister<'a> {
    fn new(env: Env<'a>, diags: &'a mut Vec<Diag>) -> Hoister<'a> {
        Hoister {
            globals: env.globals,
            vis: env.vis,
            loops: Vec::new(),
            scope: Vec::new(),
            next: 0,
            tail_exit: Exit::Function,
            exit: Exit::Function,
            tried: false,
            effects: 0,
            diags,
        }
    }
}

/// Whether a type is written as `proc(..) -> ..`.
fn is_proc_type(ty: &Expr) -> bool {
    let mut ty = ty;
    while let ExprKind::Pi { cod, .. } = &ty.kind {
        ty = cod;
    }
    matches!(&ty.kind, ExprKind::Call { callee, .. } if matches!(&callee.kind, ExprKind::Name(n) if n == PROC))
}

/// Checks a data declaration: parameter and field types must not call a proc.
pub fn check_data(env: Env, params: &[Param], ctors: &[Ctor], diags: &mut Vec<Diag>) {
    let mut h = Hoister::new(env, diags);
    h.params(params);
    for c in ctors {
        let mark = h.scope.len();
        h.params(&c.fields);
        h.scope.truncate(mark);
    }
}

/// Checks an axiom's type.
pub fn check_axiom(env: Env, ty: &Expr, diags: &mut Vec<Diag>) {
    Hoister::new(env, diags).forbid(ty, Ctx::Type);
}

/// Checks a body-less signature: a `builtin` or `extern` function (with `ret`) or a
/// `builtin type` (without).
pub fn check_signature(env: Env, params: &[Param], ret: Option<&Expr>, diags: &mut Vec<Diag>) {
    let mut h = Hoister::new(env, diags);
    h.params(params);
    if let Some(ret) = ret {
        h.forbid(ret, Ctx::Type);
    }
}

/// Checks a `fn` or `proc` and returns its body with proc calls and loops hoisted.
pub fn hoist_fn(
    env: Env,
    kind: FnKind,
    params: &[Param],
    ret: &Expr,
    decreases: Option<&Expr>,
    body: Expr,
    diags: &mut Vec<Diag>,
) -> Expr {
    let mut h = Hoister::new(env, diags);
    h.params(params);
    h.forbid(ret, Ctx::Type);
    if let Some(m) = decreases {
        h.forbid(m, Ctx::Measure);
    }
    match kind {
        FnKind::Total => {
            let errors = h.diags.len();
            h.forbid(&body, Ctx::FnBody);
            // Nothing else is moved in it.
            if h.tried && h.diags.len() == errors {
                h.seq_point(body, true)
            } else {
                body
            }
        }
        FnKind::Proc => h.seq_point(body, true),
    }
}

impl<'a> Hoister<'a> {
    fn params(&mut self, params: &[Param]) {
        for p in params {
            self.forbid(&p.ty, Ctx::Type);
            self.bind(&p.name, Some(&p.ty));
        }
    }

    fn bind(&mut self, name: &Ident, ty: Option<&Expr>) {
        self.scope.push((name.name.clone(), ty.is_some_and(is_proc_type)));
    }

    /// Whether the variable `name` was declared with a `proc` type.
    fn is_proc_variable(&self, name: &str) -> bool {
        self.scope.iter().rev().find(|(m, _)| m == name).is_some_and(|(_, p)| *p)
    }

    /// Binds other names for variables, each with the variable that it means.
    fn bind_aliases(&mut self, names: &[(Ident, String)]) {
        let new: Vec<_> = names.iter().map(|(id, of)| (id.name.clone(), self.is_proc_variable(of))).collect();
        self.scope.extend(new);
    }

    /// Binds the name of a `let`. Without a type it has a proc type when it is another name
    /// for a variable that does.
    fn bind_let(&mut self, name: &Ident, ty: Option<&Expr>, val: &Expr) {
        let alias = matches!((ty, &val.kind), (None, ExprKind::Name(n)) if self.is_proc_variable(n));
        self.scope.push((name.name.clone(), alias || ty.is_some_and(is_proc_type)));
    }

    fn is_local(&self, name: &str) -> bool {
        self.scope.iter().any(|(n, _)| n == name)
    }

    /// The name of the proc that `callee` refers to, if it is one.
    fn proc_name<'e>(&self, callee: &'e Expr) -> Option<&'e str> {
        let ExprKind::Name(path) = &callee.kind else {
            return None;
        };
        if let Some((_, proc_type)) = self.scope.iter().rev().find(|(n, _)| n == path) {
            return proc_type.then_some(path);
        }
        match self.globals.visible_kind(path, self.vis) {
            Some(GlobalKind::Proc { .. }) => Some(path),
            _ => None,
        }
    }

    fn special(&self, callee: &Expr) -> Option<Special> {
        let ExprKind::Name(path) = &callee.kind else {
            return None;
        };
        match path.strip_prefix("%.").unwrap_or(path) {
            SPECIAL_EQ_ELIM => Some(Special::EqElim),
            SPECIAL_EQ if !self.is_local(path) => Some(Special::Eq),
            SPECIAL_REFL if !self.is_local(path) => Some(Special::Refl),
            _ => None,
        }
    }

    /// Reports a branch of a `par let` that mentions the result of an earlier one.
    fn par_names(&mut self, branches: &[Branch]) {
        let global = |path: &str| self.globals.visible_kind(path, self.vis).is_some();
        for (i, b) in branches.iter().enumerate() {
            let earlier: Vec<&str> = branches[..i].iter().map(|b| b.name.name.as_str()).filter(|n| *n != "_").collect();
            if let Some((name, span)) = b.ty.iter().chain([&b.val]).find_map(|e| crate::par::mention(e, &earlier, &global)) {
                let shown = &b.name.name;
                self.diags.push(
                    Diag::new(
                        codes::PAR_EARLIER_RESULT,
                        span,
                        format!(
                            "a branch of a `par let` uses an earlier result: expected `{shown}` not to depend on \
                             the branches before it, found `{name}`"
                        ),
                    )
                    .note("hint: the branches run at the same time; compute it with a `let` before or after the `par let`"),
                );
            }
        }
    }

    /// Reports that an `e?`, whose `?` is `at`, has no rest of the function to leave out.
    fn no_rest(&mut self, why: NoRest, at: Span) {
        let (found, hint) = why.describe();
        let message = format!("`?` leaves the function: expected one that only the rest of the function follows, found {found}");
        self.diags.push(Diag::new(codes::TRY_NO_REST, at, message).note(format!("hint: {hint}")));
    }

    /// Reports every proc call in `e`, which must be pure because of `ctx`, and every `e?` where
    /// nothing runs.
    fn forbid(&mut self, e: &Expr, ctx: Ctx) {
        match &e.kind {
            ExprKind::Try { value, at } => {
                self.forbid(value, ctx);
                match ctx {
                    Ctx::FnBody | Ctx::Lambda => self.tried = true,
                    _ => self.no_rest(NoRest::NotRun(ctx), *at),
                }
            }
            ExprKind::Call { callee, groups } => {
                if let (Some(name), Some(g)) = (self.proc_name(callee), groups.first()) {
                    self.diags.push(Diag::new(
                        codes::PROC_CALL_FORBIDDEN,
                        g.span,
                        format!(
                            "proc call not allowed in {}: expected a pure expression, found a call \
                             to proc `{}`",
                            ctx.describe(),
                            services::shown(name)
                        ),
                    ));
                }
                self.forbid(callee, ctx);
                for g in groups {
                    for a in &g.args {
                        self.forbid(a, ctx);
                    }
                }
            }
            ExprKind::Binary { operands, .. } => {
                for o in operands {
                    self.forbid(o, ctx);
                }
            }
            ExprKind::Logic { operands, .. } => {
                for o in operands {
                    self.forbid(o, ctx);
                }
            }
            ExprKind::Neg { operand, .. } | ExprKind::Not { operand, .. } => self.forbid(operand, ctx),
            ExprKind::Rename { names, body } => {
                let mark = self.scope.len();
                self.bind_aliases(names);
                self.forbid(body, ctx);
                self.scope.truncate(mark);
            }
            // `services` has replaced it.
            ExprKind::Provide(_) => {}
            ExprKind::Pi { binder, dom, cod } => {
                self.forbid(dom, ctx);
                let name = binder.as_ref().map_or("_", |(_, id)| id.name.as_str());
                self.scope.push((name.to_string(), is_proc_type(dom)));
                self.forbid(cod, ctx);
                self.scope.pop();
            }
            ExprKind::Lam { params, body, .. } => {
                let mark = self.scope.len();
                for p in params {
                    self.forbid(&p.ty, ctx);
                    self.bind(&p.name, Some(&p.ty));
                }
                self.forbid(body, ctx);
                self.scope.truncate(mark);
            }
            ExprKind::Block(b) => {
                let mark = self.scope.len();
                for s in &b.stmts {
                    match s {
                        Stmt::Let { name, ty, val, .. } => {
                            if let Some(ty) = ty {
                                self.forbid(ty, ctx);
                            }
                            self.forbid(val, ctx);
                            self.bind_let(name, ty.as_ref(), val);
                        }
                        Stmt::Expr { expr, .. } | Stmt::Spawn { call: expr, .. } => self.forbid(expr, ctx),
                        Stmt::Par { branches, .. } => {
                            self.par_names(branches);
                            for b in branches {
                                b.ty.iter().chain([&b.val]).for_each(|e| self.forbid(e, ctx));
                            }
                            for b in branches {
                                self.bind_let(&b.name, b.ty.as_ref(), &b.val);
                            }
                        }
                    }
                }
                self.forbid(&b.tail, ctx);
                self.scope.truncate(mark);
            }
            ExprKind::Match(m) => {
                self.forbid(&m.scrut, ctx);
                if let Some(r) = &m.returns {
                    let name = m.as_name.as_ref().map_or("_", |id| id.name.as_str());
                    self.scope.push((name.to_string(), false));
                    self.forbid(r, ctx);
                    self.scope.pop();
                }
                for arm in &m.arms {
                    let mark = self.scope.len();
                    self.scope
                        .extend(arm.binders.iter().map(|b| (b.name.clone(), false)));
                    self.scope
                        .extend(m.with_name.iter().map(|h| (h.name.clone(), false)));
                    self.forbid(&arm.body, ctx);
                    self.scope.truncate(mark);
                }
            }
            ExprKind::If {
                cond,
                with_name,
                then_,
                else_,
            } => {
                self.forbid(cond, ctx);
                let mark = self.scope.len();
                self.scope.extend(with_name.iter().map(|h| (h.name.clone(), false)));
                self.forbid(then_, ctx);
                self.forbid(else_, ctx);
                self.scope.truncate(mark);
            }
            ExprKind::Loop { vars, ret, body } => {
                // The keyword `loop`.
                let kw = Span::new(
                    e.span.file,
                    e.span.start,
                    e.span.start.saturating_add(4).min(e.span.end),
                );
                self.diags.push(Diag::new(
                    codes::PROC_CALL_FORBIDDEN,
                    kw,
                    format!(
                        "loop not allowed in {}: expected a pure expression, found a `loop`",
                        ctx.describe()
                    ),
                ));
                for v in vars {
                    self.forbid(&v.init, ctx);
                }
                self.forbid(ret, ctx);
                let mark = self.scope.len();
                for v in vars {
                    self.forbid(&v.ty, ctx);
                    self.bind(&v.name, Some(&v.ty));
                }
                self.forbid(body, ctx);
                self.scope.truncate(mark);
            }
            ExprKind::Continue { args } => {
                for a in args {
                    self.forbid(a, ctx);
                }
            }
            ExprKind::Break { value } => self.forbid(value, ctx),
            ExprKind::Field { scrut, .. } => self.forbid(scrut, ctx),
            ExprKind::Condition(e) | ExprKind::Holds(e) => self.forbid(e, ctx),
            ExprKind::At { base, index } => {
                self.forbid(base, ctx);
                self.forbid(index, ctx);
            }
            ExprKind::Text(parts) => {
                for p in parts {
                    self.forbid(p, ctx);
                }
            }
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Name(_)
            | ExprKind::Type(_)
            | ExprKind::Hole
            | ExprKind::Str(_)
            | ExprKind::Own
            | ExprKind::Auto
            | ExprKind::LeftOut
            | ExprKind::Global(_)
            | ExprKind::Float(_) => {}
        }
    }

    /// Rewrites an expression that sits at a sequence point. Hoisted lets stay inside it.
    fn seq_point(&mut self, e: Expr, tail: bool) -> Expr {
        let exit = if tail { self.tail_exit } else { Exit::None(NoRest::Branch) };
        self.seq_point_with(e, tail, exit)
    }

    fn seq_point_with(&mut self, e: Expr, tail: bool, exit: Exit) -> Expr {
        let outer = std::mem::replace(&mut self.exit, exit);
        let mut out = Vec::new();
        let span = e.span;
        let e = self.expr(e, &mut out, if tail { Pos::Tail } else { Pos::Seq });
        self.exit = outer;
        let b = finish(out, e, exit);
        if b.stmts.is_empty() {
            *b.tail
        } else {
            Expr { kind: ExprKind::Block(b), span }
        }
    }

    /// The body of a function of its own.
    fn function(&mut self, body: Expr) -> Expr {
        let loops = std::mem::take(&mut self.loops);
        let effects = self.effects;
        let outer = std::mem::replace(&mut self.tail_exit, Exit::Function);
        let body = self.seq_point(body, true);
        self.tail_exit = outer;
        self.effects = effects;
        self.loops = loops;
        body
    }

    fn block(&mut self, b: Block, tail: bool) -> Block {
        let exit = if tail { self.tail_exit } else { Exit::None(NoRest::Branch) };
        let outer = std::mem::replace(&mut self.exit, exit);
        let mark = self.scope.len();
        let mut out = Vec::new();
        for s in b.stmts {
            match s {
                Stmt::Let {
                    ghost,
                    name,
                    ty,
                    val,
                    span,
                } => {
                    if let Some(ty) = &ty {
                        self.forbid(ty, Ctx::Type);
                    }
                    if let (None, ExprKind::Lam { is_proc: true, .. }) = (&ty, &val.kind) {
                        self.diags.push(Diag::new(
                            codes::PROC_WITHOUT_TYPE,
                            val.span,
                            format!(
                                "the result type of this `proc(..) => ..` is not known: expected `let {}: proc(..) -> R = ..`, \
                                 found a `let` without a type",
                                name.name
                            ),
                        ));
                    }
                    let val = if ghost {
                        self.forbid(&val, Ctx::GhostLet);
                        val
                    } else if let ExprKind::Try { value, at } = val.kind {
                        let value = self.tried_value(*value, &mut out);
                        self.pass_on(name, ty, value, at, span, &mut out);
                        continue;
                    } else {
                        self.expr(val, &mut out, Pos::LetValue)
                    };
                    self.bind_let(&name, ty.as_ref(), &val);
                    out.push(Stmt::Let {
                        ghost,
                        name,
                        ty,
                        val,
                        span,
                    });
                }
                Stmt::Expr { expr, span } => {
                    let expr = self.expr(expr, &mut out, Pos::LetValue);
                    out.push(Stmt::Expr { expr, span });
                }
                // What is hoisted out of the arguments of any branch runs before all of them.
                // A `?` after the call of a branch comes when all of them have ended.
                Stmt::Par { mut branches, span } => {
                    self.par_names(&branches);
                    let mut passed = Vec::new();
                    for b in &mut branches {
                        if let Some(ty) = &b.ty {
                            self.forbid(ty, Ctx::Type);
                        }
                        let hole = Expr { kind: ExprKind::Hole, span: b.val.span };
                        let mut val = std::mem::replace(&mut b.val, hole);
                        if let ExprKind::Try { value, at } = val.kind {
                            val = *value;
                            let result = Ident { name: self.fresh(), span: val.span };
                            let name = std::mem::replace(&mut b.name, result.clone());
                            let of = Expr { kind: ExprKind::Name(result.name), span: val.span };
                            passed.push((name, b.ty.take(), of, at, b.span));
                        }
                        b.val = self.expr(val, &mut out, Pos::LetValue);
                    }
                    for b in &branches {
                        self.bind_let(&b.name, b.ty.as_ref(), &b.val);
                    }
                    out.push(Stmt::Par { branches, span });
                    for (name, ty, of, at, span) in passed {
                        self.pass_on(name, ty, of, at, span, &mut out);
                    }
                }
                Stmt::Spawn { call, span } => {
                    let call = match call.kind {
                        ExprKind::Try { value, at } => {
                            self.no_rest(NoRest::Spawn, at);
                            *value
                        }
                        _ => call,
                    };
                    let call = self.expr(call, &mut out, Pos::LetValue);
                    out.push(Stmt::Spawn { call, span });
                }
            }
        }
        let tail_expr = self.expr(*b.tail, &mut out, if tail { Pos::Tail } else { Pos::Seq });
        self.scope.truncate(mark);
        self.exit = outer;
        finish(out, tail_expr, exit)
    }

    /// The value before a `?`. A loop there may be left with it.
    fn tried_value(&mut self, value: Expr, out: &mut Vec<Stmt>) -> Expr {
        let span = value.span;
        match value.kind {
            ExprKind::Loop { vars, ret, body } => {
                let exit = if let Exit::None(_) = self.exit { self.exit } else { Exit::Loop };
                self.loop_expr(vars, *ret, *body, span, out, Pos::Inner, exit)
            }
            _ => self.expr(value, out, Pos::Inner),
        }
    }

    /// `let name: ty = value?;`, where `value` calls no proc any more. `at` is the `?`.
    fn pass_on(&mut self, name: Ident, ty: Option<Expr>, value: Expr, at: Span, span: Span, out: &mut Vec<Stmt>) {
        if let Exit::None(why) = self.exit {
            self.no_rest(why, at);
        }
        let val = Expr { span: value.span.to(at), kind: ExprKind::Try { value: Box::new(value), at } };
        let bind = |name: Ident, ty, val| Stmt::Let { ghost: false, name, ty, val, span };
        // The variable of a pattern has no type of its own.
        if ty.is_some() {
            let result = Ident { name: self.fresh(), span: val.span };
            let of = Expr { kind: ExprKind::Name(result.name.clone()), span: val.span };
            self.scope.push((result.name.clone(), false));
            out.push(bind(result, None, val));
            self.bind_let(&name, ty.as_ref(), &of);
            out.push(bind(name, ty, of));
        } else {
            self.scope.push((name.name.clone(), false));
            out.push(bind(name, None, val));
        }
    }

    fn expr(&mut self, e: Expr, out: &mut Vec<Stmt>, pos: Pos) -> Expr {
        let span = e.span;
        let kind = match e.kind {
            ExprKind::Call { callee, groups } => return self.call(*callee, groups, span, out, pos),
            ExprKind::Binary { ops, operands } => ExprKind::Binary {
                ops,
                operands: operands
                    .into_iter()
                    .map(|o| self.expr(o, out, Pos::Inner))
                    .collect(),
            },
            ExprKind::Neg { op_span, operand } => ExprKind::Neg {
                op_span,
                operand: Box::new(self.expr(*operand, out, Pos::Inner)),
            },
            ExprKind::Not { op_span, operand } => ExprKind::Not {
                op_span,
                operand: Box::new(self.expr(*operand, out, Pos::Inner)),
            },
            ExprKind::Logic { and, ops, operands } => return self.logic(and, ops, operands, span, out),
            ExprKind::Try { value, at } => {
                let value = self.tried_value(*value, out);
                let result = Ident { name: self.fresh(), span };
                let of = Expr { kind: ExprKind::Name(result.name.clone()), span };
                self.pass_on(result, None, value, at, span, out);
                return of;
            }
            // Only ever the body of an arm, a branch or a lambda, so nothing is moved out of it.
            ExprKind::Rename { names, body } => {
                let mark = self.scope.len();
                self.bind_aliases(&names);
                let body = Box::new(self.seq_point(*body, pos == Pos::Tail));
                self.scope.truncate(mark);
                ExprKind::Rename { names, body }
            }
            kind @ ExprKind::Pi { .. } => {
                let e = Expr { kind, span };
                self.forbid(&e, Ctx::Type);
                return e;
            }
            ExprKind::Lam { params, body, is_proc: true } => {
                // The body is one of a proc. It does not run here.
                let mark = self.scope.len();
                for p in &params {
                    self.forbid(&p.ty, Ctx::Type);
                    self.bind(&p.name, Some(&p.ty));
                }
                let body = Box::new(self.function(*body));
                self.scope.truncate(mark);
                ExprKind::Lam { params, body, is_proc: true }
            }
            kind @ ExprKind::Lam { .. } => {
                let e = Expr { kind, span };
                let (outer, errors) = (std::mem::take(&mut self.tried), self.diags.len());
                self.forbid(&e, Ctx::Lambda);
                let tried = std::mem::replace(&mut self.tried, outer);
                match e.kind {
                    ExprKind::Lam { params, body, is_proc } if tried && self.diags.len() == errors => {
                        let mark = self.scope.len();
                        params.iter().for_each(|p| self.bind(&p.name, Some(&p.ty)));
                        let body = Box::new(self.function(*body));
                        self.scope.truncate(mark);
                        ExprKind::Lam { params, body, is_proc }
                    }
                    _ => return e,
                }
            }
            ExprKind::Block(b) => {
                let before = self.effects;
                let kind = ExprKind::Block(self.block(b, pos == Pos::Tail));
                return self.finish_container(kind, span, before, out, pos);
            }
            ExprKind::Match(m) => {
                let Match {
                    scrut,
                    as_name,
                    with_name,
                    returns,
                    arms,
                } = *m;
                let scrut = self.expr(scrut, out, Pos::Inner);
                if let Some(r) = &returns {
                    let name = as_name.as_ref().map_or("_", |id| id.name.as_str());
                    self.scope.push((name.to_string(), false));
                    self.forbid(r, Ctx::Type);
                    self.scope.pop();
                }
                let before = self.effects;
                let arms = arms
                    .into_iter()
                    .map(|arm| {
                        let mark = self.scope.len();
                        self.scope
                            .extend(arm.binders.iter().map(|b| (b.name.clone(), false)));
                        self.scope.extend(with_name.iter().map(|h| (h.name.clone(), false)));
                        let body = self.seq_point(arm.body, pos == Pos::Tail);
                        self.scope.truncate(mark);
                        Arm { body, ..arm }
                    })
                    .collect();
                let kind = ExprKind::Match(Box::new(Match {
                    scrut,
                    as_name,
                    with_name,
                    returns,
                    arms,
                }));
                return self.finish_container(kind, span, before, out, pos);
            }
            ExprKind::If {
                cond,
                with_name,
                then_,
                else_,
            } => {
                let cond = self.expr(*cond, out, Pos::Inner);
                let before = self.effects;
                let mark = self.scope.len();
                self.scope.extend(with_name.iter().map(|h| (h.name.clone(), false)));
                let then_ = self.seq_point(*then_, pos == Pos::Tail);
                let else_ = self.seq_point(*else_, pos == Pos::Tail);
                self.scope.truncate(mark);
                let kind = ExprKind::If {
                    cond: Box::new(cond),
                    with_name,
                    then_: Box::new(then_),
                    else_: Box::new(else_),
                };
                return self.finish_container(kind, span, before, out, pos);
            }
            ExprKind::Loop { vars, ret, body } => {
                let exit = match self.tail_exit {
                    Exit::Function if pos == Pos::Tail => Exit::Loop,
                    _ => Exit::None(NoRest::Loop),
                };
                return self.loop_expr(vars, *ret, *body, span, out, pos, exit)
            }
            ExprKind::Continue { args } => {
                let ghosts = self.loops.last().cloned().unwrap_or_default();
                let args = args
                    .into_iter()
                    .enumerate()
                    .map(|(i, a)| {
                        if ghosts.get(i) == Some(&true) {
                            self.forbid(&a, Ctx::GhostArg);
                            a
                        } else {
                            self.expr(a, out, Pos::Inner)
                        }
                    })
                    .collect();
                ExprKind::Continue { args }
            }
            ExprKind::Break { value } => ExprKind::Break {
                value: Box::new(self.expr(*value, out, Pos::Inner)),
            },
            ExprKind::Field { scrut, field } => ExprKind::Field {
                scrut: Box::new(self.expr(*scrut, out, Pos::Inner)),
                field,
            },
            ExprKind::At { base, index } => ExprKind::At {
                base: Box::new(self.expr(*base, out, Pos::Inner)),
                index: Box::new(self.expr(*index, out, Pos::Inner)),
            },
            ExprKind::Text(parts) => ExprKind::Text(parts.into_iter().map(|p| self.expr(p, out, Pos::Inner)).collect()),
            kind @ (ExprKind::Condition(_) | ExprKind::Holds(_)) => {
                let e = Expr { kind, span };
                self.forbid(&e, Ctx::Type);
                return e;
            }
            kind => kind,
        };
        Expr { kind, span }
    }

    /// `a && b` or `a || b`. The first operand always runs, so what it calls is hoisted like
    /// the calls of any operand. A later one runs only when those before it leave the value
    /// open: when `b` calls a proc, `a && b` becomes
    ///
    /// ```text
    /// let ta = a; let tb = if ta { b } else { false }; ta && tb
    /// ```
    ///
    /// (for `||`, `if ta { true } else { b }` and `ta || tb`), the calls of `b` inside its
    /// branch. `a` is evaluated once and stays in the value, so that a hypothesis about the
    /// whole still says what `a` was: `tb` alone would not, as its value is a proc's result.
    fn logic(&mut self, and: bool, ops: Vec<Span>, operands: Vec<Expr>, span: Span, out: &mut Vec<Stmt>) -> Expr {
        let join = |mut parts: Vec<Expr>, ops: Vec<Span>| match (parts.len(), parts.pop()) {
            (1, Some(only)) => only,
            (_, last) => {
                parts.extend(last);
                let span = parts.first().map_or(span, |f| f.span).to(parts.last().map_or(span, |l| l.span));
                Expr { kind: ExprKind::Logic { and, ops, operands: parts }, span }
            }
        };
        let (mut done, mut done_ops): (Vec<Expr>, Vec<Span>) = (Vec::new(), Vec::new());
        let mut ops = ops.into_iter();
        for operand in operands {
            let at = operand.span;
            if done.is_empty() {
                done.push(self.expr(operand, out, Pos::Inner));
                continue;
            }
            let before = self.effects;
            let operand = self.seq_point_with(operand, false, Exit::None(NoRest::Operand));
            let operand = if self.effects == before {
                operand
            } else {
                let decided = join(std::mem::take(&mut done), std::mem::take(&mut done_ops));
                let decided_at = decided.span;
                let known = self.bind_fresh(decided, decided_at, out);
                let constant = Expr { kind: ExprKind::Bool(!and), span: at };
                let (then_, else_) = if and { (operand, constant) } else { (constant, operand) };
                let kind = ExprKind::If {
                    cond: Box::new(known.clone()),
                    with_name: None,
                    then_: Box::new(then_),
                    else_: Box::new(else_),
                };
                done.push(known);
                self.bind_fresh(Expr { kind, span: at }, at, out)
            };
            done.push(operand);
            done_ops.extend(ops.next());
        }
        Expr { span, ..join(done, done_ops) }
    }

    /// A loop runs like a proc call: it stays as the whole value of a non-ghost `let` or in
    /// tail position and is hoisted everywhere else. Its runtime initial values are
    /// evaluated first, left to right, at the enclosing sequence point; its body is a
    /// sequence point of its own, and `exit` what an `e?` in it leaves.
    #[allow(clippy::too_many_arguments)]
    fn loop_expr(
        &mut self,
        vars: Vec<LoopVar>,
        ret: Expr,
        body: Expr,
        span: Span,
        out: &mut Vec<Stmt>,
        pos: Pos,
        exit: Exit,
    ) -> Expr {
        let vars: Vec<LoopVar> = vars
            .into_iter()
            .map(|v| {
                let init = if v.ghost {
                    self.forbid(&v.init, Ctx::GhostLoopVar);
                    v.init
                } else {
                    self.expr(v.init, out, Pos::Inner)
                };
                LoopVar { init, ..v }
            })
            .collect();
        self.forbid(&ret, Ctx::Type);
        let mark = self.scope.len();
        for v in &vars {
            self.forbid(&v.ty, Ctx::Type);
            self.bind(&v.name, Some(&v.ty));
        }
        self.loops.push(vars.iter().map(|v| v.ghost).collect());
        let outer = std::mem::replace(&mut self.tail_exit, exit);
        let body = self.seq_point(body, true);
        self.tail_exit = outer;
        self.loops.pop();
        self.scope.truncate(mark);
        self.effects += 1;
        let e = Expr {
            kind: ExprKind::Loop {
                vars,
                ret: Box::new(ret),
                body: Box::new(body),
            },
            span,
        };
        if pos.keeps_proc_call() {
            e
        } else {
            self.bind_fresh(e, span, out)
        }
    }

    /// A name that [`is_fresh`].
    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("%t{}", self.next - 1)
    }

    /// Binds `val` to a fresh name with a `let` pushed to `out`, and returns the name.
    fn bind_fresh(&mut self, val: Expr, span: Span, out: &mut Vec<Stmt>) -> Expr {
        let name = self.fresh();
        out.push(Stmt::Let {
            ghost: false,
            name: Ident {
                name: name.clone(),
                span,
            },
            ty: None,
            val,
            span,
        });
        Expr {
            kind: ExprKind::Name(name),
            span,
        }
    }

    /// A block, `match` or `if` nested in a larger expression is hoisted as a whole when
    /// its body performs a proc call. The calls inside stay inside their arm or branch.
    fn finish_container(
        &mut self,
        kind: ExprKind,
        span: Span,
        effects_before: u32,
        out: &mut Vec<Stmt>,
        pos: Pos,
    ) -> Expr {
        let e = Expr { kind, span };
        if pos == Pos::Inner && self.effects > effects_before {
            self.bind_fresh(e, span, out)
        } else {
            e
        }
    }

    /// The kind of the global that `callee` names, unless a local shadows it.
    fn global_kind(&self, callee: &Expr) -> Option<GlobalKind> {
        let ExprKind::Name(path) = &callee.kind else {
            return None;
        };
        if !path.contains('.') && self.is_local(path) {
            return None;
        }
        self.globals.visible_kind(path, self.vis)
    }

    fn call(
        &mut self,
        callee: Expr,
        groups: Vec<ArgGroup>,
        span: Span,
        out: &mut Vec<Stmt>,
        pos: Pos,
    ) -> Expr {
        if let Some(special) = self.special(&callee) {
            let groups = groups
                .into_iter()
                .enumerate()
                .map(|(gi, g)| {
                    let args = g
                        .args
                        .into_iter()
                        .enumerate()
                        .map(|(ai, a)| {
                            let ghost = gi == 0
                                && match special {
                                    Special::Eq => true,
                                    Special::Refl => true,
                                    Special::EqElim => ai < 5,
                                };
                            if ghost {
                                let ctx = if matches!(special, Special::Eq) {
                                    Ctx::Type
                                } else {
                                    Ctx::GhostArg
                                };
                                self.forbid(&a, ctx);
                                a
                            } else {
                                self.expr(a, out, Pos::Inner)
                            }
                        })
                        .collect();
                    ArgGroup { args, span: g.span }
                })
                .collect();
            return Expr {
                kind: ExprKind::Call {
                    callee: Box::new(callee),
                    groups,
                },
                span,
            };
        }

        // A proc with some of its arguments is not called: it is a function to be passed on.
        let given = groups.first().map_or(0, |g| g.args.len());
        let passed_on = matches!(self.global_kind(&callee), Some(GlobalKind::Proc { params }) if given < params as usize);
        let is_proc = self.proc_name(&callee).is_some() && !passed_on;
        // Arguments known to be ghost: every argument of a data type (it is a type) and
        // the type parameters of a constructor. A fn's or proc's ghost parameters are not
        // known here; the kernel checks those.
        let (ghost_args, ghost_ctx) = match self.global_kind(&callee) {
            Some(GlobalKind::Data { .. }) => (usize::MAX, Ctx::Type),
            Some(GlobalKind::Ctor { params, .. }) => (params as usize, Ctx::GhostArg),
            _ => (0, Ctx::GhostArg),
        };
        let n_groups = groups.len();
        let mut callee = self.expr(callee, out, Pos::Inner);
        let mut done: Vec<ArgGroup> = Vec::new();
        let mut seen_args = 0;
        for (i, g) in groups.into_iter().enumerate() {
            let mut args = Vec::with_capacity(g.args.len());
            for a in g.args {
                if seen_args < ghost_args {
                    self.forbid(&a, ghost_ctx);
                    args.push(a);
                } else {
                    args.push(self.expr(a, out, Pos::Inner));
                }
                seen_args += 1;
            }
            done.push(ArgGroup { args, span: g.span });
            if i == 0 && is_proc {
                self.effects += 1;
                if n_groups == 1 && pos.keeps_proc_call() {
                    break;
                }
                let call = Expr {
                    kind: ExprKind::Call {
                        callee: Box::new(callee),
                        groups: std::mem::take(&mut done),
                    },
                    span: g.span,
                };
                callee = self.bind_fresh(call, g.span, out);
            }
        }
        if done.is_empty() {
            callee
        } else {
            Expr {
                kind: ExprKind::Call {
                    callee: Box::new(callee),
                    groups: done,
                },
                span,
            }
        }
    }
}

/// Whether `name` is that of a value which was moved to its sequence point. It is used in one place.
pub fn is_fresh(name: &str) -> bool {
    name.strip_prefix("%t").is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// The block `{ stmts; tail }`, where each `let x = e?;` is a match with what follows in its first
/// arm. `exit` is what a failure leaves.
fn finish(mut stmts: Vec<Stmt>, mut tail: Expr, exit: Exit) -> Block {
    if !stmts.iter().any(|s| matches!(s, Stmt::Let { val, .. } if matches!(val.kind, ExprKind::Try { .. }))) {
        return Block { stmts, tail: Box::new(tail) };
    }
    // What follows, the last one first.
    let mut rest: Vec<Stmt> = Vec::new();
    while let Some(s) = stmts.pop() {
        let (name, value, at) = match s {
            Stmt::Let { name, val: Expr { kind: ExprKind::Try { value, at }, .. }, .. } => (name, *value, at),
            s => {
                rest.push(s);
                continue;
            }
        };
        let span = tail.span;
        rest.reverse();
        let body = match rest.is_empty() {
            true => tail,
            false => Expr { kind: ExprKind::Block(Block { stmts: std::mem::take(&mut rest), tail: Box::new(tail) }), span },
        };
        let hole = Expr { kind: ExprKind::Hole, span: at };
        let failure = match exit {
            Exit::Loop => Expr { kind: ExprKind::Break { value: Box::new(hole) }, span: at },
            _ => hole,
        };
        let arm = |ctor: &str, binders, body| Arm { ctor: Ident { name: ctor.into(), span: at }, binders, body, span: at };
        let arms = vec![arm(passing::SUCCESS, vec![name], body), arm(passing::FAILURE, Vec::new(), failure)];
        tail = Expr { kind: ExprKind::Match(Box::new(Match { scrut: value, as_name: None, with_name: None, returns: None, arms })), span: at };
    }
    rest.reverse();
    Block { stmts: rest, tail: Box::new(tail) }
}
