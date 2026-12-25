//! What was checked is what is written: the statement of each declaration in core terms, which the kernel
//! made and both checkers looked at, against the text of the file, read again by [`crate::read`].
//!
//! The parser, the desugaring and the elaboration run once. A mistake there would make both checkers prove
//! something else than what the program says. Here each part of a statement (parameters, conditions, result,
//! `decreases`, `needs`, fields, laws) is compared with its text by the meaning that docs/LANGUAGE.md gives to
//! the form. Nothing is elaborated a second time. Where the text leaves something out, the core term may have
//! there only what the reference allows: an `auto` for a fact (3.6), and for a first argument (3.7) or the type of a
//! binder of a lambda what the types say. The second checker has verified that these have the right types. Which value
//! of the right type was put there is not looked at again.
//!
//! Not compared: the bodies of functions. The text that `derive` writes is compared like a file; that it is the
//! right text for the type is for the reader of `vow expand`.

use std::collections::HashMap;

use vow_core::builtins::*;
use vow_core::{Arm, DataDecl, Decl, Diag, FnDecl, FnKind, Link, Mult, Name, Param, Sort, Span, Term, TermRef};

use crate::codes::*;
use crate::env::spine;
use crate::read::{self, Binder, Expr, Function, Operation, Origin, Says, Statement};

pub use crate::read::{words, Unread};

/// The declarations of a program as their files say them.
#[derive(Default)]
pub struct Statements<'s> {
    all: HashMap<String, Statement<'s>>,
    unread: Vec<Unread>,
}

/// Finds a checked declaration by its name, or by that of one of its constructors.
pub type Declared<'d> = &'d dyn Fn(&str) -> Option<&'d Decl>;

impl<'s> Statements<'s> {
    /// Adds the declarations of the file number `file`.
    pub fn read(&mut self, file: u32, text: &'s str) {
        self.add(Origin::File(file), text);
    }

    /// Adds the declarations of `text`, which `derive` writes for the word at `span`.
    pub fn read_derived(&mut self, span: Span, text: &'s str) {
        self.add(Origin::Derive(span), text);
    }

    fn add(&mut self, of: Origin, text: &'s str) {
        let (statements, unread) = read::statements(of, text);
        self.unread.extend(unread);
        for s in statements {
            if let Some(twice) = self.all.insert(s.name.clone(), s) {
                self.unread.push(Unread { span: twice.span, name: twice.name, what: "a name that is declared twice".into() });
            }
        }
    }

    /// The declarations that were not understood and are therefore not compared.
    pub fn unread(&self) -> &[Unread] {
        &self.unread
    }

    /// Where the statement of `name` is written, up to its body.
    pub fn written(&self, name: &str) -> Option<Span> {
        self.all.get(name).map(|s| s.span)
    }

    fn service(&self, name: &str) -> Option<(&[Written<'s>], &[Operation<'s>])> {
        match &self.all.get(name)?.says {
            Says::Service { params, ops } => Some((params, ops)),
            _ => None,
        }
    }

    /// The names of the exported functions.
    pub fn exports(&self) -> impl Iterator<Item = &str> {
        self.all.values().filter(|s| matches!(&s.says, Says::Function(f) if f.export)).map(|s| &*s.name)
    }

    /// Compares `decl`, as it was checked, with its text.
    pub fn compare<'p>(&'p self, decl: &Decl, declared: Declared<'p>) -> Result<(), Vec<Diag>> {
        // SAFETY: neither the closure nor its result depends on the thread; only the terms are not `Send`.
        unsafe { vow_core::stack::on_big_stack(|| self.compare_here(decl, declared)) }
    }

    fn compare_here<'p>(&'p self, decl: &Decl, declared: Declared<'p>) -> Result<(), Vec<Diag>> {
        type What<'w, 'p, 's> = &'w dyn Fn(&mut Look<'p, 's, 'p>, &'p Statement<'s>) -> Said;
        let mut wrong = Vec::new();
        let mut look = |name: &str, span: Span, what: What<'_, 'p, 's>| {
            let Some(s) = self.all.get(name) else {
                if !self.unread.iter().any(|u| u.name == name) {
                    let msg = format!("`{name}` was checked, and no declaration of this name is in the file");
                    wrong.push(Diag::new(E_NO_STATEMENT, span, msg));
                }
                return;
            };
            let mut l = Look { all: self, declared, names: Vec::new(), depth: 0, types: Vec::new() };
            if let Err(part) = what(&mut l, s) {
                let msg = format!("the checked statement of `{name}` does not say what the file says: {part}");
                wrong.push(Diag::new(E_STATEMENT, s.span, msg));
            }
        };
        match decl {
            Decl::Data(d) => look(&d.name, d.span, &|l, s| l.data(d, s)),
            Decl::Fn(_) | Decl::Rec(_) => {
                for f in decl.fns() {
                    // The real operation `S.op` of a service `S` is written in `S`.
                    match f.name.rsplit_once('.').filter(|(of, _)| !self.all.contains_key(&*f.name) && self.service(of).is_some()) {
                        Some((of, op)) => look(of, f.span, &|l, _| l.real(f, of, op)),
                        None => look(&f.name, f.span, &|l, s| l.function(f, s)),
                    }
                }
            }
            Decl::Axiom(a) => look(&a.name, a.span, &|l, s| match &s.says {
                Says::Axiom(e) if l.same(e, &a.ty) => Ok(()),
                _ => Err("the law".into()),
            }),
            Decl::Extern(e) => look(&e.name, e.span, &|l, s| {
                let Says::Function(f) = &s.says else { return Err("the kind of the declaration".into()) };
                let link = match &e.link {
                    Link::Builtin => f.link == read::Link::Builtin,
                    Link::Import { module, name } => f.link == read::Link::Host(module.as_bytes().into(), name.as_bytes().into()),
                };
                if !link || f.is_proc != (e.kind == FnKind::Proc) {
                    return Err("the kind of the declaration".into());
                }
                l.signature(f, &e.params, &e.ret, false)
            }),
            Decl::TypeConst(t) => look(&t.name, t.span, &|l, s| match &s.says {
                Says::BuiltinType { params, sort } if same_sort(*sort, t.sort) => l.params(params, &t.params),
                _ => Err("the kind of the declaration".into()),
            }),
        }
        if wrong.is_empty() {
            Ok(())
        } else {
            Err(wrong)
        }
    }

    /// The declarations of the files that are not among the checked ones.
    pub fn missing(&self, declared: Declared) -> Vec<Diag> {
        let mut out = Vec::new();
        for s in self.all.values() {
            let real = match &s.says {
                Says::Service { ops, .. } => ops.as_slice(),
                _ => &[],
            };
            let operations = real.iter().filter(|o| o.real.is_some()).map(|o| format!("{}.{}", s.name, o.name));
            for name in std::iter::once(s.name.clone()).chain(operations) {
                if declared(&name).is_none() {
                    out.push(Diag::new(E_NO_STATEMENT, s.span, format!("`{name}` is in the file and was not checked")));
                }
            }
        }
        out.sort_by_key(|d| (d.span.file, d.span.start));
        out
    }
}

fn same_sort(a: read::Sort, b: Sort) -> bool {
    match (a, b) {
        (read::Sort::Type(m), Sort::Type(n)) => m == n,
        (read::Sort::Own, Sort::Own) => true,
        _ => false,
    }
}

/// What a name in the text means.
#[derive(Clone)]
enum Means<'p, 's> {
    /// The core variable of this level.
    Variable(usize),
    /// The parameter of a service: this expression, in which the first so many names are in scope.
    Given(&'p Expr<'s>, usize),
}

/// What a variable of the body of a type function stands for where the function is called.
#[derive(Clone)]
enum Stands<'p, 's> {
    /// The core variable of this level.
    Variable(usize),
    Text(&'p Expr<'s>),
    /// This term, whose variables stand for these.
    Term(TermRef, std::rc::Rc<Vec<Stands<'p, 's>>>),
}

struct Look<'p, 's, 'd> {
    all: &'p Statements<'s>,
    declared: Declared<'d>,
    /// The names in scope, the innermost last. `_` is one that nothing finds.
    names: Vec<(&'p str, Means<'p, 's>)>,
    /// The number of core variables in scope.
    depth: usize,
    /// Their types, each in the scope before it; none for the equation of a match.
    types: Vec<Option<TermRef>>,
}

type Said = Result<(), String>;

/// Whether `t` is what the kernel puts where nobody wrote a proof: `auto`, or `refl` for a fact about literals, after
/// the laws that it takes into account (8.1). The second checker has verified that it proves the condition.
fn found(t: &Term) -> bool {
    match t {
        Term::Auto { .. } | Term::Refl { .. } => true,
        Term::Let { mult: Mult::Ghost, body, .. } => found(body),
        _ => false,
    }
}

fn is_global(t: &Term, want: &str) -> bool {
    matches!(t, Term::Global { name, .. } if &**name == want)
}

/// The constants `true` and `false`.
fn bool_name(b: bool) -> &'static str {
    if b {
        BOOL_TRUE
    } else {
        BOOL_FALSE
    }
}

/// Whether `written`, the word before a parameter, is what the core term has. A word is left out for what is
/// linear or may be copied, and a borrow of what may be copied is a copy.
fn same_mult(written: Mult, core: Mult) -> bool {
    match written {
        Mult::Ghost => core == Mult::Ghost,
        Mult::Ref => matches!(core, Mult::Ref | Mult::Many),
        _ => matches!(core, Mult::Many | Mult::Linear),
    }
}

/// A name that the parser or the kernel has made up; it is not one of the program.
fn made_up(name: &str) -> bool {
    name.starts_with('%') || name == "_"
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    fn bind(&mut self, name: &'p str, ty: Option<&TermRef>) {
        self.names.push((name, Means::Variable(self.depth)));
        self.types.push(ty.cloned());
        self.depth += 1;
    }

    fn unbind(&mut self, n: usize) {
        self.names.truncate(self.names.len() - n);
        self.types.truncate(self.types.len() - n);
        self.depth -= n;
    }

    // ----- declarations -------------------------------------------------------------

    fn params(&mut self, written: &'p [Written<'s>], core: &[Param]) -> Said {
        if written.len() != core.len() {
            return Err(format!("it has {} parameters and not {}", core.len(), written.len()));
        }
        for (w, c) in written.iter().zip(core) {
            self.param(w, c)?;
        }
        Ok(())
    }

    fn param(&mut self, w: &'p Written<'s>, c: &Param) -> Said {
        if !same_mult(w.mult, c.mult) || (w.name != &*c.name && !made_up(&c.name)) || !self.same(&w.ty, &c.ty) {
            return Err(format!("the parameter `{}`", w.name));
        }
        self.bind(w.name, Some(&c.ty));
        Ok(())
    }

    /// `first` says that nobody calls the function, so that it gets the real operations of what it needs and has no
    /// parameters for them (5.10).
    fn signature(&mut self, f: &'p Function<'s>, params: &[Param], ret: &TermRef, first: bool) -> Said {
        let Some((own, services)) = params.split_at_checked(f.params.len()) else {
            return Err(format!("it has {} parameters and not {}", params.len(), f.params.len()));
        };
        self.params(&f.params, own)?;
        // The result does not depend on what is needed: it is compared in the scope that it is written in.
        let mut services = services.iter();
        let around = self.names.len();
        for (name, args) in f.needs.iter().filter(|_| !first) {
            self.need(name, args, &mut services)?;
        }
        if services.next().is_some() {
            return Err("it has a parameter that is not in the file".into());
        }
        let hidden = self.names.split_off(around);
        let same = match &f.ret {
            Some(e) => self.same(e, ret),
            None => f.is_proc && is_global(ret, UNIT),
        };
        self.names.extend(hidden);
        if same {
            Ok(())
        } else {
            Err("its result".into())
        }
    }

    /// The parameters for the operations of the service `name`, given `args`.
    fn need<'c>(&mut self, name: &str, args: &'p [Expr<'s>], core: &mut impl Iterator<Item = &'c Param>) -> Said {
        let bad = || Err(format!("what it needs of `{name}`"));
        let all = self.all;
        let Some((params, ops)) = all.service(name) else { return bad() };
        if params.len() != args.len() {
            return bad();
        }
        for op in ops {
            let Some(c) = core.next() else { return bad() };
            let around = self.names.len();
            for (p, a) in params.iter().zip(args) {
                self.names.push((p.name, Means::Given(a, around)));
            }
            let same = c.mult == Mult::Many && self.operation(op, &c.ty);
            self.names.truncate(around);
            if !same {
                return bad();
            }
            self.bind("_", Some(&c.ty));
        }
        Ok(())
    }

    /// Whether `t` is the type of the operation `op`: a proc type, with a `Unit` when it has no parameter.
    fn operation(&mut self, op: &'p Operation<'s>, t: &TermRef) -> bool {
        if !op.params.is_empty() {
            return self.arrows(&op.params, t, &mut |l, t| l.proc_result(op.ret.as_ref(), t));
        }
        let Term::Pi { mult: Mult::Many, dom, cod, .. } = &**t else { return false };
        if !is_global(dom, UNIT) {
            return false;
        }
        self.bind("_", None);
        let same = self.proc_result(op.ret.as_ref(), cod);
        self.unbind(1);
        same
    }

    /// The proc with the name of the service, which has a parameter for each operation (5.10).
    fn service(&mut self, f: &FnDecl, params: &'p [Written<'s>], ops: &'p [Operation<'s>]) -> Said {
        let Some((first, rest)) = f.params.split_at_checked(params.len()) else { return Err("its parameters".into()) };
        self.ghosts(params, first)?;
        if rest.len() != ops.len() || f.kind != FnKind::Proc || !is_global(&f.ret, UNIT) {
            return Err("its operations".into());
        }
        for (op, c) in ops.iter().zip(rest) {
            if c.mult != Mult::Many || !self.operation(op, &c.ty) {
                return Err(format!("the operation `{}`", op.name));
            }
            self.bind("_", Some(&c.ty));
        }
        Ok(())
    }

    /// The parameters of a service, which are all ghost.
    fn ghosts(&mut self, written: &'p [Written<'s>], core: &[Param]) -> Said {
        for (w, c) in written.iter().zip(core) {
            if c.mult != Mult::Ghost || !self.same(&w.ty, &c.ty) {
                return Err(format!("the parameter `{}`", w.name));
            }
            self.bind(w.name, Some(&c.ty));
        }
        Ok(())
    }

    /// The proc `S.op`: it has the parameters and the result of the operation and calls what is after its `=`.
    fn real(&mut self, f: &FnDecl, of: &str, op: &str) -> Said {
        let bad = || Err(format!("the real operation `{op}`"));
        let all = self.all;
        let Some((params, ops)) = all.service(of) else { return bad() };
        let Some(op) = ops.iter().find(|o| o.name == op) else { return bad() };
        let Some((first, own)) = f.params.split_at_checked(params.len()) else { return bad() };
        self.ghosts(params, first)?;
        self.params(&op.params, own)?;
        let ret = match &op.ret {
            Some(e) => self.same(e, &f.ret),
            None => is_global(&f.ret, UNIT),
        };
        let (head, args) = spine(&f.body);
        let passed = args.iter().rev().zip(0..).take(own.len()).all(|(a, i)| {
            matches!(&**a, Term::Var { idx, .. } if *idx == i) || (own[own.len() - 1 - i as usize].mult == Mult::Ghost && found(a))
        });
        if ret && passed && f.kind == FnKind::Proc && op.real.as_ref().is_some_and(|r| is_global(&head, r)) {
            Ok(())
        } else {
            bad()
        }
    }

    fn function(&mut self, f: &FnDecl, s: &'p Statement<'s>) -> Said {
        let w = match &s.says {
            Says::Function(w) => w,
            Says::Service { params, ops } => return self.service(f, params, ops),
            _ => return Err("the kind of the declaration".into()),
        };
        if w.is_proc != (f.kind == FnKind::Proc) || w.export != f.export || w.link != read::Link::Body {
            return Err("the kind of the declaration".into());
        }
        // `proc main() { .. }` ends with the status 0.
        if w.ret.is_none() && s.name == "main" {
            return if is_global(&f.ret, I64) && f.params.len() == w.params.len() { Ok(()) } else { Err("its result".into()) };
        }
        let started = w.export || s.name == "main" || (s.name.starts_with("test.") && w.params.is_empty());
        self.signature(w, &f.params, &f.ret, started && w.is_proc)?;
        match (&w.decreases, &f.decreases) {
            (None, None) => Ok(()),
            (Some(w), Some(c)) if self.same(w, c) => Ok(()),
            _ => Err("its measure".into()),
        }
    }

    fn data(&mut self, d: &DataDecl, s: &'p Statement<'s>) -> Said {
        let Says::Data { params, sort, ctors } = &s.says else { return Err("the kind of the declaration".into()) };
        if !same_sort(*sort, d.sort) {
            return Err("its sort".into());
        }
        self.params(params, &d.params)?;
        if ctors.len() != d.ctors.len() {
            return Err("its constructors".into());
        }
        for ((name, fields), c) in ctors.iter().zip(&d.ctors) {
            if *name != &*c.name {
                return Err(format!("the constructor `{name}`"));
            }
            let depth = self.depth;
            self.params(fields, &c.fields).map_err(|e| format!("{e} of the constructor `{name}`"))?;
            self.unbind(self.depth - depth);
        }
        Ok(())
    }

    // ----- expressions --------------------------------------------------------------

    /// Whether `t` is what `e` stands for.
    fn same(&mut self, e: &'p Expr<'s>, t: &TermRef) -> bool {
        // A condition where a type is expected (3.7).
        if let Term::Eq { ty, lhs, rhs, .. } = &**t {
            let written = matches!(e, Expr::Call(f, _) if matches!(&**f, Expr::Name(p) if p.as_slice() == [SPECIAL_EQ]));
            if !written {
                return is_global(ty, BOOL) && is_global(rhs, BOOL_TRUE) && self.same(e, lhs);
            }
        }
        match e {
            Expr::Name(path) => self.path(path, t),
            Expr::Int(n) => matches!(&**t, Term::Int { value, .. } if value == n),
            Expr::Float(x) => matches!(&**t, Term::Float { bits, .. } if *bits == x.to_bits()),
            Expr::Text(b) => matches!(&**t, Term::Str { bytes, .. } if bytes[..] == b[..]),
            Expr::Type(n) => matches!(&**t, Term::Type { level, .. } if level == n),
            Expr::Own => matches!(&**t, Term::Own { .. }),
            Expr::Auto => found(t),
            Expr::Unit => is_global(t, UNIT_UNIT),
            Expr::Call(..) => self.call(e, t),
            Expr::Field(of, name) => self.field(t, name, |l, s| l.same(of, s)),
            Expr::At(a, i) => self.element(a, i, t),
            Expr::Two(op, a, b) => self.operator(op, a, b, t),
            Expr::Not(a) => self.not(t, |l, s| l.same(a, s)),
            Expr::Minus(a) => match (&**a, &**t) {
                (Expr::Int(n), Term::Int { value, .. }) => n.wrapping_neg() == *value,
                (Expr::Float(x), Term::Float { bits, .. }) => (-x).to_bits() == *bits,
                _ => operands(t, I64_SUB).is_some_and(|(z, b)| matches!(&**z, Term::Int { value: 0, .. }) && self.same(a, b)),
            },
            Expr::Arrow(params, to) => self.arrows(params, t, &mut |l, t| l.same(to, t)),
            Expr::Proc(params, to) => self.arrows(params, t, &mut |l, t| l.proc_result(to.as_deref(), t)),
            Expr::Lambda(binders, body) => self.lambda(binders, body, t),
            Expr::Let { ghost, name, ty, val, body } => {
                let Term::Let { mult, ty: ty2, val: val2, body: body2, .. } = &**t else { return false };
                let same_ty = match (ty, ty2) {
                    (Some(ty), Some(ty2)) => self.same(ty, ty2),
                    // The type of the value, which the second checker has compared.
                    (None, _) => true,
                    (Some(_), None) => false,
                };
                if *ghost != (*mult == Mult::Ghost) || !same_ty || !self.same(val, val2) {
                    return false;
                }
                self.bind(name, ty2.as_ref());
                let same = self.same(body, body2);
                self.unbind(1);
                same
            }
            Expr::If { cond, with, yes, no } => {
                let Some((scrut, equation, of_true, of_false)) = two_arms(t) else { return false };
                self.same(cond, scrut)
                    && self.under_equation(equation, *with, |l| l.same(yes, of_true))
                    && self.under_equation(equation, *with, |l| l.same(no, of_false))
            }
            Expr::Match { on, with, returns, arms } => self.cases(on, *with, returns.as_ref(), arms, t),
        }
    }

    fn path(&mut self, path: &'p [&'s str], t: &TermRef) -> bool {
        let found = if path[0] == "_" { None } else { self.names.iter().rposition(|(n, _)| *n == path[0]) };
        match found.map(|i| self.names[i].1.clone()) {
            Some(Means::Variable(level)) if path.len() == 1 || self.has_field(level, path[1]) => self.fields(path, level, t),
            Some(Means::Given(e, scope)) if path.len() == 1 => {
                let hidden = self.names.split_off(scope);
                let same = self.same(e, t);
                self.names.extend(hidden);
                same
            }
            _ => match path {
                ["true"] => is_global(t, BOOL_TRUE),
                ["false"] => is_global(t, BOOL_FALSE),
                _ => is_global(t, &path.join(".")),
            },
        }
    }

    /// The fields after the first of `path` of the variable at `level`.
    fn fields(&mut self, path: &'p [&'s str], level: usize, t: &TermRef) -> bool {
        match path {
            [_] => matches!(&**t, Term::Var { idx, .. } if *idx as usize + level + 1 == self.depth),
            [before @ .., last] => self.field(t, last, |l, s| l.fields(before, level, s)),
            [] => false,
        }
    }

    /// Whether the type of the variable at `level` has a field `name` (3.5).
    fn has_field(&self, level: usize, name: &str) -> bool {
        let Some(Some(ty)) = self.types.get(level) else { return false };
        let (head, _) = spine(ty);
        let Term::Global { name: of, .. } = &*head else { return false };
        match (self.declared)(of) {
            Some(Decl::Data(d)) if d.name == *of => matches!(d.ctors.as_slice(), [c] if c.fields.iter().any(|f| &*f.name == name)),
            _ => false,
        }
    }

    /// Whether `t` reads the field `name` of what `of` accepts: a match with one arm that is this field (6.4).
    fn field(&mut self, t: &TermRef, name: &str, of: impl FnOnce(&mut Self, &TermRef) -> bool) -> bool {
        let Term::Match { scrut, scrut_ty: Some(ty), eq_name: None, arms, .. } = &**t else { return false };
        let ([arm], (head, _)) = (arms.as_slice(), spine(ty)) else { return false };
        let (Term::Var { idx, .. }, Term::Global { name: data, .. }) = (&*arm.body, &*head) else { return false };
        let Some(Decl::Data(d)) = (self.declared)(data) else { return false };
        let ctor = d.ctors.iter().find(|c| c.name == arm.ctor);
        let read = arm.binders.len().checked_sub(*idx as usize + 1).and_then(|i| ctor?.fields.get(i));
        read.is_some_and(|f| &*f.name == name) && of(self, scrut)
    }

    /// Whether `t` has an arrow for each of `params`, and `result` accepts what is behind them.
    fn arrows(&mut self, params: &'p [Written<'s>], t: &TermRef, result: &mut dyn FnMut(&mut Self, &TermRef) -> bool) -> bool {
        let Some((p, rest)) = params.split_first() else { return result(self, t) };
        let Term::Pi { mult, dom, cod, .. } = &**t else { return false };
        if !same_mult(p.mult, *mult) || !self.same(&p.ty, dom) {
            return false;
        }
        self.bind(p.name, Some(dom));
        let same = self.arrows(rest, cod, result);
        self.unbind(1);
        same
    }

    /// Whether `t` is the result `to` of a proc type (5.5).
    fn proc_result(&mut self, to: Option<&'p Expr<'s>>, t: &TermRef) -> bool {
        let Term::App { fun, arg, .. } = &**t else { return false };
        is_global(fun, PROC) && to.map_or_else(|| is_global(arg, UNIT), |e| self.same(e, arg))
    }

    fn lambda(&mut self, binders: &'p [Binder<'s>], body: &'p Expr<'s>, t: &TermRef) -> bool {
        let Some((b, rest)) = binders.split_first() else { return self.same(body, t) };
        let Term::Lam { mult, dom, body: inner, .. } = &**t else { return false };
        if !same_mult(b.mult, *mult) || !b.ty.as_ref().is_none_or(|ty| self.same(ty, dom)) {
            return false;
        }
        self.bind(b.name, Some(dom));
        let same = self.lambda(rest, body, inner);
        self.unbind(1);
        same
    }

    // ----- calls --------------------------------------------------------------------

    fn call(&mut self, e: &'p Expr<'s>, t: &TermRef) -> bool {
        // `f(a)(b)` is one spine in the core term.
        let mut lists: Vec<&'p [Expr<'s>]> = Vec::new();
        let mut head = e;
        while let Expr::Call(f, args) = head {
            lists.push(args);
            head = f;
        }
        lists.reverse();
        let given: Vec<&'p Expr<'s>> = lists.iter().flat_map(|l| l.iter()).collect();
        if let Expr::Name(path) = head {
            if let Some(special) = self.special(path, &given, t) {
                return special;
            }
        }
        let (core, args) = spine(t);
        // A local variable, and what has no name, leaves nothing out.
        let global = match head {
            Expr::Name(path) if !self.names.iter().any(|(n, _)| *n == path[0]) || is_global(&core, &path.join(".")) => Some(path.join(".")),
            _ => None,
        };
        let Some(name) = global else {
            let Some(n) = args.len().checked_sub(given.len()) else { return false };
            let mut f = t;
            for _ in 0..given.len() {
                let Term::App { fun, .. } = &**f else { return false };
                f = fun;
            }
            return self.same(head, f) && self.all(&given, &args[n..]);
        };
        if !is_global(&core, &name) {
            return self.written_out(&name, &given, t);
        }
        // As it is written, or without what a call may leave out.
        if args.len() == given.len() {
            return self.all(&given, &args);
        }
        let (first, facts) = self.left_out(&name, lists.len(), given.len());
        if args.len() != first + given.len() + facts {
            return false;
        }
        let (rest, last) = args[first..].split_at(given.len());
        last.iter().all(|a| found(a)) && self.all(&given, rest)
    }

    /// Whether `t` is what the type function `name` says at `given`: a parameter whose type is a call that stands
    /// for a function type has that type in the core term (5.5).
    fn written_out(&mut self, name: &str, given: &[&'p Expr<'s>], t: &TermRef) -> bool {
        let Some(Decl::Fn(f)) = (self.declared)(name) else { return false };
        let is_type = matches!(&*f.ret, Term::Type { .. } | Term::Own { .. });
        let (first, facts) = self.left_out(name, 1, given.len());
        if !is_type || facts > 0 || f.decreases.is_some() || f.params.len() != first + given.len() {
            return false;
        }
        // The first arguments that are left out are in the types of the others (3.7).
        let mut args = Vec::new();
        for i in 0..first {
            let from = given.iter().zip(first..).find_map(|(e, j)| {
                let Expr::Name(path) = e else { return None };
                let ([name], n) = (path.as_slice(), u32::try_from(j - i - 1).ok()?) else { return None };
                let Means::Variable(level) = self.names.iter().rev().find(|(x, _)| x == name)?.1 else { return None };
                let ty = self.types[level].as_ref()?;
                let (found, inside) = at_variable(&f.params[j].ty, n, ty, 0)?;
                let scope = (0..level).map(Stands::Variable).chain((0..inside).map(|_| Stands::Variable(usize::MAX)));
                Some(Stands::Term(found.clone(), std::rc::Rc::new(scope.collect())))
            });
            let Some(from) = from else { return false };
            args.push(from);
        }
        args.extend(given.iter().map(|e| Stands::Text(e)));
        self.stands_for(&f.body, &args, t)
    }

    /// Whether `t` is `body` with what its variables stand for, the last one for the variable 0.
    fn stands_for(&mut self, body: &TermRef, vars: &Vec<Stands<'p, 's>>, t: &TermRef) -> bool {
        let under = |l: &mut Self, body: &TermRef, t: &TermRef| {
            let mut vars = vars.clone();
            vars.push(Stands::Variable(l.depth));
            l.bind("_", None);
            let same = l.stands_for(body, &vars, t);
            l.unbind(1);
            same
        };
        match (&**body, &**t) {
            (Term::Var { idx, .. }, _) => match vars.len().checked_sub(*idx as usize + 1).map(|i| vars[i].clone()) {
                Some(Stands::Variable(level)) => {
                    matches!(&**t, Term::Var { idx, .. } if level.checked_add(*idx as usize + 1) == Some(self.depth))
                }
                Some(Stands::Text(e)) => self.same(e, t),
                Some(Stands::Term(b, vars)) => self.stands_for(&b, &vars, t),
                None => false,
            },
            (Term::Pi { mult: m, dom: a, cod: b, .. }, Term::Pi { mult: n, dom: x, cod: y, .. }) => {
                same_mult(*m, *n) && self.stands_for(a, vars, x) && under(self, b, y)
            }
            (Term::Eq { ty: a, lhs: b, rhs: c, .. }, Term::Eq { ty: x, lhs: y, rhs: z, .. }) => {
                self.stands_for(a, vars, x) && self.stands_for(b, vars, y) && self.stands_for(c, vars, z)
            }
            (Term::Global { name: a, .. }, Term::Global { name: b, .. }) => a == b,
            (Term::Int { value: a, .. }, Term::Int { value: b, .. }) => a == b,
            (Term::Type { level: a, .. }, Term::Type { level: b, .. }) => a == b,
            (Term::Own { .. }, Term::Own { .. }) => true,
            (Term::App { .. }, _) => {
                let ((head, args), (of, more)) = (spine(body), spine(t));
                if let Term::Global { name, .. } = &*head {
                    if !is_global(&of, name) {
                        // Another type function.
                        let Some(Decl::Fn(f)) = (self.declared)(name) else { return false };
                        let is_type = matches!(&*f.ret, Term::Type { .. } | Term::Own { .. });
                        let args: Vec<_> = args.iter().map(|a| Stands::Term(a.clone(), vars.clone().into())).collect();
                        return is_type && f.decreases.is_none() && f.params.len() == args.len() && self.stands_for(&f.body, &args, t);
                    }
                }
                args.len() == more.len()
                    && self.stands_for(&head, vars, &of)
                    && args.iter().zip(&more).all(|(a, x)| (found(a) && found(x)) || self.stands_for(a, vars, x))
            }
            _ => false,
        }
    }

    fn all(&mut self, written: &[&'p Expr<'s>], core: &[TermRef]) -> bool {
        written.len() == core.len() && written.iter().zip(core).all(|(e, t)| self.same(e, t))
    }

    /// `Eq`, `refl` and `Eq.elim` (3.6).
    fn special(&mut self, path: &[&str], given: &[&'p Expr<'s>], t: &TermRef) -> Option<bool> {
        let core: Vec<TermRef> = match (path, &**t) {
            ([SPECIAL_EQ], Term::Eq { ty, lhs, rhs, .. }) => vec![ty.clone(), lhs.clone(), rhs.clone()],
            (["refl"], Term::Refl { ty, val, .. }) => vec![ty.clone(), val.clone()],
            ([SPECIAL_EQ, "elim"], Term::EqElim { ty, lhs, rhs, motive, proof, base, .. }) => {
                [ty, lhs, rhs, motive, proof, base].map(|t| t.clone()).into()
            }
            ([SPECIAL_EQ] | ["refl"] | [SPECIAL_EQ, "elim"], _) => return Some(false),
            _ => return None,
        };
        Some(self.all(given, &core))
    }

    /// How many first arguments and how many facts a call of `name` leaves out that has `lists` lists of
    /// arguments, `given` arguments in all (3.6, 3.7).
    fn left_out(&self, name: &str, lists: usize, given: usize) -> (usize, usize) {
        // The two functions of the kernel that have a condition are not in a file (5.2).
        if matches!(name, I64_DIV | I64_REM) && given == 2 {
            return (0, 1);
        }
        let params = self.ghosts_of(name);
        let n = params.len();
        if lists != 1 || given >= n {
            return (0, 0);
        }
        let facts = params.iter().rev().take_while(|fact| **fact).count();
        if n - facts <= given {
            return (0, n - given);
        }
        let first = self.follow(name, n, facts);
        if n - facts <= given + first && given + first <= n {
            return (first, n - first - given);
        }
        (0, 0)
    }

    /// For each parameter of the declaration `name`, whether it is ghost and of the type of a fact. Empty for a
    /// type, whose arguments are never left out.
    fn ghosts_of(&self, name: &str) -> Vec<bool> {
        let of = |params: &[Param]| params.iter().map(|p| p.mult == Mult::Ghost && is_fact(&p.ty)).collect::<Vec<_>>();
        match (self.declared)(name) {
            Some(d @ (Decl::Fn(_) | Decl::Rec(_))) => d.fns().find(|f| &*f.name == name).map(|f| of(&f.params)),
            Some(Decl::Extern(e)) => Some(of(&e.params)),
            Some(Decl::Data(d)) => {
                let bare = name.strip_prefix(&*d.name).and_then(|n| n.strip_prefix('.'));
                let ctor = d.ctors.iter().find(|c| bare == Some(&*c.name));
                ctor.map(|c| vec![false; d.params.len()].into_iter().chain(of(&c.fields)).collect())
            }
            Some(Decl::Axiom(a)) => {
                let (mut out, mut ty) = (Vec::new(), &a.ty);
                while let Term::Pi { mult, dom, cod, .. } = &**ty {
                    out.push(*mult == Mult::Ghost && is_fact(dom));
                    ty = cod;
                }
                Some(out)
            }
            _ => None,
        }
        .unwrap_or_default()
    }

    /// The number of first parameters that follow from the others (3.7), of the `n` of the declaration `name`, the
    /// last `facts` of which are facts. It is read from the text.
    fn follow(&self, name: &str, n: usize, facts: usize) -> usize {
        let of = |s: &'p Statement<'s>| -> Option<(Vec<&'p Written<'s>>, usize, Option<&'p Expr<'s>>)> {
            match &s.says {
                Says::Function(f) => Some((f.params.iter().collect(), 0, f.ret.as_ref())),
                Says::Axiom(ty) => {
                    let (mut params, mut ty) = (Vec::new(), ty);
                    while let Expr::Arrow(more, to) = ty {
                        params.extend(more);
                        ty = to;
                    }
                    Some((params, 0, Some(ty)))
                }
                _ => None,
            }
        };
        let all = self.all;
        let found = all.all.get(name).and_then(of).or_else(|| {
            let (data, ctor) = name.rsplit_once('.')?;
            let Says::Data { params, ctors, .. } = &all.all.get(data)?.says else { return None };
            let fields = &ctors.iter().find(|(c, _)| *c == ctor)?.1;
            Some((params.iter().chain(fields).collect(), params.len(), None))
        });
        let Some((params, of_data, ret)) = found.filter(|(params, ..)| params.len() == n) else { return 0 };
        let written = &params[..n - facts];
        let shows = |ty: &Expr, i: usize| self.shows(ty, params[i].name);
        let types = written.iter().rposition(|p| matches!(p.ty, Expr::Type(_) | Expr::Own)).map_or(0, |i| i + 1);
        let follows = |m: usize| {
            (0..m).all(|i| {
                // Another parameter of the same name hides it.
                let hidden = params[i].name == "_" || params[i + 1..n - facts].iter().any(|p| p.name == params[i].name);
                let ghost = i < of_data || params[i].mult == Mult::Ghost;
                let result = i < of_data || ret.is_some_and(|r| shows(r, i));
                !hidden && ((ghost && result) || written[m..].iter().any(|p| shows(&p.ty, i)))
            })
        };
        (types.max(1)..=written.len()).rev().find(|m| follows(*m)).unwrap_or(0)
    }

    /// Whether a value of the type `ty` shows the variable `name`.
    fn shows(&self, ty: &Expr, name: &str) -> bool {
        let arrows = |params: &[Written], to: Option<&Expr>| {
            for p in params {
                if self.shows(&p.ty, name) {
                    return true;
                }
                if p.name == name {
                    return false;
                }
            }
            to.is_some_and(|to| self.shows(to, name))
        };
        match ty {
            Expr::Name(path) => path.as_slice() == [name],
            Expr::Call(f, args) => {
                let Expr::Name(path) = &**f else { return false };
                let head = path.join(".");
                let says = self.all.all.get(&head).map(|s| &s.says);
                (head == SPECIAL_EQ || matches!(says, Some(Says::Data { .. } | Says::BuiltinType { .. })))
                    && args.iter().any(|a| self.shows(a, name))
            }
            Expr::Arrow(params, to) => arrows(params, Some(to)),
            Expr::Proc(params, to) => arrows(params, to.as_deref()),
            _ => false,
        }
    }

    /// `a[i]` (3.7).
    fn element(&mut self, a: &'p Expr<'s>, i: &'p Expr<'s>, t: &TermRef) -> bool {
        let (head, args) = spine(t);
        let Term::Global { name, .. } = &*head else { return false };
        // The number of arguments before the array.
        let before = match &**name {
            "Array.get" => 2,
            "vec.at" | "Bytes.get" | "I32s.get" | "I16s.get" | "F32s.get" => 1,
            "Str.byte" => 0,
            _ => return false,
        };
        let [of, at, facts @ ..] = args.get(before..).unwrap_or_default() else { return false };
        self.same(a, of) && self.same(i, at) && facts.iter().all(|f| found(f))
    }

    // ----- operators ----------------------------------------------------------------

    fn operator(&mut self, op: &str, a: &'p Expr<'s>, b: &'p Expr<'s>, t: &TermRef) -> bool {
        // The function, and whether it takes the operands the other way round.
        let (name, swapped) = match op {
            "+" => (I64_ADD, false),
            "-" => (I64_SUB, false),
            "*" => (I64_MUL, false),
            "==" => (I64_EQ, false),
            "<" => (I64_LT, false),
            "<=" => (I64_LE, false),
            ">" => (I64_LT, true),
            ">=" => (I64_LE, true),
            "+." => ("f64.add", false),
            "-." => ("f64.sub", false),
            "*." => ("f64.mul", false),
            "/." => ("f64.div", false),
            "==." => ("f64.eq", false),
            "<." => ("f64.lt", false),
            "<=." => ("f64.le", false),
            ">." => ("f64.lt", true),
            ">=." => ("f64.le", true),
            "!=" | "!=." => {
                let eq = if op == "!=" { I64_EQ } else { "f64.eq" };
                return self.not(t, |l, s| operands(s, eq).is_some_and(|(x, y)| l.same(a, x) && l.same(b, y)));
            }
            "&&" | "||" => {
                let Some((scrut, equation, yes, no)) = two_arms(t) else { return false };
                let (second, constant) = if op == "&&" { (yes, no) } else { (no, yes) };
                return self.same(a, scrut)
                    && is_global(constant, bool_name(op == "||"))
                    && self.under_equation(equation, None, |l| l.same(b, second));
            }
            _ => return false,
        };
        let Some((x, y)) = operands(t, name) else { return false };
        let (x, y) = if swapped { (y, x) } else { (x, y) };
        self.same(a, x) && self.same(b, y)
    }

    /// `!a`: a match with the constants `false` and `true`.
    fn not(&mut self, t: &TermRef, of: impl FnOnce(&mut Self, &TermRef) -> bool) -> bool {
        let Some((scrut, _, yes, no)) = two_arms(t) else { return false };
        is_global(yes, BOOL_FALSE) && is_global(no, BOOL_TRUE) && of(self, scrut)
    }

    /// In an arm after its fields: the match may bind an equation, with the name that the text gives.
    fn under_equation(&mut self, equation: Option<&Name>, with: Option<&'p str>, arm: impl FnOnce(&mut Self) -> bool) -> bool {
        match (equation, with) {
            (Some(core), _) if with.is_none_or(|w| w == &**core) => {
                self.bind(with.unwrap_or("_"), None);
                let same = arm(self);
                self.unbind(1);
                same
            }
            (None, None) => arm(self),
            _ => false,
        }
    }

    fn cases(
        &mut self,
        on: &'p Expr<'s>,
        with: Option<&'p str>,
        returns: Option<&'p (Option<&'s str>, Box<Expr<'s>>)>,
        written: &'p [read::Arm<'s>],
        t: &TermRef,
    ) -> bool {
        let Term::Match { scrut, scrut_ty, eq_name, motive, arms, .. } = &**t else { return false };
        if !self.same(on, scrut) {
            return false;
        }
        if let Some((name, ty)) = returns {
            let Some(m) = motive else { return false };
            self.bind(name.unwrap_or("_"), scrut_ty.as_ref());
            let same = self.same(ty, &m.body);
            self.unbind(1);
            if !same {
                return false;
            }
        }
        // Each constructor has the first arm that names it, or `_`.
        let mut used = vec![false; written.len()];
        for arm in arms {
            let Some(i) = written.iter().position(|w| w.ctor.is_none_or(|c| c == &*arm.ctor)) else { return false };
            used[i] = true;
            if !self.arm(&written[i], arm, eq_name.as_ref(), with) {
                return false;
            }
        }
        used.into_iter().all(|u| u)
    }

    fn arm(&mut self, w: &'p read::Arm<'s>, arm: &Arm, equation: Option<&Name>, with: Option<&'p str>) -> bool {
        // Last fields that are proofs may be left out, and `_` names none.
        if w.fields.len() > arm.binders.len() || (w.ctor.is_some() && arm.mults[w.fields.len()..].iter().any(|m| *m != Mult::Ghost)) {
            return false;
        }
        for i in 0..arm.binders.len() {
            self.bind(w.fields.get(i).copied().unwrap_or("_"), None);
        }
        let same = self.under_equation(equation, with, |l| l.same(&w.body, &arm.body));
        self.unbind(arm.binders.len());
        same
    }
}

/// A parameter as it is written.
type Written<'s> = read::Param<'s>;

/// `f(a, b)` for the function `name`.
fn operands<'t>(t: &'t TermRef, name: &str) -> Option<(&'t TermRef, &'t TermRef)> {
    let Term::App { fun, arg: b, .. } = &**t else { return None };
    let Term::App { fun, arg: a, .. } = &**fun else { return None };
    is_global(fun, name).then_some((a, b))
}

/// The parts of a match on a `Bool`: what it looks at, the name of its equation, and the arms for true and false.
fn two_arms(t: &TermRef) -> Option<(&TermRef, Option<&Name>, &TermRef, &TermRef)> {
    let Term::Match { scrut, eq_name, arms, .. } = &**t else { return None };
    let arm = |name: &str| arms.iter().find(|a| &*a.ctor == name && a.binders.is_empty()).map(|a| &a.body);
    let (yes, no) = (arm("true")?, arm("false")?);
    (arms.len() == 2).then_some((scrut, eq_name.as_ref(), yes, no))
}

/// `Eq(Bool, ..)` or `Eq(i64, ..)`.
fn is_fact(ty: &Term) -> bool {
    matches!(ty, Term::Eq { ty, .. } if is_global(ty, BOOL) || is_global(ty, I64))
}

/// The part of `ty` that is where `pattern` has the variable `idx`, and the number of binders of `ty` around it.
fn at_variable<'t>(pattern: &Term, idx: u32, ty: &'t TermRef, inside: usize) -> Option<(&'t TermRef, usize)> {
    match (pattern, &**ty) {
        (Term::Var { idx: i, .. }, _) if *i == idx => Some((ty, inside)),
        (Term::App { fun: f, arg: a, .. }, Term::App { fun: g, arg: b, .. }) => {
            at_variable(f, idx, g, inside).or_else(|| at_variable(a, idx, b, inside))
        }
        (Term::Pi { dom: a, cod: r, .. }, Term::Pi { dom: b, cod: s, .. }) => {
            at_variable(a, idx, b, inside).or_else(|| at_variable(r, idx + 1, s, inside + 1))
        }
        (Term::Eq { ty: a, lhs: b, rhs: c, .. }, Term::Eq { ty: x, lhs: y, rhs: z, .. }) => {
            at_variable(a, idx, x, inside).or_else(|| at_variable(b, idx, y, inside)).or_else(|| at_variable(c, idx, z, inside))
        }
        _ => None,
    }
}
