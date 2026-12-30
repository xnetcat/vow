//! Functions as arguments (docs/LANGUAGE.md 5.5).
//!
//! A function value exists only while lowering. Its identity is a [`Template`]: a lambda
//! together with the part of its context that it depends on. The values of the runtime
//! variables it mentions are its *captures*, passed along in locals. A function that takes
//! a function is instantiated once per template passed to it, and gets one more parameter
//! per capture; a call of the parameter becomes a direct call of the template's own
//! instance, with the captures first.
//!
//! Two lambdas are the same template when their terms and contexts are equal up to the
//! names of binders, with captured variables standing for themselves. That is what makes a
//! recursive function that passes its function parameter on, as it is or in a lambda that
//! does not grow, need a bounded number of instances.

use std::fmt::Write;
use std::rc::Rc;

use vow_core::builtins::PROC;
use vow_core::{Decl, Mult, Name, Span, Term, TermRef};
use vow_ir::{Expr, FuncId, LocalId, Ty};
use vow_kernel::pretty;

use crate::codes::*;
use crate::term::{app, free_vars, global, key, mk, shift, spine, subst_params, var};
use crate::{err, internal, nest, ArgPos, Context, Cx, Def, Entry, LResult, Lowerer, Nf, Rt, Sig, Slot};

/// How one parameter of a function value is passed.
#[derive(Clone, Debug)]
pub(crate) enum ParamRep {
    Ghost,
    /// Of an erased type.
    Erased,
    Value(Ty),
    Func(Rc<FuncTy>),
}

/// A function type at run time.
#[derive(Debug)]
pub(crate) struct FuncTy {
    pub(crate) params: Vec<(Mult, ParamRep)>,
    ret: Rt,
    /// A proc type: a call may have effects.
    pub(crate) effects: bool,
}

impl FuncTy {
    /// The representation of what it gives.
    pub(crate) fn result(&self) -> Rt {
        self.ret
    }
}

/// A function value: a template and the locals that hold its captures.
pub(crate) struct FuncVal {
    pub(crate) template: usize,
    pub(crate) captured: Vec<LocalId>,
    pub(crate) ty: Rc<FuncTy>,
}

pub(crate) struct Template {
    /// The entries the lambda depends on. The captures are the locals from 0 on, in the
    /// order of the entries.
    pub(crate) entries: Vec<Entry>,
    pub(crate) captured: Vec<Ty>,
    pub(crate) params: Vec<(Mult, Name, TermRef)>,
    pub(crate) body: TermRef,
    pub(crate) ret: Rt,
    pub(crate) span: Span,
    pub(crate) name: String,
    /// A variable from outside that it borrows, if it does ([`crate::kept`]).
    pub(crate) borrows: Option<Name>,
}

/// Whether a normal-form type is a function type that ends in a universe: a function on
/// types.
pub(crate) fn ends_in_universe(t: &Term) -> bool {
    match t {
        Term::Pi { cod, .. } => ends_in_universe(cod),
        t => matches!(t, Term::Type { .. } | Term::Own { .. }),
    }
}

/// Whether a normal-form type is that of a proof or of a function that returns one.
pub(crate) fn ends_in_eq(t: &Term) -> bool {
    match t {
        Term::Pi { cod, .. } => ends_in_eq(cod),
        t => matches!(t, Term::Eq { .. }),
    }
}

impl Lowerer<'_> {
    /// The representation of the function type `nf`, or `None` when it is not one.
    pub(crate) fn func_ty(&mut self, nf: &Nf, span: Span, what: &str) -> LResult<Option<Rc<FuncTy>>> {
        let mut params = Vec::new();
        let mut scope = nf.scope.clone();
        let mut t = nf.term.clone();
        while let Term::Pi { mult, name, dom, cod, .. } = &*t {
            let ty = dom;
            let dom = Nf { term: ty.clone(), scope: scope.clone() };
            let rep = if *mult == Mult::Ghost {
                ParamRep::Ghost
            } else {
                let what = format!("parameter `{name}` of {what}");
                match self.func_ty(&dom, span, &what)? {
                    Some(f) => ParamRep::Func(f),
                    None => self.classify(&dom, span, &what)?.map_or(ParamRep::Erased, ParamRep::Value),
                }
            };
            params.push((*mult, rep));
            scope.push(Entry::new(name, ty, Def::Abstract, Slot::Erased));
            let next = cod.clone();
            t = next;
        }
        if params.is_empty() {
            return Ok(None);
        }
        let (effects, ret) = match &*t {
            Term::App { fun, arg, .. } if matches!(&**fun, Term::Global { name, .. } if &**name == PROC) => (true, arg.clone()),
            _ => (false, t.clone()),
        };
        let ret = self.classify(&Nf { term: ret, scope }, span, &format!("the result of {what}"))?;
        Ok(Some(Rc::new(FuncTy { params, ret, effects })))
    }

    /// The function value that the term `t` of type `ty` stands for. Computing it has no
    /// effect and needs no code.
    pub(crate) fn func_value(&mut self, cx: &Cx, t: &TermRef, ty: &Rc<FuncTy>) -> LResult<Rc<FuncVal>> {
        let span = cx.span_or(t.span());
        let shown = |e: vow_core::Diag| e.note(format!("term: {}", pretty(t, &cx.names())));
        let (head, args) = spine(t);
        match &**head {
            Term::Var { idx, .. } if args.is_empty() => {
                let l = cx.entries.len().checked_sub(1 + *idx as usize).ok_or_else(|| internal(span, "unbound variable"))?;
                match &cx.entries[l].slot {
                    Slot::Func(f) => Ok(Rc::new(FuncVal { template: f.template, captured: f.captured.clone(), ty: ty.clone() })),
                    _ => Err(internal(span, format!("the function `{}` is not known", cx.entries[l].name))),
                }
            }
            Term::Lam { .. } if args.is_empty() => self.lambda(cx, t, ty),
            Term::Global { name, .. } => {
                let telescope = self.telescope(name).ok_or_else(|| internal(span, format!("`{name}` has no parameters")))?;
                if args.len() >= telescope.len() {
                    return Err(shown(err(
                        E_FUNCTION_VALUE,
                        span,
                        format!("`{name}` returns a function; a function can only be passed as an argument"),
                    )));
                }
                let (given, rest) = telescope.split_at(args.len());
                if given.iter().any(|(m, _, _)| *m != Mult::Ghost) {
                    return Err(shown(err(
                        E_PARTIAL_APP,
                        span,
                        format!(
                            "`{name}` takes {} arguments but is given {} here; pass a lambda that gives the others: `fn(..) => {name}(..)`",
                            telescope.len(),
                            args.len()
                        ),
                    )));
                }
                // `fn(x..) => name(given.., x..)`.
                let given: Vec<TermRef> = args.into_iter().cloned().collect();
                let n = rest.len() as u32;
                let call = given.iter().fold(global(name), |f, a| app(f, shift(a, n)));
                let mut lam = (0..n).rev().fold(call, |f, i| app(f, var(i)));
                for (j, (mult, x, dom)) in rest.iter().enumerate().rev() {
                    let dom = subst_params(dom, &given, j as u32);
                    lam = mk(Term::Lam { mult: *mult, name: x.clone(), dom, body: lam, span });
                }
                self.lambda(cx, &lam, ty)
            }
            _ => Err(shown(err(
                E_FUNCTION_VALUE,
                span,
                "a function at run time must be a lambda, a parameter or the name of a function; write a lambda that does the choosing",
            ))),
        }
    }

    /// The parameters of a global function or constructor, each type in scope of the
    /// parameters before it.
    fn telescope(&self, name: &str) -> Option<Vec<(Mult, Name, TermRef)>> {
        let of = |ps: &[vow_core::Param]| ps.iter().map(|p| (p.mult, p.name.clone(), p.ty.clone())).collect::<Vec<_>>();
        match self.env.decl(name) {
            Some(Decl::Fn(f)) if !self.env.is_derived(name) => Some(of(&f.params)),
            Some(Decl::Extern(e)) => Some(of(&e.params)),
            Some(Decl::Data(d)) if *d.name != *name => {
                let bare = name.rsplit('.').next().unwrap_or(name);
                let c = d.ctors.iter().find(|c| &*c.name == bare)?;
                let mut out: Vec<_> = d.params.iter().map(|p| (Mult::Ghost, p.name.clone(), p.ty.clone())).collect();
                out.extend(of(&c.fields));
                Some(out)
            }
            _ => {
                let mut out = Vec::new();
                let mut t = self.env.global_type(name)?;
                while let Term::Pi { mult, name, dom, cod, .. } = &*t {
                    out.push((*mult, name.clone(), dom.clone()));
                    let next = cod.clone();
                    t = next;
                }
                Some(out)
            }
        }
    }

    fn lambda(&mut self, cx: &Cx, t: &TermRef, ty: &Rc<FuncTy>) -> LResult<Rc<FuncVal>> {
        let span = cx.span_or(t.span());
        let context = Context::of(&cx.entries, t);
        let term = context.rename(t, cx.entries.len());
        let mut mentioned = vec![false; cx.entries.len()];
        free_vars(t, 0, &mut |i| {
            if let Some(m) = cx.entries.len().checked_sub(1 + i as usize).and_then(|l| mentioned.get_mut(l)) {
                *m = true;
            }
        });
        let mut id = format!("{}{:?}", key(&term), ty);
        let mut entries = Vec::new();
        let mut captured = Vec::new();
        for &l in &context.levels {
            let e = &cx.entries[l];
            let ety = context.rename(&e.ty, l);
            let def = e.def.renamed(&context, l);
            id.push(';');
            id.push_str(&key(&ety));
            if let Some(v) = def.term() {
                id.push('=');
                id.push_str(&key(v));
            }
            let mut slot = Slot::Erased;
            if mentioned[l] {
                let first = captured.len();
                captured.extend(e.slot.locals());
                let locals = (first..captured.len()).map(local).collect();
                slot = e.slot.at(locals);
                let _ = match &e.slot {
                    Slot::Erased => Ok(()),
                    Slot::Local(x) => write!(id, "@{:?}", cx.locals[x.0 as usize]),
                    Slot::Func(f) => write!(id, "@{}", f.template),
                };
            }
            entries.push(Entry { name: e.name.clone(), ty: ety, def, slot, lin: e.lin, lent: e.lent, tested: None });
        }
        let borrows = self.borrowed_in(cx, t, 0, &mut Vec::new());
        if borrows.is_some() {
            id.push('!');
        }
        let template = match self.template_by_key.get(&id) {
            Some(i) => *i,
            None => {
                let mut params = Vec::new();
                let mut body = term;
                for _ in &ty.params {
                    let Term::Lam { mult, name, dom, body: inner, .. } = &*body else {
                        return Err(err(
                            E_FUNCTION_VALUE,
                            span,
                            format!("this lambda returns a function; give it all {} parameters", ty.params.len()),
                        )
                        .note(format!("term: {}", pretty(t, &cx.names()))));
                    };
                    params.push((*mult, name.clone(), dom.clone()));
                    let next = inner.clone();
                    body = next;
                }
                self.templates.push(Rc::new(Template {
                    entries,
                    captured: captured.iter().map(|l| cx.locals[l.0 as usize]).collect(),
                    params,
                    body,
                    ret: ty.ret,
                    span,
                    name: format!("{}.fn{}", cx.name, self.templates.len()),
                    borrows,
                }));
                self.sources.written_in.push(Default::default());
                self.template_by_key.insert(id, self.templates.len() - 1);
                self.templates.len() - 1
            }
        };
        self.sources.written_in[template].extend(self.lowering);
        Ok(Rc::new(FuncVal { template, captured, ty: ty.clone() }))
    }

    /// The parameter for the function value `f` in an instance made for it: its captures
    /// get the next locals.
    pub(crate) fn func_param(&self, f: &FuncVal, locals: &mut Vec<Ty>) -> Slot {
        let first = locals.len();
        locals.extend(&self.templates[f.template].captured);
        let captured = (first..locals.len()).map(local).collect();
        Slot::Func(Rc::new(FuncVal { template: f.template, captured, ty: f.ty.clone() }))
    }

    /// What `f` adds to the key of an instance.
    pub(crate) fn func_key(f: &FuncVal) -> String {
        format!("|&{}", f.template)
    }

    /// A call of the function value `f`.
    pub(crate) fn call_value(&mut self, cx: &mut Cx, f: &FuncVal, t: &TermRef, args: &[&TermRef], want: Rt, span: Span) -> LResult<Expr> {
        if args.len() != f.ty.params.len() {
            return Err(err(
                E_PARTIAL_APP,
                span,
                format!(
                    "this function takes {} arguments but is given {} here; calls at run time must be exactly saturated",
                    f.ty.params.len(),
                    args.len()
                ),
            )
            .note(format!("term: {}", pretty(t, &cx.names()))));
        }
        let mut pos = Vec::new();
        let mut funcs = Vec::new();
        for (a, (mult, rep)) in args.iter().zip(&f.ty.params) {
            pos.push(match rep {
                ParamRep::Ghost => ArgPos::Ghost,
                ParamRep::Erased => ArgPos::Erased,
                ParamRep::Value(t) => ArgPos::of(*mult, Some(*t)),
                ParamRep::Func(ty) => {
                    let v = self.func_value(cx, a, ty)?;
                    funcs.push(v.clone());
                    ArgPos::Func(v)
                }
            });
        }
        let (func, ret) = self.template_instance(f, &funcs)?;
        if ret != want {
            return Err(internal(span, "the result of a function value has another representation"));
        }
        let args: Vec<_> = args.iter().copied().zip(pos).collect();
        let mut all: Vec<Expr> = f.captured.iter().map(|l| Expr::Local(*l)).collect();
        self.with_args(cx, &args, false, |_, _, rest| {
            all.extend(rest);
            Ok(Expr::Call { func, args: all })
        })
    }

    /// The IR function for the template of `f`, given the functions `funcs` for its
    /// parameters of function type, and its result.
    pub(crate) fn template_instance(&mut self, f: &FuncVal, funcs: &[Rc<FuncVal>]) -> LResult<(FuncId, Rt)> {
        let template = self.templates[f.template].clone();
        let mut key = format!("&{}", f.template);
        for v in funcs {
            key.push_str(&Self::func_key(v));
        }
        if let Some(id) = self.func_by_key.get(&key) {
            return Ok((*id, template.ret));
        }
        let mut entries = template.entries.clone();
        let mut locals = template.captured.clone();
        let mut funcs = funcs.iter();
        for ((mult, name, dom), (_, rep)) in template.params.iter().zip(&f.ty.params) {
            let slot = match rep {
                ParamRep::Ghost | ParamRep::Erased => Slot::Erased,
                ParamRep::Value(ty) => {
                    locals.push(*ty);
                    Slot::Local(local(locals.len() - 1))
                }
                ParamRep::Func(_) => {
                    let v = funcs.next().ok_or_else(|| internal(template.span, "missing function argument"))?;
                    self.func_param(v, &mut locals)
                }
            };
            entries.push(Entry::new(name, dom, Def::Abstract, slot).bound(*mult));
        }
        let id = self.fns.reserve();
        self.sources.made.insert(id, nest::Made::Lambda(f.template));
        let sig = Sig {
            lends: false,
            body: template.body.clone(),
            span: template.span,
            entries,
            params: Vec::new(),
            locals,
            ret: template.ret,
            name: template.name.clone(),
        };
        self.sigs.insert(id, Rc::new(sig));
        self.func_by_key.insert(key, id);
        self.queue.push_back(id);
        Ok((id, template.ret))
    }

    /// What the function `f` is called in messages.
    pub(crate) fn template_name(&self, f: &FuncVal) -> &str {
        &self.templates[f.template].name
    }

    /// Whether `t` mentions a function value of a proc type. The kernel allows that only
    /// where it may be called.
    pub(crate) fn mentions_proc_value(&self, cx: &Cx, t: &Term) -> bool {
        let mut found = false;
        free_vars(t, 0, &mut |i| {
            if let Some(l) = cx.entries.len().checked_sub(1 + i as usize) {
                found |= matches!(&cx.entries[l].slot, Slot::Func(f) if f.ty.effects);
            }
        });
        found
    }
}

fn local(i: usize) -> LocalId {
    LocalId(u32::try_from(i).unwrap_or(u32::MAX))
}

impl Slot {
    /// The locals that hold the value.
    pub(crate) fn locals(&self) -> Vec<LocalId> {
        match self {
            Slot::Erased => Vec::new(),
            Slot::Local(l) => vec![*l],
            Slot::Func(f) => f.captured.clone(),
        }
    }

    /// The same value held in the locals `at` of another function, one for each of
    /// `locals()`.
    pub(crate) fn at(&self, at: Vec<LocalId>) -> Slot {
        match self {
            Slot::Erased => Slot::Erased,
            Slot::Local(_) => at.first().map_or(Slot::Erased, |l| Slot::Local(*l)),
            Slot::Func(f) => Slot::Func(Rc::new(FuncVal { template: f.template, captured: at, ty: f.ty.clone() })),
        }
    }
}
