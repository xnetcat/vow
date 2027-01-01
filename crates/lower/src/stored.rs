//! Stored functions: the builtins of `std/fun.vow` (docs/LANGUAGE.md 5.7).
//!
//! No address of code is ever a value. The whole program is known, so a stored function is
//! data: which `fun.new` of the program made it (its *maker*) and what that one holds. A call
//! is a call of one generated function that looks at the maker and calls the function that was
//! given to it, whose instance is known.
//!
//! - **Sets.** The makers that a call may meet are those of its *set*. A set is identified by how
//!   an argument and a result look at run time and not by their types as text: the caller of a
//!   function may have a `fun.Proc(Below(3), i64)` where the function itself has a
//!   `fun.Proc(Below(n), i64)`. A value argument never changes a representation (9.2), and what
//!   does change it has another set, so every value that reaches a call was made by its set.
//! - **Values.** A value is one word: `2 k + 1` when maker `k` holds nothing, else a pointer to a
//!   block `[k][environment][captures of the call][captures of the free]`, each flattened
//!   (`rt.rs`). A pointer is even.
//! - **When.** A maker is entered in its set where its `fun.new` is lowered, which also queues the
//!   instances of its two functions. The functions of the sets are written when the queue
//!   is empty: nothing is left then that could add a maker, and they need no new instance.
//!   Every maker belongs to a lambda of an instance of a function, so a program that needs
//!   endless makers needs endless instances (E3013).

use std::collections::HashMap;
use std::rc::Rc;

use vow_core::builtins::*;
use vow_core::{Decl, ExternDecl, FnDecl, FnKind, Mult, Span, Term, TermRef};
use vow_ir::{CtorDef, Expr, FuncId, LocalId, MatchArm, PrimOp, Ty, TypeDef, TypeId};

use crate::codes::*;
use crate::rt::{call, eq, if_, int, load, prim, Fb};
use crate::term::spine;
use crate::types::Declared;
use crate::{err, internal, ir, ArgPos, Cx, DataInst, LResult, Lowerer, Nf, Rt};

#[derive(Default)]
pub(crate) struct Stored {
    sets: Vec<Set>,
    by_key: HashMap<String, usize>,
}

/// The stored functions of one type, as far as types differ at run time.
struct Set {
    /// The type of the first one, for the names of the functions.
    shown: String,
    once: bool,
    arg: Rt,
    ret: Rt,
    makers: Vec<Maker>,
    by_key: HashMap<String, usize>,
    call: Option<FuncId>,
    drop: Option<FuncId>,
}

struct Maker {
    /// The value in the block, a type with one constructor: the number of the maker and `held`.
    /// `None` when there is no block.
    record: Option<TypeId>,
    /// The environment, if it exists at run time, what `call` captured and what `free` did.
    held: Vec<Ty>,
    /// How many of `held` are the environment, and how many belong to `call`.
    env: usize,
    captured: usize,
    call: FuncId,
    free: FuncId,
}

impl Lowerer<'_> {
    /// Whether `name` is a builtin type of stored functions. A program that does not import
    /// the module may declare that name itself.
    pub(crate) fn is_stored(&self, name: &str) -> bool {
        matches!(name, FUN_PROC | FUN_ONCE) && matches!(self.env.decl(name), Some(Decl::TypeConst(_)))
    }

    /// How values of the type `nf` look at run time, and a name for that: the builtin type, or
    /// the number of the data type. Equal types have equal names, whatever the values are that
    /// they mention.
    fn look(&mut self, nf: &Nf, span: Span, what: &str) -> LResult<(String, Rt)> {
        let rt = self.classify(nf, span, what)?;
        let name = match (rt, &**spine(&nf.term).0) {
            (None, _) => "-".to_string(),
            (Some(Ty::Data(t)), _) => format!("#{}", t.0),
            (_, Term::Global { name, .. }) => name.to_string(),
            _ => return Err(internal(span, "a type without a name")),
        };
        Ok((name, rt))
    }

    /// The set of the type `Proc(a, r)` or `Once(a, r)`; `a` and `r` are terms in scope of `cx`.
    fn stored_set(&mut self, cx: &Cx, once: bool, a: &TermRef, r: &TermRef, span: Span) -> LResult<usize> {
        let a = self.normalize_in(&cx.entries, a, span)?;
        let r = self.normalize_in(&cx.entries, r, span)?;
        let (ka, arg) = self.look(&a, span, "the argument of a stored function")?;
        let (kr, ret) = self.look(&r, span, "the result of a stored function")?;
        let key = format!("{once}|{ka}|{kr}");
        if let Some(i) = self.stored.by_key.get(&key) {
            return Ok(*i);
        }
        let shown = format!("{}, {}", a.show(), r.show());
        self.stored.sets.push(Set { shown, once, arg, ret, makers: Vec::new(), by_key: HashMap::new(), call: None, drop: None });
        self.stored.by_key.insert(key, self.stored.sets.len() - 1);
        Ok(self.stored.sets.len() - 1)
    }

    pub(crate) fn lower_stored(&mut self, cx: &mut Cx, e: &ExternDecl, args: &[&TermRef], want: Rt, span: Span) -> LResult<Expr> {
        let name = &*e.name;
        let unknown = || internal(span, format!("the builtin `{name}` has no implementation for this signature"));
        let arity = match name {
            FUN_NEW | FUN_ONCE_NEW => 6,
            FUN_CALL | FUN_RUN => 4,
            FUN_DROP | FUN_DROP_ONCE => 3,
            _ => return Err(unknown()),
        };
        let ghosts = if arity == 6 { 3 } else { 2 };
        let as_expected = e.params.iter().enumerate().all(|(i, p)| (p.mult == Mult::Ghost) == (i < ghosts));
        if args.len() != arity || e.params.len() != arity || !as_expected {
            return Err(unknown());
        }
        let once = matches!(name, FUN_ONCE_NEW | FUN_RUN | FUN_DROP_ONCE);
        let set = self.stored_set(cx, once, args[ghosts - 2], args[ghosts - 1], span)?;
        if arity == 6 {
            return self.lower_maker(cx, e, args, set, want, span);
        }
        let (arg, ret) = (self.stored.sets[set].arg, self.stored.sets[set].ret);
        let mut passed = vec![(args[2], ArgPos::Passed(Some(Ty::I64)))];
        let func = if arity == 4 {
            if ret != want {
                return Err(internal(span, "the result of a stored function has another representation"));
            }
            passed.push((args[3], ArgPos::of(e.params[3].mult, arg)));
            let fns = &mut self.fns;
            *self.stored.sets[set].call.get_or_insert_with(|| fns.reserve())
        } else {
            let fns = &mut self.fns;
            *self.stored.sets[set].drop.get_or_insert_with(|| fns.reserve())
        };
        self.with_args(cx, &passed, false, |_, _, args| Ok(call(func, args)))
    }

    /// `fun.new` and `fun.once`: enters the maker in its set and makes the value.
    fn lower_maker(&mut self, cx: &mut Cx, e: &ExternDecl, args: &[&TermRef], set: usize, want: Rt, span: Span) -> LResult<Expr> {
        if want != Some(Ty::I64) {
            return Err(internal(span, "a stored function is one word"));
        }
        // The two functions, as for a function of the program with these parameters.
        let like = FnDecl {
            assumes: Vec::new(),
            limits: Vec::new(),
            kind: FnKind::Proc,
            name: e.name.clone(),
            params: e.params.clone(),
            ret: e.ret.clone(),
            body: e.ret.clone(),
            export: false,
            compile: false,
            constant: false,
            member: None,
            decreases: None,
            ends: vow_core::Ends::Unsaid,
            span: e.span,
            lends: None,
        };
        let mut open = Vec::new();
        let params = loop {
            if let Some(p) = self.func_params(&like, cx, args, &mut open, span)? {
                break p;
            }
        };
        let env = self.rt_of(&params.entries[..params.before + 3], &e.params[3].ty, span, "the environment of a stored function")?;
        let (Some(run), Some(free)) = (params.funcs[4].clone(), params.funcs[5].clone()) else {
            return Err(internal(span, "a stored function without its functions"));
        };
        for f in [&run, &free] {
            self.may_be_kept(cx, f, span, &format!("`{}`", e.name))?;
        }
        let taken: Vec<Ty> = run.captured.iter().chain(&free.captured).map(|l| cx.locals[l.0 as usize]).collect();
        let key = format!("{env:?}{}{}", Self::func_key(&run), Self::func_key(&free));
        let maker = match self.stored.sets[set].by_key.get(&key) {
            Some(k) => *k,
            None => {
                let (call, ret) = self.template_instance(&run, &[])?;
                let (drop, unit) = self.template_instance(&free, &[])?;
                if ret != self.stored.sets[set].ret || unit != Some(Ty::Unit) {
                    return Err(internal(span, "the result of a stored function has another representation"));
                }
                let held: Vec<Ty> = env.into_iter().chain(taken).collect();
                let record = match held.iter().all(|t| *t == Ty::Unit) {
                    true => None,
                    false => Some(self.record(&held, span)?),
                };
                let s = &mut self.stored.sets[set];
                s.makers.push(Maker { record, env: usize::from(env.is_some()), captured: run.captured.len(), held, call, free: drop });
                s.by_key.insert(key, s.makers.len() - 1);
                s.makers.len() - 1
            }
        };
        let k = i64::try_from(maker).map_err(|_| internal(span, "too many stored functions"))?;
        let record = self.stored.sets[set].makers[maker].record;
        let held = [(args[3], ArgPos::of(e.params[3].mult, env)), (args[4], ArgPos::Func(run)), (args[5], ArgPos::Func(free))];
        // Without a block the values held are units, which still have to be evaluated.
        self.with_args(cx, &held, record.is_none(), |l, _, args| match record {
            None => Ok(int(2 * k + 1)),
            Some(ty) => {
                let fields = std::iter::once(int(k)).chain(args).collect();
                Ok(call(l.fns.box_fn(&l.types, ty), vec![Expr::Ctor { ty, ctor: 0, args: fields }]))
            }
        })
    }

    /// The type of what a block holds. It is no type of the program, so nothing but this module
    /// builds or takes apart a value of it.
    fn record(&mut self, held: &[Ty], span: Span) -> LResult<TypeId> {
        let fields: Vec<Ty> = std::iter::once(Ty::I64).chain(held.iter().copied()).collect();
        let key = ("<stored function>".to_string(), vec![fields.iter().map(|t| Some(*t)).collect::<Vec<Rt>>()]);
        if let Some(t) = self.type_by_layout.get(&key) {
            return Ok(*t);
        }
        let ctor = CtorDef { name: "held".into(), fields: fields.clone() };
        let Some(id) =
            self.types.add(TypeDef { name: key.0.clone(), ctors: vec![ctor] }, &Declared { in_blocks: true, ..Declared::default() })
        else {
            let most = vow_backend::limits::MAX_VALUE_SLOTS;
            return Err(err(E_LIMIT, span, format!("what this stored function holds takes more than {most} slots of 8 bytes"))
                .note("put large data in an `Array` or a vector"));
        };
        if self.types.layout(id).fields[0][0].at != 0 {
            return Err(internal(span, "the number of a stored function is not at the start of its block"));
        }
        self.insts.push(Rc::new(DataInst {
            fields: key.1.clone(),
            boxed: vec![vec![false; fields.len()]],
            ctor_names: vec!["held".into()],
            data: key.0.as_str().into(),
        }));
        self.type_by_layout.insert(key, id);
        Ok(id)
    }

    /// Writes the functions of all sets. Nothing may be lowered after this.
    pub(crate) fn finish_stored(&mut self) {
        for set in std::mem::take(&mut self.stored.sets) {
            let kind = if set.once { FUN_ONCE } else { FUN_PROC };
            if let Some(id) = set.call {
                let name = format!("{}({})", if set.once { FUN_RUN } else { FUN_CALL }, set.shown);
                let params: Vec<Ty> = std::iter::once(Ty::I64).chain(set.arg).collect();
                let mut fb = Fb::new(&params);
                let arg = set.arg.map(|_| fb.p(1));
                let body = self.by_maker(&mut fb, &set.makers, ir(set.ret), set.once, &|m, held| {
                    let (env, rest) = held.split_at(m.env);
                    let args = rest[..m.captured].iter().chain(env).cloned().chain(arg.clone());
                    call(m.call, args.collect())
                });
                self.fns.define(id, fb.finish(&name, ir(set.ret), body));
            }
            if let Some(id) = set.drop {
                let mut fb = Fb::new(&[Ty::I64]);
                let body = self.by_maker(&mut fb, &set.makers, Ty::Unit, true, &|m, held| {
                    let (env, rest) = held.split_at(m.env);
                    call(m.free, rest[m.captured..].iter().chain(env).cloned().collect())
                });
                self.fns.define(id, fb.finish(&format!("drop {kind}({})", set.shown), Ty::Unit, body));
            }
        }
    }

    /// Finds out which of `makers` made the value in the first parameter, and does `leaf` with
    /// what it holds. `owned`: the block is freed first.
    fn by_maker(&mut self, fb: &mut Fb, makers: &[Maker], result: Ty, owned: bool, leaf: &dyn Fn(&Maker, &[Expr]) -> Expr) -> Expr {
        let f = fb.p(0);
        let mut arms = Vec::new();
        for m in makers {
            arms.push(match m.record {
                None => leaf(m, &vec![Expr::Unit; m.held.len()]),
                Some(ty) => {
                    let get = if owned { self.fns.unbox_fn(&self.types, ty) } else { self.fns.peek_fn(&self.types, ty) };
                    let binders: Vec<LocalId> = std::iter::once(Ty::I64).chain(m.held.iter().copied()).map(|t| fb.fresh(t)).collect();
                    let held: Vec<Expr> = binders[1..].iter().map(|l| Expr::Local(*l)).collect();
                    let body = leaf(m, &held);
                    Expr::Match { scrut: Box::new(call(get, vec![f.clone()])), ty, arms: vec![MatchArm { binders, body }], result }
                }
            });
        }
        let blocks = makers.iter().filter(|m| m.record.is_some()).count();
        let number = match blocks {
            // No program gets here: it would need a value that nothing made.
            _ if makers.is_empty() => return call(self.fns.never(result), Vec::new()),
            _ if makers.len() == 1 => return arms.remove(0),
            0 => prim(PrimOp::ShrU, vec![f, int(1)]),
            n if n == makers.len() => load(f),
            _ => if_(eq(prim(PrimOp::And, vec![f.clone(), int(1)]), int(0)), load(f.clone()), prim(PrimOp::ShrU, vec![f, int(1)]), Ty::I64),
        };
        fb.let_(Ty::I64, number, |_, k| choose(&k, 0, arms, result))
    }
}

/// The one of `arms` for the number `k`, which is that of the first plus its place.
fn choose(k: &Expr, first: i64, mut arms: Vec<Expr>, result: Ty) -> Expr {
    if arms.len() == 1 {
        return arms.remove(0);
    }
    let upper = arms.split_off(arms.len() / 2);
    let mid = first + arms.len() as i64;
    let below = prim(PrimOp::Lt, vec![k.clone(), int(mid)]);
    if_(below, choose(k, first, arms, result), choose(k, mid, upper, result), result)
}
