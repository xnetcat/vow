//! Which terms are equal, with a proof of each equation: the congruence closure that `search` works on.
//!
//! A **node** is a term in the context of a goal: a side of an equation, or a part of one that a function is applied to or a
//! `match` looks at. An **edge** joins two nodes that are equal and says why. The edges make a forest, so there is one path
//! between two nodes of a class, and a proof of their equation follows it.
//!
//! What makes two nodes equal:
//! - an equation in scope;
//! - the same function of equal arguments; proofs that a truth value is `true` or `false` count as equal, which they are;
//! - a `match`, and a call that computes to one, whose scrutinee is equal to a constructor, and the arm for it;
//! - equal constructors have equal fields, and a `true` that is equal to `false` proves anything;
//! - what the arithmetic solver finds from the facts in scope and the equations of numbers and truth values found so far;
//! - a lemma (`search`).
//!
//! The proofs are terms, a list of steps that become `ghost let`s, where a later one may use those before it. The kernel checks them
//! like the rest of the program. So a mistake in here cannot make it accept something false; it can only lose a proof.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_arith::Fact;
use vow_core::builtins::{BOOL, BOOL_FALSE, BOOL_TRUE, I64};
use vow_core::{DataDecl, Name, Span, Term, TermRef};

use crate::auto::{self, is_global, Atoms};
use crate::build::{self, Applied, Changed};
use crate::check::{Checker, Ctx, Mode, Pos};
use crate::globals::{data_decl, Fast, Kind};
use crate::hash::term_bytes;
use crate::term_util::{app, global, has_var, map_free, mk, shift, tree_size, unshift, var};
use crate::value::{vglobal, vvar, Head, Stuck, Val, V};

/// The nodes of one goal.
const MAX_NODES: usize = 600;
/// Of those, the ones that the facts in scope may take before the search starts.
const MAX_GIVEN: usize = 400;
/// The nodes of one term.
const MAX_TERM: usize = 20_000;
/// The nodes of the terms of all nodes, in bytes of their keys: about 15 for each. In `f(f(f(x)))` the term of each call has those of
/// the calls in it.
const MAX_BYTES: usize = 4_000_000;
/// Questions to the solver for one goal, and the work on each.
const MAX_ASKED: usize = 96;
const MAX_WORK: u64 = 8_000;
/// After so many questions that took all of this work and had no answer a search gives up: one that finds a proof has hardly any. The
/// second number is for a declaration that is tried again.
const MAX_OPEN: u32 = 6;
const MAX_OPEN_AGAIN: u32 = 2;
/// How deep a term is put together from what its parts are equal to, and of how many calls.
const MAX_SHORTEST: usize = 12;
const MAX_SHORTEST_CALLS: usize = 500;
/// Variables from here on stand for the steps of the proof.
const STEP: u32 = 1 << 30;

/// What an argument of a function is for the closure.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Role {
    /// A value, which may be replaced by an equal one.
    Value,
    /// A value that the type of a later argument or of the result mentions.
    Index,
    /// A type, a function or a proof that is not a `Proof`.
    Fixed,
    /// A proof that a truth value is `true`, or `false`. Any two are equal.
    Proof,
}

/// The parameters of what is applied to a number of arguments, each in scope of the ones before it, and the type of the result
/// in scope of all of them. For a variable they are in the context of the goal, too.
pub(crate) struct Function {
    pub head: TermRef,
    pub name: Option<Name>,
    pub key: Rc<[u8]>,
    pub params: Vec<TermRef>,
    pub roles: Vec<Role>,
    proofs: Vec<bool>,
    pub result: TermRef,
}

pub(crate) struct Call {
    pub f: Rc<Function>,
    pub args: Vec<TermRef>,
    pub vals: Vec<V>,
    /// The nodes of the values among `args`.
    pub kids: Vec<Option<usize>>,
}

/// A stuck `match`, or the call whose value it is.
pub(crate) struct Choice {
    pub m: Rc<Stuck>,
    pub scrut: usize,
}

pub(crate) struct Node {
    pub t: TermRef,
    pub v: V,
    pub ty: TermRef,
    pub tyv: V,
    pub call: Option<Call>,
    pub choice: Option<Choice>,
    /// For a `match` that is no call: what it is without its scrutinee.
    rest: Option<Rc<[u8]>>,
    /// The constructor of its data type that made it.
    pub ctor: Option<(Name, usize)>,
    /// The goal has it, or it came of something in the goal.
    pub of_goal: bool,
    /// It was replaced by what it computes to.
    pub reduced: bool,
    /// The facts that the `auto`s in it take.
    needs: Rc<[Need]>,
}

/// A fact that the solver proved from those in scope and the first `upto` of `derived`.
#[derive(Clone)]
pub(crate) struct Need {
    goal: Fact,
    upto: usize,
}

/// An argument of a lemma.
#[derive(Clone)]
pub(crate) enum Arg {
    Term(TermRef),
    Auto(Need),
    /// The equation of two nodes that are in one class.
    Same(usize, usize),
}

#[derive(Clone)]
pub(crate) enum Why {
    /// A term that proves it.
    Given(TermRef),
    /// `auto`.
    Solver(Need),
    /// The body of a function: an edge from a node to itself, for the solver.
    Computes,
    /// The same function of equal arguments, or two `match`es that differ in the scrutinee.
    Parts,
    /// The scrutinee is this `true` or `false`.
    Decided(usize, bool),
    /// The scrutinee is this constructor.
    Opened(usize),
    /// The argument of this number is this constructor.
    Unfolded(usize, usize),
    /// Two equal constructors, and which field.
    Field(usize, usize, usize),
    /// A lemma for these arguments; the needs are what it takes for a call of the function that is being checked.
    Lemma(TermRef, Vec<Arg>, Vec<Need>),
}

struct Edge {
    a: usize,
    b: usize,
    why: Why,
}

pub(crate) struct Closure<'c, 'g> {
    pub ck: &'c Checker<'g>,
    pub ctx: &'c Ctx,
    pub span: Span,
    functions: HashMap<(Vec<u8>, usize), Option<Rc<Function>>, Fast>,
    /// The types of what is applied and neither a global nor a variable: a field that is a function.
    heads: HashMap<Vec<u8>, Option<V>, Fast>,
    pub nodes: Vec<Node>,
    ids: HashMap<Vec<u8>, usize, Fast>,
    /// How many nodes are being added now, one for a part of the other.
    around: usize,
    /// The length of the keys of all that was added.
    bytes: usize,
    /// The class of a node, and the node of a class that a constructor made.
    rep: Vec<usize>,
    made: Vec<Option<usize>>,
    up: Vec<Option<(usize, usize)>>,
    edges: Vec<Edge>,
    /// Two different constructors that are equal.
    pub clash: Option<(usize, usize)>,
    atoms: Atoms<'g>,
    facts: Vec<Fact>,
    /// Equations of numbers and truth values that the solver would not find by itself.
    derived: Vec<(Fact, usize)>,
    asked: usize,
    pub truth: [usize; 2],
    /// What nodes that are made now need.
    pub needs: Rc<[Need]>,
    ready: HashSet<usize, Fast>,
    steps: Vec<(TermRef, TermRef)>,
    step_of: HashMap<usize, u32, Fast>,
    explained: HashMap<(usize, usize), TermRef, Fast>,
}

impl<'c, 'g> Closure<'c, 'g> {
    pub fn new(ck: &'c Checker<'g>, ctx: &'c Ctx, span: Span) -> Option<Self> {
        let mut c = Closure {
            ck,
            ctx,
            span,
            functions: HashMap::default(),
            heads: HashMap::default(),
            nodes: Vec::new(),
            ids: HashMap::default(),
            around: 0,
            bytes: 0,
            rep: Vec::new(),
            made: Vec::new(),
            up: Vec::new(),
            edges: Vec::new(),
            clash: None,
            atoms: Atoms::new(ck.ev.g),
            facts: Vec::new(),
            derived: Vec::new(),
            asked: 0,
            truth: [0, 0],
            needs: Rc::from([]),
            ready: HashSet::default(),
            steps: Vec::new(),
            step_of: HashMap::default(),
            explained: HashMap::default(),
        };
        c.truth = [c.add(&vglobal(BOOL_FALSE), &vglobal(BOOL), false)?, c.add(&vglobal(BOOL_TRUE), &vglobal(BOOL), false)?];
        Some(c)
    }

    /// The equations in scope, the nearest first, and the facts among them.
    pub fn assume_context(&mut self) {
        let d = self.ctx.depth();
        for r in self.ctx.ran.iter().rev() {
            if let Some(f) = self.write(&r.fact).and_then(|t| auto::fact(&t, &mut self.atoms)) {
                self.facts.push(f);
            }
        }
        for (l, ty) in self.ctx.tys.iter().enumerate().rev() {
            let Val::Eq(a, x, y) = &**ty else { continue };
            if let Some(f) = self.write(ty).and_then(|t| auto::fact(&t, &mut self.atoms)) {
                self.facts.push(f);
            }
            if self.nodes.len() >= MAX_GIVEN {
                continue;
            }
            if let (Some(x), Some(y)) = (self.add(x, a, false), self.add(y, a, false)) {
                self.merge(x, y, Why::Given(var(u32::try_from(d - 1 - l).unwrap_or(u32::MAX))));
            }
        }
    }

    pub fn depth(&self) -> usize {
        self.ctx.depth()
    }

    /// `v` as a term, with calls that are stuck written as calls.
    pub fn write(&self, v: &V) -> Option<TermRef> {
        self.write_at(self.depth(), v)
    }

    pub fn write_at(&self, depth: usize, v: &V) -> Option<TermRef> {
        self.ck.ev.folding(&[], &[], false, || self.ck.ev.quote_max(depth, v, MAX_TERM))
    }

    /// The value of `t`, a term in the context of the goal.
    pub fn eval(&self, t: &Term) -> V {
        self.ck.ev.eval(&self.ctx.env, t)
    }

    pub fn same(&self, a: usize, b: usize) -> bool {
        self.rep[a] == self.rep[b]
    }

    /// The nodes that are equal to `a`.
    pub fn class(&self, a: usize) -> impl Iterator<Item = usize> + use<'_, 'c, 'g> {
        let r = self.rep[a];
        (0..self.nodes.len()).filter(move |i| self.rep[*i] == r)
    }

    /// The node in the class of `a` that a constructor made.
    pub fn made(&self, a: usize) -> Option<usize> {
        self.made[self.rep[a]]
    }

    /// The value of the node `i` in the shortest way that is known: what a constructor made, or a call that does not compute.
    pub fn shortest(&self, i: usize) -> TermRef {
        self.shortest_within(i, &mut Vec::new(), &mut { MAX_SHORTEST_CALLS })
    }

    /// `above`: the classes that this is a part of. A part of itself, as in `n = node(n, n)`, has no shortest way and stays as it is.
    fn shortest_within(&self, i: usize, above: &mut Vec<usize>, left: &mut usize) -> TermRef {
        let class = self.rep[i];
        if above.contains(&class) || *left == 0 {
            return self.nodes[i].t.clone();
        }
        let size = |j: &usize| tree_size(&self.nodes[*j].t, u64::from(u32::MAX));
        let open = self.class(i).filter(|j| !self.nodes[*j].reduced).min_by_key(size);
        let n = &self.nodes[self.made(i).or(open).unwrap_or(i)];
        let Some(call) = n.call.as_ref().filter(|_| above.len() < MAX_SHORTEST) else { return n.t.clone() };
        *left -= 1;
        above.push(class);
        let args = call.args.iter().zip(&call.kids).zip(&call.f.roles).map(|((a, kid), role)| match (kid, role) {
            (Some(k), Role::Value) => self.shortest_within(*k, above, left),
            _ => a.clone(),
        });
        let whole = args.fold(call.f.head.clone(), app);
        above.pop();
        whole
    }

    /// The node of `v`, which has the type `ty`.
    pub fn add(&mut self, v: &V, ty: &V, of_goal: bool) -> Option<usize> {
        self.around += 1;
        let i = self.add_here(v, ty, of_goal);
        self.around -= 1;
        i
    }

    fn add_here(&mut self, v: &V, ty: &V, of_goal: bool) -> Option<usize> {
        let t = self.write(v)?;
        let key = term_bytes(&t);
        if let Some(&i) = self.ids.get(&key) {
            if of_goal {
                self.mark(i);
            }
            return Some(i);
        }
        // Each call around this one needs a node, too, and holds what it wrote until then.
        self.bytes += key.len();
        if self.nodes.len() + self.around > MAX_NODES || self.bytes > MAX_BYTES {
            return None;
        }
        let written = self.write(ty)?;
        let (mut call, mut choice, mut rest, mut ctor) = (None, None, None, None);
        if let Val::Neu(h, args) = &**v {
            match h {
                Head::Global(name) => {
                    ctor = self.constructor(name, args.len());
                    if !args.is_empty() {
                        call = Some(self.call(&global(name), args, of_goal)?);
                    }
                }
                Head::Var(l) if !args.is_empty() => {
                    let head = var(u32::try_from(self.depth().checked_sub(l + 1)?).ok()?);
                    call = Some(self.call(&head, args, of_goal)?);
                }
                Head::Match(m) if !args.is_empty() => {
                    let head = Rc::new(Val::Neu(h.clone(), Vec::new()));
                    let head = self.write(&head)?;
                    self.add(&m.scrut, &m.scrut_ty, of_goal)?;
                    call = Some(self.call(&head, args, of_goal)?);
                }
                Head::Match(m) => {
                    if let Some((name, args)) = &m.call {
                        call = Some(self.call(&global(name), args, of_goal)?);
                    } else if let Term::Match { scrut_ty, motive, arms, borrow, span, eq_name, .. } = &*t {
                        if eq_name.is_none() {
                            let (scrut_ty, motive, arms) = (scrut_ty.clone(), motive.clone(), arms.clone());
                            let scrut = mk(Term::Own { span: *span });
                            let t = Term::Match { scrut, scrut_ty, eq_name: None, motive, arms, borrow: *borrow, span: *span };
                            rest = Some(term_bytes(&t).into());
                        }
                    }
                    choice = Some(Choice { m: m.clone(), scrut: self.add(&m.scrut, &m.scrut_ty, of_goal)? });
                }
                _ => {}
            }
        }
        if self.nodes.len() >= MAX_NODES {
            return None;
        }
        let i = self.nodes.len();
        self.ids.insert(key, i);
        self.made.push(ctor.is_some().then_some(i));
        let (v, tyv, needs) = (v.clone(), ty.clone(), self.needs.clone());
        self.nodes.push(Node { t, v, ty: written, tyv, call, choice, rest, ctor, of_goal, reduced: false, needs });
        self.rep.push(i);
        self.up.push(None);
        Some(i)
    }

    /// Notes that the goal has the node `i`.
    fn mark(&mut self, i: usize) {
        if self.nodes[i].of_goal {
            return;
        }
        self.nodes[i].of_goal = true;
        let kids = self.nodes[i].call.iter().flat_map(|c| c.kids.iter().flatten().copied());
        let parts: Vec<usize> = kids.chain(self.nodes[i].choice.as_ref().map(|c| c.scrut)).collect();
        parts.into_iter().for_each(|k| self.mark(k));
    }

    fn constructor(&self, name: &Name, args: usize) -> Option<(Name, usize)> {
        let Kind::Ctor { data, bare, params, fields, .. } = &self.ck.ev.g.get(name)?.kind else { return None };
        let i = self.data(data)?.ctors.iter().position(|c| c.name == *bare)?;
        (args == params + fields).then(|| (data.clone(), i))
    }

    pub fn data(&self, name: &str) -> Option<&'g DataDecl> {
        self.ck.ev.g.get(name).and_then(data_decl)
    }

    fn call(&mut self, head: &TermRef, args: &[V], of_goal: bool) -> Option<Call> {
        let f = self.function(head, args.len())?;
        let mut ty = self.type_of(head)?;
        let (mut kids, mut terms) = (Vec::new(), Vec::new());
        for (a, role) in args.iter().zip(&f.roles) {
            let Val::Pi(_, _, dom, c) = &*ty else { return None };
            let value = matches!(role, Role::Value | Role::Index);
            kids.push(if value { Some(self.add(a, dom, of_goal)?) } else { None });
            terms.push(self.write(a)?);
            ty = self.ck.ev.inst(c, a.clone());
        }
        Some(Call { f, args: terms, vals: args.to_vec(), kids })
    }

    fn type_of(&mut self, head: &Term) -> Option<V> {
        match head {
            Term::Global { name, .. } => Some(self.ck.ev.g.get(name)?.ty.clone()),
            Term::Var { idx, .. } => Some(self.ctx.tys.get(self.depth().checked_sub(*idx as usize + 1)?)?.clone()),
            _ => {
                let key = term_bytes(head);
                if let Some(known) = self.heads.get(&key) {
                    return known.clone();
                }
                let ty = self.ck.for_search().infer(&mut self.ctx.clone(), head, Mode::Ghost, Pos::Other).ok().map(|(_, ty)| ty);
                self.heads.insert(key, ty.clone());
                ty
            }
        }
    }

    /// How many parameters `head` has.
    pub fn arity(&mut self, head: &Term) -> Option<usize> {
        let (mut ty, mut n) = (self.type_of(head)?, 0);
        while let Val::Pi(_, _, _, rest) = &*ty {
            ty = self.ck.ev.inst(rest, vvar(self.depth() + n));
            n += 1;
        }
        Some(n)
    }

    /// How many equations were found.
    pub fn joined(&self) -> usize {
        self.edges.len()
    }

    /// What `head` is applied to `n` arguments.
    pub fn function(&mut self, head: &TermRef, n: usize) -> Option<Rc<Function>> {
        let key = (term_bytes(head), n);
        if let Some(f) = self.functions.get(&key) {
            return f.clone();
        }
        let f = self.new_function(head, n, key.0.clone().into()).map(Rc::new);
        self.functions.insert(key, f.clone());
        f
    }

    fn new_function(&mut self, head: &TermRef, n: usize, key: Rc<[u8]>) -> Option<Function> {
        let (name, outside) = match &**head {
            Term::Global { name, .. } => (Some(name.clone()), 0),
            _ => (None, self.depth()),
        };
        let mut ty = self.type_of(head)?;
        let mut params = Vec::new();
        for i in 0..n {
            let Val::Pi(_, _, dom, c) = &*ty else { return None };
            params.push(self.write_at(outside + i, dom)?);
            ty = self.ck.ev.inst(c, vvar(outside + i));
        }
        let result = self.write_at(outside + n, &ty)?;
        let mut roles: Vec<Role> = params.iter().map(|p| role(p)).collect();
        let mentioned = |i: usize, by: usize| u32::try_from(by - 1 - i).ok();
        for i in (0..n).filter(|i| roles[*i] == Role::Value).collect::<Vec<_>>() {
            let later = (i + 1..n).filter(|k| roles[*k] != Role::Proof).any(|k| mentioned(i, k).is_some_and(|x| has_var(&params[k], x)));
            if later || mentioned(i, n).is_some_and(|x| has_var(&result, x)) {
                roles[i] = Role::Index;
            }
        }
        let proofs = roles.iter().map(|r| *r == Role::Proof).collect();
        Some(Function { head: head.clone(), name, key, params, roles, proofs, result })
    }

    /// Two nodes with the same signature are equal.
    fn signature(&self, i: usize) -> Option<Vec<u8>> {
        let n = &self.nodes[i];
        let mut out = Vec::new();
        let mut put = |tag: u8, b: &[u8]| {
            out.push(tag);
            out.extend_from_slice(&b.len().to_le_bytes());
            out.extend_from_slice(b);
        };
        if let Some(c) = &n.call {
            put(0, &c.f.key);
            for ((role, arg), kid) in c.f.roles.iter().zip(&c.args).zip(&c.kids) {
                match (role, kid) {
                    (Role::Proof, _) => put(1, &[]),
                    (Role::Value, Some(k)) => put(2, &self.rep[*k].to_le_bytes()),
                    _ => put(3, &term_bytes(arg)),
                }
            }
            return Some(out);
        }
        let (rest, choice) = (n.rest.as_ref()?, n.choice.as_ref()?);
        put(4, rest);
        put(2, &self.rep[choice.scrut].to_le_bytes());
        Some(out)
    }

    /// Makes one class of those of `a` and `b`, which are equal because of `why`.
    pub fn merge(&mut self, a: usize, b: usize, why: Why) -> bool {
        if self.same(a, b) {
            return false;
        }
        let known = match &why {
            // The solver has these already, or sees them.
            Why::Given(_) | Why::Solver(_) => true,
            Why::Parts => self.nodes[a].call.as_ref().and_then(|c| c.f.name.as_ref()).is_some_and(|n| self.is_operation(n)),
            _ => false,
        };
        let edge = self.edges.len();
        self.edges.push(Edge { a, b, why });
        if !known {
            let (a, b) = (&self.nodes[a], &self.nodes[b]);
            if is_global(&a.ty, I64) || is_global(&a.ty, BOOL) {
                if let Some(f) = auto::fact(&build::eq(&a.ty, &a.t, &b.t), &mut self.atoms) {
                    self.derived.push((f, edge));
                }
            }
        }
        // The path from `a` to its root turns around, and `a` hangs below `b`.
        let mut next = Some((b, edge));
        let mut at = a;
        while let Some(link) = next {
            let before = self.up[at].replace(link);
            next = before.map(|(_, e)| (at, e));
            at = before.map_or(at, |(p, _)| p);
        }
        let (from, to) = (self.rep[a], self.rep[b]);
        self.rep.iter_mut().filter(|r| **r == from).for_each(|r| *r = to);
        match (self.made[from], self.made[to]) {
            (Some(x), Some(y)) => self.equal_constructors(x, y),
            (Some(x), None) => self.made[to] = Some(x),
            _ => {}
        }
        true
    }

    pub fn is_operation(&self, name: &str) -> bool {
        matches!(self.ck.ev.g.get(name).map(|g| &g.kind), Some(Kind::Builtin(_)))
    }

    fn equal_constructors(&mut self, x: usize, y: usize) {
        let (Some((_, i)), Some((_, j))) = (&self.nodes[x].ctor, &self.nodes[y].ctor) else { return };
        if i != j {
            self.clash = self.clash.or(Some((x, y)));
            return;
        }
        let (Some(a), Some(b)) = (&self.nodes[x].call, &self.nodes[y].call) else { return };
        let pairs: Vec<_> = a.kids.iter().zip(&b.kids).enumerate().filter_map(|(k, (a, b))| Some((k, (*a)?, (*b)?))).collect();
        for (k, a, b) in pairs {
            if term_bytes(&self.nodes[a].ty) == term_bytes(&self.nodes[b].ty) {
                self.merge(a, b, Why::Field(x, y, k));
            }
        }
    }

    /// Everything that follows without the solver.
    pub fn close(&mut self) {
        loop {
            let mut changed = false;
            let mut seen: HashMap<Vec<u8>, usize, Fast> = HashMap::default();
            for i in 0..self.nodes.len() {
                let Some(s) = self.signature(i) else { continue };
                let first = *seen.entry(s).or_insert(i);
                changed |= first != i && self.merge(i, first, Why::Parts);
            }
            for i in 0..self.nodes.len() {
                changed |= self.reduce(i);
            }
            if !changed || self.clash.is_some() || self.ck.ev.budget.spent() {
                return;
            }
        }
    }

    /// Joins `i` with what it computes to, when a constructor is known that it is stuck on.
    fn reduce(&mut self, i: usize) -> bool {
        if self.nodes[i].reduced {
            return false;
        }
        let Some((v, why)) = self.computed(i) else { return false };
        self.nodes[i].reduced = true;
        let (ty, of_goal) = (self.nodes[i].tyv.clone(), self.nodes[i].of_goal);
        self.add(&v, &ty, of_goal).is_some_and(|new| self.merge(i, new, why))
    }

    fn computed(&self, i: usize) -> Option<(V, Why)> {
        let n = &self.nodes[i];
        if let Some(Choice { m, scrut }) = &n.choice {
            let by = self.made(*scrut)?;
            let (data, k) = self.nodes[by].ctor.clone()?;
            let ctor = &self.data(&data)?.ctors[k];
            let arm = m.arms.iter().find(|a| a.ctor == ctor.name)?;
            if &*data == BOOL {
                let proof = m.eq_name.as_ref().map(|_| Rc::new(Val::Neu(Head::Auto, Vec::new())));
                let v = self.ck.ev.inst_n(&arm.body, proof.as_slice());
                return Some((v, Why::Decided(by, &*ctor.name == "true")));
            }
            let fields = match &self.nodes[by].call {
                Some(c) => c.vals.get(c.vals.len() - ctor.fields.len()..)?,
                None => &[],
            };
            let mut vals = fields.to_vec();
            if m.eq_name.is_some() {
                // The arm does not use it (`opened`), so any value will do.
                vals.push(vglobal(BOOL_TRUE));
            }
            self.opened(m)?;
            return Some((self.ck.ev.inst_n(&arm.body, &vals), Why::Opened(by)));
        }
        let c = n.call.as_ref()?;
        let Kind::Fn { body: Some(_), rec_arg: Some(at), .. } = &self.ck.ev.g.get(c.f.name.as_ref()?)?.kind else { return None };
        let by = self.made((*c.kids.get(*at)?)?)?;
        // No proof is about what changes: it would have to be one for the constructor.
        let changes = |k: usize| u32::try_from(k - 1 - at).is_ok_and(|x| has_var(&c.f.params[k], x));
        if c.f.roles[*at] != Role::Value || (at + 1..c.args.len()).any(changes) {
            return None;
        }
        let mut args = c.vals.clone();
        args[*at] = self.nodes[by].v.clone();
        let f = self.ck.ev.eval(&[], &c.f.head);
        let v = args.into_iter().fold(f, |f, a| self.ck.ev.apply(&f, a));
        Some((v, Why::Unfolded(*at, by)))
    }

    /// `m` as a `match` with a type that does not depend on the scrutinee, without an equation unless it is on a `Bool`.
    fn opened(&self, m: &Rc<Stuck>) -> Option<Term> {
        let t = self.ck.ev.folding(&[], &[], false, || self.ck.ev.quote_opened(self.depth(), m, MAX_TERM))?;
        let Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } = &*t else { return None };
        if motive.as_ref().is_none_or(|m| has_var(&m.body, 0)) {
            return None;
        }
        let (mut arms, mut eq_name) = (arms.clone(), eq_name.clone());
        if eq_name.is_some() && !is_global(scrut_ty.as_ref()?, BOOL) {
            eq_name = None;
            for a in &mut arms {
                a.body = unshift(&a.body, 1).ok()?;
            }
        }
        let (scrut, scrut_ty, motive) = (scrut.clone(), scrut_ty.clone(), motive.clone());
        Some(Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow: *borrow, span: *span })
    }

    // ----- The solver -----

    /// Tells the solver what the call `i` of a function without recursion is, when that is a number.
    pub fn tell_body(&mut self, i: usize) -> Option<()> {
        let n = &self.nodes[i];
        n.call.as_ref()?;
        let open = mk(self.opened(&n.choice.as_ref()?.m)?);
        let fact = auto::fact(&build::eq(&n.ty, &n.t, &open), &mut self.atoms)?;
        self.edges.push(Edge { a: i, b: i, why: Why::Computes });
        self.derived.push((fact, self.edges.len() - 1));
        Some(())
    }

    /// Whether the solver proves the fact `ty` from what is known.
    pub fn ask(&mut self, ty: &TermRef) -> Option<Need> {
        let goal = auto::fact(ty, &mut self.atoms)?;
        if self.asked >= MAX_ASKED {
            return None;
        }
        self.asked += 1;
        let need = Need { goal, upto: self.derived.len() };
        self.proved(&need.goal, &vec![true; need.upto]).then_some(need)
    }

    /// How many equations the solver was given. An answer may change when there are more.
    pub fn told(&self) -> usize {
        self.derived.len()
    }

    fn proved(&self, goal: &Fact, used: &[bool]) -> bool {
        if self.ck.ev.budget.spent() {
            return false;
        }
        let derived = self.derived.iter().zip(used).filter(|(_, u)| **u).map(|((f, _), _)| f.clone());
        let facts: Vec<Fact> = self.facts.iter().cloned().chain(derived).collect();
        let (proved, steps) = auto::prove_counted(&facts, goal, MAX_WORK);
        self.ck.ev.budget.charge(steps);
        if !proved && steps >= MAX_WORK {
            let open = self.ck.open_questions.get() + 1;
            self.ck.open_questions.set(open);
            if open > if self.ck.again { MAX_OPEN_AGAIN } else { MAX_OPEN } {
                self.ck.ev.budget.stop();
            }
        }
        proved
    }

    // ----- Proofs -----

    /// Puts the equations that `need` takes into scope.
    pub fn supply(&mut self, need: &Need) -> Option<()> {
        let mut used = vec![false; need.upto];
        if !self.proved(&need.goal, &used) {
            used.fill(true);
            let mut size = need.upto;
            while size > 0 {
                for from in (0..need.upto).step_by(size).rev() {
                    let part = from..(from + size).min(need.upto);
                    let before = used.clone();
                    used[part.clone()].fill(false);
                    if before[part].contains(&true) && !self.proved(&need.goal, &used) {
                        used = before;
                    }
                }
                size /= 2;
            }
        }
        for i in (0..need.upto).filter(|i| used[*i]) {
            self.prove_edge(self.derived[i].1)?;
        }
        Some(())
    }

    /// Puts what the proofs in the node `i` take into scope, so that it can be written there.
    fn ready(&mut self, i: usize) -> Option<()> {
        if !self.ready.insert(i) {
            return Some(());
        }
        let n = &self.nodes[i];
        let (needs, kids) = (n.needs.clone(), n.call.iter().flat_map(|c| c.kids.iter().flatten().copied()));
        let parts: Vec<usize> = kids.chain(n.choice.as_ref().map(|c| c.scrut)).collect();
        for need in &*needs {
            self.supply(need)?;
        }
        parts.into_iter().try_for_each(|k| self.ready(k))
    }

    /// A step of the proof: `ghost let _: ty = proof;`.
    pub fn step(&mut self, ty: TermRef, proof: TermRef) -> TermRef {
        self.steps.push((ty, proof));
        var(STEP + u32::try_from(self.steps.len() - 1).unwrap_or(0))
    }

    fn equation(&self, a: usize, b: usize) -> TermRef {
        build::eq(&self.nodes[a].ty, &self.nodes[a].t, &self.nodes[b].t)
    }

    /// A proof that `a` and `b`, two nodes of one class, are equal.
    pub fn explain(&mut self, a: usize, b: usize) -> Option<TermRef> {
        self.ready(a)?;
        self.ready(b)?;
        let (ty, from) = (self.nodes[a].ty.clone(), self.nodes[a].t.clone());
        if a == b {
            return Some(build::refl(&ty, &from));
        }
        if let Some(p) = self.explained.get(&(a, b)) {
            return Some(p.clone());
        }
        let path = |mut at: usize| {
            let mut out = Vec::new();
            while let Some((p, e)) = self.up[at] {
                out.push((at, p, e));
                at = p;
            }
            out
        };
        let (mut left, mut right) = (path(a), path(b));
        while left.last().is_some_and(|l| right.last().is_some_and(|r| r.2 == l.2)) {
            left.pop();
            right.pop();
        }
        let hops: Vec<_> = left.into_iter().chain(right.into_iter().rev().map(|(x, y, e)| (y, x, e))).collect();
        let several = hops.len() > 1;
        let mut found: Option<TermRef> = None;
        for (x, y, e) in hops {
            let mut p = self.prove_edge(e)?;
            let (tx, ty_) = (self.nodes[x].t.clone(), self.nodes[y].t.clone());
            if self.edges[e].a != x {
                p = build::sym(&ty, &ty_, &tx, p);
            }
            found = Some(match found {
                None => p,
                Some(h) => build::trans(&ty, [&from, &tx, &ty_], h, p),
            });
        }
        let mut p = found?;
        if several {
            p = self.step(self.equation(a, b), p);
        }
        self.explained.insert((a, b), p.clone());
        Some(p)
    }

    fn prove_edge(&mut self, e: usize) -> Option<TermRef> {
        if let Some(k) = self.step_of.get(&e) {
            return Some(var(STEP + k));
        }
        let (a, b, why) = (self.edges[e].a, self.edges[e].b, self.edges[e].why.clone());
        self.ready(a)?;
        self.ready(b)?;
        if let Some(k) = self.step_of.get(&e) {
            return Some(var(STEP + k));
        }
        let proof = match why {
            Why::Given(p) => return Some(p),
            Why::Computes => {
                let n = &self.nodes[a];
                let open = mk(self.opened(&n.choice.as_ref()?.m)?);
                let (ty, proof) = (build::eq(&n.ty, &n.t, &open), build::refl(&n.ty, &n.t));
                let p = self.step(ty, proof);
                if let Term::Var { idx, .. } = &*p {
                    self.step_of.insert(e, idx - STEP);
                }
                return Some(p);
            }
            Why::Solver(need) => {
                self.supply(&need)?;
                build::auto(self.span)
            }
            Why::Lemma(f, args, needs) => {
                for n in &needs {
                    self.supply(n)?;
                }
                let mut call = f;
                for arg in args {
                    let arg = match arg {
                        Arg::Term(t) => t,
                        Arg::Auto(need) => {
                            self.supply(&need)?;
                            build::auto(self.span)
                        }
                        Arg::Same(x, y) => self.explain(x, y)?,
                    };
                    call = app(call, arg);
                }
                call
            }
            Why::Parts => self.prove_parts(a, b)?,
            Why::Decided(by, truth) => {
                let m = self.nodes[a].choice.as_ref()?;
                let (scrut, t) = (m.scrut, self.opened(&m.m)?);
                let p = self.explain(scrut, by)?;
                // `auto` proves it again from this.
                if !matches!(&*p, Term::Var { .. }) {
                    self.step(self.equation(scrut, by), p);
                }
                let (c, has_eq, yes, no) = auto::on_bool(&t)?;
                let up = u32::from(!has_eq);
                build::decided(&self.nodes[a].ty, c, truth, [&shift(yes, up), &shift(no, up)], &build::auto(self.span))
            }
            Why::Opened(by) => {
                let m = self.nodes[a].choice.as_ref()?;
                let (scrut, t) = (m.scrut, self.opened(&m.m)?);
                let p = self.explain(scrut, by)?;
                self.other_scrutinee(a, &t, by, p)?
            }
            Why::Unfolded(at, by) => {
                let kid = self.nodes[a].call.as_ref()?.kids[at]?;
                let p = self.explain(kid, by)?;
                let c = self.nodes[a].call.as_ref()?;
                let mut to = c.args.clone();
                to[at] = self.nodes[by].t.clone();
                self.congruence(a, &to, vec![self.changed(at, kid, by, p)])?
            }
            Why::Field(x, y, k) => {
                let (data, ctor) = self.nodes[x].ctor.clone()?;
                let d = self.data(&data)?;
                let field = k.checked_sub(self.nodes[x].call.as_ref()?.args.len() - d.ctors[ctor].fields.len())?;
                let p = self.explain(x, y)?;
                let (nx, ny, na) = (&self.nodes[x], &self.nodes[y], &self.nodes[a]);
                build::field_of(d, &nx.ty, [&nx.t, &ny.t], (ctor, field), &na.ty, &na.t, p)
            }
        };
        let p = self.step(self.equation(a, b), proof);
        if let Term::Var { idx, .. } = &*p {
            self.step_of.insert(e, idx - STEP);
        }
        Some(p)
    }

    fn changed(&self, at: usize, from: usize, to: usize, proof: TermRef) -> Changed {
        let (from, to) = (&self.nodes[from], &self.nodes[to]);
        Changed { at, ty: from.ty.clone(), from: from.t.clone(), to: to.t.clone(), proof }
    }

    fn prove_parts(&mut self, a: usize, b: usize) -> Option<TermRef> {
        let (Some(x), Some(y)) = (&self.nodes[a].call, &self.nodes[b].call) else {
            let (x, y) = (self.nodes[a].choice.as_ref()?.scrut, self.nodes[b].choice.as_ref()?.scrut);
            let p = self.explain(x, y)?;
            let t = self.nodes[a].t.clone();
            return self.other_scrutinee(a, &t, y, p);
        };
        let to = y.args.clone();
        let pairs = x.kids.iter().zip(&y.kids).enumerate().filter_map(|(at, (x, y))| Some((at, (*x)?, (*y)?)));
        let pairs: Vec<_> = pairs.filter(|(_, x, y)| x != y).collect();
        let mut changed = Vec::new();
        for (at, x, y) in pairs {
            let p = self.explain(x, y)?;
            changed.push(self.changed(at, x, y, p));
        }
        self.congruence(a, &to, changed)
    }

    /// That the call `a` is equal to the one with the arguments `to`.
    fn congruence(&self, a: usize, to: &[TermRef], changed: Vec<Changed>) -> Option<TermRef> {
        let c = self.nodes[a].call.as_ref()?;
        let result = &self.nodes[a].ty;
        // The solver takes two proofs for one only in a call of a global.
        let number = c.f.name.is_some() && (is_global(result, I64) || is_global(result, BOOL));
        let f = Applied { head: &c.f.head, params: &c.f.params, proofs: &c.f.proofs, result, number };
        f.congruence(&c.args, to, changed, self.span)
    }

    /// That `a`, which computes to the `match` `t`, is equal to `t` with the node `by` as the scrutinee, for `p` which says that
    /// the two scrutinees are equal.
    fn other_scrutinee(&self, a: usize, t: &Term, by: usize, p: TermRef) -> Option<TermRef> {
        let Term::Match { scrut, scrut_ty, arms, motive, borrow, span, .. } = t else { return None };
        // All but the scrutinee moves below two more variables.
        let (scrut_ty, motive, arms, borrow, span) = (scrut_ty.clone(), motive.clone(), arms.clone(), *borrow, *span);
        let rest = mk(Term::Match { scrut: mk(Term::Own { span }), scrut_ty, eq_name: None, motive, arms, borrow, span });
        let Term::Match { scrut_ty, motive, arms, .. } = &*shift(&rest, 2) else { return None };
        let (scrut_ty, motive, arms) = (scrut_ty.clone(), motive.clone(), arms.clone());
        let whole = Term::Match { scrut: var(1), scrut_ty, eq_name: None, motive, arms, borrow, span };
        let n = &self.nodes[a];
        let motive = build::eq(&shift(&n.ty, 2), &shift(&n.t, 2), &mk(whole));
        Some(build::elim(&self.nodes[by].ty, scrut, &self.nodes[by].t, motive, p, build::refl(&n.ty, &n.t)))
    }

    /// `last` in scope of the steps, as a term in the context of the goal.
    pub fn with_steps(&self, last: &TermRef) -> TermRef {
        let place = |t: &TermRef, i: usize| {
            let n = u32::try_from(i).unwrap_or(0);
            map_free(t, 0, &|j| if j >= STEP { (n + STEP).saturating_sub(j + 1) } else { j.saturating_add(n) })
        };
        let last = place(last, self.steps.len());
        self.steps.iter().enumerate().rev().fold(last, |body, (i, (ty, proof))| {
            mk(Term::Let {
                mult: vow_core::Mult::Ghost,
                name: Name::from("_"),
                ty: Some(place(ty, i)),
                val: place(proof, i),
                body,
                run: vow_core::Run::Here,
                span: self.span,
            })
        })
    }
}

/// What an argument for a parameter of the type `ty` is.
fn role(ty: &Term) -> Role {
    match ty {
        Term::Eq { ty, rhs, .. } if is_global(ty, BOOL) && (is_global(rhs, BOOL_TRUE) || is_global(rhs, BOOL_FALSE)) => Role::Proof,
        Term::Eq { .. } | Term::Type { .. } | Term::Own { .. } | Term::Pi { .. } => Role::Fixed,
        _ => Role::Value,
    }
}
