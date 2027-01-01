//! The ownership checker (LANGUAGE.md 7.2). It is part of the trusted base: a program it
//! accepts never uses a linear value twice, never uses one after it was consumed and
//! never leaves one unconsumed, so that updating in place and freeing are unobservable.
//!
//! It runs on a declaration the kernel has already type-checked and elaborated: every
//! binder carries its final multiplicity (`Ghost`, `Many`, `Linear` or `Ref`), and every
//! `match` arm carries the multiplicities of its binders.
//!
//! # How it works
//!
//! The checker walks the runtime positions of a body in evaluation order (left to right)
//! and keeps, for every binder in scope, whether it has been consumed on the current path.
//! Ghost positions are skipped without being looked at. At a `match` it forks the state
//! once per arm and joins the arms that fall through; at a `loop` it checks the body with
//! the outer variables frozen and resumes after the loop from the state after the initial
//! values. `continue` and `break` end a path.
//!
//! A `ref` argument, the scrutinee of a borrowing match, the value of a `let` of a borrowed variable and the
//! result of a function `-> ref T` are views (`lend.rs`, docs/LANGUAGE.md 7.5): they are parts of variables, their
//! anchors, and a use of a view is a use of these. A binder that is a view remembers its anchors: once one of them
//! is consumed on a path, the binder cannot be used on it any more.
//!
//! The walk uses an explicit work stack instead of recursion, so a term of any nesting
//! depth is checked in constant native stack space.
//!
//! Every variable produces at most one diagnostic: after its first error it is marked
//! quiet. Malformed input (ill-scoped indices, missing arm multiplicities, wrong argument
//! counts, misplaced `continue`) produces [`codes::E_INTERNAL`], never a panic.

pub mod codes;
mod holds;
mod lend;
mod par;

use std::collections::HashSet;

use codes::*;
use holds::{For, Held, Lambda};
use lend::{At, By, How, Lent};
use vow_core::builtins::{ARRAY, ARRAY_DROP, BYTES, BYTES_DROP, F32S, I16S, I32S, IO_CLOSE, IO_HANDLE, STR, STR_DROP};
use vow_core::{Arm, Decl, Diag, FnDecl, FnKind, LoopVar, Mult, Name, Param, Run, Span, Term, TermRef};

/// What a value of a constructor is at run time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Built {
    /// Its fields side by side.
    InPlace,
    /// A field of it may be in a block of the heap: one whose type has the type of the value inside.
    InBlocks,
}

/// The parameter multiplicities of the globals a declaration calls.
pub trait Signatures {
    /// For a `fn`, `proc`, `extern` or `builtin` function: one entry per parameter. For a
    /// constructor `D.c`: `Ghost` for each parameter of `D`, then one entry per field.
    /// `None` for anything else.
    fn params(&self, global: &str) -> Option<Vec<Mult>>;

    /// For a `fn` or `proc`: the type of its result, as declared, in terms of its parameters.
    fn result(&self, _global: &str) -> Option<TermRef> {
        None
    }

    /// The field at `index` of the constructor `D.c`, as declared. Used only in the text of
    /// diagnostics.
    fn field(&self, _ctor: &str, _index: usize) -> Option<Param> {
        None
    }

    /// For a function `-> ref T`: the positions of the `ref` parameters that its result is a part of. For a constant,
    /// which is a part of the program: none.
    fn lends(&self, _global: &str) -> Option<Vec<u32>> {
        None
    }

    /// For a constructor `D.c`: what a value of it is at run time.
    fn built(&self, _global: &str) -> Option<Built> {
        None
    }

    /// How the arguments `args` of `head` are passed, as its type says when it is computed. It is asked only where the type that is written
    /// down does not show all of them, as that of `k(F, f, 1)` with `k: (ghost R: Type, a: R) -> R`. Fewer, or `None`, if nobody knows.
    fn passed(&self, _scope: &dyn Scope, _head: &Term, _args: &[&Term]) -> Option<Vec<Mult>> {
        None
    }

    /// Whether `global` can run on its own (docs/THREADS.md): the kind of a `fn` or
    /// `proc` that is declared with a body, and `None` for anything else.
    fn runs(&self, _global: &str) -> Option<FnKind> {
        None
    }
}

/// The variables that are in scope where [`Signatures::passed`] is asked.
pub trait Scope {
    fn depth(&self) -> usize;
    /// The one at this level.
    fn variable(&self, level: usize) -> Variable<'_>;
}

/// A variable, and what is written down about its type.
pub struct Variable<'a> {
    /// No other variable of this declaration has the same. One that is bound again has another.
    pub id: u64,
    pub name: &'a Name,
    pub mult: Mult,
    pub ty: Option<&'a Term>,
    /// Of a field, instead of `ty`: the type that is matched on, the constructor, and the number of the field.
    pub field: Option<(Option<&'a Term>, &'a str, usize)>,
    /// The value of a `let`.
    pub val: Option<&'a Term>,
}

/// Checks the ownership rules in the bodies of `decl`. A declaration without a body has
/// nothing to check. `sigs` must also answer for `decl` itself, for recursive calls.
pub fn check_decl(decl: &Decl, sigs: &dyn Signatures) -> Vec<Diag> {
    decl.fns().flat_map(|f| check_fn(f, sigs)).collect()
}

/// [`check_decl`] of one function.
pub fn check_fn(f: &FnDecl, sigs: &dyn Signatures) -> Vec<Diag> {
    walk(f, sigs, None).diags
}

/// A place where a linear variable is consumed. There are several for one that is consumed on more than one path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Moved {
    pub name: Name,
    /// Where the variable is declared, and for a `let` its value.
    pub declared: Span,
    pub value: Option<Span>,
    pub at: Span,
}

/// Where the linear variables of `f`, which [`check_fn`] accepts, are consumed.
pub fn moves(f: &FnDecl, sigs: &dyn Signatures) -> Vec<Moved> {
    walk(f, sigs, Some(Vec::new())).moves.unwrap_or_default()
}

fn walk<'a>(f: &'a FnDecl, sigs: &'a dyn Signatures, moves: Option<Vec<Moved>>) -> Checker<'a> {
    let mut c = Checker { moves, ..Checker::new(sigs, &f.name) };
    c.walk(f);
    c
}

/// What is owned and alive at a place in a body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Alive {
    /// The place: the span of a match.
    pub span: Span,
    /// The variables in scope, outermost first.
    pub names: Vec<Name>,
    /// Those of them, by position, that must still be consumed when a function or a loop ends here,
    /// without those that the first arm of the match does not consume either: that is an error of
    /// its own.
    pub levels: Vec<usize>,
}

/// What is alive where each match of `f` at one of the `places` takes its first arm, in the order
/// of the walk: the linear variables of the innermost lambda and loop around it that nothing has
/// consumed. The kernel asks this to free them where a `?` leaves the function; no rule depends on it.
pub fn alive_at(f: &FnDecl, sigs: &dyn Signatures, places: &HashSet<Span>) -> Vec<Alive> {
    let mut c = Checker::new(sigs, &f.name);
    c.places = Some(places);
    c.walk(f);
    c.alive
}

/// Whether a binder has been consumed on the current path.
#[derive(Clone, Copy, Debug)]
enum Status {
    Unconsumed,
    /// `seq` orders consumptions, so a call can tell which happened during its arguments.
    Consumed {
        span: Span,
        seq: u64,
    },
}

/// What bound a variable: for the text of diagnostics, and for how a call of a function
/// variable passes its arguments ([`Checker::called`]).
#[derive(Clone, Copy)]
enum Origin<'a> {
    /// A parameter or a loop variable, with its type.
    Named(Option<&'a Term>),
    /// A `let`, with its type and its value, and the function whose call the value is.
    Let(Option<&'a Term>, &'a Term, Option<&'a str>),
    /// A field bound by an arm: the type matched on, the constructor and the field's index. `short` is for a written `e.name`.
    Field { data: Option<&'a Term>, ctor: &'a str, index: usize, short: bool },
}

struct Binder<'a> {
    /// No other one has the same.
    id: u64,
    mult: Mult,
    /// For messages.
    name: Name,
    /// Its name in the core, by which the kernel knows it ([`alive_at`]).
    core: Name,
    /// Where it is declared.
    span: Span,
    origin: Origin<'a>,
    /// The number of loops around its declaration.
    depth: u32,
    /// Set after its first diagnostic; a quiet binder produces no more.
    quiet: bool,
    /// For a `ref` binder: the levels of its anchors (`lend.rs`), such as the owned variable it is a part of. A
    /// `ref` parameter is its own.
    owners: Vec<usize>,
    /// For the name of a function value that borrows: what it borrows.
    held: Held,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    /// A consuming position.
    Consume,
    /// The root of a place in a call or a borrowing match that started at `seq`.
    Borrow(u64),
}

struct LoopCtx {
    depth: u32,
    /// `Checker::frame` when the loop was entered.
    frame: usize,
    mults: Vec<Mult>,
    /// For each `ref` variable what its first value is a part of: so are the values of all rounds.
    of: Vec<Vec<usize>>,
    span: Span,
    /// The state after the initial values, which is also the state after the loop.
    snapshot: Vec<Status>,
    snap_reachable: bool,
    /// How the value of a `break` is taken.
    gives: How,
}

struct MatchRec<'a> {
    arms: &'a [Arm],
    scrut_ty: Option<&'a Term>,
    borrowed: bool,
    /// The anchors of a borrowed scrutinee.
    owners: Vec<usize>,
    eq_name: Option<&'a Name>,
    how: How,
    /// The number of binders in scope outside the match.
    base: usize,
    snapshot: Vec<Status>,
    snap_reachable: bool,
    next: usize,
    /// For each arm that falls through: its index and the state of the outer binders.
    results: Vec<(usize, Vec<Status>)>,
    /// What `Checker::alive` has about this match.
    noted: Option<usize>,
}

/// What a view that is not a variable or a block is made of.
enum Step<'a> {
    /// A field of this place.
    Field(&'a Term),
    /// The call of a function `-> ref T`, with all its arguments.
    Call,
    /// A constructor with all its fields, and how it takes them.
    Ctor(Built, Vec<Mult>),
}

enum Task<'a> {
    /// Evaluate a term in a consuming runtime position. The flag says whether it is in
    /// tail position of the innermost loop body of the current frame.
    Eval(&'a Term, bool),
    /// Evaluate a function value where it may borrow variables from outside.
    Function(&'a Term, For),
    /// Walk a term that is borrowed, for the last of [`Checker::lent`].
    View(&'a Term, At),
    /// Rule 4: what the call that ends here borrows must be unconsumed now, and with `functions` what the
    /// function values among the arguments hold. With `to` the result is a view, which stands there.
    CallEnd {
        functions: bool,
        to: Option<At>,
    },
    LetBind {
        mult: Mult,
        name: &'a Name,
        span: Span,
        ty: Option<&'a Term>,
        val: &'a Term,
    },
    LetEnd {
        span: Span,
    },
    LamEnd {
        n: usize,
        frame: usize,
        reachable: bool,
        span: Span,
        /// Who gets what it holds, when it may hold anything.
        of: Option<For>,
    },
    MatchStart {
        span: Span,
        arms: &'a [Arm],
        scrut_ty: Option<&'a Term>,
        eq_name: Option<&'a Name>,
        borrowed: bool,
        how: How,
    },
    NextArm,
    ArmEnd {
        arm: usize,
        n: usize,
    },
    LoopEnter {
        vars: &'a [LoopVar],
        body: &'a Term,
        span: Span,
        gives: How,
    },
    LoopExit {
        n: usize,
    },
    /// The value of a `ref` variable for the next round starts here.
    Lend(&'a Term),
    /// After the arguments of a `continue`, of which so many are `ref`.
    RoundEnd {
        refs: usize,
    },
    /// The end of a path at `continue` or `break`.
    Jump {
        span: Span,
        what: &'static str,
    },
    /// Around and after the branches of a `par let`; the terms are the calls.
    ParStart,
    ParBranch(&'a Term),
    ParEnd(&'a Term),
    /// After the arguments of what `spawn` starts.
    Spawned(&'a Term),
}

struct Checker<'a> {
    sigs: &'a dyn Signatures,
    /// The name of the function that is checked, which no hint tells to call.
    within: &'a str,
    binders: Vec<Binder<'a>>,
    /// How many variables were bound so far.
    bound: u64,
    status: Vec<Status>,
    /// False after `continue`, `break` or a match without arms: nothing is checked on a
    /// path that cannot be taken.
    reachable: bool,
    /// The number of enclosing loops.
    depth: u32,
    /// Binders below this level are outside the innermost enclosing lambda.
    frame: usize,
    /// The enclosing lambdas, innermost last.
    lambdas: Vec<Lambda>,
    /// For each call around the current term that has function values as arguments: what they
    /// hold so far.
    calls: Vec<Held>,
    /// What the function values of the call that ended last hold.
    ended: Held,
    /// For each call, match, `let` or result around the current term that borrows it: what it borrows so far.
    lent: Vec<Lent>,
    /// What the call that ended last borrowed.
    borrowed: Vec<(usize, Span)>,
    /// What the value of the `let` that is bound next holds.
    named: Held,
    seq: u64,
    loops: Vec<LoopCtx>,
    matches: Vec<MatchRec<'a>>,
    tasks: Vec<Task<'a>>,
    /// The `par let`s whose branches are being walked, innermost last.
    pars: Vec<par::Group>,
    diags: Vec<Diag>,
    /// What [`moves`] asks for; nothing in here reads it.
    moves: Option<Vec<Moved>>,
    /// The matches of which `alive` tells what is alive there.
    places: Option<&'a HashSet<Span>>,
    alive: Vec<Alive>,
}

const HINT_REF: &str = "hint: pass it as a `ref` argument to read it without consuming it";

/// The other ways to consume a value, after [`hint_consume`].
const ELSEWHERE: &str = ", return it or pass it on";

/// A related place as `START..END` byte offsets in the file of the diagnostic. This crate
/// does not see source text; the `vow` command shows each such range as `LINE:COL`
/// (`render::notes` in `vow-cli`), so keep this format.
fn show(s: Span) -> String {
    if s == Span::NONE {
        "unknown".into()
    } else {
        format!("{}..{}", s.start, s.end)
    }
}

/// The position of the last character of `s`, in the form of [`show`].
fn show_end(s: Span) -> String {
    show(if s == Span::NONE { s } else { Span { start: s.end.saturating_sub(1).max(s.start), ..s } })
}

/// The head of an application and its arguments.
fn spine(mut t: &Term) -> (&Term, Vec<&Term>) {
    let mut args = Vec::new();
    while let Term::App { fun, arg, .. } = t {
        args.push(&**arg);
        t = fun;
    }
    args.reverse();
    (t, args)
}

/// How to free a value of the type `ty`, printed as `name` or `name(args)`, with `drop`: the
/// drop function takes the arguments of the type first.
fn hint_drop(ty: &str, name: &str, drop: &str) -> String {
    let args = ty.strip_prefix(name).and_then(|a| a.strip_prefix('(')?.strip_suffix(')'));
    match args.filter(|a| *a != "..") {
        Some(a) => format!("free it with `{drop}({a}, ..)`"),
        None => format!("free it with `{drop}`"),
    }
}

/// The name of the array of narrow numbers that `ty` is, if it is one.
fn narrow(ty: &str) -> Option<&'static str> {
    [I32S, I16S, F32S].into_iter().find(|n| ty.strip_prefix(n).is_some_and(|rest| rest.is_empty() || rest.starts_with('(')))
}

/// How to consume an owned value of the type `ty` (as [`Checker::type_name`] prints it), if it is a builtin one.
fn hint_consume(ty: &str) -> Option<String> {
    match ty {
        STR => Some(format!("free it with `{STR_DROP}`")),
        IO_HANDLE => Some(format!("close it with `{IO_CLOSE}`")),
        t if t == ARRAY || t.starts_with("Array(") => Some(hint_drop(t, ARRAY, ARRAY_DROP)),
        t if t == BYTES || t.starts_with("Bytes(") => Some(hint_drop(t, BYTES, BYTES_DROP)),
        t => narrow(t).map(|name| hint_drop(t, name, &format!("{name}.drop"))),
    }
}

impl Scope for Checker<'_> {
    fn depth(&self) -> usize {
        self.binders.len()
    }

    fn variable(&self, level: usize) -> Variable<'_> {
        let b = &self.binders[level];
        let (ty, field, val) = match b.origin {
            Origin::Named(ty) => (ty, None, None),
            Origin::Let(ty, val, _) => (ty, None, Some(val)),
            Origin::Field { data, ctor, index, .. } => (None, Some((data, ctor, index)), None),
        };
        Variable { id: b.id, name: &b.core, mult: b.mult, ty, field, val }
    }
}

impl<'a> Checker<'a> {
    fn new(sigs: &'a dyn Signatures, within: &'a str) -> Self {
        Checker {
            sigs,
            within,
            binders: Vec::new(),
            bound: 0,
            status: Vec::new(),
            reachable: true,
            depth: 0,
            frame: 0,
            lambdas: Vec::new(),
            calls: Vec::new(),
            ended: None,
            lent: Vec::new(),
            borrowed: Vec::new(),
            named: None,
            seq: 0,
            loops: Vec::new(),
            matches: Vec::new(),
            tasks: Vec::new(),
            pars: Vec::new(),
            diags: Vec::new(),
            moves: None,
            places: None,
            alive: Vec::new(),
        }
    }

    fn walk(&mut self, f: &'a FnDecl) {
        for p in &f.params {
            self.push_binder(p.mult, p.name.clone(), p.span, Origin::Named(Some(&p.ty)));
        }
        let how = if f.lends.is_some() { How::View(self.lend(By::Result)) } else { How::Eval(false) };
        self.tasks.push(how.of(&f.body));
        self.run();
        if let Some(of) = &f.lends {
            self.result_is_part(of);
        }
        self.close_scope(f.params.len(), f.body.span(), "the body");
    }

    /// Notes what is alive where the match at `span` takes an arm, if [`alive_at`] wants to know.
    fn note_alive(&mut self, span: Span) -> Option<usize> {
        self.places.filter(|p| p.contains(&span))?;
        let depth = self.loops.last().filter(|l| l.frame == self.frame).map_or(0, |l| l.depth);
        let alive = |&l: &usize| {
            let b = &self.binders[l];
            self.reachable && b.mult == Mult::Linear && b.depth >= depth && matches!(self.status[l], Status::Unconsumed)
        };
        let levels = (self.frame..self.binders.len()).filter(alive).collect();
        self.alive.push(Alive { span, names: self.binders.iter().map(|b| b.core.clone()).collect(), levels });
        Some(self.alive.len() - 1)
    }

    fn push_binder(&mut self, mult: Mult, core: Name, span: Span, origin: Origin<'a>) {
        let name = if core.starts_with('%') { vow_core::shown::name(&core).into() } else { core.clone() };
        let owners = if mult == Mult::Ref { vec![self.binders.len()] } else { Vec::new() };
        self.bound += 1;
        self.binders.push(Binder { id: self.bound, mult, name, core, span, origin, depth: self.depth, quiet: false, owners, held: None });
        self.status.push(Status::Unconsumed);
    }

    /// The type `t` for a message: its name, with its arguments when each is a literal, a
    /// name or a variable of the `scope` outermost binders, else `D(..)`. `None` when the
    /// head is not a name.
    fn type_name(&self, t: &Term, scope: usize) -> Option<String> {
        let (Term::Global { name, .. }, args) = spine(t) else { return None };
        if args.is_empty() {
            return Some(name.to_string());
        }
        let simple = |a: &Term| match a {
            Term::Global { name, .. } => Some(name.to_string()),
            Term::Int { value, .. } => Some(value.to_string()),
            Term::Var { idx, .. } => {
                let level = scope.checked_sub(1)?.checked_sub(*idx as usize)?;
                Some(self.binders.get(level)?.name.to_string()).filter(|n| n != "_")
            }
            _ => None,
        };
        let args: Option<Vec<String>> = args.into_iter().map(simple).collect();
        Some(format!("{name}({})", args.map_or("..".into(), |a| a.join(", "))))
    }

    /// Reports the linear variable at `level`, unconsumed at the end of a path. `named` is
    /// the message for a variable with a name, and `place` a note saying where the path or
    /// scope ends; `jump` is the `continue` or `break` that ends the path. A `_` is a value thrown away: the message
    /// describes the value, because the user wrote no name for it.
    fn report_unconsumed(&mut self, level: usize, span: Span, named: String, place: String, jump: Option<&str>) {
        let b = &self.binders[level];
        let ty = match b.origin {
            Origin::Named(t) | Origin::Let(t, ..) => t.and_then(|t| self.type_name(t, level)),
            Origin::Field { .. } => None,
        };
        // The type of a `let` without one is written out, `table.Table(Str, i64)`: the function that is called has the name.
        let result = match b.origin {
            Origin::Let(_, _, Some(f)) => self.sigs.result(f).and_then(|t| self.type_name(&t, 0)),
            _ => None,
        };
        let use_hint = |hint: String| match jump {
            Some(j) => format!("hint: pass it to `{j}`, or before that {hint}"),
            None => format!("hint: {hint}{ELSEWHERE}"),
        };
        let of = |ty: &Option<String>| ty.as_ref().map_or("linear".to_string(), |t| format!("`{t}`"));
        let (span, msg, notes) = match b.origin {
            Origin::Field { data, ctor, index, short } => {
                let field = data.and_then(|t| match spine(t).0 {
                    Term::Global { name, .. } => self.sigs.field(&format!("{name}.{ctor}"), index),
                    _ => None,
                });
                // The type is written in terms of the declaration's parameters, so only a
                // name without arguments means the same here.
                let ty = field.as_ref().and_then(|f| self.type_name(&f.ty, 0));
                let hint = self.hint_free(&[ty.as_deref()], if &*b.name == "_" { "x" } else { &b.name });
                if short {
                    // Written `e.name`, where `e` is a new value: there is no name to free it by. The fields that are not
                    // `name` are called `_` there, which nobody wrote.
                    let name = field.map_or(b.name.to_string(), |f| f.name.to_string());
                    let hint = "hint: bind the value before the `.` with `let` first, and free it when the part is not needed any more";
                    (span, format!("nothing would free the value that `{name}` is a field of"), vec![hint.into()])
                } else if &*b.name == "_" {
                    let what = field.map_or(format!("field {} of `{ctor}`", index + 1), |f| format!("field `{}`", f.name));
                    let msg = format!("the wildcard discards the linear {what}; bind it and consume it");
                    (span, msg, vec![place, format!("hint: write a name instead of `_`, then {hint}{ELSEWHERE}")])
                } else {
                    (span, named, vec![format!("variable: {}", b.name), place, use_hint(hint)])
                }
            }
            _ if &*b.name != "_" => {
                let hint = self.hint_free(&[ty.as_deref(), result.as_deref()], if &*b.name == "_" { "x" } else { &b.name });
                (span, named, vec![format!("variable: {}", b.name), place, use_hint(hint)])
            }
            Origin::Let(_, val, _) => {
                let hint = self.hint_free(&[ty.as_deref(), result.as_deref()], if &*b.name == "_" { "x" } else { &b.name });
                let msg = format!("this {} value is discarded", of(&ty));
                let note = "a linear value must be consumed exactly once; a statement `e;` and `let _ = e;` throw it away";
                (val.span(), msg, vec![note.into(), format!("hint: bind it with `let x = ..;`, then {hint}{ELSEWHERE}")])
            }
            Origin::Named(_) => {
                let hint = self.hint_free(&[ty.as_deref(), result.as_deref()], if &*b.name == "_" { "x" } else { &b.name });
                let msg = format!("this {} value is bound to `_`, so it is never consumed", of(&ty));
                (span, msg, vec![place, format!("hint: give it a name, then {hint}{ELSEWHERE}")])
            }
        };
        self.report(level, E_NOT_CONSUMED, span, msg, notes);
    }

    /// How to consume `x`, which has the first of `types` that a function is known for.
    fn hint_free(&self, types: &[Option<&str>], x: &str) -> String {
        let hint = types.iter().flatten().find_map(|ty| hint_consume(ty).or_else(|| self.freed_by(ty, x)));
        hint.unwrap_or_else(|| "take it apart with a `match` that consumes its linear fields".into())
    }

    /// The function of the library or the program that by its name frees `x`, a value of the type `ty`.
    fn freed_by(&self, ty: &str, x: &str) -> Option<String> {
        let (head, element) = ty.split_once('(').map_or((ty, ""), |(head, args)| (head, args.trim_end_matches(')')));
        let (module, own) = head.rsplit_once('.').unwrap_or(("", head));
        let own = own.to_lowercase();
        let mut names: Vec<String> = ["free", "drop"].iter().map(|f| format!("{head}.{f}")).collect();
        names.extend(["free", "drop", "close"].iter().map(|f| format!("{module}.{f}_{own}")));
        let number = ["i64", "f64", "Bool"].contains(&element);
        // `map.free` is for a `map.Map`, `ordmap.free` for an `ordmap.Map`.
        if module.ends_with(&own) || ["json.Value", "html.Node"].contains(&head) {
            names.extend([if number { "drop" } else { "free_all" }, "free"].iter().map(|f| format!("{module}.{f}")));
        }
        let given =
            |f: &String| self.sigs.params(f).filter(|_| f != self.within).map(|ps| ps.iter().filter(|m| **m != Mult::Ghost).count());
        let of_element = match element {
            STR => STR_DROP,
            _ if number => "fn(x) => Unit.unit",
            _ => "fn(x) => ..",
        };
        match names.iter().find_map(|f| Some((f, given(f)?)))? {
            (f, 1) => Some(format!("free it with `{f}({x})`")),
            (f, 2) => Some(format!("free it with `{f}({x}, {of_element})`")),
            _ => None,
        }
    }

    fn level(&self, idx: u32) -> Option<usize> {
        let len = self.binders.len();
        let idx = idx as usize;
        (idx < len).then(|| len - 1 - idx)
    }

    fn internal(&mut self, span: Span, msg: impl Into<String>) {
        let d = Diag::new(E_INTERNAL, span, format!("internal error: {}", msg.into()))
            .note("the declaration does not have the shape the kernel produces; this is a compiler bug");
        self.diags.push(d);
    }

    /// Reports an error about the binder at `level` and silences it from then on.
    fn report(&mut self, level: usize, code: &'static str, span: Span, msg: String, notes: Vec<String>) {
        self.binders[level].quiet = true;
        let mut d = Diag::new(code, span, msg);
        d.notes = notes;
        self.diags.push(d);
    }

    fn run(&mut self) {
        while let Some(task) = self.tasks.pop() {
            self.step(task);
        }
    }

    fn step(&mut self, task: Task<'a>) {
        match task {
            Task::Eval(t, tail) => self.eval(t, tail),
            Task::Function(t, of) => match t {
                Term::Lam { .. } => self.lambda(t, Some(of)),
                Term::Var { idx, span } if self.is_function(t) => {
                    let held = self.level(*idx).and_then(|l| self.use_function(l, *span));
                    self.hold(of, held);
                }
                _ => self.eval(t, false),
            },
            Task::View(t, at) => self.view(t, at),
            Task::CallEnd { functions, to } => {
                if functions {
                    self.ended = self.calls.pop().flatten();
                    for (l, span) in self.ended.clone().into_iter().flatten() {
                        self.anchor([l], At { seq0: 0, span, up: false });
                    }
                }
                let anchors = self.lent_end();
                if let Some(at) = to {
                    self.anchor(anchors.iter().filter(|(_, _, up)| *up).map(|(l, ..)| *l), at);
                }
                self.borrowed = anchors.into_iter().map(|(l, span, _)| (l, span)).collect();
            }
            Task::LetBind { mult, name, span, ty, val } => {
                let owners = if mult == Mult::Ref { self.lent_end() } else { Vec::new() };
                let called = match spine(val).0 {
                    Term::Global { name, .. } => Some(&**name),
                    _ => None,
                };
                self.push_binder(mult, name.clone(), span, Origin::Let(ty, val, called));
                if let (Mult::Ref, Some(b)) = (mult, self.binders.last_mut()) {
                    b.owners = owners.into_iter().map(|(l, ..)| l).collect();
                }
                if let (Some(held), Some(b)) = (self.named.take(), self.binders.last_mut()) {
                    b.held = Some(held);
                }
            }
            Task::LetEnd { span } => self.close_scope(1, span, "the rest of the block"),
            Task::LamEnd { n, frame, reachable, span, of } => {
                self.close_scope(n, span, "the function body");
                self.frame = frame;
                self.reachable = reachable;
                let held = self.lambdas.pop().and_then(|l| l.held);
                if let Some(of) = of {
                    self.hold(of, held);
                }
            }
            Task::MatchStart { span, arms, scrut_ty, eq_name, borrowed, how } => {
                // The parts stay in use after the scrutinee was evaluated, so an index of a place in it must not
                // consume the root.
                let owners = if borrowed { self.lent_end().into_iter().map(|(l, ..)| l).collect() } else { Vec::new() };
                let noted = self.note_alive(span);
                self.matches.push(MatchRec {
                    arms,
                    scrut_ty,
                    borrowed,
                    owners,
                    eq_name,
                    how,
                    base: self.binders.len(),
                    snapshot: self.status.clone(),
                    snap_reachable: self.reachable,
                    next: 0,
                    results: Vec::new(),
                    noted,
                });
                self.tasks.push(Task::NextArm);
            }
            Task::NextArm => self.next_arm(),
            Task::ArmEnd { arm, n } => {
                let ctor = self.matches.last().map(|m| m.arms[arm].ctor.clone());
                let what = format!("the arm `{}`", ctor.as_deref().unwrap_or("?"));
                let span = self.matches.last().map_or(Span::NONE, |m| m.arms[arm].span);
                self.close_scope(n, span, &what);
                if self.reachable {
                    if let Some(m) = self.matches.last_mut() {
                        if let (0, Some(a)) = (arm, m.noted.and_then(|i| self.alive.get_mut(i))) {
                            a.levels.retain(|&l| matches!(self.status[l], Status::Consumed { .. }));
                        }
                        let base = m.base;
                        m.results.push((arm, self.status[..base].to_vec()));
                    }
                }
            }
            Task::LoopEnter { vars, body, span, gives } => {
                self.depth += 1;
                let mut of: Vec<Vec<usize>> =
                    vars.iter().filter(|v| v.mult == Mult::Ref).map(|_| self.lent_end().into_iter().map(|(l, ..)| l).collect()).collect();
                of.reverse();
                self.loops.push(LoopCtx {
                    depth: self.depth,
                    frame: self.frame,
                    mults: vars.iter().map(|v| v.mult).collect(),
                    of: of.clone(),
                    span,
                    snapshot: self.status.clone(),
                    snap_reachable: self.reachable,
                    gives,
                });
                let mut of = of.into_iter();
                for v in vars {
                    self.push_binder(v.mult, v.name.clone(), v.span, Origin::Named(Some(&v.ty)));
                    if let (Mult::Ref, Some(b)) = (v.mult, self.binders.last_mut()) {
                        b.owners = of.next().unwrap_or_default();
                    }
                }
                self.tasks.push(Task::LoopExit { n: vars.len() });
                self.tasks.push(Task::Eval(body, true));
            }
            Task::LoopExit { n } => {
                let ctx = self.loops.pop().expect("loop context");
                if self.reachable {
                    self.internal(ctx.span, "a path through the loop body ends without `continue` or `break`");
                }
                let keep = self.binders.len() - n;
                self.anchors_leave(keep);
                self.binders.truncate(keep);
                self.depth -= 1;
                self.status = ctx.snapshot;
                self.reachable = ctx.snap_reachable;
            }
            Task::Lend(t) => {
                let at = self.lend(By::Round);
                self.view(t, At { span: t.span(), ..at });
            }
            Task::RoundEnd { refs } => {
                for i in (0..refs).rev() {
                    let of = self.loops.last().and_then(|l| l.of.get(i)).cloned().unwrap_or_default();
                    self.next_is_part(&of);
                }
            }
            Task::Jump { span, what } => {
                if self.reachable {
                    let d = self.loops.last().map_or(0, |l| l.depth);
                    for level in (0..self.binders.len()).rev() {
                        let b = &self.binders[level];
                        if b.depth != d {
                            break;
                        }
                        if b.mult == Mult::Linear && !b.quiet && matches!(self.status[level], Status::Unconsumed) {
                            let msg = format!("`{}` is not consumed before `{what}`", b.name);
                            let place = format!("declared here: {}", show(b.span));
                            self.report_unconsumed(level, span, msg, place, Some(what));
                        }
                    }
                }
                self.reachable = false;
            }
            Task::ParStart => self.par_start(),
            Task::ParBranch(val) => self.par_branch(val),
            Task::ParEnd(val) => self.par_end(val),
            Task::Spawned(val) => self.spawned(val),
        }
    }

    fn eval(&mut self, t: &'a Term, tail: bool) {
        match t {
            Term::Var { idx, span } => self.use_var(*idx, *span, Use::Consume),
            Term::Global { .. }
            | Term::Type { .. }
            | Term::Pi { .. }
            | Term::Int { .. }
            | Term::Eq { .. }
            | Term::Refl { .. }
            | Term::Hole { .. }
            | Term::Own { .. }
            | Term::Str { .. }
            | Term::Auto { .. }
            | Term::Float { .. } => {}
            Term::Lam { .. } => self.lambda(t, None),
            Term::App { .. } => self.app(t, None),
            Term::Let { .. } | Term::Match { .. } | Term::Loop { .. } => self.block(t, How::Eval(tail)),
            Term::EqElim { base, .. } => self.tasks.push(Task::Eval(base, false)),
            Term::Field { span, .. } => self.internal(*span, "a field access that was not elaborated"),
            Term::LeftOut { span } | Term::ByType { span, .. } => self.internal(*span, "a short form that was not elaborated"),
            Term::Continue { args, span } => {
                let ctx = self.loops.last().filter(|l| tail && l.frame == self.frame);
                let Some(ctx) = ctx else {
                    self.internal(*span, "`continue` outside the tail position of a loop body");
                    for a in args.iter().rev() {
                        self.tasks.push(Task::Eval(a, false));
                    }
                    return;
                };
                let mults = ctx.mults.clone();
                let refs = mults.iter().filter(|m| **m == Mult::Ref).count();
                self.tasks.push(Task::Jump { span: *span, what: "continue" });
                if mults.len() != args.len() {
                    self.internal(*span, format!("`continue` has {} arguments for {} loop variables", args.len(), mults.len()));
                    for a in args.iter().rev() {
                        self.tasks.push(Task::Eval(a, false));
                    }
                } else {
                    self.tasks.push(Task::RoundEnd { refs });
                    self.passed_on(args.iter().zip(mults));
                }
            }
            Term::Break { value, span } => {
                let gives = self.loops.last().filter(|l| tail && l.frame == self.frame).map(|l| l.gives);
                if gives.is_some() {
                    self.tasks.push(Task::Jump { span: *span, what: "break" });
                } else {
                    self.internal(*span, "`break` outside the tail position of a loop body");
                }
                self.tasks.push(match gives {
                    Some(How::View(at)) => How::View(at).of(value),
                    _ => Task::Eval(value, false),
                });
            }
        }
    }

    /// The values for the variables of a loop, in this order. The `ref` ones stay lent until the end of all.
    fn passed_on<I: Iterator<Item = (&'a TermRef, Mult)>>(&mut self, values: I) {
        let first = self.tasks.len();
        self.tasks.extend(values.filter(|(_, m)| *m != Mult::Ghost).map(|(t, m)| match m {
            Mult::Ref => Task::Lend(t),
            _ => Task::Eval(t, false),
        }));
        self.tasks[first..].reverse();
    }

    /// Walks a `let`, a match or a loop, whose value is that of the terms at its ends.
    fn block(&mut self, t: &'a Term, how: How) {
        match t {
            Term::Let { run: Run::WithNext, .. } => self.par(t, how),
            Term::Let { mult, name, ty, val, body, span, run } => {
                self.tasks.push(Task::LetEnd { span: *span });
                self.tasks.push(how.of(body));
                self.tasks.push(Task::LetBind { mult: *mult, name, span: *span, ty: ty.as_deref(), val });
                if *run == Run::Spawn {
                    if *mult == Mult::Ghost {
                        self.internal(*span, "`spawn` on a ghost `let`");
                    }
                    self.tasks.push(Task::Spawned(val));
                }
                match mult {
                    Mult::Ghost => {}
                    Mult::Ref => {
                        let at = self.lend(By::Let);
                        if *run == Run::Spawn {
                            self.internal(*span, "`spawn` of a view");
                        }
                        self.tasks.push(Task::View(val, At { span: val.span(), ..at }));
                    }
                    Mult::Many if *run == Run::Here && self.is_function(val) => self.tasks.push(Task::Function(val, For::Let)),
                    _ => self.tasks.push(Task::Eval(val, false)),
                }
            }
            Term::Match { scrut, scrut_ty, eq_name, arms, borrow, span, .. } => {
                let borrowed_var = match &**scrut {
                    Term::Var { idx, .. } => self.level(*idx).is_some_and(|l| self.binders[l].mult == Mult::Ref),
                    _ => false,
                };
                if borrowed_var && !*borrow {
                    self.internal(*span, "a match on a borrowed variable that is not marked as borrowing");
                }
                let borrowed = *borrow || borrowed_var;
                self.tasks.push(Task::MatchStart {
                    span: *span,
                    arms,
                    scrut_ty: scrut_ty.as_deref(),
                    eq_name: eq_name.as_ref(),
                    borrowed,
                    how,
                });
                if borrowed {
                    let at = self.lend(By::Match);
                    self.tasks.push(Task::View(scrut, At { span: scrut.span(), ..at }));
                } else {
                    self.tasks.push(Task::Eval(scrut, false));
                }
            }
            Term::Loop { vars, body, span, .. } => {
                self.tasks.push(Task::LoopEnter { vars, body, span: *span, gives: how });
                self.passed_on(vars.iter().map(|v| (&v.init, v.mult)));
            }
            _ => self.tasks.push(how.of(t)),
        }
    }

    /// Walks a lambda. With `of` it may borrow variables from outside.
    fn lambda(&mut self, t: &'a Term, of: Option<For>) {
        // A lambda with several parameters is one function: whatever holds a value
        // for the first of them is a partial application, and that is an error
        // where it is made.
        let (frame, base) = (self.frame, self.binders.len());
        self.frame = base;
        self.lambdas.push(Lambda { frame: base, may: of.is_some(), held: None });
        let mut body = t;
        while let Term::Lam { mult, name, dom, body: inner, span } = body {
            self.push_binder(*mult, name.clone(), *span, Origin::Named(Some(dom)));
            body = inner;
        }
        let n = self.binders.len() - base;
        self.tasks.push(Task::LamEnd { n, frame, reachable: self.reachable, span: t.span(), of });
        self.tasks.push(Task::Eval(body, false));
    }

    /// Walks a call. With `to` its result is a view, which stands there.
    fn app(&mut self, t: &'a Term, to: Option<At>) {
        let mut args: Vec<&'a Term> = Vec::new();
        let mut head = t;
        while let Term::App { fun, arg, .. } = head {
            args.push(arg);
            head = fun;
        }
        args.reverse();
        let called = self.lend(By::Call);
        let lends = match head {
            Term::Global { name, .. } => self.sigs.lends(name).unwrap_or_default(),
            _ => Vec::new(),
        };
        let sig = match head {
            Term::Global { name, .. } => self.sigs.params(name).map(|ps| (name.clone(), ps)),
            Term::Var { idx, span } => self.called(*idx, *span, &args),
            _ => None,
        };
        if let Term::Lam { .. } = head {
            self.applied_lambda(head, args.len());
        }
        let mut plan: Vec<Task<'a>> = Vec::new();
        let mut functions = false;
        match sig {
            Some((name, ps)) => {
                // More arguments than parameters is an ordinary call whose result is a function
                // applied to the rest: the extra arguments are evaluated (and so consumed if
                // linear), which is what a binder of a function type means (7.2 rule 9).
                if args.len() < ps.len() {
                    for (a, m) in args.iter().zip(&ps) {
                        if matches!(m, Mult::Linear | Mult::Ref) {
                            let what = if *m == Mult::Ref { "a `ref`" } else { "a linear" };
                            self.diags.push(
                                Diag::new(E_CAPTURED, a.span(), format!("partial application of `{name}` holds {what} argument"))
                                    .note("hint: a function value can be called any number of times; give it all its arguments"),
                            );
                        }
                    }
                }
                functions = self.with_functions(head, &ps, &args);
                if self.is_function(head) {
                    // What is called is used like an argument. A call that gives it a part of
                    // its arguments is a new function value, which would hold the same.
                    plan.push(if functions { Task::Function(head, For::Call) } else { Task::Eval(head, false) });
                }
                let more = if args.len() > ps.len() { self.all_returned(head, ps.len(), &args) } else { Vec::new() };
                for (i, a) in args.iter().enumerate() {
                    match ps.get(i).or(more.get(i - ps.len().min(i))).copied().unwrap_or(Mult::Linear) {
                        Mult::Many if functions && self.is_function(a) => plan.push(Task::Function(a, For::Call)),
                        Mult::Ghost => {}
                        Mult::Ref => {
                            let up = lends.iter().any(|l| *l as usize == i);
                            plan.push(Task::View(a, At { span: a.span(), up, ..called }));
                        }
                        Mult::Many | Mult::Linear => plan.push(Task::Eval(a, false)),
                    }
                }
            }
            None => {
                if !matches!(head, Term::Global { .. }) {
                    plan.push(Task::Eval(head, false));
                }
                let mults = self.all_returned(head, 0, &args);
                let ghost = |i: usize| mults.get(i) == Some(&Mult::Ghost);
                plan.extend(args.iter().enumerate().filter(|(i, _)| !ghost(*i)).map(|(_, a)| Task::Eval(a, false)));
            }
        }
        if functions {
            self.calls.push(None);
        }
        self.tasks.push(Task::CallEnd { functions, to });
        self.tasks.extend(plan.into_iter().rev());
    }

    /// The name of the function variable `idx`, called with `args`, and the
    /// multiplicities of its parameters, from its type. `None` for a function that cannot
    /// exist at run time, such as a field: its arguments are taken for consumed.
    fn called(&mut self, idx: u32, span: Span, args: &[&Term]) -> Option<(Name, Vec<Mult>)> {
        let b = &self.binders[self.level(idx)?];
        let mut t = match b.origin {
            Origin::Named(t) | Origin::Let(t, ..) => t?,
            Origin::Field { .. } => return None,
        };
        let name = b.name.clone();
        let mut mults = Vec::new();
        while let Term::Pi { mult, cod, .. } = t {
            mults.push(*mult);
            t = cod;
        }
        if mults.len() < args.len() {
            // It gives a `T` that is a function here. The rest is for that one.
            match self.passed(&Term::Var { idx, span }, args) {
                Some(all) if all.len() == args.len() => mults = all,
                _ => self.internal(span, format!("the type of `{name}` does not show how its arguments are passed")),
            }
        }
        Some((name, mults))
    }

    fn passed(&self, head: &Term, args: &[&Term]) -> Option<Vec<Mult>> {
        self.sigs.passed(self, head, args)
    }

    /// The same as `returned` for all of `args`, also where the type is not written out.
    fn all_returned(&self, f: &Term, n: usize, args: &[&Term]) -> Vec<Mult> {
        let mut mults = self.returned(f, n);
        if n + mults.len() < args.len() {
            if let Some(all) = self.passed(f, args).filter(|all| all.len() > n + mults.len()) {
                mults = all[n..].to_vec();
            }
        }
        mults
    }

    /// The multiplicities of the parameters that `f` has after its first `n` arguments, as far as its type is
    /// written out: for what is called and is the result of another call, or has no name. Such a call consumes
    /// what is linear, and the kernel lets it borrow nothing (`returned.rs` there), so all that is asked here is
    /// which arguments do not exist at run time.
    fn returned(&self, f: &Term, n: usize) -> Vec<Mult> {
        let arrows = |mut t: &Term, mults: &mut Vec<Mult>| {
            while let Term::Pi { mult, cod, .. } = t {
                mults.push(*mult);
                t = cod;
            }
        };
        let mut mults = Vec::new();
        let (mut f, mut n) = (f, n);
        // The types of the variables that are bound on the way.
        let mut bound: Vec<Option<&Term>> = Vec::new();
        loop {
            f = match f {
                Term::Let { ty, body, .. } => {
                    bound.push(ty.as_deref());
                    body
                }
                Term::Var { idx, .. } => {
                    if let Some(ty) = bound.iter().rev().nth(*idx as usize).copied().flatten() {
                        arrows(ty, &mut mults);
                    }
                    break;
                }
                Term::App { .. } => {
                    let (head, args) = spine(f);
                    n += args.len();
                    head
                }
                Term::Global { name, .. } => {
                    mults = self.sigs.params(name).unwrap_or_default();
                    if let Some(ty) = self.sigs.result(name) {
                        arrows(&ty, &mut mults);
                    }
                    break;
                }
                Term::Match { motive: Some(m), .. } => break arrows(&m.body, &mut mults),
                Term::Loop { ret, .. } => break arrows(ret, &mut mults),
                Term::EqElim { motive, .. } => {
                    let mut t = &**motive;
                    while let Term::Lam { body, .. } = t {
                        t = body;
                    }
                    break arrows(t, &mut mults);
                }
                _ => break,
            };
        }
        mults.drain(..n.min(mults.len()));
        mults
    }

    /// Checks a lambda that is applied to `n` arguments where it stands. It consumes them, so
    /// it must not borrow one: nothing would free it. And when it has more parameters, the
    /// result is a function value that holds them.
    fn applied_lambda(&mut self, mut t: &Term, n: usize) {
        let mut params = Vec::new();
        while let Term::Lam { mult, name, body, span, .. } = t {
            params.push((*mult, name, *span));
            t = body;
        }
        let partial = params.len() > n;
        for (mult, name, span) in params.into_iter().take(n) {
            let msg = match mult {
                Mult::Ref => format!("function value takes `ref` parameter `{name}`"),
                Mult::Linear if partial => format!("function value holds the linear argument `{name}`"),
                _ => continue,
            };
            self.diags.push(Diag::new(E_CAPTURED, span, msg).note("hint: bind the function with `let` first and call the variable"));
        }
    }

    /// What the view `t` is made of; `None` for a variable, a block and a term that is not a view.
    fn place_step(&self, t: &'a Term) -> Option<Step<'a>> {
        match t {
            Term::Match { scrut, eq_name: None, arms, borrow: true, .. } => match arms.as_slice() {
                [a] => {
                    let field = matches!(&*a.body, Term::Var { idx, .. } if (*idx as usize) < a.binders.len());
                    field.then_some(Step::Field(scrut))
                }
                _ => None,
            },
            // Without arguments: a constructor without fields, or a constant.
            Term::Global { .. } | Term::App { .. } => {
                let (head, args) = spine(t);
                let Term::Global { name, .. } = head else { return None };
                let params = self.sigs.params(name).filter(|ps| ps.len() == args.len())?;
                match self.sigs.built(name) {
                    Some(built) => Some(Step::Ctor(built, params)),
                    None => self.sigs.lends(name).map(|_| Step::Call),
                }
            }
            _ => None,
        }
    }

    fn call_end(&mut self, refs: &[(usize, Span)], seq0: u64) {
        if !self.reachable {
            return;
        }
        for &(level, bspan) in refs {
            let Some(b) = self.binders.get(level) else { continue };
            if b.quiet || b.mult != Mult::Linear {
                continue;
            }
            if let Status::Consumed { span, seq } = self.status[level] {
                if seq >= seq0 {
                    let msg = format!("`{}` is borrowed and consumed in the same call", b.name);
                    let notes = vec![
                        format!("variable: {}", b.name),
                        format!("borrowed here: {}", show(bspan)),
                        "hint: consume it in a `let` before or after the call that borrows it".into(),
                    ];
                    self.report(level, E_BORROW_AND_CONSUME, span, msg, notes);
                }
            }
        }
    }

    fn use_var(&mut self, idx: u32, span: Span, u: Use) {
        let Some(level) = self.level(idx) else {
            self.internal(span, format!("variable index {idx} is out of scope"));
            return;
        };
        if self.par_result(level) {
            self.internal(span, "a branch of a `par let` uses the result of an earlier one");
            return;
        }
        if !self.reachable || self.binders[level].quiet {
            return;
        }
        if self.binders[level].held.is_some() {
            return self.function_escapes(level, span);
        }
        // Rule 9.
        let linear = matches!(self.binders[level].mult, Mult::Linear | Mult::Ref);
        let captured = linear && level < self.frame && (u == Use::Consume || !self.borrow_from_outside(level, span));
        let b = &self.binders[level];
        let name = b.name.clone();
        match b.mult {
            Mult::Ghost | Mult::Many => {
                // A ghost variable in a runtime position is the kernel's business (E2012);
                // it carries no ownership. A variable that may be copied is a `ref` argument
                // of a function over `T: Own` called at a type of sort `Type(0)`: reading
                // it is always allowed.
                if matches!(u, Use::Borrow(_)) && b.mult == Mult::Ghost {
                    self.internal(span, format!("`ref` argument `{name}` is ghost"));
                }
                return;
            }
            Mult::Linear | Mult::Ref => {}
        }
        if captured {
            let what = if b.mult == Mult::Ref { "borrowed" } else { "linear" };
            let msg = format!("{what} variable `{name}` is used inside a function value");
            let notes = vec![
                format!("variable: {name}"),
                format!("declared here: {}", show(b.span)),
                match u {
                    Use::Consume => "hint: a function value can be called any number of times; pass the value as an argument of the call instead",
                    Use::Borrow(_) => "hint: a function value may borrow a variable only as an argument of a call of a `fn` or `proc`, or as the value of a `let`",
                }
                .into(),
            ];
            self.report(level, E_CAPTURED, span, msg, notes);
            return;
        }
        if b.mult == Mult::Ref {
            if u == Use::Consume {
                let msg = format!("borrowed variable `{name}` cannot be consumed");
                let notes = vec![
                    format!("variable: {name}"),
                    format!("borrowed (`ref`) since: {}", show(b.span)),
                    "hint: a borrowed value can be named with `let`, passed as a `ref` argument, matched on and be the result of a function `-> ref T`; to give it away or keep it, clone it".into(),
                ];
                self.report(level, E_BORROW_CONSUMED, span, msg, notes);
                return;
            }
            // A part of a variable of this function is gone with it.
            let gone = b.owners.iter().find_map(|o| match self.status[*o] {
                Status::Consumed { span, .. } if !self.binders[*o].quiet => Some((*o, span)),
                _ => None,
            });
            if let Some((owner, first)) = gone {
                let whole = self.binders[owner].name.clone();
                let msg = format!("`{name}` is used after `{whole}`, which it is a part of, was consumed");
                let notes = vec![
                    format!("variable: {name}"),
                    format!("`{whole}` was consumed here: {}", show(first)),
                    format!("hint: use `{name}` before `{whole}` is consumed, or match on `{whole}` itself to own its parts"),
                ];
                self.report(level, E_PART_OF_CONSUMED, span, msg, notes);
            }
            return;
        }
        match (self.status[level], u) {
            (Status::Consumed { span: first, .. }, Use::Consume) => {
                let msg = format!("`{name}` is consumed twice");
                let notes = vec![format!("variable: {name}"), format!("first consumed here: {}", show(first)), HINT_REF.into()];
                self.report(level, E_CONSUMED_TWICE, span, msg, notes);
            }
            (Status::Consumed { span: first, seq }, Use::Borrow(seq0)) if seq >= seq0 => {
                let msg = format!("`{name}` is borrowed and consumed in the same call");
                let notes = vec![
                    format!("variable: {name}"),
                    format!("consumed here: {}", show(first)),
                    "hint: consume it in a `let` before or after the call that borrows it".into(),
                ];
                self.report(level, E_BORROW_AND_CONSUME, span, msg, notes);
            }
            (Status::Consumed { span: first, .. }, _) => {
                let msg = format!("`{name}` is used after it was consumed");
                let notes = vec![
                    format!("variable: {name}"),
                    format!("first consumed here: {}", show(first)),
                    "hint: borrow it before it is consumed, or take the result of the consuming call".into(),
                ];
                self.report(level, E_USE_AFTER_CONSUME, span, msg, notes);
            }
            (Status::Unconsumed, Use::Consume) => {
                if b.depth < self.depth {
                    let loop_span = self.loops.get(b.depth as usize).map_or(Span::NONE, |l| l.span);
                    let msg = format!("`{name}` is declared outside the loop and consumed inside it");
                    let notes = vec![
                        format!("variable: {name}"),
                        format!("the loop is here: {}", show(loop_span)),
                        "hint: pass it in as a loop variable and give it back with `break`, or borrow it with `ref`".into(),
                    ];
                    self.report(level, E_LOOP_OUTER_CONSUMED, span, msg, notes);
                } else {
                    self.status[level] = Status::Consumed { span, seq: self.seq };
                    self.seq += 1;
                    if let Some(moves) = &mut self.moves {
                        let value = if let Origin::Let(_, v, _) = b.origin { Some(v.span()) } else { None };
                        moves.push(Moved { name, declared: b.span, value, at: span });
                    }
                }
            }
            (Status::Unconsumed, _) => {}
        }
    }

    /// Checks that the top `n` binders are consumed (when the path is reachable) and pops
    /// them.
    fn close_scope(&mut self, n: usize, end: Span, what: &str) {
        let keep = self.binders.len() - n;
        if self.reachable {
            for level in keep..self.binders.len() {
                let b = &self.binders[level];
                if b.mult == Mult::Linear && !b.quiet && matches!(self.status[level], Status::Unconsumed) {
                    let msg = format!("`{}` is never consumed", b.name);
                    let place = format!("its scope, {what}, ends here: {}", show_end(end));
                    self.report_unconsumed(level, b.span, msg, place, None);
                }
            }
        }
        self.anchors_leave(keep);
        self.binders.truncate(keep);
        self.status.truncate(keep);
    }

    fn next_arm(&mut self) {
        let Some(m) = self.matches.last_mut() else { return };
        if m.next >= m.arms.len() {
            let m = self.matches.pop().expect("match record");
            self.join(m);
            return;
        }
        let i = m.next;
        m.next += 1;
        let arm: &'a Arm = &m.arms[i];
        let borrowed = m.borrowed;
        let owners = m.owners.clone();
        let how = m.how;
        let eq_name = m.eq_name;
        let scrut_ty = m.scrut_ty;
        self.status.clone_from(&m.snapshot);
        self.reachable = m.snap_reachable;
        let mults: Vec<Mult> = if arm.mults.len() != arm.binders.len() {
            self.internal(arm.span, format!("arm `{}` has {} multiplicities for {} binders", arm.ctor, arm.mults.len(), arm.binders.len()));
            vec![Mult::Ghost; arm.binders.len()]
        } else {
            let mut ms = arm.mults.clone();
            for (k, m) in ms.iter_mut().enumerate() {
                if borrowed && *m == Mult::Linear {
                    self.internal(arm.span, format!("binder `{}` of a borrowing match is linear instead of `ref`", arm.binders[k]));
                    *m = Mult::Ghost;
                } else if !borrowed && *m == Mult::Ref {
                    self.internal(arm.span, format!("binder `{}` is `ref` but the match does not borrow", arm.binders[k]));
                    *m = Mult::Ghost;
                }
            }
            ms
        };
        // `e.name` is an arm at the place of `e.name` that gives one of its binders. `with` has its arm at one place, too, but builds a value.
        let gives_field = matches!(&*arm.body, Term::Var { idx, .. } if (*idx as usize) < arm.binders.len());
        let short = gives_field && arm.span == arm.body.span();
        for (index, (name, m)) in arm.binders.iter().zip(mults).enumerate() {
            self.push_binder(m, name.clone(), arm.span, Origin::Field { data: scrut_ty, ctor: &arm.ctor, index, short });
            if let Some(b) = self.binders.last_mut().filter(|_| m == Mult::Ref) {
                b.owners.clone_from(&owners);
            }
        }
        let mut n = arm.binders.len();
        if let Some(h) = eq_name {
            self.push_binder(Mult::Ghost, h.clone(), arm.span, Origin::Named(None));
            n += 1;
        }
        self.tasks.push(Task::NextArm);
        self.tasks.push(Task::ArmEnd { arm: i, n });
        self.tasks.push(how.of(&arm.body));
    }

    fn join(&mut self, m: MatchRec<'a>) {
        let mut results = m.results.into_iter();
        let Some((first_arm, first)) = results.next() else {
            // No arm falls through: the code after the match is unreachable.
            self.status = m.snapshot;
            self.reachable = false;
            return;
        };
        let rest: Vec<(usize, Vec<Status>)> = results.collect();
        for level in 0..m.base {
            let b = &self.binders[level];
            if b.mult != Mult::Linear || b.quiet {
                continue;
            }
            let c0 = matches!(first[level], Status::Consumed { .. });
            let Some((other_arm, other)) = rest.iter().find(|(_, s)| matches!(s[level], Status::Consumed { .. }) != c0) else {
                continue;
            };
            let (yes_arm, yes_state, no_arm) = if c0 { (first_arm, &first, *other_arm) } else { (*other_arm, other, first_arm) };
            let Status::Consumed { span, .. } = yes_state[level] else { continue };
            let yes = &m.arms[yes_arm];
            let no = &m.arms[no_arm];
            let msg = format!("`{}` is consumed in arm `{}` but not in arm `{}`", b.name, yes.ctor, no.ctor);
            let notes = vec![
                format!("variable: {}", b.name),
                format!("arm `{}` ({}) consumes it here: {}", yes.ctor, show(yes.span), show(span)),
                format!("arm `{}` ({}) does not consume it", no.ctor, show(no.span)),
                "hint: consume it in every arm, or in none and after the match".into(),
            ];
            self.report(level, E_ARMS_DISAGREE, span, msg, notes);
        }
        self.status = first;
        self.reachable = true;
    }
}
