//! What a declaration leaves out and the parser fills in (`docs/LANGUAGE.md` 3.6 and 3.7),
//! before proc calls are hoisted and names resolved.
//!
//! **Conditions.** Where a type is expected, an expression that is written as a condition is the
//! proposition that it is true: `ghost ok: 0 <= i` means `ghost ok: Eq(Bool, 0 <= i, true)`. A
//! condition is a comparison, `&&`, `||`, `!`, `true`, `false`, a call of a function that is
//! declared with the result `Bool`, and a variable declared as a `Bool`. None of them could be
//! a type.
//!
//! **Final arguments.** When the last parameters of a declaration are ghost and their types are
//! conditions or written `Eq(Bool, ..)` or `Eq(i64, ..)`, a call may leave out arguments from the
//! end of these, and each stands for `auto`.
//!
//! **First arguments.** A call may leave out all of the first parameters that follow from the
//! others: those whose name stands in the type of a later parameter where a value of that type
//! shows it, and ghost ones that stand so in the result type. A type shows its arguments, and so
//! does a `fn` whose body is a type that shows all of its parameters. Each stands for
//! [`ExprKind::LeftOut`], which the kernel finds.
//!
//! What a call leaves out is decided from the text of the declaration and the number of
//! arguments alone. Of `n` parameters, let the first `m` follow from the others and the last `k`
//! be facts. A call with only one argument list that gives `n - k` to `n` arguments leaves out
//! final ones only. One that gives `n - m - k` to `n - m` leaves out the first `m`, too, unless
//! the first parameter and the first argument are types: that is a function which waits for the
//! rest. So a call that leaves out arguments is never a function that waits for its proofs; that
//! is written `fn(..) => f(..)`. Any other call and a call of a local variable are what they are
//! without this rule.
//!
//! `continue` leaves out the last variables of its loop in the same way.
//!
//! **Names of arguments.** `f(a, count = 3)` says which parameter the argument is for. The place
//! alone decides that, so the name is compared with the declaration and then taken away: the call
//! is the same with it and without it.
//!
//! **`print`.** Where nothing has the name `print`, `print(x)` writes the text of `x`.
//!
//! An `auto` added here has an empty span, just before the `)`, and an argument left out at the
//! start that of the function.

use crate::ast::*;
use crate::by::{self, Defaults, Stands};
use crate::codes;
use crate::interfaces::{is_given, is_mark, Bounds, Own as Members};
use crate::notes::{Notes, Wanted};
use crate::par;
use crate::parser::{self, MAX_NESTING};
use crate::patterns;
use crate::rounds;
use crate::short;
use crate::{Globals, Vis};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use vow_core::builtins::{
    GlobalKind, BOOL, BOOL_FALSE, BOOL_TRUE, I64, IO_PRINT_STR, PROC, SPECIAL_EQ, SPECIAL_EQ_ELIM, SPECIAL_REFL, STD_PRINT, UNFOLD_SUFFIX,
    UNIT,
};
use vow_core::{Diag, FnKind, Link, Mult, Span};

/// What a function gives when it has all its arguments, or what a variable is.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Gives {
    /// A `Bool`, which is a condition where a type is expected.
    Bool,
    /// A type.
    Type,
    #[default]
    Other,
}

/// What is known of the calls of a declaration from its text: the number of its parameters, how
/// many of the last ones are facts, how many of the first ones follow from the others, whether
/// the very first one is a type, and what it gives.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Implied {
    pub params: u32,
    pub facts: u32,
    pub first: u32,
    pub first_is_type: bool,
    pub gives: Gives,
    /// Whether it is a type under another name whose values show all its arguments, as
    /// `fn map.Map(V: Own) -> Own { table.Table(Str, V) }` is.
    pub renames: bool,
}

impl Implied {
    /// Whether calls differ from those of a function of which nothing is known.
    pub fn says_something(self) -> bool {
        self.facts > 0 || self.first > 0 || self.gives != Gives::Other
    }

    /// How many first and how many final arguments a call with `given` leaves out. `by_type` says
    /// whether the first argument is a type.
    fn left_out(self, given: usize, by_type: bool) -> (usize, usize) {
        let (params, facts, first) = self.counts();
        match params.checked_sub(given) {
            Some(n) if n <= facts => (0, n),
            Some(n) if first > 0 && !(self.first_is_type && by_type) => match n.checked_sub(first) {
                Some(rest) if rest <= facts => (first, rest),
                _ => (0, 0),
            },
            _ => (0, 0),
        }
    }
}

impl Implied {
    /// How many parameters the program writes, how many of the last are facts, and how many first ones follow.
    pub(crate) fn counts(self) -> (usize, usize, usize) {
        (self.params as usize, self.facts as usize, self.first as usize)
    }

    /// Whether there are arguments, and a call with none says them all.
    pub(crate) fn all_follow(self) -> bool {
        self.first > 0 && self.params == self.first + self.facts
    }
}

/// A parameter: how it is passed, its name and its type.
type P<'a> = (Mult, &'a str, &'a Expr);

/// Those that the program writes.
fn listed(params: &[Param]) -> Vec<P<'_>> {
    params.iter().filter(|p| !is_given(&p.name.name)).map(|p| (p.mult, p.name.name.as_str(), &p.ty)).collect()
}

fn count(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// Whether `ty` is a condition or written as an equation that `auto` proves, where `hidden` tells
/// the names that do not mean the globals.
fn is_fact(ty: &Expr, hidden: &dyn Fn(&str) -> bool) -> bool {
    let named = |e: &Expr, names: &[&str]| matches!(&e.kind, ExprKind::Name(n) if names.contains(&n.as_str()) && !hidden(n));
    match &ty.kind {
        ExprKind::Holds(_) => true,
        ExprKind::Call { callee, groups } => match groups.as_slice() {
            [g] => g.args.len() == 3 && named(callee, &[SPECIAL_EQ]) && named(&g.args[0], &[BOOL, I64]),
            _ => false,
        },
        _ => false,
    }
}

/// How many of the last of `params` are facts.
fn facts_at_end(params: &[P]) -> usize {
    // A parameter hides the global with its name from the ones after it.
    let first = |n: &str| params.iter().position(|(_, p, _)| *p == n).unwrap_or(usize::MAX);
    let hides = [SPECIAL_EQ, BOOL, I64].map(|n| (n, first(n)));
    let fact = |i: &usize| {
        let (mult, _, ty) = params[*i];
        mult == Mult::Ghost && is_fact(ty, &|n| hides.iter().any(|(m, at)| *m == n && at < i))
    };
    (0..params.len()).rev().take_while(fact).count()
}

/// How many of the last of `params` can stand behind a `where`: facts without a `by`, which has no place there.
fn conditions_at_end(params: &[Param]) -> usize {
    facts_at_end(&listed(params)).min(params.iter().rev().take_while(|p| p.by.is_none()).count())
}

/// How many of the last of `params`, which are completed, are facts.
pub(crate) fn facts(params: &[Param]) -> usize {
    facts_at_end(&listed(params))
}

/// Calls `f` with every variable that a value of the type `ty` shows: one that stands as the type
/// itself, or as an argument of a data type or a builtin type, a side of an equation or a part of a
/// function type that is one. An argument of any other function does not count: `2 * n` does not say
/// what `n` is. `bound` are the variables of the function types around `ty`.
fn shown<'e>(ty: &'e Expr, is_type: &dyn Fn(&str) -> bool, bound: &mut Vec<&'e str>, f: &mut dyn FnMut(&'e str)) {
    match &ty.kind {
        ExprKind::Name(n) if !bound.contains(&n.as_str()) => f(n),
        // `Eq(Bool, e, true)`.
        ExprKind::Holds(e) => shown(e, is_type, bound, f),
        ExprKind::Call { callee, groups } => {
            let (ExprKind::Name(head), [g]) = (&callee.kind, groups.as_slice()) else { return };
            if head == SPECIAL_EQ || head == PROC || is_type(head) {
                g.args.iter().for_each(|a| shown(a, is_type, bound, f));
            }
        }
        ExprKind::Pi { binder, dom, cod } => {
            shown(dom, is_type, bound, f);
            let mark = bound.len();
            bound.extend(binder.as_ref().map(|(_, id)| id.name.as_str()));
            shown(cod, is_type, bound, f);
            bound.truncate(mark);
        }
        _ => {}
    }
}

/// The variables that a value of the type `ty` shows.
fn all_shown<'e>(ty: &'e Expr, is_type: &dyn Fn(&str) -> bool) -> HashSet<&'e str> {
    let mut out = HashSet::new();
    shown(ty, is_type, &mut Vec::new(), &mut |n| {
        out.insert(n);
    });
    out
}

/// Whether `ty` is the type of types.
fn is_sort(ty: &Expr) -> bool {
    matches!(ty.kind, ExprKind::Type(_) | ExprKind::Own)
}

/// What calls of a declaration with `params` may leave out. `in_result` are the names that the
/// result type shows. Takes time linear in the size of the types.
fn of_params(params: &[P], gives: Gives, in_result: &HashSet<&str>, is_type: &dyn Fn(&str) -> bool) -> Implied {
    let facts = facts_at_end(params);
    let written = &params[..params.len() - facts];
    // Of each parameter, the last one after it whose type shows it. One of the same name after it
    // hides it from the types that follow.
    let mut at: HashMap<&str, usize> = HashMap::new();
    let mut last: Vec<Option<usize>> = vec![None; written.len()];
    // The number after the last type: one that has to be given after the first arguments would
    // make a call look like one that gives them.
    let mut types = 0;
    for (j, (_, name, ty)) in written.iter().enumerate() {
        shown(ty, is_type, &mut Vec::new(), &mut |n| {
            if let Some(i) = at.get(n) {
                last[*i] = Some(j);
            }
        });
        if is_sort(ty) {
            types = j + 1;
        }
        if *name != "_" {
            at.insert(name, j);
        }
    }
    // As many as possible, so that there is one way to leave them out: the first `m` follow when
    // each is shown by one of those from `m` on or, a ghost one, by the result.
    let (mut first, mut shown_until) = (0, usize::MAX);
    for (i, (mult, name, _)) in written.iter().enumerate() {
        let result = *mult == Mult::Ghost && in_result.contains(name) && at.get(name) == Some(&i);
        shown_until = shown_until.min(if result { usize::MAX } else { last[i].unwrap_or(0) });
        let m = i + 1;
        if shown_until >= m && types <= m {
            first = m;
        }
    }
    Implied {
        params: count(params.len()),
        facts: count(facts),
        first: count(first),
        first_is_type: params.first().is_some_and(|(_, _, ty)| is_sort(ty)),
        gives,
        renames: false,
    }
}

/// What calls of what `d` declares may leave out, by full name: of itself and of `f.unfold`,
/// or of its constructors. The types of `d` are completed.
fn of_decl(d: &Decl, globals: &Globals, vis: Vis) -> Vec<(String, Implied)> {
    let own = match d {
        Decl::Data { name, .. } => Some(name.name.as_str()),
        _ => None,
    };
    let is_type = |n: &str| own == Some(n) || is_type_name(n, globals, vis);
    let gives = |params: &[P], ty: &Expr| gives(ty, &|n| params.iter().any(|(_, p, _)| *p == n));
    match d {
        Decl::Fn { kind, name, params, decreases, ret, body, .. } => {
            let params = listed(params);
            let body = match &body.kind {
                ExprKind::Block(Block { stmts, tail }) if stmts.is_empty() => &**tail,
                _ => body,
            };
            let shown = if is_sort(ret) && decreases.is_none() { all_shown(body, &is_type) } else { HashSet::new() };
            let renames = matches!(body.kind, ExprKind::Call { .. }) && params.iter().all(|(_, p, _)| shown.contains(p));
            let i = Implied { renames, ..of_params(&params, gives(&params, ret), &all_shown(ret, &is_type), &is_type) };
            let unfold = decreases.iter().filter(|_| *kind == FnKind::Total).map(|_| {
                // It has the parameters of the function and gives a proof.
                (format!("{}{UNFOLD_SUFFIX}", name.name), Implied { first: 0, gives: Gives::Other, ..i })
            });
            [(name.name.clone(), i)].into_iter().chain(unfold).collect()
        }
        Decl::Extern { name, params, ret, .. } => {
            let params = listed(params);
            vec![(name.name.clone(), of_params(&params, gives(&params, ret), &all_shown(ret, &is_type), &is_type))]
        }
        Decl::Data { name, params, ctors, .. } => ctors
            .iter()
            .map(|c| {
                let own = params.iter().map(|p| (Mult::Ghost, p.name.name.as_str(), &p.ty));
                let all: Vec<P> = own.chain(listed(&c.fields)).collect();
                let in_result = params.iter().map(|p| p.name.name.as_str()).collect();
                (format!("{}.{}", name.name, c.name.name), of_params(&all, Gives::Other, &in_result, &is_type))
            })
            .collect(),
        Decl::Axiom { name, ty, .. } => {
            let (mut params, mut ty) = (Vec::new(), ty);
            while let ExprKind::Pi { binder, dom, cod } = &ty.kind {
                let (mult, id) = binder.as_ref().map_or((Mult::Many, "_"), |(m, id)| (*m, id.name.as_str()));
                params.push((mult, id, &**dom));
                ty = cod;
            }
            vec![(name.name.clone(), of_params(&params, gives(&params, ty), &all_shown(ty, &is_type), &is_type))]
        }
        // An interface and an instance are replaced by functions before this.
        Decl::TypeConst { .. } | Decl::Interface { .. } | Decl::Instance(_) | Decl::Foreign { .. } => Vec::new(),
        Decl::Service { name, ops, .. } => ops
            .iter()
            .map(|o| {
                let params = listed(&o.params);
                (
                    format!("{}.{}", name.name, o.name.name),
                    of_params(&params, gives(&params, &o.ret), &all_shown(&o.ret, &is_type), &is_type),
                )
            })
            .collect(),
    }
}

/// Whether the global `n` is a data type or a builtin type, or another name of one.
fn is_type_name(n: &str, globals: &Globals, vis: Vis) -> bool {
    let kind = globals.visible_kind(n, vis);
    [I64, BOOL].contains(&n)
        || matches!(kind, Some(GlobalKind::Data { .. } | GlobalKind::TypeConst { .. }))
        || globals.implied(n, vis).renames
}

/// What a value of the type `ty` is, where `hidden` tells the names that do not mean the globals.
fn gives(ty: &Expr, hidden: &dyn Fn(&str) -> bool) -> Gives {
    match &ty.kind {
        ExprKind::Name(n) if n == BOOL && !hidden(n) => Gives::Bool,
        _ if is_sort(ty) => Gives::Type,
        _ => Gives::Other,
    }
}

/// The names of the parameters of a declaration, in order.
pub type Names = Rc<[String]>;

/// What is known of the declarations of an item: what calls of each may leave out, and the names of
/// its parameters.
#[derive(Clone, Debug, Default)]
pub struct Own {
    pub implied: Vec<(String, Implied)>,
    pub names: Vec<(String, Names)>,
}

impl Own {
    /// [`Globals::beats_variable`] in the bodies of these declarations, which are not among the globals yet.
    fn beats_variable(&self, path: &str, globals: &Globals, vis: Vis) -> bool {
        self.implied.iter().any(|(n, _)| n == path) || globals.beats_variable(path, vis)
    }
}

/// The names of the parameters of all that `d` declares.
fn names_of(d: &Decl) -> Vec<(String, Names)> {
    // A type of results marks the names of its parameters (`crate::foreign`).
    let names = |params: &[Param]| -> Names { params.iter().map(|p| p.name.name.trim_start_matches('%').to_string()).collect() };
    match d {
        Decl::Fn { kind, name, params, decreases, .. } => {
            let own = names(params);
            let unfold = decreases
                .iter()
                .filter(|_| *kind == FnKind::Total)
                .map(|_| (format!("{}{UNFOLD_SUFFIX}", name.name), own.clone()))
                .collect::<Vec<_>>();
            [(name.name.clone(), own)].into_iter().chain(unfold).collect()
        }
        Decl::Extern { name, params, .. } | Decl::TypeConst { name, params, .. } => vec![(name.name.clone(), names(params))],
        Decl::Data { name, params, ctors, .. } => {
            let of = |c: &Ctor| params.iter().chain(&c.fields).map(|p| p.name.name.clone()).collect();
            let ctors = ctors.iter().map(|c| (format!("{}.{}", name.name, c.name.name), of(c)));
            [(name.name.clone(), names(params))].into_iter().chain(ctors).collect()
        }
        Decl::Axiom { name, ty, .. } => {
            let (mut all, mut ty) = (Vec::new(), ty);
            while let ExprKind::Pi { binder, cod, .. } = &ty.kind {
                all.push(binder.as_ref().map_or("_", |(_, id)| &id.name).to_string());
                ty = cod;
            }
            vec![(name.name.clone(), all.into())]
        }
        Decl::Interface { .. } | Decl::Instance(_) => Vec::new(),
        Decl::Service { name, ops, .. } => ops.iter().map(|o| (format!("{}.{}", name.name, o.name.name), names(&o.params))).collect(),
        // What it stands for is declared by itself.
        Decl::Foreign { .. } => Vec::new(),
    }
}

/// What is wrong with `n`, the name of an argument at the place `at` of `names`. `whose` these are.
fn wrong_name(n: &Ident, at: usize, names: &[String], whose: &str, kind: &str, known: &dyn Fn(&str) -> bool) -> Option<Diag> {
    let right = names.get(at);
    if right == Some(&n.name) && n.name != "_" {
        return None;
    }
    let expected = match right {
        Some(r) if r != "_" => format!("`{r}` at this place"),
        Some(_) => format!("only a value, because the {kind} at this place has no name"),
        None => format!("only a value, because there is no {kind} at this place"),
    };
    let message = format!("the name of an argument of {whose}: expected {expected}, found `{}`", n.name);
    let d = Diag::new(codes::ARGUMENT_NAME, n.span, message);
    let order = || names.iter().map(String::as_str).filter(|n| *n != "_").collect::<Vec<_>>().join(", ");
    Some(match right {
        Some(r) if r != "_" && n.name != "_" && names.contains(&n.name) => {
            d.note(format!("hint: a name moves no argument: they stand in the order `{}`, and `{r}` comes here", order()))
        }
        Some(r) if r != "_" && known(&n.name) => {
            d.note(format!("hint: write `{r} = ..`; to compare `{}` with a value, write `{} == ..`", n.name, n.name))
        }
        Some(r) if r != "_" => d.note(format!("hint: write `{r} = ..`, or only the value")),
        _ => d.note("hint: write only the value"),
    })
}

/// A message about the name before the value of a `print`.
fn wrong_print(n: &Ident) -> Diag {
    Diag::new(codes::ARGUMENT_NAME, n.span, format!("an argument of `print` with a name: expected only the value, found `{}`", n.name))
        .note("hint: write only the value")
}

/// Compares the `names` in the arguments of a `continue` in a `for` with what the loop carries.
pub fn names_of_continue(names: &[ArgName], carried: &[String], diags: &mut Vec<Diag>) {
    diags.extend(names.iter().find_map(|n| wrong_name(&n.name, n.at, carried, "`continue`", "value", &|_| false)));
}

/// Fills in what the declarations `ds` leave out: one, or the members of a group. `notes` takes
/// down what they could leave out and what they do. `members` says what the names of members mean in
/// an interface or an instance. Returns what is known of their calls.
pub fn complete(
    ds: &mut [&mut Decl],
    globals: &Globals,
    vis: Vis,
    later: &HashMap<String, Option<FnKind>>,
    notes: Notes,
    members: Option<&Members>,
    diags: &mut Vec<Diag>,
) -> Own {
    let mut c = Completer {
        own: Own::default(),
        globals,
        vis,
        later,
        locals: Vec::new(),
        loops: Vec::new(),
        written: Vec::new(),
        spent: patterns::Spent::again(),
        levels: 0,
        members,
        notes,
        diags,
    };
    // No type of theirs mentions one of them, so what may be left out is known before the bodies.
    for d in ds.iter_mut() {
        c.locals.clear();
        match &mut **d {
            Decl::Data { params, ctors, .. } => {
                c.params(params);
                for ctor in ctors {
                    let mark = c.locals.len();
                    c.params(&mut ctor.fields);
                    c.locals.truncate(mark);
                }
            }
            Decl::Fn { params, ret, needs, .. } => {
                c.params(params);
                c.ty(ret);
                needs.iter_mut().flat_map(|n| &mut n.args).for_each(|a| c.expr(a));
            }
            Decl::Extern { params, ret, .. } => {
                c.params(params);
                c.ty(ret);
            }
            Decl::TypeConst { params, .. } => c.params(params),
            Decl::Axiom { ty, .. } => c.ty(ty),
            Decl::Interface { .. } | Decl::Instance(_) => {}
            // It is not yet an ordinary declaration.
            Decl::Foreign { .. } => {}
            Decl::Service { params, ops, .. } => {
                c.params(params);
                for op in ops {
                    let mark = c.locals.len();
                    c.params(&mut op.params);
                    c.ty(&mut op.ret);
                    c.locals.truncate(mark);
                }
            }
        }
    }
    let own =
        Own { implied: ds.iter().flat_map(|d| of_decl(d, globals, vis)).collect(), names: ds.iter().flat_map(|d| names_of(d)).collect() };
    c.own.clone_from(&own);
    for d in ds {
        c.locals.clear();
        if let Decl::Fn { params, decreases, body, .. } = &mut **d {
            for p in params.iter() {
                c.bind(&p.name, &p.ty);
            }
            if let Some(m) = decreases {
                c.expr(m);
            }
            c.expr(body);
        }
        c.note(d);
    }
    own
}

/// `params` with their places.
fn placed(params: &[Param]) -> Vec<(&Ident, &Expr, Span)> {
    params.iter().filter(|p| !is_given(&p.name.name)).map(|p| (&p.name, &p.ty, p.span)).collect()
}

/// A name in scope: how many arguments it takes and what it is with them.
struct Local {
    name: String,
    params: usize,
    gives: Gives,
}

struct Completer<'a> {
    own: Own,
    globals: &'a Globals,
    vis: Vis<'a>,
    /// The names that the file declares after this declaration.
    later: &'a HashMap<String, Option<FnKind>>,
    locals: Vec<Local>,
    /// What `continue` may leave out in the enclosing loops, innermost last, and their variables.
    loops: Vec<(Implied, Names)>,
    /// Whether each of them is written, and not what a `for` stands for.
    written: Vec<bool>,
    /// What patterns have used up, and how deep the tests around this place are nested.
    spent: patterns::Spent,
    levels: usize,
    members: Option<&'a Members>,
    notes: Notes<'a>,
    diags: &'a mut Vec<Diag>,
}

impl Completer<'_> {
    /// Takes down how the header of `d`, which is complete, is written.
    fn note(&mut self, d: &Decl) {
        self.notes.item = d.span();
        let hidden = |params: &[Param], n: &str| params.iter().any(|p| p.name.name == n);
        match d {
            Decl::Data { ctors, refines: true, .. } => {
                if let Some(c) = ctors.first() {
                    self.notes.refinement(&placed(&c.fields), c.span);
                }
            }
            Decl::Data { ctors, .. } => {
                for c in ctors {
                    let facts = facts_at_end(&listed(&c.fields));
                    self.notes.facts(&placed(&c.fields), if facts == 1 { 1 } else { 0 }, c.name.span.end, c.span.end, None, "");
                }
            }
            Decl::Service { ops, .. } => {
                for o in ops {
                    let facts = facts_at_end(&listed(&o.params));
                    self.notes.facts(&placed(&o.params), if facts == 1 { 1 } else { 0 }, o.name.span.end, o.ret.span.end, None, "");
                    self.notes.result(&o.ret, matches!(&o.ret.kind, ExprKind::Name(n) if n == UNIT && !hidden(&o.params, n)));
                }
            }
            Decl::Fn { kind, name, params, ret, body, .. } => {
                self.notes.facts(&placed(params), conditions_at_end(params), name.span.end, ret.span.end, Some(d.span()), "");
                match kind {
                    FnKind::Proc if name.name == "main" => self.notes.main(ret, body),
                    FnKind::Proc => self.notes.result(ret, matches!(&ret.kind, ExprKind::Name(n) if n == UNIT && !hidden(params, n))),
                    FnKind::Total => {}
                }
            }
            Decl::Extern { kind, name, params, ret, link, .. } => {
                if *link == Link::Builtin {
                    self.notes.facts(&placed(params), conditions_at_end(params), name.span.end, ret.span.end, Some(d.span()), "");
                }
                if *kind == FnKind::Proc {
                    self.notes.result(ret, matches!(&ret.kind, ExprKind::Name(n) if n == UNIT && !hidden(params, n)));
                }
            }
            Decl::TypeConst { .. } | Decl::Axiom { .. } | Decl::Interface { .. } | Decl::Instance(_) | Decl::Foreign { .. } => {}
        }
    }

    /// Whether `ty` is `Eq(Bool, c, true)` with a `c` that is written as a condition.
    fn is_equation(&self, ty: &Expr) -> bool {
        match &ty.kind {
            ExprKind::Call { groups, .. } => {
                is_fact(ty, &|n| self.local(n).is_some()) && groups.iter().any(|g| g.args.get(1).is_some_and(|c| self.is_condition(c)))
            }
            _ => false,
        }
    }

    fn local(&self, name: &str) -> Option<&Local> {
        self.locals.iter().rfind(|l| l.name == name)
    }

    /// Adds the name of a variable of the type `ty`.
    fn bind(&mut self, name: &Ident, ty: &Expr) {
        let (mut params, mut ty) = (0, ty);
        while let ExprKind::Pi { cod, .. } = &ty.kind {
            params += 1;
            ty = cod;
        }
        let gives = gives(ty, &|n| self.local(n).is_some());
        self.locals.push(Local { name: name.name.clone(), params, gives });
    }

    /// Adds a name of which nothing is known.
    fn unknown(&mut self, name: &Ident) {
        self.locals.push(Local { name: name.name.clone(), params: 0, gives: Gives::Other });
    }

    /// Adds the name of a `let`.
    fn bind_let(&mut self, name: &Ident, ty: Option<&Expr>, val: &Expr) {
        match ty {
            Some(ty) => self.bind(name, ty),
            None => {
                let gives = if self.is_condition(val) {
                    Gives::Bool
                } else if self.is_type(val) {
                    Gives::Type
                } else {
                    Gives::Other
                };
                self.locals.push(Local { name: name.name.clone(), params: 0, gives });
            }
        }
    }

    fn params(&mut self, params: &mut [Param]) {
        for p in params {
            // The type of one that stands for a member is complete.
            if !is_given(&p.name.name) {
                self.ty(&mut p.ty);
            }
            self.bind(&p.name, &p.ty);
        }
    }

    fn implied(&self, callee: &Expr) -> Implied {
        let ExprKind::Name(path) = &callee.kind else { return Implied::default() };
        if self.local(path).is_some() {
            return Implied::default();
        }
        match self.own.implied.iter().find(|(n, _)| n == path) {
            Some((_, i)) => *i,
            None => self.globals.implied(path, self.vis),
        }
    }

    /// What a call of `callee` asks of the types in it.
    fn bounds(&self, callee: &Expr) -> Option<Rc<Bounds>> {
        let ExprKind::Name(path) = &callee.kind else { return None };
        if self.local(path).is_some() {
            return None;
        }
        // One that is being declared is not visible yet.
        let own = self.own.names.iter().any(|(n, _)| n == path).then(|| self.globals.bounds.get(path)).flatten();
        own.or_else(|| self.globals.bounds(path, self.vis)).cloned()
    }

    /// The parameters of `callee` that a call may leave to an instance.
    fn defaults(&self, callee: &Expr) -> Option<Rc<Defaults>> {
        let ExprKind::Name(path) = &callee.kind else { return None };
        if self.local(path).is_some() {
            return None;
        }
        let own = self.own.names.iter().any(|(n, _)| n == path).then(|| self.globals.defaults.get(path)).flatten();
        own.or_else(|| self.globals.defaults(path, self.vis)).cloned()
    }

    /// What stands for the parameter that is `by` the function `what` in a call of `callee` that leaves it out.
    fn by_instance(&mut self, what: &str, callee: Span) -> Expr {
        let Some(mut e) = by::argument(what, self.globals, callee) else {
            let message =
                format!("this call leaves an argument to `{what}`, which no file of the program has: expected an import of its module");
            let hint = match what.starts_with("std.") {
                true => format!("hint: `import \"{}\";`, or give the argument", crate::OPERATORS),
                false => "hint: import it, or give the argument".to_string(),
            };
            self.diags.push(Diag::new(codes::NOT_AN_INTERFACE, callee, message).note(hint));
            return Expr { kind: ExprKind::Hole, span: callee };
        };
        // What it leaves out itself is not in the text.
        let notes = std::mem::replace(&mut self.notes.wanted, Wanted::Nothing);
        self.expr(&mut e);
        self.notes.wanted = notes;
        e
    }

    /// Writes the function that the name of a member means in the place of `callee`, and gives it its
    /// type in `args`.
    fn member(&mut self, callee: &mut Expr, args: &mut Vec<Expr>) {
        let ExprKind::Name(name) = &callee.kind else { return };
        if self.local(name).is_some() {
            return;
        }
        if let Some(d) = self.members.and_then(|m| m.too_early(name, callee.span)) {
            self.diags.push(d);
            // Nothing more is said of it.
            callee.kind = ExprKind::Hole;
            return;
        }
        if let Some((function, of)) = self.members.and_then(|m| m.meaning(name, callee.span)) {
            *callee = function;
            args.insert(0, of);
        }
    }

    /// What `e` is, a name or a call with all arguments, where that is known.
    fn gives(&self, e: &Expr) -> Gives {
        let (callee, args) = match &e.kind {
            ExprKind::Name(_) => (e, 0),
            ExprKind::Call { callee, groups } => {
                let args: usize = groups.iter().map(|g| g.args.iter().filter(|a| !is_mark(a)).count()).sum();
                let marked = groups.iter().any(|g| g.args.iter().any(is_mark));
                let full = if marked { None } else { self.bounds(callee).map(|b| b.len()).filter(|n| *n < args) };
                (&**callee, args - full.unwrap_or(0))
            }
            _ => return Gives::Other,
        };
        let ExprKind::Name(path) = &callee.kind else { return Gives::Other };
        if let Some(l) = self.local(path) {
            return if l.params == args { l.gives } else { Gives::Other };
        }
        if [BOOL_TRUE, BOOL_FALSE].contains(&path.as_str()) {
            return Gives::Bool;
        }
        let i = self.implied(callee);
        if i.params as usize == args {
            i.gives
        } else {
            Gives::Other
        }
    }

    /// Whether `e`, completed, is written as a condition.
    fn is_condition(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Binary { ops, .. } => ops.iter().any(|(op, _)| op.level() == Level::Comparison),
            ExprKind::Logic { .. } | ExprKind::Not { .. } | ExprKind::Bool(_) => true,
            // `x in ..` where `x` is not a name.
            ExprKind::Block(b) if short::starts_with(b, short::TESTED) => self.is_condition(&b.tail),
            _ => self.gives(e) == Gives::Bool,
        }
    }

    /// Whether `e` is written as a type.
    fn is_type(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Type(_) | ExprKind::Own | ExprKind::Pi { .. } | ExprKind::Holds(_) | ExprKind::Global(_) => true,
            ExprKind::Name(n) if self.local(n).is_none() && is_type_name(n, self.globals, self.vis) => true,
            ExprKind::Call { callee, .. } => match &callee.kind {
                ExprKind::Name(n)
                    if self.local(n).is_none() && (n == SPECIAL_EQ || n == PROC || is_type_name(n, self.globals, self.vis)) =>
                {
                    true
                }
                _ => self.gives(e) == Gives::Type,
            },
            _ => self.gives(e) == Gives::Type,
        }
    }

    /// Completes `e`, which stands where a type does.
    fn ty(&mut self, e: &mut Expr) {
        let span = e.span;
        if let ExprKind::Condition(cond) = &mut e.kind {
            let mut cond = std::mem::replace(&mut **cond, Expr { kind: ExprKind::Hole, span });
            self.expr(&mut cond);
            *e = if is_fact(&cond, &|n| self.local(n).is_some()) {
                self.notes.equation(&cond, self.is_equation(&cond));
                cond
            } else {
                self.notes.condition(span);
                if self.is_type(&cond) {
                    self.diags.push(
                        Diag::new(
                            codes::WHERE_CONDITION,
                            span,
                            "expected a condition after `where` (a `Bool`, or an equation of the type `i64` or `Bool`), found another type",
                        )
                        .note("hint: any other proposition is a parameter or a field, `ghost h: P`, and calls give the proof of it"),
                    );
                }
                Expr { kind: ExprKind::Holds(Box::new(cond)), span }
            };
            return;
        }
        self.expr(e);
        if self.is_condition(e) {
            self.notes.condition(span);
            let cond = std::mem::replace(e, Expr { kind: ExprKind::Hole, span });
            *e = Expr { kind: ExprKind::Holds(Box::new(cond)), span };
        } else {
            self.notes.equation(e, self.is_equation(e));
        }
    }

    /// Adds the arguments left out of `args`, a list of `callee` that ends at the end of `whole`
    /// with its `)`. Returns the places of all but the final ones.
    fn fill(
        &mut self,
        args: &mut Vec<Expr>,
        names: &[ArgName],
        (i, defaults): (Implied, Option<&Defaults>),
        callee: Span,
        whole: Span,
    ) -> Vec<usize> {
        let by = defaults.map_or(&[][..], |d| &d.by);
        // Of a type nothing else is known.
        let count = defaults.map_or(i.params as usize, |d| d.params);
        let (_, facts, first) = i.counts();
        // Where one with a `by` is left out something else stands.
        let is_auto =
            |(k, a): &(usize, &Expr)| matches!(a.kind, ExprKind::Auto) && a.span.start < a.span.end && by.iter().all(|(at, _)| at != k);
        let autos = args.iter().enumerate().rev().take(facts).take_while(is_auto);
        let autos = if args.len() == count { autos.count() } else { 0 };
        if let (Some(last), true) = (args.last(), autos > 0) {
            let from = args.len().checked_sub(autos + 1).and_then(|k| args.get(k)).map(|a| a.span.end);
            let at = args.len() - autos;
            let named = names.iter().find(|n| n.at == at).map(|n| n.name.span.start);
            let first = named.or(args.get(at).map(|a| a.span.start)).unwrap_or(last.span.start);
            self.notes.written.push(Span::new(last.span.file, from.unwrap_or(first), last.span.end));
        }
        let typed = i.first_is_type && args.first().is_some_and(|a| self.is_type(a));
        let Some(plan) = (by::Params { count, first, facts, by }).plan(args.len(), typed) else { return Vec::new() };
        let behind = |at: usize| by.iter().find(|(k, _)| *k == at).map_or("", |(_, what)| what.as_str());
        let end = Span::new(whole.file, whole.end.saturating_sub(1), whole.end.saturating_sub(1));
        let (mut given, mut written) = (std::mem::take(args).into_iter(), Vec::new());
        for (k, s) in plan.iter().enumerate() {
            let follows = k < first && plan[0] != Stands::Given;
            args.push(match s {
                Stands::Given => {
                    let Some(a) = given.next() else { break };
                    written.push((k, a.span));
                    a
                }
                // No file needs to have what is behind a `by` as long as something else can say it.
                Stands::By if !follows || self.globals.has(behind(k)) => by::left(self.by_instance(behind(k), callee), follows),
                Stands::By | Stands::Follows => Expr { kind: ExprKind::LeftOut, span: callee },
                Stands::Proof => Expr { kind: ExprKind::Auto, span: end },
            });
        }
        // Who writes the names of arguments wants to see them.
        let could = if names.is_empty() { first } else { 0 };
        let hidden = by.iter().any(|(k, what)| plan[*k] == Stands::By && by::is_hidden(what, |n| self.local(n).is_some()));
        self.notes.arguments(&plan, callee, &written, (could, hidden), whole.end, &|at| by::text(behind(at), self.globals));
        (0..args.len()).filter(|k| !matches!(plan[*k], Stands::Given | Stands::Proof)).collect()
    }

    /// The call at `span` of `path` with `args`, for `vow fmt --light`: a constructor that takes fields of another value.
    fn copied(&mut self, path: &str, args: &[Expr], i: Implied, span: Span) {
        if self.notes.wanted != Wanted::Forms || self.local(path).is_some() {
            return;
        }
        if let Some(GlobalKind::Ctor { .. }) = self.globals.visible_kind(path, self.vis) {
            let names = self.globals.names(path, self.vis).unwrap_or_default();
            let local = |n: &str| self.locals.iter().any(|l| l.name == n);
            self.notes.copied(args, &names, i.first as usize, span, &local);
        }
    }

    /// Compares the names in the first argument list of a call of `callee`, whose arguments start
    /// behind those that are `left` out, with the declaration, and takes them away. If `given`, the call does not
    /// write what the function asks for by itself.
    fn argument_names(&mut self, callee: &Expr, groups: &mut [ArgGroup], left: &[usize], given: bool) {
        let mut lists = groups.iter_mut().map(|g| std::mem::take(&mut g.names));
        let names = lists.next().unwrap_or_default();
        let none = |n: &ArgName, message: &str| Diag::new(codes::ARGUMENT_NAME, n.name.span, message).note("hint: write only the value");
        let later = lists.flatten().next().map(|n| {
            none(&n, "an argument with a name: expected only a value after the first `(..)`, which goes to the result, found a name")
        });
        self.diags.extend(later);
        if names.is_empty() {
            return;
        }
        let path = match &callee.kind {
            ExprKind::Name(path) if self.local(path).is_none() => Some(path),
            _ => None,
        };
        let declared = path.and_then(|p| match self.own.names.iter().find(|(n, _)| n == p) {
            Some((_, names)) => Some(names.clone()),
            None => self.globals.names(p, self.vis),
        });
        if let (Some(path), Some(declared)) = (path, declared) {
            let declared: Names = if given { declared.iter().filter(|n| !is_given(n)).cloned().collect() } else { declared };
            let known = |n: &str| self.local(n).is_some();
            let whose = format!("`{path}`");
            let wrong = names.iter().find_map(|n| {
                wrong_name(&n.name, left.iter().fold(n.at, |at, l| at + usize::from(*l <= at)), &declared, &whose, "parameter", &known)
            });
            self.diags.extend(wrong);
            return;
        }
        // What is not declared, or not read, is told where the names are looked up.
        let special = |p: &str| [SPECIAL_EQ, SPECIAL_REFL, SPECIAL_EQ_ELIM, PROC].contains(&p);
        let value = |p: &str| p.split('.').next().is_some_and(|v| self.local(v).is_some());
        if path.is_none_or(|p| special(p) || value(p)) {
            let message =
                "an argument with a name: expected a call of a declaration by its name, found one of a value or of a built-in form";
            self.diags.extend(names.first().map(|n| none(n, message)));
        }
    }

    /// Writes the call that `print(x)` or `print_line(x)` stands for in its place, where nothing has
    /// that name. Returns whether it is one of these.
    fn print(&mut self, callee: &mut Expr, groups: &mut [ArgGroup]) -> bool {
        let ExprKind::Name(name) = &callee.kind else { return false };
        let line = name == "print_line";
        if !line && name != "print" {
            return false;
        }
        let known = self.local(name).is_some()
            || self.later.contains_key(name)
            || self.own.implied.iter().any(|(n, _)| n == name)
            || self.globals.visible_kind(name, self.vis).is_some();
        let [ArgGroup { args, .. }] = groups else { return false };
        if known || args.len() != 1 {
            return false;
        }
        let Some(x) = args.pop() else { return false };
        let at = x.span;
        let one = matches!(x.kind, ExprKind::Str(_)).then(|| x.clone());
        let mut parts = match x.kind {
            ExprKind::Text(parts) => parts,
            ExprKind::Str(_) => vec![x],
            _ => vec![Expr { kind: ExprKind::Str(Rc::from([])), span: Span::new(at.file, at.start, at.start) }, x],
        };
        if line {
            match parts.last_mut() {
                Some(Expr { kind: ExprKind::Str(bytes), .. }) => *bytes = bytes.iter().copied().chain(*b"\n").collect(),
                _ => parts.push(Expr { kind: ExprKind::Str(Rc::from(*b"\n")), span: Span::new(at.file, at.end, at.end) }),
            }
        }
        let (f, arg) = match <[Expr; 1]>::try_from(parts) {
            Ok([literal]) => (IO_PRINT_STR, literal),
            Err(parts) => (STD_PRINT, Expr { kind: ExprKind::Text(parts), span: at }),
        };
        self.notes.print(callee.span, f, one.as_ref(), at, line);
        args.push(arg);
        callee.kind = ExprKind::Name(f.to_string());
        true
    }

    /// Whether `name` is new here and `used` where it is not bound, so that as the last arm of a
    /// match it gives the value a name. Any other name there is that of a constructor.
    fn names_rest(&self, name: &str, used: &Expr) -> bool {
        self.local(name).is_none()
            && !self.own.implied.iter().any(|(n, _)| n == name)
            && self.globals.visible_kind(name, self.vis).is_none()
            && par::mention(used, &[name], &|path| self.own.beats_variable(path, self.globals, self.vis)).is_some()
    }

    /// Makes the last arm `other => ..` of `m` one for the rest, where `other` is the value.
    fn name_rest(&self, m: &mut Match) {
        let Some(last) = m.arms.last_mut() else { return };
        let special = matches!(last.ctor.name.as_str(), "true" | "false" | patterns::REST | patterns::REST_IF_ANY);
        if last.binders.is_empty() && !special && self.names_rest(&last.ctor.name, &last.body) {
            let name = std::mem::replace(&mut last.ctor.name, patterns::REST.into());
            last.binders.push(Ident { name, span: last.ctor.span });
        }
    }

    fn scoped<'i>(&mut self, names: impl IntoIterator<Item = &'i Ident>, e: &mut Expr) {
        let mark = self.locals.len();
        for name in names {
            self.unknown(name);
        }
        self.expr(e);
        self.locals.truncate(mark);
    }

    /// Writes what the short form `e` stands for in its place, and completes that.
    fn short(&mut self, e: &mut Expr) {
        let span = e.span;
        let ExprKind::Short(s) = std::mem::replace(&mut e.kind, ExprKind::Hole) else { return };
        let full = {
            let local = |n: &str| self.locals.iter().any(|l| l.name == n);
            let global = |n: &str| self.own.beats_variable(n, self.globals, self.vis);
            self.notes.short_form(&s, span, &local, &global)
        };
        let s = match *s {
            Short::With { mut value, mut fields } => {
                self.expr(&mut value);
                fields.iter_mut().for_each(|(_, new)| self.expr(new));
                let mut spent = std::mem::take(&mut self.spent);
                let local = |n: &str| self.local(n).is_some();
                let global = |n: &str| self.own.beats_variable(n, self.globals, self.vis);
                *e = short::with(value, fields, span, &mut spent, &local, &global);
                self.spent = spent;
                self.notes.written_out(full);
                return;
            }
            s => Box::new(s),
        };
        let levels = self.levels;
        *e = match *s {
            Short::In { value, at, within } => short::is_in(value, at, within, span, &mut self.spent, self.diags),
            Short::With { value, .. } => value,
            Short::For(mut f) => {
                // Only variables in it get other names, and what a short form in it stands for has some, too.
                if let Over::Each(of) = &mut f.over {
                    self.expr(of);
                }
                let local = |n: &str| self.locals.iter().any(|l| l.name == n);
                let global = |n: &str| self.own.beats_variable(n, self.globals, self.vis);
                let constant = |n: &str| self.globals.is_of_constant(n, self.vis);
                rounds::written_out(*f, span, &mut self.spent, &local, &global, &constant, self.diags)
            }
            Short::Rest { m, cases } => {
                self.levels += patterns::levels(&cases);
                if self.levels > 2 * MAX_NESTING as usize {
                    self.diags.push(parser::too_deep(span));
                    self.levels = levels;
                    return;
                }
                let is_value = patterns::last_name(&cases).is_some_and(|(name, body)| self.names_rest(&name.name, body));
                let lasting =
                    matches!(&m.scrut.kind, ExprKind::Name(path) if self.globals.is_constant(path, self.vis) && self.local(path).is_none());
                patterns::rest(m, cases, is_value, lasting, span, &mut self.spent, self.diags)
            }
        };
        self.expr(e);
        self.levels = levels;
        self.notes.written_out(full);
    }

    fn expr(&mut self, e: &mut Expr) {
        let span = e.span;
        match &mut e.kind {
            ExprKind::Name(_) => {
                let mut callee = e.clone();
                let mut args = Vec::new();
                self.member(&mut callee, &mut args);
                if !args.is_empty() {
                    if let Some(b) = self.bounds(&callee) {
                        b.mark(&mut args, span);
                    }
                    e.kind = ExprKind::Call { callee: Box::new(callee), groups: vec![ArgGroup::new(args, span)] };
                }
            }
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Type(_)
            | ExprKind::Hole
            | ExprKind::Own
            | ExprKind::Auto
            | ExprKind::LeftOut
            | ExprKind::Global(_)
            | ExprKind::Float(_) => {}
            ExprKind::Str(bytes) => self.notes.string(span, bytes),
            ExprKind::Condition(e) | ExprKind::Holds(e) | ExprKind::List(e) => self.expr(e),
            ExprKind::Loop { vars, ret, ends, body } => {
                let short = self.notes.counted(vars, ret, body, span).filter(|_| matches!(ends, Rounds::Unsaid));
                for v in vars.iter_mut() {
                    self.expr(&mut v.init);
                }
                self.ty(ret);
                let mark = self.locals.len();
                for v in vars.iter_mut() {
                    self.ty(&mut v.ty);
                    self.bind(&v.name, &v.ty);
                }
                let facts = {
                    let list: Vec<_> = vars.iter().map(|v| (v.mult, v.name.name.as_str(), &v.ty)).collect();
                    let shadowed = |n: &str| self.locals.get(..mark).is_some_and(|l| l.iter().any(|x| x.name == n));
                    let shadowed = [SPECIAL_EQ, BOOL, I64].into_iter().any(shadowed);
                    // What is written as a condition is one whatever those names are.
                    let holds =
                        list.iter().rev().take_while(|(m, _, ty)| *m == Mult::Ghost && matches!(ty.kind, ExprKind::Holds(_))).count();
                    if shadowed {
                        holds
                    } else {
                        facts_at_end(&list)
                    }
                };
                let all: Vec<_> = vars.iter().map(|v| (&v.name, &v.ty, v.span)).collect();
                let starts = vars.iter().rev().take(facts).take_while(|v| matches!(v.init.kind, ExprKind::Auto)).count();
                let written = self.notes.starts_with(span, "loop");
                self.written.push(written);
                if written {
                    self.notes.facts(&all, starts, span.start + 4, ret.span.end, Some(span), " = auto");
                }
                let names = vars.iter().map(|v| v.name.name.clone()).collect();
                ends.measure_mut().into_iter().for_each(|m| self.expr(m));
                self.loops.push((Implied { params: count(vars.len()), facts: count(facts), ..Implied::default() }, names));
                self.expr(body);
                self.loops.pop();
                self.written.pop();
                self.locals.truncate(mark);
                self.notes.written_out(short);
            }
            ExprKind::Continue { args, names } => {
                for a in args.iter_mut() {
                    self.expr(a);
                }
                let (i, own) = self.loops.last().cloned().unwrap_or_default();
                let known = |n: &str| !own.iter().any(|o| o == n) && self.local(n).is_some();
                let wrong = |n: &ArgName| wrong_name(&n.name, n.at, &own, "`continue`", "variable", &known);
                let names = std::mem::take(names);
                let wrong = names.iter().find_map(wrong);
                self.diags.extend(wrong);
                if self.written.last() == Some(&false) {
                    // It gives the number and all values: only the proofs are left out.
                    let (_, last) = i.left_out(args.len(), false);
                    let at = Span::new(span.file, span.end, span.end);
                    args.extend((0..last).map(|_| Expr { kind: ExprKind::Auto, span: at }));
                } else {
                    let word = Span::new(span.file, span.start, span.start + 8);
                    self.fill(args, &names, (i, None), word, span);
                }
            }
            ExprKind::Break { value } => self.expr(value),
            ExprKind::Call { callee, groups } => {
                if let Some(g) = groups.first_mut() {
                    let written = g.args.len();
                    self.member(callee, &mut g.args);
                    let added = g.args.len() - written;
                    g.names.iter_mut().for_each(|n| n.at += added);
                }
                let print = self.print(callee, groups);
                self.expr(callee);
                for a in groups.iter_mut().flat_map(|g| &mut g.args) {
                    self.expr(a);
                }
                if print {
                    for g in groups.iter_mut() {
                        for n in std::mem::take(&mut g.names) {
                            self.diags.push(wrong_print(&n.name));
                        }
                    }
                    return;
                }
                let mut i = self.implied(callee);
                let mut asks = self.bounds(callee);
                let mut given = asks.is_some();
                if let (Some(b), Some(g)) = (&asks, groups.first()) {
                    // The call gives what the function asks for by itself.
                    let all = i.params as usize + b.len();
                    let args = g.args.len();
                    if g.args.iter().any(is_mark) || args > i.params as usize && args + i.facts as usize >= all && args <= all {
                        i = Implied { params: count(all), first: 0, ..i };
                        asks = None;
                        given = false;
                    }
                }
                let mut left = Vec::new();
                match groups.as_mut_slice() {
                    // The result of a proc type.
                    [g] if matches!(&callee.kind, ExprKind::Name(n) if n == PROC) => {
                        for a in &mut g.args {
                            self.notes.result(a, matches!(&a.kind, ExprKind::Name(n) if n == UNIT && self.local(n).is_none()));
                            if !self.is_condition(a) {
                                self.notes.equation(a, self.is_equation(a));
                                continue;
                            }
                            self.notes.condition(a.span);
                            let cond = std::mem::replace(a, Expr { kind: ExprKind::Hole, span: a.span });
                            *a = Expr { span: cond.span, kind: ExprKind::Holds(Box::new(cond)) };
                        }
                    }
                    [g] => {
                        let defaults = self.defaults(callee).filter(|_| given || asks.is_none() && self.bounds(callee).is_none());
                        left = self.fill(&mut g.args, &g.names, (i, defaults.as_deref()), callee.span, g.span);
                    }
                    _ => {}
                }
                let named = groups.iter().any(|g| !g.names.is_empty());
                self.argument_names(callee, groups, &left, given);
                if let (Some(b), Some(g)) = (asks, groups.first_mut()) {
                    b.mark(&mut g.args, callee.span);
                }
                if let (ExprKind::Name(path), [g]) = (&callee.kind, groups.as_slice()) {
                    self.copied(path, &g.args, i, span);
                }
                if !named {
                    self.notes.call(e, &|n| self.locals.iter().all(|l| l.name != n));
                }
            }
            ExprKind::Binary { ops, operands } => {
                for o in operands.iter_mut() {
                    self.expr(o);
                }
                self.notes.comparison(ops, operands);
            }
            ExprKind::Logic { and, operands, .. } => {
                for o in operands.iter_mut() {
                    self.expr(o);
                }
                self.notes.logic(*and, operands);
            }
            ExprKind::Text(parts) => {
                for p in parts.iter_mut() {
                    self.expr(p);
                }
                self.notes.parts(span, parts);
            }
            ExprKind::Neg { operand, .. } => self.expr(operand),
            ExprKind::Not { op_span, operand } => {
                self.expr(operand);
                self.notes.negated(*op_span, operand);
            }
            ExprKind::Field { scrut: e, .. } | ExprKind::Try { value: e, .. } => self.expr(e),
            ExprKind::At { base, index } => {
                self.expr(base);
                self.expr(index);
                self.notes.element(span, base, index);
            }
            ExprKind::Pi { binder, dom, cod } => {
                self.ty(dom);
                let mark = self.locals.len();
                if let Some((_, name)) = binder {
                    self.bind(name, dom);
                }
                self.ty(cod);
                self.locals.truncate(mark);
                if let ExprKind::Pi { binder: Some((Mult::Ghost, name)), dom: cond, cod: ret } = &cod.kind {
                    // The last parameter of a proc type.
                    if let (ExprKind::Call { callee, groups }, true) = (&ret.kind, is_fact(cond, &|n| self.local(n).is_some())) {
                        if let (true, Some(ret)) =
                            (matches!(&callee.kind, ExprKind::Name(n) if n == PROC), groups.first().and_then(|g| g.args.first()))
                        {
                            self.notes.proc_type(dom, name, cond, ret);
                        }
                    }
                }
            }
            ExprKind::Lam { params, body, .. } => {
                let mark = self.locals.len();
                self.params(params);
                self.notes.lambda(params);
                params.iter().filter(|p| matches!(p.ty.kind, ExprKind::LeftOut)).for_each(|p| self.notes.untyped(&p.name));
                let loops = std::mem::take(&mut self.loops);
                self.expr(body);
                self.loops = loops;
                self.locals.truncate(mark);
            }
            ExprKind::Block(b) => {
                let mark = self.locals.len();
                for s in &mut b.stmts {
                    match s {
                        Stmt::Let { name, ty, val, .. } => {
                            if let Some(ty) = ty {
                                self.ty(ty);
                            }
                            self.expr(val);
                            self.bind_let(name, ty.as_ref(), val);
                        }
                        Stmt::Expr { expr, .. } | Stmt::Spawn { call: expr, .. } => self.expr(expr),
                        Stmt::Par { branches, .. } => {
                            for b in branches.iter_mut() {
                                if let Some(ty) = &mut b.ty {
                                    self.ty(ty);
                                }
                                self.expr(&mut b.val);
                            }
                            for b in branches.iter() {
                                self.bind_let(&b.name, b.ty.as_ref(), &b.val);
                            }
                        }
                    }
                }
                self.expr(&mut b.tail);
                self.locals.truncate(mark);
            }
            ExprKind::Match(m) => {
                self.expr(&mut m.scrut);
                self.name_rest(m);
                let before = patterns::looked_at_once(m, &mut self.spent);
                let globals = |n: &str| self.own.beats_variable(n, self.globals, self.vis);
                let full = self.notes.rest(m, span, &globals);
                if let Some(r) = &mut m.returns {
                    let mark = self.locals.len();
                    if let Some(name) = &m.as_name {
                        self.unknown(name);
                    }
                    self.ty(r);
                    self.locals.truncate(mark);
                }
                for arm in &mut m.arms {
                    self.scoped(arm.binders.iter().chain(&m.with_name), &mut arm.body);
                }
                self.notes.written_out(full);
                if let Some(first) = before {
                    let tail = Box::new(std::mem::replace(e, Expr { kind: ExprKind::Hole, span }));
                    e.kind = ExprKind::Block(Block { stmts: vec![first], tail });
                }
            }
            ExprKind::Rename { names, body } => self.scoped(names.iter().map(|(id, _)| id), body),
            ExprKind::Short(_) => self.short(e),
            ExprKind::Provide(p) => {
                for g in &mut p.given {
                    g.service.args.iter_mut().for_each(|a| self.expr(a));
                    match &mut g.by {
                        By::Ops(ops) => {
                            // Each is the body of a lambda.
                            let loops = std::mem::take(&mut self.loops);
                            ops.iter_mut().for_each(|o| self.scoped(&o.params, &mut o.body));
                            self.loops = loops;
                        }
                        By::Named(_, args) => args.iter_mut().for_each(|a| self.expr(a)),
                    }
                }
                self.expr(&mut p.body);
            }
            ExprKind::If { cond, with_name, then_, else_ } => {
                self.expr(cond);
                for e in [then_, else_] {
                    self.scoped(with_name.iter(), e);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(params: u32, facts: u32, first: u32) -> Implied {
        Implied { params, facts, first, first_is_type: true, gives: Gives::Other, renames: false }
    }

    #[test]
    fn counting_decides_what_a_call_leaves_out() {
        // `Array.get(T, n, a, i, lo, hi)`.
        let get = call(6, 2, 2);
        let short = |given| get.left_out(given, false);
        assert_eq!([0, 1, 2, 3, 4, 5, 6, 7].map(short), [(0, 0), (0, 0), (2, 2), (2, 1), (0, 2), (0, 1), (0, 0), (0, 0)]);
        // With a type first it is a function that waits for the rest.
        assert_eq!([2, 3].map(|n| get.left_out(n, true)), [(0, 0), (0, 0)]);
        // `Option.none(T)`.
        assert_eq!([0, 1].map(|n| call(1, 0, 1).left_out(n, false)), [(1, 0), (0, 0)]);
        // Nothing follows: as in 3.6.
        assert_eq!([0, 1, 2, 3].map(|n| call(3, 2, 0).left_out(n, false)), [(0, 0), (0, 2), (0, 1), (0, 0)]);
    }
}
