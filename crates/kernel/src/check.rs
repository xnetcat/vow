//! The bidirectional checker of LANGUAGE.md section 6. Every successful check returns the
//! elaborated term, with `Let.ty`, `Match.scrut_ty` and `Match.motive` filled in.

use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use vow_arith::{Expr, Fact, Rel};
use vow_core::builtins::{BOOL, BOOL_FALSE, BOOL_TRUE, EACH, F64, I64, I64_EQ, I64_LE, I64_LT, LENGTH, OPERAND, STR, WITH};
use vow_core::rewrite::Slot;
use vow_core::{canonical_f64, Arm, DataDecl, Decl, Diag, Form, LoopVar, Motive, Mult, Name, Rounds, Run, Sort, Span, Term, TermRef};

use crate::auto::{self, Atoms};
use crate::bound::Deep;
use crate::codes::*;
use crate::ends::from_above;
use crate::globals::{data_decl, Global, Globals, Kind};
use crate::instances::{by_instance, calls_member, is_member_name, Laws, Members, Ready};
use crate::laws::{extended, told, under_laws, Law, Of, Param, Tried, GOAL_FALSE};
use crate::passing::{is_try, Passing};
use crate::place::{bind_before, bind_lent, Lent};
use crate::pretty::{mult_prefix, render as pretty, unique_names};
use crate::procs::proc_result;
use crate::quoted::Quoted;
use crate::ran::{Facts, Ran};
use crate::rest::Named;
use crate::returned::{borrows_around, Given};
use crate::search::{has_auto, Induction, Left};
use crate::short::{leaves_out, left_out, Converted};
use crate::signature::is_no_value;
use crate::structural::takes_apart;
use crate::suggest::false_when;
use crate::term_util::{abstract_level, has_hole, has_loop, has_var, map_free, mk, shift, spine, unshift, walk};
use crate::told::{auto_at, Told};
use crate::uses::Passed;
use crate::value::{is_hole, vbad, vglobal, vvar, Budget, Clo, Ev, Head, Val, STEP_LIMIT, V};
use crate::wide::begins_with_number;

pub(crate) type R<T> = Result<T, ()>;

/// The largest normal form, in term nodes, printed in a diagnostic.
pub(crate) const SHOW_LIMIT: usize = 4_000;
const NO_GOAL: &str = "`auto` must be checked against a known goal";

/// Printed in place of a normal form larger than [`SHOW_LIMIT`].
pub(crate) const TOO_LARGE: &str = "<a term too large to print>";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Mode {
    Runtime,
    Ghost,
}

/// Whether a term sits where a proc call may appear (section 6.5).
///
/// `Stmt` positions are: a proc body; the body of a `let` and the arms of a `match` in a
/// `Stmt` position; and the value of a non-ghost `let` in a `Stmt` position. The last
/// case deliberately includes the tail of a block or match that is itself a let value:
/// the parser hoists a whole block, match or `if` containing proc calls into a `let`, so
/// `let r = match c { true => p(), false => 0 }; ..` is accepted. Every `let` whose value
/// mentions a proc is opaque, so such values are never evaluated for typing.
/// Everything else, notably arguments, scrutinees, lambda bodies and types, is `Other`.
///
/// `LoopTail` is a tail position of a loop body (section 6.6): the body itself, and from
/// there the body of a `let` and the arms of a `match`. Such a position must be a
/// `continue` or a `break` (or a `let` or `match` leading to them), and those may appear
/// nowhere else. The value of a non-ghost `let` in a `LoopTail` position is a `Stmt`
/// position, so proc calls and nested loops inside a loop body follow the usual rule.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Pos {
    Stmt,
    LoopTail,
    /// An argument for a `ref` parameter, or what a `match` or a field access looks at: a
    /// place may stand here (docs/LANGUAGE.md 7.3).
    Place,
    Other,
    /// The value of a `let` outside and in a `Stmt` position. A view may stand here (7.5), and makes the
    /// variable a borrowed one.
    Let,
    LetStmt,
    /// `Stmt` in the body of a proc with a result `-> ref T`, where a view has to stand.
    LendStmt,
}

impl Pos {
    /// Where an argument for a parameter with the multiplicity `m` stands.
    pub(crate) fn of_arg(m: Mult) -> Pos {
        if m == Mult::Ref {
            Pos::Place
        } else {
            Pos::Other
        }
    }

    /// Whether a proc may be called here.
    pub(crate) fn runs(self) -> bool {
        matches!(self, Pos::Stmt | Pos::LetStmt | Pos::LendStmt)
    }

    /// Whether what stands here may belong to something else.
    pub(crate) fn lends(self) -> bool {
        matches!(self, Pos::Place | Pos::Let | Pos::LetStmt | Pos::LendStmt)
    }

    /// Whether it has to.
    pub(crate) fn wants_place(self) -> bool {
        matches!(self, Pos::Place | Pos::LendStmt)
    }
}

/// The goal `op(a, b)`, not computed, so that literals stay visible.
fn holds(op: &str, a: V, b: V) -> V {
    let c = Rc::new(Val::Neu(Head::Global(op.into()), vec![a, b]));
    Rc::new(Val::Eq(vglobal(BOOL), c, vglobal(BOOL_TRUE)))
}

/// The largest universe level (LANGUAGE.md 3.8).
pub(crate) const MAX_LEVEL: u32 = u32::MAX - 1;

/// The level above `l`, when it is a level: `Type(l)` has a type only then. Every level
/// the kernel computes is a successor checked here, a maximum of two levels or 0 and 1
/// (for `Own`), so every level it computes is at most `MAX_LEVEL`.
pub(crate) fn level_succ(l: u32) -> Option<u32> {
    l.checked_add(1).filter(|&up| up <= MAX_LEVEL)
}

/// The universe level of a sort: `Own` counts as level 0 (section 7.1).
pub(crate) fn level(s: Sort) -> u32 {
    match s {
        Sort::Type(n) => n,
        Sort::Own => 0,
    }
}

/// The innermost enclosing loop, for checking `continue` and `break`.
pub(crate) struct LoopFrame {
    /// The environment outside the loop.
    outer_env: Vec<V>,
    /// The elaborated type of each variable, in scope of the outer context and the
    /// variables before it.
    pub(crate) tys: Vec<TermRef>,
    pub(crate) mults: Vec<Mult>,
    names: Vec<Name>,
    /// The type of the loop.
    pub(crate) ret: V,
    /// The position of the value of a `break`.
    gives: Pos,
    /// The measure, elaborated, in the scope of the body.
    measure: Option<TermRef>,
    /// The measures that got smaller at each `continue` so far, when the loop says nothing about its end.
    found: RefCell<Vec<TermRef>>,
}

impl LoopFrame {
    /// The number of variables in scope outside the loop.
    pub(crate) fn outside(&self) -> usize {
        self.outer_env.len()
    }
}

/// The function being checked when it has a `decreases` measure (section 6.5).
pub(crate) struct RecInfo {
    pub name: Name,
    pub arity: usize,
    /// The elaborated measure, in scope of the parameters.
    pub measure: TermRef,
    /// The body checked before, and this is about how deep the recursion goes (`bound.rs`).
    pub deep: Option<Rc<Deep>>,
    /// The others that are on a circle of calls with it (5.9) and have a measure, with the number of their parameters.
    pub others: Vec<(Name, usize, TermRef)>,
}

impl RecInfo {
    /// The number of parameters and the measure of `name`, if a call of it is one in the circle.
    pub(crate) fn callee(&self, name: &str) -> Option<(usize, TermRef)> {
        if *self.name == *name {
            return Some((self.arity, self.measure.clone()));
        }
        self.others.iter().find(|(n, ..)| **n == *name).map(|(_, arity, m)| (*arity, m.clone()))
    }
}

/// The local context: one entry per variable, outermost first.
#[derive(Clone, Default)]
pub(crate) struct Ctx {
    /// The value of each variable: a fresh neutral, or the value of a transparent `let`.
    pub env: Vec<V>,
    pub tys: Vec<V>,
    pub names: Vec<Name>,
    pub mults: Vec<Mult>,
    /// Whether the variable is bound by a `let`.
    pub lets: Vec<bool>,
    /// The functions among the variables that were read from a field, ascending (returned.rs).
    pub functions: Vec<usize>,
    /// The functions among the variables of a `let` that borrow what is around them, ascending (returned.rs).
    pub borrowing: Vec<usize>,
    /// The types, and the functions that give types, among the variables that were read from a field or that a proc gave, ascending
    /// (hidden.rs).
    pub types: Vec<usize>,
    /// The sums that were tested in front of a statement around this place (ran.rs).
    pub ran: Vec<Ran>,
}

impl Ctx {
    pub fn depth(&self) -> usize {
        self.env.len()
    }

    pub fn push(&mut self, name: Name, mult: Mult, ty: V, val: V, is_let: bool) {
        self.env.push(val);
        self.tys.push(ty);
        self.names.push(name);
        self.mults.push(mult);
        self.lets.push(is_let);
    }

    pub fn push_var(&mut self, name: Name, mult: Mult, ty: V) {
        let v = vvar(self.depth());
        self.push(name, mult, ty, v, false);
    }

    pub fn pop(&mut self, n: usize) {
        for _ in 0..n {
            self.env.pop();
            self.tys.pop();
            self.names.pop();
            self.mults.pop();
            self.lets.pop();
        }
        while self.functions.last().is_some_and(|l| *l >= self.depth()) {
            self.functions.pop();
        }
        while self.borrowing.last().is_some_and(|l| *l >= self.depth()) {
            self.borrowing.pop();
        }
        while self.types.last().is_some_and(|l| *l >= self.depth()) {
            self.types.pop();
        }
    }

    /// Takes the innermost `n` variables out.
    fn split_off(&mut self, n: usize) -> Ctx {
        let at = self.depth() - n;
        Ctx {
            env: self.env.split_off(at),
            tys: self.tys.split_off(at),
            names: self.names.split_off(at),
            mults: self.mults.split_off(at),
            lets: self.lets.split_off(at),
            functions: self.functions.split_off(self.functions.partition_point(|l| *l < at)),
            borrowing: self.borrowing.split_off(self.borrowing.partition_point(|l| *l < at)),
            types: self.types.split_off(self.types.partition_point(|l| *l < at)),
            ran: Vec::new(),
        }
    }

    /// Puts back what `split_off` took.
    fn append(&mut self, mut other: Ctx) {
        self.env.append(&mut other.env);
        self.tys.append(&mut other.tys);
        self.names.append(&mut other.names);
        self.mults.append(&mut other.mults);
        self.lets.append(&mut other.lets);
        self.functions.append(&mut other.functions);
        self.borrowing.append(&mut other.borrowing);
        self.types.append(&mut other.types);
    }
}

/// What `let_value` finds.
struct Bound {
    ty: TermRef,
    tyv: V,
    val: TermRef,
    mult: Mult,
}

pub(crate) struct Checker<'g> {
    pub ev: Ev<'g>,
    pub diags: Vec<Diag>,
    /// Checking the body of a proc.
    pub(crate) in_proc: bool,
    /// Checking the value of a `const`, which the compiler has to compute.
    pub(crate) in_constant: bool,
    /// Whether an operand could not be told to be a number, which is an error that stays ([`Checker::as_number`]).
    pub(crate) no_number: bool,
    /// Number of lambdas around the current term.
    pub(crate) lam_depth: u32,
    /// The loops around the current term, innermost last.
    pub(crate) loops: Vec<Rc<LoopFrame>>,
    /// How often a value of a proc type was mentioned so far (procs.rs).
    pub(crate) proc_uses: u64,
    /// Set while checking the body of a function with a `decreases` measure: every
    /// occurrence of the function must be a call whose measure provably decreases.
    pub rec: Option<Rc<RecInfo>>,
    /// The lemma that is being checked, when `auto` may use it for smaller arguments (`search.rs`).
    pub(crate) induction: Option<Rc<Induction>>,
    /// The parameter whose argument is being checked, when that is an `auto`.
    pub(crate) argument: Option<Param>,
    /// What the call that is checked next has to be, when it leaves out arguments that may
    /// follow from that (short.rs).
    pub(crate) expected: Option<V>,
    /// How many laws are being checked, one in the other.
    pub(crate) in_laws: u8,
    /// Checking what a search found (`search.rs`): an `auto` in it stands for the one in a value, so it stays one.
    pub(crate) searching: bool,
    /// Whether this only finds out if the declaration checks: an `auto` that fails then needs no notes.
    pub(crate) quiet: bool,
    /// Whether what is being checked is a proof: it does not run, so no number in it can be too large.
    pub(crate) states: bool,
    /// The last sum that was tested or proved to fit, as it was elaborated, and its value: it may be an operand of the next one, which
    /// stands under the same variables.
    pub(crate) sum: Option<(TermRef, V)>,
    /// What became of the first argument of the next call, if it was checked before the call (`overflow.rs`).
    pub(crate) checked: Option<R<TermRef>>,
    /// Whether the declaration was tried before (`Env::check_proof`).
    pub(crate) again: bool,
    /// Whether the term that is being checked was written from a value. A proof in it that `auto` made is one that has no place.
    pub(crate) from_value: bool,
    /// The questions of a search that the solver did not answer with the work it may do.
    pub(crate) open_questions: Cell<u32>,
    /// The laws tried for the goal at hand (`laws.rs`).
    pub(crate) tried: Option<Tried>,
    /// Nodes that arms `_` have added to the declaration.
    pub(crate) copied: u64,
    /// Nodes that were checked again in another form (uses.rs).
    pub(crate) repeated: u64,
    /// What is freed at each `?` (`passing`).
    pub(crate) passing: Passing,
    /// The laws of instances that were checked (instances.rs).
    pub(crate) laws: Laws,
    /// The terms that were made values of another type (refine.rs), as far as they can say which type a call around them is
    /// about (short.rs).
    pub(crate) converted: Vec<Converted>,
    /// The statement that is being checked, as the number of variables around it, while what is checked is a part of it that always
    /// runs (ran.rs).
    pub(crate) statement: Option<usize>,
    /// The sums that a proof relied on although they may not be computed (sure.rs). They are not noted again.
    pub(crate) unsure: HashSet<Span>,
    /// Whether sums are noted at all (sure.rs).
    pub(crate) notes: bool,
    /// Whether a call of a function can end the program (sure.rs).
    pub(crate) can_end: RefCell<HashMap<Name, bool>>,
    /// Whether tests may stand in front of statements: not in the value of a `let` that has no effect without them.
    pub(crate) tests: bool,
    /// The function whose body is being checked.
    pub(crate) checking: Option<Name>,
    /// What the `auto` that is being proved was told (told.rs).
    pub(crate) told: Option<Rc<Told>>,
    /// See `Env::with_ownership_aside`.
    pub(crate) aside: Option<Rc<RefCell<Vec<Diag>>>>,
    /// The types in scope that can be facts, as terms.
    pub(crate) quoted: RefCell<Quoted>,
}

/// The variables of a pattern for `c` in a text for the user: the names of its fields, and a number after a name that a pattern may
/// not have there, since it is a constant (E0128) or a constructor of the type of the field (E2083).
pub(crate) fn pattern_names(globals: &Globals, c: &vow_core::CtorDecl) -> Vec<Name> {
    let refused = |f: &vow_core::Param, name: &str| {
        let constant = matches!(globals.get(name), Some(Global { kind: Kind::Fn { arity: 0, .. }, .. }));
        let mut ty = &f.ty;
        while let Term::App { fun, .. } = &**ty {
            ty = fun;
        }
        let Term::Global { name: data, .. } = &**ty else { return constant };
        let data = globals.get(data).and_then(data_decl);
        constant || data.is_some_and(|d| d.ctors.len() >= 2 && d.ctors.iter().any(|c| &*c.name == name && c.fields.is_empty()))
    };
    let name = |f: &vow_core::Param| {
        let free = |n: &String| !refused(f, n) && !c.fields.iter().any(|o| *o.name == **n);
        if refused(f, &f.name) {
            (1..).map(|i| format!("{}{i}", f.name)).find(free).unwrap_or_default().into()
        } else {
            f.name.clone()
        }
    };
    c.fields.iter().map(name).collect()
}

/// `c` as the pattern of an arm.
pub(crate) fn written_ctor(globals: &Globals, c: &vow_core::CtorDecl) -> String {
    let fields = pattern_names(globals, c);
    if fields.is_empty() {
        c.name.to_string()
    } else {
        format!("{}({})", c.name, fields.join(", "))
    }
}

impl MatchInfo<'_> {
    /// Whether `body`, of `arm`, uses the variable of the field `i`.
    fn uses(&self, arm: &Arm, body: &Term, i: usize) -> bool {
        let after = arm.binders.len() - 1 - i + usize::from(self.eq_name.is_some());
        has_var(body, u32::try_from(after).unwrap_or(u32::MAX))
    }
}

/// The parts of a match shared by all its arms.
struct MatchInfo<'a> {
    data: &'a Name,
    decl: &'a DataDecl,
    args: &'a [V],
    scrut_ty: &'a V,
    scrut: &'a V,
    eq_name: &'a Option<Name>,
    /// The match borrows its scrutinee, a place: its linear fields are bound `Ref`.
    borrowed: bool,
    /// The variables of the arms are those of patterns in the program. Those of `x.f`, `x with { .. }` and `e?` are not.
    written: bool,
}

impl<'g> Checker<'g> {
    pub fn new(g: &'g Globals, in_proc: bool) -> Self {
        Checker::with_budget(g, in_proc, Budget::new(STEP_LIMIT))
    }

    /// A checker drawing on `budget`, shared by everything checking one declaration.
    pub fn with_budget(g: &'g Globals, in_proc: bool, budget: Rc<Budget>) -> Self {
        Checker {
            ev: Ev::with_budget(g, budget),
            diags: Vec::new(),
            in_proc,
            in_constant: false,
            no_number: false,
            lam_depth: 0,
            loops: Vec::new(),
            proc_uses: 0,
            rec: None,
            induction: None,
            argument: None,
            expected: None,
            in_laws: 0,
            searching: false,
            quiet: false,
            states: false,
            sum: None,
            checked: None,
            again: false,
            from_value: false,
            open_questions: Cell::new(0),
            tried: None,
            copied: 0,
            repeated: 0,
            passing: Passing::default(),
            statement: None,
            unsure: HashSet::new(),
            notes: true,
            can_end: RefCell::default(),
            tests: true,
            told: None,
            checking: None,
            aside: None,
            laws: Laws::default(),
            converted: Vec::new(),
            quoted: RefCell::default(),
        }
    }

    pub(crate) fn err<T>(&mut self, code: &'static str, span: Span, msg: impl Into<String>) -> R<T> {
        self.diags.push(Diag::new(code, span, msg));
        Err(())
    }

    pub fn eval(&self, ctx: &Ctx, t: &Term) -> V {
        self.ev.eval(&ctx.env, t)
    }

    /// A term with the value `v`, for elaboration: its normal form with named values and
    /// stuck calls left folded (`Ev::quote_folded`). Fails with `E2025` when it is too large.
    pub(crate) fn quote(&mut self, ctx: &Ctx, v: &V, span: Span) -> R<TermRef> {
        self.quote_named(ctx, ctx.depth(), v, span)
    }

    /// `quote` that uses only the names of the outermost `outer` variables.
    fn quote_named(&mut self, ctx: &Ctx, outer: usize, v: &V, span: Span) -> R<TermRef> {
        match self.ev.quote_kept(|| self.ev.quote_folded(ctx.depth(), &ctx.env[..outer], &ctx.tys, v)) {
            Some(t) => Ok(t),
            None => self.too_large(span),
        }
    }

    fn too_large<T>(&mut self, span: Span) -> R<T> {
        if !self.ev.kept_too_much() {
            return self.err(E_TOO_LARGE, span, "this normal form is too large for the kernel to write out");
        }
        let message = format!("written out, the types in this declaration have more than {} parts together", crate::value::KEPT_LIMIT);
        let hint = "hint: write the declaration as several, or give a large type that comes again a name, as a data type of its own";
        let d = crate::deep_instance(&self.ev.budget, Diag::new(E_TOO_LARGE, span, message));
        self.diags.push(d.note(hint));
        Err(())
    }

    /// `quote` for a type that must not mention the innermost `k` variables. A folded call
    /// can mention one that its normal form does not, so then the normal form is returned,
    /// and whether that mentions them is for the caller to find out.
    fn quote_outside(&mut self, ctx: &Ctx, v: &V, k: usize, span: Span) -> R<TermRef> {
        let t = self.quote(ctx, v, span)?;
        if !(0..k).any(|i| has_var(&t, u32::try_from(i).unwrap_or(u32::MAX))) {
            return Ok(t);
        }
        self.normal_form(ctx, v, span)
    }

    /// The normal form of `v`, for comparing as text.
    fn normal_form(&mut self, ctx: &Ctx, v: &V, span: Span) -> R<TermRef> {
        match self.ev.quote_kept(|| self.ev.quote(ctx.depth(), v)) {
            Some(t) => Ok(t),
            None => self.too_large(span),
        }
    }

    pub(crate) fn conv(&self, ctx: &Ctx, a: &V, b: &V) -> bool {
        self.ev.conv(ctx.depth(), a, b)
    }

    /// Prints a value for a diagnostic, giving up on very large ones.
    pub(crate) fn show(&self, ctx: &Ctx, v: &V) -> String {
        self.readable(ctx, v).map_or_else(|| TOO_LARGE.to_string(), |t| pretty(&t, &ctx.names))
    }

    /// `v` as a term, unless it is too large to read.
    pub(crate) fn readable(&self, ctx: &Ctx, v: &V) -> Option<TermRef> {
        let full = self.ev.quote_max(ctx.depth(), v, SHOW_LIMIT);
        // A normal form that is too large to read may be short with its parts named.
        full.or_else(|| self.folding(ctx, || self.ev.quote_max(ctx.depth(), v, SHOW_LIMIT)))
    }

    pub(crate) fn mismatch<T>(&mut self, ctx: &Ctx, span: Span, expected: &V, actual: &V) -> R<T> {
        let mut d = Diag::new(E_MISMATCH, span, "type mismatch")
            .note(format!("expected: {}", self.show(ctx, expected)))
            .note(format!("actual: {}", self.show(ctx, actual)));
        d.notes.extend(self.conversion(ctx, expected, actual).or_else(|| self.widens(expected, actual)));
        self.diags.push(d);
        Err(())
    }

    /// For a value of the type `actual` where one of `expected` is wanted: the functions of one parameter that
    /// make the one out of the other. Only those that say so in their name (`text.to_vec`, `Str.from_i64`, and `text.whole`
    /// for a slice): a `Str.len` makes a number out of a text, too, and is not what was meant.
    pub(crate) fn conversion(&self, ctx: &Ctx, expected: &V, actual: &V) -> Option<String> {
        let says = |n: &str| {
            n.rsplit('.').next().is_some_and(|last| last == "whole" || ["to_", "from_", "of_"].iter().any(|p| last.starts_with(p)))
        };
        let fits = |name: &Name| {
            let g = self.ev.g.get(name).filter(|g| matches!(g.kind, Kind::Proc { .. } | Kind::Fn { .. } | Kind::Builtin(_)))?;
            let Val::Pi(m, _, from, to) = &*g.ty else { return None };
            let to = self.ev.inst(to, vvar(ctx.depth()));
            (*m != Mult::Ghost && self.conv(ctx, from, actual) && self.conv(ctx, &to, expected)).then_some(())
        };
        let mut found: Vec<&Name> = self.ev.g.names().filter(|n| says(n)).filter(|n| fits(n).is_some()).collect();
        found.sort_unstable();
        let found: Vec<String> = found.iter().take(3).map(|n| format!("`{n}`")).collect();
        (!found.is_empty()).then(|| format!("hint: {} converts it", found.join(" or ")))
    }

    /// For a `refl` that does not prove `goal`, an equation between a `Bool` and `true` or
    /// `false`: what to write instead, or that no proof exists.
    fn refl_note(&self, ctx: &Ctx, goal: &V) -> Option<String> {
        let t = self.ev.quote_max(ctx.depth(), goal, SHOW_LIMIT)?;
        let Term::Eq { ty, lhs, rhs, .. } = &*t else { return None };
        if !auto::is_global(ty, BOOL) {
            return None;
        }
        let want = if auto::is_global(rhs, BOOL_TRUE) { true } else { auto::is_global(rhs, BOOL_FALSE).then_some(false)? };
        if auto::is_global(lhs, if want { BOOL_FALSE } else { BOOL_TRUE }) {
            return Some(format!("this fact is false: the left side computes to `{}`; change the values or the statement", !want));
        }
        let (op, ..) = auto::binop(lhs)?;
        if ![I64_EQ, I64_LT, I64_LE].contains(&op) {
            return None;
        }
        let c = pretty(lhs, &ctx.names);
        let test = if want {
            format!("`if {c} with h {{ .. }} else {{ .. }}` (`h` in the first branch)")
        } else {
            format!("`if {c} with h {{ .. }} else {{ .. }}` (`h` in the `else` branch)")
        };
        Some(format!(
            "hint: `refl` proves only what computes, and `{c}` depends on a value not known here; use a hypothesis from {test}, a ghost parameter or a loop invariant, or write `auto` to prove it from the facts in scope"
        ))
    }

    /// After checking `t` against `goal` failed. When `t` is a `refl` or `auto` and `goal` a false
    /// comparison, shows the comparison before it computed: `written` is the type `goal`
    /// is the value of, in `env`. Changes only the text of the diagnostic already reported.
    pub fn show_false_fact(&mut self, ctx: &Ctx, t: &Term, goal: &V, env: &[V], written: &Term) {
        let (Term::Refl { span, .. } | Term::Auto { span }) = t else { return };
        let (Term::Eq { lhs, .. }, Val::Eq(_, value, _)) = (written, &**goal) else { return };
        let Some((op, a, b)) = auto::binop(lhs) else { return };
        if ![I64_EQ, I64_LT, I64_LE].contains(&op) {
            return;
        }
        let Some(last) = self.diags.last().filter(|d| d.span == *span) else { return };
        let closed = match last.code {
            E_MISMATCH => last.notes.last().is_some_and(|n| n.starts_with("this fact is false")),
            E_AUTO_UNPROVED => last.notes.last().is_some_and(|n| n == GOAL_FALSE),
            _ => false,
        };
        if !closed {
            return;
        }
        let unreduced = Rc::new(Val::Neu(Head::Global(op.into()), vec![self.ev.eval(env, a), self.ev.eval(env, b)]));
        let note = format!(
            "this fact is false: `{}` computes to `{}`; change the values or the statement",
            self.show(ctx, &unreduced),
            self.show(ctx, value)
        );
        let Some(d) = self.diags.last_mut() else { return };
        if d.code == E_AUTO_UNPROVED {
            // The goal shows only the computed value, which says nothing.
            d.notes.retain(|n| !n.starts_with("goal: "));
        }
        if let Some(n) = d.notes.last_mut() {
            *n = note;
        }
    }

    /// The declared type of the first parameter of the function `head`.
    fn first_param(&self, head: &Term) -> Option<TermRef> {
        let Term::Global { name, .. } = head else { return None };
        match self.ev.g.get(name)?.decl.as_deref()? {
            Decl::Fn(f) => f.params.first().map(|p| p.ty.clone()),
            Decl::Extern(e) => e.params.first().map(|p| p.ty.clone()),
            _ => None,
        }
    }

    /// The type of the next argument of `head` as it is declared, and the values of the variables in it.
    /// `before`: the function type before the last argument, and that argument's value.
    fn written(&self, head: &Term, before: Option<&(V, V)>) -> Option<(Vec<V>, TermRef)> {
        let Some((f, v)) = before else { return Some((Vec::new(), self.first_param(head)?)) };
        let Val::Pi(_, _, _, c) = &**f else { return None };
        let Term::Pi { dom, .. } = &*c.body else { return None };
        let mut env = c.env.to_vec();
        env.push(v.clone());
        Some((env, dom.clone()))
    }

    fn hole(&mut self, ctx: &Ctx, span: Span, goal: Option<&V>) {
        let shown = match goal {
            Some(g) => self.show(ctx, g),
            None => "unknown (a hole in an inferred position)".to_string(),
        };
        let mut d = Diag::new(E_HOLE, span, "hole").note(format!("goal: {shown}"));
        for v in self.scope(ctx, goal).iter().filter(|v| v.listed) {
            d = d.note(v.to_string());
        }
        self.diags.push(d);
    }

    fn is_proc(&self, name: &str) -> bool {
        matches!(self.ev.g.get(name).map(|g| &g.kind), Some(Kind::Proc { .. }))
    }

    pub(crate) fn mentions_proc(&self, t: &Term) -> bool {
        let mut found = false;
        walk(t, 0, &mut |n, _| {
            if let Term::Global { name, .. } = n {
                found |= self.is_proc(name);
            }
        });
        found
    }

    /// The elaborated multiplicity of a binder written with `m` whose type has sort
    /// `sort`: a non-ghost binder of a linear type is `Linear`, every other non-ghost one
    /// `Many` (whichever of the two the input says). `Ref` is accepted only where
    /// `allow_ref` (a parameter of a function declaration, a lambda or a function type) and
    /// only on a linear type; see also `function_binder`.
    pub fn binder_mult(&mut self, m: Mult, sort: Sort, allow_ref: bool, span: Span) -> R<Mult> {
        match m {
            Mult::Ghost => Ok(Mult::Ghost),
            Mult::Ref if !allow_ref => self.err(E_REF, span, "`ref` is allowed only on a parameter of a function and on a loop variable"),
            Mult::Ref if sort != Sort::Own => {
                let d = Diag::new(E_REF, span, "what is `ref` must have a linear type");
                self.diags.push(d.note(
                    "hint: values of this type may be copied, so nothing has to be lent: leave out `ref`; where it is needed, such as for \
                     the state of a page, declare the type as an owned one: `type T : Own { .. }`",
                ));
                Err(())
            }
            Mult::Ref => Ok(Mult::Ref),
            Mult::Many | Mult::Linear => Ok(if sort == Sort::Own { Mult::Linear } else { Mult::Many }),
        }
    }

    /// `binder_mult` for a lambda and for a function type. There `ref` is accepted on a type
    /// whose values may be copied, and means nothing: `(ref x: T) -> Bool` with `T: Own`
    /// becomes such a type when `T` is `i64`, and what may arise may be written.
    pub(crate) fn function_binder(&mut self, m: Mult, sort: Sort, span: Span) -> R<Mult> {
        let m = if m == Mult::Ref && sort == Sort::Type(0) { Mult::Many } else { m };
        self.binder_mult(m, sort, true, span)
    }

    /// Whether `ty`, a type in context `ctx`, is linear: whether its own type is `Own`.
    /// Only neutral types can be: a universe, `Own`, a function type and an equation live
    /// in some `Type(n)`. The type of a neutral is computed from its head's type.
    pub fn is_linear(&self, ctx: &Ctx, ty: &V) -> bool {
        let Val::Neu(h, sp) = &**ty else { return false };
        let mut t = match h {
            Head::Var(l) => match ctx.tys.get(*l) {
                Some(t) => t.clone(),
                None => return false,
            },
            Head::Global(n) => match self.ev.g.get(n) {
                Some(g) => g.ty.clone(),
                None => return false,
            },
            Head::Match(m) => self.ev.inst(&m.motive, m.scrut.clone()),
            Head::Elim(p) => self.ev.apply(&self.ev.apply(&p[3], p[2].clone()), p[4].clone()),
            Head::Hole | Head::Bad | Head::Auto | Head::Law(_) => return false,
        };
        for a in sp {
            let next = match &*t {
                Val::Pi(_, _, _, c) => self.ev.inst(c, a.clone()),
                _ => return false,
            };
            t = next;
        }
        matches!(*t, Val::Own)
    }

    /// Checks that `t` is a type (in ghost mode) and returns it with its sort.
    pub fn check_type(&mut self, ctx: &mut Ctx, t: &Term) -> R<(TermRef, Sort)> {
        let (e, ty) = self.infer(ctx, t, Mode::Ghost, Pos::Other)?;
        match &*ty {
            Val::Type(n) => Ok((e, Sort::Type(*n))),
            Val::Own => Ok((e, Sort::Own)),
            v if is_hole(v) => Ok((e, Sort::Type(0))),
            _ => {
                let mut d = Diag::new(E_NOT_TYPE, t.span(), "expected a type").note(format!("actual: {}", self.show(ctx, &ty)));
                if matches!(&*ty, Val::Neu(Head::Global(n), _) if **n == *BOOL) {
                    d = d.note("hint: `Eq(Bool, b, true)` is the proposition that `b` is true; a comparison, `&&`, `||`, `!`, a call of a function with the result `Bool` and a variable declared as `Bool` stand for it by themselves");
                }
                self.diags.push(d);
                Err(())
            }
        }
    }

    /// The rules of section 6.6 on where `continue` and `break` may appear.
    fn tail_ok(&mut self, t: &Term, pos: Pos) -> R<()> {
        let jump = matches!(t, Term::Continue { .. } | Term::Break { .. });
        if jump && pos != Pos::LoopTail {
            let _: R<()> = self.err(E_LOOP_TAIL, t.span(), "`continue` and `break` may appear only in tail position of a loop body");
            self.note_last("hint: a branch of a loop body ends with one of them, without `;` after it".into());
            return Err(());
        }
        if pos == Pos::LoopTail && !jump && !matches!(t, Term::Let { .. } | Term::Match { .. } | Term::Hole { .. }) {
            return self.err(E_LOOP_TAIL, t.span(), "every tail position of a loop body must be `continue(..)` or `break(..)`");
        }
        Ok(())
    }

    /// The rules for `infer` (look.rs).
    pub(crate) fn infer_term(&mut self, ctx: &mut Ctx, t: &Term, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        if self.begins(t, mode, pos) {
            return self.behind_tests(ctx, t, |me, ctx| me.infer_term(ctx, t, mode, pos));
        }
        self.tail_ok(t, pos)?;
        match t {
            Term::Var { idx, span } => {
                let d = ctx.depth();
                let i = *idx as usize;
                if i >= d {
                    return self.err(E_UNBOUND, *span, format!("variable index {idx} is out of scope ({d} variables bound)"));
                }
                let l = d - 1 - i;
                if mode == Mode::Runtime && ctx.mults[l] == Mult::Ghost {
                    let n = unique_names(&ctx.names)[l].clone();
                    return self.err(E_GHOST_AT_RUNTIME, *span, format!("ghost variable `{n}` used at run time"));
                }
                let ty = ctx.tys[l].clone();
                self.proc_variable(ctx, &ty, mode, *span)?;
                Ok((Rc::new(t.clone()), ty))
            }
            Term::Global { .. } | Term::App { .. } => self.infer_spine(ctx, t, mode, pos),
            Term::Type { level, span } => match level_succ(*level) {
                Some(up) => Ok((Rc::new(t.clone()), Rc::new(Val::Type(up)))),
                None => self.err(E_UNIVERSE_OVERFLOW, *span, "universe level too large"),
            },
            Term::Pi { mult, name, dom, cod, span } => {
                let (de, i) = self.check_type(ctx, dom)?;
                let m = self.function_binder(*mult, i, *span)?;
                let dv = self.eval(ctx, &de);
                ctx.push_var(name.clone(), m, dv);
                let r = self.check_type(ctx, cod);
                ctx.pop(1);
                let (ce, j) = r?;
                let e = mk(Term::Pi { mult: m, name: name.clone(), dom: de, cod: ce, span: *span });
                Ok((e, Rc::new(Val::Type(level(i).max(level(j))))))
            }
            Term::Lam { name, dom, .. } if matches!(**dom, Term::LeftOut { .. }) => self.no_parameter_type(name, dom.span()),
            Term::Lam { mult, name, dom, body, span } => {
                let (de, sort) = self.check_type(ctx, dom)?;
                let mult = &self.function_binder(*mult, sort, *span)?;
                let dv = self.eval(ctx, &de);
                let de = self.written_out(ctx, de, &dv, *mult, *span)?;
                ctx.push_var(name.clone(), *mult, dv.clone());
                self.lam_depth += 1;
                let r = self.apart(|me| me.infer(ctx, body, mode, Pos::Other));
                self.lam_depth -= 1;
                let r = r.and_then(|(be, bt)| Ok((be, self.quote(ctx, &bt, *span)?)));
                ctx.pop(1);
                let (be, btt) = r?;
                let e = mk(Term::Lam { mult: *mult, name: name.clone(), dom: de, body: be, span: *span });
                let ty = Val::Pi(*mult, name.clone(), dv, Clo { env: self.ev.capture(&ctx.env), body: btt });
                Ok((e, Rc::new(ty)))
            }
            Term::Let { .. } => self.let_(ctx, t, None, mode, pos),
            Term::Int { .. } => Ok((Rc::new(t.clone()), vglobal(I64))),
            Term::Eq { ty, lhs, rhs, span } => {
                let (te, n) = self.check_type(ctx, ty)?;
                let tv = self.eval(ctx, &te);
                let le = self.check(ctx, lhs, &tv, Mode::Ghost, Pos::Other);
                let re = self.check(ctx, rhs, &tv, Mode::Ghost, Pos::Other);
                let e = mk(Term::Eq { ty: te, lhs: le?, rhs: re?, span: *span });
                Ok((e, Rc::new(Val::Type(level(n)))))
            }
            Term::Refl { ty, val, span } => {
                let (te, _) = self.check_type(ctx, ty)?;
                let tv = self.eval(ctx, &te);
                let ve = self.check(ctx, val, &tv, Mode::Ghost, Pos::Other)?;
                let vv = self.eval(ctx, &ve);
                let e = mk(Term::Refl { ty: te, val: ve, span: *span });
                Ok((e, Rc::new(Val::Eq(tv, vv.clone(), vv))))
            }
            Term::EqElim { ty, lhs, rhs, motive, proof, base, span } => self.elim(ctx, [ty, lhs, rhs, motive, proof, base], *span, mode),
            Term::Match { .. } => self.match_(ctx, t, None, mode, pos),
            Term::Hole { span } => {
                self.hole(ctx, *span, None);
                Err(())
            }
            Term::Own { .. } => Ok((Rc::new(t.clone()), Rc::new(Val::Type(1)))),
            Term::Str { span, .. } => {
                let declared = self.ev.g.get(STR).is_some_and(|g| {
                    g.checked && matches!(g.decl.as_deref(), Some(Decl::TypeConst(c)) if c.params.is_empty() && c.sort == Sort::Own)
                });
                if !declared {
                    return self.err(
                        E_STR_TYPE,
                        *span,
                        "a string literal needs `Str` declared as a builtin type with no parameters of sort Own",
                    );
                }
                Ok((Rc::new(t.clone()), vglobal(STR)))
            }
            Term::Auto { span } => self.err(E_AUTO_GOAL, *span, NO_GOAL),
            // Sound because `f64` is an abstract type: nothing eliminates it, and the only
            // reductions that see a literal are those that compare two of them (`conv`), by
            // the bits that identify the value. A program can tell two values apart exactly
            // when those bits differ, so equating equal bits equates nothing the program
            // can distinguish. The elaborated literal has canonical bits.
            Term::Float { bits, span } => {
                let declared = self.ev.g.get(F64).is_some_and(|g| {
                    g.checked && matches!(g.decl.as_deref(), Some(Decl::TypeConst(c)) if c.params.is_empty() && c.sort == Sort::Type(0))
                });
                if !declared {
                    return self.err(
                        E_FLOAT_TYPE,
                        *span,
                        "a float literal needs `f64` declared as a builtin type with no parameters of sort Type",
                    );
                }
                Ok((mk(Term::Float { bits: canonical_f64(*bits), span: *span }), vglobal(F64)))
            }
            Term::Loop { .. } => self.loop_(ctx, t, mode, pos),
            Term::Continue { .. } | Term::Break { .. } => self.jump(ctx, t, None, mode),
            Term::Field { scrut, field, .. } if is_member_name(field) && !matches!(**scrut, Term::LeftOut { .. }) => {
                self.instance_law(ctx, t, mode)
            }
            Term::Field { .. } if by_instance(t).is_some() => self.err(E_LEFT_OUT, t.span(), "nothing says what is left out here"),
            Term::Field { scrut, field, span } => self.field(ctx, scrut, field, *span, mode, pos),
            Term::ByType { form: Form::Arith { op, prove }, args, span } => self.arithmetic(ctx, (*op, *prove), args, *span, mode, pos),
            Term::ByType { form, args, span } => self.by_type(ctx, *form, args, *span, mode, pos),
            // The parser writes it only as an argument and as the type of a parameter of a lambda.
            Term::LeftOut { span } => self.err(E_LEFT_OUT, *span, "nothing says what is left out here"),
        }
    }

    /// The rules for `check` (look.rs).
    pub(crate) fn check_term(&mut self, ctx: &mut Ctx, t: &Term, goal: &V, mode: Mode, pos: Pos) -> R<TermRef> {
        if self.begins(t, mode, pos) && self.statement_runs(t, goal) {
            return self.behind_tests(ctx, t, |me, ctx| me.check_term(ctx, t, goal, mode, pos).map(|e| (e, goal.clone()))).map(|(e, _)| e);
        }
        self.tail_ok(t, pos)?;
        match t {
            Term::Lam { mult, name, dom, body, span } if matches!(&**goal, Val::Pi(..)) => {
                let Val::Pi(pm, _, pdom, pclo) = &**goal else { return Err(()) };
                let given = match &**dom {
                    Term::LeftOut { span } => self.quote(ctx, pdom, *span)?,
                    _ => dom.clone(),
                };
                let (de, sort) = self.check_type(ctx, &given)?;
                let mult = &self.function_binder(*mult, sort, *span)?;
                if let Term::LeftOut { span } = &**dom {
                    self.find(*span, Slot::Parameter, |_| crate::pretty::written(&de, &ctx.names));
                }
                // Ghost-ness must agree, and so must borrowing where it means something:
                // for a linear type at run time. The rest of a multiplicity follows from
                // the domain.
                let borrows = (*pm == Mult::Ref) != (*mult == Mult::Ref) && sort == Sort::Own && mode == Mode::Runtime;
                if (*pm == Mult::Ghost) != (*mult == Mult::Ghost) || borrows {
                    let d = Diag::new(E_MULT_MISMATCH, *span, "lambda binder multiplicity differs from the expected function type")
                        .note(format!("expected: {}{name}", mult_prefix(*pm)))
                        .note(format!("actual: {}{name}", mult_prefix(*mult)));
                    self.diags.push(d);
                    return Err(());
                }
                let dv = self.eval(ctx, &de);
                if !self.conv(ctx, &dv, pdom) {
                    return self.mismatch(ctx, dom.span(), pdom, &dv);
                }
                let bgoal = self.ev.inst(pclo, vvar(ctx.depth()));
                let de = self.written_out(ctx, de, &dv, *mult, *span)?;
                ctx.push_var(name.clone(), *mult, dv);
                let r = if let Some(b) = proc_result(&bgoal) {
                    self.proc_body(ctx, body, b, mode, *span)
                } else {
                    self.lam_depth += 1;
                    let before = self.diags.len();
                    let r = self.apart(|me| me.check(ctx, body, &bgoal, mode, Pos::Other));
                    self.lam_depth -= 1;
                    // A proc called in what is not yet a body, or a value where a function is wanted: most often a parameter is missing.
                    let last = !matches!(&**body, Term::Lam { .. });
                    if let (true, Err(()), Val::Pi(m, next, ..), Some(d)) = (last, &r, &*bgoal, self.diags.get(before)) {
                        if d.code == E_PROC_PLACEMENT || d.code == E_MISMATCH && d.span == body.span() {
                            let note = format!("expected: one more parameter, `{}{next}`", mult_prefix(*m));
                            self.diags[before].notes.push(note);
                        }
                    }
                    r
                };
                ctx.pop(1);
                Ok(mk(Term::Lam { mult: *mult, name: name.clone(), dom: de, body: r?, span: *span }))
            }
            Term::Let { .. } => self.let_(ctx, t, Some(goal), mode, pos).map(|(e, _)| e),
            Term::Match { .. } => self.match_(ctx, t, Some(goal), mode, pos).map(|(e, _)| e),
            Term::Hole { span } => {
                self.hole(ctx, *span, Some(goal));
                Ok(Rc::new(t.clone()))
            }
            Term::Auto { span } => {
                let argument = self.argument.take();
                let proof = self.proof(ctx, goal, &argument, *span);
                let e = self.auto(ctx, goal, argument, *span)?;
                self.note(proof);
                Ok(e)
            }
            Term::Continue { .. } | Term::Break { .. } => self.jump(ctx, t, Some(goal), mode).map(|(e, _)| e),
            _ => {
                if let Some(told) = self.told_in(t) {
                    let (told, span) = told?;
                    let before = self.told.replace(told.clone());
                    let r = self.check_term(ctx, &Term::Auto { span }, goal, mode, pos);
                    self.told = before;
                    return r.map_err(|()| self.not_with(&told, span));
                }
                if let Term::Int { value, span } = t {
                    if let Some(made) = self.wide_literal(ctx, (*value, *span), goal, mode, pos) {
                        return made;
                    }
                }
                if let Term::Float { bits, span } = t {
                    if let Some(made) = self.single_literal(ctx, (*bits, *span), goal, mode, pos) {
                        return made;
                    }
                }
                self.expected = leaves_out(t).then(|| goal.clone());
                let (e, ty) = self.infer(ctx, t, mode, pos)?;
                if self.conv(ctx, &ty, goal) {
                    Ok(e)
                } else if let Some(r) = self.refine(ctx, t, (&e, &ty), goal, mode, pos) {
                    r
                } else if let Some(e) = self.with_other_proofs(ctx, (&e, &ty), goal, t.span()) {
                    Ok(e)
                } else {
                    let note = if matches!(t, Term::Refl { .. }) { self.refl_note(ctx, goal) } else { None };
                    let r = self.mismatch(ctx, t.span(), goal, &ty);
                    if let (Some(n), Some(d)) = (note, self.diags.last_mut()) {
                        d.notes.push(n);
                    }
                    if matches!((&*ty, &**goal), (Val::Pi(..), g) if !matches!(g, Val::Pi(..))) {
                        self.note_missing(t);
                    }
                    if is_no_value(t) {
                        self.note_last("a block that ends with `;`, and an `else` that is left out, have the value `Unit.unit`; the last expression of a block is its value when no `;` follows it".into());
                    }
                    r
                }
            }
        }
    }

    /// Checks an argument against the type `dom` of its parameter. This is the only place
    /// where one sort is accepted for another: a parameter declared `T: Own` also takes a
    /// type of sort `Type(0)`, whose values may be copied and so may also be used exactly
    /// once (docs/LANGUAGE.md 7.1). It applies to the argument itself, never inside a
    /// function type, and to nothing else, so a type is never taken for less linear than
    /// it is.
    ///
    /// A function type gets a similar reading: where a parameter's type may be copied,
    /// `ref` says nothing, so `(a: i64) -> R` is accepted for `(ref a: T) -> R` when `T` is
    /// `i64` (LANGUAGE.md 5.5).
    pub(crate) fn check_arg(&mut self, ctx: &mut Ctx, arg: &Term, dom: &V, mode: Mode, pos: Pos) -> R<TermRef> {
        if let Some(of) = by_instance(arg) {
            return self.instance_argument(ctx, of, dom, mode);
        }
        let whole = matches!(arg, Term::Let { .. } | Term::Match { .. } | Term::Hole { .. } | Term::Lam { .. }) || auto_at(arg).is_some();
        if whole || !matches!(**dom, Val::Own | Val::Pi(..)) {
            return self.check(ctx, arg, dom, mode, pos);
        }
        if let Some(lambda) = self.proc_eta(ctx, arg, dom, mode)? {
            let before = self.diags.len();
            let checked = self.check(ctx, &lambda, dom, mode, pos);
            if checked.is_err() {
                self.note_left_out(ctx, arg, dom, (mode, pos), before);
            }
            return checked;
        }
        let (e, ty) = self.infer(ctx, arg, mode, pos)?;
        match (&**dom, &*ty) {
            (Val::Own, Val::Own | Val::Type(0)) => Ok(e),
            (Val::Pi(..), _) if self.fits(ctx, &ty, dom, mode) => Ok(e),
            _ => self.mismatch(ctx, arg.span(), dom, &ty),
        }
    }

    /// Whether a function of type `ty` may be passed where one of type `dom` is expected:
    /// the types are definitionally equal, except that a parameter may be `ref` in only one
    /// of them when its type may be copied or when the function is not used at run time.
    pub(crate) fn fits(&mut self, ctx: &mut Ctx, ty: &V, dom: &V, mode: Mode) -> bool {
        let base = ctx.depth();
        let (mut a, mut b) = (ty.clone(), dom.clone());
        let ok = loop {
            if self.conv(ctx, &a, &b) {
                break true;
            }
            let (na, nb) = match (&*a, &*b) {
                (Val::Pi(m1, x, d1, c1), Val::Pi(m2, _, d2, c2)) => {
                    if !self.same_parameter(ctx, (*m1, d1), (*m2, d2), mode) {
                        break false;
                    }
                    let v = vvar(ctx.depth());
                    let next = (self.ev.inst(c1, v.clone()), self.ev.inst(c2, v));
                    ctx.push_var(x.clone(), *m2, d2.clone());
                    next
                }
                _ => break false,
            };
            (a, b) = (na, nb);
        };
        ctx.pop(ctx.depth() - base);
        ok
    }

    /// Whether a parameter of the type `d1` takes what one of the type `d2` does, as [`Checker::fits`] says.
    pub(crate) fn same_parameter(&self, ctx: &Ctx, (m1, d1): (Mult, &V), (m2, d2): (Mult, &V), mode: Mode) -> bool {
        let borrows = (m1 == Mult::Ref) != (m2 == Mult::Ref) && mode == Mode::Runtime && self.is_linear(ctx, d2);
        (m1 == Mult::Ghost) == (m2 == Mult::Ghost) && !borrows && self.conv(ctx, d1, d2)
    }

    /// A global or an application, with the proc call rules of sections 6.2 and 6.5.
    fn infer_spine(&mut self, ctx: &mut Ctx, t: &Term, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        if self.ev.may_be_kept(t) && self.checked.is_none() && self.unwatched() {
            return self.infer_once(ctx, t, mode, pos);
        }
        self.infer_call(ctx, t, Vec::new(), mode, pos)
    }

    /// `infer_spine` of a term that may be one of the types that the evaluator keeps once: what it checked as at a place like this one.
    #[inline(never)]
    fn infer_once(&mut self, ctx: &mut Ctx, t: &Term, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        if let Some(known) = self.ev.typed_once(ctx, t, mode, pos) {
            self.expected = None;
            return Ok(known);
        }
        let (notes, before) = ((self.diags.len(), self.converted.len()), self.ev.budget.used());
        let budget = self.ev.budget.clone();
        let (r, levels) = budget.measured(|| self.infer_call(ctx, t, Vec::new(), mode, pos));
        let (e, ty) = r?;
        if notes != (self.diags.len(), self.converted.len()) || budget.spent() {
            return Ok((e, ty));
        }
        let e = self.ev.keep_typed(ctx, t, e, &ty, (mode, pos), (budget.used() - before, levels));
        Ok((e, ty))
    }

    /// `infer_spine` where `given` are the first arguments that are not left out, elaborated,
    /// with their types (short.rs).
    ///
    /// The frames of [`Checker::infer_ready`] are what a nested call takes of the stack, which is small in a browser. So this
    /// is a part of its callers, and what only calls with members of instances need is in functions of its own
    /// ([`Members`]).
    #[inline(always)]
    pub(crate) fn infer_call(&mut self, ctx: &mut Ctx, t: &Term, given: Vec<(TermRef, V)>, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let goal = self.expected.take();
        if calls_member(t) {
            return self.infer_member(ctx, t, goal, given, mode, pos);
        }
        if given.is_empty() && self.checked.is_none() {
            if self.may_be_wide(ctx, t) {
                return self.infer_wide(ctx, t, goal, mode, pos);
            }
            if self.may_be_single(t) {
                return self.infer_single(ctx, t, goal, mode, pos);
            }
            if self.may_be_operator(ctx, t) {
                return self.infer_operator(ctx, t, goal, (mode, pos), true);
            }
        }
        self.infer_ready(ctx, t, goal, (given, Vec::new()), mode, pos)
    }

    #[inline(never)]
    fn infer_member(
        &mut self,
        ctx: &mut Ctx,
        t: &Term,
        goal: Option<V>,
        mut given: Vec<(TermRef, V)>,
        mode: Mode,
        pos: Pos,
    ) -> R<(TermRef, V)> {
        match self.of_member(ctx, t, goal.as_ref(), &mut given, mode)? {
            Some((t, ready)) => self.infer_ready(ctx, &t, None, (Vec::new(), ready), mode, pos),
            None => self.infer_ready(ctx, t, goal, (given, Vec::new()), mode, pos),
        }
    }

    /// `infer_call`, where `ready` has the arguments that are elaborated already.
    pub(crate) fn infer_ready(
        &mut self,
        ctx: &mut Ctx,
        t: &Term,
        goal: Option<V>,
        (given, ready): (Vec<(TermRef, V)>, Vec<Option<Ready>>),
        mode: Mode,
        pos: Pos,
    ) -> R<(TermRef, V)> {
        // Only a sum has one (`Checker::arithmetic`), and a sum is no call of a member.
        let mut first = self.checked.take();
        let (head, args) = spine(t);
        let nargs = args.len();
        let rec = match head {
            Term::Global { name, .. } => self.rec.as_ref().and_then(|r| r.callee(name)).map(|c| (name.clone(), c)),
            _ => None,
        };
        if let Some((called, (arity, _))) = &rec {
            if args.len() < *arity {
                let place = if self.rec.as_ref().is_some_and(|r| r.name == *called) { "body" } else { "group" };
                return self.err(
                    E_DECREASES,
                    t.span(),
                    format!("`{called}` may occur in its own {place} only as a call with all {arity} arguments"),
                );
            }
        }
        if let (Term::Global { name, span }, [a]) = (head, args.as_slice()) {
            if &**name == LENGTH {
                return self.length(ctx, a.0, *span, mode, pos);
            }
        }
        if let Some(span) = auto_at(t) {
            return self.err(E_AUTO_GOAL, span, NO_GOAL);
        }
        let mut rec_args = Vec::new();
        let (mut fe, mut fty) = match head {
            Term::Global { name, span } => {
                let Some(g) = self.ev.g.get(name) else {
                    return self.err(E_UNKNOWN_GLOBAL, *span, crate::unknown_global(name));
                };
                if let Kind::Proc { arity, .. } = g.kind {
                    if mode == Mode::Ghost {
                        return self.err(E_PROC_IN_GHOST, *span, format!("proc `{name}` used in ghost code"));
                    }
                    if !self.in_proc {
                        return self.err(E_PROC_IN_FN, *span, format!("proc `{name}` used in the body of a fn"));
                    }
                    if self.lam_depth > 0 || !pos.runs() || args.len() != arity {
                        if args.is_empty() && arity > 0 {
                            let message = format!("`{name}` is a proc, and a `fn` is wanted here");
                            let hint = "hint: the library has operations that take a proc, such as `vec.drain` for `vec.free_all`; or declare it as a `fn`";
                            self.diags.push(Diag::new(E_PROC_PLACEMENT, t.span(), message).note(hint));
                            return Err(());
                        }
                        return self.err(
                            E_PROC_PLACEMENT,
                            t.span(),
                            format!(
                                "a call to proc `{name}` must have all its arguments and be the value of a let or the end of a proc body"
                            ),
                        );
                    }
                }
                (Rc::new(head.clone()), g.ty.clone())
            }
            _ => self.infer(ctx, head, mode, Pos::Other)?,
        };
        // A constructor of views is one, too: its owned fields are lent.
        let assembles = mode == Mode::Runtime && pos.lends() && self.constructs(head);
        let mut members = Members::new((t.span(), head, &fty), &args, ready);
        if left_out(&args) > 0 || !given.is_empty() {
            let found = self.follow(ctx, (t.span(), head, &fty), &args, goal.as_ref(), given, (mode, assembles))?;
            members.follow(found);
        }
        // The function type before the last argument, and that argument's value.
        let mut before: Option<(V, V)> = None;
        let mut lent: Vec<Lent> = Vec::new();
        let mut view = false;
        let mut borrowing: Vec<Span> = Vec::new();
        let mut owned: Vec<Given> = Vec::new();
        let whole = fty.clone();
        let mut vals: Vec<(V, Span)> = Vec::new();
        let mut passed: Vec<Passed> = Vec::new();
        let n = args.len();
        for (i, (arg, span)) in args.iter().copied().enumerate() {
            let ty = fty.clone();
            match &*ty {
                Val::Pi(m, pname, dom, c) => {
                    if auto_at(arg).is_some() {
                        self.argument = Some(Param {
                            of: Of::Call(mk(head.clone())),
                            name: pname.clone(),
                            position: i + 1,
                            whole: t.span(),
                            before: vals.clone(),
                        });
                    }
                    let am = if *m == Mult::Ghost { Mode::Ghost } else { mode };
                    let apos = if *m == Mult::Ref || (assembles && *m == Mult::Linear) { Pos::Place } else { Pos::Other };
                    let known = match first.take() {
                        Some(r) => Some(r),
                        None => self.member_argument(ctx, &members, i, (*m, pname, dom), am)?,
                    };
                    let checked = match known {
                        Some(checked) => checked,
                        None => {
                            let before = self.converted.len();
                            let checked = self.check_arg(ctx, arg, dom, am, apos);
                            self.one_instance(ctx, members.call(), i, before)?;
                            checked
                        }
                    };
                    let ae = match checked {
                        Ok(ae) => {
                            if self.noting() {
                                if let Some((env, written)) = self.written(head, before.as_ref()) {
                                    self.note_written(ctx, arg, &env, &written);
                                }
                            }
                            ae
                        }
                        Err(()) => {
                            if let Some((env, written)) = self.written(head, before.as_ref()) {
                                self.show_false_fact(ctx, arg, dom, &env, &written);
                            }
                            let x = match &**arg {
                                Term::Var { idx, .. } => ctx.names.iter().rev().nth(*idx as usize).filter(|x| !x.starts_with(['%', '_'])),
                                _ => None,
                            };
                            self.note_parameter(head, (i, n), arg.span(), args.first().map(|a| (&**a.0, x.map_or("x", |x| x))));
                            self.or_hole(Err(()), arg.span())?
                        }
                    };
                    self.stands_there(ctx, &mut members, i, pname, &ae)?;
                    // A codomain that ignores the argument does not need its value; this
                    // keeps long operator chains linear instead of quadratic.
                    let needed = rec.as_ref().is_some_and(|(_, (arity, _))| rec_args.len() < *arity);
                    let av = if needed || members.are_about(i) || has_var(&c.body, 0) { self.eval(ctx, &ae) } else { vbad() };
                    members.are_for(i, &av);
                    if needed {
                        rec_args.push(av.clone());
                    }
                    fty = self.ev.inst(c, av.clone());
                    vals.push((av.clone(), arg.span()));
                    before = Some((ty.clone(), av));
                    if am == Mode::Runtime && matches!(m, Mult::Linear | Mult::Ref) {
                        owned.push(Given { index: i, mult: *m, ty: dom.clone(), span: arg.span() });
                    }
                    if am == Mode::Runtime && borrows_around(ctx, &ae) {
                        borrowing.push(arg.span());
                    }
                    if assembles && *m == Mult::Linear && self.is_linear(ctx, dom) && self.view(ctx, &ae, dom) {
                        view = true;
                    }
                    if apos == Pos::Place && am == Mode::Runtime && !self.may_lend(ctx, &ae) && !self.is_linear(ctx, dom) {
                        lent.push(Lent { arg: i, name: pname.clone(), ty: self.quote(ctx, dom, arg.span())?, mult: Mult::Many });
                    }
                    if mode == Mode::Runtime && n > 1 {
                        passed.push((*m, ae.clone(), dom.clone(), pname.clone()));
                    }
                    fe = mk(Term::App { fun: fe, arg: ae, span });
                }
                v if is_hole(v) => return Err(()),
                _ => {
                    if let Some(d) = self.too_many(head, nargs, arg.span()) {
                        self.diags.push(d);
                        return Err(());
                    }
                    let d = Diag::new(E_NOT_FUNCTION, span, "applying a term that is not a function")
                        .note(format!("actual: {}", self.show(ctx, &ty)));
                    self.diags.push(d);
                    return Err(());
                }
            }
        }
        if assembles && !view {
            // An ordinary value, whose fields are not lent.
            lent.clear();
        } else if view {
            passed.iter_mut().filter(|p| p.0 == Mult::Linear).for_each(|p| p.0 = Mult::Ref);
        }
        let first = self.read_first(ctx, &passed, t.span())?;
        if !first.is_empty() {
            lent = first;
        }
        if !lent.is_empty() {
            fe = bind_lent(&fe, &lent, t.span());
        }
        if let Some((called, (_, measure))) = &rec {
            let laws = self.decreases(ctx, called, measure, &rec_args, t.span())?;
            fe = under_laws(&laws, fe, t.span());
        }
        if mode == Mode::Runtime {
            self.projection_ok(ctx, head, nargs, &fty, t.span(), pos)?;
            self.no_function_keeps(ctx, head, nargs, &owned, &fty);
            self.no_result_keeps(ctx, (head, nargs), &borrowing, &fty);
            self.call_hides(ctx, &whole, &vals, t.span());
        }
        let fty = self.proc_call(ctx, t, head, nargs, fty, (mode, pos))?;
        Ok((fe, fty))
    }

    fn let_(&mut self, ctx: &mut Ctx, t: &Term, goal: Option<&V>, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        self.let_beside(ctx, t, 0, goal, mode, pos)
    }

    /// The type and the value of a `let`, elaborated, the value of the type, and how the
    /// variable is bound.
    fn let_value(&mut self, ctx: &mut Ctx, parts: (Mult, Option<&TermRef>, &TermRef, Span), run: Run, mode: Mode, pos: Pos) -> R<Bound> {
        let (mult, ty, val, span) = parts;
        // The parser writes no `ref` here: it is of a term that was elaborated before.
        let mult = if mult == Mult::Ref { Mult::Many } else { mult };
        let vmode = if mult == Mult::Ghost { Mode::Ghost } else { mode };
        // What a call that runs beside others gives is a value of its own.
        let vpos = match (mult != Mult::Ghost && (pos.runs() || pos == Pos::LoopTail), run) {
            _ if mult == Mult::Ghost => Pos::Other,
            (true, Run::Here) => Pos::LetStmt,
            (true, _) => Pos::Stmt,
            (false, Run::Here) => Pos::Let,
            (false, _) => Pos::Other,
        };
        let lent = |me: &Self, ctx: &Ctx, val: &Term, ty: &V| vmode == Mode::Runtime && vpos.lends() && me.view(ctx, val, ty);
        self.let_parts(ctx, (mult, ty, val, span), (vmode, vpos), &lent)
    }

    fn let_parts(
        &mut self,
        ctx: &mut Ctx,
        (mult, ty, val, span): (Mult, Option<&TermRef>, &TermRef, Span),
        (vmode, vpos): (Mode, Pos),
        lent: &dyn Fn(&Self, &Ctx, &Term, &V) -> bool,
    ) -> R<Bound> {
        match ty {
            Some(ty) => {
                let (te, sort) = self.check_type(ctx, ty)?;
                let m = self.binder_mult(mult, sort, false, span)?;
                let tv = self.eval(ctx, &te);
                let te = self.written_out(ctx, te, &tv, m, span)?;
                let ve = self.surely(ctx, |me, ctx| me.check(ctx, val, &tv, vmode, vpos).map(|e| (e, tv.clone()))).map(|(e, _)| e);
                if ve.is_err() {
                    self.show_false_fact(ctx, val, &tv, &ctx.env, &te);
                }
                self.note_written(ctx, val, &ctx.env, &te);
                let ve = ve?;
                let m = if m == Mult::Linear && lent(self, ctx, &ve, &tv) { Mult::Ref } else { m };
                Ok(Bound { ty: te, tyv: tv, val: ve, mult: m })
            }
            None => {
                let (ve, tv) = self.surely(ctx, |me, ctx| me.infer(ctx, val, vmode, vpos))?;
                self.find(val.span(), Slot::Variable, |me| me.write(ctx, &tv));
                let m = match mult {
                    Mult::Ghost => Mult::Ghost,
                    _ if self.is_linear(ctx, &tv) && lent(self, ctx, &ve, &tv) => Mult::Ref,
                    _ if self.is_linear(ctx, &tv) => Mult::Linear,
                    _ => Mult::Many,
                };
                let te = self.quote(ctx, &tv, span)?;
                let te = self.proofs_again(ctx, te, &tv, |me, ctx, t| me.check_type(ctx, t).map(|(e, _)| e));
                Ok(Bound { ty: te, tyv: tv, val: ve, mult: m })
            }
        }
    }

    /// `let_value` for a branch of a `par let` that comes after `beside` others, whose
    /// results are the innermost variables of `ctx`. The branches run at the same time: a
    /// proof that another branch returns may never exist, so what this one relies on has to
    /// hold without it. That is why its type and value are checked in the context before
    /// the statement, where no result of the statement is known to anything, by name or as
    /// a fact for `auto`.
    fn branch_value(
        &mut self,
        ctx: &mut Ctx,
        beside: u32,
        parts: (Mult, Option<&TermRef>, &TermRef, Span),
        run: Run,
        mode: Mode,
        pos: Pos,
    ) -> R<Bound> {
        let (mult, ty, val, span) = parts;
        let own = (ty.map(|t| unshift(t, beside)).transpose(), unshift(val, beside));
        let (Ok(ty), Ok(val)) = own else {
            return self.err(E_PAR_RESULT, span, "a branch of a `par let` mentions the result of an earlier branch");
        };
        let results = ctx.split_off(beside as usize);
        let before = self.diags.len();
        let r = self.let_value(ctx, (mult, ty.as_ref(), &val, span), run, mode, pos);
        ctx.append(results);
        if let Some(d) = self.diags[before..].iter_mut().find(|d| d.code == E_AUTO_UNPROVED) {
            // Once, however many statements are around the place.
            let note = "what the other branches of this `par let` return is not known here: they run at the same time";
            if !d.notes.iter().any(|n| n == note) {
                d.notes.push(note.into());
            }
        }
        let b = r?;
        Ok(Bound { ty: shift(&b.ty, beside), val: shift(&b.val, beside), ..b })
    }

    /// `let_` for a `let` that is a branch of a `par let` after `beside` others (0 for any
    /// other `let`).
    fn let_beside(&mut self, ctx: &mut Ctx, t: &Term, beside: u32, goal: Option<&V>, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let Term::Let { mult, name, ty, val, body, span, run } = t else { return Err(()) };
        let proc_uses = self.proc_uses;
        let parts = (*mult, ty.as_ref(), val, *span);
        let effect = self.mentions_proc(val) || has_loop(val);
        // Whether tests may stand in front of statements in the value. A branch of a `par let`, also the last one, is a call and nothing else.
        let tests = self.tests;
        self.tests &= effect && *run == Run::Here && beside == 0;
        let bound = match beside {
            0 if *run == Run::Here => self.let_value(ctx, parts, *run, mode, pos),
            0 => self.apart(|me| me.let_value(ctx, parts, *run, mode, pos)),
            n => self.apart(|me| me.branch_value(ctx, n, parts, Run::WithNext, mode, pos)),
        };
        self.tests = tests;
        let bound = bound.or_else(|()| {
            let (ty, tyv, m) = self.type_or_hole(ctx, ty.as_ref(), *span)?;
            let val = self.or_hole(Err(()), val.span())?;
            Ok(Bound { ty, tyv, val, mult: if *mult == Mult::Ghost { Mult::Ghost } else { m } })
        });
        let Bound { ty: te, tyv: tv, val: ve, mult: m } = bound?;
        // A let whose value calls a proc or runs a loop is opaque: its variable never
        // unfolds, so two calls are never definitionally equal.
        let opaque = effect || self.proc_uses != proc_uses;
        let vv = if opaque { vvar(ctx.depth()) } else { self.eval(ctx, &ve) };
        if mode == Mode::Runtime && m == Mult::Many && borrows_around(ctx, val) {
            ctx.borrowing.push(ctx.depth());
        }
        if opaque && self.is_of_types(ctx, &tv) {
            ctx.types.push(ctx.depth());
        }
        ctx.push(name.clone(), m, tv, vv, true);
        // What follows is a statement of its own.
        let statement = self.statement.take();
        let r = match (run, goal) {
            (Run::WithNext, _) if matches!(**body, Term::Let { .. }) => self.let_beside(ctx, body, beside + 1, goal, mode, pos),
            (Run::WithNext, _) => self.err(E_PAR_RESULT, *span, "the last branch of a `par let` is missing"),
            (_, Some(g)) => self.check(ctx, body, g, mode, pos).map(|e| (e, g.clone())),
            (_, None) => self.infer(ctx, body, mode, pos),
        };
        self.statement = statement;
        let r = r.and_then(|(be, bt)| {
            if goal.is_none() && opaque && has_var(&*self.quote_outside(ctx, &bt, 1, *span)?, 0) {
                return self.err(
                    E_CANNOT_INFER,
                    body.span(),
                    format!("the type of this block depends on `{}`, which is bound to a proc call", vow_core::shown::name(name)),
                );
            }
            Ok((be, bt))
        });
        ctx.pop(1);
        let (be, bt) = r?;
        let e = mk(Term::Let { mult: m, name: name.clone(), ty: Some(te), val: ve, body: be, span: *span, run: *run });
        Ok((e, bt))
    }

    fn elim(&mut self, ctx: &mut Ctx, parts: [&TermRef; 6], span: Span, mode: Mode) -> R<(TermRef, V)> {
        let [ty, lhs, rhs, motive, proof, base] = parts;
        let (te, _) = self.check_type(ctx, ty)?;
        let tv = self.eval(ctx, &te);
        let le = self.check(ctx, lhs, &tv, Mode::Ghost, Pos::Other)?;
        let lv = self.eval(ctx, &le);
        let re = self.check(ctx, rhs, &tv, Mode::Ghost, Pos::Other)?;
        let rv = self.eval(ctx, &re);
        let (pe, pty) = self.infer(ctx, motive, Mode::Ghost, Pos::Other)?;
        if !self.elim_motive_ok(ctx.depth(), &pty, &tv, &lv) {
            let d = Diag::new(E_ELIM_MOTIVE, motive.span(), "Eq.elim motive must have type (y: A) -> Eq(A, a, y) -> Type(k) or Own")
                .note(format!("actual: {}", self.show(ctx, &pty)));
            self.diags.push(d);
            return Err(());
        }
        let pv = self.eval(ctx, &pe);
        let hty = Rc::new(Val::Eq(tv.clone(), lv.clone(), rv.clone()));
        let he = self.check(ctx, proof, &hty, Mode::Ghost, Pos::Other)?;
        let hv = self.eval(ctx, &he);
        let refl = Rc::new(Val::Refl(tv, lv.clone()));
        let dgoal = self.ev.apply(&self.ev.apply(&pv, lv.clone()), refl);
        let de = self.check(ctx, base, &dgoal, mode, Pos::Other)?;
        let rty = self.ev.apply(&self.ev.apply(&pv, rv.clone()), hv);
        if mode == Mode::Runtime {
            self.elim_hides(ctx, &pv, [&lv, &rv], [&dgoal, &rty], span);
        }
        let e = mk(Term::EqElim { ty: te, lhs: le, rhs: re, motive: pe, proof: he, base: de, span });
        Ok((e, rty))
    }

    fn elim_motive_ok(&self, d: usize, pty: &V, a: &V, x: &V) -> bool {
        let Val::Pi(_, _, d1, c1) = &**pty else { return false };
        if !self.ev.conv(d, d1, a) {
            return false;
        }
        let y = vvar(d);
        let inner = self.ev.inst(c1, y.clone());
        let Val::Pi(_, _, d2, c2) = &*inner else { return false };
        let eq = Rc::new(Val::Eq(a.clone(), x.clone(), y));
        if !self.ev.conv(d + 1, d2, &eq) {
            return false;
        }
        // The motive may also land in `Own`, so a linear value can be transported along
        // an equation (section 7.2 lists the base of an `Eq.elim` as consuming).
        matches!(&*self.ev.inst(c2, vvar(d + 1)), Val::Type(_) | Val::Own)
    }

    fn match_(&mut self, ctx: &mut Ctx, t: &Term, goal: Option<&V>, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let mut t = Cow::Borrowed(t);
        let mut operands = false;
        if matches!(&*t, Term::Match { eq_name: Some(n), .. } if &**n == OPERAND) {
            operands = true;
            if let Term::Match { eq_name, .. } = t.to_mut() {
                *eq_name = Some("_".into());
            }
        }
        let t = &*t;
        let Term::Match { scrut, eq_name, motive, arms, borrow: lent, span, .. } = t else { return Err(()) };
        let (se, sty) = self.surely(ctx, |me, ctx| me.infer(ctx, scrut, mode, Pos::Place))?;
        let borrow = self.view(ctx, &se, &sty) || (*lent && self.lends_whole(ctx, (scrut, arms), (&se, &sty), mode)?);
        let first = match arms.as_slice() {
            [a] if &*a.ctor == WITH => {
                let of = self.unrefined(&sty);
                self.update(ctx, t, (&se, &of), mode)?
            }
            [a] if &*a.ctor == EACH => Named::Instead(self.named_element(ctx, t, &sty, mode)?),
            _ => self.named_rest(ctx, t, (&se, &sty), borrow, mode)?,
        };
        let errors = self.diags.len();
        let mut both = false;
        let written = !matches!(arms.as_slice(), [a] if &*a.ctor == WITH);
        let instead = match first {
            Named::Arms(arms) => {
                let named = |me: &Checker, ty: &V| {
                    let first = arms.first().map(|a| &a.ctor);
                    me.data_type(ty).is_some_and(|(_, d, _)| first.is_some_and(|f| d.ctors.iter().any(|c| c.name == *f)))
                };
                let place = if borrow { Pos::Place } else { Pos::Other };
                let whole = se.clone();
                let (se, sty) = self.look_through(ctx, (se, sty), &named, scrut.span(), mode, place)?;
                let scrut = if Rc::ptr_eq(&se, &whole) { scrut } else { &se.clone() };
                let effects = self.proc_uses;
                let done = self.match_on(ctx, (scrut, se, sty), eq_name, motive, &arms, borrow, *span, goal, mode, pos, written)?;
                let pure_ = operands && mode == Mode::Runtime && self.proc_uses == effects;
                match if pure_ { self.both_operands(ctx, t, &done.0) } else { None } {
                    Some(t) => {
                        both = true;
                        t
                    }
                    None => return Ok(done),
                }
            }
            Named::Instead(t) => t,
        };
        let r = match goal {
            Some(g) => self.check(ctx, &instead, g, mode, pos).map(|e| (e, g.clone())),
            None => self.infer(ctx, &instead, mode, pos),
        };
        if let (Err(()), true, Some(d)) = (&r, both, self.diags.get_mut(errors)) {
            d.notes.push("both sides of this `&&` or `||` are computed, because the second one consumes a value: it cannot rely on what the first one says. An `if` can".into());
        }
        r
    }

    /// A match on `se`, the elaborated form of `scrut`, whose type is `sty`. `written` is whether its arms are patterns of the
    /// program, unless they are those of an `e?`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn match_on(
        &mut self,
        ctx: &mut Ctx,
        (scrut, se, sty): (&Term, TermRef, V),
        eq_name: &Option<Name>,
        motive: &Option<Motive>,
        arms: &[Arm],
        borrow: bool,
        span: Span,
        goal: Option<&V>,
        mode: Mode,
        pos: Pos,
        written: bool,
    ) -> R<(TermRef, V)> {
        let Some((dname, ddecl, dargs)) = self.data_type(&sty) else {
            if is_hole(&sty) {
                return Err(());
            }
            if is_try(arms) {
                return self.no_try(ctx, &sty, arms[1].span, format!("`{}` has no constructors", self.show(ctx, &sty)));
            }
            let d = Diag::new(E_NOT_DATA, scrut.span(), "the scrutinee of a match must have a data type")
                .note(format!("actual: {}", self.show(ctx, &sty)));
            self.diags.push(d);
            return Err(());
        };
        let d = ctx.depth();
        let sv = self.eval(ctx, &se);
        let passed;
        let written = written && !is_try(arms);
        let arms = if is_try(arms) {
            passed = self.pass_on(ctx, (dname, ddecl, dargs, &sty), (arms, eq_name.is_some()), borrow, goal, pos)?;
            &passed
        } else {
            arms
        };
        let arms = &*self.all_arms(ctx, (dname, ddecl, dargs), arms, eq_name.is_some(), borrow)?;

        // Coverage.
        let mut ok = true;
        let mut seen = vec![false; ddecl.ctors.len()];
        let mut chosen: Vec<Option<usize>> = vec![None; arms.len()];
        for (ai, arm) in arms.iter().enumerate() {
            let Some(ci) = ddecl.ctors.iter().position(|c| c.name == arm.ctor) else {
                ok = false;
                let ctors: Vec<String> = ddecl.ctors.iter().map(|c| written_ctor(self.ev.g, c)).collect();
                let d = Diag::new(E_UNKNOWN_CTOR, arm.span, format!("`{}` is not a constructor of `{dname}`", arm.ctor));
                let d = d.note(format!("its constructors: {}", ctors.join(", ")));
                let last = ai + 1 == arms.len() && arm.binders.is_empty();
                self.diags.push(if last { d.note("hint: `_ => ..` takes the rest, and so does a new name that the arm uses") } else { d });
                continue;
            };
            if seen[ci] {
                ok = false;
                self.diags.push(Diag::new(E_DUPLICATE_ARM, arm.span, format!("duplicate arm for `{}`", arm.ctor)));
                continue;
            }
            seen[ci] = true;
            let want = ddecl.ctors[ci].fields.len();
            if arm.binders.len() != want {
                ok = false;
                let d = Diag::new(
                    E_ARM_ARITY,
                    arm.span,
                    format!("constructor `{}` has {want} fields but the arm binds {}", arm.ctor, arm.binders.len()),
                );
                self.diags.push(d.note(format!("expected: {}", written_ctor(self.ev.g, &ddecl.ctors[ci]))));
                continue;
            }
            chosen[ai] = Some(ci);
        }
        for (ci, c) in ddecl.ctors.iter().enumerate() {
            if !seen[ci] {
                ok = false;
                let c = (&c.name, written_ctor(self.ev.g, c));
                let d = Diag::new(E_MISSING_ARM, span, format!("missing arm for `{}`", c.0));
                self.diags.push(d.note(format!("add the arm `{0} => ..`; after a `let`, `else {{ {0} => .. }}`", c.1)));
            }
        }

        let info = MatchInfo { data: dname, decl: ddecl, args: dargs, scrut_ty: &sty, scrut: &sv, eq_name, borrowed: borrow, written };
        let apos = if pos == Pos::LoopTail || pos.runs() || pos.lends() { pos } else { Pos::Other };
        // Arms already checked while finding the motive, by index in `arms`.
        let mut done: Vec<Option<Arm>> = vec![None; arms.len()];
        // The arm that says the type, when it is a number.
        let mut number = None;

        // The motive (section 6.3).
        let (mname, mbody) = if let Some(m) = motive {
            ctx.push_var(m.name.clone(), Mult::Ghost, sty.clone());
            let r = self.check_type(ctx, &m.body);
            ctx.pop(1);
            (m.name.clone(), r?.0)
        } else if let Some(g) = goal {
            let var_lvl = match scrut {
                Term::Var { idx, .. } if (*idx as usize) < d && !ctx.lets[d - 1 - *idx as usize] => Some(d - 1 - *idx as usize),
                _ => None,
            };
            // Generalising over the scrutinee replaces every occurrence of it, so no
            // variable bound after it, whose value may mention it, stands for its value.
            let gt = self.quote_named(ctx, var_lvl.unwrap_or(d), g, span)?;
            match var_lvl {
                Some(lvl) if !has_hole(&gt) => {
                    let body = abstract_level(&gt, d, lvl);
                    let before = self.diags.len();
                    let zname = ctx.names[lvl].clone();
                    // A goal that does not mention the scrutinee is a type already.
                    let r = if has_var(&body, 0) {
                        ctx.push_var(zname.clone(), Mult::Ghost, sty.clone());
                        let r = self.check_type(ctx, &body);
                        ctx.pop(1);
                        r.map(|(e, _)| e)
                    } else {
                        Ok(body)
                    };
                    match r {
                        Ok(e) => (zname, e),
                        Err(()) => {
                            self.diags.truncate(before);
                            let n = unique_names(&ctx.names)[lvl].clone();
                            let diag = Diag::new(
                                E_CANNOT_GENERALISE,
                                span,
                                format!("cannot generalise the goal over `{n}` because other hypotheses mention it; add `returns`"),
                            )
                            .note(format!("goal: {}", self.show(ctx, g)));
                            self.diags.push(diag);
                            return Err(());
                        }
                    }
                }
                _ => (Name::from("_"), shift(&gt, 1)),
            }
        } else {
            // Inference: the type of the first arm, in constructor order, becomes a constant
            // motive, exactly as if the source had said `returns T`.
            if !ok {
                return Err(());
            }
            let first = (0..ddecl.ctors.len()).find_map(|ci| chosen.iter().position(|c| *c == Some(ci)).map(|ai| (ai, ci)));
            let Some((ai, ci)) = first else {
                return self.err(E_CANNOT_INFER, span, "cannot infer the type of a match with no arms; add `returns`");
            };
            let (arm_e, ty) = self.infer_arm(ctx, &info, ci, &arms[ai], mode, apos)?;
            let body = shift(&ty, 1);
            ctx.push_var(Name::from("_"), Mult::Ghost, sty.clone());
            let r = self.check_type(ctx, &body);
            ctx.pop(1);
            let Ok((body, _)) = r else {
                return self.err(E_CANNOT_INFER, arms[ai].span, "the type of this arm is not a type of the match");
            };
            done[ai] = Some(arm_e);
            number = begins_with_number(&arms[ai].body).then(|| arms[ai].ctor.clone());
            (Name::from("_"), body)
        };
        let mclo = Clo { env: self.ev.capture(&ctx.env), body: mbody.clone() };

        let mut out_arms = Vec::new();
        for (ai, arm) in arms.iter().enumerate() {
            let Some(ci) = chosen[ai] else { continue };
            if let Some(a) = done[ai].take() {
                out_arms.push(a);
                continue;
            }
            match self.arm(ctx, &info, &mclo, ci, arm, mode, apos) {
                Ok(a) => out_arms.push(a),
                Err(()) => {
                    ok = false;
                    if let Some(ctor) = &number {
                        self.note_first_arm(ctor);
                    }
                }
            }
        }
        let rty = self.ev.inst(&mclo, sv.clone());
        if let (Some(g), Some(_)) = (goal, motive) {
            if ok && !self.conv(ctx, &rty, g) {
                return self.mismatch(ctx, span, g, &rty);
            }
        }
        if !ok {
            return Err(());
        }
        let st = self.quote(ctx, &sty, span)?;
        let e = mk(Term::Match {
            scrut: se,
            scrut_ty: Some(st),
            eq_name: eq_name.clone(),
            motive: Some(Motive { name: mname, body: mbody }),
            arms: out_arms,
            borrow,
            span,
        });
        Ok((e, goal.cloned().unwrap_or(rty)))
    }

    /// Binds the fields of constructor `ci` (and the `with` equation) for an arm and
    /// returns the constructor applied to them, with the multiplicity of each field binder:
    /// the field's own, except that a linear field of a borrowed scrutinee is `Ref`. The last part of the
    /// result is which binders look like a constructor.
    fn open_arm(&mut self, ctx: &mut Ctx, m: &MatchInfo, ci: usize, arm: &Arm) -> R<(V, Vec<Mult>, Vec<bool>)> {
        let ctor = &m.decl.ctors[ci];
        let base = ctx.depth();
        let mut fenv: Vec<V> = m.args.to_vec();
        let mut mults = Vec::new();
        let mut like = Vec::new();
        for (f, x) in ctor.fields.iter().zip(&arm.binders) {
            let fty = self.ev.eval(&fenv, &f.ty);
            // Linearity is recomputed from the field's type rather than read from the
            // stored declaration, so it cannot disagree with the type.
            let mult = match f.mult {
                Mult::Ghost => Mult::Ghost,
                _ if self.is_linear(ctx, &fty) => {
                    if m.borrowed {
                        Mult::Ref
                    } else {
                        Mult::Linear
                    }
                }
                _ => Mult::Many,
            };
            like.push(self.looks_like_constructor(x, &fty));
            if m.written && like[mults.len()] && !m.uses(arm, &arm.body, mults.len()) {
                self.not_a_constructor(x, &fty, arm);
                ctx.pop(ctx.depth() - base);
                return Err(());
            }
            let v = vvar(ctx.depth());
            self.find(arm.span, Slot::Pattern(mults.len()), |me| me.write(ctx, &fty));
            if matches!(*fty, Val::Pi(..)) {
                ctx.functions.push(ctx.depth());
            }
            if self.is_of_types(ctx, &fty) {
                ctx.types.push(ctx.depth());
            }
            ctx.push_var(x.clone(), mult, fty);
            fenv.push(v);
            mults.push(mult);
        }
        let cname: Name = format!("{}.{}", m.data, ctor.name).into();
        let cval = Rc::new(Val::Neu(Head::Global(cname), fenv));
        if let Some(h) = m.eq_name {
            let eq = Val::Eq(m.scrut_ty.clone(), m.scrut.clone(), cval.clone());
            ctx.push_var(h.clone(), Mult::Ghost, Rc::new(eq));
        }
        Ok((cval, mults, like))
    }

    /// `arm` with the elaborated `body`. What it is given may be checked again as a part of a type, and then every match counts as
    /// written in the program: an unused variable that is `like` a constructor becomes `_`. A linear one keeps its name for the
    /// message that nothing consumes it.
    fn closed_arm(m: &MatchInfo, arm: &Arm, mults: Vec<Mult>, like: &[bool], body: TermRef) -> Arm {
        let hide = |i: usize| like[i] && mults[i] != Mult::Linear && !m.uses(arm, &body, i);
        let binders = arm.binders.iter().enumerate().map(|(i, x)| if hide(i) { Name::from("_") } else { x.clone() }).collect();
        Arm { ctor: arm.ctor.clone(), binders, mults, body, span: arm.span }
    }

    /// Rule 9 for the fields that an arm binds (hidden.rs).
    fn arm_hides(&mut self, ctx: &Ctx, m: &MatchInfo, ci: usize, arm: &Arm, mode: Mode) {
        if mode == Mode::Runtime && !m.args.is_empty() {
            let tys: Vec<TermRef> = m.decl.ctors[ci].fields.iter().map(|f| f.ty.clone()).collect();
            self.fields_hide(ctx, m.args, &tys, arm.span);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn arm(&mut self, ctx: &mut Ctx, m: &MatchInfo, motive: &Clo, ci: usize, arm: &Arm, mode: Mode, pos: Pos) -> R<Arm> {
        let base = ctx.depth();
        let (cval, mults, like) = self.open_arm(ctx, m, ci, arm)?;
        self.arm_hides(ctx, m, ci, arm, mode);
        let cgoal = self.ev.inst(motive, cval);
        let r = self.apart(|me| me.check(ctx, &arm.body, &cgoal, mode, pos));
        ctx.pop(ctx.depth() - base);
        Ok(Self::closed_arm(m, arm, mults, &like, r?))
    }

    /// Infers the type of an arm. Succeeds only when that type does not mention the arm's
    /// own binders, and returns it strengthened to the context of the match.
    fn infer_arm(&mut self, ctx: &mut Ctx, m: &MatchInfo, ci: usize, arm: &Arm, mode: Mode, pos: Pos) -> R<(Arm, TermRef)> {
        let base = ctx.depth();
        let (_, mults, like) = self.open_arm(ctx, m, ci, arm)?;
        self.arm_hides(ctx, m, ci, arm, mode);
        let k = ctx.depth() - base;
        let r = self.apart(|me| me.infer(ctx, &arm.body, mode, pos));
        let r = r.and_then(|(e, ty)| Ok((e, self.quote_outside(ctx, &ty, k, arm.body.span())?)));
        ctx.pop(k);
        let (e, ty) = r?;
        if (0..k).any(|i| has_var(&ty, u32::try_from(i).unwrap_or(u32::MAX))) {
            return self.err(
                E_CANNOT_INFER,
                arm.span,
                "the type of this arm depends on its own binders, so the match type cannot be inferred; add `returns`",
            );
        }
        let k32 = u32::try_from(k).unwrap_or(u32::MAX);
        let strengthened = map_free(&ty, 0, &|j| j.saturating_sub(k32));
        Ok((Self::closed_arm(m, arm, mults, &like, e), strengthened))
    }
    /// `loop (vars) -> R { body }` (section 6.6).
    fn loop_(&mut self, ctx: &mut Ctx, t: &Term, mode: Mode, pos: Pos) -> R<(TermRef, V)> {
        let Term::Loop { vars, ret, ends, body, span } = t else { return Err(()) };
        if !self.in_proc || mode != Mode::Runtime || !pos.runs() || self.lam_depth > 0 {
            return self.err(
                E_LOOP_PLACEMENT,
                *span,
                "a loop may appear only in a proc body, at run time, as the value of a let or the tail of the body",
            );
        }
        let gives = match pos {
            Pos::LendStmt => Pos::Place,
            Pos::LetStmt => Pos::Let,
            _ => Pos::Other,
        };
        // `R` is in the scope outside the loop, so it cannot mention the loop variables.
        let (re, _) = self.check_type(ctx, ret)?;
        let rv = self.eval(ctx, &re);
        // The variables are bound in `inner`; each initial value is checked outside the
        // loop against its variable's type with the earlier variables replaced by the
        // earlier initial values (`init_env`).
        let mut inner = ctx.clone();
        let mut init_env = self.ev.capture(&ctx.env);
        let mut out = Vec::new();
        let mut tys = Vec::new();
        let mut mults = Vec::new();
        // What each variable is called: a condition without a name is what it says.
        let mut names: Vec<Name> = Vec::new();
        // Whether the next initial value is computed for sure, and with nothing in front that can end the program.
        let mut reached = true;
        for v in vars {
            let (te, sort) = self.check_type(&mut inner, &v.ty)?;
            names.push(if &*v.name == "_" { crate::pretty::render(&te, &inner.names).into() } else { v.name.clone() });
            let m = self.binder_mult(v.mult, sort, true, v.span)?;
            let goal = self.ev.eval(&init_env, &te);
            let imode = if m == Mult::Ghost { Mode::Ghost } else { mode };
            if auto_at(&v.init).is_some() {
                self.argument = names.last().map(|n| Param {
                    of: Of::Start,
                    name: n.clone(),
                    position: out.len() + 1,
                    whole: *span,
                    before: Vec::new(),
                });
            }
            let start = |me: &mut Self, ctx: &mut Ctx| me.check(ctx, &v.init, &goal, imode, Pos::of_arg(m)).map(|e| (e, goal.clone()));
            let from = ctx.ran.len();
            let ie = if reached { self.surely(ctx, start) } else { self.apart(|me| start(me, ctx)) }.map(|(e, _)| e);
            if let (Ok(e), true) = (&ie, m != Mult::Ghost) {
                reached = reached && self.comes_back(ctx, from, e, &goal);
            }
            if ie.is_err() {
                self.show_false_fact(ctx, &v.init, &goal, &init_env, &te);
            }
            self.note_written(ctx, &v.init, &init_env, &te);
            let ie = self.or_hole(ie, v.span)?;
            init_env.push(self.eval(ctx, &ie));
            let tv = self.eval(&inner, &te);
            let te = self.written_out(&inner, te, &tv, m, v.span)?;
            inner.push_var(v.name.clone(), m, tv);
            tys.push(te.clone());
            mults.push(m);
            out.push(LoopVar { mult: m, name: v.name.clone(), ty: te, init: ie, span: v.span });
        }
        inner.ran = ctx.ran.clone();
        let (measure, found) = match ends {
            Rounds::By(m) => (Some(self.check(&mut inner, m, &vglobal(I64), Mode::Ghost, Pos::Other)?), Vec::new()),
            Rounds::Unsaid | Rounds::Apart if !self.quiet => (None, self.may_get_smaller(&inner, ctx.depth(), &mults)),
            Rounds::Unsaid | Rounds::Apart | Rounds::Forever => (None, Vec::new()),
        };
        let found = RefCell::new(found);
        let frame = Rc::new(LoopFrame { outer_env: self.ev.capture(&ctx.env), tys, mults, names, ret: rv.clone(), gives, measure, found });
        self.round_hides(ctx, &frame.outer_env, &frame.tys, &init_env[ctx.depth()..], *span);
        self.loops.push(frame.clone());
        let r = self.apart(|me| me.check(&mut inner, body, &rv, mode, Pos::LoopTail));
        self.loops.pop();
        let be = r?;
        let lends = gives == Pos::Place || (gives.lends() && self.gives_view(ctx, &be, &rv, vars.len()));
        if let Some(t) = self.carrying(ctx, t, &be, lends)? {
            return self.loop_(ctx, &t, mode, pos);
        }
        let ends = match (ends, &frame.measure) {
            (_, Some(m)) => Rounds::By(m.clone()),
            (Rounds::Forever, _) => Rounds::Forever,
            _ => match frame.found.borrow().first() {
                Some(m) => Rounds::By(m.clone()),
                None if !self.quiet && takes_apart(vars.len(), &be) => Rounds::Apart,
                None => Rounds::Unsaid,
            },
        };
        Ok((mk(Term::Loop { vars: out, ret: re, ends, body: be, span: *span }), rv))
    }

    /// What may get smaller in a loop that says nothing: each of its numbers, and each from above. The variables of the loop are those of
    /// `inner` from `outside` on. A loop that never goes round has any measure.
    fn may_get_smaller(&self, inner: &Ctx, outside: usize, mults: &[Mult]) -> Vec<TermRef> {
        let is_number = |ty: &V| matches!(&**ty, Val::Neu(Head::Global(n), args) if args.is_empty() && **n == *I64);
        let numbers = (outside..inner.depth()).filter(|l| mults[l - outside] == Mult::Many && is_number(&inner.tys[*l]));
        let vars = numbers.map(|l| mk(Term::Var { idx: u32::try_from(inner.depth() - 1 - l).unwrap_or(u32::MAX), span: Span::NONE }));
        vars.flat_map(|v| [from_above(v.clone()), v]).chain([mk(Term::Int { value: 0, span: Span::NONE })]).collect()
    }

    /// Proves at a `continue` with the values `next`, which begin with those outside of the loop, that the measure gets smaller. Returns
    /// the laws that the proof needs in scope.
    fn next_round(&mut self, ctx: &Ctx, frame: &LoopFrame, next: &[V], span: Span) -> R<Vec<Law>> {
        let Some(now) = ctx.env.get(..next.len()) else {
            return self.err(E_INTERNAL, span, "a `continue` checked outside of its loop");
        };
        let less = |me: &Self, m: &TermRef| (me.ev.eval(now, m), me.ev.eval(next, m));
        let Some(m) = &frame.measure else {
            // The facts in scope are the same for each of them.
            let (mut atoms, mut facts) = (Atoms::new(self.ev.g), None);
            let gets_smaller = |m: &TermRef| {
                let (now, next) = less(self, m);
                // Most variables stay what they are.
                if matches!((&*now, &*next), (Val::Neu(Head::Var(a), _), Val::Neu(Head::Var(b), _)) if a == b) {
                    return false;
                }
                let goal = self.ev.quote(ctx.depth(), &holds(I64_LT, next, now)).and_then(|t| auto::fact(&t, &mut atoms));
                let Some(goal) = goal else { return false };
                let facts = facts.get_or_insert_with(|| self.hypotheses(ctx, &mut atoms));
                // Behind a sum that is tested when the program runs it is known that it fitted (ran.rs), so `i + 1` is larger.
                self.follows_nearby(ctx, facts, &goal, &mut atoms)
            };
            self.folding(ctx, || frame.found.borrow_mut().retain(gets_smaller));
            return Ok(Vec::new());
        };
        let (now, next) = less(self, m);
        let goals = [holds(I64_LT, next.clone(), now.clone())];
        self.gets_smaller(
            ctx,
            &goals,
            (&now, &next),
            (E_ROUNDS, "cannot show that the measure of the loop gets smaller in the next round".into()),
            span,
        )
    }

    /// `continue(args)` or `break(value)` in a tail position of the innermost loop. A jump
    /// never returns to its position, so it has whatever type that position expects.
    fn jump(&mut self, ctx: &mut Ctx, t: &Term, goal: Option<&V>, mode: Mode) -> R<(TermRef, V)> {
        let Some(frame) = self.loops.last().cloned() else {
            return self.err(E_LOOP_TAIL, t.span(), "`continue` and `break` may appear only inside a loop body");
        };
        let ty = goal.cloned().unwrap_or_else(|| frame.ret.clone());
        match t {
            Term::Continue { args, span } => {
                if args.len() != frame.tys.len() {
                    return self.err(
                        E_CONTINUE_ARITY,
                        *span,
                        format!("`continue` has {} arguments but the loop has {} variables", args.len(), frame.tys.len()),
                    );
                }
                let mut env = self.ev.capture(&frame.outer_env);
                let mut out = Vec::new();
                let mut passed: Vec<Passed> = Vec::new();
                for ((a, te), m) in args.iter().zip(&frame.tys).zip(&frame.mults) {
                    let g = self.ev.eval(&env, te);
                    let amode = if *m == Mult::Ghost { Mode::Ghost } else { mode };
                    if let (Some(_), Some(name)) = (auto_at(a), frame.names.get(out.len())) {
                        self.argument =
                            Some(Param { of: Of::Next, name: name.clone(), position: out.len() + 1, whole: *span, before: Vec::new() });
                    }
                    let ae = self.check(ctx, a, &g, amode, Pos::of_arg(*m));
                    if ae.is_err() {
                        self.show_false_fact(ctx, a, &g, &env, te);
                    }
                    self.note_written(ctx, a, &env, te);
                    let ae = self.or_hole(ae, a.span())?;
                    env.push(self.eval(ctx, &ae));
                    let how = match m {
                        Mult::Ghost | Mult::Ref => *m,
                        Mult::Many | Mult::Linear => Mult::Many,
                    };
                    passed.push((how, ae.clone(), g, frame.names.get(out.len()).cloned().unwrap_or_else(|| "_".into())));
                    out.push(ae);
                }
                self.round_hides(ctx, &frame.outer_env, &frame.tys, &env[frame.outer_env.len()..], *span);
                let laws = self.next_round(ctx, &frame, &env, *span)?;
                let first = self.read_first(ctx, &passed, *span)?;
                let next = bind_before(&out, &first, *span, &|args, _| mk(Term::Continue { args, span: *span }));
                Ok((under_laws(&laws, next, *span), ty))
            }
            Term::Break { value, span } => {
                let ve = self.check(ctx, value, &ty, mode, frame.gives)?;
                Ok((mk(Term::Break { value: ve, span: *span }), ty))
            }
            _ => Err(()),
        }
    }

    /// The facts among the types of the variables in scope, all in normal form in the full context (or in the short form of `folding`).
    pub(crate) fn hypotheses(&self, ctx: &Ctx, atoms: &mut Atoms) -> Facts {
        let mut out = Facts::default();
        self.quoted.borrow_mut().each(&self.ev, ctx, false, |l, t| {
            if let Some(f) = auto::whole_fact(t, atoms) {
                out.facts.push(f);
                out.levels.push(l);
            }
        });
        out
    }

    /// Runs `f` with everything but numbers written shortly (`Ev::folding`).
    pub(crate) fn folding<T>(&self, ctx: &Ctx, f: impl FnOnce() -> T) -> T {
        self.ev.folding(&ctx.env, &ctx.tys, true, f)
    }

    /// Whether the facts in scope prove `goal` when both are written in the short form. That
    /// form is equal to the normal form by definition, so what this proves is true. The
    /// short form of a value is not unique, so two unknowns may be one; then the proof may
    /// need the normal forms.
    pub(crate) fn proved_shortly(&self, ctx: &Ctx, goal: &V) -> bool {
        self.folding(ctx, || self.proved_computed(ctx, goal, false))
    }

    /// The same, where calls that took an arm on their way are opened (`Ev::opening`). The normal form may be out of reach: that of an
    /// `eq` of nested types doubles with each level.
    fn proved_opened(&self, ctx: &Ctx, goal: &V) -> bool {
        self.ev.opened.get() && self.folding(ctx, || self.ev.opening(|| self.proved_computed(ctx, goal, false)))
    }

    /// Whether the facts in scope prove `goal` when all are in normal form (outside of
    /// `folding`): a call of a function that is not recursive is then what its body computes to. `tests`: also with the facts of
    /// tests (ran.rs).
    fn proved_computed(&self, ctx: &Ctx, goal: &V, tests: bool) -> bool {
        let mut atoms = Atoms::new(self.ev.g);
        let Some(goal) = self.ev.quote(ctx.depth(), goal).and_then(|t| auto::fact(&t, &mut atoms)) else {
            return false;
        };
        let facts = self.hypotheses(ctx, &mut atoms);
        if tests {
            self.follows(ctx, &facts, &goal, &mut atoms)
        } else {
            auto::prove(&facts.facts, &goal)
        }
    }

    /// `auto` against `goal` (section 8.1).
    pub(crate) fn auto(&mut self, ctx: &Ctx, goal: &V, argument: Option<Param>, span: Span) -> R<TermRef> {
        let e = mk(Term::Auto { span });
        if is_hole(goal) {
            return Ok(e);
        }
        if let Some(asked) = self.never_runs(ctx, goal, span) {
            return asked;
        }
        // A goal whose two sides are the same literal is proved by `refl`. This is the case
        // of every fact about literals, such as `0 <= 4`, which computes to
        // `Eq(Bool, true, true)`. The elaborated term is that `refl`, checked by the rule for
        // `refl`; the solver is not involved. One of a value that was written as a term stays an `auto`: the
        // term has to have that value, and an `auto` and a `refl` are not equal.
        if let Val::Eq(_, x, y) = &**goal {
            let literal = |v: &V| match &**v {
                Val::Int(_) => true,
                Val::Neu(Head::Global(n), args) => args.is_empty() && matches!(&**n, BOOL_TRUE | BOOL_FALSE),
                _ => false,
            };
            if literal(x) && literal(y) && !self.searching && !(self.from_value && span == Span::NONE) {
                if let Some(e) = self.by_refl(ctx, goal, span) {
                    return e;
                }
            }
        }
        self.ev.opened.set(false);
        if self.proved_shortly(ctx, goal) {
            return Ok(e);
        }
        let laws = self.laws(ctx, std::slice::from_ref(goal), false, span);
        if let Some(laws) = self.needed(ctx, &laws, goal, true, true) {
            return Ok(under_laws(&laws, e, span));
        }
        if self.proved_opened(ctx, goal) {
            return Ok(e);
        }
        let Some(gt) = self.ev.quote(ctx.depth(), goal) else {
            return self.auto_unproved(ctx, &told(ctx, &laws), goal, (&argument, None), span);
        };
        let mut atoms = Atoms::new(self.ev.g);
        let Some(gf) = auto::fact(&gt, &mut atoms) else {
            if let Some(e) = self.by_refl(ctx, goal, span) {
                return e;
            }
            let left = match self.search(ctx, goal, (&[], &laws), span) {
                Ok(e) => return Ok(e),
                Err(left) => left,
            };
            let mut d = Diag::new(E_AUTO_GOAL, span, "`auto` could not prove its goal, which is not an arithmetic fact")
                .note(format!("goal: {}", self.show(ctx, goal)));
            if self.in_laws == 0 && !self.quiet {
                if let Some(values) = self.false_for(ctx, goal) {
                    d = d.note(false_when("", &values));
                    d.values = values;
                } else {
                    let (case, lemma) = self.what_is_left(ctx, goal, left.as_deref(), span);
                    d.notes.extend(case.into_iter().chain(lemma.map(|l| l.0)));
                }
            }
            self.diags.push(d);
            return Err(());
        };
        let facts = self.hypotheses(ctx, &mut atoms);
        if self.follows(ctx, &facts, &gf, &mut atoms) {
            return Ok(e);
        }
        // Two sides that are equal by definition can have different normal forms.
        if let Some(e) = self.by_refl(ctx, goal, span) {
            return e;
        }
        // A law about `n` may be what decides the tests in the body of a call `f(n)`.
        if let Some(laws) = self.needed(ctx, &laws, goal, false, true) {
            return Ok(under_laws(&laws, e, span));
        }
        let laws = self.laws(ctx, std::slice::from_ref(goal), true, span);
        if let Some(laws) = [true, false].into_iter().find_map(|shortly| self.needed(ctx, &laws, goal, shortly, true)) {
            return Ok(under_laws(&laws, e, span));
        }
        let left = match self.search(ctx, goal, (&laws, &laws), span) {
            Ok(e) => return Ok(e),
            Err(left) => left,
        };
        self.auto_unproved(ctx, &told(ctx, &laws), goal, (&argument, left), span)
    }

    /// A checker for terms that a search makes. The proofs of facts in them need no laws and no search of their own.
    pub(crate) fn for_search(&self) -> Checker<'g> {
        let mut ck = Checker::with_budget(self.ev.g, false, self.ev.budget.clone());
        ck.in_laws = 2;
        ck.searching = true;
        ck.told = self.told.clone();
        ck.checking = self.checking.clone();
        ck
    }

    /// A proof of `goal`, elaborated, that is not found by the solver and `laws` alone; or the case that is left.
    fn search(&self, ctx: &Ctx, goal: &V, laws: (&[Law], &[Law]), span: Span) -> Result<TermRef, Option<Box<Left>>> {
        // Nobody reads why a second proof fails.
        if self.in_laws > 0 || !matches!(**goal, Val::Eq(..) | Val::Pi(..)) || (self.quiet && !self.diags.is_empty()) {
            return Err(None);
        }
        if self.soon_false(ctx, goal) {
            return Err(None);
        }
        let look = |ctx: &Ctx| {
            let work = self.work_for(span);
            let found = self.search_within(ctx, goal, laws, span, work.clone());
            self.searched(span, &work, found.is_ok());
            found
        };
        // The facts of tests (ran.rs) come last here too: with more facts a search may give up on what it finds without them.
        if ctx.ran.is_empty() {
            return look(ctx);
        }
        look(&ctx.without_ran()).or_else(|_| look(ctx))
    }

    /// `search` with this budget. What `propose` gives is only a term. It is a proof when it checks against `goal` like one that is
    /// written there, by a checker that shares nothing with the search but the work that is left. `facts` are laws for the proofs
    /// in it, and `laws` those among them that the search uses itself.
    pub(crate) fn search_within(
        &self,
        ctx: &Ctx,
        goal: &V,
        (laws, facts): (&[Law], &[Law]),
        span: Span,
        budget: Rc<Budget>,
    ) -> Result<TermRef, Option<Box<Left>>> {
        let mut own = Checker::with_budget(self.ev.g, false, budget.clone()).for_search();
        own.told = self.told.clone();
        own.checking = self.checking.clone();
        own.again = self.again;
        own.induction = self.induction.clone();
        let (term, left) = own.propose(ctx, goal, laws, span);
        let checked = term.and_then(|t| {
            // The proof in a value that the program makes, such as `R.r(m.n + 1, auto)`, may need a law: that of a field of `m`.
            let known = (!facts.is_empty()).then(|| under_laws(facts, t.clone(), span));
            // So may one of a condition in the goal itself, such as `0 <= len(l)` for `f(l, len(l))`.
            let inside = std::iter::once_with(|| {
                let numbers = own.numbers_with_laws(ctx, goal, span);
                let mut finds = Checker::with_budget(self.ev.g, false, budget.clone());
                finds.told = self.told.clone();
                let laws = finds.laws(ctx, &numbers, false, span);
                (!laws.is_empty()).then(|| under_laws(&laws, t.clone(), span))
            });
            std::iter::once(t.clone()).chain(known).chain(inside.flatten()).find_map(|t| {
                let mut ck = Checker::with_budget(self.ev.g, false, budget.clone()).for_search();
                ck.rec = self.rec.clone();
                let e = ck.check(&mut ctx.clone(), &t, goal, Mode::Ghost, Pos::Other).ok()?;
                (ck.diags.is_empty() && !budget.spent()).then_some(e)
            })
        });
        checked.or_else(|| self.as_in_scope(ctx, goal)).ok_or(left)
    }

    /// Reports that `auto` did not prove `goal`, for `argument`; `known` is `ctx` with the laws
    /// that were found.
    fn auto_unproved<T>(&mut self, ctx: &Ctx, known: &Ctx, goal: &V, why: (&Option<Param>, Option<Box<Left>>), span: Span) -> R<T> {
        // Nobody reads why a law that was only tried does not apply, and to find out takes long.
        if self.in_laws > 0 || self.quiet {
            return self.err(E_AUTO_UNPROVED, span, "a condition of a law");
        }
        if let Some(d) = self.unproved_says(goal, why.0.as_ref(), span) {
            self.diags.push(d);
            return Err(());
        }
        let (argument, left) = why;
        let false_for = self.false_for(ctx, goal);
        let left = if false_for.is_some() { (None, None) } else { self.what_is_left(ctx, goal, left.as_deref(), span) };
        self.unproved(known, self.auto_failed(ctx, argument, goal, span), goal, (argument, false_for, left))
    }

    /// The case that a search left of `goal`, if it says more than the goal, and a lemma that would prove it, with whether `auto`
    /// proves the lemma.
    fn what_is_left(&self, ctx: &Ctx, goal: &V, left: Option<&Left>, span: Span) -> (Option<String>, Option<(String, bool)>) {
        let case = left.and_then(|l| self.case_left(ctx, goal, l));
        (case, self.lemma_for(ctx, goal, left, span))
    }

    /// `refl` for `goal`, an equation, when its two sides are equal by definition.
    fn by_refl(&mut self, ctx: &Ctx, goal: &V, span: Span) -> Option<R<TermRef>> {
        let Val::Eq(a, x, y) = &**goal else { return None };
        if !self.conv(ctx, x, y) {
            return None;
        }
        let quoted = (self.quote(ctx, a, span), self.quote(ctx, x, span));
        Some(match quoted {
            (Ok(ty), Ok(val)) => {
                let val = self.proofs_again(ctx, val, x, |me, ctx, t| me.check(ctx, t, a, Mode::Ghost, Pos::Other));
                Ok(mk(Term::Refl { ty, val, span }))
            }
            _ => Err(()),
        })
    }

    /// Checks a term that was written from a value.
    pub(crate) fn of_value<T>(&mut self, check: impl FnOnce(&mut Self) -> T) -> T {
        let before = std::mem::replace(&mut self.from_value, true);
        let r = check(self);
        self.from_value = before;
        r
    }

    /// `t`, written from the value `v`, with the proofs in it made again by `check`: a value has none of the laws that the
    /// solver needed for them. When that fails or gives another value, `t` stays as it is, and the second checker says whether
    /// its proofs hold.
    pub(crate) fn proofs_again(
        &mut self,
        ctx: &Ctx,
        t: TermRef,
        v: &V,
        check: impl FnOnce(&mut Self, &mut Ctx, &TermRef) -> R<TermRef>,
    ) -> TermRef {
        if !has_auto(&t) {
            return t;
        }
        let before = self.diags.len();
        let made = self.of_value(|me| check(me, &mut ctx.clone(), &t));
        let clean = self.diags.len() == before;
        self.diags.truncate(before);
        made.ok().filter(|e| clean && self.conv(ctx, v, &self.eval(ctx, e))).unwrap_or(t)
    }

    /// At a recursive call of a function with a `decreases` measure `m`, proves
    /// `m' < m` and `0 <= m'` from the facts in scope, where `m'` is the measure at the
    /// call's arguments `args` (section 8.1). Returns the laws that the proofs need in scope.
    /// `measure` is that of `called`, the function itself or another member of its group.
    fn decreases(&mut self, ctx: &Ctx, called: &str, measure: &TermRef, args: &[V], span: Span) -> R<Vec<Law>> {
        let own = self.rec.clone().and_then(|r| Some((ctx.env.get(..r.arity)?, r)));
        let Some((params, rec)) = own else {
            return self.err(E_INTERNAL, span, "a recursive call checked outside the function body");
        };
        let now = self.ev.eval(params, &rec.measure);
        let next = self.ev.eval(args, measure);
        if let Some(deep) = &rec.deep {
            return self.deepened(ctx, deep, now, next, span).map(|()| Vec::new());
        }
        let goals = [holds(I64_LT, next.clone(), now.clone()), holds(I64_LE, Rc::new(Val::Int(0)), next.clone())];
        let failed = if *rec.name == *called {
            format!("cannot show that the measure of `{called}` decreases at this recursive call")
        } else {
            format!("cannot show that the measure of `{called}` is smaller here than that of `{}`, which calls it", rec.name)
        };
        let failed = (E_DECREASES_UNPROVED, failed);
        let r = self.gets_smaller(ctx, &goals, (&now, &next), failed, span);
        if r.is_err() && *rec.name != *called && self.conv(ctx, &now, &next) {
            if let Some(d) = self.diags.last_mut() {
                d.notes.push(format!(
                    "hint: both measures are the same number here; for a call with the same `n` give `{}` the measure `2 * n + 1` and \
                     `{called}` `2 * n`, and both a `where` that says how large `n` can be",
                    rec.name
                ));
            }
        }
        r
    }

    /// Proves `goals`, of which the first is `next < now` and the second, if there is one, `0 <= next`, from the facts in scope.
    /// Returns the laws that the proofs need in scope; `failed` is the error if there is none.
    fn gets_smaller(&mut self, ctx: &Ctx, goals: &[V], (now, next): (&V, &V), failed: (&'static str, String), span: Span) -> R<Vec<Law>> {
        let (code, message) = failed;
        // With the sums that were tested: a number of rounds or levels gets larger because of its test alone, and in normal form, which is
        // the last way, everything in scope can be very long.
        let proved = |me: &Self, ctx: &Ctx| goals.iter().position(|g| !me.folding(ctx, || me.proved_computed(ctx, g, true)));
        if proved(self, ctx).is_none() {
            return Ok(Vec::new());
        }
        let laws = self.laws(ctx, goals, false, span);
        let known = extended(ctx, &laws);
        if !laws.is_empty() && proved(self, &known).is_none() {
            return Ok(laws);
        }
        // The laws about calls, such as the length after a `push`, with the names that the calls have in the short form.
        let more = self.laws(ctx, goals, true, span);
        if more.len() > laws.len() && proved(self, &told(ctx, &more)).is_none() {
            return Ok(more);
        }
        let mut atoms = Atoms::new(self.ev.g);
        let d = ctx.depth();
        let (Some(nt), Some(mt)) = (self.ev.quote(d, next), self.ev.quote(d, now)) else {
            return self.err(E_TOO_LARGE, span, "this normal form is too large for the kernel to write out");
        };
        let exprs = (auto::expr(&nt, &mut atoms), auto::expr(&mt, &mut atoms));
        let hyps = self.hypotheses(ctx, &mut atoms);
        let failed = match exprs {
            (Some(a), Some(b)) => {
                let lt = Fact { rel: Rel::Lt, lhs: a.clone(), rhs: b, holds: true };
                let nonneg = Fact { rel: Rel::Le, lhs: Expr::Const(0), rhs: a, holds: true };
                [lt, nonneg].iter().take(goals.len()).position(|f| !self.follows(ctx, &hyps, f, &mut atoms))
            }
            _ => Some(0),
        };
        let Some(failed) = failed.and_then(|i| goals.get(i)) else { return Ok(Vec::new()) };
        if !laws.is_empty() && goals.iter().all(|g| self.proved_computed(&known, g, true)) {
            return Ok(laws);
        }
        let laws = more;
        let known = extended(ctx, &laws);
        if proved(self, &known).is_none() || goals.iter().all(|g| self.proved_computed(&known, g, true)) {
            return Ok(laws);
        }
        // The laws can prove one of the goals, and the message is about one that they do not.
        let open = |g: &&V| !self.proved_computed(&known, g, true) && !self.folding(ctx, || self.proved_computed(&known, g, true));
        let failed = goals.iter().find(open).unwrap_or(failed);
        let d = Diag::new(code, span, message);
        let d = [(next, "<", now), (&Rc::new(Val::Int(0)), "<=", next)]
            .into_iter()
            .take(goals.len())
            .fold(d, |d, (a, op, b)| d.note(format!("goal: {} {op} {}", self.show_fact(ctx, a), self.show_fact(ctx, b))));
        self.unproved(&told(ctx, &laws), d, failed, (&None, None, (None, None)))
    }
}
