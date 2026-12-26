//! Whether a proc ends (docs/LANGUAGE.md 5.12).
//!
//! `check.rs` has proved what the measures need: each `continue` of a loop with a measure makes it smaller, and so does each call
//! of a proc with a measure by itself or by another member of its group, which leaves it at least 0. Here the finished body is
//! read once more for everything else that may go on for ever.
//!
//! # Why this is right
//!
//! The claim about a proc is: if the procs that are passed to it end, it does a finite number of steps. By induction on
//! the declarations, those that a body mentions are known to end, or are members of its group. An `i64` cannot get smaller for ever, so a
//! loop with a measure has finitely many rounds and a group with measures finitely many calls in one another. A measure says nothing
//! about the loops of a member, so a call of one also needs its claim, for which its own body is looked at. The
//! types of procs that are passed are built from smaller ones, so passing them around makes no circle. What does make one is
//! a store: a function in a channel can take itself out of it. So calling, and freeing, a stored function has no end that
//! anyone knows. C may keep a proc that it got, too, and call it from another function, so what calls C has no known end either.
//! A lambda belongs to the body that it is in: what it mentions counts there.

use vow_core::builtins::I64_SUB;
use vow_core::{Decl, Ends, FnDecl, FnKind, Link, Name, Rounds, Span, Term};

use crate::globals::Globals;
use crate::structural;
use crate::term_util::walk;

/// The builtins that run a function out of a store.
const RUNS_A_STORED_ONE: [&str; 4] = ["fun.call", "fun.run", "fun.drop", "fun.drop_once"];

const SELF: &str = "hint: say what gets smaller at each such call: `ends by n`";
const GROUP: &str = "hint: each of the two needs `ends by` with a number that gets smaller at each call around the circle";
const CALLED: &str = "hint: `ends` on that proc says why it may";
const LOOP: &str = "hint: no variable of it gets smaller, or larger, in every round; say what does with `ends by` in front of its body";

/// A place in a body that may go on for ever.
#[derive(Clone, Debug)]
pub struct Endless {
    pub span: Span,
    /// What is there, as in "it `calls itself`".
    pub what: String,
    /// It is a loop that says `forever`, or a call of a proc that has one.
    pub forever: bool,
    /// What would show an end.
    pub hint: &'static str,
}

/// What the proc `name` says about its end; `None` if it is no proc.
fn said(globals: &Globals, name: &str) -> Option<Ends> {
    let g = globals.get(name)?;
    match g.decl.as_deref() {
        Some(Decl::Fn(f)) if f.kind == FnKind::Proc => Some(if g.checked { f.ends } else { Ends::Unsaid }),
        Some(Decl::Extern(e)) if e.kind == FnKind::Proc => {
            let stored = e.link == Link::Builtin && RUNS_A_STORED_ONE.contains(&name);
            Some(if stored || matches!(e.link, Link::C(_)) { Ends::Unsaid } else { Ends::Always })
        }
        _ => None,
    }
}

fn is_c(globals: &Globals, name: &str) -> bool {
    matches!(globals.get(name).and_then(|g| g.decl.as_deref()), Some(Decl::Extern(e)) if matches!(e.link, Link::C(_)))
}

/// The members of a group, and what each that has a measure says about its end.
pub(crate) type Group = Vec<(Name, Option<Ends>)>;

pub(crate) fn group<'a>(members: impl Iterator<Item = &'a FnDecl>) -> Group {
    members.map(|f| (f.name.clone(), f.decreases.is_some().then_some(f.ends))).collect()
}

/// The places in `f`, a proc that checked, that may go on for ever. `group` is that of `f`, or empty.
pub(crate) fn endless(globals: &Globals, f: &FnDecl, group: &[(Name, Option<Ends>)]) -> Vec<Endless> {
    // One that takes its argument apart needs no measure, as a `fn`.
    let alone = !group.iter().any(|(n, _)| *n != f.name);
    let apart = f.decreases.is_none() && alone && matches!(structural::find_rec_arg(&f.name, f.params.len(), &f.body), Ok(Some(_)));
    let mut found = Vec::new();
    walk(&f.body, 0, &mut |t, _| match t {
        Term::Global { name, span } => {
            let itself = *name == f.name;
            let member = group.iter().find(|(n, _)| n == name).map(|(_, says)| *says);
            let (what, forever, hint) = if itself || member.is_some() {
                let measured = f.decreases.is_some();
                if apart || measured && (itself || member == Some(Some(Ends::Always))) {
                    return;
                }
                if measured && member == Some(Some(Ends::Forever)) {
                    found.push(Endless { span: *span, what: format!("calls `{name}`, which goes on `forever`"), forever: true, hint: "" });
                    return;
                }
                let what = if itself { format!("calls itself (`{name}`)") } else { format!("calls `{name}`, which may call it again") };
                (what, false, if itself { SELF } else { GROUP })
            } else {
                match said(globals, name) {
                    None | Some(Ends::Always) => return,
                    Some(Ends::Forever) => (format!("calls `{name}`, which goes on `forever`"), true, ""),
                    Some(Ends::Unsaid) if RUNS_A_STORED_ONE.contains(&&**name) => (format!("runs a stored function (`{name}`)"), false, ""),
                    Some(Ends::Unsaid) if is_c(globals, name) => {
                        (format!("calls `{name}`, a function of C, which may call back"), false, "")
                    }
                    Some(Ends::Unsaid) => (format!("calls `{name}`, which may go on for ever"), false, CALLED),
                }
            };
            found.push(Endless { span: *span, what, forever, hint });
        }
        Term::Loop { ends: Rounds::Unsaid, span, .. } => {
            found.push(Endless { span: *span, what: "has a loop without a measure".into(), forever: false, hint: LOOP });
        }
        Term::Loop { ends: Rounds::Forever, span, .. } => {
            found.push(Endless { span: *span, what: "has a loop that goes on `forever`".into(), forever: true, hint: "" });
        }
        _ => {}
    });
    found
}

/// What the kernel writes down for `f`, or the first place that is against what `f` says.
pub(crate) fn settle(f: &FnDecl, open: Vec<Endless>) -> Result<Ends, Endless> {
    let unknown = open.iter().position(|o| !o.forever);
    let against = match f.ends {
        Ends::Unsaid if unknown.is_some() => return Ok(Ends::Unsaid),
        Ends::Unsaid => return Ok(if open.is_empty() { Ends::Always } else { Ends::Forever }),
        Ends::Always => unknown.or((!open.is_empty()).then_some(0)),
        Ends::Forever => unknown,
    };
    match against.and_then(|i| open.into_iter().nth(i)) {
        Some(o) => Err(o),
        None => Ok(f.ends),
    }
}

/// `-1 - x`, which gets smaller when `x` gets larger and never overflows.
pub(crate) fn from_above(x: vow_core::TermRef) -> vow_core::TermRef {
    use crate::term_util::mk;
    let of = Span::NONE;
    let minus = mk(Term::Global { name: I64_SUB.into(), span: of });
    let first = mk(Term::App { fun: minus, arg: mk(Term::Int { value: -1, span: of }), span: of });
    mk(Term::App { fun: first, arg: x, span: of })
}
