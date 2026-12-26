//! Whether a proc ends (docs/LANGUAGE.md 5.12), from the reference and not from the kernel, which has its own `ends.rs`.
//!
//! The kernel writes into each checked `proc` whether it ends. That is a claim here, and [`check`] looks for a reason why
//! it is false: a place in the body where the reference allows no such claim. That loops and calls of a proc by itself get
//! smaller was checked where they are (`check.rs`).

use vow_core::{Ends, ExternDecl, FnDecl, FnKind, Link, Name, Rounds, Term};

use crate::codes::E_ENDS;
use crate::env::{any_node, Globals, Kind};
use crate::err;
use crate::machine::{Machine, R};
use crate::termination;

/// What a proc without a body says. The builtins that call or free a function that was stored run what nobody knows here,
/// and so does a function of C, which may have kept a proc from an earlier call.
pub(crate) fn of_extern(e: &ExternDecl) -> Ends {
    let stored = matches!(&*e.name, "fun.call" | "fun.run" | "fun.drop" | "fun.drop_once");
    if e.link == Link::Builtin && stored || matches!(e.link, Link::C(_)) {
        Ends::Unsaid
    } else {
        Ends::Always
    }
}

/// Checks what `f` says about its end. `f` and the other members of its group, `group`, are declared.
pub(crate) fn check(g: &Globals, m: &Machine, f: &FnDecl, group: &[&FnDecl]) -> R<()> {
    if f.kind == FnKind::Total {
        return if f.ends == Ends::Unsaid {
            Ok(())
        } else {
            err(E_ENDS, f.span, format!("`{}` is a fn that says whether it ends", f.name))
        };
    }
    if f.ends == Ends::Unsaid {
        return Ok(());
    }
    // A circle of calls ends by its measures, or by the parameter that each call takes apart. The second one is known only of a proc alone.
    let apart = f.decreases.is_none() && group.len() == 1 && termination::rec_arg(m, &f.name, f.params.len(), &f.body)?.is_some();
    let circles = |o: &FnDecl| if f.decreases.is_some() { o.decreases.is_some() } else { apart };
    // Measures bound the calls in a circle, and not the loops of the member that is called.
    let of_end = |name: &Name, ends: Ends| match ends {
        Ends::Unsaid => Some(format!("a call of `{name}`, which says nothing about its end")),
        Ends::Forever if f.ends == Ends::Always => Some(format!("a call of `{name}`, which goes on for ever")),
        Ends::Forever | Ends::Always => None,
    };
    let mut bad = None;
    any_node(&f.body, &mut |t| {
        let what = match t {
            Term::Loop { ends: Rounds::Unsaid, .. } => Some("a loop without a measure".to_string()),
            Term::Loop { ends: Rounds::Forever, .. } if f.ends == Ends::Always => Some("a loop that goes on for ever".to_string()),
            Term::Global { name, .. } => match (group.iter().find(|o| o.name == *name), g.get(&**name).map(|g| &g.kind)) {
                (Some(o), _) if !circles(o) => Some(format!("a call of `{name}` in a circle without a measure")),
                (Some(o), _) => of_end(name, o.ends),
                (None, Some(Kind::Proc { ends, .. })) => of_end(name, *ends),
                (None, _) => None,
            },
            _ => None,
        };
        bad = what.map(|w| (t.span(), w));
        bad.is_some()
    });
    match bad {
        Some((span, bad)) => err(E_ENDS, span, format!("`{}` is said to end, or to go on only where it says so, and has {bad}", f.name)),
        None => Ok(()),
    }
}
