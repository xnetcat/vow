//! The parameter `le: sort.Compare(T) by std.Ord.le` (`docs/LANGUAGE.md` 5.14): a call that leaves it out takes the
//! function of the instance for the type.
//!
//! What stands for it is a term that the program could write there, and that nothing but the type of the parameter
//! completes: `fn(ref a, ref b) => std.Ord.le(a, b)` for a member of an interface, and `sorted.order()` for a function
//! whose parameters all follow from its result, such as one that gives the laws of an instance. So no default can hide a
//! choice: there is one instance for a type, and it is the same in every file.
//!
//! The term is the field [`LEFT`] of nothing, so that the kernel knows that it may have to wait until the arguments after
//! it say what the types are.

use std::rc::Rc;

use vow_core::builtins::GlobalKind;
use vow_core::{Diag, Span};

use crate::ast::*;
use crate::interfaces::is_given;
use crate::services::{absolute, at, call, named};
use crate::{codes, Globals, Lookup, Vis};

/// No field of a program has this name.
pub use vow_core::builtins::LEFT_BY as LEFT;

/// The parameters with a `by` of a declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Defaults {
    /// How many parameters it has that the program writes.
    pub params: usize,
    /// The number of each one with a `by` among them, and the function.
    pub by: Vec<(usize, String)>,
}

/// Which arguments a call leaves out.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct LeftOut {
    /// How many first ones.
    pub first: usize,
    /// Whether it leaves out those with a `by`.
    pub by: bool,
    /// How many final ones, which are facts.
    pub last: usize,
}

impl Defaults {
    /// What a call with `given` arguments leaves out that says neither these nor what follows from them, when the first
    /// `first` parameters follow from the others and the last `facts` are facts. `by_type` says whether the first
    /// argument is a type, for a parameter that is one.
    pub fn left_out(&self, given: usize, (first, facts): (usize, usize), by_type: bool) -> Option<LeftOut> {
        // Those among the first follow like these, so they are left out together.
        let (first, by) =
            if first > 0 && !by_type { (first, self.by.iter().filter(|(i, _)| *i >= first).count()) } else { (0, self.by.len()) };
        let last = self.params.checked_sub(first + by + given)?;
        (by > 0 && last <= facts).then_some(LeftOut { first, by: true, last })
    }
}

impl Globals {
    /// Whether a file of the program has the function `what` that stands behind a `by`.
    pub(crate) fn has(&self, what: &str) -> bool {
        self.interface_function(what).is_some() || self.file_of(what).is_some()
    }

    /// The declarations with a parameter that has a `by`, in the order of their names: the function behind each, and the most
    /// arguments of a call that leaves these out, when it begins with a type and when it does not. For the test of
    /// [`crate::ASKING`].
    #[allow(clippy::type_complexity)]
    pub fn left_to_instances(&self) -> Vec<(String, Vec<String>, usize, usize)> {
        let of = |(name, d): (&String, &Rc<Defaults>)| {
            let (_, _, first) = self.implied(name, Vis { file: 0, visible: None }).counts();
            let behind = d.by.iter().filter(|(i, _)| *i >= first).count();
            let by = d.by.iter().map(|(_, what)| what.clone()).collect();
            (name.clone(), by, d.params - d.by.len(), d.params - first - behind)
        };
        let mut all: Vec<_> = self.defaults.iter().map(of).collect();
        all.sort();
        all
    }
}

/// Takes down the parameters of `d` that have a `by`.
pub(crate) fn declared(d: &Decl, globals: &Globals, vis: Vis, diags: &mut Vec<Diag>) -> Option<(String, Rc<Defaults>)> {
    let (Decl::Fn { name, params, .. } | Decl::Data { name, params, .. }) = d else { return None };
    let written = params.iter().filter(|p| !is_given(&p.name.name));
    let by: Vec<(usize, String)> = written.clone().enumerate().filter_map(|(i, p)| p.by.as_ref().map(|by| (i, by.name.clone()))).collect();
    for p in params {
        let Some(by) = &p.by else { continue };
        let found = globals.lookup(&by.name, vis);
        // A module of the library does not import what only some of its users need. Its tests call each of these.
        if globals.library.contains(&vis.file) && !matches!(found, Lookup::Found(_)) {
            continue;
        }
        let known = matches!(found, Lookup::Found(_));
        let function = matches!(found, Lookup::Found(GlobalKind::Fn { .. }));
        if !(globals.interface_function(&by.name).is_some() || function && globals.implied(&by.name, vis).all_follow()) {
            let message = format!(
                "expected the function of an interface after `by`, or one whose arguments all follow from its result, found `{}`{}",
                by.name,
                if known { "" } else { ", which this file does not see" }
            );
            let hint = "hint: `le: (ref a: T, ref b: T) -> Bool by std.Ord.le` is the order of `T`, unless a call says another one";
            diags.push(Diag::new(codes::BOUND, by.span, message).note(hint));
        }
    }
    let params = written.count();
    (!by.is_empty()).then(|| (name.name.clone(), Rc::new(Defaults { params, by })))
}

/// What stands for an argument that is `by` the function `what`. `None` when no file of the program has that.
pub(crate) fn argument(what: &str, globals: &Globals, span: Span) -> Option<Expr> {
    let function = named(absolute(what), span);
    let e = match globals.interface_function(what) {
        Some(params) => {
            let vars = params.iter().map(|p| named(p.name.name.clone(), span)).collect();
            let params = params
                .into_iter()
                .map(|p| Param { ty: at(ExprKind::LeftOut, span), name: Ident { name: p.name.name.clone(), span }, span, ..p })
                .collect();
            at(ExprKind::Lam { params, body: Box::new(call(function, vars, span)), is_proc: false }, span)
        }
        None if globals.file_of(what).is_some() => call(function, Vec::new(), span),
        None => return None,
    };
    Some(e)
}

/// The argument `e` of [`argument`] as the kernel gets it.
pub(crate) fn left(e: Expr) -> Expr {
    let span = e.span;
    at(ExprKind::Field { scrut: Box::new(e), field: Ident { name: LEFT.into(), span } }, span)
}

/// Whether [`left`] made `e`.
pub(crate) fn is_left(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Field { field, .. } if field.name == LEFT)
}

/// The text that a program would write for an argument that is `by` the function `what`.
pub(crate) fn text(what: &str, globals: &Globals) -> String {
    let Some(params) = globals.interface_function(what) else { return format!("{what}()") };
    // The names are those of a recorder: `%a%r0` stands for `a`.
    let names: Vec<&str> = params.iter().map(|p| p.name.name.trim_start_matches('%').split('%').next().unwrap_or("x")).collect();
    let list: Vec<String> = params
        .iter()
        .zip(&names)
        .map(|(p, name)| match p.mult {
            vow_core::Mult::Ref => format!("ref {name}"),
            _ => name.to_string(),
        })
        .collect();
    format!("fn({}) => {what}({})", list.join(", "), names.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counting_decides_whether_an_instance_is_taken() {
        let of = |params, by: &[usize]| Defaults { params, by: by.iter().map(|i| (*i, String::new())).collect() };
        let left = |first, last| Some(LeftOut { first, by: true, last });
        // `sort.vec(T, v, le)`: with a type in front, and without.
        assert_eq!(of(3, &[2]).left_out(2, (1, 0), true), left(0, 0));
        assert_eq!(of(3, &[2]).left_out(1, (1, 0), false), left(1, 0));
        assert_eq!(of(3, &[2]).left_out(1, (1, 0), true), None);
        assert_eq!(of(3, &[2]).left_out(0, (1, 0), false), None);
        // The type `ordmap.Map(K, V, le)`.
        assert_eq!(of(3, &[2]).left_out(2, (0, 0), true), left(0, 0));
        // `get_set(K, V, le, order, m, k, v, right, room)`, where `room` is a fact.
        assert_eq!(of(9, &[3]).left_out(4, (3, 1), false), left(3, 1));
        assert_eq!(of(9, &[3]).left_out(5, (3, 1), false), left(3, 0));
        // One among the first follows like the others there.
        assert_eq!(of(4, &[2, 3]).left_out(0, (3, 0), false), left(3, 0));
        assert_eq!(of(4, &[2, 3]).left_out(2, (3, 0), true), left(0, 0));
        assert_eq!(of(3, &[2]).left_out(0, (3, 0), false), None);
    }
}
