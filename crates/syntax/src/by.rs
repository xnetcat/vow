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
pub use vow_core::builtins::{LEFT_BY as LEFT, LEFT_BY_FIRST as LEFT_FIRST};

/// The parameters with a `by` of a declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Defaults {
    /// How many parameters it has that the program writes.
    pub params: usize,
    /// The number of each one with a `by` among them, and the function.
    pub by: Vec<(usize, String)>,
}

/// What stands for a parameter in a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stands {
    /// The next argument that the call gives.
    Given,
    /// What the other arguments show, or the expected type.
    Follows,
    /// The function of its `by`. Among the first ones only where nothing else says it.
    By,
    /// `auto`.
    Proof,
}

/// The parameters of a declaration, as a call sees them (`docs/LANGUAGE.md` 3.7 and 5.14).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Params<'a> {
    pub count: usize,
    /// How many first ones follow from the others.
    pub first: usize,
    /// How many of the last ones are facts.
    pub facts: usize,
    /// Those with a `by`.
    pub by: &'a [(usize, String)],
}

impl Params<'_> {
    /// What stands for each parameter in a call with `given` arguments, or `None` when it cannot leave out as many as it does.
    /// `typed` says that the first argument is a type for a parameter that is one: then none of the first ones is left out.
    pub fn plan(self, given: usize, typed: bool) -> Option<Vec<Stands>> {
        let missing = self.count.checked_sub(given)?;
        let first = if typed { 0 } else { self.first };
        let is_by = |i: usize| self.by.iter().any(|(k, _)| *k == i);
        let left = |first: usize, by: bool, facts: usize| -> Vec<Stands> {
            // Those with a `by` are left out for that, and then as many facts as are missing yet, the last ones.
            let mut facts = facts;
            let mut out = vec![Stands::Given; self.count];
            for (i, s) in out.iter_mut().enumerate().rev() {
                if i < first {
                    *s = if is_by(i) { Stands::By } else { Stands::Follows };
                } else if by && is_by(i) {
                    *s = Stands::By;
                } else if facts > 0 {
                    *s = if is_by(i) { Stands::By } else { Stands::Proof };
                    facts -= 1;
                }
            }
            out
        };
        // What the arguments and the facts say goes first.
        if missing <= self.facts {
            return Some(left(0, false, missing));
        }
        if let Some(facts) = missing.checked_sub(first).filter(|n| first > 0 && *n <= self.facts) {
            return Some(left(first, false, facts));
        }
        let by = self.by.iter().filter(|(i, _)| *i >= first).count();
        let counted = self.by.iter().filter(|(i, _)| *i >= self.count - self.facts).count();
        let facts = missing.checked_sub(first + by)?;
        (by > 0 && facts + counted <= self.facts).then(|| left(first, true, facts))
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
        if !(known && globals.interface_function(&by.name).is_some() || function && globals.implied(&by.name, vis).all_follow()) {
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

/// The argument `e` of [`argument`] as the kernel gets it. `first`: it is among those that follow from the others, which the
/// kernel sees by its first argument.
pub(crate) fn left(e: Expr, first: bool) -> Expr {
    let span = e.span;
    let field = if first { LEFT_FIRST } else { LEFT };
    at(ExprKind::Field { scrut: Box::new(e), field: Ident { name: field.into(), span } }, span)
}

/// Whether what a program would write for an argument that is `by` the function `what` means something else where `local` tells the
/// names of variables: one can hide the function.
pub(crate) fn is_hidden(what: &str, local: impl Fn(&str) -> bool) -> bool {
    what.split('.').next().is_some_and(local)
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
            vow_core::Mult::Ghost => format!("ghost {name}"),
            _ => name.to_string(),
        })
        .collect();
    format!("fn({}) => {what}({})", list.join(", "), names.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;
    use Stands::{By, Follows, Given, Proof};

    fn plan(count: usize, (first, facts): (usize, usize), by: &[usize], given: usize, typed: bool) -> Option<Vec<Stands>> {
        let by: Vec<_> = by.iter().map(|i| (*i, String::new())).collect();
        Params { count, first, facts, by: &by }.plan(given, typed)
    }

    #[test]
    fn counting_decides_whether_an_instance_is_taken() {
        // `sort.vec(T, v, le)`: with a type in front, and without.
        assert_eq!(plan(3, (1, 0), &[2], 2, true), Some(vec![Given, Given, By]));
        assert_eq!(plan(3, (1, 0), &[2], 1, false), Some(vec![Follows, Given, By]));
        assert_eq!(plan(3, (1, 0), &[2], 1, true), None);
        assert_eq!(plan(3, (1, 0), &[2], 0, false), None);
        // The type `ordmap.Map(K, V, le)`.
        assert_eq!(plan(3, (0, 0), &[2], 2, true), Some(vec![Given, Given, By]));
        // `get_set(K, V, le, order, m, k, v, right, room)`, where `room` is a fact.
        let set = |given| plan(9, (3, 1), &[3], given, false);
        assert_eq!(set(4), Some(vec![Follows, Follows, Follows, By, Given, Given, Given, Given, Proof]));
        assert_eq!(set(5), Some(vec![Follows, Follows, Follows, Given, Given, Given, Given, Given, Proof]));
        // One among the first follows like the others there.
        assert_eq!(plan(4, (3, 0), &[2, 3], 0, false), Some(vec![Follows, Follows, By, By]));
        assert_eq!(plan(4, (3, 0), &[2, 3], 2, true), Some(vec![Given, Given, By, By]));
        assert_eq!(plan(3, (3, 0), &[2], 0, false), Some(vec![Follows, Follows, By]));
        // A fact with a `by` is one parameter, and is not left out twice.
        assert_eq!(plan(2, (0, 1), &[1], 0, false), None);
        assert_eq!(plan(2, (0, 1), &[1], 1, false), Some(vec![Given, By]));
        assert_eq!(plan(4, (0, 2), &[1, 3], 1, false), Some(vec![Given, By, Proof, By]));
        assert_eq!(plan(4, (0, 2), &[1, 3], 2, false), Some(vec![Given, Given, Proof, By]));
        assert_eq!(plan(4, (0, 2), &[1, 2], 1, false), Some(vec![Given, By, By, Proof]));
        assert_eq!(plan(4, (0, 2), &[1, 2], 0, false), None);
    }

    /// Every declaration of up to six parameters and every number of arguments: as many are given as the call has, what is left out
    /// may be, and a call that can leave something out does.
    #[test]
    fn every_order_of_parameters() {
        for count in 0..=6_usize {
            for bits in 0..1_usize << count {
                let by: Vec<usize> = (0..count).filter(|i| bits >> i & 1 == 1).collect();
                for (first, facts) in (0..=count).flat_map(|f| (0..=count - f).map(move |k| (f, k))) {
                    for (given, typed) in (0..=count + 1).flat_map(|g| [(g, false), (g, true)]) {
                        let what = format!("{count} {first} {facts} {by:?} {given} {typed}");
                        let first = if typed { 0 } else { first };
                        let behind: Vec<usize> = by.iter().copied().filter(|i| *i >= first).collect();
                        let plain = (count - facts..count).filter(|i| !by.contains(i)).count();
                        let missing = count.checked_sub(given);
                        let can = missing.is_some_and(|n| {
                            n <= facts || first > 0 && (first..=first + facts).contains(&n) || {
                                let least = first + behind.len();
                                !behind.is_empty() && (least..=least + plain).contains(&n)
                            }
                        });
                        let found = plan(count, (first, facts), &by, given, typed);
                        assert_eq!(found.is_some(), can, "{what}");
                        let Some(found) = found else { continue };
                        assert_eq!(found.len(), count, "{what}");
                        assert_eq!(found.iter().filter(|s| **s == Given).count(), given, "{what}: {found:?}");
                        for (i, s) in found.iter().enumerate() {
                            let right = match s {
                                Given => true,
                                Follows => i < first && !by.contains(&i),
                                By => by.contains(&i),
                                Proof => i >= count - facts && !by.contains(&i),
                            };
                            assert!(right, "{what}: {found:?}");
                        }
                    }
                }
            }
        }
    }
}
