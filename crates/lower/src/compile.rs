//! `compile fn lemma(x: T) -> Eq(R, f(x), g(x)) { .. }` (LANGUAGE.md 5.15): wherever a program calls `f`, it calls `g`.
//!
//! The kernel and the second checker have accepted the lemma, and that both functions take the same arguments in the same way. A sum that
//! does not fit stops a program where `g` computes it, not where `f` would. What only the whole program shows is found out here:
//!
//! - Two lemmas for one `f` do not say which to take.
//! - If `g` needs `f` while it runs, that call would be one of `g`, too, and the program might never end, although each of the two
//!   functions does. What stands only in types and proofs of `g` does not run, and may name `f`.
//! - Only the package that declares `f` can replace it. Otherwise a file that is imported for something else could change what a function
//!   of somebody else does.
//! - If no sum of `f` can end the program, none of `g` may. Both are taken as they are written, without any replacement, and that is enough for
//!   the whole program. Say that a call leads through replacements to a sum that can end it, and look at the last of them, of `f` by `g`.
//!   Behind it nothing is replaced, so `g` can end the program as it is written, and then so can `f`: the call also leads to such a sum with
//!   one replacement less, and in the end with none.

use std::collections::{HashMap, HashSet};

use vow_core::{Decl, Diag, FnDecl, FnKind, Mult, Name, Span, Term, TermRef};
use vow_kernel::Env;

use crate::codes::{E_COMPILE_ENDS, E_COMPILE_OTHERS, E_COMPILE_WHICH};
use crate::overflow::{overflowing, Form};
use crate::term::spine;
use crate::{mults_of, on_big_stack, Packages};

/// Which function is called instead of which.
#[derive(Default)]
pub(crate) struct Replaced(HashMap<Name, Name>);

impl Replaced {
    /// And what is wrong with the lemmas of the program. One that is wrong counts for nothing. `packages`: see [`crate::Given`].
    pub(crate) fn of(env: &Env, packages: Option<&Packages>) -> (Replaced, Vec<Diag>) {
        let lemmas: Vec<&FnDecl> = env.linked().into_iter().filter_map(|d| if let Decl::Fn(f) = d { Some(f) } else { None }).collect();
        let mut lemmas: Vec<(&FnDecl, Name, Name)> =
            lemmas.into_iter().filter(|f| f.compile).filter_map(|f| f.replaces().map(|(a, b)| (f, a, b))).collect();
        let (mut all, mut diags) = (Replaced::default(), Vec::new());
        lemmas.retain(|(f, from, to)| {
            let first = all.0.insert(from.clone(), to.clone());
            if let Some(first) = &first {
                let message = format!("`{from}` is replaced twice: with `{first}` and, by `{}`, with `{to}`", f.name);
                diags.push(Diag::new(E_COMPILE_WHICH, f.span, message).note("only one lemma about a function can say `compile`"));
            }
            first.is_none()
        });
        let mut ends = Ends { env, known: HashMap::new() };
        for (f, from, to) in &lemmas {
            if let Some(calls) = on_big_stack(|| ends.of(to).filter(|_| ends.of(from).is_none())) {
                let (why, note) = why_it_ends(env, packages, f, &calls);
                let message = format!("`{to}` can end the program where `{from}` cannot: {why}");
                diags.push(Diag::new(E_COMPILE_ENDS, f.span, message).note(note));
            }
            if on_big_stack(|| all.needs(env, to, from)) {
                let message =
                    format!("`{to}` calls `{from}` while it runs, itself or through others, and programs are to call `{to}` there");
                let note = "such a program might never end; let the second function do without the first, but for its types and proofs";
                diags.push(Diag::new(E_COMPILE_WHICH, f.span, message).note(note));
            }
        }
        if !diags.is_empty() {
            all.0.clear();
        }
        (all, diags)
    }

    /// The function that is called where `name` is written.
    pub(crate) fn get<'a>(&'a self, name: &'a Name) -> &'a Name {
        let mut at = name;
        // Each goes on to one that has not been before, or the lemmas are refused.
        for _ in 0..self.0.len() {
            match self.0.get(at) {
                Some(next) => at = next,
                None => break,
            }
        }
        at
    }

    /// Whether a call of `start` can lead to one of `name`, with the replacements that are not of `name`.
    fn needs(&self, env: &Env, start: &Name, name: &Name) -> bool {
        let mut seen: HashSet<Name> = HashSet::new();
        let mut todo = vec![start.clone()];
        while let Some(f) = todo.pop() {
            if f == *name {
                return true;
            }
            if !seen.insert(f.clone()) {
                continue;
            }
            if let Some(to) = self.0.get(&f) {
                todo.push(to.clone());
            } else if let Some(Decl::Fn(d)) = env.decl(&f) {
                runs(env, &d.body, &mut Vec::new(), &mut |n| todo.push(n.clone()));
            }
        }
        false
    }
}

/// What one `compile fn` of a program says, for a reader of the program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Replacement {
    /// The package with the function and the lemma: `""` for the files of a program that is no package, `None` for the library.
    pub package: Option<String>,
    /// The function that the program names.
    pub function: Name,
    /// The one that runs: of a row of lemmas the last.
    pub by: Name,
    /// The one about `function`.
    pub lemma: Name,
    pub at: Span,
}

/// Every `compile fn` of a program without errors, by package and function.
pub fn replacements(env: &Env, packages: &Packages) -> Vec<Replacement> {
    let one = |d: &Decl| {
        let Decl::Fn(f) = d else { return None };
        let (function, by) = f.replaces().filter(|_| f.compile)?;
        Some(Replacement { package: packages.get(&f.span.file).cloned(), function, by, lemma: f.name.clone(), at: f.span })
    };
    let mut all: Vec<Replacement> = env.linked().into_iter().filter_map(one).collect();
    let next = Replaced(all.iter().map(|r| (r.function.clone(), r.by.clone())).collect());
    all.iter_mut().for_each(|r| r.by = next.get(&r.function).clone());
    all.sort_by(|a, b| (&a.package, &*a.function).cmp(&(&b.package, &*b.function)));
    all
}

/// What is wrong with the lemmas because of who declares what. `packages`: see [`crate::Given`].
pub(crate) fn others(env: &Env, packages: &Packages) -> Vec<Diag> {
    let lemmas = env.linked().into_iter().filter_map(|d| if let Decl::Fn(f) = d { Some(f) } else { None }).filter(|f| f.compile);
    let mut diags = Vec::new();
    for f in lemmas {
        let Some((from, to)) = f.replaces() else { continue };
        let Some(d) = env.decl(&from) else { continue };
        let (own, its) = (packages.get(&f.span.file), packages.get(&d.span().file));
        if own == its {
            continue;
        }
        let whose = match its.map(|p| &**p) {
            None => "the library".to_string(),
            Some("") => "the program".to_string(),
            Some(p) => format!("package `{p}`"),
        };
        let message = format!("`{}` replaces `{from}`, which belongs to {whose}", f.name);
        let note = format!("only a `compile fn` in the package that declares a function can replace it; call `{to}` where it is to run");
        diags.push(Diag::new(E_COMPILE_OTHERS, f.span, message).note(note));
    }
    diags
}

/// What the sum is that the second function of the lemma `f` reaches through `calls`, and what its author can do about it. What another
/// package or the library declares is not theirs to change, so for that it is the place where they call it.
fn why_it_ends(env: &Env, packages: Option<&Packages>, f: &FnDecl, calls: &[Name]) -> (String, String) {
    let is_own = |name: &Name| packages.is_none_or(|p| env.decl(name).is_some_and(|d| p.get(&d.span().file) == p.get(&f.span.file)));
    let (Some(to), Some(at)) = (calls.first(), calls.last()) else { return Default::default() };
    if is_own(at) {
        let without = if at == to { "" } else { ", or do without it" };
        return (
            format!("a sum of `{at}` may not fit into an `i64`"),
            format!(
                "write `+%`, `-%` or `*%` in `{at}`, which wrap around as the proof has it, or prove that its sums, differences and \
                 products fit{without}"
            ),
        );
    }
    let last = calls.iter().rposition(is_own);
    let (Some(own), Some(called)) = (last.map(|i| &calls[i]), last.map_or(calls.first(), |i| calls.get(i + 1))) else {
        return (
            format!("a result of `{at}` may not fit"),
            format!("`{to}` is not of this package; prove the lemma for a function that cannot end the program"),
        );
    };
    let operators = [("std.Add.add", "+", "sum"), ("std.Sub.sub", "-", "difference"), ("std.Mul.mul", "*", "product")];
    for (member, op, word) in operators {
        if let Some(of) = called.strip_suffix(member).and_then(|of| of.strip_suffix('.')).filter(|of| ["u64", "i128"].contains(of)) {
            return (
                format!("a {word} in `{own}` may not fit into {} `{of}`", if of == "u64" { "a" } else { "an" }),
                format!(
                    "write `{op}%` in `{own}`, which wraps around as the proof has it; a function with a type parameter, `where T: {}`, that is \
                     called there with `{of}` uses `{op}`, so do without one",
                    member.rsplit_once('.').map_or(member, |m| m.0)
                ),
            );
        }
    }
    (format!("`{own}` calls `{called}`, which ends it where a result does not fit"), format!("do without `{called}` in `{own}`"))
}

/// Which functions can end the program because a sum does not fit.
struct Ends<'a> {
    env: &'a Env,
    known: HashMap<Name, Option<Vec<Name>>>,
}

impl Ends<'_> {
    /// The calls from `start` to a function with a sum that nobody proved to fit, if running `start` as it is written can lead to one. A
    /// function that is given to `start` belongs to who gives it. An instance that `start` hands on counts with all of its functions.
    fn of(&mut self, start: &Name) -> Option<Vec<Name>> {
        if let Some(known) = self.known.get(start) {
            return known.clone();
        }
        // Each with the one that calls it.
        let mut seen: HashMap<Name, Option<Name>> = HashMap::new();
        let (mut todo, mut at) = (vec![(start.clone(), None)], None);
        while let (Some((f, by)), None) = (todo.pop(), &at) {
            if seen.contains_key(&f) {
                continue;
            }
            let Some(Decl::Fn(d)) = self.env.decl(&f) else { continue };
            seen.insert(f.clone(), by);
            runs(self.env, &d.body, &mut Vec::new(), &mut |n| match overflowing(n) {
                Some(Form::OrStop(_)) => at = Some(f.clone()),
                _ => todo.push((n.clone(), Some(f.clone()))),
            });
        }
        let calls = at.map(|at| {
            let mut calls: Vec<Name> = std::iter::successors(Some(at), |f| seen.get(f).cloned().flatten()).collect();
            calls.reverse();
            calls
        });
        self.known.insert(start.clone(), calls.clone());
        calls
    }
}

/// Whether `name` is a proof when it is called.
fn proves(env: &Env, name: &str) -> bool {
    env.is_derived(name) || matches!(env.decl(name), Some(Decl::Fn(f)) if f.kind == FnKind::Total && matches!(*f.ret, Term::Eq { .. }))
}

/// Calls `found` with each function that `t` names where it runs. `loops`: of each loop around it, how its variables are used.
fn runs(env: &Env, t: &TermRef, loops: &mut Vec<Vec<Mult>>, found: &mut dyn FnMut(&Name)) {
    match &**t {
        Term::Global { name, .. } => {
            if !proves(env, name) {
                found(name);
            }
        }
        Term::App { .. } => {
            let (head, args) = spine(t);
            let mults = match &**head {
                Term::Global { name, .. } if proves(env, name) => return,
                Term::Global { name, .. } => mults_of(env, name).unwrap_or_default(),
                _ => Vec::new(),
            };
            runs(env, head, loops, found);
            for (i, a) in args.iter().enumerate() {
                if mults.get(i) != Some(&Mult::Ghost) {
                    runs(env, a, loops, found);
                }
            }
        }
        Term::Lam { body, .. } => runs(env, body, loops, found),
        Term::Let { mult, val, body, .. } => {
            if *mult != Mult::Ghost {
                runs(env, val, loops, found);
            }
            runs(env, body, loops, found);
        }
        Term::Match { scrut, arms, .. } => {
            runs(env, scrut, loops, found);
            arms.iter().for_each(|a| runs(env, &a.body, loops, found));
        }
        Term::Loop { vars, body, .. } => {
            vars.iter().filter(|v| v.mult != Mult::Ghost).for_each(|v| runs(env, &v.init, loops, found));
            loops.push(vars.iter().map(|v| v.mult).collect());
            runs(env, body, loops, found);
            loops.pop();
        }
        Term::Continue { args, .. } => {
            let mults = loops.last().cloned().unwrap_or_default();
            let runtime = args.iter().enumerate().filter(|(i, _)| mults.get(*i) != Some(&Mult::Ghost));
            runtime.for_each(|(_, a)| runs(env, a, loops, found));
        }
        Term::Break { value, .. } => runs(env, value, loops, found),
        Term::Field { scrut, .. } => runs(env, scrut, loops, found),
        Term::ByType { args, .. } => args.iter().for_each(|a| runs(env, a, loops, found)),
        Term::EqElim { base, .. } => runs(env, base, loops, found),
        // Types, proofs and constants.
        Term::Pi { .. } | Term::Eq { .. } | Term::Refl { .. } | Term::Type { .. } | Term::Own { .. } | Term::Auto { .. } => {}
        Term::Var { .. } | Term::Int { .. } | Term::Hole { .. } | Term::LeftOut { .. } | Term::Str { .. } | Term::Float { .. } => {}
    }
}
