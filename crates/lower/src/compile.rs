//! `compile fn lemma(x: T) -> Eq(R, f(x), g(x)) { .. }` (LANGUAGE.md 5.15): wherever a program calls `f`, it calls `g`.
//!
//! The kernel and the second checker have accepted the lemma, and that both functions take the same arguments in the same way. A sum that
//! does not fit stops a program where `g` computes it, not where `f` would. What only the whole program shows is found out here:
//!
//! - Two lemmas for one `f` do not say which to take.
//! - If `g` needs `f` while it runs, that call would be one of `g`, too, and the program might never end, although each of the two
//!   functions does. What stands only in types and proofs of `g` does not run, and may name `f`.

use std::collections::{HashMap, HashSet};

use vow_core::{Decl, Diag, FnDecl, FnKind, Mult, Name, Term, TermRef};
use vow_kernel::Env;

use crate::codes::E_COMPILE_WHICH;
use crate::term::spine;
use crate::{mults_of, on_big_stack};

/// Which function is called instead of which.
#[derive(Default)]
pub(crate) struct Replaced(HashMap<Name, Name>);

impl Replaced {
    /// And what is wrong with the lemmas of the program. One that is wrong counts for nothing.
    pub(crate) fn of(env: &Env) -> (Replaced, Vec<Diag>) {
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
        for (f, from, to) in &lemmas {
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
