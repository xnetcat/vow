//! Syntactic checks: structural recursion (section 6.5) and strict positivity (section 5.3).
//! Both are conservative: when unsure they reject.

use std::rc::Rc;

use vow_core::{DataDecl, Term};

use crate::term_util::{arm_binds, for_children, mentions_global, spine, walk};

/// For a `fn` named `name` with `nparams` parameters, returns `Ok(None)` when `body` does
/// not mention `name`, `Ok(Some(i))` when every mention is a call that is at least fully
/// applied and whose `i`th argument is a variable bound by a match arm on parameter `i`
/// (or on a variable already known to be smaller), and `Err` otherwise.
pub(crate) fn find_rec_arg(name: &str, nparams: usize, body: &Term) -> Result<Option<usize>, ()> {
    if !mentions_global(body, name) {
        return Ok(None);
    }
    for p in 0..nparams {
        let mut smaller = Vec::new();
        if decreasing(name, nparams, p, body, nparams, &mut smaller) {
            return Ok(Some(p));
        }
    }
    Err(())
}

/// Not the name of a function: [`decreasing`] looks at a loop.
const LOOP: &str = "";

/// Whether every `continue` of a loop with `vars` variables and this body replaces one and the same of them by a variable that a match arm
/// on it bound, or on one that is already known to be smaller. The rule is that for a function with the loop's variables as its parameters.
pub(crate) fn takes_apart(vars: usize, body: &Term) -> bool {
    (0..vars).any(|p| decreasing(LOOP, vars, p, body, vars, &mut Vec::new()))
}

/// `depth` is the number of variables in scope (parameters are levels `0..nparams`).
/// `smaller` holds the levels of the variables structurally smaller than parameter `p`.
fn decreasing(f: &str, n: usize, p: usize, t: &Term, depth: usize, smaller: &mut Vec<usize>) -> bool {
    let go = |t: &Term, depth: usize, smaller: &mut Vec<usize>| decreasing(f, n, p, t, depth, smaller);
    let is_smaller = |t: &Term, smaller: &[usize]| match t {
        Term::Var { idx, .. } => {
            let i = *idx as usize;
            i < depth && smaller.contains(&(depth - 1 - i))
        }
        _ => false,
    };
    match t {
        Term::Var { .. }
        | Term::Type { .. }
        | Term::Int { .. }
        | Term::Hole { .. }
        | Term::LeftOut { .. }
        | Term::Own { .. }
        | Term::Str { .. }
        | Term::Auto { .. }
        | Term::Float { .. } => true,
        // A `continue` in there is one of that loop.
        Term::Loop { .. } if f == LOOP => true,
        Term::Loop { vars, ret, ends, body, .. } => {
            vars.iter().enumerate().all(|(i, v)| go(&v.ty, depth + i, smaller) && go(&v.init, depth, smaller))
                && go(ret, depth, smaller)
                && ends.measure().is_none_or(|m| go(m, depth + vars.len(), smaller))
                && go(body, depth + vars.len(), smaller)
        }
        Term::Continue { args, .. } if f == LOOP => args.get(p).is_some_and(|a| is_smaller(a, smaller)),
        Term::Continue { args, .. } => args.iter().all(|a| go(a, depth, smaller)),
        Term::Break { value, .. } => go(value, depth, smaller),
        Term::Field { scrut, .. } => go(scrut, depth, smaller),
        Term::ByType { args, .. } => args.iter().all(|a| go(a, depth, smaller)),
        Term::Global { name, .. } => &**name != f,
        Term::App { .. } => {
            let (head, args) = spine(t);
            if let Term::Global { name, .. } = head {
                if &**name == f {
                    if args.len() < n {
                        return false;
                    }
                    return is_smaller(args[p].0, smaller) && args.iter().all(|(a, _)| go(a, depth, smaller));
                }
            }
            go(head, depth, smaller) && args.iter().all(|(a, _)| go(a, depth, smaller))
        }
        Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => go(dom, depth, smaller) && go(body, depth + 1, smaller),
        Term::Let { ty, val, body, .. } => {
            ty.as_ref().is_none_or(|ty| go(ty, depth, smaller)) && go(val, depth, smaller) && go(body, depth + 1, smaller)
        }
        Term::Eq { ty, lhs, rhs, .. } => go(ty, depth, smaller) && go(lhs, depth, smaller) && go(rhs, depth, smaller),
        Term::Refl { ty, val, .. } => go(ty, depth, smaller) && go(val, depth, smaller),
        Term::EqElim { ty, lhs, rhs, motive, proof, base, .. } => [ty, lhs, rhs, motive, proof, base].iter().all(|x| go(x, depth, smaller)),
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, .. } => {
            if !go(scrut, depth, smaller)
                || !scrut_ty.as_ref().is_none_or(|s| go(s, depth, smaller))
                || !motive.as_ref().is_none_or(|m| go(&m.body, depth + 1, smaller))
            {
                return false;
            }
            let shrinks = match &**scrut {
                Term::Var { idx, .. } => {
                    let i = *idx as usize;
                    i < depth && {
                        let l = depth - 1 - i;
                        l == p || smaller.contains(&l)
                    }
                }
                _ => false,
            };
            arms.iter().all(|a| {
                let saved = smaller.len();
                if shrinks {
                    // The fields, not the equation binder, are smaller.
                    smaller.extend(depth..depth + a.binders.len());
                }
                let ok = go(&a.body, depth + arm_binds(a, eq_name.is_some()), smaller);
                smaller.truncate(saved);
                ok
            })
        }
    }
}

/// What a global type means for positivity.
pub(crate) enum Former {
    /// `vec.Vec` and `arc.Arc`: a vector of `X` is a finite sequence of values of `X`, and a handle one of a single value, so it has no use of
    /// `X` to the left of an arrow (docs/LIBRARY.md, section 1).
    Vector,
    /// One of `vow_core::builtins::HANDLES`: the same set whatever its arguments are, so
    /// nothing occurs in them (docs/LANGUAGE.md 5.3).
    Handle,
    /// A data type declared before, and which of its parameters it carries ([`carried`]).
    Data(Rc<[bool]>),
    Other,
}

/// What is looked for in the types of the fields of a data type.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Target {
    /// The data type itself.
    Itself,
    /// Its parameter of this number.
    Param(usize),
}

/// How a [`Target`] occurs in a type.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Found {
    Nowhere,
    /// Only where more values of it give more values of the type, each made of finitely many.
    Positively,
    Elsewhere,
}

/// The fields of the data type `data` with `nparams` parameters.
pub(crate) struct Fields<'a> {
    pub data: &'a str,
    pub nparams: usize,
    pub former: &'a dyn Fn(&str) -> Former,
}

impl Fields<'_> {
    /// Whether the data type may occur as it does in `t`, the type of its field after `before`
    /// others: as the whole type, applied to its own parameters in order, or as the element of a
    /// vector or as an argument for a parameter that another data type carries, each of a type
    /// that is such a type again.
    ///
    /// Why that is sound. Read types as sets. Such a field is an expression made of constants,
    /// the set `X` that is being defined, tuples, tagged unions, finite sequences and least
    /// fixed points of such expressions (a data type `E` in the parameters it carries). Each of
    /// these is monotone in `X`, and a value of the result contains finitely many values of `X`.
    /// So the union of the finite stages is the least fixed point: the type exists, and all
    /// that a value contains is of a lower stage, which is what structural recursion needs.
    pub fn positive(&self, t: &Term, before: usize) -> bool {
        self.find(t, before, Target::Itself) != Found::Elsewhere
    }

    fn find(&self, t: &Term, before: usize, target: Target) -> Found {
        let param = |t: &Term, j: usize| matches!(t, Term::Var { idx, .. } if *idx as usize == before + self.nparams - 1 - j);
        let (head, args) = spine(t);
        let Term::Global { name, .. } = head else {
            return match target {
                Target::Param(j) if param(t, j) => Found::Positively,
                _ if self.occurs(t, before, target) => Found::Elsewhere,
                _ => Found::Nowhere,
            };
        };
        if **name == *self.data {
            // With `X` for the type itself, its own parameters occur in the other fields only.
            let itself = args.len() == self.nparams && args.iter().enumerate().all(|(j, (a, _))| param(a, j));
            return if itself { Found::Positively } else { Found::Elsewhere };
        }
        let carried = match (self.former)(name) {
            Former::Handle => return Found::Nowhere,
            Former::Vector => Rc::new([true]),
            Former::Data(carried) => carried,
            Former::Other => Rc::new([]),
        };
        let mut found = Found::Nowhere;
        for (i, (a, _)) in args.iter().enumerate() {
            match self.find(a, before, target) {
                Found::Nowhere => {}
                Found::Positively if args.len() == carried.len() && carried[i] => found = Found::Positively,
                _ => return Found::Elsewhere,
            }
        }
        found
    }

    /// Whether `target` occurs in `t`. The arguments of a [`Former::Handle`] do not count for
    /// the type itself; for a parameter they do, which refuses more.
    fn occurs(&self, t: &Term, before: usize, target: Target) -> bool {
        match target {
            Target::Itself => {
                if let Term::App { .. } = t {
                    if matches!(spine(t).0, Term::Global { name, .. } if **name != *self.data && matches!((self.former)(name), Former::Handle))
                    {
                        return false;
                    }
                }
                let mut found = matches!(t, Term::Global { name, .. } if **name == *self.data);
                for_children(t, &mut |c| found = found || self.occurs(c, before, target));
                found
            }
            Target::Param(j) => mentions_var(t, before + self.nparams - 1 - j),
        }
    }
}

/// Which parameters the data type `d` carries: those that are types and occur in its fields only
/// as [`Fields::positive`] says for the type itself, or as that type. In such a parameter `d`
/// is monotone, and a value of `d` contains finitely many values of the argument.
///
/// Nothing else may depend on a value of the parameter: a later parameter whose type mentions
/// it, as in `D(A: Type, a: A)`, already means that it is not carried.
pub(crate) fn carried(d: &DataDecl, former: &dyn Fn(&str) -> Former) -> Rc<[bool]> {
    let fields = Fields { data: &d.name, nparams: d.params.len(), former };
    let carries = |j: usize| {
        matches!(&*d.params[j].ty, Term::Type { .. } | Term::Own { .. })
            && !d.params[j + 1..].iter().enumerate().any(|(k, p)| mentions_var(&p.ty, k))
            && d.ctors.iter().all(|c| c.fields.iter().enumerate().all(|(i, f)| fields.find(&f.ty, i, Target::Param(j)) != Found::Elsewhere))
    };
    (0..d.params.len()).map(carries).collect()
}

/// Whether the variable of index `idx` occurs in `t`.
fn mentions_var(t: &Term, idx: usize) -> bool {
    let mut found = false;
    walk(t, 0, &mut |n, depth| found |= matches!(n, Term::Var { idx: i, .. } if *i as usize == idx + depth as usize));
    found
}
