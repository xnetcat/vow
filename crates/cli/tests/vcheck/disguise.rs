//! Types written in another way that means the same: as a lambda that is applied, as the name of a `fn` that gives the type, and as one whose own type
//! has to be computed. A rule that reads a type without computing it may not take such a one for something it knows.

use super::*;

/// How a type is hidden.
pub const WAYS: [&str; 3] = ["applied", "alias", "computed"];

/// A type at a place of a declaration, with the types of the variables around it, the innermost last. `None`: a type that is not written down.
type Around = Vec<Option<TermRef>>;

/// For each of [`children`] the variables that it has in front of those of `t`, and whether it is a type. `None`: a place to leave alone.
fn places(t: &Term) -> Vec<Option<(Around, bool)>> {
    let (here, a_type) = (|| Some((vec![], false)), || Some((vec![], true)));
    match t {
        Term::Pi { dom, .. } => vec![a_type(), Some((vec![Some(dom.clone())], true))],
        Term::Lam { dom, .. } => vec![a_type(), Some((vec![Some(dom.clone())], false))],
        Term::Let { ty, .. } => ty.iter().map(|_| a_type()).chain([here(), Some((vec![ty.clone()], false))]).collect(),
        Term::App { arg, .. } => vec![here(), if matches!(**arg, Term::Pi { .. }) { a_type() } else { here() }],
        Term::Eq { .. } => vec![a_type(), here(), here()],
        Term::EqElim { .. } => vec![a_type(), here(), here(), here(), here(), here()],
        Term::Match { scrut_ty, motive, arms, eq_name, .. } => {
            let mut v = vec![here()];
            // What a `match` says of the type of its value is a data type with its arguments, and nothing that gives one.
            v.extend(scrut_ty.iter().map(|_| here()));
            v.extend(motive.iter().map(|_| Some((vec![scrut_ty.clone()], true))));
            v.extend(arms.iter().map(|a| Some((vec![None; a.binders.len() + usize::from(eq_name.is_some())], false))));
            v
        }
        Term::Loop { vars, ends, .. } => {
            let front = |n: usize| -> Around { vars[..n].iter().map(|v| Some(v.ty.clone())).collect() };
            let mut v: Vec<_> = (0..vars.len()).flat_map(|i| [Some((front(i), true)), here()]).collect();
            v.push(a_type());
            v.extend(ends.measure().map(|_| Some((front(vars.len()), false))));
            v.push(Some((front(vars.len()), false)));
            v
        }
        _ => children(t).iter().map(|_| here()).collect(),
    }
}

/// `t` with each variable from outside of it changed by `f`.
fn with_vars(t: &TermRef, depth: u32, f: &mut dyn FnMut(u32) -> u32) -> Option<TermRef> {
    if let Term::Var { idx, .. } = **t {
        return Some(if idx < depth { t.clone() } else { var(f(idx - depth) + depth) });
    }
    let parts: Option<Vec<TermRef>> = children(t)
        .iter()
        .zip(places(t))
        .map(|(c, p)| {
            let (front, _) = p?;
            with_vars(c, depth + u32::try_from(front.len()).expect("few"), f)
        })
        .collect();
    let parts = parts?;
    Some(if parts.is_empty() { t.clone() } else { with_children(t, parts) })
}

/// The variables that `t` has from outside of it, with those in their types: how far out each stands.
fn needs(t: &TermRef, around: &Around) -> Option<BTreeSet<usize>> {
    let (mut all, mut left) = (BTreeSet::new(), Vec::new());
    with_vars(t, 0, &mut |i| {
        left.push(i as usize);
        i
    })?;
    while let Some(i) = left.pop() {
        if all.insert(i) {
            let of = around.get(around.len().checked_sub(i + 1)?)?.clone()?;
            with_vars(&of, 0, &mut |j| {
                left.push(i + 1 + j as usize);
                j
            })?;
        }
    }
    Some(all)
}

/// The parameters for the variables `need`, the outermost first, and what `t` is where only these are. `t` stands `at` variables further out.
fn closed(t: &TermRef, need: &[usize], at: usize) -> Option<TermRef> {
    with_vars(t, 0, &mut |i| {
        let n = need.iter().position(|k| *k == i as usize + at).expect("it is needed");
        u32::try_from(need.len() - 1 - n).expect("few")
    })
}

/// `t`, a type with these variables around it, hidden in this way, and the declarations that it needs, for the first of some types that `takes` finds
/// right.
fn hidden(t: &TermRef, around: &Around, way: &str, name: &str, takes: &mut dyn FnMut(&Decl) -> bool) -> Option<(Vec<Decl>, TermRef)> {
    if way == "applied" {
        let body = with_vars(t, 0, &mut |i| i + 1)?;
        return Some((vec![], app(lam(Mult::Many, gl("i64"), body), &[int(0)])));
    }
    let need: Vec<usize> = needs(t, around)?.into_iter().rev().collect();
    let mut params = Vec::new();
    for (k, i) in need.iter().enumerate() {
        let ty = closed(around[around.len() - 1 - i].as_ref()?, &need[..k], i + 1)?;
        params.push(Param { name: format!("x{k}").into(), ..param(Mult::Ghost, ty) });
    }
    let body = closed(t, &need, 0)?;
    for (n, sort) in [ty(0), mk(Term::Own { span: Span::NONE }), ty(1)].into_iter().enumerate() {
        let mut made = Vec::new();
        let ret = if way == "computed" {
            let kind = function(&format!("{name}.kind{n}"), vec![], ty(if n == 2 { 2 } else { 1 }), sort);
            if !takes(&kind) {
                continue;
            }
            made.push(kind);
            gl(&format!("{name}.kind{n}"))
        } else {
            sort
        };
        let alias = function(name, params.clone(), ret, body.clone());
        if takes(&alias) {
            made.push(alias);
            let args: Vec<TermRef> = need.iter().map(|i| var(u32::try_from(*i).expect("few"))).collect();
            return Some((made, app(gl(name), &args)));
        }
    }
    None
}

/// Calls `f` for each type in `t`, and puts there what it gives.
fn each_type(t: &TermRef, around: &mut Around, is_type: bool, f: &mut dyn FnMut(&TermRef, &Around) -> Option<TermRef>) -> TermRef {
    // `proc(a)` is what the kernel makes of `proc(..) -> a`, and no type that a program can name.
    let of_a_proc = matches!(&**t, Term::App { fun, .. } if matches!(&**fun, Term::Global { name, .. } if &**name == "proc"));
    if is_type && !of_a_proc {
        if let Some(new) = f(t, around) {
            return new;
        }
    }
    let (parts, n) = (children(t), around.len());
    if parts.is_empty() {
        return t.clone();
    }
    let new = parts
        .iter()
        .zip(places(t))
        .map(|(c, p)| {
            let Some((front, is_type)) = p else { return c.clone() };
            around.extend(front);
            let c = each_type(c, around, is_type, f);
            around.truncate(n);
            c
        })
        .collect();
    with_children(t, new)
}

/// How many types a function has that can be hidden.
pub fn types_in(d: &Decl) -> usize {
    let mut n = 0;
    in_function(d, &mut |_, _| {
        n += 1;
        None
    });
    n
}

/// The same for the types of a function: of its parameters, of its result and in its body.
fn in_function(d: &Decl, f: &mut dyn FnMut(&TermRef, &Around) -> Option<TermRef>) -> Option<Decl> {
    let Decl::Fn(x) = d else { return None };
    let (mut x, mut around) = (x.clone(), Around::new());
    for p in &mut x.params {
        let was = p.ty.clone();
        p.ty = each_type(&was, &mut around, true, f);
        around.push(Some(was));
    }
    x.ret = each_type(&x.ret, &mut around, true, f);
    x.body = each_type(&x.body, &mut around, false, f);
    Some(Decl::Fn(x))
}

/// The function `d` with its type number `n` hidden in this way, and what it needs. `name` is free.
pub fn disguised(d: &Decl, n: usize, way: &str, name: &str, takes: &mut dyn FnMut(&Decl) -> bool) -> Option<(Vec<Decl>, Decl)> {
    let (mut i, mut made) = (0, None);
    let new = in_function(d, &mut |t, around| {
        i += 1;
        if i != n + 1 {
            return None;
        }
        let (decls, t) = hidden(t, around, way, name, takes)?;
        made = Some(decls);
        Some(t)
    })?;
    Some((made?, new))
}
