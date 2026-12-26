//! Changes to parsed function bodies that ownership has an opinion about.

use std::rc::Rc;

use vow_core::{Arm, FnDecl, LoopVar, Motive, Mult, Run, Span, Term, TermRef};

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    pub fn below(&mut self, n: usize) -> usize {
        ((self.next() >> 16) % n.max(1) as u64) as usize
    }
}

fn mk(t: Term) -> TermRef {
    Rc::new(t)
}

fn var(idx: u32) -> TermRef {
    mk(Term::Var { idx, span: Span::NONE })
}

/// `t` with `f` applied to each subterm, which is given with the number of variables that `t` binds in it and
/// with whether it runs. (Arguments for ghost parameters are not known here and count as running.)
fn map(t: &TermRef, f: &mut dyn FnMut(&TermRef, u32, bool) -> TermRef) -> TermRef {
    let n = |x: usize| x as u32;
    mk(match &**t {
        Term::Pi { mult, name, dom, cod, span } => {
            Term::Pi { mult: *mult, name: name.clone(), dom: f(dom, 0, false), cod: f(cod, 1, false), span: *span }
        }
        Term::Lam { mult, name, dom, body, span } => {
            Term::Lam { mult: *mult, name: name.clone(), dom: f(dom, 0, false), body: f(body, 1, true), span: *span }
        }
        Term::App { fun, arg, span } => Term::App { fun: f(fun, 0, true), arg: f(arg, 0, true), span: *span },
        Term::Let { mult, name, ty, val, body, span, run } => Term::Let {
            mult: *mult,
            name: name.clone(),
            ty: ty.as_ref().map(|t| f(t, 0, false)),
            val: f(val, 0, *mult != Mult::Ghost),
            body: f(body, 1, true),
            span: *span,
            run: *run,
        },
        Term::Eq { ty, lhs, rhs, span } => Term::Eq { ty: f(ty, 0, false), lhs: f(lhs, 0, false), rhs: f(rhs, 0, false), span: *span },
        Term::Refl { ty, val, span } => Term::Refl { ty: f(ty, 0, false), val: f(val, 0, false), span: *span },
        Term::EqElim { ty, lhs, rhs, motive, proof, base, span } => Term::EqElim {
            ty: f(ty, 0, false),
            lhs: f(lhs, 0, false),
            rhs: f(rhs, 0, false),
            motive: f(motive, 0, false),
            proof: f(proof, 0, false),
            base: f(base, 0, true),
            span: *span,
        },
        Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } => Term::Match {
            scrut: f(scrut, 0, true),
            scrut_ty: scrut_ty.as_ref().map(|t| f(t, 0, false)),
            eq_name: eq_name.clone(),
            motive: motive.as_ref().map(|m| Motive { name: m.name.clone(), body: f(&m.body, 1, false) }),
            arms: arms
                .iter()
                .map(|a| Arm { body: f(&a.body, n(a.binders.len() + usize::from(eq_name.is_some())), true), ..a.clone() })
                .collect(),
            borrow: *borrow,
            span: *span,
        },
        Term::Loop { vars, ret, ends, body, span } => Term::Loop {
            vars: vars
                .iter()
                .enumerate()
                .map(|(i, v)| LoopVar { ty: f(&v.ty, n(i), false), init: f(&v.init, 0, v.mult != Mult::Ghost), ..v.clone() })
                .collect(),
            ret: f(ret, 0, false),
            ends: ends.map(|m| f(m, n(vars.len()), false)),
            body: f(body, n(vars.len()), true),
            span: *span,
        },
        Term::Continue { args, span } => Term::Continue { args: args.iter().map(|a| f(a, 0, true)).collect(), span: *span },
        Term::Break { value, span } => Term::Break { value: f(value, 0, true), span: *span },
        Term::Field { scrut, field, span } => Term::Field { scrut: f(scrut, 0, true), field: field.clone(), span: *span },
        Term::ByType { form, args: [a, b], span } => Term::ByType { form: *form, args: [f(a, 0, true), f(b, 0, true)], span: *span },
        _ => return t.clone(),
    })
}

/// `t` with every variable of index `c` or more replaced by what `f` says of its index, less `c`.
fn vars(t: &TermRef, c: u32, f: &dyn Fn(u32) -> u32) -> TermRef {
    match &**t {
        Term::Var { idx, span } if *idx >= c => mk(Term::Var { idx: c + f(*idx - c), span: *span }),
        _ => map(t, &mut |x, b, _| vars(x, c + b, f)),
    }
}

fn shift(t: &TermRef, by: u32) -> TermRef {
    vars(t, 0, &|i| i + by)
}

/// `t` out of the scope of its innermost `n` variables, if it mentions none of them.
fn unshift(t: &TermRef, n: u32) -> Option<TermRef> {
    let used = std::cell::Cell::new(false);
    let out = vars(t, 0, &|i| {
        used.set(used.get() || i < n);
        i.saturating_sub(n)
    });
    (!used.get()).then_some(out)
}

/// Calls `f` with each subterm that runs and the number of variables around it.
fn walk(t: &TermRef, depth: u32, f: &mut dyn FnMut(&TermRef, u32)) {
    f(t, depth);
    map(t, &mut |x, b, runs| {
        if runs {
            walk(x, depth + b, f);
        }
        x.clone()
    });
}

/// `t` with the subterm that runs and is number `n` in the order of [`walk`] replaced.
fn replace(t: &TermRef, depth: u32, n: &mut usize, f: &mut dyn FnMut(&TermRef, u32) -> Option<TermRef>) -> Option<TermRef> {
    if *n == 0 {
        *n = usize::MAX;
        return f(t, depth);
    }
    *n -= 1;
    let mut failed = false;
    let mut found = false;
    let out = map(t, &mut |x, b, runs| {
        if !runs || found || *n == usize::MAX {
            return x.clone();
        }
        let r = replace(x, depth + b, n, f);
        if *n == usize::MAX {
            found = true;
            failed = r.is_none();
        }
        r.unwrap_or_else(|| x.clone())
    });
    (!failed).then_some(out)
}

fn at_random(
    rng: &mut Rng,
    body: &TermRef,
    params: u32,
    want: &dyn Fn(&Term) -> bool,
    f: &mut dyn FnMut(&mut Rng, &TermRef, u32) -> Option<TermRef>,
) -> Option<TermRef> {
    let (mut all, mut places) = (0, Vec::new());
    walk(body, params, &mut |t, _| {
        if want(t) {
            places.push(all);
        }
        all += 1;
    });
    if places.is_empty() {
        return None;
    }
    let mut n = places[rng.below(places.len())];
    replace(body, params, &mut n, &mut |t, d| f(rng, t, d))
}

fn statement(val: TermRef, body: TermRef, run: Run) -> TermRef {
    mk(Term::Let { mult: Mult::Many, name: "_".into(), ty: None, val, body, span: Span::NONE, run })
}

fn is_statement(t: &Term) -> bool {
    matches!(t, Term::Let { mult: Mult::Many, .. })
}

/// What stands in the order of a block: where a statement may be put in front.
fn is_block(t: &Term) -> bool {
    matches!(t, Term::Let { .. } | Term::Match { .. } | Term::Continue { .. } | Term::Break { .. } | Term::App { .. } | Term::Var { .. })
}

/// `t`, unless a call in it is of a block. No program that is built has one, and the first checker, which has no types,
/// refuses some for what their ghost arguments would do.
fn calls_by_name(t: TermRef) -> Option<TermRef> {
    let mut fine = true;
    walk(&t, 0, &mut |t, _| fine &= !matches!(&**t, Term::App { fun, .. } if matches!(&**fun, Term::Let { .. })));
    fine.then_some(t)
}

/// A variable, a field or a call: what may be a part of something.
fn names_a_part(t: &Term) -> bool {
    matches!(t, Term::Var { .. } | Term::Field { .. } | Term::App { .. })
}

pub const OPERATORS: &[&str] = &[
    "drop a statement",
    "repeat a statement",
    "swap two statements",
    "another variable",
    "swap two arms",
    "one arm for another",
    "move a statement inwards",
    "copy a statement inwards",
    "move a statement outwards",
    "a function for a value",
    "borrow or own a parameter",
    "at the same time",
    "in a thread",
    "return a variable",
    "swap two arguments",
    "use a variable once more",
    "name what is there",
    "name it earlier",
    "lend the result",
];

/// `f` with the change `op` at a random place, if there is a place for it.
pub fn mutate(rng: &mut Rng, f: &FnDecl, op: &str) -> Option<FnDecl> {
    let params = f.params.len() as u32;
    let body = &f.body;
    let part = |b: Option<TermRef>| b.map(|body| FnDecl { body, ..f.clone() });
    part(match op {
        "drop a statement" => at_random(rng, body, params, &is_statement, &mut |_, t, _| {
            let Term::Let { body, .. } = &**t else { return None };
            unshift(body, 1)
        }),
        "repeat a statement" => at_random(rng, body, params, &is_statement, &mut |_, t, _| {
            let Term::Let { val, run, .. } = &**t else { return None };
            Some(statement(val.clone(), shift(t, 1), *run))
        }),
        "swap two statements" => at_random(rng, body, params, &is_statement, &mut |_, t, _| {
            let Term::Let { mult, name, ty, val, body, span, run } = &**t else { return None };
            let Term::Let { mult: m2, name: n2, ty: t2, val: v2, body: b2, span: s2, run: r2 } = &**body else { return None };
            let out = |t: &Option<TermRef>| match t {
                Some(t) => unshift(t, 1).map(Some),
                None => Some(None),
            };
            let inner = Term::Let {
                mult: *mult,
                name: name.clone(),
                ty: ty.as_ref().map(|t| shift(t, 1)),
                val: shift(val, 1),
                body: vars(b2, 0, &|i| if i < 2 { 1 - i } else { i }),
                span: *span,
                run: *run,
            };
            Some(mk(Term::Let { mult: *m2, name: n2.clone(), ty: out(t2)?, val: unshift(v2, 1)?, body: mk(inner), span: *s2, run: *r2 }))
        }),
        "another variable" => at_random(rng, body, params, &|t| matches!(t, Term::Var { .. }), &mut |r, t, d| {
            let i = r.below(d as usize) as u32;
            (!matches!(&**t, Term::Var { idx, .. } if *idx == i)).then(|| var(i))
        }),
        "swap two arms" | "one arm for another" => {
            at_random(rng, body, params, &|t| matches!(t, Term::Match { arms, .. } if arms.len() > 1), &mut |r, t, _| {
                let mut t = (**t).clone();
                let Term::Match { arms, .. } = &mut t else { return None };
                let i = r.below(arms.len());
                let j = (i + 1 + r.below(arms.len() - 1)) % arms.len();
                let (a, b) = (arms[i].binders.len() as u32, arms[j].binders.len() as u32);
                let fit = |t: &TermRef, from: u32, to: u32| {
                    if from == to {
                        return Some(t.clone());
                    }
                    // The equation of the match stays the innermost variable.
                    (from == 0 || to > from).then(|| shift(t, to - from)).or_else(|| unshift(t, from).map(|t| shift(&t, to)))
                };
                let (x, y) = (fit(&arms[i].body, a, b)?, fit(&arms[j].body, b, a)?);
                if op == "swap two arms" {
                    arms[j].body = x;
                }
                arms[i].body = y;
                Some(mk(t))
            })
        }
        "move a statement inwards" | "copy a statement inwards" => at_random(rng, body, params, &is_statement, &mut |r, t, _| {
            let Term::Let { val, body, .. } = &**t else { return None };
            let copy = op == "copy a statement inwards";
            let rest = if copy { body.clone() } else { unshift(body, 1)? };
            let val = if copy { shift(val, 1) } else { val.clone() };
            let rest = at_random(r, &rest, 0, &is_block, &mut |_, x, depth| Some(statement(shift(&val, depth), shift(x, 1), Run::Here)))?;
            if !copy {
                return Some(rest);
            }
            let mut t = (**t).clone();
            if let Term::Let { body, .. } = &mut t {
                *body = rest;
            }
            Some(mk(t))
        }),
        "move a statement outwards" => at_random(rng, body, params, &is_block, &mut |r, t, depth| {
            // A statement from the inside that nothing uses, with variables that are there already.
            let mut found = None;
            let t2 = at_random(r, t, depth, &is_statement, &mut |_, x, inner| {
                let Term::Let { val, body, .. } = &**x else { return None };
                found = unshift(val, inner - depth);
                found.as_ref()?;
                unshift(body, 1)
            })?;
            Some(statement(found?, shift(&t2, 1), Run::Here))
        }),
        "a function for a value" => at_random(rng, body, params, &is_statement, &mut |r, t, _| {
            let Term::Let { mult, name, ty, val, body, span, .. } = &**t else { return None };
            let number = || mk(Term::Global { name: "i64".into(), span: Span::NONE });
            let lam = Term::Lam { mult: Mult::Many, name: "_".into(), dom: number(), body: shift(val, 1), span: *span };
            let call = mk(Term::App { fun: var(0), arg: mk(Term::Int { value: 0, span: *span }), span: *span });
            let last = Term::Let {
                mult: *mult,
                name: name.clone(),
                ty: ty.as_ref().map(|t| shift(t, 1)),
                val: call.clone(),
                body: vars(body, 1, &|i| i + 1),
                span: *span,
                run: Run::Here,
            };
            // Called where it was made, twice, or later.
            let rest = match r.below(3) {
                0 => mk(last),
                1 => statement(call, shift(&mk(last), 1), Run::Here),
                _ => {
                    let rest = unshift(body, 1)?;
                    at_random(r, &shift(&rest, 1), 0, &is_block, &mut |_, x, depth| {
                        let call = mk(Term::App { fun: var(depth), arg: mk(Term::Int { value: 0, span: *span }), span: *span });
                        Some(statement(call, shift(x, 1), Run::Here))
                    })?
                }
            };
            Some(statement(mk(lam), rest, Run::Here))
        }),
        "borrow or own a parameter" => {
            let flip = |m: Mult| match m {
                Mult::Ref => Some(Mult::Many),
                Mult::Many => Some(Mult::Ref),
                _ => None,
            };
            let mut d = f.clone();
            if !d.params.is_empty() && rng.below(2) == 0 {
                let i = rng.below(d.params.len());
                d.params[i].mult = flip(d.params[i].mult)?;
                return Some(d);
            }
            at_random(rng, body, params, &|t| matches!(t, Term::Lam { .. }), &mut |_, t, _| {
                let mut t = (**t).clone();
                if let Term::Lam { mult, .. } = &mut t {
                    *mult = flip(*mult)?;
                }
                Some(mk(t))
            })
        }
        "at the same time" => at_random(rng, body, params, &is_statement, &mut |_, t, _| {
            let mut t = (**t).clone();
            if let Term::Let { run, body, .. } = &mut t {
                *run = match *run {
                    Run::WithNext => Run::Here,
                    _ if is_statement(body) => Run::WithNext,
                    _ => return None,
                };
            }
            Some(mk(t))
        }),
        "in a thread" => at_random(rng, body, params, &is_statement, &mut |_, t, _| {
            // As the parser writes it: a statement of type `Unit`.
            let Term::Let { val, body, run, .. } = &**t else { return None };
            let run = if *run == Run::Spawn { Run::Here } else { Run::Spawn };
            let ty = Some(mk(Term::Global { name: "Unit".into(), span: Span::NONE }));
            let body = unshift(body, 1).unwrap_or_else(|| t.clone());
            Some(mk(Term::Let { mult: Mult::Many, name: "_".into(), ty, val: val.clone(), body: shift(&body, 1), span: Span::NONE, run }))
        }),
        "return a variable" => {
            at_random(rng, body, params, &|t| !matches!(t, Term::Var { .. } | Term::Global { .. } | Term::Let { .. }), &mut |r, _, d| {
                (d > 0).then(|| var(r.below(d as usize) as u32))
            })
        }
        "swap two arguments" => at_random(
            rng,
            body,
            params,
            &|t| match t {
                Term::App { fun, .. } => matches!(&**fun, Term::App { .. }),
                Term::Continue { args, .. } => args.len() > 1,
                _ => false,
            },
            &mut |r, t, _| match &**t {
                Term::App { fun, arg: b, span } => {
                    let Term::App { fun: f, arg: a, span: inner } = &**fun else { return None };
                    let fun = mk(Term::App { fun: f.clone(), arg: b.clone(), span: *inner });
                    Some(mk(Term::App { fun, arg: a.clone(), span: *span }))
                }
                Term::Continue { args, span } => {
                    let mut args = args.clone();
                    let i = r.below(args.len());
                    let j = (i + 1) % args.len();
                    args.swap(i, j);
                    Some(mk(Term::Continue { args, span: *span }))
                }
                _ => None,
            },
        ),
        "use a variable once more" => at_random(rng, body, params, &is_block, &mut |r, t, d| {
            (d > 0).then(|| statement(var(r.below(d as usize) as u32), shift(t, 1), Run::Here))
        }),
        // `let x = t; x` for `t`: a view if `t` is one.
        "name what is there" => at_random(rng, body, params, &names_a_part, &mut |_, t, _| Some(statement(t.clone(), var(0), Run::Here)))
            .and_then(calls_by_name),
        // `let x = t; .. x ..` for `.. t ..`, a whole block with `t` in it.
        "name it earlier" => at_random(rng, body, params, &is_block, &mut |r, t, depth| {
            let mut found = None;
            let rest = at_random(r, &shift(t, 1), depth + 1, &names_a_part, &mut |_, x, inner| {
                found = unshift(x, inner - depth);
                found.as_ref().map(|_| var(inner - depth - 1))
            })?;
            Some(statement(found?, rest, Run::Here))
        }),
        "lend the result" => {
            let refs: Vec<u32> = (0..params).filter(|i| f.params[*i as usize].mult == Mult::Ref).collect();
            let mut d = f.clone();
            d.lends = match &d.lends {
                _ if refs.is_empty() => return None,
                Some(l) if l.len() > 1 => Some(vec![l[rng.below(l.len())]]),
                Some(_) => None,
                None => Some(refs),
            };
            return Some(d);
        }
        _ => None,
    })
}
