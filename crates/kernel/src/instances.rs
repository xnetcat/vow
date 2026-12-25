//! Which function a member of an interface is (docs/LANGUAGE.md 5.12).
//!
//! The parser makes a parameter of each member that a function asks for with `where T: Ord`,
//! right behind `T` and with the name `T.Ord.le`, and at a call puts a mark in its place. The
//! mark is replaced here, by a name and nothing else: for a type `D(..)` it is the function
//! `D.Ord.le`, applied to the arguments of the type and to the members that it asks for itself;
//! for a type parameter `T` it is the parameter `T.Ord.le`. There is one candidate, so nothing is
//! tried and taken back, and the types get smaller at each step, so it ends.
//!
//! Nothing found here is believed: the term is checked against the type of its parameter like
//! one from the source.

use vow_core::{Decl, Diag, Mult, Name, Span, Term, TermRef};

use crate::check::{Checker, Ctx, Mode, Pos, R};
use crate::codes::*;
use crate::globals::Kind;
use crate::short::left_out;
use crate::term_util::{mk, spine, walk};
use crate::value::{vbad, Head, Val, V};

/// The member that `t` is a mark for.
pub(crate) fn mark(t: &Term) -> Option<&Name> {
    match t {
        Term::Field { scrut, field, .. } if matches!(**scrut, Term::LeftOut { .. }) => Some(field),
        _ => None,
    }
}

/// The number of the argument whose type the mark at `i` is about: the last one before it that is
/// no mark.
pub(crate) fn about(args: &[(&TermRef, Span)], i: usize) -> Option<usize> {
    (0..i).rev().find(|k| args.get(*k).is_some_and(|(a, _)| mark(a).is_none()))
}

impl Checker<'_> {
    /// The member `member` of the instance for the type `ty`, as a term that leaves nothing out.
    pub(crate) fn member(&mut self, ctx: &Ctx, ty: &V, member: &str, span: Span) -> R<TermRef> {
        match &**ty {
            Val::Neu(Head::Var(l), sp) if sp.is_empty() => {
                let Some(of) = ctx.names.get(*l) else { return Err(()) };
                let name = format!("{of}.{member}");
                let mut behind = (*l + 1..ctx.depth()).take_while(|k| ctx.names[*k].contains('.'));
                if let Some(at) = behind.find(|k| *ctx.names[*k] == *name) {
                    let idx = u32::try_from(ctx.depth() - 1 - at).map_err(|_| ())?;
                    return Ok(mk(Term::Var { idx, span }));
                }
            }
            Val::Neu(Head::Global(d), sp) if self.ev.g.get(d).is_some_and(|g| matches!(g.kind, Kind::Data { .. } | Kind::Opaque)) => {
                let name = format!("{d}.{member}");
                if let Some(g) = self.ev.g.get(&*name) {
                    let mut rest = g.ty.clone();
                    let mut t = mk(Term::Global { name: name.as_str().into(), span });
                    let (mut given, mut last) = (sp.iter(), None);
                    while let Val::Pi(_, p, _, c) = &*rest {
                        let (arg, v) = match (p.split_once('.'), &last) {
                            (Some((_, asked)), Some(of)) => {
                                let of: V = V::clone(of);
                                (self.member(ctx, &of, asked, span)?, vbad())
                            }
                            _ => {
                                let Some(a) = given.next() else { break };
                                last = Some(a.clone());
                                (self.quote(ctx, a, span)?, a.clone())
                            }
                        };
                        t = mk(Term::App { fun: t, arg, span });
                        let next = self.ev.inst(c, v);
                        rest = next;
                    }
                    return Ok(t);
                }
            }
            _ => {}
        }
        self.no_instance(ctx, ty, member, span)
    }

    /// Whether the last of the `marks` members behind the first parameter of `ty` is a proof.
    fn asks_for_proof(&mut self, ty: &V, marks: usize) -> bool {
        let mut rest = ty.clone();
        for _ in 0..marks {
            let Val::Pi(_, _, _, c) = &*rest else { return false };
            let next = self.ev.inst(c, vbad());
            rest = next;
        }
        matches!(&*rest, Val::Pi(Mult::Ghost, ..))
    }

    fn no_instance<T>(&mut self, ctx: &Ctx, ty: &V, member: &str, span: Span) -> R<T> {
        let interface = member.rsplit_once('.').map_or(member, |(i, _)| i);
        let shown = self.show(ctx, ty);
        let hint = match &**ty {
            Val::Neu(Head::Var(_), sp) if sp.is_empty() => {
                format!("hint: `{shown}` is any type here; ask for one that has it: `where {shown}: {interface}`")
            }
            Val::Neu(Head::Global(d), sp) => {
                let of = if sp.is_empty() { d.to_string() } else { format!("{d}(..)") };
                format!("hint: write `instance {interface}({of}) {{ .. }}` in the file of `{d}` or in that of `{interface}`, before this")
            }
            _ => "hint: only a type with a name has instances; declare one around this".to_string(),
        };
        let d =
            Diag::new(E_NO_INSTANCE, span, format!("no instance `{interface}({shown})`: this needs `{member}` for that type")).note(hint);
        self.diags.push(d);
        Err(())
    }

    /// For a call of the function that stands for a member, such as `Ord.le(Seat, a, b)`: the call
    /// of the member of the instance, `Seat.Ord.le(a, b)`, and which of its arguments are
    /// elaborated already.
    #[allow(clippy::type_complexity)]
    pub(crate) fn of_member(
        &mut self,
        ctx: &mut Ctx,
        t: &Term,
        goal: Option<&V>,
        given: &mut Vec<(TermRef, V)>,
        mode: Mode,
    ) -> R<Option<(TermRef, Vec<Option<TermRef>>)>> {
        let (head, args) = spine(t);
        let Term::Global { name, span } = head else { return Ok(None) };
        let marks = args.iter().skip(1).take_while(|(a, _)| mark(a).is_some()).count();
        if marks == 0 || args.get(marks).and_then(|(a, _)| mark(a)) != Some(name) {
            return Ok(None);
        }
        let Some(g) = self.ev.g.get(name) else { return Ok(None) };
        // A law of a type parameter is gone when the program runs, but not the function that stands for
        // it, which can be called there like any lemma.
        if mode == Mode::Runtime && self.asks_for_proof(&g.ty, marks) {
            return Ok(None);
        }
        let (of, ready) = if left_out(&args) > 0 {
            let fty = g.ty.clone();
            let mut found = self.follow(ctx, (head, &fty), &args, goal, std::mem::take(given), mode)?.into_iter();
            let Some(of) = found.next() else { return Err(()) };
            (of, found.skip(marks).map(Some).collect())
        } else {
            (self.infer(ctx, args[0].0, Mode::Ghost, Pos::Other)?.0, Vec::new())
        };
        let ty = self.eval(ctx, &of);
        let f = self.member(ctx, &ty, name, *span)?;
        let own = spine(&f).1.len();
        let call = args.iter().skip(1 + marks).fold(f, |fun, (arg, span)| mk(Term::App { fun, arg: (*arg).clone(), span: *span }));
        Ok(Some((call, std::iter::repeat_n(None, own).chain(ready).collect())))
    }
}

/// Whether `decl`, a declaration of the parser, asks for a member of an instance or is a function that
/// asks for some.
pub fn asks(decl: &Decl) -> bool {
    let mut found = false;
    for f in decl.fns() {
        found |= f.params.iter().any(|p| p.name.contains('.'));
        walk(&f.body, 0, &mut |t, _| found |= mark(t).is_some());
    }
    found
}

/// The functions that `decl`, elaborated, gets from instances, each with the place of the call.
/// `is_member` tells the names of these.
pub fn members_in(decl: &Decl, is_member: &dyn Fn(&str) -> bool) -> Vec<(Span, Name)> {
    let mut out = Vec::new();
    for f in decl.fns() {
        walk(&f.body, 0, &mut |t, _| {
            if let Term::Global { name, span } = t {
                if is_member(name) && *f.name != **name && !out.contains(&(*span, name.clone())) {
                    out.push((*span, name.clone()));
                }
            }
        });
    }
    out
}
