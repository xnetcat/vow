//! What the types of the variables in scope say about numbers, kept from one `auto` to the next. A function has the same variables in
//! scope for many of them, and to write their types as facts is most of the work.
//!
//! A kept fact is used while the variable is the same one: while its type, and the type and the value of each variable before it, are the
//! very terms that the fact was read from. They are held here, so their addresses stay theirs. Nothing else goes into it.

use std::rc::Rc;

use crate::facts::{Atoms, Written};
use crate::machine::{Ctx, Form, Machine, R};
use crate::normal::{self, Forms};
use crate::numbers::Fact;
use vow_core::TermRef;

/// The most unknowns that are kept. When there are more, all is forgotten before the next question.
const MOST: usize = 1 << 14;

pub(crate) struct Given {
    places: Vec<Place>,
    atoms: Atoms,
    /// For the forms that are computed.
    short: Forms,
    open: Forms,
    full: Forms,
}

impl Default for Given {
    fn default() -> Given {
        let [short, open, full] = [Form::Short, Form::Open, Form::Full].map(Forms::new);
        Given { places: Vec::new(), atoms: Atoms::default(), short, open, full }
    }
}

/// A variable, and what its type says in each form that somebody asked for.
struct Place {
    ty: TermRef,
    def: Option<TermRef>,
    says: [Option<Says>; 4],
}

struct Says {
    fact: Option<Fact>,
    /// The steps that it costs to use it once more: one for each part. To read the type again takes at least as many.
    steps: u64,
    /// How much deeper the reading of it went.
    levels: u32,
    /// What it told [`Machine::left_a_call`] and [`Machine::opened_a_call`].
    left: bool,
    opened: bool,
}

/// A question: what is known, with the place in the context of each fact, and what is asked.
pub(crate) struct Question<'a> {
    pub hyps: Vec<&'a Fact>,
    pub places: Vec<usize>,
    pub goal: Fact,
}

impl Given {
    /// Forgets the variables that are not in scope any more, and takes in the new ones.
    fn enter(&mut self, ctx: &Ctx) {
        if self.atoms.len() > MOST || [&self.short, &self.open, &self.full].iter().any(|f| f.len() > normal::MOST) {
            *self = Given::default();
        }
        let same = |(p, e): &(&Place, &crate::machine::Entry)| {
            Rc::ptr_eq(&p.ty, &e.ty)
                && match (&p.def, &e.def) {
                    (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                    (None, None) => true,
                    _ => false,
                }
        };
        let kept = self.places.iter().zip(&ctx.e).take_while(same).count();
        for forms in [&mut self.short, &mut self.open, &mut self.full] {
            forms.keep(kept, ctx.len());
        }
        self.places.truncate(kept);
        self.places.extend(ctx.e[kept..].iter().map(|e| Place { ty: e.ty.clone(), def: e.def.clone(), says: Default::default() }));
    }

    /// The facts among the types of the variables for which `may` holds, and `goal`, all written in this form. `None` if `goal` is no fact.
    pub fn question(
        &mut self,
        m: &Machine,
        ctx: &mut Ctx,
        goal: &TermRef,
        form: Written,
        may: impl Fn(&TermRef) -> bool,
    ) -> R<Option<Question<'_>>> {
        self.enter(ctx);
        let Some(goal) = self.fact(m, ctx, goal, form)? else { return Ok(None) };
        for l in 0..self.places.len() {
            let says = &self.places[l].says[form as usize];
            if let Some(s) = says {
                m.tick(s.steps)?;
                m.reach(s.levels)?;
                m.told(s.left, s.opened);
            } else {
                let says = if may(&self.places[l].ty) { self.read(m, ctx, l, form)? } else { Says::nothing() };
                self.places[l].says[form as usize] = Some(says);
            }
        }
        let facts = self.places.iter().map(|p| p.says[form as usize].as_ref().and_then(|s| s.fact.as_ref()));
        let (places, hyps) = facts.enumerate().filter_map(|(l, f)| Some((l, f?))).unzip();
        Ok(Some(Question { hyps, places, goal }))
    }

    fn fact(&mut self, m: &Machine, ctx: &mut Ctx, t: &TermRef, form: Written) -> R<Option<Fact>> {
        let forms = match form {
            Written::Light => return self.atoms.fact_in(m, ctx, t, form),
            Written::Short => &mut self.short,
            Written::Open => &mut self.open,
            Written::Normal => &mut self.full,
        };
        self.atoms.named_fact(m, ctx, t, forms)
    }

    /// What the type of the variable at place `l` says, read where that type stands: with the variables before it in scope.
    fn read(&mut self, m: &Machine, ctx: &mut Ctx, l: usize, form: Written) -> R<Says> {
        let later = ctx.e.split_off(l);
        let deepest = m.deepest.replace(m.depth.get());
        let before = (m.left_a_call(), m.opened_a_call());
        let ty = self.places[l].ty.clone();
        let fact = self.fact(m, ctx, &ty, form);
        let levels = m.deepest.get().saturating_sub(m.depth.get());
        m.deepest.set(m.deepest.get().max(deepest));
        let (left, opened) = (m.left_a_call(), m.opened_a_call());
        m.told(before.0 || left, before.1 || opened);
        ctx.e.truncate(l);
        ctx.e.extend(later);
        let fact = fact?;
        Ok(Says { steps: fact.as_ref().map_or(1, Fact::parts), fact, levels, left, opened })
    }
}

impl Says {
    fn nothing() -> Says {
        Says { fact: None, steps: 0, levels: 0, left: false, opened: false }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;
    use crate::check::is_true;
    use crate::decide::numbered;
    use crate::env::{apps, global, mk};
    use crate::machine::Entry;
    use crate::numbers::{Number, Rel};
    use crate::Rechecker;
    use vow_core::builtins::{BOOL, I64, I64_ADD, I64_LE, I64_LT};
    use vow_core::{Mult, Span, Term};

    const FORMS: [Written; 4] = [Written::Light, Written::Short, Written::Open, Written::Normal];

    /// The builtins, a function that comes to a stop at a truth value, one that calls it, and a type with a name for a fact.
    fn checked() -> Rechecker {
        let source = "fn pick(b: Bool) -> i64 { match b { true => 1, false => 2 } }
            fn twice(b: Bool, c: Bool) -> i64 { match b { true => pick(c), false => pick(b) } }
            fn Small(n: i64) -> Type { Eq(Bool, i64.lt(n, 9), true) }
            fn both(n: i64, h: Eq(Bool, i64.lt(n, 9), true), m: i64) -> i64 { i64.add(n, m) }";
        let mut names = vow_syntax::Globals::with_builtins();
        let options = vow_syntax::ParseOptions { allow_builtin: false, visible: None };
        let (mut kernel, mut second) = (vow_kernel::Env::new(), Rechecker::new());
        for d in vow_syntax::parse_file(&mut names, 0, source, &options).expect("it parses") {
            let d = kernel.check_decl(&d).expect("the kernel accepts it");
            second.add(&d).expect("the second checker accepts it");
        }
        second
    }

    fn var(idx: usize) -> TermRef {
        mk(Term::Var { idx: idx as u32, span: Span::NONE })
    }

    fn int(value: i64) -> TermRef {
        mk(Term::Int { value, span: Span::NONE })
    }

    fn entry(ty: &TermRef, def: Option<&TermRef>) -> Entry {
        Entry { name: "x".into(), ty: ty.clone(), mult: Mult::Many, def: def.cloned() }
    }

    /// Hypotheses and goal with new numbers, the places of the hypotheses, and whether it left a call or opened one.
    type Asked = (Box<[Fact]>, Fact, Vec<usize>, bool, bool);

    /// The question in all forms.
    fn asked(given: &mut Given, m: &Machine, ctx: &mut Ctx, goal: &TermRef) -> Vec<Asked> {
        let all = FORMS.map(|form| {
            m.told(false, false);
            let (left, opened) = (m.left_a_call(), m.opened_a_call());
            assert!(!left && !opened);
            let q = given.question(m, ctx, goal, form, |_| true).expect("enough fuel").expect("a fact");
            let (hyps, goal) = numbered(q.hyps, &q.goal);
            (hyps, goal, q.places, m.left_a_call(), m.opened_a_call())
        });
        all.into()
    }

    /// Variables come and go, often with the very term of an earlier one as their type, where it says something else: what is kept answers as
    /// what is read anew does, and takes no more steps.
    #[test]
    fn what_is_kept_is_what_is_read() {
        let c = checked();
        let g = &c.core.globals;
        let m = Machine::new(g, u64::MAX, Span::NONE);
        let (number, truth) = (global(I64), global(BOOL));
        // A term for each place and each way to make one, so that it has one address.
        let mut terms: HashMap<(usize, u32, usize, usize), TermRef> = HashMap::new();
        let (mut given, mut ctx, mut next) = (Given::default(), Ctx::default(), 1_u32);
        let mut random = |n: usize| {
            next = next.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            (next >> 16) as usize % n
        };
        let (mut kept_steps, mut read_steps, mut proofs) = (0, 0, 0);
        for _ in 0..1_500 {
            ctx.pop(random(4));
            for _ in 0..random(4) {
                let n = ctx.len();
                let is = |ctx: &Ctx, i: usize, ty: &TermRef| Rc::ptr_eq(&ctx.e[n - 1 - i].ty, ty);
                let numbers: Vec<usize> = (0..n).filter(|i| is(&ctx, *i, &number)).collect();
                let truths: Vec<usize> = (0..n).filter(|i| is(&ctx, *i, &truth)).collect();
                let kind = random(8) as u32;
                if n < 2 || kind < 2 || numbers.is_empty() || truths.is_empty() {
                    ctx.e.push(entry(if n == 0 || kind == 0 { &number } else { &truth }, None));
                    continue;
                }
                let (a, b) = (numbers[random(numbers.len())], numbers[random(numbers.len())]);
                let (p, q) = (truths[random(truths.len())], truths[random(truths.len())]);
                let (x, y) = if matches!(kind, 5 | 6) { (p, q) } else { (a, b) };
                let made = terms.entry((n, kind, x, y)).or_insert_with(|| match kind {
                    2 | 3 => is_true(if kind == 2 { I64_LT } else { I64_LE }, &var(x), &var(y)),
                    4 => apps(global("Small"), &[var(x)]),
                    5 => is_true(I64_LT, &apps(global("twice"), &[var(x), var(y)]), &int(3)),
                    6 => apps(global("twice"), &[var(x), var(y)]),
                    _ => apps(global(I64_ADD), &[var(x), var(y)]),
                });
                // A value, or the same variable without one.
                ctx.e.push(if kind < 6 { entry(made, None) } else { entry(&number, (random(2) == 0).then_some(&*made)) });
            }
            let numbers: Vec<usize> = (0..ctx.len()).filter(|i| Rc::ptr_eq(&ctx.e[ctx.len() - 1 - i].ty, &number)).collect();
            if numbers.is_empty() {
                continue;
            }
            let goal = is_true(I64_LT, &var(numbers[random(numbers.len())]), &var(numbers[random(numbers.len())]));
            let steps = |given: &mut Given, ctx: &mut Ctx| {
                let before = m.fuel();
                (asked(given, &m, ctx, &goal), before - m.fuel())
            };
            let (kept, fast) = steps(&mut given, &mut ctx);
            let (read, slow) = steps(&mut Given::default(), &mut ctx);
            assert!(kept == read, "{ctx:?}\n{kept:#?}\n{read:#?}");
            proofs += kept.iter().map(|k| k.0.len()).sum::<usize>();
            (kept_steps, read_steps) = (kept_steps + fast, read_steps + slow);
        }
        assert!(proofs > 5_000, "{proofs}");
        assert!(kept_steps < read_steps, "{kept_steps} and {read_steps}");
    }

    /// One variable has the same type as another one had, and another value: its facts are other facts.
    #[test]
    fn a_variable_with_another_value_is_another_one() {
        let c = checked();
        let m = Machine::new(&c.core.globals, 1_000_000, Span::NONE);
        let number = global(I64);
        let below = is_true(I64_LT, &var(0), &int(5));
        let goal = is_true(I64_LT, &int(0), &int(1));
        let mut given = Given::default();
        let mut ctx = Ctx { e: vec![entry(&number, None)] };
        let mut says = |def: Option<&TermRef>| {
            ctx.pop(ctx.len() - 1);
            ctx.e.extend([entry(&number, def), entry(&below, None)]);
            let kept = asked(&mut given, &m, &mut ctx, &goal);
            assert!(kept == asked(&mut Given::default(), &m, &mut ctx, &goal));
            kept[Written::Normal as usize].0.clone()
        };
        let more = |by: i64| apps(global(I64_ADD), &[var(0), int(by)]);
        for _ in 0..2 {
            let all = [says(None), says(Some(&more(3))), says(Some(&more(4)))];
            assert!(all.iter().all(|h| h.len() == 1) && all[0] != all[1] && all[1] != all[2] && all[0] != all[2], "{all:#?}");
        }
    }

    /// The same call is one unknown wherever it stands and whichever proof it is given, and a call with another number is another one.
    #[test]
    fn one_unknown_in_all_scopes() {
        let c = checked();
        let m = Machine::new(&c.core.globals, 1_000_000, Span::NONE);
        let number = global(I64);
        let small = |x: usize| is_true(I64_LT, &var(x), &int(9));
        let call = |n: usize, h: usize, k: usize| apps(global("both"), &[var(n), var(h), var(k)]);
        let below = |t: TermRef, n: i64| is_true(I64_LT, &t, &int(n));
        // n, k: i64; p, q: n < 9; both(n, p, k) < 1; both(n, q, k) < 2; both(n, q, n) < 3.
        let types = [number.clone(), number, small(1), small(2), below(call(3, 1, 2), 1), below(call(4, 1, 3), 2), below(call(5, 2, 5), 3)];
        let mut ctx = Ctx { e: types.iter().map(|ty| entry(ty, None)).collect() };
        let (hyps, goal, ..) = asked(&mut Given::default(), &m, &mut ctx, &below(call(6, 4, 5), 4)).swap_remove(0);
        let less = |a: u32, c: i64| Fact { rel: Rel::Lt, lhs: Number::Unknown(a), rhs: Number::Const(c), holds: true };
        assert_eq!((&*hyps, goal), (&[less(1, 9), less(1, 9), less(0, 1), less(0, 2), less(2, 3)][..], less(0, 4)));
    }

    /// What is forgotten is read again.
    #[test]
    fn what_is_kept_stays_small() {
        let c = checked();
        let m = Machine::new(&c.core.globals, u64::MAX, Span::NONE);
        let mut given = Given::default();
        let mut ctx = Ctx::default();
        for i in 0..MOST + 10 {
            ctx.pop(2);
            ctx.e.extend([entry(&global(I64), None), entry(&is_true(I64_LT, &apps(global("f"), &[int(i as i64)]), &var(0)), None)]);
            let q = given.question(&m, &mut ctx, &is_true(I64_LT, &var(1), &int(3)), Written::Light, |_| true);
            assert_eq!(q.expect("enough fuel").expect("a fact").hyps.len(), 1);
            assert!(given.atoms.len() <= MOST + 3);
        }
        assert!(given.atoms.len() < 100);
    }
}
