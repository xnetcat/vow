//! The bodies that no file has: of `I.m`, of a service, of the functions of an instance that are the ones of the type or the
//! default of the interface, and of an order that `by derive` makes (docs/LANGUAGE.md 5.14).
//!
//! A law has only a proof, and that computes nothing: both checkers compare it with what the law says.

use vow_core::builtins::{BOOL_FALSE, BOOL_TRUE, I64_LE, UNIT, UNIT_UNIT};
use vow_core::{Arm, CtorDecl, Decl, FnDecl, FnKind, Mult, Term, TermRef};

use crate::env::{head_of, spine, var};
use crate::interfaces::Made;
use crate::member::is_of_values;
use crate::read::{Instance, Says, Statement};
use crate::statement::{found, is_global, operands, two_arms, Look};

/// What accepts an arm for the constructor with this number, given the levels of its fields and what it gives.
type OfCtor<'f, L> = &'f mut dyn FnMut(&mut L, usize, &[usize], &TermRef) -> bool;

/// The member that `by derive` makes from the fields of the type.
const ORDER: &str = "std.Ord.le";

/// Two fields at the same place in two values, as the levels of their variables.
#[derive(Clone, Copy)]
struct Pair(usize, usize);

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    /// Whether the body of `f`, after its parameters, is the one that `s` stands for without a text of it.
    pub(crate) fn is_made_body(&mut self, f: &FnDecl, s: &Statement<'s>) -> bool {
        if f.kind == FnKind::Total && self.is_type_of_proof(&f.ret) {
            return true;
        }
        if let Says::Service { .. } = s.says {
            return is_global(&f.body, UNIT_UNIT);
        }
        let all = self.all;
        match all.made(&f.name) {
            Some((Made::Member(full), _)) => {
                let Some(member) = f.params.iter().rposition(|p| *p.name == *format!("{}.{}", f.params[0].name, full.name)) else {
                    return false;
                };
                let (head, args) = spine(&f.body);
                // `auto` can prove a condition of its own.
                let passed = |(a, l): (&TermRef, usize)| self.is_level(a, l) || (f.params[l].mult == Mult::Ghost && found(a));
                self.is_level(&head, member) && args.len() == self.depth - member - 1 && args.iter().zip(member + 1..).all(passed)
            }
            Some((Made::Instance(full, i), _)) => {
                let own = f.params.len() - full.member.params.len();
                // A type without constructors, `i64`, has the function.
                let has_ctors = matches!((self.declared)(&i.of), Some(Decl::Data(_)));
                if i.derived && has_ctors && full.name == ORDER {
                    return self.is_order(f, own);
                }
                let of_type = format!("{}.{}", i.of, full.member.name);
                let (head, args) = spine(&f.body);
                match &*head {
                    Term::Global { name, .. } if i.derived && **name == *of_type => self.is_of_type(f, i, &full.name, own, &args),
                    Term::Global { name, .. } if full.member.default && **name == *format!("{}.default", full.name) => {
                        if i.derived && (self.declared)(&of_type).is_some() {
                            self.unsure.push(format!("why `by derive` does not take `{of_type}`"));
                        }
                        self.is_default(f, i, own, args)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    fn are_levels(&self, ts: &[TermRef], levels: std::ops::Range<usize>) -> bool {
        ts.len() == levels.len() && ts.iter().zip(levels).all(|(t, l)| self.is_level(t, l))
    }

    /// `D.m(types, values, functions)`: a derived function takes one for each parameter of the type that it needs, `eq_A`.
    fn is_of_type(&mut self, f: &FnDecl, i: &Instance<'s>, member: &str, own: usize, args: &[TermRef]) -> bool {
        let level = |name: &str| f.params.iter().position(|p| *p.name == *name);
        let values = f.params.len() - own;
        let (types, rest) = args.split_at(i.params.len().min(args.len()));
        if rest.len() < values || !types.iter().zip(&i.params).all(|(t, p)| level(p.name).is_some_and(|l| self.is_level(t, l))) {
            return false;
        }
        let (given, functions) = rest.split_at(values);
        if !self.are_levels(given, own..f.params.len()) {
            return false;
        }
        if functions.is_empty() {
            return true;
        }
        let short = member.rsplit('.').next().unwrap_or(member);
        let Some(Decl::Fn(d)) = (self.declared)(&format!("{}.{short}", i.of)) else { return false };
        let names = &d.params[(i.params.len() + values).min(d.params.len())..];
        names.len() == functions.len()
            && functions.iter().zip(names).all(|(t, n)| {
                let of = n.name.strip_prefix(short).and_then(|n| n.strip_prefix('_'));
                let of = of.and_then(|of| i.params.iter().find(|p| p.name == of)).and_then(|p| level(p.name));
                of.is_some_and(|l| self.is_member_value(t, &self.at_level(l), member))
            })
    }

    fn at_level(&self, level: usize) -> TermRef {
        var(u32::try_from(self.depth - level - 1).unwrap_or(u32::MAX))
    }

    /// `I.m.default(D(..), members, values)`.
    fn is_default(&mut self, f: &FnDecl, i: &Instance<'s>, own: usize, args: Vec<TermRef>) -> bool {
        let Term::Global { name, .. } = head_of(&f.body) else { return false };
        let Some(args) = self.without_members(name, args) else { return false };
        let Some((of, values)) = args.split_first() else { return false };
        let (head, types) = spine(of);
        let level = |name: &str| f.params.iter().position(|p| *p.name == *name);
        matches!(&*head, Term::Global { name, .. } if **name == *i.of)
            && types.len() == i.params.len()
            && types.iter().zip(&i.params).all(|(t, p)| level(p.name).is_some_and(|l| self.is_level(t, l)))
            && self.are_levels(values, own..f.params.len())
    }

    // ----- `instance std.Ord(D) by derive` -------------------------------------------------------------

    /// Whether `f` compares its two values by the order of the constructors, and then the fields from the left.
    fn is_order(&mut self, f: &FnDecl, own: usize) -> bool {
        if f.params.len() != own + 2 {
            return false;
        }
        if is_bool(&f.body, true) {
            return self.is_single(own);
        }
        // Where no constructor has a field to compare, their numbers are compared.
        if let Some((a, b)) = operands(&f.body, I64_LE) {
            let mut is_number = |t: &TermRef, of: usize| {
                self.of_each_ctor(t, of, &mut |l, i, fields, t| {
                    matches!(**t, Term::Int { value, .. } if usize::try_from(value) == Ok(i)) && !fields.iter().any(|f| l.is_compared(*f))
                })
            };
            return is_number(a, own) && is_number(b, own + 1);
        }
        self.of_each_ctor(&f.body, own, &mut |l, i, a, t| {
            l.of_each_ctor(t, own + 1, &mut |l, k, b, t| {
                if i != k {
                    return is_bool(t, i < k);
                }
                let pairs: Vec<Pair> = a.iter().zip(b).map(|(x, y)| Pair(*x, *y)).filter(|p| l.is_compared(p.0)).collect();
                l.is_order_of(&pairs, t)
            })
        })
    }

    /// Whether `t` is a `match` of the variable of the level `of` with an arm for each constructor, for each of which `arm`
    /// gets its number, the levels of its fields and what it gives.
    fn of_each_ctor(&mut self, t: &TermRef, of: usize, arm: OfCtor<Self>) -> bool {
        let Term::Match { scrut, eq_name, arms, .. } = &**t else { return false };
        let Some(ty) = self.type_of(scrut).filter(|_| self.is_level(scrut, of)) else { return false };
        let Term::Global { name, .. } = head_of(&ty) else { return false };
        let Some(Decl::Data(declared)) = (self.declared)(name) else { return false };
        arms.len() == declared.ctors.len()
            && declared.ctors.iter().enumerate().all(|(n, c)| {
                let Some(Arm { binders, body, .. }) = arms.iter().find(|a| a.ctor == c.name) else { return false };
                binders.len() == c.fields.len()
                    && self.under_fields(&ty, c, |l, levels| l.under_equation(eq_name.as_ref(), None, |l| arm(l, n, levels, body)))
            })
    }

    /// Gives `f` the levels of the fields of `c` in a value of the type `ty`.
    fn under_fields(&mut self, ty: &TermRef, c: &CtorDecl, f: impl FnOnce(&mut Self, &[usize]) -> bool) -> bool {
        let types = self.types_of_fields(Some(ty), &c.name);
        let levels: Vec<usize> = (self.depth..self.depth + c.fields.len()).collect();
        for (i, field) in c.fields.iter().enumerate() {
            // What is not there in a running program is not compared, and has no type here.
            self.bind("_", types.get(i).and_then(|t| t.as_ref()).filter(|_| field.mult != Mult::Ghost));
        }
        let same = f(self, &levels);
        self.unbind(levels.len());
        same
    }

    /// Whether the variable of the level `of` has a type with one constructor, without a field that is compared.
    fn is_single(&mut self, of: usize) -> bool {
        let Some(ty) = self.type_of(&self.at_level(of)) else { return false };
        let Term::Global { name, .. } = head_of(&ty) else { return false };
        let Some(Decl::Data(d)) = (self.declared)(name) else { return false };
        d.ctors.len() < 2 && d.ctors.iter().all(|c| self.under_fields(&ty, c, |l, all| !all.iter().any(|f| l.is_compared(*f))))
    }

    /// Whether a field is compared: a proof, a ghost and `Unit` have one value.
    fn is_compared(&mut self, level: usize) -> bool {
        self.types[level].clone().is_some_and(|ty| !self.is_type_of_proof(&ty) && !is_global(&ty, UNIT))
    }

    fn is_order_of(&mut self, pairs: &[Pair], t: &TermRef) -> bool {
        match pairs {
            [] => is_bool(t, true),
            [p] => self.is_le(t, *p),
            [p, rest @ ..] => {
                let Some((le, first, yes, no)) = two_arms(t) else { return false };
                let Some((ge, second, same, less)) = two_arms(yes) else { return false };
                let is_first = self.is_le(le, *p) && is_bool(no, false) && is_bool(less, true);
                is_first
                    && self.under_equation(first, None, |l| {
                        l.is_le(ge, Pair(p.1, p.0)) && l.under_equation(second, None, |l| l.is_order_of(rest, same))
                    })
            }
        }
    }

    /// Whether `t` is `le(x, y)` with the order of the type of these fields, or of the type of their values.
    fn is_le(&mut self, t: &TermRef, Pair(x, y): Pair) -> bool {
        let Term::App { fun, arg: b, .. } = &**t else { return false };
        let Term::App { fun, arg: a, .. } = &**fun else { return false };
        let Some(ty) = self.type_of(&self.at_level(x)) else { return false };
        let values = if is_of_values(ORDER) { self.values_of(&ty) } else { None };
        let is_field = |l: &Self, t: &TermRef, level: usize| {
            let mut t = t.clone();
            while let Some(of) = l.refined(&t) {
                t = of;
            }
            l.is_level(&t, level)
        };
        is_field(self, a, x) && is_field(self, b, y) && self.is_member_value(fun, &values.unwrap_or(ty), ORDER)
    }
}

fn is_bool(t: &Term, want: bool) -> bool {
    is_global(t, if want { BOOL_TRUE } else { BOOL_FALSE })
}
