//! A match in a body whose patterns are more than constructors with variables (docs/LANGUAGE.md 3.4), against the matches one inside the
//! other that were checked.
//!
//! The rule is that the first arm that matches is taken. So the term is walked with what each of its matches and tests has shown about the
//! parts of the value. As long as it is open which arm matches first, there has to be another match or test of a part. Once it is
//! known, there has to be the body of that arm. In which order the parts are looked at, and how often, does not matter: nothing runs there.

use std::rc::Rc;

use vow_core::builtins::{I64_EQ, STR_EQ};
use vow_core::{Mult, Name, Run, Term, TermRef};

use crate::body::Whole;
use crate::env::{head_of, spine};
use crate::forms::Pattern;
use crate::read::{Arm, Expr};
use crate::statement::{two_arms, Look, Means};
use crate::wide::is_literal;

type Ends<'l, 'p, 's, 'd> = &'l mut dyn FnMut(&mut Look<'p, 's, 'd>, &'p Expr<'s>, &TermRef) -> bool;

/// What is known of a part of the value.
#[derive(Clone, Default)]
struct Place {
    /// The variables that are it.
    levels: Vec<usize>,
    /// Its constructor and the places of the fields.
    ctor: Option<(Name, Name, Vec<usize>)>,
    /// The number or the text that it is, and those that it is not.
    literal: Option<Literal>,
    others: Vec<Literal>,
}

#[derive(Clone, PartialEq)]
enum Literal {
    Int(i64),
    Text(Vec<u8>),
}

#[derive(Clone, Copy, PartialEq)]
enum Fits {
    Yes,
    No,
    /// A part that is not known yet decides.
    Open,
}

impl Fits {
    fn and(self, other: Fits) -> Fits {
        match (self, other) {
            (Fits::No, _) | (_, Fits::No) => Fits::No,
            (Fits::Yes, Fits::Yes) => Fits::Yes,
            _ => Fits::Open,
        }
    }
}

/// The arms and what they are about.
struct Tree<'p, 's> {
    on: &'p Expr<'s>,
    /// The name that it has for the equation of the arms (6.4).
    with: Option<&'p str>,
    /// The number of names in scope for `on`.
    scope: usize,
    arms: &'p [Arm<'s>],
    /// Whether the last arm is a name for the value.
    named: bool,
    used: Vec<bool>,
    places: Vec<Place>,
    /// Whether only the arms are looked at and no body.
    looks: bool,
    /// Whether a value was found that no arm matches.
    open: bool,
}

impl Tree<'_, '_> {
    fn fits(&self, p: &Pattern, at: usize) -> Fits {
        let place = &self.places[at];
        let literal = |l: Literal| match &place.literal {
            Some(is) if *is == l => Fits::Yes,
            Some(_) => Fits::No,
            None if place.others.contains(&l) => Fits::No,
            None => Fits::Open,
        };
        match p {
            Pattern::Any | Pattern::Name(_) => Fits::Yes,
            Pattern::Int(n) => literal(Literal::Int(*n)),
            Pattern::Text(b) => literal(Literal::Text(b.clone())),
            Pattern::Ctor(c, of) => match &place.ctor {
                None => Fits::Open,
                Some((_, is, _)) if **is != **c => Fits::No,
                Some((.., fields)) => of.iter().zip(fields).fold(Fits::Yes, |all, (p, at)| all.and(self.fits(p, *at))),
            },
        }
    }

    /// Whether the arm `i` matches what is known.
    fn arm(&self, i: usize) -> Fits {
        let arm = &self.arms[i];
        if let Some(p) = &arm.pattern {
            return self.fits(p, 0);
        }
        match (arm.ctor, &self.places[0].ctor) {
            (None, _) => Fits::Yes,
            (Some(_), _) if self.named && i + 1 == self.arms.len() => Fits::Yes,
            (Some(_), None) => Fits::Open,
            (Some(c), Some((_, is, _))) => {
                if *c == **is {
                    Fits::Yes
                } else {
                    Fits::No
                }
            }
        }
    }

    /// The value at the place `at`, with all forms that it can have.
    fn whole<'p, 's>(&self, at: usize, on: Option<(&'p Expr<'s>, usize)>) -> Whole<'p, 's> {
        let p = &self.places[at];
        let simple = match on {
            Some((e, scope)) if at == 0 => Whole::Text(e, scope, p.levels.clone()),
            _ => Whole::Levels(p.levels.clone()),
        };
        match &p.ctor {
            Some((name, _, fields)) => {
                let fields = fields.iter().map(|f| Rc::new(self.whole(*f, None))).collect();
                Whole::Ctor(Box::new(simple), name.clone(), fields)
            }
            None => simple,
        }
    }
}

impl<'p, 's, 'd> Look<'p, 's, 'd>
where
    's: 'p,
{
    /// Whether the arms of a match need more than one match in the term, or one whose value is put together again.
    pub(crate) fn is_tree(&self, arms: &[Arm<'s>], t: &TermRef) -> bool {
        self.inside.on && (arms.iter().any(|a| a.pattern.is_some()) || self.names_value(arms, t))
    }

    /// Whether the last of `arms` is a name for the value: none of a constructor (3.4).
    fn names_value(&self, arms: &[Arm<'s>], t: &TermRef) -> bool {
        let Some(Arm { ctor: Some(name), fields, pattern: None, .. }) = arms.last() else { return false };
        if !fields.is_empty() {
            return false;
        }
        let mut t = t;
        while let Term::Let { name, body, .. } = &**t {
            if !name.starts_with('%') {
                return false;
            }
            t = body;
        }
        match &**t {
            // Beside a nested pattern a new name is one for the value, also if a constructor has it, and so is that of a constructor with fields (3.4).
            Term::Match { scrut_ty: Some(ty), .. } => match self.ctor_of(ty, name) {
                None => true,
                Some(c) => {
                    arms.iter().any(|a| a.pattern.is_some()) && (self.is_new(name) || c.fields.iter().any(|f| f.mult != Mult::Ghost))
                }
            },
            _ => false,
        }
    }

    /// Whether `t` takes for each value of `on` the first of `arms` that matches it, and `of` accepts the bodies.
    pub(crate) fn tree(
        &mut self,
        (on, with): (&'p Expr<'s>, Option<&'p str>),
        arms: &'p [Arm<'s>],
        t: &TermRef,
        of: Ends<'_, 'p, 's, 'd>,
    ) -> bool {
        let mut tree = Tree {
            on,
            with,
            scope: self.names.len(),
            arms,
            named: self.names_value(arms, t),
            used: vec![false; arms.len()],
            places: vec![Place::default()],
            looks: false,
            open: false,
        };
        // A name alone that is no new one is a constructor, if each value then has an arm and each arm a value.
        if !tree.named && matches!(arms.last(), Some(Arm { ctor: Some(_), fields, .. }) if fields.is_empty()) {
            let (met, unsure) = (self.met(), self.unsure.len());
            tree.looks = true;
            self.branches(&mut tree, t, &mut |_, _, _| true);
            self.forget(&met);
            self.unsure.truncate(unsure);
            tree.named = tree.open || tree.used.last() == Some(&false);
            // The variable that has the value was not met.
            (tree.looks, tree.used, tree.places) = (false, vec![false; arms.len()], vec![Place::default()]);
        }
        self.branches(&mut tree, t, of) && tree.used.into_iter().all(|u| u)
    }

    fn branches(&mut self, tree: &mut Tree<'p, 's>, t: &TermRef, of: Ends<'_, 'p, 's, 'd>) -> bool {
        let first = (0..tree.arms.len()).map(|i| (i, tree.arm(i))).find(|(_, fits)| *fits != Fits::No);
        match first {
            None => {
                tree.open = true;
                return tree.looks;
            }
            Some((i, Fits::Yes)) => {
                tree.used[i] = true;
                if tree.looks {
                    return true;
                }
                return self.taken(tree, i, t, of);
            }
            _ => {}
        }
        if matches!(&**t, Term::Let { name, .. } if name.starts_with('%')) {
            return self.under_made_up(t, &mut |l, t| l.branches(tree, t, of));
        }
        let Term::Match { scrut, scrut_ty, eq_name, arms, .. } = &**t else { return false };
        if let Some((yes, no)) = two_arms(t).map(|(_, _, yes, no)| (yes, no)) {
            if let Some((at, literal)) = self.test(tree, scrut) {
                // Without its `with` an equation has no name in the text.
                let before = tree.places[at].clone();
                tree.places[at].literal = Some(literal.clone());
                let same = self.under_equation(eq_name.as_ref(), None, |l| l.branches(tree, yes, of));
                tree.places[at] = before.clone();
                tree.places[at].others.push(literal);
                let same = same && self.under_equation(eq_name.as_ref(), None, |l| l.branches(tree, no, of));
                tree.places[at] = before;
                return same;
            }
        }
        let Some(at) = self.place(tree, scrut) else { return false };
        // It is known already, so there is nothing to look at.
        if tree.places[at].ctor.is_some() {
            return false;
        }
        let with = tree.with.filter(|_| at == 0);
        let Some(ty) = scrut_ty else { return false };
        let Term::Global { name: data, .. } = head_of(ty) else { return false };
        for a in arms {
            let known = (tree.places.len(), tree.places[at].clone());
            let types = self.types_of_fields(Some(ty), &a.ctor);
            let mut fields = Vec::new();
            for i in 0..a.binders.len() {
                fields.push(tree.places.len());
                tree.places.push(Place { levels: vec![self.depth], ..Place::default() });
                self.bind("_", types.get(i).cloned().flatten().as_ref());
            }
            tree.places[at].ctor = Some((format!("{data}.{}", a.ctor).into(), a.ctor.clone(), fields));
            let same = self.under_equation(eq_name.as_ref(), with, |l| l.branches(tree, &a.body, of));
            self.unbind(a.binders.len());
            tree.places.truncate(known.0);
            tree.places[at] = known.1;
            if !same {
                return false;
            }
        }
        true
    }

    /// The place that `t` reads.
    fn place(&mut self, tree: &mut Tree<'p, 's>, t: &TermRef) -> Option<usize> {
        let level = match &**t {
            Term::Var { idx, .. } => self.depth.checked_sub(*idx as usize + 1),
            _ => None,
        };
        if let Some(at) = level.and_then(|level| tree.places.iter().position(|p| p.levels.contains(&level))) {
            return Some(at);
        }
        if self.given(&[], (tree.on, tree.scope), t) {
            // The variable can be of a refinement type, whose value is compared.
            let mut of = t.clone();
            while let Some(inner) = self.refined(&of) {
                of = inner;
            }
            if let Term::Var { idx, .. } = &*of {
                tree.places[0].levels.extend(self.depth.checked_sub(*idx as usize + 1));
            }
            return Some(0);
        }
        if let Some(level) = self.made_up_variable(t) {
            let mut at = None;
            let found = self.meets_value(level, |l, val| {
                at = l.place(tree, val);
                at.is_some()
            });
            return at.filter(|_| found);
        }
        let inner = self.refined(t)?;
        self.place(tree, &inner)
    }

    /// The place and the literal that the test `t` compares, `x == 5` or `Str.eq(x, "a")`.
    fn test(&mut self, tree: &mut Tree<'p, 's>, t: &TermRef) -> Option<(usize, Literal)> {
        let (head, args) = spine(t);
        let (Term::Global { name, .. }, [x, literal]) = (&*head, args.as_slice()) else { return None };
        let literal = match &**literal {
            Term::Str { bytes, .. } if **name == *STR_EQ => Literal::Text(bytes.to_vec()),
            _ if **name == *I64_EQ || self.is_equality(name, 2) => {
                Literal::Int(tree.numbers().into_iter().find(|n| is_literal(literal, *n))?)
            }
            _ => return None,
        };
        Some((self.place(tree, x)?, literal))
    }

    /// The body of the arm `i`, which matches.
    fn taken(&mut self, tree: &Tree<'p, 's>, i: usize, t: &TermRef, of: Ends<'_, 'p, 's, 'd>) -> bool {
        let arms: &'p [Arm<'s>] = tree.arms;
        let arm = &arms[i];
        let around = self.names.len();
        match &arm.pattern {
            Some(p) => self.name_places(tree, p, 0),
            None => {
                let fields = tree.places[0].ctor.as_ref().map_or(&[][..], |(.., f)| f);
                if arm.fields.len() > fields.len() {
                    return false;
                }
                for (n, at) in arm.fields.iter().zip(fields) {
                    self.name_place(tree, n, *at);
                }
                if let (Some(name), true, true) = (arm.ctor, tree.named, i + 1 == arms.len()) {
                    self.name_place(tree, name, 0);
                }
            }
        }
        // An owned value is put together again for its name.
        if let (Some(Means::Whole(w)), Term::Let { name, ty, val, body, run: Run::Here, .. }) =
            (self.names.last().map(|(_, m)| m.clone()), &**t)
        {
            let named = self.names.last().map_or("", |(n, _)| n);
            if **name == *named && self.is_whole(&w, val) {
                self.names.pop();
                self.bind(named, ty.as_ref());
                *self.values.last_mut().expect("just bound") = Some(val.clone());
                let same = self.branch(|l| of(l, &arm.body, body));
                self.unbind(1);
                self.names.truncate(around);
                return same;
            }
        }
        let same = self.branch(|l| of(l, &arm.body, t));
        self.names.truncate(around);
        same
    }

    fn name_places(&mut self, tree: &Tree<'p, 's>, p: &'p Pattern<'s>, at: usize) {
        match p {
            Pattern::Name(n) => self.name_place(tree, n, at),
            Pattern::Ctor(_, of) => {
                let fields = tree.places[at].ctor.as_ref().map_or(&[][..], |(.., f)| f);
                for (p, at) in of.iter().zip(fields) {
                    self.name_places(tree, p, *at);
                }
            }
            Pattern::Any | Pattern::Int(_) | Pattern::Text(_) => {}
        }
    }

    fn name_place(&mut self, tree: &Tree<'p, 's>, name: &'p str, at: usize) {
        let place = &tree.places[at];
        let means = match (place.levels.as_slice(), &place.ctor) {
            ([level], None) if at > 0 => Means::Variable(*level),
            _ => Means::Whole(Rc::new(tree.whole(at, Some((tree.on, tree.scope))))),
        };
        self.names.push((name, means));
    }
}

impl Tree<'_, '_> {
    /// The numbers in the patterns.
    fn numbers(&self) -> Vec<i64> {
        fn of(p: &Pattern, out: &mut Vec<i64>) {
            match p {
                Pattern::Int(n) => out.push(*n),
                Pattern::Ctor(_, all) => all.iter().for_each(|p| of(p, out)),
                _ => {}
            }
        }
        let mut out = Vec::new();
        self.arms.iter().filter_map(|a| a.pattern.as_ref()).for_each(|p| of(p, &mut out));
        out
    }
}
