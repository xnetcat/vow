//! How often each function of a program can be active at once on one stack, for `vow check --stack` and the size of
//! stacks (`vow_backend::stack`).
//!
//! Functions in no circle of calls are active once. For a circle the answer comes from the `decreases`
//! measures of its functions ([`Env::depth`]): a program without one is not bounded here, nor is a recursion on data, which is as
//! deep as the data.
//!
//! # Why the numbers are upper bounds
//!
//! A declaration can mention only itself and earlier ones. So the functions of a circle come from declarations of
//! which one, `g`, is mentioned by no other: the latest. A function that is replaced (5.15) stands for the one that is called there; no function
//! needs one that it replaces, so there is a latest one then, too. Only code in the text of `g` calls `g`. Take a call of `g` that
//! starts while others are active, and the latest of those, `B`. The call was made by `B` itself, one of its loops, or a lambda.
//!
//! - If it is `B`'s, the measure is at least 0 and less than that of `B`; that is what `decreases` proved. (The facts
//!   it used are those in scope where the call is written, and they are about the parameters of the activation that made
//!   the lambda.)
//! - If it is a lambda that an older activation made, `B` got it, because a function value is nowhere but in parameters: as
//!   an argument, or in one. Then the same measure may come twice. `g` is instantiated for the functions that it is
//!   passed, so this can be seen: a circle with such an instance has no bound ([`Nest::passes_itself`]).
//!
//! The members of a group (5.9) that call each other in a circle count as one `g`: the measure is less at each call of any of them.
//!
//! So at most `depth(g)` activations of `g` are active. Between two of them, before the first and
//! after the last, what runs is a way through the circle without `g`, whose circles are smaller; there are `depth(g) + 1`
//! such pieces, and in each the next declaration starts anew. A lambda of an older piece
//! reaches a later one only through the parameters of `g`, and then those of the function it calls, where the same check finds it.
//!
//! The measure counts the calls that take stack. If one instance of `g` is all there is, those that are the last thing it does
//! take none, and `Depth::inner` is right; otherwise each may be of another instance.
//!
//! A loop is a function that calls itself last, which is no call (`vow-ir`). The second version of a function
//! (`holes.rs`) counts as the first: each calls the other where that would have called itself.
//!
//! # Functions that are compiled as one
//!
//! Tail calls in a cycle become jumps in one function, the whole ([`super::jumps`]), and what was said above does not hold for it: a jump starts
//! one of its members, but no call does. So the numbers come from the program before that. A stack of the new program is one of the
//! old one without the calls that ended in a jump, so no member and nothing else is active more often than there. The whole is
//! called by its members only, and each of these is called where it was called other than last. So it is active at most as often as the
//! members in its circle together, and once more if the circle can be entered through another member. A loop of a member that
//! became a function of its own is active at most as often as the member was.
//!
//! In a circle without a whole every call is one that was there before, so it is counted like any other. If the calls of a cycle are all
//! jumps, the whole is in no circle and is active once, whatever its members `decrease`.

use std::collections::{BTreeSet, HashMap, HashSet};

use vow_backend::stack::{calls, circles, Called};
use vow_core::{Decl, Name, Span};
use vow_ir::{FuncId, Program};
use vow_kernel::{Depth, Env};

use super::compile::Replaced;
use super::funcs::Template;
use super::jumps::Joined;
use super::{walk_globals, Lowerer, Slot};

/// What a function of the lowered program was made for.
#[derive(Clone, Debug)]
pub(crate) enum Made {
    /// A declaration, with the templates of the functions that it is passed.
    For(Name, Vec<usize>),
    /// A loop in another function.
    Loop(FuncId),
    /// A lambda: the number of its template.
    Lambda(usize),
    /// A function of the allocator that is active at most so often at once.
    Runtime(u64),
}

/// The source of a function of the lowered program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Origin {
    /// The declaration, or the first by name if several have the same lambda.
    pub decl: Name,
    /// Where the declaration or the lambda is.
    pub span: Span,
}

/// How deep the calls of a program go.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Nesting {
    /// For [`vow_backend::Options::nested`]: how many calls of each function are active at once on one stack at most; 0: nobody knows.
    pub nested: Vec<u64>,
    /// `None` for what the compiler made.
    pub origins: Vec<Option<Origin>>,
}

/// What lowering knows about where its functions come from.
#[derive(Default)]
pub(crate) struct Sources {
    pub(crate) made: HashMap<FuncId, Made>,
    /// The functions in which the lambda of each template is written: the same may stand in several.
    pub(crate) written_in: Vec<BTreeSet<FuncId>>,
}

impl Sources {
    /// The declarations in whose text `f` is.
    pub(crate) fn decls(&self, f: FuncId) -> BTreeSet<Name> {
        let (mut out, mut seen, mut left) = (BTreeSet::new(), HashSet::new(), vec![f]);
        while let Some(f) = left.pop() {
            if !seen.insert(f) {
                continue;
            }
            match self.made.get(&f) {
                None | Some(Made::Runtime(_)) => {}
                Some(Made::For(name, _)) => {
                    out.insert(name.clone());
                }
                Some(Made::Loop(of)) => left.push(*of),
                Some(Made::Lambda(t)) => left.extend(&self.written_in[*t]),
            }
        }
        out
    }
}

struct Nest<'a> {
    env: &'a Env,
    replaced: &'a Replaced,
    sources: &'a Sources,
    templates: &'a [std::rc::Rc<Template>],
    /// The declarations in whose text each function is, sorted.
    text: Vec<Vec<Name>>,
    succ: Vec<Vec<u32>>,
    /// The functions that are second versions.
    second: HashSet<u32>,
    depths: HashMap<Name, Depth>,
    mentions: HashMap<Name, HashSet<Name>>,
    /// What was found out before some functions became one, and these.
    joined: Option<(&'a Nesting, &'a [Joined])>,
    nested: Vec<u64>,
}

impl Lowerer<'_> {
    /// `program` is what came out of this, and `same` its functions that are second versions, with the first. `joined`: the answer for the program
    /// before tail calls became jumps, and the functions that it has not.
    pub(crate) fn nesting(
        (env, replaced): (&Env, &Replaced),
        sources: &Sources,
        templates: &[std::rc::Rc<Template>],
        program: &Program,
        same: &[(FuncId, FuncId)],
        joined: Option<(&Nesting, &[Joined])>,
    ) -> Nesting {
        let n = program.funcs.len();
        let mut sources_of = Sources { made: sources.made.clone(), written_in: sources.written_in.clone() };
        for (second, first) in same {
            if let Some(m) = sources.made.get(first) {
                sources_of.made.insert(*second, m.clone());
            }
        }
        let succ = program.funcs.iter().enumerate().map(|(i, f)| {
            let mut out = Vec::new();
            calls(&f.body, FuncId(i as u32), &mut |c| match c {
                Called::Here(g) | Called::Beside(g) => out.push(g.0),
                Called::Thread(_) | Called::Import(_) => {}
            });
            out
        });
        let succ = succ.collect();
        let mut nest = Nest {
            env,
            replaced,
            sources: &sources_of,
            templates,
            text: Vec::new(),
            succ,
            second: same.iter().map(|(second, _)| second.0).collect(),
            depths: HashMap::new(),
            mentions: HashMap::new(),
            joined,
            nested: vec![1; n],
        };
        nest.text = (0..n).map(|i| sources_of.decls(FuncId(i as u32)).into_iter().collect()).collect();
        let all: Vec<u32> = (0..n as u32).collect();
        nest.count(&all, 1);
        let origins = (0..n).map(|i| nest.origin(i)).collect();
        Nesting { nested: nest.nested, origins }
    }
}

impl Nest<'_> {
    /// The function of the program before the jumps that says where `i` comes from. Of the members of a whole it is one without a bound, if there is one:
    /// that is the reason why the whole has none.
    fn first_was(&self, i: usize) -> usize {
        let Some((before, made)) = self.joined.filter(|(before, _)| i >= before.nested.len()) else { return i };
        for j in made {
            if let Some((_, m)) = j.rounds.iter().find(|(r, _)| r.0 as usize == i) {
                return m.0 as usize;
            }
            if j.whole.0 as usize == i {
                let known = |m: &&FuncId| before.origins[m.0 as usize].is_some();
                let least = j.members.iter().filter(known).min_by_key(|m| before.nested[m.0 as usize] != 0);
                return least.map_or(i, |m| m.0 as usize);
            }
        }
        i
    }

    /// The numbers for a circle with a whole in it.
    fn carried(&self, group: &[u32], before: &Nesting, made: &[Joined]) -> Vec<u64> {
        // 0 stands for "nobody knows".
        let was = |f: u32| before.nested[f as usize];
        let number = |i: &u32| {
            if (*i as usize) < before.nested.len() {
                return Some(was(*i));
            }
            made.iter().find_map(|j| {
                if j.whole.0 != *i {
                    return j.rounds.iter().find(|(r, _)| r.0 == *i).map(|(_, m)| was(m.0));
                }
                let (inside, outside): (Vec<u32>, Vec<u32>) = j.members.iter().map(|m| m.0).partition(|m| group.contains(m));
                let sum = inside.iter().try_fold(u64::from(!outside.is_empty()), |sum, m| match was(*m) {
                    0 => None,
                    n => sum.checked_add(n),
                });
                Some(sum.unwrap_or(0))
            })
        };
        group.iter().map(|i| number(i).unwrap_or(0)).collect()
    }

    fn origin(&self, i: usize) -> Option<Origin> {
        let i = self.first_was(i);
        let decl = self.text[i].first()?.clone();
        let span = match self.sources.made.get(&FuncId(i as u32)) {
            Some(Made::Lambda(t)) => self.templates[*t].span,
            _ => self.env.decl(&decl).map_or(Span::NONE, |d| match d {
                Decl::Rec(r) => r.members().find(|f| f.name == decl).map_or(r.span, |f| f.span),
                d => d.span(),
            }),
        };
        Some(Origin { decl, span })
    }

    /// The declaration that `i` is an instance of, if it is one.
    fn instance_of(&self, i: u32) -> Option<&Name> {
        match self.sources.made.get(&FuncId(i)) {
            Some(Made::For(name, _)) => Some(name),
            _ => None,
        }
    }

    /// Whether the instance `i` of `name` is passed a function that is written in `name`, or one that has one.
    fn passes_itself(&self, i: u32, name: &Name) -> bool {
        let Some(Made::For(_, passed)) = self.sources.made.get(&FuncId(i)) else { return true };
        let (mut left, mut seen) = (passed.clone(), HashSet::new());
        while let Some(t) = left.pop() {
            if !seen.insert(t) {
                continue;
            }
            if self.sources.written_in[t].iter().any(|f| self.text[f.0 as usize].contains(name)) {
                return true;
            }
            left.extend(self.templates[t].entries.iter().filter_map(|e| match &e.slot {
                Slot::Func(f) => Some(f.template),
                _ => None,
            }));
        }
        false
    }

    /// Whether the declaration `a` mentions `b`, or a function that `b` is called for.
    fn mentions(&mut self, a: &Name, b: &Name) -> bool {
        let (env, replaced) = (self.env, self.replaced);
        let of = self.mentions.entry(a.clone()).or_insert_with(|| {
            let mut out = HashSet::new();
            if let Some(Decl::Fn(f)) = env.decl(a) {
                walk_globals(&f.body, &mut |g| {
                    out.insert(replaced.get(&g.into()).clone());
                });
            }
            out
        });
        of.contains(b)
    }

    /// The number for each of `nodes` when only these call each other, and all of it happens `times` times on one stack.
    fn count(&mut self, nodes: &[u32], times: u64) {
        let place: HashMap<u32, u32> = nodes.iter().enumerate().map(|(k, i)| (*i, k as u32)).collect();
        let succ: Vec<Vec<u32>> =
            nodes.iter().map(|i| self.succ[*i as usize].iter().filter_map(|g| place.get(g).copied()).collect()).collect();
        for group in circles(&succ) {
            let circle = group.len() > 1 || succ[group[0]].contains(&(group[0] as u32));
            let group: Vec<u32> = group.iter().map(|k| nodes[*k]).collect();
            if !circle {
                self.nested[group[0] as usize] = times;
                continue;
            }
            if let Some((before, made)) = self.joined.filter(|(_, made)| made.iter().any(|j| group.contains(&j.whole.0))) {
                // It is not a part of another one: only a circle without a whole is taken apart.
                let numbers = self.carried(&group, before, made);
                group.iter().zip(numbers).for_each(|(i, n)| self.nested[*i as usize] = n);
                continue;
            }
            let runtime = |i: &u32| match self.sources.made.get(&FuncId(*i)) {
                Some(Made::Runtime(n)) => Some(*n),
                _ => None,
            };
            if let Some(active) = group.iter().map(runtime).collect::<Option<Vec<u64>>>() {
                group.iter().zip(active).for_each(|(i, n)| self.nested[*i as usize] = times.checked_mul(n).unwrap_or(0));
                continue;
            }
            let Some((latest, depth)) = self.latest(&group) else {
                group.iter().for_each(|i| self.nested[*i as usize] = 0);
                continue;
            };
            let (own, rest): (Vec<u32>, Vec<u32>) = group.iter().partition(|i| self.instance_of(**i).is_some_and(|n| latest.contains(n)));
            // 0 stands for "nobody knows", which is right for a number that does not fit as well.
            own.iter().for_each(|i| self.nested[*i as usize] = times.checked_mul(depth).unwrap_or(0));
            match depth.checked_add(1).and_then(|d| d.checked_mul(times)) {
                Some(times) => self.count(&rest, times),
                None => rest.iter().for_each(|i| self.nested[*i as usize] = 0),
            }
        }
    }

    /// The declaration of a circle that no other one in it mentions, or the members of a group that only each other mention, and how many of
    /// their calls are active at most.
    fn latest(&mut self, group: &[u32]) -> Option<(Vec<Name>, u64)> {
        let decls: BTreeSet<Name> = group.iter().flat_map(|i| self.text[*i as usize].iter().cloned()).collect();
        let mut free: Vec<Vec<Name>> = Vec::new();
        for a in &decls {
            // Two declarations mention each other only in a group.
            let of: Vec<Name> = decls.iter().filter(|b| a == *b || self.env.call_each_other(a, b)).cloned().collect();
            if !free.contains(&of) && !decls.iter().any(|b| !of.contains(b) && of.iter().any(|a| self.mentions(b, a))) {
                free.push(of);
            }
        }
        let [latest] = &free[..] else { return None };
        let own: Vec<u32> = group.iter().copied().filter(|i| self.instance_of(*i).is_some_and(|n| latest.contains(n))).collect();
        if own.is_empty() || own.iter().any(|i| latest.iter().any(|n| self.passes_itself(*i, n))) {
            return None;
        }
        let env = self.env;
        let depth = *self.depths.entry(latest[0].clone()).or_insert_with(|| env.depth(&latest[0]));
        let one = own.iter().filter(|i| !self.second.contains(i)).count() == 1;
        (if one { depth.inner } else { depth.all }).map(|d| (latest.clone(), d))
    }
}
