//! Whether a proc ends (docs/LANGUAGE.md 5.12).
//!
//! `check.rs` has proved what the measures need: each `continue` of a loop with a measure makes it smaller, and so does each call
//! of a proc with a measure by itself or by another member of its group, which leaves it at least 0. Here the finished body is
//! read once more for everything else that may go on for ever.
//!
//! # Why this is right
//!
//! The claim about a proc is: if the procs that are passed to it end, it does a finite number of steps. By induction on
//! the declarations, those that a body mentions are known to end, or are members of its group. Which members call each other in a circle is
//! read from the bodies ([`Group`]). What is on no circle with the proc comes before it in the order of the circles, so that the induction
//! covers it, too. On a circle each call makes a measure smaller, so there are finitely many calls in one another. A measure says nothing
//! about the loops of a member; so each call of one also needs the claim of that member, for which its own body is looked at. An `i64` cannot get
//! smaller for ever, so a loop with a measure has finitely many rounds. The
//! types of procs that are passed are built from smaller ones, so passing them around makes no circle. What does make one is
//! a store: a function in a channel can take itself out of it. So calling, and freeing, a stored function has no end that
//! anyone knows. What is outside of the program, C or the host of a page, may keep a proc that it got or call an `export`, so what calls
//! it has no known end either. A lambda belongs to the body that it is in: what it mentions counts there.

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use vow_core::builtins::I64_SUB;
use vow_core::{Decl, Ends, ExternDecl, FnDecl, FnKind, Link, Name, Rounds, Span, Term};

use crate::globals::Globals;
use crate::structural;
use crate::term_util::walk;

/// The builtins that run a function out of a store.
const RUNS_A_STORED_ONE: [&str; 4] = ["fun.call", "fun.run", "fun.drop", "fun.drop_once"];

const SELF: &str = "hint: say what gets smaller at each such call: `ends by n`";
const GROUP: &str = "hint: each proc of the circle needs `ends by` with a number that gets smaller at each call around the circle";
const CALLED: &str = "hint: `ends` on that proc says why it may";
const LOOP: &str = "hint: no variable of it gets smaller, or larger, in every round; say what does with `ends by` in front of its body";

/// A place in a body that may go on for ever.
#[derive(Clone, Debug)]
pub struct Endless {
    pub span: Span,
    /// What is there, as in "it `calls itself`".
    pub what: String,
    /// It is a loop that says `forever`, or a call of a proc that has one.
    pub forever: bool,
    /// What would show an end.
    pub hint: &'static str,
}

/// Which members of a `rec` call which, and what they say.
#[derive(Clone, Debug, Default)]
pub(crate) struct Group {
    number: HashMap<Name, usize>,
    members: Vec<Member>,
}

#[derive(Clone, Debug)]
struct Member {
    name: Name,
    measured: bool,
    ends: Ends,
    /// The members whose bodies mention this one.
    callers: Vec<usize>,
    /// The members that its body mentions.
    calls: Vec<usize>,
}

/// The numbers of the members that the body of `f` mentions, in their order.
fn called(number: &HashMap<Name, usize>, f: &FnDecl) -> Vec<usize> {
    let mut out = BTreeSet::new();
    walk(&f.body, 0, &mut |t, _| {
        if let Term::Global { name, .. } = t {
            out.extend(number.get(name));
        }
    });
    out.into_iter().collect()
}

impl Group {
    pub(crate) fn new(fns: &[&FnDecl]) -> Group {
        let number: HashMap<Name, usize> = fns.iter().zip(0..).map(|(f, i)| (f.name.clone(), i)).collect();
        let member = |f: &&FnDecl| Member {
            name: f.name.clone(),
            measured: f.decreases.is_some(),
            ends: f.ends,
            callers: Vec::new(),
            calls: called(&number, f),
        };
        let mut members: Vec<Member> = fns.iter().map(member).collect();
        let calls: Vec<(usize, usize)> = members.iter().zip(0..).flat_map(|(m, i)| m.calls.iter().map(move |c| (*c, i))).collect();
        for (to, from) in calls {
            if let Some(m) = members.get_mut(to) {
                m.callers.push(from);
            }
        }
        Group { number, members }
    }

    /// Adds the calls in `other`, which has some of the same members.
    pub(crate) fn add(&mut self, other: &Group) {
        let here = |i: &usize| other.members.get(*i).and_then(|m| self.number.get(&m.name)).copied();
        let calls: Vec<(usize, usize)> = other
            .members
            .iter()
            .zip(0..)
            .filter_map(|(m, i)| Some((here(&i)?, m)))
            .flat_map(|(from, m)| m.calls.iter().filter_map(here).map(move |to| (from, to)).collect::<Vec<_>>())
            .collect();
        for (from, to) in calls {
            let Some(m) = self.members.get_mut(from) else { continue };
            let Err(at) = m.calls.binary_search(&to) else { continue };
            m.calls.insert(at, to);
            if let Some(m) = self.members.get_mut(to) {
                m.callers.push(from);
            }
        }
    }

    /// The members from which calls lead to `name`, each with the one that it calls on the shortest way there. Those that `name` calls itself
    /// are on a circle with it.
    fn before(&self, name: &str) -> HashMap<usize, usize> {
        self.reach(name, |m| &m.callers)
    }

    /// The members that `next` leads to from `name`, each with the one that it was found from.
    fn reach(&self, name: &str, next: impl Fn(&Member) -> &[usize]) -> HashMap<usize, usize> {
        let mut found = HashMap::new();
        let mut open: VecDeque<usize> = self.number.get(name).copied().into_iter().collect();
        while let Some(at) = open.pop_front() {
            for n in self.members.get(at).map_or(&[][..], &next) {
                found.entry(*n).or_insert_with(|| {
                    open.push_back(*n);
                    at
                });
            }
        }
        found
    }

    /// The names of the members on a circle with `name`, itself among them if it is on one.
    pub(crate) fn circle(&self, name: &str) -> HashSet<&Name> {
        let after = self.reach(name, |m| &m.calls);
        let both = self.before(name).into_keys().filter(|n| after.contains_key(n));
        both.filter_map(|n| self.members.get(n)).map(|m| &m.name).collect()
    }

    /// The numbers of the members, each after those that it calls and that are on no circle with it: from these lead more members to it.
    pub(crate) fn order(&self) -> Vec<usize> {
        let mut order: Vec<(usize, usize)> = self.members.iter().zip(0..).map(|(m, i)| (self.before(&m.name).len(), i)).collect();
        order.sort_by_key(|(n, i)| (std::cmp::Reverse(*n), *i));
        order.into_iter().map(|(_, i)| i).collect()
    }

    pub(crate) fn is(&self, number: usize, name: &str) -> bool {
        self.number.get(name) == Some(&number)
    }

    /// `name`, whose body was looked at, ends as `ends` says.
    pub(crate) fn settled(&mut self, name: &str, ends: Ends) {
        if let Some(m) = self.number.get(name).and_then(|n| self.members.get_mut(*n)) {
            m.ends = ends;
        }
    }

    /// The way from `from` to `to` as a text: "`b`, which calls `c`, which calls it again".
    fn way(&self, before: &HashMap<usize, usize>, from: usize, to: usize) -> String {
        let (mut out, mut at) = (String::new(), from);
        // Longer ones say nothing to a reader.
        for _ in 0..4 {
            if at == to {
                return out + "it again";
            }
            let Some((m, next)) = self.members.get(at).zip(before.get(&at)) else { break };
            out.push_str(&format!("`{}`, which calls ", m.name));
            at = *next;
        }
        out + "others until one calls it again"
    }
}

/// What the proc `name` says about its end; `None` if it is no proc. What it says itself counts for one that failed: its error is enough.
fn said(globals: &Globals, name: &str) -> Option<Ends> {
    let g = globals.get(name)?;
    match g.decl.as_deref() {
        Some(Decl::Fn(f)) if f.kind == FnKind::Proc => Some(f.ends),
        Some(Decl::Extern(e)) if e.kind == FnKind::Proc => {
            let stored = e.link == Link::Builtin && RUNS_A_STORED_ONE.contains(&name);
            Some(if stored || e.link != Link::Builtin { Ends::Unsaid } else { Ends::Always })
        }
        _ => None,
    }
}

/// Who has the function `name` that is not in the program.
fn outside(globals: &Globals, name: &str) -> Option<&'static str> {
    match globals.get(name).and_then(|g| g.decl.as_deref()) {
        Some(Decl::Extern(ExternDecl { link: Link::C(_), .. })) => Some("a function of C"),
        Some(Decl::Extern(ExternDecl { link: Link::Import { .. }, .. })) => Some("a function of the host"),
        _ => None,
    }
}

/// The places in `f`, a proc that checked, that may go on for ever. `group` is that of `f`, or empty.
pub(crate) fn endless(globals: &Globals, f: &FnDecl, group: &Group) -> Vec<Endless> {
    let before = group.before(&f.name);
    let it = group.number.get(&f.name).copied();
    let measured = f.decreases.is_some();
    // One that calls itself alone and takes its argument apart needs no measure, as a `fn`.
    let alone = group.circle(&f.name).iter().all(|n| **n == f.name);
    let apart = !measured && alone && matches!(structural::find_rec_arg(&f.name, f.params.len(), &f.body), Ok(Some(_)));
    let mut found = Vec::new();
    walk(&f.body, 0, &mut |t, _| match t {
        Term::Global { name, span } => {
            let itself = *name == f.name;
            let member = group.number.get(name).and_then(|n| Some((*n, group.members.get(*n)?)));
            // It is called from here. So it is on a circle if a way leads back.
            let circle = member.filter(|(n, _)| before.contains_key(n));
            let (what, forever, hint) = if itself {
                if apart || measured {
                    return;
                }
                (format!("calls itself (`{name}`)"), false, SELF)
            } else if let Some((n, _)) = circle.filter(|(_, m)| !(measured && m.measured)) {
                (format!("calls {}", group.way(&before, n, it.unwrap_or(n))), false, GROUP)
            } else {
                match member.map(|(_, m)| m.ends).or_else(|| said(globals, name)) {
                    None | Some(Ends::Always) => return,
                    Some(Ends::Forever) => (format!("calls `{name}`, which goes on `forever`"), true, ""),
                    Some(Ends::Unsaid) if RUNS_A_STORED_ONE.contains(&&**name) => (format!("runs a stored function (`{name}`)"), false, ""),
                    Some(Ends::Unsaid) => match outside(globals, name) {
                        Some(who) => (format!("calls `{name}`, {who}, which may call back"), false, ""),
                        None => (format!("calls `{name}`, which may go on for ever"), false, CALLED),
                    },
                }
            };
            found.push(Endless { span: *span, what, forever, hint });
        }
        Term::Loop { ends: Rounds::Unsaid, span, .. } => {
            found.push(Endless { span: *span, what: "has a loop without a measure".into(), forever: false, hint: LOOP });
        }
        Term::Loop { ends: Rounds::Forever, span, .. } => {
            found.push(Endless { span: *span, what: "has a loop that goes on `forever`".into(), forever: true, hint: "" });
        }
        _ => {}
    });
    found
}

/// What the kernel writes down for `f`, or the first place that is against what `f` says.
pub(crate) fn settle(f: &FnDecl, open: Vec<Endless>) -> Result<Ends, Endless> {
    let unknown = open.iter().position(|o| !o.forever);
    let against = match f.ends {
        Ends::Unsaid if unknown.is_some() => return Ok(Ends::Unsaid),
        Ends::Unsaid => return Ok(if open.is_empty() { Ends::Always } else { Ends::Forever }),
        Ends::Always => unknown.or((!open.is_empty()).then_some(0)),
        Ends::Forever => unknown,
    };
    match against.and_then(|i| open.into_iter().nth(i)) {
        Some(o) => Err(o),
        None => Ok(f.ends),
    }
}

/// `-1 - x`, which gets smaller when `x` gets larger and never overflows.
pub(crate) fn from_above(x: vow_core::TermRef) -> vow_core::TermRef {
    use crate::term_util::mk;
    let of = Span::NONE;
    let minus = mk(Term::Global { name: I64_SUB.into(), span: of });
    let first = mk(Term::App { fun: minus, arg: mk(Term::Int { value: -1, span: of }), span: of });
    mk(Term::App { fun: first, arg: x, span: of })
}
