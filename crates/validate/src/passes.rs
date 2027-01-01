//! Whether the passes of the optimiser have kept what a function does.
//!
//! [`check`] gets the graph of a function as it was before them and as it goes to the register allocator, and refuses it unless it finds that
//! each run of the new graph does what the one of the old graph with the same arguments does: the same calls with the same arguments in the
//! same order, the same in the memory at each of them and at the end, the same results, the same end of the program. It reads and writes nothing
//! that the old one does not.
//!
//! It is told little ([`Hints`]), and nothing of that is taken for granted: for a block with several ways to it which block of the old graph it was,
//! and for a parameter that has no name in the old graph what its value is there.

/// Marks a rule: a step by which a term gets another form than that in which it was computed, or something is known of it. `every.rs` finds all
/// marks in the source and tries each rule on numbers. A rule without a mark fails its test, too.
macro_rules! rule {
    () => {
        rule!(())
    };
    ($what:expr) => {{
        #[cfg(test)]
        super::every::used(file!(), line!());
        $what
    }};
}

mod bits;
mod direct;
#[cfg(test)]
mod every;
mod facts;
#[cfg(test)]
mod graphs;
mod known;
#[cfg(test)]
mod large;
#[cfg(test)]
mod numbers;
#[cfg(test)]
mod rules;
mod sem;
mod settle;
mod shape;
mod terms;
#[cfg(test)]
mod tries;
mod walk;
mod wide;

use crate::{Arg, Function, Value};
pub use settle::{compare, settle, unknown, Passed};
use shape::{edges, Shape, NO};
use std::collections::HashMap;
use terms::Map;
use walk::{Apart, Both, Stop, Walk};

/// Where a block of the new graph is in the old one.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Was {
    /// Nobody knows. It does not matter if one edge only leads to it.
    #[default]
    Nothing,
    Block(u32),
    /// It is new, and in front of this one.
    Before(u32),
    /// It is new, and where the loop that begins with this block is entered.
    Entry(u32),
    /// It goes on behind the definition of this value.
    Behind(Value),
}

/// A value of one of the graphs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    /// What the value of the old graph is there, in this turn of the loop.
    Old(Value),
    /// One of the new graph that does not change in the loop.
    New(Value),
}

/// What a parameter of a block of the new graph is, in values of the old one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Claim {
    Same(Value),
    /// The sum of these, each times a constant, and a constant.
    Sum(Vec<(Part, u64)>, u64),
    /// So many bytes of the memory at such an address.
    Load(Vec<(Part, u64)>, u64, u8),
    Pair(Box<[Claim; 2]>),
    /// The float of 32 bits nearest to it, which has mostly the same value: that is looked at, too.
    Short(Value),
}

/// What the passes say.
#[derive(Clone, Debug, Default)]
pub struct Said {
    /// For each block of the new graph.
    pub was: Vec<Was>,
    pub claims: Vec<(Value, Claim)>,
    /// Between which numbers parameters of blocks lie, in either graph.
    pub ranges: Vec<(Value, Ends)>,
    /// The same for values of the old graph that are loaded. This is not checked: it is how the program keeps its data.
    pub loads: Vec<(Value, Ends)>,
    /// Which function this is.
    pub own: u32,
    /// The same for the parameters of the function and its results: all calls keep to it. None are there if nothing is known.
    pub params: Vec<Ends>,
    pub results: Vec<Ends>,
    /// And for the functions that it calls.
    pub calls: Vec<(u32, Vec<Ends>, Vec<Ends>)>,
    /// The passes knew nothing of these numbers. So it has to be the same without them, and they only say what it has to keep.
    pub untold: bool,
}

/// The least number and the greatest one.
pub type Ends = (i64, i64);

/// Nothing is said of a number that lies there.
const ANYWHERE: Ends = (i64::MIN, i64::MAX);

/// The same and what follows from the shape of the new graph.
struct Hints {
    was: Vec<Was>,
    /// The block of the old graph that each block is, and the instruction in it.
    at: Vec<Option<(u32, u32)>>,
    /// Whether a block begins within this one of the old graph.
    behind: Vec<bool>,
    children: Children,
    /// Whether an edge from behind leads to a block, and whether something is written in what that edge comes back from.
    loops: Vec<bool>,
    writes: Vec<bool>,
    /// Some loop has several blocks by which it is entered.
    crossed: bool,
    ranges: Map<Value, Ends>,
    loads: Map<Value, Ends>,
}

/// For each block those that it dominates, and no other one between.
struct Children {
    from: Vec<u32>,
    all: Vec<u32>,
}

impl Children {
    fn new(shape: &Shape) -> Children {
        let n = shape.above.len();
        let mut from = vec![0; n + 1];
        shape.order.iter().filter(|b| shape.above[**b as usize] != NO).for_each(|b| from[shape.above[*b as usize] as usize + 1] += 1);
        (0..n).for_each(|k| from[k + 1] += from[k]);
        let mut at = from.clone();
        let mut all = vec![0; from[n] as usize];
        for b in shape.order.iter().filter(|b| shape.above[**b as usize] != NO) {
            let a = shape.above[*b as usize] as usize;
            all[at[a] as usize] = *b;
            at[a] += 1;
        }
        Children { from, all }
    }

    fn of(&self, b: u32) -> &[u32] {
        &self.all[self.from[b as usize] as usize..self.from[b as usize + 1] as usize]
    }
}

impl Function {
    fn insts(&self) -> usize {
        self.blocks.iter().map(|b| b.insts.len() + 1).sum()
    }
}

impl Hints {
    fn was(&self, b: u32) -> Was {
        self.was.get(b as usize).copied().unwrap_or_default()
    }

    fn at(&self, b: u32) -> Option<(u32, u32)> {
        self.at.get(b as usize).copied().flatten()
    }
}

/// What functions take for granted of each other ([`Said::params`], [`Said::results`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Promise {
    /// That this argument of all calls of this function is no less, or no more, than it is said.
    Param(u32, u32, End),
    /// That this one of its results is.
    Result(u32, u32, End),
}

/// One end of where a number lies.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum End {
    Least,
    Greatest,
}

/// The promises that a comparison depends on: without the others it comes out the same.
#[derive(Clone, Debug)]
pub enum Used {
    All,
    /// Each with the least end, for both.
    These(Vec<Promise>),
}

impl Promise {
    /// That of the other end of the same number, or this one: the least one of both.
    fn least(self) -> Promise {
        match self {
            Promise::Param(f, k, _) => Promise::Param(f, k, End::Least),
            Promise::Result(f, k, _) => Promise::Result(f, k, End::Least),
        }
    }
}

impl Used {
    fn by_any<'u>(all: impl Iterator<Item = &'u Used>) -> Used {
        let mut sum = Vec::new();
        for used in all {
            match used {
                Used::All => return Used::All,
                Used::These(some) => sum.extend(some),
            }
        }
        sum.sort_unstable();
        sum.dedup();
        Used::These(sum)
    }

    /// Whoever needs something needs what that depends on.
    fn with<'u>(self, given: impl Iterator<Item = &'u (Promise, Vec<Promise>)>) -> Used {
        let Used::These(mut all) = self else { return Used::All };
        let mut by: HashMap<Promise, Vec<Promise>> = HashMap::new();
        given.for_each(|(p, needs)| by.entry(p.least()).or_default().extend(needs));
        let mut next = all.clone();
        while let Some(p) = next.pop() {
            // What was looked at is not there any more.
            for n in by.remove(&p).into_iter().flatten().filter(|n| *n != p) {
                all.push(n);
                next.push(n);
            }
        }
        all.sort_unstable();
        all.dedup();
        Used::These(all)
    }

    fn has(&self, p: Promise) -> bool {
        match self {
            Used::All => true,
            Used::These(all) => all.binary_search(&p.least()).is_ok(),
        }
    }
}

/// Each end of `ends` of which something is said, alone.
fn ends_of((lo, hi): Ends) -> impl Iterator<Item = (End, Ends)> {
    let ends = [(End::Least, (lo, i64::MAX)), (End::Greatest, (i64::MIN, hi))];
    ends.into_iter().filter(|(_, e)| *e != ANYWHERE)
}

/// A function that was made with fewer passes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Fewer {
    pub function: u32,
    /// Whoever calls [`settle`] puts it there.
    pub name: String,
    /// What was different in each try before the last one.
    pub why: Vec<String>,
}

/// How much was compared.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Compared {
    pub functions: usize,
    /// Instructions of the old graph and of the new one.
    pub before: usize,
    pub after: usize,
    /// The steps that were taken in the old one, and how often a function was begun once more.
    pub steps: usize,
    pub again: usize,
    /// The functions that whoever made them made with fewer passes, since the first result could not be followed.
    pub fewer: Vec<Fewer>,
    /// Those of which nobody knows whether the passes kept what they do, since that took too long even with the fewest passes. They are not in
    /// the numbers above.
    pub unknown: usize,
}

impl Compared {
    pub const NOTHING: Compared = Compared { functions: 0, before: 0, after: 0, steps: 0, again: 0, fewer: Vec::new(), unknown: 0 };
}

/// Where the graphs differ.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Difference {
    /// The block of the new graph and the instruction in it.
    pub at: (u32, u32),
    pub message: String,
    /// The comparison was not finished, since it took too long or is at fault itself. So nobody knows whether they differ.
    pub unfinished: bool,
}

impl Difference {
    pub fn new(message: impl Into<String>) -> Difference {
        Difference { at: (0, 0), message: message.into(), unfinished: false }
    }

    pub fn unfinished(message: impl Into<String>) -> Difference {
        Difference { unfinished: true, ..Difference::new(message) }
    }
}

/// [`walk`] has flags above the numbers of values.
const MOST_VALUES: usize = 1 << 28;

/// How often it may turn out that something is not the same on all ways to a block.
const TURNS: usize = 60;

/// How many terms may be looked at for a function, and for each of its instructions. Most functions take some hundred for each. It is counted and not
/// measured, so that the same program is built in the same way everywhere.
const WORK: u64 = 8_000_000;
const WORK_FOR_EACH: u64 = 4_000;

/// Whether an edge leads back to a block that does not dominate where it comes from.
fn crossed(f: &Function, shape: &Shape) -> bool {
    let to = |b: u32| edges(&f.blocks[b as usize].end).iter().map(|e| e.to);
    shape.order.iter().any(|b| to(*b).any(|t| shape.back(*b, t) && !shape.dominates(t, *b)))
}

/// Where a block was in the old graph, if it has such a place.
fn place(old: &Function, shape: &Shape, was: Was) -> Option<(u32, u32)> {
    let k = |block: &crate::Block, v| block.insts.iter().position(|i| i.results.contains(&v));
    let (o, k) = match was {
        Was::Nothing => return None,
        Was::Block(o) | Was::Before(o) | Was::Entry(o) => (o, 0),
        Was::Behind(v) => old.blocks.iter().zip(0..).find_map(|(block, o)| k(block, v).map(|k| (o, k as u32 + 1)))?,
    };
    // No way leads to some.
    shape.place.get(o as usize).is_some_and(|p| *p != NO).then_some((o, k))
}

/// What an instruction uses.
fn uses(i: &crate::Inst) -> impl Iterator<Item = Arg> + '_ {
    let access = match &i.memory {
        crate::Memory::Access(a) | crate::Memory::Address(a) => [Some(a.base), Some(a.index), a.value],
        _ => [None; 3],
    };
    i.args.iter().copied().chain(access.into_iter().flatten())
}

/// What the end of a block uses, with what it gives to other blocks.
fn ends(end: &crate::End) -> impl Iterator<Item = Arg> + '_ {
    let asks = match end {
        crate::End::Branch { args, edges: _, known: _, test: _, real: _ } | crate::End::Ret(args) | crate::End::Tail(_, args) => args,
        crate::End::Switch { arg, edges: _, exact: _ } | crate::End::Exit(arg) => std::slice::from_ref(arg),
        crate::End::Jump(_) => &[],
    };
    asks.iter().chain(edges(end).iter().flat_map(|e| &e.args)).copied()
}

/// Whether as many values have as many words each, one by one.
fn alike_in_size([old, new]: [&Function; 2], [a, b]: [&[Value]; 2]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| old.words.get(*a as usize) == new.words.get(*b as usize))
}

/// Each value has one definition, which comes before whatever uses it, on all ways. And no edge leads to the first block.
fn is_sound(f: &Function, shape: &Shape) -> Result<(), Difference> {
    let wrong = |b: u32, k: usize, message: String| Err(Difference { at: (b, k as u32), ..Difference::new(message) });
    if shape.into[0] > 0 {
        return wrong(0, 0, "an edge leads to its first block".into());
    }
    // They may be those of the function.
    if let Some(v) = f.blocks[0].params.iter().find(|v| !f.params.contains(v)) {
        return wrong(0, 0, format!("nobody gives value {v} to its first block"));
    }
    // The block of each and the first instruction that may use it.
    let mut home = vec![(NO, 0); f.words.len()];
    for v in &f.params {
        match home.get_mut(*v as usize) {
            Some(home) if home.0 == NO => *home = (0, 0),
            _ => return wrong(0, 0, format!("parameter {v} is defined twice")),
        }
    }
    for b in &shape.order {
        let block = &f.blocks[*b as usize];
        let results = block.insts.iter().zip(1..).flat_map(|(i, k)| i.results.iter().map(move |v| (*v, k)));
        let params = block.params.iter().filter(|_| *b != 0).map(|v| (*v, 0));
        for (v, k) in params.chain(results) {
            match home.get_mut(v as usize) {
                Some(home) if home.0 == NO => *home = (*b, k),
                _ => return wrong(*b, k, format!("value {v} is defined twice")),
            }
        }
    }
    for b in &shape.order {
        let block = &f.blocks[*b as usize];
        let known = |a: Arg, k: usize| match a {
            Arg::Const(_) => true,
            Arg::Value(v) => {
                home.get(v as usize).is_some_and(|(h, from)| *h != NO && if h == b { *from <= k } else { shape.dominates(*h, *b) })
            }
        };
        for (k, i) in block.insts.iter().enumerate() {
            if !uses(i).all(|a| known(a, k)) {
                return wrong(*b, k, "it uses a value that is not there on all ways".into());
            }
            if !wide::fits(f, i) {
                return wrong(*b, k, "a value has another size than the instruction gives or takes".into());
            }
        }
        let k = block.insts.len();
        if !ends(&block.end).all(|a| known(a, k)) {
            return wrong(*b, k, "it uses a value that is not there on all ways".into());
        }
        for e in edges(&block.end) {
            let params = &f.blocks[e.to as usize].params;
            if e.args.len() != params.len() {
                return wrong(*b, k, "an edge gives a block another number of values than it takes".into());
            }
            let words = |a: &Arg| if let Arg::Value(v) = a { f.words[*v as usize] } else { 1 };
            if e.args.iter().zip(params).any(|(a, p)| words(a) != f.words[*p as usize]) {
                return wrong(*b, k, "an edge gives a block a value of another size than it takes".into());
            }
        }
    }
    Ok(())
}

/// What comes out if both graphs of a function do the same.
#[derive(Clone, Debug)]
struct Found {
    compared: Compared,
    /// The promises that the function may not keep: then nobody may have taken them for granted.
    broken: Vec<Promise>,
    /// Those that it keeps as long as these are kept.
    given: Vec<(Promise, Vec<Promise>)>,
    /// Those that the comparison itself depends on.
    used: Used,
}

/// Whether `new` does what `old` does. `alone`: without the promises of other functions.
///
/// A fault of the checker ends no build: then nothing is known of the function. Where the tests run, it does.
fn check(old: &Function, new: &Function, said: &Said, alone: bool) -> Result<Found, Difference> {
    caught(|| compared(old, new, said, alone))
}

fn caught<X>(f: impl FnOnce() -> Result<X, Difference>) -> Result<X, Difference> {
    if cfg!(debug_assertions) {
        return f();
    }
    always_caught(f)
}

fn always_caught<X>(f: impl FnOnce() -> Result<X, Difference>) -> Result<X, Difference> {
    let stopped = |_| Err(Difference::unfinished("the comparison stopped with a fault of its own"));
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_or_else(stopped)
}

fn compared(old: &Function, new: &Function, said: &Said, alone: bool) -> Result<Found, Difference> {
    compared_by(old, new, said, alone, walked)
}

/// `walked` is asked first.
fn compared_by(
    old: &Function,
    new: &Function,
    said: &Said,
    alone: bool,
    walked: impl FnOnce(&Both, Compared, u64) -> Result<Found, Difference>,
) -> Result<Found, Difference> {
    for f in [old, new] {
        let all = f.blocks.iter().map(|b| (edges(&b.end), &b.end));
        let wrong = |(to, end): (&[crate::Edge], &crate::End)| {
            let half = match end {
                crate::End::Switch { edges, arg: _, exact: _ } => edges.is_empty(),
                crate::End::Branch { args, edges: _, known: _, test: _, real: _ } => args.len() < 2,
                crate::End::Jump(_) | crate::End::Ret(_) | crate::End::Tail(..) | crate::End::Exit(_) => false,
            };
            half || to.iter().any(|e| e.to as usize >= f.blocks.len())
        };
        if f.blocks.is_empty() || all.into_iter().any(wrong) {
            return Err(Difference::new("it is no graph"));
        }
    }
    let (old_shape, new_shape) = (Shape::of(old), Shape::of(new));
    if old.params.len() != new.params.len() {
        return Err(Difference::new("it has other parameters"));
    }
    if old.words.len().max(new.words.len()) >= MOST_VALUES {
        return Err(Difference::unfinished("it has too many values"));
    }
    is_sound(old, &old_shape)?;
    is_sound(new, &new_shape)?;
    if !alike_in_size([old, new], [&old.params, &new.params]) {
        return Err(Difference::new("its parameters have other sizes"));
    }
    let n = new.blocks.len();
    let writes = |f: &Function, b: u32| {
        f.blocks[b as usize].insts.iter().any(|i| {
            i.touches.memory && matches!(i.does, crate::Does::Call(_) | crate::Does::Routine(_))
                || matches!(&i.memory, crate::Memory::Access(a) if a.store)
        })
    };
    let (mut loops, mut writing) = (vec![false; n], vec![false; n]);
    for b in &new_shape.order {
        loops[*b as usize] = new_shape.into[*b as usize] != new_shape.front[*b as usize];
    }
    for b in new_shape.order.iter().filter(|b| writes(new, **b)) {
        for h in new_shape.loops(*b) {
            if std::mem::replace(&mut writing[h as usize], true) {
                break;
            }
        }
    }
    let at: Vec<Option<(u32, u32)>> = said.was.iter().map(|w| place(old, &old_shape, *w)).collect();
    let mut behind = vec![false; old.blocks.len()];
    at.iter().flatten().filter(|(_, k)| *k > 0).for_each(|(o, _)| behind[*o as usize] = true);
    let hints = Hints {
        was: said.was.clone(),
        at,
        behind,
        children: Children::new(&new_shape),
        loops,
        writes: writing,
        crossed: crossed(new, &new_shape),
        ranges: said.ranges.iter().copied().collect(),
        loads: said.loads.iter().copied().collect(),
    };
    let mut claims: Map<Value, Claim> = said.claims.iter().cloned().collect();
    known_there(&mut claims, old, &old_shape, new, &hints);
    let meets = shape::meets(old, &old_shape);
    let both = Both { said, old, new, hints: &hints, claims: &claims, old_shape: &old_shape, new_shape: &new_shape, meets: &meets, alone };
    let size = |f: &Function, s: &Shape| s.order.iter().map(|b| f.blocks[*b as usize].insts.len() + 1).sum();
    let compared = Compared { functions: 1, before: size(old, &old_shape), after: size(new, &new_shape), ..Compared::default() };
    let most = WORK + WORK_FOR_EACH * (compared.before + compared.after) as u64;
    let found = match caught(|| walked(&both, compared.clone(), most)) {
        Ok(found) => return Ok(found),
        Err(found) => found,
    };
    // It may be too much to follow, and still nearly the same graph.
    match caught(|| direct::check(old, new, said, [&old_shape, &new_shape], most)) {
        Ok(direct::Kept { broken, given }) => Ok(Found { compared, broken, given, used: Used::These(Vec::new()) }),
        // What was seen to be wrong is not built, whoever has seen it.
        Err(other) if found.unfinished && !other.unfinished => {
            Err(Difference { message: format!("{}, and block by block {}", found.message, other.message), ..other })
        }
        Err(_) => Err(found),
    }
}

/// A claim may name a value that is not there in front of the block of the old graph, since the pass has looked at what one of the ways passes.
/// Then the parameter that gets it stands for it. What is claimed is tested on each way, whatever it is.
fn known_there(claims: &mut Map<Value, Claim>, old: &Function, shape: &Shape, new: &Function, hints: &Hints) {
    let home = shape.homes(old);
    for (block, n) in new.blocks.iter().zip(0..) {
        let Some((o, _)) = hints.at(n).filter(|_| block.params.iter().any(|q| claims.contains_key(q))) else { continue };
        let params = &old.blocks[o as usize].params;
        let there = |v: Value| home.get(v as usize).is_some_and(|h| *h != NO && *h != o && shape.dominates(*h, o)) || params.contains(&v);
        let passes = |v: Value| {
            let edges = old.blocks.iter().flat_map(|b| edges(&b.end)).filter(|e| e.to == o);
            let given = edges.flat_map(|e| params.iter().zip(&e.args)).find(|(_, a)| **a == Arg::Value(v));
            given.map(|(p, _)| *p)
        };
        for q in &block.params {
            for v in claims.get_mut(q).map_or(Vec::new(), names_of) {
                if let Some(p) = if there(*v) { None } else { passes(*v) } {
                    *v = p;
                }
            }
        }
    }
}

/// The values of the old graph in it that have to be there in front of the block. Of one alone that is no matter: it may be one of the block.
fn names_of(c: &mut Claim) -> Vec<&mut Value> {
    match c {
        Claim::Same(_) => Vec::new(),
        Claim::Short(v) => vec![v],
        Claim::Sum(parts, _) | Claim::Load(parts, ..) => {
            parts.iter_mut().filter_map(|(p, _)| if let Part::Old(v) = p { Some(v) } else { None }).collect()
        }
        Claim::Pair(both) => both.iter_mut().flat_map(|c| if let Claim::Same(v) = c { vec![v] } else { names_of(c) }).collect(),
    }
}

/// The same with all that is known of numbers on each way ([`walk`]).
fn walked(both: &Both, mut compared: Compared, most: u64) -> Result<Found, Difference> {
    let mut apart = Apart::default();
    let mut left = most;
    for _ in 0..TURNS {
        let mut walk = Walk::new(both, &mut apart, left);
        let end = walk.run();
        compared.steps += walk.steps;
        compared.again += walk.turns;
        left = left.saturating_sub(walk.t.work());
        match end {
            Ok(()) => {
                let used = Used::These(walk.used()).with(std::iter::empty());
                return Ok(Found { compared, broken: walk.broken, given: walk.given, used });
            }
            Err(Stop::Again) => compared.again += 1,
            Err(Stop::Differs(message)) => return Err(Difference { at: walk.place(), ..Difference::new(message) }),
            Err(Stop::TooLong(message)) => return Err(Difference { at: walk.place(), ..Difference::unfinished(message) }),
        }
    }
    Err(Difference::unfinished("it does not come to an end"))
}
