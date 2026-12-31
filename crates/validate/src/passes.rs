//! Whether the passes of the optimiser have kept what a function does.
//!
//! [`check`] gets the graph of a function as it was before them and as it goes to the register allocator, and refuses it unless it finds that
//! each run of the new graph does what the one of the old graph with the same arguments does: the same calls with the same arguments in the
//! same order, the same in the memory at each of them and at the end, the same results, the same end of the program. It reads and writes nothing
//! that the old one does not.
//!
//! It is told little ([`Hints`]), and nothing of that is taken for granted: for a block with several ways to it which block of the old graph it was,
//! and for a parameter that has no name in the old graph what its value is there.

mod bits;
mod direct;
mod facts;
#[cfg(test)]
mod rules;
mod sem;
mod settle;
mod shape;
mod terms;
#[cfg(test)]
mod tries;
mod walk;

use crate::{Function, Value};
pub use settle::{compare, settle, Passed};
use shape::{Shape, NO};
use terms::Map;
use walk::{Both, Stop, Walk};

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
    children: Children,
    /// Whether an edge from behind leads to a block, and whether something is written in what that edge comes back from.
    loops: Vec<bool>,
    writes: Vec<bool>,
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

    /// The block of the old graph, and the instruction in it.
    fn at(&self, old: &Function, b: u32) -> Option<(u32, u32)> {
        match self.was(b) {
            Was::Nothing => None,
            Was::Block(o) | Was::Before(o) | Was::Entry(o) => Some((o, 0)),
            Was::Behind(v) => old
                .blocks
                .iter()
                .zip(0..)
                .find_map(|(block, o)| block.insts.iter().position(|i| i.results.contains(&v)).map(|k| (o, k as u32 + 1))),
        }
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

    fn has(&self, p: Promise) -> bool {
        let p = match p {
            Promise::Param(f, k, _) => Promise::Param(f, k, End::Least),
            Promise::Result(f, k, _) => Promise::Result(f, k, End::Least),
        };
        match self {
            Used::All => true,
            Used::These(all) => all.contains(&p),
        }
    }
}

/// Each end of `ends` of which something is said, alone.
fn ends_of((lo, hi): Ends) -> impl Iterator<Item = (End, Ends)> {
    let ends = [(End::Least, (lo, i64::MAX)), (End::Greatest, (i64::MIN, hi))];
    ends.into_iter().filter(|(_, e)| *e != ANYWHERE)
}

/// How much was compared.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Compared {
    pub functions: usize,
    /// Instructions of the old graph and of the new one.
    pub before: usize,
    pub after: usize,
    /// The steps that were taken in the old one, and how often a function was begun once more.
    pub steps: usize,
    pub again: usize,
    /// The functions that whoever made them made with fewer passes, since the first result could not be followed.
    pub fewer: usize,
}

impl Compared {
    pub const NOTHING: Compared = Compared { functions: 0, before: 0, after: 0, steps: 0, again: 0, fewer: 0 };
}

/// Where the graphs differ.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Difference {
    /// The block of the new graph and the instruction in it.
    pub at: (u32, u32),
    pub message: String,
}

/// [`walk`] has flags above the numbers of values.
const MOST_VALUES: usize = 1 << 28;

/// How often it may turn out that something is not the same on all ways to a block.
const TURNS: usize = 60;

/// Whether `new` does what `old` does. Gives the promises, too, that this function may not keep: then nobody may have taken them for granted.
pub fn check(old: &Function, new: &Function, said: &Said) -> Result<(Compared, Vec<Promise>, Used), Difference> {
    let (old_shape, new_shape) = (Shape::of(old), Shape::of(new));
    if old.params.len() != new.params.len() {
        return Err(Difference { at: (0, 0), message: "it has other parameters".into() });
    }
    if old.words.len().max(new.words.len()) >= MOST_VALUES {
        return Err(Difference { at: (0, 0), message: "it has too many values".into() });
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
    let hints = Hints {
        was: said.was.clone(),
        children: Children::new(&new_shape),
        loops,
        writes: writing,
        ranges: said.ranges.iter().copied().collect(),
        loads: said.loads.iter().copied().collect(),
    };
    let claims: Map<Value, Claim> = said.claims.iter().cloned().collect();
    let meets = shape::meets(old, &old_shape);
    let both = Both { said, old, new, hints: &hints, claims: &claims, old_shape: &old_shape, new_shape: &new_shape, meets: &meets };
    let size = |f: &Function, s: &Shape| s.order.iter().map(|b| f.blocks[*b as usize].insts.len() + 1).sum();
    let mut compared = Compared { functions: 1, before: size(old, &old_shape), after: size(new, &new_shape), ..Compared::default() };
    let mut apart: Map<(u32, Value), Value> = Map::default();
    let mut found = Difference { at: (0, 0), message: "it does not come to an end".into() };
    for _ in 0..TURNS {
        let mut walk = Walk::new(&both, &mut apart);
        let end = walk.run();
        compared.steps += walk.steps;
        match end {
            Ok(()) => {
                let used = Used::These(walk.used());
                return Ok((compared, walk.broken, used));
            }
            Err(Stop::Again) => compared.again += 1,
            Err(Stop::Differs(message)) => {
                found = Difference { at: walk.place(), message };
                break;
            }
        }
    }
    // It may be too much to follow, and still nearly the same graph.
    direct::check(old, new, said, [&old_shape, &new_shape]).map(|broken| (compared, broken, Used::All)).map_err(|_| found)
}
