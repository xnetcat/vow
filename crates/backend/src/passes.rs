//! What the validator is told of the passes of `mopt.rs` (`vow_validate::passes`): the graph as it was before them, which block of it each block
//! is, and what the parameters are that a pass adds.
//!
//! A value keeps its number as long as it is the same value, and so does a block. So a pass has to say something only where it makes a block that
//! several edges lead to, or a parameter for a value that has a number already.

use crate::middle::in_func;
use crate::mir::{Block, Cfg, Fun, Inst, Op, B, V};
use crate::mopt::{effects, Effects};
use crate::ra::Machine;
use crate::range::Range;
use crate::told;
use crate::vector::Kernel;
use crate::{BackendError, ErrorKind};
use std::cell::RefCell;
use std::collections::HashMap;
use vow_core::workers::Workers;
use vow_ir::Program;
use vow_validate::passes::{self, Claim, Part, Said};
pub(crate) use vow_validate::passes::{Compared, Passed, Was};
use vow_validate::{Function, Touches};

/// A function before the passes.
#[derive(Clone, Debug)]
pub(crate) struct Before {
    f: Fun,
    claims: HashMap<V, Claim>,
    /// Between which numbers parameters of blocks lie.
    ranges: Vec<(V, Range)>,
    /// What the functions that it calls may do, as the passes are told.
    calls: Vec<(u32, Effects)>,
    /// How many of the passes it goes without ([`crate::mopt::Traits::fewer`]).
    fewer: u8,
}

/// From here on every change of `f` is compared with what it is now.
pub(crate) fn start(f: &mut Fun, funcs: &[Effects], fewer: u8) {
    for (b, k) in f.blocks.iter_mut().zip(0..) {
        b.was = Was::Block(k);
    }
    let mut calls: Vec<(u32, Effects)> = Vec::new();
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Call { func, .. } = i {
            if !calls.iter().any(|(g, _)| g == func) {
                calls.push((*func, funcs[*func as usize]));
            }
        }
    }
    // What it promises to others follows from these, too.
    let ranges = if calls.is_empty() && f.given.gives().is_empty() { Vec::new() } else { crate::range::of_params(f) };
    f.before = Some(Box::new(Before { f: f.clone(), claims: HashMap::new(), ranges, calls, fewer }));
}

impl Before {
    /// Nothing is done to it that code generation can do without.
    pub(crate) fn only_needed(&self) -> bool {
        self.fewer >= FEWEST
    }

    pub(crate) fn fun(&self) -> &Fun {
        &self.f
    }

    /// The value of the old graph that `v` is another name for, if it is one.
    fn root(&self, v: V) -> V {
        match self.claim(v) {
            Claim::Same(v) => v,
            _ => v,
        }
    }

    /// All that is said of parameters. A name for a name of a value is one for the value.
    fn claims_of_new(&self) -> Vec<(V, Claim)> {
        let of = &self.claims;
        let mut all = Vec::with_capacity(of.len());
        for (q, mut c) in of {
            // New values that are only names for each other go in a circle, and say nothing.
            for _ in 0..of.len() {
                match c {
                    Claim::Same(v) if *v >= self.f.nv => match of.get(v) {
                        Some(next) => c = next,
                        None => break,
                    },
                    _ => break,
                }
            }
            // Of a value that is new there is nothing to say.
            if !matches!(c, Claim::Same(v) | Claim::Short(v) if *v >= self.f.nv) {
                all.push((*q, c.clone()));
            }
        }
        all.sort_unstable_by_key(|(q, _)| *q);
        all
    }

    /// What is said of `v` last. In it a value of the old graph is what it was there, whatever has its name by now.
    fn claim(&self, v: V) -> Claim {
        self.claims.get(&v).cloned().unwrap_or(Claim::Same(v))
    }

    /// The sum of the values that are operands, each times a constant, and of a constant.
    fn sum(&self, parts: &[(Op, i64)]) -> (Vec<(Part, u64)>, u64) {
        let (mut all, mut k) = (Vec::new(), 0u64);
        for (o, by) in parts {
            let by = *by as u64;
            match o {
                Op::V(v) => match self.claim(*v) {
                    // Which has changed since it was one.
                    Claim::Sum(parts, more) => {
                        all.extend(parts.iter().map(|(p, f)| (*p, f.wrapping_mul(by))));
                        k = k.wrapping_add(more.wrapping_mul(by));
                    }
                    Claim::Same(v) if v < self.f.nv => all.push((Part::Old(v), by)),
                    Claim::Same(v) => all.push((Part::New(v), by)),
                    _ => all.push((Part::New(*v), by)),
                },
                Op::I(c) => k = k.wrapping_add((*c as u64).wrapping_mul(by)),
                Op::F(_) => unreachable!("an address is no float"),
            }
        }
        (all, k)
    }
}

impl Fun {
    /// `new` is `v` under another name: what that is now, as it may be something else later.
    pub(crate) fn is_like(&mut self, new: V, v: V) {
        if new == v {
            return;
        }
        self.claims(new, |b| b.claim(v));
    }

    /// `new` is the sum of these, each times a constant.
    pub(crate) fn is_sum(&mut self, new: V, parts: &[(Op, i64)]) {
        self.claims(new, |b| {
            let (parts, k) = b.sum(parts);
            Claim::Sum(parts, k)
        });
    }

    /// `new` is the word of 64 bits at the sum of these.
    pub(crate) fn is_word(&mut self, new: V, parts: &[(Op, i64)]) {
        self.claims(new, |b| {
            let (parts, k) = b.sum(parts);
            Claim::Load(parts, k, 8)
        });
    }

    /// `new` has these two, which were values of their own.
    pub(crate) fn is_pair(&mut self, new: V, [x, y]: [V; 2]) {
        self.claims(new, |b| Claim::Pair(Box::new([b.claim(x), b.claim(y)])));
    }

    /// The parameter `v` has the float of 32 bits instead of the value that it had.
    pub(crate) fn is_short(&mut self, v: V) {
        self.claims(v, |b| match b.claim(v) {
            // Another name for one that has it already.
            Claim::Short(of) | Claim::Same(of) => Claim::Short(of),
            _ => Claim::Short(v),
        });
    }

    fn claims(&mut self, new: V, what: impl FnOnce(&Before) -> Claim) {
        if let Some(b) = &mut self.before {
            let claim = what(b);
            b.claims.insert(new, claim);
        }
    }

    /// The passes take for granted that these parameters of blocks do.
    pub(crate) fn lie_between(&mut self, ranges: Vec<(V, Range)>) {
        if let Some(b) = &mut self.before {
            b.ranges.extend(ranges);
        }
    }

    /// The new block `b` is what comes behind the definition of `v`.
    pub(crate) fn is_behind(&mut self, b: B, v: V) {
        if let Some(before) = &self.before {
            self.blocks[b as usize].was = Was::Behind(before.root(v));
        }
    }

    /// The new block `b` is in front of `h`.
    pub(crate) fn is_before(&mut self, b: B, h: B) {
        let was = match self.blocks[h as usize].was {
            Was::Block(o) | Was::Before(o) => Was::Before(o),
            // Nothing is in front of that but what is in the same block.
            other => other,
        };
        self.blocks[b as usize].was = was;
    }

    /// The new block `b` is where the loop with the header `h` was entered, and does all of its turns.
    pub(crate) fn is_loop(&mut self, b: B, h: B) {
        self.blocks[b as usize].was = match self.blocks[h as usize].was {
            Was::Block(o) => Was::Entry(o),
            other => other,
        };
    }
}

/// How often a function is made again with fewer passes ([`crate::mopt::Traits::fewer`]).
pub(crate) const FEWEST: u8 = 3;
/// The last try: with these, and nothing is told of the numbers that others give. If it takes too long to compare that, too, it is taken.
pub(crate) const LAST: u8 = FEWEST + 1;

/// A mistake that a test has planted is in the first try only, or in all of them.
pub(crate) fn once_more<R>(make: impl FnOnce() -> R) -> R {
    #[cfg(debug_assertions)]
    return crate::faults::once_more(make);
    #[cfg(not(debug_assertions))]
    make()
}

/// `f` before its passes, if that is known, for making it once more.
pub(crate) fn before(f: &Fun) -> Option<Fun> {
    f.before.as_ref().map(|b| b.f.clone())
}

impl Fun {
    /// What it was before its passes, for the next try, which has this many fewer.
    pub(crate) fn with(&self, fewer: u8) -> Fun {
        let mut f = self.clone();
        if fewer >= LAST {
            f.knows_nothing();
        }
        f
    }

    /// Its passes are told nothing any more of the numbers that others give it. Its comparison still is.
    pub(crate) fn knows_nothing(&mut self) {
        self.given = std::mem::take(&mut self.given).untold();
    }
}

/// Compares `f` with what it was: `None` if nobody asked for it. What comes out goes to [`settle`].
pub(crate) fn check(f: &Fun, cfg: &Cfg, m: &Machine, zero: bool) -> Result<Option<Passed>, BackendError> {
    let Some(before) = &f.before else { return Ok(None) };
    // Two loops in vector instructions are the same if they are equal.
    let kernels = RefCell::new(Vec::<*const Kernel>::new());
    let loops = |k: &Kernel| {
        let mut all = kernels.borrow_mut();
        // SAFETY of the comparison: none is looked at by its address, only found again by it.
        let at = all.iter().position(|other| std::ptr::eq(*other, k));
        at.unwrap_or_else(|| {
            all.push(k);
            all.len() - 1
        }) as u32
    };
    let loops: &dyn Fn(&Kernel) -> u32 = &loops;
    let touches = |i: &Inst| {
        let e = match i {
            Inst::Call { func, .. } => before.calls.iter().find(|(g, _)| g == func).map_or(crate::mopt::ANY_EFFECT, |(_, e)| *e),
            i => effects(i, &[]),
        };
        Touches { memory: e.writes, size: e.grows }
    };
    let old = told::function(&before.f, &Cfg::new(&before.f), m, String::new(), zero, loops, &touches);
    let new = told::function(f, cfg, m, String::new(), zero, loops, &touches);
    let claims = before.claims_of_new();
    let was = f.blocks.iter().map(|b: &Block| b.was).collect();
    let given = &before.f.given;
    let pairs = |all: &[Range]| all.iter().map(|r| (r.lo, r.hi)).collect::<Vec<_>>();
    let calls = before.calls.iter().map(|(g, _)| {
        let params = given.all.get(*g as usize).and_then(Option::as_deref).unwrap_or_default();
        let results = given.of_others().get(*g as usize).and_then(Option::as_deref).unwrap_or_default();
        (*g, pairs(params), pairs(results))
    });
    let said = Said {
        was,
        claims,
        ranges: before.ranges.iter().map(|(v, r)| (*v, (r.lo, r.hi))).collect(),
        loads: before.f.lengths.iter().map(|v| (*v, (0, vow_ir::MAX_LEN))).collect(),
        own: given.own as u32,
        params: pairs(given.params()),
        results: pairs(given.gives()),
        calls: calls.collect(),
        untold: given.is_untold(),
    };
    let last = passes::unknown(&old, &said);
    let mut passed = match compare(old, new, said, before.fewer) {
        // Nothing was seen that is wrong, and a right program must not be refused because it is large.
        Err(d) if d.unfinished && before.fewer >= LAST => last,
        res => res.map_err(refused)?,
    };
    // Its passes know less than they could.
    if given.is_untold() && passed.was_told() {
        passed.with_fewer(vec!["it does not stand with what its passes are told of the numbers of others".into()]);
    }
    Ok(Some(passed))
}

fn compare(old: Function, new: Function, said: Said, _fewer: u8) -> Result<Passed, passes::Difference> {
    #[cfg(debug_assertions)]
    if let Some(d) = crate::faults::unfollowed(_fewer) {
        return Err(d);
    }
    passes::compare(old, new, said)
}

const CHANGED: &str = "the passes changed what a function does, in ";

fn refused(d: passes::Difference) -> BackendError {
    let message = format!("{CHANGED}block {}, instruction {}: {}", d.at.0, d.at.1, d.message);
    BackendError { kind: ErrorKind::Miscompiled, message }
}

/// Why it is made once more.
pub(crate) fn why(e: &BackendError) -> String {
    e.message.strip_prefix(CHANGED).unwrap_or(&e.message).into()
}

/// Why there is no program.
pub(crate) struct Failed {
    error: BackendError,
    /// It is because of what these functions were told of others.
    told: Vec<usize>,
}

impl From<BackendError> for Failed {
    fn from(error: BackendError) -> Failed {
        Failed { error, told: Vec::new() }
    }
}

/// Which functions are told nothing of the numbers that others give them.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Untold<'a> {
    These(&'a [usize]),
    All,
}

impl Untold<'_> {
    pub(crate) fn has(self, f: usize) -> bool {
        match self {
            Untold::These(all) => all.contains(&f),
            Untold::All => true,
        }
    }
}

/// A program whose functions know of each other where numbers lie. Those for which the validator does not see that this is so are made again by
/// themselves ([`settle`]). If that is not enough, the whole program is, and they know nothing; at last none knows anything.
pub(crate) fn with_promises<R>(make: impl Fn(Untold) -> Result<R, Failed>) -> Result<R, BackendError> {
    let mut untold: Vec<usize> = Vec::new();
    for _ in 0..3 {
        match make(Untold::These(&untold)) {
            Err(Failed { told, .. }) if told.iter().any(|f| !untold.contains(f)) => untold.extend(told),
            other => return other.map_err(|f| f.error),
        }
    }
    make(Untold::All).map_err(|f| f.error)
}

/// How often functions are made again by themselves.
const ROUNDS: usize = 3;

/// Whether what the functions of the program take for granted of each other is so, once all of them were compared. `None` stands for one that
/// was not. `again` makes a function that does not stand without it once more, from what [`before`] gives and with nothing told
/// ([`Fun::knows_nothing`]). `None`: the others do not go with what became of it.
pub(crate) fn settle(
    program: &Program,
    all: Vec<Option<Passed>>,
    workers: Workers,
    again: &mut dyn FnMut(usize) -> Result<Option<Vec<Option<Passed>>>, BackendError>,
) -> Result<Compared, Failed> {
    let whole = |all: Vec<Option<Passed>>| -> Result<Vec<Passed>, BackendError> {
        let some: Option<Vec<Passed>> = all.into_iter().collect();
        some.ok_or_else(|| BackendError { kind: ErrorKind::Miscompiled, message: "a function was not compared".into() })
    };
    let mut all = whole(all)?;
    // The last one is `run`, which threads call and which is not among the functions.
    let from_outside = std::iter::once(program.main).chain(program.entries()).map(|f| f.0).chain([program.funcs.len() as u32]);
    let from_outside: Vec<u32> = from_outside.collect();
    let mut left = ROUNDS;
    loop {
        let failed = match passes::settle(&mut all, &from_outside, workers) {
            Ok(mut compared) => {
                for f in &mut compared.fewer {
                    f.name = program.funcs.get(f.function as usize).map_or("run", |f| &f.name).into();
                }
                return Ok(compared);
            }
            Err(failed) => failed,
        };
        let mut told: Vec<usize> = failed.iter().map(|(f, _)| *f as usize).collect();
        told.sort_unstable();
        told.dedup();
        let (f, d) = failed.into_iter().next().expect("one of them failed");
        let error = match program.funcs.get(f as usize) {
            Some(_) => in_func(program, f as usize, refused(d)),
            None => refused(d),
        };
        if left == 0 {
            return Err(Failed { error, told });
        }
        left -= 1;
        for f in &told {
            let Some(new) = again(*f)? else { return Err(Failed { error, told }) };
            let at = all.iter().position(|p| p.number() as usize == *f).expect("it was there");
            all.retain(|p| p.number() as usize != *f);
            // The callers stay behind it.
            let behind = all.split_off(at);
            all.extend(whole(new)?);
            all.extend(behind);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::Term;

    /// A pass may give a value a new name, and that the old one again, or the name it has already.
    #[test]
    fn names_for_each_other_come_to_an_end() {
        let mut f = Fun::default();
        let old = f.fresh();
        f.params = vec![old];
        f.add_block(vec![], vec![], Term::Ret(vec![Op::V(old)]));
        start(&mut f, &[], 0);
        let new: Vec<V> = (0..4).map(|_| f.fresh()).collect();
        f.is_like(new[0], new[0]);
        f.is_like(new[1], new[2]);
        f.is_like(new[2], new[1]);
        f.is_like(new[3], old);
        // As it may be after a pass that changes one of the names.
        let before = f.before.as_mut().expect("it was started");
        before.claims.insert(new[1], Claim::Same(new[2]));
        before.claims.insert(new[2], Claim::Same(new[1]));
        before.claims.insert(new[0], Claim::Same(new[0]));
        let all = before.claims_of_new();
        assert!(matches!(&all[..], [(q, Claim::Same(v))] if *q == new[3] && *v == old), "{all:?}");
    }
}
