//! Two graphs with the same blocks, compared block by block.
//!
//! What goes to the register allocator is close to what was there before if no pass was run: constants got registers of their own, and edges got
//! blocks. Here nothing is asked of the ways through the graph, and nothing is known of a number but how it is made in its block. So a function
//! that is too much for [`super::walk`] still passes if it was made in this way.

use super::sem::{Around, Did, Event, Fixed, Sem, What};
use super::shape::{edges, Shape, NO};
use super::terms::{Map, Terms, NONE, ONE, T, ZERO};
use super::{alike_in_size, ends, ends_of, uses, Difference, Ends, Promise, Said, Was};
use crate::{Arg, Does, Edge, End, Function, Value};

type Result<X> = std::result::Result<X, String>;

struct Block<'a> {
    t: &'a mut Terms,
    fixed: &'a Fixed,
    /// In both graphs: what each value is, and what is around.
    values: &'a mut [Vec<T>; 2],
    around: [Around; 2],
    /// What the old one has read or written since the last event, and what held when it divided.
    good: Vec<(T, u8)>,
    divided: Vec<T>,
    /// Between which numbers a term lies, where that was said, and the promise that says it.
    lie: &'a mut Map<T, (Ends, Option<Promise>)>,
}

/// What is not known to be kept, and what is as long as those promises are.
#[derive(Debug, Default, PartialEq)]
pub(super) struct Kept {
    pub(super) broken: Vec<Promise>,
    pub(super) given: Vec<(Promise, Vec<Promise>)>,
}

/// Whether both do the same in each block. What is different is known to be so, unless the work was too much: then it is `unfinished`.
pub(super) fn check(
    old: &Function,
    new: &Function,
    said: &Said,
    shapes: [&Shape; 2],
    most_work: u64,
) -> std::result::Result<Kept, Difference> {
    if old.params != new.params {
        // Names say here what is the same. So of these nothing is seen.
        return Err(Difference::unfinished("the parameters have other names"));
    }
    let mut t = Terms::new();
    t.has_at_most(most_work);
    check_with(&mut t, old, new, said, shapes).map_err(|message| {
        if t.is_tired() {
            Difference::unfinished("it takes too long, block by block, too")
        } else {
            Difference::new(message)
        }
    })
}

fn check_with(t: &mut Terms, old: &Function, new: &Function, said: &Said, shapes: [&Shape; 2]) -> Result<Kept> {
    let secret = std::array::from_fn(|_| t.leaf());
    let fixed = Fixed { secret, held: t.leaf() };
    // The same name stands for the same number. For that it has to be so in the block that defines it, which is looked at, too.
    let names: Vec<T> = old.words.iter().map(|_| t.leaf()).collect();
    let homes = [shapes[0].homes(old), shapes[1].homes(new)].map(|all| all.into_iter().map(|b| (b != NO).then_some(b)).collect::<Vec<_>>());
    // The new graph may have the address of the memory in a value of its own, which is the same everywhere.
    let all = new.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i.does, Does::Held(_)));
    let held: Vec<Value> = all.flat_map(|i| i.results.iter().copied()).filter(|v| *v as usize >= names.len()).collect();
    let mut broken = Kept::default();
    let mut lie = Map::default();
    for (v, ends) in &said.loads {
        lie.insert(names[*v as usize], (*ends, None));
    }
    for ((v, ends), k) in old.params.iter().zip(&said.params).zip(0..) {
        lie.insert(names[*v as usize], (*ends, Some(Promise::Param(said.own, k, super::End::Least))));
    }
    // Of each block only those values that it asks for, or else all of this would take as long as there are blocks for each value.
    let mut values = [vec![NONE; old.words.len()], vec![NONE; new.words.len()]];
    let mut twin: Vec<Option<u32>> = vec![None; new.blocks.len()];
    twin[0] = Some(0);
    let mut there = vec![false; old.blocks.len()];
    there[0] = true;
    let mut work = vec![(0, 0)];
    while let Some((o, n)) = work.pop() {
        let (was, is) = (&old.blocks[o as usize], &new.blocks[n as usize]);
        if was.params != is.params {
            return Err(format!("block {n} has other parameters"));
        }
        // What is defined in blocks in front of this one.
        let mut all = values_of(was);
        // A block on one of its edges may ask for more than it does itself.
        all.extend(values_of(is));
        for k in [0, 1] {
            for v in all.iter().copied() {
                if v as usize >= values[k].len() {
                    continue;
                }
                let given = |home: [Option<u32>; 2]| {
                    let [Some(before), Some(after)] = home else { return false };
                    let first = o != before || was.params.contains(&v) || old.params.contains(&v);
                    first
                        && old.words[v as usize] == new.words[v as usize]
                        && shapes[0].dominates(before, o)
                        && shapes[1].dominates(after, n)
                };
                values[k][v as usize] = match names.get(v as usize) {
                    Some(x) if given([0, 1].map(|k| homes[k].get(v as usize).copied().flatten())) => *x,
                    None if held.contains(&v) && homes[1][v as usize].is_some_and(|home| home != n && shapes[1].dominates(home, n)) => {
                        fixed.held
                    }
                    _ => NONE,
                };
            }
        }
        let around = Around { memory: t.leaf(), size: t.leaf(), own: t.leaf() };
        let mut b = Block {
            t: &mut *t,
            fixed: &fixed,
            values: &mut values,
            around: [around; 2],
            good: Vec::new(),
            divided: Vec::new(),
            lie: &mut lie,
        };
        b.insts([old, new], [o, n], said, &mut broken)?;
        // Those that both define are the same, if somebody asks for them elsewhere.
        for v in was.insts.iter().flat_map(|i| i.results.iter()) {
            let (x, y) = (b.values[0][*v as usize], b.values[1].get(*v as usize).copied().unwrap_or(NONE));
            if x == NONE {
                return Err(format!("value {v} is not known here"));
            }
            if y != NONE && x != y {
                return Err(format!("value {v} is {}", b.t.unlike(x, y)));
            }
        }
        if is
            .insts
            .iter()
            .flat_map(|i| i.results.iter())
            .any(|v| homes[0].get(*v as usize).copied().flatten().is_some_and(|home| home != o))
        {
            return Err(format!("block {n} defines what another one did"));
        }
        for (e, was) in b.end([&was.end, &is.end], said, &mut broken)? {
            // A block on the edge does nothing but pass on what the edge did.
            let mut to = e;
            for _ in 0..new.blocks.len() {
                let one = &new.blocks[to.to as usize];
                let stays = said.was.get(to.to as usize).map_or_else(|| same_block(old, was.to), |w| *w == Was::Block(was.to));
                match &one.end {
                    End::Jump(next)
                        if !stays
                            && twin[to.to as usize].is_none()
                            && to.args.is_empty()
                            && one.insts.is_empty()
                            && one.params.is_empty() =>
                    {
                        to = next;
                    }
                    _ => break,
                }
            }
            let [x, y] = [(0, was), (1, to)].map(|(k, e): (usize, &Edge)| e.args.iter().map(|a| b.arg(k, a)).collect::<Result<Vec<T>>>());
            if x? != y? {
                return Err(format!("block {} is given something else", to.to));
            }
            match twin[to.to as usize] {
                None => {
                    // A second one would give its values other names, and what comes behind it could still take those of the first one.
                    if std::mem::replace(&mut there[was.to as usize], true) {
                        return Err(format!("block {} of the graph as it was is there twice", was.to));
                    }
                    twin[to.to as usize] = Some(was.to);
                    work.push((was.to, to.to));
                }
                Some(o) if o == was.to => {}
                Some(_) => return Err("an edge leads to another block".into()),
            }
        }
    }
    Ok(broken)
}

/// Whether a block of the old graph is one that does nothing but go on: then it is there in the new one, too.
fn same_block(old: &Function, b: u32) -> bool {
    let b = &old.blocks[b as usize];
    b.insts.is_empty() && b.params.is_empty() && matches!(b.end, End::Jump(_))
}

/// The values that a block uses or defines.
fn values_of(b: &crate::Block) -> Vec<Value> {
    let used = b.insts.iter().flat_map(uses).chain(ends(&b.end)).filter_map(|a| if let Arg::Value(v) = a { Some(v) } else { None });
    let defined = b.params.iter().chain(b.insts.iter().flat_map(|i| i.results.iter())).copied();
    let mut all: Vec<Value> = used.chain(defined).collect();
    all.sort_unstable();
    all.dedup();
    all
}

/// The block that defines each value.
impl Block<'_> {
    fn arg(&mut self, k: usize, a: &Arg) -> Result<T> {
        match a {
            Arg::Const(c) => Ok(self.t.constant(*c)),
            Arg::Value(v) => match self.values[k][*v as usize] {
                NONE => Err(format!("value {v} is not known here")),
                x => Ok(x),
            },
        }
    }

    fn sem<'b>(&'b mut self, k: usize) -> (Sem<'b>, &'b [T]) {
        let around = self.around[k];
        (Sem { t: self.t, wide: &[], fixed: self.fixed, around, apart: &|_, _, _| false }, &self.values[k])
    }

    fn insts(&mut self, f: [&Function; 2], at: [u32; 2], said: &Said, broken: &mut Kept) -> Result<()> {
        let mut next = [0, 0];
        loop {
            let mut events: [Option<(Event, usize, Did)>; 2] = [None, None];
            for k in [0, 1] {
                let all = &f[k].blocks[at[k] as usize].insts;
                while let Some(i) = all.get(next[k]) {
                    next[k] += 1;
                    let (mut sem, values) = self.sem(k);
                    sem.wide = &f[k].words;
                    let did = sem.run(f[k], i, values)?;
                    if let Some(e) =
                        did.event.clone().filter(|e| e.what != What::Unless || self.t.is_constant(e.args[0]).is_none_or(|k| k == 0))
                    {
                        events[k] = Some((e, next[k] - 1, did));
                        break;
                    }
                    self.commit(k, &did, i.results.iter())?;
                }
            }
            let done = events.iter().all(Option::is_none);
            let [Some((e, i, before)), Some((other, j, after))] = events else {
                return if done { Ok(()) } else { Err("an event is missing, or new".into()) };
            };
            if e.what != other.what || e.args.len() != other.args.len() || !e.args.iter().zip(other.args.iter()).all(|(a, b)| a == b) {
                return Err(format!("{:?} is another event, or gets something else", other.what));
            }
            let [was, is] = [(0, i), (1, j)].map(|(k, i)| &f[k].blocks[at[k] as usize].insts[i]);
            self.good.clear();
            self.divided.clear();
            if e.what == What::Unless {
                // It goes on, and may give a result.
                self.commit(0, &before, was.results.iter())?;
                self.commit(1, &after, is.results.iter())?;
                continue;
            }
            if self.around[0].memory != self.around[1].memory {
                return Err("the memory is another one".into());
            }
            let known = said.calls.iter().find(|(g, ..)| e.what == What::Call(*g));
            if let Some((g, params, _)) = known {
                self.promises(e.args.iter(), params, |k, end| Promise::Param(*g, k, end), broken);
            }
            if !alike_in_size(f, [&was.results, &is.results]) {
                return Err("an event has other results".into());
            }
            for (k, (a, b)) in was.results.iter().zip(is.results.iter()).enumerate() {
                let x = self.t.leaf();
                if let Some((g, ends)) = known.and_then(|(g, _, results)| Some((*g, results.get(k)?))) {
                    self.lie.insert(x, (*ends, Some(Promise::Result(g, k as u32, super::End::Least))));
                }
                self.values[0][*a as usize] = x;
                self.values[1][*b as usize] = x;
            }
            let own = if matches!(e.what, What::Call(_) | What::Routine(_)) { self.t.leaf() } else { self.around[0].own };
            let shared = e.what == What::WriteShared;
            let memory = if shared || was.touches.memory || is.touches.memory { self.t.leaf() } else { self.around[0].memory };
            let size = if was.touches.size || is.touches.size { self.t.leaf() } else { self.around[0].size };
            self.around = [Around { memory, size, own }; 2];
        }
    }

    fn commit<'v>(&mut self, k: usize, did: &Did, results: impl Iterator<Item = &'v Value>) -> Result<()> {
        if did.small.is_some() && k == 1 {
            return Err("a division takes something for granted".into());
        }
        for (at, n) in did.reads.iter().copied().chain(did.writes.iter().map(|(at, n, _)| (*at, *n))) {
            if k == 0 {
                self.good.push((at, n));
            } else if !self.good.contains(&(at, n)) {
                return Err(format!("it reads or writes {n} bytes at {}, which it did not before", self.t.show(at)));
            }
        }
        if let Some(holds) = did.needs {
            if k == 0 {
                self.divided.push(holds);
            } else if !self.divided.contains(&holds) && self.t.is_constant(holds).is_none_or(|k| k == 0) {
                return Err("it divides by something else".into());
            }
        }
        for (at, n, val) in did.writes.iter() {
            self.around[k].memory = self.t.store(self.around[k].memory, *at, *n, *val);
        }
        for (v, x) in results.zip(did.results.iter()) {
            self.values[k][*v as usize] = *x;
        }
        Ok(())
    }

    fn promises<'v>(
        &mut self,
        all: impl Iterator<Item = &'v T>,
        ends: &[Ends],
        what: impl Fn(u32, super::End) -> Promise,
        broken: &mut Kept,
    ) {
        for ((x, e), k) in all.zip(ends).zip(0..) {
            let lies = self.t.is_constant(*x).map(|k| ((k as i64, k as i64), None)).or_else(|| self.lie.get(x).copied());
            for (end, (lo, hi)) in ends_of(*e) {
                let p = what(k, end);
                match lies.filter(|((from, to), _)| lo <= *from && *to <= hi) {
                    Some((_, None)) => {}
                    Some((_, Some(by))) => broken.given.push((p, vec![by])),
                    None if broken.broken.contains(&p) => {}
                    None => broken.broken.push(p),
                }
            }
        }
    }

    /// The edges, each of the new graph with that of the old one.
    fn end<'e>(&mut self, ends: [&'e End; 2], said: &Said, broken: &mut Kept) -> Result<Vec<(&'e Edge, &'e Edge)>> {
        let mut asked = [Vec::new(), Vec::new()];
        for k in [0, 1] {
            match ends[k] {
                End::Jump(_) => asked[k].push(ONE),
                End::Branch { args, test, real, known, edges: _ } => {
                    let (a, b) = (self.arg(k, &args[0])?, self.arg(k, &args[1])?);
                    let (mut sem, _) = self.sem(k);
                    let holds = match (test, real) {
                        (Some(test), _) => sem.test(*test, a, b),
                        (_, Some(asks)) => sem.asks(*asks, a, b),
                        _ => return Err("nobody says what a branch asks".into()),
                    };
                    // Then the code may have this way only.
                    if known.is_some_and(|way| k == 1 && holds != if way { ONE } else { ZERO }) {
                        return Err("a branch says that its way is known, and it is not".into());
                    }
                    asked[k].extend([holds, ZERO]);
                }
                End::Switch { arg, edges, exact } => {
                    // The old one is looked at first.
                    if *exact && !matches!(ends[0], End::Switch { exact: true, arg: _, edges: _ }) {
                        return Err("it takes for granted that a number has an edge".into());
                    }
                    let x = self.arg(k, arg)?;
                    asked[k].extend((0..edges.len()).map(|_| x));
                }
                End::Ret(all) => {
                    for a in all {
                        let x = self.arg(k, a)?;
                        asked[k].push(x);
                    }
                }
                End::Exit(a) => {
                    let x = self.arg(k, a)?;
                    asked[k].push(x);
                }
                End::Tail(..) => return Err("the last call of a function is another one".into()),
            }
        }
        if std::mem::discriminant(ends[0]) != std::mem::discriminant(ends[1]) || asked[0] != asked[1] {
            return Err("a block does not end as it did".into());
        }
        if !matches!(ends[0], End::Exit(_)) && self.around[0].memory != self.around[1].memory {
            return Err("the memory is another one at the end of a block".into());
        }
        if let End::Ret(_) = ends[0] {
            let [results, _] = asked;
            self.promises(results.iter(), &said.results, |k, end| Promise::Result(said.own, k, end), broken);
        }
        Ok(edges(ends[1]).iter().zip(edges(ends[0])).collect())
    }
}
