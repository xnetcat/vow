//! What functions take for granted of each other, once all of them are compared.
//!
//! A function may be told between which numbers its parameters lie, since all its callers keep to it, and where the results of those lie that it
//! calls. Each of these promises is looked at where it has to be kept: at the calls, and where the function returns. One that may be broken
//! somewhere is taken back, and the functions that depend on it are compared once more without it. In the end every promise that somebody
//! depends on is kept by everybody, given the others: so none can be the first one that is broken in a run of the program.
//!
//! What a call may write is said, too, and here it is compared with what the called function does.

use super::{check, ends_of, Compared, Difference, End, Ends, Fewer, Found, Promise, Said, Used};
use crate::{Does, Function, Inst, Memory, Touches};
use std::collections::{HashMap, HashSet};
use vow_core::workers::{self, Workers};

/// The parameters of a function, or its results.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Who {
    Params(u32),
    Results(u32),
}

/// What a function keeps as long as others keep these, each with the least end.
type Given = Vec<(Promise, Vec<Promise>)>;

/// A function whose graphs were compared.
#[derive(Clone, Debug)]
pub struct Passed {
    pub compared: Compared,
    /// What it does not keep, as far as the last comparison could tell.
    pub broken: Vec<Promise>,
    used: Used,
    given: Given,
    /// That comparison took everything for granted that it was told. Else it took nothing, and might keep more.
    told_all: bool,
    /// It is the same without anything that it was told, too: what it does not keep then, and what it keeps as long as others do.
    alone: Option<(Vec<Promise>, Given)>,
    /// What did not hold before others were made again.
    void: Vec<Promise>,
    own: u32,
    /// Its own promises and those of the functions that it calls, as it was told.
    promises: Vec<(Who, Vec<Ends>)>,
    /// What it may do to the memory by itself, and what it was told of those that it calls.
    touches: Touches,
    calls: Vec<(u32, Touches)>,
    /// To compare it once more, if it was told something.
    again: Option<Box<(Function, Function, Said)>>,
}

impl Passed {
    /// One that breaks nothing and needs nothing.
    fn new(old: &Function, said: &Said, compared: Compared) -> Passed {
        let mut promises = vec![(Who::Params(said.own), said.params.clone()), (Who::Results(said.own), said.results.clone())];
        for (g, params, results) in &said.calls {
            promises.extend([(Who::Params(*g), params.clone()), (Who::Results(*g), results.clone())]);
        }
        let mut touches = Touches::default();
        let mut calls: Vec<(u32, Touches)> = Vec::new();
        for i in old.blocks.iter().flat_map(|b| &b.insts) {
            match i.does {
                Does::Call(g) => {
                    if !calls.contains(&(g, i.touches)) {
                        calls.push((g, i.touches));
                    }
                }
                _ => touches = touches.and(by_itself(i)),
            }
        }
        Passed {
            compared,
            broken: Vec::new(),
            used: Used::These(Vec::new()),
            given: Vec::new(),
            told_all: true,
            alone: None,
            void: Vec::new(),
            own: said.own,
            promises,
            touches,
            calls,
            again: None,
        }
    }

    /// It is a function that was made again with fewer passes, or with passes that know less, because of what these say.
    pub fn with_fewer(&mut self, why: Vec<String>) {
        if self.compared.unknown == 0 {
            self.compared.fewer = vec![Fewer { function: self.own, name: String::new(), why }];
        }
    }

    /// Whether it takes something for granted of other functions.
    pub fn was_told(&self) -> bool {
        self.again.is_some()
    }

    /// The number of the function.
    pub fn number(&self) -> u32 {
        self.own
    }

    /// What it was told of these.
    fn ends(&self, who: Who) -> &[Ends] {
        self.promises.iter().find(|(w, _)| *w == who).map_or(&[], |(_, ends)| ends)
    }

    /// Takes back what is void. Whether the last comparison depends on some of it.
    fn no_longer(&mut self, void: &HashSet<Promise>) -> bool {
        let (Some(it), used) = (&mut self.again, &self.used) else { return false };
        let said = &mut it.2;
        let without = |all: &mut Vec<Ends>, what: &dyn Fn(u32, End) -> Promise| {
            let mut some = false;
            for (e, k) in all.iter_mut().zip(0..) {
                for (end, _) in ends_of(*e).filter(|(end, _)| void.contains(&what(k, *end))) {
                    some |= used.has(what(k, end));
                    match end {
                        End::Least => e.0 = i64::MIN,
                        End::Greatest => e.1 = i64::MAX,
                    }
                }
            }
            some
        };
        let own = said.own;
        let mut changed = without(&mut said.params, &|k, end| Promise::Param(own, k, end));
        for (g, params, results) in &mut said.calls {
            without(params, &|k, end| Promise::Param(*g, k, end));
            changed |= without(results, &|k, end| Promise::Result(*g, k, end));
        }
        without(&mut said.results, &|k, end| Promise::Result(own, k, end));
        changed
    }

    /// Whether it breaks something that is `needed` and that it might keep if it takes for granted what it was told.
    fn might_keep(&self, needed: &Used, void: &HashSet<Promise>) -> bool {
        !self.told_all && self.broken.iter().any(|p| needed.has(*p) && !void.contains(p))
    }

    /// What it kept only as long as something did that is void now: it is broken.
    fn no_longer_given(&mut self, void: &HashSet<Promise>) {
        let other = |p: &Promise| match *p {
            Promise::Param(f, k, _) => Promise::Param(f, k, End::Greatest),
            Promise::Result(f, k, _) => Promise::Result(f, k, End::Greatest),
        };
        let broken = &mut self.broken;
        self.given.retain(|(p, needs)| {
            let holds = !needs.iter().any(|n| void.contains(n) || void.contains(&other(n)));
            if !holds && !broken.contains(p) {
                broken.push(*p);
            }
            holds
        });
    }

    /// Compares both graphs once more, with what is left of what it was told.
    fn once_more(&mut self) -> Result<(), Difference> {
        self.told_all = true;
        let Some(it) = &self.again else { return Ok(()) };
        let found = match &self.alone {
            // It would take too long.
            Some(_) if self.compared.steps > MOST_STEPS => None,
            _ => Some(check(&it.0, &it.1, &it.2, false)),
        };
        match (found, &self.alone) {
            (Some(Ok(Found { compared, broken, given, used })), _) => {
                (self.broken, self.given, self.used) = (broken, given, used);
                self.compared.steps += compared.steps;
                self.compared.again += compared.again + 1;
            }
            // Of what was given some may be broken by now. It is given again, and [`settle`] takes it back once more.
            (_, Some((broken, given))) => {
                (self.broken, self.given, self.used) = (broken.clone(), given.clone(), Used::These(Vec::new()));
            }
            (Some(Err(d)), None) => {
                self.again = None;
                return Err(d);
            }
            (None, None) => {}
        }
        Ok(())
    }
}

/// A function that needs nothing of what it was told is compared with it if somebody needs what it may keep then, until it has taken this many
/// steps. Then that is void.
pub(super) const MOST_STEPS: usize = 8_000;

/// Compares both graphs of a function, and keeps what [`settle`] needs.
pub fn compare(old: Function, new: Function, said: Said) -> Result<Passed, Difference> {
    let told = !said.params.is_empty() || said.calls.iter().any(|(_, _, results)| !results.is_empty());
    // Most functions need nothing of what they were told, and then it does not matter whether that holds.
    let first = match told.then(|| check(&old, &new, &said, true)) {
        // With what it was told it may pass, too, but if that turns out to be void, nothing would be left to do.
        Some(Err(d)) if said.untold => return Err(d),
        first => first.and_then(Result::ok),
    };
    let alone = first.as_ref().map(|f| (f.broken.clone(), f.given.clone()));
    let Found { compared, broken, given, used } = first.map_or_else(|| check(&old, &new, &said, false), Ok)?;
    let all = Passed::new(&old, &said, compared);
    let again = told.then(|| Box::new((old, new, said)));
    Ok(Passed { broken, given, used, told_all: alone.is_none(), alone, again, ..all })
}

/// For a function whose comparison is not finished with the fewest passes either ([`Difference::unfinished`]): it is taken as it is, if it was told
/// nothing. Nobody may take anything for granted that it has to keep.
pub fn unknown(old: &Function, said: &Said) -> Passed {
    let mut all = Passed::new(old, said, Compared { unknown: 1, ..Compared::NOTHING });
    all.broken.extend(all_of(&said.results, |k, end| Promise::Result(said.own, k, end)));
    for (g, params, _) in &said.calls {
        all.broken.extend(all_of(params, |k, end| Promise::Param(*g, k, end)));
    }
    all
}

/// What an instruction that calls no function may do to the memory.
fn by_itself(i: &Inst) -> Touches {
    let stores = matches!(&i.memory, Memory::Access(a) if a.store);
    Touches { memory: stores || i.touches.memory, size: i.touches.size }
}

fn all_of<'e>(ends: &'e [Ends], what: impl Fn(u32, End) -> Promise + 'e) -> impl Iterator<Item = Promise> + 'e {
    ends.iter().zip(0..).flat_map(|(e, k)| ends_of(*e).map(move |(end, _)| (k, end))).map(move |(k, end)| what(k, end))
}

/// Whether the promises hold, where the functions `from_outside` may be called with any arguments. Else those that are not as they should be, and
/// why. Then these can be made again and put in their places, and all of them settled once more.
pub fn settle(all: &mut [Passed], from_outside: &[u32], workers: Workers) -> Result<Compared, Vec<(u32, Difference)>> {
    let wrong = |f: u32, message: String| vec![(f, Difference::new(message))];
    // All were told the same.
    let mut said: HashMap<Who, &[Ends]> = HashMap::new();
    let here: HashSet<u32> = all.iter().map(|p| p.own).collect();
    let mut void: HashSet<Promise> = HashSet::new();
    for p in &*all {
        // Of one that was told nothing nothing is asked.
        for (what, ends) in p.promises.iter().filter(|(_, ends)| !ends.is_empty()) {
            if *said.entry(*what).or_insert(ends) != &ends[..] {
                return Err(wrong(p.own, format!("two functions were told different things of {what:?}")));
            }
            match what {
                Who::Params(g) if from_outside.contains(g) => void.extend(all_of(ends, |k, end| Promise::Param(*g, k, end))),
                Who::Results(g) if !here.contains(g) => void.extend(all_of(ends, |k, end| Promise::Result(*g, k, end))),
                _ => {}
            }
        }
        void.extend(&p.void);
    }
    // Whoever has to keep one was asked whether it does: a function its results, and all that call a function its parameters. A function that
    // was made without promises may not know of it.
    for p in &*all {
        let own = Who::Results(p.own);
        if let (Some(ends), []) = (said.get(&own), p.ends(own)) {
            void.extend(all_of(ends, |k, end| Promise::Result(p.own, k, end)));
        }
        for (g, _) in &p.calls {
            let who = Who::Params(*g);
            if let (Some(ends), []) = (said.get(&who), p.ends(who)) {
                void.extend(all_of(ends, |k, end| Promise::Param(*g, k, end)));
            }
        }
    }
    // What each does, and those that it calls.
    let mut touches: HashMap<u32, Touches> = HashMap::new();
    for p in &*all {
        let t = p.calls.iter().fold(p.touches, |t, (_, c)| t.and(*c));
        let known = touches.entry(p.own).or_default();
        *known = known.and(t);
    }
    for p in &*all {
        for (g, t) in &p.calls {
            // Of one that is not here nothing is known.
            let does = touches.get(g).copied().unwrap_or(Touches { memory: true, size: true });
            if t.and(does) != *t {
                return Err(wrong(p.own, format!("function {g} does more to the memory than was said of it")));
            }
        }
    }
    // Then what is broken somewhere is not said any more, and the functions whose comparison depended on it are compared once more. What somebody
    // needs and a function breaks that took nothing for granted is looked at again first. In the end nobody depends on what somebody breaks.
    let mut failed = Vec::new();
    loop {
        loop {
            let before = void.len();
            // This breaks more, and so it comes first: then nothing is broken that is not void when it ends.
            all.iter_mut().for_each(|p| p.no_longer_given(&void));
            void.extend(all.iter().filter(|p| p.told_all).flat_map(|p| &p.broken));
            if void.len() == before {
                break;
            }
        }
        let needed = Used::by_any(all.iter().map(|p| &p.used)).with(all.iter().flat_map(|p| &p.given));
        let those: Vec<&mut Passed> =
            all.iter_mut().filter_map(|p| (p.no_longer(&void) | p.might_keep(&needed, &void)).then_some(p)).collect();
        if those.is_empty() {
            break;
        }
        // Each of them takes a while, and the order in which they come out is always the same.
        let work = those.iter().map(|p| p.compared.steps).sum();
        let done = workers::each(workers.for_work(work, 1000), those, |p| p.once_more().map_err(|d| (p.own, d)));
        failed.extend(done.ok_or_else(|| wrong(0, "a comparison stopped".into()))?.into_iter().filter_map(Result::err));
    }
    if !failed.is_empty() {
        // What is void stays so.
        if let Some(p) = all.first_mut() {
            p.void = void.into_iter().collect();
        }
        return Err(failed);
    }
    let mut sum = Compared::default();
    for p in &*all {
        sum.functions += p.compared.functions;
        sum.before += p.compared.before;
        sum.after += p.compared.after;
        sum.steps += p.compared.steps;
        sum.again += p.compared.again;
        sum.fewer.extend(p.compared.fewer.iter().cloned());
        sum.unknown += p.compared.unknown;
    }
    Ok(sum)
}
