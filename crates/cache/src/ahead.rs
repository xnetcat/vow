//! Checking declarations on other threads before their turn comes.
//!
//! One thread goes through the program in its order, as without this: it looks into the cache, registers, counts and says what is
//! wrong. When a declaration is not in the cache, it waits for what a worker found out about it instead of checking it itself.
//!
//! # A worker
//!
//! Terms are `Rc`, so a thread shares none with another one. A worker has a kernel and a second checker of its own, and both know
//! nothing at first. They read what they are asked for ([`Later`]): a declaration of the program that comes before the one that they
//! check now, as the thread wrote it that checked it ([`ser`]). So a declaration is checked against the same declarations as on one
//! thread, whoever is ready first, and one that comes later is not found.
//!
//! A worker takes a declaration that mentions none which is not ready, the one with the longest chain of others behind it. What the kernel looks for by name alone can still
//! be one that is not, and then the worker waits. All of them may, for one that nobody has taken. That one is taken by the thread that
//! goes through the program, when it gets there and everything before it is done.
//!
//! The worker writes down what the kernel made of the declaration, and all others get that. It reads it again, too, and has the second
//! checker look at what it read.
//!
//! # Who decides
//!
//! [`Outcome::Checked`] says that the kernel accepted the declaration, and [`Outcome::Second`] that the second checker did, against
//! others of which a worker or this thread said the same. The thread that goes through the program takes the outcomes one by one, from
//! the first on. At one that is not `Checked` or not `Second` it sends the workers home, checks that declaration itself, and all that
//! follow: so an error is the same with any number of threads, and no result counts that was found beside a wrong declaration. An
//! outcome that is not there at all, since a worker panicked or ended, is an error of the program (`E2099`, "not verified").
//!
//! With a cache, workers start only after [`FIRST`] declarations in a row were not in it, and stop at one that is.

use std::cell::{Cell, OnceCell};
use std::collections::{HashMap, VecDeque};
use std::rc::Rc;
use std::sync::Arc;

use vow_core::later::{brings, Later};
use vow_core::workers::{Beside, Results, Workers};
use vow_core::{Decl, Diag, Name, Span};
use vow_kernel::{Env, Questions};

use crate::unit::{Is, Reader, Source, Unit, Units, Writer};
use crate::{on_stack_for, ser, sought, CachedEnv, SecondChecker};

/// The bytes of source text for which one more thread is worth starting.
const ENOUGH: usize = 60_000;
/// How many declarations in a row are not in the cache before workers start.
const FIRST: usize = 16;

#[cfg(test)]
mod tests;

/// A declaration that will be checked.
pub struct Coming {
    pub decl: Decl,
    /// Where [`CachedEnv::place`] will put it, if it does.
    pub at: Option<Span>,
    /// How many of the units of [`CachedEnv::start_with`], the first ones, come before it in the program.
    pub units: usize,
}

/// How to make a second checker that has nothing yet, on another thread.
pub type Maker = Arc<dyn Fn() -> Box<dyn SecondChecker> + Send + Sync>;

/// A declaration as bytes, with its position.
struct Written {
    bytes: Vec<u8>,
    span: Span,
}

impl Written {
    fn of(d: &Decl) -> Written {
        Written { bytes: on_stack_for(d, || ser::encode_shared(d)), span: d.span() }
    }

    /// `None` when it is nested too deep, which only what was not checked yet can be.
    fn read(&self) -> Option<Decl> {
        ser::decode_decl(&self.bytes, self.span, None, ser::MAX_DEPTH).ok()
    }
}

/// What a worker found out. Declaration `i` of [`Job::tasks`] has two places among the results: `i` for the kernel, and as far behind
/// the last of these for the second checker.
enum Outcome {
    /// The kernel accepted it.
    Checked {
        elab: Written,
        /// What the kernel looked for by name ([`Env::sought`]).
        asked: Vec<u8>,
    },
    /// The second checker accepted what the kernel made of it. Not there without a second checker.
    Second,
    /// It is to be checked again where the outcome counts: it is wrong, or depends on one that is.
    Not,
}

/// One declaration of a [`Job`].
struct Task {
    /// As it was parsed. `None`: its outcome is there from the start.
    decl: Option<Written>,
    /// See [`Coming`].
    at: Option<Span>,
    units: usize,
    /// What it brings ([`brings`]), and how many of these are not constructors or lemmas.
    names: Vec<String>,
    named: usize,
    is: Is,
}

/// All that the workers are told.
struct Job {
    tasks: Vec<Task>,
    /// What [`Units`] are made from, and whether each counts for what comes after it: a file whose unit did not was checked again.
    units: Vec<(Source, bool)>,
    second: Option<Maker>,
    #[cfg(test)]
    fault: Option<(usize, tests::Fault)>,
}

/// What a worker got of what it asked for.
#[derive(Clone, Copy, PartialEq)]
enum Had {
    All,
    /// It asked for a declaration that is [`Outcome::Not`], or that cannot be read.
    NotAll,
    /// Or for one without an outcome.
    Missing,
}

/// What a worker's checkers can look up: the declarations of the program before number `now`.
struct View {
    job: Arc<Job>,
    results: Arc<Results<Outcome>>,
    now: Cell<usize>,
    /// The place of each name, and the number of its declaration.
    names: HashMap<Name, (usize, usize)>,
    /// By place, the number of the declaration.
    places: Vec<usize>,
    /// The names that are neither constructors nor lemmas, with the number of their declaration, in order.
    named: Vec<(Name, usize)>,
    read: Vec<OnceCell<Option<Rc<Decl>>>>,
    /// Their places come after the others.
    units: Option<Rc<Units>>,
    had: Cell<Had>,
}

impl View {
    fn new(job: &Arc<Job>, results: &Arc<Results<Outcome>>) -> Option<View> {
        let (mut names, mut places, mut named) = (HashMap::new(), Vec::new(), Vec::new());
        for (i, task) in job.tasks.iter().enumerate() {
            for (k, name) in task.names.iter().enumerate() {
                let name = Name::from(&**name);
                if k < task.named {
                    named.push((name.clone(), i));
                }
                // Of a name that is there twice the first one: then the kernel says so.
                names.entry(name).or_insert((places.len(), i));
                places.push(i);
            }
        }
        let units: Vec<Unit> =
            job.units.iter().map(|((bytes, key, file), _)| Unit::read(bytes.clone(), key, *file)).collect::<Option<_>>()?;
        let units = if units.is_empty() { None } else { Some(Rc::new(Units::new(units)?)) };
        let read = job.tasks.iter().map(|_| OnceCell::new()).collect();
        let (job, results) = (job.clone(), results.clone());
        Some(View { job, results, now: Cell::new(0), names, places, named, read, units, had: Cell::new(Had::All) })
    }

    /// Number `i` is checked now. It can stand before the one that was checked last, and units between them count no more.
    fn at(&self, i: usize) {
        self.now.set(i);
        if let Some(units) = &self.units {
            units.count(|u| u < self.job.tasks[i].units && self.job.units[u].1);
        }
    }

    /// Something was not to be had.
    fn without<T>(&self, why: Had) -> Option<T> {
        if self.had.get() != Had::Missing {
            self.had.set(why);
        }
        None
    }

    fn decode(&self, i: usize) -> Option<Rc<Decl>> {
        let elab = match self.results.wait(i) {
            Some(Outcome::Checked { elab, .. }) => elab.read(),
            Some(_) => None,
            None => return self.without(Had::Missing),
        };
        let Some(d) = elab else { return self.without(Had::NotAll) };
        Some(Rc::new(match self.job.tasks[i].at {
            Some(at) => vow_core::place::at(&d, at),
            None => d,
        }))
    }

    /// The names of the declarations before this one that are `is`, those of units first.
    fn those<'a>(&'a self, units: impl Fn(&'a Units) -> Vec<&'a Name>, is: impl Fn(Is) -> bool) -> Vec<&'a Name> {
        let before = self.named.partition_point(|(_, i)| *i < self.now.get());
        let own = self.named[..before].iter().filter(|(_, i)| is(self.job.tasks[*i].is)).map(|(n, _)| n);
        self.units.iter().flat_map(|u| units(u)).chain(own).collect()
    }
}

impl Later for View {
    fn place(&self, name: &str) -> Option<usize> {
        match self.names.get(name) {
            Some((place, i)) => (*i < self.now.get()).then_some(*place),
            None => self.units.as_ref()?.place(name).map(|p| p + self.places.len()),
        }
    }

    fn places(&self) -> usize {
        self.places.len() + self.units.as_ref().map_or(0, |u| u.places())
    }

    fn decl(&self, place: usize) -> Option<Rc<Decl>> {
        match self.places.get(place) {
            Some(i) => self.read[*i].get_or_init(|| self.decode(*i)).clone(),
            None => self.units.as_ref()?.decl(place - self.places.len()).or_else(|| self.without(Had::NotAll)),
        }
    }

    fn refused(&self, _: usize) {
        self.without::<()>(Had::NotAll);
    }

    fn names(&self) -> Vec<&Name> {
        self.those(|u| u.names(), |_| true)
    }

    fn axioms(&self) -> Vec<&Name> {
        self.those(|u| u.axioms(), |is| is == Is::Axiom)
    }

    fn assumed(&self) -> Vec<&Name> {
        self.those(|u| u.assumed(), Is::assumed)
    }

    fn linked(&self) -> Vec<&Name> {
        self.those(|u| u.linked(), Is::linked)
    }
}

/// The two checkers of a worker, which have declared nothing themselves. Each declaration is checked by a copy of them, since the next
/// one can be of further ahead. What was read of the others stays.
struct Worker {
    view: Rc<View>,
    env: Env,
    second: Option<Box<dyn SecondChecker>>,
}

impl Worker {
    fn new(job: &Arc<Job>, results: &Arc<Results<Outcome>>) -> Option<Worker> {
        let view = Rc::new(View::new(job, results)?);
        let mut env = Env::new();
        env.assume_later(view.clone());
        let mut second = job.second.as_ref().map(|make| make());
        if second.as_mut().is_some_and(|s| !s.assume_later(view.clone())) {
            return None;
        }
        Some(Worker { view, env, second })
    }

    /// Checks declaration `i` and gives its outcomes. `false`: one of them is not there.
    fn check(&mut self, i: usize) -> bool {
        self.look_at(i);
        let (results, second) = (&self.view.results, self.view.job.tasks.len() + i);
        match results.get(i) {
            Some(Outcome::Checked { .. }) => self.second.is_none() || results.get(second).is_some(),
            Some(_) => true,
            None => false,
        }
    }

    fn look_at(&mut self, i: usize) {
        let (job, results) = (self.view.job.clone(), self.view.results.clone());
        #[cfg(test)]
        if let Some((_, fault)) = job.fault.filter(|(at, _)| *at == i) {
            return fault.happens(i, &results);
        }
        self.view.at(i);
        let elab = self.by_kernel(&job.tasks[i]);
        // From the first time on that something was not to be had, a verdict says nothing.
        let had = || match self.view.had.get() {
            Had::All => Some(true),
            Had::NotAll => Some(false),
            Had::Missing => None,
        };
        // Nothing can be said about it when something else has no outcome.
        let Some(all) = had() else { return };
        let Some((elab, outcome)) = elab.filter(|_| all) else { return results.give(i, Outcome::Not) };
        results.give(i, outcome);
        let Some(second) = &self.second else { return };
        let accepted = second.copy().is_some_and(|mut s| s.check(&elab).is_ok());
        let Some(all) = had() else { return };
        results.give(job.tasks.len() + i, if accepted && all { Outcome::Second } else { Outcome::Not });
    }

    /// The declaration as all others get it, and in writing.
    fn by_kernel(&self, task: &Task) -> Option<(Decl, Outcome)> {
        let mut env = self.env.clone();
        let elab = Written::of(&env.check_decl(&task.decl.as_ref()?.read()?).ok()?);
        let mut asked = Writer::default();
        sought::write(&env.sought(), &mut asked);
        let read = elab.read()?;
        // Those that it was said to bring are what the others look for.
        brings(&read).iter().map(|n| &**n).eq(task.names.iter().map(|n| &**n)).then_some((read, Outcome::Checked { elab, asked: asked.0 }))
    }
}

/// What the thread that goes through the program knows of those that work ahead.
pub(crate) struct Ahead {
    workers: Workers,
    /// What it has accepted so far, in order.
    own: Vec<Rc<Decl>>,
    coming: VecDeque<Coming>,
    /// The bytes of their source.
    size: usize,
    /// How many in a row were not in the cache, and how many have to be.
    misses: usize,
    needed: usize,
    /// [`ENOUGH`].
    enough: usize,
    /// Those at work, and how many declarations their job has. The number of one in it is how many were accepted before it.
    pool: Option<(Beside<Outcome>, usize)>,
    #[cfg(test)]
    pub fault: Option<(usize, tests::Fault)>,
}

/// What is known of the declaration that is to be checked now.
pub(crate) enum Known {
    Nothing,
    /// The kernel accepted it, and the second checker if there is one.
    Checked(Box<(Decl, Questions)>),
    /// A worker had it, and there is no outcome.
    Lost,
}

impl Ahead {
    pub fn new(workers: Workers, cached: bool) -> Ahead {
        Ahead {
            workers,
            own: Vec::new(),
            coming: VecDeque::new(),
            size: 0,
            misses: 0,
            needed: if cached { FIRST } else { 1 },
            enough: ENOUGH,
            pool: None,
            #[cfg(test)]
            fault: None,
        }
    }

    fn size_of(d: &Decl) -> usize {
        let at = d.span();
        at.end.saturating_sub(at.start) as usize
    }

    /// Whether `d` is the one that comes next, which it then no longer is. If not, nothing is known of what comes.
    fn next(&mut self, d: &Decl) -> bool {
        match self.coming.pop_front() {
            Some(c) if c.decl.name() == d.name() && c.decl.span() == d.span() => {
                self.size -= Ahead::size_of(d);
                true
            }
            _ => {
                self.stop();
                false
            }
        }
    }

    /// Nothing is known of what comes.
    pub fn stop(&mut self) {
        self.pool = None;
        self.coming.clear();
        self.size = 0;
    }

    /// `d` was in the cache.
    pub fn was_known(&mut self, d: &Decl) {
        self.next(d);
        if self.pool.take().is_some() {
            self.needed *= 4;
        }
        self.misses = 0;
    }

    /// `d` is right, and the next one in the job if there is one.
    pub fn accepted(&mut self, d: &Decl) {
        let i = self.own.len();
        if let Some((pool, _)) = self.pool.as_ref().filter(|(p, _)| p.results.get(i).is_none()) {
            pool.results.give(i, Outcome::Checked { elab: Written::of(d), asked: Vec::new() });
        }
        self.own.push(Rc::new(d.clone()));
    }

    /// The last one is at `at` now.
    pub fn placed(&mut self, at: Span) {
        if let Some(d) = self.own.last_mut() {
            *d = Rc::new(vow_core::place::at(d, at));
        }
    }

    /// Starts workers for all that comes, if that is worth it.
    fn start(&mut self, second: Option<Option<Maker>>, units: Option<&Rc<Units>>) {
        let threads = self.workers.for_work(self.size, self.enough);
        let Some(second) = second.filter(|_| threads > 1 && self.misses >= self.needed) else { return };
        // What a name stands for, to know which ones have to be ready before.
        let mut brought: HashMap<Name, usize> = HashMap::new();
        let all = self.own.iter().map(|d| &**d).chain(self.coming.iter().map(|c| &c.decl));
        all.enumerate().for_each(|(i, d)| brings(d).into_iter().for_each(|n| _ = brought.entry(n).or_insert(i)));
        let (first, parts) = (self.own.len(), self.own.len() + self.coming.len());
        let before = |i: usize| {
            let decl = i.checked_sub(first).map(|k| &self.coming[k].decl);
            let named = decl.into_iter().flat_map(|d| ser::deps(d).into_iter().chain(ser::implicit_deps(d)));
            named.filter_map(|n| brought.get(&n).copied()).collect::<Vec<_>>()
        };
        // This thread takes them in their order, and the others see to it that no long chain is left for the end.
        let size = |i: usize| i.checked_sub(first).map_or(0, |k| Ahead::size_of(&self.coming[k].decl) + 50);
        let results = Results::new(parts, parts, before).longest_first(size);
        for (i, d) in self.own.iter().enumerate() {
            results.take(i);
            results.give(i, Outcome::Checked { elab: Written::of(d), asked: Vec::new() });
        }
        let task = |d: &Decl, at, units, decl: Option<Written>| {
            let names = brings(d).iter().map(|n| n.to_string()).collect();
            Task { decl, at, units, names, named: d.names().count(), is: Is::of(d) }
        };
        let known = self.own.iter().map(|d| task(d, None, 0, None));
        let tasks = known.chain(self.coming.iter().map(|c| task(&c.decl, c.at, c.units, Some(Written::of(&c.decl))))).collect();
        let before = self.coming.front().map_or(0, |c| c.units);
        let units =
            units.iter().flat_map(|all| all.all().iter().enumerate().map(|(i, u)| (u.source(), i >= before || all.counts(u)))).collect();
        let job = Job {
            tasks,
            units,
            second,
            #[cfg(test)]
            fault: self.fault,
        };
        let job = Arc::new(job);
        // This thread is not one of them: most of the time it waits.
        #[cfg(test)]
        let threads = if matches!(self.fault, Some((_, tests::Fault::NoThread))) { 0 } else { threads };
        let begin = move |results: &Arc<Results<Outcome>>| Worker::new(&job, results);
        let pool = Beside::start(threads, results, begin, |w, i| w.as_mut().is_some_and(|w| w.check(i)));
        if pool.is_none() {
            // The system gives no thread, and nobody asks again: all of the above for each declaration would take too long.
            self.workers = Workers::default();
        }
        self.pool = pool.map(|p| (p, parts));
    }
}

impl CachedEnv {
    /// Lets `workers` threads check what [`CachedEnv::expect`] says. For an environment that has nothing yet and no memory, with a
    /// second checker, if any, that can be made again ([`SecondChecker::maker`]); in others nothing changes.
    pub fn work_with(&mut self, workers: Workers) {
        let first = self.reused + self.checked == 0 && self.recall.is_none();
        if workers.0 > 1 && first && self.second_again().is_some() {
            self.ahead = Some(Ahead::new(workers, self.cache.is_some()));
        }
    }

    /// `coming` are the declarations that will be checked next, in this order. If others are, no harm is done.
    pub fn expect(&mut self, coming: Vec<Coming>) {
        if let Some(a) = &mut self.ahead {
            a.stop();
            a.size = coming.iter().map(|c| Ahead::size_of(&c.decl)).sum();
            a.coming = coming.into();
        }
    }

    /// Whether something is known of what comes ([`CachedEnv::expect`]).
    pub fn expects(&self) -> bool {
        self.ahead.as_ref().is_none_or(|a| !a.coming.is_empty())
    }

    /// `None` when there is a second checker that cannot be made again.
    fn second_again(&self) -> Option<Option<Maker>> {
        match &self.second {
            Some(s) => s.maker().map(Some),
            None => Some(None),
        }
    }

    /// What a worker found out about `decl`, which is not in the cache. If it is right, it is registered here now.
    pub(crate) fn known(&mut self, decl: &Decl) -> Known {
        let second = self.second_again();
        let Some(ahead) = &mut self.ahead else { return Known::Nothing };
        if ahead.pool.is_none() {
            ahead.misses += 1;
            ahead.start(second, self.units.as_ref());
        }
        if !ahead.next(decl) {
            return Known::Nothing;
        }
        let Some((pool, parts)) = &ahead.pool else { return Known::Nothing };
        let i = ahead.own.len();
        if pool.results.take(i) {
            // The others get it from `accepted`.
            return Known::Nothing;
        }
        let kernel = pool.results.wait(i);
        // The second checker looks only at what the kernel accepted.
        let second = match kernel {
            Some(Outcome::Checked { .. }) if self.second.is_some() => pool.results.wait(parts + i),
            _ => Some(&Outcome::Second),
        };
        let (elab, asked) = match (kernel, second) {
            (Some(Outcome::Checked { elab, asked }), Some(Outcome::Second)) => (elab.read(), sought::read(&mut Reader(asked))),
            (Some(_), Some(_)) => {
                self.ahead = None;
                return Known::Nothing;
            }
            _ => {
                self.ahead = None;
                return Known::Lost;
            }
        };
        let mut registered = |elab: &Decl| {
            elab.names().eq(decl.names())
                && self.env.assume_decl(elab).is_ok()
                && self.second.as_mut().is_none_or(|s| s.assume(elab).is_ok())
        };
        match (elab, asked) {
            (Some(elab), Some(asked)) if registered(&elab) => Known::Checked(Box::new((elab, asked))),
            _ => {
                self.ahead = None;
                Known::Lost
            }
        }
    }

    /// The error for a declaration that a worker had and said nothing about.
    pub(crate) fn lost(decl: &Decl) -> Diag {
        let msg = format!("a thread of the compiler ended before `{}` was checked: it is not verified", decl.name());
        Diag::new(vow_kernel::codes::E_INTERNAL, decl.span(), msg).note("please report this as a compiler bug, with this program")
    }
}
