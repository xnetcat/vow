//! Work on several processors whose result does not depend on how many there are.
//!
//! The parts of a piece of work have numbers, and each says which of those before it have to be done first. A thread takes the
//! smallest number for which they are, or the one that most depends on ([`Results::longest_first`]). What a part gives goes to the slot of its number, so that whoever puts the parts together goes
//! by the numbers and not by who was ready first.
//!
//! **A part can be missing.** When one panics, or says that it gives nothing, no thread takes another number, and nobody waits any
//! more. Whoever decides something from the results has to look for every one of them: [`Results::all`] is `None` when one is missing.

use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};

use crate::stack;

/// How many threads may do a piece of work: 1 by default.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Workers(pub usize);

impl Workers {
    /// The threads for `work`, if one is worth starting for each `enough` of it: that takes about as long as 100,000 instructions.
    pub fn for_work(self, work: usize, enough: usize) -> usize {
        self.0.min(work / enough.max(1)).max(1)
    }
}

impl Default for Workers {
    fn default() -> Workers {
        Workers(1)
    }
}

/// Says nothing about the number. Options are written into the keys of what is remembered, and what is made does not depend on this.
impl std::fmt::Debug for Workers {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Workers")
    }
}

/// What the parts of a piece of work gave, by number.
pub struct Results<T> {
    slots: Box<[OnceLock<T>]>,
    queue: Mutex<Queue>,
    /// Something in `queue` or `slots` is another now.
    changed: Condvar,
}

/// Which parts are to be done.
struct Queue {
    /// Those that can be done now, after how much depends on them. One that was taken with [`Results::take`] may still be among them.
    ready: BinaryHeap<(usize, Reverse<usize>)>,
    /// By part, see [`Results::longest_first`].
    behind: Vec<usize>,
    taken: Vec<bool>,
    /// How many are not taken.
    left: usize,
    /// How many each has to wait for, and which ones wait for it.
    open: Vec<usize>,
    after: Vec<Vec<usize>>,
    stopped: bool,
}

impl<T> Results<T> {
    /// For `parts` parts, each of which needs what those with the numbers `before` gave: only smaller numbers count. Another
    /// `more` slots behind them have no part, and somebody has to fill them ([`Results::give`]).
    pub fn new<B: IntoIterator<Item = usize>>(parts: usize, more: usize, before: impl Fn(usize) -> B) -> Results<T> {
        let (mut open, mut after) = (vec![0; parts], vec![Vec::new(); parts]);
        for (i, open) in open.iter_mut().enumerate() {
            for b in before(i).into_iter().filter(|b| *b < i) {
                *open += 1;
                after[b].push(i);
            }
        }
        let ready = (0..parts).filter(|i| open[*i] == 0).map(|i| (0, Reverse(i))).collect();
        Results {
            slots: (0..parts + more).map(|_| OnceLock::new()).collect(),
            queue: Mutex::new(Queue { ready, behind: vec![0; parts], taken: vec![false; parts], left: parts, open, after, stopped: false }),
            changed: Condvar::new(),
        }
    }

    /// The same, but of the parts that can be done, first the one with the most work in a chain of parts that need each other, itself and
    /// what comes after it. Without this it is the one with the smallest number.
    pub fn longest_first(self, work: impl Fn(usize) -> usize) -> Results<T> {
        let mut queue = self.queue();
        for i in (0..queue.behind.len()).rev() {
            queue.behind[i] = work(i) + queue.after[i].iter().map(|j| queue.behind[*j]).max().unwrap_or(0);
        }
        let ready = queue.ready.iter().map(|(_, i)| (queue.behind[i.0], *i)).collect();
        queue.ready = ready;
        drop(queue);
        self
    }

    fn queue(&self) -> MutexGuard<'_, Queue> {
        self.queue.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// What is in slot `i` now.
    pub fn get(&self, i: usize) -> Option<&T> {
        self.slots.get(i)?.get()
    }

    /// What is in slot `i`, once there is something. `None` when there will not be: something went wrong, there or elsewhere. A part
    /// that waits for one that it did not name can wait for ever, unless somebody who is no part takes those that nobody has.
    pub fn wait(&self, i: usize) -> Option<&T> {
        let slot = self.slots.get(i)?;
        let mut queue = None;
        loop {
            if let Some(there) = slot.get() {
                return Some(there);
            }
            let queue_now = queue.take().unwrap_or_else(|| self.queue());
            if slot.get().is_none() {
                if queue_now.stopped {
                    return None;
                }
                queue = Some(self.changed.wait(queue_now).unwrap_or_else(PoisonError::into_inner));
            }
        }
    }

    /// Fills slot `i`, which is empty.
    pub fn give(&self, i: usize, result: T) {
        let _ = self.slots[i].set(result);
        let mut queue = self.queue();
        let queue = &mut *queue;
        for j in queue.after.get_mut(i).map(std::mem::take).unwrap_or_default() {
            queue.open[j] -= 1;
            if queue.open[j] == 0 {
                queue.ready.push((queue.behind[j], Reverse(j)));
            }
        }
        self.changed.notify_all();
    }

    /// Whether part `i` is for the caller now: nobody had it.
    pub fn take(&self, i: usize) -> bool {
        let mut queue = self.queue();
        let free = !queue.stopped && queue.taken.get(i) == Some(&false);
        if free {
            queue.taken[i] = true;
            queue.left -= 1;
            self.changed.notify_all();
        }
        free
    }

    /// The next part for this thread, once there is one.
    fn next(&self) -> Option<usize> {
        let mut queue = self.queue();
        while !queue.stopped && queue.left > 0 {
            match queue.ready.pop() {
                Some((_, Reverse(i))) if queue.taken[i] => {}
                Some((_, Reverse(i))) => {
                    queue.taken[i] = true;
                    queue.left -= 1;
                    if queue.left == 0 {
                        self.changed.notify_all();
                    }
                    return Some(i);
                }
                None => queue = self.changed.wait(queue).unwrap_or_else(PoisonError::into_inner),
            }
        }
        None
    }

    /// No thread takes another part, and whoever waits for one gets nothing.
    pub fn stop(&self) {
        self.queue().stopped = true;
        self.changed.notify_all();
    }

    /// All results, in order, or `None` when one is missing.
    pub fn all(self) -> Option<Vec<T>> {
        self.slots.into_vec().into_iter().map(OnceLock::into_inner).collect()
    }

    /// Does one part after the other until there is none left or somebody stopped the work, as `part` does when it says `false`.
    fn work<W>(&self, begin: impl FnOnce() -> W, mut part: impl FnMut(&mut W, usize) -> bool) {
        // Whatever way this thread leaves, the others must not wait for what it had.
        struct Leaves<'a, T>(&'a Results<T>);
        impl<T> Drop for Leaves<'_, T> {
            fn drop(&mut self) {
                if std::thread::panicking() {
                    self.0.stop();
                }
            }
        }
        let _leaves = Leaves(self);
        let mut mine = begin();
        while let Some(i) = self.next() {
            if !part(&mut mine, i) {
                self.stop();
            }
        }
    }
}

/// Does the parts of `results` on up to `threads` threads, this one among them. Each thread makes a value with `begin` for those that
/// it does. A part finds what it needs with [`Results::get`]. With one thread, or where the system gives no other, all is done here,
/// one part after the other.
pub fn run<T: Send + Sync, W>(
    threads: usize,
    results: Results<T>,
    begin: impl Fn() -> W + Sync,
    part: impl Fn(&mut W, usize, &Results<T>) -> Option<T> + Sync,
) -> Results<T> {
    let one = |mine: &mut W, i: usize| part(mine, i, &results).map(|r| results.give(i, r)).is_some();
    let work = || results.work(&begin, one);
    std::thread::scope(|scope| {
        // A panic there is a part that is missing, and that is for the caller to see: `work` has stopped the others.
        let there = || stack::marked(|| _ = catch_unwind(AssertUnwindSafe(work)));
        let start = |_: &usize| stack::start_full(|b| b.spawn_scoped(scope, there));
        let _started = (1..may_start(threads.min(results.slots.len()))).take_while(start).count();
        // One here goes on when the others have ended.
        work();
    });
    results
}

/// The compiler in a page has one thread.
fn may_start(threads: usize) -> usize {
    if cfg!(target_arch = "wasm32") {
        0
    } else {
        threads
    }
}

/// What `part` makes of each of `all`, in order. `None` when one is missing, because something panicked on another thread.
pub fn each<I: Send, T: Send>(threads: usize, all: Vec<I>, part: impl Fn(I) -> T + Sync) -> Option<Vec<T>> {
    if threads <= 1 {
        return Some(all.into_iter().map(part).collect());
    }
    // Each is taken by the one thread that has its number.
    let all: Vec<Mutex<Option<I>>> = all.into_iter().map(|i| Mutex::new(Some(i))).collect();
    let taken = |i: usize| all[i].lock().unwrap_or_else(PoisonError::into_inner).take();
    let made = run(threads, Results::new(all.len(), 0, |_| []), || (), |(), i, _| Some(Mutex::new(part(taken(i)?))));
    let made = made.all()?;
    Some(made.into_iter().map(|m| m.into_inner().unwrap_or_else(PoisonError::into_inner)).collect())
}

/// Threads that do the parts of [`Beside::results`] while this one goes on. When this goes away they stop, each after the part that it
/// is doing, and nobody waits for that.
pub struct Beside<T> {
    pub results: Arc<Results<T>>,
}

impl<T: Send + Sync + 'static> Beside<T> {
    /// Up to `threads` of them, fewer where the system has no room for more. `None` when there is none. `part` gives the results itself;
    /// `false`: something is missing.
    pub fn start<W>(
        threads: usize,
        results: Results<T>,
        begin: impl Fn(&Arc<Results<T>>) -> W + Send + Sync + 'static,
        part: impl Fn(&mut W, usize) -> bool + Send + Sync + 'static,
    ) -> Option<Beside<T>> {
        let results = Arc::new(results);
        let its = results.clone();
        let work = Arc::new(move || its.work(|| begin(&its), &part));
        let start = |_: &usize| {
            let work = work.clone();
            stack::start_full(|b| b.spawn(move || stack::marked(|| _ = catch_unwind(AssertUnwindSafe(|| work())))))
        };
        let started = (0..may_start(threads)).take_while(start).count();
        (started > 0).then_some(Beside { results })
    }
}

impl<T> Drop for Beside<T> {
    fn drop(&mut self) {
        self.results.stop();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each needs the one of half its number, and that before it if that is not divisible by five.
    fn sums(threads: usize) -> Option<Vec<usize>> {
        let before = |i: usize| [Some(i / 2), i.checked_sub(1).filter(|i| i % 5 > 0)].into_iter().flatten().filter(move |b| *b < i);
        let results = Results::new(500, 0, before);
        let part = |(): &mut (), i: usize, all: &Results<usize>| Some(before(i).map(|b| all.get(b).unwrap() % 1000).sum::<usize>() + i);
        run(threads, results, || (), part).all()
    }

    #[test]
    fn the_results_are_in_the_order_of_the_numbers() {
        let one = sums(1).unwrap();
        assert_eq!((one.len(), &one[..5]), (500, &[0, 1, 4, 8, 16][..]));
        for threads in [2, 16] {
            assert_eq!(sums(threads).as_ref(), Some(&one));
            assert_eq!(each(threads, (0..100).collect(), |i| i * 2), Some((0..200).step_by(2).collect()));
        }
    }

    #[test]
    fn a_part_that_is_missing_ends_the_work_and_is_seen() {
        for threads in [1, 2, 16] {
            let with = |leaves_out: usize| {
                let results = Results::new(50, 0, |i| [leaves_out].into_iter().filter(move |l| *l < i));
                run(threads, results, || (), |(), i, _| (i != leaves_out).then_some(i))
            };
            let all = with(20);
            assert!((0..50).all(|i| all.get(i).is_some() == (i < 20)) || threads > 1);
            assert!((20..50).all(|i| all.get(i).is_none()));
            assert!(all.all().is_none());
            assert_eq!(with(50).all().unwrap().len(), 50);
        }
    }

    #[test]
    fn a_panic_elsewhere_is_a_part_that_is_missing() {
        let me = std::thread::current().id();
        let part = |(): &mut (), i: usize, all: &Results<usize>| {
            if std::thread::current().id() != me {
                panic!("a test");
            }
            // Until one of the others has one.
            all.wait(50);
            Some(i)
        };
        assert!(run(4, Results::new(50, 1, |_| []), || (), part).all().is_none());
    }

    #[test]
    fn beside_this_thread() {
        let results = Results::new(100, 1, |i| i.checked_sub(1));
        assert!(results.take(0) && !results.take(0) && !results.take(100));
        results.give(0, 7);
        let start = |begin: fn() -> usize, results: Results<usize>| {
            let part = move |k: &mut usize, i: usize, all: &Results<usize>| {
                *k += 1;
                if i < 90 {
                    all.give(i, *k * 1000 + i);
                }
                i < 90
            };
            Beside::start(3, results, move |all| (begin(), all.clone()), move |(k, all), i| part(k, i, all)).unwrap()
        };
        let b = start(|| 0, results);
        assert_eq!(b.results.wait(0), Some(&7));
        assert!((1..90).all(|i| b.results.wait(i).is_some_and(|r| r % 1000 == i)));
        // One gives nothing: there are no more after that, and nobody waits for ever.
        assert_eq!((b.results.wait(90), b.results.wait(100), b.results.take(95)), (None, None, false));
        let b = start(|| panic!("a test"), Results::new(10, 0, |_| []));
        assert_eq!(b.results.wait(3), None);
    }

    #[test]
    fn the_longest_chain_comes_first() {
        // 1, 3 and 5 are a chain, and 6 is long alone.
        let results = || Results::new(7, 0, |i| [i.wrapping_sub(2)].into_iter().filter(move |_| matches!(i, 3 | 5)));
        let order = |results: Results<usize>| {
            let mut order = Vec::new();
            results.work(
                || (),
                |(), i| {
                    order.push(i);
                    results.give(i, i);
                    true
                },
            );
            order
        };
        assert_eq!(order(results()), [0, 1, 2, 3, 4, 5, 6]);
        assert_eq!(order(results().longest_first(|i| if i == 6 { 25 } else { 10 })), [1, 6, 3, 0, 2, 4, 5]);
    }

    /// The caller has the only one that can be done: the others wait for it, and not for ever.
    #[test]
    fn a_part_that_the_caller_took() {
        let results = Results::new(3, 0, |i| (i > 0).then_some(0));
        assert!(results.take(0));
        let b = Beside::start(
            2,
            results,
            |all| all.clone(),
            |all, i| {
                all.give(i, all.get(0).unwrap() + i);
                true
            },
        );
        let b = b.unwrap();
        std::thread::yield_now();
        b.results.give(0, 10);
        assert_eq!((b.results.wait(1), b.results.wait(2)), (Some(&11), Some(&12)));
    }

    #[test]
    fn as_many_threads_as_there_is_work_for() {
        let of = |work| Workers(4).for_work(work, 100);
        assert_eq!([0, 199, 200, 399, 100_000].map(of), [1, 1, 2, 3, 4]);
        assert_eq!(Workers::default().for_work(1 << 40, 1), 1);
        assert_eq!(format!("{:?}", Workers(3)), format!("{:?}", Workers(4)));
    }
}
