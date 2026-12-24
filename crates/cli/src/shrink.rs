//! Makes the tape of a failing test case smaller (std/gen.vow, `vow test`).
//!
//! A tape is a list of choices, numbers without sign from which a generator makes the values. It
//! is better the shorter it is, and of two with the same length the one that comes first in the
//! order of the numbers: generators are written so that this is the simpler value. Everything here
//! works on the numbers alone. What they mean only the generator knows, so every candidate is made
//! into a value and tried, and the tape that counts is the one of the choices that were really
//! taken.
//!
//! The passes are those of Hypothesis and of its small model `minithesis`, by the same names where
//! they have one: delete, zero, lower, sort, redistribute.

use std::collections::HashSet;
use std::time::Instant;

/// A part of a tape that belongs together: `tape[start .. end]`. `what` tells which parts make the same
/// kind of thing, and is 0 for an element of a container, whose first choice says that it is there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    pub what: u64,
    pub start: usize,
    pub end: usize,
}

/// The choices that a generator took, and their parts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tape {
    pub choices: Vec<u64>,
    pub parts: Vec<Part>,
}

impl Tape {
    /// The choices without the zeros at the end, which every tape has there.
    pub fn trimmed(&self) -> &[u64] {
        trimmed(&self.choices)
    }
}

fn trimmed(choices: &[u64]) -> &[u64] {
    let end = choices.iter().rposition(|c| *c != 0).map_or(0, |i| i + 1);
    &choices[..end]
}

fn simpler(a: &[u64], b: &[u64]) -> bool {
    (a.len(), a) < (b.len(), b)
}

#[derive(Debug)]
pub struct Shrunk {
    pub best: Tape,
    /// The tapes before it, each simpler than the one before.
    pub path: Vec<Tape>,
    pub tries: usize,
    /// Whether there was no time to try everything.
    pub stopped: bool,
}

/// Looks for the simplest tape that `fails` still. `fails` gives the choices that were taken when the test fails for
/// the candidate, and `None` when it passes, when it fails in another way or when there is no such value.
pub fn shrink(start: Tape, deadline: Instant, fails: &mut dyn FnMut(&[u64]) -> Option<Tape>) -> Shrunk {
    let mut s = Shrinker { best: start, path: Vec::new(), seen: HashSet::new(), tries: 0, stopped: false, deadline, fails };
    loop {
        let before = s.path.len();
        s.delete_parts();
        s.delete_runs();
        s.put_inner();
        s.zero();
        s.lower();
        s.lower_together();
        s.lower_pairs();
        s.shift();
        s.sort();
        s.redistribute();
        s.lower_and_delete();
        if s.path.len() == before {
            s.scan();
        }
        if s.path.len() == before || s.stopped {
            break;
        }
    }
    Shrunk { best: s.best, path: s.path, tries: s.tries, stopped: s.stopped }
}

struct Shrinker<'a> {
    best: Tape,
    path: Vec<Tape>,
    seen: HashSet<Vec<u64>>,
    tries: usize,
    stopped: bool,
    deadline: Instant,
    fails: &'a mut dyn FnMut(&[u64]) -> Option<Tape>,
}

impl Shrinker<'_> {
    /// Whether `candidate` is a simpler tape that fails, which then is the best.
    fn attempt(&mut self, candidate: &[u64]) -> bool {
        // Zeros at the end change nothing: a tape has them there anyhow.
        if self.stopped || !simpler(candidate, &self.best.choices) || !self.seen.insert(trimmed(candidate).to_vec()) {
            return false;
        }
        if Instant::now() >= self.deadline {
            self.stopped = true;
            return false;
        }
        self.tries += 1;
        match (self.fails)(candidate) {
            Some(t) if simpler(&t.choices, &self.best.choices) => {
                let old = std::mem::replace(&mut self.best, t);
                self.path.push(old);
                true
            }
            _ => false,
        }
    }

    fn len(&self) -> usize {
        self.best.choices.len()
    }

    fn without(&self, start: usize, end: usize) -> Vec<u64> {
        let c = &self.best.choices;
        [&c[..start.min(c.len())], &c[end.min(c.len())..]].concat()
    }

    /// Rows of parts of the same kind that follow each other directly, such as the elements of a vector.
    fn rows(&self) -> Vec<Vec<Part>> {
        let mut parts: Vec<Part> = self.best.parts.iter().filter(|p| p.start < p.end).copied().collect();
        // Outer parts before inner ones.
        parts.sort_by_key(|p| (p.start, std::cmp::Reverse(p.end)));
        let mut rows: Vec<Vec<Part>> = Vec::new();
        for p in parts {
            match rows.iter_mut().rev().find(|r| r[r.len() - 1].end == p.start && r[0].what == p.what) {
                Some(r) => r.push(p),
                None => rows.push(vec![p]),
            }
        }
        rows
    }

    /// Takes out elements: half of a row at once, then a quarter, and so on.
    fn delete_parts(&mut self) {
        let mut at = 0;
        // After a success the rows are others; the ones before `at` had their turn.
        while let Some(row) = self.rows().get(at).cloned() {
            let mut size = row.len();
            let mut row = row;
            while size > 0 && !self.stopped {
                let mut end = row.len();
                let mut changed = false;
                while end >= size {
                    let candidate = self.without(row[end - size].start, row[end - 1].end);
                    if self.attempt(&candidate) {
                        changed = true;
                        match self.rows().get(at) {
                            Some(r) => row = r.clone(),
                            None => break,
                        }
                        end = end.min(row.len());
                        if end < size {
                            break;
                        }
                    } else {
                        end -= size.min(end).max(1);
                    }
                }
                size = if changed { size.min(row.len()) / 2 } else { size / 2 };
            }
            at += 1;
        }
    }

    /// Takes out choices that follow each other, wherever they are.
    fn delete_runs(&mut self) {
        for size in [8, 4, 3, 2, 1] {
            let mut end = self.len();
            while end >= size && !self.stopped {
                let candidate = self.without(end - size, end);
                if self.attempt(&candidate) {
                    end = end.min(self.len());
                } else {
                    end -= 1;
                }
            }
        }
    }

    /// Puts a part into the place of a larger one of the same kind around it: a subtree for the tree.
    fn put_inner(&mut self) {
        'again: loop {
            let parts: Vec<Part> = self.best.parts.iter().filter(|p| p.what != 0).copied().collect();
            for outer in &parts {
                for inner in parts.iter().filter(|p| p.what == outer.what && p.start > outer.start && p.end <= outer.end) {
                    let c = &self.best.choices;
                    let candidate = [&c[..outer.start], &c[inner.start..inner.end], &c[outer.end..]].concat();
                    if self.attempt(&candidate) {
                        continue 'again;
                    }
                }
            }
            break;
        }
    }

    fn zero(&mut self) {
        let mut at = 0;
        while let Some(p) = self.best.parts.get(at).copied() {
            // An element stays, but is the simplest one.
            let start = p.start + usize::from(p.what == 0);
            self.zero_run(start, p.end);
            at += 1;
        }
        for size in [8, 4, 2] {
            let mut start = 0;
            while start + size <= self.len() && !self.stopped {
                self.zero_run(start, start + size);
                start += 1;
            }
        }
    }

    fn zero_run(&mut self, start: usize, end: usize) {
        let mut candidate = self.best.choices.clone();
        let end = end.min(candidate.len());
        if start < end && candidate[start..end].iter().filter(|c| **c != 0).count() > 1 {
            candidate[start..end].fill(0);
            self.attempt(&candidate);
        }
    }

    /// Whether the test still fails with `value`, and what is added for each, for the choices `places`.
    fn with(&mut self, places: &[(usize, u64)], value: u64) -> bool {
        let mut candidate = self.best.choices.clone();
        for (i, more) in places {
            match (candidate.get_mut(*i), value.checked_add(*more)) {
                (Some(c), Some(v)) => *c = v,
                _ => return false,
            }
        }
        self.attempt(&candidate)
    }

    /// Lowers the choices `places`, each of which is the same number and something added to it, together.
    fn lower_at(&mut self, places: &[(usize, u64)]) {
        let now = |s: &Self| places.first().and_then(|(i, more)| s.best.choices.get(*i)?.checked_sub(*more)).unwrap_or(0);
        // Upwards first, each time about twice as much: the number wanted is mostly small, and a try that does
        // not fail is cheap where one that does is a test that never ends. Numbers above and below 0 take turns
        // (`gen.of_code`), so the sign is kept.
        let mut passed = 0;
        let sign = now(self) % 2;
        for small in (0..4).chain((2..64).map(|k| (1 << k) + sign)) {
            if small >= now(self) || self.stopped || self.with(places, small) {
                break;
            }
            passed = small;
        }
        for step in [2, 1] {
            // Fails for `high`, and does not for `low`, both counted in steps down from `from`.
            let from = now(self);
            let (mut high, mut low) = (0, from.saturating_sub(passed) / step);
            while low - high > 1 && !self.stopped {
                let middle = high + (low - high) / 2;
                if self.with(places, from - middle * step) {
                    high = middle;
                } else {
                    low = middle;
                }
            }
        }
        for less in 1..=3 {
            let from = now(self);
            if from > less {
                self.with(places, from - less);
            }
        }
    }

    /// Tries all small numbers, for tests that fail for few of them, such as those that 100 divides. The
    /// last resort, because it takes many tries.
    fn scan(&mut self) {
        const MOST: usize = 5000;
        let most = self.tries + MOST;
        let mut at = 0;
        while let Some(now) = self.best.choices.get(at).copied() {
            for v in 4..now.min(256) {
                if self.stopped || self.tries >= most || self.with(&[(at, 0)], v) {
                    break;
                }
            }
            at += 1;
        }
    }

    fn lower(&mut self) {
        let mut at = 0;
        while at < self.len() && !self.stopped {
            if self.best.choices[at] != 0 {
                self.lower_at(&[(at, 0)]);
            }
            at += 1;
        }
    }

    /// Lowers choices that are equal all at once: a test may fail because they are.
    fn lower_together(&mut self) {
        let mut values: Vec<u64> = self.best.choices.iter().copied().filter(|c| *c > 0).collect();
        values.sort_unstable();
        values.dedup();
        for v in values.into_iter().rev() {
            let places: Vec<(usize, u64)> = (0..self.len()).filter(|i| self.best.choices[*i] == v).map(|i| (i, 0)).collect();
            if places.len() < 2 || self.stopped {
                continue;
            }
            self.lower_at(&places);
            // Two of them, where others only look the same.
            if places.len() > 2 && self.best.choices.get(places[0].0) == Some(&v) {
                let pairs = places.windows(2).chain(places.windows(3)).take(64);
                for w in pairs {
                    self.lower_at(&[w[0], w[w.len() - 1]]);
                }
            }
        }
    }

    /// Lowers two choices near each other by the same: a test may fail for how far apart they are.
    fn lower_pairs(&mut self) {
        let mut i = 0;
        while i < self.len() && !self.stopped {
            for j in i + 1..self.len().min(i + 5) {
                let (Some(a), Some(b)) = (self.best.choices.get(i).copied(), self.best.choices.get(j).copied()) else { break };
                if a != b && a.min(b) > 1 {
                    let least = a.min(b);
                    // The first of them is what `lower_at` looks at.
                    self.lower_at(&[(i, a - least), (j, b - least)]);
                }
            }
            i += 1;
        }
    }

    /// Takes out an element and lowers the numbers in the others that may mean elements behind it.
    fn shift(&mut self) {
        let mut at = 0;
        while let Some(mut row) = self.rows().get(at).cloned() {
            // From the last on, and once more from there after a success.
            let mut n = if row[0].what == 0 { row.len() } else { 0 };
            while n > 0 && !self.stopped {
                n -= 1;
                let gone = row[n];
                for less in [1, 2] {
                    let mut candidate = self.best.choices.clone();
                    let end = row[row.len() - 1].end.min(candidate.len());
                    // The first choice of an element is not of it.
                    for p in &row {
                        for c in candidate.iter_mut().take(p.end.min(end)).skip(p.start + 1) {
                            if *c >= less * n as u64 && *c >= less {
                                *c -= less;
                            }
                        }
                    }
                    candidate.drain(gone.start.min(end)..gone.end.min(end));
                    if self.attempt(&candidate) {
                        row = self.rows().get(at).cloned().unwrap_or_default();
                        n = n.min(row.len());
                        break;
                    }
                }
            }
            at += 1;
        }
    }

    /// Puts the elements of a row in order, the simplest first.
    fn sort(&mut self) {
        let mut at = 0;
        while let Some(row) = self.rows().get(at).cloned() {
            at += 1;
            if row.len() < 2 || self.stopped {
                continue;
            }
            let of = |s: &Self, p: &Part| s.best.choices[p.start.min(s.len())..p.end.min(s.len())].to_vec();
            let mut texts: Vec<Vec<u64>> = row.iter().map(|p| of(self, p)).collect();
            let (start, end) = (row[0].start, row[row.len() - 1].end.min(self.len()));
            let put = |s: &Self, texts: &[Vec<u64>]| [&s.best.choices[..start], &texts.concat()[..], &s.best.choices[end..]].concat();
            // The last part of a vector is its end, a single 0, which stays where it is.
            let ends = usize::from(texts[texts.len() - 1] == [0]);
            let last = texts.len() - ends;
            let mut sorted = texts.clone();
            sorted[..last].sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
            if self.attempt(&put(self, &sorted)) {
                continue;
            }
            for i in 1..last {
                let mut j = i;
                while j > 0 && (texts[j].len(), &texts[j]) < (texts[j - 1].len(), &texts[j - 1]) && !self.stopped {
                    texts.swap(j - 1, j);
                    if !self.attempt(&put(self, &texts)) {
                        texts.swap(j - 1, j);
                        break;
                    }
                    // What was taken is what was given, or the parts are not those of `texts` any more.
                    if self.best.choices != put(self, &texts) {
                        return;
                    }
                    j -= 1;
                }
            }
        }
    }

    /// Whether the test fails with choice `i` lowered by `less` and choice `j` raised by `more`.
    fn moved(&mut self, i: usize, j: usize, less: u64, more: u64) -> bool {
        let mut candidate = self.best.choices.clone();
        let (Some(a), Some(b)) = (candidate.get(i), candidate.get(j)) else { return false };
        let (Some(a), Some(b)) = (a.checked_sub(less), b.checked_add(more)) else { return false };
        candidate[i] = a;
        candidate[j] = b;
        less > 0 && self.attempt(&candidate)
    }

    /// Lowers a choice by as much as it raises one behind it: for tests that fail for a sum.
    fn redistribute(&mut self) {
        let mut i = 0;
        while i < self.len() && !self.stopped {
            for j in i + 1..self.len().min(i + 9) {
                let (Some(a), Some(b)) = (self.best.choices.get(i).copied(), self.best.choices.get(j).copied()) else { break };
                // All of it: `gen.int` counts a positive number `x` as `2 * x - 1`, so its sum is one more.
                if self.moved(i, j, a, a) || self.moved(i, j, a, a.saturating_add(1)) {
                    continue;
                }
                let mut size = if b > 2 { a / 2 * 2 } else { 0 };
                while size > 0 && !self.stopped {
                    self.moved(i, j, size, size);
                    size = size / 4 * 2;
                }
                // Near the end of a range the steps are others (`gen.place`).
                if !self.moved(i, j, 2, 1) {
                    self.moved(i, j, 1, 1);
                }
            }
            i += 1;
        }
    }

    /// Lowers a choice by one and takes out a few behind it: for a generator that asks how many things there are
    /// before it makes them.
    fn lower_and_delete(&mut self) {
        const MOST: usize = 2000;
        let most = self.tries + MOST;
        let mut i = 0;
        while i < self.len() {
            let v = self.best.choices[i];
            let mut j = i + 1;
            while (1..=1000).contains(&v) && j < self.len() {
                for size in 1..=4 {
                    if self.stopped || self.tries >= most {
                        return;
                    }
                    if j + size > self.len() || self.best.choices.get(i) != Some(&v) {
                        break;
                    }
                    let mut candidate = self.without(j, j + size);
                    candidate[i] -= 1;
                    if self.attempt(&candidate) {
                        break;
                    }
                }
                if self.best.choices.get(i) != Some(&v) {
                    break;
                }
                j += 1;
            }
            i += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    /// A vector of numbers, as `gen.vec` and `gen.int` read it: the choices taken, and the numbers.
    fn vector(given: &[u64]) -> (Tape, Vec<i64>) {
        let mut at = 0;
        let mut taken = Vec::new();
        let mut take = |n: u64| {
            let c = given.get(at).copied().unwrap_or(0);
            at += 1;
            let c = if n != 0 && c >= n { 0 } else { c };
            taken.push(c);
            (c, taken.len())
        };
        let (mut parts, mut out) = (Vec::new(), Vec::new());
        loop {
            let (more, end) = take(2);
            let start = end - 1;
            if more == 0 {
                parts.push(Part { what: 0, start, end });
                break;
            }
            let (c, end) = take(0);
            out.push(if c % 2 == 1 { (c / 2 + 1) as i64 } else { -((c / 2) as i64) });
            parts.push(Part { what: 0, start, end });
        }
        (Tape { choices: taken, parts }, out)
    }

    fn smallest(start: &[i64], fails: impl Fn(&[i64]) -> bool) -> (Vec<i64>, Shrunk) {
        let code = |x: i64| if x > 0 { x as u64 * 2 - 1 } else { x.unsigned_abs() * 2 };
        let choices: Vec<u64> = start.iter().flat_map(|x| [1, code(*x)]).chain([0]).collect();
        let (tape, values) = vector(&choices);
        assert!(values == start && fails(&values));
        let r = shrink(tape, Instant::now() + Duration::from_secs(60), &mut |c| {
            let (tape, values) = vector(c);
            fails(&values).then_some(tape)
        });
        assert!(!r.stopped);
        (vector(&r.best.choices).1, r)
    }

    #[test]
    fn finds_the_smallest_vectors() {
        let noise: Vec<i64> = (0..60).map(|i| (i * 7919) % 1000 - 300).collect();
        assert_eq!(smallest(&noise, |v| v.iter().any(|x| *x >= 100)).0, [100]);
        assert_eq!(smallest(&noise, |v| v.iter().any(|x| *x <= -100)).0, [-100]);
        assert_eq!(smallest(&noise, |v| v.iter().sum::<i64>() > 1000).0, [1001]);
        assert_eq!(smallest(&noise, |v| v.len() >= 7).0, [0; 7]);
        assert_eq!(smallest(&noise, |v| v.windows(2).any(|w| w[0] > w[1])).0, [0, -1]);
        assert_eq!(smallest(&[5, 900, 17, 900, 3], |v| v.iter().enumerate().any(|(i, x)| v[..i].contains(x))).0, [0, 0]);
        // Several that differ: the simplest numbers there are.
        let distinct = |v: &[i64]| v.iter().collect::<HashSet<_>>().len() >= 4;
        assert_eq!(smallest(&noise, distinct).0, [0, 1, -1, 2]);
    }

    #[test]
    fn finds_what_is_rare_among_small_numbers() {
        // The codes of 50, 100, .. are 99, 199, ..: nothing between them fails.
        assert_eq!(smallest(&[7, 3100, 9], |v| v.iter().any(|x| *x > 0 && x % 50 == 0)).0, [50]);
    }

    #[test]
    fn numbers_that_belong_together_go_together() {
        let apart = |d: i64| move |v: &[i64]| v.len() == 2 && v[0] >= 10 && v[0] - v[1] == d;
        assert_eq!(smallest(&[1 << 40, (1 << 40) - 1], apart(1)).0, [10, 9]);
        assert_eq!(smallest(&[1 << 40, 1 << 40], apart(0)).0, [10, 10]);
        // Places in the vector itself.
        let linked = |v: &[i64]| {
            let at = |i: i64| usize::try_from(i).ok().and_then(|i| v.get(i)).copied();
            (0..v.len() as i64).any(|i| at(i).is_some_and(|j| j != i && at(j) == Some(i)))
        };
        assert_eq!(smallest(&[0, 0, 0, 0, 0, 6, 5], linked).0, [1, 0]);
    }

    #[test]
    fn large_numbers_take_few_tries() {
        let (v, r) = smallest(&[i64::MAX - 17], |v| v.iter().any(|x| *x > 1_000_000_007));
        assert_eq!(v, [1_000_000_008]);
        assert!(r.tries < 400, "{}", r.tries);
    }

    #[test]
    fn every_step_is_simpler_and_the_time_is_kept() {
        let noise: Vec<i64> = (0..200).map(|i| (i * 7919) % 1000).collect();
        let (_, r) = smallest(&noise, |v| v.iter().filter(|x| **x > 500).count() >= 3);
        assert!(r.path.windows(2).all(|w| simpler(&w[1].choices, &w[0].choices)));
        assert!(simpler(&r.best.choices, &r.path[r.path.len() - 1].choices));
        let (tape, _) = vector(&[1, 9, 1, 9, 0]);
        let none = shrink(tape.clone(), Instant::now(), &mut |_| panic!("no time for this"));
        assert!(none.stopped && none.best == tape && none.tries == 0);
    }

    /// A generator that ignores what it is given must not send the search round for ever.
    #[test]
    fn ends_when_the_test_does_not_behave() {
        let mut n = 0u64;
        let (tape, _) = vector(&[1, 9, 1, 200, 1, 9, 0]);
        let r = shrink(tape, Instant::now() + Duration::from_secs(60), &mut |c| {
            n = n.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (n >> 33).is_multiple_of(3).then(|| vector(c).0)
        });
        assert!(!r.stopped);
    }
}
