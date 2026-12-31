//! A table by name of which a copy costs next to nothing.
//!
//! Whoever tries several texts at one place in a program (`vow fmt --light`, `vow expand`, the language server) reads each with a
//! copy of all names that are known there, of which it adds a few. So what was there at the last [`Shared::share`] is held by all copies
//! together, and each has only what it added by itself.

use std::collections::HashMap;
use std::hash::{BuildHasher, Hasher};
use std::rc::Rc;

type Table<V> = HashMap<String, V, Fast>;

#[derive(Clone, Debug)]
pub(crate) struct Shared<V> {
    /// What this copy added or changed.
    new: Table<V>,
    /// What other copies have, too. What stands in a later one counts, and each has less than half of the entries of the one before.
    old: Vec<Rc<Table<V>>>,
}

impl<V> Default for Shared<V> {
    fn default() -> Self {
        Shared { new: Table::default(), old: Vec::new() }
    }
}

impl<V: Clone> FromIterator<(String, V)> for Shared<V> {
    fn from_iter<I: IntoIterator<Item = (String, V)>>(all: I) -> Self {
        Shared { new: all.into_iter().collect(), old: Vec::new() }
    }
}

impl<V: Clone> Shared<V> {
    pub fn get(&self, name: &str) -> Option<&V> {
        if let Some(v) = self.new.get(name) {
            return Some(v);
        }
        self.old.iter().rev().find_map(|t| t.get(name))
    }

    pub fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    pub fn insert(&mut self, name: String, value: V) {
        self.new.insert(name, value);
    }

    /// Adds it if there is none of this name.
    pub fn insert_first(&mut self, name: String, value: V) {
        if !self.contains_key(&name) {
            self.new.insert(name, value);
        }
    }

    pub fn remove(&mut self, name: &str) {
        self.new.remove(name);
        for t in self.old.iter_mut().filter(|t| t.contains_key(name)) {
            Rc::make_mut(t).remove(name);
        }
    }

    /// All of them, in no order.
    pub fn iter(&self) -> impl Iterator<Item = (&String, &V)> {
        let after = |i: usize, n: &str| self.new.contains_key(n) || self.old[i + 1..].iter().any(|t| t.contains_key(n));
        let old = self.old.iter().enumerate().flat_map(move |(i, t)| t.iter().filter(move |(n, _)| !after(i, n)));
        self.new.iter().chain(old)
    }

    /// From now on copies hold together what is here.
    pub fn share(&mut self) {
        if self.new.is_empty() {
            return;
        }
        let mut new = std::mem::take(&mut self.new);
        // A table that nobody else has takes in the new names, and so does one that is not much larger: then there are few to look through.
        while let Some(last) = self.old.pop() {
            match Rc::try_unwrap(last) {
                Ok(last) => new = joined(last, new),
                Err(last) if last.len() / 2 <= new.len() => new = joined((*last).clone(), new),
                Err(last) => {
                    self.old.push(last);
                    break;
                }
            }
        }
        self.old.push(Rc::new(new));
    }
}

/// Both tables in one, where what `new` says counts.
fn joined<V>(mut old: Table<V>, mut new: Table<V>) -> Table<V> {
    if old.len() < new.len() {
        for (n, v) in old {
            new.entry(n).or_insert(v);
        }
        return new;
    }
    old.extend(new);
    old
}

/// Hashing for names of a program, eight letters at a time.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Fast;

#[derive(Default)]
pub(crate) struct FastHasher(u64);

impl BuildHasher for Fast {
    type Hasher = FastHasher;
    fn build_hasher(&self) -> FastHasher {
        FastHasher::default()
    }
}

impl Hasher for FastHasher {
    fn finish(&self) -> u64 {
        // The table goes by the low bits, and the high ones are mixed best.
        self.0.rotate_left(26)
    }
    fn write(&mut self, bytes: &[u8]) {
        let (chunks, last) = bytes.as_chunks();
        let mut take = |n: u64| self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x517c_c1b7_2722_0a95);
        chunks.iter().for_each(|c| take(u64::from_le_bytes(*c)));
        take(last.iter().fold(1, |n, b| n << 8 | u64::from(*b)));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Copies of copies, each compared with a plain table after every step.
    #[test]
    fn copies_know_what_they_were_told_and_no_more() {
        let mut all: Vec<(Shared<u32>, HashMap<String, u32>)> = vec![Default::default()];
        let mut state = 7u32;
        let mut random = |n: usize| {
            state = state.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            (state >> 8) as usize % n
        };
        for step in 0..4_000u32 {
            let at = random(all.len());
            let name = format!("n{}", random(60));
            let (table, plain) = &mut all[at];
            match random(8) {
                0 => table.share(),
                1 => {
                    let copy = (table.clone(), plain.clone());
                    if all.len() < 6 {
                        all.push(copy);
                    } else {
                        let to = random(all.len());
                        all[to] = copy;
                    }
                }
                2 => {
                    table.remove(&name);
                    plain.remove(&name);
                }
                3 => {
                    table.insert_first(name.clone(), step);
                    plain.entry(name).or_insert(step);
                }
                _ => {
                    table.insert(name.clone(), step);
                    plain.insert(name, step);
                }
            }
            for (table, plain) in &all {
                let mut there: Vec<_> = table.iter().map(|(n, v)| (n.clone(), *v)).collect();
                let mut wanted: Vec<_> = plain.iter().map(|(n, v)| (n.clone(), *v)).collect();
                there.sort();
                wanted.sort();
                assert_eq!(there, wanted);
                assert!((0..60).map(|n| format!("n{n}")).all(|n| table.get(&n) == plain.get(&n)));
            }
        }
    }

    /// A copy holds the names of the first one and not some of its own, and it stays so with many small additions.
    #[test]
    fn a_copy_holds_the_same_names() {
        let mut first: Shared<u32> = (0..10_000).map(|n| (n.to_string(), n)).collect();
        first.share();
        let mut copy = first.clone();
        for n in 0..1_000 {
            copy.insert(format!("x{n}"), n);
            copy.share();
            assert!(copy.new.is_empty() && copy.old.len() < 20);
            assert!(Rc::ptr_eq(&copy.old[0], &first.old[0]));
        }
        assert_eq!(copy.iter().count(), 11_000);
    }
}
