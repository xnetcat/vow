//! A list that needs no memory of its own while it is short. The solver and the writer of certificates make hundreds of sums for each
//! question, and most have one term or two.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::{Deref, DerefMut};

#[derive(Clone)]
pub(crate) enum Few<T, const N: usize> {
    /// The first of these.
    Here(usize, [T; N]),
    There(Vec<T>),
}

impl<T: Copy + Default, const N: usize> Few<T, N> {
    pub fn new() -> Self {
        Few::Here(0, [T::default(); N])
    }

    pub fn with_capacity(n: usize) -> Self {
        if n > N {
            Few::There(Vec::with_capacity(n))
        } else {
            Few::new()
        }
    }

    pub fn push(&mut self, x: T) {
        match self {
            Few::There(all) => all.push(x),
            Few::Here(n, all) => match all.get_mut(*n) {
                Some(place) => {
                    *place = x;
                    *n = n.saturating_add(1);
                }
                None => {
                    let mut more = Vec::with_capacity(N.saturating_mul(2));
                    more.extend_from_slice(&all[..]);
                    more.push(x);
                    *self = Few::There(more);
                }
            },
        }
    }

    pub fn truncate(&mut self, len: usize) {
        match self {
            Few::Here(n, _) => *n = len.min(*n),
            Few::There(all) => all.truncate(len),
        }
    }

    pub fn retain(&mut self, keep: impl Fn(&T) -> bool) {
        let mut n = 0usize;
        for i in 0..self.len() {
            let x = self[i];
            if keep(&x) {
                self[n] = x;
                n = n.saturating_add(1);
            }
        }
        self.truncate(n);
    }
}

impl<T, const N: usize> Deref for Few<T, N> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        match self {
            Few::Here(n, all) => &all[..*n],
            Few::There(all) => all,
        }
    }
}

impl<T, const N: usize> DerefMut for Few<T, N> {
    fn deref_mut(&mut self) -> &mut [T] {
        match self {
            Few::Here(n, all) => &mut all[..*n],
            Few::There(all) => all,
        }
    }
}

impl<T: Copy + Default, const N: usize> Default for Few<T, N> {
    fn default() -> Self {
        Few::new()
    }
}

impl<T: Copy + Default, const N: usize> Extend<T> for Few<T, N> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, from: I) {
        from.into_iter().for_each(|x| self.push(x));
    }
}

impl<T: Copy + Default, const N: usize> FromIterator<T> for Few<T, N> {
    fn from_iter<I: IntoIterator<Item = T>>(from: I) -> Self {
        let from = from.into_iter();
        let mut all = Few::with_capacity(from.size_hint().0);
        all.extend(from);
        all
    }
}

impl<T: Copy + Default, const N: usize, const M: usize> From<[T; M]> for Few<T, N> {
    fn from(all: [T; M]) -> Self {
        all.into_iter().collect()
    }
}

impl<'a, T, const N: usize> IntoIterator for &'a Few<T, N> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T: Copy, const N: usize> IntoIterator for Few<T, N> {
    type Item = T;
    type IntoIter = Each<T, N>;

    fn into_iter(self) -> Each<T, N> {
        Each(self, 0)
    }
}

pub(crate) struct Each<T, const N: usize>(Few<T, N>, usize);

impl<T: Copy, const N: usize> Iterator for Each<T, N> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        let x = self.0.get(self.1).copied()?;
        self.1 = self.1.saturating_add(1);
        Some(x)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.0.len().saturating_sub(self.1);
        (n, Some(n))
    }
}

impl<T: PartialEq, const N: usize> PartialEq for Few<T, N> {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T: Eq, const N: usize> Eq for Few<T, N> {}

impl<T: Ord, const N: usize> PartialOrd for Few<T, N> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<T: Ord, const N: usize> Ord for Few<T, N> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (**self).cmp(&**other)
    }
}

impl<T: Hash, const N: usize> Hash for Few<T, N> {
    fn hash<H: Hasher>(&self, to: &mut H) {
        (**self).hash(to);
    }
}

impl<T: fmt::Debug, const N: usize> fmt::Debug for Few<T, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (**self).fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn it_is_the_list_of_what_was_put_in() {
        for n in 0..9usize {
            let all: Vec<usize> = (0..n).map(|i| i.wrapping_mul(7) % 5).collect();
            let few: Few<usize, 3> = all.iter().copied().collect();
            assert_eq!((&*few, few.len(), few.is_empty()), (&all[..], n, n == 0));
            for m in 0..9usize {
                let other: Vec<usize> = (0..m).map(|i| i.wrapping_mul(7) % 5).collect();
                let there: Few<usize, 3> = Few::There(other.clone());
                assert_eq!((few == there, few.cmp(&there)), (all == other, all.cmp(&other)));
            }
            let (mut kept, mut few) = (all, few);
            kept.retain(|x| x % 2 == 0);
            few.retain(|x| x % 2 == 0);
            assert_eq!(*few, *kept);
            few.truncate(1);
            kept.truncate(1);
            few.extend([8, 9, 10]);
            kept.extend([8, 9, 10]);
            assert_eq!(*few, *kept);
        }
    }
}
