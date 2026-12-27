//! A list that is short nearly always, such as the operands of an instruction. A program has many, and asking for memory
//! for each took as long as following the code. And [`Grouped`], one list for what would be one for each block.

use std::ops::Deref;

/// How many are in the list itself.
const FEW: usize = 3;

/// Reads as a slice does.
#[derive(Clone, Debug)]
pub struct List<T>(Kept<T>);

#[derive(Clone, Debug)]
enum Kept<T> {
    /// So many of these.
    Few(u8, [T; FEW]),
    Many(Vec<T>),
}

impl<T: Copy + Default> List<T> {
    pub fn push(&mut self, x: T) {
        match &mut self.0 {
            Kept::Few(n, few) if usize::from(*n) < FEW => {
                few[usize::from(*n)] = x;
                *n += 1;
            }
            Kept::Few(_, few) => {
                let mut many = Vec::with_capacity(2 * FEW);
                many.extend_from_slice(few);
                many.push(x);
                self.0 = Kept::Many(many);
            }
            Kept::Many(many) => many.push(x),
        }
    }
}

impl<T: Copy + Default> Default for List<T> {
    fn default() -> List<T> {
        List(Kept::Few(0, [T::default(); FEW]))
    }
}

impl<T> Deref for List<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        match &self.0 {
            Kept::Few(n, few) => &few[..usize::from(*n)],
            Kept::Many(many) => many,
        }
    }
}

impl<T: PartialEq> PartialEq for List<T> {
    fn eq(&self, other: &List<T>) -> bool {
        **self == **other
    }
}

impl<T: Eq> Eq for List<T> {}

impl<T: Copy + Default> FromIterator<T> for List<T> {
    fn from_iter<I: IntoIterator<Item = T>>(all: I) -> List<T> {
        let mut list = List::default();
        all.into_iter().for_each(|x| list.push(x));
        list
    }
}

impl<T: Copy + Default> From<Vec<T>> for List<T> {
    fn from(all: Vec<T>) -> List<T> {
        if all.len() > FEW {
            List(Kept::Many(all))
        } else {
            all.into_iter().collect()
        }
    }
}

impl<'a, T> IntoIterator for &'a List<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// What belongs to each of the numbers from 0 on, all in one list.
pub(crate) struct Grouped<T> {
    all: Vec<T>,
    /// Where that of each number begins, and the end.
    first: Vec<u32>,
}

impl<T: Copy> Grouped<T> {
    /// `all` with the number of each, which is less than `n`. What belongs to one number stays in order.
    pub(crate) fn new(n: usize, all: &[(u32, T)]) -> Grouped<T> {
        // How many are for smaller numbers. While they are put in place: where the next one goes, one further on.
        let mut first = vec![0; n + 2];
        all.iter().for_each(|(k, _)| first[*k as usize + 2] += 1);
        (2..first.len()).for_each(|k| first[k] += first[k - 1]);
        let mut sorted = all.first().map_or(Vec::new(), |x| vec![x.1; all.len()]);
        for (k, x) in all {
            let at: &mut u32 = &mut first[*k as usize + 1];
            sorted[*at as usize] = *x;
            *at += 1;
        }
        first.pop();
        Grouped { all: sorted, first }
    }

    pub(crate) fn of(&self, k: u32) -> &[T] {
        &self.all[self.first[k as usize] as usize..self.first[k as usize + 1] as usize]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_list_grows_past_what_is_in_itself() {
        for n in 0..9 {
            let all: List<u32> = (0..n).collect();
            assert_eq!(all[..], (0..n).collect::<Vec<_>>());
            assert_eq!(all, List::from((0..n).collect::<Vec<_>>()));
        }
    }

    #[test]
    fn what_belongs_to_a_number_stays_in_order() {
        let g = Grouped::new(4, &[(2, 'a'), (0, 'b'), (2, 'c'), (0, 'd'), (3, 'e')]);
        assert_eq!([g.of(0), g.of(1), g.of(2), g.of(3)], [&['b', 'd'][..], &[], &['a', 'c'], &['e']]);
        assert!(Grouped::<u8>::new(1, &[]).of(0).is_empty());
    }
}
