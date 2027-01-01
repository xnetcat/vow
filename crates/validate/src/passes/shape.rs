//! The shape of a graph: which block dominates which, and the loops.

use crate::{Edge, End, Function};

pub(super) const NO: u32 = u32::MAX;

pub(super) struct Shape {
    /// The blocks that are reached, each behind those that dominate it.
    pub(super) order: Vec<u32>,
    /// Where each block is in `order`, or `NO`.
    pub(super) place: Vec<u32>,
    /// The nearest one that dominates it. The first block has none.
    pub(super) above: Vec<u32>,
    /// How many blocks dominate it.
    pub(super) depth: Vec<u32>,
    /// Those that a block dominates have the numbers behind its own one, and how many they are, with itself. One that is not reached has no number.
    number: Vec<u32>,
    below: Vec<u32>,
    /// How many edges lead to it.
    pub(super) into: Vec<u32>,
    /// And how many of them do not come from behind it.
    pub(super) front: Vec<u32>,
    /// The first block of the innermost loop that it is in.
    pub(super) head: Vec<u32>,
    /// For the first block of a loop that of the loop around it.
    outer: Vec<u32>,
}

pub(super) fn edges(end: &End) -> &[Edge] {
    match end {
        End::Jump(e) => std::slice::from_ref(e),
        End::Branch { edges, args: _, known: _, test: _, real: _ } => edges,
        End::Switch { edges, arg: _, exact: _ } => edges,
        End::Ret(_) | End::Tail(..) | End::Exit(_) => &[],
    }
}

/// In reverse postorder from `start` on.
fn order(n: usize, start: &[u32], next: &dyn Fn(u32) -> Vec<u32>) -> Vec<u32> {
    let mut seen = vec![false; n];
    let mut order = Vec::new();
    for s in start {
        if std::mem::replace(&mut seen[*s as usize], true) {
            continue;
        }
        let mut stack = vec![(*s, next(*s), 0)];
        while let Some((b, to, k)) = stack.last_mut() {
            match to.get(*k) {
                Some(t) => {
                    *k += 1;
                    let t = *t;
                    if !std::mem::replace(&mut seen[t as usize], true) {
                        stack.push((t, next(t), 0));
                    }
                }
                None => {
                    order.push(*b);
                    stack.pop();
                }
            }
        }
    }
    order.reverse();
    order
}

/// For each block of `order` the nearest one that all ways from its first block to it go through.
fn above(n: usize, order: &[u32], place: &[u32], from: &[Vec<u32>]) -> Vec<u32> {
    let mut above = vec![NO; n];
    let Some(first) = order.first() else { return above };
    above[*first as usize] = *first;
    loop {
        let mut changed = false;
        for b in &order[1..] {
            let mut new = NO;
            for p in &from[*b as usize] {
                if place[*p as usize] == NO || above[*p as usize] == NO {
                    continue;
                }
                let mut x = *p;
                if new == NO {
                    new = x;
                    continue;
                }
                while x != new {
                    while place[x as usize] > place[new as usize] {
                        x = above[x as usize];
                    }
                    while place[new as usize] > place[x as usize] {
                        new = above[new as usize];
                    }
                }
            }
            if above[*b as usize] != new {
                above[*b as usize] = new;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    above[*first as usize] = NO;
    above
}

fn places(n: usize, order: &[u32]) -> Vec<u32> {
    let mut place = vec![NO; n];
    order.iter().zip(0..).for_each(|(b, k)| place[*b as usize] = k);
    place
}

impl Shape {
    pub(super) fn of(f: &Function) -> Shape {
        let n = f.blocks.len();
        let to = |b: u32| edges(&f.blocks[b as usize].end).iter().map(|e| e.to).collect::<Vec<_>>();
        let order = order(n, &[0], &to);
        let place = places(n, &order);
        let mut from = vec![Vec::new(); n];
        let mut into = vec![0; n];
        for b in &order {
            for t in to(*b) {
                from[t as usize].push(*b);
                into[t as usize] += 1;
            }
        }
        let above = above(n, &order, &place, &from);
        let mut depth = vec![0; n];
        for b in order.iter().skip(1) {
            depth[*b as usize] = depth[above[*b as usize] as usize] + 1;
        }
        // A block comes before those that it dominates.
        let (mut number, mut below) = (vec![NO; n], vec![0; n]);
        order.iter().for_each(|b| below[*b as usize] = 1);
        for b in order.iter().skip(1).rev() {
            below[above[*b as usize] as usize] += below[*b as usize];
        }
        let mut next = vec![1; n];
        number[0] = 0;
        for b in order.iter().skip(1) {
            let a = above[*b as usize] as usize;
            number[*b as usize] = next[a];
            next[*b as usize] = next[a] + 1;
            next[a] += below[*b as usize];
        }
        let mut shape = Shape { order, place, above, depth, number, below, into, front: vec![0; n], head: vec![NO; n], outer: vec![NO; n] };
        for b in &shape.order {
            shape.front[*b as usize] = from[*b as usize].iter().filter(|p| !shape.dominates(*b, **p)).count() as u32;
        }
        // Inner loops first. Of one that is known only the outermost block is looked at once more, so that this takes no longer with many.
        let mut top: Vec<u32> = (0..n as u32).collect();
        for b in shape.order.clone().into_iter().rev() {
            let mut stack: Vec<u32> = from[b as usize].iter().copied().filter(|p| shape.dominates(b, *p)).collect();
            if stack.is_empty() {
                continue;
            }
            while let Some(mut x) = stack.pop() {
                while top[x as usize] != x {
                    top[x as usize] = top[top[x as usize] as usize];
                    x = top[x as usize];
                }
                if x != b {
                    top[x as usize] = b;
                    let known = if shape.head[x as usize] == x { &mut shape.outer } else { &mut shape.head };
                    known[x as usize] = b;
                    stack.extend(&from[x as usize]);
                }
            }
            shape.head[b as usize] = b;
        }
        shape
    }

    pub(super) fn dominates(&self, a: u32, b: u32) -> bool {
        let (x, y) = (self.number[a as usize], self.number[b as usize]);
        a == b || x != NO && y != NO && x <= y && y - x < self.below[a as usize]
    }

    /// The block that defines each value, as far as some way leads there.
    pub(super) fn homes(&self, f: &Function) -> Vec<u32> {
        let mut home = vec![NO; f.words.len()];
        for b in &self.order {
            let block = &f.blocks[*b as usize];
            let all = block.params.iter().chain(block.insts.iter().flat_map(|i| i.results.iter()));
            all.for_each(|v| home[*v as usize] = *b);
        }
        f.params.iter().for_each(|v| home[*v as usize] = 0);
        home
    }

    /// The first blocks of the loops that `b` is in, from the inside to the outside.
    pub(super) fn loops(&self, b: u32) -> impl Iterator<Item = u32> + '_ {
        let known = |h: u32| (h != NO).then_some(h);
        std::iter::successors(known(self.head[b as usize]), move |h| known(self.outer[*h as usize]))
    }

    /// Whether the edge leads back, or to a block that comes no later.
    pub(super) fn back(&self, from: u32, to: u32) -> bool {
        self.place[to as usize] <= self.place[from as usize]
    }
}

/// For each block the nearest one that all ways from it to an end of the function go through, or `NO`.
pub(super) fn meets(f: &Function, shape: &Shape) -> Vec<u32> {
    let n = f.blocks.len();
    // One more block, behind all ends.
    let mut from = vec![Vec::new(); n + 1];
    let mut to = vec![Vec::new(); n + 1];
    for b in &shape.order {
        let next = edges(&f.blocks[*b as usize].end);
        let all: Vec<u32> = if next.is_empty() { vec![n as u32] } else { next.iter().map(|e| e.to).collect() };
        for t in all {
            to[t as usize].push(*b);
            from[*b as usize].push(t);
        }
    }
    let order = order(n + 1, &[n as u32], &|b| to[b as usize].clone());
    let place = places(n + 1, &order);
    let mut above = above(n + 1, &order, &place, &from);
    above.truncate(n);
    above.iter_mut().filter(|a| **a == n as u32).for_each(|a| *a = NO);
    above
}
