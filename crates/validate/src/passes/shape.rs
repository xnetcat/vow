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
        End::Branch { edges, .. } => edges,
        End::Switch { edges, .. } => edges,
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
        let mut shape = Shape { order, place, above, depth, into, front: vec![0; n], head: vec![NO; n], outer: vec![NO; n] };
        for b in &shape.order {
            shape.front[*b as usize] = from[*b as usize].iter().filter(|p| !shape.dominates(*b, **p)).count() as u32;
        }
        // Inner loops first.
        for b in shape.order.clone().into_iter().rev() {
            let mut stack: Vec<u32> = from[b as usize].iter().copied().filter(|p| shape.dominates(b, *p)).collect();
            if stack.is_empty() {
                continue;
            }
            let mut seen = vec![b];
            let mut inside = std::collections::HashSet::from([b]);
            while let Some(x) = stack.pop() {
                if inside.insert(x) {
                    seen.push(x);
                    stack.extend(&from[x as usize]);
                }
            }
            for x in seen {
                let h = shape.head[x as usize];
                if h == NO {
                    shape.head[x as usize] = b;
                } else if h == x && x != b && shape.outer[x as usize] == NO {
                    shape.outer[x as usize] = b;
                }
            }
        }
        shape
    }

    pub(super) fn dominates(&self, a: u32, mut b: u32) -> bool {
        while self.depth[b as usize] > self.depth[a as usize] {
            b = self.above[b as usize];
        }
        a == b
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
