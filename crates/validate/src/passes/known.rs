//! Which term a node is.

use super::terms::{Mix, Node, NONE, T};
use std::hash::{BuildHasher, BuildHasherDefault};

/// The number of each node. Only the numbers are here, so that the table is small: what they stand for is looked up where the nodes are.
pub(super) struct Known {
    /// As many as a power of two, at least twice as many as there are nodes. A node is behind the place that its hash says, with nothing between.
    at: Vec<T>,
}

impl Default for Known {
    fn default() -> Known {
        Known { at: vec![NONE; 16] }
    }
}

impl Known {
    /// Where it is, or the place for it.
    pub(super) fn find(&self, node: &Node, nodes: &[Node]) -> Result<T, usize> {
        let last = self.at.len() - 1;
        let mut place = self.first(node);
        loop {
            let t = self.at[place];
            if t == NONE {
                return Err(place);
            }
            if nodes[t.0 as usize] == *node {
                return Ok(t);
            }
            place = (place + 1) & last;
        }
    }

    pub(super) fn put(&mut self, place: usize, t: T) {
        self.at[place] = t;
    }

    /// After one more node.
    pub(super) fn make_room(&mut self, nodes: &[Node]) {
        if 2 * nodes.len() > self.at.len() {
            self.grow(2 * nodes.len(), nodes);
        }
    }

    fn first(&self, node: &Node) -> usize {
        // The bits at the top are the ones that all of the node went into.
        (BuildHasherDefault::<Mix>::default().hash_one(node) >> (64 - self.at.len().trailing_zeros())) as usize
    }

    /// There is room for so many nodes.
    pub(super) fn grow(&mut self, most: usize, nodes: &[Node]) {
        let len = (2 * most).next_power_of_two();
        if len <= self.at.len() {
            return;
        }
        self.at = vec![NONE; len];
        for (node, k) in nodes.iter().zip(0..) {
            // No two of them are the same.
            if let Err(place) = self.find(node, nodes) {
                self.at[place] = T(k);
            }
        }
    }
}
