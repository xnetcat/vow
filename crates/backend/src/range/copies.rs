//! Copies of the blocks of a loop, for a second version of it (`room.rs`, `vector/first.rs`).

use crate::mir::{Fun, Map, Op, B, V};
use crate::mopt::Redefined;

/// The values of `blocks` that something outside of them and of their `copies` uses, each with what it is in the copies: for
/// [`repair`](crate::mopt::repair), once all of these are reached.
pub(crate) fn redefined(f: &Fun, blocks: &[B], copies: &[&Copy]) -> Vec<Redefined> {
    let mut used: Map<V, ()> = Map::default();
    for (b, block) in f.blocks.iter().enumerate() {
        let b = b as B;
        if !blocks.contains(&b) && !copies.iter().any(|c| c.blocks().contains(&b)) {
            let mut note = |v: V| {
                used.insert(v, ());
            };
            block.insts.iter().for_each(|i| i.uses(&mut note));
            block.term.uses(&mut note);
        }
    }
    let mut values: Vec<Redefined> = Vec::new();
    for b in blocks {
        defined(f, *b, |v| {
            if used.contains_key(&v) {
                let other = |c: &&Copy| (c.block(*b).expect("in the loop"), Op::V(c.names[&v]));
                values.push((v, *b, copies.iter().map(other).collect()));
            }
        });
    }
    values
}

/// Calls `g` with the values that block `b` defines.
fn defined(f: &Fun, b: B, mut g: impl FnMut(V)) {
    let block = &f.blocks[b as usize];
    block.params.iter().for_each(|p| g(*p));
    block.insts.iter().for_each(|i| i.defs(&mut g));
}

/// A copy of some blocks, in which all that they define has another name.
pub(crate) struct Copy<'a> {
    of: &'a [B],
    first: B,
    pub(crate) names: Map<V, V>,
}

impl<'a> Copy<'a> {
    pub(crate) fn new(f: &mut Fun, of: &'a [B]) -> Copy<'a> {
        let mut all = Vec::new();
        of.iter().for_each(|b| defined(f, *b, |v| all.push(v)));
        let copy = Copy { of, first: f.blocks.len() as B, names: all.into_iter().map(|v| (v, f.fresh_like(v))).collect() };
        for b in of {
            let mut block = f.blocks[*b as usize].clone();
            block.params.iter_mut().for_each(|p| *p = copy.names[p]);
            block.insts.iter_mut().for_each(|i| {
                i.defs_mut(|v| *v = copy.names[v]);
                i.ops_mut(|o| rename(o, &copy.names));
            });
            block.term.ops_mut(|o| rename(o, &copy.names));
            block.term.edges_mut().for_each(|e| e.to = copy.block(e.to).unwrap_or(e.to));
            f.blocks.push(block);
        }
        copy
    }

    /// The copy of `b`, if there is one.
    pub(crate) fn block(&self, b: B) -> Option<B> {
        self.of.iter().position(|x| *x == b).map(|k| self.first + k as B)
    }

    pub(crate) fn blocks(&self) -> std::ops::Range<B> {
        self.first..self.first + self.of.len() as B
    }

    /// Lets the edges of the copy that lead to `from` lead to `to`.
    pub(crate) fn lead(&self, f: &mut Fun, from: B, to: B) {
        for b in self.blocks() {
            f.blocks[b as usize].term.edges_mut().filter(|e| e.to == from).for_each(|e| e.to = to);
        }
    }
}

pub(crate) fn rename(o: &mut Op, names: &Map<V, V>) {
    if let Op::V(v) = o {
        *v = names.get(v).copied().unwrap_or(*v);
    }
}
