//! Structured control flow for a graph of basic blocks.
//!
//! Wasm has no jumps, only branches out of a `block` or to the start of a `loop`. A graph in
//! which every loop is entered at one block (a reducible one) needs no more than that, and no
//! copies of code: the code of a block contains that of the blocks it immediately dominates
//! (Ramsey, "Beyond Relooper"). A dominated block that is reached by several edges, or by a
//! jump table, follows a `block` that encloses everything before it, so that a branch out of
//! the `block` leads to it; one that is reached by a single branch stands in place of the
//! branch. Blocks behind a loop go after its `loop`, not into it, so that an engine sees
//! only the loop inside.
//!
//! The passes that run for Wasm keep a graph reducible. Should one arrive here that is not,
//! the function is reported as over a limit, and the plain emitter takes over.

use crate::mir::{Cfg, B};
use crate::BackendError;

/// The most constructs open at once, about what the plain emitter needs at its limit
/// (`limits::MAX_NESTING`).
const MAX_DEPTH: usize = 1000;

/// How a block ends.
#[derive(Clone, Debug)]
pub(super) enum End {
    Jump(B),
    /// To the first if the condition holds.
    Branch(B, B),
    Table(Vec<B>),
    Return,
    /// Its instructions do not return.
    Stop,
}

impl End {
    /// The blocks that may come next.
    pub(super) fn to(&self) -> impl Iterator<Item = B> + '_ {
        let (first, more): ([Option<B>; 2], &[B]) = match self {
            End::Jump(t) => ([Some(*t), None], &[]),
            End::Branch(t, f) => ([Some(*t), Some(*f)], &[]),
            End::Table(to) => ([None, None], to),
            End::Return | End::Stop => ([None, None], &[]),
        };
        first.into_iter().flatten().chain(more.iter().copied())
    }
}

/// Structured code: what is between blocks' own instructions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Item {
    /// The instructions of this block, and the operands of its end.
    Code(B),
    /// `block`; branches to `B` go to the end of it.
    Block(B),
    /// `loop`; branches to `B`, its header, go to the start.
    Loop(B),
    /// `if`, for the condition of the block before it.
    If,
    Else,
    End,
    Br(B),
    BrIf(B),
    Table(Vec<B>),
    Return,
    Stop,
}

pub(super) struct Shape {
    pub(super) items: Vec<Item>,
    /// Whether the condition of a block that ends in a branch is needed the other way round.
    pub(super) negate: Vec<bool>,
}

enum Frame {
    /// What follows its end is this block.
    Block(B),
    Loop,
    If,
}

struct Shaper<'a> {
    cfg: &'a Cfg,
    ends: &'a [End],
    /// Blocks that follow a `block` around the code of a block, in reverse postorder.
    merges: Vec<Vec<B>>,
    /// Blocks that follow the `loop` with this header.
    after: Vec<Vec<B>>,
    /// Whether a block stands in place of the one branch to it.
    inline: Vec<bool>,
    header: Vec<bool>,
    frames: Vec<Frame>,
    items: Vec<Item>,
    negate: Vec<bool>,
}

/// The order of `ends` for structured code. `prefer` says of a block with two inline
/// successors whether its condition is cheaper the other way round.
pub(super) fn shape(cfg: &Cfg, ends: &[End], prefer: impl Fn(B) -> bool) -> Result<Shape, BackendError> {
    let n = ends.len();
    let mut s = Shaper {
        cfg,
        ends,
        merges: vec![Vec::new(); n],
        after: vec![Vec::new(); n],
        inline: vec![false; n],
        header: vec![false; n],
        frames: Vec::new(),
        items: Vec::new(),
        negate: vec![false; n],
    };
    for l in &cfg.loops {
        s.header[l.header as usize] = true;
    }
    for &y in &cfg.rpo[1..] {
        let mut forward = 0;
        for &p in &cfg.preds[y as usize] {
            if cfg.index[p as usize] < cfg.index[y as usize] {
                forward += 1;
            } else if !cfg.dominates(y, p) {
                return Err(irreducible());
            }
        }
        let z = cfg.idom[y as usize];
        // The outermost loop around `z` that `y` is not part of.
        let (mut l, mut left) = (cfg.loop_of[z as usize], None);
        while l != crate::mir::NONE && !cfg.in_loop(y, l) {
            left = Some(cfg.loops[l as usize].header);
            l = cfg.loops[l as usize].parent;
        }
        if let Some(h) = left {
            s.after[h as usize].push(y);
        } else if forward > 1 || matches!(ends[z as usize], End::Table(_)) {
            s.merges[z as usize].push(y);
        } else {
            s.inline[y as usize] = true;
        }
    }
    s.tree(0, &prefer)?;
    // A `block` nothing branches out of is not needed.
    let mut used = vec![false; n];
    for i in &s.items {
        match i {
            Item::Br(b) | Item::BrIf(b) => used[*b as usize] = true,
            Item::Table(to) => to.iter().for_each(|b| used[*b as usize] = true),
            _ => {}
        }
    }
    let mut open = Vec::new();
    s.items.retain(|i| match i {
        Item::Block(b) => {
            open.push(used[*b as usize]);
            used[*b as usize]
        }
        Item::Loop(_) | Item::If => {
            open.push(true);
            true
        }
        Item::End => open.pop().expect("every end has a start"),
        _ => true,
    });
    Ok(Shape { items: s.items, negate: s.negate })
}

fn irreducible() -> BackendError {
    debug_assert!(false, "no pass for Wasm may make a loop with two entries");
    BackendError::limit("a loop with two entries")
}

impl Shaper<'_> {
    fn open(&mut self, i: Item, f: Frame) -> Result<(), BackendError> {
        if self.frames.len() >= MAX_DEPTH {
            return Err(BackendError::limit("control flow nested too deep for the optimising Wasm emitter"));
        }
        self.items.push(i);
        self.frames.push(f);
        Ok(())
    }

    fn close(&mut self) {
        self.items.push(Item::End);
        self.frames.pop();
    }

    /// The code of `x` and of all blocks it dominates. Returns whether its end is reached;
    /// it is then a jump to what comes next.
    fn tree(&mut self, x: B, prefer: &dyn Fn(B) -> bool) -> Result<bool, BackendError> {
        let after = std::mem::take(&mut self.after[x as usize]);
        let merges = std::mem::take(&mut self.merges[x as usize]);
        for y in after.iter().rev() {
            self.open(Item::Block(*y), Frame::Block(*y))?;
        }
        if self.header[x as usize] {
            self.open(Item::Loop(x), Frame::Loop)?;
        }
        for y in merges.iter().rev() {
            self.open(Item::Block(*y), Frame::Block(*y))?;
        }
        self.items.push(Item::Code(x));
        let mut falls = self.end(x, prefer)?;
        for y in &merges {
            self.close();
            falls = self.tree(*y, prefer)?;
        }
        if self.header[x as usize] {
            self.close();
        }
        for y in &after {
            self.close();
            falls = self.tree(*y, prefer)?;
        }
        Ok(falls)
    }

    /// Whether `t` comes next if nothing else is done here.
    fn next(&self, t: B) -> bool {
        for f in self.frames.iter().rev() {
            if let Frame::Block(y) = f {
                return *y == t;
            }
        }
        false
    }

    /// Whether a branch from `x` to `t` is the place for the code of `t`.
    fn in_place(&self, x: B, t: B) -> bool {
        self.inline[t as usize] && self.cfg.index[t as usize] > self.cfg.index[x as usize]
    }

    fn goto(&mut self, x: B, t: B, prefer: &dyn Fn(B) -> bool) -> Result<bool, BackendError> {
        if self.in_place(x, t) {
            return self.tree(t, prefer);
        }
        if self.next(t) {
            return Ok(true);
        }
        self.items.push(Item::Br(t));
        Ok(false)
    }

    fn end(&mut self, x: B, prefer: &dyn Fn(B) -> bool) -> Result<bool, BackendError> {
        let ends = self.ends;
        match &ends[x as usize] {
            End::Return | End::Stop => {
                self.items.push(if matches!(ends[x as usize], End::Stop) { Item::Stop } else { Item::Return });
                Ok(false)
            }
            End::Jump(t) => self.goto(x, *t, prefer),
            End::Table(to) => {
                self.items.push(Item::Table(to.clone()));
                Ok(false)
            }
            End::Branch(t, f) => {
                match (self.in_place(x, *t), self.in_place(x, *f)) {
                    // Both in place, the first inside an `if`.
                    (true, true) => {
                        let swap = prefer(x);
                        self.negate[x as usize] = swap;
                        let (t, f) = if swap { (*f, *t) } else { (*t, *f) };
                        self.open(Item::If, Frame::If)?;
                        if self.tree(t, prefer)? {
                            self.items.push(Item::Else);
                            self.tree(f, prefer)?;
                            self.close();
                            // The end of the `if` is reached from its first part.
                            Ok(true)
                        } else {
                            self.close();
                            self.tree(f, prefer)
                        }
                    }
                    (false, false) => {
                        let swap = self.next(*t);
                        self.negate[x as usize] = swap;
                        let (t, f) = if swap { (*f, *t) } else { (*t, *f) };
                        self.items.push(Item::BrIf(t));
                        self.goto(x, f, prefer)
                    }
                    (t_in, _) => {
                        let (inner, other) = if t_in { (*t, *f) } else { (*f, *t) };
                        if self.next(other) {
                            self.negate[x as usize] = !t_in;
                            self.open(Item::If, Frame::If)?;
                            self.tree(inner, prefer)?;
                            self.close();
                            Ok(true)
                        } else {
                            self.negate[x as usize] = t_in;
                            self.items.push(Item::BrIf(other));
                            self.tree(inner, prefer)
                        }
                    }
                }
            }
        }
    }
}
