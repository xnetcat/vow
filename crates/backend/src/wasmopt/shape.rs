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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::Lists;

    /// Pseudorandom numbers (SplitMix64).
    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            ((z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB) >> 33) as usize % n
        }
    }

    fn graph(ends: &[End]) -> Cfg {
        Cfg::of(ends.len(), Lists::of(ends.iter().map(|e| e.to())))
    }

    fn random(rng: &mut Rng) -> Vec<End> {
        let n = 2 + rng.below(14);
        // No edge leads to the entry.
        let near = |rng: &mut Rng, b: usize| if rng.below(3) == 0 { 1 + rng.below(n - 1) } else { (b + 1 + rng.below(4)).min(n - 1) } as B;
        (0..n)
            .map(|b| match rng.below(20) {
                0..=2 => End::Return,
                3 => End::Stop,
                4..=8 => End::Jump(near(rng, b)),
                9..=11 => End::Table((0..1 + rng.below(6)).map(|_| near(rng, b)).collect()),
                _ => End::Branch(near(rng, b), near(rng, b)),
            })
            .collect()
    }

    /// Where a block goes: `choice` decides.
    fn to(end: &End, choice: usize) -> Option<B> {
        match end {
            End::Jump(t) => Some(*t),
            End::Branch(t, f) => Some(if choice.is_multiple_of(2) { *t } else { *f }),
            End::Table(all) => Some(all[choice % all.len()]),
            End::Return | End::Stop => None,
        }
    }

    /// The blocks whose code runs, as Wasm does it, with these choices.
    fn run(ends: &[End], shape: &Shape, choices: &[usize]) -> Vec<B> {
        let items = &shape.items;
        // For each construct where it ends, and where its `else` is.
        let (mut end, mut other, mut open) = (vec![0; items.len()], vec![None; items.len()], Vec::new());
        for (k, i) in items.iter().enumerate() {
            match i {
                Item::Block(_) | Item::Loop(_) | Item::If => open.push(k),
                Item::Else => other[*open.last().expect("in an `if`")] = Some(k),
                Item::End => end[open.pop().expect("every end has a start")] = k,
                _ => {}
            }
        }
        assert!(open.is_empty());
        let (mut seen, mut at, mut open) = (Vec::new(), 0, Vec::<usize>::new());
        let mut choice = 0;
        loop {
            // A branch to `b`: behind the innermost `block` for it, or to the start of its `loop`.
            let branch = |open: &mut Vec<usize>, b: B| loop {
                let k = *open.last().expect("a branch leads out of something that is open");
                match items[k] {
                    Item::Loop(h) if h == b => return k + 1,
                    Item::Block(y) if y == b => {
                        open.pop();
                        return end[k] + 1;
                    }
                    _ => open.pop(),
                };
            };
            let Some(item) = items.get(at) else { panic!("ran off the end after {:?}", seen) };
            at += 1;
            match item {
                Item::Code(b) => {
                    if seen.len() == choices.len() {
                        return seen;
                    }
                    choice = choices[seen.len()];
                    seen.push(*b);
                    // Whether the condition that was left holds.
                    if let End::Branch(..) = ends[*b as usize] {
                        choice = usize::from(choice.is_multiple_of(2) != shape.negate[*b as usize]);
                    }
                }
                Item::Block(_) | Item::Loop(_) => open.push(at - 1),
                Item::If => {
                    let k = at - 1;
                    match (choice != 0, other[k]) {
                        (true, _) => open.push(k),
                        (false, Some(e)) => {
                            open.push(k);
                            at = e + 1;
                        }
                        (false, None) => at = end[k] + 1,
                    }
                }
                Item::Else => at = end[open.pop().expect("in an `if`")] + 1,
                Item::End => drop(open.pop()),
                Item::Br(b) => at = branch(&mut open, *b),
                Item::BrIf(b) if choice != 0 => at = branch(&mut open, *b),
                Item::BrIf(_) => {}
                Item::Table(all) => at = branch(&mut open, all[choice % all.len()]),
                Item::Return | Item::Stop => return seen,
            }
        }
    }

    #[test]
    fn structured_code_runs_the_blocks_the_graph_does() {
        let mut rng = Rng(7);
        let (mut done, mut loops, mut left_out) = (0, 0, 0);
        while done < 20_000 {
            let ends = random(&mut rng);
            let cfg = graph(&ends);
            let entered_twice = cfg.rpo.iter().any(|&y| {
                let back = |p: &&B| cfg.index[**p as usize] >= cfg.index[y as usize];
                cfg.preds[y as usize].iter().filter(back).any(|p| !cfg.dominates(y, *p))
            });
            if entered_twice {
                left_out += 1;
                continue;
            }
            done += 1;
            loops += cfg.loops.len();
            let wanted = rng.below(2) == 0;
            let shape = shape(&cfg, &ends, |_| wanted).unwrap();
            for _ in 0..4 {
                let choices: Vec<usize> = (0..60).map(|_| rng.below(60)).collect();
                let (mut b, mut want) = (Some(0), Vec::new());
                while let Some(x) = b.filter(|_| want.len() < choices.len()) {
                    b = to(&ends[x as usize], choices[want.len()]);
                    want.push(x);
                }
                assert_eq!(run(&ends, &shape, &choices), want, "{:?}\n{:?}", ends, shape.items);
            }
        }
        assert!(loops > done / 2 && left_out < done, "{} loops, {} graphs left out", loops, left_out);
    }

    /// A jump table with `n` blocks to go to.
    fn nested(n: usize) -> Vec<End> {
        let targets: Vec<B> = (1..=n as B).collect();
        let mut ends = vec![End::Table(targets)];
        ends.resize(n + 1, End::Return);
        ends
    }

    #[test]
    fn code_nested_too_deep_is_over_a_limit() {
        let ends = nested(MAX_DEPTH);
        assert!(shape(&graph(&ends), &ends, |_| false).is_ok());
        let ends = nested(MAX_DEPTH + 1);
        let e = shape(&graph(&ends), &ends, |_| false).err().expect("too deep");
        assert_eq!(e.kind, crate::ErrorKind::Limit);
    }
}
