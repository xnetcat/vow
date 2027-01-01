//! A variable of a loop that is only there to be multiplied: the number of a record whose size no address
//! can scale by, as the program counter of an interpreter. The loop keeps the product instead (`q = p * k`),
//! so `p + 1` becomes `q + k`, and what is multiplied is only a value from elsewhere (the target of a jump).
//! Numbers wrap, so `(p + c) * k` and `p * k + c * k` are the same for all of them.
//!
//! If the product is only there to be added to one number from outside the loop, the address of the first
//! record, then the variable becomes the address of the record in the same way.
//!
//! Only a variable that nothing else needs is replaced, not one that is compared with the end of the loop: two
//! variables would take two registers and two additions.

use crate::mir::{def_blocks, BinOp, Cfg, Class, Edge, Fun, Inst, Lists, Map, Op, Term, B, NONE, V};
use std::sync::Arc;

/// What a loop does to its variable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum By {
    Factor(i64),
    /// Adds a value from outside.
    Start(V),
}

impl By {
    /// An address scales by 2, 4 and 8 itself.
    fn pays(self) -> bool {
        !matches!(self, By::Factor(0 | 1 | 2 | 4 | 8))
    }

    /// What a constant more before is after it.
    fn more(self, c: i64) -> i64 {
        match self {
            By::Factor(k) => c.wrapping_mul(k),
            By::Start(_) => c,
        }
    }

    fn inst(self, dst: V, a: Op) -> Inst {
        match self {
            By::Factor(k) => Inst::Bin { op: BinOp::Mul, dst, a, b: Op::I(k) },
            By::Start(v) => Inst::Bin { op: BinOp::Add, dst, a: Op::V(v), b: a },
        }
    }
}

/// What `i` multiplies by a constant: the value and the factor.
fn product(i: &Inst) -> Option<(V, By)> {
    match i {
        Inst::Bin { op: BinOp::Shl, a: Op::V(v), b: Op::I(s), .. } => Some((*v, By::Factor(1i64.wrapping_shl(*s as u32)))),
        Inst::Bin { op: BinOp::Mul, a: Op::V(v), b: Op::I(k), .. } => Some((*v, By::Factor(*k))),
        _ => None,
    }
}

/// Which of the values in `more` the instruction multiplies, or adds to another one if `sums`.
fn done(i: &Inst, more: &Map<V, i64>, sums: bool) -> Option<(V, By)> {
    if !sums {
        return product(i).filter(|(v, _)| more.contains_key(v));
    }
    match i {
        Inst::Bin { op: BinOp::Add, a: Op::V(x), b: Op::V(y), .. } => match (more.contains_key(x), more.contains_key(y)) {
            (true, false) => Some((*x, By::Start(*y))),
            (false, true) => Some((*y, By::Start(*x))),
            _ => None,
        },
        _ => None,
    }
}

/// Where a value is used.
#[derive(Clone, Copy)]
enum Use {
    /// By an instruction of a block.
    Inst(B, u32),
    /// As an argument of an edge out of a block: which edge, and which argument.
    Arg(B, u32, u32),
    /// By the end of a block itself.
    End,
}

struct Plan {
    /// The parameter of the header.
    index: usize,
    by: By,
    /// What is the variable and a constant more.
    more: Map<V, i64>,
    /// The instructions that multiply it, and how much more than the variable their operand is.
    results: Vec<(B, u32, i64)>,
}

/// An edge into the header of the loop at hand.
struct Entry {
    from: B,
    edge: u32,
    /// From the loop itself.
    again: bool,
}

/// The loops of a function and the uses of each value. Both are found once and kept right with each change, so
/// that a variable costs no more than its own uses do.
struct Pass<'a> {
    f: &'a mut Fun,
    /// Of the function as it was.
    cfg: Arc<Cfg>,
    /// The uses there were at first. One that is no longer there is skipped.
    uses: Lists<Use>,
    /// Uses that came later.
    later: Map<V, Vec<Use>>,
    /// The block that defines each value.
    home: Vec<B>,
    /// The blocks that came later, one on each edge from and to these.
    on: Vec<(B, B)>,
    /// Where the edges went that have a block now.
    moved: Map<(B, u32), B>,
    /// Values that nothing uses any longer.
    dead: Vec<V>,
}

/// The loop at hand.
struct Turn {
    l: u32,
    header: B,
    entries: Vec<Entry>,
    /// The nearest block that every turn goes through at its end.
    gate: B,
}

impl Pass<'_> {
    fn new(f: &mut Fun, cfg: Arc<Cfg>) -> Pass<'_> {
        let mut all: Vec<(V, Use)> = Vec::new();
        for (b, block) in f.blocks.iter().enumerate() {
            let b = b as B;
            for (i, inst) in block.insts.iter().enumerate() {
                inst.uses(|v| all.push((v, Use::Inst(b, i as u32))));
            }
            block.term.own_ops(|o, _| {
                if let Op::V(v) = o {
                    all.push((v, Use::End));
                }
            });
            for (k, e) in block.term.edges().enumerate() {
                for (place, a) in e.args.iter().enumerate() {
                    if let Op::V(v) = a {
                        all.push((*v, Use::Arg(b, k as u32, place as u32)));
                    }
                }
            }
        }
        let uses = Lists::group(f.nv as usize, || all.iter().copied());
        let home = def_blocks(f);
        Pass { f, cfg, uses, later: Map::default(), home, on: Vec::new(), moved: Map::default(), dead: Vec::new() }
    }

    /// Whether block `b` is inside loop `l`.
    fn inside(&self, b: B, l: u32) -> bool {
        match (b as usize).checked_sub(self.cfg.index.len()) {
            None => self.cfg.in_loop(b, l),
            Some(new) => {
                let (from, to) = self.on[new];
                self.cfg.in_loop(from, l) && self.cfg.in_loop(to, l)
            }
        }
    }

    fn turn(&self, l: u32) -> Turn {
        let header = self.cfg.loops[l as usize].header;
        let mut from: Vec<B> = self.cfg.preds[header as usize].to_vec();
        from.sort_unstable();
        from.dedup();
        let mut entries = Vec::new();
        let mut gate = NONE;
        for from in from {
            let again = self.cfg.in_loop(from, l);
            if again {
                gate = if gate == NONE { from } else { self.cfg.meet(gate, from) };
            }
            let edges = self.f.blocks[from as usize].term.edges().enumerate().filter(|(_, e)| e.to == header);
            entries.extend(edges.map(|(k, _)| Entry { from, edge: k as u32, again }));
        }
        Turn { l, header, entries, gate }
    }

    /// Whether each turn goes through `b`, a block of the loop.
    fn always(&self, turn: &Turn, b: B) -> bool {
        if (b as usize) < self.cfg.index.len() {
            return self.cfg.dominates(b, turn.gate);
        }
        turn.entries.iter().filter(|e| e.again).all(|e| e.from == b)
    }

    /// Whether parameter `index` of the header is only there to be multiplied, by one factor, or with `sums`
    /// to be added to one value.
    fn plan(&self, turn: &Turn, index: usize, sums: bool) -> Option<Plan> {
        let f = &*self.f;
        let p = f.blocks[turn.header as usize].params[index];
        if f.class(p) != Class::Int {
            return None;
        }
        let mut more: Map<V, i64> = Map::default();
        more.insert(p, 0);
        let mut work = vec![(p, 0i64)];
        let mut results = Vec::new();
        let mut by = None;
        // Multiplied in each turn, however it goes.
        let mut always = false;
        while let Some((x, at)) = work.pop() {
            let first = if (x as usize) < self.uses.len() { &self.uses[x as usize] } else { &[] };
            let later = self.later.get(&x).map_or(&[][..], |l| l);
            for u in first.iter().chain(later) {
                match *u {
                    Use::End => return None,
                    Use::Arg(b, k, place) => {
                        let (b, k) = self.moved.get(&(b, k)).map_or((b, k), |new| (*new, 0));
                        let e = f.blocks[b as usize].term.edges().nth(k as usize).expect("the edge");
                        if e.args[place as usize] != Op::V(x) {
                            continue;
                        }
                        if e.to != turn.header || place as usize != index || !self.inside(b, turn.l) {
                            return None;
                        }
                    }
                    Use::Inst(b, i) => {
                        let inst = &f.blocks[b as usize].insts[i as usize];
                        let mut still = false;
                        inst.uses(|v| still |= v == x);
                        if !still {
                            continue;
                        }
                        if !self.inside(b, turn.l) {
                            return None;
                        }
                        if let Inst::Bin { op: BinOp::Add, dst, b: Op::I(c), .. } = inst {
                            more.insert(*dst, at.wrapping_add(*c));
                            work.push((*dst, at.wrapping_add(*c)));
                            continue;
                        }
                        let (_, k) = done(inst, &more, sums)?;
                        if matches!(k, By::Start(v) if self.inside(self.home[v as usize], turn.l)) || *by.get_or_insert(k) != k {
                            return None;
                        }
                        always |= self.always(turn, b);
                        results.push((b, i, at));
                    }
                }
            }
        }
        let by = by.filter(|by| always && by.pays())?;
        Some(Plan { index, by, more, results })
    }

    /// A new value that `b` defines.
    fn fresh(&mut self, b: B) -> V {
        self.home.push(b);
        self.f.fresh()
    }

    /// Adds an instruction to the end of a block.
    fn push(&mut self, b: B, i: Inst) {
        let insts = &mut self.f.blocks[b as usize].insts;
        let at = insts.len() as u32;
        i.uses(|v| self.later.entry(v).or_default().push(Use::Inst(b, at)));
        insts.push(i);
    }

    fn apply(&mut self, turn: &mut Turn, plan: Plan) {
        let Plan { index, by, more, results } = plan;
        let header = turn.header;
        // The results for the variable and a constant more, by how much more.
        let q = self.fresh(header);
        for (b, i, c) in results {
            let inst = &mut self.f.blocks[b as usize].insts[i as usize];
            let dst = inst.dst().expect("the result");
            *inst = Inst::Bin { op: BinOp::Add, dst, a: Op::V(q), b: Op::I(by.more(c)) };
            self.later.entry(q).or_default().push(Use::Inst(b, i));
        }
        for e in &mut turn.entries {
            let arg = self.f.blocks[e.from as usize].term.edges().nth(e.edge as usize).expect("the edge").args[index];
            let new = match arg {
                Op::I(c) if matches!(by, By::Factor(_)) => Op::I(by.more(c)),
                Op::V(v) if more.contains_key(&v) && e.again => {
                    let dst = self.fresh(e.from);
                    self.push(e.from, Inst::Bin { op: BinOp::Add, dst, a: Op::V(q), b: Op::I(by.more(more[&v]) + i64::from(slip!(Step))) });
                    Op::V(dst)
                }
                a => {
                    // Only on this way.
                    if !matches!(self.f.blocks[e.from as usize].term, Term::Jmp(_)) {
                        let new = between(self.f, e.from, e.edge as usize);
                        self.on.push((e.from, header));
                        self.moved.insert((e.from, e.edge), new);
                        (e.from, e.edge) = (new, 0);
                    }
                    let dst = self.fresh(e.from);
                    self.push(e.from, by.inst(dst, a));
                    Op::V(dst)
                }
            };
            if let Op::V(dst) = new {
                self.later.entry(dst).or_default().push(Use::Arg(e.from, e.edge, index as u32));
            }
            self.f.blocks[e.from as usize].term.edges_mut().nth(e.edge as usize).expect("the edge").args[index] = new;
        }
        let old = std::mem::replace(&mut self.f.blocks[header as usize].params[index], q);
        match by {
            By::Factor(k) => self.f.is_sum(q, &[(Op::V(old), k)]),
            By::Start(v) => self.f.is_sum(q, &[(Op::V(old), 1), (Op::V(v), 1)]),
        }
        // Nothing needs the variable and a constant more any longer.
        self.dead.extend(more.into_keys().filter(|v| *v != old));
    }

    /// Takes out what defines a dead value.
    fn sweep(self) {
        if self.dead.is_empty() {
            return;
        }
        let mut dead = vec![false; self.f.nv as usize];
        self.dead.iter().for_each(|v| dead[*v as usize] = true);
        for b in &mut self.f.blocks {
            b.insts.retain(|i| !i.dst().is_some_and(|d| dead[d as usize]));
        }
    }
}

/// A new block on edge `k` out of `p`.
fn between(f: &mut Fun, p: B, k: usize) -> B {
    let new = f.blocks.len() as B;
    let e = f.blocks[p as usize].term.edges_mut().nth(k).expect("the edge");
    let old = std::mem::replace(e, Edge { to: new, args: Vec::new() });
    let rare = f.blocks[p as usize].rare;
    let next = old.to;
    let at = f.add_block(Vec::new(), Vec::new(), Term::Jmp(old));
    f.is_before(at, next);
    f.blocks[at as usize].rare = rare;
    at
}

/// Returns whether anything changed.
pub(crate) fn run(f: &mut Fun) -> bool {
    if !f.blocks.iter().flat_map(|b| &b.insts).any(|i| product(i).is_some_and(|(_, by)| by.pays())) {
        return false;
    }
    let cfg = Cfg::new(f);
    if cfg.loops.is_empty() {
        return false;
    }
    let loops = cfg.loops.len() as u32;
    let mut pass = Pass::new(f, cfg);
    let mut changed = false;
    // Outer loops come first: what is new on the way into a loop is outside of the loops still to come.
    for l in 0..loops {
        let mut turn = pass.turn(l);
        for index in 0..pass.f.blocks[turn.header as usize].params.len() {
            let Some(p) = pass.plan(&turn, index, false) else { continue };
            pass.apply(&mut turn, p);
            changed = true;
            if let Some(p) = pass.plan(&turn, index, true) {
                pass.apply(&mut turn, p);
            }
        }
    }
    pass.sweep();
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Addr, Cc, Cond};

    /// `loop (p = first, n) { store(p * factor); if n < 0 { continue(p + 1, n) } else { continue(n, n) } }`, with
    /// `more` in each turn, a way out, and the product behind a condition unless `always`.
    fn interpreter(factor: i64, always: bool, more: impl Fn(V, V) -> Vec<Inst>) -> Fun {
        let mut f = Fun::default();
        // The last one is for `more`.
        let [first, n, p, m, product, next, _] = [0; 7].map(|_| f.fresh());
        f.params = vec![first, n];
        let to = |to: B, args: &[V]| Edge { to, args: args.iter().map(|v| Op::V(*v)).collect() };
        let less = |k: i64| Cond::cmp(Cc::L, Op::V(m), Op::I(k));
        f.add_block(Vec::new(), Vec::new(), Term::Jmp(to(1, &[first, n])));
        f.add_block(vec![p, m], Vec::new(), Term::Br { cond: less(99), t: to(if always { 2 } else { 4 }, &[]), f: to(5, &[]) });
        let mut insts = vec![
            Inst::Bin { op: BinOp::Mul, dst: product, a: Op::V(p), b: Op::I(factor) },
            Inst::Store { wide: true, addr: Addr::of(Op::I(64)), val: Op::V(product) },
        ];
        insts.extend(more(p, next));
        f.add_block(Vec::new(), insts, Term::Jmp(to(3, &[])));
        let add = Inst::Bin { op: BinOp::Add, dst: next, a: Op::V(p), b: Op::I(1) };
        f.add_block(Vec::new(), vec![add], Term::Br { cond: less(0), t: to(1, &[next, m]), f: to(1, &[m, m]) });
        f.add_block(Vec::new(), Vec::new(), Term::Br { cond: less(7), t: to(2, &[]), f: to(3, &[]) });
        f.add_block(Vec::new(), Vec::new(), Term::Ret(Vec::new()));
        f
    }

    fn products(f: &Fun, blocks: &[usize]) -> usize {
        blocks.iter().flat_map(|b| &f.blocks[*b].insts).filter(|i| product(i).is_some()).count()
    }

    #[test]
    fn a_state_that_is_only_multiplied_becomes_the_product() {
        for factor in [24, 3, -5, 16, i64::MAX] {
            let mut f = interpreter(factor, true, |_, _| Vec::new());
            assert!(run(&mut f));
            crate::mopt::check(&f, "strength");
            // Before the loop, and where the state is another number: not where it is one more.
            assert_eq!((products(&f, &[0]), products(&f, &[1, 2, 3, 4, 5])), (1, 0));
            assert_eq!((f.blocks.len(), products(&f, &[6])), (7, 1));
            assert!(f.blocks[3].insts.iter().any(|i| matches!(i, Inst::Bin { op: BinOp::Add, b: Op::I(k), .. } if *k == factor)));
            assert!(!run(&mut f), "once is enough");
        }
    }

    #[test]
    fn a_state_that_is_needed_as_it_is_stays() {
        let store = |v: V| Inst::Store { wide: true, addr: Addr::of(Op::I(72)), val: Op::V(v) };
        let twice = |k: i64| move |p: V, _: V| vec![Inst::Bin { op: BinOp::Mul, dst: 6, a: Op::V(p), b: Op::I(k) }];
        for (why, mut f) in [
            ("an address can scale by it", interpreter(8, true, |_, _| Vec::new())),
            ("not in every turn", interpreter(24, false, |_, _| Vec::new())),
            ("needed as it is", interpreter(24, true, |p, _| vec![store(p)])),
            ("two factors", interpreter(24, true, twice(40))),
        ] {
            let blocks = f.blocks.len();
            assert!(!run(&mut f) && f.blocks.len() == blocks, "{why}");
        }
        let mut same = interpreter(24, true, twice(24));
        assert!(run(&mut same));
    }

    /// What a loop costs does not depend on how many others there are. When the pass began again with each
    /// variable, this many took minutes.
    #[test]
    fn many_loops_take_no_longer_than_their_number() {
        const LOOPS: u32 = 3000;
        let one = interpreter(24, true, |_, _| Vec::new());
        let mut f = Fun::default();
        f.params = one.params.clone();
        f.nv = one.nv * LOOPS;
        let blocks = one.blocks.len() as u32;
        for k in 0..LOOPS {
            for (b, block) in one.blocks.iter().enumerate() {
                let mut block = block.clone();
                let rename = |v: V| if one.params.contains(&v) { v } else { v + k * one.nv };
                block.params.iter_mut().for_each(|v| *v = rename(*v));
                let mut name = |o: &mut Op| *o = if let Op::V(v) = *o { Op::V(rename(v)) } else { *o };
                block.insts.iter_mut().for_each(|i| i.ops_mut(&mut name));
                block.term.ops_mut(&mut name);
                block.insts.iter_mut().for_each(|i| i.defs_mut(|v| *v = rename(*v)));
                block.term.edges_mut().for_each(|e| e.to += k * blocks);
                if b == 5 && k + 1 < LOOPS {
                    block.term = Term::Jmp(Edge { to: (k + 1) * blocks, args: Vec::new() });
                }
                f.blocks.push(block);
            }
        }
        crate::mopt::check(&f, "many loops");
        let start = std::time::Instant::now();
        assert!(run(&mut f));
        assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
        crate::mopt::check(&f, "strength");
        let left = f.blocks.iter().flat_map(|b| &b.insts).filter(|i| product(i).is_some()).count();
        assert_eq!((left, f.blocks.len()), (2 * LOOPS as usize, (blocks as usize + 1) * LOOPS as usize));
    }

    /// Two states that change places in each turn.
    #[test]
    fn states_that_change_places() {
        let mut f = Fun::default();
        let [n, p, q, a, b, sum] = [0; 6].map(|_| f.fresh());
        f.params = vec![n];
        let v = Op::V;
        let entry = Edge { to: 1, args: vec![Op::I(3), Op::I(5)] };
        f.add_block(Vec::new(), Vec::new(), Term::Jmp(entry));
        let insts = vec![
            Inst::Bin { op: BinOp::Mul, dst: a, a: v(p), b: Op::I(24) },
            Inst::Bin { op: BinOp::Mul, dst: b, a: v(q), b: Op::I(24) },
            Inst::Bin { op: BinOp::Sub, dst: sum, a: v(a), b: v(b) },
            Inst::Store { wide: true, addr: Addr::of(Op::I(64)), val: v(sum) },
        ];
        let again = Edge { to: 1, args: vec![v(q), v(p)] };
        let out = Edge { to: 2, args: Vec::new() };
        f.add_block(vec![p, q], insts, Term::Br { cond: Cond::cmp(Cc::L, v(n), Op::I(9)), t: again, f: out });
        f.add_block(Vec::new(), Vec::new(), Term::Ret(Vec::new()));
        // Each is needed in the place of the other, so neither is only multiplied.
        assert!(!run(&mut f));
        assert_eq!((f.blocks.len(), products(&f, &[1])), (3, 2));
    }
}
