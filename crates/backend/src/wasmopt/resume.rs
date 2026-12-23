//! Loops that can be left in the middle and entered again.
//!
//! Engines compile a module twice: first quickly to slow code, and later, function by
//! function, to fast code. A call takes the fast code once it is there, but what is running
//! stays in the slow code until it returns (V8 and SpiderMonkey do not change over inside a
//! function). A program whose work is one long loop in `main` would never leave the slow
//! code. So a function that is called rarely and has loops gets a way out of them: now and
//! then it saves what is live, returns, and is called again, which goes on where it stopped.
//!
//! The function that others call is only this loop (see [`again`]):
//! ```text
//! do { results = body(arguments) } while (point != 0)
//! ```
//! where `point` is a global that is 0 except between leaving the body and entering it again.
//! Nothing else runs in between, so one set of globals serves all functions.
//!
//! In the body some loops are *points*, with numbers from 1 on. In front of the header of
//! such a loop comes a new one, `top`, and in front of one that is in no other, `begin`:
//! ```text
//! begin:    fuel = START; goto top
//! top:      fuel -= 1; if fuel <= 0 goto save
//!           if at != 0 goto pick          (if there are points inside this loop)
//! header:   …
//! save:     globals = live variables; point = number; return anything
//! pick:     goto `restore` of the point inside this loop with number `at`
//! restore:  live variables = globals; at = 0; goto top
//! ```
//! A loop without others inside that has a counter pays less. Its header is entered as
//! before, and its turns end in a test of a few bits of the counter, which are all 0 once in
//! [`BLOCK`] turns. Only then does it go to `top`, which makes a loop of its own around it:
//! ```text
//! latch:    if counter & mask != 0 goto header
//! turn:     fuel -= BLOCK; if fuel <= 0 goto save
//! top:      goto header
//! ```
//! The function starts with `at = point; point = 0`. If `at` is a point inside another, the
//! way to it leads through `top` of the one around it, so every loop still has one entry.
//!
//! The next call gets a quarter more `fuel` than the last one, up to [`MOST`]. So whatever a
//! turn of the loop costs, the fast code is used soon after it is there, compared to the time
//! it took to be made, and later the way out costs nothing.
//!
//! # Which loops
//!
//! A loop inside another needs a point only if it alone runs for long. Each point costs a
//! little in the loop around it: engines keep a variable in one register as long as nothing
//! else sets it, and `restore` does. So points are the loops that are in no other, and those
//! directly inside them that run in each of their turns.

use super::shape::End;
use super::{Arg, Code, Node, Order, Vt};
use crate::mir::{BinOp, Cc, Cfg, Fun, Inst, Lists, Map, Op, Term, B, NONE, V};
use crate::wasm::{op, uleb, Shared};

/// The turns before the function is left for the first time, and about the most.
const START: i32 = 2;
const MOST: i32 = 1 << 13;
/// The turns a loop with a counter makes at once; a loop that makes no more is no point.
const BLOCK: i32 = 1 << 10;
/// The most points in a function.
const MAX_POINTS: usize = 64;
/// A loop inside another that has no counter and fewer instructions than this is no point:
/// the test would cost too much.
const MIN_INSTS: usize = 12;

/// The module's globals of type `i32`: `point`, `fuel`, and then those for variables.
const POINT: usize = 0;
const AMOUNT: usize = 1;

/// The new graph of a function: the blocks it had, except that the entry has moved, and the
/// ones described above.
pub(super) struct Plan {
    pub(super) ends: Vec<End>,
    pub(super) cfg: Cfg,
    /// Where block 0 of the function is now.
    entry: B,
    pick: B,
    points: Vec<Point>,
}

struct Point {
    header: B,
    /// The point around this one, or `NONE`.
    parent: u32,
    /// How many points are inside; they come next in the list.
    inside: usize,
    begin: B,
    top: B,
    save: B,
    restore: B,
    /// The test of `at` and `pick`, if there are points inside.
    test: B,
    pick: B,
    /// The end of a turn, if the loop has a counter, and what is tested of it.
    latch: B,
    turn: B,
    counter: Option<(V, i64)>,
}

/// A loop that is a point: the loop, the position of the point around it or `NONE`, and its
/// counter with the bits to test.
type Choice = (u32, u32, Option<(V, i64)>);

/// The loops of `f` that are points.
fn choose(f: &Fun, cfg: &Cfg) -> Vec<Choice> {
    let mut inside = vec![Vec::new(); cfg.loops.len() + 1];
    for (i, l) in cfg.loops.iter().enumerate() {
        inside[if l.parent == NONE { cfg.loops.len() } else { l.parent as usize }].push(i as u32);
    }
    let mut sums = Map::default();
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Bin { op: BinOp::Add, dst, a: Op::V(a), b: Op::I(n) } = i {
            sums.insert(*dst, (*a, *n));
        }
    }
    let mut points = Vec::new();
    for &l in &inside[cfg.loops.len()] {
        let leaf = inside[l as usize].is_empty();
        let counter = if leaf { counter(f, cfg, &sums, l) } else { None };
        if points.len() == MAX_POINTS {
            break;
        }
        if counter.as_ref().is_some_and(|c| c.short) {
            continue;
        }
        let at = points.len() as u32;
        points.push((l, NONE, counter.map(|c| (c.v, c.mask))));
        for &m in &inside[l as usize] {
            let h = cfg.loops[m as usize].header;
            let always = back(cfg, cfg.loops[l as usize].header).all(|b| cfg.dominates(h, b));
            let leaf = inside[m as usize].is_empty();
            let counter = if leaf { self::counter(f, cfg, &sums, m) } else { None };
            let size: usize = cfg.loops[m as usize].blocks.iter().map(|b| f.blocks[*b as usize].insts.len()).sum();
            let worth = match &counter {
                Some(c) => !c.short,
                None => !leaf || size >= MIN_INSTS,
            };
            if always && worth && points.len() < MAX_POINTS {
                points.push((m, at, counter.map(|c| (c.v, c.mask))));
            }
        }
    }
    points
}

/// The blocks from which the loop with this header starts again.
fn back(cfg: &Cfg, h: B) -> impl Iterator<Item = B> + '_ {
    cfg.preds[h as usize].iter().copied().filter(move |b| cfg.dominates(h, *b))
}

/// A variable of a loop to which each turn adds the same number.
struct Counter {
    v: V,
    /// The bits of it that are all 0 once in [`BLOCK`] turns.
    mask: i64,
    /// Whether the loop is known to end within that many turns.
    short: bool,
}

fn constant(o: Op) -> Option<i64> {
    match o {
        Op::I(k) => Some(k),
        Op::V(_) | Op::F(_) => None,
    }
}

fn counter(f: &Fun, cfg: &Cfg, sums: &Map<V, (V, i64)>, l: u32) -> Option<Counter> {
    let h = cfg.loops[l as usize].header;
    let args = |b: B, k: usize| f.blocks[b as usize].term.edges().filter(move |e| e.to == h).map(move |e| e.args[k]);
    f.blocks[h as usize].params.iter().enumerate().find_map(|(k, &p)| {
        let by = |o: Op| match o {
            Op::V(v) => sums.get(&v).filter(|s| s.0 == p).map(|s| s.1),
            Op::I(_) | Op::F(_) => None,
        };
        let mut steps = back(cfg, h).flat_map(|b| args(b, k)).map(by);
        let step = steps.next()??;
        // The lowest bit that changes, changes in every turn, and those above it count.
        let low = step.trailing_zeros();
        if low >= 40 || steps.any(|s| s != Some(step)) {
            return None;
        }
        let first = cfg.preds[h as usize].iter().filter(|b| !cfg.dominates(h, **b)).flat_map(|b| args(*b, k));
        // It goes on only while the next one is less than a constant.
        let last = back(cfg, h).map(|b| match &f.blocks[b as usize].term {
            Term::Br { cond, t, f } if !cond.test && by(cond.a).is_some() && f.to != h && t.to == h && cond.cc == Cc::L => constant(cond.b),
            _ => None,
        });
        let first = first.map(constant).collect::<Option<Vec<i64>>>().and_then(|all| all.into_iter().min());
        let last = last.collect::<Option<Vec<i64>>>().and_then(|all| all.into_iter().max());
        let short = step > 0 && matches!((first, last), (Some(a), Some(b)) if (i128::from(b) - i128::from(a)) / i128::from(step) < i128::from(BLOCK));
        Some(Counter { v: p, mask: i64::from(BLOCK - 1) << low, short })
    })
}

impl Plan {
    /// The points for a function with this graph; `None` if there are none.
    pub(super) fn new(f: &Fun, cfg: &Cfg, ends: &[End]) -> Option<Plan> {
        let chosen = choose(f, cfg);
        if chosen.is_empty() {
            return None;
        }
        let mut blocks = ends.len() as B;
        let mut block = |wanted: bool| {
            blocks += B::from(wanted);
            if wanted { blocks - 1 } else { NONE }
        };
        let (entry, pick) = (block(true), block(true));
        let mut points: Vec<Point> = Vec::new();
        for &(l, parent, counter) in &chosen {
            let inside = chosen.iter().filter(|c| c.1 == points.len() as u32).count();
            points.push(Point {
                header: cfg.loops[l as usize].header,
                parent,
                inside,
                begin: block(parent == NONE),
                top: block(true),
                save: block(true),
                restore: block(true),
                test: block(inside > 0),
                pick: block(inside > 0),
                latch: block(counter.is_some()),
                turn: block(counter.is_some()),
                counter,
            });
        }
        let mut at = vec![NONE; ends.len()];
        points.iter().enumerate().for_each(|(k, p)| at[p.header as usize] = k as u32);
        let home = |b: B| if b == 0 { entry } else { b };
        // Where an edge leads.
        let way = |from: B, to: B| match points.get(at[to as usize] as usize) {
            Some(p) if p.latch != NONE && cfg.dominates(to, from) => p.latch,
            Some(p) if p.begin != NONE && !cfg.dominates(to, from) => p.begin,
            Some(p) => p.top,
            None => home(to),
        };
        let mut new = vec![End::Stop; blocks as usize];
        for (b, end) in ends.iter().enumerate() {
            let b = b as B;
            new[home(b) as usize] = match end {
                End::Jump(t) => End::Jump(way(b, *t)),
                End::Branch(t, f) => End::Branch(way(b, *t), way(b, *f)),
                End::Table(all) => End::Table(all.iter().map(|t| way(b, *t)).collect()),
                End::Return => End::Return,
                End::Stop => End::Stop,
            };
        }
        let table = |ways: Vec<B>| if ways.len() == 1 { End::Jump(ways[0]) } else { End::Table(ways) };
        new[0] = End::Branch(pick, points.get(at[0] as usize).map_or(entry, |p| p.begin));
        new[pick as usize] = table(points.iter().map(|p| points.get(p.parent as usize).map_or(p.restore, |q| q.top)).collect());
        for (k, p) in points.iter().enumerate() {
            let next = if p.test == NONE { home(p.header) } else { p.test };
            if p.begin != NONE {
                new[p.begin as usize] = End::Jump(p.top);
            }
            if p.latch == NONE {
                new[p.top as usize] = End::Branch(next, p.save);
            } else {
                new[p.top as usize] = End::Jump(next);
                new[p.latch as usize] = End::Branch(next, p.turn);
                new[p.turn as usize] = End::Branch(p.top, p.save);
            }
            new[p.save as usize] = End::Return;
            new[p.restore as usize] = End::Jump(p.top);
            if p.test != NONE {
                new[p.test as usize] = End::Branch(p.pick, home(p.header));
                new[p.pick as usize] = table(points[k + 1..=k + p.inside].iter().map(|p| p.restore).collect());
            }
        }
        let cfg = Cfg::of(new.len(), Lists::of(new.iter().map(|e| e.to())));
        Some(Plan { ends: new, cfg, entry, pick, points })
    }

    /// Where a block of the function is in the new graph.
    pub(super) fn home(&self, b: B) -> B {
        if b == 0 { self.entry } else { b }
    }

    /// The block of the function that `b` is, if it is one.
    pub(super) fn original(&self, b: B) -> Option<B> {
        if b == self.entry { Some(0) } else { (b != 0 && b < self.entry).then_some(b) }
    }

    /// Puts the instructions of the function's blocks in their new places and adds those of
    /// the new blocks. `negate` says which conditions are needed the other way round;
    /// `results` are the types of the results of the function.
    pub(super) fn fill(&self, mut nodes: Vec<Vec<Node>>, ty: &mut Vec<Vt>, params: &[V], results: &[Vt], negate: &[bool], shared: &mut Shared) -> Vec<Vec<Node>> {
        nodes.resize(self.ends.len(), Vec::new());
        nodes.swap(0, self.entry as usize);
        let live = self.live(&nodes, ty.len(), params);
        let mut w = Writer { nodes, ty, negate };
        let (at, fuel) = (w.fresh(Vt::I32), w.fresh(Vt::I32));
        let point = shared.global(Vt::I32 as u8, POINT);
        let amount = shared.global(Vt::I32 as u8, AMOUNT);
        w.get(0, point, at);
        w.set(0, point, Arg::I32(0));
        w.branch(0, at);
        let last = w.fresh(Vt::I32);
        w.get(self.pick, amount, last);
        let quarter = w.num(self.pick, op::I32_SHR_U, vec![Arg::V(last), Arg::I32(2)]);
        let more = w.num(self.pick, op::I32_ADD, vec![Arg::V(last), Arg::V(quarter)]);
        let more = w.num(self.pick, op::I32_ADD, vec![Arg::V(more), Arg::I32(1)]);
        let less = w.num(self.pick, op::I32_GT_S, vec![Arg::I32(MOST), Arg::V(last)]);
        let now = w.num(self.pick, op::SELECT, vec![Arg::V(more), Arg::V(last), Arg::V(less)]);
        w.copy(self.pick, Arg::V(now), fuel);
        w.set(self.pick, amount, Arg::V(now));
        w.table(self.pick, &self.ends, at, 1);
        let nested = self.points.iter().any(|p| p.inside > 0);
        for (k, p) in self.points.iter().enumerate() {
            if p.begin != NONE {
                w.set(p.begin, amount, Arg::I32(START));
                w.copy(p.begin, Arg::I32(START), fuel);
            }
            let (b, turns) = match p.counter {
                Some((counter, mask)) => {
                    let bits = w.fresh(Vt::I64);
                    w.put(p.latch, Code::Num(op::I64_AND), Order::Pure, vec![Arg::V(counter), Arg::I64(mask)], vec![bits]);
                    if negate[p.latch as usize] {
                        w.test(p.latch, op::I64_EQZ, vec![Arg::V(bits)]);
                    } else {
                        w.test(p.latch, op::I64_NE, vec![Arg::V(bits), Arg::I64(0)]);
                    }
                    (p.turn, BLOCK)
                }
                None => (p.top, 1),
            };
            let x = w.num(b, op::I32_SUB, vec![Arg::V(fuel), Arg::I32(turns)]);
            w.copy(b, Arg::V(x), fuel);
            w.test(b, if negate[b as usize] { op::I32_LE_S } else { op::I32_GT_S }, vec![Arg::V(x), Arg::I32(0)]);

            let mut taken = Vt::ALL.map(|t| (t, if t == Vt::I32 { AMOUNT + 1 } else { 0 }));
            for &v in &live[k] {
                let t = w.ty[v as usize];
                let n = taken.iter_mut().find(|n| n.0 == t).expect("all types are listed");
                let global = shared.global(t as u8, n.1);
                n.1 += 1;
                w.set(p.save, global, Arg::V(v));
                w.get(p.restore, global, v);
            }
            w.set(p.save, point, Arg::I32(k as i32 + 1));
            w.put(p.save, Code::End, Order::Pure, results.iter().map(|t| t.zero()).collect(), vec![]);
            if nested {
                w.copy(p.restore, Arg::I32(0), at);
            }
            if p.inside > 0 {
                w.branch(p.test, at);
                w.table(p.pick, &self.ends, at, k as i32 + 2);
            }
        }
        w.nodes
    }

    /// The variables that are live at the top of each point, in order, without parameters of
    /// the function: those come again with the next call.
    fn live(&self, nodes: &[Vec<Node>], values: usize, params: &[V]) -> Vec<Vec<u32>> {
        // Nothing is needed from before these blocks: they set it all, or lead to ones that do.
        let mut stops = vec![false; nodes.len()];
        let mut point = vec![NONE; nodes.len()];
        for (k, p) in self.points.iter().enumerate() {
            point[p.top as usize] = k as u32;
            stops[p.restore as usize] = true;
            if p.pick != NONE {
                stops[p.pick as usize] = true;
            }
        }
        let mut skip = vec![false; values];
        params.iter().for_each(|v| skip[*v as usize] = true);
        // (value, block), where a block sets a value, and where it needs one from before.
        let (mut sets, mut needs) = (Vec::new(), Vec::new());
        let mut set_in = vec![NONE; values];
        for &b in &self.cfg.rpo {
            for n in &nodes[b as usize] {
                for v in n.args.iter().filter_map(|a| a.value()) {
                    if set_in[v as usize] != b && !skip[v as usize] {
                        needs.push((v, b));
                    }
                }
                for v in &n.dsts {
                    set_in[*v as usize] = b;
                    sets.push((*v, b));
                }
            }
        }
        sets.sort_unstable();
        needs.sort_unstable();
        needs.dedup();
        let mut live = vec![Vec::new(); self.points.len()];
        let (mut set, mut seen) = (vec![NONE; nodes.len()], vec![NONE; nodes.len()]);
        let (mut s, mut n) = (0, 0);
        let mut work = Vec::new();
        while n < needs.len() {
            let v = needs[n].0;
            while s < sets.len() && sets[s].0 <= v {
                set[sets[s].1 as usize] = sets[s].0;
                s += 1;
            }
            while n < needs.len() && needs[n].0 == v {
                seen[needs[n].1 as usize] = v;
                work.push(needs[n].1);
                n += 1;
            }
            while let Some(b) = work.pop() {
                if point[b as usize] != NONE {
                    live[point[b as usize] as usize].push(v);
                }
                for &p in &self.cfg.preds[b as usize] {
                    if seen[p as usize] != v && set[p as usize] != v && !stops[p as usize] {
                        seen[p as usize] = v;
                        work.push(p);
                    }
                }
            }
        }
        live
    }
}

struct Writer<'a> {
    nodes: Vec<Vec<Node>>,
    ty: &'a mut Vec<Vt>,
    negate: &'a [bool],
}

impl Writer<'_> {
    fn fresh(&mut self, t: Vt) -> u32 {
        self.ty.push(t);
        self.ty.len() as u32 - 1
    }

    fn put(&mut self, b: B, code: Code, order: Order, args: Vec<Arg>, dsts: Vec<u32>) {
        self.nodes[b as usize].push(Node { code, order, args, dsts });
    }

    fn get(&mut self, b: B, global: u32, v: u32) {
        self.put(b, Code::GlobalGet(global), Order::Read, vec![], vec![v]);
    }

    fn set(&mut self, b: B, global: u32, a: Arg) {
        self.put(b, Code::GlobalSet(global), Order::Effect, vec![a], vec![]);
    }

    fn copy(&mut self, b: B, a: Arg, v: u32) {
        self.put(b, Code::Move, Order::Effect, vec![a], vec![v]);
    }

    /// An instruction with an `i32` as its result.
    fn num(&mut self, b: B, code: u8, args: Vec<Arg>) -> u32 {
        let v = self.fresh(Vt::I32);
        self.put(b, Code::Num(code), Order::Pure, args, vec![v]);
        v
    }

    /// Ends `b` with a branch to its first successor if `v` is not 0.
    fn branch(&mut self, b: B, v: u32) {
        if self.negate[b as usize] {
            return self.test(b, op::I32_EQZ, vec![Arg::V(v)]);
        }
        self.put(b, Code::End, Order::Pure, vec![Arg::V(v)], vec![]);
    }

    /// Ends `b` with a branch on the result of `code`.
    fn test(&mut self, b: B, code: u8, args: Vec<Arg>) {
        let c = self.num(b, code, args);
        self.put(b, Code::End, Order::Pure, vec![Arg::V(c)], vec![]);
    }

    /// Ends `b` with the choice between the points from number `first` on.
    fn table(&mut self, b: B, ends: &[End], at: u32, first: i32) {
        if let End::Table(_) = ends[b as usize] {
            let x = self.num(b, op::I32_SUB, vec![Arg::V(at), Arg::I32(first)]);
            self.put(b, Code::End, Order::Pure, vec![Arg::V(x)], vec![]);
        }
    }
}

/// The function in front of `body`, with the same type: calls it until it has not stopped at
/// a point.
pub(super) fn again(body: u32, params: u32, results: &[Vt], shared: &mut Shared) -> Vec<u8> {
    // No locals.
    let mut out = vec![0, op::LOOP];
    shared.types.block_type(&mut out, &super::codes(results));
    for i in 0..params {
        out.push(op::LOCAL_GET);
        uleb(&mut out, u64::from(i));
    }
    out.push(op::CALL);
    uleb(&mut out, u64::from(body));
    out.push(op::GLOBAL_GET);
    uleb(&mut out, u64::from(shared.global(Vt::I32 as u8, POINT)));
    out.extend_from_slice(&[op::BR_IF, 0, op::END, op::END]);
    out
}
