//! Loops that can be left in the middle and entered again.
//!
//! Engines compile a module twice: first quickly to slow code, and later, function by
//! function, to fast code. A call takes the fast code once it is there, but what is running
//! stays in the slow code until it returns: V8 and SpiderMonkey do not change over inside a
//! function (JavaScriptCore does). A program whose work is one long loop in `main` would
//! never leave the slow code. So a function that runs about once and has loops gets a way
//! out of them: now and then it saves what is live, returns, and is called again, which goes
//! on where it stopped.
//!
//! The function that others call is only this loop (see [`again`]):
//! ```text
//! do { results = body(arguments) } while (point != 0)
//! ```
//! where `point` is a global that is 0 except between leaving the body and entering it again.
//! Nothing else runs in between, so one set of globals serves all functions.
//!
//! In the body the loops that are in no other loop are *points*, with numbers from 1 on. A
//! new block takes the place of the header of such a loop, and there are ways out and back:
//! ```text
//! front:    fuel = amount = start                     (where the loop is entered)
//! top:      fuel -= 1; if fuel == 0 goto save
//! header:   …                                         (its turns end with `goto top`)
//! save:     globals = live variables; point = number; return anything
//! restore:  live variables = globals; goto top
//! ```
//! The function starts with
//! ```text
//!           if point != 0 goto pick
//!           …                                         (the code of the function)
//! pick:     goto restore of `point`; point = 0; fuel = amount += amount / 4 + 1
//! ```
//! All of that is outside of the loop, so to the engine what the loop does not change stays
//! such. The next call gets a quarter more `fuel` than the last one. So whatever a turn costs,
//! the fast code is used soon after it is there, compared to the time it took to be made, and
//! later the way out costs nothing. Each loop starts anew with little, as a turn of it may
//! cost a thousand times what one of the loop before it did.
//!
//! A loop without others inside that has a counter pays less. Its header is entered as
//! before, and its turns end in a test of a few bits of the counter, which are all 0 once in
//! [`BLOCK`] turns. Only then does it go to `turn`, which makes a loop of its own around it:
//! ```text
//! latch:    if counter & mask != 0 goto header
//! turn:     fuel -= 1; if fuel == 0 goto save
//! top:      goto header
//! ```
//!
//! A loop inside another is no point: at most one turn of the outer loop is spent in it with
//! slow code, and a test in every turn of the inner loop costs more than that is worth.
//!
//! # Variables
//!
//! What is saved is what is live at `top`, but the locals of the function are what is read
//! back: `pick`, the block that chooses the point, sets all locals that any point saves
//! ([`Ins::Restore`](super::stack::Ins)), whether they are live there or not, and `restore`
//! only says which values are in them from then on. So there is one copy of that code for
//! all points. For this every local has a global of its own, and the parameters of the
//! function, which come again with the next call, share their locals with no value.

use super::shape::End;
use super::{Arg, Code, Node, Order, Vt};
use crate::mir::{BinOp, Cc, Cfg, Fun, Inst, Lists, Map, Op, Term, B, NONE, V};
use crate::wasm::{op, uleb, Shared};

/// The turns a loop with a counter makes at once; a loop that makes no more is no point.
const BLOCK: i32 = 1 << 10;
/// The most points in a function.
const MAX_POINTS: usize = 64;

/// The module's globals of type `i32`: `point`, `fuel`, and then those for variables.
const POINT: usize = 0;
const AMOUNT: usize = 1;

/// The number of globals of a type that are not for variables.
pub(super) fn reserved(ty: Vt) -> usize {
    if ty == Vt::I32 {
        AMOUNT + 1
    } else {
        0
    }
}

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
    front: B,
    top: B,
    save: B,
    restore: B,
    /// The end of a turn, if the loop has a counter, and what is tested of it.
    latch: B,
    turn: B,
    counter: Option<(V, i64)>,
}

/// The loops of `f` that are points, by their headers, with the counter and its bits to test.
fn choose(f: &Fun, cfg: &Cfg) -> Vec<(B, Option<(V, i64)>)> {
    let mut leaf = vec![true; cfg.loops.len()];
    cfg.loops.iter().filter(|l| l.parent != NONE).for_each(|l| leaf[l.parent as usize] = false);
    let sums = sums(f);
    let mut points = Vec::new();
    for (l, inner) in cfg.loops.iter().zip(leaf) {
        let counter = if inner { counter(f, cfg, &sums, l.header) } else { None };
        if l.parent == NONE && points.len() < MAX_POINTS && !counter.as_ref().is_some_and(|c| c.most.is_some()) {
            points.push((l.header, counter.map(|c| (c.v, c.mask))));
        }
    }
    points
}

/// The values that are another one and a constant.
pub(super) fn sums(f: &Fun) -> Map<V, (V, i64)> {
    let mut sums = Map::default();
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Bin { op: BinOp::Add, dst, a: Op::V(a), b: Op::I(n) } = i {
            sums.insert(*dst, (*a, *n));
        }
    }
    sums
}

/// The blocks from which the loop with this header starts again.
fn back(cfg: &Cfg, h: B) -> impl Iterator<Item = B> + '_ {
    cfg.preds[h as usize].iter().copied().filter(move |b| cfg.dominates(h, *b))
}

/// A variable of a loop to which each turn adds the same number.
pub(super) struct Counter {
    pub(super) v: V,
    /// The bits of it that are all 0 once in [`BLOCK`] turns.
    pub(super) mask: i64,
    /// The most turns the loop makes, if that is known and below [`BLOCK`].
    pub(super) most: Option<u64>,
}

fn constant(o: Op) -> Option<i64> {
    match o {
        Op::I(k) => Some(k),
        Op::V(_) | Op::F(_) => None,
    }
}

pub(super) fn counter(f: &Fun, cfg: &Cfg, sums: &Map<V, (V, i64)>, h: B) -> Option<Counter> {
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
        let most = first.zip(last).filter(|_| step > 0).map(|(a, b)| (i128::from(b) - i128::from(a)).max(0) / i128::from(step) + 1);
        let most = most.filter(|n| *n <= i128::from(BLOCK)).map(|n| n as u64);
        Some(Counter { v: p, mask: i64::from(BLOCK - 1) << low, most })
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
            if wanted {
                blocks - 1
            } else {
                NONE
            }
        };
        let (entry, pick) = (block(true), block(true));
        let points: Vec<Point> = chosen
            .into_iter()
            .map(|(header, counter)| Point {
                header,
                front: block(true),
                top: block(true),
                save: block(true),
                restore: block(true),
                latch: block(counter.is_some()),
                turn: block(counter.is_some()),
                counter,
            })
            .collect();
        let mut at = vec![NONE; ends.len()];
        points.iter().enumerate().for_each(|(k, p)| at[p.header as usize] = k as u32);
        let home = |b: B| if b == 0 { entry } else { b };
        // Where an edge leads.
        let way = |from: B, to: B| match points.get(at[to as usize] as usize) {
            Some(p) if !cfg.dominates(to, from) => p.front,
            Some(p) if p.latch != NONE => p.latch,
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
        new[0] = End::Branch(pick, entry);
        new[pick as usize] = match &points[..] {
            [p] => End::Jump(p.restore),
            all => End::Table(all.iter().map(|p| p.restore).collect()),
        };
        for p in &points {
            new[p.front as usize] = End::Jump(p.top);
            if p.latch == NONE {
                new[p.top as usize] = End::Branch(home(p.header), p.save);
            } else {
                new[p.top as usize] = End::Jump(home(p.header));
                new[p.latch as usize] = End::Branch(home(p.header), p.turn);
                new[p.turn as usize] = End::Branch(p.top, p.save);
            }
            new[p.save as usize] = End::Return;
            new[p.restore as usize] = End::Jump(p.top);
        }
        let cfg = Cfg::of(new.len(), Lists::of(new.iter().map(|e| e.to())));
        Some(Plan { ends: new, cfg, entry, pick, points })
    }

    /// Where a block of the function is in the new graph.
    pub(super) fn home(&self, b: B) -> B {
        if b == 0 {
            self.entry
        } else {
            b
        }
    }

    /// The block of the function that `b` is, if it is one.
    pub(super) fn original(&self, b: B) -> Option<B> {
        if b == self.entry {
            Some(0)
        } else {
            (b != 0 && b < self.entry).then_some(b)
        }
    }

    /// Puts the instructions of the function's blocks in their new places and adds those of
    /// the new blocks. `negate` says which conditions are needed the other way round;
    /// `results` are the types of the function's results, and `start` how often `fuel` is
    /// decreased before a loop is left for the first time.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn fill(
        &self,
        mut nodes: Vec<Vec<Node>>,
        ty: &mut Vec<Vt>,
        params: &[V],
        results: &[Vt],
        start: i32,
        negate: &[bool],
        shared: &mut Shared,
    ) -> Vec<Vec<Node>> {
        // Conditions are 0 or something else, and `negate` asks for the opposite.
        let test = |w: &mut Writer, b: B, v: u32| {
            let c = if negate[b as usize] { w.num(b, op::I32_EQZ, vec![Arg::V(v)]) } else { v };
            w.put(b, Code::End, Order::Pure, vec![Arg::V(c)], vec![]);
        };
        nodes.resize(self.ends.len(), Vec::new());
        nodes.swap(0, self.entry as usize);
        let live = self.live(&nodes, ty.len(), params);
        let mut w = Writer { nodes, ty };
        let (at, fuel) = (w.fresh(Vt::I32), w.fresh(Vt::I32));
        let point = shared.global(Vt::I32 as u8, POINT);
        let amount = shared.global(Vt::I32 as u8, AMOUNT);
        let get = |w: &mut Writer, b, global, v| w.put(b, Code::GlobalGet(global), Order::Read, vec![], vec![v]);
        let set = |w: &mut Writer, b, global, a| w.put(b, Code::GlobalSet(global), Order::Effect, vec![a], vec![]);
        get(&mut w, 0, point, at);
        test(&mut w, 0, at);
        set(&mut w, self.pick, point, Arg::I32(0));
        let last = w.fresh(Vt::I32);
        get(&mut w, self.pick, amount, last);
        let quarter = w.num(self.pick, op::I32_SHR_U, vec![Arg::V(last), Arg::I32(2)]);
        let more = w.num(self.pick, op::I32_ADD, vec![Arg::V(last), Arg::V(quarter)]);
        let now = w.num(self.pick, op::I32_ADD, vec![Arg::V(more), Arg::I32(1)]);
        w.copy(self.pick, Arg::V(now), fuel);
        set(&mut w, self.pick, amount, Arg::V(now));
        if let End::Table(_) = self.ends[self.pick as usize] {
            let index = w.num(self.pick, op::I32_SUB, vec![Arg::V(at), Arg::I32(1)]);
            w.put(self.pick, Code::End, Order::Pure, vec![Arg::V(index)], vec![]);
        }
        for (k, p) in self.points.iter().enumerate() {
            w.copy(p.front, Arg::I32(start), fuel);
            set(&mut w, p.front, amount, Arg::I32(start));
            if let Some((counter, mask)) = p.counter {
                let bits = w.fresh(Vt::I64);
                w.put(p.latch, Code::Num(op::I64_AND), Order::Pure, vec![Arg::V(counter), Arg::I64(mask)], vec![bits]);
                let bits = match u32::try_from(mask) {
                    Ok(_) => w.num(p.latch, op::I32_WRAP_I64, vec![Arg::V(bits)]),
                    Err(_) => w.num(p.latch, op::I64_NE, vec![Arg::V(bits), Arg::I64(0)]),
                };
                test(&mut w, p.latch, bits);
            }
            let b = if p.counter.is_some() { p.turn } else { p.top };
            let x = w.num(b, op::I32_SUB, vec![Arg::V(fuel), Arg::I32(1)]);
            w.copy(b, Arg::V(x), fuel);
            test(&mut w, b, fuel);
            w.put(p.save, Code::Save, Order::Effect, live[k].iter().map(|v| Arg::V(*v)).collect(), vec![]);
            set(&mut w, p.save, point, Arg::I32(k as i32 + 1));
            w.put(p.save, Code::End, Order::Pure, results.iter().map(|t| t.zero()).collect(), vec![]);
            w.put(p.restore, Code::Restored, Order::Effect, vec![], live[k].clone());
        }
        w.nodes
    }

    /// The block at whose end all locals that are saved get their values back.
    pub(super) fn pick(&self) -> B {
        self.pick
    }

    /// The variables that are live at the top of each point, in order, without parameters of
    /// the function: those come again with the next call.
    fn live(&self, nodes: &[Vec<Node>], values: usize, params: &[V]) -> Vec<Vec<u32>> {
        let mut point = vec![NONE; nodes.len()];
        // Nothing is needed from before these blocks: they set all that is needed behind them.
        let mut stops = vec![false; nodes.len()];
        for (k, p) in self.points.iter().enumerate() {
            point[p.top as usize] = k as u32;
            stops[p.restore as usize] = true;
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
}

impl Writer<'_> {
    fn fresh(&mut self, t: Vt) -> u32 {
        self.ty.push(t);
        self.ty.len() as u32 - 1
    }

    fn put(&mut self, b: B, code: Code, order: Order, args: Vec<Arg>, dsts: Vec<u32>) {
        self.nodes[b as usize].push(Node { code, order, args, dsts });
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

#[cfg(test)]
mod tests {
    use super::super::shape::Shape;
    use super::super::{select, shape};
    use super::*;
    use crate::mir::Block;
    use crate::wasm::Indices;
    use crate::Options;

    const START: i32 = 16;

    /// ```text
    /// (i, s) = (0, 0);        while i < turns[0] { (i, s) = (i + step, s + i) }
    /// (j, t) = (turns[1], s); while 0 < j        { (j, t) = (j + less, t + j) }
    /// return t
    /// ```
    /// `turns` and `less`, which is -1, are parameters, so only the first loop has a counter.
    fn two_loops(step: i64) -> Fun {
        let [first, second, less, i, s, i2, s2, j, t, j2, t2] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
        let v = Op::V;
        let to = |to: B, args: &[Op]| crate::mir::Edge { to, args: args.to_vec() };
        let add = |dst: V, a: V, b: Op| Inst::Bin { op: BinOp::Add, dst, a: v(a), b };
        let while_ = |a: Op, b: Op, t: B, f: B| Term::Br { cond: crate::mir::Cond::cmp(Cc::L, a, b), t: to(t, &[]), f: to(f, &[]) };
        let block = |params: &[V], insts: Vec<Inst>, term: Term| Block { params: params.to_vec(), insts, term, rare: false };
        let mut f = Fun::default();
        f.blocks = vec![
            block(&[], vec![], Term::Jmp(to(1, &[Op::I(0), Op::I(0)]))),
            block(&[i, s], vec![], while_(v(i), v(first), 2, 3)),
            block(&[], vec![add(i2, i, Op::I(step)), add(s2, s, v(i))], Term::Jmp(to(1, &[v(i2), v(s2)]))),
            block(&[], vec![], Term::Jmp(to(4, &[v(second), v(s)]))),
            block(&[j, t], vec![], while_(Op::I(0), v(j), 5, 6)),
            block(&[], vec![add(j2, j, v(less)), add(t2, t, v(j))], Term::Jmp(to(4, &[v(j2), v(t2)]))),
            block(&[], vec![], Term::Ret(vec![v(t)])),
        ];
        f.nv = 11;
        f.params = vec![first, second, less];
        f
    }

    /// Runs `two_loops` with these arguments, as [`again`] does. Returns its result and, for
    /// each time it is left, the number of the point and the turns of that loop since the call.
    fn run(f: &Fun, args: &[i64]) -> (i64, Vec<(i64, i64)>) {
        let cfg = Cfg::new(f);
        let ends = super::super::ends(f);
        let plan = Plan::new(f, &cfg, &ends).expect("it has points");
        let Shape { negate, .. } = shape::shape(&plan.cfg, &plan.ends, |_| false).unwrap();
        let idx = Indices {
            print_i64: 0,
            print_bytes: 0,
            abort: 0,
            sys: 0,
            user_imports: 0,
            funcs: vec![],
            fill: 0,
            grow: 0,
            extra: 0,
            secrets: 0,
            size: 0,
            threads: None,
            turns: None,
        };
        let (nodes, mut ty) =
            select(f, &cfg, &Options::default(), &idx, &super::super::Kernels::default(), |b| negate[plan.home(b) as usize]);
        let mut shared = Shared::default();
        let nodes = plan.fill(nodes, &mut ty, &f.params, &[Vt::I64], START, &negate, &mut shared);
        let point = shared.global(Vt::I32 as u8, POINT);

        let (mut globals, mut saved) = (Map::default(), Vec::new());
        let mut left = Vec::new();
        loop {
            // Nothing is in the locals of a call but its arguments.
            let mut values: Map<u32, i64> = f.params.iter().copied().zip(args.iter().copied()).collect();
            let (mut b, mut turns) = (0, [0; 2]);
            let result = loop {
                match plan.original(b) {
                    Some(2) => turns[0] += 1,
                    Some(5) => turns[1] += 1,
                    _ => {}
                }
                let mut end = Vec::new();
                for n in &nodes[b as usize] {
                    let args: Vec<i64> = n
                        .args
                        .iter()
                        .map(|a| match *a {
                            Arg::V(v) => *values.get(&v).unwrap_or_else(|| panic!("value {v} is needed in block {b}, but not set")),
                            Arg::I32(k) => i64::from(k),
                            Arg::I64(k) => k,
                            Arg::F64(_) => unreachable!("no floats"),
                        })
                        .collect();
                    let results = match n.code {
                        Code::Move => args,
                        Code::GlobalGet(g) => vec![globals.get(&g).copied().unwrap_or(0)],
                        Code::GlobalSet(g) => {
                            globals.insert(g, args[0]);
                            vec![]
                        }
                        Code::Save => {
                            saved = args;
                            vec![]
                        }
                        Code::Restored => saved.clone(),
                        Code::End => {
                            end = args;
                            vec![]
                        }
                        Code::Num(code) => vec![match (code, &args[..]) {
                            (op::I32_ADD | op::I64_ADD, [a, b]) => a + b,
                            (op::I32_SUB, [a, b]) => a - b,
                            (op::I64_AND, [a, b]) => a & b,
                            (op::I32_SHR_U, [a, b]) => a >> b,
                            (op::I64_LT_S, [a, b]) => i64::from(a < b),
                            (op::I64_GE_S, [a, b]) => i64::from(a >= b),
                            (op::I64_LE_S, [a, b]) => i64::from(a <= b),
                            (op::I64_GT_S, [a, b]) => i64::from(a > b),
                            (op::I64_NE, [a, b]) => i64::from(a != b),
                            (op::I32_EQZ, [a]) => i64::from(*a == 0),
                            (op::I32_WRAP_I64, [a]) => i64::from(*a as i32),
                            _ => panic!("instruction {code:#x} is not expected"),
                        }],
                        _ => panic!("{n:?} is not expected"),
                    };
                    assert_eq!(n.dsts.len(), results.len());
                    values.extend(n.dsts.iter().copied().zip(results));
                }
                b = match &plan.ends[b as usize] {
                    End::Jump(t) => *t,
                    End::Branch(t, f) => {
                        if (end[0] != 0) != negate[b as usize] {
                            *t
                        } else {
                            *f
                        }
                    }
                    End::Table(all) => all[(end[0] as usize).min(all.len() - 1)],
                    End::Return => break end[0],
                    End::Stop => unreachable!("no exits"),
                };
            };
            match globals.get(&point) {
                None | Some(0) => return (result, left),
                Some(p) => left.push((*p, turns[*p as usize - 1])),
            }
        }
    }

    #[test]
    fn each_loop_is_left_soon_and_goes_on_where_it_was() {
        for (step, first, second) in [(1, 200_000, 500), (8, 90_000, 14), (1 << 33, 20_000, 0), (3, 0, 40_000), (1, 16 * 1024, 15)] {
            let (result, left) = run(&two_loops(step), &[first * step, second, -1]);
            assert_eq!(result, step * (first * (first - 1) / 2) + second * (second + 1) / 2);
            // The turns between two exits grow by a quarter, and in each loop anew. The loop
            // with the counter counts at the end of a turn, the other one at the start.
            let mut expected = Vec::new();
            for (number, mut turns, block, before) in [(1, first, i64::from(BLOCK), 0), (2, second, 1, 1)] {
                let mut amount = i64::from(START);
                while turns >= amount * block - before {
                    expected.push((number, amount * block - before));
                    turns -= amount * block - before;
                    amount += amount / 4 + 1;
                }
            }
            assert_eq!(left, expected);
        }
    }
}
