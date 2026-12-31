//! The body of a loop as one expression graph: branches become masks, values that meet are
//! chosen by them, and what moves by a constant in each turn is recognised.
//!
//! A [`Body`] says what one turn of the scalar loop does, in terms of values at the start of
//! the turn. Its nodes come after those they use. Equal nodes are one.

use super::quotient;
use crate::mir::{Addr, BinOp, Cc, Cfg, Class, Cond, ConvOp, Elem, FBinOp, FUnOp, Fun, Inst, Map, Op, Term, B, NONE, V};
use crate::range::{self, Range, Walk, ALL};

/// The number of a node.
pub(super) type N = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Node {
    /// A condition that always holds, or never.
    Mask(bool),
    /// A value that is the same in every turn.
    Inv(Op),
    /// Parameter `k` of the loop's header.
    Param(u32),
    Bin(BinOp, N, N),
    /// The divisor is neither 0 nor -1.
    Div {
        rem: bool,
        a: N,
        d: i64,
    },
    /// The same for any divisor but 0, which it may be in a turn that does not divide.
    Quot {
        rem: bool,
        a: N,
        d: N,
    },
    /// What access `k` reads.
    Load(u32),
    /// A condition: `cc` is `E` or `G` for integers, `FEq`, `FLt` or `FLe` for floats.
    Cmp(Cc, N, N),
    Not(N),
    And(N, N),
    Or(N, N),
    /// The second operand where the first, a condition, holds, else the third.
    Select(N, N, N),
    FBin(FBinOp, N, N),
    FUn(FUnOp, N),
    Conv(ConvOp, N),
}

pub(super) const TRUE: N = 0;
pub(super) const FALSE: N = 1;

/// A part of an address that is not a constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Sym {
    /// A value from outside the loop.
    Inv(V),
    /// A parameter of the header.
    Param(u32),
}

/// How long a division or a square root of floats keeps its unit busy, in instructions. That of
/// two lanes takes as long, that of four twice as long.
pub(super) const DIVISION: u32 = 5;

/// How long the scalar loop takes for a quotient of integers by what is no constant, in instructions. Processors have needed 6
/// to 20 cycles for one of small numbers.
pub(super) const QUOTIENT: u32 = 20;

/// The sum of `terms`, each times its factor, and `c`, wrapping.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Linear {
    /// In order, no factor is 0.
    pub(super) terms: Vec<(Sym, i64)>,
    pub(super) c: i64,
}

impl Linear {
    pub(super) fn add(&mut self, s: Sym, k: i64) {
        match self.terms.binary_search_by_key(&s, |t| t.0) {
            Ok(i) => {
                self.terms[i].1 = self.terms[i].1.wrapping_add(k);
                if self.terms[i].1 == 0 {
                    self.terms.remove(i);
                }
            }
            Err(_) if k == 0 => {}
            Err(i) => self.terms.insert(i, (s, k)),
        }
    }

    pub(super) fn params(&self) -> impl Iterator<Item = (u32, i64)> + '_ {
        self.terms.iter().filter_map(|t| if let Sym::Param(k) = t.0 { Some((k, t.1)) } else { None })
    }
}

/// A load or store in every turn, or under a condition.
#[derive(Clone, Debug)]
pub(super) struct Access {
    pub(super) store: bool,
    pub(super) elem: Elem,
    pub(super) at: Linear,
    /// The condition under which the scalar loop makes it.
    pub(super) when: N,
    /// What is stored.
    pub(super) val: N,
}

/// How a loop variable changes.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Update {
    /// By this much in every turn.
    Step(i64),
    Reduce(Reduce),
    /// Floats go into it one after the other, each step rounded, so that no other order will do.
    Chain(Chain),
    /// It becomes this: in the next turn it is what the node was in the one before. The node uses no
    /// variable but those that step.
    Last(N),
}

/// `x = ((x op of) op of) ..`, in each turn.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Chain {
    pub(super) links: Vec<Link>,
    /// Whether all of it is in binary32: the first value, what is put to it, and each result, which is rounded.
    pub(super) single: bool,
    /// That the first value is, has to be tested when the loop starts.
    pub(super) test: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Link {
    pub(super) op: FBinOp,
    pub(super) of: N,
    /// The result is rounded to binary32.
    pub(super) round: bool,
    /// Whether the scalar loop takes this step in every turn.
    pub(super) always: bool,
}

/// The most steps of a chain in one turn.
const MAX_LINKS: usize = 4;

/// `x = x op of`, or `x = wrap(x + of)`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Reduce {
    pub(super) op: ReduceOp,
    pub(super) of: N,
    /// The value is cut to its low bits after each step.
    pub(super) wrap: Option<Wrap>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Wrap {
    pub(super) bits: u8,
    pub(super) signed: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ReduceOp {
    Add,
    And,
    Or,
    Xor,
    Min,
    Max,
    FMin,
    FMax,
    /// No reduction: what the last turn made ([`Update::Last`]).
    Last,
    /// Floats in the order of the turns ([`Update::Chain`]).
    Chain,
}

impl ReduceOp {
    /// Whether the value is a float, which a kernel takes and gives as its bits.
    pub(super) fn float(self) -> bool {
        matches!(self, ReduceOp::FMin | ReduceOp::FMax | ReduceOp::Chain)
    }
}

/// The loop goes on while `x cc limit`, where `x` starts as `start` and changes by `step`.
/// `cc` is `L`, `Le`, `G`, `Ge` or `Ne`.
#[derive(Clone, Debug)]
pub(super) struct Count {
    pub(super) cc: Cc,
    pub(super) start: Linear,
    pub(super) step: i64,
    pub(super) limit: Op,
    /// Whether the limit is the first operand of the test in the header.
    pub(super) swapped: bool,
}

pub(super) struct Body {
    pub(super) nodes: Vec<Node>,
    pub(super) range: Vec<Range>,
    /// Whether the node is a float and always one that binary32 has, or a NaN.
    pub(super) single: Vec<bool>,
    /// In the order of the program.
    pub(super) accesses: Vec<Access>,
    /// For each parameter of the header.
    pub(super) updates: Vec<Update>,
    pub(super) count: Count,
    /// Where the second exits are taken; `FALSE` if there are none.
    pub(super) exit: N,
    /// Instructions of the loop that give the same in every turn. Their results have new names.
    pub(super) front: Vec<Inst>,
    /// The first of those, which are in front of the test of the counter: they are done even if
    /// there is no turn.
    pub(super) always: usize,
    /// Loads among those.
    pub(super) fixed: Vec<(Linear, Elem)>,
    /// What a turn costs, in instructions.
    pub(super) cost: u32,
    /// How many of these are divisions and roots of floats, and roundings to binary32.
    pub(super) divisions: u32,
    /// Divisions of integers by what is no constant.
    pub(super) quotients: u32,
    /// What one test in front of the loop has to say of a value from outside, as its interval here already does.
    pub(super) asked: Vec<(V, Range)>,
    /// Whether a node needs what is read behind a write of the same turn.
    pub(super) late: Vec<bool>,
    pub(super) roundings: u32,
    pub(super) nv: V,
    /// The new names that hold floats.
    pub(super) floats: Vec<V>,
}

/// The largest loop that is looked at.
const MAX_BLOCKS: usize = 32;
const MAX_NODES: usize = 400;

/// What is known about the integers of a function's loops: the interval of each value where it
/// is defined; and, in the second part, that of the parameters of loop headers where the
/// header's test holds. Behind the loop and in its first test they may be more.
pub(super) fn intervals(f: &Fun, cfg: &Cfg) -> (Vec<Range>, Map<V, Range>) {
    let mut at = vec![ALL; f.nv as usize];
    let mut tested = Map::default();
    let Some(mut w) = Walk::new(f, cfg, 0) else { return (at, tested) };
    let children = cfg.children(f.blocks.len());
    let mut path: Vec<(B, usize, usize)> = vec![(0, 0, 0)];
    while let Some(&mut (b, ref mut child, ref mut mark)) = path.last_mut() {
        if *child == 0 {
            *mark = w.open(b);
            for p in &f.blocks[b as usize].params {
                at[*p as usize] = w.at(Op::V(*p));
            }
            // The loop goes on only from here, and the header's test holds.
            if let [h] = cfg.preds[b as usize] {
                let l = cfg.loop_of[b as usize];
                if l != NONE && cfg.loops[l as usize].header == h {
                    for p in &f.blocks[h as usize].params {
                        tested.insert(*p, w.at(Op::V(*p)));
                    }
                }
            }
            for i in &f.blocks[b as usize].insts {
                w.step(i);
                if let Some(d) = i.dst() {
                    at[d as usize] = w.at(Op::V(d));
                }
            }
        }
        match children[b as usize].get(*child) {
            Some(&c) => {
                *child += 1;
                path.push((c, 0, 0));
            }
            None => {
                w.close(*mark);
                path.pop();
            }
        }
    }
    (at, tested)
}

/// Reads the loop `l`, or `None` if it is not one of those that qualify.
pub(super) fn read(f: &Fun, cfg: &Cfg, l: u32, at: &[Range], tested: &Map<V, Range>, defs: &dyn Fn(V) -> Option<Inst>) -> Option<Body> {
    let lp = &cfg.loops[l as usize];
    if lp.blocks.len() > MAX_BLOCKS {
        return None;
    }
    let mut r = Reader {
        f,
        header: lp.header,
        at,
        defs,
        nodes: vec![Node::Mask(true), Node::Mask(false)],
        range: vec![ALL, ALL],
        numbers: Map::default(),
        value: Map::default(),
        accesses: Vec::new(),
        exit: FALSE,
        front: Vec::new(),
        always: 0,
        fixed: Vec::new(),
        cost: 0,
        divisions: 0,
        quotients: 0,
        asked: Vec::new(),
        roundings: 0,
        nv: f.nv,
        floats: Vec::new(),
    };
    r.numbers.insert(Node::Mask(true), TRUE);
    r.numbers.insert(Node::Mask(false), FALSE);
    let inside = |b: B| cfg.in_loop(b, l);
    let header = &f.blocks[lp.header as usize];
    for (k, p) in header.params.iter().enumerate() {
        let n = r.node(Node::Param(k as u32), tested.get(p).copied().unwrap_or(at[*p as usize]));
        r.value.insert(*p, n);
    }
    // For each block, the edges into it: when they are taken, and with which values.
    let mut incoming: Map<B, Vec<(N, Vec<N>)>> = Map::default();
    let mut test = None;
    for &b in &lp.blocks {
        let block = &f.blocks[b as usize];
        let when = if b == lp.header {
            TRUE
        } else {
            let edges = incoming.remove(&b)?;
            let when = r.any(&edges);
            let args = r.meet(when, &edges)?;
            for (p, n) in block.params.iter().zip(args) {
                r.value.insert(*p, n);
            }
            when
        };
        for i in &block.insts {
            r.inst(i, when)?;
        }
        if b == lp.header {
            r.always = r.front.len();
        }
        let mut pass = |r: &mut Reader, to: B, args: &[Op], when: N| {
            let args = args.iter().map(|a| r.op(*a)).collect();
            incoming.entry(to).or_default().push((when, args));
        };
        match &block.term {
            Term::Jmp(e) => pass(&mut r, e.to, &e.args, when),
            Term::Br { cond, t, f: e } => {
                r.cost += 1;
                let (t_in, e_in) = (inside(t.to), inside(e.to));
                if b == lp.header {
                    if t_in == e_in {
                        return None;
                    }
                    test = Some(if t_in { *cond } else { cond.negate() });
                    let on = if t_in { t } else { e };
                    pass(&mut r, on.to, &on.args, TRUE);
                    continue;
                }
                let c = r.cond(*cond)?;
                let not = r.not(c);
                match (t_in, e_in) {
                    (true, true) => {
                        let (x, y) = (r.and(when, c), r.and(when, not));
                        pass(&mut r, t.to, &t.args, x);
                        pass(&mut r, e.to, &e.args, y);
                    }
                    // What comes behind an exit happens only if no turn of the group takes it.
                    (true, false) => {
                        let out = r.and(when, not);
                        r.leave(out);
                        pass(&mut r, t.to, &t.args, when);
                    }
                    (false, true) => {
                        let out = r.and(when, c);
                        r.leave(out);
                        pass(&mut r, e.to, &e.args, when);
                    }
                    (false, false) => return None,
                }
            }
            _ => return None,
        }
        if r.nodes.len() > MAX_NODES {
            return None;
        }
    }
    let edges = incoming.remove(&lp.header)?;
    let next = r.meet(TRUE, &edges)?;
    // A store under a condition becomes a load, a choice and a store. The other thread that may
    // own the place would lose what it writes, unless this one uses the place in any case.
    for k in 0..r.accesses.len() {
        if r.accesses[k].store && r.accesses[k].when != TRUE {
            let same = |a: &Access| (a.elem, &a.at) == (r.accesses[k].elem, &r.accesses[k].at);
            let when: Vec<N> = r.accesses.iter().filter(|a| same(a)).map(|a| a.when).collect();
            if when.into_iter().fold(FALSE, |all, w| r.or(all, w)) != TRUE {
                return None;
            }
        }
    }
    let test = test?;
    let updates = r.updates(&next, &|k| starts_single(f, cfg, l, k as usize, defs))?;
    let count = r.count(test, &updates)?;
    // What the last turn made is known to all lanes but the first if nothing else of a turn before
    // is in it, and if it is read before anything is written.
    let stepping = |k: u32| matches!(updates[k as usize], Update::Step(_));
    let old = r.depends(|k| !stepping(k));
    let first = r.accesses.iter().position(|a| a.store).unwrap_or(r.accesses.len()) as u32;
    // Each use of a value has joined what was known of it before.
    for (v, asked) in &r.asked {
        if let Some(n) = r.numbers.get(&Node::Inv(Op::V(*v))) {
            r.range[*n as usize] = meet(r.range[*n as usize], *asked);
        }
    }
    let late = r.reads(|a| a >= first);
    if updates.iter().any(|u| matches!(u, Update::Last(n) if old[*n as usize] || late[*n as usize])) {
        return None;
    }
    // The vector loop finds out whether it goes on before any turn of the group writes. What the scalar loop writes in the
    // turns up to an exit it still writes itself. But an exit may not need what is read behind a write.
    if late[r.exit as usize] {
        return None;
    }
    let last = |k: u32| matches!(updates[k as usize], Update::Last(_));
    if r.accesses.iter().any(|a| a.at.params().any(|(k, _)| last(k))) {
        return None;
    }
    // Reductions are seen nowhere else.
    let reduced: Vec<bool> = updates.iter().map(|u| matches!(u, Update::Reduce(_) | Update::Chain(_))).collect();
    let depends = r.depends(|k| reduced[k as usize]);
    let mut roots = vec![r.exit];
    for a in &r.accesses {
        roots.extend([a.when, a.val]);
        if a.at.params().any(|(k, _)| reduced[k as usize]) {
            return None;
        }
    }
    for u in &updates {
        match u {
            Update::Reduce(r) => roots.push(r.of),
            Update::Chain(c) => roots.extend(c.links.iter().map(|l| l.of)),
            _ => {}
        }
    }
    if roots.iter().any(|n| depends[*n as usize]) || count.start.params().any(|(k, _)| reduced[k as usize]) {
        return None;
    }
    Some(Body {
        single: r.singles(),
        nodes: r.nodes,
        range: r.range,
        accesses: r.accesses,
        updates,
        count,
        exit: r.exit,
        front: r.front,
        always: r.always,
        fixed: r.fixed,
        cost: r.cost,
        divisions: r.divisions,
        quotients: r.quotients,
        asked: r.asked,
        late,
        roundings: r.roundings,
        nv: r.nv,
        floats: r.floats,
    })
}

struct Reader<'a> {
    f: &'a Fun,
    header: B,
    at: &'a [Range],
    defs: &'a dyn Fn(V) -> Option<Inst>,
    nodes: Vec<Node>,
    range: Vec<Range>,
    numbers: Map<Node, N>,
    /// The node of each value defined in the loop.
    value: Map<V, N>,
    accesses: Vec<Access>,
    exit: N,
    front: Vec<Inst>,
    always: usize,
    fixed: Vec<(Linear, Elem)>,
    cost: u32,
    divisions: u32,
    quotients: u32,
    asked: Vec<(V, Range)>,
    roundings: u32,
    nv: V,
    floats: Vec<V>,
}

/// Whether parameter `k` of the header of loop `l` is a number of binary32 each time the loop is entered.
fn starts_single(f: &Fun, cfg: &Cfg, l: u32, k: usize, defs: &dyn Fn(V) -> Option<Inst>) -> bool {
    let into = |b: B, k: usize, but: Option<u32>| -> Vec<Op> {
        let from = cfg.preds[b as usize].iter().filter(|p| but.is_none_or(|l| !cfg.in_loop(**p, l)));
        from.flat_map(|p| f.blocks[*p as usize].term.edges()).filter(|e| e.to == b).map(|e| e.args[k]).collect()
    };
    let mut work = into(cfg.loops[l as usize].header, k, Some(l));
    // What a parameter gets from itself is what it had, so each is looked at once.
    let mut seen = Vec::new();
    while let Some(o) = work.pop() {
        let v = match o {
            Op::F(bits) if is_single(bits) => continue,
            Op::V(v) => v,
            _ => return false,
        };
        if seen.contains(&v) {
            continue;
        }
        seen.push(v);
        match defs(v) {
            Some(Inst::FUn { op: FUnOp::Narrow, .. } | Inst::LoadAs { elem: Elem::F32, .. }) => {}
            Some(_) => return false,
            None => {
                let at = f.blocks.iter().enumerate().find_map(|(b, x)| Some((b as B, x.params.iter().position(|p| *p == v)?)));
                let Some((b, k)) = at.filter(|_| seen.len() < 8) else { return false };
                let more = into(b, k, None);
                if more.is_empty() {
                    return false;
                }
                work.extend(more);
            }
        }
    }
    true
}

/// Whether binary32 has this number, or it is a NaN.
fn is_single(bits: u64) -> bool {
    let x = f64::from_bits(bits);
    x.is_nan() || f64::from(x as f32).to_bits() == bits
}

/// The part of `a` that is in `b`, too. If there is none, any interval is right.
fn meet(a: Range, b: Range) -> Range {
    let r = Range { lo: a.lo.max(b.lo), hi: a.hi.min(b.hi) };
    if r.lo <= r.hi {
        r
    } else {
        a
    }
}

fn join(a: Range, b: Range) -> Range {
    Range { lo: a.lo.min(b.lo), hi: a.hi.max(b.hi) }
}

impl Reader<'_> {
    /// The node `n`, of which `r` is known where it is needed. An interval may hold on one
    /// side of a branch only; a node that both sides use has one that is right for both.
    fn node(&mut self, n: Node, r: Range) -> N {
        if let Some(k) = self.numbers.get(&n) {
            let old = &mut self.range[*k as usize];
            *old = join(*old, r);
            return *k;
        }
        self.nodes.push(n);
        self.range.push(r);
        let k = self.nodes.len() as N - 1;
        self.numbers.insert(n, k);
        k
    }

    /// Whether `n` is a float that binary32 has, where `known` says so of the nodes before it.
    fn single(&self, n: Node, known: &[bool]) -> bool {
        let is = |n: N| known[n as usize];
        match n {
            Node::Inv(Op::F(bits)) => is_single(bits),
            Node::Inv(Op::V(v)) => {
                let here = |i: &Inst| if i.dst() == Some(v) { Some(i.clone()) } else { None };
                let def = self.front.iter().find_map(here).or_else(|| (self.defs)(v));
                matches!(def, Some(Inst::FUn { op: FUnOp::Narrow, .. } | Inst::LoadAs { elem: Elem::F32, .. }))
            }
            Node::Load(a) => self.accesses[a as usize].elem == Elem::F32,
            Node::FUn(FUnOp::Narrow, _) => true,
            // The whole numbers near a number of binary32 are such numbers, too.
            Node::FUn(FUnOp::Sqrt, _) => false,
            Node::FUn(_, x) => is(x),
            Node::FBin(FBinOp::Min | FBinOp::Max, a, b) | Node::Select(_, a, b) => is(a) && is(b),
            Node::Conv(ConvOp::FromInt, x) => {
                let r = self.r(x);
                -(1 << 24) <= r.lo && r.hi <= 1 << 24
            }
            _ => false,
        }
    }

    fn get(&self, n: N) -> Node {
        self.nodes[n as usize]
    }

    fn r(&self, n: N) -> Range {
        self.range[n as usize]
    }

    fn inv(&mut self, o: Op) -> N {
        let r = match o {
            Op::I(k) => Range { lo: k, hi: k },
            Op::V(v) => self.at.get(v as usize).copied().unwrap_or(ALL),
            Op::F(_) => ALL,
        };
        self.node(Node::Inv(o), r)
    }

    fn op(&mut self, o: Op) -> N {
        if let Op::V(v) = o {
            if let Some(n) = self.value.get(&v) {
                return *n;
            }
        }
        self.inv(o)
    }

    /// The operand outside the loop that `o` is, if it is one.
    fn outside(&mut self, o: Op) -> Option<Op> {
        let n = self.op(o);
        if let Node::Inv(x) = self.get(n) {
            Some(x)
        } else {
            None
        }
    }

    fn not(&mut self, m: N) -> N {
        match self.get(m) {
            Node::Mask(b) => N::from(b),
            Node::Not(x) => x,
            // Two of the three inversions go away.
            Node::And(a, b) => match (self.get(a), self.get(b)) {
                (Node::Not(x), Node::Not(y)) => self.or(x, y),
                _ => self.node(Node::Not(m), ALL),
            },
            _ => self.node(Node::Not(m), ALL),
        }
    }

    fn opposite(&self, a: N, b: N) -> bool {
        self.get(a) == Node::Not(b) || self.get(b) == Node::Not(a)
    }

    fn and(&mut self, a: N, b: N) -> N {
        match (a, b) {
            (TRUE, x) | (x, TRUE) => x,
            (FALSE, _) | (_, FALSE) => FALSE,
            _ if a == b => a,
            _ if self.opposite(a, b) => FALSE,
            _ => self.node(Node::And(a, b), ALL),
        }
    }

    fn or(&mut self, a: N, b: N) -> N {
        match (a, b) {
            (FALSE, x) | (x, FALSE) => x,
            (TRUE, _) | (_, TRUE) => TRUE,
            _ if a == b => a,
            _ if self.opposite(a, b) => TRUE,
            _ => {
                if let (Node::And(p, x), Node::And(q, y)) = (self.get(a), self.get(b)) {
                    if p == q {
                        let both = self.or(x, y);
                        return self.and(p, both);
                    }
                }
                // `x | (!x & y)` is `x | y`
                for (x, y) in [(a, b), (b, a)] {
                    if let Node::And(p, q) = self.get(y) {
                        if self.opposite(p, x) {
                            return self.or(x, q);
                        }
                        if p == x {
                            return x;
                        }
                    }
                }
                self.node(Node::Or(a.min(b), a.max(b)), ALL)
            }
        }
    }

    /// When any of `edges` is taken.
    fn any(&mut self, edges: &[(N, Vec<N>)]) -> N {
        let mut when: Vec<N> = edges.iter().map(|e| e.0).collect();
        // The sides of the innermost branch meet first.
        while let Some(last) = when.pop() {
            let Some(at) = when.len().checked_sub(1) else { return last };
            let i = (0..=at).rev().find(|i| {
                let (Node::And(p, x), Node::And(q, y)) = (self.get(when[*i]), self.get(last)) else { return self.opposite(when[*i], last) };
                p == q && self.opposite(x, y)
            });
            let i = i.unwrap_or(at);
            when[i] = self.or(when[i], last);
        }
        FALSE
    }

    /// The values that come in on `edges`, one of which is taken if `when` holds.
    fn meet(&mut self, when: N, edges: &[(N, Vec<N>)]) -> Option<Vec<N>> {
        let (last, others) = edges.split_last()?;
        let mut vals = last.1.clone();
        for (mask, args) in others.iter().rev() {
            // What `when` implies anyway need not be tested.
            let mut mask = *mask;
            while let Node::And(p, x) = self.get(mask) {
                if p != when && !self.implies(when, p) {
                    break;
                }
                mask = x;
            }
            for (v, a) in vals.iter_mut().zip(args) {
                *v = self.select(mask, *a, *v, ALL);
            }
        }
        Some(vals)
    }

    /// Whether `b` is one of the conditions that make up `a`.
    fn implies(&self, a: N, b: N) -> bool {
        // Conditions have parts in common, so each is looked at once.
        let (mut found, mut k) = (vec![a], 0);
        while let Some(&n) = found.get(k).filter(|n| b != TRUE && **n != b) {
            if let Node::And(p, q) = self.get(n) {
                [p, q].into_iter().for_each(|n| {
                    if !found.contains(&n) {
                        found.push(n)
                    }
                });
            }
            k += 1;
        }
        k < found.len()
    }

    fn select(&mut self, m: N, t: N, f: N, r: Range) -> N {
        match self.get(m) {
            _ if t == f => t,
            Node::Mask(b) => {
                if b {
                    t
                } else {
                    f
                }
            }
            Node::Not(x) => self.select(x, f, t, r),
            _ => {
                if let Some(both) = self.chosen(m, t, f) {
                    let (one, zero) = (self.inv(Op::I(1)), self.inv(Op::I(0)));
                    return self.select(both, one, zero, r);
                }
                self.cost += 1;
                let (a, b) = (self.r(t), self.r(f));
                self.node(Node::Select(m, t, f), meet(join(a, b), r))
            }
        }
    }

    /// The condition that the choice between `t` and `f` is, where one of these is a condition as a number and the other 0 or 1.
    fn chosen(&mut self, m: N, t: N, f: N) -> Option<N> {
        match (self.condition(t)?, self.condition(f)?) {
            (TRUE | FALSE, TRUE | FALSE) => None,
            (x, FALSE) => Some(self.and(m, x)),
            (x, TRUE) => {
                let not = self.not(m);
                Some(self.or(not, x))
            }
            (FALSE, x) => {
                let not = self.not(m);
                Some(self.and(not, x))
            }
            (TRUE, x) => Some(self.or(m, x)),
            _ => None,
        }
    }

    fn cond(&mut self, c: Cond) -> Option<N> {
        if let Some(b) = c.known() {
            return Some(if b { TRUE } else { FALSE });
        }
        let (mut a, mut b) = (self.op(c.a), self.op(c.b));
        if c.test {
            a = self.bin(BinOp::And, a, b, ALL);
            b = self.inv(Op::I(0));
        }
        match c.cc {
            Cc::UL => self.between(a, b),
            Cc::UGe => {
                let m = self.between(a, b)?;
                Some(self.not(m))
            }
            Cc::ULe | Cc::UG => None,
            cc => Some(self.compare(cc, a, b)),
        }
    }

    /// `a < b` without sign, for a constant `b`. `ranges` in `mopt.rs` makes it of the test
    /// whether a number lies between two others, and here it is that again: the number may fit
    /// in fewer bits than its distance from the lower one.
    fn between(&mut self, a: N, b: N) -> Option<N> {
        let Node::Inv(Op::I(width @ 0..)) = self.get(b) else { return None };
        let (mut x, mut from, mut to) = (a, 0, width);
        if let Node::Bin(BinOp::Add, y, k) = self.get(a) {
            if let Node::Inv(Op::I(k)) = self.get(k) {
                // `y + k` wraps round, so this holds for every `y`, if `to` does not.
                if let Some((lo, hi)) = k.checked_neg().and_then(|lo| Some((lo, lo.checked_add(width)?))) {
                    (x, from, to) = (y, lo, hi);
                }
            }
        }
        let (from, to) = (self.inv(Op::I(from)), self.inv(Op::I(to)));
        let (p, q) = (self.compare(Cc::Ge, x, from), self.compare(Cc::L, x, to));
        Some(self.and(p, q))
    }

    fn compare(&mut self, cc: Cc, a: N, b: N) -> N {
        let (cc, a, b, not) = match cc {
            Cc::E => (Cc::E, a.min(b), a.max(b), false),
            Cc::Ne => (Cc::E, a.min(b), a.max(b), true),
            Cc::G => (Cc::G, a, b, false),
            Cc::Le => (Cc::G, a, b, true),
            Cc::L => (Cc::G, b, a, false),
            Cc::Ge => (Cc::G, b, a, true),
            Cc::FEq => (Cc::FEq, a, b, false),
            Cc::FNe => (Cc::FEq, a, b, true),
            Cc::FLt => (Cc::FLt, a, b, false),
            Cc::FNlt => (Cc::FLt, a, b, true),
            Cc::FLe => (Cc::FLe, a, b, false),
            Cc::FNle => (Cc::FLe, a, b, true),
            Cc::UL | Cc::UGe | Cc::ULe | Cc::UG => unreachable!("not compared without sign, see `cond`"),
        };
        // A condition as a number, compared with 0 or 1.
        if let (Cc::E, Some(p), Some(q)) = (cc, self.condition(a), self.condition(b)) {
            let m = match (p, q) {
                (x, TRUE) | (TRUE, x) => Some(x),
                (x, FALSE) | (FALSE, x) => Some(self.not(x)),
                _ => None,
            };
            if let Some(m) = m {
                return if not { self.not(m) } else { m };
            }
        }
        let (x, y) = (self.r(a), self.r(b));
        let known = match cc {
            Cc::E if x.hi < y.lo || y.hi < x.lo => Some(false),
            Cc::G if x.lo > y.hi => Some(true),
            Cc::G if x.hi <= y.lo => Some(false),
            _ => None,
        };
        let m = match known {
            // Only where the intervals hold: elsewhere the outcome is not used.
            Some(b) => {
                if b {
                    TRUE
                } else {
                    FALSE
                }
            }
            None => self.node(Node::Cmp(cc, a, b), ALL),
        };
        if not {
            self.not(m)
        } else {
            m
        }
    }

    fn bin(&mut self, op: BinOp, a: N, b: N, r: Range) -> N {
        let r = meet(range::bin(op, self.r(a), self.r(b)), r);
        // A mask of ones that changes nothing.
        if let (BinOp::And, Node::Inv(Op::I(k))) = (op, self.get(b)) {
            let x = self.r(a);
            if k >= 0 && (k as u64 + 1).is_power_of_two() && x.lo >= 0 && x.hi <= k {
                return a;
            }
        }
        // Conditions that are put together as numbers stay conditions.
        if let (BinOp::And | BinOp::Or | BinOp::Xor, Some(x), Some(y)) = (op, self.condition(a), self.condition(b)) {
            let m = match (op, x, y) {
                (BinOp::And, ..) => Some(self.and(x, y)),
                (BinOp::Or, ..) => Some(self.or(x, y)),
                (_, x, TRUE) | (_, TRUE, x) => Some(self.not(x)),
                (_, x, FALSE) | (_, FALSE, x) => Some(x),
                _ => None,
            };
            if let Some(m) = m {
                let (one, zero, cost) = (self.inv(Op::I(1)), self.inv(Op::I(0)), self.cost);
                let n = self.select(m, one, zero, r);
                // The scalar loop does no more than this one operation.
                self.cost = cost;
                return n;
            }
        }
        self.node(Node::Bin(op, a, b), r)
    }

    /// The condition of which `n` is 1 where it holds and else 0.
    fn condition(&mut self, n: N) -> Option<N> {
        let int = |n: N| if let Node::Inv(Op::I(k)) = self.get(n) { Some(k) } else { None };
        match self.get(n) {
            Node::Inv(Op::I(0)) => Some(FALSE),
            Node::Inv(Op::I(1)) => Some(TRUE),
            Node::Select(m, t, f) => match (int(t), int(f)) {
                (Some(1), Some(0)) => Some(m),
                (Some(0), Some(1)) => Some(self.not(m)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Takes a second exit when `out` holds.
    fn leave(&mut self, out: N) {
        self.exit = self.or(self.exit, out);
    }

    fn inst(&mut self, i: &Inst, when: N) -> Option<()> {
        // The same in every turn: computed once in front of the loop.
        let mut fixed = i.pure() || matches!(i, Inst::Load { .. } | Inst::LoadAs { .. }) && when == TRUE && self.exit == FALSE;
        i.operands(|o, _, _| {
            if let Op::V(v) = o {
                fixed &= self.value.get(&v).is_none_or(|n| matches!(self.nodes[*n as usize], Node::Inv(_)));
            }
        });
        let r = i.dst().map_or(ALL, |d| self.at[d as usize]);
        if let (true, Some(d)) = (fixed, i.dst()) {
            if let Some((a, elem)) = i.access() {
                let at = self.address(a)?;
                self.fixed.push((at, elem));
            }
            let mut copy = i.clone();
            copy.ops_mut(|o| *o = self.outside(*o).expect("tested"));
            let new = match copy {
                Inst::Copy { src, .. } => src,
                Inst::Const { val, .. } => Op::I(val),
                Inst::FConst { bits, .. } => Op::F(bits),
                _ => {
                    copy.defs_mut(|x| *x = self.nv);
                    if self.f.class(d) == Class::Float {
                        self.floats.push(self.nv);
                    }
                    self.nv += 1;
                    self.front.push(copy);
                    Op::V(self.nv - 1)
                }
            };
            let n = self.node(Node::Inv(new), if matches!(new, Op::I(_)) { ALL } else { r });
            if let Op::I(k) = new {
                self.range[n as usize] = Range { lo: k, hi: k };
            }
            self.value.insert(d, n);
            return Some(());
        }
        self.cost += match i {
            Inst::FBin { op: FBinOp::Div, .. } | Inst::FUn { op: FUnOp::Sqrt, .. } => {
                self.divisions += 1;
                DIVISION
            }
            _ => 1,
        };
        self.roundings += u32::from(matches!(i, Inst::FUn { op: FUnOp::Narrow, .. }));
        let (d, n) = match i {
            // Made after these passes; refused if it were not.
            Inst::Bin { op: BinOp::Rotl | BinOp::Rotl32, .. } => return None,
            Inst::Bin { op, dst, a, b } => {
                let (mut a, mut b) = (self.op(*a), self.op(*b));
                if op.commutes() && matches!(self.get(a), Node::Inv(Op::I(_))) {
                    std::mem::swap(&mut a, &mut b);
                }
                (*dst, self.bin(*op, a, b, r))
            }
            Inst::Div { rem, dst, a, b } => {
                let (a, d) = (self.op(*a), self.op(*b));
                let by = if let Node::Inv(Op::I(k)) = self.get(d) { Some(k) } else { None };
                let x = self.r(a);
                match by {
                    Some(0 | -1) => return None,
                    Some(k) if k > 1 && x.lo >= 0 && x.hi <= u32::MAX.into() => {
                        self.cost += 6;
                        (*dst, self.node(Node::Div { rem: *rem, a, d: k }, r))
                    }
                    Some(k) if k.unsigned_abs() > quotient::MOST as u64 => return None,
                    _ => {
                        if let Some((first, r)) = quotient::asked(x, self.r(d)) {
                            let n = if first { a } else { d };
                            if let Node::Inv(Op::V(v)) = self.get(n) {
                                self.asked.push((v, r));
                                self.range[n as usize] = r;
                            }
                        }
                        let x = self.r(a);
                        self.cost += if by.is_some() { 6 } else { QUOTIENT };
                        self.quotients += u32::from(by.is_none());
                        let r = meet(r, quotient::result(x, self.r(d)));
                        (*dst, self.node(Node::Quot { rem: *rem, a, d }, r))
                    }
                }
            }
            Inst::Lea { dst, addr } => {
                let sum = self.address(addr)?;
                (*dst, self.sum(&sum)?)
            }
            Inst::Set { dst, cond } => {
                let c = self.cond(*cond)?;
                let (one, zero) = (self.inv(Op::I(1)), self.inv(Op::I(0)));
                (*dst, self.select(c, one, zero, ALL))
            }
            Inst::Select { dst, cond, t, f } => {
                let c = self.cond(*cond)?;
                let (t, f) = (self.op(*t), self.op(*f));
                (*dst, self.select(c, t, f, r))
            }
            Inst::Copy { dst, src } => (*dst, self.op(*src)),
            Inst::Const { dst, val } => (*dst, self.inv(Op::I(*val))),
            Inst::FConst { dst, bits } => (*dst, self.inv(Op::F(*bits))),
            Inst::FBin { op, dst, a, b } => {
                let (a, b) = (self.op(*a), self.op(*b));
                (*dst, self.node(Node::FBin(*op, a, b), ALL))
            }
            Inst::FUn { op, dst, a } => {
                let a = self.op(*a);
                (*dst, self.node(Node::FUn(*op, a), ALL))
            }
            Inst::Conv { op, dst, a } => {
                let a = self.op(*a);
                (*dst, self.node(Node::Conv(*op, a), ALL))
            }
            Inst::Load { dst, .. } | Inst::LoadAs { dst, .. } => {
                let (addr, elem) = i.access()?;
                let at = self.address(addr)?;
                self.accesses.push(Access { store: false, elem, at, when, val: TRUE });
                let (lo, hi) = elem.range();
                (*dst, self.node(Node::Load(self.accesses.len() as u32 - 1), Range { lo, hi }))
            }
            Inst::Store { val, .. } | Inst::StoreAs { val, .. } => {
                let (addr, elem) = i.access()?;
                let at = self.address(addr)?;
                let val = self.op(*val);
                self.accesses.push(Access { store: true, elem, at, when, val });
                return Some(());
            }
            _ => return None,
        };
        self.value.insert(d, n);
        Some(())
    }

    /// The nodes that make up `l`.
    fn sum(&mut self, l: &Linear) -> Option<N> {
        let mut acc = self.inv(Op::I(l.c));
        for (s, k) in &l.terms {
            let x = match s {
                Sym::Inv(v) => self.inv(Op::V(*v)),
                Sym::Param(k) => self.numbers.get(&Node::Param(*k)).copied()?,
            };
            let k = self.inv(Op::I(*k));
            let x = if self.get(k) == Node::Inv(Op::I(1)) { x } else { self.bin(BinOp::Mul, x, k, ALL) };
            acc = if self.get(acc) == Node::Inv(Op::I(0)) { x } else { self.bin(BinOp::Add, x, acc, ALL) };
        }
        Some(acc)
    }

    fn address(&mut self, a: &Addr) -> Option<Linear> {
        let mut l = Linear { terms: Vec::new(), c: a.disp };
        let (base, index) = (self.op(a.base), self.op(a.index));
        self.linear(base, 1, &mut l, 12)?;
        self.linear(index, 1i64.wrapping_shl(u32::from(a.shift)), &mut l, 12)?;
        Some(l)
    }

    /// Adds `k * n` to `l`.
    fn linear(&self, n: N, k: i64, l: &mut Linear, fuel: u32) -> Option<()> {
        let fuel = fuel.checked_sub(1)?;
        match self.get(n) {
            Node::Inv(Op::I(c)) => l.c = l.c.wrapping_add(c.wrapping_mul(k)),
            Node::Inv(Op::V(v)) => add_value(v, k, l, &self.front, self.defs, fuel),
            Node::Param(p) => l.add(Sym::Param(p), k),
            Node::Bin(BinOp::Add, a, b) => {
                self.linear(a, k, l, fuel)?;
                self.linear(b, k, l, fuel)?;
            }
            Node::Bin(BinOp::Sub, a, b) => {
                self.linear(a, k, l, fuel)?;
                self.linear(b, k.wrapping_neg(), l, fuel)?;
            }
            Node::Bin(BinOp::Mul, a, b) => {
                let Node::Inv(Op::I(m)) = self.get(b) else { return None };
                self.linear(a, k.wrapping_mul(m), l, fuel)?;
            }
            Node::Bin(BinOp::Shl, a, b) => {
                let Node::Inv(Op::I(s)) = self.get(b) else { return None };
                self.linear(a, k.wrapping_shl(s as u32), l, fuel)?;
            }
            _ => return None,
        }
        Some(())
    }

    /// Which nodes depend on a parameter that `f` picks.
    fn depends(&self, f: impl Fn(u32) -> bool) -> Vec<bool> {
        self.made_of(|n| matches!(n, Node::Param(p) if f(*p)))
    }

    /// Which depend on what one of the accesses reads that `f` picks.
    fn reads(&self, f: impl Fn(u32) -> bool) -> Vec<bool> {
        self.made_of(|n| matches!(n, Node::Load(a) if f(*a)))
    }

    /// Which are nodes that `f` picks, or depend on one.
    fn made_of(&self, f: impl Fn(&Node) -> bool) -> Vec<bool> {
        let mut out = vec![false; self.nodes.len()];
        for (k, n) in self.nodes.iter().enumerate() {
            out[k] = match n {
                _ if f(n) => true,
                _ => {
                    let mut any = false;
                    children(n, |c| any |= out[c as usize]);
                    any
                }
            };
        }
        out
    }

    fn updates(&mut self, next: &[N], single: &dyn Fn(u32) -> bool) -> Option<Vec<Update>> {
        next.iter()
            .enumerate()
            .map(|(k, &n)| {
                let k = k as u32;
                let mut l = Linear::default();
                if self.linear(n, 1, &mut l, 12).is_some() && l.terms == [(Sym::Param(k), 1)] {
                    return Some(Update::Step(l.c));
                }
                let last = |r: &Self| {
                    let p = r.numbers[&Node::Param(k)];
                    let int = r.f.class(r.f.blocks[r.header as usize].params[k as usize]) == Class::Int;
                    (int && !r.depends(|p| p == k)[n as usize] && !matches!(r.get(n), Node::Mask(_)) && p != n).then_some(Update::Last(n))
                };
                let reduced = self.reduction(k, n).map(Update::Reduce);
                reduced.or_else(|| self.chain(k, n, single).map(Update::Chain)).or_else(|| last(self))
            })
            .collect()
    }

    /// `n` as a reduction of parameter `k`.
    fn reduction(&mut self, k: u32, n: N) -> Option<Reduce> {
        let depends = self.depends(|p| p == k);
        // A sum that is cut to 32 or fewer bits, signed or unsigned, in every turn. What is cut may
        // also be a choice between sums. If it is no sum, then the mask is a part like others:
        // `x & 255` may be an `and` of the variable itself.
        let cut = match self.get(n) {
            Node::Bin(BinOp::ShrS, a, s) => match (self.get(a), self.get(s)) {
                (Node::Bin(BinOp::Shl, x, t), Node::Inv(Op::I(bits @ (32 | 48 | 56)))) if s == t => {
                    Some((x, Wrap { bits: 64 - bits as u8, signed: true }))
                }
                _ => None,
            },
            Node::Bin(BinOp::And, x, m) => match self.get(m) {
                Node::Inv(Op::I(m @ (0xFF | 0xFFFF | 0xFFFF_FFFF))) => Some((x, Wrap { bits: m.count_ones() as u8, signed: false })),
                _ => None,
            },
            _ => None,
        };
        let sum = cut.and_then(|(x, wrap)| {
            let (mut op, mut parts) = (None, Vec::new());
            self.reduce(k, x, TRUE, &depends, &mut op, &mut parts, 24)?;
            (op == Some(ReduceOp::Add)).then_some((ReduceOp::Add, parts, Some(wrap)))
        });
        let (op, parts, wrap) = match sum {
            Some(sum) => sum,
            None => {
                let (mut op, mut parts) = (None, Vec::new());
                self.reduce(k, n, TRUE, &depends, &mut op, &mut parts, 24)?;
                (op?, parts, None)
            }
        };
        let (first, rest) = parts.split_first()?;
        let mut of = *first;
        for p in rest {
            of = match op {
                ReduceOp::Add => self.bin(BinOp::Add, of, *p, ALL),
                ReduceOp::And => self.bin(BinOp::And, of, *p, ALL),
                ReduceOp::Or => self.bin(BinOp::Or, of, *p, ALL),
                ReduceOp::Xor => self.bin(BinOp::Xor, of, *p, ALL),
                ReduceOp::Min | ReduceOp::Max => {
                    let more = self.node(Node::Cmp(Cc::G, of, *p), ALL);
                    if op == ReduceOp::Max {
                        self.select(more, of, *p, ALL)
                    } else {
                        self.select(more, *p, of, ALL)
                    }
                }
                ReduceOp::FMin => self.node(Node::FBin(FBinOp::Min, of, *p), ALL),
                ReduceOp::FMax => self.node(Node::FBin(FBinOp::Max, of, *p), ALL),
                ReduceOp::Last | ReduceOp::Chain => return None,
            };
        }
        Some(Reduce { op, of, wrap })
    }

    /// Collects in `parts` what `n` combines with parameter `k`, where `when` holds.
    #[allow(clippy::too_many_arguments)]
    fn reduce(&mut self, k: u32, n: N, when: N, depends: &[bool], op: &mut Option<ReduceOp>, parts: &mut Vec<N>, fuel: u32) -> Option<()> {
        let fuel = fuel.checked_sub(1)?;
        let dep = |n: N| depends.get(n as usize).copied().unwrap_or(false);
        let mut is = |o: ReduceOp| (*op.get_or_insert(o) == o).then_some(());
        // The operand that depends on the variable, and the other one.
        let split = |a: N, b: N| match (dep(a), dep(b)) {
            (true, false) => Some((a, b)),
            (false, true) => Some((b, a)),
            _ => None,
        };
        let (x, part) = match self.get(n) {
            Node::Param(p) if p == k => return Some(()),
            Node::Bin(o @ (BinOp::Add | BinOp::And | BinOp::Or | BinOp::Xor), a, b) => {
                is(match o {
                    BinOp::Add => ReduceOp::Add,
                    BinOp::And => ReduceOp::And,
                    BinOp::Or => ReduceOp::Or,
                    _ => ReduceOp::Xor,
                })?;
                split(a, b)?
            }
            Node::Bin(BinOp::Sub, a, b) if dep(a) && !dep(b) => {
                is(ReduceOp::Add)?;
                let zero = self.inv(Op::I(0));
                let part = match self.get(b) {
                    Node::Inv(Op::I(c)) => self.inv(Op::I(c.wrapping_neg())),
                    _ => self.bin(BinOp::Sub, zero, b, ALL),
                };
                (a, part)
            }
            Node::FBin(o @ (FBinOp::Min | FBinOp::Max), a, b) => {
                is(if o == FBinOp::Min { ReduceOp::FMin } else { ReduceOp::FMax })?;
                split(a, b)?
            }
            Node::Select(m, t, f) => {
                if !dep(m) {
                    let not = self.not(m);
                    let (yes, no) = (self.and(when, m), self.and(when, not));
                    self.reduce(k, t, yes, depends, op, parts, fuel)?;
                    return self.reduce(k, f, no, depends, op, parts, fuel);
                }
                let Node::Cmp(Cc::G, a, b) = self.get(m) else { return None };
                if (t, f) != (a, b) && (t, f) != (b, a) {
                    return None;
                }
                is(if t == a { ReduceOp::Max } else { ReduceOp::Min })?;
                split(a, b)?
            }
            _ => return None,
        };
        let part = if when == TRUE {
            part
        } else {
            let none = match (*op)? {
                ReduceOp::Add | ReduceOp::Or | ReduceOp::Xor => Op::I(0),
                ReduceOp::And => Op::I(-1),
                // No number that fits the lanes is above, or below, every start.
                ReduceOp::Min | ReduceOp::Max | ReduceOp::Last | ReduceOp::Chain => return None,
                ReduceOp::FMin => Op::F(f64::INFINITY.to_bits()),
                ReduceOp::FMax => Op::F(f64::NEG_INFINITY.to_bits()),
            };
            let none = self.inv(none);
            self.select(when, part, none, ALL)
        };
        parts.push(part);
        self.reduce(k, x, when, depends, op, parts, fuel)
    }

    /// `n` as floats that go into parameter `k` one after the other.
    fn chain(&mut self, k: u32, n: N, single: &dyn Fn(u32) -> bool) -> Option<Chain> {
        if self.f.class(self.f.blocks[self.header as usize].params[k as usize]) != Class::Float {
            return None;
        }
        let depends = self.depends(|p| p == k);
        let cost = self.cost;
        let before = self.singles();
        // The choices that this makes are for the vector loop.
        let found = self.links(k, n, &depends, &before, true, 24);
        self.cost = cost;
        // `ends`: if a turn begins with a number of binary32, it ends with one, so the next turn begins with one as well. Only then may a
        // rounding be left out because of how a turn begins.
        let (links, ends) = found?;
        if links.is_empty() {
            return None;
        }
        let (known, starts) = (self.singles(), single(k));
        let is = |l: &Link| known[l.of as usize] && (l.round || matches!(l.op, FBinOp::Min | FBinOp::Max));
        if ends && links.iter().all(is) {
            return Some(Chain { links, single: true, test: !starts });
        }
        let links = if starts && ends { Some(links) } else { self.links(k, n, &depends, &before, false, 24).map(|(links, _)| links) };
        self.cost = cost;
        Some(Chain { links: links?, single: false, test: false })
    }

    /// For each node, whether it is a float that binary32 has.
    fn singles(&self) -> Vec<bool> {
        let mut single = Vec::with_capacity(self.nodes.len());
        for n in &self.nodes {
            single.push(self.single(*n, &single));
        }
        single
    }

    /// The steps from parameter `k` to `n`, the first one first, and whether `n` is a number of binary32 whichever way the turn takes.
    /// `single`: the parameter is one. `known`: which nodes are.
    fn links(&mut self, k: u32, n: N, depends: &[bool], known: &[bool], single: bool, fuel: u32) -> Option<(Vec<Link>, bool)> {
        let fuel = fuel.checked_sub(1)?;
        let dep = |n: N| depends.get(n as usize).copied().unwrap_or(false);
        let (links, is) = match self.get(n) {
            Node::Param(p) if p == k => (Vec::new(), single),
            Node::FBin(op, a, b) => {
                let (x, of) = match (dep(a), dep(b)) {
                    (true, false) => (a, b),
                    (false, true) if op.commutes() => (b, a),
                    _ => return None,
                };
                let (mut links, is) = self.links(k, x, depends, known, single, fuel)?;
                links.push(Link { op, of, round: false, always: true });
                // The smaller or larger one of two such numbers is one of them.
                (links, is && matches!(op, FBinOp::Min | FBinOp::Max) && known.get(of as usize) == Some(&true))
            }
            Node::FUn(FUnOp::Narrow, x) if dep(x) => {
                let (mut links, is) = self.links(k, x, depends, known, single, fuel)?;
                match links.last_mut() {
                    Some(last) => last.round = true,
                    // It has that number already.
                    None if is => {}
                    None => return None,
                }
                (links, true)
            }
            // The two sides take their steps together, so that no turn waits for more of them than the longer side has.
            Node::Select(m, t, f) if !dep(m) => {
                let (t, t_is) = self.links(k, t, depends, known, single, fuel)?;
                let (f, f_is) = self.links(k, f, depends, known, single, fuel)?;
                let mut links = Vec::new();
                for i in 0..t.len().max(f.len()) {
                    let (a, b) = (t.get(i).copied(), f.get(i).copied());
                    let either = a.or(b)?;
                    if [a, b].into_iter().flatten().any(|l| (l.op, l.round) != (either.op, either.round)) {
                        return None;
                    }
                    // A step that changes nothing, but it rounds what the shorter side has made: that has to be rounded already.
                    if either.round && (a.is_none() && !t_is || b.is_none() && !f_is) {
                        return None;
                    }
                    let nothing = self.inv(Op::F(nothing(either.op)));
                    let of = self.select(m, a.map_or(nothing, |l| l.of), b.map_or(nothing, |l| l.of), ALL);
                    let always = a.zip(b).is_some_and(|(a, b)| a.always && b.always);
                    links.push(Link { of, always, ..either });
                }
                (links, t_is && f_is)
            }
            _ => return None,
        };
        (links.len() <= MAX_LINKS).then_some((links, is))
    }

    fn count(&mut self, test: Cond, updates: &[Update]) -> Option<Count> {
        if test.test || test.cc.float() || test.cc == Cc::E {
            return None;
        }
        let (a, b) = (self.op(test.a), self.op(test.b));
        let (x, limit, cc, swapped) = match (self.get(a), self.get(b)) {
            (_, Node::Inv(o)) => (a, o, test.cc, false),
            (Node::Inv(o), _) => (b, o, test.cc.swap(), true),
            _ => return None,
        };
        let mut start = Linear::default();
        self.linear(x, 1, &mut start, 12)?;
        let mut step = 0i64;
        for (k, m) in start.params() {
            let Update::Step(s) = updates[k as usize] else { return None };
            step = step.wrapping_add(s.wrapping_mul(m));
        }
        let ok = match cc {
            Cc::L | Cc::Le => (1..1 << 32).contains(&step),
            Cc::G | Cc::Ge => (-(1 << 32) + 1..0).contains(&step),
            Cc::Ne => step == 1 || step == -1,
            _ => false,
        };
        ok.then_some(Count { cc, start, step, limit, swapped })
    }
}

/// The bits of the number `y` for which `x op y` is `x`, whatever `x` is.
fn nothing(op: FBinOp) -> u64 {
    let y: f64 = match op {
        // `-0.0 + 0.0` is `0.0`.
        FBinOp::Add => -0.0,
        FBinOp::Sub => 0.0,
        FBinOp::Mul | FBinOp::Div => 1.0,
        FBinOp::Min => f64::INFINITY,
        FBinOp::Max => f64::NEG_INFINITY,
    };
    y.to_bits()
}

/// Adds `k * v` for a value from outside the loop, taken apart where that may show that two
/// addresses differ by a constant. `front` and `defs` have its definition.
pub(super) fn add_value(v: V, k: i64, l: &mut Linear, front: &[Inst], defs: &dyn Fn(V) -> Option<Inst>, fuel: u32) {
    if let (Some(i), true) = (front.iter().find(|i| i.dst() == Some(v)).cloned().or_else(|| defs(v)), fuel > 0) {
        let mut term = |o: Op, k: i64| match o {
            Op::I(c) => l.c = l.c.wrapping_add(c.wrapping_mul(k)),
            Op::V(v) => add_value(v, k, l, front, defs, fuel - 1),
            Op::F(_) => unreachable!("a float in a sum of integers"),
        };
        match i {
            Inst::Bin { op: BinOp::Add, a, b, .. } => {
                term(a, k);
                return term(b, k);
            }
            Inst::Bin { op: BinOp::Sub, a, b, .. } => {
                term(a, k);
                return term(b, k.wrapping_neg());
            }
            Inst::Bin { op: BinOp::Mul, a, b: Op::I(m), .. } => return term(a, k.wrapping_mul(m)),
            Inst::Bin { op: BinOp::Shl, a, b: Op::I(s), .. } => return term(a, k.wrapping_shl(s as u32)),
            _ => {}
        }
    }
    l.add(Sym::Inv(v), k);
}

/// Calls `f` with the operands of `n`.
pub(super) fn children(n: &Node, mut f: impl FnMut(N)) {
    match *n {
        Node::Mask(_) | Node::Inv(_) | Node::Param(_) | Node::Load(_) => {}
        Node::Div { a, .. } | Node::Not(a) | Node::FUn(_, a) | Node::Conv(_, a) => f(a),
        Node::Quot { a, d, .. } => {
            f(a);
            f(d);
        }
        Node::Bin(_, a, b) | Node::Cmp(_, a, b) | Node::And(a, b) | Node::Or(a, b) | Node::FBin(_, a, b) => {
            f(a);
            f(b);
        }
        Node::Select(m, t, e) => {
            f(m);
            f(t);
            f(e);
        }
    }
}
