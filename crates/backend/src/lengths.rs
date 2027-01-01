//! The length of a text or a vector that grows or shrinks in a loop.
//!
//! `Str.push` and `vec.push` read the length in memory, write behind the last element, and write the new length. The next turn of a
//! loop reads that again, and a processor needs four or five cycles to hand it on from the write: more than the rest of the turn.
//! Here such a read becomes a parameter of the loop, which has what the last turn wrote.
//!
//! **The writes stay.** So whoever may look at the length finds it in memory: a call, a program that stops, a thread that is
//! given the text. Only reads go away, and what a read would give is known in one of these ways:
//!
//! - there is a write of the word or another read of it on the way to it, and nothing between them that may write it, or
//! - the way comes from outside of the loop, or from where the program seldom is, and the word is read there. That is
//!   done only where the block behind it reads or writes near the same address anyway, or one that comes before has done so: the address is good.
//!
//! What may write the word: every write to another address that is not known to lie elsewhere, and every call that writes. A write
//! lies elsewhere if it is counted from the same address and begins behind the word. That is so for an element: its address is the one of
//! the text, the size of the head, and the length, which is no number below 0 ([`vow_ir::PrimOp::LoadLen`]).

use crate::mir::{Addr, BinOp, Cfg, Class, Elem, Fun, Inst, Map, Op, Term, B, NONE, V};
use crate::mopt::{effects, Effects, Rep};

/// How many blocks may be looked at for one read.
const BLOCKS: u32 = 48;
/// The parts that an address may have.
const PARTS: usize = 6;
/// The address of a word is good if one so near to it is used.
const NEAR: i64 = 16;

/// A word: an address that is no sum with a constant, and how far behind it the word is.
type Word = (Op, i64);

/// A new parameter of a block that gets the word, and what is passed for it: by the block and the number of its edge.
struct Param {
    of: B,
    v: V,
    /// The word that it has.
    at: Word,
    args: Vec<(B, usize, Op)>,
}

/// A new read at the end of the edge with this number out of a block.
struct Read {
    from: B,
    edge: usize,
    word: Word,
    dst: V,
}

#[derive(Default)]
struct Plan {
    params: Vec<Param>,
    reads: Vec<Read>,
    /// What was put into `known`.
    keys: Vec<(B, Word)>,
    /// How many writes of the loop were found.
    writes: u32,
}

struct Finder<'a> {
    f: &'a mut Fun,
    funcs: &'a [Effects],
    /// Where each value is computed. `u32::MAX`: a parameter.
    def: Vec<(B, u32)>,
    length: Vec<bool>,
    /// What a word is at the start of a block where ways meet.
    known: Map<(B, Word), Op>,
    plan: Plan,
    left: u32,
    /// The loop with the read.
    around: u32,
}

/// How an access is to a word.
enum Meets {
    It,
    Apart,
    Maybe,
}

impl Finder<'_> {
    fn inst(&self, v: V) -> Option<&Inst> {
        let (b, k) = *self.def.get(v as usize)?;
        self.f.blocks.get(b as usize)?.insts.get(k as usize)
    }

    /// The parts of an address and a constant.
    fn parts(&self, a: &Addr) -> Option<([Op; PARTS], usize, i64)> {
        let (mut parts, mut n, mut k) = ([Op::I(0); PARTS], 0, a.disp);
        let mut rest = [a.base, a.index, Op::I(0), Op::I(0), Op::I(0), Op::I(0)];
        let mut open = if a.shift == 0 { 2 } else { 1 };
        if a.shift != 0 {
            // It is asked for its size only, and has none.
            (parts[0], n) = (a.index, 1);
            self.most(a.index, 0).filter(|m| *m < 1 << 40)?;
        }
        while open > 0 {
            open -= 1;
            let (x, y) = match rest[open] {
                Op::I(c) => {
                    k = k.wrapping_add(c);
                    continue;
                }
                Op::V(v) => match self.inst(v) {
                    Some(Inst::Bin { op: BinOp::Add, a, b, .. }) => (*a, *b),
                    Some(Inst::Copy { src, .. }) => (*src, Op::I(0)),
                    _ => {
                        *parts.get_mut(n)? = Op::V(v);
                        n += 1;
                        continue;
                    }
                },
                Op::F(_) => return None,
            };
            *rest.get_mut(open + 1)? = y;
            rest[open] = x;
            open += 2;
        }
        Some((parts, n, k))
    }

    fn word(&self, a: &Addr) -> Option<Word> {
        match self.parts(a)? {
            _ if a.shift != 0 => None,
            (_, 0, k) => Some((Op::I(0), k)),
            (parts, 1, k) => Some((parts[0], k)),
            _ => None,
        }
    }

    /// The most that a number can be which is not below 0.
    fn most(&self, o: Op, depth: u32) -> Option<u64> {
        let v = match o {
            Op::I(k) => return u64::try_from(k).ok(),
            Op::V(v) if self.length[v as usize] => return Some(vow_ir::MAX_LEN as u64),
            Op::V(v) if depth < 4 => v,
            _ => return None,
        };
        let of = |o: &Op| self.most(*o, depth + 1);
        let most = match self.inst(v)? {
            Inst::Load { wide: false, .. } => 255,
            Inst::LoadAs { elem, .. } if elem.range().0 == 0 => elem.range().1 as u64,
            Inst::Copy { src, .. } => of(src)?,
            Inst::Bin { op: BinOp::And, a, b: Op::I(k), .. } if *k >= 0 => of(a).map_or(*k as u64, |m| m.min(*k as u64)),
            Inst::Bin { op: BinOp::Add, a, b, .. } => of(a)?.checked_add(of(b)?)?,
            Inst::Bin { op: BinOp::Shl, a, b: Op::I(k @ 0..=32), .. } => of(a)?.checked_mul(1 << k)?,
            Inst::Bin { op: BinOp::Mul, a, b: Op::I(k), .. } => of(a)?.checked_mul(u64::try_from(*k).ok()?)?,
            _ => return None,
        };
        (most < 1 << 60).then_some(most)
    }

    fn meets(&self, a: &Addr, elem: Elem, (root, at): Word) -> Meets {
        let Some((parts, n, k)) = self.parts(a) else { return Meets::Maybe };
        let mut parts = parts[..n].iter();
        if let Op::V(_) = root {
            // The index with a shift comes first, and is no address: as the root it would be counted twice.
            let index = usize::from(a.shift != 0);
            if parts.clone().take(index).any(|p| *p == root) || parts.clone().skip(index).filter(|p| **p == root).count() != 1 {
                return Meets::Maybe;
            }
        }
        let behind = parts.clone().filter(|p| **p != root).count() > 0;
        let d = k.wrapping_sub(at);
        if !behind {
            return match d {
                0 if elem.bytes() == 8 => Meets::It,
                d if d >= 8 || d <= -elem.bytes() && d != i64::MIN => Meets::Apart,
                _ => Meets::Maybe,
            };
        }
        let small = parts.all(|p| *p == root || self.most(*p, 0).is_some());
        if small && (8..1 << 60).contains(&d) {
            Meets::Apart
        } else {
            Meets::Maybe
        }
    }

    /// The word behind the first `n` instructions of `b`.
    fn after(&mut self, cfg: &Cfg, b: B, n: usize, (mut root, mut at): Word) -> Option<Op> {
        for k in (0..n).rev() {
            let i = &self.f.blocks[b as usize].insts[k];
            let mut its = false;
            i.defs(|d| its |= Op::V(d) == root);
            let access = i.access().map(|(a, e)| (*a, e));
            match (i, access) {
                (Inst::Bin { op: BinOp::Add, a, b: Op::I(k), .. }, _) if its => (root, at) = (*a, at.wrapping_add(*k)),
                (Inst::Copy { src, .. }, _) if its => root = *src,
                _ if its => return None,
                (Inst::Load { wide: true, dst, .. }, Some((a, e))) => {
                    if matches!(self.meets(&a, e, (root, at)), Meets::It) && self.f.class(*dst) == Class::Int {
                        return Some(Op::V(*dst));
                    }
                }
                (Inst::Store { val, .. }, Some((a, e))) => {
                    let val = *val;
                    match self.meets(&a, e, (root, at)) {
                        Meets::Apart => {}
                        Meets::It if self.f.class_of(val) == Class::Int => {
                            self.plan.writes += u32::from(cfg.in_loop(b, self.around));
                            return Some(val);
                        }
                        _ => return None,
                    }
                }
                (Inst::StoreAs { .. }, Some((a, e))) if matches!(self.meets(&a, e, (root, at)), Meets::Apart) => {}
                (i, _) if effects(i, self.funcs).writes => return None,
                _ => {}
            }
        }
        self.start(cfg, b, (root, at))
    }

    fn end(&mut self, cfg: &Cfg, b: B, word: Word) -> Option<Op> {
        self.left = self.left.checked_sub(1)?;
        self.after(cfg, b, self.f.blocks[b as usize].insts.len(), word)
    }

    /// The word at the start of `b`.
    fn start(&mut self, cfg: &Cfg, b: B, word: Word) -> Option<Op> {
        if let Some(o) = self.known.get(&(b, word)) {
            // Another read of the loop has a parameter already.
            self.plan.writes += u32::from(!self.plan.keys.contains(&(b, word)));
            return Some(*o);
        }
        let param = self.f.blocks[b as usize].params.iter().position(|p| Op::V(*p) == word.0);
        let mut edges: Vec<(B, usize, Op)> = Vec::new();
        for (k, p) in cfg.preds[b as usize].iter().enumerate() {
            if !cfg.preds[b as usize][..k].contains(p) {
                let to = self.f.blocks[*p as usize].term.edges().enumerate().filter(|(_, e)| e.to == b);
                edges.extend(to.map(|(i, e)| (*p, i, param.map_or(word.0, |k| e.args[k]))));
            }
        }
        if let [(p, _, root)] = edges[..] {
            return self.end(cfg, p, plain(self, (root, word.1)));
        }
        if edges.is_empty() {
            return None;
        }
        let v = self.f.fresh_of(Class::Int);
        self.def.push((b, u32::MAX));
        self.length.push(false);
        self.known.insert((b, word), Op::V(v));
        self.plan.keys.push((b, word));
        let mut args = Vec::with_capacity(edges.len());
        for (p, edge, root) in edges {
            let from = plain(self, (root, word.1));
            let marks = (self.plan.params.len(), self.plan.reads.len(), self.plan.keys.len());
            let value = match self.end(cfg, p, from) {
                Some(value) => value,
                None => {
                    self.forget(marks);
                    let seldom = !cfg.in_loop(p, self.around) || self.f.blocks[p as usize].rare;
                    if !seldom || !self.good(cfg, p, b, from, word) {
                        return None;
                    }
                    let dst = self.f.fresh_of(Class::Int);
                    self.def.push((NONE, u32::MAX));
                    self.length.push(false);
                    self.plan.reads.push(Read { from: p, edge, word: from, dst });
                    Op::V(dst)
                }
            };
            args.push((p, edge, value));
        }
        self.plan.params.push(Param { of: b, v, at: word, args });
        Some(Op::V(v))
    }

    fn forget(&mut self, (params, reads, keys): (usize, usize, usize)) {
        self.plan.params.truncate(params);
        self.plan.reads.truncate(reads);
        for key in self.plan.keys.drain(keys..) {
            self.known.remove(&key);
        }
    }

    /// Whether `from` can be read at the end of `p`, where it is `word` for the block `b` behind it.
    fn good(&self, cfg: &Cfg, p: B, b: B, from: Word, word: Word) -> bool {
        let near = |i: &Inst, (root, at): Word| {
            i.access().and_then(|(a, _)| self.word(a)).is_some_and(|(r, k)| r == root && k.wrapping_sub(at).unsigned_abs() <= NEAR as u64)
        };
        // What comes behind a call may not run, nor what comes behind a test that ends the program: the address may be good only because
        // the sum fits.
        let goes_on = |i: &&Inst| !i.effect() || matches!(i, Inst::Store { .. } | Inst::StoreAs { .. });
        if self.f.blocks[b as usize].insts.iter().take_while(goes_on).any(|i| near(i, word)) {
            return true;
        }
        let mut at = p;
        for _ in 0..8 {
            if self.f.blocks[at as usize].insts.iter().any(|i| near(i, from)) {
                return true;
            }
            if at == 0 {
                break;
            }
            at = cfg.idom[at as usize];
        }
        false
    }
}

/// The same word, counted from what is no sum with a constant.
fn plain(x: &Finder, (root, at): Word) -> Word {
    x.word(&Addr::behind(root, at)).unwrap_or((root, at))
}

/// Whether anything changed. Then there may be reads that nothing needs.
pub(crate) fn run(f: &mut Fun, funcs: &[Effects]) -> bool {
    let lengths = std::mem::take(&mut f.lengths);
    if lengths.is_empty() || Cfg::new(f).loops.is_empty() {
        return false;
    }
    let mut instead: Vec<(V, Op)> = Vec::new();
    // An edge that gets a block of its own changes the graph.
    while round(f, funcs, &lengths, &mut instead) {}
    if instead.is_empty() {
        return false;
    }
    let mut rep = Rep::new(f.nv);
    instead.iter().for_each(|(v, o)| rep.set(*v, *o));
    rep.apply(f);
    true
}

/// `true`: there may be more to do.
fn round(f: &mut Fun, funcs: &[Effects], lengths: &[V], instead: &mut Vec<(V, Op)>) -> bool {
    let cfg = Cfg::new(f);
    let mut def = vec![(NONE, u32::MAX); f.nv as usize];
    let mut length = vec![false; f.nv as usize];
    for (b, block) in f.blocks.iter().enumerate() {
        for (k, i) in block.insts.iter().enumerate() {
            i.defs(|v| def[v as usize] = (b as B, k as u32));
        }
    }
    lengths.iter().for_each(|v| length[*v as usize] = true);
    let mut reads: Vec<(B, u32, V)> = lengths.iter().map(|v| (def[*v as usize].0, def[*v as usize].1, *v)).collect();
    reads.retain(|(b, _, v)| {
        cfg.loop_of.get(*b as usize).is_some_and(|l| *l != NONE) && !f.blocks[*b as usize].rare && !instead.iter().any(|(w, _)| w == v)
    });
    let mut x = Finder { f, funcs, def, length, known: Map::default(), plan: Plan::default(), left: 0, around: NONE };
    for (b, k, v) in reads {
        let Some(Inst::Load { wide: true, addr, .. }) = x.inst(v) else { continue };
        let addr = *addr;
        let Some(word) = x.word(&addr) else { continue };
        (x.left, x.around, x.plan) = (BLOCKS, cfg.loop_of[b as usize], Plan::default());
        let value = x.after(&cfg, b, k as usize, word).filter(|_| x.plan.writes > 0);
        let Some(value) = value else {
            x.forget((0, 0, 0));
            continue;
        };
        instead.push((v, value));
        let plan = std::mem::take(&mut x.plan);
        if x.f.apply(plan) {
            return true;
        }
    }
    false
}

impl Fun {
    /// Whether an edge got a block of its own.
    fn apply(&mut self, plan: Plan) -> bool {
        for p in plan.params {
            self.is_word(p.v, &[(p.at.0, 1), (Op::I(p.at.1), 1)]);
            self.blocks[p.of as usize].params.push(p.v);
            for (from, edge, value) in p.args {
                self.blocks[from as usize].term.edges_mut().nth(edge).expect("an edge that was there").args.push(value);
            }
        }
        let mut split: Vec<(B, usize, B)> = Vec::new();
        for r in plan.reads {
            let load =
                Inst::Load { wide: true, dst: r.dst, addr: Addr::behind(r.word.0, if slip!(Length) { r.word.1 + 8 } else { r.word.1 }) };
            if let Term::Jmp(_) = self.blocks[r.from as usize].term {
                self.blocks[r.from as usize].insts.push(load);
                continue;
            }
            let own = split.iter().find(|(b, e, _)| (*b, *e) == (r.from, r.edge)).map(|(.., own)| *own);
            let own = own.unwrap_or_else(|| {
                let edge = self.blocks[r.from as usize].term.edges().nth(r.edge).expect("an edge that was there").clone();
                let rare = self.blocks[r.from as usize].rare || self.blocks[edge.to as usize].rare;
                let next = edge.to;
                let own = self.add_block(vec![], vec![], Term::Jmp(edge));
                self.is_before(own, next);
                self.blocks[own as usize].rare = rare;
                let edge = self.blocks[r.from as usize].term.edges_mut().nth(r.edge).expect("an edge that was there");
                (edge.to, edge.args) = (own, vec![]);
                split.push((r.from, r.edge, own));
                own
            });
            self.blocks[own as usize].insts.push(load);
        }
        !split.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Cond, Edge};

    /// `do { n = [p]; [p + 8 n + 16] = p; [p] = n + 1; WHAT; i = i - 1 } while (0 < i)`, where `p` is a parameter of the loop. `what` gets `p`, `n`
    /// and the number of the loop.
    fn filled(what: impl Fn(V, V, V) -> Vec<Inst>) -> (Fun, bool) {
        filled_behind(|_, _| vec![], what)
    }

    /// The same with `first`, which gets `p` and the number of the loop, in front of the read.
    fn filled_behind(first: impl Fn(V, V) -> Vec<Inst>, what: impl Fn(V, V, V) -> Vec<Inst>) -> (Fun, bool) {
        filled_from(None, first, what)
    }

    /// The same, with this in the place of the parameter of the function.
    fn filled_from(text: Option<Op>, first: impl Fn(V, V) -> Vec<Inst>, what: impl Fn(V, V, V) -> Vec<Inst>) -> (Fun, bool) {
        let mut f = Fun::default();
        let [given, times, p, i, n, more, less, at] = [(); 8].map(|()| f.fresh());
        f.params = vec![given, times];
        f.lengths = vec![n];
        let v = Op::V;
        let turn = |p, i| Edge { to: 1, args: vec![p, i] };
        f.add_block(vec![], vec![], Term::Jmp(turn(text.unwrap_or(v(given)), v(times))));
        let mut insts = first(p, i);
        insts.extend([
            Inst::Load { wide: true, dst: n, addr: Addr::of(v(p)) },
            Inst::Bin { op: BinOp::Add, dst: at, a: v(p), b: Op::I(16) },
            Inst::Store { wide: true, addr: Addr { index: v(n), shift: 3, ..Addr::of(v(at)) }, val: v(p) },
        ]);
        insts.push(Inst::Bin { op: BinOp::Add, dst: more, a: v(n), b: Op::I(1) });
        insts.push(Inst::Store { wide: true, addr: Addr::of(v(p)), val: v(more) });
        insts.extend(what(p, n, i));
        insts.push(Inst::Bin { op: BinOp::Sub, dst: less, a: v(i), b: Op::I(1) });
        let goes_on = Cond::cmp(Cc::G, v(less), Op::I(0));
        f.add_block(vec![p, i], insts, Term::Br { cond: goes_on, t: turn(v(p), v(less)), f: Edge { to: 2, args: vec![] } });
        f.add_block(vec![], vec![], Term::Ret(vec![]));
        let changed = run(&mut f, &[Effects { writes: true, grows: false }, Effects { writes: false, grows: false }]);
        crate::mopt::check(&f, "lengths");
        (f, changed)
    }

    fn store(base: V, index: Op, disp: i64) -> Inst {
        Inst::Store { wide: true, addr: Addr { index, disp, ..Addr::of(Op::V(base)) }, val: Op::I(7) }
    }

    #[test]
    fn the_length_is_a_parameter_of_the_loop() {
        let none = |_, _, _| Vec::new();
        // What is written behind it, below it, and what a call does that writes nothing.
        let apart = |p: V, n: V, _| vec![store(p, Op::V(n), 16), store(p, Op::I(0), 8), store(p, Op::I(0), -8)];
        let reads = |_, _, _| vec![Inst::Call { func: 1, args: vec![], rets: vec![] }];
        let all: [&dyn Fn(V, V, V) -> Vec<Inst>; 3] = [&none, &apart, &reads];
        for what in all {
            let (f, changed) = filled(what);
            assert!(changed && f.blocks[1].params.len() == 3 && f.lengths.is_empty(), "{f:?}");
            // One read in front of the loop, and each turn writes it.
            let reads = f.blocks[0].insts.iter().filter(|i| matches!(i, Inst::Load { .. })).count();
            let writes =
                f.blocks[1].insts.iter().any(|i| matches!(i, Inst::Store { addr, .. } if *addr == Addr::of(Op::V(f.blocks[1].params[0]))));
            assert!(reads == 1 && writes, "{f:?}");
        }
    }

    #[test]
    fn what_may_write_the_length_keeps_the_read() {
        let all: [&dyn Fn(V, V, V) -> Vec<Inst>; 7] = [
            // A number that nobody knows, one that is behind the start by less than a word, and a word half in it.
            &|p, _, i| vec![store(p, Op::V(i), 16)],
            &|p, n, _| vec![store(p, Op::V(n), 0)],
            &|p, _, _| vec![store(p, Op::I(0), 4)],
            &|p, _, _| vec![store(p, Op::I(0), -4)],
            // Another address, and one without the text.
            &|_, _, i| vec![store(i, Op::I(0), 16)],
            &|_, n, _| vec![store(n, Op::I(0), 1 << 20)],
            &|_, _, _| vec![Inst::Call { func: 0, args: vec![], rets: vec![] }],
        ];
        for what in all {
            let (f, changed) = filled(what);
            assert!(!changed && f.blocks[1].params.len() == 2, "{f:?}");
        }
    }

    /// The address may be good only because the program goes on.
    #[test]
    fn nothing_is_read_in_front_of_what_may_end_the_program() {
        let all: [&dyn Fn(V) -> Inst; 4] = [
            &|i| Inst::Fits { op: BinOp::Add, a: Op::V(i), b: Op::I(1), text: 64 },
            &|i| Inst::Check { wide: true, addr: Op::V(i) },
            &|i| Inst::Update { op: BinOp::Add, addr: Addr::of(Op::I(64)), val: Op::V(i), text: Some(64) },
            &|_| Inst::Call { func: 1, args: vec![], rets: vec![] },
        ];
        for stop in all {
            assert!(!filled_behind(|_, i| vec![stop(i)], |_, _, _| vec![]).1, "{:?}", stop(1));
        }
        // A write does not end it.
        assert!(filled_behind(|p, _| vec![store(p, Op::I(0), 64)], |_, _, _| vec![]).1);
    }

    /// `n + (n << k)` and a constant is an address in which `n` stands twice.
    #[test]
    fn a_root_that_is_the_index_too_says_nothing() {
        let mut f = Fun::default();
        let [given, n, dst] = [(); 3].map(|()| f.fresh());
        f.params = vec![given];
        let and = Inst::Bin { op: BinOp::And, dst: n, a: Op::V(given), b: Op::I(0xFFF0) };
        f.add_block(vec![], vec![and, Inst::Load { wide: true, dst, addr: Addr::of(Op::V(n)) }], Term::Ret(vec![]));
        let def = vec![(NONE, u32::MAX), (0, 0), (0, 1)];
        let x = Finder {
            f: &mut f,
            funcs: &[],
            def,
            length: vec![false; 3],
            known: Map::default(),
            plan: Plan::default(),
            left: 0,
            around: NONE,
        };
        let word = (Op::V(n), 0);
        assert!(matches!(x.meets(&Addr::of(Op::V(n)), Elem::Word, word), Meets::It));
        for shift in 1..=3 {
            for disp in [0, 8, 64] {
                let twice = Addr { index: Op::V(n), shift, disp, ..Addr::of(Op::V(n)) };
                assert!(matches!(x.meets(&twice, Elem::Word, word), Meets::Maybe), "{twice:?}");
            }
        }
    }

    /// The empty text is at 64: its length was read at 0.
    #[test]
    fn a_text_at_a_fixed_address_is_read_there() {
        let (f, changed) = filled_from(Some(Op::I(64)), |_, _| vec![], |_, _, _| vec![]);
        let reads = f.blocks[0].insts.iter().filter_map(|i| i.access()).map(|(a, _)| *a).collect::<Vec<_>>();
        assert!(changed && reads == [Addr::behind(Op::I(0), 64)], "{f:?}");
    }
}
