//! Values with several places: the allocator (`ra.rs`) keeps a value in one register, or in memory, for as
//! long as it lives. That is bad for one that a hot loop needs and that also lives through code with more
//! values than registers: it is read from the stack again and again.
//!
//! So after a first allocation the values that ended on the stack get other names (`Inst::Copy`) where that
//! promises something, and the function is allocated again:
//!
//! - A value from outside a loop gets a name of its own in it. The copy is in front of the loop, and the old
//!   name is not needed inside, so it may stay on the stack.
//! - A value that lives through an inner loop that does not need it gets another name in front of that loop,
//!   and before that a register.
//!
//! A name that is on the stack again is taken back, and the next loop inside that one is tried. What costs
//! least of all that was tried is what is used ([`cost`]): the first allocation, if nothing was better.

use crate::mir::{Cfg, Fun, Inst, Map, Op, Term, B, NONE, V};
use crate::ra::{self, Alloc, Loc, Machine, Place, Set};

/// How often a function is allocated again.
const ROUNDS: usize = 3;
/// Larger functions are allocated once: what is hot in them is a small part.
const MAX_INSTS: usize = 6_000;
/// New names for each round.
const MAX_NAMES: usize = 256;
/// Blocks looked at in a round to find what is still needed in a loop ([`Splitter::needed_through`]).
const MAX_STEPS: usize = 200_000;
/// Other names are tried if they may save a load for this many instructions that run, or fewer.
const WORTH: u64 = 400;

const LOAD: u64 = 4;
const STORE: u64 = 4;
/// An operand in memory of an instruction that is there anyway. ARM64 has no such operands: there it is a [`LOAD`].
const OPERAND: u64 = 3;
const MOVE: u64 = 1;

/// What a use of a value on the stack costs, if the instruction could have it in memory.
fn operand(m: &Machine) -> u64 {
    if m.arm64 {
        LOAD
    } else {
        OPERAND
    }
}

/// What the places of values cost: loads, stores and moves, weighted by how often they run.
fn cost(f: &Fun, a: &Alloc, freq: &[u64], m: &Machine) -> u64 {
    let operand = operand(m);
    let home = |o: Op| match o {
        Op::V(v) => a.loc[v as usize],
        Op::I(k) => Loc::K(k),
        Op::F(x) => Loc::F(x),
    };
    let moved = |to: Loc, from: Loc| match (to, from) {
        (Loc::None, _) => 0,
        _ if to == from => 0,
        (Loc::S(_), Loc::S(_)) => LOAD + STORE,
        (Loc::S(_), _) => STORE,
        (_, Loc::S(_)) => LOAD,
        _ => MOVE,
    };
    let place = |p: Place| match p {
        Place::Reg(r) => Loc::R(r),
        Place::Stack(_) => Loc::S(NONE),
    };
    let passed = |ops: &[Op]| ops.iter().zip(m.op_places(f, ops)).map(|(o, p)| moved(place(p), home(*o))).sum::<u64>();
    let mut sum = 0u64;
    for (b, block) in f.blocks.iter().enumerate().filter(|(b, _)| a.start[*b] != NONE) {
        let (start, w) = (a.start[b], freq[b]);
        let mut here = 0;
        let last = start + 1 + block.insts.len() as u32;
        let from = a.brief.partition_point(|x| x.number < start);
        let brief = &a.brief[from..from + a.brief[from..].partition_point(|x| x.number <= last)];
        here += brief.iter().map(|x| if matches!(a.loc[x.v as usize], Loc::S(_)) { LOAD } else { MOVE }).sum::<u64>();
        let from = a.saves.partition_point(|x| x.number < start);
        let saves = &a.saves[from..from + a.saves[from..].partition_point(|x| x.number <= last)];
        here += saves.iter().map(|x| if matches!(x.at, Loc::S(_)) { LOAD + STORE } else { MOVE }).sum::<u64>();
        let in_brief = |number: u32, v: V| brief.iter().any(|x| x.number == number && x.v == v && !x.result);
        for (k, i) in block.insts.iter().enumerate() {
            let number = start + 1 + k as u32;
            match i {
                Inst::Copy { dst, src } => here += moved(a.loc[*dst as usize], home(*src)),
                Inst::Call { args, rets, .. } => {
                    here += passed(args);
                    here += rets.iter().zip(m.v_places(f, rets)).map(|(v, p)| moved(a.loc[*v as usize], place(p))).sum::<u64>();
                }
                _ => i.uses(|v| {
                    if matches!(a.loc[v as usize], Loc::S(_)) && !in_brief(number, v) {
                        here += operand;
                    }
                }),
            }
        }
        match &block.term {
            Term::Jmp(e) => {
                let params = &f.blocks[e.to as usize].params;
                here += params.iter().zip(&e.args).map(|(p, o)| moved(a.loc[*p as usize], home(*o))).sum::<u64>();
            }
            Term::Ret(ops) | Term::Tail { args: ops, .. } => here += passed(ops),
            t => t.uses(|v| {
                if matches!(a.loc[v as usize], Loc::S(_)) && !in_brief(last, v) {
                    here += operand;
                }
            }),
        }
        sum = sum.saturating_add(here.saturating_mul(w));
    }
    sum
}

/// Another name of `old`, made in block `at`.
#[derive(Clone, Copy)]
struct Name {
    old: V,
    new: V,
    at: B,
    /// Used in this loop, which does not contain the definition; if not `inside`, everywhere behind `at`, which
    /// is in front of the loop.
    around: u32,
    inside: bool,
}

struct Splitter<'a> {
    f: Fun,
    machine: &'static Machine,
    cfg: &'a Cfg,
    freq: &'a [u64],
    /// Where the prologue goes, if not to the start: nothing before it may use the stack.
    frame: Option<B>,
    names: Vec<Name>,
    /// How many instructions run.
    work: u64,
    /// The loops that were tried for a value.
    tried: Map<(V, u32), ()>,
}

impl Splitter<'_> {
    /// The block in front of loop `l`, in which a copy is made.
    fn front(&self, l: u32) -> Option<B> {
        let h = self.cfg.loops[l as usize].header;
        let mut entries = self.cfg.preds[h as usize].iter().filter(|p| !self.cfg.in_loop(**p, l));
        let at = match (entries.next(), entries.next()) {
            (Some(p), None) => *p,
            _ => self.cfg.idom[h as usize],
        };
        (at != h && self.cfg.reachable(at) && self.frame.is_none_or(|x| self.cfg.dominates(x, at))).then_some(at)
    }

    /// Takes back the names that brought nothing, as what should be in a register is on the stack; returns
    /// whether there were any.
    fn undo(&mut self, a: &Alloc) -> bool {
        let on_stack = |v: V| matches!(a.loc[v as usize], Loc::S(_) | Loc::None);
        let (bad, good) = self.names.iter().partition(|n| on_stack(if n.inside { n.new } else { n.old }));
        self.names = good;
        let bad: Vec<Name> = bad;
        if bad.is_empty() {
            return false;
        }
        let mut old: Map<V, V> = bad.iter().map(|n| (n.new, n.old)).collect();
        // A name may be one of another name.
        for n in &bad {
            let mut to = n.old;
            while let Some(x) = old.get(&to) {
                to = *x;
            }
            old.insert(n.new, to);
        }
        for n in &mut self.names {
            n.old = *old.get(&n.old).unwrap_or(&n.old);
        }
        for b in &mut self.f.blocks {
            b.insts.retain(|i| !matches!(i, Inst::Copy { dst, .. } if old.contains_key(dst)));
            let mut fix = |o: &mut Op| {
                if let Op::V(v) = o {
                    *v = *old.get(v).unwrap_or(v);
                }
            };
            b.insts.iter_mut().for_each(|i| i.ops_mut(&mut fix));
            b.term.ops_mut(&mut fix);
        }
        true
    }

    /// Whether `v`, defined in `home`, is still needed in loop `m` if what is behind `at` has another name.
    fn needed_through(&self, home: B, m: u32, users: &[(B, u64)], at: B) -> bool {
        let mut seen = vec![false; self.f.blocks.len()];
        let mut work = vec![self.cfg.loops[m as usize].header];
        while let Some(b) = work.pop() {
            for e in self.f.blocks[b as usize].term.edges() {
                if e.to != home && !std::mem::replace(&mut seen[e.to as usize], true) {
                    work.push(e.to);
                }
            }
        }
        users.iter().any(|(b, _)| seen[*b as usize] && !self.behind(at, *b))
    }

    fn behind(&self, at: B, b: B) -> bool {
        b != at && self.cfg.dominates(at, b)
    }

    /// New names for values that `a` has on the stack; returns whether there are any.
    fn names(&mut self, a: &Alloc) -> bool {
        let (f, cfg, freq, operand) = (&self.f, self.cfg, self.freq, operand(self.machine));
        let home = crate::mir::def_blocks(f);
        let on_stack = |v: V| matches!(a.loc[v as usize], Loc::S(_));
        let mut users: Map<V, Vec<(B, u64)>> = Map::default();
        for &b in &cfg.rpo {
            let mut note = |o: Op, weight: u64| {
                if let Op::V(v) = o {
                    if on_stack(v) {
                        users.entry(v).or_default().push((b, weight * freq[b as usize]));
                    }
                }
            };
            let block = &f.blocks[b as usize];
            for i in &block.insts {
                i.operands(|o, _, memory| note(o, if memory { operand } else { LOAD }));
            }
            block.term.own_ops(|o, memory| note(o, if memory { operand } else { LOAD }));
            block.term.edges().flat_map(|e| &e.args).for_each(|o| note(*o, operand));
        }
        let mut found: Vec<(u64, Name)> = Vec::new();
        let mut steps = 0;
        // In an order that is the same in each run, which that of the map is not.
        let mut users: Vec<(V, Vec<(B, u64)>)> = users.into_iter().collect();
        users.sort_unstable_by_key(|(v, _)| *v);
        for (v, users) in &users {
            let v = *v;
            let from = home[v as usize];
            // The loops around `b` that do not contain the definition, the innermost first.
            let around = |b: B| {
                let up = |l: &u32| Some(cfg.loops[*l as usize].parent).filter(|l| *l != NONE);
                std::iter::successors(Some(cfg.loop_of[b as usize]).filter(|l| *l != NONE), up).take_while(|l| !cfg.in_loop(from, *l))
            };
            let mut gain: Map<u32, u64> = Map::default();
            for &(b, w) in users {
                if let Some(l) = around(b).filter(|l| !self.tried.contains_key(&(v, *l))).last() {
                    *gain.entry(l).or_insert(0) += w;
                }
            }
            let mut any = false;
            for (l, w) in gain {
                if let Some(at) = self.front(l) {
                    if w > 2 * (LOAD + MOVE) * freq[at as usize] {
                        found.push((w, Name { old: v, new: NONE, at, around: l, inside: true }));
                        any = true;
                    }
                }
            }
            if any {
                continue;
            }
            // The first loop that it lives through without being needed there.
            let through = |m: &u32| {
                let parent = cfg.loops[*m as usize].parent;
                (parent == NONE || cfg.in_loop(from, parent)) && !cfg.in_loop(from, *m) && !self.tried.contains_key(&(v, *m))
            };
            for m in (0..cfg.loops.len() as u32).filter(through) {
                let Some(at) = self.front(m).filter(|at| cfg.dominates(from, *at)) else { continue };
                if users.iter().any(|(b, _)| cfg.in_loop(*b, m)) || !users.iter().any(|(b, _)| self.behind(at, *b)) {
                    continue;
                }
                if steps >= MAX_STEPS {
                    break;
                }
                steps += f.blocks.len();
                let gain: u64 = users.iter().filter(|(b, _)| !self.behind(at, *b)).map(|u| u.1).sum();
                // It is no longer stored where it is defined.
                if gain + STORE * freq[from as usize] > (STORE + MOVE) * freq[at as usize] && !self.needed_through(from, m, users, at) {
                    found.push((gain, Name { old: v, new: NONE, at, around: m, inside: false }));
                    break;
                }
            }
        }
        found.sort_unstable_by_key(|(w, n)| (std::cmp::Reverse(*w), n.old, n.around));
        found.truncate(MAX_NAMES);
        let promised = found.iter().fold(0u64, |sum, (w, _)| sum.saturating_add(*w));
        if promised.saturating_mul(WORTH / LOAD) < self.work {
            return false;
        }
        for (_, n) in &mut found {
            n.new = self.f.fresh_like(n.old);
            self.tried.insert((n.old, n.around), ());
            self.tried.insert((n.new, n.around), ());
            self.rename(n);
            self.names.push(*n);
        }
        !found.is_empty()
    }

    fn rename(&mut self, n: &Name) {
        let fix = |o: &mut Op| {
            if *o == Op::V(n.old) {
                *o = Op::V(n.new);
            }
        };
        let cfg = self.cfg;
        let all: Vec<B> = if n.inside {
            cfg.loops[n.around as usize].blocks.clone()
        } else {
            cfg.rpo.iter().copied().filter(|b| self.behind(n.at, *b)).collect()
        };
        for b in all {
            let block = &mut self.f.blocks[b as usize];
            block.insts.iter_mut().for_each(|i| i.ops_mut(fix));
            block.term.ops_mut(fix);
        }
        let insts = &mut self.f.blocks[n.at as usize].insts;
        // What the inner loop needs is often computed here: the register is free for that as soon as it can be.
        let last = insts.iter().rposition(|i| {
            let mut has = false;
            i.uses(|v| has |= v == n.old);
            i.defs(|v| has |= v == n.old);
            has
        });
        let k = if n.inside { insts.len() } else { last.map_or(0, |k| k + 1) };
        insts.insert(k, Inst::Copy { dst: n.new, src: Op::V(n.old) });
    }
}

/// Allocates `f` for `machine`. The function that comes back, if any, is `f` with more names; the allocation is
/// for that one.
pub(crate) fn allocate(
    f: &Fun,
    cfg: &Cfg,
    order: &[B],
    freq: &[u64],
    frame: Option<B>,
    machine: &'static Machine,
    calls: &dyn Fn(&Fun, &Inst) -> Set,
) -> (Option<Fun>, Alloc) {
    let first = ra::allocate(f, cfg, order, freq, machine, calls);
    if cfg.loops.is_empty() || !first.loc.iter().any(|l| matches!(l, Loc::S(_))) || f.size() > MAX_INSTS {
        return (None, first);
    }
    let mut least = cost(f, &first, freq, machine);
    let mut best = (None, first);
    let work =
        cfg.rpo.iter().fold(0u64, |sum, b| sum.saturating_add(freq[*b as usize].saturating_mul(f.blocks[*b as usize].insts.len() as u64)));
    let mut s = Splitter { f: f.clone(), machine, cfg, freq, frame, names: Vec::new(), work, tried: Map::default() };
    let mut last: Option<Alloc> = None;
    for _ in 0..ROUNDS {
        let a = last.as_ref().unwrap_or(&best.1);
        if !s.names(a) {
            break;
        }
        let mut a = ra::allocate(&s.f, cfg, order, freq, machine, calls);
        if s.undo(&a) {
            a = ra::allocate(&s.f, cfg, order, freq, machine, calls);
        }
        crate::mopt::check(&s.f, "split");
        let c = cost(&s.f, &a, freq, machine);
        if c < least {
            least = c;
            best = (Some(s.f.clone()), a);
            last = None;
        } else {
            last = Some(a);
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::a64low::ARM64;
    use crate::mir::{Addr, Cc, Class, Cond, Edge};
    use crate::ra::X86;

    fn to(to: B) -> Edge {
        Edge { to, args: Vec::new() }
    }

    fn store(v: V) -> Inst {
        Inst::Store { wide: true, addr: Addr::of(Op::I(64)), val: Op::V(v) }
    }

    /// The first loop needs `many` values and the second one, behind it, `few` others, all from the start.
    fn one_after_the_other(few: V, many: V) -> Fun {
        let mut f = Fun::default();
        f.params = (0..few + many).map(|_| f.fresh()).collect();
        let again = |v: V| Cond::cmp(Cc::L, Op::V(v), Op::V(v + 1));
        let twice = |vs: std::ops::Range<V>| vs.flat_map(|v| [store(v), store(v)]).collect::<Vec<_>>();
        f.add_block(Vec::new(), Vec::new(), Term::Jmp(to(1)));
        f.add_block(Vec::new(), twice(few..few + many), Term::Br { cond: again(few), t: to(1), f: to(2) });
        f.add_block(Vec::new(), Vec::new(), Term::Jmp(to(3)));
        f.add_block(Vec::new(), twice(0..few), Term::Br { cond: again(0), t: to(3), f: to(4) });
        f.add_block(Vec::new(), Vec::new(), Term::Ret(Vec::new()));
        f
    }

    /// Each turn of the outer loop makes `few` values and needs them often, and once more behind an inner loop
    /// that needs `many` others, which are made in front of it.
    fn around_another(few: V, many: V) -> Fun {
        let mut f = Fun::default();
        let load = |v: V| Inst::Load { wide: true, dst: v, addr: Addr::of(Op::I(72)) };
        let [made, others] = [few, many].map(|n| (0..n).map(|_| f.fresh()).collect::<Vec<V>>());
        let again = |vs: &[V]| Cond::cmp(Cc::L, Op::V(vs[0]), Op::V(vs[1]));
        f.add_block(Vec::new(), Vec::new(), Term::Jmp(to(1)));
        let mut insts: Vec<Inst> = made.iter().map(|v| load(*v)).collect();
        insts.extend(made.iter().flat_map(|v| [store(*v), store(*v), store(*v)]));
        f.add_block(Vec::new(), insts, Term::Jmp(to(2)));
        f.add_block(Vec::new(), others.iter().map(|v| load(*v)).collect(), Term::Jmp(to(3)));
        let inner = others.iter().flat_map(|v| [store(*v), store(*v)]).collect();
        f.add_block(Vec::new(), inner, Term::Br { cond: again(&others), t: to(3), f: to(4) });
        f.add_block(Vec::new(), made.iter().map(|v| store(*v)).collect(), Term::Br { cond: again(&made), t: to(1), f: to(5) });
        f.add_block(Vec::new(), Vec::new(), Term::Ret(Vec::new()));
        f
    }

    /// The function with other names if it got some, and its allocations before and after that.
    fn split(f: Fun, freq: &[u64], m: &'static Machine) -> (Fun, Alloc, Alloc) {
        let (cfg, order) = (Cfg::new(&f), (0..freq.len() as B).collect::<Vec<_>>());
        let none = |_: &Fun, _: &Inst| Set::default();
        let first = ra::allocate(&f, &cfg, &order, freq, m, &none);
        let (new, second) = allocate(&f, &cfg, &order, freq, None, m, &none);
        let (before, split) = (cost(&f, &first, freq, m), new.is_some());
        let f = new.unwrap_or(f);
        let after = cost(&f, &second, freq, m);
        assert!(if split { after < before } else { after == before }, "{before} {after}");
        (f, first, second)
    }

    fn copies(f: &Fun, b: usize) -> usize {
        f.blocks[b].insts.iter().filter(|i| matches!(i, Inst::Copy { .. })).count()
    }

    fn on_stack(a: &Alloc, vs: std::ops::Range<V>) -> usize {
        vs.filter(|v| matches!(a.loc[*v as usize], Loc::S(_))).count()
    }

    /// The machines, and how many values are more than fit beside six others.
    const MACHINES: [(&Machine, V); 2] = [(&X86, 15), (&ARM64, 25)];

    #[test]
    fn a_value_has_a_register_in_the_loop_that_needs_it() {
        MACHINES.iter().for_each(|(m, many)| in_the_loop_that_needs_it(m, *many));
    }

    fn in_the_loop_that_needs_it(m: &'static Machine, many: V) {
        let (f, first, second) = split(one_after_the_other(6, many), &[16, 4096, 16, 1024, 16], m);
        assert_eq!(on_stack(&first, 0..6), 6, "{:?}", first.loc);
        // The copies are at the end of the block in front of the second loop, which no longer needs the old names.
        assert_eq!([0, 1, 2, 3, 4].map(|b| copies(&f, b)), [0, 0, 6, 0, 0]);
        f.blocks[3].insts.iter().for_each(|i| i.uses(|v| assert!(v >= 6 + many && matches!(second.loc[v as usize], Loc::R(_)))));
        assert_eq!(on_stack(&second, 0..6), 6);
    }

    #[test]
    fn a_value_leaves_its_register_to_an_inner_loop() {
        MACHINES.iter().for_each(|(m, many)| to_an_inner_loop(m, *many));
    }

    fn to_an_inner_loop(m: &'static Machine, many: V) {
        let (f, first, second) = split(around_another(6, many), &[16, 1024, 1024, 4096, 1024, 16], m);
        assert_eq!(on_stack(&first, 0..6), 6, "{:?}", first.loc);
        // What is needed behind the inner loop is another name, stored in front of it.
        assert_eq!([0, 1, 2, 3, 4, 5].map(|b| copies(&f, b)), [0, 0, 6, 0, 0, 0]);
        f.blocks[4].insts.iter().for_each(|i| i.uses(|v| assert!(v >= 6 + many && matches!(second.loc[v as usize], Loc::S(_)))));
        assert_eq!(on_stack(&second, 0..6), 0);
    }

    /// What a call destroys depends on the types of what it takes, and names made here are not in the first function.
    #[test]
    fn a_call_is_asked_about_with_the_new_names() {
        for (m, many) in MACHINES {
            let mut f = around_another(6, many + 4);
            // Floats all of them, so that the loops cannot compare them.
            (0..f.nv).for_each(|v| f.set_class(v, Class::Float));
            for b in &mut f.blocks {
                if let Term::Br { cond, .. } = &mut b.term {
                    *cond = Cond::cmp(Cc::L, Op::I(0), Op::I(1));
                }
            }
            let args: Vec<Op> = (0..6).map(Op::V).collect();
            f.blocks[4].insts.push(Inst::Call { func: 0, args, rets: Vec::new() });
            let (cfg, order) = (Cfg::new(&f), (0..6).collect::<Vec<B>>());
            let renamed = std::cell::Cell::new(false);
            let destroyed = |of: &Fun, i: &Inst| {
                i.uses(|v| {
                    renamed.set(renamed.get() || v >= f.nv);
                    assert!(of.class(v) == Class::Float, "{v}");
                });
                Set::default()
            };
            allocate(&f, &cfg, &order, &[16, 1024, 1024, 4096, 1024, 16], None, m, &destroyed);
            assert!(renamed.get());
        }
    }

    #[test]
    fn what_fits_is_left_alone() {
        for f in [one_after_the_other(4, 6), around_another(4, 6)] {
            let freq = &[16, 1024, 1024, 4096, 1024, 16][..f.blocks.len()];
            let (f, _, second) = split(f, freq, &X86);
            assert_eq!((on_stack(&second, 0..10), (0..f.blocks.len()).map(|b| copies(&f, b)).sum::<usize>()), (0, 0));
        }
    }
}
