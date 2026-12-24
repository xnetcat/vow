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

use crate::mir::{def_blocks, BinOp, Cfg, Class, Edge, Fun, Inst, Map, Op, Term, B, V};
use crate::mopt::count_uses;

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

struct Plan {
    /// The parameter of the header.
    index: usize,
    by: By,
    /// What is the variable and a constant more.
    more: Map<V, i64>,
}

/// Whether parameter `index` of the header of loop `l` is only there to be multiplied, by one factor, or
/// with `home` (where each value is defined) to be added to one value.
/// `uses`: how often each value is used in the whole function.
fn plan(f: &Fun, cfg: &Cfg, l: u32, index: usize, uses: &[u32], home: Option<&[B]>) -> Option<Plan> {
    let lp = &cfg.loops[l as usize];
    let p = f.blocks[lp.header as usize].params[index];
    if f.class(p) != Class::Int || uses[p as usize] == 0 {
        return None;
    }
    let mut more: Map<V, i64> = Map::default();
    more.insert(p, 0);
    let mut by = None;
    // Multiplied in each turn, however it goes.
    let mut always = false;
    let mut left = uses[p as usize];
    let latches: Vec<B> = cfg.preds[lp.header as usize].iter().copied().filter(|b| cfg.in_loop(*b, l)).collect();
    for &b in cfg.rpo.iter().filter(|b| cfg.in_loop(**b, l)) {
        for i in &f.blocks[b as usize].insts {
            if let Inst::Bin { op: BinOp::Add, dst, a: Op::V(x), b: Op::I(c) } = i {
                if let Some(at) = more.get(x).copied() {
                    more.insert(*dst, at.wrapping_add(*c));
                    left = left - 1 + uses[*dst as usize];
                    continue;
                }
            }
            if let Some((_, k)) = done(i, &more, home).filter(|k| if let (By::Start(v), Some(home)) = (k.1, home) { !cfg.in_loop(home[v as usize], l) } else { true }) {
                if *by.get_or_insert(k) != k {
                    return None;
                }
                always |= latches.iter().all(|e| cfg.dominates(b, *e));
                left -= 1;
            }
        }
        for e in f.blocks[b as usize].term.edges().filter(|e| e.to == lp.header) {
            if matches!(e.args[index], Op::V(v) if more.contains_key(&v)) {
                left -= 1;
            }
        }
    }
    let by = by.filter(|by| always && left == 0 && by.pays())?;
    Some(Plan { index, by, more })
}

/// Which of the values in `more` the instruction multiplies, or adds to another one if `sums`.
fn done<T>(i: &Inst, more: &Map<V, i64>, sums: Option<T>) -> Option<(V, By)> {
    if sums.is_none() {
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

fn apply(f: &mut Fun, cfg: &Cfg, l: u32, plan: &Plan) {
    let Plan { index, by, more } = plan;
    let sums = if let By::Start(_) = by { Some(()) } else { None };
    let header = cfg.loops[l as usize].header;
    let inside: Vec<B> = cfg.rpo.iter().copied().filter(|b| cfg.in_loop(*b, l)).collect();
    // The results for the variable and a constant more, by how much more.
    let q = f.fresh();
    for b in inside {
        // Nothing needs the variable and a constant more any longer.
        f.blocks[b as usize].insts.retain(|i| !i.dst().is_some_and(|d| more.contains_key(&d)));
        for i in &mut f.blocks[b as usize].insts {
            if let Some((v, _)) = done(i, more, sums) {
                if let (Some(c), Some(dst)) = (more.get(&v), i.dst()) {
                    *i = Inst::Bin { op: BinOp::Add, dst, a: Op::V(q), b: Op::I(by.more(*c)) };
                }
            }
        }
    }
    let mut entries: Vec<B> = cfg.preds[header as usize].to_vec();
    entries.sort_unstable();
    entries.dedup();
    for p in entries {
        for k in 0..f.blocks[p as usize].term.edges().count() {
            let Some(e) = f.blocks[p as usize].term.edges().nth(k).filter(|e| e.to == header) else { continue };
            let arg = e.args[*index];
            let (at, new) = match arg {
                Op::I(c) if sums.is_none() => (p, Op::I(by.more(c))),
                Op::V(v) if more.contains_key(&v) && cfg.in_loop(p, l) => {
                    let dst = f.fresh();
                    let add = Inst::Bin { op: BinOp::Add, dst, a: Op::V(q), b: Op::I(by.more(more[&v])) };
                    f.blocks[p as usize].insts.push(add);
                    (p, Op::V(dst))
                }
                a => {
                    // Only on this way.
                    let at = if matches!(f.blocks[p as usize].term, Term::Jmp(_)) { p } else { between(f, p, k) };
                    let dst = f.fresh();
                    f.blocks[at as usize].insts.push(by.inst(dst, a));
                    (at, Op::V(dst))
                }
            };
            let k = if at == p { k } else { 0 };
            f.blocks[at as usize].term.edges_mut().nth(k).expect("the edge").args[*index] = new;
        }
    }
    f.blocks[header as usize].params[*index] = q;
}

/// A new block on edge `k` out of `p`.
fn between(f: &mut Fun, p: B, k: usize) -> B {
    let new = f.blocks.len() as B;
    let e = f.blocks[p as usize].term.edges_mut().nth(k).expect("the edge");
    let old = std::mem::replace(e, Edge { to: new, args: Vec::new() });
    let rare = f.blocks[p as usize].rare;
    let at = f.add_block(Vec::new(), Vec::new(), Term::Jmp(old));
    f.blocks[at as usize].rare = rare;
    at
}

/// Returns whether anything changed.
pub(crate) fn run(f: &mut Fun) -> bool {
    let mut changed = false;
    if !f.blocks.iter().flat_map(|b| &b.insts).any(|i| product(i).is_some_and(|(_, by)| by.pays())) {
        return false;
    }
    let mut tried: Vec<(B, usize)> = Vec::new();
    loop {
        let cfg = Cfg::new(f);
        if cfg.loops.is_empty() {
            return changed;
        }
        let uses = count_uses(f);
        let mut found = None;
        'all: for l in 0..cfg.loops.len() as u32 {
            let h = cfg.loops[l as usize].header;
            for index in 0..f.blocks[h as usize].params.len() {
                if tried.contains(&(h, index)) {
                    continue;
                }
                tried.push((h, index));
                if let Some(p) = plan(f, &cfg, l, index, &uses, None) {
                    found = Some((h, l, p));
                    break 'all;
                }
            }
        }
        let Some((h, l, p)) = found else { return changed };
        apply(f, &cfg, l, &p);
        changed = true;
        // The loops may have other numbers now.
        let cfg = Cfg::new(f);
        let l = cfg.loop_of[h as usize];
        if let Some(p) = plan(f, &cfg, l, p.index, &count_uses(f), Some(&def_blocks(f))) {
            apply(f, &cfg, l, &p);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Addr, Cc, Cond};

    /// `loop (p = first, n) { store(p * factor); if n < 0 { continue(p + 1, n) } else { continue(n, n) } }`, with
    /// `more` in each turn, a way out, and the product behind a condition unless `always`.
    fn interpreter(factor: i64, always: bool, more: impl Fn(V, V) -> Vec<Inst>) -> Fun {
        let mut f = Fun::default();
        let [first, n, p, m, product, next] = [0; 6].map(|_| f.fresh());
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
}
