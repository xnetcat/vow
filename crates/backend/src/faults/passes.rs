//! Mistakes of the passes of the optimiser, for the tests that count how many of them `vow_validate::passes` finds: a rule that is wrong in the
//! pass that has it (`slip!` there), and [`left`], which does to what the passes leave what a wrong pass would.

use super::{here, Fault, PLAN};
use crate::mir::{BinOp, Cc, Cfg, Cond, Elem, Fun, Inst, Op, RtFn, Term};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slip {
    // Rules.
    /// The multiplier for a division by a constant is one too large, for numbers with a sign and for those without.
    Magic,
    UnsignedMagic,
    /// It shifts by one more.
    MagicShift,
    /// The step for negative numbers is left out.
    Sign,
    /// A number that may be negative is divided by a power of two as one that is not.
    Bias,
    /// What is taken for a dividend that is never negative may be.
    Range,
    /// `x * k` is made of the wrong shifts and sums.
    Multiply,
    /// Two addresses are apart that have a byte in common.
    Apart,
    /// A load gets what a store put there, though another one may have written over it since.
    Forward,
    /// Nothing is forgotten at a call that writes.
    Called,
    /// A comparison that an earlier branch has decided comes out the other way.
    Decided,
    /// `x < k` without a sign for one with a sign.
    Unsigned,
    /// Of `x <= k` the number next to it is taken on the wrong side.
    Next,
    /// `!(a < b)` of floats is `b <= a`.
    Nan,
    /// The two values of a choice that was a branch change places.
    Convert,
    /// One computation behind a join takes the operands of one of the ways, which has others.
    Merge,
    /// A jump past a test goes to the other side.
    Thread,
    /// A jump table begins with the wrong number.
    Table,
    /// A load moves in front of a loop that writes.
    HoistWrites,
    /// One moves in front of a loop from behind a test in it.
    HoistTest,
    /// A sum and a load are one instruction, though there is a store between them.
    Fold,
    /// A loop that is written out has one turn less.
    Unroll,
    /// The two lanes of a pair change places.
    Pair,
    /// An address that is counted along takes another step.
    Step,
    /// The length in front of a loop is read from another place.
    Length,
    /// A store is left out that nothing writes over.
    Overwritten,
    /// A jump table says that it has an edge for each number.
    Exact,
    /// A sum that was on one side of a branch ends the program on the other one, too.
    Ungated,
    // What is left by a pass that does something wrong.
    /// A store is missing, or a load that is behind another store is in front of it.
    Store,
    Before,
    /// Two stores change places that may be to the same address.
    Order,
    /// A load moves in front of the branch that it is behind.
    Early,
    /// A call is missing, or there twice, or has its first two arguments exchanged.
    Call,
    Again,
    Arguments,
    /// A sum goes on that has to end the program if it does not fit.
    Fits,
    /// The two sides of a branch change places.
    Sides,
    /// It asks for something else: `<=` for `<`.
    Asks,
    /// Two arguments of an edge change places, or one is another value.
    Swapped,
    Argument,
    /// The exit of a loop leads back into it.
    Exit,
    /// A constant is another one, a sum a difference.
    Constant,
    Operation,
    /// A load or a store is 8 bytes further, or has fewer bytes.
    Address,
    Width,
    /// The function returns another value.
    Return,
    /// It ends the program with another status or message.
    Status,
    /// The memory is said to be filled further than it was.
    Routine,
    // What the review of the checker found that it did not see.
    /// A loop is left where it may go on.
    Once,
    /// The low word of a multiplier above 2^64 is a number without a sign, as the one that says so is not.
    LowWord,
    /// A store is in front of the question whether it is in the memory, or of the branch that it is behind.
    Unasked,
    Ahead,
    /// One computation for two, though no way leads through both.
    Elsewhere,
    /// Nobody says that a function writes.
    Writes,
    /// No parameter of a function, or no result, is said to be below 0.
    Params,
    Results,
}

impl Slip {
    /// It is made before the passes that are compared, and they rely on it.
    pub(crate) fn is_early(self) -> bool {
        matches!(self, Slip::Writes | Slip::Params | Slip::Results)
    }
}

/// Those of the review. Each needs a program for it.
pub const REVIEW: [Slip; 8] =
    [Slip::Once, Slip::LowWord, Slip::Unasked, Slip::Ahead, Slip::Elsewhere, Slip::Writes, Slip::Params, Slip::Results];

pub const SLIPS: [Slip; 48] = {
    use Slip::*;
    [
        Magic,
        UnsignedMagic,
        MagicShift,
        Sign,
        Bias,
        Range,
        Multiply,
        Apart,
        Forward,
        Called,
        Decided,
        Unsigned,
        Next,
        Nan,
        Convert,
        Merge,
        Thread,
        Table,
        HoistWrites,
        HoistTest,
        Fold,
        Unroll,
        Pair,
        Step,
        Length,
        Overwritten,
        Exact,
        Ungated,
        Store,
        Before,
        Order,
        Early,
        Call,
        Again,
        Arguments,
        Fits,
        Sides,
        Asks,
        Swapped,
        Argument,
        Exit,
        Constant,
        Operation,
        Address,
        Width,
        Return,
        Status,
        Routine,
    ]
};

/// Those of rules that find nothing to do in the programs of the tests, or (`Next`) in one place of all of them, since the passes over the whole
/// program have done it before the copy is made. The test below gives them something to do.
pub const RARE: [Slip; 9] =
    [Slip::Table, Slip::Unsigned, Slip::Apart, Slip::Overwritten, Slip::Fold, Slip::Step, Slip::Next, Slip::Exact, Slip::Ungated];

fn slips(s: Slip) -> bool {
    here(Fault::Pass(s))
}

/// The mistakes in the graph that goes to the register allocator. Nothing of the passes comes behind it.
pub(crate) fn left(f: &mut Fun) {
    graph(f);
    super::compared(false);
}

/// [`Slip::Writes`]
pub(crate) fn quiet(all: &mut [crate::mopt::Effects]) {
    for e in all.iter_mut().filter(|e| e.writes) {
        e.writes = !slip!(Writes);
    }
}

fn graph(f: &mut Fun) {
    let Some(Fault::Pass(slip)) = PLAN.get().0 else { return };
    let cfg = Cfg::new(f);
    let n = f.blocks.len();
    let reached: Vec<usize> = (0..n).filter(|b| cfg.reachable(*b as u32)).collect();
    match slip {
        Slip::Early => {
            for &b in &reached {
                let [p] = cfg.preds[b][..] else { continue };
                let Some(k) = f.blocks[b].insts.iter().position(|i| matches!(i, Inst::Load { .. })) else { continue };
                let mut own = false;
                let before = &f.blocks[b].insts[..k];
                f.blocks[b].insts[k].uses(|v| {
                    own |= f.blocks[b].params.contains(&v);
                    before.iter().for_each(|i| i.defs(|d| own |= d == v));
                });
                let alone = matches!(f.blocks[p as usize].term, Term::Br { .. }) && !before.iter().any(Inst::effect);
                if !own && alone && slips(slip) {
                    let i = f.blocks[b].insts.remove(k);
                    f.blocks[p as usize].insts.push(i);
                }
            }
        }
        Slip::Ahead => {
            for &b in &reached {
                let [p] = cfg.preds[b][..] else { continue };
                let alone = matches!(f.blocks[p as usize].term, Term::Br { .. }) && f.blocks[b].params.is_empty();
                let store = |i: &Inst| matches!(i, Inst::Store { .. } | Inst::StoreAs { .. });
                let Some(k) = f.blocks[b].insts.iter().position(store) else { continue };
                if alone && !f.blocks[b].insts[..k].iter().any(Inst::effect) && slips(slip) {
                    let all: Vec<Inst> = f.blocks[b].insts.drain(..=k).collect();
                    f.blocks[p as usize].insts.extend(all);
                }
            }
        }
        Slip::Elsewhere => {
            for (&b, &c) in reached.iter().flat_map(|b| reached.iter().map(move |c| (b, c))) {
                if cfg.dominates(b as u32, c as u32) || cfg.dominates(c as u32, b as u32) {
                    continue;
                }
                let twin = |i: &Inst| {
                    let Inst::Bin { op, dst, a, b: y } = i else { return None };
                    f.blocks[b].insts.iter().find_map(|j| match j {
                        Inst::Bin { op: o, dst: d, a: p, b: q } if (o, p, q) == (op, a, y) => {
                            Some(Inst::Copy { dst: *dst, src: Op::V(*d) })
                        }
                        _ => None,
                    })
                };
                let found = f.blocks[c].insts.iter().zip(0..).find_map(|(i, k)| twin(i).map(|i| (k, i)));
                if let Some((k, i)) = found.filter(|_| slips(slip)) {
                    f.blocks[c].insts[k] = i;
                }
            }
        }
        Slip::Exit | Slip::Once => {
            for &b in &reached {
                let l = cfg.loop_of[b];
                if l == crate::mir::NONE {
                    continue;
                }
                if let Term::Br { t, f: e, .. } = &mut f.blocks[b].term {
                    let (inside, outside) = (cfg.in_loop(t.to, l), cfg.in_loop(e.to, l));
                    if inside != outside && slips(slip) {
                        let to = if inside == (slip == Slip::Exit) { t.clone() } else { e.clone() };
                        f.blocks[b].term = Term::Jmp(to);
                    }
                }
            }
        }
        _ => {
            for &b in &reached {
                let block = &mut f.blocks[b];
                insts(slip, &mut block.insts);
                term(slip, &mut block.term);
            }
        }
    }
}

fn insts(slip: Slip, all: &mut Vec<Inst>) {
    let mut k = 0;
    while k < all.len() {
        let next = all.get(k + 1).cloned();
        match (slip, &mut all[k]) {
            (Slip::Store, Inst::Store { .. } | Inst::StoreAs { .. }) | (Slip::Call, Inst::Call { .. }) => {
                let gives = matches!(&all[k], Inst::Call { rets, .. } if !rets.is_empty());
                if !gives && slips(slip) {
                    all.remove(k);
                    continue;
                }
            }
            (Slip::Before, Inst::Store { .. }) => {
                // The next load that nothing keeps where it is.
                let to = (k + 1..all.len()).take(8).find(|j| matches!(all[*j], Inst::Load { .. }));
                let Some(j) = to else {
                    k += 1;
                    continue;
                };
                let mut stays = false;
                all[j].uses(|v| all[k..j].iter().for_each(|i| i.defs(|d| stays |= d == v)));
                if !stays && slips(slip) {
                    let load = all.remove(j);
                    all.insert(k, load);
                    k += 1;
                }
            }
            (Slip::Unasked, Inst::Check { .. }) => {
                let others = |i: &Inst| i.effect() || matches!(i, Inst::Check { .. } | Inst::Store { .. } | Inst::StoreAs { .. });
                let to = all[k + 1..].iter().position(others).map(|j| k + 1 + j);
                let store = to.filter(|j| matches!(all[*j], Inst::Store { .. } | Inst::StoreAs { .. }));
                if let Some(j) = store.filter(|_| slips(slip)) {
                    let question = all.remove(k);
                    all.insert(j, question);
                }
            }
            (Slip::Order, Inst::Store { addr, wide, .. }) => {
                if let Some(Inst::Store { addr: other, wide: too, .. }) = &next {
                    let [n, m] = [*wide, *too].map(|wide| if wide { 8 } else { 1 });
                    let near = (other.base, other.index, other.shift) == (addr.base, addr.index, addr.shift);
                    let apart = near && (other.disp >= addr.disp + n || addr.disp >= other.disp + m);
                    if !apart && slips(slip) {
                        all.swap(k, k + 1);
                    }
                }
            }
            (Slip::Again, Inst::Call { rets, .. }) if rets.is_empty() => {
                if slips(slip) {
                    let twice = all[k].clone();
                    all.insert(k, twice);
                    k += 1;
                }
            }
            (Slip::Arguments, Inst::Call { args, .. }) if args.len() > 1 && args[0] != args[1] => {
                if slips(slip) {
                    args.swap(0, 1);
                }
            }
            (Slip::Fits, Inst::Fits { .. }) => {
                if slips(slip) {
                    all.remove(k);
                    continue;
                }
            }
            (Slip::Fits, Inst::Exact { op, dst, a, b, .. }) => {
                if slips(slip) {
                    all[k] = Inst::Bin { op: *op, dst: *dst, a: *a, b: *b };
                }
            }
            (Slip::Constant, Inst::Bin { b: Op::I(c), .. }) => {
                if slips(slip) {
                    *c = c.wrapping_add(1);
                }
            }
            (Slip::Operation, Inst::Bin { op, .. }) => {
                let other = match *op {
                    BinOp::Add => BinOp::Sub,
                    BinOp::Sub => BinOp::Add,
                    BinOp::And => BinOp::Or,
                    BinOp::Or | BinOp::Xor => BinOp::And,
                    BinOp::ShrU => BinOp::ShrS,
                    BinOp::ShrS => BinOp::ShrU,
                    other => other,
                };
                if other != *op && slips(slip) {
                    *op = other;
                }
            }
            (
                Slip::Address,
                Inst::Load { addr, .. } | Inst::Store { addr, .. } | Inst::LoadAs { addr, .. } | Inst::StoreAs { addr, .. },
            ) => {
                if slips(slip) {
                    addr.disp += 8;
                }
            }
            (Slip::Width, Inst::Load { wide: wide @ true, .. } | Inst::Store { wide: wide @ true, .. }) => {
                if slips(slip) {
                    *wide = false;
                }
            }
            (Slip::Width, Inst::StoreAs { elem: elem @ (Elem::I32 | Elem::U32), .. }) => {
                if slips(slip) {
                    *elem = Elem::I16;
                }
            }
            (Slip::Nan, Inst::Set { cond, .. } | Inst::Select { cond, .. }) => nan(cond),
            (Slip::Asks, Inst::Set { cond, .. } | Inst::Select { cond, .. }) => asks(&mut cond.cc),
            (Slip::Routine, Inst::Rt { f: RtFn::Fill | RtFn::PrintBytes, args, .. }) if slips(slip) => args.swap(0, 1),
            _ => {}
        }
        k += 1;
    }
}

fn asks(cc: &mut Cc) {
    let other = match *cc {
        Cc::E => Cc::Ne,
        Cc::Ne => Cc::E,
        Cc::L => Cc::Le,
        Cc::Le => Cc::L,
        Cc::G => Cc::Ge,
        Cc::Ge => Cc::G,
        Cc::UL => Cc::ULe,
        Cc::ULe => Cc::UL,
        Cc::UG => Cc::UGe,
        Cc::UGe => Cc::UG,
        Cc::FEq => Cc::FNe,
        Cc::FNe => Cc::FEq,
        Cc::FLt => Cc::FLe,
        Cc::FLe => Cc::FLt,
        Cc::FNlt => Cc::FNle,
        Cc::FNle => Cc::FNlt,
    };
    if slips(Slip::Asks) {
        *cc = other;
    }
}

fn nan(c: &mut Cond) {
    let other = match c.cc {
        Cc::FLt => Cc::FNle,
        Cc::FNle => Cc::FLt,
        Cc::FLe => Cc::FNlt,
        Cc::FNlt => Cc::FLe,
        _ => return,
    };
    if slips(Slip::Nan) {
        *c = Cond { cc: other, a: c.b, b: c.a, ..*c };
    }
}

fn term(slip: Slip, t: &mut Term) {
    match (slip, &mut *t) {
        (Slip::Nan, Term::Br { cond, .. }) => nan(cond),
        (Slip::Asks, Term::Br { cond, .. }) => asks(&mut cond.cc),
        (Slip::Sides, Term::Br { t, f, .. }) => {
            if t != f && slips(slip) {
                std::mem::swap(t, f);
            }
        }
        (Slip::Sides, Term::Switch { edges, .. }) => {
            if edges[0] != edges[1] && slips(slip) {
                edges.swap(0, 1);
            }
        }
        (Slip::Swapped, t) => {
            for e in t.edges_mut() {
                if e.args.len() > 1 && e.args[0] != e.args[1] && slips(slip) {
                    e.args.swap(0, 1);
                }
            }
        }
        (Slip::Argument, t) => {
            for e in t.edges_mut() {
                for a in &mut e.args {
                    if matches!(a, Op::V(_) | Op::I(_)) && slips(slip) {
                        *a = Op::I(1);
                    }
                }
            }
        }
        (Slip::Return, Term::Ret(vals)) => {
            for v in vals {
                if matches!(v, Op::V(_) | Op::I(_)) && slips(slip) {
                    *v = Op::I(77);
                }
            }
        }
        (Slip::Status, Term::Exit(v)) if slips(slip) => *v = Op::I(3),
        _ => {}
    }
}

/// The mistakes of [`RARE`]: here a graph goes straight to the pass.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::faults::with;
    use crate::mir::{Addr, Edge, B, V};
    use crate::mopt;

    const P: V = 0;
    const Q: V = 1;

    fn to(to: B, args: &[Op]) -> Edge {
        Edge { to, args: args.to_vec() }
    }

    /// A function of the values 0 and 1, whose blocks may use those below 10.
    fn function(blocks: Vec<(Vec<V>, Vec<Inst>, Term)>) -> Fun {
        let mut f = Fun::default();
        for _ in 0..10 {
            f.fresh();
        }
        f.params = vec![P, Q];
        blocks.into_iter().for_each(|(params, insts, term)| {
            f.add_block(params, insts, term);
        });
        f
    }

    fn store(base: V, disp: i64, val: Op) -> Inst {
        Inst::Store { wide: true, addr: Addr { disp, ..Addr::of(Op::V(base)) }, val }
    }

    fn load(dst: V, base: V, disp: i64) -> Inst {
        Inst::Load { wide: true, dst, addr: Addr { disp, ..Addr::of(Op::V(base)) } }
    }

    fn wide(base: V) -> Addr {
        Addr::of(Op::V(base))
    }

    fn less(a: V, k: i64) -> Cond {
        Cond::cmp(Cc::L, Op::V(a), Op::I(k))
    }

    /// `v` is `k`: 1 for the block 10, or 2 more, and so on.
    fn cases() -> Fun {
        let mut blocks: Vec<_> = (0..6)
            .map(|k| {
                (
                    vec![],
                    vec![],
                    Term::Br { cond: Cond::cmp(Cc::E, Op::V(P), Op::I(k)), t: to(7, &[Op::I(100 + k)]), f: to(k as B + 1, &[]) },
                )
            })
            .collect();
        blocks.push((vec![], vec![], Term::Ret(vec![Op::V(Q)])));
        blocks.push((vec![2], vec![], Term::Ret(vec![Op::V(2)])));
        function(blocks)
    }

    fn between() -> Fun {
        let asks = |cond, t| (vec![], vec![], Term::Br { cond, t: to(t, &[]), f: to(3, &[]) });
        function(vec![
            asks(less(P, 5).negate(), 1),
            asks(less(P, 90), 2),
            (vec![], vec![], Term::Ret(vec![Op::V(Q)])),
            (vec![], vec![], Term::Ret(vec![Op::I(7)])),
        ])
    }

    /// A sum that has to fit, on one side of a branch.
    fn gated() -> Fun {
        let (a, b) = (Op::V(Q), Op::V(P));
        let sum = vec![Inst::Fits { op: BinOp::Add, a, b, text: 64 }, Inst::Bin { op: BinOp::Add, dst: 3, a, b }];
        function(vec![
            (vec![], vec![], Term::Br { cond: less(P, 5), t: to(1, &[]), f: to(2, &[Op::V(Q)]) }),
            (vec![], sum, Term::Jmp(to(2, &[Op::V(3)]))),
            (vec![2], vec![store(P, 0, Op::V(2)), load(4, Q, 0)], Term::Ret(vec![Op::V(4)])),
        ])
    }

    /// Two questions that differ in one number. The rule says which questions are the same.
    fn at_most() -> Fun {
        let set = |dst, cc| Inst::Set { dst, cond: Cond::cmp(cc, Op::V(P), Op::I(7)) };
        function(vec![(vec![], vec![set(2, Cc::L), set(3, Cc::Le)], Term::Ret(vec![Op::V(2), Op::V(3)]))])
    }

    fn one(insts: Vec<Inst>, result: V) -> Fun {
        function(vec![(vec![], insts, Term::Ret(vec![Op::V(result)]))])
    }

    /// The number of a record of 24 bytes, which is one more in most turns.
    fn counted() -> Fun {
        let bin = |op, dst, a, k| Inst::Bin { op, dst, a: Op::V(a), b: Op::I(k) };
        function(vec![
            (vec![], vec![], Term::Jmp(to(1, &[Op::V(P), Op::V(Q)]))),
            (vec![2, 3], vec![], Term::Br { cond: less(3, 99), t: to(2, &[]), f: to(3, &[]) }),
            (
                vec![],
                vec![bin(BinOp::Mul, 4, 2, 24), load(5, 4, 4096), bin(BinOp::Add, 6, 2, 1)],
                Term::Br { cond: less(5, 0), t: to(1, &[Op::V(6), Op::V(5)]), f: to(1, &[Op::V(5), Op::V(5)]) },
            ),
            (vec![], vec![], Term::Ret(vec![Op::V(3)])),
        ])
    }

    /// The sum is behind the store.
    fn folds() -> Fun {
        let sum = Inst::Bin { op: BinOp::Add, dst: 3, a: Op::V(Q), b: Op::V(2) };
        one(vec![Inst::Load { wide: true, dst: 2, addr: wide(P) }, Inst::Store { wide: true, addr: wide(Q), val: Op::I(5) }, sum], 3)
    }

    #[test]
    fn a_wrong_rule_is_found_where_no_program_needs_it() {
        let simplify = |f: &mut Fun| mopt::simplify(f, &[]);
        let fold = |f: &mut Fun| mopt::fold_memory(f);
        type Case = (Slip, fn() -> Fun, fn(&mut Fun));
        let all: [Case; 9] = [
            (Slip::Table, cases, simplify),
            (Slip::Unsigned, between, simplify),
            // The second store changes half of what the first one wrote.
            (Slip::Apart, || one(vec![store(P, 0, Op::V(Q)), store(P, 4, Op::I(-1)), load(2, P, 0)], 2), simplify),
            (Slip::Overwritten, || one(vec![store(P, 0, Op::V(Q)), load(2, P, 4), store(P, 0, Op::I(1))], 2), crate::unroll::overwritten),
            (Slip::Fold, folds, fold),
            (Slip::Step, counted, |f| assert!(crate::strength::run(f))),
            (Slip::Next, at_most, simplify),
            (Slip::Exact, cases, simplify),
            (Slip::Ungated, gated, simplify),
        ];
        assert!(all.iter().map(|x| x.0).eq(RARE));
        for (slip, make, pass) in all {
            let check = |at| {
                with(Fault::Pass(slip), at, || {
                    let mut f = make();
                    crate::passes::start(&mut f, &[], 0);
                    crate::faults::compared(true);
                    pass(&mut f);
                    crate::faults::compared(false);
                    crate::passes::check(&f, &Cfg::new(&f), &crate::a64low::ARM64, false).map(|p| p.expect("it was compared"))
                })
            };
            let (right, places) = check(usize::MAX);
            // Two questions that become one are not followed: the other way out of it is two ways of the graph as it was. A function where that
            // happens behind the copy is made again with fewer passes, whether the rule is right or wrong.
            assert_eq!(right.is_err(), slip == Slip::Unsigned, "{slip:?}: {:?}", right.err());
            assert!(places > 0, "{slip:?}: the rule is not used");
            assert!((0..places).any(|at| check(at).0.is_err()), "{slip:?} is not found");
        }
    }
}
