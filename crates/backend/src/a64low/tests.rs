//! The passes against the meaning of the instructions: random functions give the same numbers
//! before and after them, and every form comes from some operation.

use super::*;
use crate::mir::{Block, Edge};
use std::collections::BTreeMap;

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize % n
    }

    fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())]
    }

    /// The numbers at which something changes: few bits, masks, what an immediate holds or not.
    fn number(&mut self) -> i64 {
        let k = self.below(64) as u32;
        match self.below(9) {
            0 => self.below(5) as i64 - 2,
            1 => 1 << k,
            2 => (1u64 << k).wrapping_sub(1) as i64,
            3 => !(1 << k),
            4 => self.pick(&[i64::MIN, i64::MAX, 4095, 4096, 4097, -4095, -4096, -4097, 0xFFF_000, 0x1_000_000, 255, 0xFF00]),
            5 => 63 - k as i64,
            6 => (1i64 << k).wrapping_neg(),
            _ => (self.below(1 << 31) as i64) << 33 ^ (self.below(1 << 31) as i64) << 13 ^ self.below(1 << 31) as i64,
        }
    }
}

const BINS: [BinOp; 10] =
    [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::Shl, BinOp::ShrU, BinOp::ShrS, BinOp::Rotl];
const CCS: [Cc; 10] = [Cc::E, Cc::Ne, Cc::L, Cc::Ge, Cc::Le, Cc::G, Cc::UL, Cc::UGe, Cc::ULe, Cc::UG];

fn shift(shift: Shift, x: i64, by: u8) -> i64 {
    match shift {
        Shift::Lsl => x << by,
        Shift::Lsr => (x as u64 >> by) as i64,
        Shift::Asr => x >> by,
        Shift::Ror => x.rotate_right(by.into()),
    }
}

/// The lowest `width` bits of `x`, with zeros or copies of the last one above.
fn field(signed: bool, x: i64, width: u8) -> i64 {
    let up = 64 - width;
    if signed {
        x << up >> up
    } else {
        ((x as u64) << up >> up) as i64
    }
}

/// What the comment at each [`ArmOp`] says.
fn arm(op: ArmOp, [a, b, c, d]: [i64; 4]) -> i64 {
    match op {
        ArmOp::Memory => unreachable!("not an operation on numbers"),
        ArmOp::Pointer => a.wrapping_add(b),
        ArmOp::MulAdd => c.wrapping_add(a.wrapping_mul(b)),
        ArmOp::MulSub => c.wrapping_sub(a.wrapping_mul(b)),
        ArmOp::MulHigh => ((i128::from(a) * i128::from(b)) >> 64) as i64,
        ArmOp::Shifted { op, not, shift: s, by } => {
            let b = shift(s, b, by);
            op.eval(a, if not { !b } else { b })
        }
        ArmOp::Extract { signed, from, width } => {
            assert!(width > 0 && from + width <= 64);
            field(signed, (a as u64 >> from) as i64, width)
        }
        ArmOp::Insert { signed, to, width } => {
            assert!(width > 0 && to + width <= 64);
            field(signed, a, width) << to
        }
        ArmOp::Choose { test, cc, other } => match (holds(test, cc, a, b), other) {
            (true, _) => c,
            (false, Else::Same) => d,
            (false, Else::Inc) => d.wrapping_add(1),
            (false, Else::Inv) => !d,
            (false, Else::Neg) => d.wrapping_neg(),
        },
    }
}

fn holds(test: bool, cc: Cc, a: i64, b: i64) -> bool {
    if test {
        cc.eval(a & b, 0)
    } else {
        cc.eval(a, b)
    }
}

fn at(values: &BTreeMap<V, i64>, o: Op) -> i64 {
    match o {
        Op::V(v) => values[&v],
        Op::I(k) => k,
        Op::F(_) => unreachable!("only integers"),
    }
}

/// What the function returns for these parameters. It has one block.
fn run(f: &Fun, params: &[i64]) -> Vec<i64> {
    let mut values: BTreeMap<V, i64> = f.params.iter().copied().zip(params.iter().copied()).collect();
    compute(&f.blocks[0].insts, &mut values);
    let Term::Ret(rets) = &f.blocks[0].term else { unreachable!() };
    rets.iter().map(|o| at(&values, *o)).collect()
}

fn compute(insts: &[Inst], values: &mut BTreeMap<V, i64>) {
    for i in insts {
        let at = |o: Op| at(values, o);
        let cond = |c: &Cond| holds(c.test, c.cc, at(c.a), at(c.b));
        let x = match i {
            Inst::Bin { op, a, b, .. } => op.eval(at(*a), at(*b)),
            Inst::MulHi { a, k, .. } => arm(ArmOp::MulHigh, [at(*a), *k, 0, 0]),
            Inst::Lea { addr, .. } => at(addr.base).wrapping_add(at(addr.index) << addr.shift).wrapping_add(addr.disp),
            Inst::Set { cond: c, .. } => cond(c).into(),
            Inst::Select { cond: c, t, f, .. } => at(if cond(c) { *t } else { *f }),
            Inst::Const { val, .. } => *val,
            Inst::Copy { src, .. } => at(*src),
            Inst::Arm { op, args, .. } => arm(*op, args.map(at)),
            _ => unreachable!("{i:?}"),
        };
        values.insert(i.dst().expect("a result"), x);
    }
}

const PARAMS: u32 = 3;

/// Operations on the parameters and on each other. Every value that no other one uses is a result,
/// so most of the others are used once and can become a part of what uses them.
fn random(rng: &mut Rng) -> Fun {
    let mut f = Fun::default();
    f.params = (0..PARAMS).collect();
    f.nv = PARAMS;
    let mut insts = Vec::new();
    let mut unused: Vec<V> = Vec::new();
    for _ in 0..2 + rng.below(8) {
        let mut operand = |rng: &mut Rng, constant: usize| {
            if rng.below(100) < constant {
                return Op::I(rng.number());
            }
            if !unused.is_empty() && rng.below(4) > 0 {
                let k = rng.below(unused.len());
                return Op::V(unused.swap_remove(k));
            }
            Op::V(rng.below(PARAMS as usize) as V)
        };
        let mut cond = |rng: &mut Rng| {
            let left = if rng.below(8) == 0 { 100 } else { 0 };
            Cond { test: rng.below(3) == 0, cc: rng.pick(&CCS), a: operand(rng, left), b: operand(rng, 50) }
        };
        let dst = f.nv;
        let i = match rng.below(15) {
            0 | 1 => Inst::Set { dst, cond: cond(rng) },
            2 | 3 => {
                let cond = cond(rng);
                Inst::Select { dst, cond, t: operand(rng, 30), f: operand(rng, 30) }
            }
            4 => Inst::MulHi { dst, a: operand(rng, 5), k: rng.number() },
            5 => {
                let addr = Addr { base: operand(rng, 10), index: operand(rng, 10), shift: rng.below(4) as u8, disp: rng.number() };
                Inst::Lea { dst, addr }
            }
            // What a choice can do to its second value, which chance alone makes too seldom.
            6 => Inst::Bin { op: BinOp::Sub, dst, a: Op::I(0), b: operand(rng, 0) },
            7 => Inst::Bin { op: BinOp::Xor, dst, a: operand(rng, 0), b: Op::I(-1) },
            8 => Inst::Bin { op: BinOp::Add, dst, a: operand(rng, 0), b: Op::I(1) },
            _ => {
                let op = rng.pick(&BINS);
                let left = if rng.below(6) == 0 { 100 } else { 0 };
                let shifts = matches!(op, BinOp::Shl | BinOp::ShrU | BinOp::ShrS | BinOp::Rotl);
                Inst::Bin { op, dst, a: operand(rng, left), b: operand(rng, if shifts { 90 } else { 40 }) }
            }
        };
        insts.push(i);
        unused.push(dst);
        f.nv += 1;
    }
    let rets = unused.into_iter().map(Op::V).collect();
    f.blocks.push(Block { params: vec![], insts, term: Term::Ret(rets), rare: false, was: crate::passes::Was::Nothing });
    f
}

/// The name of a form without its numbers.
fn form(op: ArmOp) -> String {
    match op {
        ArmOp::Shifted { op, not, shift, .. } => format!("{op:?} {shift:?} {not}"),
        ArmOp::Extract { signed, .. } => format!("Extract {signed}"),
        ArmOp::Insert { signed, .. } => format!("Insert {signed}"),
        ArmOp::Choose { test, other, .. } => format!("Choose {test} {other:?}"),
        op => format!("{op:?}"),
    }
}

#[test]
fn the_forms_do_what_the_operations_did() {
    let mut rng = Rng(0x1234_5678_9ABC_DEF1);
    let mut forms: BTreeMap<String, usize> = BTreeMap::new();
    for n in 0..60_000 {
        let before = random(&mut rng);
        let mut after = before.clone();
        // As in `mopt::finish`: legal first, then joined, and what that needs again.
        legalize(&mut after);
        combine(&mut after);
        legalize(&mut after);
        mir::verify(&after, "after the passes");
        let tuples: Vec<[i64; 3]> = (0..12).map(|_| std::array::from_fn(|_| rng.number())).collect();
        for t in &tuples {
            assert_eq!(run(&after, t), run(&before, t), "{n}: {t:x?}\n{:#?}\n{:#?}", before.blocks, after.blocks);
        }
        for i in &after.blocks[0].insts {
            legal(i);
            if let Inst::Arm { op, .. } = i {
                *forms.entry(form(*op)).or_default() += 1;
            }
        }
    }
    let shifted = |ops: &[BinOp], shifts: &[Shift]| -> Vec<String> {
        ops.iter().flat_map(|op| shifts.iter().map(move |s| format!("{op:?} {s:?} false"))).collect()
    };
    let mut want: Vec<String> =
        ["MulAdd", "MulSub", "MulHigh", "Extract false", "Extract true", "Insert false", "Insert true"].map(String::from).into();
    want.extend(shifted(&[BinOp::Add, BinOp::Sub], &[Shift::Lsl, Shift::Lsr, Shift::Asr]));
    want.extend(shifted(&[BinOp::And, BinOp::Or, BinOp::Xor], &[Shift::Lsl, Shift::Lsr, Shift::Asr, Shift::Ror]));
    want.extend(["And", "Or", "Xor"].map(|op| format!("{op} Lsl true")));
    want.extend(["Inc", "Inv", "Neg"].iter().flat_map(|o| [true, false].map(|test| format!("Choose {test} {o}"))));
    let missing: Vec<_> = want.iter().filter(|w| forms.get(*w).is_none_or(|n| *n < 5)).collect();
    assert!(missing.is_empty(), "hardly ever made: {missing:?} of {forms:?}");
}

/// Constants are only where the instruction has a place for them.
fn legal(i: &Inst) {
    let constant = |o: Op| match o {
        Op::I(k) if k != 0 => Some(k),
        _ => None,
    };
    let register = |o: Op| assert_eq!(constant(o), None, "{i:?}");
    let cond = |c: &Cond| {
        if known(*c).is_none() {
            register(c.a);
            assert!(
                constant(c.b).is_none_or(|k| if c.test {
                    a64::bitmask(k as u64).is_some()
                } else {
                    a64::add_imm(k.unsigned_abs()).is_some()
                }),
                "{i:?}"
            );
        }
    };
    match i {
        Inst::Bin { op, a, b, .. } => {
            register(*a);
            let fits = |k: i64| match op {
                BinOp::Add | BinOp::Sub => a64::add_imm(k.unsigned_abs()).is_some(),
                BinOp::And | BinOp::Or => a64::bitmask(k as u64).is_some(),
                BinOp::Xor => k == -1 || a64::bitmask(k as u64).is_some(),
                BinOp::Mul => false,
                BinOp::Shl | BinOp::ShrU | BinOp::ShrS | BinOp::Rotl | BinOp::Rotl32 => true,
            };
            assert!(constant(*b).is_none_or(fits), "{i:?}");
        }
        Inst::Set { cond: c, .. } | Inst::Select { cond: c, .. } => cond(c),
        Inst::Arm { op, args, .. } => {
            let from = if let ArmOp::Choose { test, cc, .. } = *op {
                let c = Cond { test, cc, a: args[0], b: args[1] };
                assert_eq!(known(c), None, "{i:?}");
                cond(&c);
                2
            } else {
                0
            };
            args[from..].iter().for_each(|a| register(*a));
        }
        Inst::Const { .. } | Inst::Copy { .. } => {}
        _ => panic!("{i:?} is not an instruction of ARM64"),
    }
}

/// A comparison whose operands decide it is one the emitter has no flags for; it must not
/// take the wrong way, and one that they do not decide must not be taken for one.
#[test]
fn what_is_known_of_a_comparison_is_true() {
    let numbers = [i64::MIN, -4096, -1, 0, 1, 2, 4095, i64::MAX];
    for cc in CCS {
        for test in [false, true] {
            for a in numbers.map(Op::I).into_iter().chain([Op::V(0)]) {
                for b in numbers.map(Op::I).into_iter().chain([Op::V(1)]) {
                    let Some(outcome) = known(Cond { test, cc, a, b }) else { continue };
                    for x in numbers {
                        for y in numbers {
                            let at = |o: Op| {
                                if let Op::I(k) = o {
                                    k
                                } else if o == Op::V(0) {
                                    x
                                } else {
                                    y
                                }
                            };
                            assert_eq!(outcome, holds(test, cc, at(a), at(b)), "{cc:?} {test} {a:?} {b:?}");
                        }
                    }
                }
            }
        }
    }
}

/// `loop i { loop j { sum += c[1000 * i + j] } }`, where the address of the row is only computed
/// at the access: it does not change in the inner loop, so the constant moves out with it and the
/// access is one instruction.
#[test]
fn a_part_that_moves_out_of_a_loop_takes_the_constant_with_it() {
    let mut f = Fun::default();
    let (c, i, j, sum) = (f.fresh(), f.fresh(), f.fresh(), f.fresh());
    let (offset, row, dst, next, total, more) = (f.fresh(), f.fresh(), f.fresh(), f.fresh(), f.fresh(), f.fresh());
    f.params = vec![c];
    let v = Op::V;
    let jump = |to: B, args: &[Op]| Edge { to, args: args.to_vec() };
    let bin = |op, dst, a, b| Inst::Bin { op, dst, a: v(a), b };
    let less = |a| Cond { test: false, cc: Cc::L, a: v(a), b: Op::I(1000) };
    f.add_block(vec![], vec![], Term::Jmp(jump(1, &[Op::I(0), Op::I(0)])));
    f.add_block(vec![i, total], vec![], Term::Jmp(jump(2, &[Op::I(0), v(total)])));
    let access = |base: V| Inst::Load { wide: true, dst, addr: Addr { base: v(base), index: v(j), shift: 3, disp: 16 } };
    let body = vec![
        bin(BinOp::Mul, offset, i, Op::I(8000)),
        bin(BinOp::Add, row, c, v(offset)),
        access(row),
        bin(BinOp::Add, sum, dst, v(j)),
        bin(BinOp::Add, next, j, Op::I(1)),
    ];
    let done = f.fresh();
    f.add_block(vec![j, done], body, Term::Br { cond: less(next), t: jump(2, &[v(next), v(sum)]), f: jump(3, &[]) });
    f.add_block(
        vec![],
        vec![bin(BinOp::Add, more, i, Op::I(1))],
        Term::Br { cond: less(more), t: jump(1, &[v(more), v(sum)]), f: jump(4, &[]) },
    );
    f.add_block(vec![], vec![], Term::Ret(vec![v(sum)]));
    pointers(&mut f);
    let addresses: Vec<Addr> = f.blocks.iter().flat_map(|b| &b.insts).filter_map(Inst::access).map(|(a, _)| *a).collect();
    let [Addr { base: Op::V(base), index, shift: 3, disp: 0 }] = addresses[..] else { panic!("{addresses:?}") };
    assert_eq!(index, v(j));
    let constant = Inst::Arm { op: ArmOp::Pointer, dst: base, args: [Op::V(base - 1), Op::I(16), Op::I(0), Op::I(0)] };
    assert!(f.blocks[2].insts.contains(&constant), "{:?}", f.blocks[2].insts);
}

/// A loop with a variable to which something is added if a condition holds: the choice is then between that and zero, and the
/// same numbers come out. Where it is no gain (the sum is needed anyway, the variable is not what the next round gets, or
/// a constant would need a register) everything stays.
#[test]
fn what_is_added_is_chosen_first() {
    let (n, k, i, x, y, sum, new, next) = (0, 1, 2, 3, 4, 5, 6, 7);
    let v = Op::V;
    // The operation, whether the sum is what holds, whether the variable comes first, and what is in the way.
    let made = |op: BinOp, holds: bool, first: bool, cond: Cond, other: &str| {
        let mut f = Fun::default();
        (f.params, f.nv) = (vec![n, k], 8);
        let y = if other == "a constant" { Op::I(5) } else { v(y) };
        let (a, b) = if first { (v(x), y) } else { (y, v(x)) };
        let (t, e) = if holds { (v(sum), v(x)) } else { (v(x), v(sum)) };
        let body = vec![
            Inst::Bin { op: BinOp::Xor, dst: 4, a: v(i), b: v(k) },
            Inst::Bin { op, dst: sum, a, b },
            Inst::Select { dst: new, cond, t, f: e },
            Inst::Bin { op: BinOp::Add, dst: next, a: v(i), b: Op::I(1) },
        ];
        let again = Edge { to: 1, args: vec![v(next), if other == "not the next" { v(next) } else { v(new) }] };
        let out = Edge { to: 2, args: vec![] };
        f.add_block(vec![], vec![], Term::Jmp(Edge { to: 1, args: vec![Op::I(0), v(k)] }));
        f.add_block(vec![i, x], body, Term::Br { cond: Cond { test: false, cc: Cc::L, a: v(next), b: v(n) }, t: again, f: out });
        f.add_block(vec![], vec![], Term::Ret(if other == "needed" { vec![v(new), v(sum)] } else { vec![v(new)] }));
        f
    };
    let result = |f: &Fun, n: i64, k: i64| {
        let mut values = BTreeMap::from([(0, n), (1, k), (i, 0), (x, k)]);
        loop {
            compute(&f.blocks[1].insts, &mut values);
            let Term::Br { cond, t, .. } = &f.blocks[1].term else { unreachable!() };
            if !holds(cond.test, cond.cc, at(&values, cond.a), at(&values, cond.b)) {
                return values[&new];
            }
            let args: Vec<i64> = t.args.iter().map(|a| at(&values, *a)).collect();
            values.extend([(i, args[0]), (x, args[1])]);
        }
    };
    // From the last sum to the next: the choices that the new value goes through.
    let chosen = |f: &Fun| f.blocks[1].insts.iter().any(|i| matches!(i, Inst::Select { dst, .. } | Inst::Arm { dst, .. } if *dst == new));
    for cc in CCS {
        for test in [false, true] {
            for against in [Op::I(3), v(x), v(k)] {
                let cond = Cond { test, cc, a: v(y), b: against };
                if known(cond).is_some() {
                    continue;
                }
                for (op, first) in [(BinOp::Add, true), (BinOp::Add, false), (BinOp::Sub, true)] {
                    for holds in [true, false] {
                        for other in ["", "needed", "not the next", "a constant"] {
                            let before = made(op, holds, first, cond, other);
                            let mut after = before.clone();
                            combine(&mut after);
                            mir::verify(&after, "combine");
                            assert_eq!(chosen(&after), !other.is_empty(), "{op:?} {holds} {first} {other}: {:?}", after.blocks[1].insts);
                            for (n, k) in [(1, 0), (9, 6), (9, -3), (6, i64::MAX)] {
                                assert_eq!(result(&after, n, k), result(&before, n, k), "{op:?} {holds} {first} {cond:?} {n} {k}");
                            }
                        }
                    }
                }
                // The number less the variable is no such sum.
                let before = made(BinOp::Sub, true, false, cond, "");
                let mut after = before.clone();
                combine(&mut after);
                assert!(chosen(&after) && result(&after, 9, 6) == result(&before, 9, 6));
            }
        }
    }
}
