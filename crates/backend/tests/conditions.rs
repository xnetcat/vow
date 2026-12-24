//! Conditions of several parts, which the optimiser turns into fewer branches or none:
//! `lo <= x && x < hi` at the ends of `i64` and of the constants that fit in an instruction,
//! nested `&&`, `||` and `!`, and choices between values that share a part of the condition.
//! Random loops of such steps, over operands next to every constant; the interpreter is the
//! reference.

mod common;
use common::*;

const EDGES: [i64; 27] = [
    i64::MIN,
    i64::MIN + 1,
    i64::MIN + 200,
    -(1 << 31) - 1,
    -(1 << 31),
    -(1 << 31) + 1,
    -129,
    -1,
    0,
    1,
    2,
    9,
    10,
    14,
    32,
    48,
    58,
    127,
    128,
    255,
    256,
    (1 << 31) - 1,
    1 << 31,
    (1 << 31) + 1,
    i64::MAX - 200,
    i64::MAX - 1,
    i64::MAX,
];

struct Gen {
    rng: Rng,
    /// Integers in scope, and flags.
    ints: Vec<Expr>,
    flags: Vec<Expr>,
}

impl Gen {
    fn constant(&mut self) -> i64 {
        EDGES[self.rng.below(EDGES.len())].wrapping_add(self.rng.below(3) as i64 - 1)
    }

    fn int(&mut self) -> Expr {
        let x = self.ints[self.rng.below(self.ints.len())].clone();
        if self.rng.chance(20) {
            add(x, int(self.constant()))
        } else {
            x
        }
    }

    fn compare(&mut self, a: Expr, b: Expr) -> Expr {
        let (a, b) = if self.rng.chance(50) { (a, b) } else { (b, a) };
        match self.rng.below(5) {
            0 | 1 => lt(a, b),
            2 | 3 => le(a, b),
            _ => eq(a, b),
        }
    }

    fn cond(&mut self, depth: u32) -> Expr {
        let no = |c| if_(c, boolean(false), boolean(true), Ty::Bool);
        match self.rng.below(if depth == 0 { 3 } else { 7 }) {
            0 => {
                let k = self.constant();
                let x = self.int();
                self.compare(x, int(k))
            }
            // Inside or outside of a range; the bounds may be the wrong way round.
            1 => {
                let (x, lo) = (self.int(), self.constant());
                let hi = if self.rng.chance(70) { lo.wrapping_add(self.rng.below(300) as i64) } else { self.constant() };
                let above = if self.rng.chance(50) { le(int(lo), x.clone()) } else { lt(int(lo), x.clone()) };
                let below = if self.rng.chance(50) { le(x.clone(), int(hi)) } else { lt(x, int(hi)) };
                let (a, b) = if self.rng.chance(50) { (above, below) } else { (below, above) };
                if_(a, b, boolean(false), Ty::Bool)
            }
            2 => self.flags[self.rng.below(self.flags.len())].clone(),
            3 => no(self.cond(depth - 1)),
            4 => {
                let (a, b) = (self.cond(depth - 1), self.cond(depth - 1));
                if_(a, boolean(true), b, Ty::Bool)
            }
            5 => {
                let (a, b) = (self.cond(depth - 1), self.cond(depth - 1));
                if_(a, b, boolean(false), Ty::Bool)
            }
            _ => {
                let (a, b) = (self.int(), self.int());
                self.compare(a, b)
            }
        }
    }

    fn value(&mut self, depth: u32) -> Expr {
        match self.rng.below(if depth == 0 { 3 } else { 6 }) {
            0 => int(self.rng.below(4) as i64),
            1 => self.int(),
            2 => add(self.int(), int(1)),
            3 => mul(self.int(), int(31)),
            _ => if_(self.cond(1), self.value(depth - 1), self.value(depth - 1), Ty::I64),
        }
    }

    /// The end of a turn of the loop: `next(i + 1, a, b, flag)`, chosen by conditions.
    fn turn(&mut self, next: FuncId, i: &Expr, depth: u32) -> Expr {
        if depth > 0 && self.rng.chance(80) {
            let c = self.cond(2);
            return if_(c, self.turn(next, i, depth - 1), self.turn(next, i, depth - 1), Ty::I64);
        }
        // Mostly the old values: the branches differ in one or two.
        let keep = |g: &mut Gen, k: usize| if g.rng.chance(60) { g.ints[k].clone() } else { g.value(1) };
        let (a, b) = (keep(self, 1), keep(self, 2));
        let flag = if self.rng.chance(40) { self.flags[0].clone() } else { self.cond(1) };
        call(next, vec![add(i.clone(), int(1)), a, b, flag])
    }
}

fn operands(rng: &mut Rng) -> Vec<i64> {
    let mut x: Vec<i64> =
        EDGES.iter().flat_map(|k| [k.wrapping_sub(2), k.wrapping_sub(1), *k, k.wrapping_add(1), k.wrapping_add(2)]).collect();
    x.extend((0..40).map(|_| rng.next() as i64 >> rng.below(64)));
    x
}

fn program(seed: u64) -> Program {
    let mut rng = Rng(seed);
    let xs = operands(&mut rng);
    let n = xs.len() as i64;
    let mut pb = ProgramBuilder::new();
    let fs: Vec<FuncId> = (0..10)
        .map(|k| {
            let f = pb.declare(&format!("steps_{k}"), &[Ty::I64, Ty::I64, Ty::I64, Ty::Bool], Ty::I64);
            pb.define(f, |fb, p| {
                let [i, a, b, flag] = p else { unreachable!() };
                // A whole word, or its lowest byte.
                let at = mul(i.clone(), int(8));
                let x = if k % 2 == 0 { load64(at) } else { load8(at) };
                let step = fb.let_(Ty::I64, x, |_, x| {
                    let mut g = Gen { rng: Rng(rng.next()), ints: vec![x, a.clone(), b.clone()], flags: vec![flag.clone()] };
                    g.turn(f, i, 3)
                });
                let end = add(add(mul(a.clone(), int(31)), b.clone()), if_(flag.clone(), int(1), int(0), Ty::I64));
                if_(lt(i.clone(), int(n)), step, end, Ty::I64)
            });
            f
        })
        .collect();
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let calls = fs.iter().rev().fold(int(0), |rest, f| {
            [(0, 0, false), (5, -3, true)]
                .into_iter()
                .fold(rest, |rest, (a, b, flag)| fb.seq(print(call(*f, vec![int(0), int(a), int(b), boolean(flag)])), rest))
        });
        xs.iter().enumerate().fold(calls, |rest, (i, x)| fb.seq(store64(int(8 * i as i64), int(*x)), rest))
    });
    pb.finish(main)
}

#[test]
fn random_conditions() {
    let programs: Vec<(String, Program)> = (0..60).map(|seed| (format!("seed {seed}"), program(seed))).collect();
    check_all(&programs);
}

/// `lo <= x && x < hi` for every two constants that matter, with the four ways to write the
/// bounds, as a branch and as a value, and what follows about `x` inside: a division whose
/// code depends on it.
#[test]
fn ranges_between_all_constants() {
    let mut rng = Rng(7);
    let xs = operands(&mut rng);
    let n = xs.len() as i64;
    let programs: Vec<(String, Program)> = EDGES
        .iter()
        .map(|&lo| {
            let mut pb = ProgramBuilder::new();
            let fs: Vec<FuncId> = EDGES
                .iter()
                .enumerate()
                .map(|(k, &hi)| {
                    let f = pb.declare(&format!("to_{hi}"), &[Ty::I64, Ty::I64], Ty::I64);
                    pb.define(f, |fb, p| {
                        let (i, sum) = (p[0].clone(), p[1].clone());
                        let step = fb.let_(Ty::I64, load64(mul(i.clone(), int(8))), |fb, x| {
                            let above = if k % 2 == 0 { le(int(lo), x.clone()) } else { lt(int(lo), x.clone()) };
                            let below = if k % 4 < 2 { lt(x.clone(), int(hi)) } else { le(x.clone(), int(hi)) };
                            let inside = if_(above, below, boolean(false), Ty::Bool);
                            let count = if_(inside.clone(), int(1), int(0), Ty::I64);
                            let parts = if_(inside, add(div(x.clone(), int(10)), rem(x.clone(), int(7))), int(3), Ty::I64);
                            fb.let_(Ty::I64, add(mul(count, int(1000)), parts), |_, v| {
                                call(f, vec![add(i.clone(), int(1)), add(mul(sum.clone(), int(0x5851_F42D_4C95_7F2D)), v)])
                            })
                        });
                        if_(lt(i, int(n)), step, sum, Ty::I64)
                    });
                    f
                })
                .collect();
            let main = pb.func("main", &[], Ty::I64, |fb, _| {
                let calls = fs.iter().rev().fold(int(0), |rest, f| fb.seq(print(call(*f, vec![int(0), int(0)])), rest));
                xs.iter().enumerate().fold(calls, |rest, (i, x)| fb.seq(store64(int(8 * i as i64), int(*x)), rest))
            });
            (format!("from {lo}"), pb.finish(main))
        })
        .collect();
    check_all(&programs);
}

/// `if p { if q { s + k } else { s } } else { s }` and its other three forms, for every `p`
/// and `q` of a list: tests of whole numbers and of flags for zero, and tests one of which
/// implies the other or its opposite.
#[test]
fn choices_inside_choices() {
    let tests = |x: &Expr, y: &Expr, flag: &Expr| -> Vec<Expr> {
        let no = |c| if_(c, boolean(false), boolean(true), Ty::Bool);
        let from = |lo, hi| if_(le(int(lo), x.clone()), lt(x.clone(), int(hi)), boolean(false), Ty::Bool);
        let space = if_(eq(x.clone(), int(32)), boolean(true), from(9, 14), Ty::Bool);
        vec![
            eq(x.clone(), int(0)),
            eq(y.clone(), int(0)),
            no(eq(x.clone(), int(0))),
            no(eq(y.clone(), int(0))),
            eq(x.clone(), int(9)),
            eq(x.clone(), int(10)),
            eq(x.clone(), int(14)),
            eq(x.clone(), int(32)),
            from(9, 14),
            from(-5, 11),
            lt(x.clone(), int(10)),
            lt(x.clone(), y.clone()),
            flag.clone(),
            no(flag.clone()),
            space.clone(),
            no(space),
        ]
    };
    let small: Vec<i64> = (-6..=34).chain([i64::MIN, i64::MAX, 1 << 32, -(1 << 32)]).collect();
    let n = small.len() as i64;
    let count = tests(&int(0), &int(0), &boolean(true)).len();
    let programs: Vec<(String, Program)> = (0..count)
        .map(|p| {
            let mut pb = ProgramBuilder::new();
            let fs: Vec<FuncId> = (0..count * 8)
                .map(|k| {
                    let f = pb.declare(&format!("inside_{k}"), &[Ty::I64, Ty::I64, Ty::I64, Ty::Bool], Ty::I64);
                    pb.define(f, |fb, a| {
                        let [i, j, s, flag] = a else { unreachable!() };
                        // Every `x`, each time with the next `y`.
                        let x = load64(mul(rem(i.clone(), int(n)), int(8)));
                        let step = fb.let_(Ty::I64, x, |fb, x| {
                            let y = load64(mul(j.clone(), int(8)));
                            fb.let_(Ty::I64, y, |fb, y| {
                                let all = tests(&x, &y, flag);
                                let (outer, inner) = (all[p].clone(), all[k / 8].clone());
                                // Cheap enough to be computed in any case.
                                let more = add(s.clone(), i.clone());
                                let (t, e) = if k % 2 == 0 { (more, s.clone()) } else { (s.clone(), more) };
                                let next = |s: Expr, flag: Expr| {
                                    let j = rem(add(j.clone(), int(7)), int(n));
                                    call(f, vec![add(i.clone(), int(1)), j, s, flag])
                                };
                                // The next flag comes from the inner test, or tells the outer
                                // one, so that no two ends are the same.
                                if k % 8 < 4 {
                                    let choice = if_(inner.clone(), t, e, Ty::I64);
                                    let s = if k % 4 < 2 {
                                        if_(outer, choice, s.clone(), Ty::I64)
                                    } else {
                                        if_(outer, s.clone(), choice, Ty::I64)
                                    };
                                    return fb.let_(Ty::I64, s, |_, s| next(s, inner));
                                }
                                let inside = if_(inner, next(t, boolean(true)), next(e, boolean(true)), Ty::I64);
                                let outside = next(s.clone(), boolean(false));
                                if k % 4 < 2 {
                                    if_(outer, inside, outside, Ty::I64)
                                } else {
                                    if_(outer, outside, inside, Ty::I64)
                                }
                            })
                        });
                        if_(lt(i.clone(), int(3 * n)), step, s.clone(), Ty::I64)
                    });
                    f
                })
                .collect();
            let main = pb.func("main", &[], Ty::I64, |fb, _| {
                let calls =
                    fs.iter().rev().fold(int(0), |rest, f| fb.seq(print(call(*f, vec![int(0), int(0), int(0), boolean(false)])), rest));
                small.iter().enumerate().fold(calls, |rest, (i, x)| fb.seq(store64(int(8 * i as i64), int(*x)), rest))
            });
            (format!("outer {p}"), pb.finish(main))
        })
        .collect();
    check_all(&programs);
}

/// `x % d == 0` for `d` of 1 and -1, which is a test of no bits at all, next to those of
/// some: as a value, as a choice, added to a number and as a branch.
#[test]
fn remainders_of_powers_of_two() {
    let mut pb = ProgramBuilder::new();
    let fs: Vec<FuncId> = [1, -1, 2, -8, i64::MIN]
        .iter()
        .map(|&d| {
            pb.func(&format!("by_{d}"), &[Ty::I64, Ty::I64], Ty::I64, |fb, p| {
                let (x, y) = (p[0].clone(), p[1].clone());
                let zero = |x: &Expr| eq(rem(x.clone(), int(d)), int(0));
                let value = if_(zero(&x), int(1), int(0), Ty::I64);
                let choice = if_(zero(&x), y.clone(), add(y.clone(), int(1)), Ty::I64);
                let sum = add(y.clone(), if_(zero(&y), int(1), int(0), Ty::I64));
                let all = add(mul(value, int(100)), add(mul(choice, int(10)), sum));
                fb.let_(Ty::I64, all, |fb, all| if_(zero(&x), fb.seq(print(int(d)), all.clone()), all, Ty::I64))
            })
        })
        .collect();
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let calls = fs.iter().flat_map(|f| [(0, 1), (1, 0), (8, 3), (-7, 16), (i64::MIN, -1)].map(|(x, y)| call(*f, vec![int(x), int(y)])));
        calls.fold(int(0), |rest, c| fb.seq(print(c), rest))
    });
    check("remainders", pb.finish(main));
}
