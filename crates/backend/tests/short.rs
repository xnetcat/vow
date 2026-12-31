//! Four floats of 32 bits at a time in straight-line code (`slp/short.rs`): whatever it does, the interpreter must have done the same.
//!
//! The random programs are functions on arrays of `f32` that overlap by any number of elements. Four numbers go through the same
//! operations, now and then one of them through another one, with its operands exchanged or from another place; between them there are
//! single writes, output and calls, and numbers that something else needs as well. All of the memory is printed at the end.

mod common;
use common::vectors::*;
use common::*;
use vow_backend::Vectors;

/// The numbers, and the addresses that the functions get.
const REALS: (i64, i64) = (8192, 8192 + 4 * 96);
const ARGS: i64 = 24576;

const FLOATS: [f32; 14] = [
    0.0,
    -0.0,
    1.0,
    -1.5,
    0.1,
    3.0e10,
    -7.25,
    f32::INFINITY,
    f32::NEG_INFINITY,
    f32::NAN,
    f32::MAX,
    f32::MIN_POSITIVE,
    1.0e-45,
    1.000_000_1,
];

type Four = [Expr; 4];

fn round(x: Expr) -> Expr {
    prim(PrimOp::FRound32, vec![x])
}

fn load(a: &Expr, k: i64) -> Expr {
    prim(PrimOp::FLoad32, vec![add(a.clone(), int(4 * k))])
}

fn store(a: &Expr, k: i64, x: Expr) -> Expr {
    prim(PrimOp::FStore32, vec![add(a.clone(), int(4 * k)), x])
}

fn two(op: PrimOp, a: Expr, b: Expr) -> Expr {
    round(prim(op, vec![a, b]))
}

/// `main`: `run` with each of these lists of three addresses, read from memory, and then all numbers.
fn on_arrays(mut pb: ProgramBuilder, rounds: i64, places: &[[i64; 3]], body: impl FnOnce(&mut Fb, &[Expr]) -> Expr) -> Program {
    // One that is not a number is printed as such.
    let show = pb.declare("show", &[Ty::I64], Ty::I64);
    pb.define(show, |fb, p| {
        let next = fb.seq(print(bits(load(&p[0], 0))), call(show, vec![add(p[0].clone(), int(4))]));
        if_(lt(p[0].clone(), int(REALS.1)), next, int(0), Ty::I64)
    });
    let run = pb.declare("run", &[Ty::I64; 4], Ty::I64);
    pb.define(run, |fb, p| {
        let once = body(fb, &p[1..]);
        let mut args = vec![sub(p[0].clone(), int(1))];
        args.extend(p[1..].iter().cloned());
        let all = fb.seq(once, call(run, args));
        if_(lt(int(0), p[0].clone()), all, int(0), Ty::I64)
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut e = call(show, vec![int(REALS.0)]);
        for n in (0..places.len() as i64).rev() {
            let args = std::iter::once(int(rounds)).chain((0..3).map(|k| load64(int(ARGS + 24 * n + 8 * k))));
            e = fb.seq(print(call(run, args.collect())), e);
        }
        e
    });
    let mut p = pb.finish(main);
    let mut rng = Rng(77);
    let reals = (0..(REALS.1 - REALS.0) / 4).flat_map(|_| {
        let x = if rng.chance(15) { FLOATS[rng.below(FLOATS.len())] } else { (rng.below(2001) as f32 - 700.0) / 8.0 };
        x.to_le_bytes()
    });
    let reals = reals.collect();
    let args = places.iter().flatten().flat_map(|a| (REALS.0 + 4 * a).to_le_bytes()).collect();
    p.data = vec![(REALS.0, reals), (ARGS, args)];
    p
}

/// How many instructions for four floats of 32 bits `p` has, on x86-64 (`addps` to `divps` and `sqrtps`) and on ARM64.
fn fours(p: &Program) -> [usize; 2] {
    let code = native(p, Vectors::Base);
    let x86 = code.windows(5).filter(|w| {
        let (before, op) = if w[2] == 0x0F { (&w[..2], w[3]) } else { return false };
        // A scalar one has a prefix, and maybe one more behind that.
        let scalar = |b: &u8| matches!(b, 0x66 | 0xF2 | 0xF3);
        matches!(op, 0x51 | 0x58 | 0x59 | 0x5C | 0x5E) && !scalar(&before[1]) && !(before[1] >> 4 == 4 && scalar(&before[0]))
    });
    let words = neon(p, Vectors::Auto);
    let arm64 = words.as_chunks::<4>().0.iter().filter(|w| {
        let w = u32::from_le_bytes(**w);
        // fadd, fsub, fmul, fdiv and fsqrt with the lanes 4s
        [0x4E20_D400, 0x4EA0_D400, 0x6E20_DC00, 0x6E20_FC00].contains(&(w & 0xFFE0_FC00)) || w & 0xFFFF_FC00 == 0x6EA1_F800
    });
    [x86.count(), arm64.count()]
}

/// The values of `make(0)` to `make(3)`, in variables, and then `rest`.
fn four(fb: &mut Fb, make: impl Fn(i64) -> Expr, rest: impl FnOnce(&mut Fb, Four) -> Expr) -> Expr {
    let all: Vec<(LocalId, Expr)> = (0..4).map(|k| (fb.fresh(Ty::F64), make(k))).collect();
    let names: Vec<Expr> = all.iter().map(|(l, _)| Expr::Local(*l)).collect();
    let body = rest(fb, names.try_into().expect("four"));
    all.into_iter().rev().fold(body, |body, (local, val)| Expr::Let { local, val: Box::new(val), body: Box::new(body) })
}

fn put(fb: &mut Fb, a: &Expr, x: Four, order: [usize; 4]) -> Expr {
    order.into_iter().rev().fold(Expr::Unit, |rest, k| fb.seq(store(a, k as i64, x[k].clone()), rest))
}

const APART: [[i64; 3]; 2] = [[0, 24, 48], [48, 5, 24]];
/// Arrays that overlap by a part of four numbers, and ones that are the same.
const ALL: [[i64; 3]; 8] = [[0, 24, 48], [48, 5, 24], [0, 0, 0], [1, 0, 2], [3, 2, 0], [0, 1, 3], [8, 4, 6], [20, 24, 17]];

#[test]
fn four_numbers_are_one_vector() {
    let straight = [0, 1, 2, 3];
    let mut all: Vec<(String, bool, Program)> = Vec::new();
    let mut add_one = |name: &str, has: bool, body: &dyn Fn(&mut Fb, &[Expr]) -> Expr| {
        all.push((name.to_string(), has, on_arrays(ProgramBuilder::new(), 2, if has { &APART } else { &ALL }, |fb, p| body(fb, p))));
        all.push((format!("{name}, arrays that overlap"), has, on_arrays(ProgramBuilder::new(), 2, &ALL, |fb, p| body(fb, p))));
    };
    for op in [PrimOp::FAdd, PrimOp::FSub, PrimOp::FMul, PrimOp::FDiv, PrimOp::FMin, PrimOp::FMax] {
        let counted = !matches!(op, PrimOp::FMin | PrimOp::FMax);
        add_one(&format!("{op:?}"), counted, &|fb, p| {
            four(fb, |k| two(op, load(&p[0], k), load(&p[1], k)), |fb, x| put(fb, &p[2], x, straight))
        });
    }
    add_one("signs and roots", true, &|fb, p| {
        let of = |k| {
            let root = round(prim(PrimOp::FSqrt, vec![prim(PrimOp::FAbs, vec![load(&p[0], k)])]));
            two(PrimOp::FSub, root, prim(PrimOp::FNeg, vec![load(&p[1], k)]))
        };
        four(fb, of, |fb, x| put(fb, &p[2], x, straight))
    });
    // A matrix of four columns and a vector: each number of that goes to four lanes.
    add_one("a matrix and a vector", true, &|fb, p| {
        let of = |k| {
            let part = |c: i64| two(PrimOp::FMul, load(&p[0], 4 * c + k), load(&p[1], c));
            two(PrimOp::FAdd, two(PrimOp::FAdd, part(0), part(1)), two(PrimOp::FAdd, part(2), part(3)))
        };
        four(fb, of, |fb, x| put(fb, &p[2], x, straight))
    });
    add_one("written in another order, and one with its operands exchanged", true, &|fb, p| {
        let of = |k| {
            let (x, y) = (load(&p[0], k), load(&p[1], k));
            two(PrimOp::FMul, if k == 2 { two(PrimOp::FAdd, y, x) } else { two(PrimOp::FAdd, x, y) }, float(f64::from(k as f32 + 0.5)))
        };
        four(fb, of, |fb, x| put(fb, &p[2], x, [2, 0, 3, 1]))
    });
    add_one("one is needed elsewhere", true, &|fb, p| {
        let of = |k| two(PrimOp::FAdd, two(PrimOp::FMul, load(&p[0], k), load(&p[1], k)), load(&p[0], k));
        four(fb, of, |fb, x| {
            let say = print(bits(x[1].clone()));
            let all = put(fb, &p[2], x, straight);
            fb.seq(all, say)
        })
    });
    // Each number needs the one before.
    add_one("a chain", false, &|fb, p| {
        fb.let_(Ty::F64, two(PrimOp::FAdd, load(&p[0], 0), load(&p[1], 0)), |fb, a| {
            fb.let_(Ty::F64, two(PrimOp::FAdd, a.clone(), load(&p[1], 1)), |fb, b| {
                fb.let_(Ty::F64, two(PrimOp::FAdd, b.clone(), load(&p[1], 2)), |fb, c| {
                    fb.let_(Ty::F64, two(PrimOp::FAdd, c.clone(), load(&p[1], 3)), |fb, d| put(fb, &p[2], [a, b, c, d], straight))
                })
            })
        })
    });
    // What the first ones write may be what the next ones read.
    add_one("read behind a write", false, &|fb, p| {
        (0..4).rev().fold(Expr::Unit, |rest, k| fb.seq(store(&p[2], k, two(PrimOp::FMul, load(&p[0], k), load(&p[1], k))), rest))
    });
    add_one("output in between", false, &|fb, p| {
        four(
            fb,
            |k| two(PrimOp::FMul, load(&p[0], k), load(&p[1], k)),
            |fb, x| {
                let [a, b, c, d] = x;
                let last = fb.seq(store(&p[2], 2, c), store(&p[2], 3, d));
                let say = fb.seq(print(bits(load(&p[2], 0))), last);
                let second = fb.seq(store(&p[2], 1, b), say);
                fb.seq(store(&p[2], 0, a), second)
            },
        )
    });
    for (name, has, p) in &all {
        let have = fours(p);
        assert!(have.iter().all(|n| (*n > 0) == *has) || name.starts_with("FM") && !has, "{name}: {have:?}");
    }
    compare_all(&all.into_iter().map(|(n, _, p)| (n, p)).collect::<Vec<_>>());
}

struct Gen {
    rng: Rng,
    fours: Vec<Four>,
    single: Vec<Expr>,
}

impl Gen {
    fn pick<T: Clone>(&mut self, from: &[T]) -> T {
        from[self.rng.below(from.len())].clone()
    }

    fn operand(&mut self) -> Four {
        match self.rng.below(10) {
            0 => {
                let x = float(f64::from(self.pick(&FLOATS)));
                std::array::from_fn(|_| x.clone())
            }
            1 => std::array::from_fn(|_| float(f64::from(self.pick(&FLOATS)))),
            2 if !self.single.is_empty() => {
                let all = self.single.clone();
                let x = self.pick(&all);
                std::array::from_fn(|_| x.clone())
            }
            3 => {
                let mut all: Vec<Expr> = self.fours.iter().flatten().cloned().collect();
                all.extend(self.single.iter().cloned());
                std::array::from_fn(|_| self.pick(&all))
            }
            _ => {
                // Rather what is new.
                let from = self.rng.below(self.fours.len()).max(self.rng.below(self.fours.len()));
                self.fours[from].clone()
            }
        }
    }

    /// The next statement, and `depth` more behind it.
    fn go(&mut self, fb: &mut Fb, p: &[Expr], depth: u32) -> Expr {
        if depth == 0 {
            return Expr::Unit;
        }
        let array = self.pick(p);
        let from = self.rng.below(9) as i64;
        if self.single.len() > 5 && self.rng.chance(25) {
            // Long enough to be worth it that single numbers are put together first.
            let single = self.single.clone();
            let mut x: Four = std::array::from_fn(|_| self.pick(&single));
            for _ in 0..4 + self.rng.below(3) {
                let (op, other, at) = (self.pick(&[PrimOp::FAdd, PrimOp::FSub, PrimOp::FMul]), self.pick(p), self.rng.below(12) as i64);
                let y: Four = if self.rng.chance(15) {
                    std::array::from_fn(|_| self.pick(&single))
                } else {
                    std::array::from_fn(|k| load(&other, at + k as i64))
                };
                x = std::array::from_fn(|k| two(op, x[k].clone(), y[k].clone()));
            }
            return four(
                fb,
                |k| x[k as usize].clone(),
                |fb, x| {
                    self.fours.push(x.clone());
                    let rest = self.go(fb, p, depth - 1);
                    let write = put(fb, &array, x, [0, 1, 2, 3]);
                    fb.seq(write, rest)
                },
            );
        }
        match self.rng.below(12) {
            0..=2 => {
                // Now and then not next to each other.
                let odd = if self.rng.chance(10) { self.rng.below(4) as i64 } else { 9 };
                let step = if self.rng.chance(10) { 2 } else { 1 };
                let make = |k: i64| load(&array, from + step * k + i64::from(k == odd));
                self.name(fb, p, depth, make)
            }
            3 => {
                let x = self.rng.below(4);
                let of = self.operand();
                self.single.push(of[x].clone());
                let write = store(&array, from, of[x].clone());
                let rest = self.go(fb, p, depth - 1);
                fb.seq(write, rest)
            }
            4 => {
                let of = self.operand();
                let say = print(bits(of[self.rng.below(4)].clone()));
                let rest = self.go(fb, p, depth - 1);
                fb.seq(say, rest)
            }
            5..=7 => {
                let x = self.operand();
                let mut order = [0, 1, 2, 3];
                for k in 1..4 {
                    if self.rng.chance(8) {
                        order.swap(k, self.rng.below(k));
                    }
                }
                let rest = self.go(fb, p, depth - 1);
                order.into_iter().rev().fold(rest, |rest, k| fb.seq(store(&array, from + k as i64, x[k].clone()), rest))
            }
            8 => {
                let (x, op) = (self.operand(), self.pick(&[PrimOp::FNeg, PrimOp::FAbs, PrimOp::FSqrt]));
                self.name(fb, p, depth, |k| {
                    let y = prim(op, vec![x[k as usize].clone()]);
                    if op == PrimOp::FSqrt {
                        round(y)
                    } else {
                        y
                    }
                })
            }
            _ => {
                let (x, y) = (self.operand(), self.operand());
                let ops = [PrimOp::FAdd, PrimOp::FAdd, PrimOp::FMul, PrimOp::FMul, PrimOp::FSub, PrimOp::FDiv, PrimOp::FMin, PrimOp::FMax];
                let op = self.pick(&ops);
                let odd = if self.rng.chance(8) { self.rng.below(4) } else { 9 };
                let (other, swap) = (self.pick(&ops), self.rng.chance(60));
                self.name(fb, p, depth, |k| {
                    let k = k as usize;
                    let (a, b) = (x[k].clone(), y[k].clone());
                    match k == odd {
                        true if swap => two(op, b, a),
                        true => two(other, a, b),
                        false => two(op, a, b),
                    }
                })
            }
        }
    }

    fn name(&mut self, fb: &mut Fb, p: &[Expr], depth: u32, make: impl Fn(i64) -> Expr) -> Expr {
        four(fb, make, |fb, x| {
            self.fours.push(x);
            self.go(fb, p, depth - 1)
        })
    }
}

fn random_program(seed: u64) -> Program {
    let mut rng = Rng(seed.wrapping_mul(0x5851_F42D_4C95_7F2D) ^ 0x9876);
    let places: Vec<[i64; 3]> = (0..3).map(|_| std::array::from_fn(|_| rng.below(80) as i64)).collect();
    let (rounds, depth) = (1 + rng.below(3) as i64, 6 + rng.below(16) as u32);
    on_arrays(ProgramBuilder::new(), rounds, &places, |fb, p| {
        let mut g = Gen { rng, fours: Vec::new(), single: Vec::new() };
        let first = p[g.rng.below(3)].clone();
        // In every second one so many numbers that are needed again at the end that the registers may not be enough.
        let more = if g.rng.chance(50) { 6 + g.rng.below(25) } else { 0 };
        let held: Vec<(LocalId, Expr)> = (0..more)
            .map(|_| {
                let of = |g: &mut Gen| load(&p[g.rng.below(3)], g.rng.below(16) as i64);
                (fb.fresh(Ty::F64), two(PrimOp::FMul, of(&mut g), of(&mut g)))
            })
            .collect();
        g.single = held.iter().map(|(l, _)| Expr::Local(*l)).collect();
        let all = g.single.iter().cloned().reduce(|a, b| two(PrimOp::FAdd, a, b));
        let body = g.name(fb, p, depth, |k| load(&first, k));
        let body = if let Some(all) = all { fb.seq(body, store(&first, 9, all)) } else { body };
        held.into_iter().rev().fold(body, |body, (local, val)| Expr::Let { local, val: Box::new(val), body: Box::new(body) })
    })
}

fn run(seeds: std::ops::Range<u64>) -> usize {
    let programs: Vec<(String, Program)> = seeds.map(|s| (format!("seed {s}"), random_program(s))).collect();
    let with = parallel(&programs, |(_, p)| fours(p)[0] > 0).into_iter().filter(|x| *x).count();
    compare_all(&programs);
    with
}

#[test]
fn random_fours() {
    let with = run(0..300);
    assert!(with > 40, "too few programs with vectors: {with}");
}

/// `VOW_SEEDS=from..to`: more seeds, or one failing seed (manual).
#[test]
#[ignore]
fn chosen_seeds() {
    let all: Vec<u64> = seeds().collect();
    let with: usize = all.chunks(300).map(|c| run(c[0]..c[c.len() - 1] + 1)).sum();
    eprintln!("{with} of {} programs have vectors", all.len());
}
