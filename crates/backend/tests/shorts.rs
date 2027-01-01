//! Floats of 32 bits in registers (`single.rs`): one instruction on 32 bits has to give what the operation on 64 bits and a rounding
//! give, which is what the interpreter does. Numbers at the borders in all pairs, compared with Rust's `f32` too, and random loops where such
//! values and those of 64 bits are mixed.

mod common;
use common::vectors::{compare_all, native, neon};
use common::*;
use vow_backend::Vectors;

/// At the ends of what 24 digits hold, and next to what is rounded to them.
const BORDERS: [f32; 40] = [
    0.0,
    -0.0,
    1.0,
    -1.0,
    3.0,
    0.1,
    -0.3,
    7.0,
    1.000_000_1,
    0.999_999_94,
    1.000_000_2,
    2.0,
    16_777_216.0,
    16_777_215.0,
    16_777_218.0,
    -16_777_215.0,
    33_554_430.0,
    0.5,
    0.500_000_06,
    5.960_464_5e-8,
    2.980_232_2e-8,
    2.980_232_6e-8,
    f32::MAX,
    f32::MIN,
    1.701_411_7e38,
    1.701_411_8e38,
    2.028_241e31,
    1.844_674_3e19,
    1.844_674_4e19,
    f32::MIN_POSITIVE,
    1.175_494_2e-38,
    -1.175_494_2e-38,
    1e-45,
    3e-45,
    -1e-45,
    9.8e-45,
    1.084_202_2e-19,
    f32::INFINITY,
    f32::NEG_INFINITY,
    f32::NAN,
];

const A: i64 = 4096;
const OUT: i64 = 8192;
/// Four numbers of 64 bits, which are worked on at once with AVX2. The code around them has the forms with three operands then.
const FOUR: i64 = 12288;

fn round(x: Expr) -> Expr {
    prim(PrimOp::FRound32, vec![x])
}

fn two(op: PrimOp, a: Expr, b: Expr) -> Expr {
    prim(op, vec![a, b])
}

fn load(at: Expr) -> Expr {
    prim(PrimOp::FLoad32, vec![at])
}

fn store(at: Expr, x: Expr) -> Expr {
    prim(PrimOp::FStore32, vec![at, x])
}

/// The bits that a program sees of an `f32`.
fn seen(x: f32) -> i64 {
    if x.is_nan() {
        0x7ff8_0000_0000_0000
    } else {
        f64::from(x).to_bits() as i64
    }
}

fn min(a: f32, b: f32) -> f32 {
    if a.is_nan() || b.is_nan() {
        f32::NAN
    } else if a == b {
        f32::from_bits(a.to_bits() | b.to_bits())
    } else if a < b {
        a
    } else {
        b
    }
}

/// Numbers at random: any bits, or few digits and near exponents, so that sums and quotients are often half way between two.
fn some(rng: &mut Rng) -> f32 {
    let r = rng.next();
    match r >> 60 {
        0..=5 => f32::from_bits(r as u32),
        6..=9 => f32::from_bits((r as u32 & 0x807F_FFFF) | (120 + (r >> 40 & 15) as u32) << 23),
        10..=12 => f32::from_bits((r as u32 & 0x8078_0007) | (115 + (r >> 40 & 31) as u32) << 23),
        // Below 2^-126, and where products and quotients get there.
        13 => f32::from_bits(r as u32 & 0x807F_FFFF),
        14 => f32::from_bits((r as u32 & 0x807F_FFFF) | (50 + (r >> 40 & 31) as u32) << 23),
        _ => BORDERS[(r >> 8) as usize % BORDERS.len()],
    }
}

/// All pairs of `values` through each operation; the bits of the results go into one number for each row.
fn pairs(name: &str, values: &[f32]) {
    type Rust = fn(f32, f32) -> f32;
    type One = fn(f32) -> f32;
    let ops: [(PrimOp, Rust); 6] = [
        (PrimOp::FAdd, |a, b| a + b),
        (PrimOp::FSub, |a, b| a - b),
        (PrimOp::FMul, |a, b| a * b),
        (PrimOp::FDiv, |a, b| a / b),
        (PrimOp::FMin, min),
        (PrimOp::FMax, |a, b| -min(-a, -b)),
    ];
    let one: [(PrimOp, One); 3] = [(PrimOp::FSqrt, f32::sqrt), (PrimOp::FAbs, f32::abs), (PrimOp::FNeg, |x| -x)];
    let n = values.len() as i64;
    let mut pb = ProgramBuilder::new();
    let mix = |h: Expr, x: Expr| {
        add(mul(h, int(0x1_0000_01B3)), prim(PrimOp::Xor, vec![bits(x.clone()), prim(PrimOp::ShrU, vec![bits(x), int(29)])]))
    };
    let known = |h: i64, x: f32| h.wrapping_mul(0x1_0000_01B3).wrapping_add(seen(x) ^ ((seen(x) as u64) >> 29) as i64);
    let mut want = Vec::new();
    let mut rows = Vec::new();
    for (k, (op, f)) in ops.iter().enumerate() {
        // Both operands from memory, and the result as a value and through memory.
        let row = pb.declare(&format!("row{k}"), &[Ty::F64, Ty::I64, Ty::I64], Ty::I64);
        pb.define(row, |fb, p| {
            let (a, j, h) = (p[0].clone(), p[1].clone(), p[2].clone());
            let x = round(two(*op, round(a.clone()), load(add(int(A), mul(j.clone(), int(4))))));
            let next = fb.let_(Ty::F64, x, |fb, x| {
                let again = call(row, vec![a, add(j.clone(), int(1)), mix(h.clone(), x.clone())]);
                fb.seq(store(add(int(OUT), mul(j.clone(), int(4))), x), again)
            });
            if_(lt(j, int(n)), next, h, Ty::I64)
        });
        rows.push(row);
        for a in values {
            let sum = values.iter().fold(0, |h, b| known(h, f(*a, *b)));
            want.push(sum);
        }
    }
    let ones: Vec<FuncId> = one
        .iter()
        .enumerate()
        .map(|(k, (op, _))| {
            let row = pb.declare(&format!("one{k}"), &[Ty::I64, Ty::I64], Ty::I64);
            pb.define(row, |_, p| {
                let x = round(prim(*op, vec![load(add(int(A), mul(p[0].clone(), int(4))))]));
                if_(lt(p[0].clone(), int(n)), call(row, vec![add(p[0].clone(), int(1)), mix(p[1].clone(), x)]), p[1].clone(), Ty::I64)
            });
            row
        })
        .collect();
    want.extend(one.iter().map(|(_, f)| values.iter().fold(0, |h, a| known(h, f(*a)))));
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut steps: Vec<Expr> = Vec::new();
        for row in rows {
            steps.extend((0..n).map(|i| print(call(row, vec![load(int(A + 4 * i)), int(0), int(0)]))));
        }
        steps.extend(ones.iter().map(|f| print(call(*f, vec![int(0), int(0)]))));
        steps.into_iter().rev().fold(int(0), |rest, s| fb.seq(s, rest))
    });
    let mut p = pb.finish(main);
    p.data = vec![(A, values.iter().flat_map(|x| x.to_bits().to_le_bytes()).collect())];
    assert_eq!(String::from_utf8(check(name, p).output).unwrap(), String::from_utf8(lines(&want)).unwrap(), "{name}");
}

#[test]
fn one_operation_is_rounded_once() {
    pairs("at the borders", &BORDERS);
    let mut rng = Rng(77);
    for round in 0..8 {
        let values: Vec<f32> = (0..64).map(|_| some(&mut rng)).collect();
        pairs(&format!("at random {round}"), &values);
    }
}

/// A random loop over numbers of both widths.
struct Gen {
    rng: Rng,
    shorts: Vec<Expr>,
    longs: Vec<Expr>,
    ints: Vec<Expr>,
    steps: Vec<(LocalId, Expr)>,
    /// A function that is not inlined: it calls itself.
    far: FuncId,
}

impl Gen {
    fn of(&mut self, from: fn(&Gen) -> &Vec<Expr>) -> Expr {
        let k = self.rng.below(from(self).len());
        from(self)[k].clone()
    }

    fn short(&mut self) -> Expr {
        if self.rng.chance(12) {
            let x = some(&mut self.rng);
            return float(x.into());
        }
        if self.rng.chance(4) {
            return self.no_short();
        }
        self.of(|g| &g.shorts)
    }

    /// A constant that has more than 24 digits, or is too large or too small: an operation with it is none on 32 bits.
    fn no_short(&mut self) -> Expr {
        float([0.1, 1e-40, 3.5e38, 1e300, 1.000_000_06, -0.7][self.rng.below(6)])
    }

    fn long(&mut self) -> Expr {
        match self.rng.below(5) {
            0 => self.short(),
            1 => self.no_short(),
            _ => self.of(|g| &g.longs),
        }
    }

    fn at(&mut self) -> Expr {
        let i = self.of(|g| &g.ints);
        add(int(A), mul(prim(PrimOp::And, vec![i, int(63)]), int(4)))
    }

    fn bind(&mut self, fb: &mut Fb, ty: Ty, x: Expr) -> Expr {
        let l = fb.fresh(ty);
        self.steps.push((l, x));
        Expr::Local(l)
    }

    fn step(&mut self, fb: &mut Fb) {
        const TWO: [PrimOp; 8] =
            [PrimOp::FAdd, PrimOp::FAdd, PrimOp::FMul, PrimOp::FMul, PrimOp::FSub, PrimOp::FDiv, PrimOp::FMin, PrimOp::FMax];
        const ONE: [PrimOp; 4] = [PrimOp::FSqrt, PrimOp::FAbs, PrimOp::FNeg, PrimOp::FFloor];
        let op = TWO[self.rng.below(TWO.len())];
        let what = self.rng.below(16);
        let x = match what {
            0..=5 => {
                let (a, b) = (self.short(), self.short());
                round(two(op, a, b))
            }
            6 => {
                let a = self.short();
                round(prim(ONE[self.rng.below(ONE.len())], vec![a]))
            }
            7 | 8 => load(self.at()),
            // Two operations and one rounding: these may not become short.
            9 => {
                let (a, b, c) = (self.short(), self.short(), self.short());
                round(two(op, two(PrimOp::FMul, a, b), c))
            }
            10 => round(self.long()),
            11 => {
                let (a, b) = (self.short(), self.short());
                let (x, y) = if self.rng.chance(50) { (a.clone(), b.clone()) } else { (b.clone(), a.clone()) };
                if_(two(PrimOp::FLt, x, y), a, b, Ty::F64)
            }
            12 => {
                let (a, b, i) = (self.short(), self.short(), self.of(|g| &g.ints));
                let k = 1 << self.rng.below(4);
                if_(eq(prim(PrimOp::And, vec![i, int(k)]), int(0)), a, b, Ty::F64)
            }
            13 => {
                let (at, a, b) = (self.at(), self.short(), self.short());
                let val = if self.rng.chance(50) { a } else { two(op, a, b) };
                self.bind(fb, Ty::Unit, store(at, val));
                return;
            }
            14 => {
                let (a, b) = (self.long(), self.long());
                let far = self.rng.chance(20);
                let x = if far { call(self.far, vec![a, int(3)]) } else { two(op, a, b) };
                let x = self.bind(fb, Ty::F64, x);
                self.longs.push(x);
                return;
            }
            _ => {
                let (a, i) = (self.short(), self.of(|g| &g.ints));
                let b = self.short();
                let x = add(mul(i, int(5)), if_(two(PrimOp::FLe, a, b), int(1), int(2), Ty::I64));
                let x = self.bind(fb, Ty::I64, x);
                self.ints.push(x);
                return;
            }
        };
        let x = self.bind(fb, Ty::F64, x);
        self.shorts.push(x);
    }

    /// The same for four numbers next to each other.
    fn four(&mut self, fb: &mut Fb) {
        let by = self.long();
        let made: Vec<Expr> = (0..4)
            .map(|k| {
                let x = prim(PrimOp::FLoad, vec![int(FOUR + 8 * k)]);
                self.bind(fb, Ty::F64, two(PrimOp::FAdd, two(PrimOp::FMul, x, by.clone()), float(0.5)))
            })
            .collect();
        for (x, k) in made.into_iter().zip(0..) {
            self.bind(fb, Ty::Unit, prim(PrimOp::FStore, vec![int(FOUR + 8 * k), x]));
        }
    }

    fn done(&mut self, last: Expr) -> Expr {
        std::mem::take(&mut self.steps).into_iter().rev().fold(last, |body, (local, val)| Expr::Let {
            local,
            val: Box::new(val),
            body: Box::new(body),
        })
    }
}

fn program(seed: u64) -> Program {
    let mut rng = Rng(seed);
    let mut pb = ProgramBuilder::new();
    let far = pb.declare("far", &[Ty::F64, Ty::I64], Ty::F64);
    pb.define(far, |_, p| {
        let again = call(far, vec![round(two(PrimOp::FMul, p[0].clone(), float(1.5))), sub(p[1].clone(), int(1))]);
        let more = two(PrimOp::FAdd, again, float(0.25));
        if_(eq(p[1].clone(), int(0)), p[0].clone(), more, Ty::F64)
    });
    // More of them than there are registers, sometimes.
    let (s, d) = ([1, 2, 4, 20][rng.below(4)], rng.below(3));
    let mut types = vec![Ty::I64; 2];
    types.extend(vec![Ty::F64; s + d]);
    let turns = 1 + rng.below(40) as i64;
    let turn = pb.declare("turn", &types, Ty::I64);
    let data: Vec<u8> = (0..64).flat_map(|_| some(&mut rng).to_bits().to_le_bytes()).collect();
    let starts: Vec<f32> = (0..s).map(|_| some(&mut rng)).collect();
    pb.define(turn, |fb, p| {
        let mut g = Gen { rng, shorts: p[2..2 + s].to_vec(), longs: p[2..].to_vec(), ints: p[..2].to_vec(), steps: Vec::new(), far };
        let four = g.rng.chance(50).then(|| g.rng.below(3));
        for k in 0..3 + g.rng.below(13) {
            if four == Some(k) {
                g.four(fb);
            }
            g.step(fb);
        }
        let mut next = vec![add(p[0].clone(), int(1)), g.of(|g| &g.ints)];
        // Those that change places are often left alone, so that a chain goes through all turns.
        for k in 0..s {
            let own = if g.rng.chance(40) { p[2 + k].clone() } else { g.short() };
            let x = if g.rng.chance(60) {
                let y = g.short();
                round(two(PrimOp::FAdd, own, y))
            } else {
                own
            };
            next.push(x);
        }
        for _ in 0..d {
            next.push(g.long());
        }
        let stops = if g.rng.chance(30) {
            let (a, b) = (g.short(), g.short());
            two(PrimOp::FLt, a, b)
        } else {
            lt(int(turns), p[0].clone())
        };
        let mut end = p[1].clone();
        for x in g.shorts.iter().chain(&g.longs).chain(&p[2..]).rev().take(12).cloned().collect::<Vec<_>>() {
            end = fb.seq(print(bits(x)), end);
        }
        let again = if_(lt(p[0].clone(), int(turns)), call(turn, next), p[1].clone(), Ty::I64);
        g.done(if_(stops, end, again, Ty::I64))
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut args = vec![int(0), int(seed as i64 % 7)];
        args.extend(starts.iter().map(|x| float((*x).into())));
        args.extend((0..d).map(|k| float([0.1, 1e30][k])));
        let mut steps = vec![print(call(turn, args))];
        steps.extend((0..64).map(|k| print(bits(load(int(A + 4 * k))))));
        steps.extend((0..4).map(|k| print(bits(prim(PrimOp::FLoad, vec![int(FOUR + 8 * k)])))));
        steps.into_iter().rev().fold(int(0), |rest, s| fb.seq(s, rest))
    });
    let mut p = pb.finish(main);
    p.data = vec![(A, data)];
    p
}

/// Counts what `VOW_SEEDS=0..5000` asks for, or a few.
fn wanted(n: u64) -> std::ops::Range<u64> {
    if std::env::var_os("VOW_SEEDS").is_some() {
        seeds()
    } else {
        0..n
    }
}

fn programs(n: u64) -> Vec<(String, Program)> {
    wanted(n).map(|s| (format!("shorts {s}"), program(s))).collect()
}

#[test]
fn both_widths_in_random_loops() {
    check_all(&programs(150));
}

#[test]
fn both_widths_with_and_without_avx2() {
    let programs = programs(150);
    let used: usize = programs.chunks(500).map(compare_all).sum();
    assert!(used > programs.len() / 4, "{used} have vectors");
    built_for_all(&programs[..programs.len().min(100)]);
}

/// A sum in which each step waits for the last one.
fn chain() -> Program {
    let mut pb = ProgramBuilder::new();
    let sum = pb.declare("sum", &[Ty::I64, Ty::F64], Ty::F64);
    pb.define(sum, |_, p| {
        let x = round(two(PrimOp::FMul, p[1].clone(), load(add(int(A), mul(p[0].clone(), int(4))))));
        let next = round(two(PrimOp::FAdd, x, float(0.5)));
        // How often is in memory, so that the loop stays one.
        if_(lt(p[0].clone(), load64(int(256))), call(sum, vec![add(p[0].clone(), int(1)), next]), p[1].clone(), Ty::F64)
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let sum = print(bits(call(sum, vec![int(0), float(1.0)])));
        let sum = fb.seq(sum, int(0));
        fb.seq(print_bytes(int(0), int(0)), sum)
    });
    let mut p = pb.finish(main);
    p.data = vec![
        (256, 40u64.to_le_bytes().to_vec()),
        (A, BORDERS[2..12].iter().cycle().take(40).flat_map(|x| x.to_bits().to_le_bytes()).collect()),
    ];
    p
}

/// The chain is computed with 32 bits, and made longer once, behind the loop.
#[test]
fn a_chain_has_no_conversions() {
    check("a chain", chain());
    let code = native(&chain(), Vectors::Base);
    // With a byte between the prefix and the rest if a register has a number above 7.
    let count = |bytes: [u8; 3]| code.windows(4).filter(|w| w[0] == bytes[0] && (w[1..3] == bytes[1..] || w[2..4] == bytes[1..])).count();
    assert_eq!([count([0xF3, 0x0F, 0x58]), count([0xF3, 0x0F, 0x59]), count([0xF3, 0x0F, 0x5A]), count([0xF2, 0x0F, 0x5A])], [1, 1, 1, 0]);
    let words: Vec<u32> = neon(&chain(), Vectors::Auto).as_chunks::<4>().0.iter().map(|w| u32::from_le_bytes(*w)).collect();
    let count = |op: u32, mask: u32| words.iter().filter(|w| **w & mask == op).count();
    // `fadd s`, `fmul s`, `fcvt d, s`, `fcvt s, d`
    let have = [(0x1E20_2800, 0xFFE0_FC00), (0x1E20_0800, 0xFFE0_FC00), (0x1E22_C000, 0xFFFF_FC00), (0x1E62_4000, 0xFFFF_FC00)];
    assert_eq!(have.map(|(op, mask)| count(op, mask)), [1, 1, 1, 0]);
}

/// One mistake of the compiler at one place: the validator finds it where it changes what the program prints, and for ARM64, which
/// does not run here, where it changes the code.
#[cfg(debug_assertions)]
#[test]
fn the_validator_finds_mistakes_in_operations_on_32_bits() {
    use vow_backend::faults::{count_of, with, Case, Fault};
    let cases: Vec<Case> = programs(60)
        .into_iter()
        .map(|(name, program)| {
            let run = interp_session(&program, &[("main", vec![])], None).expect("interpret");
            Case { name, program, checks: false, right: (run.output, run.exits[0].status()) }
        })
        .collect();
    let run = |elf: &[u8]| run_elf_timeout(elf, std::time::Duration::from_secs(5));
    let faults = [Fault::Width, Fault::Swap, Fault::Operand, Fault::Missing, Fault::Twice, Fault::Nothing, Fault::Register];
    // The two operands of most of them may change places, and a step done twice is mostly the same as once.
    let wrong = std::sync::atomic::AtomicUsize::new(0);
    parallel(&faults, |fault| {
        let count = count_of(*fault, &cases, host(), 25, &run);
        assert!(count.wrong >= 1 && 100 * count.found >= 95 * count.wrong, "{}", count.report);
        wrong.fetch_add(count.wrong, std::sync::atomic::Ordering::Relaxed);
    });
    assert!(wrong.into_inner() >= 50);
    let emit = |p: &Program, validate| {
        vow_backend::emit_native(p, &Options { validate, ..Options::default() }, Target::Arm64Linux).map_err(|e| e.message)
    };
    parallel(&[Fault::Width, Fault::Swap, Fault::Operand], |fault| {
        let (mut changed, mut found) = (0, 0);
        for case in cases.iter().take(20) {
            let (right, places) = with(*fault, usize::MAX, || emit(&case.program, false));
            for at in (0..places).step_by(places / 6 + 1) {
                if with(*fault, at, || emit(&case.program, false)).0 != right {
                    changed += 1;
                    found += usize::from(with(*fault, at, || emit(&case.program, true)).0.is_err());
                }
            }
        }
        assert!(changed >= 5 && 100 * found >= 95 * changed, "{fault:?}: {found} of {changed}");
    });
}
