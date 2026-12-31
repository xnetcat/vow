//! Straight-line code on four numbers at a time (`slp/four.rs`), which an x86-64 processor with AVX2 gets:
//! whatever it does, the interpreter must have done the same, and so must the code for processors without.
//!
//! The programs are random functions that load, compute and store four numbers next to each other in the same
//! way, one of them now and then in another way or place; with one number four times, two numbers in turns and
//! constants; with stores through other pointers, calls, output and an end of the program in between; and loops
//! whose variables are fours. Floats are often NaN, infinite, or a zero with a sign.

mod common;
use common::vectors::*;
use common::*;
use vow_backend::Vectors;

/// The memory with integers and with floats, and what nothing is known about when compiling.
const INTS: i64 = 256;
const REALS: i64 = 2048;
const WORDS: i64 = 96;
const ARGS: i64 = 4096;

const FLOATS: [f64; 12] = [0.0, -0.0, 1.0, -1.5, 0.1, 3.0e10, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, f64::MAX, 5.0e-324, 1.0e-40];
const WHOLE: [i64; 8] = [0, 1, 7, 255, -1, i64::MIN, i64::MAX, 1 << 40];

type Four = [Expr; 4];

struct Gen {
    rng: Rng,
    locals: Vec<Ty>,
    /// Statements so far, with the local each value gets.
    steps: Vec<(LocalId, Expr)>,
    /// Integers and floats that were made together.
    fours: [Vec<Four>; 2],
}

fn local(k: usize) -> Expr {
    Expr::Local(LocalId(k as u32))
}

const TYPES: [Ty; 2] = [Ty::I64, Ty::F64];

/// Of a function `f(i, n, ints, reals, others, fours..)`.
const COUNTER: usize = 0;
const BASES: usize = 2;
const FIRST: usize = 5;

impl Gen {
    fn pick<T: Clone>(&mut self, from: &[T]) -> T {
        from[self.rng.below(from.len())].clone()
    }

    fn bind(&mut self, ty: Ty, val: Expr) -> Expr {
        self.locals.push(ty);
        self.steps.push((LocalId(self.locals.len() as u32 - 1), val));
        local(self.locals.len() - 1)
    }

    /// These four, one after another, and seldom with something in between.
    fn all(&mut self, ty: Ty, vals: Four) -> Four {
        vals.map(|v| {
            if self.rng.chance(1) {
                self.disturb();
            }
            self.bind(ty, v)
        })
    }

    fn constant(&mut self, k: usize) -> Expr {
        if k == 1 {
            float(self.pick(&FLOATS))
        } else {
            int(self.pick(&WHOLE))
        }
    }

    fn one(&mut self, k: usize) -> Expr {
        let four = self.pick(&self.fours[k].clone());
        self.pick(&four)
    }

    /// What goes to the same place of four operations.
    fn four(&mut self, k: usize) -> Four {
        match self.rng.below(20) {
            0..=13 => {
                let n = self.fours[k].len();
                let mut four = self.fours[k][n - 1 - self.rng.below(n.min(3))].clone();
                match self.rng.below(50) {
                    0 => four.reverse(),
                    1 => four.swap(0, 1),
                    2 => four.rotate_left(2),
                    3 => four[3] = self.one(k),
                    _ => {}
                }
                four
            }
            14 | 15 => {
                let x = self.one(k);
                [0; 4].map(|_| x.clone())
            }
            16 if self.rng.chance(50) => {
                let (x, y) = (self.one(k), self.one(k));
                [x.clone(), y.clone(), x, y]
            }
            16 => {
                let (x, y) = (self.one(k), self.one(k));
                [x.clone(), x, y.clone(), y]
            }
            17 => {
                let x = self.constant(k);
                [0; 4].map(|_| x.clone())
            }
            18 => [0; 4].map(|_| self.constant(k)),
            _ => [0; 4].map(|_| self.one(k)),
        }
    }

    /// The addresses of four words next to each other, which move with the counter or do not.
    fn places(&mut self, k: usize) -> Four {
        let base = local(BASES + if k == 1 && self.rng.chance(35) { 2 } else { k });
        let word = self.rng.below(12) as i64;
        let scale = self.pick(&[0, 0, 4, 4, 1, 2]);
        let base = if scale == 0 { base } else { add(base, mul(local(COUNTER), int(8 * scale))) };
        [0, 1, 2, 3].map(|w| add(base.clone(), int(8 * (word + w))))
    }

    /// What four numbers in a register do not go along with.
    fn disturb(&mut self) {
        let k = self.rng.below(2);
        match self.rng.below(5) {
            0 => {
                let (at, x) = (self.places(k)[self.rng.below(4)].clone(), self.one(k));
                self.bind(Ty::Unit, prim([PrimOp::Store64, PrimOp::FStore][k], vec![at, x]));
            }
            1 => {
                let x = self.one(k);
                self.bind(Ty::Unit, print(if k == 1 { bits(x) } else { x }));
            }
            2 => {
                // The end of the program, if it comes to that.
                let c = eq(local(COUNTER), int(self.rng.below(16) as i64));
                self.bind(Ty::Unit, if_(c, abort(int(9)), Expr::Unit, Ty::Unit));
            }
            _ => {
                let (at, x) = (self.places(1)[0].clone(), self.one(1));
                let words = int(self.rng.below(3) as i64);
                self.bind(Ty::I64, call(FuncId(0), vec![at, words, x]));
            }
        }
    }

    fn step(&mut self) {
        let k = usize::from(self.rng.chance(75));
        match self.rng.below(20) {
            0..=4 => {
                let at = self.places(k);
                let four = self.all(TYPES[k], at.map(|a| prim([PrimOp::Load64, PrimOp::FLoad][k], vec![a])));
                self.fours[k].push(four);
            }
            5..=13 => {
                let x = self.four(k);
                let one = [PrimOp::FSqrt, PrimOp::FNeg, PrimOp::FAbs, PrimOp::FFloor];
                let two: &[PrimOp] = if k == 1 {
                    &[PrimOp::FAdd, PrimOp::FAdd, PrimOp::FMul, PrimOp::FMul, PrimOp::FSub, PrimOp::FDiv, PrimOp::FMin, PrimOp::FMax]
                } else {
                    &[PrimOp::Add, PrimOp::Sub, PrimOp::And, PrimOp::Or, PrimOp::Xor, PrimOp::Shl, PrimOp::ShrU, PrimOp::Mul]
                };
                let vals = if k == 1 && self.rng.chance(20) {
                    let op = self.pick(&one);
                    x.map(|x| prim(op, vec![x]))
                } else {
                    let op = self.pick(two);
                    let count = int(self.rng.below(64) as i64);
                    let y = if let PrimOp::Shl | PrimOp::ShrU = op { [0; 4].map(|_| count.clone()) } else { self.four(k) };
                    let odd = if self.rng.chance(4) { self.rng.below(4) } else { 4 };
                    let other = self.pick(two);
                    let mut lane = 0;
                    x.map(|x| {
                        lane += 1;
                        prim(if lane - 1 == odd { other } else { op }, vec![x, y[lane - 1].clone()])
                    })
                };
                let four = self.all(TYPES[k], vals);
                self.fours[k].push(four);
            }
            14..=18 => {
                let (at, vals) = (self.places(k), self.four(k));
                let mut lane = 0;
                self.all(
                    Ty::Unit,
                    vals.map(|v| {
                        lane += 1;
                        prim([PrimOp::Store64, PrimOp::FStore][k], vec![at[lane - 1].clone(), v])
                    }),
                );
            }
            _ => self.disturb(),
        }
    }
}

/// `poke(at, n, x)`: writes `x`, `x / 2` and so on into `n` words. It calls itself, so it stays a function.
fn poke() -> Func {
    let [p, n, x] = [0, 1, 2].map(local);
    let rest = call(FuncId(0), vec![add(p.clone(), int(8)), sub(n.clone(), int(1)), prim(PrimOp::FMul, vec![x.clone(), float(0.5)])]);
    let first = prim(PrimOp::FStore, vec![p, x]);
    let body = Expr::Let { local: LocalId(3), val: Box::new(first), body: Box::new(add(int(1), rest)) };
    let locals = vec![Ty::I64, Ty::I64, Ty::F64, Ty::Unit];
    Func { name: "poke".into(), params: 3, locals, ret: Ty::I64, body: if_(lt(int(0), n), body, int(0), Ty::I64) }
}

fn random_program(seed: u64) -> Program {
    let mut rng = Rng(seed.wrapping_mul(0x5851_F42D_4C95_7F2D) ^ 0x1234);
    let types: Vec<usize> = (0..rng.below(4)).map(|_| usize::from(rng.chance(80))).collect();
    let mut params = vec![Ty::I64; FIRST];
    types.iter().for_each(|k| params.extend([TYPES[*k]; 4]));
    let mut g = Gen { rng: Rng(rng.next()), locals: params.clone(), steps: Vec::new(), fours: [Vec::new(), Vec::new()] };
    let variables: Vec<Four> = (0..types.len()).map(|j| [0, 1, 2, 3].map(|w| local(FIRST + 4 * j + w))).collect();
    types.iter().zip(&variables).for_each(|(k, v)| g.fours[*k].push(v.clone()));
    for k in 0..2 {
        let at = g.places(k);
        let four = at.map(|a| g.bind(TYPES[k], prim([PrimOp::Load64, PrimOp::FLoad][k], vec![a])));
        g.fours[k].push(four);
    }
    (0..3 + rng.below(14)).for_each(|_| g.step());
    if g.rng.chance(70) {
        // The last one is used for something.
        let (at, last) = (g.places(1), g.fours[1].last().expect("one was loaded").clone());
        for (at, x) in at.into_iter().zip(last) {
            g.bind(Ty::Unit, prim(PrimOp::FStore, vec![at, x]));
        }
    }
    let mut next: Vec<Expr> = vec![add(local(COUNTER), int(1))];
    next.extend((1..FIRST).map(local));
    for (j, k) in types.iter().enumerate() {
        let same: Vec<usize> = (0..types.len()).filter(|i| types[*i] == *k).collect();
        next.extend(match g.rng.below(6) {
            0 => variables[same[(same.iter().position(|i| *i == j).expect("itself") + 1) % same.len()]].clone(),
            1 => [1, 0, 3, 2].map(|w: usize| variables[j][w].clone()),
            _ => g.four(*k),
        });
    }
    // Behind the loop everything that went round, and a sum of the last four.
    let mut end = int(0);
    let mut show = |x: Expr, k: usize, end: Expr| {
        g.locals.push(Ty::Unit);
        let val = Box::new(print(if k == 1 { bits(x) } else { x }));
        Expr::Let { local: LocalId(g.locals.len() as u32 - 1), val, body: Box::new(end) }
    };
    for (k, v) in types.iter().zip(&variables) {
        for x in v {
            end = show(x.clone(), *k, end);
        }
        let sum = |a: &Expr, b: &Expr| prim([PrimOp::Add, PrimOp::FAdd][*k], vec![a.clone(), b.clone()]);
        end = show(sum(&sum(&v[0], &v[1]), &sum(&v[2], &v[3])), *k, end);
    }
    let mut body = call(FuncId(1), next);
    for (l, val) in g.steps.into_iter().rev() {
        body = Expr::Let { local: l, val: Box::new(val), body: Box::new(body) };
    }
    let body = if_(lt(local(COUNTER), local(1)), body, end, Ty::I64);
    let f = Func { name: "f".into(), params: params.len() as u32, locals: g.locals, ret: Ty::I64, body };

    let mut table: Vec<u8> = Vec::new();
    let mut locals = Vec::new();
    let mut calls: Vec<Expr> = Vec::new();
    for _ in 0..1 + rng.below(2) {
        let mut arg = |x: Expr| {
            let at = int(ARGS + table.len() as i64);
            let (bytes, read) = match x {
                Expr::Int(n) => (n.to_le_bytes(), PrimOp::Load64),
                Expr::F64(n) => (n.to_le_bytes(), PrimOp::FLoad),
                _ => unreachable!("a constant"),
            };
            table.extend(bytes);
            prim(read, vec![at])
        };
        // The third pointer goes to the floats, too, and mostly not where the second one does.
        let other = REALS + 8 * rng.below(40) as i64;
        let mut args = vec![int(0), arg(int(rng.below(9) as i64)), arg(int(INTS)), arg(int(REALS)), arg(int(other))];
        for k in &types {
            args.extend([0; 4].map(|_| arg(if *k == 1 { float(FLOATS[rng.below(12)]) } else { int(WHOLE[rng.below(8)]) })));
        }
        calls.push(print(call(FuncId(1), args)));
    }
    calls.extend((0..WORDS).map(|w| print(bits(prim(PrimOp::FLoad, vec![int(REALS + 8 * w)])))));
    calls.push(print_bytes(int(INTS), int(8 * WORDS)));
    let mut body = int(0);
    for c in calls.into_iter().rev() {
        locals.push(Ty::Unit);
        body = Expr::Let { local: LocalId(locals.len() as u32 - 1), val: Box::new(c), body: Box::new(body) };
    }
    let main = Func { name: "main".into(), params: 0, locals, ret: Ty::I64, body };
    let ints: Vec<u8> = (0..8 * WORDS).map(|_| rng.next() as u8).collect();
    let real = |rng: &mut Rng| if rng.chance(15) { FLOATS[rng.below(12)] } else { (rng.below(2001) as f64 - 700.0) / 8.0 };
    let reals: Vec<u8> = (0..WORDS).flat_map(|_| real(&mut rng).to_le_bytes()).collect();
    let data = vec![(INTS, ints), (REALS, reals), (ARGS, table)];
    Program { types: vec![], funcs: vec![poke(), f, main], main: FuncId(2), imports: vec![], exports: vec![], data }
}

/// How often there is arithmetic on four floats: a VEX prefix of two or three bytes that says 32 bytes and
/// binary64, and one of `sqrt`, `add`, `mul`, `sub` and `div`.
fn fours(p: &Program) -> usize {
    let code = native(p, Vectors::Auto);
    let is = |w: &[u8]| {
        let (last, op) = if w[0] == 0xC4 { (w[2], w[3]) } else { (w[1], w[2]) };
        matches!(w[0], 0xC4 | 0xC5) && last & 7 == 5 && matches!(op, 0x51 | 0x58 | 0x59 | 0x5C | 0x5E)
    };
    code.windows(4).filter(|w| is(w)).count()
}

fn check_seeds(from: u64) {
    let programs: Vec<(String, Program)> = (from..from + 250).map(|s| (format!("four {s}"), random_program(s))).collect();
    if host() == Target::X86_64Linux {
        let with = programs.iter().filter(|p| fours(&p.1) > 0).count();
        assert!(with > 100, "only {with} of {} programs have fours", programs.len());
    }
    compare_all(&programs);
}

#[test]
fn random_programs_with_fours() {
    check_seeds(0);
}

#[test]
fn more_random_programs_with_fours() {
    check_seeds(1000);
}

/// Without a second body, a processor that lacks AVX2 gets a message and no output.
#[test]
fn a_program_for_avx2_alone_says_so_elsewhere() {
    let p = random_program(3);
    let alone = native(&p, Vectors::Avx2);
    assert!(alone != native(&p, Vectors::Auto));
    if !matches!(host(), Target::X86_64Linux | Target::X86_64Windows | Target::X86_64FreeBsd) {
        return;
    }
    let exe = without_avx2(&alone).expect("it asks for the processor");
    let (output, status) = run_elf_bounded(&exe).expect("it runs");
    assert_eq!((output.len(), status), (0, 134));
    let message = b"this program was built for a processor with AVX2, and this one has none\n";
    assert!(alone.windows(message.len()).any(|w| w == message));
}
