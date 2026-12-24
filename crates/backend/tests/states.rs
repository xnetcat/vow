//! Loops that are interpreters: a state that is only there to be multiplied by the size of a record, a
//! loaded number whose low bits decide what the turn does, and more variables than there are registers.
//!
//! That is what four passes are for: keeping the product in place of the state (`strength.rs`), a chain of
//! tests of a value and of a mask of it as one jump (`switches` in `mopt.rs`), other places for a value in an
//! inner loop or through one (`split.rs`), and pointers that hold the address in the process (`near.rs`). So
//! states here come from anywhere (a constant more, a loaded number, another state), wrap, have one factor or
//! two, or are needed as they are as well; tests come in any order, twice, with other masks; loops are in each
//! other, need the values of the loops around them or do not, and are called from one place or from several;
//! pointers move, become each other, are in one address together, and are numbers for somebody.
//!
//! Every program runs on the interpreter, as Wasm and natively, with bounds checks and without.
mod common;
use common::*;

/// Words that decide what happens, and words that the loops write.
const TABLE: i64 = 1024;
const OUT: i64 = 4096;
const FLOATS: i64 = 16384;
const WORDS: i64 = 64;

const FACTORS: [i64; 16] = [3, 5, 24, 40, 7, 16, 32, -24, 12, 1000, -1, 0, 8, i64::MIN, (1 << 40) + 24, i64::MAX];
const BIN: [PrimOp; 9] =
    [PrimOp::Add, PrimOp::Sub, PrimOp::Mul, PrimOp::And, PrimOp::Or, PrimOp::Xor, PrimOp::Shl, PrimOp::ShrU, PrimOp::MulHigh];

fn local(k: usize) -> Expr {
    Expr::Local(LocalId(k as u32))
}

/// `let local = val; body`
fn wrap(body: Expr, (local, val): (LocalId, Expr)) -> Expr {
    Expr::Let { local, val: Box::new(val), body: Box::new(body) }
}

/// A loop: `n` more turns, then the states, then pointers, then integers, then floats.
#[derive(Clone, Copy)]
struct Shape {
    states: usize,
    pointers: usize,
    ints: usize,
    floats: usize,
}

impl Shape {
    fn first_int(self) -> usize {
        1 + self.states + self.pointers
    }

    fn types(self) -> Vec<Ty> {
        let mut types = vec![Ty::I64; self.first_int() + self.ints];
        types.extend(vec![Ty::F64; self.floats]);
        types
    }
}

struct Gen<'a> {
    rng: &'a mut Rng,
    locals: Vec<Ty>,
    steps: Vec<(LocalId, Expr)>,
    /// The numbers there are; those of the states only if something else than the product needs them.
    ints: Vec<Expr>,
    reals: Vec<Expr>,
    me: FuncId,
    shape: Shape,
    /// What the states are multiplied by.
    factors: Vec<i64>,
    inner: &'a [(FuncId, Shape)],
}

impl Gen<'_> {
    fn bind(&mut self, ty: Ty, val: Expr) -> Expr {
        let l = LocalId(self.locals.len() as u32);
        self.locals.push(ty);
        self.steps.push((l, val));
        Expr::Local(l)
    }

    fn constant(&mut self) -> i64 {
        match self.rng.below(5) {
            0 => self.rng.next() as i64 >> self.rng.below(60),
            1 => [i64::MIN, i64::MAX, 1 << 32, -(1 << 31), 0x0101_0101_0101_0101][self.rng.below(5)],
            _ => self.rng.below(20) as i64 - 6,
        }
    }

    fn int(&mut self) -> Expr {
        if self.ints.is_empty() || self.rng.chance(15) {
            return int(self.constant());
        }
        self.ints[self.rng.below(self.ints.len())].clone()
    }

    fn real(&mut self) -> Expr {
        if self.reals.is_empty() || self.rng.chance(15) {
            return float([1.0, 0.5, -3.0, 0.1][self.rng.below(4)]);
        }
        self.reals[self.rng.below(self.reals.len())].clone()
    }

    fn place(&mut self, base: i64) -> Expr {
        let x = self.int();
        add(int(base), mul(prim(PrimOp::And, vec![x, int(WORDS - 1)]), int(8)))
    }

    /// One of the pointers, a little more than it, or a new one. All of them stay in the words behind `OUT`.
    fn pointer(&mut self) -> Expr {
        let first = 1 + self.shape.states;
        match self.rng.below(10) {
            0 => self.place(OUT),
            1 => int(OUT + 8 * self.rng.below(WORDS as usize) as i64),
            _ if self.shape.pointers == 0 => self.place(OUT),
            2..=4 => add(local(first + self.rng.below(self.shape.pointers)), int(8 * self.rng.below(4) as i64)),
            _ => local(first + self.rng.below(self.shape.pointers)),
        }
    }

    /// An address near a pointer, or where two of them lead.
    fn near(&mut self) -> Expr {
        let p = self.pointer();
        let more = 8 * [0, 1, 2, 15, 16, 17, 60][self.rng.below(7)];
        let p = add(p, int(more));
        match self.rng.below(8) {
            0 => {
                let x = self.int();
                add(p, prim(PrimOp::And, vec![x, int(56)]))
            }
            1 => {
                let x = self.int();
                add(p, mul(prim(PrimOp::And, vec![x, int(7)]), int(8)))
            }
            2 => {
                let q = self.pointer();
                sub(add(p, q), int(OUT))
            }
            // An address as an index, which cannot take a constant along.
            3 => {
                let q = self.pointer();
                add(p, prim(PrimOp::And, vec![mul(q, int(8)), int(120)]))
            }
            _ => p,
        }
    }

    /// `state * factor`, or that of a constant more.
    fn product(&mut self, k: usize) -> Expr {
        let p = local(1 + k);
        let p = match self.rng.below(4) {
            0 => add(p, int(self.constant())),
            1 => sub(add(p, int(self.constant())), int(self.constant())),
            _ => p,
        };
        let factor = if self.rng.chance(6) { FACTORS[self.rng.below(FACTORS.len())] } else { self.factors[k] };
        if factor > 0 && factor.count_ones() == 1 && self.rng.chance(60) {
            prim(PrimOp::Shl, vec![p, int(i64::from(factor.trailing_zeros()) + 64 * self.rng.below(2) as i64)])
        } else {
            mul(p, int(factor))
        }
    }

    fn step(&mut self) {
        match self.rng.below(17) {
            0..=4 => {
                let op = BIN[self.rng.below(BIN.len())];
                let (x, y) = (self.int(), self.int());
                let x = self.bind(Ty::I64, prim(op, vec![x, y]));
                self.ints.push(x);
            }
            5 => {
                let x = self.int();
                let x = self.bind(Ty::I64, prim(PrimOp::Ctz, vec![x]));
                self.ints.push(x);
            }
            6 => {
                let at = self.place(OUT);
                let x = self.bind(Ty::I64, load64(at));
                self.ints.push(x);
            }
            7 => {
                let (at, x) = (self.place(OUT), self.int());
                self.bind(Ty::Unit, store64(at, x));
            }
            8 | 9 if self.shape.floats > 0 => {
                let (x, y) = (self.real(), self.real());
                let op = [PrimOp::FAdd, PrimOp::FMul, PrimOp::FMin][self.rng.below(3)];
                let x = self.bind(Ty::F64, prim(op, vec![x, y]));
                self.reals.push(x);
            }
            8 | 9 => {
                let (x, by) = (self.int(), [3, 7, -8, 10][self.rng.below(4)]);
                let x = self.bind(Ty::I64, div(x, int(by)));
                self.ints.push(x);
            }
            10 | 11 => {
                let (at, wide) = (self.near(), self.rng.chance(80));
                let x = self.bind(Ty::I64, if wide { load64(at) } else { load8(at) });
                self.ints.push(x);
            }
            12 | 13 => {
                let (at, x, wide) = (self.near(), self.int(), self.rng.chance(80));
                self.bind(Ty::Unit, if wide { store64(at, x) } else { store8(at, x) });
            }
            // Changed in place.
            14 => {
                let (p, x) = (self.pointer(), self.int());
                self.bind(Ty::Unit, store64(p.clone(), add(load64(p), x)));
            }
            // The pointer itself is a number that somebody needs.
            15 if self.rng.chance(40) => {
                let p = self.pointer();
                match self.rng.below(4) {
                    0 => drop(self.bind(Ty::Unit, print(p))),
                    1 => {
                        let at = self.near();
                        self.bind(Ty::Unit, store64(at, p));
                    }
                    2 => drop(self.bind(Ty::Unit, print_bytes(p, int(3)))),
                    _ => self.ints.push(p),
                }
            }
            _ if !self.inner.is_empty() => {
                let x = self.inner_loop();
                let x = self.bind(Ty::I64, x);
                self.ints.push(x);
            }
            _ => {
                let x = self.int();
                self.bind(Ty::Unit, print(x));
            }
        }
    }

    fn inner_loop(&mut self) -> Expr {
        let (f, shape) = self.inner[self.rng.below(self.inner.len())];
        let turns = if self.rng.chance(70) {
            int(1 + self.rng.below(6) as i64)
        } else {
            let x = self.int();
            prim(PrimOp::And, vec![x, int(3)])
        };
        let mut args = vec![turns];
        args.extend((0..shape.states).map(|_| self.int()));
        // With nothing added, so that they stay near.
        args.extend((0..shape.pointers).map(|_| if self.shape.pointers > 0 { local(1 + self.shape.states) } else { self.place(OUT) }));
        args.extend((0..shape.ints).map(|_| self.int()));
        args.extend((0..shape.floats).map(|_| self.real()));
        call(f, args)
    }

    /// The next turn. Most variables stay what they are.
    fn next(&mut self) -> Expr {
        let mut args = vec![sub(local(0), int(1))];
        for k in 0..self.shape.states {
            args.push(match self.rng.below(8) {
                0..=3 => add(local(1 + k), int(1)),
                4 => add(local(1 + k), int(self.constant())),
                5 => int(self.constant()),
                6 if self.shape.states > 1 => local(1 + self.rng.below(self.shape.states)),
                _ => self.int(),
            });
        }
        for k in 0..self.shape.pointers {
            let same = local(1 + self.shape.states + k);
            args.push(if self.rng.chance(40) { same } else { self.pointer() });
        }
        for k in 0..self.shape.ints {
            let same = local(self.shape.first_int() + k);
            args.push(if self.rng.chance(65) { same } else { self.int() });
        }
        for k in 0..self.shape.floats {
            let same = local(self.shape.first_int() + self.shape.ints + k);
            args.push(if self.rng.chance(65) { same } else { self.real() });
        }
        call(self.me, args)
    }

    /// A few steps and the next turn, with nothing of that known outside.
    fn arm(&mut self) -> Expr {
        let (steps, ints, reals) = (std::mem::take(&mut self.steps), self.ints.clone(), self.reals.clone());
        for _ in 0..self.rng.below(4) {
            self.step();
        }
        let next = self.next();
        (self.ints, self.reals) = (ints, reals);
        std::mem::replace(&mut self.steps, steps).into_iter().rev().fold(next, wrap)
    }

    /// Tests of `w`, or of some bits of it, one after the other.
    fn tests(&mut self, w: &Expr) -> Expr {
        let mask = [7, 7, 7, 15, 3, 1 << 40 | 3][self.rng.below(6)];
        let masked = |m: i64| prim(PrimOp::And, vec![w.clone(), int(m)]);
        let tag = if self.rng.chance(85) { self.bind(Ty::I64, masked(mask)) } else { w.clone() };
        let count = self.rng.below(9);
        let mut cases: Vec<i64> = (0..8).collect();
        for k in 0..8 {
            cases.swap(k, k + self.rng.below(8 - k));
        }
        if self.rng.chance(20) {
            cases[1] = cases[0];
        }
        let last = self.arm();
        (0..count).rev().fold(last, |rest, k| {
            let of = match self.rng.below(12) {
                0 => masked(mask),
                1 => masked(5),
                2 => w.clone(),
                _ => tag.clone(),
            };
            let is = eq(of, int(cases[k]));
            let then = self.arm();
            if self.rng.chance(90) {
                if_(is, then, rest, Ty::I64)
            } else {
                if_(if_(is, boolean(false), boolean(true), Ty::Bool), rest, then, Ty::I64)
            }
        })
    }
}

fn random_loop(rng: &mut Rng, me: FuncId, inner: &[(FuncId, Shape)]) -> (Func, Shape) {
    let floats = if rng.chance(30) { 1 + rng.below(18) } else { 0 };
    let shape = Shape { states: 1 + rng.below(2), pointers: rng.below(4), ints: 1 + rng.below(16), floats };
    let params = shape.types();
    let factors = (0..shape.states).map(|_| FACTORS[rng.below(FACTORS.len())]).collect();
    let first = shape.first_int();
    let ints: Vec<Expr> = (first..first + shape.ints).map(local).collect();
    let reals = (first + shape.ints..params.len()).map(local).collect();
    let mut g = Gen { rng, locals: params.clone(), steps: Vec::new(), ints, reals, me, shape, factors, inner };
    if g.rng.chance(12) {
        g.ints.push(local(1));
    }
    // Some turns do not need the product.
    let always = g.rng.chance(85);
    let known = (g.ints.clone(), g.reals.clone());
    let mut w = int(0);
    for k in 0..shape.states {
        for _ in 0..1 + g.rng.below(3) {
            let p = g.product(k);
            let p = g.bind(Ty::I64, p);
            w = prim(PrimOp::Xor, vec![w, p.clone()]);
            if g.rng.chance(40) {
                g.ints.push(p);
            }
        }
    }
    let at = add(int(TABLE), prim(PrimOp::And, vec![w, int(8 * (WORDS - 1))]));
    let w = g.bind(Ty::I64, load64(at));
    g.ints.push(w.clone());
    for _ in 0..g.rng.below(6) {
        g.step();
    }
    let turn = g.tests(&w);
    let turn = std::mem::take(&mut g.steps).into_iter().rev().fold(turn, wrap);
    let turn = if always {
        turn
    } else {
        (g.ints, g.reals) = known;
        let x = g.int();
        let other = g.arm();
        if_(lt(x, int(3)), other, turn, Ty::I64)
    };
    let sum = (1..params.len()).fold(int(1), |s, k| {
        let x = if params[k] == Ty::F64 { bits(local(k)) } else { local(k) };
        prim(PrimOp::Xor, vec![mul(s, int(0x0100_0000_01B3)), x])
    });
    let body = if_(lt(int(0), local(0)), turn, sum, Ty::I64);
    (Func { name: format!("f{}", me.0), params: params.len() as u32, locals: g.locals, ret: Ty::I64, body }, shape)
}

fn random_program(seed: u64) -> Program {
    let mut rng = Rng(seed.wrapping_mul(0x5851_F42D_4C95_7F2D) ^ 0x57A7E5);
    let mut funcs = Vec::new();
    let mut loops = Vec::new();
    for k in 0..1 + rng.below(3) {
        // Loops of the last level, so that the depth is bounded and so are the turns.
        let from = loops.len() - loops.len().min(1);
        let (f, shape) = random_loop(&mut rng, FuncId(k as u32), &loops[from..]);
        funcs.push(f);
        loops.push((FuncId(k as u32), shape));
    }
    let words = |rng: &mut Rng, n: i64| (0..n).flat_map(|_| (rng.next() as i64 >> rng.below(64)).to_le_bytes()).collect::<Vec<u8>>();
    // The arguments are read from memory, so that nothing is known about them.
    let mut steps = Vec::new();
    for (f, shape) in &loops {
        let mut args = vec![int(4 + rng.below(12) as i64)];
        for (k, ty) in shape.types().into_iter().enumerate().skip(1) {
            let at = (k as i64 + 7 * i64::from(f.0)) % WORDS;
            let pointer = (1 + shape.states..shape.first_int()).contains(&k);
            args.push(if pointer {
                add(int(OUT), prim(PrimOp::And, vec![load64(int(TABLE + 8 * at)), int(8 * (WORDS - 1))]))
            } else if ty == Ty::F64 {
                prim(PrimOp::FLoad, vec![int(FLOATS + 8 * at)])
            } else {
                load64(int(TABLE + 8 * at))
            });
        }
        steps.push(print(call(*f, args)));
    }
    steps.extend((0..WORDS).map(|k| print(load64(int(OUT + 8 * k)))));
    let locals = vec![Ty::Unit; steps.len()];
    let body = steps.into_iter().enumerate().rev().fold(int(0), |body, (k, s)| wrap(body, (LocalId(k as u32), s)));
    let main = FuncId(funcs.len() as u32);
    funcs.push(Func { name: "main".into(), params: 0, locals, ret: Ty::I64, body });
    let data = vec![
        (TABLE, words(&mut rng, WORDS)),
        (OUT, words(&mut rng, WORDS)),
        (FLOATS, (0..WORDS).flat_map(|_| ((rng.below(4001) as f64 - 1000.0) / 8.0).to_le_bytes()).collect()),
    ];
    Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data }
}

fn run(seeds: std::ops::Range<u64>) {
    let programs: Vec<(String, Program)> = seeds.map(|s| (format!("seed {s}"), random_program(s))).collect();
    programs.chunks(400).for_each(|c| drop(check_all(c)));
}

#[test]
fn random_states_0() {
    run(0..250);
}
#[test]
fn random_states_1() {
    run(250..500);
}

/// `VOW_SEEDS=from..to`: more seeds, or one failing seed (manual).
#[test]
#[ignore]
fn chosen_state_seeds() {
    run(seeds());
}
