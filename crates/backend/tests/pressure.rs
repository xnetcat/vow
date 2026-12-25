//! More values than there are registers, around calls that are rare (`ra.rs`): whatever is kept
//! where, the interpreter must have done the same.
//!
//! Programs are loops with many variables of both types, whose turns compute new ones from them,
//! two next to each other in memory at once now and then, and change their places. Between that are
//! branches that the compiler thinks rare or not, in each other or not, behind which there are
//! calls: of functions that destroy few registers or all, that take arguments in registers and on
//! the stack, that come back to the loop, and of the runtime. What is computed before a call is
//! needed after it, or in one of the next turns only, or never.
//!
//! Every program runs natively, with bounds checks and without.
mod common;
use common::*;

/// What the loops read and write: words that are integers, and words that are floats.
const INTS: i64 = 256;
const REALS: i64 = 8192;
const ARGS: i64 = 16384;
const WORDS: i64 = 16;

/// Calls itself without being a loop, so that it stays a call; destroys few registers.
const COUNT: FuncId = FuncId(0);
/// The same with floats.
const HALVE: FuncId = FuncId(1);
/// Has more arguments than there are registers for them.
const MIX: FuncId = FuncId(2);
/// Too large to be inlined, though it needs few registers, and leaves those of its floats as they are: only passing them
/// writes those. (What calls itself is thought to destroy all registers.)
const HOLD: FuncId = FuncId(3);

const BIN: [PrimOp; 8] = [PrimOp::Add, PrimOp::Sub, PrimOp::Mul, PrimOp::And, PrimOp::Or, PrimOp::Xor, PrimOp::Shl, PrimOp::ShrU];
const FBIN: [PrimOp; 6] = [PrimOp::FAdd, PrimOp::FSub, PrimOp::FMul, PrimOp::FDiv, PrimOp::FMin, PrimOp::FMax];

fn local(k: usize) -> Expr {
    Expr::Local(LocalId(k as u32))
}

fn func(name: &str, params: &[Ty], ret: Ty, body: Expr) -> Func {
    Func { name: name.into(), params: params.len() as u32, locals: params.to_vec(), ret, body }
}

fn helpers() -> Vec<Func> {
    let [n, x] = [0, 1].map(local);
    let less = || sub(n.clone(), int(1));
    let count = add(prim(PrimOp::Xor, vec![x.clone(), n.clone()]), call(COUNT, vec![less(), mul(x.clone(), int(3))]));
    let halve = prim(PrimOp::FAdd, vec![x.clone(), call(HALVE, vec![less(), prim(PrimOp::FMul, vec![x.clone(), float(0.5)])])]);
    let mut types = vec![Ty::I64; 9];
    types.extend([Ty::F64; 10]);
    let sum = (1..9).fold(int(7), |s, k| add(mul(s, int(5)), local(k)));
    let sum = (9..19).fold(sum, |s, k| prim(PrimOp::Xor, vec![mul(s, int(9)), bits(local(k))]));
    let args = (0..19).map(|k| if k == 0 { sub(local(0), int(1)) } else { local(if k < 9 { 9 - k } else { 27 - k }) }).collect();
    let mix = add(sum, call(MIX, args));
    let floats = [2, 3, 4].map(local);
    let mixed = (0..80).fold(x.clone(), |s, k| prim(PrimOp::Xor, vec![mul(s, int(2 * k + 9)), load64(int(INTS + 8 * (k % WORDS)))]));
    let hold = floats.into_iter().fold(add(mixed, n.clone()), |s, x| prim(PrimOp::Xor, vec![mul(s, int(9)), bits(x)]));
    vec![
        func("count", &[Ty::I64, Ty::I64], Ty::I64, if_(lt(int(0), n.clone()), count, x.clone(), Ty::I64)),
        func("halve", &[Ty::I64, Ty::F64], Ty::F64, if_(lt(int(0), n.clone()), halve, x.clone(), Ty::F64)),
        func("mix", &types, Ty::I64, if_(lt(int(0), n), mix, int(1), Ty::I64)),
        func("hold", &[Ty::I64, Ty::I64, Ty::F64, Ty::F64, Ty::F64], Ty::I64, hold),
    ]
}

struct Gen<'a> {
    rng: &'a mut Rng,
    locals: Vec<Ty>,
    /// The numbers there are, of either type.
    values: [Vec<Expr>; 2],
    /// Statements so far: the local that each value gets.
    steps: Vec<(LocalId, Expr)>,
    /// The function itself, its parameters, and those that can be called: with parameters.
    me: FuncId,
    params: Vec<Ty>,
    others: &'a [(FuncId, Vec<Ty>)],
}

impl Gen<'_> {
    fn bind(&mut self, ty: Ty, val: Expr) -> Expr {
        let l = LocalId(self.locals.len() as u32);
        self.locals.push(ty);
        self.steps.push((l, val));
        Expr::Local(l)
    }

    fn keep(&mut self, ty: Ty, val: Expr) {
        let x = self.bind(ty, val);
        self.values[usize::from(ty == Ty::F64)].push(x);
    }

    /// Some number: any, one of the last ones, or a constant.
    fn one(&mut self, ty: Ty) -> Expr {
        if self.rng.chance(12) {
            let k = self.rng.below(9);
            let wide = [0, 1, -1, 3, 1 << 40, i64::MIN, 0x0123_4567_89AB_CDEF, 255, -(1 << 33)];
            return if ty == Ty::F64 { float([0.0, 1.0, -0.5, 0.1, 1.0e300, -0.0, f64::INFINITY, 3.0, 1.0e-9][k]) } else { int(wide[k]) };
        }
        let of = &self.values[usize::from(ty == Ty::F64)];
        let last = if self.rng.chance(40) { of.len().min(4) } else { of.len() };
        of[of.len() - 1 - self.rng.below(last)].clone()
    }

    /// The address of one of the words of a type, unknown to the compiler or not.
    fn place(&mut self, ty: Ty, words: i64) -> Expr {
        let base = int(if ty == Ty::F64 { REALS } else { INTS });
        if self.rng.chance(40) {
            return add(base, int(8 * self.rng.below((WORDS - words) as usize) as i64));
        }
        let x = self.one(Ty::I64);
        add(base, mul(prim(PrimOp::And, vec![x, int(7)]), int(8)))
    }

    /// Whether to go a way that is thought rare, or as good as any.
    fn condition(&mut self) -> Expr {
        let x = self.one(Ty::I64);
        let y = self.one(Ty::I64);
        match self.rng.below(5) {
            0 => lt(x, y),
            1 => lt(prim(PrimOp::And, vec![x, int(3)]), int(2)),
            k => eq(prim(PrimOp::And, vec![x, int([3, 7, 15][k - 2])]), int(2 + self.rng.below(2) as i64)),
        }
    }

    /// Something that is called and gives a number of the type.
    fn call(&mut self, ty: Ty) -> Expr {
        let few = int(self.rng.below(3) as i64);
        if ty == Ty::F64 {
            let x = self.one(Ty::F64);
            return call(HALVE, vec![few, x]);
        }
        match self.rng.below(10) {
            8 | 9 => call(HOLD, [vec![few, self.one(Ty::I64)], (0..3).map(|_| self.one(Ty::F64)).collect()].concat()),
            0..=2 => {
                let x = self.one(Ty::I64);
                call(COUNT, vec![few, x])
            }
            3 => {
                let args = (0..19).map(|k| if k == 0 { few.clone() } else { self.one(if k < 9 { Ty::I64 } else { Ty::F64 }) }).collect();
                call(MIX, args)
            }
            4 => {
                let mut print = |ty| {
                    let x = self.one(ty);
                    print(if ty == Ty::F64 { bits(x) } else { x })
                };
                let two = [print(Ty::I64), print(Ty::F64)];
                let [a, b] = two.map(|p| self.bind(Ty::Unit, p));
                drop((a, b));
                let x = self.one(Ty::I64);
                call(COUNT, vec![few, x])
            }
            5 => {
                let more = prim(PrimOp::And, vec![self.one(Ty::I64), int(8)]);
                mem_grow(more)
            }
            6 if !self.others.is_empty() => {
                let (f, params) = self.others[self.rng.below(self.others.len())].clone();
                self.turns(f, &params, 2, Expr::Int(0))
            }
            // The loop again, for the last few turns at most.
            _ => self.turns(self.me, &self.params.clone(), 1, Expr::Int(1)),
        }
    }

    /// `f` with some numbers, for `n` turns. `level`: what is added to how deep the calls are.
    fn turns(&mut self, f: FuncId, params: &[Ty], n: i64, level: Expr) -> Expr {
        let mut args = vec![int(0), int(n), add(local(2), level)];
        for ty in &params[3..] {
            args.push(self.one(*ty));
        }
        call(f, args)
    }

    /// What `inside` binds is only done if `c` is true: the value is that of the last one, or `other`.
    fn only_if(&mut self, c: Expr, ty: Ty, other: Expr, inside: impl FnOnce(&mut Self) -> Expr) -> Expr {
        let (steps, values) = (std::mem::take(&mut self.steps), self.values.clone());
        let last = inside(self);
        let body = std::mem::replace(&mut self.steps, steps).into_iter().rev().fold(last, wrap);
        self.values = values;
        if_(c, body, other, ty)
    }

    fn step(&mut self, depth: usize) {
        let ty = if self.rng.chance(45) { Ty::F64 } else { Ty::I64 };
        let (x, y) = (self.one(ty), self.one(ty));
        match self.rng.below(22) {
            // Instructions that destroy registers, which are not calls.
            20 | 21 => {
                let (x, y) = (self.one(Ty::I64), self.one(Ty::I64));
                let k = 3 + self.rng.below(100) as i64;
                let y = if self.rng.chance(30) { int(k) } else { prim(PrimOp::Or, vec![y, int(1)]) };
                let x = if self.rng.chance(50) { div(x, y) } else { rem(x, y) };
                self.keep(Ty::I64, x);
            }
            0..=8 => {
                let op = if ty == Ty::F64 { FBIN[self.rng.below(FBIN.len())] } else { BIN[self.rng.below(BIN.len())] };
                let shift = matches!(op, PrimOp::Shl | PrimOp::ShrU) && self.rng.chance(50);
                let y = if shift { int(self.rng.below(64) as i64) } else { y };
                self.keep(ty, prim(op, vec![x, y]));
            }
            9 => self.keep(Ty::F64, prim(PrimOp::FSqrt, vec![if ty == Ty::F64 { x } else { float(2.0) }])),
            10 => self.keep(Ty::I64, bits(if ty == Ty::F64 { x } else { float(0.75) })),
            11 => {
                let at = self.place(ty, 1);
                self.keep(ty, prim(if ty == Ty::F64 { PrimOp::FLoad } else { PrimOp::Load64 }, vec![at]));
            }
            12 => {
                let at = self.place(ty, 1);
                self.bind(Ty::Unit, prim(if ty == Ty::F64 { PrimOp::FStore } else { PrimOp::Store64 }, vec![at, x]));
            }
            13 => {
                // Two numbers at once, and maybe a call before they are stored.
                let (from, to) = (self.place(Ty::F64, 2), self.place(Ty::F64, 2));
                let (from, to) = (self.bind(Ty::I64, from), self.bind(Ty::I64, to));
                let f = self.one(Ty::F64);
                let two = [0, 8].map(|k| {
                    let x = prim(PrimOp::FLoad, vec![add(from.clone(), int(k))]);
                    self.bind(Ty::F64, prim(PrimOp::FSqrt, vec![prim(PrimOp::FMul, vec![x, f.clone()])]))
                });
                if self.rng.chance(60) {
                    self.rare(depth);
                }
                for (k, x) in two.into_iter().enumerate() {
                    self.bind(Ty::Unit, prim(PrimOp::FStore, vec![add(to.clone(), int(8 * k as i64)), x]));
                }
            }
            _ => self.rare(depth),
        }
    }

    /// A call behind one branch or several, or behind none.
    fn rare(&mut self, depth: usize) {
        let ty = if self.rng.chance(35) { Ty::F64 } else { Ty::I64 };
        if self.rng.chance(12) {
            let x = self.call(ty);
            return self.keep(ty, x);
        }
        let c = self.condition();
        let other = self.one(ty);
        let within = 1 + self.rng.below(3);
        let x = self.only_if(c, ty, other, |g| {
            for _ in 0..within {
                if depth < 3 {
                    g.step(depth + 1);
                }
            }
            g.call(ty)
        });
        self.keep(ty, x);
    }
}

/// `let local = val; body`
fn wrap(body: Expr, (local, val): (LocalId, Expr)) -> Expr {
    Expr::Let { local, val: Box::new(val), body: Box::new(body) }
}

/// `f(i, n, level, ..)`: `n - i` turns of a random body. Too deep calls do nothing.
fn random_function(rng: &mut Rng, me: FuncId, others: &[(FuncId, Vec<Ty>)]) -> (Func, Vec<Ty>) {
    let many = if rng.chance(50) { 4 } else { 20 };
    let (ints, floats) = (1 + rng.below(14), 1 + rng.below(many));
    let mut params = vec![Ty::I64; 3 + ints];
    params.extend(vec![Ty::F64; floats]);
    let of = |ty: Ty| (3..params.len()).filter(|k| params[*k] == ty).map(local).collect::<Vec<_>>();
    let values = [of(Ty::I64), of(Ty::F64)];
    let mut g = Gen { rng, locals: params.clone(), values, steps: Vec::new(), me, params: params.clone(), others };
    for _ in 0..2 + g.rng.below(14) {
        g.step(0);
    }
    let mut next = vec![add(local(0), int(1)), local(1), local(2)];
    for (k, ty) in params.iter().enumerate().skip(3) {
        // Most stay what they are, some change places.
        next.push(if g.rng.chance(50) { local(k) } else { g.one(*ty) });
    }
    let body = std::mem::take(&mut g.steps).into_iter().rev().fold(call(me, next), wrap);
    let sum = (3..params.len()).fold(local(0), |s, k| {
        let x = if params[k] == Ty::F64 { bits(local(k)) } else { local(k) };
        prim(PrimOp::Xor, vec![mul(s, int(0x0100_0000_01B3)), x])
    });
    let goes_on = if_(lt(local(2), int(3)), lt(local(0), local(1)), boolean(false), Ty::Bool);
    let f = Func {
        name: format!("f{}", me.0),
        params: params.len() as u32,
        locals: g.locals,
        ret: Ty::I64,
        body: if_(goes_on, body, sum, Ty::I64),
    };
    (f, params)
}

fn random_program(seed: u64) -> Program {
    let mut rng = Rng(seed.wrapping_mul(0x5851_F42D_4C95_7F2D) ^ 0x7E55);
    let mut funcs = helpers();
    let mut known = Vec::new();
    for _ in 0..1 + rng.below(2) {
        let me = FuncId(funcs.len() as u32);
        let (f, params) = random_function(&mut rng, me, &known);
        funcs.push(f);
        known.push((me, params));
    }
    // What the functions start with is read from memory, so that nothing is known about it.
    let mut table: Vec<u8> = Vec::new();
    let mut steps = Vec::new();
    for (f, params) in &known {
        let mut args = vec![int(0), int(3 + rng.below(12) as i64), int(0)];
        for ty in &params[3..] {
            let at = int(ARGS + table.len() as i64);
            let x = rng.next() as i64 >> rng.below(64);
            table.extend(if *ty == Ty::F64 { (x as f64 / 8.0).to_le_bytes() } else { x.to_le_bytes() });
            args.push(prim(if *ty == Ty::F64 { PrimOp::FLoad } else { PrimOp::Load64 }, vec![at]));
        }
        steps.push(print(call(*f, args)));
    }
    steps.extend((0..WORDS).map(|k| print(load64(int(INTS + 8 * k)))));
    steps.extend((0..WORDS).map(|k| print(bits(prim(PrimOp::FLoad, vec![int(REALS + 8 * k)])))));
    let locals = vec![Ty::Unit; steps.len()];
    let body = steps.into_iter().enumerate().rev().fold(int(0), |body, (k, s)| wrap(body, (LocalId(k as u32), s)));
    funcs.push(Func { name: "main".into(), params: 0, locals, ret: Ty::I64, body });
    let main = FuncId(funcs.len() as u32 - 1);
    let ints = (0..WORDS).flat_map(|_| rng.next().to_le_bytes()).collect();
    let reals = (0..WORDS).flat_map(|_| ((rng.below(4001) as f64 - 1000.0) / 8.0).to_le_bytes()).collect();
    Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data: vec![(INTS, ints), (REALS, reals), (ARGS, table)] }
}

fn run(seeds: std::ops::Range<u64>) {
    let seeds: Vec<u64> = seeds.collect();
    let output = parallel(&(0..seeds.len()).collect::<Vec<_>>(), |k| {
        let seed = &seeds[*k];
        let p = random_program(*seed);
        let run = interp_session(&p, &[("main", vec![])], None).unwrap_or_else(|e| panic!("seed {seed}: interpret: {e}"));
        for checks in [false, true] {
            let elf = emit_native(&p, (true, checks)).unwrap_or_else(|e| panic!("seed {seed}: emit: {e}"));
            if !runs_natively(*k, seeds.len()) {
                continue;
            }
            let (output, status) = run_elf_bounded(&elf).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
            assert!(output == run.output && status == run.exits[0].status(), "seed {seed}, checks {checks}: differs from the interpreter");
        }
        run.output.len()
    });
    // Most do something.
    assert!(output.iter().sum::<usize>() > 200 * seeds.len() || seeds.len() < 100);
}

#[test]
fn random_calls_0() {
    run(0..400);
}
#[test]
fn random_calls_1() {
    run(400..800);
}

/// `VOW_SEEDS=from..to`: more seeds, or one failing seed (manual).
#[test]
#[ignore]
fn chosen_seeds() {
    run(seeds());
}
