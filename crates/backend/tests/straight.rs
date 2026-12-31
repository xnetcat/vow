//! Straight-line code in pairs (`slp.rs`) and loops written out turn by turn (`unroll.rs`):
//! whatever they do, the interpreter must have done the same.
//!
//! Programs are random functions of the shapes that qualify, and of shapes that almost do:
//! numbers next to each other in memory that go through the same operations, one of them now and
//! then through another one or with its operands exchanged; arrays that overlap by any number of
//! words (or bytes, for integers); single accesses, output, calls and an end of the program between
//! the members of a pair; numbers of a pair that something else needs; loops around all of this whose
//! variables change places in every turn, with a count that is known when compiling or not, and
//! loops in loops. Floats are often NaN, infinite, or a zero with a sign. All of the memory that can
//! change is printed at the end.
//!
//! Every program runs natively and in WebAssembly under every engine on this machine, with pairs and
//! without.

mod common;
use common::vectors::*;
use common::*;
use vow_backend::Vectors;

/// The parts of the memory with integers and with floats (which bits a NaN has in memory is not
/// specified, so floats are only read as floats), and where arguments are.
const INTS: (i64, i64) = (256, 1024);
const REALS: (i64, i64) = (8192, 8960);
const ARGS: i64 = 24576;

const FLOATS: [f64; 16] = [
    0.0,
    -0.0,
    1.0,
    -1.5,
    0.1,
    3.0e10,
    -7.25,
    2.0,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
    f64::MAX,
    f64::MIN_POSITIVE,
    5.0e-324,
    1.0e-40,
    1.000_000_059_604_645,
];
const WHOLE: [i64; 12] = [0, 1, 2, 3, 7, 63, 64, 255, -1, -2, i64::MIN, i64::MAX];

const FBIN: [PrimOp; 12] = [
    PrimOp::FAdd,
    PrimOp::FAdd,
    PrimOp::FAdd,
    PrimOp::FMul,
    PrimOp::FMul,
    PrimOp::FMul,
    PrimOp::FSub,
    PrimOp::FSub,
    PrimOp::FDiv,
    PrimOp::FDiv,
    PrimOp::FMin,
    PrimOp::FMax,
];
const FUN: [PrimOp; 5] = [PrimOp::FSqrt, PrimOp::FSqrt, PrimOp::FNeg, PrimOp::FAbs, PrimOp::FFloor];
const BIN: [PrimOp; 9] =
    [PrimOp::Add, PrimOp::Add, PrimOp::Sub, PrimOp::And, PrimOp::Or, PrimOp::Xor, PrimOp::Xor, PrimOp::Mul, PrimOp::Shl];

/// What a function is called with.
#[derive(Clone)]
struct Known {
    id: FuncId,
    /// The bases, and how many variables of each type follow.
    bases: Vec<Ty>,
    vars: Vec<Ty>,
    /// The most turns, and how far from a base accesses may be, in words.
    turns: i64,
    reach: i64,
}

struct Gen<'a> {
    rng: Rng,
    locals: Vec<Ty>,
    /// Bases of arrays: where, and what is in them.
    bases: Vec<(Expr, Ty)>,
    counter: Expr,
    turns: i64,
    /// Numbers that were made together, of either type, and single ones.
    pairs: [Vec<[Expr; 2]>; 2],
    single: [Vec<Expr>; 2],
    /// Statements so far: the local that each value gets.
    steps: Vec<(LocalId, Expr)>,
    /// How far from the bases accesses were, in words.
    reach: i64,
    others: &'a [Known],
}

fn local(k: usize) -> Expr {
    Expr::Local(LocalId(k as u32))
}

fn which(ty: Ty) -> usize {
    usize::from(ty == Ty::F64)
}

impl Gen<'_> {
    fn pick<T: Clone>(&mut self, from: &[T]) -> T {
        from[self.rng.below(from.len())].clone()
    }

    fn bind(&mut self, ty: Ty, val: Expr) -> Expr {
        self.locals.push(ty);
        let l = LocalId(self.locals.len() as u32 - 1);
        self.steps.push((l, val));
        Expr::Local(l)
    }

    fn effect(&mut self, val: Expr) {
        self.bind(Ty::Unit, val);
    }

    /// Two statements, in either order, sometimes with something between them.
    fn both(&mut self, ty: Ty, vals: [Expr; 2]) -> [Expr; 2] {
        let [a, b] = vals;
        if self.rng.chance(25) {
            let y = self.bind(ty, b);
            self.between();
            let x = self.bind(ty, a);
            return [x, y];
        }
        let x = self.bind(ty, a);
        self.between();
        let y = self.bind(ty, b);
        [x, y]
    }

    fn between(&mut self) {
        if self.rng.chance(15) {
            self.disturb();
        }
    }

    fn constant(&mut self, ty: Ty) -> Expr {
        if ty == Ty::F64 {
            float(self.pick(&FLOATS))
        } else {
            int(self.pick(&WHOLE))
        }
    }

    fn one(&mut self, ty: Ty) -> Expr {
        let k = which(ty);
        if !self.pairs[k].is_empty() && self.rng.chance(50) {
            let p = self.pick(&self.pairs[k].clone());
            return p[self.rng.below(2)].clone();
        }
        if !self.single[k].is_empty() && self.rng.chance(80) {
            return self.pick(&self.single[k].clone());
        }
        self.constant(ty)
    }

    /// Two numbers for the same place in two operations.
    fn two(&mut self, ty: Ty) -> [Expr; 2] {
        let k = which(ty);
        match self.rng.below(20) {
            0..=12 if !self.pairs[k].is_empty() => {
                // Mostly one of the last ones, so that chains get long.
                let n = self.pairs[k].len();
                let near = if self.rng.chance(60) { self.rng.below(n.min(3)) } else { self.rng.below(n) };
                let mut p = self.pairs[k][n - 1 - near].clone();
                if self.rng.chance(8) {
                    p.reverse();
                }
                p
            }
            13 | 14 => {
                let x = self.one(ty);
                [x.clone(), x]
            }
            15 | 16 => [self.constant(ty), self.constant(ty)],
            _ => [self.one(ty), self.one(ty)],
        }
    }

    /// The address of word `word` of an array and that behind it.
    fn places(&mut self, ty: Ty) -> [Expr; 2] {
        let of: Vec<Expr> = self.bases.iter().filter(|b| b.1 == ty).map(|b| b.0.clone()).collect();
        let base = self.pick(&of);
        let scale = self.pick(&[0, 0, 1, 2, 2, 3]);
        let word = self.rng.below(8) as i64;
        self.reach = self.reach.max(scale * self.turns + word + 2);
        let base = if scale == 0 { base } else { add(base, mul(self.counter.clone(), int(8 * scale))) };
        [word, word + 1].map(|w| if w == 0 { base.clone() } else { add(base.clone(), int(8 * w)) })
    }

    fn load(ty: Ty) -> PrimOp {
        if ty == Ty::F64 {
            PrimOp::FLoad
        } else {
            PrimOp::Load64
        }
    }

    fn store(ty: Ty) -> PrimOp {
        if ty == Ty::F64 {
            PrimOp::FStore
        } else {
            PrimOp::Store64
        }
    }

    /// Something that a pair cannot hold.
    fn disturb(&mut self) {
        let ty = if self.rng.chance(60) { Ty::F64 } else { Ty::I64 };
        match self.rng.below(21) {
            // A call that stays one and writes.
            16..=18 => {
                let [at, _] = self.places(Ty::F64);
                let x = self.one(Ty::F64);
                let words = int(self.rng.below(3) as i64);
                let n = self.bind(Ty::I64, call(POKE, vec![at, words, x]));
                self.single[0].push(n);
            }
            19 | 20 => {
                let [at, _] = self.places(Ty::I64);
                self.effect(print_bytes(at, int(16)));
            }
            0..=4 => {
                let [at, _] = self.places(ty);
                let x = self.one(ty);
                self.effect(prim(Self::store(ty), vec![at, x]));
            }
            5..=7 => {
                let [at, _] = self.places(ty);
                let x = self.bind(ty, prim(Self::load(ty), vec![at]));
                self.single[which(ty)].push(x);
            }
            8 | 9 => {
                // Part of a word.
                let [at, _] = self.places(Ty::I64);
                let at = add(at, int(self.rng.below(9) as i64));
                let (load, store) = self.pick(&[
                    (PrimOp::Load8, PrimOp::Store8),
                    (PrimOp::Load16, PrimOp::Store16),
                    (PrimOp::Load32, PrimOp::Store32),
                    (PrimOp::Load8S, PrimOp::Store8),
                    (PrimOp::Load16U, PrimOp::Store16),
                    (PrimOp::Load32U, PrimOp::Store32),
                ]);
                if self.rng.chance(50) {
                    let x = self.one(Ty::I64);
                    self.effect(prim(store, vec![at, x]));
                } else {
                    let x = self.bind(Ty::I64, prim(load, vec![at]));
                    self.single[0].push(x);
                }
            }
            10 | 11 => {
                let x = self.one(ty);
                self.effect(print(if ty == Ty::F64 { bits(x) } else { x }));
            }
            12 => {
                // The end of the program, if it comes to that.
                let (x, y) = (self.one(ty), self.one(ty));
                let c = if ty == Ty::F64 { prim(PrimOp::FLt, vec![x, y]) } else { eq(x, y) };
                let c = if_(c, eq(self.counter.clone(), int(self.rng.below(12) as i64)), boolean(false), Ty::Bool);
                self.effect(if_(c, abort(int(9)), Expr::Unit, Ty::Unit));
            }
            13 => {
                let x = self.one(Ty::I64);
                let size = self.bind(Ty::I64, mem_grow(prim(PrimOp::And, vec![x, int(8)])));
                self.single[0].push(size);
            }
            _ => self.call(),
        }
    }

    /// One of the functions before, with a count that is known or that this one's counter gives.
    fn call(&mut self) {
        if self.others.is_empty() {
            return;
        }
        let f = self.pick(self.others);
        let Some(mut args) = self.bases_for(&f) else { return };
        let least = self.rng.below(f.turns as usize + 1) as i64;
        let (from, to) = match self.rng.below(4) {
            0 if f.turns >= self.turns => (self.counter.clone(), int(self.turns)),
            1 if f.turns > self.turns => (add(self.counter.clone(), int(1)), int(self.turns)),
            _ => (int(0), int(least)),
        };
        args.splice(0..0, [from, to]);
        for ty in &f.vars {
            args.push(self.one(*ty));
        }
        let x = self.bind(Ty::I64, call(f.id, args));
        self.single[0].push(x);
    }

    /// Bases for a call of `f`; this function reaches as far as that one from them.
    fn bases_for(&mut self, f: &Known) -> Option<Vec<Expr>> {
        let mut args = Vec::new();
        for ty in &f.bases {
            let of: Vec<Expr> = self.bases.iter().filter(|b| b.1 == *ty).map(|b| b.0.clone()).collect();
            if of.is_empty() {
                return None;
            }
            args.push(self.pick(&of));
        }
        self.reach = self.reach.max(f.reach);
        Some(args)
    }

    fn step(&mut self) {
        let ty = if self.rng.chance(70) { Ty::F64 } else { Ty::I64 };
        let k = which(ty);
        match self.rng.below(20) {
            0..=4 => {
                let at = self.places(ty);
                let p = self.both(ty, at.map(|a| prim(Self::load(ty), vec![a])));
                self.pairs[k].push(p);
            }
            5..=12 => {
                let odd = self.rng.chance(8);
                let [x, y] = self.two(ty);
                let vals = if ty == Ty::F64 && self.rng.chance(20) {
                    let (o, p) = (self.pick(&FUN), self.pick(&FUN));
                    [prim(o, vec![x]), prim(if odd { p } else { o }, vec![y])]
                } else {
                    let ops: &[PrimOp] = if ty == Ty::F64 { &FBIN } else { &BIN };
                    let (o, p) = (self.pick(ops), self.pick(ops));
                    let [v, w] = if o == PrimOp::Shl { [int(3), int(3)] } else { self.two(ty) };
                    let last = if self.rng.chance(15) { [w, y] } else { [y, w] };
                    [prim(o, vec![x, v]), prim(if odd { p } else { o }, last.to_vec())]
                };
                let p = self.both(ty, vals);
                self.pairs[k].push(p);
            }
            13..=17 => {
                let at = self.places(ty);
                let vals = self.two(ty);
                let [a, b] = [0, 1].map(|i| prim(Self::store(ty), vec![at[i].clone(), vals[i].clone()]));
                self.both(Ty::Unit, [a, b]);
            }
            _ => self.disturb(),
        }
    }

    /// Everything that was made and nothing used, in one number.
    fn sum_up(&mut self) {
        for k in 0..2 {
            let mut all: Vec<Expr> = self.pairs[k].iter().flatten().cloned().collect();
            all.extend(self.single[k].iter().cloned());
            all.truncate(40);
            if all.is_empty() || self.rng.chance(40) {
                continue;
            }
            let (op, start) = if k == 1 { (PrimOp::FAdd, float(-0.0)) } else { (PrimOp::Add, int(0)) };
            // Two sums at once, each of every second one.
            let mut sums = [start.clone(), start];
            for (i, x) in all.into_iter().enumerate() {
                let s = std::mem::replace(&mut sums[i % 2], Expr::Unit);
                sums[i % 2] = prim(op, vec![s, x]);
            }
            let ty = [Ty::I64, Ty::F64][k];
            let p = self.both(ty, sums);
            for x in p {
                self.effect(print(if k == 1 { bits(x) } else { x }));
            }
        }
    }
}

/// `f(i, n, bases.., variables..)`: does what [`Gen::step`] finds, and goes on with `i + 1` until
/// it comes to `n`; or only once.
fn random_function(rng: &mut Rng, funcs: &mut Vec<Func>, others: &[Known]) -> Known {
    let me = FuncId(funcs.len() as u32);
    let mut bases = vec![Ty::F64];
    for _ in 0..rng.below(4) {
        bases.push(if rng.chance(50) { Ty::F64 } else { Ty::I64 });
    }
    bases.push(Ty::I64);
    let many = rng.chance(15);
    let mut vars = Vec::new();
    for _ in 0..rng.below(if many { 12 } else { 4 }) {
        let ty = if rng.chance(75) { Ty::F64 } else { Ty::I64 };
        vars.extend([ty, ty]);
    }
    let first = 2 + bases.len();
    let mut params = vec![Ty::I64; first];
    params.extend(&vars);
    let turns = if rng.chance(15) { 1 } else { 1 + rng.below(8) as i64 };
    let mut g = Gen {
        rng: Rng(rng.next()),
        locals: params.clone(),
        bases: bases.iter().enumerate().map(|(k, ty)| (local(2 + k), *ty)).collect(),
        counter: local(0),
        turns,
        pairs: [Vec::new(), Vec::new()],
        single: [vec![local(0)], Vec::new()],
        steps: Vec::new(),
        reach: 1,
        others,
    };
    for k in (0..vars.len()).step_by(2) {
        g.pairs[which(vars[k])].push([local(first + k), local(first + k + 1)]);
    }
    let last = g.rng.below(if many { 24 } else { 12 });
    for _ in 0..2 + last {
        g.step();
    }
    if g.rng.chance(35) {
        g.sum_up();
    }
    // The variables of the next turn: new pairs, or the old ones in other places.
    let mut next: Vec<Expr> = vec![add(local(0), int(1))];
    next.extend((1..first).map(local));
    let turn = g.rng.below(3);
    for k in (0..vars.len()).step_by(2) {
        let p = match g.rng.below(6) {
            0 => {
                // Those of the variables behind these, round and round.
                let of: Vec<usize> = (0..vars.len()).step_by(2).filter(|j| vars[*j] == vars[k]).collect();
                let at = of.iter().position(|j| *j == k).expect("it is one of them");
                let j = of[(at + turn) % of.len()];
                [local(first + j), local(first + j + 1)]
            }
            1 => [local(first + k + 1), local(first + k)],
            _ => g.two(vars[k]),
        };
        next.extend(p);
    }
    let mut end = local(0);
    for (k, ty) in vars.iter().enumerate().rev() {
        g.locals.push(Ty::Unit);
        let v = local(first + k);
        let val = Box::new(print(if *ty == Ty::F64 { bits(v) } else { v }));
        end = Expr::Let { local: LocalId(g.locals.len() as u32 - 1), val, body: Box::new(end) };
    }
    let goes_on = if turns == 1 && g.rng.chance(50) { None } else { Some(call(me, next)) };
    let mut body = goes_on.unwrap_or(local(0));
    for (l, val) in g.steps.into_iter().rev() {
        body = Expr::Let { local: l, val: Box::new(val), body: Box::new(body) };
    }
    let body = if_(lt(local(0), local(1)), body, end, Ty::I64);
    funcs.push(Func { name: format!("f{}", me.0), params: params.len() as u32, locals: g.locals, ret: Ty::I64, body });
    Known { id: me, bases, vars, turns, reach: g.reach }
}

/// `poke(at, n, x)`: writes `x`, `x / 2` and so on into `n` words. It calls itself, so that it
/// is not made a part of its callers.
const POKE: FuncId = FuncId(1);

fn poke(funcs: &mut Vec<Func>) {
    assert_eq!(funcs.len(), POKE.0 as usize);
    let [p, n, x] = [0, 1, 2].map(local);
    let rest = call(POKE, vec![add(p.clone(), int(8)), sub(n.clone(), int(1)), prim(PrimOp::FMul, vec![x.clone(), float(0.5)])]);
    let body = Expr::Let { local: LocalId(3), val: Box::new(fstore(p, x)), body: Box::new(add(int(1), rest)) };
    let locals = vec![Ty::I64, Ty::I64, Ty::F64, Ty::Unit];
    funcs.push(Func { name: "poke".into(), params: 3, locals, ret: Ty::I64, body: if_(lt(int(0), n), body, int(0), Ty::I64) });
}

/// The bits of all floats in memory in one number, as sums and turns of it.
fn show_floats(funcs: &mut Vec<Func>) -> FuncId {
    let me = FuncId(funcs.len() as u32);
    let word = bits(prim(PrimOp::FLoad, vec![local(0)]));
    let mixed = prim(PrimOp::Xor, vec![mul(local(2), int(0x0100_0000_01B3)), word]);
    let next = call(me, vec![add(local(0), int(8)), local(1), mixed]);
    let body = if_(lt(local(0), local(1)), next, local(2), Ty::I64);
    funcs.push(Func { name: "show".into(), params: 3, locals: vec![Ty::I64; 3], ret: Ty::I64, body });
    me
}

fn random_program(seed: u64) -> Program {
    let mut rng = Rng(seed.wrapping_mul(0x5851_F42D_4C95_7F2D) ^ 0x4321);
    let mut funcs = Vec::new();
    let show = show_floats(&mut funcs);
    poke(&mut funcs);
    let mut known: Vec<Known> = Vec::new();
    for _ in 0..1 + rng.below(3) {
        let f = random_function(&mut rng, &mut funcs, &known);
        // One that reaches too far from its bases for the regions is not called.
        if f.reach <= 90 {
            known.push(f);
        }
    }
    let mut table: Vec<u8> = Vec::new();
    let mut calls = Vec::new();
    for f in &known {
        for _ in 0..1 + rng.below(2) {
            // Arguments that are read from memory: with constants, the compiler may do all of it.
            let (known_count, known_bases) = (rng.chance(60), rng.chance(40));
            let mut arg = |x: Expr, known: bool| {
                if known {
                    return x;
                }
                let at = int(ARGS + table.len() as i64);
                let (bytes, read) = match x {
                    Expr::Int(n) => (n.to_le_bytes(), PrimOp::Load64),
                    Expr::F64(n) => (n.to_le_bytes(), PrimOp::FLoad),
                    _ => unreachable!("a constant"),
                };
                table.extend(bytes);
                prim(read, vec![at])
            };
            let mut args = vec![arg(int(0), known_count), arg(int(rng.below(f.turns as usize + 1) as i64), known_count)];
            for ty in &f.bases {
                let (from, to) = if *ty == Ty::F64 { REALS } else { INTS };
                let mut base = from + 8 * rng.below((((to - from) / 8 - f.reach) as usize).min(6)) as i64;
                if *ty == Ty::I64 && rng.chance(25) {
                    base += rng.below(8) as i64;
                }
                args.push(arg(int(base), known_bases));
            }
            for ty in &f.vars {
                let x = if *ty == Ty::F64 { float(FLOATS[rng.below(FLOATS.len())]) } else { int(WHOLE[rng.below(WHOLE.len())]) };
                args.push(arg(x, rng.chance(30)));
            }
            calls.push(print(call(f.id, args)));
        }
    }
    calls.push(print(call(show, vec![int(REALS.0), int(REALS.1), int(0)])));
    calls.push(print_bytes(int(INTS.0), int(INTS.1 - INTS.0)));
    let mut locals = Vec::new();
    let mut body = int(0);
    for c in calls.into_iter().rev() {
        locals.push(Ty::Unit);
        body = Expr::Let { local: LocalId(locals.len() as u32 - 1), val: Box::new(c), body: Box::new(body) };
    }
    funcs.push(Func { name: "main".into(), params: 0, locals, ret: Ty::I64, body });
    let main = FuncId(funcs.len() as u32 - 1);
    let ints: Vec<u8> = (0..INTS.1 - INTS.0).map(|_| rng.next() as u8).collect();
    let mut reals = Vec::new();
    for _ in 0..(REALS.1 - REALS.0) / 8 {
        let x = if rng.chance(20) { FLOATS[rng.below(FLOATS.len())] } else { (rng.below(2001) as f64 - 700.0) / 8.0 };
        reals.extend(x.to_le_bytes());
    }
    let data = vec![(INTS.0, ints), (REALS.0, reals), (ARGS, table)];
    Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data }
}

/// How often `code` has these bytes.
fn count(code: &[u8], bytes: &[u8]) -> usize {
    code.windows(bytes.len()).filter(|w| *w == bytes).count()
}

/// `body` with the addresses of two arrays of floats that nothing is known about, and then all
/// floats.
fn on_arrays(mut pb: ProgramBuilder, body: impl FnOnce(&mut Fb, Expr, Expr) -> Expr) -> Program {
    let show = {
        let me = pb.declare("show", &[Ty::I64], Ty::I64);
        pb.define(me, |fb, p| {
            let next = fb.seq(print(bits(prim(PrimOp::FLoad, vec![p[0].clone()]))), call(me, vec![add(p[0].clone(), int(8))]));
            if_(lt(p[0].clone(), int(REALS.0 + 160)), next, int(0), Ty::I64)
        });
        me
    };
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        fb.let_(Ty::I64, load64(int(ARGS)), |fb, a| {
            fb.let_(Ty::I64, load64(int(ARGS + 8)), |fb, b| {
                let first = body(fb, a, b);
                fb.seq(first, call(show, vec![int(REALS.0)]))
            })
        })
    });
    let mut p = pb.finish(main);
    let reals = (0..32).flat_map(|k| (f64::from(k * k) + 0.25).to_le_bytes()).collect();
    p.data = vec![(REALS.0, reals), (ARGS, [REALS.0, REALS.0 + 80, 4, 6].iter().flat_map(|a| a.to_le_bytes()).collect())];
    p
}

fn fload(a: Expr) -> Expr {
    prim(PrimOp::FLoad, vec![a])
}

fn fstore(a: Expr, x: Expr) -> Expr {
    prim(PrimOp::FStore, vec![a, x])
}

fn at(a: &Expr, word: i64) -> Expr {
    add(a.clone(), int(8 * word))
}

/// An instruction for pairs, with any registers: for x86-64 and WebAssembly how it begins, for ARM64 the word
/// without the registers, and how many of its lowest bits those take.
struct Form {
    x86: &'static [u8],
    wasm: &'static [u8],
    arm64: (u32, u32),
}

/// `sqrtpd`, `f64x2.sqrt` and `fsqrt v.2d, v.2d`.
const ROOT: Form = Form { x86: &[0x66, 0x0F, 0x51], wasm: &[0xFD, 0xEF, 0x01], arm64: (0x6EE1_F800, 10) };
/// `paddq`, `i64x2.add` and `add v.2d, v.2d, v.2d`.
const SUM: Form = Form { x86: &[0x66, 0x0F, 0xD4], wasm: &[0xFD, 0xCE, 0x01], arm64: (0x4EE0_8400, 21) };

/// How many of these instructions the program has on x86-64, in WebAssembly and on ARM64.
fn made(p: &Program, form: &Form) -> [usize; 3] {
    let wasm = vow_backend::emit_wasm(p, &Options::default()).expect("emit Wasm");
    let (code, registers) = form.arm64;
    // The second operand has five bits from bit 16 on, behind which there is a part of the number.
    let mask = if registers == 21 { !0x1F_03FF } else { !0x3FF };
    let words = neon(p, Vectors::Auto);
    let arm64 = words.chunks(4).filter(|w| w.len() == 4 && u32::from_le_bytes((*w).try_into().unwrap()) & mask == code).count();
    [count(&native(p, Vectors::Auto), form.x86), count(&wasm, form.wasm), arm64]
}

fn roots(p: &Program) -> [usize; 3] {
    made(p, &ROOT)
}

#[test]
fn what_is_done_twice_is_done_at_once() {
    let root = |x: Expr, y: Expr| prim(PrimOp::FSqrt, vec![prim(PrimOp::FAdd, vec![prim(PrimOp::FMul, vec![x.clone(), x]), y])]);
    // b[0], b[1] = f(a[0], a[2]), f(a[1], a[3])
    let pair = on_arrays(ProgramBuilder::new(), |fb, a, b| {
        fb.let_(Ty::F64, root(fload(at(&a, 0)), fload(at(&a, 2))), |fb, x| {
            fb.let_(Ty::F64, root(fload(at(&a, 1)), fload(at(&a, 3))), |fb, y| fb.seq(fstore(at(&b, 0), x), fstore(at(&b, 1), y)))
        })
    });
    // The first store may write what the second one needs, but for the same array it is known.
    let between = |same: bool| {
        on_arrays(ProgramBuilder::new(), |fb, a, b| {
            let to = if same { a.clone() } else { b };
            let first = fstore(at(&to, 4), root(fload(at(&a, 0)), fload(at(&a, 2))));
            fb.seq(first, fstore(at(&to, 5), root(fload(at(&a, 1)), fload(at(&a, 3)))))
        })
    };
    // The second one needs the first one.
    let chain = on_arrays(ProgramBuilder::new(), |fb, a, b| {
        fb.let_(Ty::F64, root(fload(at(&a, 0)), fload(at(&a, 2))), |fb, x| {
            fb.let_(Ty::F64, root(x.clone(), fload(at(&a, 3))), |fb, y| fb.seq(fstore(at(&b, 0), x), fstore(at(&b, 1), y)))
        })
    });
    assert_eq!(roots(&pair), [1; 3]);
    assert_eq!(roots(&between(true)), [1; 3]);
    assert_eq!(roots(&between(false)), [0; 3]);
    assert_eq!(roots(&chain), [0; 3]);
    let programs = [pair, between(true), between(false), chain];
    compare_all(&programs.map(|p| ("a pair".to_string(), p)));
}

/// Two divisions of numbers that are nowhere side by side: `Join` twice in front and `Lane` behind. That is worth it where
/// divisions take long, and on ARM64 they do not. Roots do.
#[test]
fn what_is_worth_a_join_depends_on_the_machine() {
    let program = |op: &dyn Fn(Expr, Expr) -> Expr| {
        on_arrays(ProgramBuilder::new(), |fb, a, b| {
            fb.let_(Ty::F64, op(fload(at(&a, 0)), fload(at(&a, 5))), |fb, x| {
                fb.let_(Ty::F64, op(fload(at(&a, 3)), fload(at(&a, 9))), |fb, y| fb.seq(fstore(at(&b, 1), x), fstore(at(&b, 4), y)))
            })
        })
    };
    let quotients = program(&|x, y| prim(PrimOp::FDiv, vec![x, y]));
    let roots = program(&|x, _| prim(PrimOp::FSqrt, vec![x]));
    // `divpd`, `f64x2.div` and `fdiv v.2d, v.2d, v.2d`.
    let quotient = Form { x86: &[0x66, 0x0F, 0x5E], wasm: &[0xFD, 0xF3, 0x01], arm64: (0x6E60_FC00, 21) };
    assert_eq!(made(&quotients, &quotient), [1, 1, 0]);
    assert_eq!(made(&roots, &ROOT), [1; 3]);
    compare_all(&[quotients, roots].map(|p| ("a join".to_string(), p)));
}

/// The differences between five numbers, each of which goes into four of them. Two of them alone are not worth putting
/// their numbers together, but all ten share that.
#[test]
fn stores_that_pay_only_together() {
    let differences = |several: bool| {
        on_arrays(ProgramBuilder::new(), |fb, a, b| {
            let all: Vec<(i64, i64)> = (0..5).flat_map(|i| (i + 1..5).map(move |j| (i, j))).collect();
            let mut points: Vec<Expr> = Vec::new();
            let mut lets: Vec<(LocalId, Expr)> = Vec::new();
            for k in 0..5 {
                let l = fb.fresh(Ty::F64);
                lets.push((l, fload(at(&a, 2 * k))));
                points.push(Expr::Local(l));
            }
            let mut body = Expr::Unit;
            for (n, (i, j)) in all.into_iter().enumerate().take(if several { 10 } else { 2 }) {
                let d = prim(PrimOp::FSub, vec![points[i as usize].clone(), points[j as usize].clone()]);
                body = fb.seq(fstore(at(&b, n as i64), d), body);
            }
            lets.into_iter().rev().fold(body, |body, (local, val)| Expr::Let { local, val: Box::new(val), body: Box::new(body) })
        })
    };
    // `subpd`, `f64x2.sub` and `fsub v.2d, v.2d, v.2d`.
    let difference = Form { x86: &[0x66, 0x0F, 0x5C], wasm: &[0xFD, 0xF1, 0x01], arm64: (0x4EE0_D400, 21) };
    let (some, few) = (differences(true), differences(false));
    let [x86, wasm, _] = made(&some, &difference);
    assert!(x86 >= 3 && wasm >= 3, "{x86} and {wasm} pairs of differences");
    assert_eq!(made(&few, &difference)[0], 0);
    compare_all(&[some, few].map(|p| ("differences".to_string(), p)));
}

/// Two integers are read, changed and written in each round of a loop. An Apple M4 hands a word that a general register stored on to the
/// next round at once, and a pair only after some cycles: so there is none on ARM64 where the next round reads what this one wrote, in
/// the same place, in the other one's or further on. If it goes on to other words there is one, and floats take as long either way.
#[test]
fn integers_that_each_round_passes_on_in_memory_stay_apart_on_arm64() {
    // The round at `a` reads word `from(k)` and writes word `to + k`, for `k` 0 and 1. The next one is at `a + step`.
    let program = |ty: Ty, step: i64, to: i64, from: &dyn Fn(i64) -> i64| {
        let mut pb = ProgramBuilder::new();
        let each = pb.declare("each", &[Ty::I64, Ty::I64], Ty::Unit);
        pb.define(each, |fb, p| {
            let (n, a) = (p[0].clone(), p[1].clone());
            let new = |k: i64| match ty {
                Ty::F64 => prim(PrimOp::FAdd, vec![prim(PrimOp::FMul, vec![fload(at(&a, from(k))), fload(at(&a, k + 10))]), float(0.5)]),
                _ => prim(PrimOp::Xor, vec![add(load64(at(&a, from(k))), int(3 + k)), load64(at(&a, k + 10))]),
            };
            let write = |k: i64, x: Expr| if ty == Ty::F64 { fstore(at(&a, to + k), x) } else { store64(at(&a, to + k), x) };
            let next = call(each, vec![sub(n.clone(), int(1)), add(a.clone(), int(8 * step))]);
            let body = fb.let_(ty, new(0), |fb, x| {
                fb.let_(ty, new(1), |fb, y| {
                    let rest = fb.seq(write(1, y), next);
                    fb.seq(write(0, x), rest)
                })
            });
            if_(eq(n, int(0)), Expr::Unit, body, Ty::Unit)
        });
        on_arrays(pb, |_, a, _| call(each, vec![load64(int(ARGS + 16)), a]))
    };
    // `addpd`, `f64x2.add` and `fadd v.2d, v.2d, v.2d`.
    let float_sum = Form { x86: &[0x66, 0x0F, 0x58], wasm: &[0xFD, 0xF0, 0x01], arm64: (0x4E60_D400, 21) };
    let same = |k: i64| k;
    let other = |k: i64| 1 - k;
    let mut all = Vec::new();
    for (name, step, to, from, apart) in [
        ("in their places", 0, 0, &same as &dyn Fn(i64) -> i64, true),
        ("that change places", 0, 0, &other, true),
        ("two words further on", 2, 2, &same, true),
        ("two words back", -2, -2, &same, true),
        ("that the next round does not read", 2, 0, &same, false),
        ("that no round reads", 0, 4, &same, false),
    ] {
        let (ints, floats) = (program(Ty::I64, step, to, from), program(Ty::F64, step, to, from));
        assert_eq!(made(&ints, &SUM)[2], usize::from(!apart), "integers {name}");
        assert_eq!(made(&floats, &float_sum)[2], 1, "floats {name}");
        all.extend([(format!("integers {name}"), ints), (format!("floats {name}"), floats)]);
    }
    assert_eq!(made(&all[0].1, &SUM), [1, 1, 0]);
    compare_all(&all);
}

/// Three pairs change places in each round of a loop, once in a ring and once without, and a call in each round keeps no register
/// that holds a pair: so they go from stack to stack, all 16 bytes.
#[test]
fn pairs_change_places_on_the_stack() {
    let program = |ring: bool| {
        let mut pb = ProgramBuilder::new();
        // It calls itself twice, so that it stays a function.
        let write = pb.declare("write", &[Ty::I64, Ty::I64], Ty::I64);
        pb.define(write, |fb, p| {
            let (a, n) = (p[0].clone(), p[1].clone());
            let again = |k| call(write, vec![at(&a, k), sub(n.clone(), int(1))]);
            let both = add(mul(again(1), int(3)), again(2));
            let body = fb.seq(fstore(a.clone(), prim(PrimOp::FMul, vec![fload(a.clone()), float(0.75)])), both);
            if_(eq(n.clone(), int(0)), int(1), body, Ty::I64)
        });
        let mut types = vec![Ty::I64, Ty::I64];
        types.extend([Ty::F64; 6]);
        let each = pb.declare("each", &types, Ty::Unit);
        pb.define(each, |fb, p| {
            let (n, a, x) = (p[0].clone(), p[1].clone(), |k: usize, lane: usize| p[2 + 2 * k + lane].clone());
            let new = |lane| prim(PrimOp::FAdd, vec![prim(PrimOp::FMul, vec![x(0, lane), x(1, lane)]), x(2, lane)]);
            let last = |lane| if ring { x(0, lane) } else { fload(at(&a, 4 + lane as i64)) };
            let next = call(each, vec![sub(n.clone(), int(1)), a.clone(), x(1, 0), x(1, 1), x(2, 0), x(2, 1), last(0), last(1)]);
            let stores = fb.seq(fstore(at(&a, 0), new(0)), fstore(at(&a, 1), new(1)));
            let written = |k: i64| store64(int(ARGS + 24 + 8 * k), call(write, vec![at(&a, 2 + k), int(3)]));
            let calls = fb.seq(written(1), written(2));
            let round = fb.seq(calls, next);
            let work = fb.seq(written(0), stores);
            let body = fb.seq(work, round);
            if_(eq(n, int(0)), Expr::Unit, body, Ty::Unit)
        });
        on_arrays(pb, |_, a, b| {
            let mut args = vec![load64(int(ARGS + 24)), a];
            args.extend((0..6).map(|k| fload(at(&b, k))));
            call(each, args)
        })
    };
    let programs = [program(true), program(false)];
    // `mulpd`, `f64x2.mul` and `fmul v.2d, v.2d, v.2d`.
    let product = Form { x86: &[0x66, 0x0F, 0x59], wasm: &[0xFD, 0xF2, 0x01], arm64: (0x6E60_DC00, 21) };
    assert!(programs.iter().all(|p| made(p, &product).iter().all(|n| *n > 0)));
    compare_all(&programs.map(|p| ("on the stack".to_string(), p)));
}

/// A vector loop that needs more than 23 registers saves the lower halves of `v8`-`v15` and destroys the upper ones, while a pair
/// is waiting for what is behind the loop.
#[test]
fn a_pair_lives_through_a_vector_loop() {
    let mut pb = ProgramBuilder::new();
    let change = pb.declare("change", &[Ty::I64, Ty::I64], Ty::Unit);
    pb.define(change, |fb, p| {
        let (n, a) = (p[0].clone(), p[1].clone());
        // Each constant has a register of its own.
        let new = (0..26)
            .fold(load64(a.clone()), |x, k| prim(if k % 2 == 0 { PrimOp::Xor } else { PrimOp::Add }, vec![x, int(0x1234_5677 * (k + 3))]));
        let body = fb.seq(store64(a.clone(), new), call(change, vec![sub(n.clone(), int(1)), at(&a, 1)]));
        if_(lt(int(0), n), body, Expr::Unit, Ty::Unit)
    });
    let program = on_arrays(pb, |fb, a, b| {
        let square = |k| prim(PrimOp::FMul, vec![fload(at(&b, k)), fload(at(&b, k))]);
        fb.let_(Ty::F64, square(0), |fb, x| {
            fb.let_(Ty::F64, square(1), |fb, y| {
                let changed = call(change, vec![add(load64(int(ARGS + 24)), int(14)), at(&a, 12)]);
                let stored = fb.seq(fstore(at(&a, 0), prim(PrimOp::FSqrt, vec![x])), fstore(at(&a, 1), prim(PrimOp::FSqrt, vec![y])));
                fb.seq(changed, stored)
            })
        })
    });
    assert_eq!(roots(&program), [1; 3]);
    assert_eq!(compare_all(&[("a pair and a loop".to_string(), program)]), 1);
}

/// A word that another thread may be reading or writing is moved by an instruction of its own, and what
/// comes before it stays there. (Of 16 bytes at once no processor promises that each half is whole.)
#[test]
fn what_threads_share_is_never_half_of_a_pair() {
    let load = |op: PrimOp, a: &Expr, word: i64| prim(op, vec![at(a, word)]);
    // b[k] = f(a[k], a[k + 2]) for 0 and 1, with something between the two stores.
    let words = |loads: [PrimOp; 2], stores: [PrimOp; 2], between: Option<PrimOp>| {
        on_arrays(ProgramBuilder::new(), |fb, a, b| {
            let value = |fb: &mut Fb, k: i64, op: PrimOp, then: &mut dyn FnMut(&mut Fb, Expr) -> Expr| {
                fb.let_(Ty::I64, load(op, &a, k), |fb, x| {
                    fb.let_(Ty::I64, load(PrimOp::Load64, &a, k + 2), |fb, y| {
                        fb.let_(Ty::I64, prim(PrimOp::Xor, vec![add(x.clone(), y.clone()), x]), |fb, z| {
                            fb.let_(Ty::I64, prim(PrimOp::Xor, vec![add(z.clone(), y), z]), &mut *then)
                        })
                    })
                })
            };
            value(fb, 0, loads[0], &mut |fb, v| {
                value(fb, 1, loads[1], &mut |fb, w| {
                    let second = prim(stores[1], vec![at(&b, 1), w]);
                    let last = match between {
                        None => second,
                        Some(PrimOp::StoreWord) => fb.seq(prim(PrimOp::StoreWord, vec![at(&b, 5), int(3)]), second),
                        Some(op) => fb.let_(Ty::I64, load(op, &b, 5), |fb, x| fb.seq(second, print(x))),
                    };
                    fb.seq(prim(stores[0], vec![at(&b, 0), v.clone()]), last)
                })
            })
        })
    };
    let sums = |p: &Program| made(p, &SUM);
    let (l, s, lw, sw) = (PrimOp::Load64, PrimOp::Store64, PrimOp::LoadWord, PrimOp::StoreWord);
    let plain = [words([l, l], [s, s], None), words([l, l], [s, s], Some(l))];
    let shared = [
        words([l, l], [sw, sw], None),
        words([l, l], [sw, s], None),
        words([l, l], [s, sw], None),
        words([lw, lw], [s, s], None),
        words([l, l], [s, s], Some(sw)),
        words([l, l], [s, s], Some(lw)),
    ];
    for p in &plain {
        assert_eq!(sums(p), [2; 3]);
    }
    // Of values that are read apart only the sums and the stores are pairs, if that is still worth it.
    for (k, p) in shared.iter().enumerate().filter(|(k, _)| *k != 3) {
        assert_eq!(sums(p), [0; 3], "{k}");
    }
    let programs = plain.into_iter().chain(shared);
    compare_all(&programs.enumerate().map(|(k, p)| (format!("words {k}"), p)).collect::<Vec<_>>());
}

/// Makes some of the accesses to integers in `e` accesses to words that threads share.
fn share(e: &mut Expr, rng: &mut Rng) {
    match e {
        Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
        Expr::Let { val, body, .. } => [val, body].into_iter().for_each(|e| share(e, rng)),
        Expr::Prim { op, args } => {
            *op = match *op {
                PrimOp::Load64 if rng.chance(25) => PrimOp::LoadWord,
                PrimOp::Store64 if rng.chance(25) => PrimOp::StoreWord,
                other => other,
            };
            args.iter_mut().for_each(|a| share(a, rng));
        }
        Expr::Call { args, .. } => args.iter_mut().for_each(|a| share(a, rng)),
        Expr::If { cond, then, els, .. } => [cond, then, els].into_iter().for_each(|e| share(e, rng)),
        _ => unreachable!("not in these programs"),
    }
}

/// The programs of these seeds with some of their words shared, without those that do that to an
/// address that is no multiple of 8, and what they do.
fn random_shared(seeds: std::ops::Range<u64>) -> Vec<(String, Program, Outcome)> {
    let made = parallel(&seeds.collect::<Vec<_>>(), |seed| {
        let (mut p, mut rng) = (random_program(*seed), Rng(*seed ^ 0x5EED));
        p.funcs.iter_mut().for_each(|f| share(&mut f.body, &mut rng));
        let run = interp_session(&p, &[("main", vec![])], None).ok()?;
        Some((format!("seed {seed} with shared words"), p, Outcome { output: run.output, exit: run.exits[0] }))
    });
    made.into_iter().flatten().collect()
}

#[test]
fn random_programs_with_shared_words() {
    let programs: Vec<(String, Program)> = random_shared(0..400).into_iter().map(|(name, p, _)| (name, p)).collect();
    let pairs = compare_all(&programs);
    assert!(pairs > 100, "{pairs} of {}", programs.len());
}

/// In a module with threads the memory of the program does not begin at 0, and it is shared.
#[test]
fn pairs_in_a_module_with_threads() {
    let mut programs = random_shared(0..100);
    programs.truncate(50);
    for (_, p, _) in &mut programs {
        let main = &mut p.funcs[p.main.0 as usize];
        for op in [PrimOp::Unlock, PrimOp::Lock] {
            main.locals.push(Ty::Unit);
            let local = LocalId(main.locals.len() as u32 - 1);
            let body = std::mem::replace(&mut main.body, Expr::Unit);
            main.body = Expr::Let { local, val: Box::new(prim(op, vec![int(128)])), body: Box::new(body) };
        }
    }
    let modules = parallel(&programs, |(_, p, _)| {
        [Vectors::Auto, Vectors::Off].map(|vectors| {
            let options = Options { vectors, threads: true, ..Options::default() };
            vow_backend::emit_wasm(p, &options).expect("emit a module with threads")
        })
    });
    let pairs = modules.iter().filter(|m| m[0] != m[1]).count();
    assert!(pairs > 25, "{pairs}");
    let modules: Vec<Vec<u8>> = modules.into_iter().map(|[auto, _]| auto).collect();
    for engine in engines() {
        for (k, run) in run_wasm_batch_in(engine, &modules).into_iter().enumerate() {
            let (name, _, want) = &programs[k];
            assert!(run.unwrap_or_else(|e| panic!("{name} in {engine}: {e}")) == *want, "{name} in {engine} differs from the interpreter");
        }
    }
}

/// Where a program has pairs on x86-64 it mostly has them on ARM64, for both systems, on any host.
#[test]
fn pairs_are_made_for_arm64() {
    let programs: Vec<Program> = (0..60).map(random_program).collect();
    let with = parallel(&programs, |p| {
        let emit = |vectors, target| vow_backend::emit_native(p, &Options { vectors, ..Options::default() }, target).expect("emit");
        [Target::X86_64Linux, Target::Arm64Linux, Target::Arm64Macos].map(|t| usize::from(emit(Vectors::Auto, t) != emit(Vectors::Off, t)))
    });
    let [x86, linux, macos] = with.iter().fold([0; 3], |n, w| [0, 1, 2].map(|k| n[k] + w[k]));
    assert!(x86 > 30 && linux > 30 && linux == macos, "{x86} {linux} {macos}");
}

/// The square roots of four words in a loop that is none of vectors, as each sum needs the one before.
/// If it is known that there are four turns they are written out, and then they are pairs.
#[test]
fn known_turns_are_written_out() {
    let program = |turns: Expr| {
        let mut pb = ProgramBuilder::new();
        // f(i, n, a, sum)
        let each = pb.declare("each", &[Ty::I64, Ty::I64, Ty::I64, Ty::F64], Ty::F64);
        pb.define(each, |fb, p| {
            let place = add(p[2].clone(), mul(p[0].clone(), int(8)));
            let body = fb.let_(Ty::F64, fload(place.clone()), |fb, x| {
                let sum = prim(PrimOp::FAdd, vec![prim(PrimOp::FMul, vec![p[3].clone(), float(0.5)]), x.clone()]);
                let next = call(each, vec![add(p[0].clone(), int(1)), p[1].clone(), p[2].clone(), sum]);
                fb.seq(fstore(at(&place, 8), prim(PrimOp::FSqrt, vec![x])), next)
            });
            if_(lt(p[0].clone(), p[1].clone()), body, p[3].clone(), Ty::F64)
        });
        on_arrays(pb, |_, a, b| fstore(b, call(each, vec![int(0), turns, a, float(1.0)])))
    };
    let (known, unknown) = (program(int(4)), program(load64(int(ARGS + 16))));
    assert_eq!(roots(&known), [2; 3]);
    assert_eq!(roots(&unknown), [0; 3]);
    compare_all(&[known, unknown].map(|p| ("a loop".to_string(), p)));
}

/// Loops one after the other: where one starts depends on how the one before it ends, which may be in
/// several ways; and a loop that a branch enters in two ways, with other numbers each, is not known.
#[test]
fn known_turns_after_known_turns() {
    let program = |n: i64, wanted: i64, unknown: bool| {
        let mut pb = ProgramBuilder::new();
        // f(i, n, w, a): turns from i to n, but from w on it is left early; what comes out is where it was.
        let f = pb.declare("f", &[Ty::I64; 4], Ty::I64);
        pb.define(f, |fb, p| {
            let place = add(p[3].clone(), mul(p[0].clone(), int(8)));
            let x = fb
                .let_(Ty::I64, load64(place.clone()), |_, x| prim(PrimOp::Store64, vec![place.clone(), add(mul(x, int(3)), p[0].clone())]));
            let next = call(f, vec![add(p[0].clone(), int(1)), p[1].clone(), p[2].clone(), p[3].clone()]);
            let turn = fb.seq(x, next);
            let early = if_(eq(p[0].clone(), p[2].clone()), sub(int(1), p[0].clone()), turn, Ty::I64);
            if_(lt(p[0].clone(), p[1].clone()), early, p[0].clone(), Ty::I64)
        });
        on_arrays(pb, |fb, a, _| {
            let from = if unknown { if_(lt(load64(int(ARGS)), int(3)), int(0), int(2), Ty::I64) } else { int(0) };
            let turns = |from: Expr, n: i64| call(f, vec![from, int(n), int(wanted), a.clone()]);
            let (first, other) = (turns(from, n), turns(int(1), 5));
            let last = turns(turns(first, n + 3), n + 5);
            let rest = fb.let_(Ty::I64, other, |fb, x| {
                let again = turns(x.clone(), 9);
                fb.seq(print(x), print(again))
            });
            fb.seq(print(last), rest)
        })
    };
    let all = [(4, 9), (4, 2), (4, 1), (3, 0), (0, 5), (1, 1)];
    let both = all.iter().flat_map(|(n, w)| [false, true].map(|u| (format!("{n} {w} {u}"), program(*n, *w, u))));
    compare_all(&both.collect::<Vec<_>>());
}

/// Loops that never end are walked through for a while only, also if nothing is left of their turns:
/// all of it is known, or nothing needs it.
#[test]
fn loops_that_never_end_are_left_alone() {
    // f(i, n, a), which goes on for ever once it is called.
    type Turn = fn(&[Expr]) -> [Expr; 2];
    let endless = |ends: Expr, turn: Turn| {
        let mut pb = ProgramBuilder::new();
        let f = pb.declare("f", &[Ty::I64; 3], Ty::I64);
        pb.define(f, |fb, p| {
            let [effect, next] = turn(p);
            let again = fb.seq(effect, call(f, vec![next, p[1].clone(), p[2].clone()]));
            if_(ends, p[0].clone(), again, Ty::I64)
        });
        // Only if the first word is 7, which it is not.
        on_arrays(pb, |fb, a, _| {
            let run = call(f, vec![int(1), int(100), a]);
            let maybe = if_(eq(load64(int(ARGS)), int(7)), run, int(0), Ty::I64);
            fb.seq(print(maybe), Expr::Unit)
        })
    };
    let turns: [Turn; 4] = [
        |p| [Expr::Unit, p[0].clone()],
        |p| [Expr::Unit, add(p[0].clone(), int(1))],
        |p| [Expr::Unit, add(p[0].clone(), load64(p[2].clone()))],
        |p| [prim(PrimOp::Store64, vec![p[2].clone(), p[0].clone()]), add(p[0].clone(), int(1))],
    ];
    // The end is not there, or never comes: 1, 3, 5, .. is never 100.
    let mut programs: Vec<Program> = turns.iter().map(|t| endless(boolean(false), *t)).collect();
    programs.push(endless(eq(local(0), int(100)), |p| [Expr::Unit, add(p[0].clone(), int(2))]));
    programs.push(endless(eq(local(0), int(100)), |p| [Expr::Unit, prim(PrimOp::Xor, vec![p[0].clone(), int(2)])]));
    let (done, wait) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let named: Vec<(String, Program)> = programs.into_iter().enumerate().map(|(k, p)| (format!("endless {k}"), p)).collect();
        compare_all(&named);
        done.send(()).expect("somebody waits");
    });
    wait.recv_timeout(std::time::Duration::from_secs(120)).expect("compiled in time and right");
}

/// The same word is written again and again, and something reads it before the next time: a store
/// may only go if nothing does. Stores go where a loop was written out, so there is one in front.
#[test]
fn what_is_read_in_between_is_stored() {
    type Read = fn(Expr, FuncId) -> Expr;
    let program = |read: Read| {
        let mut pb = ProgramBuilder::new();
        // The sum of `n` words. It is not the last thing that it does to call itself, so it stays a call.
        let peek = pb.declare("peek", &[Ty::I64, Ty::I64], Ty::I64);
        pb.define(peek, |_, p| {
            let rest = call(peek, vec![at(&p[0], 1), sub(p[1].clone(), int(1))]);
            if_(lt(int(0), p[1].clone()), add(load64(p[0].clone()), rest), int(0), Ty::I64)
        });
        let store = |b: &Expr, k: Expr, x: &Expr| prim(PrimOp::Store64, vec![b.clone(), mul(k, x.clone())]);
        let each = pb.declare("each", &[Ty::I64; 4], Ty::Unit);
        pb.define(each, |fb, p| {
            let next = call(each, vec![add(p[0].clone(), int(1)), p[1].clone(), p[2].clone(), p[3].clone()]);
            let body = fb.seq(store(&p[2], p[0].clone(), &p[3]), next);
            if_(lt(p[0].clone(), p[1].clone()), body, Expr::Unit, Ty::Unit)
        });
        on_arrays(pb, |fb, _, b| {
            // Read once: a load at a place nobody knows keeps a store as well.
            fb.let_(Ty::I64, load64(int(ARGS + 16)), |fb, x| {
                let mut body = Expr::Unit;
                for k in (1..4).rev() {
                    let rest = fb.seq(read(b.clone(), peek), body);
                    body = fb.seq(store(&b, int(0x0101_0101_0101 * k), &x), rest);
                }
                fb.seq(call(each, vec![int(0), int(4), b, x]), body)
            })
        })
    };
    let reads: [(&str, Read); 6] = [
        ("nothing", |_, _| Expr::Unit),
        ("the system", |b, _| print_bytes(b, int(8))),
        ("the system, one byte", |b, _| print_bytes(add(b, int(7)), int(1))),
        ("a function", |b, peek| print(call(peek, vec![b, int(1)]))),
        ("a load", |b, _| print(load64(b))),
        ("a load of a part", |b, _| print(prim(PrimOp::Load16, vec![add(b, int(3))]))),
    ];
    compare_all(&reads.map(|(name, read)| (name.to_string(), program(read))));
}

/// Long blocks in which every access may overlap every other one, or in which everything goes with
/// everything: the work of the pass is bounded, and what it gives up on stays right.
#[test]
fn hard_blocks_take_bounded_work() {
    let float = |k: usize| FLOATS[k % 9 % 7] + k as f64;
    // Words at addresses that are read from memory: nothing is known about them.
    let unknown = |n: usize| {
        on_arrays(ProgramBuilder::new(), |fb, a, b| {
            let mut body = Expr::Unit;
            for k in (0..n).rev() {
                let place = add(if k % 3 == 0 { a.clone() } else { b.clone() }, mul(load64(int(ARGS + 16 + 8 * (k as i64 % 2))), int(8)));
                let x = prim(PrimOp::FMul, vec![fload(at(&a, k as i64 % 9)), self::float(float(k))]);
                body = fb.seq(fstore(place, x), body);
            }
            body
        })
    };
    // Sums of products of the same few numbers.
    let alike = |n: usize| {
        on_arrays(ProgramBuilder::new(), |fb, a, b| {
            fb.let_(Ty::F64, fload(at(&a, 0)), |fb, x| {
                fb.let_(Ty::F64, fload(at(&a, 1)), |fb, y| {
                    let mut sums = [x.clone(), y.clone()];
                    let mut steps = Vec::new();
                    for k in 0..n {
                        let from = if k % 5 < 3 { x.clone() } else { y.clone() };
                        let product = prim(PrimOp::FMul, vec![from, self::float(float(k))]);
                        let last = std::mem::replace(&mut sums[k % 2], Expr::Unit);
                        let l = fb.fresh(Ty::F64);
                        steps.push((l, prim(PrimOp::FAdd, vec![last, product])));
                        sums[k % 2] = Expr::Local(l);
                    }
                    let [s, t] = sums;
                    let end = fb.seq(fstore(at(&b, 0), s), fstore(at(&b, 1), t));
                    steps.into_iter().rev().fold(end, |body, (local, val)| Expr::Let { local, val: Box::new(val), body: Box::new(body) })
                })
            })
        })
    };
    let programs = [("unknown", unknown(900)), ("alike", alike(900))].map(|(n, p)| (n.to_string(), p));
    let start = std::time::Instant::now();
    compare_all(&programs);
    // It takes about a second.
    assert!(start.elapsed().as_secs() < 60, "{:?}", start.elapsed());
}

/// Statements one after the other.
struct Steps<'a, 'b> {
    fb: &'a mut Fb<'b>,
    all: Vec<(LocalId, Expr)>,
    stored: i64,
}

impl Steps<'_, '_> {
    fn one(&mut self, ty: Ty, val: Expr) -> Expr {
        let l = self.fb.fresh(ty);
        self.all.push((l, val));
        Expr::Local(l)
    }

    fn both(&mut self, vals: [Expr; 2]) -> [Expr; 2] {
        vals.map(|x| self.one(Ty::F64, x))
    }

    /// Behind the numbers of `a`.
    fn store(&mut self, a: &Expr, vals: &[Expr]) {
        for x in vals {
            self.one(Ty::Unit, fstore(at(a, 1024 + self.stored), x.clone()));
            self.stored += 1;
        }
    }
}

/// A loop with many pairs that it needs in every turn, and in each turn single numbers and those of one pair
/// change places, `q = (s, t) * c + ..; s, t, p = t, p.0 * 0.75, q`: when registers run out, some of these places
/// are halves of registers, some whole ones, and some on the stack. `sums` go over all pairs before and after.
fn changing_places([pairs, singles, changes]: [usize; 3], sums: [usize; 2], turns: i64) -> Program {
    let mut pb = ProgramBuilder::new();
    let mut tys = vec![Ty::I64; 3];
    tys.extend(vec![Ty::F64; singles + 2 + 2 * pairs]);
    // f(i, n, a, singles, p, pairs)
    let f = pb.declare("f", &tys, Ty::I64);
    pb.define(f, |fb, v| {
        let (single, p) = (&v[3..3 + singles], &v[3 + singles..][..2]);
        let c = |k: usize| &v[5 + singles + 2 * (k % pairs)..][..2];
        let bin = |op: PrimOp, x: &[Expr], y: &[Expr]| [0, 1].map(|k| prim(op, vec![x[k].clone(), y[k].clone()]));
        let mut turn = Steps { fb, all: Vec::new(), stored: 0 };
        let sum = |turn: &mut Steps| {
            let from = at(&v[2], 8 + turn.stored);
            let mut all = turn.both([0, 1].map(|k| fload(at(&from, k))));
            for k in 0..pairs {
                all = turn.both(bin(if k % 2 == 0 { PrimOp::FAdd } else { PrimOp::FMul }, &all, c(k)));
            }
            turn.store(&v[2], &all);
        };
        (0..sums[0]).for_each(|_| sum(&mut turn));
        let mut q = turn.both(bin(PrimOp::FMul, &single[..2], c(0)));
        for k in 1..changes {
            q = turn.both(bin(PrimOp::FAdd, &q, c(k)));
        }
        turn.store(&v[2], p);
        let new = turn.one(Ty::F64, prim(PrimOp::FMul, vec![p[0].clone(), float(0.75)]));
        (0..sums[1]).for_each(|_| sum(&mut turn));
        let mut next = vec![add(v[0].clone(), int(1)), v[1].clone(), v[2].clone()];
        next.extend(single[1..].iter().cloned());
        next.push(new);
        next.extend(q);
        next.extend(v[5 + singles..].iter().cloned());
        let turn = turn.all.into_iter().rev().fold(call(f, next), |body, (local, val)| Expr::Let {
            local,
            val: Box::new(val),
            body: Box::new(body),
        });
        let end = v[3..5 + singles].iter().rev().fold(int(0), |rest, x| fb.seq(print(bits(x.clone())), rest));
        if_(lt(v[0].clone(), v[1].clone()), turn, end, Ty::I64)
    });
    let stored = 2 * (sums[0] + 1 + sums[1]) as i64;
    on_arrays(pb, |fb, a, _| {
        let mut args = vec![int(0), add(load64(int(ARGS + 16)), int(turns - 4)), a.clone()];
        args.extend((0..tys.len() - 3).map(|k| fload(at(&a, k as i64 % 32))));
        let shown = (0..stored).rev().fold(Expr::Unit, |rest, k| fb.seq(print(bits(fload(at(&a, 1024 + k)))), rest));
        fb.seq(print(call(f, args)), shown)
    })
}

/// The moves at the end of a turn may go in a circle through a register with a pair and through places for one
/// number each: all of the pair has to arrive.
#[test]
fn pairs_and_single_numbers_change_places() {
    let mut programs = Vec::new();
    for pairs in 11..15 {
        for (singles, changes) in [(2, 1), (2, 2), (3, 1), (3, 3)] {
            for sums in [[0, 1], [1, 3], [2, 2], [2, 4]] {
                let turns = 1 + programs.len() as i64 % 5;
                let name = format!("{pairs} {singles} {changes} {sums:?} {turns}");
                programs.push((name, changing_places([pairs, singles, changes], sums, turns)));
            }
        }
    }
    compare_all(&programs);
}

/// Thousands of numbers that are all read before the first of them is stored. Most have no register, and each
/// register then holds thousands of them for one instruction each. This once took half a minute.
#[test]
fn many_numbers_at_once_compile_fast() {
    // The program is thousands deep. `vow` has a large stack for all that it does, and Windows gives a test less than this takes.
    vow_core::stack::with_big_stack(many_numbers_at_once);
}

fn many_numbers_at_once() {
    let n = 7500;
    let program = on_arrays(ProgramBuilder::new(), |fb, a, b| {
        let read: Vec<(LocalId, Expr)> = (0..n).map(|k| (fb.fresh(Ty::F64), fload(at(&a, k)))).collect();
        let write =
            read.iter().enumerate().rev().fold(Expr::Unit, |rest, (k, (l, _))| fb.seq(fstore(at(&b, k as i64), Expr::Local(*l)), rest));
        read.into_iter().rev().fold(write, |body, (local, val)| Expr::Let { local, val: Box::new(val), body: Box::new(body) })
    });
    let start = std::time::Instant::now();
    for target in [Target::X86_64Linux, Target::Arm64Linux] {
        vow_backend::emit_native(&program, &Options::default(), target).expect("emit");
    }
    // It takes a second and a half, and up to thirteen times as long next to the other tests of this file, which use all processors.
    assert!(start.elapsed().as_secs() < 40, "{:?}", start.elapsed());
}

/// Runs all programs with pairs and without. Returns how many have some.
fn run(seeds: std::ops::Range<u64>) -> usize {
    let programs: Vec<(String, Program)> = seeds.map(|s| (format!("seed {s}"), random_program(s))).collect();
    compare_all(&programs)
}

/// Programs per test.
const BATCH: u64 = 400;

fn run_batch(batch: u64) {
    let with = run(batch * BATCH..(batch + 1) * BATCH);
    eprintln!("{with} of {BATCH} programs have pairs");
    assert!(with as u64 > BATCH / 2, "too few programs with pairs: {with}");
}

#[test]
fn random_pairs_0() {
    run_batch(0);
}
#[test]
fn random_pairs_1() {
    run_batch(1);
}

/// `VOW_SEEDS=from..to`: more seeds, or one failing seed (manual).
#[test]
#[ignore]
fn chosen_seeds() {
    let all = seeds();
    let mut with = 0;
    let mut from = all.start;
    while from < all.end {
        let to = all.end.min(from + 400);
        with += run(from..to);
        from = to;
    }
    eprintln!("{with} programs have pairs");
}
