//! Differential testing on random well-typed programs: the interpreter, Wasm under Node
//! and the native ELF must agree on every program.
//!
//! Programs are built type-directed, so they are well typed by construction (and
//! `validate` is asserted to accept them). They terminate: a function only calls
//! functions defined before it, except for self tail calls in "loop" functions, whose
//! first parameter is a counter that callers bound to `-3..=3` and that each iteration
//! decrements. Divisors are forced non-zero.
//!
//! Memory operations are in bounds by construction: addresses are reduced into a scratch
//! region at the bottom of the memory (`((e % m) + m) % m`, inside the initial 64 KiB) or
//! measured down from `MemSize` at the top, `MemGrow` adds at most 999 bytes, and
//! `PrintBytes` prints at most 63 bytes from the scratch region. `Sys` operations read a
//! fixed standard input into the region or write parts of it out. A rare `Abort` ends a
//! program early with an arbitrary code.
//!
//! Every program is compared in every mode (see `check_all`). To
//! stress the optimiser the generator also produces duplicated pure subexpressions, dead
//! bindings, constant operations on edge cases (`MIN / -1`, divisions by powers of two
//! and by `MIN`), unused calls to functions that print, abort or never return, long `let`
//! chains, more live values than registers, calls with many arguments and values live
//! across calls. A few programs call a function that loops forever: the interpreter runs
//! out of fuel, and every compiled version must still be running after a timeout (or, if
//! it ended, have printed an extension of what the interpreter printed).
//!
//! Every second batch also uses floats ([`Gen::floats`]): in data types, parameters, loops
//! and calls, more of them at once than there are registers, with special values among the
//! constants. What a program can see of a float is its bits, which are printed. Floats in
//! memory have a region of their own, as the bits of a NaN there are not specified.

mod common;
use common::*;

struct Sig {
    params: Vec<Ty>,
    ret: Ty,
    /// Loop functions take an `I64` counter first and call themselves in tail position.
    is_loop: bool,
    /// Never returns: `f(n) = f(n + 1)`. Only called through `dead_call` from `main`.
    forever: bool,
}

struct Gen {
    rng: Rng,
    types: Vec<TypeDef>,
    sigs: Vec<Sig>,
    // Per function being generated:
    current: usize,
    locals: Vec<Ty>,
    calls_left: u32,
    /// Whether there are floats.
    floats: bool,
}

/// Loads and stores of fewer than 8 bytes, bytes most often.
const NARROW: [((PrimOp, i64), (PrimOp, i64)); 8] = [
    ((PrimOp::Load8, 1), (PrimOp::Store8, 1)),
    ((PrimOp::Load8, 1), (PrimOp::Store8, 1)),
    ((PrimOp::Load16, 2), (PrimOp::Store16, 2)),
    ((PrimOp::Load32, 4), (PrimOp::Store32, 4)),
    ((PrimOp::Load8S, 1), (PrimOp::Store8, 1)),
    ((PrimOp::Load8, 1), (PrimOp::Store8, 1)),
    ((PrimOp::Load16U, 2), (PrimOp::Store16, 2)),
    ((PrimOp::Load32U, 4), (PrimOp::Store32, 4)),
];
/// Operations from floats to a float, or to a truth value.
const FBIN: [PrimOp; 6] = [PrimOp::FAdd, PrimOp::FSub, PrimOp::FMul, PrimOp::FDiv, PrimOp::FMin, PrimOp::FMax];
const FUN: [PrimOp; 8] =
    [PrimOp::FSqrt, PrimOp::FAbs, PrimOp::FNeg, PrimOp::FFloor, PrimOp::FCeil, PrimOp::FTrunc, PrimOp::FNearest, PrimOp::FRound32];
const FCMP: [PrimOp; 3] = [PrimOp::FEq, PrimOp::FLt, PrimOp::FLe];

/// Values around which the operations change what they do.
const FLOATS: [f64; 28] = [
    0.0,
    -0.0,
    1.0,
    -1.0,
    2.0,
    0.5,
    -0.5,
    1.5,
    -2.5,
    0.1,
    3.0,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
    f64::MAX,
    f64::MIN,
    f64::MIN_POSITIVE,
    5e-324,
    -2.225073858507201e-308,
    0.49999999999999994,
    4503599627370495.5,
    4503599627370497.0,
    -9007199254740992.0,
    9223372036854775808.0,
    -9223372036854775808.0,
    9223372036854774784.0,
    1.8446744073709552e19,
    1e-300,
];

/// Constant divisors that the backends special-case or that are edge cases.
const DIVISORS: [i64; 14] = [1, -1, 2, -2, 4, 8, -16, 1 << 32, -(1 << 40), 1 << 62, i64::MIN, 3, 7, -7];

/// The bit operations and the high half of a product; shift counts are random values, so
/// mostly outside `0..64`.
const BITS: [PrimOp; 7] = [PrimOp::And, PrimOp::Or, PrimOp::Xor, PrimOp::Shl, PrimOp::ShrU, PrimOp::ShrS, PrimOp::MulHigh];

const INTERESTING: [i64; 14] = [0, 1, -1, 2, -2, 3, 7, 10, 255, 256, i64::MIN, i64::MAX, i64::MIN + 1, i64::MAX - 1];

impl Gen {
    fn ty(&mut self) -> Ty {
        if self.floats && self.rng.chance(40) {
            return Ty::F64;
        }
        let n = self.types.len();
        match self.rng.below(if n == 0 { 3 } else { 6 }) {
            0 | 1 => Ty::I64,
            2 => {
                if self.rng.chance(50) {
                    Ty::Bool
                } else {
                    Ty::Unit
                }
            }
            _ => Ty::Data(TypeId(self.rng.below(n) as u32)),
        }
    }

    fn types(&mut self) {
        for t in 0..self.rng.below(5) {
            let ctors = (0..1 + self.rng.below(4))
                .map(|c| CtorDef { name: format!("C{}_{}", t, c), fields: (0..self.rng.below(4)).map(|_| self.ty()).collect() })
                .collect();
            self.types.push(TypeDef { name: format!("T{}", t), ctors });
        }
    }

    fn int(&mut self) -> i64 {
        match self.rng.below(4) {
            0 => self.rng.next() as i64,
            1 => self.rng.below(41) as i64 - 20,
            _ => INTERESTING[self.rng.below(INTERESTING.len())],
        }
    }

    fn float(&mut self) -> f64 {
        match self.rng.below(6) {
            0 => f64::from_bits(self.rng.next()),
            1 => (self.rng.below(400) as f64 - 200.0) / 8.0,
            2 => (self.rng.next() as i64) as f64,
            _ => FLOATS[self.rng.below(FLOATS.len())],
        }
    }

    /// The address of a float in the region for them, away from what other accesses reach.
    fn float_address(&mut self, d: u32, env: &[(LocalId, Ty)]) -> Expr {
        let e = self.expr(Ty::I64, d, env);
        add(mul(Self::reduce(e, 100), int(8)), int(16384))
    }

    /// An operation producing a float.
    fn float_shaped(&mut self, d: u32, env: &[(LocalId, Ty)]) -> Expr {
        let f = Ty::F64;
        match self.rng.below(24) {
            0..=6 => prim(FBIN[self.rng.below(6)], vec![self.expr(f, d, env), self.expr(f, d, env)]),
            7 | 8 => prim(FBIN[self.rng.below(6)], vec![self.expr(f, d, env), float(self.float())]),
            9 => prim(FBIN[self.rng.below(6)], vec![float(self.float()), self.expr(f, d, env)]),
            10..=12 => prim(FUN[self.rng.below(8)], vec![self.expr(f, d, env)]),
            13 => prim(PrimOp::FFromI64, vec![self.expr(Ty::I64, d, env)]),
            14 => prim(PrimOp::FFromBits, vec![self.expr(Ty::I64, d, env)]),
            15 | 16 => prim(PrimOp::FLoad, vec![self.float_address(d, env)]),
            17 | 18 => {
                // `if a < b { a } else { b }` and its like, which can be one instruction.
                let (a, b) = (self.fresh(f), self.fresh(f));
                let (va, vb) = (self.expr(f, d, env), self.expr(f, d, env));
                let mut pair = [Expr::Local(a), Expr::Local(b)];
                let cond = prim(FCMP[self.rng.below(3)], pair.to_vec());
                if self.rng.chance(50) {
                    pair.reverse();
                }
                let [x, y] = pair;
                let body = if_(cond, x, y, f);
                Expr::Let { local: a, val: Box::new(va), body: Box::new(Expr::Let { local: b, val: Box::new(vb), body: Box::new(body) }) }
            }
            19 => {
                // More of them at once than there are registers, some across a call.
                let n = 12 + self.rng.below(12);
                let locals: Vec<LocalId> = (0..n).map(|_| self.fresh(f)).collect();
                let vals: Vec<Expr> = (0..n).map(|i| self.expr(f, if i % 4 == 0 { d.min(2) } else { d.min(1) }, env)).collect();
                let mut sum = Expr::Local(locals[0]);
                for l in &locals[1..] {
                    let op = [PrimOp::FAdd, PrimOp::FSub, PrimOp::FMax, PrimOp::FMul, PrimOp::FAdd][self.rng.below(5)];
                    sum = if self.rng.chance(50) { prim(op, vec![sum, Expr::Local(*l)]) } else { prim(op, vec![Expr::Local(*l), sum]) };
                }
                locals.into_iter().zip(vals).rev().fold(sum, |body, (local, val)| Expr::Let {
                    local,
                    val: Box::new(val),
                    body: Box::new(body),
                })
            }
            20 => {
                // The same twice, from locals and constants only.
                let (a, b) = (self.leaf(f, env), self.leaf(f, env));
                let e = prim(FBIN[self.rng.below(6)], vec![a, b]);
                prim(FBIN[self.rng.below(6)], vec![e.clone(), prim(FUN[self.rng.below(8)], vec![e])])
            }
            _ => {
                let effect = self.shaped(Ty::Unit, d, env);
                let rest = self.expr(f, d, env);
                let u = self.fresh(Ty::Unit);
                Expr::Let { local: u, val: Box::new(effect), body: Box::new(rest) }
            }
        }
    }

    fn fresh(&mut self, ty: Ty) -> LocalId {
        self.locals.push(ty);
        LocalId(self.locals.len() as u32 - 1)
    }

    fn leaf(&mut self, ty: Ty, env: &[(LocalId, Ty)]) -> Expr {
        let candidates: Vec<LocalId> = env.iter().filter(|(_, t)| *t == ty).map(|(l, _)| *l).collect();
        if !candidates.is_empty() && self.rng.chance(60) {
            return Expr::Local(candidates[self.rng.below(candidates.len())]);
        }
        match ty {
            Ty::I64 => Expr::Int(self.int()),
            Ty::Bool => Expr::Bool(self.rng.chance(50)),
            Ty::V128 | Ty::V256 => unreachable!("they have tests of their own, in `simd.rs`"),
            Ty::Unit => Expr::Unit,
            Ty::F64 => float(self.float()),
            Ty::Data(t) => {
                let c = self.rng.below(self.types[t.0 as usize].ctors.len());
                let fields = self.types[t.0 as usize].ctors[c].fields.clone();
                let args = fields.iter().map(|f| self.leaf(*f, env)).collect();
                ctor(t, c as u32, args)
            }
        }
    }

    /// `let b = e; if b == 0 { 1 } else { b }`: a divisor that is never zero.
    fn nonzero(&mut self, e: Expr) -> Expr {
        let b = self.fresh(Ty::I64);
        Expr::Let { local: b, val: Box::new(e), body: Box::new(if_(eq(Expr::Local(b), int(0)), int(1), Expr::Local(b), Ty::I64)) }
    }

    fn call_to(&mut self, f: usize, depth: u32, env: &[(LocalId, Ty)]) -> Expr {
        let params = self.sigs[f].params.clone();
        let mut args: Vec<Expr> = params.iter().map(|p| self.expr(*p, depth, env)).collect();
        if self.sigs[f].is_loop {
            args[0] = rem(args[0].clone(), int(4));
        }
        call(FuncId(f as u32), args)
    }

    fn expr(&mut self, ty: Ty, depth: u32, env: &[(LocalId, Ty)]) -> Expr {
        if depth == 0 {
            return self.leaf(ty, env);
        }
        let d = depth - 1;
        match self.rng.below(10) {
            0 => self.leaf(ty, env),
            1 | 2 => {
                let t = self.ty();
                let val = self.expr(t, d, env);
                let local = self.fresh(t);
                let mut inner = env.to_vec();
                inner.push((local, t));
                let mut body = self.expr(ty, d, &inner);
                if t == Ty::F64 && self.rng.chance(40) {
                    let u = self.fresh(Ty::Unit);
                    body = Expr::Let { local: u, val: Box::new(print(bits(Expr::Local(local)))), body: Box::new(body) };
                }
                Expr::Let { local, val: Box::new(val), body: Box::new(body) }
            }
            3 => {
                let cond = self.expr(Ty::Bool, d, env);
                let then = self.expr(ty, d, env);
                let els = self.expr(ty, d, env);
                if_(cond, then, els, ty)
            }
            4 if !self.types.is_empty() => self.match_on(ty, d, env, |g, ty, d, env| g.expr(ty, d, env)),
            5 if self.calls_left > 0 => {
                let callees: Vec<usize> = (0..self.current).filter(|&f| self.sigs[f].ret == ty && !self.sigs[f].forever).collect();
                if callees.is_empty() {
                    return self.leaf(ty, env);
                }
                self.calls_left -= 1;
                let f = callees[self.rng.below(callees.len())];
                self.call_to(f, d, env)
            }
            _ => self.shaped(ty, d, env),
        }
    }

    /// A match on a random data type whose arms are produced by `arm`.
    fn match_on(
        &mut self,
        ty: Ty,
        d: u32,
        env: &[(LocalId, Ty)],
        mut arm: impl FnMut(&mut Gen, Ty, u32, &[(LocalId, Ty)]) -> Expr,
    ) -> Expr {
        let t = TypeId(self.rng.below(self.types.len()) as u32);
        let scrut = self.expr(Ty::Data(t), d, env);
        let ctors: Vec<Vec<Ty>> = self.types[t.0 as usize].ctors.iter().map(|c| c.fields.clone()).collect();
        let arms = ctors
            .iter()
            .map(|fields| {
                let binders: Vec<LocalId> = fields.iter().map(|f| self.fresh(*f)).collect();
                let mut inner = env.to_vec();
                inner.extend(binders.iter().copied().zip(fields.iter().copied()));
                let body = arm(self, ty, d, &inner);
                MatchArm { binders, body }
            })
            .collect();
        Expr::Match { scrut: Box::new(scrut), ty: t, arms, result: ty }
    }

    /// `((e % m) + m) % m`: a value in `0..m` for any `e`.
    fn reduce(e: Expr, m: i64) -> Expr {
        rem(add(rem(e, int(m)), int(m)), int(m))
    }

    /// An address where `width` bytes are in bounds: in the scratch region at the bottom,
    /// or counted down from the top of the memory.
    fn address(&mut self, width: i64, d: u32, env: &[(LocalId, Ty)]) -> Expr {
        let e = self.expr(Ty::I64, d, env);
        let offset = Self::reduce(e, 8192 - width);
        if self.rng.chance(25) {
            sub(sub(mem_size(), int(width)), offset)
        } else {
            offset
        }
    }

    /// An expression built by an operation producing `ty`.
    fn shaped(&mut self, ty: Ty, d: u32, env: &[(LocalId, Ty)]) -> Expr {
        if self.floats && self.rng.chance(35) {
            match ty {
                Ty::I64 if self.rng.chance(60) => return bits(self.expr(Ty::F64, d, env)),
                Ty::I64 => return prim(PrimOp::FToI64, vec![self.expr(Ty::F64, d, env)]),
                Ty::Bool => return prim(FCMP[self.rng.below(3)], vec![self.expr(Ty::F64, d, env), self.expr(Ty::F64, d, env)]),
                Ty::Unit if self.rng.chance(40) => {
                    return prim(PrimOp::FStore, vec![self.float_address(d, env), self.expr(Ty::F64, d, env)]);
                }
                Ty::Unit => return print(bits(self.expr(Ty::F64, d, env))),
                _ => {}
            }
        }
        match ty {
            Ty::F64 => self.float_shaped(d, env),
            Ty::I64 => match self.rng.below(24) {
                23 => self.outside(d, env),
                19 | 20 if self.rng.chance(80) => {
                    prim(BITS[self.rng.below(BITS.len())], vec![self.expr(Ty::I64, d, env), self.expr(Ty::I64, d, env)])
                }
                19 | 20 => {
                    // Known not to be 0, or not.
                    let a = self.expr(Ty::I64, d, env);
                    prim(PrimOp::Ctz, vec![if self.rng.chance(30) { prim(PrimOp::Or, vec![a, int(1 << self.rng.below(64))]) } else { a }])
                }
                13 => self.duplicated(d, env),
                14 => self.edge_arith(d, env),
                15 => self.dead_call(d, env),
                16 => self.let_chain(d, env),
                17 => self.many_live(d, env),
                18 => self.live_across_call(d, env),
                7 => load64(self.address(8, d, env)),
                8 => {
                    let (op, bytes) = NARROW[self.rng.below(NARROW.len())].0;
                    prim(op, vec![self.address(bytes, d, env)])
                }
                9 => mem_size(),
                10 => {
                    let n = self.expr(Ty::I64, d, env);
                    mem_grow(Self::reduce(n, 1000))
                }
                0 => add(self.expr(Ty::I64, d, env), self.expr(Ty::I64, d, env)),
                1 => sub(self.expr(Ty::I64, d, env), self.expr(Ty::I64, d, env)),
                2 => mul(self.expr(Ty::I64, d, env), self.expr(Ty::I64, d, env)),
                3 | 4 => {
                    let a = self.expr(Ty::I64, d, env);
                    let b = self.expr(Ty::I64, d, env);
                    let b = self.nonzero(b);
                    if self.rng.chance(50) {
                        div(a, b)
                    } else {
                        rem(a, b)
                    }
                }
                _ => {
                    // effect; e2   (the effect is usually a print)
                    let effect = if self.rng.chance(60) { print(self.expr(Ty::I64, d, env)) } else { self.shaped(Ty::Unit, d, env) };
                    let rest = self.expr(Ty::I64, d, env);
                    let u = self.fresh(Ty::Unit);
                    Expr::Let { local: u, val: Box::new(effect), body: Box::new(rest) }
                }
            },
            Ty::Bool => {
                let op = [PrimOp::Eq, PrimOp::Lt, PrimOp::Le][self.rng.below(3)];
                prim(op, vec![self.expr(Ty::I64, d, env), self.expr(Ty::I64, d, env)])
            }
            Ty::V128 | Ty::V256 => unreachable!("they have tests of their own, in `simd.rs`"),
            Ty::Unit => match self.rng.below(100) {
                0..=24 => store64(self.address(8, d, env), self.expr(Ty::I64, d, env)),
                25..=29 | 61..=64 => {
                    // Up to 199 words, or a count below 1, which stores nothing.
                    let a = self.address(8 * 200, d, env);
                    let n = Self::reduce(self.expr(Ty::I64, d, env), 220);
                    fill64(a, sub(n, int(20)), self.expr(Ty::I64, d, env))
                }
                30..=49 => {
                    let (op, bytes) = NARROW[self.rng.below(NARROW.len())].1;
                    prim(op, vec![self.address(bytes, d, env), self.expr(Ty::I64, d, env)])
                }
                50..=60 => {
                    let a = self.address(64, d, env);
                    let n = self.expr(Ty::I64, d, env);
                    print_bytes(a, Self::reduce(n, 64))
                }
                65 => abort(self.expr(Ty::I64, d, env)),
                _ => print(self.expr(Ty::I64, d, env)),
            },
            Ty::Data(t) => {
                let c = self.rng.below(self.types[t.0 as usize].ctors.len());
                let fields = self.types[t.0 as usize].ctors[c].fields.clone();
                let args = fields.iter().map(|f| self.expr(*f, d, env)).collect();
                ctor(t, c as u32, args)
            }
        }
    }

    /// An operation of the outside world that yields the same on every target: reading the
    /// standard input into memory, writing memory to the standard output, and some that
    /// fail or do nothing.
    fn outside(&mut self, d: u32, env: &[(LocalId, Ty)]) -> Expr {
        let which = self.rng.below(11);
        if which == 10 {
            return sys(SysOp::Close, vec![int(-1)]);
        }
        let a = self.address(64, d, env);
        match which {
            0 => return sys(SysOp::Getrandom, vec![a, int(0), int(0)]),
            1 => return sys(SysOp::ClockGettime, vec![int(99), a]),
            _ => {}
        }
        let n = Self::reduce(self.expr(Ty::I64, d, env), 65);
        match which {
            2..=5 => sys(SysOp::Read, vec![int(0), a, n]),
            6..=8 => sys(SysOp::Write, vec![int(1), a, n]),
            _ => sys(SysOp::Lseek, vec![int(-1), a, n]),
        }
    }

    /// An expression with no binders (so it can be cloned): arithmetic on locals and
    /// constants.
    fn pure_expr(&mut self, depth: u32, env: &[(LocalId, Ty)]) -> Expr {
        if depth == 0 || self.rng.chance(30) {
            return self.leaf(Ty::I64, env);
        }
        let (a, b) = (self.pure_expr(depth - 1, env), self.pure_expr(depth - 1, env));
        match self.rng.below(7) {
            0 => add(a, b),
            1 => sub(a, b),
            2 => mul(a, b),
            6 => prim(PrimOp::Ctz, vec![a]),
            3 | 4 => prim(BITS[self.rng.below(BITS.len())], vec![a, b]),
            _ => div(a, int(DIVISORS[self.rng.below(DIVISORS.len())])),
        }
    }

    /// The same pure subexpression twice, directly or through two bindings.
    fn duplicated(&mut self, d: u32, env: &[(LocalId, Ty)]) -> Expr {
        let e = self.pure_expr(d.min(3), env);
        if self.rng.chance(50) {
            return add(e.clone(), mul(e, int(3)));
        }
        let (x, y) = (self.fresh(Ty::I64), self.fresh(Ty::I64));
        let body = if self.rng.chance(50) { sub(Expr::Local(x), Expr::Local(y)) } else { Expr::Local(y) };
        Expr::Let { local: x, val: Box::new(e.clone()), body: Box::new(Expr::Let { local: y, val: Box::new(e), body: Box::new(body) }) }
    }

    /// Operations whose constant operands fold to edge cases, and divisions by constants.
    fn edge_arith(&mut self, d: u32, env: &[(LocalId, Ty)]) -> Expr {
        let c = DIVISORS[self.rng.below(DIVISORS.len())];
        match self.rng.below(6) {
            0 => div(int(i64::MIN), int(-1)),
            1 => rem(int(i64::MIN), int(-1)),
            2 => mul(int(i64::MAX), int(INTERESTING[self.rng.below(INTERESTING.len())])),
            3 => rem(self.expr(Ty::I64, d, env), int(c)),
            _ => div(self.expr(Ty::I64, d, env), int(c)),
        }
    }

    /// `let _ = f(...); rest` with the result unused: the call must still happen if `f`
    /// prints, aborts, stores, grows or never returns.
    fn dead_call(&mut self, d: u32, env: &[(LocalId, Ty)]) -> Expr {
        let main = self.current == self.sigs.len() - 1;
        let callees: Vec<usize> = (0..self.current).filter(|&f| !self.sigs[f].forever || main).collect();
        if callees.is_empty() || self.calls_left == 0 {
            return self.expr(Ty::I64, d, env);
        }
        self.calls_left -= 1;
        let f = callees[self.rng.below(callees.len())];
        let call = if self.sigs[f].forever { call(FuncId(f as u32), vec![int(0)]) } else { self.call_to(f, d, env) };
        let local = self.fresh(self.sigs[f].ret);
        let rest = self.expr(Ty::I64, d, env);
        Expr::Let { local, val: Box::new(call), body: Box::new(rest) }
    }

    /// `let x1 = e; let x2 = x1 op c2; ...; xn`, up to 60 long.
    fn let_chain(&mut self, d: u32, env: &[(LocalId, Ty)]) -> Expr {
        let n = 5 + self.rng.below(56);
        let first = self.expr(Ty::I64, d.min(2), env);
        let locals: Vec<LocalId> = (0..n).map(|_| self.fresh(Ty::I64)).collect();
        let mut vals = vec![first];
        for i in 1..n {
            let prev = Expr::Local(locals[i - 1]);
            let c = int(self.int());
            vals.push(match self.rng.below(4) {
                0 => add(prev, c),
                1 => mul(prev, c),
                2 => sub(c, prev),
                _ => prev,
            });
        }
        let last = Expr::Local(locals[n - 1]);
        locals.into_iter().zip(vals).rev().fold(last, |body, (local, val)| Expr::Let { local, val: Box::new(val), body: Box::new(body) })
    }

    /// 14 to 30 values bound at once and all used at the end: more than the registers.
    fn many_live(&mut self, d: u32, env: &[(LocalId, Ty)]) -> Expr {
        let n = 14 + self.rng.below(17);
        let locals: Vec<LocalId> = (0..n).map(|_| self.fresh(Ty::I64)).collect();
        let vals: Vec<Expr> = (0..n).map(|_| self.expr(Ty::I64, d.min(1), env)).collect();
        let mut sum = Expr::Local(locals[0]);
        for (i, l) in locals.iter().enumerate().skip(1) {
            sum = if i % 3 == 0 { sub(sum, Expr::Local(*l)) } else { add(Expr::Local(*l), sum) };
        }
        locals.into_iter().zip(vals).rev().fold(sum, |body, (local, val)| Expr::Let { local, val: Box::new(val), body: Box::new(body) })
    }

    /// `let a = e; let b = f(...); a op b`: `a` lives across the call.
    fn live_across_call(&mut self, d: u32, env: &[(LocalId, Ty)]) -> Expr {
        let a = self.fresh(Ty::I64);
        let val = self.expr(Ty::I64, d, env);
        let mut inner = env.to_vec();
        inner.push((a, Ty::I64));
        let callees: Vec<usize> = (0..self.current).filter(|&f| self.sigs[f].ret == Ty::I64 && !self.sigs[f].forever).collect();
        let b = self.fresh(Ty::I64);
        let call = if callees.is_empty() || self.calls_left == 0 {
            self.expr(Ty::I64, d, &inner)
        } else {
            self.calls_left -= 1;
            let f = callees[self.rng.below(callees.len())];
            self.call_to(f, d, &inner)
        };
        let body = mul(add(Expr::Local(a), int(1)), sub(Expr::Local(b), Expr::Local(a)));
        Expr::Let { local: a, val: Box::new(val), body: Box::new(Expr::Let { local: b, val: Box::new(call), body: Box::new(body) }) }
    }

    /// The recursive part of a loop function: lets, ifs and matches leading to self tail
    /// calls (or, sometimes, to a plain value).
    fn loop_step(&mut self, ty: Ty, depth: u32, env: &[(LocalId, Ty)]) -> Expr {
        let d = depth.saturating_sub(1);
        match if depth == 0 { 0 } else { self.rng.below(5) } {
            0 | 1 => {
                // f(counter - 1, ...)
                let params = self.sigs[self.current].params.clone();
                let mut args = vec![sub(Expr::Local(LocalId(0)), int(1))];
                for p in &params[1..] {
                    args.push(self.expr(*p, d.min(2), env));
                }
                call(FuncId(self.current as u32), args)
            }
            2 => {
                let t = self.ty();
                let val = self.expr(t, d.min(2), env);
                let local = self.fresh(t);
                let mut inner = env.to_vec();
                inner.push((local, t));
                let body = self.loop_step(ty, d, &inner);
                Expr::Let { local, val: Box::new(val), body: Box::new(body) }
            }
            3 => {
                let cond = self.expr(Ty::Bool, d.min(2), env);
                let then = self.loop_step(ty, d, env);
                let els = if self.rng.chance(30) { self.expr(ty, d.min(2), env) } else { self.loop_step(ty, d, env) };
                if_(cond, then, els, ty)
            }
            _ if !self.types.is_empty() => self.match_on(ty, d, env, |g, ty, d, env| g.loop_step(ty, d, env)),
            _ => self.loop_step(ty, 0, env),
        }
    }

    /// Seeds in odd batches are for programs with floats.
    fn program(seed: u64) -> Program {
        let mut g = Gen {
            rng: Rng(seed),
            types: Vec::new(),
            sigs: Vec::new(),
            current: 0,
            locals: Vec::new(),
            calls_left: 0,
            floats: seed / BATCH % 2 == 1,
        };
        g.types();
        let helpers = g.rng.below(5);
        for _ in 0..helpers {
            let is_loop = g.rng.chance(40);
            let max_params = if g.rng.chance(15) { 16 } else { 4 };
            let mut params: Vec<Ty> = (0..g.rng.below(max_params)).map(|_| g.ty()).collect();
            if is_loop {
                params.insert(0, Ty::I64);
            }
            let ret = g.ty();
            g.sigs.push(Sig { params, ret, is_loop, forever: false });
        }
        if g.rng.chance(3) {
            g.sigs.push(Sig { params: vec![Ty::I64], ret: Ty::I64, is_loop: false, forever: true });
        }
        g.sigs.push(Sig { params: vec![], ret: Ty::I64, is_loop: false, forever: false });

        let mut funcs = Vec::new();
        for f in 0..g.sigs.len() {
            g.current = f;
            g.locals = g.sigs[f].params.clone();
            g.calls_left = 4;
            let env: Vec<(LocalId, Ty)> = g.sigs[f].params.iter().enumerate().map(|(i, t)| (LocalId(i as u32), *t)).collect();
            let ret = g.sigs[f].ret;
            let depth = 3 + g.rng.below(3) as u32;
            let body = if g.sigs[f].forever {
                call(FuncId(f as u32), vec![add(Expr::Local(LocalId(0)), int(1))])
            } else if g.sigs[f].is_loop {
                // if counter <= 0 { base } else { step }
                let base = g.expr(ret, depth, &env);
                let step = g.loop_step(ret, depth, &env);
                if_(le(Expr::Local(LocalId(0)), int(0)), base, step, ret)
            } else {
                g.expr(ret, depth, &env)
            };
            funcs.push(Func {
                name: format!("f{}", f),
                params: g.sigs[f].params.len() as u32,
                locals: std::mem::take(&mut g.locals),
                ret,
                body,
            });
        }
        let main = FuncId(funcs.len() as u32 - 1);
        Program { types: g.types, funcs, main, imports: vec![], exports: vec![], data: vec![] }
    }
}

/// Programs per test; the tests below run in parallel and cover 5,000 seeds in all.
const BATCH: u64 = 500;
/// Counts of interesting nodes, to check the generator's coverage.
#[derive(Default, Debug)]
struct Stats {
    matches: usize,
    calls: usize,
    self_calls: usize,
    divisions: usize,
    prints: usize,
    ctors: usize,
    loads: usize,
    stores: usize,
    fills: usize,
    grows: usize,
    print_bytes: usize,
    operations: usize,
    aborts: usize,
    floats: usize,
}

fn count(stats: &mut Stats, f: FuncId, e: &Expr) {
    match e {
        Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit => {}
        Expr::F64(_) => stats.floats += 1,
        Expr::Let { val, body, .. } => {
            count(stats, f, val);
            count(stats, f, body);
        }
        Expr::CallImport { args, .. } | Expr::Spawn { args, .. } => args.iter().for_each(|a| count(stats, f, a)),
        Expr::Par { calls, body } => {
            calls.iter().flat_map(|c| &c.args).for_each(|a| count(stats, f, a));
            count(stats, f, body);
        }
        Expr::Call { func, args } => {
            stats.calls += 1;
            stats.self_calls += usize::from(*func == f);
            args.iter().for_each(|a| count(stats, f, a));
        }
        Expr::Prim { op, args } => {
            stats.divisions += usize::from(matches!(op, PrimOp::Div | PrimOp::Rem));
            stats.prints += usize::from(*op == PrimOp::PrintI64);
            stats.loads += usize::from(matches!(op, PrimOp::Load64 | PrimOp::Load8 | PrimOp::Load16 | PrimOp::Load32))
                + usize::from(matches!(op, PrimOp::Load8S | PrimOp::Load16U | PrimOp::Load32U));
            stats.stores += usize::from(matches!(op, PrimOp::Store64 | PrimOp::Store8 | PrimOp::Store16 | PrimOp::Store32));
            stats.fills += usize::from(*op == PrimOp::Fill64);
            stats.grows += usize::from(*op == PrimOp::MemGrow);
            stats.print_bytes += usize::from(*op == PrimOp::PrintBytes);
            stats.operations += usize::from(matches!(op, PrimOp::Sys(_)));
            stats.aborts += usize::from(*op == PrimOp::Abort);
            stats.floats += usize::from(*op != PrimOp::Fill64 && format!("{op:?}").starts_with('F'));
            args.iter().for_each(|a| count(stats, f, a));
        }
        Expr::Ctor { args, .. } => {
            stats.ctors += 1;
            args.iter().for_each(|a| count(stats, f, a));
        }
        Expr::If { cond, then, els, .. } => {
            [cond, then, els].iter().for_each(|x| count(stats, f, x));
        }
        Expr::Match { scrut, arms, .. } => {
            stats.matches += 1;
            count(stats, f, scrut);
            arms.iter().for_each(|a| count(stats, f, &a.body));
        }
    }
}

/// Generates and checks seeds `batch * BATCH ..`: terminating programs on all three
/// targets in all modes (`check_all`), non-terminating ones with a timeout.
fn run_batch(batch: u64) {
    let start = std::time::Instant::now();
    let mut programs = Vec::new();
    let mut hanging = Vec::new();
    let (mut prints, mut types, mut funcs) = (0, 0, 0);
    let mut stats = Stats::default();
    for seed in batch * BATCH..(batch + 1) * BATCH {
        let p = Gen::program(seed);
        vow_backend::validate(&p).unwrap_or_else(|e| panic!("seed {}: generated program is invalid: {}\n{:#?}", seed, e, p));
        assert_eq!(Gen::program(seed), p, "the generator is deterministic");
        types += p.types.len();
        funcs += p.funcs.len();
        for (i, func) in p.funcs.iter().enumerate() {
            count(&mut stats, FuncId(i as u32), &func.body);
        }
        let p = print_result(p);
        match interp_session(&p, &[("main", vec![])], None) {
            Err(e) if e.message == "out of fuel" => hanging.push((seed, p)),
            _ => programs.push((format!("seed {}", seed), p)),
        }
    }
    let outcomes = check_all(&programs);
    check_hanging(&hanging);
    let aborted = outcomes.iter().filter(|o| matches!(o.exit, Exit::Abort(_))).count();
    for o in &outcomes {
        prints += o.output.iter().filter(|b| **b == b'\n').count();
    }
    eprintln!(
        "{} random programs ({} aborted, {} still running when out of fuel; {} types, {} functions, \
         {} printed lines, {:?}) agreed on all three targets in all modes in {:?}",
        BATCH,
        aborted,
        hanging.len(),
        types,
        funcs,
        prints,
        stats,
        start.elapsed()
    );
    // The generator should be exercising non-trivial programs.
    let n = BATCH as usize;
    assert!(prints > n, "too few prints executed: {}", prints);
    // Where some of the operations are on floats, there are fewer of the others.
    let n = if batch % 2 == 1 { n / 4 } else { n };
    assert!(types > n && stats.matches > n && stats.calls > n && stats.divisions > n, "{:?}", stats);
    assert!(stats.self_calls > n / 4, "{:?}", stats);
    assert!(stats.loads > n && stats.stores > n * 4 / 5 && stats.fills > n / 8, "{:?}", stats);
    assert!(stats.grows > n / 4 && stats.print_bytes > n / 5 && stats.operations > n / 4, "{:?}", stats);
    assert!(if batch % 2 == 1 { stats.floats > 20 * n } else { stats.floats == 0 }, "{:?}", stats);
    // The programs with floats have few aborts, and none that is reached in some batches.
    assert!((aborted > 0 || batch % 2 == 1) && aborted < BATCH as usize / 4, "{} of {} programs aborted", aborted, n);
}

/// Programs the interpreter could not finish: every compiled version, in every mode, must
/// still be running after the timeout, or have ended with output that extends what the
/// interpreter printed before running out of fuel.
fn check_hanging(programs: &[(u64, Program)]) {
    let timeout = std::time::Duration::from_millis(400);
    // (what is run, what the interpreter printed, the ELF or Wasm, whether it is Wasm)
    type Job = (String, Vec<u8>, Vec<u8>, bool);
    let jobs: Vec<Job> = programs
        .iter()
        .flat_map(|(seed, p)| {
            let partial = Interpreter::new(p)
                .map(|mut it| {
                    it.set_fuel(FUEL);
                    it.world_mut().set_stdin(stdin_bytes());
                    let _ = it.run_main();
                    it.take_output()
                })
                .unwrap();
            let name = |mode: &dyn std::fmt::Debug| format!("seed {} ({:?})", seed, mode);
            let mut jobs: Vec<Job> = Vec::new();
            jobs.extend(NATIVE_MODES.map(|m| (name(&m), partial.clone(), emit_native(p, m).unwrap(), false)));
            jobs.extend(MODES.map(|m| (name(&m), partial.clone(), emit_wasm_with(p, m).unwrap(), true)));
            jobs
        })
        .collect();
    parallel(&jobs, |(name, partial, code, wasm)| {
        if *wasm {
            if let Some(out) = run_wasm_timeout(code, timeout) {
                assert!(out.starts_with(partial) || partial.starts_with(&out), "{}: Wasm ended with other output", name);
            }
        } else if let Some((out, _)) = run_elf_timeout(code, timeout) {
            assert!(out.starts_with(partial), "{}: ELF ended with other output", name);
        }
    });
}

#[test]
fn random_programs_0() {
    run_batch(0);
}
#[test]
fn random_programs_1() {
    run_batch(1);
}
#[test]
fn random_programs_2() {
    run_batch(2);
}
#[test]
fn random_programs_3() {
    run_batch(3);
}
#[test]
fn random_programs_4() {
    run_batch(4);
}
#[test]
fn random_programs_5() {
    run_batch(5);
}
#[test]
fn random_programs_6() {
    run_batch(6);
}
#[test]
fn random_programs_7() {
    run_batch(7);
}
#[test]
fn random_programs_8() {
    run_batch(8);
}
#[test]
fn random_programs_9() {
    run_batch(9);
}

/// `VOW_SEEDS=from..to`: more seeds, or one failing seed (manual).
#[test]
#[ignore]
fn chosen_seeds() {
    let programs: Vec<(String, Program)> = seeds()
        .map(|s| (format!("seed {}", s), print_result(Gen::program(s))))
        .filter(|(_, p)| interp_session(p, &[("main", vec![])], None).is_ok())
        .collect();
    programs.chunks(500).for_each(|c| drop(check_all(c)));
}

/// Those whose code may be for another processor, and with sums that end the program.
fn for_all(seeds: std::ops::Range<u64>) {
    let one = |s: u64| {
        let p = print_result(Gen::program(s));
        [(format!("seed {s}"), p.clone()), (format!("seed {s}, with stops"), with_stops(&p, &mut Rng(s)))]
    };
    seeds.step_by(200).for_each(|from| built_for_all(&(from..from + 200).flat_map(one).collect::<Vec<_>>()));
}

#[test]
fn random_programs_for_every_target() {
    for_all(0..200);
}

/// `VOW_SEEDS=from..to` in steps of 200 (manual).
#[test]
#[ignore]
fn chosen_seeds_for_every_target() {
    for_all(seeds());
}

#[cfg(debug_assertions)]
#[test]
fn programs_with_fewer_passes_do_the_same() {
    fewer_passes(&(0..300).map(|s| (format!("seed {s}"), print_result(Gen::program(s)))).collect::<Vec<_>>());
}

/// The compiler makes one mistake at one place of a random program ([`vow_backend::faults`]). Of the programs that
/// then do something else, the validator has to find 95 in 100; those that do the same anyway do not count.
/// `VOW_FAULTS=n`: that many of each kind (manual).
#[cfg(debug_assertions)]
#[test]
fn the_validator_finds_mistakes_of_the_compiler() {
    let most = std::env::var("VOW_FAULTS").map_or(12, |n| n.parse().expect("a number"));
    let cases: Vec<vow_backend::faults::Case> = parallel(&(0..400).collect::<Vec<u64>>(), |seed| {
        let program = print_result(Gen::program(*seed));
        let run = interp_session(&program, &[("main", vec![])], None).ok()?;
        Some(vow_backend::faults::Case { name: format!("seed {seed}"), program, checks: false, right: (run.output, run.exits[0].status()) })
    })
    .into_iter()
    .flatten()
    .collect();
    let run = |elf: &[u8]| run_elf_timeout(elf, std::time::Duration::from_secs(5));
    let count = vow_backend::faults::count(&vow_backend::faults::ALL, &cases, host(), most, &run);
    println!("{}{} of {} found", count.report, count.found, count.wrong);
    assert!(count.wrong >= 50, "too few faults change something: {}", count.wrong);
    assert!(100 * count.found >= 95 * count.wrong, "{}", count.report);
}
