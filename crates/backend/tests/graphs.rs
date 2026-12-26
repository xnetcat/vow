//! Differential testing on random control flow in loops, for the optimising Wasm emitter: it
//! has to turn any graph of blocks into structured code, keep values on the operand stack
//! across it, and leave and enter again the loops of functions that run once (`resume.rs`).
//!
//! Programs are made of loop functions (self tail calls) with 1 to 24 variables of every
//! type. A turn is a random tree of statements, joins, chains of comparisons with constants
//! and matches on a data type, whose leaves start the next turn or leave the loop. Some
//! variables hold the state of a small machine and are set to constants, which the optimiser
//! follows from one turn into the next. Loops count up, down, in steps or not at all, test
//! before or after a turn, and make up to a few thousand turns where that is affordable, so
//! that they are left and entered again. What they return has any type, from nothing to
//! several slots. They are called once from `main`, from the bodies of other loops, or from
//! exports, which a session calls several times over.
//!
//! In every turn there may be loads, stores, reads of the standard input into the memory and
//! writes out of it, prints and growth, at addresses that overlap, so that their order is
//! seen. Addresses are in range by construction; `addresses.rs` is about others.
//!
//! Every module runs under each JavaScript engine there is (see `engines`), so a module that
//! one of them accepts wrongly is noticed, too.

mod common;
use common::*;

/// The words that programs load and store.
const WORDS: i64 = 512;
/// Where floats are, as the bits of a NaN in the memory are not specified.
const FLOATS: i64 = 8192;
/// What a session may cost, in expressions evaluated.
const COST: u64 = 1_500_000;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Int,
    /// One of the constants `0..n`.
    State(i64),
    Float,
    Phase,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Ret {
    Int,
    Bool,
    Unit,
    Float,
    Phase,
    /// `(i64, f64, i64)`
    Triple,
}

/// How a loop comes to its end.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Step {
    /// Counts down to 0 by this.
    Down(i64),
    /// Counts up to the bound by this.
    Up(i64),
    /// Down by 1 or 2, depending on a value.
    Uneven,
    /// Halves.
    Half,
}

#[derive(Clone)]
struct Machine {
    id: FuncId,
    kinds: Vec<Kind>,
    step: Step,
    /// The bound, if it is a constant.
    bound: Option<i64>,
    /// The test is at the end of a turn.
    after: bool,
    ret: Ret,
    /// Of one turn, at most.
    cost: u64,
}

type Env = Vec<(Expr, Kind)>;

struct Gen {
    rng: Rng,
    floats: bool,
    phase: TypeId,
    triple: TypeId,
    machines: Vec<Machine>,
    /// The one being built, with its counter and bound.
    at: Option<(Machine, Expr, Expr)>,
    /// The result type of the function being built.
    ret: Ty,
    cost: u64,
}

type Last<'a> = &'a mut dyn FnMut(&mut Gen, &mut Fb, Env) -> Expr;

const SPECIAL: [f64; 10] = [0.0, -0.0, 1.0, -1.5, 0.1, 1e300, f64::MIN_POSITIVE, f64::INFINITY, f64::NEG_INFINITY, f64::NAN];

impl Gen {
    fn one<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.rng.below(of.len())]
    }

    fn constant(&mut self) -> i64 {
        match self.rng.below(10) {
            0 => self.rng.next() as i64,
            1 => self.one(&[i64::MIN, i64::MAX, 1 << 31, -(1 << 31), 1 << 32, u32::MAX as i64]),
            _ => self.rng.below(24) as i64 - 6,
        }
    }

    fn var(&mut self, env: &Env, want: impl Fn(Kind) -> bool) -> Option<Expr> {
        let found: Vec<&(Expr, Kind)> = env.iter().filter(|v| want(v.1)).collect();
        (!found.is_empty()).then(|| found[self.rng.below(found.len())].0.clone())
    }

    fn int_var(&mut self, env: &Env) -> Expr {
        match self.var(env, |k| matches!(k, Kind::Int | Kind::State(_))) {
            Some(v) => v,
            None => int(self.constant()),
        }
    }

    /// The address of a word, or of a byte in one.
    fn address(&mut self, env: &Env, byte: bool) -> Expr {
        let v = self.int_var(env);
        let last = (WORDS - 1) * 8;
        match self.rng.below(5) {
            // A counter times the size of an element.
            0 | 1 => {
                let base = self.rng.below(64) as i64 * 8;
                let index = prim(PrimOp::And, vec![v, int(self.one(&[7, 63, 127]))]);
                add(int(base), if byte { index } else { mul(index, int(8)) })
            }
            2 => prim(PrimOp::And, vec![v, int(if byte { last } else { last & !7 })]),
            3 => {
                let w = self.int_var(env);
                add(prim(PrimOp::And, vec![v, int(0x7f8)]), prim(PrimOp::And, vec![w, int(0x7f8)]))
            }
            _ => int(self.rng.below(WORDS as usize) as i64 * 8),
        }
    }

    fn float_address(&mut self, env: &Env) -> Expr {
        let v = self.int_var(env);
        add(int(FLOATS), prim(PrimOp::And, vec![v, int(0xf8)]))
    }

    fn value(&mut self, env: &Env, depth: u32) -> Expr {
        self.cost += 1;
        if depth == 0 {
            return if self.rng.chance(75) { self.int_var(env) } else { int(self.constant()) };
        }
        let d = depth - 1;
        match self.rng.below(15) {
            0..=2 => load64(self.address(env, false)),
            3 => load8(self.address(env, true)),
            4 | 5 => {
                let op = self.one(&[PrimOp::Add, PrimOp::Sub, PrimOp::Mul, PrimOp::Xor, PrimOp::Or, PrimOp::MulHigh]);
                prim(op, vec![self.value(env, d), self.value(env, d)])
            }
            6 => {
                let op = self.one(&[PrimOp::Shl, PrimOp::ShrU, PrimOp::ShrS]);
                prim(op, vec![self.value(env, d), int(self.rng.below(66) as i64)])
            }
            7 => rem(self.value(env, d), int(self.one(&[3, 7, 8, 10, -5, 1000]))),
            8 => {
                let divisor = prim(PrimOp::Or, vec![self.value(env, d), int(1)]);
                div(self.value(env, d), divisor)
            }
            9 => if_(self.cond(env, d), self.value(env, d), self.value(env, d), Ty::I64),
            10 if self.floats => bits(self.float(env, d)),
            11 if self.floats => prim(PrimOp::FToI64, vec![self.float(env, d)]),
            12 => prim(PrimOp::And, vec![self.value(env, d), int(self.one(&[1, 3, 7, 255, -8]))]),
            13 => prim(PrimOp::Ctz, vec![self.value(env, d)]),
            _ => add(self.value(env, d), int(self.constant())),
        }
    }

    fn float(&mut self, env: &Env, depth: u32) -> Expr {
        self.cost += 1;
        let v = self.var(env, |k| k == Kind::Float);
        if depth == 0 {
            return match v {
                Some(v) if self.rng.chance(75) => v,
                _ => float(self.one(&SPECIAL)),
            };
        }
        let d = depth - 1;
        match self.rng.below(10) {
            0 | 1 => prim(PrimOp::FLoad, vec![self.float_address(env)]),
            2..=4 => {
                let op = self.one(&[PrimOp::FAdd, PrimOp::FSub, PrimOp::FMul, PrimOp::FDiv, PrimOp::FMin, PrimOp::FMax]);
                prim(op, vec![self.float(env, d), self.float(env, d)])
            }
            5 => prim(
                self.one(&[PrimOp::FSqrt, PrimOp::FAbs, PrimOp::FNeg, PrimOp::FFloor, PrimOp::FNearest, PrimOp::FRound32]),
                vec![self.float(env, d)],
            ),
            6 => prim(PrimOp::FFromI64, vec![self.value(env, d)]),
            7 => if_(self.cond(env, d), self.float(env, d), self.float(env, d), Ty::F64),
            // Stays near where it is.
            _ => prim(PrimOp::FAdd, vec![prim(PrimOp::FMul, vec![self.float(env, 0), float(0.5)]), float(1.25)]),
        }
    }

    fn cond(&mut self, env: &Env, depth: u32) -> Expr {
        self.cost += 1;
        let c = match self.rng.below(8) {
            0..=2 if self.floats => {
                let op = self.one(&[PrimOp::FEq, PrimOp::FLt, PrimOp::FLe]);
                prim(op, vec![self.float(env, depth), self.float(env, depth)])
            }
            3 => eq(prim(PrimOp::And, vec![self.value(env, depth), int(self.one(&[1, 2, 6, 1 << 40]))]), int(0)),
            _ => {
                let op = self.one(&[PrimOp::Eq, PrimOp::Lt, PrimOp::Le]);
                let (a, b) = (self.value(env, depth), self.value(env, 0));
                prim(op, if self.rng.chance(50) { vec![a, b] } else { vec![b, a] })
            }
        };
        match self.rng.below(8) {
            0 if depth > 0 => if_(c, self.cond(env, 0), boolean(false), Ty::Bool),
            1 if depth > 0 => if_(c, boolean(true), self.cond(env, 0), Ty::Bool),
            2 | 3 => if_(c, boolean(false), boolean(true), Ty::Bool),
            _ => c,
        }
    }

    fn phase(&mut self, env: &Env) -> Expr {
        let c = self.rng.below(4) as u32;
        let args = match c {
            0 => vec![],
            1 => vec![self.value(env, 1)],
            2 => vec![self.float(env, 1), self.value(env, 0)],
            _ => vec![self.value(env, 0), self.value(env, 1)],
        };
        ctor(self.phase, c, args)
    }

    fn of(&mut self, env: &Env, kind: Kind, depth: u32) -> Expr {
        match kind {
            Kind::Int => self.value(env, depth),
            Kind::State(n) => int(self.rng.below(n as usize) as i64),
            Kind::Float => self.float(env, depth),
            Kind::Phase => self.phase(env),
        }
    }

    fn ty(&self, k: Kind) -> Ty {
        match k {
            Kind::Int | Kind::State(_) => Ty::I64,
            Kind::Float => Ty::F64,
            Kind::Phase => Ty::Data(self.phase),
        }
    }

    fn ret_ty(&self, r: Ret) -> Ty {
        match r {
            Ret::Int => Ty::I64,
            Ret::Bool => Ty::Bool,
            Ret::Unit => Ty::Unit,
            Ret::Float => Ty::F64,
            Ret::Phase => Ty::Data(self.phase),
            Ret::Triple => Ty::Data(self.triple),
        }
    }

    fn result(&mut self, env: &Env, r: Ret) -> Expr {
        match r {
            Ret::Int => self.value(env, 1),
            Ret::Bool => self.cond(env, 0),
            Ret::Unit => Expr::Unit,
            Ret::Float => self.float(env, 1),
            Ret::Phase => self.phase(env),
            Ret::Triple => ctor(self.triple, 0, vec![self.value(env, 1), self.float(env, 0), self.value(env, 0)]),
        }
    }

    /// `last` with `r`, the result of a call, in its environment.
    fn with_result(&mut self, fb: &mut Fb, env: Env, r: Ret, call: Expr, last: Last) -> Expr {
        let mut env = env;
        match r {
            Ret::Int => fb.let_(Ty::I64, call, |fb, v| {
                env.push((v, Kind::Int));
                last(self, fb, env)
            }),
            Ret::Bool => {
                let n = if_(call, int(5), int(1 << 33), Ty::I64);
                fb.let_(Ty::I64, n, |fb, v| {
                    env.push((v, Kind::Int));
                    last(self, fb, env)
                })
            }
            Ret::Unit => {
                let then = last(self, fb, env);
                fb.seq(call, then)
            }
            Ret::Float => fb.let_(Ty::F64, call, |fb, v| {
                env.push((v, Kind::Float));
                last(self, fb, env)
            }),
            Ret::Phase => fb.let_(Ty::Data(self.phase), call, |fb, v| {
                env.push((v, Kind::Phase));
                last(self, fb, env)
            }),
            Ret::Triple => {
                let ty = self.triple;
                // In tail position, so the arm has the type of the function.
                let result = self.ret;
                fb.match_(call, ty, result, |fb, _, slots| {
                    let mut env = env.clone();
                    env.extend(slots.into_iter().zip([Kind::Int, Kind::Float, Kind::Int]));
                    last(self, fb, env)
                })
            }
        }
    }

    /// A call of a loop that makes at most `turns` turns.
    fn call(&mut self, env: &Env, m: &Machine, turns: i64) -> Expr {
        self.cost += (turns.max(1) as u64 + 1) * m.cost;
        let (n, bound) = match m.step {
            Step::Down(by) => (int(turns * by), int(0)),
            Step::Uneven => (int(turns), int(0)),
            Step::Half => (int(1 << turns.clamp(0, 40)), int(0)),
            Step::Up(by) => match m.bound {
                Some(b) => (int(b - turns * by), int(0)),
                None => {
                    let from = self.one(&[0, 0, 1, -8]);
                    (int(from), int(from + turns * by))
                }
            },
        };
        let mut args = vec![n, bound];
        for k in &m.kinds {
            let v = self.var(env, |x| x == *k);
            args.push(match v {
                Some(v) if self.rng.chance(60) => v,
                _ => self.of(env, *k, 1),
            });
        }
        call(m.id, args)
    }

    /// Something that is seen, for a turn in which `n` has some value; else nothing.
    fn sometimes(&mut self, env: &Env, e: Expr) -> Expr {
        let v = self.int_var(env);
        let c = eq(prim(PrimOp::And, vec![v, int(self.one(&[15, 127, 255]))]), int(self.rng.below(16) as i64));
        if_(c, e, Expr::Unit, Ty::Unit)
    }

    /// What `effect` returns, or that together with a word it may write, loaded before and
    /// behind it in the same straight code: neither load may swap with it.
    fn around(&mut self, at: &Expr, effect: Expr) -> Expr {
        if self.rng.chance(40) {
            return effect;
        }
        add(mul(load64(at.clone()), int(3)), add(effect, load64(at.clone())))
    }

    fn effect(&mut self, fb: &mut Fb, env: &Env) -> Expr {
        self.cost += 6;
        match self.rng.below(12) {
            0..=2 => store64(self.address(env, false), self.value(env, 1)),
            3 => {
                let at = self.address(env, false);
                let stored = fb.seq(store64(at.clone(), self.value(env, 1)), int(5));
                store64(self.address(env, false), self.around(&at, stored))
            }
            4 | 5 => store8(self.address(env, true), self.value(env, 1)),
            6 if self.floats => prim(PrimOp::FStore, vec![self.float_address(env), self.float(env, 1)]),
            7 => {
                let write = sys(SysOp::Write, vec![int(1), self.address(env, false), int(1 + self.rng.below(8) as i64)]);
                let then = store64(self.address(env, false), write);
                self.sometimes(env, then)
            }
            8 => {
                let at = self.address(env, false);
                let read = sys(SysOp::Read, vec![int(0), at.clone(), int(1 + self.rng.below(8) as i64)]);
                let then = store64(self.address(env, false), self.around(&at, read));
                self.sometimes(env, then)
            }
            9 => {
                let p = print(self.value(env, 0));
                self.sometimes(env, p)
            }
            10 => {
                let grown = if self.rng.chance(20) { mem_grow(int(self.one(&[8, 70_000]))) } else { mem_size() };
                let then = store64(self.address(env, false), grown);
                self.sometimes(env, then)
            }
            _ => print_bytes_sometimes(self, env),
        }
    }

    /// `n` statements, then what `last` makes with all that is known behind them.
    fn statements(&mut self, fb: &mut Fb, mut env: Env, n: usize, last: Last) -> Expr {
        if n == 0 {
            return last(self, fb, env);
        }
        match self.rng.below(12) {
            0..=2 => {
                let v = self.value(&env, 2);
                fb.let_(Ty::I64, v, |fb, v| {
                    env.push((v, Kind::Int));
                    self.statements(fb, env, n - 1, last)
                })
            }
            3 if self.floats => {
                let v = self.float(&env, 2);
                fb.let_(Ty::F64, v, |fb, v| {
                    env.push((v, Kind::Float));
                    self.statements(fb, env, n - 1, last)
                })
            }
            4 => {
                // Paths that meet again, one of them with an effect.
                let kind = if self.floats && self.rng.chance(40) { Kind::Float } else { Kind::Int };
                let ty = self.ty(kind);
                let c = self.cond(&env, 1);
                let (e, a, b) = (self.effect(fb, &env), self.of(&env, kind, 1), self.of(&env, kind, 1));
                let a = fb.seq(e, a);
                let v = if self.rng.chance(50) { if_(c, a, b, ty) } else { if_(c, b, a, ty) };
                fb.let_(ty, v, |fb, v| {
                    env.push((v, kind));
                    self.statements(fb, env, n - 1, last)
                })
            }
            5 if !self.machines.is_empty() => {
                let m = self.machines[self.rng.below(self.machines.len())].clone();
                let turns = self.one(&[0, 1, 1, 2, 3, 3, 17]);
                if m.cost > 2_000 {
                    return self.statements(fb, env, n - 1, last);
                }
                let call = self.call(&env, &m, turns);
                self.with_result(fb, env, m.ret, call, &mut |g, fb, env| g.statements(fb, env, n - 1, last))
            }
            6 => {
                let p = self.phase(&env);
                fb.let_(Ty::Data(self.phase), p, |fb, v| {
                    env.push((v, Kind::Phase));
                    self.statements(fb, env, n - 1, last)
                })
            }
            _ => {
                let e = self.effect(fb, &env);
                let then = self.statements(fb, env, n - 1, last);
                fb.seq(e, then)
            }
        }
    }

    /// The next turn, or the result where the counter has reached its end.
    fn next(&mut self, env: &Env) -> Expr {
        let (m, n, bound) = self.at.clone().expect("in a loop");
        let to = match m.step {
            Step::Down(by) => sub(n, int(by)),
            Step::Up(by) => add(n, int(by)),
            Step::Uneven => {
                let v = self.int_var(env);
                sub(n, add(int(1), prim(PrimOp::And, vec![v, int(1)])))
            }
            Step::Half => prim(PrimOp::ShrS, vec![n, int(1)]),
        };
        let more = self.goes_on(&m, to.clone(), bound.clone());
        let mut args = vec![to, bound];
        for (k, kind) in m.kinds.iter().enumerate() {
            let same = Expr::Local(LocalId(k as u32 + 2));
            args.push(match self.rng.below(10) {
                0..=3 => same,
                4 | 5 => self.var(env, |x| x == *kind).unwrap_or(same),
                _ => self.of(env, *kind, 1),
            });
        }
        let again = call(m.id, args);
        if m.after {
            let r = self.result(env, m.ret);
            if_(more, again, r, self.ret_ty(m.ret))
        } else {
            again
        }
    }

    fn goes_on(&mut self, m: &Machine, n: Expr, bound: Expr) -> Expr {
        match m.step {
            Step::Up(_) => lt(n, m.bound.map_or(bound, int)),
            _ => lt(int(0), n),
        }
    }

    /// The rest of a turn: branches, and at their ends the next turn or the result.
    fn tail(&mut self, fb: &mut Fb, env: Env, depth: u32) -> Expr {
        let ret = self.at.as_ref().expect("in a loop").0.ret;
        let ty = self.ret_ty(ret);
        if depth == 0 {
            let next = self.next(&env);
            if self.rng.chance(20) {
                // Out of the middle of the loop.
                let v = self.int_var(&env);
                let mask = self.one(&[7, 255, 1023, 2047]);
                let c = eq(prim(PrimOp::And, vec![v, int(mask)]), int(self.rng.below(mask as usize) as i64));
                let r = self.result(&env, ret);
                return if self.rng.chance(50) {
                    if_(c, r, next, ty)
                } else {
                    if_(prim(PrimOp::Eq, vec![if_(c, int(1), int(0), Ty::I64), int(0)]), next, r, ty)
                };
            }
            return next;
        }
        let n = self.rng.below(3);
        self.statements(fb, env, n, &mut |g, fb, env| match g.rng.below(6) {
            0 | 1 => {
                let c = g.cond(&env, 1);
                let (a, b) = (g.tail(fb, env.clone(), depth - 1), g.tail(fb, env.clone(), depth - 1));
                if_(c, a, b, ty)
            }
            // A chain of comparisons with constants: a jump table, or the state of a machine.
            2 | 3 => {
                let state = g.var(&env, |k| matches!(k, Kind::State(_)));
                let v = match state {
                    Some(v) if g.rng.chance(80) => v,
                    _ => {
                        let v = g.value(&env, 1);
                        prim(PrimOp::And, vec![v, int(7)])
                    }
                };
                let arms = 2 + g.rng.below(6) as i64;
                let first = g.rng.below(3) as i64;
                let mut chain = g.tail(fb, env.clone(), 0);
                for k in 0..arms {
                    let d = if g.rng.chance(25) { depth - 1 } else { 0 };
                    let n = g.rng.below(2);
                    let arm = g.statements(fb, env.clone(), n, &mut |g, fb, env| g.tail(fb, env, d));
                    let c = eq(v.clone(), int(first + if g.rng.chance(90) { k } else { 3 * k }));
                    chain = if_(c, arm, chain, ty);
                }
                chain
            }
            _ => {
                let p = match g.var(&env, |k| k == Kind::Phase) {
                    Some(p) => p,
                    None => g.phase(&env),
                };
                let phase = g.phase;
                fb.match_(p, phase, ty, |fb, c, slots| {
                    let mut env = env.clone();
                    let kinds: &[Kind] = match c {
                        0 => &[],
                        1 => &[Kind::Int],
                        2 => &[Kind::Float, Kind::Int],
                        _ => &[Kind::Int, Kind::Int],
                    };
                    env.extend(slots.into_iter().zip(kinds.iter().copied()));
                    let d = if g.rng.chance(40) { depth - 1 } else { 0 };
                    let n = g.rng.below(2);
                    g.statements(fb, env, n, &mut |g, fb, env| g.tail(fb, env, d))
                })
            }
        })
    }

    fn machine(&mut self, pb: &mut ProgramBuilder) -> Machine {
        let count = if self.rng.chance(15) { 10 + self.rng.below(15) } else { 1 + self.rng.below(6) };
        let floats = self.floats;
        let kinds: Vec<Kind> = (0..count)
            .map(|_| match self.rng.below(10) {
                0..=2 if floats => Kind::Float,
                3 | 4 => Kind::State(2 + self.rng.below(5) as i64),
                5 => Kind::Phase,
                _ => Kind::Int,
            })
            .collect();
        let step = match self.rng.below(8) {
            0..=2 => Step::Down(self.one(&[1, 1, 3, 8])),
            3..=5 => Step::Up(self.one(&[1, 1, 2, 8, 24])),
            6 => Step::Uneven,
            _ => Step::Half,
        };
        let bound = (matches!(step, Step::Up(_)) && self.rng.chance(40)).then(|| self.one(&[1000, 1024, 1025, 6000, 1 << 40]));
        let ret = self.one(&[Ret::Int, Ret::Int, Ret::Bool, Ret::Unit, Ret::Float, Ret::Phase, Ret::Triple, Ret::Triple]);
        let mut params = vec![Ty::I64, Ty::I64];
        params.extend(kinds.iter().map(|k| self.ty(*k)));
        let ty = self.ret_ty(ret);
        let id = pb.declare(&format!("loop{}", self.machines.len()), &params, ty);
        let mut m = Machine { id, kinds, step, bound, after: self.rng.chance(35), ret, cost: 0 };
        self.cost = 10;
        self.ret = ty;
        pb.define(id, |fb, ps| {
            self.at = Some((m.clone(), ps[0].clone(), ps[1].clone()));
            let mut env: Env = ps[2..].iter().cloned().zip(m.kinds.iter().copied()).collect();
            env.push((ps[0].clone(), Kind::Int));
            let depth = 1 + self.rng.below(2) as u32;
            let n = self.rng.below(4);
            let inside = env.clone();
            let turn = self.statements(fb, inside, n, &mut |g, fb, env| g.tail(fb, env, depth));
            if m.after {
                return turn;
            }
            let more = self.goes_on(&m, ps[0].clone(), ps[1].clone());
            let end = self.result(&env, m.ret);
            if self.rng.chance(50) {
                if_(more, turn, end, ty)
            } else {
                if_(if_(more, boolean(false), boolean(true), Ty::Bool), end, turn, ty)
            }
        });
        self.at = None;
        m.cost = self.cost;
        m
    }

    /// Shows all there is to see of the last thing in `env`.
    fn show(&mut self, fb: &mut Fb, env: &Env, r: Ret) -> Expr {
        let phase = self.phase;
        match (r, env.last().expect("a result").clone()) {
            (Ret::Unit, _) => Expr::Unit,
            (Ret::Triple, (c, _)) => {
                let (a, b) = (env[env.len() - 3].0.clone(), env[env.len() - 2].0.clone());
                let rest = fb.seq(print(bits(b)), print(c));
                fb.seq(print(a), rest)
            }
            (_, (v, Kind::Phase)) => fb.match_(v, phase, Ty::Unit, |fb, c, slots| match c {
                0 => print(int(-1)),
                1 => print(slots[0].clone()),
                2 => fb.seq(print(bits(slots[0].clone())), print(slots[1].clone())),
                _ => fb.seq(print(slots[0].clone()), print(slots[1].clone())),
            }),
            (_, (v, Kind::Float)) => print(bits(v)),
            (_, (v, _)) => print(v),
        }
    }

    /// How often a loop turns that nothing but the budget restricts.
    fn turns(&mut self, m: &Machine) -> i64 {
        let most = ((COST / 4) / m.cost.max(1)) as i64;
        let turns = self.one(&[0, 1, 2, 3, 7, 50, 300, 1023, 1024, 1025, 2048, 2049, 3000, 5200, 9000, 25_000]);
        if m.step == Step::Half {
            turns % 40
        } else {
            turns.min(most)
        }
    }

    /// Straight code that is too long to be put into its caller.
    fn padding(&mut self, fb: &mut Fb, mut env: Env, n: usize, last: Last) -> Expr {
        if n == 0 {
            return last(self, fb, env);
        }
        let x = self.int_var(&env);
        let mut v = x.clone();
        for _ in 0..5 {
            let k = self.rng.next() as i64 | 1;
            v = mul(prim(PrimOp::Xor, vec![v.clone(), prim(PrimOp::ShrU, vec![v, int(7)])]), int(k));
            if self.rng.chance(90) {
                break;
            }
        }
        let v = prim(PrimOp::Xor, vec![v, load64(self.address(&env, false))]);
        fb.let_(Ty::I64, v, |fb, v| {
            let store = store64(self.address(&env, false), v.clone());
            if env.len() > 12 {
                env.remove(4);
            }
            env.push((v, Kind::Int));
            let then = self.padding(fb, env, n - 1, last);
            fb.seq(store, then)
        })
    }
}

fn print_bytes_sometimes(g: &mut Gen, env: &Env) -> Expr {
    let e = print_bytes(g.address(env, false), int(g.rng.below(9) as i64));
    g.sometimes(env, e)
}

const EXPORTS: [&str; 4] = ["e0", "e1", "e2", "e3"];

/// A program and the calls to make.
fn program(seed: u64) -> (Program, Vec<Call>) {
    let mut pb = ProgramBuilder::new();
    let phase = pb.data("Phase", &[("Idle", &[]), ("Run", &[Ty::I64]), ("Mix", &[Ty::F64, Ty::I64]), ("Done", &[Ty::I64, Ty::I64])]);
    let triple = pb.data("Triple", &[("Triple", &[Ty::I64, Ty::F64, Ty::I64])]);
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9) ^ 0x6_7A5F);
    let floats = rng.chance(60);
    let mut g = Gen { rng, floats, phase, triple, machines: Vec::new(), at: None, ret: Ty::I64, cost: 0 };
    for _ in 0..1 + g.rng.below(4) {
        let m = g.machine(&mut pb);
        g.machines.push(m);
    }
    // Who calls the loops from outside: `main`, an export, or a long function that `main` calls.
    let mut in_main = Vec::new();
    let mut calls: Vec<Call> = Vec::new();
    let mut long = Vec::new();
    let mut session = 0;
    let machines = g.machines.clone();
    for m in machines.iter().rev() {
        let kinds = m.kinds.iter().all(|k| matches!(k, Kind::Int | Kind::State(_)));
        match g.rng.below(10) {
            // The loop itself is what is exported.
            0 | 1 if kinds && matches!(m.ret, Ret::Int | Ret::Unit | Ret::Bool) && calls.len() < 8 => {
                let name = EXPORTS[pb.exports.len()];
                pb.export(name, m.id);
                for _ in 0..1 + g.rng.below(3) {
                    g.cost = 0;
                    let turns = g.turns(m) / 2;
                    let Expr::Call { args, .. } = g.call(&vec![], m, turns) else { unreachable!() };
                    let args = args.iter().map(|a| if let Expr::Int(n) = a { *n } else { g.rng.below(6) as i64 }).collect();
                    calls.push((name, args));
                    session += g.cost;
                }
            }
            2 | 3 => {
                let name = EXPORTS[pb.exports.len()];
                let ret = if g.rng.chance(70) { Ty::I64 } else { Ty::Unit };
                let turns = [g.turns(m), g.turns(m) / 3];
                g.cost = 0;
                g.ret = ret;
                let f = pb.func(name, &[Ty::I64, Ty::I64, Ty::I64], ret, |fb, ps| {
                    let env: Env = ps.iter().map(|p| (p.clone(), Kind::Int)).collect();
                    let a = g.call(&env, m, 1);
                    let Expr::Call { func, mut args } = a else { unreachable!() };
                    // The turns come from outside.
                    let from = match m.step {
                        Step::Up(by) if m.bound.is_some() => sub(int(m.bound.unwrap()), mul(ps[0].clone(), int(by))),
                        Step::Up(by) => {
                            args[1] = mul(ps[0].clone(), int(by));
                            int(0)
                        }
                        Step::Half => prim(PrimOp::Shl, vec![int(1), ps[0].clone()]),
                        Step::Down(by) => mul(ps[0].clone(), int(by)),
                        Step::Uneven => ps[0].clone(),
                    };
                    args[0] = from;
                    g.with_result(fb, env, m.ret, Expr::Call { func, args }, &mut |g, fb, env| {
                        let show = g.show(fb, &env, m.ret);
                        let end = if ret == Ty::Unit {
                            Expr::Unit
                        } else {
                            // The parameters are needed behind the loop, too.
                            add(ps[1].clone(), g.value(&env, 0))
                        };
                        fb.seq(show, end)
                    })
                });
                pb.export(name, f);
                for t in &turns[..1 + g.rng.below(2)] {
                    calls.push((name, vec![*t, g.constant(), g.constant()]));
                    session += (*t as u64 + 2) * m.cost;
                }
            }
            4 if long.is_empty() => {
                let turns = g.turns(m);
                g.cost = 0;
                let ty = g.ret_ty(m.ret);
                g.ret = ty;
                let f = pb.func("long", &[Ty::I64, Ty::I64], ty, |fb, ps| {
                    let env: Env = ps.iter().map(|p| (p.clone(), Kind::Int)).collect();
                    g.padding(fb, env, 330, &mut |g, fb, env| {
                        let call = g.call(&env, m, turns);
                        // The parameters are needed behind the loop, too.
                        fb.let_(ty, call, |fb, v| fb.seq(print(sub(ps[0].clone(), ps[1].clone())), v))
                    })
                });
                session += g.cost + 10_000;
                long.push((f, m.ret));
            }
            _ => in_main.push(m.clone()),
        }
    }
    // The memory at the end, as a number.
    let sum = pb.declare("sum", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(sum, |_, ps| {
        let (at, h) = (ps[0].clone(), ps[1].clone());
        let next = call(sum, vec![sub(at.clone(), int(8)), add(mul(h.clone(), int(31)), load64(at.clone()))]);
        if_(lt(at, int(0)), h, next, Ty::I64)
    });
    g.cost = 0;
    g.ret = Ty::I64;
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let size = mem_size();
        fb.let_(Ty::I64, size, |fb, size| {
            let hidden = if_(lt(size.clone(), int(1)), size.clone(), int(3), Ty::I64);
            fb.let_(Ty::I64, hidden, |fb, hidden| {
                let fill = fill64(int(0), int(WORDS), int(0x0123_4567_89ab_cdef));
                let env: Env = vec![(hidden, Kind::Int), (size, Kind::Int)];
                let body = g.statements(fb, env, 4, &mut |g, fb, env| calls_in_main(g, fb, env, &in_main, &long, sum));
                fb.seq(fill, body)
            })
        })
    });
    session += g.cost;
    let mut all = vec![("main", vec![])];
    for c in calls {
        let at = g.rng.below(all.len() + 1);
        all.insert(at, c);
    }
    if g.rng.chance(30) && 2 * session < COST {
        all.push(("main", vec![]));
    }
    (pb.finish(main), all)
}

fn calls_in_main(g: &mut Gen, fb: &mut Fb, env: Env, left: &[Machine], long: &[(FuncId, Ret)], sum: FuncId) -> Expr {
    if let Some(((f, ret), rest)) = long.split_first() {
        let v = call(*f, vec![g.value(&env, 1), g.value(&env, 0)]);
        return g.with_result(fb, env, *ret, v, &mut |g, fb, env| {
            let show = g.show(fb, &env, *ret);
            let then = calls_in_main(g, fb, env, left, rest, sum);
            fb.seq(show, then)
        });
    }
    let Some((m, rest)) = left.split_first() else {
        return call(sum, vec![int((WORDS - 1) * 8), int(0)]);
    };
    let turns = g.turns(m);
    let c = g.call(&env, m, turns);
    g.with_result(fb, env, m.ret, c, &mut |g, fb, env| {
        let show = g.show(fb, &env, m.ret);
        let then = calls_in_main(g, fb, env, rest, long, sum);
        fb.seq(show, then)
    })
}

/// Checks the programs of these seeds: those that end within the interpreter's fuel, which
/// are nearly all.
fn check(seeds: std::ops::Range<u64>) {
    let all: Vec<u64> = seeds.collect();
    let runs = parallel(&all, |seed| {
        let (p, calls) = program(*seed);
        vow_backend::validate(&p).unwrap_or_else(|e| panic!("seed {}: {}", seed, e));
        match interp_session(&p, &calls, None) {
            Err(e) if e.message == "out of fuel" => None,
            other => {
                let want = other.unwrap_or_else(|e| panic!("seed {}: interpret: {}", seed, e));
                let optimized = |checks| vow_backend::optimized_wasm(&p, checks).unwrap_or_else(|e| panic!("seed {}: {}", seed, e));
                let plain = emit_wasm_with(&p, false).unwrap_or_else(|e| panic!("seed {}: {}", seed, e));
                let options = Options { stoppable: true, small: seed % 2 == 0, ..Options::default() };
                let counting = vow_backend::optimized_wasm_with(&p, &options).unwrap_or_else(|e| panic!("seed {}: {}", seed, e));
                Some((*seed, calls, want, [optimized(true), optimized(false), counting, plain]))
            }
        }
    });
    let runs: Vec<_> = runs.into_iter().flatten().collect();
    assert!(all.len() - runs.len() <= all.len() / 10, "{} of {} programs run out of fuel", all.len() - runs.len(), all.len());
    for engine in engines() {
        let jobs: Vec<(Vec<u8>, Vec<Call>)> =
            runs.iter().flat_map(|(_, calls, _, modules)| modules.iter().map(|m| (m.clone(), calls.clone()))).collect();
        let mut got = run_wasm_sessions_in(engine, &jobs).into_iter();
        for (seed, calls, want, _) in &runs {
            for how in ["with tests of addresses", "without", "counting", "plain"] {
                let r = got.next().expect("a run for each module");
                let (_, session) = r.unwrap_or_else(|e| panic!("seed {} {} under {}: {}", seed, how, engine, e));
                assert!(
                    session == *want,
                    "seed {} {} under {}: {:?}\n got {:?}\nwant {:?}",
                    seed,
                    how,
                    engine,
                    calls,
                    show(&session),
                    show(want)
                );
            }
        }
    }
    eprintln!("{} programs, {} left out", runs.len(), all.len() - runs.len());
}

fn show(s: &Session) -> (String, &Vec<Exit>) {
    (String::from_utf8_lossy(&s.output).chars().take(2000).collect(), &s.exits)
}

const BATCH: u64 = 60;

fn batch(n: u64) {
    check(n * BATCH..(n + 1) * BATCH);
}

#[test]
fn random_graphs_0() {
    batch(0);
}
#[test]
fn random_graphs_1() {
    batch(1);
}
#[test]
fn random_graphs_2() {
    batch(2);
}
#[test]
fn random_graphs_3() {
    batch(3);
}

/// `VOW_SEEDS=1000..5000 cargo test --release -p vow-backend --test graphs chosen -- --ignored`
/// checks these seeds.
#[test]
#[ignore]
fn chosen_graph_seeds() {
    let seeds = seeds();
    let mut at = seeds.start;
    while at < seeds.end {
        let to = (at + 200).min(seeds.end);
        check(at..to);
        at = to;
    }
}
