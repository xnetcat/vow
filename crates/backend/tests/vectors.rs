//! Loops in vector instructions (`vector.rs`): whatever they do, the interpreter, which runs one
//! turn after another, must have done the same.
//!
//! Programs are random loops of the shapes that qualify, and of shapes that almost do: arrays
//! that overlap by any number of bytes, an effect or a second exit in the middle, a program that
//! ends in some turn, recurrences, counts from 0 to 70, counters that wrap round, arrays that
//! start anywhere or end with the memory, NaN, infinities and both zeros. The memory starts
//! with random contents, and all of it that can change is printed at the end.
//!
//! Every program runs natively with AVX2, with AVX2 there but not used (as on a processor
//! without), and compiled for SSE2 only; and in WebAssembly under every engine on this machine.

mod common;
use common::vectors::*;
use common::*;

/// The parts of the memory that hold integers, binary64 and binary32 numbers: which bits a NaN
/// has in memory is not specified, so floats are only read as what they were written as.
const REGIONS: [(i64, i64); 4] = [(256, 4352), (8192, 12288), (16384, 20480), (INITIAL_MEMORY - 1024, INITIAL_MEMORY)];

/// Three numbers among the integers that may be the limit of a loop.
const LIMIT: i64 = 2000;

/// Arguments of calls.
const ARGS: i64 = 24576;

fn region(e: Elem) -> usize {
    match e {
        Elem::F64 => 1,
        Elem::F32 => 2,
        _ => 0,
    }
}

/// `base + scale * index + shift`, where `base` is parameter `param` of the loop.
#[derive(Clone, Debug)]
struct Stream {
    elem: Elem,
    param: usize,
    scale: i64,
    shift: i64,
}

const INTS: [i64; 22] = [0, 1, 2, 3, 5, 7, 10, 16, 48, 100, 127, 128, 255, 256, 1000, 65535, 65536, 1 << 31, -1, -2, -128, i64::MIN];
const FLOATS: [f64; 18] = [
    0.0,
    -0.0,
    1.0,
    -1.5,
    0.1,
    3.0e10,
    -7.25,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
    f64::MAX,
    f64::MIN_POSITIVE,
    5.0e-324,
    1.0e-40,
    // The least and the largest number of binary32, one that lies in the middle of two, and
    // one a little above.
    1.401_298_464_324_817e-45,
    3.402_823_466_385_288_6e38,
    1.000_000_059_604_644_8,
    1.000_000_059_604_645,
];

struct Gen {
    rng: Rng,
    locals: Vec<Ty>,
    streams: Vec<Stream>,
    /// The counter, and it less its first value.
    index: Expr,
    turn: Expr,
    /// Values that do not change: integers and floats.
    invariant: [Vec<Expr>; 2],
    /// What was read or computed so far.
    known: [Vec<Expr>; 2],
    /// Most floats are rounded to binary32.
    single: bool,
    /// Sums that stay finite and are rounded here and there: one that is no number would hide what comes behind it.
    tame: bool,
    kind: Kind,
}

/// What the loops of a test have more of than others.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Any,
    /// Floats that go into a variable in the order of the turns, and much else in a turn.
    Sums,
    /// Quotients and remainders by constants, by what stays the same in a loop, and by what is read.
    Quotients,
    /// Shifts by numbers that are no constants.
    Shifts,
}

fn local(k: usize) -> Expr {
    Expr::Local(LocalId(k as u32))
}

impl Gen {
    fn pick<T: Clone>(&mut self, from: &[T]) -> T {
        from[self.rng.below(from.len())].clone()
    }

    fn fresh(&mut self, ty: Ty) -> LocalId {
        self.locals.push(ty);
        LocalId(self.locals.len() as u32 - 1)
    }

    fn address(&mut self, s: &Stream) -> Expr {
        let i = if s.scale == 1 { self.turn.clone() } else { mul(self.turn.clone(), int(s.scale)) };
        let at = add(local(s.param), i);
        if s.shift == 0 {
            at
        } else {
            add(at, int(s.shift))
        }
    }

    fn read(&mut self, float: bool) -> Option<Expr> {
        let of: Vec<Stream> = self.streams.iter().filter(|s| s.elem.float() == float).cloned().collect();
        if of.is_empty() {
            return None;
        }
        let s = self.pick(&of);
        let at = self.address(&s);
        Some(prim(s.elem.load(), vec![at]))
    }

    fn int(&mut self, depth: u32) -> Expr {
        if depth > 0 && self.kind == Kind::Quotients && self.rng.chance(45) {
            return self.quotient(depth - 1);
        }
        if depth > 0 && self.kind == Kind::Shifts && self.rng.chance(45) {
            let x = self.small(depth - 1);
            let by = if self.rng.chance(50) {
                let v = self.invariant[0].clone();
                self.pick(&v)
            } else {
                self.small(0)
            };
            let by = if self.rng.chance(40) { prim(PrimOp::And, vec![by, int(self.pick(&[7, 15, 31, 63]))]) } else { by };
            return prim(self.pick(&[PrimOp::Shl, PrimOp::ShrU, PrimOp::ShrS]), vec![x, by]);
        }
        if depth == 0 || self.rng.chance(15) {
            return match self.rng.below(10) {
                0 => self.index.clone(),
                1 => self.turn.clone(),
                2 => int(self.pick(&INTS)),
                3 => {
                    let v = self.invariant[0].clone();
                    self.pick(&v)
                }
                4 | 5 if !self.known[0].is_empty() => {
                    let v = self.known[0].clone();
                    self.pick(&v)
                }
                _ => self.read(false).unwrap_or(int(3)),
            };
        }
        let d = depth - 1;
        match self.rng.below(22) {
            0..=3 => add(self.int(d), self.int(d)),
            4 | 5 => sub(self.int(d), self.int(d)),
            6 | 7 => {
                let b = if self.rng.chance(50) { int(self.pick(&INTS)) } else { self.int(d) };
                mul(self.int(d), b)
            }
            8 | 9 => prim(PrimOp::And, vec![self.int(d), int(self.pick(&[1, 15, 255, 65535, 0xFFFF_FFFF, 0x7FFF_FFFF, -16]))]),
            10 => prim(self.pick(&[PrimOp::And, PrimOp::Or, PrimOp::Xor]), vec![self.int(d), self.int(d)]),
            11 | 12 => {
                let op = self.pick(&[PrimOp::Shl, PrimOp::ShrU, PrimOp::ShrS]);
                let by = self.pick(&[0, 1, 3, 7, 8, 15, 16, 31, 32, 47, 63]);
                prim(op, vec![self.int(d), int(by)])
            }
            13 | 14 => {
                // Mostly of numbers that are not negative.
                let mask = self.pick(&[255, 1023, 65535, 0xFFFF_FFFF, i64::MAX, -1]);
                let x = prim(PrimOp::And, vec![self.int(d), int(mask)]);
                let by = int(self.pick(&[1, 2, 3, 7, 10, 16, 255, 641, 1009, 65537, -3]));
                if self.rng.chance(50) {
                    div(x, by)
                } else {
                    rem(x, by)
                }
            }
            15 if d > 0 => prim(PrimOp::FToBits, vec![self.float(d)]),
            16 => {
                // The narrow numbers of a picture or a sum of 16 or 32 bits.
                let by = self.pick(&[32, 48, 56]);
                prim(PrimOp::ShrS, vec![prim(PrimOp::Shl, vec![self.int(d), int(by)]), int(by)])
            }
            _ => {
                let c = self.condition(d);
                if self.rng.chance(40) {
                    // A minimum or a maximum.
                    let (a, b) = (self.int(d.min(1)), self.int(d.min(1)));
                    let c = if self.rng.chance(50) { lt(a.clone(), b.clone()) } else { le(b.clone(), a.clone()) };
                    return if_(c, a, b, Ty::I64);
                }
                if_(c, self.int(d), self.int(d), Ty::I64)
            }
        }
    }

    fn float(&mut self, depth: u32) -> Expr {
        let x = self.float64(depth);
        if self.single && self.rng.chance(80) {
            prim(PrimOp::FRound32, vec![x])
        } else {
            x
        }
    }

    fn float64(&mut self, depth: u32) -> Expr {
        if depth == 0 || self.rng.chance(15) {
            return match self.rng.below(8) {
                0 => float(self.pick(&FLOATS)),
                1 | 2 => {
                    let v = self.invariant[1].clone();
                    self.pick(&v)
                }
                3 if !self.known[1].is_empty() => {
                    let v = self.known[1].clone();
                    self.pick(&v)
                }
                _ => self.read(true).unwrap_or(float(2.5)),
            };
        }
        let d = depth - 1;
        match self.rng.below(12) {
            0..=5 => {
                let op = self.pick(&[
                    PrimOp::FAdd,
                    PrimOp::FSub,
                    PrimOp::FMul,
                    PrimOp::FAdd,
                    PrimOp::FMul,
                    PrimOp::FDiv,
                    PrimOp::FMin,
                    PrimOp::FMax,
                ]);
                prim(op, vec![self.float(d), self.float(d)])
            }
            6 | 7 => {
                let op = self.pick(&[
                    PrimOp::FAbs,
                    PrimOp::FNeg,
                    PrimOp::FSqrt,
                    PrimOp::FFloor,
                    PrimOp::FCeil,
                    PrimOp::FTrunc,
                    PrimOp::FNearest,
                    PrimOp::FRound32,
                ]);
                prim(op, vec![self.float(d)])
            }
            8 => {
                let mask = self.pick(&[255, 65535, 0x7FFF_FFFF, 0xFFFF_FFFF, -1]);
                prim(PrimOp::FFromI64, vec![prim(PrimOp::And, vec![self.int(d), int(mask)])])
            }
            _ => {
                let c = self.condition(d);
                if_(c, self.float(d), self.float(d), Ty::F64)
            }
        }
    }

    /// A number that is mostly small, of any sign, and now and then any number.
    fn small(&mut self, depth: u32) -> Expr {
        let x = self.int(depth);
        match self.rng.below(8) {
            0 => x,
            1 | 2 => prim(PrimOp::ShrS, vec![x, int(self.pick(&[13, 14, 32, 40, 43, 48, 56]))]),
            3 => sub(prim(PrimOp::And, vec![x, int(0xFFFF_FFFF)]), int(1 << 31)),
            4 => rem(x, int(self.pick(&[1000, 65536, 1 << 31, (1 << 50) + 1]))),
            5 => prim(PrimOp::And, vec![x, int(self.pick(&[0xFF, 0xFFFF, 0x7FFF_FFFF, (1 << 50) - 1]))]),
            _ => self.read(false).unwrap_or(x),
        }
    }

    /// A quotient or a remainder, by a divisor that is not 0 or under the condition that it is not.
    fn quotient(&mut self, depth: u32) -> Expr {
        let x = self.small(depth);
        let ops = |r: &mut Rng, x: Expr, d: Expr| if r.chance(50) { div(x, d) } else { rem(x, d) };
        if self.rng.chance(35) {
            let d = self.pick(&[1, 2, 3, 7, 10, 641, 1000003, 1 << 31, 1 << 50, (1 << 50) + 1, -1, -2, -3, -10, -(1 << 31), i64::MIN]);
            return ops(&mut self.rng, x, int(d));
        }
        let d = if self.rng.chance(50) {
            let v = self.invariant[0].clone();
            self.pick(&v)
        } else {
            self.small(0)
        };
        if self.rng.chance(30) {
            let d = prim(PrimOp::Or, vec![d, int(1)]);
            return ops(&mut self.rng, x, d);
        }
        let both = ops(&mut self.rng, x.clone(), d.clone());
        let y = if self.rng.chance(20) { add(both, ops(&mut self.rng, x.clone(), d.clone())) } else { both };
        if_(eq(d, int(0)), x, y, Ty::I64)
    }

    /// `a` with a few floats put to it, one after the other. What there is may be rounded to binary32 at any place: in front of a step,
    /// behind it, or on one side of a condition only.
    fn steps(&mut self, a: &Expr) -> Expr {
        let mut x = a.clone();
        let round = |x: Expr| prim(PrimOp::FRound32, vec![x]);
        let (apart, behind) = match (self.single, self.tame) {
            (true, _) => (5, 90),
            (_, true) => self.pick(&[(40, 5), (20, 50)]),
            _ => (0, 5),
        };
        for _ in 0..1 + self.rng.below(3) {
            if self.rng.chance(apart) {
                x = round(x);
            }
            let op = self.pick(&[
                PrimOp::FAdd,
                PrimOp::FAdd,
                PrimOp::FAdd,
                PrimOp::FSub,
                PrimOp::FMul,
                PrimOp::FDiv,
                PrimOp::FMin,
                PrimOp::FMax,
            ]);
            let mut y = self.float(2);
            // What makes it worth it: work that waits for nothing.
            if self.rng.chance(70) {
                let z = prim(PrimOp::FSqrt, vec![self.float(1)]);
                y = prim(self.pick(&[PrimOp::FAdd, PrimOp::FMul, PrimOp::FDiv]), vec![z, y]);
            }
            if self.tame {
                let small = prim(PrimOp::FLt, vec![prim(PrimOp::FAbs, vec![y.clone()]), float(1000.0)]);
                y = if_(small, y, float(0.3), Ty::F64);
                if matches!(op, PrimOp::FMul | PrimOp::FDiv) {
                    y = prim(PrimOp::FAdd, vec![prim(PrimOp::FMul, vec![y, float(0.0001)]), float(1.0)]);
                }
            }
            if self.single {
                y = prim(PrimOp::FRound32, vec![y]);
            }
            let commutes = !matches!(op, PrimOp::FSub | PrimOp::FDiv);
            let mut new = prim(op, if commutes && self.rng.chance(50) { vec![y.clone(), x.clone()] } else { vec![x.clone(), y] });
            if self.rng.chance(behind) {
                new = round(new);
            }
            x = match self.rng.below(7) {
                0 => if_(self.condition(1), new, if self.rng.chance(apart) { round(x) } else { x }, Ty::F64),
                // The same step on both sides, and one more or a rounding on one of them.
                1 if apart > 0 => {
                    let more = if self.rng.chance(50) { prim(op, vec![new.clone(), float(1.1)]) } else { new.clone() };
                    let more = if self.rng.chance(70) { round(more) } else { more };
                    let sides = if self.rng.chance(50) { (more, new) } else { (new, more) };
                    if_(self.condition(1), sides.0, sides.1, Ty::F64)
                }
                2 => {
                    let y = if self.tame { float(1.3) } else { self.float(1) };
                    let other = prim(op, vec![x, y]);
                    if_(self.condition(1), new, other, Ty::F64)
                }
                _ => new,
            };
        }
        x
    }

    fn condition(&mut self, depth: u32) -> Expr {
        let d = depth.min(1);
        match self.rng.below(12) {
            0 | 1 => eq(self.int(d), self.int(d)),
            2..=5 => lt(self.int(d), self.int(d)),
            6 => le(self.int(d), self.int(d)),
            7 | 8 => {
                let op = self.pick(&[PrimOp::FEq, PrimOp::FLt, PrimOp::FLe]);
                prim(op, vec![self.float(d), self.float(d)])
            }
            _ if depth > 0 => {
                let (a, b) = (self.condition(depth - 1), self.condition(depth - 1));
                match self.rng.below(3) {
                    0 => if_(a, b, boolean(false), Ty::Bool),
                    1 => if_(a, boolean(true), b, Ty::Bool),
                    _ => if_(a, boolean(false), b, Ty::Bool),
                }
            }
            _ => lt(self.int(0), self.int(0)),
        }
    }

    fn write(&mut self) -> Expr {
        let all = self.streams.clone();
        let s = self.pick(&all);
        let at = self.address(&s);
        let d = self.rng.below(4) as u32;
        let val = if s.elem.float() { self.float(d) } else { self.int(d) };
        prim(s.elem.store(), vec![at, val])
    }
}

/// How a loop is run: the values of its parameters.
struct Case {
    args: Vec<Expr>,
}

/// One loop as a function, and calls of it.
fn random_loop(rng: &mut Rng, funcs: &mut Vec<Func>, exits: bool, kind: Kind) -> Vec<Case> {
    let me = FuncId(funcs.len() as u32);
    let step = *[1, 1, 1, 1, 1, 1, 2, 3, 5, -1, -1, -2].get(rng.below(12)).expect("in range");
    // Parameters: the counter, its first value, the limit, three bases, two integers and two
    // floats that do not change, and three reductions.
    let bases = 1 + rng.below(3);
    let mut params = vec![Ty::I64; 3 + bases];
    let first = params.len();
    params.extend([Ty::I64, Ty::I64, Ty::F64, Ty::F64]);
    let acc = params.len();
    let mut acc_types = Vec::new();
    let tame = kind == Kind::Sums && rng.chance(50);
    for _ in 0..if tame { 1 + rng.below(2) } else { rng.below(4).max(usize::from(kind == Kind::Sums)) } {
        acc_types.push(if tame || rng.chance(if kind == Kind::Sums { 80 } else { 25 }) { Ty::F64 } else { Ty::I64 });
    }
    params.extend(&acc_types);

    let direct = rng.chance(60);
    let mut g = Gen {
        rng: Rng(rng.next()),
        locals: params.clone(),
        streams: Vec::new(),
        index: local(0),
        turn: if direct { local(0) } else { sub(local(0), local(1)) },
        invariant: [vec![local(first), local(first + 1), local(2)], vec![local(first + 2), local(first + 3)]],
        known: [Vec::new(), Vec::new()],
        single: false,
        tame,
        kind,
    };
    g.single = !tame && g.rng.chance(40);
    let kinds =
        [Elem::U8, Elem::U8, Elem::I16, Elem::I32, Elem::I64, Elem::I64, Elem::F32, Elem::F64, Elem::F64, Elem::I8, Elem::U16, Elem::U32];
    let main_kind = if kind == Kind::Sums { g.pick(&[Elem::F64, Elem::F64, Elem::F32, Elem::I32, Elem::I16]) } else { g.pick(&kinds) };
    let mut of_base = Vec::new();
    for b in 0..bases {
        let elem = if b == 0 || g.rng.chance(50) { main_kind } else { g.pick(&kinds) };
        of_base.push(elem);
        for _ in 0..1 + g.rng.below(3) {
            let scale = elem.bytes() * if g.rng.chance(75) { 1 } else { g.pick(&[0i64, 2, 3, -1, -1, -1, 4]) };
            let shift = if g.rng.chance(60) { 0 } else { elem.bytes() * (g.rng.below(9) as i64 - 4) };
            g.streams.push(Stream { elem, param: 3 + b, scale, shift });
            // Bytes at other places than a multiple of the width, for integers only.
            if !elem.float() && g.rng.chance(10) {
                g.streams.last_mut().expect("there is one").shift += g.rng.below(9) as i64 - 4;
            }
        }
    }

    enum Step {
        Let(LocalId, Expr),
        Do(Expr),
        Leave(Expr),
    }
    let mut steps = Vec::new();
    for _ in 0..1 + g.rng.below(4) {
        match g.rng.below(20) {
            0..=5 => {
                let is_float = g.streams[0].elem.float() && g.rng.chance(70);
                let d = g.rng.below(3) as u32;
                let val = if is_float { g.float(d) } else { g.int(d) };
                let x = g.fresh(if is_float { Ty::F64 } else { Ty::I64 });
                g.known[usize::from(is_float)].push(Expr::Local(x));
                steps.push(Step::Let(x, val));
            }
            6..=12 => {
                let w = g.write();
                steps.push(Step::Do(w));
            }
            13..=15 => {
                let c = g.condition(1);
                let a = g.write();
                let b = if g.rng.chance(40) { g.write() } else { Expr::Unit };
                steps.push(Step::Do(if_(c, a, b, Ty::Unit)));
            }
            16 | 17 if exits => {
                let c = g.condition(1);
                steps.push(Step::Leave(c));
            }
            // What keeps a loop from being one of vectors.
            18 if g.rng.chance(20) => {
                let (at, x) = (g.rng.below(70) as i64, g.int(0));
                let effect = if g.rng.chance(50) {
                    print(x)
                } else {
                    let u = g.fresh(Ty::Unit);
                    Expr::Let { local: u, val: Box::new(print(x)), body: Box::new(abort(int(7))) }
                };
                steps.push(Step::Do(if_(eq(local(0), int(at)), effect, Expr::Unit, Ty::Unit)));
            }
            _ => {}
        }
    }

    // The next turn.
    let mut next: Vec<Expr> = (0..acc).map(local).collect();
    next[0] = add(local(0), int(step));
    for (k, ty) in acc_types.iter().enumerate() {
        let a = local(acc + k);
        let d = g.rng.below(3) as u32;
        if *ty == Ty::F64 && g.kind == Kind::Sums {
            next.push(g.steps(&a));
            continue;
        }
        if *ty == Ty::F64 {
            let x = g.float(d);
            next.push(match g.rng.below(6) {
                0 | 1 => prim(PrimOp::FMin, vec![a, x]),
                2 | 3 => prim(PrimOp::FMax, vec![x, a]),
                // Neither of these is associative.
                4 => prim(PrimOp::FAdd, vec![a, x]),
                _ => if_(prim(PrimOp::FLt, vec![x.clone(), a.clone()]), x, a, Ty::F64),
            });
            continue;
        }
        let x = g.int(d);
        let new = match g.rng.below(18) {
            0..=4 => add(a.clone(), x),
            5 => sub(a.clone(), x),
            6 => prim(g.pick(&[PrimOp::And, PrimOp::Or, PrimOp::Xor]), vec![a.clone(), x]),
            7 | 8 => if_(lt(x.clone(), a.clone()), x, a.clone(), Ty::I64),
            9 | 10 => if_(lt(a.clone(), x.clone()), x, a.clone(), Ty::I64),
            11 => prim(PrimOp::ShrS, vec![prim(PrimOp::Shl, vec![add(a.clone(), x), int(32)]), int(32)]),
            12 => prim(PrimOp::And, vec![add(a.clone(), x), int(g.pick(&[255, 65535, 0xFFFF_FFFF]))]),
            // Recurrences.
            13 => add(mul(a.clone(), int(3)), x),
            14 if k > 0 && acc_types[k - 1] == Ty::I64 => add(x, local(acc + k - 1)),
            // A sum of some turns that is cut in every turn, and what only looks like one.
            15 | 16 => {
                let some = if g.rng.chance(50) { add(a.clone(), x) } else { sub(a.clone(), x) };
                let other = match g.rng.below(6) {
                    0 => add(a.clone(), g.int(0)),
                    1 => prim(PrimOp::And, vec![a.clone(), int(255)]),
                    2 => g.int(0),
                    _ => a.clone(),
                };
                let c = g.condition(1);
                let sum = if g.rng.chance(50) { if_(c, some, other, Ty::I64) } else { if_(c, other, some, Ty::I64) };
                if g.rng.chance(60) {
                    prim(PrimOp::And, vec![sum, int(g.pick(&[255, 65535, 0xFFFF_FFFF]))])
                } else {
                    let by = int(g.pick(&[32, 48, 56]));
                    prim(PrimOp::ShrS, vec![prim(PrimOp::Shl, vec![sum, by.clone()]), by])
                }
            }
            _ => x,
        };
        next.push(if g.rng.chance(35) { if_(g.condition(1), new, a, Ty::I64) } else { new });
    }

    // Behind the loop everything is printed.
    let finish = |g: &mut Gen| {
        let mut end = local(0);
        for (k, ty) in acc_types.iter().enumerate().rev() {
            let a = local(acc + k);
            let u = g.fresh(Ty::Unit);
            let val = print(if *ty == Ty::F64 { bits(a) } else { a });
            end = Expr::Let { local: u, val: Box::new(val), body: Box::new(end) };
        }
        end
    };
    let mut body = call(me, next);
    for s in steps.into_iter().rev() {
        body = match s {
            Step::Let(x, val) => Expr::Let { local: x, val: Box::new(val), body: Box::new(body) },
            Step::Do(val) => {
                let u = g.fresh(Ty::Unit);
                Expr::Let { local: u, val: Box::new(val), body: Box::new(body) }
            }
            Step::Leave(c) => if_(c, finish(&mut g), body, Ty::I64),
        };
    }
    let unit = step == 1 || step == -1;
    let test = g.rng.below(if unit { 3 } else { 2 });
    let (i, mut n) = (local(0), local(2));
    if test != 2 && g.rng.chance(20) {
        // The limit is read in every turn, and what the loop writes may bring it nearer.
        let read = prim(PrimOp::Load64, vec![int(LIMIT + 8 * g.rng.below(3) as i64)]);
        let nearer = if step > 0 { lt(read.clone(), n.clone()) } else { lt(n.clone(), read.clone()) };
        n = if_(nearer, read, n, Ty::I64);
    }
    let goes_on = match (test, step > 0) {
        (0, true) => lt(i, n),
        (1, true) => le(i, n),
        (0, false) => lt(n, i),
        (1, false) => le(n, i),
        _ => if_(eq(i, n), boolean(false), boolean(true), Ty::Bool),
    };
    let body = if_(goes_on, body, finish(&mut g), Ty::I64);
    let Gen { rng: r, locals, streams, .. } = g;
    funcs.push(Func { name: format!("loop{}", me.0), params: params.len() as u32, locals, ret: Ty::I64, body });

    let mut rng = r;
    let mut cases = Vec::new();
    for _ in 0..3 + rng.below(3) {
        let mut count = if rng.chance(10) { 71 + rng.below(80) } else { rng.below(71) } as i64;
        // The largest arrays have to fit their region.
        let widest = streams.iter().map(|s| s.scale.abs()).max().unwrap_or(1) * step.abs();
        count = count.min(1700 / widest.max(1));
        // Where the counter starts; in an address only near 0.
        let near = [0, 0, 0, 1, -3, 17];
        let start = if direct || rng.chance(60) || test == 1 {
            near[rng.below(near.len())]
        } else {
            [i64::MAX - 20, i64::MIN + 5, 1 << 40, -(1 << 33)][rng.below(4)]
        };
        if test == 0 && !unit {
            // A counter that jumps over the last number does not stop.
            let room = if step > 0 { i64::MAX.abs_diff(start) } else { i64::MIN.abs_diff(start) };
            count = count.min((room / step.unsigned_abs()).min(1000) as i64);
        }
        let last = start.wrapping_add((count - 1).wrapping_mul(step));
        let slack = rng.below(step.unsigned_abs() as usize) as i64 * step.signum();
        let limit = match test {
            0 => {
                let end = last.wrapping_add(step).wrapping_sub(slack);
                // A limit behind the largest number would be a small one.
                let wraps = if step > 0 { end < start && count > 0 } else { end > start && count > 0 };
                if wraps {
                    if step > 0 {
                        i64::MAX
                    } else {
                        i64::MIN
                    }
                } else {
                    end
                }
            }
            1 => last.wrapping_add(slack),
            _ => last.wrapping_add(step),
        };
        // The counts that are left when the counter would wrap are smaller.
        let shown = |i: i64| if direct { i } else { i.wrapping_sub(start) };
        let (a, b) = (shown(start), shown(last));
        let (lo, hi) = if count == 0 { (0, 0) } else { (a.min(b), a.max(b)) };
        let mut args = vec![int(start), int(start), int(limit)];
        let mut at: Vec<i64> = Vec::new();
        for (k, elem) in of_base.iter().enumerate() {
            // The bytes this array spans, seen from its base.
            let of = || streams.iter().filter(|s| s.param == 3 + k);
            let least = of().map(|s| (s.scale * lo).min(s.scale * hi) + s.shift).min().unwrap_or(0);
            let most = of().map(|s| (s.scale * lo).max(s.scale * hi) + s.shift).max().unwrap_or(0) + elem.bytes();
            let r = region(*elem);
            let r = if r == 0 && most - least <= 1024 && rng.chance(25) { 3 } else { r };
            let (from, to) = REGIONS[r];
            assert!(most - least <= to - from, "the region is large enough");
            // Near an array before it, at the end of the region, or anywhere.
            let unit = if elem.float() { elem.bytes() } else { 1 };
            let room = (to - from - (most - least)) / unit;
            let other = (0..k).rev().find(|j| region(of_base[*j]) == region(*elem));
            let base = match (other, rng.below(4)) {
                (Some(j), 0..=2) => {
                    let near = [0, 0, 1, 1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 64, 200];
                    let d = near[rng.below(near.len())] * if rng.chance(50) { unit } else { elem.bytes() };
                    at[j] + if rng.chance(50) { d } else { -d }
                }
                (_, 3) => to - most,
                _ => from - least + unit * rng.below(room as usize + 1) as i64,
            };
            let base = base.clamp(from - least, to - most);
            // Keep floats where others are.
            let base = if elem.float() { from + (base - from).div_euclid(unit) * unit } else { base };
            let base = if base + least < from { base + unit } else { base };
            at.push(base);
            args.push(int(base));
        }
        args.extend([int(INTS[rng.below(INTS.len())]), int(rng.next() as i64), float(FLOATS[rng.below(FLOATS.len())]), float(1.25)]);
        for ty in &acc_types {
            args.push(match ty {
                Ty::F64 if tame => float([0.0, 1.5, -20.0, 0.1][rng.below(4)]),
                Ty::F64 => float(FLOATS[rng.below(FLOATS.len())]),
                _ => int(if rng.chance(50) { 0 } else { INTS[rng.below(INTS.len())] }),
            });
        }
        cases.push(Case { args });
    }
    cases
}

/// What the memory holds at the start.
fn contents(rng: &mut Rng) -> Vec<(i64, Vec<u8>)> {
    let mut data = Vec::new();
    for (k, (from, to)) in REGIONS.into_iter().enumerate() {
        let mut bytes = Vec::new();
        // Small numbers, ordinary bytes, or wide integers.
        let kind = rng.below(4);
        while (bytes.len() as i64) < to - from {
            match k {
                1 | 2 => {
                    let x = if rng.chance(50) { FLOATS[rng.below(FLOATS.len())] } else { (rng.below(2001) as f64 - 1000.0) / 8.0 };
                    if k == 1 {
                        bytes.extend(x.to_le_bytes())
                    } else {
                        bytes.extend((x as f32).to_le_bytes())
                    }
                }
                _ if kind == 0 => bytes.push(rng.below(3) as u8),
                _ if kind == 1 => bytes.extend((rng.below(200) as i64 - 100).to_le_bytes()),
                _ => bytes.push(rng.next() as u8),
            }
        }
        bytes.truncate((to - from) as usize);
        if k == 0 {
            for i in 0..3 {
                let limit: i64 = [0, 3, 18, 33, 40, 64, 1000, -4][rng.below(8)];
                let at = (LIMIT - from) as usize + 8 * i;
                bytes[at..at + 8].copy_from_slice(&limit.to_le_bytes());
            }
        }
        data.push((from, bytes));
    }
    data
}

/// `print` of every binary64 number of the second region and binary32 of the third.
fn show_floats(funcs: &mut Vec<Func>) -> [FuncId; 2] {
    [(Elem::F64, "show_f64"), (Elem::F32, "show_f32")].map(|(e, name)| {
        let me = FuncId(funcs.len() as u32);
        // The bits of so many numbers in one, as sums and turns of it.
        let word = bits(prim(e.load(), vec![local(0)]));
        let mixed = prim(PrimOp::Xor, vec![mul(local(2), int(0x0100_0000_01B3)), word]);
        let next = call(me, vec![add(local(0), int(e.bytes())), local(1), mixed]);
        funcs.push(Func {
            name: name.into(),
            params: 3,
            locals: vec![Ty::I64; 3],
            ret: Ty::I64,
            body: if_(lt(local(0), local(1)), next, local(2), Ty::I64),
        });
        me
    })
}

fn random_program(seed: u64) -> Program {
    program_of(seed, Kind::Any)
}

fn program_of(seed: u64, kind: Kind) -> Program {
    let mut rng = Rng(seed.wrapping_mul(0x5851_F42D_4C95_7F2D) ^ 0x1234 ^ (kind as u64) << 40);
    let mut funcs = Vec::new();
    let mut calls = Vec::new();
    let show = show_floats(&mut funcs);
    let mut table: Vec<u8> = Vec::new();
    for _ in 0..1 + rng.below(3) {
        let f = FuncId(funcs.len() as u32);
        let exits = rng.chance(35);
        // Arguments that are read from memory: with constants, the compiler does the tests of
        // whether arrays overlap itself, once the call is part of its caller.
        // A sum that starts with a constant is known to be binary32 then, or not to be.
        let known = rng.chance(if kind == Kind::Sums { 40 } else { 20 });
        for mut c in random_loop(&mut rng, &mut funcs, exits, kind) {
            for x in c.args.iter_mut().filter(|_| !known) {
                let at = int(ARGS + table.len() as i64);
                let (bytes, read) = match x {
                    Expr::Int(n) => (n.to_le_bytes(), PrimOp::Load64),
                    Expr::F64(n) => (n.to_le_bytes(), PrimOp::FLoad),
                    _ => continue,
                };
                table.extend(bytes);
                *x = prim(read, vec![at]);
            }
            calls.push(print(call(f, c.args)));
        }
    }
    for (k, (from, to)) in REGIONS.into_iter().enumerate() {
        calls.push(match k {
            1 | 2 => print(call(show[k - 1], vec![int(from), int(to), int(0)])),
            _ => print_bytes(int(from), int(to - from)),
        });
    }
    let mut locals = Vec::new();
    let mut body = int(0);
    for c in calls.into_iter().rev() {
        locals.push(Ty::Unit);
        body = Expr::Let { local: LocalId(locals.len() as u32 - 1), val: Box::new(c), body: Box::new(body) };
    }
    funcs.push(Func { name: "main".into(), params: 0, locals, ret: Ty::I64, body });
    let main = FuncId(funcs.len() as u32 - 1);
    let mut data = contents(&mut rng);
    data.insert(3, (ARGS, table));
    Program { types: vec![], funcs, main, imports: vec![], exports: vec![], data }
}

/// Programs per test.
const BATCH: u64 = 300;

fn run_batch(batch: u64) {
    run(Kind::Any, batch * BATCH..(batch + 1) * BATCH);
}

fn run(kind: Kind, seeds: std::ops::Range<u64>) {
    let programs: Vec<(String, Program)> = seeds.map(|s| (format!("{kind:?} seed {s}"), program_of(s, kind))).collect();
    let vectors = compare(&programs);
    eprintln!("{} of {} programs have vector loops", vectors, programs.len());
    assert!(vectors > programs.len() / 4, "too few vector loops: {}", vectors);
}

#[test]
fn random_sums_in_their_order() {
    run(Kind::Sums, 0..200);
}

#[test]
fn random_quotients() {
    run(Kind::Quotients, 0..300);
}

#[test]
fn random_shifts() {
    run(Kind::Shifts, 0..200);
}

#[test]
fn random_loops_0() {
    run_batch(0);
}
#[test]
fn random_loops_1() {
    run_batch(1);
}

#[test]
fn random_loops_for_every_target() {
    built_for_all(&(0..200).map(|s| (format!("seed {s}"), random_program(s))).collect::<Vec<_>>());
}

#[test]
#[ignore]
fn chosen_seeds_for_every_target() {
    built_for_all(&seeds().map(|s| (format!("seed {s}"), random_program(s))).collect::<Vec<_>>());
}

/// `VOW_SEEDS=from..to`: more seeds, or one failing seed (manual).
#[test]
#[ignore]
fn chosen_seeds() {
    chosen(Kind::Any);
}

#[test]
#[ignore]
fn chosen_sums() {
    chosen(Kind::Sums);
}

#[test]
#[ignore]
fn chosen_quotients() {
    chosen(Kind::Quotients);
}

#[test]
#[ignore]
fn chosen_shifts() {
    chosen(Kind::Shifts);
}

fn chosen(kind: Kind) {
    let all: Vec<u64> = seeds().collect();
    let mut vectors = 0;
    for c in all.chunks(300) {
        let programs: Vec<(String, Program)> = c.iter().map(|s| (format!("{kind:?} seed {s}"), program_of(*s, kind))).collect();
        vectors += compare(&programs);
    }
    eprintln!("{} of {} programs have vector loops", vectors, all.len());
}
