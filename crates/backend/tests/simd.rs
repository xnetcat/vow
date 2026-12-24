//! The operations on vectors (`PrimOp::Simd`): each one on lanes at the edges of its numbers and on random ones,
//! in the interpreter, natively with AVX2, on a processor without it and with SSE2 only, in
//! WebAssembly with `simd128` and without, and with no vector instruction at all. All must print the same.

mod common;
use common::vectors::*;
use common::*;
use vow_ir::{Expr, Lanes, PrimOp, Program, Simd, SimdOp, Ty};

/// Where the operands are: three vectors of 32 bytes, a count and a number for each case.
const CASES: i64 = 48;
const CASE: i64 = 128;
const AT: i64 = 1024;
/// A place for results that is not a multiple of anything.
const OUT: i64 = 9;

fn simd(op: SimdOp, lanes: Lanes, wide: bool, args: Vec<Expr>) -> Expr {
    prim(PrimOp::Simd(Simd { op, lanes, wide }), args)
}

/// Bits of a lane that are likely to be treated wrongly somewhere.
fn edge(r: &mut Rng, lanes: Lanes) -> u64 {
    let ints = [
        0i64,
        1,
        2,
        7,
        15,
        16,
        17,
        127,
        128,
        129,
        254,
        255,
        256,
        32767,
        32768,
        65535,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        -1,
        -2,
        -127,
        -128,
        -32768,
        i64::MIN,
        i64::MAX,
    ];
    let floats = [
        0.0,
        -0.0,
        1.0,
        -1.5,
        0.1,
        3.0e10,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        f64::MAX,
        f64::MIN_POSITIVE,
        5.0e-324,
        1.0e-40,
        1.4e-45,
        3.5e38,
        16777217.0,
    ];
    match (r.below(4), lanes) {
        (0, _) => r.next(),
        (1, Lanes::F64) => 0xfff8_0000_0000_0000 | r.next(),
        (1, Lanes::F32) => u64::from(0x7fc0_0000 | r.next() as u32),
        (_, Lanes::F64) => floats[r.below(floats.len())].to_bits(),
        (_, Lanes::F32) => u64::from((floats[r.below(floats.len())] as f32).to_bits()),
        _ => ints[r.below(ints.len())] as u64,
    }
}

/// The cases for operands whose lanes are as given.
fn cases(r: &mut Rng, operands: [Lanes; 3], number: Ty) -> Vec<u8> {
    let mut data = Vec::new();
    for _ in 0..CASES {
        for lanes in operands {
            let one = edge(r, lanes);
            // Equal lanes are rare otherwise.
            let same = r.chance(20);
            for _ in 0..32 / lanes.bytes() {
                let x = if same { one } else { edge(r, lanes) };
                data.extend_from_slice(&x.to_le_bytes()[..lanes.bytes() as usize]);
            }
        }
        let count = match r.below(3) {
            0 => r.next() as i64,
            1 => r.below(70) as i64,
            _ => [0, 1, 7, 8, 15, 16, 31, 32, 63, 64, -1][r.below(11)],
        };
        data.extend_from_slice(&count.to_le_bytes());
        let lanes = if number == Ty::F64 { Lanes::F64 } else { Lanes::I64 };
        data.extend_from_slice(&edge(r, lanes).to_le_bytes());
        data.extend_from_slice(&[0; 16]);
    }
    data
}

/// The lanes of the operands of an operation.
fn operands(s: Simd) -> [Lanes; 3] {
    let l = s.lanes;
    match s.op {
        SimdOp::Narrow => [l.double().unwrap(); 3],
        SimdOp::WidenLow | SimdOp::WidenHigh => [l.half().unwrap(); 3],
        SimdOp::OfInt => [Lanes::I32; 3],
        _ => [l; 3],
    }
}

/// Prints the vector `v`: all of its lanes with `Get`, and if they are integers also its bytes.
fn show(fb: &mut Fb, v: Expr, lanes: Lanes, wide: bool) -> Expr {
    let ty = if wide { Ty::V256 } else { Ty::V128 };
    fb.let_(ty, v, |fb, v| {
        let mut out = Expr::Unit;
        for k in (0..lanes.count() * if wide { 2 } else { 1 }).rev() {
            let x = simd(SimdOp::Get, lanes, wide, vec![v.clone(), int(k.into())]);
            let x = if lanes.float() { bits(x) } else { x };
            out = fb.seq(print(x), out);
        }
        if !lanes.float() {
            for k in (0..if wide { 4 } else { 2 }).rev() {
                out = fb.seq(print(load64(int(OUT + 8 * k))), out);
            }
            out = fb.seq(simd(SimdOp::Store, lanes, wide, vec![int(OUT), v]), out);
        }
        out
    })
}

/// A program that prints `body(the address of the case, its number)` for each case.
fn each_case(data: Vec<u8>, body: impl Fn(&mut Fb, Expr, Expr) -> Expr) -> Program {
    let mut pb = ProgramBuilder::new();
    let step = pb.declare("step", &[Ty::I64], Ty::I64);
    pb.define(step, |fb, p| {
        let at = add(int(AT), mul(p[0].clone(), int(CASE)));
        let one = fb.let_(Ty::I64, at, |fb, at| body(fb, at, p[0].clone()));
        let next = call(step, vec![add(p[0].clone(), int(1))]);
        let more = fb.seq(one, next);
        if_(lt(p[0].clone(), int(CASES)), more, int(0), Ty::I64)
    });
    let main = pb.func("main", &[], Ty::I64, |_, _| call(step, vec![int(0)]));
    let mut p = pb.finish(main);
    p.data = vec![(AT, data)];
    p
}

/// Operation `s` on the operands of each case. `fixed`: a count or lane that is known when compiling.
fn program(r: &mut Rng, s: Simd, fixed: Option<i64>) -> Program {
    let Simd { op, lanes, wide } = s;
    let (params, ret) = s.signature();
    let of = operands(s);
    let count = i64::from(lanes.count()) * if wide { 2 } else { 1 };
    each_case(cases(r, of, lanes.scalar()), |fb, at, _| {
        let vector = |i: i64| simd(SimdOp::Load, of[i as usize], wide, vec![add(at.clone(), int(32 * i))]);
        let number = add(at.clone(), int(104));
        let mut args = Vec::new();
        for (i, ty) in params.iter().enumerate() {
            args.push(match (op, ty) {
                (SimdOp::Load, _) => at.clone(),
                (SimdOp::Store, Ty::I64) => int(OUT),
                (SimdOp::Get | SimdOp::Set, Ty::I64) if i == 1 => {
                    fixed.map_or_else(|| prim(PrimOp::And, vec![load64(add(at.clone(), int(96))), int(count - 1)]), int)
                }
                (SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS, Ty::I64) => fixed.map_or_else(|| load64(add(at.clone(), int(96))), int),
                (SimdOp::Join, _) => simd(SimdOp::Load, lanes, false, vec![add(at.clone(), int(32 * i as i64))]),
                (_, Ty::V128 | Ty::V256) => vector(i as i64),
                (_, Ty::F64) => prim(PrimOp::FLoad, vec![number.clone()]),
                _ => load64(number.clone()),
            });
        }
        let result = prim(PrimOp::Simd(s), args);
        match ret {
            Ty::Unit => {
                let back = simd(SimdOp::Load, lanes, wide, vec![int(OUT)]);
                let shown = show(fb, back, lanes, wide);
                fb.seq(result, shown)
            }
            Ty::I64 => print(result),
            Ty::F64 => print(bits(result)),
            ty => {
                // Comparisons of floats give integers.
                let shown = match (op, lanes) {
                    (SimdOp::Eq | SimdOp::Lt | SimdOp::Le, Lanes::F32) => Lanes::I32,
                    (SimdOp::Eq | SimdOp::Lt | SimdOp::Le, Lanes::F64) => Lanes::I64,
                    _ => lanes,
                };
                show(fb, result, shown, ty == Ty::V256)
            }
        }
    })
}

#[test]
fn every_operation_on_every_target() {
    let mut r = Rng(0x5EED);
    let mut programs = Vec::new();
    for s in Simd::all() {
        programs.push((format!("{s:?}"), program(&mut r, s, None)));
        let last = i64::from(s.lanes.count()) * if s.wide { 2 } else { 1 } - 1;
        let fixed: &[i64] = match s.op {
            SimdOp::Get | SimdOp::Set => &[0, 1, last / 2, last / 2 + 1, last],
            SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS => &[0, 1, 4, i64::from(s.lanes.bits()) - 1, i64::from(s.lanes.bits()), -3],
            _ => &[],
        };
        for k in fixed {
            programs.push((format!("{s:?} by {k}"), program(&mut r, s, Some(*k))));
        }
    }
    assert!(programs.len() > 300, "{}", programs.len());
    compare_all(&programs);
}

// ---------------------------------------------------------------------------------------
// Random programs

/// What a random expression gives. What the bits of a NaN are is not specified, so vectors of floats are not taken for
/// integers.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Int,
    Bool,
    Float,
    /// Of which lanes: `I64` stands for all integers. Whether it is of 32 bytes.
    Vector(Lanes, bool),
    /// The data type `Mix`.
    Mix,
}

/// Vectors in all the places where a value can be: in variables that live long and in more of them than there are
/// registers, around loops, as arguments and results, in fields, and across calls.
struct Mixer {
    r: Rng,
    /// Parameters and result of the functions so far, and whether the first parameter counts down.
    funs: Vec<(Vec<Kind>, Kind, bool)>,
    vars: Vec<(Kind, Expr)>,
    calls: u32,
    mix: vow_ir::TypeId,
    ops: Vec<Simd>,
}

/// Memory for integers, and for each kind of floats.
const PLACES: [(Lanes, i64); 3] = [(Lanes::I64, 1024), (Lanes::F32, 2048), (Lanes::F64, 3072)];
/// The fields of the constructors of `Mix`.
const FIELDS: [&[Kind]; 3] = [
    &[Kind::Vector(Lanes::I64, false), Kind::Int],
    &[Kind::Float, Kind::Vector(Lanes::F32, false), Kind::Vector(Lanes::I64, true)],
    &[Kind::Vector(Lanes::F64, true), Kind::Vector(Lanes::F64, false), Kind::Bool],
];

fn family(l: Lanes) -> Lanes {
    if l.float() {
        l
    } else {
        Lanes::I64
    }
}

impl Mixer {
    fn ty(&self, k: Kind) -> Ty {
        match k {
            Kind::Int => Ty::I64,
            Kind::Bool => Ty::Bool,
            Kind::Float => Ty::F64,
            Kind::Vector(_, wide) => {
                if wide {
                    Ty::V256
                } else {
                    Ty::V128
                }
            }
            Kind::Mix => Ty::Data(self.mix),
        }
    }

    fn kind(&mut self) -> Kind {
        match self.r.below(12) {
            0 | 1 => Kind::Int,
            2 => Kind::Bool,
            3 => Kind::Float,
            4 => Kind::Mix,
            _ => Kind::Vector([Lanes::I64, Lanes::I64, Lanes::F32, Lanes::F64][self.r.below(4)], self.r.chance(35)),
        }
    }

    /// The kinds of the operands and of the result.
    fn signature(s: Simd) -> (Vec<Kind>, Option<Kind>) {
        let of = operands(s);
        let number = if s.lanes.float() { Kind::Float } else { Kind::Int };
        let (params, ret) = s.signature();
        let vector = |ty: Ty, l: Lanes| Kind::Vector(family(l), ty == Ty::V256);
        let kinds = params.iter().enumerate().map(|(i, ty)| match (s.op, ty) {
            (SimdOp::Select, _) if i == 0 => Kind::Vector(Lanes::I64, s.wide),
            (_, Ty::V128 | Ty::V256) => vector(*ty, of[i]),
            (SimdOp::Splat, _) => number,
            (SimdOp::Set, _) if i == 2 => number,
            _ => Kind::Int,
        });
        let result = match (s.op, ret) {
            (_, Ty::Unit) => None,
            (SimdOp::Eq | SimdOp::Lt | SimdOp::Le, _) => Some(Kind::Vector(Lanes::I64, s.wide)),
            (_, Ty::V128 | Ty::V256) => Some(vector(ret, s.lanes)),
            (_, Ty::F64) => Some(Kind::Float),
            _ => Some(Kind::Int),
        };
        (kinds.collect(), result)
    }

    /// An address for 32 bytes of the kind of `lanes`. That of floats is a multiple of their size, or else parts of a NaN
    /// would be seen as those of another number.
    fn place(&mut self, fb: &mut Fb, lanes: Lanes, depth: u32) -> Expr {
        if self.r.chance(40) {
            return int(self.fixed_place(lanes));
        }
        let from = self.fixed_place(lanes) / 2 + PLACES.iter().find(|p| p.0 == family(lanes)).unwrap().1 / 2;
        let k = self.expr(fb, Kind::Int, depth);
        add(prim(PrimOp::And, vec![k, int(if lanes.float() { 504 } else { 511 })]), int(if lanes.float() { from & !7 } else { from }))
    }

    fn fixed_place(&mut self, lanes: Lanes) -> i64 {
        let k = self.r.below(900) as i64;
        PLACES.iter().find(|p| p.0 == family(lanes)).unwrap().1 + if lanes.float() { k & !7 } else { k }
    }

    fn vector_op(&mut self, fb: &mut Fb, s: Simd, depth: u32) -> Expr {
        let (kinds, _) = Mixer::signature(s);
        let lanes = i64::from(s.lanes.count()) * if s.wide { 2 } else { 1 };
        let args = kinds.iter().enumerate().map(|(i, k)| match s.op {
            SimdOp::Load | SimdOp::Store if i == 0 => self.place(fb, s.lanes, depth),
            SimdOp::Get | SimdOp::Set if i == 1 => {
                if self.r.chance(70) {
                    int(self.r.below(lanes as usize) as i64)
                } else {
                    let k = self.expr(fb, Kind::Int, depth);
                    prim(PrimOp::And, vec![k, int(lanes - 1)])
                }
            }
            _ => self.expr(fb, *k, depth),
        });
        let args = args.collect();
        prim(PrimOp::Simd(s), args)
    }

    fn leaf(&mut self, kind: Kind) -> Expr {
        match kind {
            Kind::Int => int(edge(&mut self.r, Lanes::I64) as i64),
            Kind::Bool => boolean(self.r.chance(50)),
            Kind::Float => float(f64::from_bits(edge(&mut self.r, Lanes::F64))),
            Kind::Vector(l, wide) => match self.r.below(3) {
                0 if l.float() => simd(SimdOp::Splat, l, wide, vec![float(f64::from_bits(edge(&mut self.r, Lanes::F64)))]),
                0 => {
                    let lanes = [Lanes::U8, Lanes::I16, Lanes::I32, Lanes::I64][self.r.below(4)];
                    simd(SimdOp::Splat, lanes, wide, vec![int(edge(&mut self.r, lanes) as i64)])
                }
                _ => simd(SimdOp::Load, l, wide, vec![int(self.fixed_place(l))]),
            },
            Kind::Mix => {
                let c = self.r.below(3);
                let args = FIELDS[c].iter().map(|k| self.leaf(*k)).collect();
                ctor(self.mix, c as u32, args)
            }
        }
    }

    fn expr(&mut self, fb: &mut Fb, kind: Kind, depth: u32) -> Expr {
        let known: Vec<usize> = (0..self.vars.len()).filter(|i| self.vars[*i].0 == kind).collect();
        if !known.is_empty() && self.r.chance(if depth == 0 { 90 } else { 45 }) {
            // The ones from long ago as often as the last.
            return self.vars[known[self.r.below(known.len())]].1.clone();
        }
        if depth == 0 {
            return self.leaf(kind);
        }
        let d = depth - 1;
        match self.r.below(12) {
            0 => {
                let (c, t) = (self.expr(fb, Kind::Bool, d), self.expr(fb, kind, d));
                let e = self.expr(fb, kind, d);
                return if_(c, t, e, self.ty(kind));
            }
            1 if kind != Kind::Mix || self.r.chance(30) => return self.taken_apart(fb, kind, d),
            2 | 3 if self.calls > 0 => {
                if let Some(e) = self.a_call(fb, kind, d) {
                    return e;
                }
            }
            _ => {}
        }
        match kind {
            Kind::Bool => {
                let of = if self.r.chance(80) { Kind::Int } else { Kind::Float };
                let args = vec![self.expr(fb, of, d), self.expr(fb, of, d)];
                let ops = if of == Kind::Int { [PrimOp::Eq, PrimOp::Lt, PrimOp::Le] } else { [PrimOp::FEq, PrimOp::FLt, PrimOp::FLe] };
                prim(ops[self.r.below(3)], args)
            }
            Kind::Mix => {
                let c = self.r.below(3);
                let args = FIELDS[c].iter().map(|k| self.expr(fb, *k, d)).collect();
                ctor(self.mix, c as u32, args)
            }
            Kind::Int | Kind::Float if self.r.chance(40) => {
                let ops = if kind == Kind::Int {
                    [PrimOp::Add, PrimOp::Mul, PrimOp::Xor, PrimOp::Sub]
                } else {
                    [PrimOp::FAdd, PrimOp::FMul, PrimOp::FMin, PrimOp::FSub]
                };
                let args = vec![self.expr(fb, kind, d), self.expr(fb, kind, d)];
                prim(ops[self.r.below(4)], args)
            }
            _ => {
                let ops: Vec<Simd> = self.ops.iter().copied().filter(|s| Mixer::signature(*s).1 == Some(kind)).collect();
                let s = ops[self.r.below(ops.len())];
                self.vector_op(fb, s, d)
            }
        }
    }

    /// Each constructor's fields in an arm of its own.
    fn taken_apart(&mut self, fb: &mut Fb, kind: Kind, depth: u32) -> Expr {
        let of = self.expr(fb, Kind::Mix, depth);
        let (mix, ty) = (self.mix, self.ty(kind));
        fb.match_(of, mix, ty, |fb, c, fields| {
            let before = self.vars.len();
            self.vars.extend(FIELDS[c as usize].iter().copied().zip(fields));
            let e = self.expr(fb, kind, depth);
            self.vars.truncate(before);
            e
        })
    }

    fn a_call(&mut self, fb: &mut Fb, kind: Kind, depth: u32) -> Option<Expr> {
        let some: Vec<usize> = (0..self.funs.len()).filter(|f| self.funs[*f].1 == kind).collect();
        if some.is_empty() {
            return None;
        }
        self.calls -= 1;
        let f = some[self.r.below(some.len())];
        let (params, _, counts) = self.funs[f].clone();
        let args =
            params.iter().enumerate().map(|(i, k)| if i == 0 && counts { int(self.r.below(6) as i64) } else { self.expr(fb, *k, depth) });
        let args = args.collect();
        Some(call(vow_ir::FuncId(f as u32), args))
    }

    /// Prints all of `x`.
    fn shown(&mut self, fb: &mut Fb, kind: Kind, x: Expr) -> Expr {
        match kind {
            Kind::Int => print(x),
            Kind::Bool => print(if_(x, int(1), int(0), Ty::I64)),
            Kind::Float => print(bits(x)),
            Kind::Vector(l, wide) => show(fb, x, l, wide),
            Kind::Mix => fb.match_(x, self.mix, Ty::Unit, |fb, c, fields| {
                let mut out = Expr::Unit;
                for (k, x) in FIELDS[c as usize].iter().zip(fields) {
                    let one = self.shown(fb, *k, x);
                    out = fb.seq(one, out);
                }
                out
            }),
        }
    }

    /// `n` variables, one after the other, with stores and output between them, and then `last`.
    fn steps(&mut self, fb: &mut Fb, n: usize, last: &mut dyn FnMut(&mut Mixer, &mut Fb) -> Expr) -> Expr {
        if n == 0 {
            return last(self, fb);
        }
        match self.r.below(10) {
            0 => {
                let stores: Vec<Simd> = self.ops.iter().copied().filter(|s| s.op == SimdOp::Store).collect();
                let s = stores[self.r.below(stores.len())];
                let one = self.vector_op(fb, s, 1);
                let rest = self.steps(fb, n - 1, last);
                fb.seq(one, rest)
            }
            1 if !self.vars.is_empty() => {
                let (kind, x) = self.vars[self.r.below(self.vars.len())].clone();
                let one = self.shown(fb, kind, x);
                let rest = self.steps(fb, n - 1, last);
                fb.seq(one, rest)
            }
            _ => {
                let kind = self.kind();
                let x = self.expr(fb, kind, 2);
                let ty = self.ty(kind);
                fb.let_(ty, x, |fb, x| {
                    self.vars.push((kind, x));
                    let rest = self.steps(fb, n - 1, last);
                    self.vars.pop();
                    rest
                })
            }
        }
    }

    fn function(&mut self, pb: &mut ProgramBuilder, counts: bool, size: usize) {
        let most = if self.r.chance(20) { 14 } else { 5 };
        let most = self.r.below(most) + 1;
        let mut params: Vec<Kind> = (0..most).map(|_| self.kind()).collect();
        if counts {
            params[0] = Kind::Int;
        }
        let kind = self.kind();
        let tys: Vec<Ty> = params.iter().map(|k| self.ty(*k)).collect();
        let me = pb.declare(&format!("f{}", self.funs.len()), &tys, self.ty(kind));
        self.calls = 3;
        pb.define(me, |fb, args| {
            // The counter is not one of the variables, which can also be given to other functions.
            self.vars = params.iter().copied().zip(args.iter().cloned()).skip(usize::from(counts)).collect();
            let (count, ty) = (args[0].clone(), self.ty(kind));
            self.steps(fb, size, &mut |m, fb| {
                let result = m.expr(fb, kind, 2);
                if !counts {
                    return result;
                }
                let mut next = vec![sub(count.clone(), int(1))];
                next.extend(params[1..].iter().map(|k| m.expr(fb, *k, 2)));
                if_(lt(int(0), count.clone()), call(me, next), result, ty)
            })
        });
        self.funs.push((params, kind, counts));
    }
}

fn random(seed: u64) -> Program {
    let mut r = Rng(seed);
    let mut pb = ProgramBuilder::new();
    let ty = |k: &Kind| match k {
        Kind::Int => Ty::I64,
        Kind::Bool => Ty::Bool,
        Kind::Float => Ty::F64,
        Kind::Vector(_, wide) => {
            if *wide {
                Ty::V256
            } else {
                Ty::V128
            }
        }
        Kind::Mix => unreachable!("it has no fields of its own kind"),
    };
    let fields: Vec<Vec<Ty>> = FIELDS.iter().map(|f| f.iter().map(ty).collect()).collect();
    let mix = pb.data("Mix", &[("A", &fields[0]), ("B", &fields[1]), ("C", &fields[2])]);
    let mut data = Vec::new();
    for (lanes, _) in PLACES {
        for _ in 0..1024 / lanes.bytes() {
            data.extend_from_slice(&edge(&mut r, lanes).to_le_bytes()[..lanes.bytes() as usize]);
        }
    }
    let mut m = Mixer { r, funs: Vec::new(), vars: Vec::new(), calls: 0, mix, ops: Simd::all().collect() };
    for _ in 0..3 + m.r.below(4) {
        // Some with more in variables than there are registers.
        let size = if m.r.chance(25) { 40 } else { 10 };
        let counts = m.r.chance(60);
        let size = m.r.below(size);
        m.function(&mut pb, counts, size);
    }
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        m.vars = Vec::new();
        let mut out = int(0);
        for f in 0..m.funs.len() {
            let (params, kind, counts) = m.funs[f].clone();
            let args = params.iter().enumerate().map(|(i, k)| if i == 0 && counts { int(7) } else { m.leaf(*k) }).collect();
            let result = call(vow_ir::FuncId(f as u32), args);
            let one = m.shown(fb, kind, result);
            out = fb.seq(one, out);
        }
        out
    });
    let mut p = pb.finish(main);
    p.data = vec![(PLACES[0].1, data)];
    p
}

/// 32 bytes that are loaded and never looked at.
#[test]
fn vectors_that_nobody_needs() {
    let wide = |op, args| simd(op, Lanes::I64, true, args);
    let mut pb = ProgramBuilder::new();
    let f = pb.func("f", &[Ty::V256, Ty::I64], Ty::I64, |_, p| add(p[1].clone(), int(1)));
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let v = wide(SimdOp::Load, vec![int(AT)]);
        fb.let_(Ty::V256, v, |fb, v| {
            let sum = wide(SimdOp::Add, vec![v.clone(), v.clone()]);
            fb.let_(Ty::V256, sum, |_, _| call(f, vec![v, int(4)]))
        })
    });
    compare_all(&[("unused".to_string(), pb.finish(main))]);
}

#[test]
fn random_programs_with_vectors_everywhere() {
    let programs: Vec<(String, Program)> = (0..400).map(|s| (format!("seed {s}"), random(s))).collect();
    compare_all(&programs);
}

/// `VOW_SEEDS=FROM..TO cargo test --release … -- --ignored`
#[test]
#[ignore = "as many as asked for"]
fn more_random_programs_with_vectors() {
    let seeds: Vec<u64> = seeds().collect();
    for some in seeds.chunks(500) {
        let programs: Vec<(String, Program)> = some.iter().map(|s| (format!("seed {s}"), random(*s))).collect();
        compare_all(&programs);
    }
}
