//! The operations on vectors (`PrimOp::Simd`): each one on lanes at the edges of its numbers and on random ones,
//! in the interpreter, natively with AVX2, on a processor without it and with SSE2 only, in
//! WebAssembly with `simd128` and without, and with no vector instruction at all. All must print the same.

mod common;
use common::vectors::*;
use common::*;
use vow_backend::Vectors;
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

/// The vector with these words, two or four, which the compiler knows.
fn constant(words: &[u64]) -> Expr {
    let halves = words.chunks(2).map(|w| {
        let first = simd(SimdOp::Splat, Lanes::I64, false, vec![int(w[0] as i64)]);
        simd(SimdOp::Set, Lanes::I64, false, vec![first, int(1), int(w[1] as i64)])
    });
    let mut halves: Vec<Expr> = halves.collect();
    if halves.len() == 1 {
        halves.remove(0)
    } else {
        simd(SimdOp::Join, Lanes::U8, true, halves)
    }
}

/// All operations on vectors of this kind, each operand in turn being `known`, a constant, and the others from the memory.
/// More vectors are needed afterwards than there are registers, so on x86-64 many of the constants are read where they are used.
fn with_a_constant(lanes: Lanes, wide: bool, known: &[u64; 2]) -> Program {
    const LIVE: i64 = 34;
    const RESULTS: i64 = 4096;
    // Another one for each operation: one that all need would stay in a register.
    let of = |n: usize, wide: bool| {
        let [x, y] = known.map(|k| k ^ (n as u64) << 16);
        constant(&[x, y, y ^ 1 << 50, x ^ 1 << 50][..if wide { 4 } else { 2 }])
    };
    let from = |k: i64, wide: bool| simd(SimdOp::Load, Lanes::I64, wide, vec![int(AT + 16 * k)]);
    let mut done = Vec::new();
    for s in Simd::all().filter(|s| (s.lanes, s.wide) == (lanes, wide)) {
        let (params, ret) = s.signature();
        let last = i64::from(lanes.count()) * if wide { 2 } else { 1 } - 1;
        let places = if matches!(s.op, SimdOp::Get | SimdOp::Set) { 0..=last } else { 3..=3 };
        for (k, n) in
            (0..params.len()).filter(|k| matches!(params[*k], Ty::V128 | Ty::V256)).flat_map(|k| places.clone().map(move |n| (k, n)))
        {
            let args: Vec<Expr> = params
                .iter()
                .enumerate()
                .map(|(i, ty)| match ty {
                    Ty::V128 | Ty::V256 if i == k => of(done.len(), *ty == Ty::V256),
                    Ty::V128 | Ty::V256 => from(i as i64, *ty == Ty::V256),
                    Ty::I64 if s.op == SimdOp::Store => int(OUT),
                    Ty::I64 if i == 1 => int(n),
                    Ty::F64 => prim(PrimOp::FLoad, vec![int(AT)]),
                    _ => load64(int(AT)),
                })
                .collect();
            done.push((prim(PrimOp::Simd(s), args), ret));
        }
    }
    let mut r = Rng(0xC0);
    // Ordinary floats, so that no result is a NaN, whose bits nothing says.
    let data = (0..2 * LIVE + 8).flat_map(|_| [1.5f32, -3.25, 0.5, 7.0][r.below(4)].to_le_bytes().repeat(2)).collect();
    let mut p = main_only(|fb| {
        let live: Vec<_> = (0..LIVE).map(|_| fb.fresh(Ty::V128)).collect();
        let mut out = int(0);
        for v in live.windows(2) {
            let sum = simd(SimdOp::Add, Lanes::I64, false, vec![Expr::Local(v[0]), Expr::Local(v[1])]);
            out = fb.seq(print(simd(SimdOp::Bits, Lanes::U8, false, vec![sum])), out);
        }
        // A call would empty the registers, so the results go into the memory first.
        let place = |k: usize| int(RESULTS + 32 * k as i64);
        for k in (0..4 * done.len()).rev() {
            out = fb.seq(print(load64(int(RESULTS + 8 * k as i64))), out);
        }
        for (k, (result, ret)) in done.into_iter().enumerate().rev() {
            let stored = match ret {
                Ty::Unit => fb.seq(result, store64(place(k), load64(int(OUT + 8)))),
                Ty::I64 => store64(place(k), result),
                Ty::F64 => prim(PrimOp::FStore, vec![place(k), result]),
                ret => simd(SimdOp::Store, Lanes::I64, ret == Ty::V256, vec![place(k), result]),
            };
            out = fb.seq(stored, out);
        }
        live.iter().rev().zip((0..LIVE).rev()).fold(out, |out, (v, k)| Expr::Let {
            local: *v,
            val: Box::new(from(k, false)),
            body: Box::new(out),
        })
    });
    p.data = vec![(AT, data)];
    p
}

/// An instruction does not always need all of a constant: a lane that another one replaces, or that is not taken, is not
/// in the code. `vow-validate` has to know that, or it refuses the program.
#[test]
fn constants_with_two_halves() {
    // Also ordinary floats, of both sizes, and places for a shuffle.
    let known = [[0x3FC0_0000_4060_0000, 0x4010_0000_3F80_0000], [0x0307_0105_0200_0604, 0x0B09_0C0A_0F0D_080E]];
    let shapes = Lanes::ALL.into_iter().flat_map(|l| [(l, false), (l, true)]);
    let programs: Vec<(String, Program)> =
        shapes.flat_map(|(l, wide)| known.map(|k| (format!("{l:?}, wide: {wide}, {:x}", k[0]), with_a_constant(l, wide, &k)))).collect();
    // What does not run here is made, since `vow-validate` looks at it then.
    for (_, p) in &programs {
        neon(p, Vectors::Auto);
        let other = [
            (Vectors::Avx2, Target::X86_64Linux),
            (Vectors::Auto, Target::X86_64Windows),
            (Vectors::Auto, Target::Arm64Windows),
            (Vectors::Avx2, Target::X86_64FreeBsd),
        ];
        for (vectors, target) in other {
            vow_backend::emit_native(p, &Options { vectors, ..Options::default() }, target).expect("emit");
        }
    }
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
    /// Loops over memory that become vector loops: a sum and a fill of integers, and floats times a number.
    loops: Option<[vow_ir::FuncId; 3]>,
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
    /// The function that is number `f` of `funs`: those of `loops` come before them.
    fn id(&self, f: usize) -> vow_ir::FuncId {
        vow_ir::FuncId((self.loops.map_or(0, |l| l.len()) + f) as u32)
    }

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
        if let (Some([sum, ..]), Kind::Int) = (self.loops, kind) {
            if self.r.chance(40) {
                return self.a_loop(fb, sum, Kind::Int, d);
            }
        }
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
        Some(call(self.id(f), args))
    }

    /// A call of one of `loops` with 32 to 95 turns; `last` is the kind of its last argument.
    fn a_loop(&mut self, fb: &mut Fb, f: vow_ir::FuncId, last: Kind, depth: u32) -> Expr {
        let at = PLACES[if last == Kind::Float { 2 } else { 0 }].1;
        let (from, n) = (self.expr(fb, Kind::Int, depth), self.expr(fb, Kind::Int, depth));
        let from = add(prim(PrimOp::And, vec![from, int(0xF8)]), int(at));
        let n = add(prim(PrimOp::And, vec![n, int(63)]), int(32));
        let x = self.expr(fb, last, depth);
        call(f, vec![int(0), n, from, x])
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
        if let Some([_, fill, scale]) = self.loops.filter(|_| self.r.chance(25)) {
            let (f, x) = if self.r.chance(50) { (fill, Kind::Int) } else { (scale, Kind::Float) };
            let one = self.a_loop(fb, f, x, 1);
            let rest = self.steps(fb, n - 1, last);
            return fb.seq(one, rest);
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

/// The functions of `Mixer::loops`: `f(i, n, from, x)` does the turns from `i` to `n` with the numbers of 8 bytes at `from`.
fn loops(pb: &mut ProgramBuilder) -> [vow_ir::FuncId; 3] {
    let at = |p: &[Expr]| add(p[2].clone(), mul(p[0].clone(), int(8)));
    let next = |p: &[Expr], x: Expr| vec![add(p[0].clone(), int(1)), p[1].clone(), p[2].clone(), x];
    let sum = pb.declare("sum", &[Ty::I64; 4], Ty::I64);
    pb.define(sum, |_, p| {
        let more = call(sum, next(p, add(p[3].clone(), load64(at(p)))));
        if_(lt(p[0].clone(), p[1].clone()), more, p[3].clone(), Ty::I64)
    });
    let fill = pb.declare("fill", &[Ty::I64; 4], Ty::Unit);
    pb.define(fill, |fb, p| {
        let more = fb.seq(store64(at(p), prim(PrimOp::Xor, vec![load64(at(p)), p[3].clone()])), call(fill, next(p, p[3].clone())));
        if_(lt(p[0].clone(), p[1].clone()), more, Expr::Unit, Ty::Unit)
    });
    let scale = pb.declare("scale", &[Ty::I64, Ty::I64, Ty::I64, Ty::F64], Ty::Unit);
    pb.define(scale, |fb, p| {
        let x = prim(PrimOp::FMul, vec![prim(PrimOp::FLoad, vec![at(p)]), p[3].clone()]);
        let more = fb.seq(prim(PrimOp::FStore, vec![at(p), x]), call(scale, next(p, p[3].clone())));
        if_(lt(p[0].clone(), p[1].clone()), more, Expr::Unit, Ty::Unit)
    });
    [sum, fill, scale]
}

/// `with_loops`: with calls of [`loops`] among the variables, which on ARM64 and with SSE2 write all registers for vectors.
fn random(seed: u64, with_loops: bool) -> Program {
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
    let loops = with_loops.then(|| loops(&mut pb));
    let mut m = Mixer { r, funs: Vec::new(), vars: Vec::new(), calls: 0, mix, ops: Simd::all().collect(), loops };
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
            let result = call(m.id(f), args);
            let one = m.shown(fb, kind, result);
            out = fb.seq(one, out);
        }
        out
    });
    let mut p = pb.finish(main);
    p.data = vec![(PLACES[0].1, data)];
    p
}

/// Branches whose two sides differ only in a vector: `a64twins.rs` leaves one side where a conditional move can
/// tell it the value, and there is none for vectors.
#[test]
fn sides_that_differ_in_a_vector() {
    let mut programs = Vec::new();
    for wide in [false, true] {
        for lanes in [Lanes::I64, Lanes::F64] {
            let ty = if wide { Ty::V256 } else { Ty::V128 };
            let load = move |at: i64| simd(SimdOp::Load, lanes, wide, vec![int(at)]);
            let mut pb = ProgramBuilder::new();
            // Stores one of two vectors, and gives back the sum of a third one and one of two.
            let f = pb.func("f", &[Ty::I64, ty, ty, ty], ty, |fb, p| {
                let stored = |v: &Expr| simd(SimdOp::Store, lanes, wide, vec![int(2048), v.clone()]);
                let one = if_(lt(p[0].clone(), int(3)), stored(&p[1]), stored(&p[2]), Ty::Unit);
                let sum = |v: &Expr| simd(SimdOp::Add, lanes, wide, vec![p[3].clone(), v.clone()]);
                let two = if_(lt(int(1), p[0].clone()), sum(&p[2]), sum(&p[1]), ty);
                fb.seq(one, two)
            });
            // The compiler knows neither the number nor the vectors.
            let step = pb.declare("step", &[Ty::I64], Ty::I64);
            pb.define(step, |fb, p| {
                let from = |k: i64| simd(SimdOp::Load, lanes, wide, vec![add(int(AT + 32 * k), mul(p[0].clone(), int(8)))]);
                let shown = show(fb, call(f, vec![p[0].clone(), from(0), from(1), from(2)]), lanes, wide);
                let kept = show(fb, load(2048), lanes, wide);
                let both = fb.seq(shown, kept);
                let next = fb.seq(both, call(step, vec![add(p[0].clone(), int(1))]));
                if_(lt(p[0].clone(), int(5)), next, int(0), Ty::I64)
            });
            let main = pb.func("main", &[], Ty::I64, |_, _| call(step, vec![int(0)]));
            let mut p = pb.finish(main);
            p.data = vec![(AT, (0..20).flat_map(|k| (f64::from(k) * 1.5 + 1.0).to_le_bytes()).collect())];
            programs.push((format!("{lanes:?}, wide: {wide}"), p));
        }
    }
    compare_all(&programs);
}

/// Functions that compute each word of a vector from the same word of others and from numbers, which `--no-simd` does word by
/// word: they call each other and functions of numbers, and choose by a number. The last one is none of them, as it
/// looks at the lanes from a place that the vector decides.
#[test]
fn functions_that_work_word_by_word() {
    let mut programs = Vec::new();
    for wide in [false, true] {
        let ty = if wide { Ty::V256 } else { Ty::V128 };
        let v = move |op, lanes, args| simd(op, lanes, wide, args);
        let mut pb = ProgramBuilder::new();
        let eight = pb.func("eight", &[Ty::I64], Ty::I64, |_, p| mul(p[0].clone(), int(0x0101_0101_0101_0101)));
        let all = pb.func("all", &[Ty::I64], ty, |_, p| v(SimdOp::Splat, Lanes::I64, vec![call(eight, vec![p[0].clone()])]));
        let high = pb.func("high", &[ty, Ty::I64], ty, |fb, p| {
            let sum = v(SimdOp::Add, Lanes::I64, vec![p[0].clone(), call(all, vec![p[1].clone()])]);
            fb.let_(ty, sum, |_, sum| {
                let less = v(SimdOp::Lt, Lanes::U8, vec![p[0].clone(), sum.clone()]);
                v(SimdOp::Select, Lanes::U8, vec![less, v(SimdOp::ShrU, Lanes::I16, vec![sum.clone(), p[1].clone()]), sum])
            })
        });
        let mixed = pb.func("mixed", &[Ty::I64, ty, ty], ty, |_, p| {
            let one = call(high, vec![v(SimdOp::Xor, Lanes::I64, vec![p[1].clone(), p[2].clone()]), p[0].clone()]);
            let two = v(SimdOp::SubSat, Lanes::U8, vec![call(high, vec![p[2].clone(), int(7)]), p[1].clone()]);
            if_(lt(p[0].clone(), int(3)), one, two, ty)
        });
        let turned = pb.func("turned", &[ty, ty], ty, |_, p| {
            let low = call(mixed, vec![int(1), p[0].clone(), p[1].clone()]);
            v(SimdOp::Shuffle, Lanes::U8, vec![call(high, vec![low, int(2)]), v(SimdOp::ShrU, Lanes::U8, vec![p[1].clone(), int(4)])])
        });
        // The compiler knows neither the number nor the vectors.
        let step = pb.declare("step", &[Ty::I64], Ty::I64);
        pb.define(step, |fb, p| {
            let from = |k: i64| v(SimdOp::Load, Lanes::I64, vec![add(int(AT + 40 * k), mul(p[0].clone(), int(8)))]);
            let one = show(fb, call(mixed, vec![p[0].clone(), from(0), from(1)]), Lanes::I64, wide);
            let two = show(fb, call(turned, vec![from(1), from(0)]), Lanes::I64, wide);
            let both = fb.seq(one, two);
            let next = fb.seq(both, call(step, vec![add(p[0].clone(), int(1))]));
            if_(lt(p[0].clone(), int(9)), next, int(0), Ty::I64)
        });
        let main = pb.func("main", &[], Ty::I64, |_, _| call(step, vec![int(0)]));
        let mut p = pb.finish(main);
        let mut r = Rng(17);
        p.data = vec![(AT, (0..32).flat_map(|_| edge(&mut r, Lanes::U8).wrapping_mul(0x0102_0408_1020_4081).to_le_bytes()).collect())];
        programs.push((format!("wide: {wide}"), p));
    }
    compare_all(&programs);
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
    let programs: Vec<(String, Program)> = (0..400).map(|s| (format!("seed {s}"), random(s, false))).collect();
    compare_all(&programs);
}

/// The same with vectors that live on while a loop over memory, which has vector instructions of its own, runs.
#[test]
fn random_programs_with_vectors_around_vector_loops() {
    let programs: Vec<(String, Program)> = (0..200).map(|s| (format!("seed {s} with loops"), random(s, true))).collect();
    compare_all(&programs);
}

/// Prints the 8 words of memory from `at` on.
fn words(fb: &mut Fb, at: Expr) -> Expr {
    (0..8).rev().fold(Expr::Unit, |out, k| fb.seq(print(load64(add(at.clone(), int(8 * k)))), out))
}

/// The first and the last 16 or 32 bytes of the memory, before and after it grows, at addresses that the compiler knows and
/// does not know: what is next to them stays.
#[test]
fn the_ends_of_the_memory() {
    let mut programs = Vec::new();
    for wide in [false, true] {
        let size = if wide { 32 } else { 16 };
        for known in [false, true] {
            let p = main_only(|fb| {
                let mut out = int(0);
                for grow in [65536, 0] {
                    let end = if known { int(INITIAL_MEMORY + grow) } else { mem_size() };
                    for (from, seen) in [(int(0), int(0)), (sub(end.clone(), int(size)), sub(end.clone(), int(64)))] {
                        let v = simd(SimdOp::Load, Lanes::U8, wide, vec![from.clone()]);
                        let v = simd(SimdOp::Add, Lanes::U8, wide, vec![v, simd(SimdOp::Splat, Lanes::U8, wide, vec![int(7 + size)])]);
                        let write = simd(SimdOp::Store, Lanes::U8, wide, vec![from, v]);
                        let shown = words(fb, seen);
                        let both = fb.seq(write, shown);
                        out = fb.seq(both, out);
                    }
                    if grow == 65536 {
                        out = fb.seq(print(mem_grow(int(65536))), out);
                    }
                }
                out
            });
            programs.push((format!("wide: {wide}, known: {known}"), p));
        }
    }
    compare_all(&programs);
}

/// With checks an access of which any byte is outside of the memory ends the program.
#[test]
fn vectors_that_leave_the_memory() {
    let mut programs = Vec::new();
    for wide in [false, true] {
        let size = if wide { 32 } else { 16 };
        for at in [
            INITIAL_MEMORY - size + 1,
            INITIAL_MEMORY - 1,
            INITIAL_MEMORY,
            -1,
            -size,
            i64::MIN,
            i64::MAX,
            i64::MAX - size + 1,
            (1 << 32) + 8,
        ] {
            for known in [true, false] {
                let at = if known { int(at) } else { add(mem_size(), int(at.wrapping_sub(INITIAL_MEMORY))) };
                let load = main_only(|_| simd(SimdOp::Bits, Lanes::U8, wide, vec![simd(SimdOp::Load, Lanes::U8, wide, vec![at.clone()])]));
                let store = main_only(|fb| {
                    let v = simd(SimdOp::Splat, Lanes::U8, wide, vec![int(1)]);
                    fb.seq(simd(SimdOp::Store, Lanes::U8, wide, vec![at.clone(), v]), int(0))
                });
                programs.extend([(format!("a load at {at:?}, wide: {wide}"), load), (format!("a store at {at:?}, wide: {wide}"), store)]);
            }
        }
    }
    in_both_modes(|| {
        let modules: Vec<Vec<u8>> = programs.iter().map(|(_, p)| emit_wasm(p).unwrap()).collect();
        let wasm = run_wasm_batch(&modules);
        let mode = optimize();
        let elfs = parallel(&programs, |(_, p)| emit_executable_with(p, mode).unwrap());
        let ran = parallel(&elfs, |elf| run_elf(elf).err());
        for (((name, p), wasm), elf) in programs.iter().zip(wasm).zip(ran) {
            assert!(vow_backend::interpret(p, FUEL).is_err(), "{name}");
            assert!(wasm.is_err(), "{name}: {wasm:?}");
            assert!(elf.as_ref().is_some_and(|e| e.contains("signal")), "{name}: {elf:?}");
        }
    });
}

/// Loops whose vectors are at a base and an index with a constant, around the limits of what one instruction holds: on
/// ARM64 a multiple of 16 below 65536, or any number from -256 to 255, and an index times 1 or 16.
#[test]
fn addresses_of_vectors_in_loops() {
    const CONSTANTS: [i64; 22] =
        [0, 1, 8, 15, 16, 24, 32, 240, 255, 256, 257, 4080, 4095, 4096, 32752, 32768, 65488, 65504, 65505, 65519, 65520, 65536];
    let mut r = Rng(0xADD);
    let mut programs = Vec::new();
    for k in 0..60 {
        let mut pb = ProgramBuilder::new();
        // A step of the index, and what it is multiplied with.
        let scale = [1, 2, 4, 8, 16, 32][r.below(6)];
        let below = r.chance(50);
        let one = |r: &mut Rng| {
            let c = CONSTANTS[r.below(CONSTANTS.len())];
            (if below { -c } else { c }, r.chance(40), r.chance(35))
        };
        let accesses: Vec<(i64, bool, bool)> = (0..1 + r.below(5)).map(|_| one(&mut r)).collect();
        let f = pb.declare("f", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
        pb.define(f, |fb, p| {
            let mut e = Expr::Unit;
            for (c, wide, store) in accesses.iter().rev() {
                let index = if scale == 1 { p[0].clone() } else { mul(p[0].clone(), int(scale)) };
                let at = add(add(p[1].clone(), index), int(*c));
                let v = simd(SimdOp::Load, Lanes::I16, *wide, vec![at.clone()]);
                let act = if *store {
                    let x = simd(SimdOp::Splat, Lanes::I16, *wide, vec![add(p[0].clone(), int(*c))]);
                    simd(SimdOp::Store, Lanes::I16, *wide, vec![at, simd(SimdOp::Add, Lanes::I16, *wide, vec![v, x])])
                } else {
                    print(simd(SimdOp::Bits, Lanes::I16, *wide, vec![v]))
                };
                e = fb.seq(act, e);
            }
            let next = fb.seq(e, call(f, vec![add(p[0].clone(), int(1)), p[1].clone(), p[2].clone()]));
            if_(lt(p[0].clone(), p[2].clone()), next, p[0].clone(), Ty::I64)
        });
        // A hash of the memory.
        let hash = pb.declare("hash", &[Ty::I64, Ty::I64], Ty::I64);
        pb.define(hash, |_, p| {
            let sum = add(mul(p[1].clone(), int(0x0100_0000_01B3)), load64(p[0].clone()));
            if_(lt(p[0].clone(), int(3 * 65536)), call(hash, vec![add(p[0].clone(), int(8)), sum]), p[1].clone(), Ty::I64)
        });
        // The base is read from the memory. Below it and above it there are 65536 bytes and more.
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            let ran = print(call(f, vec![int(0), load64(int(AT)), int(9)]));
            let shown = fb.seq(print(call(hash, vec![int(0), int(0)])), int(0));
            fb.seq(ran, shown)
        });
        let mut p = pb.finish(main);
        let base = if below { 2 * 65536 + 1024 } else { 65536 + r.below(512) as i64 };
        let bytes = |r: &mut Rng| (0..4096).flat_map(|_| r.next().to_le_bytes()).collect::<Vec<u8>>();
        p.data =
            vec![(AT, base.to_le_bytes().to_vec()), (65536, bytes(&mut r)), (2 * 65536 - 4096, bytes(&mut r)), (3 * 65536 + 1024, vec![1])];
        programs.push((format!("{k}: times {scale}, {accesses:?}"), p));
    }
    compare_all(&programs);
}

/// So many vectors at the same time that some of their places on the stack are further away than one instruction reaches.
#[test]
fn a_large_frame_of_vectors() {
    /// `n` vectors that are all needed behind a call, from the last one to the first.
    struct Many {
        n: usize,
        wide: bool,
        mix: vow_ir::FuncId,
        vars: Vec<Expr>,
    }
    impl Many {
        fn ty(&self) -> Ty {
            if self.wide {
                Ty::V256
            } else {
                Ty::V128
            }
        }

        fn made(&mut self, fb: &mut Fb, p: &[Expr]) -> Expr {
            let k = self.vars.len();
            if k == self.n {
                let called = print(call(self.mix, vec![p[0].clone(), p[1].clone()]));
                let last = self.vars.pop().expect("some");
                let sum = self.sum(fb, last);
                return fb.seq(called, sum);
            }
            let v = simd(SimdOp::Splat, Lanes::I32, self.wide, vec![mul(p[0].clone(), int(2 * k as i64 + 1))]);
            fb.let_(self.ty(), v, |fb, v| {
                self.vars.push(v);
                self.made(fb, p)
            })
        }

        fn sum(&mut self, fb: &mut Fb, so_far: Expr) -> Expr {
            if self.vars.is_empty() {
                return so_far;
            }
            let some = self.vars.split_off(self.vars.len().saturating_sub(16));
            let next = some.into_iter().rev().fold(so_far, |x, v| simd(SimdOp::Sub, Lanes::I32, self.wide, vec![v, x]));
            fb.let_(self.ty(), next, |fb, x| self.sum(fb, x))
        }
    }
    let many = |n: usize, wide: bool| {
        let mut pb = ProgramBuilder::new();
        let mix = pb.func("mix", &[Ty::I64, Ty::F64], Ty::I64, |fb, p| {
            fb.seq(print(bits(prim(PrimOp::FMul, vec![p[1].clone(), p[1].clone()]))), add(p[0].clone(), int(1)))
        });
        let mut all = Many { n, wide, mix, vars: Vec::new() };
        let f = pb.func("f", &[Ty::I64, Ty::F64], all.ty(), |fb, p| all.made(fb, p));
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            let shown = show(fb, call(f, vec![load64(int(AT)), float(1.25)]), Lanes::I32, wide);
            fb.seq(shown, int(0))
        });
        let mut p = pb.finish(main);
        p.data = vec![(AT, 12345i64.to_le_bytes().to_vec())];
        (format!("{n}, wide: {wide}"), p)
    };
    compare_all(&[many(40, true), many(300, false), many(1050, true)]);
}

#[test]
fn random_programs_with_vectors_for_every_target() {
    built_for_all(&(0..200).map(|s| (format!("seed {s}"), random(s, s % 2 == 1))).collect::<Vec<_>>());
}

/// `VOW_SEEDS=FROM..TO cargo test --release … -- --ignored`
#[test]
#[ignore = "as many as asked for"]
fn more_random_programs_with_vectors_for_every_target() {
    built_for_all(&seeds().map(|s| (format!("seed {s}"), random(s, s % 2 == 1))).collect::<Vec<_>>());
}

/// `VOW_SEEDS=FROM..TO cargo test --release … -- --ignored`
#[test]
#[ignore = "as many as asked for"]
fn more_random_programs_with_vectors() {
    let seeds: Vec<u64> = seeds().collect();
    for some in seeds.chunks(500) {
        let programs: Vec<(String, Program)> = some.iter().map(|s| (format!("seed {s}"), random(*s, s % 2 == 1))).collect();
        compare_all(&programs);
    }
}
