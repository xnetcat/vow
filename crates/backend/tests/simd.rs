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
    let ints = [0i64, 1, 2, 7, 15, 16, 17, 127, 128, 129, 254, 255, 256, 32767, 32768, 65535, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, -1, -2, -127, -128, -32768, i64::MIN, i64::MAX];
    let floats = [0.0, -0.0, 1.0, -1.5, 0.1, 3.0e10, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, f64::MAX, f64::MIN_POSITIVE, 5.0e-324, 1.0e-40, 1.4e-45, 3.5e38, 16777217.0];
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
