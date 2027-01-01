//! The division of 128 bits by 64 (`wide.rs`): for x86-64 the function `u64.quotient` of the library is the instruction `div`. The interpreter and
//! the other targets run the body, which here takes one bit after the other. So both are compared with each other, and with Rust.

mod common;
use common::vectors::{native, neon};
use common::*;
use vow_backend::Vectors;

fn two(op: PrimOp, a: Expr, b: Expr) -> Expr {
    prim(op, vec![a, b])
}

/// `a < b` without sign.
fn below(a: Expr, b: Expr) -> Expr {
    lt(two(PrimOp::Xor, a, int(i64::MIN)), two(PrimOp::Xor, b, int(i64::MIN)))
}

fn or(a: Expr, b: Expr) -> Expr {
    two(PrimOp::Or, a, b)
}

/// The function with a body that shifts one bit of `low` after the other into what is left.
fn division(pb: &mut ProgramBuilder) -> FuncId {
    let bits = pb.declare("bits", &[Ty::I64; 4], Ty::I64);
    pb.define(bits, |fb, p| {
        let (left, low, d, n) = (p[0].clone(), p[1].clone(), p[2].clone(), p[3].clone());
        let more = or(two(PrimOp::Shl, left.clone(), int(1)), two(PrimOp::ShrU, low.clone(), int(63)));
        let next = fb.let_(Ty::I64, more, |fb, more| {
            // The bit that the shift lost counts too.
            let fits = or_bool(lt(left, int(0)), le_unsigned(d.clone(), more.clone()));
            fb.let_(Ty::Bool, fits, |_, fits| {
                let left = if_(fits.clone(), sub(more.clone(), d.clone()), more, Ty::I64);
                let low = or(two(PrimOp::Shl, low, int(1)), if_(fits, int(1), int(0), Ty::I64));
                call(bits, vec![left, low, d, sub(n.clone(), int(1))])
            })
        });
        if_(eq(n.clone(), int(0)), p[1].clone(), next, Ty::I64)
    });
    pb.func("u64.quotient", &[Ty::I64; 3], Ty::I64, |_, p| call(bits, vec![p[0].clone(), p[1].clone(), p[2].clone(), int(64)]))
}

fn or_bool(a: Expr, b: Expr) -> Expr {
    if_(a, boolean(true), b, Ty::Bool)
}

fn le_unsigned(a: Expr, b: Expr) -> Expr {
    if_(below(b, a), boolean(false), boolean(true), Ty::Bool)
}

const EDGES: [u64; 14] = [
    0,
    1,
    2,
    3,
    10,
    0x7FFF_FFFF,
    0x8000_0000,
    0xFFFF_FFFF,
    0x1_0000_0000,
    0xDE0_B6B3_A764_0000,
    0x7FFF_FFFF_FFFF_FFFF,
    0x8000_0000_0000_0000,
    0xFFFF_FFFF_0000_0001,
    0xFFFF_FFFF_FFFF_FFFF,
];

const A: i64 = 4096;

/// Every number of the list by every other one, where the quotient fits.
#[test]
fn quotients_at_the_borders() {
    let mut rows = Vec::new();
    for d in EDGES {
        for high in EDGES.into_iter().chain([d.wrapping_sub(1), d / 2]).filter(|h| *h < d) {
            for low in EDGES {
                rows.push([high, low, d]);
            }
        }
    }
    let want = rows.iter().fold(0i64, |h, [high, low, d]| {
        let n = u128::from(*high) << 64 | u128::from(*low);
        h.wrapping_mul(0x1_0000_01B3) ^ u64::try_from(n / u128::from(*d)).expect("it fits") as i64
    });
    let mut pb = ProgramBuilder::new();
    let wide = division(&mut pb);
    let all = pb.declare("all", &[Ty::I64; 2], Ty::I64);
    let end = A + 24 * rows.len() as i64;
    pb.define(all, |_, p| {
        let at = |k| load64(add(p[0].clone(), int(k)));
        let q = call(wide, vec![at(0), at(8), at(16)]);
        let next = call(all, vec![add(p[0].clone(), int(24)), two(PrimOp::Xor, mul(p[1].clone(), int(0x1_0000_01B3)), q)]);
        if_(lt(p[0].clone(), int(end)), next, p[1].clone(), Ty::I64)
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let sum = print(call(all, vec![int(A), int(0)]));
        fb.seq(sum, int(0))
    });
    let mut p = pb.finish(main);
    p.data = vec![(A, rows.iter().flatten().flat_map(|w| w.to_le_bytes()).collect())];
    expect("the borders", p, &[want], 0);
}

/// A random loop of divisions between products, shifts and other divisions, which want the same registers, with more or fewer values alive.
fn program(seed: u64) -> Program {
    let mut rng = Rng(seed);
    let mut pb = ProgramBuilder::new();
    let wide = division(&mut pb);
    let n = [2, 3, 5, 9, 16][rng.below(5)];
    let turns = 1 + rng.below(12) as i64;
    let turn = pb.declare("turn", &vec![Ty::I64; n + 1], Ty::I64);
    let starts: Vec<i64> = (0..n).map(|_| edge(&mut rng)).collect();
    pb.define(turn, |fb, p| {
        let mut have = p[1..].to_vec();
        let mut steps: Vec<(LocalId, Expr)> = Vec::new();
        for _ in 0..2 + rng.below(9) {
            let one = |rng: &mut Rng| if rng.chance(15) { int(edge(rng)) } else { have[rng.below(have.len())].clone() };
            let (a, b, c) = (one(&mut rng), one(&mut rng), one(&mut rng));
            let x = match rng.below(9) {
                0..=3 => {
                    // `c` or a part of it, never 0, and what is above it is made less.
                    let k = [0, 0, 1, 31, 32, 60][rng.below(6)];
                    let d = fb.fresh(Ty::I64);
                    let by = if rng.chance(25) { int(edge(&mut rng) | 1) } else { or(two(PrimOp::ShrU, c, int(k)), int(1)) };
                    steps.push((d, by));
                    let d = Expr::Local(d);
                    let high = match rng.below(3) {
                        0 => int(0),
                        _ => sub(d.clone(), int(1)),
                    };
                    let there = call(wide, vec![a.clone(), b.clone(), d.clone()]);
                    let q = if_(below(a, d.clone()), there, call(wide, vec![high, b.clone(), d.clone()]), Ty::I64);
                    if rng.chance(50) {
                        let l = fb.fresh(Ty::I64);
                        steps.push((l, q));
                        // The rest.
                        sub(b, mul(Expr::Local(l), d))
                    } else {
                        q
                    }
                }
                4 => two(PrimOp::MulHigh, a, b),
                5 => two([PrimOp::Shl, PrimOp::ShrU, PrimOp::ShrS][rng.below(3)], a, b),
                6 => two([PrimOp::Div, PrimOp::Rem][rng.below(2)], a, or(b, int(1))),
                7 => mul(a, b),
                _ => two([PrimOp::Add, PrimOp::Sub, PrimOp::Xor][rng.below(3)], a, b),
            };
            let l = fb.fresh(Ty::I64);
            steps.push((l, x));
            have.push(Expr::Local(l));
        }
        let mut next = vec![add(p[0].clone(), int(1))];
        next.extend((0..n).map(|k| if rng.chance(40) { p[k + 1].clone() } else { have[rng.below(have.len())].clone() }));
        let mut end = int(0);
        for x in have.iter().rev().take(12) {
            end = fb.seq(print(x.clone()), end);
        }
        let stops = le(int(turns), p[0].clone());
        steps.into_iter().rev().fold(if_(stops, end, call(turn, next), Ty::I64), |body, (local, val)| Expr::Let {
            local,
            val: Box::new(val),
            body: Box::new(body),
        })
    });
    let main = pb.func("main", &[], Ty::I64, |_, _| {
        let mut args = vec![int(0)];
        args.extend(starts.iter().map(|x| int(*x)));
        call(turn, args)
    });
    pb.finish(main)
}

fn edge(rng: &mut Rng) -> i64 {
    let r = rng.next();
    match r >> 62 {
        0 => EDGES[r as usize % EDGES.len()] as i64,
        1 => (r >> (r & 63)) as i64,
        _ => r as i64,
    }
}

fn programs(n: u64) -> Vec<(String, Program)> {
    let wanted = if std::env::var_os("VOW_SEEDS").is_some() { seeds() } else { 0..n };
    wanted.map(|s| (format!("wide {s}"), program(s))).collect()
}

#[test]
fn divisions_in_random_loops() {
    let programs = programs(160);
    // Sums that end the program too, but not in the body of the division, which the instruction does not have.
    let stopping = programs.iter().enumerate().step_by(4).map(|(i, (name, p))| {
        let mut stops = with_stops(p, &mut Rng(i as u64));
        stops.funcs[..2].clone_from_slice(&p.funcs[..2]);
        (format!("{name}, with stops"), stops)
    });
    let all: Vec<(String, Program)> = programs.iter().cloned().chain(stopping).collect();
    // `check_all` makes such programs itself where it gets many.
    all.chunks(99).for_each(|some| drop(check_all(some)));
    built_for_all(&programs[..programs.len().min(60)]);
}

/// One division whose operands nobody knows.
fn single() -> Program {
    let mut pb = ProgramBuilder::new();
    let wide = division(&mut pb);
    let main = pb.func("main", &[], Ty::I64, |_, _| call(wide, vec![load64(int(A)), load64(int(A + 8)), load64(int(A + 16))]));
    let mut p = pb.finish(main);
    p.data = vec![(A, [5u64, 7, 1 << 40].iter().flat_map(|w| w.to_le_bytes()).collect())];
    p
}

/// x86-64 has the instruction and nothing of the body, with and without the optimiser, and ARM64 has the body.
#[test]
fn the_instruction_takes_the_place_of_the_body() {
    check("one division", single());
    let mut without = single();
    without.funcs[1].name = "another".into();
    let divides = |code: &[u8]| code.windows(3).filter(|w| matches!(w[0], 0x48 | 0x49) && w[1] == 0xF7 && w[2] & 0xF8 == 0xF0).count();
    let (code, body) = (native(&single(), Vectors::Base), native(&without, Vectors::Base));
    // The runtime of a system may have some of its own.
    assert_eq!(divides(&code), divides(&body) + 1);
    let plain =
        |p: &Program| vow_backend::emit_native(p, &Options { optimize: false, ..Options::default() }, Target::X86_64Linux).expect("emit");
    assert_eq!(divides(&plain(&single())), divides(&plain(&without)) + 1);
    assert_eq!(neon(&single(), Vectors::Auto), neon(&without, Vectors::Auto));
}

/// One mistake of the compiler at one place: the validator finds it where it changes what the program prints.
#[cfg(all(debug_assertions, target_arch = "x86_64"))]
#[test]
fn the_validator_finds_mistakes_in_divisions() {
    use vow_backend::faults::{count_of, Case, Fault};
    let cases: Vec<Case> = programs(60)
        .into_iter()
        .map(|(name, program)| {
            let run = interp_session(&program, &[("main", vec![])], None).expect("interpret");
            Case { name, program, checks: false, right: (run.output, run.exits[0].status()) }
        })
        .collect();
    let run = |elf: &[u8]| run_elf_timeout(elf, std::time::Duration::from_secs(5));
    let faults = [Fault::Swap, Fault::Operand, Fault::Missing, Fault::Nothing, Fault::Register];
    parallel(&faults, |fault| {
        let count = count_of(*fault, &cases, host(), 40, &run);
        assert!(count.wrong >= 5 && 100 * count.found >= 95 * count.wrong, "{}", count.report);
    });
}
