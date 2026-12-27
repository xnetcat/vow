//! Loops that count and add up, with sums that stop the program if they do not fit, which start near the numbers where that makes a
//! difference: random ones with fixed seeds, on the interpreter and all backends in all modes. They have the forms for which
//! `range/room.rs` puts a loop without tests behind a test of the first numbers. `VOW_SEEDS=from..to` runs others:
//! `cargo test -p vow-backend --test room -- --ignored`.

mod common;
use common::*;

use std::primitive::i64 as I;

const NUMBERS: i64 = 8192;
const BYTES: i64 = 1 << 16;
const TEXT: i64 = 1 << 21;
/// The first value of the counter, its limit, and the first values of the sums.
const INPUTS: usize = 4;
/// How many such rows one program tries, if it has a loop around everything.
const ROWS: usize = 40;
type Row = [i64; INPUTS];

fn and(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::And, vec![a, b])
}

/// Where the rows are, behind their number.
const ROW: i64 = NUMBERS + 8;

fn numbers(rows: &[Row]) -> (i64, Vec<u8>) {
    let all = std::iter::once(rows.len() as i64).chain(rows.iter().flatten().copied());
    (NUMBERS, all.flat_map(i64::to_le_bytes).collect())
}

/// Whether the program ends, or stops because a sum does not fit; `None` if a counter that wraps round goes on for too long.
fn outcome(p: &Program) -> Option<bool> {
    let mut it = Interpreter::new(p).expect("a program that the interpreter takes");
    it.set_fuel(100_000);
    it.run_main().ok().map(|end| matches!(end, Exit::Return(_)))
}

struct Gen {
    rng: Rng,
    up: bool,
    /// How far the counter moves in a round, and the least and the most that is added to each sum.
    step: i64,
    adds: [(i64, i64); 2],
}

impl Gen {
    fn pick<T: Clone>(&mut self, of: &[T]) -> T {
        of[self.rng.below(of.len())].clone()
    }

    fn stop(&mut self, op: PrimOp, a: Expr, b: Expr) -> Expr {
        prim(op, vec![a, b, int(TEXT + 64 * self.rng.below(3) as i64)])
    }

    /// What is added to sum `k` in round `i`, and between which numbers it lies.
    fn part(&mut self, i: &Expr) -> (Expr, (i64, i64)) {
        let place = add(int(BYTES), and(i.clone(), int(255)));
        let byte = prim(PrimOp::Load8, vec![place]);
        match self.rng.below(8) {
            0 => {
                let c = self.pick(&[1, 1, 2, -1, 1000, -7, 1 << 20, 1 << 40, -(1 << 33), 1 << 57, 1 << 60, -(1 << 58)]);
                (int(c), (c, c))
            }
            1 | 2 => (if_(eq(byte, int(7)), int(1), int(0), Ty::I64), (0, 1)),
            3 => (if_(lt(byte, int(100)), int(3), int(-5), Ty::I64), (-5, 3)),
            4 => (prim(PrimOp::Shl, vec![byte, int(20)]), (0, 255 << 20)),
            5 => (sub(byte, int(128)), (-128, 127)),
            // A few rounds are enough for it not to fit.
            6 => (prim(PrimOp::Shl, vec![byte, int(52)]), (0, 255 << 52)),
            _ => (byte, (0, 255)),
        }
    }

    /// The next value of sum `k`, with one or two tests, or none on one side of an `if`.
    fn next(&mut self, k: usize, i: &Expr, s: &Expr) -> Expr {
        let (part, (lo, hi)) = self.part(i);
        self.adds[k] = (lo.min(0), hi.max(0));
        match self.rng.below(7) {
            0 => {
                self.adds[k] = (-hi.max(0), -lo.min(0));
                self.stop(PrimOp::SubOrStop, s.clone(), part)
            }
            1 => self.stop(PrimOp::AddOrStop, part, s.clone()),
            2 => {
                let c = self.pick(&[1, -1, 50]);
                self.adds[k] = (lo.min(0).saturating_add(c.min(0)), hi.max(0).saturating_add(c.max(0)));
                let first = self.stop(PrimOp::AddOrStop, s.clone(), part);
                self.stop(PrimOp::AddOrStop, first, int(c))
            }
            3 => {
                let byte = prim(PrimOp::Load8, vec![add(int(BYTES + 9), and(i.clone(), int(255)))]);
                let sum = self.stop(PrimOp::AddOrStop, s.clone(), part);
                if_(lt(byte, int(128)), sum, s.clone(), Ty::I64)
            }
            // A large number that comes and goes in the round.
            4 => {
                let c = self.pick(&[1 << 61, 1 << 62, I::MAX - 5, -(1 << 62), I::MIN + 1000]);
                let first = self.stop(PrimOp::AddOrStop, s.clone(), int(c));
                let back = self.stop(PrimOp::SubOrStop, first, int(c));
                self.stop(PrimOp::AddOrStop, back, part)
            }
            _ => self.stop(PrimOp::AddOrStop, s.clone(), part),
        }
    }

    /// The first value of a sum that changes by numbers from `lo` to `hi` in each of `turns` rounds.
    fn start(&mut self, (lo, hi): (i64, i64), turns: i64) -> i64 {
        let by = self.rng.below(5) as i64 - 2;
        let some = [0, 1, turns / 2, turns - 1, turns, turns + 1][self.rng.below(6)].max(0);
        match self.rng.below(8) {
            0..=2 if hi > 0 => (I::MAX - hi.saturating_mul(some)).saturating_add(by),
            0..=2 => (I::MIN - lo.saturating_mul(some)).saturating_add(by),
            3 if lo < 0 => (I::MIN - lo.saturating_mul(some)).saturating_add(by),
            4 => self.pick(&[I::MAX, I::MIN]).saturating_add(by),
            5 => (1i64 << (31 + self.rng.below(32))).saturating_add(by),
            6 => -(1i64 << (31 + self.rng.below(32))) + by.abs(),
            _ => by,
        }
    }

    /// Numbers to start with, near those where something stops.
    fn row(&mut self, turns: i64, ahead: i64) -> Row {
        let g = self;
        let far = turns.saturating_mul(g.step).saturating_add(ahead);
        // The limit, and from there back to where the counter starts.
        let limit = match g.rng.below(10) {
            0 => I::MAX,
            1 => I::MIN,
            2 => (1i64 << (31 + g.rng.below(32))) + g.rng.below(5) as i64 - 2,
            3 => -(1i64 << (31 + g.rng.below(32))),
            4 if g.up => I::MIN.saturating_add(far),
            4 => I::MAX - far,
            5 | 6 => far,
            7 => 0,
            _ => turns,
        };
        let first = if g.up { limit.saturating_sub(far) } else { limit.saturating_add(far) };
        let mut inputs = [first, limit, 0, 0];
        for k in 0..2 {
            let start = g.start(g.adds[k], turns);
            inputs[2 + k] = if g.rng.chance(35) { g.rng.below(3) as i64 } else { start };
        }
        inputs
    }

    /// What the program reads, first its numbers.
    fn data(&mut self, inputs: &[i64]) -> Vec<(i64, Vec<u8>)> {
        let bytes: Vec<u8> = (0..300).map(|_| [7, 7, 0, 255, 128, 100, 99, 1][self.rng.below(8)]).collect();
        let mut data = vec![(NUMBERS, inputs.iter().flat_map(|n| n.to_le_bytes()).collect()), (BYTES, bytes)];
        data.extend((0..3).map(|k| message(TEXT + 64 * k, &format!("{STOPPED}{k}\n"))));
        data
    }

    fn program(seed: u64, many: bool) -> Program {
        let rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let mut g = Gen { rng, up: true, step: 1, adds: [(0, 0); 2] };
        g.up = g.rng.chance(75);
        g.step = g.pick(&[1, 1, 1, 1, 2, 2, 3, 16, 1 << 58, 1 << 60]);
        let turns = g.pick(&[0, 1, 2, 7, 9, 40, 130]);
        let mut pb = ProgramBuilder::new();
        let run = pb.declare("run", &[Ty::I64; INPUTS], Ty::I64);
        let ahead = if g.rng.chance(25) { g.step.saturating_mul(1 + g.rng.below(3) as i64) } else { 0 };
        pb.define(run, |_, p| {
            let (i, n) = (&p[0], &p[1]);
            let by = if g.up { PrimOp::AddOrStop } else { PrimOp::SubOrStop };
            // Whether the next one fits is not known where the test looks ahead.
            let counted = if g.rng.chance(60) {
                g.stop(by, i.clone(), int(g.step))
            } else {
                add(i.clone(), int(if g.up { g.step } else { -g.step }))
            };
            let next = (0..2).map(|k| g.next(k, i, &p[2 + k])).collect::<Vec<_>>();
            let x = if ahead == 0 { i.clone() } else { add(i.clone(), int(if g.up { ahead } else { -ahead })) };
            // Some run away from their limit, until a sum stops them.
            let towards = g.up != (g.step > 1 << 50 && g.rng.chance(20));
            let on = match (towards, g.rng.below(2)) {
                (true, 0) => lt(x, n.clone()),
                (true, _) => le(x, n.clone()),
                (false, 0) => lt(n.clone(), x),
                (false, _) => le(n.clone(), x),
            };
            let result = prim(PrimOp::Xor, vec![p[2].clone(), mul(p[3].clone(), int(31))]);
            let result = add(result, i.clone());
            let again = call(run, [counted, n.clone()].into_iter().chain(next).collect());
            // Some go on for a while behind it.
            let behind = if g.rng.chance(20) { if_(eq(and(i.clone(), int(16)), int(0)), again.clone(), result, Ty::I64) } else { result };
            let whole = if_(on, again.clone(), behind, Ty::I64);
            // And some do not look in each round.
            if g.rng.chance(15) {
                let byte = prim(PrimOp::Load8, vec![add(int(BYTES + 20), and(i.clone(), int(255)))]);
                if_(lt(byte, int(100)), whole, again, Ty::I64)
            } else {
                whole
            }
        });
        let inputs = g.row(turns, ahead);
        let known: Vec<bool> = (0..INPUTS).map(|_| g.rng.chance(20)).collect();
        let args: Vec<Expr> = (0..INPUTS).map(|k| if known[k] { int(inputs[k]) } else { load64(int(NUMBERS + 8 * k as i64)) }).collect();
        if many {
            // Round `k` takes row `k`.
            let each = pb.declare("each", &[Ty::I64], Ty::Unit);
            pb.define(each, |fb, p| {
                let k = &p[0];
                let at = |i: usize| add(int(ROW + 8 * i as i64), mul(k.clone(), int(8 * INPUTS as i64)));
                let r = call(run, (0..INPUTS).map(|i| if known[i] { int(inputs[i]) } else { load64(at(i)) }).collect());
                let one = fb.let_(Ty::I64, r, |fb, r| fb.seq(print(r), call(each, vec![add(k.clone(), int(1))])));
                if_(lt(k.clone(), load64(int(NUMBERS))), one, Expr::Unit, Ty::Unit)
            });
            let main = pb.func("main", &[], Ty::I64, |fb, _| fb.seq(call(each, vec![int(0)]), int(3)));
            let mut p = pb.finish(main);
            let rows: Vec<Row> = (0..ROWS).map(|_| g.row(turns, ahead)).collect();
            p.data = g.data(&[]);
            // Those that end, and one that stops.
            let alone = |r: &Row| {
                let mut p = p.clone();
                p.data[0] = numbers(&[*r]);
                outcome(&p)
            };
            let ends: Vec<Option<bool>> = rows.iter().map(alone).collect();
            let of = |what: bool| rows.iter().zip(&ends).filter(move |(_, e)| **e == Some(what)).map(|(r, _)| *r);
            p.data[0] = numbers(&of(true).chain(of(false).take(1)).collect::<Vec<_>>());
            return p;
        }
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            let easy = call(run, vec![int(if g.up { 0 } else { 20 }), int(if g.up { 20 } else { 0 }), int(5), int(6)]);
            fb.let_(Ty::I64, easy, |fb, easy| {
                let shown = print(easy);
                let rest = fb.let_(Ty::I64, call(run, args), |fb, r| fb.seq(print(r), int(3)));
                fb.seq(shown, rest)
            })
        });
        let mut p = pb.finish(main);
        p.data = g.data(&inputs);
        p
    }
}

fn check(seeds: std::ops::Range<u64>, many: bool) -> Vec<Outcome> {
    let programs = seeds.map(|seed| (format!("seed {seed}"), Gen::program(seed, many)));
    let programs: Vec<_> = programs.filter(|(_, p)| many || outcome(p).is_some()).collect();
    check_all(&programs)
}

fn check_part(part: u64) {
    const SEEDS: u64 = 300;
    let ends = check(part * SEEDS..(part + 1) * SEEDS, false);
    let stopped = ends.iter().filter(|o| matches!(o.exit, Exit::Abort(_))).count();
    assert!(ends.len() > 200 && (40..ends.len() - 40).contains(&stopped), "{stopped} of {} stopped", ends.len());
}

#[test]
fn loops_with_and_without_room_0() {
    check_part(0);
}
#[test]
fn loops_with_and_without_room_1() {
    check_part(1);
}
#[test]
fn loops_with_and_without_room_2() {
    check_part(2);
}

/// The same loops around another one, with many numbers each: how many it were.
fn check_rows(seeds: std::ops::Range<u64>) -> usize {
    let lines = |o: &Outcome| o.output.iter().filter(|b| **b == b'\n').count();
    check(seeds, true).iter().map(lines).sum()
}

#[test]
fn many_numbers() {
    let rows = check_rows(0..120);
    assert!(rows > 1500, "{rows} rows");
}

#[test]
#[ignore]
fn chosen_seeds() {
    let seeds = seeds();
    let rows: usize = (seeds.start..seeds.end).step_by(250).map(|from| check_rows(from..seeds.end.min(from + 250))).sum();
    println!("{rows} rows");
}
