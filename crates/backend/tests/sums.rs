//! Small loops whose variables share sums, some of which nothing reads: random ones with fixed seeds, on the interpreter and
//! all backends in all modes. Each has a few sums that stop the program if they do not fit, and uses them again and again: as
//! the next value of two variables at once, on one side of an `if` where the other side keeps the variable, for their test
//! alone, and with an operand in memory. Those are the forms that `mopt::gate`, `mopt::join_checks` and `x86opt::fold_memory`
//! take apart. `VOW_SEEDS=from..to` runs others: `cargo test -p vow-backend --test sums -- --ignored`.

mod common;
use common::*;

const NUMBERS: i64 = 8192;
const TEXT: i64 = 1 << 21;
/// Numbers in memory that the optimiser does not know: the arguments, and behind them those that the sums use there.
const ARGS: usize = 2;
const WORDS: usize = 2;
const ENDS: [i64; 7] = [i64::MAX, i64::MAX - 1, i64::MIN, i64::MIN + 1, 1 << 62, -(1 << 62), 1 << 31];
const SMALL: [i64; 10] = [0, 1, 2, -1, 3, 7, 9, 18, 100, -83];

fn number(rng: &mut Rng, ends: u64) -> i64 {
    if rng.chance(ends) {
        ENDS[rng.below(ENDS.len())]
    } else {
        SMALL[rng.below(SMALL.len())]
    }
}

fn at(k: usize) -> Expr {
    int(NUMBERS + 8 * k as i64)
}

struct Gen {
    rng: Rng,
    /// The sums that this program uses more than once.
    sums: Vec<Expr>,
    run: FuncId,
    /// How many variables the loop has.
    vars: usize,
}

impl Gen {
    fn value(&mut self, known: &[Expr]) -> Expr {
        match self.rng.below(20) {
            0 => load64(at(ARGS + self.rng.below(WORDS))),
            1..=5 => int(number(&mut self.rng, 5)),
            _ => known[self.rng.below(known.len())].clone(),
        }
    }

    /// Most often a variable and a constant.
    fn new_sum(&mut self, known: &[Expr]) -> Expr {
        let a = if self.rng.chance(70) { known[ARGS + self.rng.below(self.vars)].clone() } else { self.value(known) };
        let b = if self.rng.chance(50) { int(number(&mut self.rng, 3)) } else { self.value(known) };
        let (wraps, stops) = [(PrimOp::Add, PrimOp::AddOrStop), (PrimOp::Sub, PrimOp::SubOrStop), (PrimOp::Mul, PrimOp::MulOrStop)]
            [[0, 0, 0, 0, 1, 1, 1, 2][self.rng.below(8)]];
        if self.rng.chance(20) {
            return prim(wraps, vec![a, b]);
        }
        prim(stops, vec![a, b, int(TEXT)])
    }

    fn sum(&mut self, known: &[Expr]) -> Expr {
        if self.rng.chance(60) {
            self.sums[self.rng.below(self.sums.len())].clone()
        } else {
            self.new_sum(known)
        }
    }

    /// Some cannot hold where the counter is below the first argument, which the passes find out one after the other.
    fn test(&mut self, known: &[Expr]) -> Expr {
        if self.rng.chance(25) {
            let (limit, count) = (known[0].clone(), known[ARGS].clone());
            return [lt(limit.clone(), int(0)), lt(count.clone(), int(0)), le(limit, count)][self.rng.below(3)].clone();
        }
        let (a, b) = (self.value(known), self.value(known));
        [lt, le, eq][self.rng.below(3)](a, b)
    }

    /// The next value of variable `k`.
    fn next(&mut self, k: usize, known: &[Expr]) -> Expr {
        match self.rng.below(10) {
            0..=4 => self.sum(known),
            5 | 6 => known[ARGS + k].clone(),
            7 => {
                let (sum, kept) = (self.sum(known), self.value(known));
                let (a, b) = if self.rng.chance(50) { (sum, kept) } else { (kept, sum) };
                if_(self.test(known), a, b, Ty::I64)
            }
            _ => self.value(known),
        }
    }

    /// What a turn does with the arguments `args`, and with `known`: these, the variables and what the turn has computed.
    /// It has at most `ifs` more tests one inside the other.
    fn turn(&mut self, fb: &mut Fb, args: &[Expr], known: &[Expr], ifs: usize) -> Expr {
        match self.rng.below(20) {
            // Nothing may read it.
            0 | 1 => {
                let sum = self.sum(known);
                fb.let_(Ty::I64, sum, |fb, sum| {
                    let known: Vec<Expr> = known.iter().cloned().chain([sum]).collect();
                    self.turn(fb, args, &known, ifs)
                })
            }
            2 => {
                let word = at(ARGS + self.rng.below(WORDS));
                let by = self.value(known);
                let op = [PrimOp::AddOrStop, PrimOp::SubOrStop][self.rng.below(2)];
                let update = store64(word.clone(), prim(op, vec![load64(word), by, int(TEXT)]));
                let rest = self.turn(fb, args, known, ifs);
                fb.seq(update, rest)
            }
            3..=15 if ifs > 0 => {
                let cond = self.test(known);
                let then = self.turn(fb, args, known, ifs - 1);
                let els = if self.rng.chance(5) { self.value(known) } else { self.turn(fb, args, known, ifs - 1) };
                if_(cond, then, els, Ty::I64)
            }
            // The counter is the first variable, and goes up in most of the turns.
            _ => {
                let up = self.rng.chance(90);
                let count = if up { prim(PrimOp::AddOrStop, vec![known[ARGS].clone(), int(1), int(TEXT)]) } else { self.next(0, known) };
                let next = (1..self.vars).map(|k| self.next(k, known)).collect::<Vec<_>>();
                call(self.run, args.iter().cloned().chain([count]).chain(next).collect())
            }
        }
    }

    fn program(seed: u64) -> Program {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let vars = 2 + rng.below(2);
        let mut pb = ProgramBuilder::new();
        let run = pb.declare("run", &vec![Ty::I64; ARGS + vars], Ty::I64);
        let mut g = Gen { rng, sums: vec![], run, vars };
        pb.define(run, |fb, p| {
            g.sums = (0..1 + g.rng.below(2)).map(|_| g.new_sum(p)).collect();
            let turn = g.turn(fb, &p[..ARGS], p, 3);
            let end = if g.rng.chance(50) { g.next(1, p) } else { p[ARGS + 1 + g.rng.below(vars - 1)].clone() };
            if_(lt(p[ARGS].clone(), p[0].clone()), turn, end, Ty::I64)
        });
        let known = g.rng.chance(20);
        let turns = [1, 2, 3, 18, 40][g.rng.below(5)];
        let numbers: Vec<i64> = [turns].into_iter().chain((1..ARGS + WORDS).map(|_| number(&mut g.rng, 35))).collect();
        let arg = |k: usize| if known { int(numbers[k]) } else { load64(at(k)) };
        let start: Vec<Expr> = (1..vars).map(|k| if g.rng.chance(50) { arg(k % ARGS) } else { int(k as i64) }).collect();
        let first = call(run, (0..ARGS).map(arg).chain([int(0)]).chain(start).collect());
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            fb.let_(Ty::I64, first, |fb, r| {
                let words = (ARGS..ARGS + WORDS).rev().fold(int(0), |rest, k| fb.seq(print(load64(at(k))), rest));
                fb.seq(print(r), words)
            })
        });
        let mut p = pb.finish(main);
        p.data = vec![(NUMBERS, numbers.iter().flat_map(|n| n.to_le_bytes()).collect()), message(TEXT, &format!("{STOPPED}the end\n"))];
        p
    }
}

fn check(seeds: std::ops::Range<u64>) -> Vec<Outcome> {
    let programs = seeds.map(|seed| (format!("seed {seed}"), Gen::program(seed)));
    // A loop that never ends says nothing here, and those that end take less than this.
    let ends = |p: &Program| {
        let mut it = Interpreter::new(p).expect("a program that the interpreter takes");
        it.set_fuel(100_000);
        it.run_main().is_ok()
    };
    let programs: Vec<_> = programs.filter(|(_, p)| ends(p)).collect();
    check_all(&programs)
}

fn check_part(part: u64) {
    const SEEDS: u64 = 400;
    let ends = check(part * SEEDS..(part + 1) * SEEDS);
    let stopped = ends.iter().filter(|o| matches!(o.exit, Exit::Abort(_))).count();
    // Neither do programs that all end alike.
    assert!(ends.len() > 300 && (20..ends.len() - 100).contains(&stopped), "{stopped} of {} stopped", ends.len());
}

#[test]
fn loops_that_share_sums_0() {
    check_part(0);
}
#[test]
fn loops_that_share_sums_1() {
    check_part(1);
}
#[test]
fn loops_that_share_sums_2() {
    check_part(2);
}

#[test]
#[ignore]
fn chosen_seeds() {
    let seeds = seeds();
    (seeds.start..seeds.end).step_by(500).for_each(|from| drop(check(from..seeds.end.min(from + 500))));
}
