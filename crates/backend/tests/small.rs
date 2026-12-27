//! Loops whose variables are small constants at first, and often the same ones: random programs with fixed seeds. On the first
//! way into such a loop the validator (`vow-validate`) knows many words that are equal and are not on the next way, and what
//! it finds out about one of them must not go to another. Compiled for all native targets, as it checks each of them, and run
//! where they can be. `VOW_SEEDS=from..to` runs others: `cargo test -p vow-backend --test small -- --ignored`.

mod common;
use common::*;
use vow_backend::{Options, Target};

/// Those without a system of their own: the code of a function is the same but for how it gets to its memory.
const TARGETS: [Target; 4] = [Target::X86_64Linux, Target::Arm64Linux, Target::X86_64Windows, Target::Arm64Macos];

struct Gen {
    rng: Rng,
    /// The variables of the loop behind the number of turns and the counter.
    vars: usize,
    /// The questions so far. The same one again uses the flags of the first if nothing has changed them.
    asked: Vec<Expr>,
}

impl Gen {
    fn small(&mut self) -> Expr {
        int([0, 1, 2, 3, 4, 5, 7, 8, 9, -1][self.rng.below(10)])
    }

    /// One of the values that are there, most often one of the last.
    fn some(&mut self, known: &[Expr]) -> Expr {
        let last = known.len().min(4);
        let k = if self.rng.chance(60) { known.len() - 1 - self.rng.below(last) } else { self.rng.below(known.len()) };
        known[k].clone()
    }

    fn test(&mut self, known: &[Expr]) -> Expr {
        if !self.asked.is_empty() && self.rng.chance(50) {
            return self.asked[self.rng.below(self.asked.len())].clone();
        }
        let test = self.new_test(known);
        self.asked.push(test.clone());
        test
    }

    fn new_test(&mut self, known: &[Expr]) -> Expr {
        let a = self.some(known);
        let b = if self.rng.chance(75) { self.small() } else { self.some(known) };
        let (a, b) = if self.rng.chance(20) { (b, a) } else { (a, b) };
        match self.rng.below(7) {
            0..=2 => le(a, b),
            3 | 4 => lt(a, b),
            5 => eq(a, b),
            _ => eq(prim(PrimOp::And, vec![a, b]), int(0)),
        }
    }

    fn sum(&mut self, known: &[Expr]) -> Expr {
        let a = self.some(known);
        let b = if self.rng.chance(80) { self.small() } else { self.some(known) };
        prim([PrimOp::Add, PrimOp::Add, PrimOp::Sub, PrimOp::And, PrimOp::Xor][self.rng.below(5)], vec![a, b])
    }

    fn value(&mut self, known: &[Expr]) -> Expr {
        match self.rng.below(10) {
            0..=4 => {
                let (test, yes) = (self.test(known), self.some(known));
                let no = if self.rng.chance(50) { self.sum(known) } else { self.some(known) };
                if_(test, yes, no, Ty::I64)
            }
            5 => if_(self.test(known), int(1), int(0), Ty::I64),
            _ => self.sum(known),
        }
    }

    /// `left` more values, each with a name, and then the next turn.
    fn turn(&mut self, fb: &mut Fb, run: FuncId, known: &mut Vec<Expr>, left: usize) -> Expr {
        if left > 0 {
            let value = self.value(known);
            return fb.let_(Ty::I64, value, |fb, v| {
                known.push(v);
                self.turn(fb, run, known, left - 1)
            });
        }
        if self.rng.chance(25) {
            let test = self.test(known);
            let (yes, no) = (self.next(run, known), self.next(run, known));
            return if_(test, yes, no, Ty::I64);
        }
        self.next(run, known)
    }

    fn next(&mut self, run: FuncId, known: &[Expr]) -> Expr {
        let count = [known[0].clone(), add(known[1].clone(), int(1))];
        call(run, count.into_iter().chain((0..self.vars).map(|_| self.some(known))).collect())
    }

    fn program(seed: u64) -> Program {
        const LOOPS: usize = 6;
        const TURNS: i64 = 8192;
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let mut pb = ProgramBuilder::new();
        let mut calls = Vec::new();
        for k in 0..LOOPS {
            let vars = 2 + rng.below(3);
            let run = pb.declare(&format!("run{k}"), &vec![Ty::I64; 2 + vars], Ty::I64);
            let mut g = Gen { rng: Rng(rng.next()), vars, asked: Vec::new() };
            pb.define(run, |fb, p| {
                let left = 2 + g.rng.below(6);
                let turn = g.turn(fb, run, &mut p.to_vec(), left);
                let end = p[2..].iter().cloned().reduce(|x, y| add(mul(x, int(3)), y)).expect("two variables or more");
                if_(lt(p[1].clone(), p[0].clone()), turn, end, Ty::I64)
            });
            let first: Vec<Expr> = (0..vars).map(|_| g.small()).collect();
            // The number of turns is in memory, where no pass looks.
            calls.push(call(run, [load64(int(TURNS + 8 * k as i64)), int(0)].into_iter().chain(first).collect()));
        }
        let main = pb.func("main", &[], Ty::I64, |fb, _| calls.into_iter().rev().fold(int(0), |rest, c| fb.seq(print(c), rest)));
        let mut p = pb.finish(main);
        p.data = vec![(TURNS, (0..LOOPS).flat_map(|_| [0i64, 1, 2, 5, 12][rng.below(5)].to_le_bytes()).collect())];
        p
    }
}

fn check_part(seeds: std::ops::Range<u64>) {
    let programs: Vec<_> = seeds.map(|seed| (format!("seed {seed}"), Gen::program(seed))).collect();
    parallel(&programs, |(name, p)| {
        for (target, optimize) in TARGETS.into_iter().flat_map(|t| [(t, true), (t, false)]) {
            let options = Options { optimize, most_memory: Some(1 << 24), ..Options::default() };
            if let Err(e) = vow_backend::emit_native(p, &options, target) {
                panic!("{name} for {target:?}, optimize: {optimize}: {e}");
            }
        }
    });
    // Another machine runs them too, but fewer: that is what the other tests of random programs are for.
    check_all(&programs[..programs.len() / 4]);
}

#[test]
fn small_numbers_that_are_the_same_at_first_0() {
    check_part(0..300);
}
#[test]
fn small_numbers_that_are_the_same_at_first_1() {
    check_part(300..600);
}

#[test]
#[ignore]
fn chosen_seeds() {
    let seeds = seeds();
    (seeds.start..seeds.end).step_by(400).for_each(|from| check_part(from..seeds.end.min(from + 400)));
}
