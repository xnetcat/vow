//! Differential testing of accesses at any address, in loops: what the optimising Wasm
//! emitter knows about addresses must never let one that is out of range pass, or stop a
//! program that has none.
//!
//! The interpreter says what has to happen. A program that leaves the memory must stop
//! under Wasm too, after the same output. Loops walk with steps of every size from places
//! near the start and the end of the memory, 2^32, and the ends of `i64`, so many of them
//! leave it at some point, some where cutting the address to 32 bits would lead back in.

mod common;
use common::*;

/// `n`, which the compiler does not know.
fn hidden(n: i64) -> Expr {
    add(mem_size(), int(n.wrapping_sub(INITIAL_MEMORY)))
}

struct Gen {
    rng: Rng,
}

impl Gen {
    fn one_of(&mut self, all: &[i64]) -> i64 {
        all[self.rng.below(all.len())]
    }

    /// Where a loop starts.
    fn place(&mut self) -> i64 {
        let near = self.rng.below(300) as i64;
        match self.rng.below(16) {
            0..=5 => self.rng.below(INITIAL_MEMORY as usize - 8) as i64,
            6 | 7 => near,
            8 | 9 => INITIAL_MEMORY - near,
            10 => -near,
            11 => (1 << 32) - near,
            12 => (1 << 32) + near,
            13 => (1 << 32) - 65536 - 150 + near,
            14 => self.one_of(&[i64::MIN, i64::MAX - 300, -(1 << 32), 1 << 33, 1 << 31]).wrapping_add(near),
            _ => -65536 - 150 + near,
        }
    }

    fn step(&mut self) -> i64 {
        match self.rng.below(12) {
            0..=3 => self.one_of(&[1, 8, 16]),
            4 | 5 => self.one_of(&[-1, -8, 24]),
            6 => self.one_of(&[4096, 32760, 32767, 32768, 32769]),
            7 => self.one_of(&[-4096, -32768, -32769]),
            8 => self.one_of(&[65528, 65535, 65536, 65537, -65536]),
            9 => self.one_of(&[1 << 31, 1 << 32, (1 << 32) + 8, (1 << 32) - 8, -(1 << 32), 1 << 61]),
            10 => 0,
            _ => self.rng.below(5000) as i64 - 2500,
        }
    }

    fn disp(&mut self) -> i64 {
        match self.rng.below(12) {
            0..=6 => self.rng.below(6) as i64 * 8,
            7 | 8 => -(self.rng.below(5) as i64) * 8,
            9 => self.one_of(&[65535, 65536, -65536, -65537, 32768, -32768]),
            10 => self.one_of(&[i64::from(i32::MAX), i64::from(i32::MIN), 1 << 31, (1 << 32) - 8, 1 << 32, -(1 << 32), 1 << 40]),
            _ => self.rng.below(200) as i64 - 100,
        }
    }

    /// A sum of the variables of the loop, most often one that moves by a constant.
    fn sum(&mut self, v: &Vars) -> Expr {
        let scale = |g: &mut Gen, e: Expr| match g.rng.below(6) {
            0 | 1 => mul(e, int(8)),
            2 => prim(PrimOp::Shl, vec![e, int(g.rng.below(4) as i64)]),
            3 => mul(e, int(g.rng.below(20) as i64 - 4)),
            _ => e,
        };
        match self.rng.below(10) {
            0..=3 => {
                let i = scale(self, v.i.clone());
                add(v.base.clone(), i)
            }
            4 | 5 => v.pointer.clone(),
            6 => {
                let i = scale(self, add(v.i.clone(), v.other.clone()));
                add(v.base.clone(), i)
            }
            7 => {
                let i = scale(self, v.i.clone());
                add(v.pointer.clone(), i)
            }
            8 => {
                let other = scale(self, v.other.clone());
                add(v.base.clone(), other)
            }
            // One that does not.
            _ => add(v.base.clone(), mul(v.i.clone(), v.i.clone())),
        }
    }

    fn address(&mut self, sums: &[Expr]) -> Expr {
        let s = sums[self.rng.below(sums.len())].clone();
        match self.disp() {
            0 => s,
            d if self.rng.chance(20) => sub(s, int(d.wrapping_neg())),
            d => add(s, int(d)),
        }
    }

    /// `acc` after an access.
    fn access(&mut self, fb: &mut Fb, sums: &[Expr], acc: Expr, v: &Vars) -> Expr {
        let at = self.address(sums);
        let mix = |x: Expr, acc: Expr| add(mul(acc, int(31)), x);
        match self.rng.below(8) {
            0..=3 => mix(load64(at), acc),
            4 | 5 => mix(load8(at), acc),
            6 => fb.seq(store8(at, v.i.clone()), acc),
            _ => fb.seq(store64(at, acc.clone()), acc),
        }
    }
}

struct Vars {
    i: Expr,
    base: Expr,
    other: Expr,
    pointer: Expr,
}

/// A statement of a loop: what comes after it, given the accumulator, goes in.
type Step<'a> = Box<dyn FnOnce(&mut Fb, Expr) -> Expr + 'a>;

/// `loop(i, left, base, other, pointer, acc)`: a self tail call.
fn loop_function(pb: &mut ProgramBuilder, g: &mut Gen, k: usize) -> FuncId {
    let f = pb.declare(&format!("loop{}", k), &[Ty::I64; 6], Ty::I64);
    pb.define(f, |fb, p| {
        let [i, left, base, other, pointer, acc] = [0, 1, 2, 3, 4, 5].map(|k| p[k].clone());
        let v = Vars { i: i.clone(), base: base.clone(), other: other.clone(), pointer: pointer.clone() };
        let sums: Vec<Expr> = (0..1 + g.rng.below(2)).map(|_| g.sum(&v)).collect();
        let (by, along) = (g.step(), g.step());
        let next = |acc: Expr| {
            call(
                f,
                vec![
                    add(i.clone(), int(by)),
                    sub(left.clone(), int(1)),
                    base.clone(),
                    other.clone(),
                    add(pointer.clone(), int(along)),
                    acc,
                ],
            )
        };
        // The statements, last first.
        let mut steps: Vec<Step> = Vec::new();
        for _ in 0..1 + g.rng.below(4) {
            let seed = Rng(g.rng.next());
            let (v, sums) = (&v, &sums);
            let kind = g.rng.below(12);
            let bits = g.rng.below(4) as i64;
            steps.push(Box::new(move |fb, acc| {
                let mut g = Gen { rng: seed };
                match kind {
                    // Only in some of the turns.
                    0..=2 => {
                        let then = g.access(fb, sums, acc.clone(), v);
                        let some = eq(prim(PrimOp::And, vec![v.i.clone(), int(3)]), int(bits));
                        if_(some, then, acc, Ty::I64)
                    }
                    3 => fb.seq(print(acc.clone()), acc),
                    _ => g.access(fb, sums, acc, v),
                }
            }));
        }
        let leaves = g.rng.chance(25);
        let mut acc = acc;
        // Each step sees the result of the one before it in a local.
        let mut lets = Vec::new();
        for s in steps {
            let e = s(fb, acc);
            let x = fb.fresh(Ty::I64);
            lets.push((x, e));
            acc = Expr::Local(x);
        }
        let mut body = next(acc.clone());
        if leaves {
            body = if_(eq(prim(PrimOp::And, vec![acc.clone(), int(7)]), int(5)), acc, body, Ty::I64);
        }
        for (x, e) in lets.into_iter().rev() {
            body = Expr::Let { local: x, val: Box::new(e), body: Box::new(body) };
        }
        if_(lt(int(0), left), body, p[5].clone(), Ty::I64)
    });
    f
}

fn program(seed: u64) -> Program {
    let mut g = Gen { rng: Rng(seed ^ 0xADD2) };
    let mut pb = ProgramBuilder::new();
    let fill = pb.declare("fill", &[Ty::I64], Ty::Unit);
    pb.define(fill, |fb, p| {
        let at = p[0].clone();
        let value = mul(add(at.clone(), int(77)), int(6_364_136_223_846_793_005));
        let step = fb.seq(store64(at.clone(), value), call(fill, vec![add(at.clone(), int(8))]));
        if_(lt(at, mem_size()), step, Expr::Unit, Ty::Unit)
    });
    let loops: Vec<FuncId> = (0..1 + g.rng.below(3)).map(|k| loop_function(&mut pb, &mut g, k)).collect();
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let mut body = int(0);
        for f in loops.into_iter().rev() {
            let turns = [0, 1, 2, 5, 12, 40][g.rng.below(6)];
            let start = g.rng.below(3) as i64;
            let values = [start, turns, g.place(), g.rng.below(200) as i64 - 20, g.place(), 1];
            let args = values.iter().map(|n| if g.rng.chance(70) { hidden(*n) } else { int(*n) }).collect();
            let shown = print(call(f, args));
            body = fb.seq(shown, body);
        }
        fb.seq(call(fill, vec![int(0)]), body)
    });
    pb.finish(main)
}

/// Runs the programs with these seeds; returns how many of them leave the memory.
fn check(seeds: std::ops::Range<u64>) -> usize {
    let programs: Vec<(u64, Program)> = seeds.map(|s| (s, program(s))).collect();
    let modules: Vec<Vec<u8>> = programs
        .iter()
        .flat_map(|(s, p)| MODES.map(|m| emit_wasm_with(p, m).unwrap_or_else(|e| panic!("address seed {}: {}", s, e))))
        .collect();
    let runs = run_wasm_batch(&modules);
    let mut stopped = 0;
    for ((seed, p), runs) in programs.iter().zip(runs.chunks(MODES.len())) {
        let mut it = Interpreter::new(p).unwrap();
        it.set_fuel(FUEL);
        let want = it.run_main();
        let output = it.take_output();
        for (mode, run) in MODES.iter().zip(runs) {
            match (&want, run) {
                (Ok(exit), Ok(o)) => assert_eq!((&o.output, o.exit), (&output, *exit), "address seed {}, optimize: {}", seed, mode),
                (Err(e), Err(m)) if e.kind == ErrorKind::Runtime && e.message.contains("outside the memory") => {
                    let (what, printed) = m.rsplit_once(" after ").expect("the runner gives the output");
                    assert!(outside_the_memory(what), "address seed {}: {}", seed, m);
                    assert_eq!(unhex(printed), output, "address seed {}, optimize: {}: output before {}", seed, mode, e.message);
                }
                _ => panic!("address seed {}, optimize: {}: interpreter {:?}, Wasm {:?}", seed, mode, want, run),
            }
        }
        stopped += usize::from(want.is_err());
    }
    stopped
}

fn batch(n: u64) {
    const BATCH: u64 = 500;
    let stopped = check(n * BATCH..(n + 1) * BATCH) as u64;
    assert!(stopped > BATCH / 5 && stopped < BATCH * 4 / 5, "{} of {} programs leave the memory", stopped, BATCH);
}

#[test]
fn random_addresses_0() {
    batch(0);
}
#[test]
fn random_addresses_1() {
    batch(1);
}

/// In a memory of the largest size nearly every number of 32 bits is an address in it, so an
/// address below 0 that is only cut to 32 bits would be one, too. The compiler knows from the
/// mask how far below 0 these are.
#[test]
fn addresses_below_the_largest_memory_are_outside() {
    const MASK: i64 = 0xfff8;
    let max = vow_backend::limits::MAX_WASM_MEMORY;
    let grow = || mem_grow(int(max - INITIAL_MEMORY));
    let programs = |from: i64| {
        [0, 8, 0x8000, MASK].map(|n| {
            // The index is 0 to `MASK`, and `n` here; `hidden` is off once the memory has grown.
            main_only(|fb| {
                fb.let_(Ty::I64, hidden(n), |fb, n| {
                    let at = add(prim(PrimOp::And, vec![n, int(MASK)]), int(from));
                    let access = fb.seq(store64(at.clone(), int(77)), load64(at));
                    fb.seq(print(grow()), access)
                })
            })
        })
    };
    let run = |from: i64| {
        let all: Vec<_> = programs(from).iter().flat_map(|p| MODES.map(|m| emit_wasm_with(p, m).unwrap())).collect();
        run_wasm_batch(&all)
    };
    let last = max - MASK - 8;
    for r in run(last) {
        let r = r.expect("the memory grows to its largest size");
        assert_eq!((r.output, r.exit), (lines(&[INITIAL_MEMORY]), Exit::Return(77)));
    }
    for below in [MASK + 1, 0x1_0000, 0x1_0008, 0x1_8000, 0x2_0000, 0x3_0000, 1 << 31, 1 << 32, (1 << 32) + (1 << 20)] {
        for r in run(-below) {
            let e = r.expect_err("an address below 0");
            assert!(outside_the_memory(&e), "{below} below: {e}");
        }
    }
}

/// `VOW_SEEDS=from..to`: more seeds, or one failing seed (manual).
#[test]
#[ignore]
fn chosen_address_seeds() {
    let all: Vec<u64> = seeds().collect();
    for c in all.chunks(500) {
        check(c[0]..c[c.len() - 1] + 1);
    }
}
