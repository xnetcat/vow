//! `Par`, `Spawn` and the operations that synchronise, as IR programs.
//!
//! Random programs with `Par` give the same result in the interpreter, which makes the calls
//! in order, as WebAssembly, and as executables that run on threads. Every function owns a
//! range of the memory, gives parts of it to its calls and reads what the function that called
//! it lets it share, so an optimiser that moves an access across a `Par`, or a runtime that
//! loses one, changes a result.

mod common;
use common::race::{End, Host, Machine, Module};
use common::*;

// ----- Random programs -----

/// How many calls a statement makes at most, and so how many parts a range is divided into.
const PARTS: i64 = 5;
/// The words of a range that a function does not give away.
const KEPT: i64 = 8;
const LEVELS: usize = 4;

/// The words that a function of a level owns.
fn words(level: usize) -> i64 {
    if level == 0 {
        KEPT
    } else {
        KEPT + PARTS * words(level - 1)
    }
}

/// Words that `main` writes first and everybody reads.
const TABLE: i64 = 512;
const TABLE_WORDS: i64 = 16;
const MEMORY: i64 = 1024;

struct Sig {
    func: FuncId,
    /// After the first two, which are the address of the function's range and that of
    /// [`KEPT`] words that it may read.
    more: Vec<Ty>,
    ret: Ty,
}

enum Step {
    Let(LocalId, Expr),
    Par(Vec<ParCall>),
}

struct Gen {
    rng: Rng,
    types: Vec<TypeId>,
    levels: Vec<Vec<Sig>>,
    /// `spin(n, x)` takes time in proportion to `n` and gives a number that depends on both.
    spin: FuncId,
}

/// The function being made.
struct Body {
    level: usize,
    locals: Vec<Ty>,
    scope: Vec<LocalId>,
    steps: Vec<Step>,
}

impl Body {
    fn fresh(&mut self, ty: Ty) -> LocalId {
        self.locals.push(ty);
        LocalId(self.locals.len() as u32 - 1)
    }

    fn bind(&mut self, ty: Ty, e: Expr) {
        let l = self.fresh(ty);
        self.steps.push(Step::Let(l, e));
        self.scope.push(l);
    }

    fn act(&mut self, e: Expr) {
        let l = self.fresh(Ty::Unit);
        self.steps.push(Step::Let(l, e));
    }
}

const BASE: Expr = Expr::Local(LocalId(0));
const SHARED: Expr = Expr::Local(LocalId(1));

fn word(base: Expr, i: i64) -> Expr {
    add(base, int(8 * i))
}

impl Gen {
    fn ty(&mut self) -> Ty {
        match self.rng.below(8) {
            0..=2 => Ty::I64,
            3 | 4 => Ty::F64,
            5 => Ty::Bool,
            6 => Ty::Data(self.types[self.rng.below(self.types.len())]),
            _ => Ty::Unit,
        }
    }

    fn var(&mut self, b: &Body, ty: Ty) -> Option<Expr> {
        let of: Vec<LocalId> = b.scope.iter().copied().filter(|l| b.locals[l.0 as usize] == ty).collect();
        (!of.is_empty()).then(|| Expr::Local(of[self.rng.below(of.len())]))
    }

    /// A value from variables, the table, the words to share and the function's own range.
    fn value(&mut self, b: &mut Body, ty: Ty, depth: u32) -> Expr {
        if self.rng.chance(35) {
            if let Some(v) = self.var(b, ty) {
                return v;
            }
        }
        match ty {
            Ty::I64 => match self.rng.below(if depth == 0 { 4 } else { 9 }) {
                0 => int(self.rng.below(1000) as i64),
                1 => load64(word(BASE, self.rng.below(words(b.level) as usize) as i64)),
                2 => load64(word(SHARED, self.rng.below(KEPT as usize) as i64)),
                3 => load64(int(TABLE + 8 * self.rng.below(TABLE_WORDS as usize) as i64)),
                4 => bits(self.value(b, Ty::F64, depth - 1)),
                5 => {
                    let (c, x, y) = (self.value(b, Ty::Bool, depth - 1), self.value(b, Ty::I64, depth - 1), self.value(b, Ty::I64, 0));
                    if_(c, x, y, Ty::I64)
                }
                6 => mul(self.value(b, Ty::I64, depth - 1), self.value(b, Ty::I64, 0)),
                7 => sub(self.value(b, Ty::I64, depth - 1), self.value(b, Ty::I64, depth - 1)),
                _ => add(self.value(b, Ty::I64, depth - 1), self.value(b, Ty::I64, depth - 1)),
            },
            Ty::F64 => match self.rng.below(if depth == 0 { 1 } else { 3 }) {
                0 => float(self.rng.below(100) as f64 / 8.0),
                1 => prim(PrimOp::FFromI64, vec![self.value(b, Ty::I64, depth - 1)]),
                _ => prim(PrimOp::FSub, vec![self.value(b, Ty::F64, depth - 1), self.value(b, Ty::F64, depth - 1)]),
            },
            Ty::Bool => lt(self.value(b, Ty::I64, depth.saturating_sub(1)), self.value(b, Ty::I64, 0)),
            Ty::V128 | Ty::V256 => unreachable!("they have tests of their own, in `simd.rs`"),
            Ty::Unit => Expr::Unit,
            Ty::Data(t) => {
                let n = self.rng.below(2) as u32;
                // Both types have two constructors, with these fields.
                let fields: &[Ty] = match (self.types.iter().position(|x| *x == t), n) {
                    (Some(0), 0) => &[Ty::I64, Ty::F64, Ty::Bool],
                    (Some(0), _) => &[],
                    (_, 0) => &[Ty::Bool],
                    _ => &[Ty::I64, Ty::I64, Ty::I64, Ty::F64],
                };
                ctor(t, n, fields.iter().map(|f| self.value(b, *f, depth.saturating_sub(1))).collect())
            }
        }
    }

    /// Something to do with the words that a function owns.
    fn memory(&mut self, b: &mut Body) {
        let at = self.rng.below(words(b.level) as usize) as i64;
        let v = self.value(b, Ty::I64, 2);
        if self.rng.chance(20) {
            let n = 1 + self.rng.below((words(b.level) - at) as usize) as i64;
            b.act(fill64(word(BASE, at), int(n), v));
        } else if self.rng.chance(20) {
            let c = self.value(b, Ty::Bool, 1);
            b.act(if_(c, store64(word(BASE, at), v), Expr::Unit, Ty::Unit));
        } else {
            b.act(store64(word(BASE, at), v));
        }
    }

    /// A call of a function of a lower level that gets part number `part` of the range.
    fn call(&mut self, b: &mut Body, part: i64, shared: Expr) -> (FuncId, Vec<Expr>, Ty) {
        let level = if self.rng.chance(80) { b.level - 1 } else { self.rng.below(b.level) };
        let i = self.rng.below(self.levels[level].len());
        let (func, ret, more) = (self.levels[level][i].func, self.levels[level][i].ret, self.levels[level][i].more.clone());
        let mut args = vec![word(BASE, KEPT + part * words(b.level - 1)), shared];
        args.extend(more.into_iter().map(|t| self.value(b, t, 2)));
        (func, args, ret)
    }

    fn step(&mut self, b: &mut Body) {
        match self.rng.below(if b.level == 0 { 6 } else { 10 }) {
            0 | 1 => {
                let ty = self.ty();
                let e = self.value(b, ty, 3);
                b.bind(ty, e);
            }
            2 | 3 => self.memory(b),
            4 => {
                let n = [0, 1, 5, 40, 600][self.rng.below(5)];
                let e = call(self.spin, vec![int(n), self.value(b, Ty::I64, 1)]);
                b.bind(Ty::I64, e);
            }
            5 | 6 => {
                if b.level > 0 {
                    let part = self.rng.below(PARTS as usize) as i64;
                    let (func, args, ret) = self.call(b, part, SHARED);
                    b.bind(ret, call(func, args));
                }
            }
            _ => {
                // The calls write different parts, and read what none of them writes.
                let mut parts: Vec<i64> = (0..PARTS).collect();
                for i in (1..parts.len()).rev() {
                    parts.swap(i, self.rng.below(i + 1));
                }
                parts.truncate(2 + self.rng.below(PARTS as usize - 1));
                let shared = if self.rng.chance(70) { BASE } else { SHARED };
                let calls: Vec<_> = parts.into_iter().map(|p| self.call(b, p, shared.clone())).collect();
                let calls: Vec<_> = calls.into_iter().map(|(func, args, ret)| ParCall { local: b.fresh(ret), func, args }).collect();
                b.scope.extend(calls.iter().map(|c| c.local));
                b.steps.push(Step::Par(calls));
            }
        }
    }

    fn body(&mut self, level: usize, more: &[Ty], ret: Ty) -> (Vec<Ty>, Expr) {
        let locals = [&[Ty::I64, Ty::I64], more].concat();
        let scope = (2..locals.len() as u32).map(LocalId).collect();
        let mut b = Body { level, locals, scope, steps: vec![] };
        for _ in 0..2 + self.rng.below(7) {
            self.step(&mut b);
        }
        // What a function gives back depends on what it did, unless that shows elsewhere.
        let mut sum = int(level as i64);
        for l in b.scope.clone() {
            let x = Expr::Local(l);
            let x = match b.locals[l.0 as usize] {
                Ty::I64 => x,
                Ty::F64 => bits(x),
                Ty::Bool => if_(x, int(3), int(5), Ty::I64),
                _ => continue,
            };
            sum = add(mul(sum, int(31)), x);
        }
        b.act(store64(BASE, sum));
        let mut e = self.value(&mut b, ret, 2);
        for step in b.steps.into_iter().rev() {
            e = match step {
                Step::Let(local, val) => Expr::Let { local, val: Box::new(val), body: Box::new(e) },
                Step::Par(calls) => Expr::Par { calls, body: Box::new(e) },
            };
        }
        (b.locals, e)
    }

    fn program(seed: u64) -> Program {
        let mut pb = ProgramBuilder::new();
        let types = vec![
            pb.data("A", &[("a", &[Ty::I64, Ty::F64, Ty::Bool]), ("b", &[])]),
            pb.data("B", &[("c", &[Ty::Bool]), ("d", &[Ty::I64, Ty::I64, Ty::I64, Ty::F64])]),
        ];
        let spin = pb.declare("spin", &[Ty::I64, Ty::I64], Ty::I64);
        pb.define(spin, |_, p| {
            let next = add(mul(p[1].clone(), int(6364136223846793005)), int(1442695040888963407));
            if_(le(p[0].clone(), int(0)), p[1].clone(), call(spin, vec![sub(p[0].clone(), int(1)), next]), Ty::I64)
        });
        let mut g = Gen { rng: Rng(seed), types, levels: vec![], spin };
        for level in 0..LEVELS {
            let mut sigs = vec![];
            for i in 0..1 + g.rng.below(3) {
                let most = if g.rng.chance(20) { 12 } else { 4 };
                let more: Vec<Ty> = (0..g.rng.below(most)).map(|_| g.ty()).collect();
                let ret = g.ty();
                let func = pb.declare(&format!("f{level}_{i}"), &[&[Ty::I64, Ty::I64], &more[..]].concat(), ret);
                let (locals, body) = g.body(level, &more, ret);
                pb.define(func, |fb, _| {
                    fb.locals = locals;
                    body
                });
                sigs.push(Sig { func, more, ret });
            }
            g.levels.push(sigs);
        }
        // The sum of `n` words from `at` on.
        let sum = pb.declare("sum", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
        pb.define(sum, |_, p| {
            let next = add(mul(p[2].clone(), int(31)), load64(p[0].clone()));
            let more = call(sum, vec![add(p[0].clone(), int(8)), sub(p[1].clone(), int(1)), next]);
            if_(eq(p[1].clone(), int(0)), p[2].clone(), more, Ty::I64)
        });
        let top = g.levels.pop().expect("a level");
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            let mut b = Body { level: LEVELS, locals: vec![], scope: vec![], steps: vec![] };
            for i in 0..TABLE_WORDS {
                b.act(store64(int(TABLE + 8 * i), int(g.rng.next() as i64)));
            }
            for round in 0..3 {
                for s in &top {
                    let mut args = vec![int(MEMORY), int(TABLE)];
                    // `value` may only use what `main` has: constants, and variables of every type.
                    for t in &s.more {
                        args.push(match t {
                            Ty::I64 => int(round * 7 + 1),
                            Ty::F64 => float(round as f64 + 0.5),
                            Ty::Bool => boolean(round == 1),
                            Ty::V128 | Ty::V256 => unreachable!("they have tests of their own, in `simd.rs`"),
                            Ty::Unit => Expr::Unit,
                            Ty::Data(d) => ctor(
                                *d,
                                0,
                                if *d == g.types[0] { vec![int(round), float(2.5), boolean(true)] } else { vec![boolean(false)] },
                            ),
                        });
                    }
                    b.bind(s.ret, call(s.func, args));
                    b.act(print(call(sum, vec![int(MEMORY), int(words(LEVELS - 1)), int(0)])));
                }
            }
            let mut e = int(0);
            for step in b.steps.into_iter().rev() {
                let Step::Let(local, val) = step else { unreachable!() };
                e = Expr::Let { local, val: Box::new(val), body: Box::new(e) };
            }
            fb.locals = b.locals;
            e
        });
        pb.finish(main)
    }
}

/// How many statements of the program start more than one call that takes a while, for a check that the generator is
/// worth something.
fn pars(e: &Expr) -> usize {
    match e {
        Expr::Par { calls, body } => (calls.len() > 1) as usize + pars(body),
        Expr::Let { body, .. } => pars(body),
        _ => 0,
    }
}

/// Runs the programs of some seeds everywhere, and the executables some more times.
fn compare(seeds: impl Iterator<Item = u64>, times: usize) {
    let made: Vec<(String, Program)> = seeds.map(|s| (format!("seed {s}"), Gen::program(s))).collect();
    // A few would take too long.
    let ends = |p: &Program| {
        let mut it = Interpreter::new(p).expect("valid");
        it.set_fuel(FUEL / 10);
        it.run_main().is_ok()
    };
    let (n, programs) = (made.len(), made.into_iter().filter(|(_, p)| ends(p)).collect::<Vec<_>>());
    assert!(programs.len() * 10 > n * 8, "only {} of {n} programs end soon", programs.len());
    let n: usize = programs.iter().flat_map(|(_, p)| &p.funcs).map(|f| pars(&f.body)).sum();
    assert!(n > programs.len(), "only {n} statements in {} programs", programs.len());
    let want = check_all(&programs);
    // Without threads every run is the same.
    for ((name, p), want) in programs.iter().zip(&want) {
        for mode in NATIVE_MODES {
            let elf = emit_native(p, mode).expect("emit");
            for i in 0..times {
                let (output, status) = run_elf_bounded(&elf).unwrap_or_else(|e| panic!("{name} {mode:?} run {i}: {e}"));
                assert!(output == want.output && status == want.exit.status(), "{name} {mode:?} run {i} differs from the interpreter");
            }
        }
    }
    // The same in WebAssembly, where it is made of plain calls unless asked for. The workers take a
    // while to start, so that every program gets one mode, and the other engines only a few.
    let mode = |i: usize| NATIVE_MODES[i % NATIVE_MODES.len()];
    let numbers: Vec<usize> = (0..programs.len()).collect();
    let modules = parallel(&numbers, |i| emit_wasm_threads(&programs[*i].1, mode(*i)));
    for (k, engine) in engines().into_iter().enumerate() {
        let some = if k == 0 { modules.len() } else { modules.len().min(9) };
        for (i, run) in run_wasm_batch_in(engine, &modules[..some]).into_iter().enumerate() {
            let what = format!("{} {:?} in {engine}", programs[i].0, mode(i));
            assert!(run.unwrap_or_else(|e| panic!("{what}: {e}")) == want[i], "{what} differs from the interpreter");
        }
    }
    // And on a machine that sees a race.
    parallel(&numbers, |i| {
        let ((name, p), want) = (&programs[*i], &want[*i]);
        for (optimize, seed) in [(false, 0), (true, 0), (true, 1), (true, 2)] {
            let mut module = module_for_races(p, optimize);
            if seed > 0 {
                module.hurry();
            }
            let mut m = Machine::new(&module, Host { seed: seed + 10 * *i as u64, wakes: seed == 2, ..Host::default() });
            let end = m.main();
            assert!(
                (end.clone(), &m.output) == (End::Returned(want.value()), &want.output),
                "{name} (optimize {optimize}), order {seed}: {end:?} for {}, {:?} for {:?}",
                want.value(),
                String::from_utf8_lossy(&m.output),
                String::from_utf8_lossy(&want.output)
            );
        }
    });
}

/// A module for [`Machine`]. The optimised one is what `vow build` makes: there are no vector instructions with bounds checks.
fn module_for_races(p: &Program, optimize: bool) -> Module {
    let options = Options { optimize, bounds_checks: !optimize, threads: true, ..Options::default() };
    Module::new(&vow_backend::emit_wasm(p, &options).expect("emit"))
}

/// Runs a program that ends with 0 in many orders: none has a race, and each prints `text`.
fn in_many_orders(name: &str, p: &Program, orders: u64, text: &str) {
    for optimize in MODES {
        let module = module_for_races(p, optimize);
        let mut quick = module.clone();
        quick.hurry();
        let seeds: Vec<u64> = (0..orders).collect();
        parallel(&seeds, |seed| {
            let mut m = Machine::new(if seed % 4 == 0 { &module } else { &quick }, Host { seed: *seed, ..Host::default() });
            let end = m.main();
            let got = String::from_utf8_lossy(&m.output);
            assert_eq!((end, &got[..]), (End::Returned(0), text), "{name} (optimize {optimize}), order {seed}");
        });
    }
}

#[test]
fn random_programs_0() {
    compare(0..40, 3);
}

#[test]
fn random_programs_1() {
    compare(1000..1040, 3);
}

#[test]
fn random_programs_2() {
    compare(2000..2040, 3);
}

/// `VOW_SEEDS=from..to`: more seeds, or one failing seed (manual).
#[test]
#[ignore]
fn chosen_seeds() {
    compare(seeds(), 10);
}

// ----- What may not move -----

/// `sum(from, n) -> I64` of `n` words, `put(from, n, x)`, which adds `x` to each: not small, so
/// that a `Par` of them stays one.
fn sum_and_put(pb: &mut ProgramBuilder) -> (FuncId, FuncId) {
    let sum = pb.declare("sum", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(sum, |_, p| {
        let more = call(sum, vec![add(p[0].clone(), int(8)), sub(p[1].clone(), int(1)), add(p[2].clone(), load64(p[0].clone()))]);
        if_(eq(p[1].clone(), int(0)), p[2].clone(), more, Ty::I64)
    });
    let put = pb.declare("put", &[Ty::I64, Ty::I64, Ty::I64], Ty::Unit);
    pb.define(put, |fb, p| {
        let one = store64(p[0].clone(), add(load64(p[0].clone()), p[2].clone()));
        let more = fb.seq(one, call(put, vec![add(p[0].clone(), int(8)), sub(p[1].clone(), int(1)), p[2].clone()]));
        if_(eq(p[1].clone(), int(0)), Expr::Unit, more, Ty::Unit)
    });
    (sum, put)
}

fn par(fb: &mut Fb, calls: Vec<(Ty, FuncId, Vec<Expr>)>, body: impl FnOnce(&mut Fb, Vec<Expr>) -> Expr) -> Expr {
    let calls: Vec<ParCall> = calls.into_iter().map(|(ty, func, args)| ParCall { local: fb.fresh(ty), func, args }).collect();
    let results = calls.iter().map(|c| Expr::Local(c.local)).collect();
    Expr::Par { calls, body: Box::new(body(fb, results)) }
}

/// What was read before a `Par` is read again after it, and what is stored before it is
/// there for its calls, also when the same place is stored to again afterwards.
#[test]
fn nothing_moves_across_a_par() {
    let mut pb = ProgramBuilder::new();
    let (sum, put) = sum_and_put(&mut pb);
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let (a, b) = (1024, 4096);
        let rest = fb.let_(Ty::I64, load64(int(a)), |fb, before| {
            par(
                fb,
                vec![
                    (Ty::Unit, put, vec![int(a), int(100), int(1)]),
                    (Ty::I64, sum, vec![int(b), int(100), int(0)]),
                    (Ty::Unit, put, vec![int(a + 800), int(100), int(2)]),
                ],
                |fb, r| {
                    fb.let_(Ty::I64, load64(int(a)), |fb, after| {
                        let steps = vec![
                            store64(int(b), int(9)),
                            print(before),
                            print(after),
                            print(r[1].clone()),
                            print(load64(int(b))),
                            print(load64(int(a + 800))),
                        ];
                        seqs(fb, steps, int(0))
                    })
                },
            )
        });
        seqs(fb, vec![store64(int(a), int(5)), store64(int(b), int(7))], rest)
    });
    expect("across", pb.finish(main), &[5, 6, 7, 9, 2], 0);
}

/// A loop around a `Par` reads again in every turn what the calls change.
#[test]
fn nothing_is_hoisted_out_of_a_loop_with_a_par() {
    let mut pb = ProgramBuilder::new();
    let (_, put) = sum_and_put(&mut pb);
    let turn = pb.declare("turn", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(turn, |fb, p| {
        let more =
            par(fb, vec![(Ty::Unit, put, vec![int(1024), int(20), int(1)]), (Ty::Unit, put, vec![int(2048), int(20), int(3)])], |_, _| {
                call(turn, vec![sub(p[0].clone(), int(1)), add(p[1].clone(), mul(load64(int(1024)), load64(int(2048 + 152))))])
            });
        if_(eq(p[0].clone(), int(0)), p[1].clone(), more, Ty::I64)
    });
    let main = pb.func("main", &[], Ty::I64, |_, _| call(turn, vec![int(1000), int(0)]));
    let want: i64 = (1..=1000).map(|i| i * 3 * i).sum();
    expect("loop", pb.finish(main), &[], want);
}

/// A `Par` in which at most one call can take long is made of plain calls: the executable is no
/// longer than that of the program with `Let`s, but for some moves, so it has no runtime for
/// threads, which takes some 2000 bytes.
#[test]
fn a_par_that_is_not_worth_it_is_plain_calls() {
    // The code for x86-64 is looked at, whatever machine this is.
    let make = |with_par: bool, large: usize| {
        let mut pb = ProgramBuilder::new();
        let (sum, _) = sum_and_put(&mut pb);
        let small = pb.func("small", &[Ty::I64], Ty::I64, |_, p| mul(p[0].clone(), int(7)));
        let main = pb.func("main", &[], Ty::I64, |fb, _| {
            let all: Vec<(FuncId, Vec<Expr>)> = (0..4)
                .map(|i| if i < large { (sum, vec![int(1024), int(50), int(i as i64)]) } else { (small, vec![load64(int(8 * i as i64))]) })
                .collect();
            if with_par {
                let calls = all.into_iter().map(|(f, args)| (Ty::I64, f, args)).collect();
                return par(fb, calls, |_, r| add(add(r[0].clone(), r[1].clone()), add(r[2].clone(), r[3].clone())));
            }
            let calls: Vec<ParCall> = all.into_iter().map(|(func, args)| ParCall { local: fb.fresh(Ty::I64), func, args }).collect();
            let r: Vec<Expr> = calls.iter().map(|c| Expr::Local(c.local)).collect();
            let sum = add(add(r[0].clone(), r[1].clone()), add(r[2].clone(), r[3].clone()));
            calls.into_iter().rev().fold(sum, |body, c| Expr::Let {
                local: c.local,
                val: Box::new(call(c.func, c.args)),
                body: Box::new(body),
            })
        });
        pb.finish(main)
    };
    for mode in NATIVE_MODES {
        for (large, same) in [(0, true), (1, true), (2, false)] {
            let options = Options { optimize: mode.0, bounds_checks: mode.1, ..Options::default() };
            let emit = |p: &Program| vow_backend::emit_native(p, &options, Target::X86_64Linux);
            let size = |with_par| emit(&make(with_par, large)).expect("emit").len() as i64;
            let more = size(true) - size(false);
            assert_eq!(more < 200, same, "{mode:?}, {large} calls that take long: {more} bytes more");
            assert!(same || more > 1500, "{mode:?}: {more} bytes more");
        }
    }
}

// ----- Locks, events and threads -----

/// `make(n)` is a program with `Spawn` that prints `printed(n)` whatever its threads do, with work in
/// proportion to `n`. It runs with little work in the interpreter, in `15 * times` orders, and with
/// much natively and in WebAssembly, in all modes, some times each.
fn everywhere(name: &str, (few, many): (i64, i64), times: usize, make: impl Fn(i64) -> Program, printed: impl Fn(i64) -> Vec<i64>) {
    let text = |n| printed(n).iter().map(|x| format!("{x}\n")).collect::<String>();
    let p = make(few);
    for seed in 0..15 * times as u64 {
        let mut it = Interpreter::new(&p).expect("valid");
        it.set_fuel(FUEL);
        it.set_schedule(seed);
        let exit = it.run_main().unwrap_or_else(|e| panic!("{name}, order {seed}: {e}"));
        assert_eq!((String::from_utf8(it.take_output()).unwrap(), exit), (text(few), Exit::Return(0)), "{name}, order {seed}");
    }
    let p = make(many);
    for mode in NATIVE_MODES {
        let elf = emit_native(&p, mode).expect("emit");
        for i in 0..times {
            let (output, status) = run_elf_bounded(&elf).unwrap_or_else(|e| panic!("{name} {mode:?} run {i}: {e}"));
            assert_eq!((String::from_utf8(output).unwrap(), status), (text(many), 0), "{name} {mode:?} run {i}");
        }
    }
    in_many_orders(name, &make(few), 20 * times as u64, &text(few));
    let n = (many / WASM_LESS).max(few);
    let p = make(n);
    for (k, engine) in engines().into_iter().enumerate() {
        let times = if k == 0 { times.min(3) } else { 1 };
        let modules: Vec<Vec<u8>> = NATIVE_MODES.iter().flat_map(|mode| vec![emit_wasm_threads(&p, *mode); times]).collect();
        for (i, run) in run_wasm_batch_in(engine, &modules).into_iter().enumerate() {
            let mode = NATIVE_MODES[i / times];
            let run = run.unwrap_or_else(|e| panic!("{name} {mode:?} in {engine}: {e}"));
            assert_eq!((String::from_utf8(run.output).unwrap(), run.exit), (text(n), Exit::Return(0)), "{name} {mode:?} in {engine}");
        }
    }
}

/// How much less work the modules do than the executables: there are three engines.
const WASM_LESS: i64 = 4;

const LOCK: i64 = 1024;
const COUNT: i64 = 1088;
const DONE: i64 = 1152;
/// Two words of an event.
const EVENT: i64 = 1216;
const WAITING: i64 = 1224;

fn lock() -> Expr {
    prim(PrimOp::Lock, vec![int(LOCK)])
}

fn unlock() -> Expr {
    prim(PrimOp::Unlock, vec![int(LOCK)])
}

fn wait(at: i64, seen: Expr) -> Expr {
    prim(PrimOp::Wait, vec![int(at), seen, int(-1)])
}

fn wake(at: i64, n: i64) -> Expr {
    prim(PrimOp::Wake, vec![int(at), int(n)])
}

fn change(at: i64, by: i64) -> Expr {
    store64(int(at), add(load64(int(at)), int(by)))
}

/// A store to a word that other threads look at without the lock, as a `Wait` does.
fn store_word(at: i64, v: Expr) -> Expr {
    prim(PrimOp::StoreWord, vec![int(at), v])
}

/// The same for a word that another thread may wait for.
fn change_event(at: i64, by: i64) -> Expr {
    store_word(at, add(load64(int(at)), int(by)))
}

/// The steps one after the other, and then `last`.
fn seqs(fb: &mut Fb, steps: Vec<Expr>, last: Expr) -> Expr {
    steps.into_iter().rev().fold(last, |rest, s| fb.seq(s, rest))
}

/// `n` threads that call `func` with `args(0)`, `args(1)` and so on.
fn spawns(fb: &mut Fb, func: FuncId, n: i64, args: impl Fn(i64) -> Vec<Expr>) -> Expr {
    let threads = (0..n).map(|i| Expr::Spawn { func, args: args(i) }).collect();
    seqs(fb, threads, Expr::Unit)
}

/// A `Wait` with a limit returns although nobody wakes it, and one without room for time at once. The two threads that
/// are woken do not wait for their limit, which is an hour.
#[test]
fn waiting_has_a_limit() {
    let make = |n: i64| {
        let mut pb = ProgramBuilder::new();
        let c = common(&mut pb);
        let limited = |at: i64, ns: i64| prim(PrimOp::Wait, vec![int(at), int(0), int(ns)]);
        let round = pb.declare("round", &[Ty::I64], Ty::Unit);
        pb.define(round, |fb, p| {
            let again = call(round, vec![sub(p[0].clone(), int(1))]);
            let some = seqs(fb, vec![limited(EVENT, 300_000), limited(EVENT, 0), limited(EVENT, 1)], again);
            if_(lt(int(0), p[0].clone()), some, Expr::Unit, Ty::Unit)
        });
        let long = pb.func("long", &[], Ty::Unit, |fb, _| {
            // It may return at any time, so this is a loop in a real program; here nobody else wakes.
            let event = limited(EVENT, 3_600_000_000_000);
            fb.seq(event, call(c.finish, vec![]))
        });
        main_of(pb, |fb| {
            vec![
                call(round, vec![int(n)]),
                spawns(fb, long, 2, |_| vec![]),
                call(c.spin, vec![int(n)]),
                store_word(EVENT, int(1)),
                wake(EVENT, 2),
                call(c.join, vec![int(2)]),
                print(int(n)),
            ]
        })
    };
    everywhere("waiting has a limit", (3, 40), 4, make, |n| vec![n]);
}

/// What the programs below share: `finish()` says that a thread is done, `join(n)` waits until `n`
/// are, and `spin(n)` takes a time.
struct Common {
    finish: FuncId,
    join: FuncId,
    spin: FuncId,
}

fn common(pb: &mut ProgramBuilder) -> Common {
    let finish =
        pb.func("finish", &[], Ty::Unit, |fb, _| seqs(fb, vec![lock(), change_event(DONE, 1), unlock(), wake(DONE, 1)], Expr::Unit));
    let join = pb.declare("join", &[Ty::I64], Ty::Unit);
    pb.define(join, |fb, p| {
        let look = fb.let_(Ty::I64, load64(int(DONE)), |fb, n| {
            let more = fb.seq(wait(DONE, n.clone()), call(join, vec![p[0].clone()]));
            let rest = if_(eq(n, p[0].clone()), Expr::Unit, more, Ty::Unit);
            fb.seq(unlock(), rest)
        });
        fb.seq(lock(), look)
    });
    let spin = pb.declare("spin", &[Ty::I64], Ty::Unit);
    // The addition is one that no optimiser takes for nothing: it ends in memory nobody reads, and all
    // threads may write.
    pb.define(spin, |fb, p| {
        let more = fb.seq(store_word(8, p[0].clone()), call(spin, vec![sub(p[0].clone(), int(1))]));
        if_(le(p[0].clone(), int(0)), Expr::Unit, more, Ty::Unit)
    });
    Common { finish, join, spin }
}

/// `main` runs `steps` and returns 0.
fn main_of(mut pb: ProgramBuilder, steps: impl FnOnce(&mut Fb) -> Vec<Expr>) -> Program {
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let steps = steps(fb);
        seqs(fb, steps, int(0))
    });
    pb.finish(main)
}

/// ARM64 has no atomic instructions for other addresses, so the interpreter refuses them.
#[test]
fn a_lock_is_at_a_multiple_of_eight() {
    for (at, fine) in [(LOCK, true), (LOCK + 1, false), (LOCK + 4, false)] {
        let mut pb = ProgramBuilder::new();
        let main = pb.func("main", &[], Ty::I64, |fb, _| fb.seq(prim(PrimOp::Lock, vec![int(at)]), int(0)));
        let p = pb.finish(main);
        assert_eq!(Interpreter::new(&p).expect("valid").run_main().is_ok(), fine, "{at}");
    }
}

/// Counting under a lock loses nothing.
#[test]
fn a_lock_excludes() {
    let make = |n: i64| {
        let mut pb = ProgramBuilder::new();
        let c = common(&mut pb);
        let turns = pb.declare("turns", &[Ty::I64], Ty::Unit);
        pb.define(turns, |fb, p| {
            let more = call(turns, vec![sub(p[0].clone(), int(1))]);
            let more = seqs(fb, vec![lock(), change(COUNT, 1), unlock()], more);
            if_(eq(p[0].clone(), int(0)), call(c.finish, vec![]), more, Ty::Unit)
        });
        main_of(pb, |fb| vec![spawns(fb, turns, 5, |i| vec![int(n + i)]), call(c.join, vec![int(5)]), print(load64(int(COUNT)))])
    };
    everywhere("lock", (10, 20_000), 15, make, |n| vec![5 * n + 10]);
}

/// Everybody who waits is woken when the number of threads to wake is as large as it can be.
/// (The kernel takes the low half of it, and 2^63 - 1 would be -1, which wakes one.)
#[test]
fn a_wake_wakes_as_many_as_it_says() {
    for number in [6, i32::MAX as i64 + 1, 1 << 32, i64::MAX] {
        let make = |n: i64| {
            let mut pb = ProgramBuilder::new();
            let c = common(&mut pb);
            let sleep = pb.func("sleep", &[Ty::I64], Ty::Unit, |fb, p| {
                // Until the event is another one than this thread saw when it counted itself.
                let steps = vec![change_event(WAITING, 1), unlock(), wake(WAITING, 1), wait(EVENT, int(0)), call(c.finish, vec![])];
                let _ = p;
                let rest = seqs(fb, steps, Expr::Unit);
                fb.seq(lock(), rest)
            });
            let all = pb.declare("all", &[], Ty::Unit);
            pb.define(all, |fb, _| {
                let look = fb.let_(Ty::I64, load64(int(WAITING)), |fb, seen| {
                    let more = fb.seq(wait(WAITING, seen.clone()), call(all, vec![]));
                    let rest = if_(eq(seen, int(6)), Expr::Unit, more, Ty::Unit);
                    fb.seq(unlock(), rest)
                });
                fb.seq(lock(), look)
            });
            main_of(pb, |fb| {
                vec![
                    spawns(fb, sleep, 6, |i| vec![int(i)]),
                    call(all, vec![]),
                    // Time to fall asleep.
                    call(c.spin, vec![int(n)]),
                    lock(),
                    store_word(EVENT, int(1)),
                    unlock(),
                    wake(EVENT, number),
                    call(c.join, vec![int(6)]),
                    print(load64(int(DONE))),
                ]
            })
        };
        everywhere(&format!("wake {number}"), (1, 1_000_000), 3, make, |_| vec![6]);
    }
}

/// Every atomic access of the runtime and of `LoadWord` and `StoreWord` is needed, and so is every
/// notification, but for [`NOT_NEEDED`]: with an ordinary access in its place, or without it,
/// some program has a race, waits for ever or gives another result. So these programs reach all of
/// them, and [`Machine`] sees what an engine on x86-64 would not.
#[test]
fn every_atomic_instruction_is_needed() {
    let programs = [locks_and_events(), tree_on_threads(), growing_tree()];
    // How the first of some orders ends that does not end well.
    let fails = |k: usize, module: &Module, orders: u64| {
        let mut quick = module.clone();
        quick.hurry();
        (0..orders).find_map(|seed| {
            let host = Host { seed, steps: 2_000_000, ..Host::default() };
            let mut m = Machine::new(if seed % 8 == 7 { module } else { &quick }, host);
            m.also("other", &[5]);
            let end = m.main();
            (end != End::Returned(0) || m.output != programs[k].1.as_bytes()).then(|| format!("order {seed}: {end:?}"))
        })
    };
    for optimize in MODES {
        for (k, (p, _)) in programs.iter().enumerate() {
            assert_eq!(fails(k, &module_for_races(p, optimize), 240), None, "program {k}, optimize {optimize}");
        }
    }
    // The runtime is the same in all programs that use the same of it, and with both emitters, so that one module is
    // enough to show it. The key is the number of the function, from the first of the runtime, or before that in
    // one of the programs; but `GROWER` for the one that makes the memory larger, if one does.
    const GROWER: isize = -1;
    let mut changes: std::collections::BTreeMap<(isize, usize, u8), Vec<(usize, Module)>> = Default::default();
    for (k, (p, _)) in programs.iter().enumerate() {
        let module = module_for_races(p, false);
        for (f, at, op) in module.atomics() {
            if op == 0x01 || op == 0x02 {
                continue; // Not to sleep is only slow.
            }
            let mut m = module.clone();
            m.weaken((f, at, op));
            let from_runtime = f as isize - module.runtime() as isize;
            let key = match from_runtime {
                _ if module.grower() == Some(f) => GROWER,
                0.. => from_runtime,
                _ => from_runtime - 1000 * (k as isize + 1),
            };
            changes.entry((key, at, op)).or_default().push((k, m));
        }
    }
    // The locks: where each of the first four functions (a lock is taken and given back, by the runtime and
    // for the program) is called.
    let module = module_for_races(&programs[0].0, false);
    let mut locks: Vec<(usize, usize)> = (0..4).flat_map(|i| module.calls(module.runtime() + i)).collect();
    locks.retain(|at| !module.refuses_after(*at)); // `memory_runs_out` is about these
    assert!(locks.len() >= 10, "{}", locks.len());
    parallel(&locks, |at| {
        let mut m = module.clone();
        m.leave_out(*at);
        assert!(fails(0, &m, 240).is_some(), "nothing shows that the call at {at:?} is needed");
    });
    // And each place where a thread may have to look at the size of the memory again, in the program that is about that.
    let module = module_for_races(&programs[2].0, false);
    let [refreshes, _] = module.refreshes();
    assert_eq!(refreshes.len(), 4, "after a lock was taken and a record is done, and before the call in a record of either kind");
    parallel(&refreshes, |at| {
        let mut m = module.clone();
        m.leave_out(*at);
        let end = fails(2, &m, 240).unwrap_or_else(|| panic!("nothing shows that the size has to be looked at again at {at:?}"));
        assert!(end.contains("beyond the size that is known here"), "{end}");
    });
    let changes: Vec<_> = changes.into_iter().collect();
    let left = parallel(&changes, |((f, at, op), all)| {
        let name = if *f >= 0 { format!("{f} {op:#x}") } else { format!("{f}:{at} {op:#x}") };
        let orders = if NOT_NEEDED.contains(&&name[..]) { 40 } else { 240 };
        let found = all.iter().any(|(k, m)| fails(*k, m, orders).is_some());
        (!found).then_some(name)
    });
    assert!(changes.iter().any(|((f, ..), _)| *f == GROWER), "no instruction of what makes the memory larger was changed");
    assert!(changes.len() > 60, "only {} instructions", changes.len());
    let mut left: Vec<String> = left.into_iter().flatten().collect();
    left.dedup(); // where the runtime has it at more than one place
    assert_eq!(left, NOT_NEEDED, "nothing shows that these of {} are needed", changes.len());
}

/// The function of the runtime and the instruction. Two notifications: a thread that waits
/// for a record sleeps for a short time only (`Task`), and what nobody comes for its owner does itself
/// (`WakePool`; see [`the_pool_wakes_up_again`]). And the exchange of `POOL`: who gets there has made a
/// thread search when none did, and the next one can only do so when that is over, so the word `IDLE`
/// gives the order.
const NOT_NEEDED: [&str; 3] = ["9 0x0", "19 0x41", "19 0x0"];

/// A program for the test above, and what it prints. The host calls `other` in another thread.
fn locks_and_events() -> (Program, String) {
    let mut pb = ProgramBuilder::new();
    let c = common(&mut pb);
    let tree = tree(&mut pb, c.spin);
    let work = pb.func("work", &[Ty::I64], Ty::Unit, |fb, p| {
        // The size may be any here, but not less than at the start.
        let grown = fb.let_(Ty::I64, mem_grow(int(40_000)), |fb, at| {
            let same = sub(load64(at.clone()), p[0].clone());
            let steps = vec![
                store64(at.clone(), p[0].clone()),
                lock(),
                change(COUNT, 1),
                store64(int(COUNT), add(load64(int(COUNT)), same)),
                unlock(),
            ];
            seqs(fb, steps, call(c.finish, vec![]))
        });
        if_(lt(mem_size(), int(INITIAL_MEMORY)), abort(int(1)), grown, Ty::Unit)
    });
    let other = pb.func("other", &[Ty::I64], Ty::I64, |fb, p| {
        let x = load64(int(TEXT));
        let size = if_(lt(mem_grow(int(0)), int(INITIAL_MEMORY)), abort(int(2)), Expr::Unit, Ty::Unit);
        let sum = store64(int(COUNT), add(load64(int(COUNT)), mul(x, p[0].clone())));
        seqs(fb, vec![size, lock(), sum, unlock(), call(c.finish, vec![])], int(0))
    });
    pb.export("other", other);
    let mut p = main_of(pb, |fb| {
        vec![
            spawns(fb, work, 4, |i| vec![int(i + 1)]),
            call(c.join, vec![int(5)]),
            spawns(fb, work, 3, |i| vec![int(i + 1)]),
            call(c.join, vec![int(8)]),
            print(load64(int(COUNT))),
            print(call(tree, vec![int(2)])),
        ]
    });
    p.data.push((TEXT, 100i64.to_le_bytes().to_vec()));
    (p, "507\n9\n".to_string())
}

/// Where these programs have the number 100 from the start.
const TEXT: i64 = 2048;

/// Another one, with `Par` in several threads, and in one of them again after a quiet time.
fn tree_on_threads() -> (Program, String) {
    let mut pb = ProgramBuilder::new();
    let c = common(&mut pb);
    let tree = tree(&mut pb, c.spin);
    let thread = pb.func("thread", &[Ty::I64], Ty::Unit, |fb, p| {
        fb.let_(Ty::I64, call(tree, vec![p[0].clone()]), |fb, x| {
            let sum = store64(int(COUNT), add(load64(int(COUNT)), x));
            seqs(fb, vec![lock(), sum, unlock()], call(c.finish, vec![]))
        })
    });
    let other = pb.func("other", &[Ty::I64], Ty::I64, |_, _| int(0));
    pb.export("other", other);
    let p = main_of(pb, |fb| {
        vec![
            spawns(fb, thread, 2, |_| vec![int(3)]),
            print(call(tree, vec![int(4)])),
            call(c.join, vec![int(2)]),
            print(load64(int(COUNT))),
            call(c.spin, vec![int(2000)]),
            // More threads than before, so that there are new ones.
            spawns(fb, thread, 4, |_| vec![int(1)]),
            print(call(tree, vec![int(3)])),
            call(c.join, vec![int(6)]),
            print(load64(int(COUNT))),
        ]
    });
    (p, "81\n54\n27\n66\n".to_string())
}

/// And one whose threads pass each other memory in every way: as an argument and as the result of a call in a
/// `Par`, to a new thread and to one that is used again, and in a word under a lock. Each time it is a new page.
fn growing_tree() -> (Program, String) {
    let mut pb = ProgramBuilder::new();
    let c = common(&mut pb);
    // `n` in new memory.
    let new = pb.func("new", &[Ty::I64], Ty::I64, |fb, p| {
        fb.let_(Ty::I64, mem_grow(int(65536)), |fb, at| fb.seq(store64(at.clone(), p[0].clone()), at))
    });
    // Adds up what the threads get, and writes to what the one before got.
    let count = pb.func("count", &[Ty::I64], Ty::Unit, |fb, p| {
        fb.let_(Ty::I64, load64(p[0].clone()), |fb, x| {
            let sum = store64(int(COUNT), add(load64(int(COUNT)), x));
            let swap = fb.let_(Ty::I64, load64(int(BOX)), |fb, at| fb.seq(store64(int(BOX), p[0].clone()), store64(at, int(100))));
            seqs(fb, vec![call(c.spin, vec![int(50)]), lock(), sum, swap, unlock()], call(c.finish, vec![]))
        })
    });
    // The sum of the leaves, each one more than its number, in new memory.
    let tree = pb.declare("tree", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(tree, |fb, p| {
        let n = p[0].clone();
        let leaf = fb.let_(Ty::I64, load64(p[1].clone()), |fb, x| fb.seq(call(c.spin, vec![int(200)]), call(new, vec![add(x, int(1))])));
        let calls = (0..3).map(|i| (Ty::I64, tree, vec![sub(n.clone(), int(1)), call(new, vec![int(i)])])).collect();
        let more = par(fb, calls, |_, r| call(new, vec![r.iter().map(|at| load64(at.clone())).reduce(add).unwrap()]));
        if_(eq(n, int(0)), leaf, more, Ty::I64)
    });
    let other = pb.func("other", &[Ty::I64], Ty::I64, |_, _| int(0));
    pb.export("other", other);
    let p = main_of(pb, |_| {
        let spawn = |i: i64| Expr::Spawn { func: count, args: vec![call(new, vec![int(i)])] };
        vec![
            store64(int(BOX), call(new, vec![int(0)])),
            spawn(1),
            spawn(2),
            print(load64(call(tree, vec![int(2), int(0)]))),
            call(c.join, vec![int(2)]),
            spawn(3),
            spawn(4),
            spawn(5),
            print(load64(call(tree, vec![int(1), int(0)]))),
            call(c.join, vec![int(5)]),
            print(load64(int(COUNT))),
        ]
    });
    (p, "18\n6\n15\n".to_string())
}

/// The address of new memory.
const BOX: i64 = 1280;

/// The threads of the pool sleep when there is nothing to do, and what is pushed later wakes one:
/// then the second of two calls can end before the first, which it never does in one thread.
#[test]
fn the_pool_wakes_up_again() {
    let mut pb = ProgramBuilder::new();
    let c = common(&mut pb);
    let tree = tree(&mut pb, c.spin);
    let say = pb.func("say", &[Ty::I64], Ty::Unit, |fb, p| seqs(fb, vec![call(c.spin, vec![int(3000)]), print(p[0].clone())], Expr::Unit));
    let p = main_of(pb, |fb| {
        let quiet = call(c.spin, vec![int(20_000)]);
        let two = par(fb, vec![(Ty::Unit, say, vec![int(1)]), (Ty::Unit, say, vec![int(2)])], |_, _| Expr::Unit);
        vec![print(call(tree, vec![int(2)])), quiet, two]
    });
    for optimize in MODES {
        let mut module = module_for_races(&p, optimize);
        module.hurry();
        // How often the second call was the first to end.
        let turned = |module: &Module| {
            let seeds: Vec<u64> = (0..40).collect();
            let turned = parallel(&seeds, |seed| {
                let mut m = Machine::new(module, Host { seed: *seed, ..Host::default() });
                assert_eq!(m.main(), End::Returned(0));
                let text = String::from_utf8_lossy(&m.output);
                assert!(["9\n1\n2\n", "9\n2\n1\n"].contains(&&text[..]), "{text}");
                text.ends_with("1\n")
            });
            turned.iter().filter(|t| **t).count()
        };
        assert!(turned(&module) > 5, "{}", turned(&module));
        let wake = module.atomics().into_iter().find(|(f, _, op)| (*f, *op) == (module.runtime() + 19, 0)).expect("the notification");
        module.weaken(wake);
        assert_eq!(turned(&module), 0, "without the notification of `WakePool`");
    }
}

/// `tree(n)` is `3^n`, counted by as many calls, each of which takes a while.
fn tree(pb: &mut ProgramBuilder, spin: FuncId) -> FuncId {
    let tree = pb.declare("tree", &[Ty::I64], Ty::I64);
    pb.define(tree, |fb, p| {
        let less = || vec![sub(p[0].clone(), int(1))];
        let more = par(fb, vec![(Ty::I64, tree, less()), (Ty::I64, tree, less()), (Ty::I64, tree, less())], |_, r| {
            add(add(r[0].clone(), r[1].clone()), r[2].clone())
        });
        let one = fb.seq(call(spin, vec![int(60)]), int(1));
        if_(eq(p[0].clone(), int(0)), one, more, Ty::I64)
    });
    tree
}

/// Two threads take turns, and each wakes the other: a wake-up that is lost ends it.
#[test]
fn taking_turns() {
    let make = |n: i64| {
        let mut pb = ProgramBuilder::new();
        let c = common(&mut pb);
        // `turn(me, n)`: `n` times waits until the word is `me` and makes it `1 - me`.
        let turn = pb.declare("turn", &[Ty::I64, Ty::I64], Ty::Unit);
        pb.define(turn, |fb, p| {
            let (me, n) = (p[0].clone(), p[1].clone());
            let mine = seqs(
                fb,
                vec![change(COUNT, 1), store_word(EVENT, sub(int(1), me.clone())), unlock(), wake(EVENT, 1)],
                call(turn, vec![me.clone(), sub(n.clone(), int(1))]),
            );
            let other = seqs(fb, vec![unlock(), wait(EVENT, sub(int(1), me.clone()))], call(turn, vec![me.clone(), n.clone()]));
            let look = fb.seq(lock(), if_(eq(load64(int(EVENT)), me), mine, other, Ty::Unit));
            if_(eq(n, int(0)), call(c.finish, vec![]), look, Ty::Unit)
        });
        main_of(pb, |fb| vec![spawns(fb, turn, 2, |i| vec![int(i), int(n)]), call(c.join, vec![int(2)]), print(load64(int(COUNT)))])
    };
    everywhere("turns", (5, 5_000), 10, make, |n| vec![2 * n]);
}

/// Each thread has a word of its own, which starts as 0 and is what it was after other threads
/// set theirs. It is where the program's allocator keeps its free lists.
#[test]
fn every_thread_has_its_own_word() {
    let make = |n: i64| {
        let mut pb = ProgramBuilder::new();
        let c = common(&mut pb);
        let own = || prim(PrimOp::Own, vec![]);
        let set = |e| prim(PrimOp::SetOwn, vec![e]);
        let good = |fb: &mut Fb, want: Expr| {
            let add = seqs(fb, vec![lock(), change(COUNT, 1)], unlock());
            if_(eq(own(), want), add, Expr::Unit, Ty::Unit)
        };
        let thread = pb.func("thread", &[Ty::I64], Ty::Unit, |fb, p| {
            let steps = vec![
                good(fb, int(0)),
                set(p[0].clone()),
                call(c.spin, vec![int(n)]),
                good(fb, p[0].clone()),
                set(add(p[0].clone(), int(1 << 40))),
                call(c.spin, vec![int(n)]),
                good(fb, add(p[0].clone(), int(1 << 40))),
                call(c.finish, vec![]),
            ];
            seqs(fb, steps, Expr::Unit)
        });
        main_of(pb, |fb| {
            vec![
                good(fb, int(0)),
                set(int(77)),
                spawns(fb, thread, 6, |i| vec![int(i + 1)]),
                call(c.join, vec![int(6)]),
                // Threads that start when others have ended, on what those leave.
                spawns(fb, thread, 6, |i| vec![int(i + 11)]),
                call(c.join, vec![int(12)]),
                good(fb, int(77)),
                print(load64(int(COUNT))),
            ]
        })
    };
    everywhere("own", (1, 20_000), 10, make, |_| vec![2 + 12 * 3]);
}

/// Memory that several threads ask for at once: no two get the same, and it is all there.
#[test]
fn growing_from_every_thread() {
    let make = |n: i64| {
        let mut pb = ProgramBuilder::new();
        let c = common(&mut pb);
        // Grows `n` times by some bytes, and writes and reads all of them.
        let grow = pb.declare("grow", &[Ty::I64, Ty::I64], Ty::Unit);
        let sum = pb.declare("sum", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
        pb.define(sum, |_, p| {
            let more = call(sum, vec![add(p[0].clone(), int(8)), sub(p[1].clone(), int(1)), add(p[2].clone(), load64(p[0].clone()))]);
            if_(eq(p[1].clone(), int(0)), p[2].clone(), more, Ty::I64)
        });
        pb.define(grow, |fb, p| {
            let (n, id) = (p[0].clone(), p[1].clone());
            let next = call(grow, vec![sub(n.clone(), int(1)), id.clone()]);
            let more = fb.let_(Ty::I64, mem_grow(int(4096)), |fb, at| {
                fb.seq(
                    fill64(at.clone(), int(512), id.clone()),
                    if_(eq(call(sum, vec![at, int(512), int(0)]), mul(id, int(512))), next, abort(int(99)), Ty::Unit),
                )
            });
            if_(eq(n, int(0)), call(c.finish, vec![]), more, Ty::Unit)
        });
        main_of(pb, |fb| {
            vec![
                spawns(fb, grow, 5, |i| vec![int(n), int(i + 1)]),
                call(grow, vec![int(n), int(9)]),
                call(c.join, vec![int(6)]),
                print(mem_size()),
            ]
        })
    };
    everywhere("grow", (3, 2_000), 10, make, |n| vec![INITIAL_MEMORY + 6 * n * 4096]);
}

/// Memory that one thread asked for is there for a thread that is told its address, under a lock
/// or as the result of a call. (An executable may keep the size it checks against in a register.)
#[test]
fn memory_from_another_thread() {
    let make = |n: i64| {
        let mut pb = ProgramBuilder::new();
        let c = common(&mut pb);
        // Puts new memory in the box when that is empty, `n` times.
        let give = pb.declare("give", &[Ty::I64], Ty::Unit);
        pb.define(give, |fb, p| {
            let n = p[0].clone();
            let full = fb.seq(unlock(), call(give, vec![n.clone()]));
            let fill = fb.let_(Ty::I64, mem_grow(int(8192)), |fb, at| {
                let steps = vec![store64(add(at.clone(), int(8184)), n.clone()), store64(int(BOX), at), unlock()];
                seqs(fb, steps, call(give, vec![sub(n.clone(), int(1))]))
            });
            let look = fb.seq(lock(), if_(eq(load64(int(BOX)), int(0)), fill, full, Ty::Unit));
            if_(eq(n, int(0)), call(c.finish, vec![]), look, Ty::Unit)
        });
        // Takes it out, `n` times: the sum of what was in it.
        let take = pb.declare("take", &[Ty::I64, Ty::I64], Ty::I64);
        pb.define(take, |fb, p| {
            let (n, sum) = (p[0].clone(), p[1].clone());
            let look = fb.let_(Ty::I64, load64(int(BOX)), |fb, at| {
                let none = fb.seq(unlock(), call(take, vec![n.clone(), sum.clone()]));
                let sum = add(sum.clone(), load64(add(at.clone(), int(8184))));
                let some = seqs(fb, vec![store64(int(BOX), int(0)), unlock()], call(take, vec![sub(n.clone(), int(1)), sum]));
                if_(eq(at, int(0)), none, some, Ty::I64)
            });
            let look = fb.seq(lock(), look);
            if_(eq(n, int(0)), p[1].clone(), look, Ty::I64)
        });
        // New memory with `n` at its end, after a while.
        let make = pb.func("make", &[Ty::I64], Ty::I64, |fb, p| {
            let grown = fb.let_(Ty::I64, mem_grow(int(8192)), |fb, at| fb.seq(store64(add(at.clone(), int(8184)), p[0].clone()), at));
            fb.seq(call(c.spin, vec![int(500)]), grown)
        });
        let rounds = pb.declare("rounds", &[Ty::I64, Ty::I64], Ty::I64);
        pb.define(rounds, |fb, p| {
            let n = p[0].clone();
            let calls = (0..3).map(|i| (Ty::I64, make, vec![add(n.clone(), int(i))])).collect();
            let more = par(fb, calls, |_, r| {
                let last = |i: usize| load64(add(r[i].clone(), int(8184)));
                call(rounds, vec![sub(n.clone(), int(1)), add(p[1].clone(), add(last(0), add(last(1), last(2))))])
            });
            if_(eq(n, int(0)), p[1].clone(), more, Ty::I64)
        });
        main_of(pb, |_| {
            vec![
                Expr::Spawn { func: give, args: vec![int(n)] },
                print(call(take, vec![int(n), int(0)])),
                call(c.join, vec![int(1)]),
                print(call(rounds, vec![int(n), int(0)])),
            ]
        })
    };
    let sum = |n: i64| n * (n + 1) / 2;
    // (Nothing for the interpreter to do: without a seed it never leaves a thread that asks in a loop.)
    everywhere("passed on", (0, 500), 5, make, |n| vec![sum(n), 3 * sum(n) + 3 * n]);
}

/// Numbers and bytes that several threads print come out whole, all of them, once.
#[test]
fn every_print_is_whole() {
    let make = |n: i64| {
        let mut pb = ProgramBuilder::new();
        let c = common(&mut pb);
        let say = pb.declare("say", &[Ty::I64], Ty::Unit);
        pb.define(say, |fb, p| {
            let more = call(say, vec![sub(p[0].clone(), int(1))]);
            let more = seqs(fb, vec![print(int(-123_456_789_012_345)), print_bytes(int(2048), int(17))], more);
            if_(eq(p[0].clone(), int(0)), call(c.finish, vec![]), more, Ty::Unit)
        });
        main_of(pb, |fb| {
            let text = i64::from_le_bytes(*b"-1234567");
            let rest = i64::from_le_bytes(*b"89012345");
            vec![
                store64(int(2048), int(text)),
                store64(int(2056), int(rest)),
                store8(int(2064), int(10)),
                spawns(fb, say, 4, |_| vec![int(n)]),
                call(say, vec![int(n)]),
                call(c.join, vec![int(5)]),
            ]
        })
    };
    everywhere("print", (4, 3_000), 10, make, |n| vec![-123_456_789_012_345; 10 * n as usize]);
}

/// Threads that use `Par`, started by the calls of one.
#[test]
fn threads_and_par_together() {
    let make = |n: i64| {
        let mut pb = ProgramBuilder::new();
        let c = common(&mut pb);
        let tree = pb.declare("tree", &[Ty::I64], Ty::I64);
        pb.define(tree, |fb, p| {
            let less = || vec![sub(p[0].clone(), int(1))];
            let more = par(fb, vec![(Ty::I64, tree, less()), (Ty::I64, tree, less()), (Ty::I64, tree, less())], |_, r| {
                add(add(r[0].clone(), r[1].clone()), r[2].clone())
            });
            if_(eq(p[0].clone(), int(0)), int(1), more, Ty::I64)
        });
        let thread = pb.func("thread", &[Ty::I64], Ty::Unit, |fb, p| {
            fb.let_(Ty::I64, call(tree, vec![p[0].clone()]), |fb, x| {
                let sum = store64(int(COUNT), add(load64(int(COUNT)), x));
                seqs(fb, vec![lock(), sum, unlock()], call(c.finish, vec![]))
            })
        });
        let start = pb.declare("start", &[Ty::I64, Ty::I64], Ty::Unit);
        pb.define(start, |fb, p| {
            let less = || vec![sub(p[0].clone(), int(1)), p[1].clone()];
            let more = par(fb, vec![(Ty::Unit, start, less()), (Ty::Unit, start, less())], |_, _| Expr::Unit);
            if_(eq(p[0].clone(), int(0)), Expr::Spawn { func: thread, args: vec![p[1].clone()] }, more, Ty::Unit)
        });
        main_of(pb, |_| vec![call(start, vec![int(4), int(n)]), call(c.join, vec![int(16)]), print(load64(int(COUNT)))])
    };
    everywhere("both", (2, 9), 10, make, |n| vec![16 * 3i64.pow(n as u32)]);
}

/// One thread ends the program while others compute, print and wait: its status, and every
/// print that came before, once.
#[test]
fn any_thread_ends_the_program() {
    let mut pb = ProgramBuilder::new();
    let c = common(&mut pb);
    let end = pb.func("end", &[Ty::I64], Ty::Unit, |fb, p| {
        seqs(fb, vec![print(int(5)), call(c.spin, vec![int(1000)]), abort(p[0].clone())], Expr::Unit)
    });
    let forever = pb.declare("forever", &[], Ty::Unit);
    pb.define(forever, |fb, _| fb.seq(call(c.spin, vec![int(10)]), call(forever, vec![])));
    let p = main_of(pb, |fb| {
        vec![spawns(fb, forever, 2, |_| vec![]), spawns(fb, end, 3, |_| vec![int(41)]), call(c.join, vec![int(1)]), print(int(6))]
    });
    for mode in NATIVE_MODES {
        let elf = emit_native(&p, mode).expect("emit");
        for i in 0..20 {
            let (output, status) = run_elf_bounded(&elf).unwrap_or_else(|e| panic!("{mode:?} run {i}: {e}"));
            assert_eq!(status, 41, "{mode:?} run {i}");
            assert!(
                [&b"5\n"[..], b"5\n5\n", b"5\n5\n5\n"].contains(&&output[..]),
                "{mode:?} run {i}: {:?}",
                String::from_utf8_lossy(&output)
            );
        }
    }
}

/// The program ends while other threads print: what is held back then is written once, and
/// whole, and nothing comes after it.
#[test]
fn the_last_output_is_written_once() {
    let mut pb = ProgramBuilder::new();
    let forever = pb.declare("forever", &[], Ty::Unit);
    pb.define(forever, |fb, _| seqs(fb, vec![print_bytes(int(2048), int(16))], call(forever, vec![])));
    let count = pb.declare("count", &[Ty::I64], Ty::Unit);
    pb.define(count, |fb, p| {
        let more = seqs(fb, vec![print(p[0].clone())], call(count, vec![sub(p[0].clone(), int(1))]));
        if_(eq(p[0].clone(), int(0)), Expr::Unit, more, Ty::Unit)
    });
    let p = main_of(pb, |fb| {
        vec![
            store64(int(2048), int(i64::from_le_bytes(*b"abcdefgh"))),
            store64(int(2056), int(i64::from_le_bytes(*b"ijklmno\n"))),
            spawns(fb, forever, 3, |_| vec![]),
            call(count, vec![int(3000)]),
        ]
    });
    let want: Vec<String> = (1..=3000).rev().map(|n: i64| n.to_string()).collect();
    for mode in NATIVE_MODES {
        let elf = emit_native(&p, mode).expect("emit");
        for i in 0..40 {
            let (output, status) = run_elf_bounded(&elf).unwrap_or_else(|e| panic!("{mode:?} run {i}: {e}"));
            let text = String::from_utf8(output).expect("text");
            assert_eq!((status, text.ends_with('\n')), (0, true), "{mode:?} run {i}");
            let got: Vec<&str> = text.lines().filter(|l| *l != "abcdefghijklmno").collect();
            assert!(got == want, "{mode:?} run {i}: {} lines of the first thread, or one that is torn", got.len());
        }
    }
}

// ----- The order of memory -----
//
// Every word that the threads of a program share is written by the runtime with an order that a processor may
// otherwise change, and ARM64 does (`docs/internals/arm64.md` has the table). These programs count what
// arrives too late. With an order taken away on purpose they fail within a second or two on an Apple M4.

/// Runs a program that prints how often something went wrong: never.
fn never_wrong(name: &str, times: usize, p: &Program) {
    for mode in NATIVE_MODES {
        let elf = emit_native(p, mode).expect("emit");
        for i in 0..times {
            let (output, status) = run_elf_bounded(&elf).unwrap_or_else(|e| panic!("{name} {mode:?} run {i}: {e}"));
            assert_eq!((String::from_utf8_lossy(&output).as_ref(), status), ("0\n", 0), "{name} {mode:?} run {i}");
        }
    }
}

fn or(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Or, vec![a, b])
}

/// The arguments of a call that another thread makes are those of this `Par`, and so are the results: a
/// record is used again at once, so what comes too late is from the round before.
#[test]
fn what_a_record_carries() {
    // Several cache lines, which arrive one by one.
    const WORDS: i64 = 44;
    let mut pb = ProgramBuilder::new();
    let c = common(&mut pb);
    let many = pb.data("Many", &[("Many", &[Ty::I64; WORDS as usize])]);
    // Each word is `k` times its own number: what is not is in the first result.
    let word = |k: &Expr, i: i64| mul(k.clone(), int(2 * i + 3));
    let wrong =
        |k: &Expr, words: &[Expr]| (0..).zip(words).fold(int(0), |sum, (i, w)| or(sum, prim(PrimOp::Xor, vec![w.clone(), word(k, i)])));
    let mut params = vec![Ty::I64, Ty::I64];
    params.extend([Ty::I64; WORDS as usize]);
    let carry = pb.func("carry", &params, Ty::Data(many), |fb, p| {
        let bad = wrong(&p[0], &p[2..]);
        let results = |bad: Expr| ctor(many, 0, std::iter::once(bad).chain((1..WORDS).map(|i| word(&p[0], i))).collect());
        fb.let_(Ty::I64, bad, |fb, bad| fb.seq(call(c.spin, vec![p[1].clone()]), results(bad)))
    });
    let rounds = pb.declare("rounds", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(rounds, |fb, p| {
        let n = &p[0];
        // The first call takes longer, so that there is time to take the second.
        let args = |k: Expr, turns: i64| {
            let turns = add(int(turns), prim(PrimOp::And, vec![n.clone(), int(63)]));
            [k.clone(), turns].into_iter().chain((0..WORDS).map(|i| word(&k, i))).collect::<Vec<_>>()
        };
        let other = add(n.clone(), int(1 << 40));
        let calls = vec![(Ty::Data(many), carry, args(n.clone(), 150)), (Ty::Data(many), carry, args(other.clone(), 0))];
        let more = par(fb, calls, |fb, r| {
            fb.match_(r[0].clone(), many, Ty::I64, |fb, _, a| {
                fb.match_(r[1].clone(), many, Ty::I64, |_, _, b| {
                    let bad = [(n, &a), (&other, &b)].into_iter().fold(p[1].clone(), |sum, (k, r)| {
                        let rest =
                            (1..).zip(&r[1..]).fold(r[0].clone(), |sum, (i, w)| or(sum, prim(PrimOp::Xor, vec![w.clone(), word(k, i)])));
                        or(sum, rest)
                    });
                    call(rounds, vec![sub(n.clone(), int(1)), bad])
                })
            })
        });
        if_(eq(n.clone(), int(0)), p[1].clone(), more, Ty::I64)
    });
    let p = main_of(pb, |_| vec![print(call(rounds, vec![int(500_000), int(0)]))]);
    never_wrong("record", 2, &p);
}

/// What one thread wrote under a lock is there for the next that has it, however many words it is and
/// wherever they are.
#[test]
fn what_a_lock_guards() {
    const WORDS: i64 = 8;
    let at = |i: i64| int(4096 + 256 * i);
    let mut pb = ProgramBuilder::new();
    let c = common(&mut pb);
    let turns = pb.declare("turns", &[Ty::I64], Ty::Unit);
    pb.define(turns, |fb, p| {
        let first = load64(at(0));
        let step = fb.let_(Ty::I64, first, |fb, n| {
            let bad = (1..WORDS).fold(int(0), |sum, i| or(sum, prim(PrimOp::Xor, vec![load64(at(i)), n.clone()])));
            let mut steps = vec![if_(eq(bad, int(0)), Expr::Unit, change(COUNT, 1), Ty::Unit)];
            steps.extend((0..WORDS).rev().map(|i| store64(at(i), add(n.clone(), int(1)))));
            steps.push(unlock());
            seqs(fb, steps, call(turns, vec![sub(p[0].clone(), int(1))]))
        });
        let more = fb.seq(lock(), step);
        if_(eq(p[0].clone(), int(0)), call(c.finish, vec![]), more, Ty::Unit)
    });
    let n = 1_000_000;
    let p = main_of(pb, |fb| {
        vec![
            spawns(fb, turns, 3, |_| vec![int(n)]),
            call(c.join, vec![int(3)]),
            print(add(load64(int(COUNT)), sub(load64(at(0)), int(3 * n)))),
        ]
    });
    never_wrong("lock", 2, &p);
}

/// A push wakes a thread that is about to sleep, or that one finds the record. Here the first call
/// waits for what the second does, and gives up after a second or so.
#[test]
fn a_push_is_never_overlooked() {
    const FLAG: i64 = 2048;
    let processors = std::thread::available_parallelism().map_or(1, usize::from);
    if processors < 2 {
        return println!("skipped: one processor, so there is no pool");
    }
    let mut pb = ProgramBuilder::new();
    let c = common(&mut pb);
    // 1 if the flag did not become `k`. (Without the lock the word could be read once for all turns.)
    let look = pb.declare("look", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(look, |fb, p| {
        let now = fb.let_(Ty::I64, load64(int(FLAG)), |fb, flag| {
            let again = call(look, vec![p[0].clone(), sub(p[1].clone(), int(1))]);
            let more = if_(eq(p[1].clone(), int(0)), int(1), again, Ty::I64);
            fb.seq(unlock(), if_(eq(flag, p[0].clone()), int(0), more, Ty::I64))
        });
        fb.seq(lock(), now)
    });
    let raise = pb.func("raise", &[Ty::I64], Ty::Unit, |fb, p| seqs(fb, vec![lock(), store64(int(FLAG), p[0].clone())], unlock()));
    let rounds = pb.declare("rounds", &[Ty::I64, Ty::I64], Ty::I64);
    pb.define(rounds, |fb, p| {
        let n = &p[0];
        let calls = vec![(Ty::I64, look, vec![n.clone(), int(100_000_000)]), (Ty::Unit, raise, vec![n.clone()])];
        // Threads of the pool search for some microseconds before they sleep: every time in that range
        // comes up.
        let pause = call(c.spin, vec![prim(PrimOp::And, vec![mul(n.clone(), int(1_237)), int((1 << 16) - 1)])]);
        let more =
            par(fb, calls, |_, r| if_(eq(r[0].clone(), int(0)), call(rounds, vec![sub(n.clone(), int(1)), int(0)]), int(1), Ty::I64));
        let more = fb.seq(pause, more);
        if_(eq(n.clone(), int(0)), p[1].clone(), more, Ty::I64)
    });
    let p = main_of(pb, |_| vec![print(call(rounds, vec![int(20_000), int(0)]))]);
    never_wrong("push", 2, &p);
}

/// Threads that come and go: each finds its own word 0, which the thread before it on the same stack
/// set with the last thing it did, and gets its own arguments.
#[test]
fn what_a_thread_leaves_behind() {
    let mut pb = ProgramBuilder::new();
    let c = common(&mut pb);
    let thread = pb.func("thread", &[Ty::I64, Ty::I64, Ty::I64], Ty::Unit, |fb, p| {
        let own = prim(PrimOp::Own, vec![]);
        let wrong = or(own, prim(PrimOp::Xor, vec![mul(p[0].clone(), int(3)), or(p[1].clone(), p[2].clone())]));
        let steps = vec![
            if_(eq(wrong, int(0)), Expr::Unit, seqs(&mut *fb, vec![lock(), change(COUNT, 1)], unlock()), Ty::Unit),
            call(c.finish, vec![]),
            prim(PrimOp::SetOwn, vec![p[0].clone()]),
        ];
        seqs(fb, steps, Expr::Unit)
    });
    let rounds = pb.declare("rounds", &[Ty::I64, Ty::I64], Ty::Unit);
    pb.define(rounds, |fb, p| {
        let more = |fb: &mut Fb| {
            let start = |i: i64| {
                let k = add(p[0].clone(), int(i));
                Expr::Spawn { func: thread, args: vec![k.clone(), mul(k, int(3)), int(0)] }
            };
            let last = call(rounds, vec![sub(p[0].clone(), int(1)), add(p[1].clone(), int(2))]);
            seqs(fb, vec![start(7), start(9), call(c.join, vec![p[1].clone()])], last)
        };
        let more = more(fb);
        if_(eq(p[0].clone(), int(0)), Expr::Unit, more, Ty::Unit)
    });
    let p = main_of(pb, |_| vec![call(rounds, vec![int(10_000), int(2)]), print(load64(int(COUNT)))]);
    never_wrong("own", 1, &p);
}

/// Threads that go through parts of one array side by side with vector instructions, whose lanes end where the part does: no
/// load and no store takes a byte of the neighbour's. (What each instruction does is compared in `common/vectors.rs`.)
#[test]
fn vector_loops_side_by_side() {
    // Loops with many lanes and with few end where the first two do, and one element at a time is left for the third.
    const LENGTHS: [i64; 3] = [48, 64, 45];
    const WORDS: i64 = 2048;
    const BYTES: i64 = 4096;
    let mut pb = ProgramBuilder::new();
    let words = sum_and_put(&mut pb);
    let sum = pb.declare("sum_bytes", &[Ty::I64, Ty::I64, Ty::I64], Ty::I64);
    pb.define(sum, |_, p| {
        let more = call(sum, vec![add(p[0].clone(), int(1)), sub(p[1].clone(), int(1)), add(p[2].clone(), load8(p[0].clone()))]);
        if_(eq(p[1].clone(), int(0)), p[2].clone(), more, Ty::I64)
    });
    let put = pb.declare("put_bytes", &[Ty::I64, Ty::I64, Ty::I64], Ty::Unit);
    pb.define(put, |fb, p| {
        let one = store8(p[0].clone(), add(load8(p[0].clone()), p[2].clone()));
        let more = fb.seq(one, call(put, vec![add(p[0].clone(), int(1)), sub(p[1].clone(), int(1)), p[2].clone()]));
        if_(eq(p[1].clone(), int(0)), Expr::Unit, more, Ty::Unit)
    });
    let mut p = main_of(pb, |fb| {
        let mut steps = Vec::new();
        for ((sum, put), start, size) in [(words, WORDS, 8), ((sum, put), BYTES, 1)] {
            let parts = || (0..3).map(move |i| (start + size * LENGTHS[..i].iter().sum::<i64>(), LENGTHS[i], i as i64));
            // Three writers, then three that read everything, and three that read their part while the others write theirs.
            let puts = parts().map(|(at, n, i)| (Ty::Unit, put, vec![int(at), int(n), int(2 * i + 3)])).collect();
            steps.push(par(fb, puts, |_, _| Expr::Unit));
            let all = (0..3).map(|i| (Ty::I64, sum, vec![int(start), int(LENGTHS.iter().sum()), int(i)])).collect();
            steps.push(par(fb, all, |_, r| print(add(r[0].clone(), add(r[1].clone(), r[2].clone())))));
            for reads in 0..3 {
                let mixed = parts().map(|(at, n, i)| {
                    if i == reads {
                        (Ty::I64, sum, vec![int(at), int(n), int(0)])
                    } else {
                        (Ty::Unit, put, vec![int(at), int(n), int(1)])
                    }
                });
                steps.push(par(fb, mixed.collect(), |_, r| print(r[reads as usize].clone())));
            }
            steps.push(print(call(sum, vec![int(start), int(LENGTHS.iter().sum()), int(0)])));
        }
        steps
    });
    // No two bytes near each other are the same.
    p.data = vec![(WORDS, (0..BYTES).map(|k| (k * 7 % 251) as u8).collect())];
    let want = interp_session(&p, &[("main", vec![])], None).expect("the interpreter").output;
    let text = String::from_utf8(want).unwrap();
    in_many_orders("vector loops side by side", &p, 40, &text);
    // The machine would have seen it: each access one byte further is a race in some order, or gives something else.
    let module = module_for_races(&p, true);
    let fails = |module: &Module, seed| {
        let mut m = Machine::new(module, Host { seed, ..Host::default() });
        let end = m.main();
        ((end != End::Returned(0) || m.output != text.as_bytes()).then_some(end), m.vectors)
    };
    let accesses: Vec<(usize, usize)> = fails(&module, 0).1.into_iter().collect();
    let ends = parallel(&accesses, |at| {
        let mut m = module.clone();
        m.shift(*at, 1);
        (0..40).find_map(|seed| fails(&m, seed).0).unwrap_or_else(|| panic!("nothing shows that the access at {at:?} is one byte too far"))
    });
    let races = ends.iter().filter(|e| matches!(e, End::Race(_))).count();
    assert!(accesses.len() >= 20 && races >= 10, "{} loads and stores of vectors, {races} races", accesses.len());
}
