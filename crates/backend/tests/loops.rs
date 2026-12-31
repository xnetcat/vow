//! Differential testing on random loop nests over arrays, the shape real programs have
//! once compiled: loops are self tail calls, arrays are `[length][elements]` in the linear
//! memory, and addresses are sums of a base, a header, loop counters times element sizes
//! and constants. This is what the native optimiser rewrites most (loop-invariant code,
//! addressing modes, loop rotation, repeated loads, divisions by constants, inlining of
//! loops into loops, conditional moves, register pressure), so results, order of effects
//! and the final contents of the memory are compared in every mode.
//!
//! Every index is in range by construction: a variable is generated together with its
//! largest value, and expressions are only used as an index if their bound fits. Loops
//! count from 0 up to at most `LEN`, or down, and call only loops defined before them.

mod common;
use common::*;

const LEN: i64 = 9;

#[derive(Clone, Copy)]
struct Array {
    base: i64,
    len: i64,
    bytes: bool,
}

/// What a parameter of a loop function holds.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    /// The address of this array.
    Pointer(usize),
    /// An index in `0..=max`.
    Index(i64),
    Any,
}

#[derive(Clone)]
struct Loop {
    /// After the counter and the bound.
    params: Vec<Kind>,
    down: bool,
    /// Results: 1, or 2 to 8 in a data type (`Small` holds two, `Large` eight).
    ret: Ty,
}

type Env = Vec<(Expr, Kind)>;

struct Gen {
    rng: Rng,
    arrays: Vec<Array>,
    loops: Vec<Loop>,
    small: TypeId,
    large: TypeId,
    calls: u32,
    /// The result type of the function being built.
    ret: Ty,
}

const DIVISORS: [i64; 24] =
    [1, -1, 2, -2, 3, 5, 7, -7, 10, 12, 16, 60, 64, 100, 255, 256, 400, 1000, 65521, 1_000_003, 1 << 31, 1 << 33, -(1 << 33), i64::MIN];

impl Gen {
    fn constant(&mut self) -> i64 {
        match self.rng.below(8) {
            0 => self.rng.next() as i64,
            1 => [i64::MIN, i64::MAX, 1 << 31, (1 << 31) - 1, -(1 << 31), 1 << 32][self.rng.below(6)],
            _ => self.rng.below(40) as i64 - 12,
        }
    }

    fn pick(&mut self, env: &Env, want: impl Fn(Kind) -> bool) -> Option<(Expr, Kind)> {
        let found: Vec<&(Expr, Kind)> = env.iter().filter(|e| want(e.1)).collect();
        (!found.is_empty()).then(|| found[self.rng.below(found.len())].clone())
    }

    fn index_var(&mut self, env: &Env, limit: i64) -> Option<(Expr, i64)> {
        let v = self.pick(env, |k| matches!(k, Kind::Index(m) if m < limit))?;
        let Kind::Index(max) = v.1 else { unreachable!() };
        Some((v.0, max))
    }

    /// An expression with a value in `0..limit`.
    fn index(&mut self, env: &Env, limit: i64, depth: u32) -> Expr {
        let Some((v, max)) = self.index_var(env, limit) else {
            return int(self.rng.below(limit as usize) as i64);
        };
        let room = limit - 1 - max;
        match self.rng.below(10) {
            0 => int(self.rng.below(limit as usize) as i64),
            1 | 2 => add(v, int(self.rng.below(room as usize + 1) as i64)),
            3 => sub(int(max + self.rng.below(room as usize + 1) as i64), v),
            // row * width + column
            4 | 5 => match self.index_var(env, limit) {
                Some((u, other)) if max > 0 && (limit - 1 - other) / max > 0 => {
                    let width = 1 + self.rng.below(((limit - 1 - other) / max) as usize) as i64;
                    add(mul(v, int(width)), u)
                }
                _ => v,
            },
            6 => match self.index_var(env, limit) {
                Some((u, other)) if other <= room => {
                    let c = self.rng.below((room - other) as usize + 1) as i64;
                    if self.rng.chance(50) {
                        add(add(v, int(c)), u)
                    } else {
                        add(v, add(u, int(c)))
                    }
                }
                _ => v,
            },
            7 if depth > 0 => {
                let e = self.value(env, depth - 1);
                let mask = (limit as u64 + 1).next_power_of_two() as i64 / 2 - 1;
                prim(PrimOp::And, vec![e, int(mask.min(limit - 1).max(0))])
            }
            8 if depth > 0 => {
                let e = self.value(env, depth - 1);
                rem(add(rem(e, int(limit)), int(limit)), int(limit))
            }
            _ => v,
        }
    }

    /// A pointer to an array and which one it is.
    fn array(&mut self, env: &Env) -> (Expr, Array) {
        match self.pick(env, |k| matches!(k, Kind::Pointer(_))) {
            Some((p, Kind::Pointer(a))) if self.rng.chance(80) => (p, self.arrays[a]),
            _ => {
                let a = self.arrays[self.rng.below(self.arrays.len())];
                (int(a.base), a)
            }
        }
    }

    /// The address of a random element, in one of the ways a sum can be written.
    fn element(&mut self, env: &Env, depth: u32) -> (Expr, bool) {
        let (p, a) = self.array(env);
        let i = self.index(env, a.len, depth);
        if a.bytes {
            return (if self.rng.chance(50) { add(add(p, int(16)), i) } else { add(p, add(i, int(16))) }, true);
        }
        let scaled = if self.rng.chance(70) { mul(i, int(8)) } else { prim(PrimOp::Shl, vec![i, int(3)]) };
        let at = match self.rng.below(3) {
            0 => add(add(p, int(8)), scaled),
            1 => add(p, add(int(8), scaled)),
            _ => sub(p, sub(int(-8), scaled)),
        };
        (at, false)
    }

    fn load(&mut self, env: &Env, depth: u32) -> Expr {
        if self.rng.chance(15) {
            return load64(self.array(env).0); // the length
        }
        match self.element(env, depth) {
            (at, true) => load8(at),
            (at, false) => load64(at),
        }
    }

    fn cond(&mut self, env: &Env, depth: u32) -> Expr {
        let a = self.value(env, depth);
        let b = if self.rng.chance(60) { int(self.constant()) } else { self.value(env, depth) };
        let op = [PrimOp::Eq, PrimOp::Lt, PrimOp::Le][self.rng.below(3)];
        let c = if self.rng.chance(50) { prim(op, vec![a, b]) } else { prim(op, vec![b, a]) };
        match self.rng.below(6) {
            // a && b, a || b, !a
            0 => if_(c, self.cond(env, 0), boolean(false), Ty::Bool),
            1 => if_(c, boolean(true), self.cond(env, 0), Ty::Bool),
            2 => if_(c, boolean(false), boolean(true), Ty::Bool),
            _ => c,
        }
    }

    fn value(&mut self, env: &Env, depth: u32) -> Expr {
        if depth == 0 {
            return match self.pick(env, |_| true) {
                Some((v, _)) if self.rng.chance(75) => v,
                _ => int(self.constant()),
            };
        }
        let d = depth - 1;
        match self.rng.below(16) {
            0..=3 => self.load(env, d),
            4 => add(self.value(env, d), self.value(env, d)),
            5 => sub(self.value(env, d), self.value(env, d)),
            6 => mul(self.value(env, d), self.value(env, d)),
            7 | 8 => {
                let c = match self.rng.below(3) {
                    0 => self.constant(),
                    _ => DIVISORS[self.rng.below(DIVISORS.len())],
                };
                let c = int(if c == 0 { 9 } else { c });
                let a = self.value(env, d);
                if self.rng.chance(50) {
                    div(a, c)
                } else {
                    rem(a, c)
                }
            }
            9 => {
                // A divisor that varies: odd, so not zero.
                let b = prim(PrimOp::Or, vec![self.value(env, d), int(1)]);
                if self.rng.chance(50) {
                    div(self.value(env, d), b)
                } else {
                    rem(self.value(env, d), b)
                }
            }
            10 | 11 => {
                let op = [PrimOp::And, PrimOp::Or, PrimOp::Xor, PrimOp::Shl, PrimOp::ShrU, PrimOp::ShrS][self.rng.below(6)];
                let b = if self.rng.chance(60) { int(self.constant()) } else { self.value(env, d) };
                prim(op, vec![self.value(env, d), b])
            }
            12 | 13 => if_(self.cond(env, d), self.value(env, d), self.value(env, d), Ty::I64),
            14 => if_(self.cond(env, d), int(1), int(0), Ty::I64),
            _ => self.value(env, 0),
        }
    }

    fn argument(&mut self, env: &Env, kind: Kind) -> Expr {
        match kind {
            Kind::Pointer(a) => match self.pick(env, |k| k == kind) {
                Some((p, _)) => p,
                None => int(self.arrays[a].base),
            },
            Kind::Index(max) => self.index(env, max + 1, 1),
            Kind::Any => self.value(env, 1),
        }
    }

    /// Calls loop `l` and passes its results to `then`.
    fn run(&mut self, fb: &mut Fb, env: &Env, l: usize, then: impl FnOnce(&mut Self, &mut Fb, Env) -> Expr) -> Expr {
        let lp = self.loops[l].clone();
        let n = self.rng.below(LEN as usize + 1) as i64;
        let mut args = vec![int(if lp.down { n - 1 } else { 0 }), int(n)];
        for k in &lp.params {
            args.push(self.argument(env, *k));
        }
        let call = call(FuncId(l as u32), args);
        match lp.ret {
            Ty::Data(ty) => {
                let mut then = Some(then);
                fb.match_(call, ty, self.ret, |fb, _, fields| {
                    let mut env = env.clone();
                    env.extend(fields.into_iter().map(|f| (f, Kind::Any)));
                    then.take().expect("one constructor")(self, fb, env)
                })
            }
            _ => fb.let_(Ty::I64, call, |fb, r| {
                let mut env = env.clone();
                env.push((r, Kind::Any));
                then(self, fb, env)
            }),
        }
    }

    fn effect(&mut self, env: &Env) -> Expr {
        match self.rng.below(12) {
            0 => print(self.value(env, 1)),
            1 | 2 => if_(self.cond(env, 1), self.store(env), Expr::Unit, Ty::Unit),
            3 => if_(self.cond(env, 1), self.store(env), self.store(env), Ty::Unit),
            _ => self.store(env),
        }
    }

    fn store(&mut self, env: &Env) -> Expr {
        let val = self.value(env, 2);
        match self.element(env, 1) {
            (at, true) => store8(at, val),
            (at, false) => store64(at, val),
        }
    }
}

/// `n` statements, then `last`.
fn statements(g: &mut Gen, fb: &mut Fb, env: Env, n: usize, last: &mut dyn FnMut(&mut Gen, &mut Fb, Env) -> Expr) -> Expr {
    if n == 0 {
        return last(g, fb, env);
    }
    match g.rng.below(10) {
        0..=3 => {
            let v = g.value(&env, 2);
            fb.let_(Ty::I64, v, |fb, x| {
                let mut env = env;
                env.push((x, Kind::Any));
                statements(g, fb, env, n - 1, last)
            })
        }
        4 | 5 if g.calls > 0 && !g.loops.is_empty() => {
            g.calls -= 1;
            let l = g.rng.below(g.loops.len());
            g.run(fb, &env, l, |g, fb, env| statements(g, fb, env, n - 1, last))
        }
        _ => {
            let e = g.effect(&env);
            let rest = statements(g, fb, env, n - 1, last);
            fb.seq(e, rest)
        }
    }
}

fn program(seed: u64) -> Program {
    let mut pb = ProgramBuilder::new();
    let small = pb.data("Small", &[("Small", &[Ty::I64, Ty::I64])]);
    let large = pb.data("Large", &[("Large", &[Ty::I64; 8])]);
    let mut g = Gen { rng: Rng(seed ^ 0x5EED), arrays: vec![], loops: vec![], small, large, calls: 0, ret: Ty::I64 };
    let mut base = 8;
    for _ in 0..2 + g.rng.below(3) {
        let bytes = g.rng.chance(30);
        let len = LEN + g.rng.below(90) as i64;
        g.arrays.push(Array { base, len, bytes });
        // Neighbours touch: an access past the end would hit the next length.
        base += if bytes { 16 + (len + 7) / 8 * 8 } else { 8 + 8 * len };
    }
    for _ in 0..1 + g.rng.below(4) {
        loop_function(&mut pb, &mut g);
    }
    // sum = f(i, n, p, sum): a checksum of the words at p.
    let checksum = pb.declare("checksum", &[Ty::I64; 4], Ty::I64);
    pb.define(checksum, |_, p| {
        let [i, n, at, sum] = [0, 1, 2, 3].map(|k| p[k].clone());
        let next = add(mul(sum.clone(), int(31)), load64(add(at.clone(), mul(i.clone(), int(8)))));
        if_(lt(i.clone(), n.clone()), call(checksum, vec![add(i, int(1)), n, at, next]), sum, Ty::I64)
    });
    let fill = pb.declare("fill", &[Ty::I64; 4], Ty::Unit);
    pb.define(fill, |fb, p| {
        let [i, n, at, x] = [0, 1, 2, 3].map(|k| p[k].clone());
        let next = add(mul(x.clone(), int(6_364_136_223_846_793_005)), int(1_442_695_040_888_963_407));
        let store = store64(
            add(at.clone(), mul(i.clone(), int(8))),
            prim(PrimOp::ShrS, vec![x, mul(prim(PrimOp::And, vec![i.clone(), int(7)]), int(8))]),
        );
        let again = call(fill, vec![add(i.clone(), int(1)), n.clone(), at, next]);
        let body = fb.seq(store, again);
        if_(lt(i, n), body, Expr::Unit, Ty::Unit)
    });
    let words = base / 8;
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        g.calls = 4;
        g.ret = Ty::I64;
        let n = 2 + g.rng.below(5);
        let arrays = g.arrays.clone();
        let seed = int(g.rng.next() as i64);
        let body = statements(&mut g, fb, vec![], n, &mut |g, fb, env| {
            let sum = env.iter().fold(int(17), |s, (v, _)| add(mul(s, int(3)), v.clone()));
            let l = g.rng.below(g.loops.len());
            g.run(fb, &env, l, |_, fb, env| {
                let all = env.iter().fold(sum, |s, (v, _)| add(mul(s, int(5)), v.clone()));
                fb.seq(print(all), call(checksum, vec![int(0), int(words), int(0), int(1)]))
            })
        });
        let headers = arrays.iter().fold(body, |rest, a| fb.seq(store64(int(a.base), int(a.len)), rest));
        fb.seq(call(fill, vec![int(0), int(words), int(0), seed]), headers)
    });
    pb.finish(main)
}

fn loop_function(pb: &mut ProgramBuilder, g: &mut Gen) {
    let mut params = Vec::new();
    for a in 0..g.arrays.len() {
        if g.rng.chance(60) {
            params.push(Kind::Pointer(a));
        }
    }
    for _ in 0..g.rng.below(3) {
        params.push(Kind::Index(LEN - 1));
    }
    if g.rng.chance(40) {
        params.push(Kind::Any);
    }
    let states = params.len();
    let count = if g.rng.chance(20) { 8 + g.rng.below(8) } else { 1 + g.rng.below(3) };
    params.extend((0..count).map(|_| Kind::Any));
    let down = g.rng.chance(20);
    let ret = match g.rng.below(6) {
        0 | 1 => Ty::Data(g.small),
        2 => Ty::Data(g.large),
        _ => Ty::I64,
    };
    let lp = Loop { params: params.clone(), down, ret };
    let f = pb.declare(&format!("loop{}", g.loops.len()), &vec![Ty::I64; params.len() + 2], ret);
    g.calls = 2;
    g.ret = ret;
    pb.define(f, |fb, p| {
        let (i, n) = (p[0].clone(), p[1].clone());
        let known: Env = p[2..].iter().cloned().zip(params.iter().copied()).collect();
        let result = |g: &mut Gen, env: &Env| match ret {
            Ty::Data(ty) => {
                let n = if ty == g.small { 2 } else { 8 };
                ctor(ty, 0, (0..n).map(|_| g.value(env, 1)).collect())
            }
            _ => g.value(env, 1),
        };
        let done = result(g, &known);
        let mut inner = known.clone();
        inner.push((i.clone(), Kind::Index(LEN - 1)));
        let n_statements = 1 + g.rng.below(5);
        let step = statements(g, fb, inner, n_statements, &mut |g, _, env| {
            let again = |g: &mut Gen, by: i64| {
                let mut args = vec![if down { sub(i.clone(), int(by)) } else { add(i.clone(), int(by)) }, n.clone()];
                args.extend(known[..states].iter().map(|k| k.0.clone()));
                for _ in states..params.len() {
                    args.push(g.value(&env, 1));
                }
                call(f, args)
            };
            match g.rng.below(5) {
                0 => if_(g.cond(&env, 1), result(g, &env), again(g, 1), ret),
                1 => if_(g.cond(&env, 1), again(g, 1), again(g, 2), ret),
                _ => again(g, 1),
            }
        });
        let more = if down { le(int(0), i.clone()) } else { lt(i.clone(), n.clone()) };
        if_(more, step, done, ret)
    });
    g.loops.push(lp);
}

fn batch(n: u64) {
    const BATCH: u64 = 500;
    let start = std::time::Instant::now();
    let programs: Vec<(String, Program)> = (n * BATCH..(n + 1) * BATCH)
        .map(|seed| {
            let p = program(seed);
            vow_backend::validate(&p).unwrap_or_else(|e| panic!("loop seed {}: invalid: {}", seed, e));
            (format!("loop seed {}", seed), print_result(p))
        })
        .collect();
    let outcomes = check_all(&programs);
    let printed: usize = outcomes.iter().map(|o| o.output.iter().filter(|b| **b == b'\n').count()).sum();
    eprintln!("{} random loop nests, {} printed lines, agreed in all modes in {:?}", BATCH, printed, start.elapsed());
    assert!(printed > 2 * BATCH as usize);
}

/// A turn computes the next counter first, for its test, and then the other variables with
/// values that are used twice and need a place of their own: not that of the counter, which
/// waits for the next turn. The counter is each of the variables in turn.
#[test]
fn what_the_next_turn_needs_is_kept_while_the_rest_is_computed() {
    let mut programs = Vec::new();
    for count in 2..=6usize {
        for counter in 0..count {
            let mut pb = ProgramBuilder::new();
            let f = pb.declare("turn", &vec![Ty::I64; count], Ty::I64);
            pb.define(f, |fb, p| {
                // Nothing else needs the counter, so the next one can take its place at once.
                let others: Vec<Expr> = p.iter().enumerate().filter(|(i, _)| *i != counter).map(|(_, v)| v.clone()).collect();
                let sum = others.iter().cloned().reduce(add).expect("a variable");
                // Two ways into the next turn that have nothing in common, so that the test of
                // the counter stays in front of what the next turn needs.
                let mut turn = |by: i64| {
                    let next = sub(p[counter].clone(), int(by));
                    fb.let_(Ty::I64, next, |fb, next| {
                        let args = (0..count).map(|i| {
                            let (a, b) = (others[i % others.len()].clone(), others[(i + 1) % others.len()].clone());
                            match i {
                                _ if i == counter => next.clone(),
                                // The divisor is compared with -1, and divides.
                                _ if i as i64 % 2 == by - 1 => div(a, prim(PrimOp::Or, vec![b, int(1)])),
                                _ => fb.let_(Ty::I64, add(a, b), |_, x| mul(x.clone(), x)),
                            }
                        });
                        let again = call(f, args.collect());
                        if_(le(next, int(0)), mul(sum.clone(), int(by)), again, Ty::I64)
                    })
                };
                let (one, two) = (turn(1), turn(2));
                if_(eq(prim(PrimOp::And, vec![others[0].clone(), int(1)]), int(1)), one, two, Ty::I64)
            });
            // Twice, so that it stays a function.
            let main = pb.func("main", &[], Ty::I64, |fb, _| {
                let start =
                    |k: i64| call(f, (0..count).map(|i| if i == counter { int(4 + k) } else { load64(int(8 * i as i64)) }).collect());
                let (one, two) = (start(1), start(5));
                let fill = fill64(int(0), int(8), int(1_000_003));
                fb.seq(fill, add(mul(one, int(3)), two))
            });
            programs.push((format!("{count} variables, the counter is number {counter}"), print_result(pb.finish(main))));
        }
    }
    check_all(&programs);
}

/// An export whose loops need different parameters and variables. A Wasm engine calls it anew
/// each time a loop is left, with the parameters as they were, so none of them may give its
/// place to a variable of the loop behind the one that needs it.
#[test]
fn parameters_are_there_again_when_a_loop_goes_on() {
    let mut pb = ProgramBuilder::new();
    // The first `needs` of the others are added in each turn, and the rest are not used.
    let loops = [1usize, 2, 5].map(|needs| {
        let f = pb.declare("turn", &vec![Ty::I64; needs + 2], Ty::I64);
        pb.define(f, |_, p| {
            let (n, sum) = (p[0].clone(), p[1].clone());
            let mut args = vec![sub(n.clone(), int(1))];
            args.push(p[2..].iter().fold(mul(sum.clone(), int(3)), |s, x| add(prim(PrimOp::Xor, vec![s, n.clone()]), x.clone())));
            args.extend(p[2..].iter().cloned());
            if_(lt(int(0), n), call(f, args), sum, Ty::I64)
        });
        f
    });
    let more = pb.declare("more", &[Ty::I64; 6], Ty::I64);
    pb.define(more, |_, p| {
        let p: Vec<Expr> = p.to_vec();
        let next = vec![
            sub(p[0].clone(), int(1)),
            add(p[2].clone(), p[0].clone()),
            mul(p[3].clone(), int(5)),
            add(p[4].clone(), p[5].clone()),
            p[1].clone(),
            sub(p[2].clone(), p[4].clone()),
        ];
        let sum = p[1..].iter().cloned().reduce(add).expect("a variable");
        if_(lt(int(0), p[0].clone()), call(more, next), sum, Ty::I64)
    });
    let e = pb.func("e", &[Ty::I64; 9], Ty::I64, |fb, p| {
        let n = p[0].clone();
        let first = call(loops[2], [&[n.clone(), int(1)], &p[1..6]].concat());
        fb.let_(Ty::I64, first, |fb, a| {
            let second = call(more, vec![n.clone(), a.clone(), int(2), int(3), int(4), int(5)]);
            fb.let_(Ty::I64, second, |fb, b| {
                let third = call(loops[1], vec![n.clone(), b, p[6].clone(), p[7].clone()]);
                fb.let_(Ty::I64, third, |_, c| add(a, call(loops[0], vec![n, c, p[8].clone()])))
            })
        })
    });
    pb.export("e", e);
    let main = pb.func("main", &[], Ty::I64, |_, _| int(0));
    let p = pb.finish(main);
    let args = |n: i64| std::iter::once(n).chain((1..9).map(|k| k * 1_000_003 - 9)).collect::<Vec<i64>>();
    let calls: Vec<Call> = [0, 3, 40, 60_000].map(|n| ("e", args(n))).to_vec();
    let want = interp_session(&p, &calls, None).expect("runs");
    for mode in NATIVE_MODES {
        let wasm = emit_wasm_in(&p, mode).expect("emit");
        for engine in engines() {
            let run = run_wasm_sessions_in(engine, &[(wasm.clone(), calls.clone())]).remove(0);
            assert!(run.expect("runs").1 == want, "(optimize, checks) {mode:?} under {engine}");
        }
    }
}

#[test]
fn random_loops_0() {
    batch(0);
}
#[test]
fn random_loops_1() {
    batch(1);
}
#[test]
fn random_loops_2() {
    batch(2);
}
#[test]
fn random_loops_3() {
    batch(3);
}
#[test]
fn random_loops_4() {
    batch(4);
}
#[test]
fn random_loops_5() {
    batch(5);
}

/// `VOW_SEEDS=from..to`: more seeds, or one failing seed (manual).
#[test]
#[ignore]
fn chosen_loop_seeds() {
    let programs: Vec<(String, Program)> = seeds().map(|s| (format!("loop seed {}", s), print_result(program(s)))).collect();
    programs.chunks(500).for_each(|c| drop(check_all(c)));
}

#[cfg(debug_assertions)]
#[test]
fn loops_with_fewer_passes_do_the_same() {
    fewer_passes(&(0..60).map(|s| (format!("loop seed {s}"), print_result(program(s)))).collect::<Vec<_>>());
}
