//! Containers that grow and shrink in loops (`lengths.rs`): a length that is in a register has to be what is in memory, whoever changes it.
//! They are what the library makes: the length, how many there is room for, and the elements. A container that is full moves, and
//! what was the old one is overwritten, so that a read of it shows.

mod common;
use common::*;

const NEXT: i64 = 512;
const FIRST: i64 = 1024;
const HEAD: i64 = 16;

fn len(p: &Expr) -> Expr {
    prim(PrimOp::LoadLen, vec![p.clone()])
}

fn room(p: &Expr) -> Expr {
    add(p.clone(), int(8))
}

fn element(p: &Expr, i: Expr) -> Expr {
    add(add(p.clone(), int(HEAD)), mul(i, int(8)))
}

fn and(a: Expr, k: i64) -> Expr {
    prim(PrimOp::And, vec![a, int(k)])
}

struct Containers {
    push: FuncId,
    push_byte: FuncId,
    pop: FuncId,
    /// Changes the length, and stays a call.
    cut: FuncId,
}

fn containers(pb: &mut ProgramBuilder) -> Containers {
    let copy = pb.declare("copy", &[Ty::I64; 3], Ty::Unit);
    pb.define(copy, |fb, p| {
        let one = store64(p[0].clone(), load64(p[1].clone()));
        let next = call(copy, vec![add(p[0].clone(), int(8)), add(p[1].clone(), int(8)), sub(p[2].clone(), int(1))]);
        let step = fb.seq(one, next);
        if_(lt(int(0), p[2].clone()), step, Expr::Unit, Ty::Unit)
    });
    let grow = pb.func("grow", &[Ty::I64], Ty::I64, |fb, p| {
        let p = p[0].clone();
        fb.let_(Ty::I64, load64(int(NEXT)), |fb, new| {
            fb.let_(Ty::I64, len(&p), |fb, n| {
                fb.let_(Ty::I64, add(mul(n.clone(), int(2)), int(2)), |fb, cap| {
                    let steps = [
                        store64(int(NEXT), element(&new, cap.clone())),
                        store64(room(&new), cap),
                        store64(new.clone(), n.clone()),
                        call(copy, vec![add(new.clone(), int(HEAD)), add(p.clone(), int(HEAD)), n]),
                        store64(p.clone(), int(77)),
                        store64(room(&p), int(99)),
                    ];
                    steps.into_iter().rev().fold(new, |then, first| fb.seq(first, then))
                })
            })
        })
    });
    let mut pusher = |name: &str, byte: bool| {
        pb.func(name, &[Ty::I64; 2], Ty::I64, |fb, a| {
            let (p, x) = (a[0].clone(), a[1].clone());
            fb.let_(Ty::I64, len(&p), |fb, n| {
                let q = if_(lt(n.clone(), load64(room(&p))), p.clone(), call(grow, vec![p]), Ty::I64);
                fb.let_(Ty::I64, q, |fb, q| {
                    let to = element(&q, n.clone());
                    let put = if byte { store8(to, x) } else { store64(to, x) };
                    let longer = fb.seq(store64(q.clone(), add(n, int(1))), q);
                    fb.seq(put, longer)
                })
            })
        })
    };
    let (push, push_byte) = (pusher("push", false), pusher("push_byte", true));
    let pop = pb.func("pop", &[Ty::I64], Ty::I64, |fb, p| {
        let p = p[0].clone();
        fb.let_(Ty::I64, len(&p), |fb, n| {
            let shorter = fb.seq(store64(p.clone(), sub(n.clone(), int(1))), p.clone());
            if_(lt(int(0), n), shorter, p, Ty::I64)
        })
    });
    let cut = pb.declare("cut", &[Ty::I64; 2], Ty::I64);
    pb.define(cut, |fb, a| {
        let again = call(cut, vec![a[0].clone(), sub(a[1].clone(), int(1))]);
        // Something is left to do behind it, so it is no jump.
        let less = fb.let_(Ty::I64, again, |fb, p| fb.seq(store64(int(NEXT - 8), p.clone()), p));
        let half = fb.seq(store64(a[0].clone(), div(len(&a[0]), 2)), a[0].clone());
        if_(lt(int(0), a[1].clone()), less, half, Ty::I64)
    });
    Containers { push, push_byte, pop, cut }
}

fn div(a: Expr, k: i64) -> Expr {
    common::div(a, int(k))
}

/// The two containers and a number that the loop goes on with.
type State = [Expr; 3];

struct Gen<'a> {
    rng: &'a mut Rng,
    c: &'a Containers,
    i: Expr,
}

impl Gen<'_> {
    /// `n` steps, and then what `last` makes of what they leave.
    fn steps(&mut self, fb: &mut Fb, n: usize, s: State, last: &mut dyn FnMut(&mut Self, &mut Fb, State) -> Expr) -> Expr {
        if n == 0 {
            return last(self, fb, s);
        }
        let [p, r, acc] = s;
        let x = if self.rng.chance(50) { acc.clone() } else { self.i.clone() };
        let push = |p: &Expr| call(self.c.push, vec![p.clone(), x.clone()]);
        let bit = and(prim(PrimOp::ShrU, vec![acc.clone(), int(3)]), 1);
        let new = match self.rng.below(12) {
            0..=3 => push(&p),
            4 => call(self.c.pop, vec![p.clone()]),
            5 => if_(eq(bit, int(0)), p.clone(), push(&p), Ty::I64),
            6 => if_(eq(bit, int(0)), call(self.c.pop, vec![p.clone()]), push(&p), Ty::I64),
            7 => {
                let next = add(mul(acc, int(31)), len(&p));
                return fb.let_(Ty::I64, next, |fb, acc| self.steps(fb, n - 1, [p, r, acc], last));
            }
            // An element of either one, and a word that may be the length: 1, for which there is always room.
            8 => {
                let to = if self.rng.chance(50) { element(&p, int(0)) } else { add(r.clone(), int(HEAD)) };
                let first = store64(to, acc.clone());
                let then = self.steps(fb, n - 1, [p, r, acc], last);
                return fb.seq(first, then);
            }
            9 => {
                let first = store64(add(p.clone(), mul(and(acc.clone(), 3), int(8))), int(1));
                let then = self.steps(fb, n - 1, [p, r, acc], last);
                return fb.seq(first, then);
            }
            10 => call(self.c.cut, vec![p.clone(), int(1)]),
            _ => call(self.c.push_byte, vec![p.clone(), x.clone()]),
        };
        let swap = self.rng.chance(25);
        fb.let_(Ty::I64, new, |fb, p| self.steps(fb, n - 1, if swap { [r, p, acc] } else { [p, r, acc] }, last))
    }
}

fn random(seed: u64) -> Program {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut pb = ProgramBuilder::new();
    let c = containers(&mut pb);
    let inner = rng.chance(40).then(|| pb.declare("inner", &[Ty::I64; 4], Ty::I64));
    if let Some(inner) = inner {
        let steps = 1 + rng.below(3);
        pb.define(inner, |fb, a| {
            let mut g = Gen { rng: &mut rng, c: &c, i: a[0].clone() };
            let next = g.steps(fb, steps, [a[1].clone(), a[2].clone(), a[3].clone()], &mut |g, _, [p, _, acc]| {
                // The same two containers: whichever `p` is, the other one is still where it was only without a swap.
                call(inner, vec![sub(g.i.clone(), int(1)), p, a[2].clone(), acc])
            });
            if_(lt(int(0), a[0].clone()), next, a[1].clone(), Ty::I64)
        });
    }
    let outer = pb.declare("outer", &[Ty::I64; 4], Ty::I64);
    let (steps, stop) = (1 + rng.below(5), rng.chance(40));
    pb.define(outer, |fb, a| {
        let mut g = Gen { rng: &mut rng, c: &c, i: a[0].clone() };
        let next = g.steps(fb, steps, [a[1].clone(), a[2].clone(), a[3].clone()], &mut |g, _, [p, r, acc]| {
            let i = sub(g.i.clone(), int(1));
            let p = if let Some(inner) = inner { call(inner, vec![int(3), p, int(FIRST), acc.clone()]) } else { p };
            call(outer, vec![i, p, r, acc])
        });
        let end = |fb: &mut Fb| {
            let lengths = fb.seq(print(len(&a[2])), a[3].clone());
            fb.seq(print(len(&a[1])), lengths)
        };
        let next = if stop { if_(eq(rem(a[3].clone(), 13), int(5)), end(fb), next, Ty::I64) } else { next };
        let done = end(fb);
        if_(lt(int(0), a[0].clone()), next, done, Ty::I64)
    });
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let new = |at: i64| [store64(int(at), int(0)), store64(int(at + 8), int(1))];
        // The one at `FIRST` is what the inner loop has for a second container; nobody pushes to it.
        let mut steps: Vec<Expr> = [FIRST, FIRST + 64, FIRST + 128].into_iter().flat_map(new).collect();
        steps.push(store64(int(NEXT), int(FIRST + 192)));
        let run = call(outer, vec![int(20), int(FIRST + 64), int(FIRST + 128), int(seed as i64)]);
        let run = fb.let_(Ty::I64, run, |fb, acc| {
            let sum = fb.seq(print(load64(int(NEXT))), acc);
            fb.seq(print(len(&int(FIRST))), sum)
        });
        steps.into_iter().rev().fold(run, |then, first| fb.seq(first, then))
    });
    pb.finish(main)
}

fn rem(a: Expr, k: i64) -> Expr {
    common::rem(a, int(k))
}

#[test]
fn lengths_in_random_loops() {
    let seeds = std::env::var("VOW_SEEDS").ok().and_then(|s| {
        let (a, b) = s.split_once("..")?;
        Some(a.parse().ok()?..b.parse().ok()?)
    });
    let all: Vec<(String, Program)> = seeds.unwrap_or(0..200).map(|s: u64| (format!("lengths {s}"), random(s))).collect();
    // Where both containers become one, the block that one of them leaves may get elements behind its end. The interpreter refuses that.
    let right = parallel(&all, |(_, p)| interp_session(p, &[("main", vec![])], None).is_ok());
    let programs: Vec<(String, Program)> = all.into_iter().zip(right).filter_map(|(p, right)| right.then_some(p)).collect();
    println!("{} programs", programs.len());
    programs.chunks(500).for_each(|p| drop(check_all(p)));
}

/// A loop that ends the program before it looks at the length for the first time: until then nobody has said that there is one at this address.
#[test]
fn a_length_behind_a_stop_is_not_read_before_it() {
    const TEXT: i64 = 8192;
    let mut pb = ProgramBuilder::new();
    let turn = pb.declare("turn", &[Ty::I64; 3], Ty::I64);
    pb.define(turn, |fb, a| {
        let (i, p, x) = (a[0].clone(), a[1].clone(), a[2].clone());
        // Of a number that nobody knows, so that the test stays in the loop.
        let sum = prim(PrimOp::AddOrStop, vec![x, load64(int(NEXT - 8)), int(TEXT)]);
        let next = fb.let_(Ty::I64, sum, |fb, x| {
            fb.let_(Ty::I64, len(&p), |fb, n| {
                let put = store64(element(&p, n.clone()), x.clone());
                let longer = store64(p.clone(), add(n, int(1)));
                let next = call(turn, vec![sub(i.clone(), int(1)), p.clone(), x]);
                let next = fb.seq(longer, next);
                fb.seq(put, next)
            })
        });
        if_(lt(int(0), i), next, a[2].clone(), Ty::I64)
    });
    // One loop over a good address, and one over an address far behind the memory, where the first sum does not fit.
    let main = pb.func("main", &[], Ty::I64, |fb, _| {
        let run = |k: i64| print(call(turn, vec![load64(int(NEXT)), load64(int(NEXT + 8 * k)), load64(int(NEXT + 8 * k + 8))]));
        let last = fb.seq(run(3), int(0));
        let last = fb.seq(print(len(&int(FIRST))), last);
        fb.seq(run(1), last)
    });
    let mut p = pb.finish(main);
    let words = [1, 9, FIRST, 5, 1 << 50, i64::MAX];
    p.data = vec![(NEXT - 8, words.into_iter().flat_map(i64::to_le_bytes).collect()), message(TEXT, &format!("{STOPPED}the sum\n"))];
    assert_eq!(String::from_utf8(check("a length behind a stop", p).output).unwrap(), "14\n9\n");
}
