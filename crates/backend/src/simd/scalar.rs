//! A program without vectors that does the same: for `--no-simd`, for the emitters that do not
//! optimise, and for programs whose accesses are checked. A vector becomes a value of two words, or of two such
//! values, and each operation the call of a function that computes it word by word and lane by lane. What the
//! library does most with bytes is computed for the eight lanes of a word at once (`at_once`). A function
//! in which no word needs another one goes through all its steps with the first word, then with the second (`Words`):
//! four words at a time would not fit in the registers.
//!
//! It is written apart from `meaning.rs`, in the language of the IR, so that the tests, which run both,
//! compare two ways to say what an operation is.

use std::collections::HashMap;
use vow_ir::{CtorDef, Expr, Func, FuncId, Lanes, LocalId, MatchArm, PrimOp, Program, Simd, SimdOp, Ty, TypeDef, TypeId};

/// What stands for a `V128` and for a `V256`: the first types of the new program.
const NARROW: TypeId = TypeId(0);
const WIDE: TypeId = TypeId(1);

/// `program` without vectors, or `None` if it has none.
pub(crate) fn scalar(program: &Program) -> Option<Program> {
    let any = |t: &Ty| vector(*t);
    let mut found = program.types.iter().flat_map(|t| &t.ctors).any(|c| c.fields.iter().any(any));
    found |= program.funcs.iter().any(|f| vector(f.ret) || f.locals.iter().any(any));
    let mut p = program.clone();
    // An operation can stand in a function that has no vector in a variable.
    for f in &mut p.funcs {
        every(&mut f.body, &mut |e| found |= matches!(e, Expr::Prim { op: PrimOp::Simd(_), .. }));
    }
    if !found {
        return None;
    }
    let record = |name: &str, field: Ty| TypeDef { name: name.into(), ctors: vec![CtorDef { name: "of".into(), fields: vec![field; 2] }] };
    p.types.iter_mut().flat_map(|t| &mut t.ctors).flat_map(|c| &mut c.fields).for_each(|t| *t = retype(*t));
    p.types.splice(0..0, [record("V128", Ty::I64), record("V256", Ty::Data(NARROW))]);
    // A function of C can give several numbers at once.
    p.imports.iter_mut().for_each(|i| i.ret = retype(i.ret));
    let words = Words::of(program);
    let mut made = Made { ids: HashMap::new(), funcs: Vec::new(), first: p.funcs.len() as u32, words: &words };
    for (id, f) in p.funcs.iter_mut().enumerate() {
        if let Some(old) = words.0[id].filter(|f| vector(f.ret)) {
            *f = made.word_by_word(old, id as u32);
            continue;
        }
        f.locals.iter_mut().for_each(|t| *t = retype(*t));
        f.ret = retype(f.ret);
        every(&mut f.body, &mut |e| match e {
            Expr::Prim { op: PrimOp::Simd(s), args } => *e = Expr::Call { func: made.function(Helper::Op(*s)), args: std::mem::take(args) },
            Expr::Ctor { ty, .. } => ty.0 += 2,
            Expr::Match { ty, result, .. } => {
                ty.0 += 2;
                *result = retype(*result);
            }
            Expr::If { result, .. } => *result = retype(*result),
            _ => {}
        });
    }
    p.funcs.extend(made.funcs.into_iter().map(|f| f.expect("made whole")));
    Some(p)
}

fn vector(t: Ty) -> bool {
    matches!(t, Ty::V128 | Ty::V256)
}

fn retype(t: Ty) -> Ty {
    match t {
        Ty::V128 => Ty::Data(NARROW),
        Ty::V256 => Ty::Data(WIDE),
        Ty::Data(t) => Ty::Data(TypeId(t.0 + 2)),
        t => t,
    }
}

/// The functions, by number, whose result is a vector of which each word comes from the same word of their vectors and from
/// their numbers, without anything from memory; and those they call that compute a number from numbers.
struct Words<'a>(Vec<Option<&'a Func>>);

impl Words<'_> {
    fn of(program: &Program) -> Words<'_> {
        let mut words = Words(vec![None; program.funcs.len()]);
        let mut left: Vec<usize> = (0..program.funcs.len()).filter(|&i| !matches!(program.funcs[i].ret, Ty::Data(_) | Ty::Unit)).collect();
        // Those that call others come after these; what calls itself never does.
        loop {
            let before = left.len();
            left.retain(|&i| {
                let f = &program.funcs[i];
                let ok = words.fits(f);
                if ok {
                    words.0[i] = Some(f);
                }
                !ok
            });
            if left.len() == before {
                return words;
            }
        }
    }

    fn fits(&self, f: &Func) -> bool {
        use PrimOp::{Add, And, Eq, Le, Lt, Mul, MulHigh, Or, Shl, ShrS, ShrU, Sub, Xor};
        if !f.locals.iter().all(|t| *t == f.ret || matches!(t, Ty::I64 | Ty::Bool | Ty::F64)) {
            return false;
        }
        let mut todo = vec![&f.body];
        while let Some(e) = todo.pop() {
            match e {
                Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::F64(_) => {}
                Expr::Let { val, body, .. } => todo.extend([&**val, &**body]),
                Expr::If { cond, then, els, .. } => todo.extend([&**cond, &**then, &**els]),
                Expr::Prim { op: PrimOp::Simd(s), args } if (s.wide == (f.ret == Ty::V256)) && by_word(s.op) => todo.extend(args),
                Expr::Prim { op: Add | Sub | Mul | MulHigh | And | Or | Xor | Shl | ShrU | ShrS | Eq | Lt | Le, args } => todo.extend(args),
                Expr::Call { func, args } if self.0[func.0 as usize].is_some_and(|g| g.ret == f.ret || !vector(g.ret)) => todo.extend(args),
                _ => return false,
            }
        }
        true
    }
}

/// Whether each word of the result needs only the same word of the operands.
fn by_word(op: SimdOp) -> bool {
    use SimdOp::{Bits, Get, High, Join, Load, Low, Narrow, Set, Shuffle, Store, WidenHigh, WidenLow};
    !matches!(op, Load | Store | Get | Set | Bits | Shuffle | Narrow | WidenLow | WidenHigh | Low | High | Join)
}

/// Calls `f` with `e` and everything in it.
fn every(e: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        f(e);
        match e {
            Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
            Expr::Let { val, body, .. } => todo.extend([&mut **val, &mut **body]),
            Expr::Call { args, .. }
            | Expr::CallImport { args, .. }
            | Expr::Prim { args, .. }
            | Expr::Ctor { args, .. }
            | Expr::Spawn { args, .. } => todo.extend(args),
            Expr::If { cond, then, els, .. } => todo.extend([&mut **cond, &mut **then, &mut **els]),
            Expr::Match { scrut, arms, .. } => {
                todo.push(scrut);
                todo.extend(arms.iter_mut().map(|a| &mut a.body));
            }
            Expr::Par { calls, body } => {
                todo.extend(calls.iter_mut().flat_map(|c| &mut c.args));
                todo.push(body);
            }
        }
    }
}

/// A function of the new program that the old one did not have.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Helper {
    /// The operation itself, on whole vectors.
    Op(Simd),
    /// One word of its result.
    Word(SimdOp, Lanes),
    /// One word of the result of this function of [`Words`].
    Of(u32),
    /// The binary64 number that is equal to the binary32 number with these bits, and back for one that a
    /// binary32 number is equal to.
    FromSingle,
    ToSingle,
}

struct Made<'a> {
    ids: HashMap<Helper, u32>,
    funcs: Vec<Option<Func>>,
    first: u32,
    words: &'a Words<'a>,
}

impl Made<'_> {
    fn function(&mut self, h: Helper) -> FuncId {
        if let Some(id) = self.ids.get(&h) {
            return FuncId(*id);
        }
        let at = self.funcs.len();
        let id = self.first + at as u32;
        self.ids.insert(h, id);
        self.funcs.push(None);
        let f = match h {
            Helper::Op(s) if s.wide => self.on_halves(s),
            Helper::Op(s) => self.on_words(s),
            Helper::Word(op, lanes) => self.word(op, lanes),
            Helper::Of(f) => self.word_of(f),
            Helper::FromSingle => from_single(),
            Helper::ToSingle => to_single(),
        };
        self.funcs[at] = Some(f);
        FuncId(id)
    }

    fn call(&mut self, h: Helper, args: Vec<Expr>) -> Expr {
        Expr::Call { func: self.function(h), args }
    }

    /// `f`, number `id`, as calls of the function for one of its words.
    fn word_by_word(&mut self, f: &Func, id: u32) -> Func {
        let params = &f.locals[..f.params as usize];
        let mut b = Body::new(params);
        // The two or four words of each vector.
        let words: Vec<Vec<Expr>> = (0..params.len())
            .map(|i| match params[i] {
                Ty::V128 => b.halves(i).to_vec(),
                Ty::V256 => {
                    b.halves(i).iter().flat_map(|h| if let Expr::Local(l) = h { b.halves(l.0 as usize) } else { unreachable!() }).collect()
                }
                _ => Vec::new(),
            })
            .collect();
        let mut on = |k: usize| {
            let args = words.iter().enumerate().map(|(i, w)| w.get(k).cloned().unwrap_or(local(i as u32))).collect();
            let e = self.call(Helper::Of(id), args);
            b.keep(Ty::I64, e)
        };
        let mut pair = |k: usize| Expr::Ctor { ty: NARROW, ctor: 0, args: vec![on(k), on(k + 1)] };
        let body = if f.ret == Ty::V256 { Expr::Ctor { ty: WIDE, ctor: 0, args: vec![pair(0), pair(2)] } } else { pair(0) };
        Func { name: f.name.clone(), ..b.done(String::new(), body, f.ret) }
    }

    /// One word of the result of `f`.
    fn word_of(&mut self, f: u32) -> Func {
        let mut f = self.words.0[f as usize].expect("a function of words").clone();
        let one = |t: &mut Ty| {
            if vector(*t) {
                *t = Ty::I64;
            }
        };
        f.name = format!("a word of {}", f.name);
        f.locals.iter_mut().for_each(one);
        one(&mut f.ret);
        every(&mut f.body, &mut |e| match e {
            Expr::Prim { op: PrimOp::Simd(s), args } => {
                *e = Expr::Call { func: self.function(Helper::Word(s.op, s.lanes)), args: std::mem::take(args) }
            }
            // Not the calls of the line above: `every` goes on with their arguments.
            Expr::Call { func, .. } if self.words.0[func.0 as usize].is_some_and(|g| vector(g.ret)) => {
                *func = self.function(Helper::Of(func.0))
            }
            Expr::If { result, .. } => one(result),
            _ => {}
        });
        f
    }

    /// An operation on a `V256`.
    fn on_halves(&mut self, s: Simd) -> Func {
        let (params, ret) = s.signature();
        let mut b = Body::new(params);
        let narrow = Simd { wide: false, ..s };
        let n = i64::from(s.lanes.count());
        let halves: Vec<Option<[Expr; 2]>> = (0..params.len()).map(|i| (params[i] == Ty::V256).then(|| b.halves(i))).collect();
        let half = |i: usize, k: usize| halves[i].as_ref().map_or_else(|| local(i as u32), |h| h[k].clone());
        let mut on = |k: usize| {
            let args = (0..params.len()).map(|i| half(i, k)).collect();
            self.call(Helper::Op(narrow), args)
        };
        let join = |x, y| Expr::Ctor { ty: WIDE, ctor: 0, args: vec![x, y] };
        let body = match s.op {
            SimdOp::Low => half(0, 0),
            SimdOp::High => half(0, 1),
            SimdOp::Join => join(local(0), local(1)),
            SimdOp::Load => {
                let upper = self.call(Helper::Op(narrow), vec![add(local(0), int(16))]);
                join(self.call(Helper::Op(narrow), vec![local(0)]), upper)
            }
            SimdOp::Store => {
                let lower = self.call(Helper::Op(narrow), vec![local(0), half(1, 0)]);
                let upper = self.call(Helper::Op(narrow), vec![add(local(0), int(16)), half(1, 1)]);
                b.after(lower, upper)
            }
            SimdOp::Get => {
                let below = lt(local(1), int(n));
                let upper = self.call(Helper::Op(narrow), vec![half(0, 1), sub(local(1), int(n))]);
                choose(below, self.call(Helper::Op(narrow), vec![half(0, 0), local(1)]), upper, ret)
            }
            SimdOp::Set => {
                let below = lt(local(1), int(n));
                let lower = self.call(Helper::Op(narrow), vec![half(0, 0), local(1), local(2)]);
                let upper = self.call(Helper::Op(narrow), vec![half(0, 1), sub(local(1), int(n)), local(2)]);
                choose(below, join(lower, half(0, 1)), join(half(0, 0), upper), Ty::Data(WIDE))
            }
            SimdOp::Bits => or(on(0), shl(on(1), int(n))),
            _ => join(on(0), on(1)),
        };
        b.finish(s, body, ret)
    }

    /// An operation on a `V128`.
    fn on_words(&mut self, s: Simd) -> Func {
        let (params, ret) = s.signature();
        let mut b = Body::new(params);
        let words: Vec<Option<[Expr; 2]>> = (0..params.len()).map(|i| (params[i] == Ty::V128).then(|| b.halves(i))).collect();
        let word = |i: usize, k: usize| words[i].as_ref().map_or_else(|| local(i as u32), |h| h[k].clone());
        let vector = |x, y| Expr::Ctor { ty: NARROW, ctor: 0, args: vec![x, y] };
        let lanes = s.lanes;
        // How many lanes a word has.
        let n = i64::from(lanes.count() / 2);
        let one = Helper::Word(s.op, lanes);
        let body = match s.op {
            SimdOp::Load => vector(prim(PrimOp::Load64, vec![local(0)]), prim(PrimOp::Load64, vec![add(local(0), int(8))])),
            SimdOp::Store => {
                let lower = prim(PrimOp::Store64, vec![local(0), word(1, 0)]);
                b.after(lower, prim(PrimOp::Store64, vec![add(local(0), int(8)), word(1, 1)]))
            }
            SimdOp::Splat => {
                let w = self.call(one, vec![local(0)]);
                b.shared(Ty::I64, w, |w| vector(w.clone(), w))
            }
            SimdOp::Get => {
                let w = choose(lt(local(1), int(n)), word(0, 0), word(0, 1), Ty::I64);
                self.call(one, vec![w, and(local(1), int(n - 1))])
            }
            SimdOp::Set => {
                let k = and(local(1), int(n - 1));
                let lower = self.call(one, vec![word(0, 0), k.clone(), local(2)]);
                let upper = self.call(one, vec![word(0, 1), k, local(2)]);
                choose(lt(local(1), int(n)), vector(lower, word(0, 1)), vector(word(0, 0), upper), Ty::Data(NARROW))
            }
            SimdOp::Bits => {
                let upper = self.call(one, vec![word(0, 1)]);
                or(self.call(one, vec![word(0, 0)]), shl(upper, int(n)))
            }
            SimdOp::Shuffle => {
                let upper = self.call(one, vec![word(0, 0), word(0, 1), word(1, 1)]);
                vector(self.call(one, vec![word(0, 0), word(0, 1), word(1, 0)]), upper)
            }
            SimdOp::Narrow => {
                let upper = self.call(one, vec![word(1, 0), word(1, 1)]);
                vector(self.call(one, vec![word(0, 0), word(0, 1)]), upper)
            }
            SimdOp::WidenLow | SimdOp::WidenHigh => {
                let w = word(0, usize::from(s.op == SimdOp::WidenHigh));
                let one = Helper::Word(SimdOp::WidenLow, lanes);
                let upper = self.call(one, vec![shr(w.clone(), int(32))]);
                vector(self.call(one, vec![w]), upper)
            }
            _ => {
                let mut on = |k: usize| self.call(one, (0..params.len()).map(|i| word(i, k)).collect());
                vector(on(0), on(1))
            }
        };
        b.finish(s, body, ret)
    }

    /// The number in the lane that starts at bit `at` of the word `w`.
    fn number(&mut self, lanes: Lanes, w: Expr, at: Expr) -> Expr {
        let bits = i64::from(lanes.bits());
        match lanes {
            Lanes::U8 => and(shr(w, at), int(255)),
            Lanes::I64 => w,
            Lanes::F64 => prim(PrimOp::FFromBits, vec![w]),
            Lanes::F32 => self.call(Helper::FromSingle, vec![and(shr(w, at), int(0xffff_ffff))]),
            Lanes::I16 | Lanes::I32 => prim(PrimOp::ShrS, vec![shl(w, sub(int(64 - bits), at)), int(64 - bits)]),
        }
    }

    /// The bits of a lane that holds the number `n`: those above them are 0.
    fn raw(&mut self, lanes: Lanes, n: Expr) -> Expr {
        match lanes {
            Lanes::I64 => n,
            Lanes::F64 => prim(PrimOp::FToBits, vec![n]),
            Lanes::F32 => self.call(Helper::ToSingle, vec![prim(PrimOp::FRound32, vec![n])]),
            _ => and(n, int(low(lanes))),
        }
    }

    /// One word of the result of an operation, from the words it needs.
    fn word(&mut self, op: SimdOp, lanes: Lanes) -> Func {
        let bits = i64::from(lanes.bits());
        let s = lanes.scalar();
        let params: &[Ty] = match op {
            SimdOp::Splat => &[s],
            SimdOp::Get | SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS | SimdOp::Narrow => &[Ty::I64, Ty::I64],
            SimdOp::Set => &[Ty::I64, Ty::I64, s],
            SimdOp::Not | SimdOp::Neg | SimdOp::Abs | SimdOp::Sqrt | SimdOp::WidenLow | SimdOp::OfInt | SimdOp::Bits => &[Ty::I64],
            SimdOp::Select | SimdOp::Shuffle => &[Ty::I64; 3],
            _ => &[Ty::I64; 2],
        };
        let mut b = Body::new(params);
        let at = |k: i64| int(k * bits);
        let count = 64 / bits;
        if let Some(body) = at_once(&mut b, op, lanes) {
            return b.done(format!("{op:?} of a word of {lanes:?}"), body, Ty::I64);
        }
        let body = match op {
            SimdOp::And => and(local(0), local(1)),
            SimdOp::Or => or(local(0), local(1)),
            SimdOp::Xor => xor(local(0), local(1)),
            SimdOp::Not => xor(local(0), int(-1)),
            SimdOp::Get => {
                let at = prim(PrimOp::Mul, vec![local(1), int(bits)]);
                self.number(lanes, local(0), at)
            }
            SimdOp::Set => {
                let new = self.raw(lanes, local(2));
                let at = prim(PrimOp::Mul, vec![local(1), int(bits)]);
                let hole = xor(shl(int(low(lanes)), at.clone()), int(-1));
                or(and(local(0), hole), shl(new, at))
            }
            SimdOp::Bits => {
                let sign = |k: i64| shl(and(shr(local(0), int(k * bits + bits - 1)), int(1)), int(k));
                (1..count).fold(sign(0), |sum, k| or(sum, sign(k)))
            }
            SimdOp::Splat => {
                let raw = self.raw(lanes, local(0));
                b.shared(Ty::I64, raw, |raw| (1..count).fold(raw.clone(), |sum, k| or(sum, shl(raw.clone(), at(k)))))
            }
            _ => {
                let mut out = int(0);
                for k in 0..count {
                    let lane = self.lane(&mut b, op, lanes, k);
                    out = or(out, shl(lane, at(k)));
                }
                out
            }
        };
        let ret = if op == SimdOp::Get { s } else { Ty::I64 };
        b.done(format!("{op:?} of a word of {lanes:?}"), body, ret)
    }

    /// The bits of lane `k` of a word of the result.
    fn lane(&mut self, b: &mut Body, op: SimdOp, lanes: Lanes, k: i64) -> Expr {
        let bits = i64::from(lanes.bits());
        let at = int(k * bits);
        let field = |i: u32| and(shr(local(i), int(k * bits)), int(low(lanes)));
        match op {
            SimdOp::Select => {
                let sign = and(shr(local(0), int(k * bits + bits - 1)), int(1));
                choose(eq(sign, int(0)), field(2), field(1), Ty::I64)
            }
            SimdOp::Shuffle => b.shared(Ty::I64, field(2), |i| {
                let w = choose(lt(i.clone(), int(8)), local(0), local(1), Ty::I64);
                let byte = and(shr(w, prim(PrimOp::Mul, vec![and(i.clone(), int(7)), int(8)])), int(255));
                choose(lt(i, int(16)), byte, int(0), Ty::I64)
            }),
            SimdOp::Narrow => {
                let from = lanes.double().expect("lanes of twice the size");
                let half = 32 / bits;
                let w = local(u32::from(k >= half));
                let n = self.number(from, w, int(k % half * 2 * bits));
                let n = match lanes {
                    Lanes::U8 => b.clamp(n, 0, 255),
                    Lanes::I16 => b.clamp(n, i16::MIN.into(), i16::MAX.into()),
                    _ => n,
                };
                self.raw(lanes, n)
            }
            SimdOp::WidenLow => {
                let from = lanes.half().expect("lanes of half the size");
                let n = self.number(from, local(0), int(k * bits / 2));
                self.raw(lanes, n)
            }
            SimdOp::Shl => and(shl(field(0), and(local(1), int(bits - 1))), int(low(lanes))),
            SimdOp::ShrU => shr(field(0), and(local(1), int(bits - 1))),
            SimdOp::ShrS => {
                let x = self.number(lanes, local(0), at);
                self.raw(lanes, prim(PrimOp::ShrS, vec![x, and(local(1), int(bits - 1))]))
            }
            SimdOp::OfInt => {
                let x = self.number(Lanes::I32, local(0), at);
                self.raw(lanes, prim(PrimOp::FFromI64, vec![x]))
            }
            SimdOp::Neg | SimdOp::Abs | SimdOp::Sqrt => {
                let f = match op {
                    SimdOp::Neg => PrimOp::FNeg,
                    SimdOp::Abs => PrimOp::FAbs,
                    _ => PrimOp::FSqrt,
                };
                let x = self.number(lanes, local(0), at);
                self.raw(lanes, prim(f, vec![x]))
            }
            _ => {
                let (x, y) = (self.number(lanes, local(0), at.clone()), self.number(lanes, local(1), at));
                self.two(b, op, lanes, x, y)
            }
        }
    }

    /// `op` on the numbers of two lanes.
    fn two(&mut self, b: &mut Body, op: SimdOp, lanes: Lanes, x: Expr, y: Expr) -> Expr {
        let mask = |c: Expr| choose(c, int(low(lanes)), int(0), Ty::I64);
        let limits = if lanes == Lanes::U8 { (0, 255) } else { (i16::MIN.into(), i16::MAX.into()) };
        let n = if lanes.float() {
            let f = match op {
                SimdOp::Eq => return mask(prim(PrimOp::FEq, vec![x, y])),
                SimdOp::Lt => return mask(prim(PrimOp::FLt, vec![x, y])),
                SimdOp::Le => return mask(prim(PrimOp::FLe, vec![x, y])),
                SimdOp::Add => PrimOp::FAdd,
                SimdOp::Sub => PrimOp::FSub,
                SimdOp::Mul => PrimOp::FMul,
                SimdOp::Div => PrimOp::FDiv,
                SimdOp::Min => PrimOp::FMin,
                SimdOp::Max => PrimOp::FMax,
                _ => unreachable!("no operation on two floats"),
            };
            prim(f, vec![x, y])
        } else {
            match op {
                SimdOp::Eq => return mask(eq(x, y)),
                SimdOp::Lt => return mask(lt(x, y)),
                SimdOp::Add => add(x, y),
                SimdOp::Sub => sub(x, y),
                SimdOp::Mul => prim(PrimOp::Mul, vec![x, y]),
                SimdOp::AddSat => b.clamp(add(x, y), limits.0, limits.1),
                SimdOp::SubSat => b.clamp(sub(x, y), limits.0, limits.1),
                SimdOp::Min | SimdOp::Max => {
                    let (x, y) = (b.keep(Ty::I64, x), b.keep(Ty::I64, y));
                    let less = lt(x.clone(), y.clone());
                    if op == SimdOp::Min {
                        choose(less, x, y, Ty::I64)
                    } else {
                        choose(less, y, x, Ty::I64)
                    }
                }
                _ => unreachable!("no operation on two integers"),
            }
        };
        self.raw(lanes, n)
    }
}

/// The eight bytes of a word at once, for the operations where that takes fewer steps than one by one: the lowest seven bits
/// of each are computed apart from the highest one, so nothing is carried into the next byte.
fn at_once(b: &mut Body, op: SimdOp, lanes: Lanes) -> Option<Expr> {
    const ONES: i64 = 0x0101_0101_0101_0101;
    const LOW: i64 = 0x7f7f_7f7f_7f7f_7f7f;
    const HIGH: i64 = !LOW;
    let (x, y) = (local(0), local(1));
    if (op, lanes) == (SimdOp::WidenLow, Lanes::I16) {
        // The four low bytes, first two and two apart, then one by one.
        let x = b.keep(Ty::I64, and(x, int(0xffff_ffff)));
        let x = b.keep(Ty::I64, and(or(x.clone(), shl(x, int(16))), int(0x0000_ffff_0000_ffff)));
        return Some(and(or(x.clone(), shl(x, int(8))), int(0x00ff_00ff_00ff_00ff)));
    }
    if lanes != Lanes::U8 {
        return None;
    }
    let not = |x: Expr| xor(x, int(-1));
    // 255 in each byte of which the highest bit is 1 in `x`.
    let mask = |b: &mut Body, x: Expr| {
        let m = b.keep(Ty::I64, and(x, int(HIGH)));
        b.keep(Ty::I64, or(m.clone(), sub(m.clone(), shr(m, int(7)))))
    };
    // The highest bit says whether the other seven of `x` are at least those of `y`.
    let above = |b: &mut Body| b.keep(Ty::I64, sub(or(local(0), int(HIGH)), and(local(1), int(LOW))));
    let less = |b: &mut Body| {
        let above = above(b);
        let same = or(xor(local(0), local(1)), above);
        mask(b, or(and(not(local(0)), local(1)), not(same)))
    };
    let pick = |m: Expr, x: Expr, y: Expr| or(and(x, m.clone()), and(y, not(m)));
    let sum = || xor(add(and(local(0), int(LOW)), and(local(1), int(LOW))), and(xor(local(0), local(1)), int(HIGH)));
    let difference = |b: &mut Body| xor(above(b), and(not(xor(local(0), local(1))), int(HIGH)));
    let by = || and(local(1), int(7));
    Some(match op {
        SimdOp::Splat => prim(PrimOp::Mul, vec![and(x, int(255)), int(ONES)]),
        // The factor moves bit `8 k` to bit `56 + k`.
        SimdOp::Bits => shr(prim(PrimOp::Mul, vec![shr(and(x, int(HIGH)), int(7)), int(0x0102_0408_1020_4080)]), int(56)),
        SimdOp::Add => sum(),
        SimdOp::Sub => difference(b),
        SimdOp::Eq => {
            let d = b.keep(Ty::I64, xor(x, y));
            let some = or(add(and(d.clone(), int(LOW)), int(LOW)), d);
            mask(b, not(some))
        }
        SimdOp::Lt => less(b),
        SimdOp::Min => pick(less(b), x, y),
        SimdOp::Max => pick(less(b), y, x),
        SimdOp::AddSat => {
            let sum = b.keep(Ty::I64, sum());
            let over = or(and(x.clone(), y.clone()), and(or(x, y), not(sum.clone())));
            or(sum, mask(b, over))
        }
        SimdOp::SubSat => {
            let under = less(b);
            and(difference(b), not(under))
        }
        SimdOp::Select => pick(mask(b, x), y, local(2)),
        SimdOp::Shl => and(shl(x, by()), prim(PrimOp::Mul, vec![and(shl(int(255), by()), int(255)), int(ONES)])),
        SimdOp::ShrU => and(shr(x, by()), prim(PrimOp::Mul, vec![shr(int(255), by()), int(ONES)])),
        _ => return None,
    })
}

/// The bits of one lane.
fn low(lanes: Lanes) -> i64 {
    (u64::MAX >> (64 - lanes.bits())) as i64
}

/// `m * 2^e` for the mantissa `m` and the exponent of the number, both exact.
fn from_single() -> Func {
    let mut b = Body::new(&[Ty::I64]);
    let exp = b.keep(Ty::I64, and(shr(local(0), int(23)), int(255)));
    let m = b.keep(Ty::I64, and(local(0), int(0x7f_ffff)));
    let sign = shl(shr(local(0), int(31)), int(63));
    let bits = |x: Expr| prim(PrimOp::FToBits, vec![x]);
    // A subnormal number is a multiple of 2^-149.
    let unit = Expr::F64(2f64.powi(-149).to_bits());
    let small = bits(prim(PrimOp::FMul, vec![prim(PrimOp::FFromI64, vec![m.clone()]), unit]));
    let normal = or(shl(add(exp.clone(), int(1023 - 127)), int(52)), shl(m.clone(), int(29)));
    let special = or(int(0x7ff << 52), shl(m, int(29)));
    let size = choose(eq(exp.clone(), int(0)), small, choose(eq(exp, int(255)), special, normal, Ty::I64), Ty::I64);
    let body = prim(PrimOp::FFromBits, vec![or(sign, size)]);
    b.done("binary64 of the bits of a binary32".into(), body, Ty::F64)
}

fn to_single() -> Func {
    let mut b = Body::new(&[Ty::F64]);
    let raw = b.keep(Ty::I64, prim(PrimOp::FToBits, vec![local(0)]));
    let exp = b.keep(Ty::I64, and(shr(raw.clone(), int(52)), int(2047)));
    let m = and(shr(raw.clone(), int(29)), int(0x7f_ffff));
    let sign = shl(shr(raw, int(63)), int(31));
    // Below 2^-126 the bits are the number of units of 2^-149.
    let units = prim(PrimOp::FMul, vec![prim(PrimOp::FAbs, vec![local(0)]), Expr::F64(2f64.powi(149).to_bits())]);
    let small = prim(PrimOp::FToI64, vec![units]);
    let normal = or(shl(sub(exp.clone(), int(1023 - 127)), int(23)), m.clone());
    let special = or(int(0xff << 23), m);
    let size = choose(lt(exp.clone(), int(1023 - 126)), small, choose(eq(exp, int(2047)), special, normal, Ty::I64), Ty::I64);
    b.done("bits of a binary32".into(), or(sign, size), Ty::I64)
}

/// A function in the making.
struct Body {
    params: u32,
    locals: Vec<Ty>,
    /// What is computed before the body, in order.
    kept: Vec<(LocalId, Expr)>,
    /// Vectors taken apart before that: what, its type and the names of its halves.
    parts: Vec<(u32, TypeId, [LocalId; 2])>,
}

impl Body {
    fn new(params: &[Ty]) -> Body {
        Body { params: params.len() as u32, locals: params.iter().map(|t| retype(*t)).collect(), kept: Vec::new(), parts: Vec::new() }
    }

    fn fresh(&mut self, ty: Ty) -> LocalId {
        self.locals.push(ty);
        LocalId(self.locals.len() as u32 - 1)
    }

    /// Computes `e` once, in front of the body.
    fn keep(&mut self, ty: Ty, e: Expr) -> Expr {
        let l = self.fresh(ty);
        self.kept.push((l, e));
        Expr::Local(l)
    }

    /// `body` of a name for `e`.
    fn shared(&mut self, ty: Ty, e: Expr, body: impl FnOnce(Expr) -> Expr) -> Expr {
        let x = self.keep(ty, e);
        body(x)
    }

    /// The halves of parameter `i`, a vector.
    fn halves(&mut self, i: usize) -> [Expr; 2] {
        let (ty, half) = if self.locals[i] == Ty::Data(WIDE) { (WIDE, Ty::Data(NARROW)) } else { (NARROW, Ty::I64) };
        let names = [self.fresh(half), self.fresh(half)];
        self.parts.push((i as u32, ty, names));
        names.map(Expr::Local)
    }

    /// `first` and then `second`, both without a result.
    fn after(&mut self, first: Expr, second: Expr) -> Expr {
        let l = self.fresh(Ty::Unit);
        Expr::Let { local: l, val: Box::new(first), body: Box::new(second) }
    }

    fn clamp(&mut self, x: Expr, least: i64, most: i64) -> Expr {
        let x = self.keep(Ty::I64, x);
        let below = choose(lt(int(most), x.clone()), int(most), x.clone(), Ty::I64);
        choose(lt(x, int(least)), int(least), below, Ty::I64)
    }

    fn finish(self, s: Simd, body: Expr, ret: Ty) -> Func {
        self.done(format!("{:?} of {:?} in {} bytes", s.op, s.lanes, if s.wide { 32 } else { 16 }), body, ret)
    }

    fn done(self, name: String, mut body: Expr, ret: Ty) -> Func {
        let ret = retype(ret);
        for (local, e) in self.kept.into_iter().rev() {
            body = Expr::Let { local, val: Box::new(e), body: Box::new(body) };
        }
        for (x, ty, names) in self.parts.into_iter().rev() {
            let arms = vec![MatchArm { binders: names.to_vec(), body }];
            body = Expr::Match { scrut: Box::new(local(x)), ty, arms, result: ret };
        }
        Func { name: format!("vector {name}"), params: self.params, locals: self.locals, ret, body }
    }
}

fn local(n: u32) -> Expr {
    Expr::Local(LocalId(n))
}

fn int(n: i64) -> Expr {
    Expr::Int(n)
}

fn prim(op: PrimOp, args: Vec<Expr>) -> Expr {
    Expr::Prim { op, args }
}

fn add(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Add, vec![a, b])
}

fn sub(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Sub, vec![a, b])
}

fn and(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::And, vec![a, b])
}

fn or(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Or, vec![a, b])
}

fn xor(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Xor, vec![a, b])
}

fn shl(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Shl, vec![a, b])
}

fn shr(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::ShrU, vec![a, b])
}

fn eq(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Eq, vec![a, b])
}

fn lt(a: Expr, b: Expr) -> Expr {
    prim(PrimOp::Lt, vec![a, b])
}

fn choose(cond: Expr, then: Expr, els: Expr, result: Ty) -> Expr {
    Expr::If { cond: Box::new(cond), then: Box::new(then), els: Box::new(els), result }
}
