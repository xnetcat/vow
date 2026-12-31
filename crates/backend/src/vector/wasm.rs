//! Vector loops for WebAssembly: a function of its own for each [`Kernel`], with the
//! instructions of `simd128`.
//!
//! Its parameters and results are the operands and results of the kernel, all `i64`. Pointers
//! are cut to 32 bits, as everywhere in `wasmopt.rs`, and moved to the lowest address of the
//! round, so that no offset is negative. They move on with every round. A value that is used
//! once stays on the operand stack where the order of loads and stores allows it; the others
//! have locals, which are used again when their value is no longer needed.

use super::{Kernel, Lane, ReduceOp, Reg, Version, Vi, Vop, NO};
use crate::mir::{BinOp, Map};
use crate::wasm::{op, sleb, uleb, Shared};
use std::sync::Arc;

const V128: u8 = 0x7B;
/// The first byte of the instructions of `simd128`.
const SIMD: u8 = 0xFD;

/// The functions of the kernels of a module.
#[derive(Default)]
pub(crate) struct Kernels {
    of: Map<Arc<Kernel>, u32>,
    /// The bytes of all of them.
    pub(crate) size: u64,
}

impl Kernels {
    /// Makes sure that there is a function for `k`. `first`: the number of the first function
    /// of `shared.extra`. The program's memory begins at `base`.
    pub(crate) fn add(&mut self, k: &Arc<Kernel>, first: u32, base: u32, shared: &mut Shared) {
        if self.of.contains_key(k) {
            return;
        }
        let ty = shared.types.index_of(vec![op::I64; k.args()], vec![op::I64; k.rets()]);
        let code = function(k, base);
        self.size += code.len() as u64;
        self.of.insert(k.clone(), first + shared.extra.len() as u32);
        shared.extra.push((ty, code));
    }

    pub(crate) fn function(&self, k: &Kernel) -> u32 {
        self.of[k]
    }
}

/// The code of the function, with its locals but without its length.
fn function(k: &Kernel, base: u32) -> Vec<u8> {
    let params = k.args() as u32;
    let pointers = k.ptrs.len() as u32;
    // The `i32` locals: the pointers, and the lanes that leave the loop. Then the `i64` ones.
    let lanes = params + pointers;
    let left = lanes + 1;
    let mut g = Gen {
        k,
        base,
        out: Vec::new(),
        left,
        lanes,
        first: left + 2,
        count: 0,
        free: Vec::new(),
        at: Vec::new(),
        low: vec![0; k.ptrs.len()],
        consts: &[],
        code: &[],
        inline: Vec::new(),
        last: Vec::new(),
    };
    for p in 0..pointers {
        g.get(1 + p);
        g.out.push(op::I32_WRAP_I64);
        g.local(op::LOCAL_SET, params + p);
    }
    g.get(0);
    g.local(op::LOCAL_SET, left);
    for (n, v) in k.versions.iter().enumerate() {
        g.version(v, n, params);
    }
    g.results();
    g.out.push(op::END);
    let mut all = Vec::new();
    let groups = [(pointers + 1, op::I32), (2, op::I64), (g.count, V128)];
    uleb(&mut all, groups.len() as u64);
    for (n, t) in groups {
        uleb(&mut all, n.into());
        all.push(t);
    }
    all.extend_from_slice(&g.out);
    all
}

struct Gen<'a> {
    k: &'a Kernel,
    base: u32,
    out: Vec<u8>,
    /// The local with the turns that are left. The next one is for a moment.
    left: u32,
    /// The local for the lanes that leave the loop.
    lanes: u32,
    /// The first of the `count` locals with vectors.
    first: u32,
    count: u32,
    free: Vec<u32>,
    /// The local of each register of the version, `NO` if it has none (yet).
    at: Vec<u32>,
    /// How much each pointer is ahead of the operand.
    low: Vec<i32>,
    consts: &'a [[u64; 4]],
    /// What is being written, and which instructions are written where they are used.
    code: &'a [Vi],
    inline: Vec<Option<usize>>,
    /// The place where each register is last read; `usize::MAX` if it is needed behind this code.
    last: Vec<usize>,
}

impl<'a> Gen<'a> {
    fn local(&mut self, code: u8, l: u32) {
        self.out.push(code);
        uleb(&mut self.out, l.into());
    }

    fn get(&mut self, l: u32) {
        self.local(op::LOCAL_GET, l);
    }

    fn i32(&mut self, k: i32) {
        self.out.push(op::I32_CONST);
        sleb(&mut self.out, k.into());
    }

    fn i64(&mut self, k: i64) {
        self.out.push(op::I64_CONST);
        sleb(&mut self.out, k);
    }

    fn simd(&mut self, code: u32) {
        self.out.push(SIMD);
        uleb(&mut self.out, code.into());
    }

    /// The instruction for binary32 or the one for binary64.
    fn float(&mut self, l: Lane, single: u32, double: u32) {
        self.simd(if l == Lane::W8 { double } else { single });
    }

    /// Adds `by` to pointer `p`, whose local is `l`.
    fn advance(&mut self, l: u32, by: i32) {
        if by != 0 {
            self.get(l);
            self.i32(by);
            self.out.push(op::I32_ADD);
            self.local(op::LOCAL_SET, l);
        }
    }

    fn enough(&mut self, turns: u32, not: bool) {
        self.get(self.left);
        self.i64(turns.into());
        self.out.push(if not { op::I64_LT_S } else { op::I64_GE_S });
    }

    fn done(&mut self) {
        self.get(0);
        self.get(self.left);
        self.out.push(op::I64_SUB);
    }

    fn results(&mut self) {
        self.done();
        for r in 0..self.k.reductions.len() {
            self.get(self.reduction(r));
        }
    }

    fn reduction(&self, r: usize) -> u32 {
        (1 + self.k.ptrs.len() + self.k.values.len() + r) as u32
    }

    fn version(&mut self, v: &'a Version, n: usize, params: u32) {
        let turns = v.turns;
        // Also if the version is left out: the next one relies on it.
        for p in 0..self.k.ptrs.len() {
            let low = v.body.iter().filter_map(|i| i.mem).filter(|m| m.ptr == p as u32).map(|m| m.disp).min().unwrap_or(0);
            self.advance(params + p as u32, low.wrapping_sub(self.low[p]));
            self.low[p] = low;
        }
        // There are enough turns for the last one.
        let sure = self.k.versions.len() == 1;
        if !sure {
            self.out.extend_from_slice(&[op::BLOCK, op::BLOCK_EMPTY]);
            self.enough(turns, true);
            self.out.extend_from_slice(&[op::BR_IF, 0]);
        }
        self.at = vec![NO; v.regs as usize];
        self.free = (self.first..self.first + self.count).rev().collect();
        self.consts = &v.consts;
        self.run(v, &v.setup, n > 0, &|_| true);
        let leaves = v.body.iter().any(|i| matches!(i.op, Vop::Leave { .. } | Vop::LeaveAny));
        if leaves {
            self.out.extend_from_slice(&[op::BLOCK, op::BLOCK_EMPTY]);
        }
        self.out.extend_from_slice(&[op::LOOP, op::BLOCK_EMPTY]);
        let mut outside = vec![false; v.regs as usize];
        v.setup.iter().filter(|i| i.dst != NO).for_each(|i| outside[i.dst as usize] = true);
        v.finish.iter().flat_map(|i| [i.a, i.b, i.c]).filter(|r| *r != NO).for_each(|r| outside[r as usize] = true);
        self.run(v, &v.body, false, &|r| outside[r as usize]);
        for (p, s) in self.k.ptrs.iter().enumerate() {
            self.advance(params + p as u32, (*s * i64::from(turns)) as i32);
        }
        self.get(self.left);
        self.i64(turns.into());
        self.out.push(op::I64_SUB);
        self.local(op::LOCAL_TEE, self.left);
        self.i64(turns.into());
        self.out.extend_from_slice(&[op::I64_GE_S, op::BR_IF, 0, op::END]);
        if leaves {
            self.out.push(op::END);
        }
        self.run(v, &v.finish, false, &|_| false);
        if !sure {
            self.out.push(op::END);
        }
    }

    /// Writes `code`. `later`: turns were done before this version. `kept`: whether a register is
    /// needed behind the code, or again at its start.
    fn run(&mut self, v: &'a Version, code: &'a [Vi], later: bool, kept: &dyn Fn(Reg) -> bool) {
        let regs = v.regs as usize;
        let (mut uses, mut writes) = (vec![0u32; regs], vec![0u32; regs]);
        for i in code {
            // One that reads its operands twice needs them in locals.
            operands(i).for_each(|r| uses[r as usize] += if i.op == Vop::MulHigh16 { 2 } else { 1 });
            if i.dst != NO {
                writes[i.dst as usize] += 1;
            }
        }
        // An instruction moves down to the only one that reads its result, with all that
        // moved to it before.
        self.inline = vec![None; regs];
        let mut place: Vec<usize> = (0..code.len()).collect();
        for (p, i) in code.iter().enumerate() {
            let d = i.dst;
            if d == NO || uses[d as usize] != 1 || writes[d as usize] != 1 || kept(d) {
                continue;
            }
            let user = (p + 1..code.len()).find(|q| operands(&code[*q]).any(|r| r == d));
            if let Some(user) = user.filter(|u| self.moves(code, i, p, *u)) {
                self.inline[d as usize] = Some(p);
                place[p] = user;
            }
        }
        self.last = vec![0; regs];
        for (p, i) in code.iter().enumerate().rev() {
            place[p] = place[place[p]];
            operands(i).chain((i.dst != NO).then_some(i.dst)).for_each(|r| {
                let last = &mut self.last[r as usize];
                *last = if kept(r) { usize::MAX } else { place[p].max(*last) };
            });
        }
        self.code = code;
        for (p, i) in code.iter().enumerate() {
            let unread = i.dst != NO && uses[i.dst as usize] == 0 && !kept(i.dst);
            if place[p] != p || unread {
                continue;
            }
            self.inst(i, later);
            self.release(i, p);
            if i.dst != NO {
                let l = self.home(i.dst);
                self.local(op::LOCAL_SET, l);
            }
        }
    }

    /// Whether `i`, now in place `p`, can be in place `to` as well: nothing that it reads, or
    /// what moved to it, is written in between.
    fn moves(&self, code: &[Vi], i: &Vi, p: usize, to: usize) -> bool {
        let still = code[p + 1..to].iter().all(|j| {
            let stored = i.mem.is_some() && matches!(j.op, Vop::Store(_));
            !stored && (j.dst == NO || operands(i).all(|r| r != j.dst))
        });
        still && operands(i).all(|r| self.inline[r as usize].is_none_or(|q| self.moves(code, &code[q], p, to)))
    }

    fn home(&mut self, r: Reg) -> u32 {
        if self.at[r as usize] == NO {
            self.at[r as usize] = self.free.pop().unwrap_or_else(|| {
                self.count += 1;
                self.first + self.count - 1
            });
        }
        self.at[r as usize]
    }

    /// Gives back the locals of what `i`, in place `p`, and all that moved to it were the last
    /// to read.
    fn release(&mut self, i: &Vi, p: usize) {
        for r in operands(i) {
            match self.inline[r as usize] {
                Some(q) => {
                    let of = &self.code[q];
                    self.release(of, p);
                }
                None if self.last[r as usize] <= p && self.at[r as usize] != NO => {
                    self.free.push(self.at[r as usize]);
                    self.at[r as usize] = NO;
                }
                None => {}
            }
        }
    }

    /// Puts an operand on the stack.
    fn read(&mut self, r: Reg) {
        match self.inline[r as usize] {
            Some(p) => {
                let i = &self.code[p];
                self.inst(i, false);
            }
            None => {
                let l = self.at[r as usize];
                debug_assert_ne!(l, NO, "a value that nothing computes");
                self.get(l);
            }
        }
    }

    /// The address and, behind the instruction, its offset.
    fn mem(&mut self, i: &Vi, code: u32, lane: Option<u8>, vector: Option<Reg>) {
        let m = i.mem.expect("an access");
        self.get(self.k.args() as u32 + m.ptr);
        if let Some(r) = vector {
            self.read(r);
        } else if lane.is_some() {
            self.constant([0; 2]);
        }
        self.simd(code);
        // Aligned to 1, which is always true.
        self.out.push(0);
        let offset = (i64::from(m.disp) - i64::from(self.low[m.ptr as usize])) as u64;
        uleb(&mut self.out, offset + u64::from(self.base));
        self.out.extend(lane);
    }

    fn constant(&mut self, k: [u64; 2]) {
        self.simd(0x0C);
        k.iter().for_each(|k| self.out.extend_from_slice(&k.to_le_bytes()));
    }

    fn shuffle(&mut self, lane: impl Fn(u8) -> u8) {
        self.simd(0x0D);
        self.out.extend((0..16).map(lane));
    }

    /// The bytes of the one operand on the stack in another order.
    fn order(&mut self, lane: impl Fn(u8) -> u8) {
        self.constant([0; 2]);
        self.shuffle(lane);
    }

    /// Leaves the result of `i` on the stack.
    fn inst(&mut self, i: &Vi, later: bool) {
        // Their operands are the other way round, or are read more than once.
        if !matches!(i.op, Vop::AndNot | Vop::Blend | Vop::MulHigh16) && i.mem.is_none() {
            operands(i).for_each(|r| self.read(r));
        }
        match i.op {
            Vop::Copy => {}
            Vop::Const(k) => {
                let k = self.consts[k as usize];
                self.constant([k[0], k[1]]);
            }
            Vop::Splat(lane, k) => {
                self.get(1 + self.k.ptrs.len() as u32 + u32::from(k));
                let step = self.k.values[k as usize];
                if later && step != 0 {
                    self.done();
                    self.i64(step);
                    self.out.extend_from_slice(&[op::I64_MUL, op::I64_ADD]);
                }
                if lane != Lane::W8 {
                    self.out.push(op::I32_WRAP_I64);
                }
                self.simd(0x0F + lane as u32);
            }
            Vop::SoFar(_, k) => {
                self.get(self.reduction(k.into()));
                self.simd(0x12);
            }
            Vop::Load(16) => self.mem(i, 0x00, None, None),
            Vop::Load(8) => self.mem(i, 0x5D, None, None),
            Vop::Load(4) => self.mem(i, 0x5C, None, None),
            Vop::Load(n) => self.mem(i, 0x54 + n.trailing_zeros(), Some(0), None),
            Vop::LoadExtend { from, signed, .. } => self.mem(i, 0x01 + 2 * from as u32 + u32::from(!signed), None, None),
            Vop::LoadLane(lane, n) => self.mem(i, 0x54 + lane as u32, Some(n), Some(i.a)),
            Vop::Store(16) => self.mem(i, 0x0B, None, Some(i.a)),
            Vop::Store(n) => self.mem(i, 0x58 + n.trailing_zeros(), Some(0), Some(i.a)),
            Vop::Add(l) => self.simd(0x6E + 0x20 * l as u32),
            Vop::Sub(l) => self.simd(0x71 + 0x20 * l as u32),
            Vop::Mul16 => self.simd(0x95),
            Vop::Mul32 => self.simd(0xB5),
            Vop::Mul64 => self.simd(0xD5),
            Vop::MulHigh16 => {
                for code in [0xBE, 0xBF] {
                    self.read(i.a);
                    self.read(i.b);
                    self.simd(code);
                }
                self.shuffle(|k| k / 2 * 4 + 2 + k % 2);
            }
            Vop::MulPairs => self.simd(0xBA),
            Vop::SumBytes => {
                self.simd(0x7D);
                self.simd(0x7F);
            }
            Vop::And => self.simd(0x4E),
            Vop::Or => self.simd(0x50),
            Vop::Xor => self.simd(0x51),
            Vop::AndNot => {
                self.read(i.b);
                self.read(i.a);
                self.simd(0x4F);
            }
            Vop::Shl(l, k) => {
                self.i32(k.into());
                self.simd(0x6B + 0x20 * l as u32);
            }
            Vop::ShrS(l, k) => {
                self.i32(k.into());
                self.simd(0x6C + 0x20 * l as u32);
            }
            Vop::ShrU(l, k) => {
                self.i32(k.into());
                self.simd(0x6D + 0x20 * l as u32);
            }
            Vop::All(op, l) => {
                self.simd(0x1B); // i32x4.extract_lane 0
                self.out.push(0);
                let code = match op {
                    BinOp::Shl => 0x6B,
                    BinOp::ShrS => 0x6C,
                    _ => 0x6D,
                };
                self.simd(code + 0x20 * l as u32);
            }
            Vop::Eq(l) => self.simd([0x23, 0x2D, 0x37, 0xD6][l as usize]),
            Vop::Greater(l) => self.simd([0x27, 0x31, 0x3B, 0xD9][l as usize]),
            Vop::Best { lane, signed, max } => self.simd(0x76 + 0x20 * lane as u32 + 2 * u32::from(max) + u32::from(!signed)),
            Vop::PackS(l) => self.simd(if l == Lane::W2 { 0x65 } else { 0x85 }),
            Vop::PackU(l) => self.simd(if l == Lane::W2 { 0x66 } else { 0x86 }),
            Vop::Extend { from, signed, high } => self.simd(0x87 + 0x20 * from as u32 + u32::from(high) + 2 * u32::from(!signed)),
            Vop::UnpackLow(Lane::W8) => self.shuffle(|k| k + k / 8 * 8),
            Vop::EvenWords => self.shuffle(|k| k / 4 * 8 + k % 4),
            Vop::Swap => self.order(|k| (k + 8) % 16),
            // What is not a zero there is in lanes that nobody looks at.
            Vop::ShrBytes(n) => self.order(|k| (k + n) % 16),
            Vop::Reverse(l) => {
                let w = l.bytes();
                self.order(|k| 16 - w - k / w * w + k % w);
            }
            Vop::Blend => {
                [i.b, i.a, i.c].into_iter().for_each(|r| self.read(r));
                self.simd(0x52);
            }
            Vop::FAdd(l) => self.float(l, 0xE4, 0xF0),
            Vop::FSub(l) => self.float(l, 0xE5, 0xF1),
            Vop::FMul(l) => self.float(l, 0xE6, 0xF2),
            Vop::FDiv(l) => self.float(l, 0xE7, 0xF3),
            Vop::First(op, l) => {
                let k = op as u32;
                self.float(l, 0xE4 + k, 0xF0 + k)
            }
            Vop::FMin(l) => self.float(l, 0xE8, 0xF4),
            Vop::FMax(l) => self.float(l, 0xE9, 0xF5),
            Vop::FSqrt(l) => self.float(l, 0xE3, 0xEF),
            Vop::FEq(l) => self.float(l, 0x41, 0x47),
            Vop::FLt(l) => self.float(l, 0x43, 0x49),
            Vop::FLe(l) => self.float(l, 0x45, 0x4B),
            Vop::Round(l, k) => self.float(l, [0x6A, 0x68, 0x67, 0x69][k as usize], [0x94, 0x75, 0x74, 0x7A][k as usize]),
            Vop::FromI32(l) => self.float(l, 0xFA, 0xFE),
            Vop::ToI32(l) => self.simd(if l == Lane::W8 { 0xFC } else { 0xF8 }),
            Vop::LeaveAny => {
                self.simd(0x4E);
                self.simd(0x53);
                self.out.extend_from_slice(&[op::BR_IF, 1]);
            }
            Vop::FromF32 => self.simd(0x5F),
            Vop::ToF32 => self.simd(0x5E),
            Vop::Leave { exact: false, .. } => {
                self.simd(0x53);
                self.out.extend_from_slice(&[op::BR_IF, 1]);
            }
            Vop::Leave { lane, before, .. } => {
                self.simd([0x64, 0x84, 0xA4, 0xC4][lane as usize]);
                self.local(op::LOCAL_TEE, self.lanes);
                self.out.extend_from_slice(&[op::IF, op::BLOCK_EMPTY]);
                // The place of the lowest bit is the turn that leaves.
                self.done();
                self.get(self.lanes);
                self.out.extend_from_slice(&[op::I32_CTZ, op::I64_EXTEND_I32_U, op::I64_ADD]);
                self.i64(before.into());
                self.out.extend_from_slice(&[op::I64_ADD, op::RETURN, op::END]);
            }
            Vop::Out(o) => {
                let (to, now) = (self.reduction(o.reduction.into()), self.left + 1);
                self.simd(match (o.lane, o.signed) {
                    (Lane::W1, signed) => 0x15 + u32::from(!signed),
                    (Lane::W2, signed) => 0x18 + u32::from(!signed),
                    (Lane::W4, _) => 0x1B,
                    (Lane::W8, _) => 0x1D,
                });
                self.out.push(0);
                if o.lane != Lane::W8 {
                    self.out.push(if o.signed { op::I64_EXTEND_I32_S } else { op::I64_EXTEND_I32_U });
                }
                let code = match o.op {
                    ReduceOp::Add => op::I64_ADD,
                    ReduceOp::And => op::I64_AND,
                    ReduceOp::Or => op::I64_OR,
                    ReduceOp::Xor => op::I64_XOR,
                    ReduceOp::Min => op::I64_LT_S,
                    ReduceOp::Max => op::I64_GT_S,
                    ReduceOp::FMin | ReduceOp::FMax | ReduceOp::Chain => return self.local(op::LOCAL_SET, to),
                    ReduceOp::Last => unreachable!("only for ARM64"),
                };
                let best = matches!(o.op, ReduceOp::Min | ReduceOp::Max);
                if best {
                    self.local(op::LOCAL_TEE, now);
                    self.get(to);
                    self.get(now);
                }
                self.get(to);
                self.out.push(code);
                if best {
                    self.out.push(op::SELECT);
                }
                self.local(op::LOCAL_SET, to);
            }
            other => unreachable!("{:?} is not of Wasm", other),
        }
    }
}

fn operands(i: &Vi) -> impl Iterator<Item = Reg> + use<> {
    [i.a, i.b, i.c].into_iter().filter(|r| *r != NO)
}
